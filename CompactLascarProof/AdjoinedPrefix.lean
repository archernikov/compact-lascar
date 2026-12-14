module

public import CompactLascarProof.AdjoinTrace
public import CompactLascarProof.FormulaPrefixMap

@[expose] public section


/-! Map the finite set of original term values into the amalgam.
Old function equations come from the trace and new ones from the
extended finite diagram. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W G I : Type*} {H : I → Type*} {M : Mesh}
variable [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H}
variable {f : Functions V} {U : Many V H} {t : V → G}
variable {d : Functions W} {A : Many W H} {o : W → G}
variable {D S : V → Prop}

abbrev FormulaVertices (D : V → Prop) := {x // D x}
def newVertex (S : V → Prop) (x : FormulaVertices D) := ¬ S x.val

variable {j : Functions (FormulaVertices D)} {B : Many (FormulaVertices D) H}
variable {z : FormulaVertices D → G}
variable {F : Functions (Adjoined (W := W) (newVertex (D := D) S))}
variable {C : Many (Adjoined (W := W) (newVertex (D := D) S)) H}
variable {q : Adjoined (W := W) (newVertex (D := D) S) → G}

/-- Extend the witness inclusion to an arbitrary function, only using
the arbitrary value outside the finite formula domain. -/
def formulaVertexMap (r : FormulaVertices D → W ⊕ {x : FormulaVertices D // newVertex S x})
    (fallback : W ⊕ {x : FormulaVertices D // newVertex S x}) (x : V) :=
  if h : D x then r ⟨x,h⟩ else fallback

theorem formulaVertexMap_apply
    (r : FormulaVertices D → W ⊕ {x : FormulaVertices D // newVertex S x}) (fallback) (x : FormulaVertices D) :
    formulaVertexMap r fallback x.val = r x := by
  unfold formulaVertexMap
  rw [dite_eq_left x.property]

theorem formulaVertexMap_injOn
    (r : FormulaVertices D ↪ W ⊕ {x : FormulaVertices D // newVertex S x}) (fallback) :
    Set.InjOn (formulaVertexMap r fallback) {x | D x} := by
  intro x hx y hy eq
  have he : r ⟨x,hx⟩ = r ⟨y,hy⟩ :=
    (formulaVertexMap_apply r fallback ⟨x,hx⟩).symm.trans
      (eq.trans (formulaVertexMap_apply r fallback ⟨y,hy⟩))
  exact congrArg Subtype.val (r.injective he)

theorem adjoined_prefixMap (P : DiagramPrefix g π)
    (e : {x : FormulaVertices D // old (newVertex S) x} ↪ W)
    (fallback : Adjoined (W := W) (newVertex (D := D) S))
    (closed : ∀ n k x, S x → S (f n k x))
    (pre : Agree P whole (resetOnSubtype D f)
      (fun i n x y => U i n x.val y.val) (fun x => t x.val) j B z)
    (oldFunc : ∀ n ≤ P.level, ∀ k (x y : FormulaVertices D)
      (hx : old (newVertex S) x) (hy : old (newVertex S) y),
      f n k x.val = y.val → d n k (e ⟨x,hx⟩) = e ⟨y,hy⟩)
    (leftFunc : ∀ n k x, F n k (targetInclusion (newVertex S) x) =
      targetInclusion (newVertex S) (d n k x))
    (rightFunc : ∀ n k x, newVertex S x → F n k (witnessInclusion (newVertex S) e x) =
      witnessInclusion (newVertex S) e (j n k x))
    (rightCode : ∀ x y, code C q (witnessInclusion (newVertex S) e x)
      (witnessInclusion (newVertex S) e y) = code B z x y) :
    PrefixMap P D (formulaVertexMap (witnessInclusion (newVertex S) e) fallback)
      f U t F C q := by
  let r := witnessInclusion (newVertex S) e
  let l : W ↪ Adjoined (W := W) (newVertex (D := D) S) := targetInclusion (newVertex S)
  refine ⟨?_,?_,?_⟩
  · intro n hn k x hx hy
    let u : FormulaVertices D := ⟨x,hx⟩
    let v : FormulaVertices D := ⟨f n k x,hy⟩
    change F n k (formulaVertexMap r fallback u.val) = formulaVertexMap r fallback v.val
    rw [formulaVertexMap_apply,formulaVertexMap_apply]
    by_cases oldX : S x
    · have hu : old (newVertex S) u := not_not_intro oldX
      have hv : old (newVertex S) v := not_not_intro (closed n k x oldX)
      rw [show r u = l (e ⟨u,hu⟩) from witnessMap_old _ e _ hu,
          show r v = l (e ⟨v,hv⟩) from witnessMap_old _ e _ hv]
      exact (leftFunc n k _).trans (congrArg l (oldFunc n hn k u v hu hv rfl))
    · have eq : j n k u = v := (pre.funcs n hn k u trivial).trans (by
        apply Subtype.ext
        exact ite_eq_left hy)
      exact (rightFunc n k u oldX).trans (congrArg r eq)
  · intro i hi n hn x y hx hy
    let u : FormulaVertices D := ⟨x,hx⟩
    let v : FormulaVertices D := ⟨y,hy⟩
    change C i n (formulaVertexMap r fallback u.val) (formulaVertexMap r fallback v.val) = U i n x y
    rw [formulaVertexMap_apply,formulaVertexMap_apply]
    exact (congrArg (fun p : Word H × G => p.1 i n) (rightCode u v)).trans
      (pre.labels i hi n hn u v trivial trivial)
  · intro c hc x y hx hy
    let u : FormulaVertices D := ⟨x,hx⟩
    let v : FormulaVertices D := ⟨y,hy⟩
    change Holds c (code C q (formulaVertexMap r fallback u.val) (formulaVertexMap r fallback v.val)) ↔
      Holds c (code U t x y)
    rw [formulaVertexMap_apply,formulaVertexMap_apply,rightCode]
    exact pre.tests c hc u v trivial trivial

end CompactLascar
