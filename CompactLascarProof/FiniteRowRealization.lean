module

public import CompactLascarProof.FiniteTypeRealization

@[expose] public section


/-! Finite consistency along a parameter row is reflected from an
elementary extension to the base model. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

variable {L : Language} {V W α β : Type*} [L.Structure V] [L.Structure W] [Nonempty V]

def namedRowFormula (φ : L.Formula (α ⊕ β)) (p : β → V) :
    L[[(Set.univ : Set V)]].Formula α :=
  BoundedFormula.constantsVarsEquiv.symm
    (φ.relabel (Sum.elim Sum.inr (fun j => .inl ⟨p j,trivial⟩)))

omit [Nonempty V] in
theorem namedRowFormula_realize (e : V ↪ₑ[L] W) (φ : L.Formula (α ⊕ β))
    (p : β → V) (a : α → W) :
    (namedRowFormula φ p).Realize (show α → e.toEmbedding.withConstants Set.univ from a) ↔
      φ.Realize (Sum.elim a (e ∘ p)) := by
  let U : Set V := Set.univ
  let N := e.toEmbedding.withConstants U
  let relabel : α ⊕ β → U ⊕ α := Sum.elim Sum.inr (fun j => .inl ⟨p j,trivial⟩)
  have h :
      (φ.relabel relabel).Realize (Sum.elim (fun x : U => e x.val) a) ↔
        (namedRowFormula φ p).Realize (show α → N from a) := by
    have r : (BoundedFormula.constantsVarsEquiv (namedRowFormula φ p) : L.Formula (U ⊕ α)) =
        φ.relabel relabel := Equiv.apply_symm_apply _ _
    rw [← r]
    exact BoundedFormula.realize_constantsVarsEquiv
      (φ := namedRowFormula φ p) (v := (show α → N from a)) (xs := default)
  rw [Formula.realize_relabel] at h
  have eq : Sum.elim (fun x : U => e x.val) a ∘ relabel = Sum.elim a (e ∘ p) :=
    funext fun j => by cases j <;> rfl
  exact (eq ▸ h).symm

theorem elementary_reflect_finiteRow
    (e : V ↪ₑ[L] W) (φ : L.Formula (α ⊕ β)) (p : ℕ → β → V) (k : ℕ)
    (y : α → W) (hy : ∀ i < k, φ.Realize (Sum.elim y (e ∘ p i))) :
    ∃ a : α → V, ∀ i < k, φ.Realize (Sum.elim a (p i)) := by
  let s := (Finset.range k).image (fun i => namedRowFormula φ (p i))
  have hs (ψ : L[[(Set.univ : Set V)]].Formula α) (hψ : ψ ∈ s) :
      ψ.Realize (show α → e.toEmbedding.withConstants Set.univ from y) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hψ
    exact (namedRowFormula_realize e φ (p i) y).mpr (hy i (Finset.mem_range.mp hi))
  obtain ⟨a,ha⟩ := elementary_finiteType e Set.univ s y hs
  refine ⟨a,fun i hi => ?_⟩
  have h := (namedRowFormula_realize (ElementaryEmbedding.refl L V) φ (p i) a).mp
    (ha _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
  exact h

end CompactLascar
