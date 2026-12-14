module

public import CompactLascarProof.SimultaneousTypes

@[expose] public section


/-! Realizing all partial types of one tuple arity also realizes
all partial types of smaller arities. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe w
variable {L : Language} {V W α β : Type w} [L.Structure V] [L.Structure W] [Nonempty V]

def RealizesRequests (e : V ↪ₑ[L] W) (α : Type w) : Prop :=
  ∀ r : TupleTypeRequest L V α, ∃ a : α → W, ∀ φ ∈ r.formulas,
    φ.Realize (show α → e.toEmbedding.withConstants r.parameters from a)

theorem realizesRequests_of_embedding (e : V ↪ₑ[L] W)
    (i : α ↪ β) (all : RealizesRequests e β) : RealizesRequests e α := by
  intro r
  let rename := fun φ : L[[r.parameters]].Formula α => Formula.relabel i φ
  let req : TupleTypeRequest L V β := {
    parameters := r.parameters
    formulas := rename '' r.formulas
    finite := by
      intro s hs
      have get (ψ : s) : ∃ φ ∈ r.formulas, rename φ = ψ.val := hs ψ.property
      choose pick hp named using get
      let S := s.attach.image pick
      have sub : (S : Set _) ⊆ r.formulas := by
        intro φ hφ
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hφ
        exact hp j
      obtain ⟨a,ha⟩ := r.finite S sub
      let b := Function.extend i a (fun _ => Classical.choice ‹Nonempty V›)
      have back : b ∘ i = a := by
        funext x
        exact i.injective.extend_apply a (fun _ => Classical.choice ‹Nonempty V›) x
      refine ⟨b,fun ψ hψ => ?_⟩
      let z : s := ⟨ψ,hψ⟩
      have h := ha (pick z) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
      have eq : rename (pick z) = ψ := named z
      rw [← eq]
      change (Formula.relabel i (pick z)).Realize b
      rw [Formula.realize_relabel,back]
      exact h }
  obtain ⟨b,hb⟩ := all req
  refine ⟨b ∘ i,fun φ hφ => ?_⟩
  exact Formula.realize_relabel.mp (hb (rename φ) ⟨φ,hφ,rfl⟩)

end CompactLascar
