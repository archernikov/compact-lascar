module

public import CompactLascarProof.ElementarySystem

@[expose] public section


/-! A compatible family of elementary embeddings induces an
elementary embedding out of the direct limit. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w i
variable {L : Language.{u,v}} {T : L.Theory}
variable {ι : Type i} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable (D : ElementarySystem.{u,v,w,i} T ι)
variable {P : Type*} [L.Structure P]

def ElementarySystem.limitLift
    (e : ∀ i, D.Carrier i ↪ₑ[L] P)
    (comm : ∀ i j h x, e j (D.map i j h x) = e i x) : D.Limit ↪ₑ[L] P where
  toFun := Language.DirectLimit.lift L ι D.Carrier (fun i j h => (D.map i j h).toEmbedding)
    (fun i => (e i).toEmbedding) comm
  map_formula' := by
    intro n φ a
    obtain ⟨i,b,eq⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq
      (G := D.Carrier) (f := fun i j h => (D.map i j h).toEmbedding) a
    change a = D.limitOf i ∘ b at eq
    rw [eq]
    have mapEq :
        ⇑(Language.DirectLimit.lift L ι D.Carrier (fun i j h => (D.map i j h).toEmbedding)
          (fun i => (e i).toEmbedding) comm) ∘ (D.limitOf i ∘ b) = e i ∘ b := by
      funext j
      exact Language.DirectLimit.lift_of (f := fun i j h => (D.map i j h).toEmbedding) (g := fun i => (e i).toEmbedding) (Hg := comm) (b j)
    change φ.Realize
      (⇑(Language.DirectLimit.lift L ι D.Carrier (fun i j h => (D.map i j h).toEmbedding)
         (fun i => (e i).toEmbedding) comm) ∘ (D.limitOf i ∘ b)) ↔ _
    rw [mapEq]
    exact ((e i).map_formula φ b).trans ((D.limitOf i).map_formula φ b).symm

theorem ElementarySystem.limitLift_of
    (e : ∀ i, D.Carrier i ↪ₑ[L] P)
    (comm : ∀ i j h x, e j (D.map i j h x) = e i x)
    (i : ι) (x : D.Carrier i) :
    D.limitLift e comm (D.limitOf i x) = e i x :=
  Language.DirectLimit.lift_of (f := fun i j h => (D.map i j h).toEmbedding) (g := fun i => (e i).toEmbedding) (Hg := comm) x

end CompactLascar
