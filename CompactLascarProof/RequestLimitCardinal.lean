module

public import CompactLascarProof.RequestModelSaturation

@[expose] public section


/-! The request limit has exactly the universe cardinal. Each stage
is small, and each successor contributes a new point. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory}
variable (X : WideElementaryModel.{u,v,w} T)
variable (inf : ∀ Y : WideElementaryModel.{u,v,w} T, Infinite Y)

set_option maxHeartbeats 1000000 in
include inf in
theorem requestLimit_card (xs : Small.{max u v w} X) :
    Cardinal.mk (requestLimit.{u,v,w} X) = requestCardinal.{max u v w} := by
  let O := Ordinal.{max u v w}
  let D := requestSystem.{u,v,w} X
  have ordinalCard : Cardinal.mk O = requestCardinal.{max u v w} := Cardinal.mk_ordinal
  have smallStage (i : O) : Small.{max u v w} (D.Carrier i) := small_requestStage.{u,v,w} X xs i
  have stageEmbed (i : O) : Nonempty (D.Carrier i ↪ O) := by
    apply (Cardinal.le_def _ _).mp
    rw [ordinalCard]
    have h := (Cardinal.small_iff_lift_mk_lt_univ.mp (smallStage i))
    rw [Cardinal.lift_id] at h
    exact h.le
  let enc (i : O) := Classical.choice (stageEmbed i)
  let pairMap (p : Σ i : O, D.Carrier i) : O × O := (p.1,enc p.1 p.2)
  have pairInj : Function.Injective pairMap := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := congrArg Prod.fst eq
    subst j
    obtain rfl : x = y := (enc i).injective (congrArg Prod.snd eq)
    rfl
  have upp : Cardinal.mk D.Limit ≤ requestCardinal.{max u v w} := by
    have surj : Function.Surjective (fun p : Σ i : O, D.Carrier i => D.limitOf p.1 p.2) := by
      intro x
      obtain ⟨i,y,eq⟩ := DirectLimit.exists_of (L := L) (G := D.Carrier)
        (f := fun i j h => (D.map i j h).toEmbedding) x
      exact ⟨⟨i,y⟩,eq⟩
    apply (Cardinal.mk_le_of_surjective surj).trans
    apply (Cardinal.mk_le_of_injective pairInj).trans
    rw [Cardinal.mk_prod,Cardinal.lift_id,ordinalCard]
    exact le_of_eq ((Cardinal.mul_eq_max Cardinal.aleph0_lt_univ.le Cardinal.aleph0_lt_univ.le).trans (max_self _))
  let fresh (j : O) := D.limitOf (Order.succ j) (requestFreshPoint.{u,v,w} X inf j)
  have earlier {i j : O} (h : i < j) : fresh i ≠ fresh j := by
    intro eq
    let x := D.map (Order.succ i) j (Order.succ_le_of_lt h) (requestFreshPoint.{u,v,w} X inf i)
    have hce : D.limitOf j x = fresh i := D.limitOf_comp _ _ _ _
    have same : D.limitOf (Order.succ j) (D.map j (Order.succ j) (Order.le_succ j) x) = fresh j :=
      (D.limitOf_comp _ _ _ _).trans (hce.trans eq)
    exact requestFreshPoint_spec.{u,v,w} X inf j x ((D.limitOf (Order.succ j)).injective same).symm
  have inj : Function.Injective fresh := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (earlier h eq).elim
    · exact h
    · exact (earlier h eq.symm).elim
  change Cardinal.mk D.Limit = requestCardinal.{max u v w}
  exact upp.antisymm (ordinalCard ▸ Cardinal.mk_le_of_injective inj)

end CompactLascar
