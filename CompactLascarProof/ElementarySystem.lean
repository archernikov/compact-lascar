module

public import CompactLascarProof.ElementaryDirectLimit

@[expose] public section


/-! Bundled directed systems of elementary embeddings and their limits. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w i s
variable {L : Language.{u,v}} {T : L.Theory}

structure ElementarySystem (T : L.Theory) (ι : Type i) [Preorder ι] where
  stage : ι → T.ModelType.{u,v,w}
  map : ∀ i j, i ≤ j → stage i ↪ₑ[L] stage j
  map_self : ∀ i (x : stage i), map i i le_rfl x = x
  map_comp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : stage i),
    map j k hjk (map i j hij x) = map i k (hij.trans hjk) x

namespace ElementarySystem
variable {ι : Type i} [Preorder ι] (D : ElementarySystem.{u,v,w,i} T ι)

abbrev Carrier (i : ι) := (D.stage i).Carrier

instance : DirectedSystem D.Carrier (fun i j h => (D.map i j h).toEmbedding) :=
  ⟨D.map_self,fun k j i hij hjk x => D.map_comp i j k hij hjk x⟩

def reindex {J : Type*} [Preorder J] (q : J →o ι) : ElementarySystem T J where
  stage j := D.stage (q j)
  map i j h := D.map (q i) (q j) (q.monotone h)
  map_self i x := D.map_self (q i) x
  map_comp i j k hij hjk x := D.map_comp (q i) (q j) (q k) (q.monotone hij) (q.monotone hjk) x

variable [IsDirectedOrder ι] [Nonempty ι]

abbrev Limit := Language.DirectLimit D.Carrier (fun i j h => (D.map i j h).toEmbedding)

def limitOf (i : ι) : D.Carrier i ↪ₑ[L] D.Limit :=
  elementaryDirectLimitOf D.map i

theorem limitOf_comp (i j : ι) (h : i ≤ j) (x : D.Carrier i) :
    D.limitOf j (D.map i j h x) = D.limitOf i x :=
  DirectLimit.of_f

def limitModel (i : ι) : T.ModelType.{u,v,max i w} where
  Carrier := D.Limit
  is_model := ((D.limitOf i).theory_model_iff T).mp (D.stage i).is_model
  nonempty' := ⟨D.limitOf i (Classical.choice (D.stage i).nonempty')⟩

theorem limit_small_of_small [Small.{s} ι] [∀ i, Small.{s} (D.Carrier i)] :
    Small.{s} D.Limit := by
  apply small_of_surjective (f := fun s : Σ k : ι, D.Carrier k => D.limitOf s.1 s.2)
  intro z
  obtain ⟨i,x,h⟩ := DirectLimit.exists_of (L := L) (f := fun i j h => (D.map i j h).toEmbedding) z
  exact ⟨⟨i,x⟩,h⟩

instance smallLimit [Small.{w} ι] : Small.{w} D.Limit := D.limit_small_of_small

instance smallLimitModel [Small.{w} ι] (i : ι) : Small.{w} (D.limitModel i) := by
  change Small.{w} D.Limit
  infer_instance

def shrinkLimitModel [Small.{w} ι] (i : ι) : T.ModelType.{u,v,w} :=
  Theory.ModelType.equivInduced (equivShrink.{w} (D.limitModel i))

def shrinkLimitOf [Small.{w} ι] (i j : ι) : D.Carrier j ↪ₑ[L] D.shrinkLimitModel i :=
  let e : D.limitModel i ≃[L] D.shrinkLimitModel i :=
    (equivShrink.{w} (D.limitModel i)).inducedStructureEquiv
  e.toElementaryEmbedding.comp (D.limitOf j)

theorem shrinkLimitOf_comp [Small.{w} ι] (a i j : ι) (h : i ≤ j) (x : D.Carrier i) :
    D.shrinkLimitOf a j (D.map i j h x) = D.shrinkLimitOf a i x :=
  congrArg (equivShrink.{w} (D.limitModel a)) (D.limitOf_comp i j h x)

end ElementarySystem
end CompactLascar
