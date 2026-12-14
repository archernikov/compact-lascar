module

public import CompactLascarProof.ReplicaDiagrams
public import CompactLascarProof.DiagramLanguage

@[expose] public section


/-! An order embedding of replica indices induces a language
embedding which fixes the common base. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Set
namespace CompactLascar

variable {V J K : Type*} (C : Set V) [LinearOrder J] [LinearOrder K]

def replicaMap (e : J ↪o K) : Replicas (J := J) C ↪ Replicas (J := K) C :=
  ⟨Sum.map id (Prod.map e id), Sum.map_injective.mpr
    ⟨Function.injective_id,fun _ _ h => Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun p : K × {x : V // x ∉ C} => p.2) h)⟩⟩

@[simp]
theorem replicaMap_point (e : J ↪o K) (i : J) (x : V) :
    replicaMap C e (replicaPoint C i x) = replicaPoint C (e i) x := by
  by_cases h : x ∈ C <;> simp [replicaPoint,replicaMap,h]

@[simp]
theorem replicaOriginal_map (e : J ↪o K) (x : Replicas (J := J) C) :
    replicaOriginal C (replicaMap C e x) = replicaOriginal C x := by
  cases x <;> rfl

variable {G I : Type*} {H : I → Type*} {M : Mesh}
variable [Nonempty J] [LinearOrder V] [Group G] [TopologicalSpace G]
variable [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable {g : FamilyNets M H} {π : Maps G H} {f : Functions V} {U : Many V H} {t : V → G}

omit [TopologicalSpace G] in
theorem replicaMap_labels (e : J ↪o K) (r : I) (n : ℕ) (x y : Replicas (J := J) C) :
    replicaLabels (g := g) (π := π) C U t r n (replicaMap C e x) (replicaMap C e y) =
      replicaLabels (g := g) (π := π) C U t r n x y := by
  have common (i : J) (a b : V) :
      replicaLabels (g := g) (π := π) C U t r n
        (replicaMap C e (replicaPoint C i a)) (replicaMap C e (replicaPoint C i b)) =
        replicaLabels (g := g) (π := π) C U t r n (replicaPoint C i a) (replicaPoint C i b) := by
    rw [replicaMap_point,replicaMap_point,replicaLabels_point,replicaLabels_point]
  rcases x with x | ⟨i,x⟩ <;> rcases y with y | ⟨j,y⟩
  · let i := Classical.choice ‹Nonempty J›
    have ex : replicaPoint C i x.val = .inl x := by simp [replicaPoint,x.property]
    have ey : replicaPoint C i y.val = .inl y := by simp [replicaPoint,y.property]
    simpa only [ex,ey] using common i x.val y.val
  · have ex : replicaPoint C j x.val = .inl x := by simp [replicaPoint,x.property]
    have ey : replicaPoint C j y.val = .inr (j,y) := by simp [replicaPoint,y.property]
    simpa only [ex,ey] using common j x.val y.val
  · have ex : replicaPoint C i x.val = .inr (i,x) := by simp [replicaPoint,x.property]
    have ey : replicaPoint C i y.val = .inl y := by simp [replicaPoint,y.property]
    simpa only [ex,ey] using common i x.val y.val
  · have ex : replicaPoint C i x.val = .inr (i,x) := by simp [replicaPoint,x.property]
    have ey : replicaPoint C j y.val = .inr (j,y) := by simp [replicaPoint,y.property]
    rw [← ex,← ey,replicaMap_point,replicaMap_point]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [replicaLabel_ordered_cross C U t (e.strictMono h) x.property y.property,
        replicaLabel_ordered_cross C U t h x.property y.property]
    · rw [replicaLabels_point,replicaLabels_point]
    · rw [replicaLabel_reverse_cross C U t (e.strictMono h) y.property x.property,
        replicaLabel_reverse_cross C U t h y.property x.property]

def replicaLanguageEmbedding (e : J ↪o K)
    (closed : ∀ n k (x : C), f n k x.val ∈ C) :
    @Language.Embedding (diagramLanguage g π) (Replicas (J := J) C) (Replicas (J := K) C)
      (diagramStructure g π (replicaFunctions C f) (replicaLabels (g := g) (π := π) C U t)
        (t ∘ replicaOriginal C))
      (diagramStructure g π (replicaFunctions C f) (replicaLabels (g := g) (π := π) C U t)
        (t ∘ replicaOriginal C)) := by
  apply diagramEmbedding (replicaMap C e)
  · intro n k x
    rcases x with x | ⟨i,x⟩
    · have hf := closed n k x
      simp [replicaMap,replicaFunctions,hf]
    · change replicaMap C e (replicaPoint C i (f n k x.val)) =
        replicaPoint C (e i) (f n k x.val)
      exact replicaMap_point C e i _
  · intro x y
    apply Prod.ext
    · exact funext (fun i => funext (fun n => replicaMap_labels C e i n x y))
    · change (t (replicaOriginal C (replicaMap C e x)))⁻¹ *
        t (replicaOriginal C (replicaMap C e y)) =
        (t (replicaOriginal C x))⁻¹ * t (replicaOriginal C y)
      rw [replicaOriginal_map,replicaOriginal_map]

end CompactLascar
