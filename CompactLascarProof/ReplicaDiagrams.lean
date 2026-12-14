module

public import CompactLascarProof.DiagramPiece
public import CompactLascarProof.DiagramCover
public import Mathlib.Data.Sum.Order
public import Mathlib.Data.Prod.Lex

@[expose] public section


/-! Arbitrarily many copies of an admissible diagram over a common
function-closed subdiagram, with canonical labels between copies. -/
noncomputable section
open scoped Classical
open Set
namespace CompactLascar

variable {V J : Type*} (C : Set V)

abbrev Replicas := C ⊕ (J × {x : V // x ∉ C})

def replicaOriginal : Replicas (J := J) C → V :=
  Sum.elim Subtype.val (fun p => p.2.val)

def replicaLocation : Replicas (J := J) C → WithBot J :=
  Sum.elim (fun _ => ⊥) (fun p => p.1)

def replicaPoint (i : J) (x : V) : Replicas (J := J) C :=
  if h : x ∈ C then .inl ⟨x,h⟩ else .inr (i,⟨x,h⟩)

@[simp]
theorem replicaOriginal_point (i : J) (x : V) :
    replicaOriginal C (replicaPoint C i x) = x := by
  unfold replicaPoint
  split <;> rfl

theorem replicaPoint_base (i j : J) {x : V} (hx : x ∈ C) :
    replicaPoint C i x = replicaPoint C j x := by simp [replicaPoint,hx]

theorem replicaPoint_ne (i j : J) (hij : i ≠ j) {x : V} (hx : x ∉ C) :
    replicaPoint C i x ≠ replicaPoint C j x := by simp [replicaPoint,hx,hij]

def replicaEmbedding (i : J) : V ↪ Replicas (J := J) C :=
  ⟨replicaPoint C i,Function.LeftInverse.injective (replicaOriginal_point C i)⟩

def replicaFunctions (f : Functions V) : Functions (Replicas (J := J) C) :=
  fun n k p => match p with
  | .inl x =>
      if h : f n k x.val ∈ C then .inl ⟨f n k x.val,h⟩ else .inl x
  | .inr (i,x) => replicaPoint C i (f n k x.val)

theorem replicaFunctions_point {f : Functions V}
    (closed : ∀ n k (x : C), f n k x.val ∈ C) (i : J) (n : ℕ) (k : Fin n) (x : V) :
    replicaFunctions C f n k (replicaPoint C i x) = replicaPoint C i (f n k x) := by
  by_cases h : x ∈ C
  · have hf := closed n k ⟨x,h⟩
    simp [replicaPoint,replicaFunctions,h,hf]
  · simp [replicaPoint,replicaFunctions,h]

@[instance_reducible]
def replicaOrder [LinearOrder V] [LinearOrder J] : LinearOrder (Replicas (J := J) C) :=
  LinearOrder.lift'
    (fun x => toLex (replicaLocation C x,replicaOriginal C x))
    (by
      intro x y h
      have h' := toLex.injective h
      have loc := congrArg Prod.fst h'
      have orig := congrArg Prod.snd h'
      rcases x with x | ⟨i,x⟩ <;> rcases y with y | ⟨j,y⟩
      · exact congrArg Sum.inl (Subtype.ext orig)
      · exact (WithBot.bot_ne_coe loc).elim
      · exact (WithBot.coe_ne_bot loc).elim
      · exact congrArg Sum.inr (Prod.ext (WithBot.coe_injective loc) (Subtype.ext orig)))

variable {G I : Type*} {H : I → Type*} {M : Mesh}
variable [LinearOrder V] [LinearOrder J] [Nonempty J]
variable [Group G] [∀ i, Group (H i)] [∀ i, MetricSpace (H i)]
variable [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)]
variable {g : FamilyNets M H} {π : Maps G H}

def replicaPiece (i : J) : Replicas (J := J) C → Prop := (· ∈ Set.range (replicaEmbedding C i))

def replicaLabels (U : Many V H) (t : V → G) : Many (Replicas (J := J) C) H :=
  letI := replicaOrder (J := J) C
  fillCover (g := g) (π := π) (replicaPiece C)
    (fun i n x y => U i n (replicaOriginal C x) (replicaOriginal C y))
    (t ∘ replicaOriginal C)

omit [Nonempty J] [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)] in
theorem replicaLabels_point (U : Many V H) (t : V → G) (i : J) (j n) (x y : V) :
    replicaLabels (g := g) (π := π) C U t j n (replicaPoint C i x) (replicaPoint C i y) =
      U j n x y := by
  unfold replicaLabels fillCover
  rw [ite_eq_left (show PairCovered (replicaPiece C) (replicaPoint C i x) (replicaPoint C i y)
    from ⟨i,⟨x,rfl⟩,⟨y,rfl⟩⟩)]
  simp only [replicaOriginal_point]

omit [Nonempty J] [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)] [LinearOrder V] [LinearOrder J] in
theorem replicaLabel_uncovered {i j : J} (hij : i ≠ j)
    {x y : V} (hx : x ∉ C) (hy : y ∉ C) :
    ¬ PairCovered (replicaPiece C) (replicaPoint C i x) (replicaPoint C j y) := by
  rintro ⟨k,⟨x',ex⟩,⟨y',ey⟩⟩
  have ex' : replicaPoint C k x' = replicaPoint C i x := ex
  have ey' : replicaPoint C k y' = replicaPoint C j y := ey
  have qx := congrArg (replicaOriginal C) ex'
  have qy := congrArg (replicaOriginal C) ey'
  simp only [replicaOriginal_point] at qx qy
  subst x'
  subst y'
  simp [replicaPoint,hx] at ex'
  simp [replicaPoint,hy] at ey'
  exact hij (ex'.symm.trans ey')

omit [Nonempty J] [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)] in
theorem replicaPoint_lt {i j : J} (hij : i < j)
    {x y : V} (hx : x ∉ C) (hy : y ∉ C) :
    @LT.lt _ (replicaOrder C).toLT (replicaPoint C i x) (replicaPoint C j y) := by
  change toLex (replicaLocation C (replicaPoint C i x), replicaOriginal C (replicaPoint C i x)) <
    toLex (replicaLocation C (replicaPoint C j y), replicaOriginal C (replicaPoint C j y))
  simp only [replicaPoint,hx,hy,replicaLocation]
  exact Prod.Lex.left _ _ (WithBot.coe_lt_coe.mpr hij)

omit [Nonempty J] [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)] in
theorem replicaLabel_ordered_cross (U : Many V H) (t : V → G) {i j : J} (hij : i < j)
    {x y : V} (hx : x ∉ C) (hy : y ∉ C) (r : I) (n : ℕ) :
    replicaLabels (g := g) (π := π) C U t r n (replicaPoint C i x) (replicaPoint C j y) =
      (g r).pick n (π r ((t x)⁻¹ * t y)) := by
  let := replicaOrder (J := J) C
  have nc := replicaLabel_uncovered C hij.ne hx hy
  have hlt := replicaPoint_lt C hij hx hy
  unfold replicaLabels fillCover
  rw [ite_eq_right nc,Nets.center]
  rw [ite_eq_left hlt,coord_ratio]
  simp only [ratio,Function.comp_apply,replicaOriginal_point]

omit [Nonempty J] [∀ i, IsIsometricSMul (H i) (H i)] [∀ i, IsIsometricSMul (H i)ᵐᵒᵖ (H i)] in
theorem replicaLabel_reverse_cross (U : Many V H) (t : V → G) {i j : J} (hij : i < j)
    {x y : V} (hx : x ∉ C) (hy : y ∉ C) (r : I) (n : ℕ) :
    replicaLabels (g := g) (π := π) C U t r n (replicaPoint C j y) (replicaPoint C i x) =
      ((g r).pick n (π r ((t x)⁻¹ * t y)))⁻¹ := by
  let := replicaOrder (J := J) C
  have nc := replicaLabel_uncovered C hij.ne.symm hy hx
  have hlt := replicaPoint_lt C hij hx hy
  unfold replicaLabels fillCover
  rw [ite_eq_right nc,Nets.center]
  rw [ite_eq_right (fun h => @lt_asymm _ (replicaOrder C).toPreorder _ _ hlt h),
    ite_eq_left hlt,coord_ratio]
  simp only [ratio,Function.comp_apply,replicaOriginal_point]

theorem diagram_replicas {f : Functions V} {U : Many V H} {t : V → G}
    (m : Diagram g π whole f U t) (closed : ∀ n k (x : C), f n k x.val ∈ C) :
    letI := replicaOrder (J := J) C
    Diagram g π whole (replicaFunctions C f) (replicaLabels (J := J) (g := g) (π := π) C U t)
      (t ∘ replicaOriginal C) := by
  let := replicaOrder (J := J) C
  let F := replicaFunctions (J := J) C f
  let A : Many (Replicas (J := J) C) H :=
    fun i n x y => U i n (replicaOriginal C x) (replicaOriginal C y)
  let z := t ∘ replicaOriginal (J := J) C
  let S := replicaPiece (J := J) C
  have cov (x : Replicas (J := J) C) : ∃ i, S i x := by
    rcases x with x | ⟨i,x⟩
    · exact ⟨Classical.choice ‹Nonempty J›,x.val,by simp [replicaEmbedding,replicaPoint,x.property]⟩
    · exact ⟨i,x.val,by simp [replicaEmbedding,replicaPoint,x.property]⟩
  have cls : ∀ i n k x, S i x → S i (F n k x) := by
    rintro i n k _ ⟨x,rfl⟩
    exact ⟨f n k x,(replicaFunctions_point C closed i n k x).symm⟩
  have pieces (i : J) : Diagram g π (S i) F A z := by
    let e := replicaEmbedding C i
    apply m.asPiece_unordered e
    · intro j n x y
      change U j n (replicaOriginal C (replicaPoint C i x))
        (replicaOriginal C (replicaPoint C i y)) = U j n x y
      rw [replicaOriginal_point,replicaOriginal_point]
    · intro x y
      simp [z,e,replicaEmbedding,ratio]
    · intro n x y _
      exact ⟨fun ⟨k,h⟩ => ⟨k,e.injective ((replicaFunctions_point C closed i n k x).symm.trans h)⟩,
        fun ⟨k,h⟩ => ⟨k,(replicaFunctions_point C closed i n k x).trans (congrArg e h)⟩⟩
  exact Diagram.fillCover S cov pieces (closedCover_localizes S cov cls)

end CompactLascar
