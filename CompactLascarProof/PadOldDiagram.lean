module

public import CompactLascarProof.DiagramPushforward

@[expose] public section


/-! Present a diagram on the subtype of old vertices as data on the
full finite domain. All additional entries are ignored. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V : Type*} (X : V → Prop)

def oldInclusion : {x // old X x} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

theorem oldInclusion_range (x : V) : old X x ↔ x ∈ Set.range (oldInclusion X) :=
  ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,fun ⟨a,ha⟩ => ha ▸ a.property⟩

def extendOldFunctions (f : Functions {x // old X x}) : Functions V :=
  fun n j x => if h : old X x then (f n j ⟨x,h⟩).val else x

theorem extendOldFunctions_apply (f : Functions {x // old X x}) (n : ℕ) (j : Fin n)
    (x : {x // old X x}) : extendOldFunctions X f n j x.val = (f n j x).val := by
  unfold extendOldFunctions
  rw [dite_eq_left x.property]

theorem extendOldFunctions_keeps (f : Functions {x // old X x}) : Keeps X (extendOldFunctions X f) := by
  intro n j x hx
  let y : {x // old X x} := ⟨x,hx⟩
  change old X (extendOldFunctions X f n j y.val)
  rw [extendOldFunctions_apply]
  exact (f n j y).property

variable {H : Type*} [Group H]

def extendOldTable (U : Table {x // old X x} H) : Table V H :=
  fun x y => if hx : old X x then if hy : old X y then U ⟨x,hx⟩ ⟨y,hy⟩ else 1 else 1

theorem extendOldTable_apply (U : Table {x // old X x} H)
    (x y : {x // old X x}) : extendOldTable X U x.val y.val = U x y := by
  unfold extendOldTable
  rw [dite_eq_left x.property,dite_eq_left y.property]

variable {G I : Type*} {C : I → Type*} [Group G]
variable [∀ i, Group (C i)] [∀ i, MetricSpace (C i)]

def extendOldLabels (U : Many {x // old X x} C) : Many V C :=
  fun i n => extendOldTable X (U i n)

omit [∀ i, MetricSpace (C i)] in
theorem extendOldLabels_apply (U : Many {x // old X x} C)
    (i : I) (n : ℕ) (x y : {x // old X x}) :
    extendOldLabels X U i n x.val y.val = U i n x y :=
  extendOldTable_apply X (U i n) x y

variable [LinearOrder V] {M : Mesh} {g : FamilyNets M C} {π : Maps G C}
variable {f : Functions {x // old X x}} {U : Many {x // old X x} C} {t : {x // old X x} → G}

theorem Diagram.extendOld (m : Diagram g π whole f U t) :
    Diagram g π (old X) (extendOldFunctions X f) (extendOldLabels X U)
      (extendPoint (oldInclusion X) t) where
  valid i := by
    let e := oldInclusion X
    have hf : (fun n => pullRelation e (names (extendOldFunctions X f) n)) = names f := by
      funext n x y
      apply propext
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨j, Subtype.ext ((extendOldFunctions_apply X f n j x).symm.trans hj)⟩
      · rintro ⟨j,hj⟩
        exact ⟨j,(extendOldFunctions_apply X f n j x).trans (congrArg Subtype.val hj)⟩
    have hU : (fun n => pullTable e (extendOldLabels X U i n)) = U i := by
      funext n x y
      exact extendOldLabels_apply X U i n x y
    have ht : (coord π (extendPoint e t) i ∘ e) = coord π t i := by
      funext x
      exact congrArg (π i) (extendPoint_apply e t x)
    apply Valid.push e (order := fun _ _ => Iff.rfl) (domain := oldInclusion_range X)
    rw [hf,hU,ht]
    exact m.valid i
  mem i n x y hx hy := by
    rw [show x = (⟨x,hx⟩ : {x // old X x}).val from rfl,
        show y = (⟨y,hy⟩ : {x // old X x}).val from rfl,extendOldLabels_apply]
    exact m.mem i n _ _ trivial trivial

omit [LinearOrder V] [∀ i, MetricSpace (C i)] in
theorem code_extendOld (a : {x // old X x}) (b : {x // old X x}) :
    code (extendOldLabels X U) (extendPoint (oldInclusion X) t) a.val b.val = code U t a b := by
  apply Prod.ext
  · funext i n
    exact extendOldLabels_apply X U i n a b
  · change ratio (extendPoint (oldInclusion X) t) (oldInclusion X a) (oldInclusion X b) = ratio t a b
    simp [ratio,extendPoint_apply]

variable {d : Functions V} {A : Many V C} {o : V → G}

variable [TopologicalSpace G]

omit [LinearOrder V] in
theorem Agree.extendOld {E : Prefix I (Marker g π)} (closed : Keeps X d)
    (h : Agree E whole f U t
      (fun n j x => ⟨d n j x.val, closed n j x.val x.property⟩)
      (fun i n x y => A i n x.val y.val) (fun x => o x.val)) :
    Agree E (old X) (extendOldFunctions X f) (extendOldLabels X U)
      (extendPoint (oldInclusion X) t) d A o := by
  refine ⟨?_,?_ ,?_⟩
  · intro n hn j x hx
    let y : {x // old X x} := ⟨x,hx⟩
    change d n j y.val = extendOldFunctions X f n j y.val
    rw [extendOldFunctions_apply]
    exact congrArg Subtype.val (h.funcs n hn j y trivial)
  · intro i hi n hn x y hx hy
    let a : {x // old X x} := ⟨x,hx⟩
    let b : {x // old X x} := ⟨y,hy⟩
    change A i n a.val b.val = extendOldLabels X U i n a.val b.val
    rw [extendOldLabels_apply]
    exact h.labels i hi n hn a b trivial trivial
  · intro c hc x y hx hy
    let a : {x // old X x} := ⟨x,hx⟩
    let b : {x // old X x} := ⟨y,hy⟩
    change Holds c (code A o a.val b.val) ↔
      Holds c (code (extendOldLabels X U) (extendPoint (oldInclusion X) t) a.val b.val)
    rw [code_extendOld]
    exact h.tests c hc a b trivial trivial

omit [LinearOrder V] in
theorem Agree.symmetric {E : Prefix I (Marker g π)} {D : V → Prop}
    {j k : Functions V} {B C' : Many V C} {u v : V → G}
    (h : Agree E D j B u k C' v) : Agree E D k C' v j B u :=
  ⟨fun n hn i x hx => (h.funcs n hn i x hx).symm,
    fun i hi n hn x y hx hy => (h.labels i hi n hn x y hx hy).symm,
    fun c hc x y hx hy => (h.tests c hc x y hx hy).symm⟩

omit [LinearOrder V] in
theorem Agree.fromOldSubtype {E : Prefix I (Marker g π)} (closed : Keeps X d)
    (h : Agree E whole
      (fun n j x => ⟨d n j x.val, closed n j x.val x.property⟩)
      (fun i n x y => A i n x.val y.val) (fun x => o x.val) f U t) :
    Agree E (old X) d A o (extendOldFunctions X f) (extendOldLabels X U)
      (extendPoint (oldInclusion X) t) :=
  (Agree.extendOld X closed h.symmetric).symmetric

end CompactLascar
