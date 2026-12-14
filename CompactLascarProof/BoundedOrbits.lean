module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Logic.Small.Set
public import Mathlib.Algebra.Group.Action.Pi

@[expose] public section


/-! Bounded closure is monotone, and adjoining a small family of
bounded orbit points does not change bounded closure. -/
noncomputable section
open scoped Classical
open Set MulAction
namespace CompactLascar

universe u v w l
variable (G : Type u) [Group G]
variable {X : Type v} {Y : Type w} [MulAction G X] [MulAction G Y]

theorem small_orbit_of_small_stabilizerOrbit (x : X) (y : Y)
    (hy : Small.{l} (MulAction.orbit G y))
    (hx : Small.{l} (MulAction.orbit (MulAction.stabilizer G y) x)) :
    Small.{l} (MulAction.orbit G x) := by
  let := hy
  let := hx
  let pick (z : MulAction.orbit G y) : G := z.property.choose
  have pick_value (z : MulAction.orbit G y) : pick z • y = z.val :=
    z.property.choose_spec
  let f (p : MulAction.orbit G y × MulAction.orbit (MulAction.stabilizer G y) x) :
      MulAction.orbit G x :=
    ⟨pick p.1 • p.2.val,by
      obtain ⟨g,hg⟩ := p.2.property
      refine ⟨pick p.1 * g.val,?_⟩
      change (pick p.1 * g.val) • x = pick p.1 • p.2.val
      rw [mul_smul,← hg]
      rfl⟩
  apply small_of_surjective (f := f)
  rintro ⟨z,g,rfl⟩
  let y' : MulAction.orbit G y := ⟨g • y,⟨g,rfl⟩⟩
  have eq : ((pick y')⁻¹ * g) • y = y := by
    rw [mul_smul]
    change (pick y')⁻¹ • y'.val = y
    rw [← pick_value y']
    exact inv_smul_smul _ _
  let h : MulAction.stabilizer G y := ⟨(pick y')⁻¹ * g,eq⟩
  refine ⟨(y',⟨h • x,⟨h,rfl⟩⟩),Subtype.ext ?_⟩
  change pick y' • (((pick y')⁻¹ * g) • x) = g • x
  rw [← mul_smul,← mul_assoc,mul_inv_cancel,one_mul]

def boundedOrbit (B : Set X) : Set X :=
  {x | Small.{l} (MulAction.orbit (fixingSubgroup G B) x)}

theorem boundedOrbit_mono {B C : Set X} (sub : B ⊆ C) :
    boundedOrbit.{u,v,l} G B ⊆ boundedOrbit.{u,v,l} G C := by
  intro x hx
  let : Small.{l} (MulAction.orbit (fixingSubgroup G B) x) := hx
  let f (p : MulAction.orbit (fixingSubgroup G C) x) :
      MulAction.orbit (fixingSubgroup G B) x :=
    ⟨p.val,by
      obtain ⟨g,hg⟩ := p.property
      exact ⟨⟨g.val,(mem_fixingSubgroup_iff G).mpr
        (fun y hy => (mem_fixingSubgroup_iff G).mp g.property y (sub hy))⟩,hg⟩⟩
  exact small_of_injective (f := f) (fun a b e => Subtype.ext
    (congrArg (fun z : MulAction.orbit (fixingSubgroup G B) x => z.val) e))

theorem boundedOrbit_adjoin {B C : Set X} (hC : Small.{l} C)
    (bounded : C ⊆ boundedOrbit.{u,v,l} G B) :
    boundedOrbit.{u,v,l} G (B ∪ C) = boundedOrbit.{u,v,l} G B := by
  apply le_antisymm _ (boundedOrbit_mono G Set.subset_union_left)
  intro x hx
  let K := fixingSubgroup G B
  let y : C → X := Subtype.val
  let := hC
  let : ∀ i : C, Small.{l} (MulAction.orbit K (y i)) := fun i => bounded i.property
  have hy : Small.{l} (MulAction.orbit K y) := by
    let f (q : MulAction.orbit K y) (i : C) : MulAction.orbit K (y i) :=
      ⟨q.val i,by
        obtain ⟨k,hk⟩ := q.property
        exact ⟨k,congrFun hk i⟩⟩
    exact small_of_injective (f := f) (fun a b e => Subtype.ext (funext fun i =>
      congrArg (fun g : ∀ i, MulAction.orbit K (y i) => (g i).val) e))
  let : Small.{l} (MulAction.orbit (fixingSubgroup G (B ∪ C)) x) := hx
  have hs : Small.{l} (MulAction.orbit (MulAction.stabilizer K y) x) := by
    let f (q : MulAction.orbit (MulAction.stabilizer K y) x) :
        MulAction.orbit (fixingSubgroup G (B ∪ C)) x :=
      ⟨q.val,by
        obtain ⟨k,hk⟩ := q.property
        have hy' : k.val • y = y := k.property
        have hBC : k.val.val ∈ fixingSubgroup G (B ∪ C) := (mem_fixingSubgroup_iff G).mpr (by
          intro z hz
          rcases hz with hB | hC
          · exact (mem_fixingSubgroup_iff G).mp k.val.property z hB
          · exact congrFun hy' ⟨z,hC⟩)
        exact ⟨⟨k.val.val,hBC⟩,hk⟩⟩
    exact small_of_injective (f := f) (fun a b e => Subtype.ext
      (congrArg (fun z : MulAction.orbit (fixingSubgroup G (B ∪ C)) x => z.val) e))
  exact small_orbit_of_small_stabilizerOrbit K x y hy hs

end CompactLascar
