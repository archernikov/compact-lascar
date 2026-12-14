module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section


/-! A product of nontrivial T1 spaces cannot have more coordinates
than the infinite cardinal bound for a basis of its topology. -/
noncomputable section
open scoped Classical Topology
open TopologicalSpace Set
namespace CompactLascar

universe u
variable {I : Type u} {X : I → Type u}
variable [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]
variable [∀ i, Nontrivial (X i)]

theorem product_index_card_bound (x : ∀ i, X i)
    {B : Set (Set (∀ i, X i))} (basis : IsTopologicalBasis B)
    {κ : Cardinal.{u}} (infinite : Cardinal.aleph0 ≤ κ) (size : Cardinal.mk B ≤ κ) :
    Cardinal.mk I ≤ κ := by
  have supp (D : B) : ∃ F : Finset I, x ∈ D.val →
      ∀ y : ∀ i, X i, (∀ i ∈ F, y i = x i) → y ∈ D.val := by
    by_cases hx : x ∈ D.val
    · have basisPi := isTopologicalBasis_pi (fun i => isTopologicalBasis_opens (α := X i))
      obtain ⟨_,⟨U,F,openU,rfl⟩,xIn,sub⟩ :=
        basisPi.exists_subset_of_mem_open hx (basis.isOpen D.property)
      refine ⟨F,fun _ y agree => sub ?_⟩
      intro i hi
      rw [agree i hi]
      exact xIn i hi
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose F works using supp
  have picks (i : I) : ∃ D : B, i ∈ F D := by
    obtain ⟨y,hy⟩ := exists_ne (x i)
    let O := (fun z : (∀ j, X j) => z i) ⁻¹' ({y}ᶜ : Set (X i))
    have xO : x ∈ O := fun h => hy h.symm
    have oO : IsOpen O := isClosed_singleton.isOpen_compl.preimage (continuous_apply i)
    obtain ⟨D,hD,xD,sub⟩ := basis.exists_subset_of_mem_open xO oO
    refine ⟨⟨D,hD⟩,?_⟩
    by_contra hi
    let z := Function.update x i y
    have agree (j : I) (hj : j ∈ F ⟨D,hD⟩) : z j = x j := by
      by_cases e : j = i
      · subst j
        exact (hi hj).elim
      · exact Function.update_of_ne e _ _
    have zD := works ⟨D,hD⟩ xD z agree
    have zO := sub zD
    exact zO (Set.mem_singleton_iff.mpr (Function.update_self i y x))
  choose D memD using picks
  choose enc inj using fun b => exists_injective_nat {i : I // i ∈ F b}
  let key (s : Σ b : B, {i : I // i ∈ F b}) : B × ℕ := (s.1,enc s.1 s.2)
  have ki : Function.Injective key := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have eq : b = c := congrArg Prod.fst h
    subst c
    obtain rfl : i = j := inj b (congrArg Prod.snd h)
    rfl
  let chooseIndex (i : I) : Σ b : B, {i : I // i ∈ F b} := ⟨D i,⟨i,memD i⟩⟩
  have ci : Function.Injective chooseIndex :=
    fun _ _ h => congrArg (fun s : Σ b : B, {i : I // i ∈ F b} => s.2.val) h
  apply (Cardinal.mk_le_of_injective (ki.comp ci)).trans
  rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_id']
  exact (mul_le_mul' size infinite).trans_eq ((Cardinal.mul_eq_max infinite infinite).trans (max_self κ))

theorem product_quotient_index_card_bound {Z : Type u} [TopologicalSpace Z]
    {q : Z → (∀ i, X i)} (quotient : IsOpenQuotientMap q) (z : Z)
    {B : Set (Set Z)} (basis : IsTopologicalBasis B)
    {κ : Cardinal.{u}} (infinite : Cardinal.aleph0 ≤ κ) (size : Cardinal.mk B ≤ κ) :
    Cardinal.mk I ≤ κ := by
  let C := Set.image q '' B
  let imageMap (s : B) : C := ⟨q '' s.val,Set.mem_image_of_mem _ s.property⟩
  have onto : Function.Surjective imageMap := by
    rintro ⟨_,⟨s,hs,rfl⟩⟩
    exact ⟨⟨s,hs⟩,rfl⟩
  exact product_index_card_bound (q z) (quotient.isTopologicalBasis basis) infinite
    ((Cardinal.mk_le_of_surjective onto).trans size)

end CompactLascar
