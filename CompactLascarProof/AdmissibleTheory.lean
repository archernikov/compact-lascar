module

public import CompactLascarProof.AdmissibleClass
public import CompactLascarProof.UltraproductDiagram
public import CompactLascarProof.UniversalClass

@[expose] public section


/-! The universal first-order theory of admissible diagrams. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Filter
namespace CompactLascar

universe uG uI uH w
variable {G : Type uG} {I : Type uI} {H : I → Type uH} {M : Mesh}
variable [Group G] [TopologicalSpace G]
variable [∀ j, Group (H j)] [∀ j, MetricSpace (H j)]
variable (g : FamilyNets M H) (π : Maps G H)

abbrev admissibleClass : StructureClass.{0,max uG uI uH,w} (diagramLanguage g π) :=
  Admissible g π

def admissibleTheory : (diagramLanguage g π).Theory :=
  universalTheory (admissibleClass.{uG,uI,uH,w} g π)

instance admissibleTheory_isUniversal :
    (admissibleTheory.{uG,uI,uH,w} g π).IsUniversal :=
  universalTheory_isUniversal _

variable [CompactSpace G] [IsTopologicalGroup G]
variable [∀ j, IsIsometricSMul (H j) (H j)] [∀ j, IsIsometricSMul (H j)ᵐᵒᵖ (H j)]

theorem admissible_ultraproduct
    {ι : Type*} (F : Ultrafilter ι)
    (P : ι → ClassModel (admissibleClass.{uG,uI,uH,w} g π))
    (hc : ∀ j, Continuous (π j)) :
    letI : ∀ i, (diagramLanguage g π).Structure (P i).Carrier := fun i => (P i).structureOn
    Admissible g π ((F : Filter ι).Product (fun i => (P i).Carrier)) inferInstance := by
  let W (i : ι) := (P i).Carrier
  have each (i : ι) : Admissible g π (W i) (P i).structureOn := (P i).member
  choose ord d A t diagram eq using each
  let : ∀ i, LinearOrder (W i) := ord
  let : ∀ i, Nonempty (W i) := fun i => (P i).nonempty
  let : LinearOrder (UltraCarrier (W := W) F) := WellOrderingRel.isWellOrder.linearOrder
  obtain ⟨u,good,same⟩ := ultraproduct_admissible F diagram hc
  have h : Admissible g π (UltraCarrier (W := W) F)
      (ultraStructure (g := g) (π := π) F (d := d) (A := A) (t := t)) :=
    ⟨inferInstance,_,_,_,good,same⟩
  have eq' : (fun i => (P i).structureOn) = fun i => diagramStructure g π (d i) (A i) (t i) :=
    funext eq
  change Admissible g π (UltraCarrier (W := W) F)
    (@Language.Ultraproduct.structure ι W F (diagramLanguage g π) (fun i => (P i).structureOn))
  rw [eq']
  exact h

theorem admissibleTheory_iff (hc : ∀ j, Continuous (π j))
    (V : Type (max uG uI uH w)) [Nonempty V] [(diagramLanguage g π).Structure V] :
    V ⊨ admissibleTheory.{uG,uI,uH,w} g π ↔ Admissible g π V inferInstance := by
  exact universalTheory_characterizes (admissibleClass.{uG,uI,uH,w} g π)
    (fun V W hn sv sw member emb => admissible_of_embedding emb member)
    (fun _ P F => admissible_ultraproduct g π F P hc) V

end CompactLascar
