module

public import CompactLascarProof.AtomicUltraproduct

@[expose] public section


/-! A class closed under substructures and ultraproducts is axiomatized
by its universal consequences. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language Filter
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}}
abbrev StructureClass (L : Language.{u,v}) := (V : Type (max u v w)) → L.Structure V → Prop

structure ClassModel (K : StructureClass.{u,v,w} L) where
  Carrier : Type (max u v w)
  structureOn : L.Structure Carrier
  nonempty : Nonempty Carrier
  member : K Carrier structureOn

def universalTheory (K : StructureClass.{u,v,w} L) : L.Theory :=
  {φ | φ.IsUniversal ∧ ∀ M : ClassModel K, @Language.Sentence.Realize L M.Carrier M.structureOn φ}

instance universalTheory_isUniversal (K : StructureClass.{u,v,w} L) :
    (universalTheory K).IsUniversal := ⟨by intro φ h; exact h.1⟩

theorem classModel_models_universal {K : StructureClass.{u,v,w} L} (M : ClassModel K) :
    @Language.Theory.Model L M.Carrier M.structureOn (universalTheory K) := by
  let := M.structureOn
  exact ⟨fun _ h => h.2 M⟩

theorem finiteTrace_realized {K : StructureClass.{u,v,w} L}
    {V : Type (max u v w)} [Nonempty V] [L.Structure V] [V ⊨ universalTheory K]
    (φ : L.Formula V) (hq : QuantifierFree φ) (h : φ.Realize id) :
    ∃ (M : ClassModel K) (a : V → M.Carrier), @Language.Formula.Realize L M.Carrier M.structureOn V φ a := by
  by_contra! absent
  have member : forbidCondition φ ∈ universalTheory K := by
    refine ⟨forbidCondition_universal hq,?_⟩
    intro M
    let := M.structureOn
    let := M.nonempty
    exact (forbidCondition_realize φ M.Carrier).mpr (absent M)
  have sentence := (universalTheory K).realize_sentence_of_mem (M := V) member
  exact ((forbidCondition_realize φ V).mp sentence id) h

abbrev AtomicObservation (L : Language) (V : Type*) := {φ : L.Formula V // φ.IsAtomic}

theorem model_embeds_ultraproduct {K : StructureClass.{u,v,w} L}
    (V : Type (max u v w)) [Nonempty V] [L.Structure V] [V ⊨ universalTheory K] :
    ∃ (M : Finset (AtomicObservation L V) → ClassModel K),
      let ι := Finset (AtomicObservation L V)
      let F := Ultrafilter.of (atTop : Filter ι)
      letI : ∀ i, L.Structure (M i).Carrier := fun i => (M i).structureOn
      Nonempty (V ↪[L] (F : Filter ι).Product (fun i => (M i).Carrier)) := by
  let ι := Finset (AtomicObservation L V)
  let F := Ultrafilter.of (atTop : Filter ι)
  let obs (s : ι) : List (L.Formula V) := s.toList.map Subtype.val
  have obsQF (s : ι) : ∀ φ ∈ obs s, QuantifierFree φ := by
    intro φ h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    have aq {ψ : L.Formula V} (hψ : ψ.IsAtomic) : QuantifierFree ψ := by
      cases hψ <;> exact trivial
    exact aq x.property
  have existsM (s : ι) := finiteTrace_realized (K := K) (parameterCondition id (obs s))
    (parameterCondition_qf id (obs s) (obsQF s)) (parameterCondition_self id (obs s))
  choose M a ha using existsM
  refine ⟨M,?_⟩
  let : ∀ s, L.Structure (M s).Carrier := fun s => (M s).structureOn
  let : ∀ s, Nonempty (M s).Carrier := fun s => (M s).nonempty
  refine ⟨atomEmbedding F a ?_⟩
  intro φ hat
  have ev : ∀ᶠ i in (F : Filter ι), ({⟨φ,hat⟩} : ι) ≤ i :=
    (Ultrafilter.of_le (atTop : Filter ι)) (eventually_ge_atTop _)
  filter_upwards [ev] with i hi
  apply (parameterCondition_realize id (a i) (obs i)).mp (ha i)
  exact List.mem_map.mpr ⟨⟨φ,hat⟩,Finset.mem_toList.mpr (hi (Finset.mem_singleton_self _)),rfl⟩

theorem universalTheory_characterizes (K : StructureClass.{u,v,w} L)
    (substructures : ∀ (V W : Type (max u v w)) [Nonempty V] [L.Structure V] [L.Structure W],
      K W (inferInstance : L.Structure W) → (V ↪[L] W) → K V (inferInstance : L.Structure V))
    (ultraproducts : ∀ (ι : Type (max u v w)) (M : ι → ClassModel K) (F : Ultrafilter ι),
      letI : ∀ i, L.Structure (M i).Carrier := fun i => (M i).structureOn
      K ((F : Filter ι).Product (fun i => (M i).Carrier)) inferInstance)
    (V : Type (max u v w)) [Nonempty V] [L.Structure V] :
    V ⊨ universalTheory K ↔ K V (inferInstance : L.Structure V) := by
  constructor
  · intro h
    let := h
    obtain ⟨M,⟨e⟩⟩ := model_embeds_ultraproduct (K := K) V
    let : ∀ i, L.Structure (M i).Carrier := fun i => (M i).structureOn
    exact substructures V _ (ultraproducts _ M _) e
  · intro h
    exact classModel_models_universal ⟨V,inferInstance,inferInstance,h⟩

end CompactLascar
