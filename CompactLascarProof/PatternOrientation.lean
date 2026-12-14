module

public import CompactLascarProof.PatternEmbedding

@[expose] public section


/-! The order on vertices only selects an orientation of double edges.
Reorienting a double edge preserves its endpoints and its source set. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V : Type*} (Y : V → Prop) (lt' : V → V → Prop)

def orientEdge (p : V × V) : V × V :=
  if Y p.2 ∧ ¬ lt' p.1 p.2 then p.swap else p

theorem orientEdge_cases (p : V × V) :
    orientEdge Y lt' p = p ∨ orientEdge Y lt' p = p.swap := by
  unfold orientEdge
  split <;> simp

theorem onEdge_orientEdge (p : V × V) (x : V) :
    OnEdge (orientEdge Y lt' p) x ↔ OnEdge p x := by
  rcases orientEdge_cases Y lt' p with h | h
  · rw [h]
  · rw [h]
    exact or_comm

def orientPattern (P : Edges V) : Edges V := P.image (orientEdge Y lt')

theorem vertex_orientPattern (P : Edges V) (x : V) :
    Vertex (orientPattern Y lt' P) x ↔ Vertex P x := by
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q,hq,(onEdge_orientEdge Y lt' q x).mp hx⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨_,Finset.mem_image_of_mem _ hp,(onEdge_orientEdge Y lt' p x).mpr hx⟩

theorem touch_orientEdge (p q : V × V) :
    Touch Y (orientEdge Y lt' p) (orientEdge Y lt' q) ↔ Touch Y p q := by
  simp only [Touch,onEdge_orientEdge]

theorem Connected.orientPattern {P : Edges V} (h : Connected Y P) :
    Connected Y (orientPattern Y lt' P) := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp⟩ := h.1
    exact ⟨_,Finset.mem_image_of_mem _ hp⟩
  · intro color same a ha b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact h.2 (color ∘ orientEdge Y lt')
      (fun x hx y hy ht => same _ (Finset.mem_image_of_mem _ hx)
        _ (Finset.mem_image_of_mem _ hy) ((touch_orientEdge Y lt' x y).mpr ht)) p hp q hq

theorem mem_orientPattern {P : Edges V} {p : V × V} :
    p ∈ orientPattern Y lt' P ↔ ∃ q ∈ P, orientEdge Y lt' q = p :=
  Finset.mem_image

theorem card_orientPattern {P : Edges V} (inj : Set.InjOn (orientEdge Y lt') (P : Set (V × V))) :
    (orientPattern Y lt' P).card = P.card :=
  Finset.card_image_of_injOn inj

theorem orientPattern_subset {P Q : Edges V} (h : P ⊆ Q) :
    orientPattern Y lt' P ⊆ orientPattern Y lt' Q :=
  Finset.image_subset_image h

variable [baseOrder : LinearOrder V]

theorem Legal.orientEdge_injOn {Z : V → Prop} {F : Relation V} {P : Edges V}
    (h : Legal Z F Y P) : Set.InjOn (orientEdge Y lt') (P : Set (V × V)) := by
  intro a ha b hb eq
  have noSwap (sw : a = b.swap) : False := by
    obtain ⟨_,_,_,ya,_,_,la⟩ := h a ha
    obtain ⟨_,_,_,yb,_,_,lb⟩ := h b hb
    have ar : a.2 = b.1 := congrArg Prod.snd sw
    have br : b.2 = a.1 := (congrArg Prod.fst sw).symm
    have l := la (ar.symm ▸ yb)
    have r := lb (br.symm ▸ ya)
    rw [ar,← br] at l
    exact (lt_asymm l) r
  rcases orientEdge_cases Y lt' a with aa | aa <;>
    rcases orientEdge_cases Y lt' b with bb | bb <;> rw [aa,bb] at eq
  · exact eq
  · exact (noSwap eq).elim
  · exact (noSwap (by simpa using congrArg Prod.swap eq)).elim
  · simpa using congrArg Prod.swap eq

theorem Legal.reorient {Z : V → Prop} {F : Relation V} {P : Edges V}
    (h : Legal Z F Y P) (order : LinearOrder V) :
    @Legal V order Z F Y (orientPattern Y order.lt P) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := (mem_orientPattern Y order.lt).mp hp
  obtain ⟨z₁,z₂,ne,y₁,f₁,rev,_⟩ := h q hq
  unfold orientEdge
  split
  · next hs =>
    have y₂ := hs.1
    refine ⟨z₂,z₁,ne.symm,y₂,rev.mp y₂,iff_of_true y₁ f₁,?_⟩
    intro _
    let := order
    exact (lt_or_gt_of_ne ne).resolve_left hs.2
  · next hs =>
    exact ⟨z₁,z₂,ne,y₁,f₁,rev,fun y₂ =>
      Classical.byContradiction (fun hn => hs ⟨y₂,hn⟩)⟩

variable {H : Type*} [Group H] [MetricSpace H]
variable [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H]

omit [LinearOrder V] in
theorem error_swap (d : Data V H) (v : V → H) (p : V × V)
    (rev : d.U p.2 p.1 = (d.U p.1 p.2)⁻¹) :
    d.error v p.swap = d.error v p := by
  have hr : ratio v p.2 p.1 = (ratio v p.1 p.2)⁻¹ := by simp [ratio]
  change dist (ratio v p.2 p.1) (d.U p.2 p.1) = d.error v p
  rw [hr,rev,dist_inv_inv]
  rfl

theorem Data.Good.of_orientPattern (d : Data V H) (lt' : V → V → Prop)
    {Z : V → Prop} {F : Relation V} {P : Edges V} {v : V → H}
    (legal : Legal Z F d.X P) (norm : Normal Z d.U)
    (h : d.Good (orientPattern d.X lt' P) v) : d.Good P v := by
  induction P using Finset.strongInductionOn generalizing v with
  | _ P ih =>
    have inj := Legal.orientEdge_injOn d.X lt' legal
    have card : (orientPattern d.X lt' P).card = P.card := card_orientPattern d.X lt' inj
    rw [Data.Good] at h ⊢
    obtain ⟨he, hb, hs⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have h₀ := he _ ((mem_orientPattern d.X lt').mpr ⟨p,hp,rfl⟩)
      rw [card] at h₀
      obtain ⟨z₁,z₂,_,y₁,_,_,_⟩ := legal p hp
      unfold orientEdge at h₀
      split at h₀
      · next hy =>
        rw [error_swap d v p (norm.2 _ _ z₁ z₂)] at h₀
        simpa [cost,hy.1,y₁] using h₀
      · exact h₀
    · intro x hx y hy
      exact hb x ⟨hx.1,(vertex_orientPattern d.X lt' P x).mpr hx.2⟩
        y ⟨hy.1,(vertex_orientPattern d.X lt' P y).mpr hy.2⟩
    · intro Q hQ hc
      have sub := Finset.ssubset_iff_subset_ne.mp hQ
      have legalQ : Legal Z F d.X Q := fun p hp => legal p (sub.1 hp)
      have cardQ : (orientPattern d.X lt' Q).card = Q.card :=
        card_orientPattern d.X lt' (Legal.orientEdge_injOn d.X lt' legalQ)
      have proper : orientPattern d.X lt' Q ⊂ orientPattern d.X lt' P := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨orientPattern_subset d.X lt' sub.1,?_⟩
        intro eq
        exact (Finset.card_lt_card hQ).ne (cardQ.symm.trans ((congrArg Finset.card eq).trans card))
      obtain ⟨u,hu,near⟩ := hs _ proper (Connected.orientPattern d.X lt' hc)
      exact ⟨u,ih Q hQ legalQ hu,fun x hx => by
        have hn := near x ((vertex_orientPattern d.X lt' Q x).mpr hx)
        simpa only [card] using hn⟩

theorem Rule.changeOrder {m : Scale} {Z : V → Prop} {F : Relation V} {U A : Table V H}
    (order : LinearOrder V) (norm : Normal Z U) (r : @Rule V H order _ _ m Z F U A) :
    @Rule V H baseOrder _ _ m Z F U A := by
  refine @Rule.mk V H baseOrder _ _ m Z F U A r.pair ?_
  intro Y P legal conn
  obtain ⟨v,hv,hn⟩ := r.patterns Y _ (@Legal.reorient V Y baseOrder Z F P legal order) (Connected.orientPattern Y order.lt conn)
  exact ⟨v,@Data.Good.of_orientPattern V baseOrder H _ _ _ _ (testData m Y U A) order.lt Z F P v legal norm hv,fun x hx y hy =>
    hn _ ((vertex_orientPattern Y order.lt P x).mpr hx) _
      ((vertex_orientPattern Y order.lt P y).mpr hy)⟩

end CompactLascar
