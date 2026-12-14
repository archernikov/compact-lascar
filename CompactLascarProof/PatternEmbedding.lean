module

public import CompactLascarProof.DiagramRestriction

@[expose] public section


/-! Transport of finite edge patterns under an injective map of vertices. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W : Type*} (e : V ↪ W)

def edgeEmbedding : (V × V) ↪ (W × W) :=
  ⟨fun p => (e p.1, e p.2), fun _ _ h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))⟩

abbrev mapPattern (P : Edges V) : Edges W := P.map (edgeEmbedding e)

theorem onEdge_map (p : V × V) (x : V) :
    OnEdge (edgeEmbedding e p) (e x) ↔ OnEdge p x := by
  change (e x = e p.1 ∨ e x = e p.2) ↔ (x = p.1 ∨ x = p.2)
  simp only [e.injective.eq_iff]

theorem vertex_map (P : Edges V) (x : V) :
    Vertex (mapPattern e P) (e x) ↔ Vertex P x := by
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨q,hq,(onEdge_map e q x).mp hx⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨edgeEmbedding e p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,(onEdge_map e p x).mpr hx⟩

theorem vertex_map_hasPreimage {P : Edges V} {y : W}
    (hy : Vertex (mapPattern e P) y) : ∃ x, Vertex P x ∧ e x = y := by
  obtain ⟨p,hp,hy⟩ := hy
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  rcases hy with rfl | rfl
  · exact ⟨q.1,fst_mem hq,rfl⟩
  · exact ⟨q.2,snd_mem hq,rfl⟩

theorem touch_map {Y : W → Prop} {p q : V × V} :
    Touch Y (edgeEmbedding e p) (edgeEmbedding e q) ↔ Touch (fun x => Y (e x)) p q := by
  constructor
  · rintro ⟨y,hy,hp,hq⟩
    rcases hp with rfl | rfl
    · exact ⟨p.1,hy,Or.inl rfl,(onEdge_map e q p.1).mp hq⟩
    · exact ⟨p.2,hy,Or.inr rfl,(onEdge_map e q p.2).mp hq⟩
  · rintro ⟨x,hx,hp,hq⟩
    exact ⟨e x,hx,(onEdge_map e p x).mpr hp,(onEdge_map e q x).mpr hq⟩

theorem connected_map {Y : W → Prop} {P : Edges V} :
    Connected Y (mapPattern e P) ↔ Connected (fun x => Y (e x)) P := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · obtain ⟨p,hp⟩ := h.1
      obtain ⟨q,hq,_⟩ := Finset.mem_map.mp hp
      exact ⟨q,hq⟩
    · intro c hc p hp q hq
      let C (w : W × W) := ∃ v, edgeEmbedding e v = w ∧ c v
      have Ce (v : V × V) : C (edgeEmbedding e v) ↔ c v := by
        constructor
        · rintro ⟨u,he,hu⟩
          rwa [(edgeEmbedding e).injective he] at hu
        · exact fun hv => ⟨v,rfl,hv⟩
      have aux : ∀ a ∈ mapPattern e P, ∀ b ∈ mapPattern e P,
          Touch Y a b → (C a ↔ C b) := by
        intro a ha b hb hab
        obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hb
        exact (Ce a').trans ((hc a' ha' b' hb' ((touch_map e).mp hab)).trans (Ce b').symm)
      have h' := h.2 C aux _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
        _ (Finset.mem_map.mpr ⟨q,hq,rfl⟩)
      exact (Ce p).symm.trans (h'.trans (Ce q))
  · intro h
    refine ⟨?_,?_⟩
    · obtain ⟨p,hp⟩ := h.1
      exact ⟨edgeEmbedding e p,Finset.mem_map.mpr ⟨p,hp,rfl⟩⟩
    · intro c hc a ha b hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hb
      exact h.2 (fun v => c (edgeEmbedding e v))
        (fun v hv w hw ht => hc _ (Finset.mem_map.mpr ⟨v,hv,rfl⟩) _
          (Finset.mem_map.mpr ⟨w,hw,rfl⟩) ((touch_map e).mpr ht)) p hp q hq

end CompactLascar
