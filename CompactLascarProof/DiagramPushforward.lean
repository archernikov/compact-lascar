module

public import CompactLascarProof.DiagramPullback
public import Mathlib.Data.Finset.Preimage

@[expose] public section


/-! Extend a diagram on a subtype by ignored data off its domain. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W H : Type*} (e : V ↪ W)

def unmapPattern (Q : Edges W) : Edges V :=
  Q.preimage (edgeEmbedding e) (edgeEmbedding e).injective.injOn

theorem map_unmapPattern (Q : Edges W)
    (h : ∀ q ∈ Q, q ∈ Set.range (edgeEmbedding e)) :
    mapPattern e (unmapPattern e Q) = Q := by
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_preimage.mp hp
  · intro hq
    obtain ⟨p,rfl⟩ := h q hq
    exact Finset.mem_map.mpr ⟨p,Finset.mem_preimage.mpr hq,rfl⟩

def extendPoint [Group H] (v : V → H) (x : W) : H :=
  if h : ∃ y, e y = x then v h.choose else 1

theorem extendPoint_apply [Group H] (v : V → H) (x : V) :
    extendPoint e v (e x) = v x := by
  have h : ∃ y, e y = e x := ⟨x,rfl⟩
  unfold extendPoint
  rw [dite_eq_left h,e.injective h.choose_spec]

variable [Group H] [MetricSpace H]

theorem Data.Good.push {d : Data W H} {P : Edges V} {v : V → H}
    (h : (d.pull e).Good P v) : d.Good (mapPattern e P) (extendPoint e v) := by
  induction P using Finset.strongInductionOn generalizing v with
  | _ P ih =>
    rw [Data.Good] at h ⊢
    obtain ⟨he,hb,hs⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      rw [show edgeEmbedding e q = (e q.1,e q.2) from rfl]
      have hq' := he q hq
      simpa only [Data.error,ratio,pullTable,Data.pull,Function.comp_apply,cost,
        extendPoint_apply,Finset.card_map] using! hq'
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := vertex_map_hasPreimage e hx.2
      obtain ⟨b,hb',rfl⟩ := vertex_map_hasPreimage e hy.2
      simpa only [ratio,extendPoint_apply,Data.pull,pullTable] using hb a ⟨hx.1,ha⟩ b ⟨hy.1,hb'⟩
    · intro Q hQ hc
      have eq : mapPattern e (unmapPattern e Q) = Q := map_unmapPattern e Q (by
        intro q hq
        obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp (hQ.le hq)
        exact ⟨p,rfl⟩)
      rw [← eq] at hQ hc ⊢
      have sub := Finset.map_ssubset_map.mp hQ
      obtain ⟨u,hu,near⟩ := hs _ sub ((connected_map e).mp hc)
      refine ⟨extendPoint e u,ih _ sub hu,?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := vertex_map_hasPreimage e hx
      simpa only [extendPoint_apply,Finset.card_map,Data.pull] using near y hy

theorem Data.Near.push {d : Data W H} {P : Edges V} {v : V → H} {A : Table W H}
    (h : (d.pull e).Near P v (pullTable e A)) :
    d.Near (mapPattern e P) (extendPoint e v) A := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := vertex_map_hasPreimage e hx
  obtain ⟨b,hb,rfl⟩ := vertex_map_hasPreimage e hy
  simpa only [ratio,extendPoint_apply,pullTable,Data.pull] using h a ha b hb

variable [LinearOrder V] [LinearOrder W]

theorem Rule.push {m : Scale} {Z : W → Prop} {F : Relation W} {U A : Table W H}
    (r : Rule m whole (pullRelation e F) (pullTable e U) (pullTable e A))
    (order : ∀ x y, x < y ↔ e x < e y) (domain : ∀ x, Z x ↔ x ∈ Set.range e) :
    Rule m Z F U A := by
  refine ⟨?_,?_⟩
  · intro x y hx hy ne
    obtain ⟨a,rfl⟩ := (domain x).mp hx
    obtain ⟨b,rfl⟩ := (domain y).mp hy
    exact r.pair a b trivial trivial (fun eq => ne (congrArg e eq))
  · intro Y P legal conn
    have map_eq : mapPattern e (unmapPattern e P) = P := by
      apply map_unmapPattern
      intro p hp
      have h := legal p hp
      obtain ⟨a,ha⟩ := (domain p.1).mp h.1
      obtain ⟨b,hb⟩ := (domain p.2).mp h.2.1
      exact ⟨(a,b),Prod.ext ha hb⟩
    have pull_legal : Legal whole (pullRelation e F) (Y ∘ e) (unmapPattern e P) := by
      intro p hp
      have hm : edgeEmbedding e p ∈ P := Finset.mem_preimage.mp hp
      obtain ⟨_,_,ne,hy,hf,rev,lt⟩ := legal _ hm
      exact ⟨trivial,trivial,fun eq => ne (congrArg e eq),hy,hf,rev,fun b => (order _ _).mpr (lt b)⟩
    rw [← map_eq] at conn ⊢
    obtain ⟨v,hv,hn⟩ := r.patterns _ _ pull_legal ((connected_map e).mp conn)
    exact ⟨extendPoint e v,Data.Good.push e hv,Data.Near.push e hn⟩

theorem Valid.push {M : Mesh} {Z : W → Prop} {F : Links W} {U : Labels W H} {t : W → H}
    (v : Valid M whole (fun n => pullRelation e (F n)) (fun n => pullTable e (U n)) (t ∘ e))
    (order : ∀ x y, x < y ↔ e x < e y) (domain : ∀ x, Z x ↔ x ∈ Set.range e) :
    Valid M Z F U t where
  norm n := by
    constructor
    · intro x hx
      obtain ⟨a,rfl⟩ := (domain x).mp hx
      exact (v.norm n).1 a trivial
    · intro x y hx hy
      obtain ⟨a,rfl⟩ := (domain x).mp hx
      obtain ⟨b,rfl⟩ := (domain y).mp hy
      exact (v.norm n).2 a b trivial trivial
  rules n := Rule.push e (v.rules n) order domain
  approx n x y hx hy := by
    obtain ⟨a,rfl⟩ := (domain x).mp hx
    obtain ⟨b,rfl⟩ := (domain y).mp hy
    exact v.approx n a b trivial trivial

end CompactLascar
