module

public import CompactLascarProof.PatternEmbedding

@[expose] public section


/-! Pullback of admissibility to a smaller ordered domain. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V W H : Type*} [Group H] [MetricSpace H]
variable (e : V ↪ W)

def pullTable (U : Table W H) : Table V H := fun x y => U (e x) (e y)

def Data.pull (d : Data W H) : Data V H :=
  ⟨d.m, d.X ∘ e, pullTable e d.U, pullTable e d.A⟩

theorem Data.Good.pull {d : Data W H} {P : Edges V} {v : W → H}
    (h : d.Good (mapPattern e P) v) : (d.pull e).Good P (v ∘ e) := by
  induction P using Finset.strongInductionOn generalizing v with
  | _ P ih =>
    rw [Data.Good] at h ⊢
    obtain ⟨he, hb, hs⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hh := he _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
      rw [Finset.card_map] at hh
      exact hh
    · intro x hx y hy
      exact hb _ ⟨hx.1,(vertex_map e P x).mpr hx.2⟩
        _ ⟨hy.1,(vertex_map e P y).mpr hy.2⟩
    · intro Q hQ hc
      obtain ⟨u,hu,hd⟩ := hs _ (Finset.map_ssubset_map.mpr hQ) ((connected_map e).mpr hc)
      refine ⟨u ∘ e, ih Q hQ hu, ?_⟩
      intro x hx
      have hh := hd _ ((vertex_map e Q x).mpr hx)
      rw [Finset.card_map] at hh
      exact hh

theorem Data.Near.pull {d : Data W H} {P : Edges V} {v : W → H} {A : Table W H}
    (h : d.Near (mapPattern e P) v A) : (d.pull e).Near P (v ∘ e) (pullTable e A) :=
  fun x hx y hy => h _ ((vertex_map e P x).mpr hx) _ ((vertex_map e P y).mpr hy)

variable [LinearOrder V] [LinearOrder W]

def pullRelation (F : Relation W) : Relation V := fun x y => F (e x) (e y)

theorem Rule.pull {m : Scale} {Z : W → Prop} {F : Relation W} {U A : Table W H}
    (r : Rule m Z F U A) (order : ∀ x y, x < y ↔ e x < e y)
    (domain : ∀ x, Z (e x)) :
    Rule m whole (pullRelation e F) (pullTable e U) (pullTable e A) := by
  refine ⟨fun x y _ _ ne => r.pair _ _ (domain x) (domain y) (fun h => ne (e.injective h)),?_⟩
  intro Y P hP hc
  let Y' (z : W) := ∃ x, e x = z ∧ Y x
  have yy (x : V) : Y' (e x) ↔ Y x := by
    constructor
    · rintro ⟨y,hy,hY⟩
      rwa [e.injective hy] at hY
    · exact fun hx => ⟨x,rfl,hx⟩
  have conn := (connected_map e (Y := Y')).mpr
    (hc.change fun x _ => (yy x).symm)
  have legal : Legal Z F Y' (mapPattern e P) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨_,_,ne,hY,hF,hr,hlt⟩ := hP q hq
    exact ⟨domain _,domain _,fun h => ne (e.injective h),(yy _).mpr hY,hF,(yy _).trans hr,
      fun h => (order _ _).mp (hlt ((yy _).mp h))⟩
  obtain ⟨v,hv,hn⟩ := r.patterns Y' _ legal conn
  refine ⟨v ∘ e, ?_, ?_⟩
  · exact transferGood (hv.pull e) (fun x _ => yy x)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  · exact hn.pull e

theorem Valid.pull {M : Mesh} {Z : W → Prop} {F : Links W}
    {U : Labels W H} {t : W → H}
    (v : Valid M Z F U t) (order : ∀ x y, x < y ↔ e x < e y)
    (domain : ∀ x, Z (e x)) :
    Valid M whole (fun n => pullRelation e (F n)) (fun n => pullTable e (U n)) (t ∘ e) where
  norm n := ⟨fun x _ => (v.norm n).1 _ (domain x),
    fun x y _ _ => (v.norm n).2 _ _ (domain x) (domain y)⟩
  rules n := (v.rules n).pull e order domain
  approx n x y _ _ := v.approx n _ _ (domain x) (domain y)

variable {M : Mesh} {G I : Type*} {C : I → Type*} [Group G]
variable [∀ i, Group (C i)] [∀ i, MetricSpace (C i)]
variable {g : FamilyNets M C} {π : Maps G C}
variable {Z : W → Prop} {f : Functions W} {U : Many W C} {t : W → G}

theorem Diagram.pull (d : Diagram g π Z f U t)
    (order : ∀ x y, x < y ↔ e x < e y) (domain : ∀ x, Z (e x))
    (j : Functions V) (comm : ∀ n i x, e (j n i x) = f n i (e x)) :
    Diagram g π whole j (fun i n => pullTable e (U i n)) (t ∘ e) where
  valid i := ((d.valid i).pull e order domain).restrictDomain (fun _ hx => hx)
    (fun n x y _ _ _ => by
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨k,e.injective ((comm n k x).trans hk)⟩
      · rintro ⟨k,hk⟩
        exact ⟨k,(comm n k x).symm.trans (congrArg e hk)⟩)
  mem i n x y _ _ := d.mem i n _ _ (domain x) (domain y)

def resetOnSubtype (D : W → Prop) (f : Functions W) : Functions {x // D x} :=
  fun n j x => ⟨resetFunctions D f n j x.val,resetFunctions_closed D f n j x.val x.property⟩

/-- The reset diagram on the actual subtype of the domain. -/
theorem Diagram.onSubtype (d : Diagram g π Z f U t) (D : W → Prop)
    (incl : ∀ x, D x → Z x) :
    Diagram g π whole (resetOnSubtype D f)
      (fun i n x y => U i n x.val y.val) (fun x => t x.val) := by
  let sub : {x // D x} ↪ W := ⟨Subtype.val,Subtype.val_injective⟩
  exact (d.restrictDomain incl).pull sub (fun _ _ => Iff.rfl)
    (fun x => x.property) _ (fun _ _ _ => rfl)

end CompactLascar
