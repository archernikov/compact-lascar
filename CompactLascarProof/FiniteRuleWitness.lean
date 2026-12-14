module

public import CompactLascarProof.DiagramPushforward

@[expose] public section


/-! Local verification of pair and pattern rules. Each test can be
checked in a finite subdiagram, with no bound on the size of the
ambient structure. -/
noncomputable section
open scoped Classical
namespace CompactLascar

variable {V H : Type*} [LinearOrder V] [Group H] [MetricSpace H]

def finiteVertexEmbedding (D : Finset V) : (↥D) ↪ V :=
  ⟨Subtype.val,Subtype.val_injective⟩

omit [LinearOrder V] in
theorem finiteVertexEmbedding_range (D : Finset V) (x : V) :
    x ∈ D ↔ x ∈ Set.range (finiteVertexEmbedding D) :=
  ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,fun ⟨y,hy⟩ => hy ▸ y.property⟩

def patternVertices (P : Edges V) : Finset V :=
  P.image Prod.fst ∪ P.image Prod.snd

theorem mem_patternVertices {P : Edges V} {x : V} (hx : Vertex P x) :
    x ∈ patternVertices P := by
  obtain ⟨p,hp,rfl | rfl⟩ := hx
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)

theorem Rule.of_finite_restrictions {m : Scale} {F : Relation V} {U A : Table V H}
    (h : ∀ D : Finset V, Rule m whole (pullRelation (finiteVertexEmbedding D) F)
      (pullTable (finiteVertexEmbedding D) U) (pullTable (finiteVertexEmbedding D) A)) :
    Rule m whole F U A := by
  have localRule (D : Finset V) : Rule m (fun x => x ∈ D) F U A :=
    Rule.push (finiteVertexEmbedding D) (h D) (fun _ _ => Iff.rfl)
      (finiteVertexEmbedding_range D)
  refine ⟨?_,?_⟩
  · intro x y _ _ ne
    exact (localRule {x,y}).pair x y (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ne
  · intro Y P legal conn
    apply (localRule (patternVertices P)).patterns Y P _ conn
    intro e he
    exact ⟨mem_patternVertices (fst_mem he),mem_patternVertices (snd_mem he),(legal e he).2.2⟩

omit [LinearOrder V] in
/-- A finite restriction of the proposed rule is witnessed in any
admissible diagram with the same observed labels and names. -/
theorem Rule.finite_witness {W : Type*} [LinearOrder W]
    {m : Scale} {D : Finset V} {F : Relation V} {U A : Table V H}
    {Z : W → Prop} {F' : Relation W} {U' A' : Table W H}
    [subOrder : LinearOrder (↥D)]
    (e : (↥D) ↪ W) (order : ∀ x y, @LT.lt (↥D) subOrder.toLT x y ↔ e x < e y)
    (r : Rule m Z F' U' A') (domain : ∀ x, Z (e x))
    (names : ∀ x y : ↥D, x ≠ y → (F' (e x) (e y) ↔ F x.val y.val))
    (labels : ∀ x y : ↥D, U x.val y.val = U' (e x) (e y))
    (next : ∀ x y : ↥D, A x.val y.val = A' (e x) (e y)) :
    @Rule (↥D) H subOrder _ _ m whole (pullRelation (finiteVertexEmbedding D) F)
      (pullTable (finiteVertexEmbedding D) U) (pullTable (finiteVertexEmbedding D) A) :=
  @Rule.transfer (↥D) H whole _ _ subOrder _ _ m _ _ _ _
    (@Rule.pull (↥D) W H _ _ e subOrder _ m Z F' U' A' r order domain)
    (fun x y _ _ ne => names x y ne)
    (fun x y _ _ => labels x y) (fun x y _ _ => next x y)

end CompactLascar
