module

public import CompactLascarProof.ElementaryGraphs
public import CompactLascarProof.QuantifierElimination

@[expose] public section


/-! In a theory with quantifier elimination, the map between two
embedded copies of a structure is partial elementary. -/
noncomputable section
open scoped Classical FirstOrder
open FirstOrder Language
namespace CompactLascar

universe u v w
variable {L : Language.{u,v}} {T : L.Theory} {V P : Type w}
variable [L.Structure V] [Nonempty V] [V ⊨ T] [L.Structure P]

def ElementaryGraph.ofEmbeddings (qe : QuantifierElimination.{u,v,w,0} T)
    (i j : P ↪[L] V) : ElementaryGraph L V where
  graph := Set.range (fun p => (i p,j p))
  functional := by
    rintro x y z ⟨p,hp⟩ ⟨q,hq⟩
    have eq := i.injective ((congrArg Prod.fst hp).trans (congrArg Prod.fst hq).symm)
    exact (congrArg Prod.snd hp).symm.trans ((congrArg j eq).trans (congrArg Prod.snd hq))
  leftUnique := by
    rintro x y z ⟨p,hp⟩ ⟨q,hq⟩
    have eq := j.injective ((congrArg Prod.snd hp).trans (congrArg Prod.snd hq).symm)
    exact (congrArg Prod.fst hp).symm.trans ((congrArg i eq).trans (congrArg Prod.fst hq))
  preserves := by
    intro α a b hab φ
    let S := φ.freeVarFinset
    let e := Fintype.equivFin S
    let ψ : L.Formula (Fin (Fintype.card S)) := Formula.relabel e (φ.restrictFreeVar id : L.Formula S)
    have pre (s : S) : ∃ p : P, (i p,j p) = (a s.val,b s.val) := hab s.val
    choose r hr using pre
    let p := r ∘ e.symm
    have ea : i ∘ p = (a ∘ (Subtype.val : S → α)) ∘ e.symm := by
      funext s
      exact congrArg Prod.fst (hr (e.symm s))
    have eb : j ∘ p = (b ∘ (Subtype.val : S → α)) ∘ e.symm := by
      funext s
      exact congrArg Prod.snd (hr (e.symm s))
    obtain ⟨θ,hθ,link⟩ := qe _ 0 ψ
    have qi := embedding_realize_qf i hθ p (default : Fin 0 → P)
    have qj := embedding_realize_qf j hθ p (default : Fin 0 → P)
    rw [show ⇑i ∘ (default : Fin 0 → P) = (default : Fin 0 → V) from Subsingleton.elim _ _] at qi
    rw [show ⇑j ∘ (default : Fin 0 → P) = (default : Fin 0 → V) from Subsingleton.elim _ _] at qj
    have truth : ψ.Realize (i ∘ p) ↔ ψ.Realize (j ∘ p) :=
      (link V _ default).symm.trans (qi.trans (qj.symm.trans (link V _ default)))
    rw [ea,eb] at truth
    have rel (c : α → V) :
        ψ.Realize ((c ∘ (Subtype.val : S → α)) ∘ e.symm) ↔ φ.Realize c := by
      rw [show ψ = Formula.relabel e (φ.restrictFreeVar id : L.Formula S) from rfl,
        Formula.realize_relabel]
      have eq : ((c ∘ (Subtype.val : S → α)) ∘ e.symm) ∘ e = c ∘ Subtype.val :=
        funext fun s => congrArg (c ∘ Subtype.val) (e.symm_apply_apply s)
      rw [eq]
      exact elementaryGraph_realize_restrict φ c
    exact (rel a).symm.trans (truth.trans (rel b))

end CompactLascar
