import Target
import Mathlib
namespace Weiss
open SimpleGraph Finset
variable {n : ℕ}

def edges (l : List (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
  (l.map fun p => s(p.1,p.2)).toFinset

lemma relation (l : List (Fin n × Fin n)) (h : ∀ p ∈ l, p.1 ≠ p.2) :
    (SimpleGraph.fromRel (fun x y => (x,y) ∈ l)).edgeSet = (edges l : Set (Sym2 (Fin n))) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet,SimpleGraph.fromRel_adj,edges,mem_coe,
      List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨_,t|t⟩
      · exact ⟨(a,b),t,rfl⟩
      · exact ⟨(b,a),t,Sym2.eq_swap⟩
    · rintro ⟨⟨x,y⟩,t,z⟩
      have u : x ≠ y := h (x,y) t
      change s(x,y) = s(a,b) at z
      rcases Sym2.eq_iff.mp z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨u,Or.inl t⟩
      · exact ⟨Ne.symm u,Or.inr t⟩

lemma count (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) (h : G.edgeSet = ↑E) :
    (weissSpanning G).ncard = 2^E.card := by
  classical
  have w : weissSpanning G = (E.powerset.image fun F : Finset (Sym2 (Fin n)) => SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))) := by
    ext H
    simp only [weissSpanning,Set.mem_ofPred_eq,mem_coe,mem_image,mem_powerset]
    constructor
    · intro u
      refine ⟨H.edgeFinset,?_,?_⟩
      · intro x hx
        have t : x ∈ H.edgeSet := by simpa using hx
        exact show x ∈ (E : Set _) from h ▸ (edgeSet_subset_edgeSet.mpr u) t
      · simp
    · rintro ⟨F,b,rfl⟩
      rw [← edgeSet_subset_edgeSet,h,edgeSet_fromEdgeSet]
      exact fun _ hx => b hx.1
  rw [w,Set.ncard_coe_finset]
  have clean (F : Finset (Sym2 (Fin n))) (u : F ∈ E.powerset) :
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).edgeSet = F := by
    rw [edgeSet_fromEdgeSet]
    ext x
    refine ⟨fun hx => hx.1,fun hx => ⟨hx,?_⟩⟩
    apply G.edgeSet_subset_compl_diagSet
    rw [h]
    exact mem_powerset.mp u hx
  rw [card_image_of_injOn,card_powerset]
  intro F u K v e
  apply coe_injective
  change fromEdgeSet (F : Set (Sym2 (Fin n))) = fromEdgeSet (K : Set (Sym2 (Fin n))) at e
  rw [← clean F u,← clean K v,e]

lemma base : weissExample.edgeSet = (edges weissEdges : Set (Sym2 (Fin 9))) :=
  relation _ (by decide +kernel)

theorem total : (weissSpanning weissExample).ncard = 2^20 := by
  rw [count _ _ base,show (edges weissEdges).card = 20 by decide +kernel]
end Weiss
