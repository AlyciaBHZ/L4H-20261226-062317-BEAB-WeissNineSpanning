import Piece
import Total
namespace Weiss
open Finset SimpleGraph

def internal (S : Region) : List (V × V) :=
  weissEdges.filter fun p => decide (p.1 ∈ S ∧ p.2 ∈ S)

lemma restrict (S : Region) :
    cut weissExample S = SimpleGraph.fromRel (fun x y => (x,y) ∈ internal S) := by
  ext x y
  change weissExample.Adj x y ∧ x ∈ S ∧ y ∈ S ↔ _
  simp only [weissExample,SimpleGraph.fromRel_adj,internal,List.mem_filter,decide_eq_true_eq]
  tauto

def weight (S : Region) : ℕ := 2 ^ (internal S).length

lemma weight_eq (S : Region) : (weissSpanning (cut weissExample S)).ncard = weight S := by
  have nod : (weissEdges.map fun p => s(p.1,p.2)).Nodup := by decide +kernel
  have h : ∀ p ∈ internal S, p.1 ≠ p.2 := fun p hp =>
    (by decide +kernel : ∀ q ∈ weissEdges, q.1 ≠ q.2) p (List.mem_filter.mp hp).1
  rw [restrict,count _ _ (relation _ h)]
  have z : ((internal S).map fun p => s(p.1,p.2)).Nodup :=
    nod.sublist ((List.filter_sublist).map _)
  unfold edges weight
  rw [List.toFinset_card_of_nodup z,List.length_map]

lemma emptyWeight : weight ∅ = 1 := by decide +kernel

lemma allConnected : inside weissExample univ = weissConnectedSpanning weissExample := by
  have w : cut weissExample univ = weissExample := by
    ext i j
    change weissExample.Adj i j ∧ i ∈ univ ∧ j ∈ univ ↔ _
    simp
  ext H
  unfold inside weissConnectedSpanning
  simp only [Set.mem_ofPred_eq,w,mem_univ,forall_const]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h i => h.preconnected _ _⟩
  exact H.connected_iff_exists_forall_reachable.mpr ⟨0,h⟩
end Weiss
