import Weights
import Split
namespace Weiss
open Finset

def rhs (f : Region → ℕ) (S : Region) : ℕ :=
  ∑ T ∈ parts S, f T * weight (S \ T)

lemma recurrence (S : Region) (a : (0 : V) ∈ S) :
    rhs (fun U => (inside weissExample U).ncard) S = weight S := by
  have h := partition weissExample S a
  simp only [weight_eq] at h
  exact h.symm

lemma solve (f : Region → ℕ) (h : ∀ S ∈ parts univ, rhs f S = weight S)
    (S : Region) (a : (0 : V) ∈ S) : f S = (inside weissExample S).ncard := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have m : S ∈ parts S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,a⟩
    have v := h S (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),a⟩)
    have u := recurrence S a
    unfold rhs at u v
    rw [← add_sum_erase _ _ m,sdiff_self,show weight ⊥ = 1 from emptyWeight,mul_one] at v u
    have e : (∑ T ∈ (parts S).erase S, f T * weight (S \ T)) =
        ∑ T ∈ (parts S).erase S, (inside weissExample T).ncard * weight (S \ T) := by
      apply sum_congr rfl
      intro T t
      obtain ⟨ne,k⟩ := mem_erase.mp t
      obtain ⟨q,b⟩ := mem_filter.mp k
      rw [ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp q,ne⟩) b]
    rw [e] at v
    exact Nat.add_right_cancel (v.trans u.symm)

lemma conclude (f : Region → ℕ) (h : ∀ S ∈ parts univ, rhs f S = weight S) :
    (weissConnectedSpanning weissExample).ncard = f univ := by
  rw [← allConnected,← solve f h _ (mem_univ _)]
end Weiss
