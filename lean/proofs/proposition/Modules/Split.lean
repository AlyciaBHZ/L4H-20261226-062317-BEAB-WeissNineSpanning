import Piece
import Total
namespace Weiss
open SimpleGraph Finset

lemma product (G : Graph) (S T : Region) (a : (0 : V) ∈ T) (u : T ⊆ S) :
    (block G S T).ncard = (inside G T).ncard * (weissSpanning (cut G (S \ T))).ncard := by
  let f : Graph × Graph → Graph := fun v => v.1 ⊔ v.2
  let d := inside G T ×ˢ weissSpanning (cut G (S \ T))
  have eq : block G S T = f '' d := by
    ext H
    constructor
    · intro h
      obtain ⟨i,j,k⟩ := separate a h
      exact ⟨(_, _),⟨i,j⟩,k⟩
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      exact (assemble a u h.1 h.2).1
  have inj : Set.InjOn f d := by
    rintro ⟨x,y⟩ h ⟨z,w⟩ k e
    change x ⊔ y = z ⊔ w at e
    obtain ⟨_,b,c⟩ := assemble a u h.1 h.2
    obtain ⟨_,b',c'⟩ := assemble a u k.1 k.2
    change cut (x ⊔ y) T = x at b
    change cut (x ⊔ y) (S \ T) = y at c
    rw [e] at b c
    exact Prod.ext (b.symm.trans b') (c.symm.trans c')
  rw [eq,inj.ncard_image]
  exact Set.ncard_prod

def parts (S : Region) : Finset Region := S.powerset.filter (fun T => 0 ∈ T)

lemma partition (G : Graph) (S : Region) (a : (0 : V) ∈ S) :
    (weissSpanning (cut G S)).ncard =
      ∑ T ∈ parts S, (inside G T).ncard * (weissSpanning (cut G (S \ T))).ncard := by
  classical
  have eq : weissSpanning (cut G S) = ⋃ T ∈ (↑(parts S) : Set Region), block G S T := by
    ext H
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      let T := S.filter (fun x => H.Reachable 0 x)
      refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_filter.mpr ⟨a,.rfl⟩⟩,h,?_⟩
      intro x
      exact ⟨fun r => mem_filter.mpr ⟨(reachStay a (fun _ _ e _ => (h e).2.2) r).1,r⟩,
        fun t => (mem_filter.mp t).2⟩
    · rintro ⟨_,_,h⟩
      exact h.1
  have dis : (↑(parts S) : Set Region).PairwiseDisjoint (block G S) := by
    intro x _ y _ ne
    apply Set.disjoint_left.mpr
    intro H h k
    exact ne (Finset.ext fun i => (h.2 i).symm.trans (k.2 i))
  rw [eq,(parts S).finite_toSet.ncard_biUnion (fun _ _ => Set.toFinite _) dis,
    finsum_mem_coe_finset]
  apply sum_congr rfl
  intro T h
  exact product G S T (mem_filter.mp h).2 (mem_powerset.mp (mem_filter.mp h).1)
end Weiss
