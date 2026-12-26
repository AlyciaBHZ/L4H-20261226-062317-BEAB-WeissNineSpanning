import Target
import Mathlib
namespace Weiss
open SimpleGraph Finset
abbrev V := Fin 9
abbrev Graph := SimpleGraph V
abbrev Region := Finset V

def cut (G : Graph) (S : Region) : Graph where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def inside (G : Graph) (S : Region) : Set Graph :=
  {H | H ≤ cut G S ∧ ∀ x ∈ S, H.Reachable 0 x}

def block (G : Graph) (S T : Region) : Set Graph :=
  {H | H ≤ cut G S ∧ ∀ x, H.Reachable 0 x ↔ x ∈ T}

lemma reachStay {H : Graph} {S : Region} (a : (0 : V) ∈ S)
    (b : ∀ x y, H.Adj x y → x ∈ S → y ∈ S) {z : V} (r : H.Reachable 0 z) :
    z ∈ S ∧ (cut H S).Reachable 0 z := by
  have go {x y : V} (w : H.Walk x y) (h : x ∈ S) :
      y ∈ S ∧ (cut H S).Reachable x y := by
    induction w with
    | nil => exact ⟨h,.rfl⟩
    | cons e _ ih =>
      have p := b _ _ e h
      exact ⟨(ih p).1,(SimpleGraph.Adj.reachable (G:=cut H S) ⟨e,h,p⟩).trans (ih p).2⟩
  exact r.elim fun w => go w a

lemma separate {G : Graph} {S T : Region} (a : (0 : V) ∈ T)
    {H : Graph} (h : H ∈ block G S T) :
    cut H T ∈ inside G T ∧ cut H (S \ T) ∈ weissSpanning (cut G (S \ T)) ∧
      cut H T ⊔ cut H (S \ T) = H := by
  have localize (R : Region) : cut H R ≤ cut G R :=
    fun _ _ e => ⟨(h.1 e.1).1,e.2⟩
  have stay (x y : V) (e : H.Adj x y) (m : x ∈ T) : y ∈ T :=
    (h.2 y).mp (((h.2 x).mpr m).trans e.reachable)
  refine ⟨⟨localize T,fun x m => (reachStay a stay ((h.2 x).mpr m)).2⟩,localize _,?_⟩
  apply le_antisymm
  · intro x y e
    exact e.elim (fun t => t.1) (fun t => t.1)
  · intro x y e
    by_cases m : x ∈ T
    · exact Or.inl ⟨e,m,stay x y e m⟩
    · have p := h.1 e
      exact Or.inr ⟨e,mem_sdiff.mpr ⟨p.2.1,m⟩,mem_sdiff.mpr ⟨p.2.2,mt (stay y x e.symm) m⟩⟩

lemma assemble {G : Graph} {S T : Region} (a : (0 : V) ∈ T) (u : T ⊆ S)
    {H K : Graph} (h : H ∈ inside G T) (k : K ∈ weissSpanning (cut G (S \ T))) :
    H ⊔ K ∈ block G S T ∧ cut (H ⊔ K) T = H ∧ cut (H ⊔ K) (S \ T) = K := by
  have stay (x y : V) (e : (H ⊔ K).Adj x y) (m : x ∈ T) : y ∈ T := by
    rcases e with f|f
    · exact (h.1 f).2.2
    · exact ((mem_sdiff.mp (k f).2.1).2 m).elim
  refine ⟨⟨?_,fun x => ⟨fun r => (reachStay a stay r).1,fun m => (h.2 x m).mono le_sup_left⟩⟩,?_,?_⟩
  · intro x y e
    rcases e with f|f
    · exact ⟨(h.1 f).1,u (h.1 f).2.1,u (h.1 f).2.2⟩
    · exact ⟨(k f).1,(mem_sdiff.mp (k f).2.1).1,(mem_sdiff.mp (k f).2.2).1⟩
  · apply le_antisymm
    · intro x y e
      exact e.1.elim id (fun f => ((mem_sdiff.mp (k f).2.1).2 e.2.1).elim)
    · exact fun _ _ e => ⟨Or.inl e,(h.1 e).2⟩
  · apply le_antisymm
    · intro x y e
      exact e.1.elim (fun f => ((mem_sdiff.mp e.2.1).2 (h.1 f).2.1).elim) id
    · exact fun _ _ e => ⟨Or.inr e,(k e).2⟩
end Weiss
