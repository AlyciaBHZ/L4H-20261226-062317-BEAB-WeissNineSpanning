import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

def weissSpanning {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G}

def weissConnectedSpanning {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | H ≤ G ∧ H.Connected}

def weissEdges : List (Fin 9 × Fin 9) :=
  [(0,1),(1,2),(2,3),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),
     (6,7),(7,8),(8,6),(1,6),(4,6),(5,6),(0,7),(1,7),(3,7)]

def weissExample : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel (fun x y => (x, y) ∈ weissEdges)

def wishpool_target_prop : Prop :=
  (weissConnectedSpanning weissExample).ncard = 2 ^ 19 ∧
  (weissSpanning weissExample).ncard = 2 ^ 20
