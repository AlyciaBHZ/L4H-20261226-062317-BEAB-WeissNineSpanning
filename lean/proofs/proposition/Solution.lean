import Target
import Values
open Weiss
theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_,total⟩
  rw [conclude values cert]
  decide +kernel
