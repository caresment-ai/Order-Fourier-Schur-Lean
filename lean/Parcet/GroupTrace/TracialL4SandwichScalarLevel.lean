import Parcet.Recovery.SchattenSandwichScalarLevel
import Parcet.GroupTrace.TracialL4SandwichTopology

/-!
# The scalar level of the completed tracial sandwich family

The sandwich norm at level one agrees exactly with the completed L4
norm. The proof uses the genuine scalar S8 identity and the two already
proved norm comparisons, with no extra normalization or dimension factor.
-/

noncomputable section

namespace Parcet.GroupTrace

open Parcet.Recovery

variable {G : Type*} [Group G] [DecidableEq G]

/-- At the scalar matrix level the sandwich carrier has the exact L4 norm. -/
theorem representedTracialL4SandwichNorm_finOne
    (x : representedTracialL4Completion (G := G) (ι := Fin 1)) :
    representedTracialL4SandwichNorm (G := G) (ι := Fin 1) x = ‖x‖ := by
  apply le_antisymm (representedTracialL4SandwichNorm_le_norm x)
  simpa only [schattenEight_one_finOne, one_pow, one_mul] using
    representedTracialL4_norm_le_sandwichNorm x

end Parcet.GroupTrace
