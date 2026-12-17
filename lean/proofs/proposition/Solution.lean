import Target
import Realization

theorem wishpool_solution : wishpool_target_prop := by
  intro F inst w hThree hCube hNe
  let _ : Field F := inst
  change Rps.realizes (((1 + 2 * w) / 3) • Rps.eigenvector w) ∧
    Rps.realizes (((1 + 2 * w ^ 2) / 3) • ![1, w ^ 2, w])
  constructor
  · exact Rps.realizes_eigenline w hCube hNe _
      (Rps.scale_ne_zero w (Rps.cube_root_relation hCube hNe) hThree)
  · have hCube2 : (w ^ 2) ^ 3 = 1 := by
      rw [show (w ^ 2) ^ 3 = (w ^ 3) ^ 2 by ring, hCube, one_pow]
    have hSquare : (w ^ 2) ^ 2 = w := by
      rw [show (w ^ 2) ^ 2 = w ^ 3 * w by ring, hCube, one_mul]
    have hNe2 : w ^ 2 ≠ 1 := by
      intro h
      apply hNe
      simpa [h] using hSquare.symm
    have h := Rps.realizes_eigenline (w ^ 2) hCube2 hNe2 _
      (Rps.scale_ne_zero (w ^ 2) (Rps.cube_root_relation hCube2 hNe2) hThree)
    simpa [Rps.eigenvector, hSquare] using h
