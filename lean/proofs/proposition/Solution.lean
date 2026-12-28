import Target
import Estimate

theorem wishpool_solution : wishpool_target_prop :=
  fun ρ hρ _ => Erasure.lift_null Erasure.spin_null_nonneg ρ hρ
