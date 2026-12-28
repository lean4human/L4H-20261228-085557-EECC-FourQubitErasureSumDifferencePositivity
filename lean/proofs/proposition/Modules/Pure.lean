import Target
import Mathlib.Analysis.InnerProductSpace.Positive

open Matrix
open scoped ComplexOrder
noncomputable section
namespace Erasure
abbrev State := FourQubitIndex → ℂ
def pureM (x : State) := vecMulVec x (star x)

theorem erase_sum {ι : Type*} [Fintype ι] (f : ι → FourQubitMatrix) (m : ℕ) :
    erasureSum m (∑ i, f i) = ∑ i, erasureSum m (f i) := by
  unfold erasureSum
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun S _ => ?_
  ext a b
  simp only [eraseSites, of_apply, Matrix.sum_apply]
  split
  · exact Finset.sum_comm
  simp

theorem lift_pure (h : ∀ x : State,
    (erasureSum 2 (pureM x) - erasureSum 1 (pureM x)).PosSemidef) :
    ∀ ρ : FourQubitMatrix, ρ.PosSemidef → (erasureSum 2 ρ - erasureSum 1 ρ).PosSemidef := by
  intro ρ hρ
  obtain ⟨n, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hρ
  rw [erase_sum, erase_sum, ← Finset.sum_sub_distrib]
  exact posSemidef_sum _ fun i _ => h (v i)

theorem pure_sum_hermitian (m : ℕ) (x : State) : (erasureSum m (pureM x)).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, erasureSum, Matrix.sum_apply, eraseSites, of_apply,
    star_sum, apply_ite (star : ℂ → ℂ), star_zero]
  have hab (S : Finset (Fin 4)) : (∀ i ∈ S, b i = a i) ↔ (∀ i ∈ S, a i = b i) :=
    forall_congr' fun _ => forall_congr' fun _ => eq_comm
  simp only [hab, pureM, vecMulVec_apply, Pi.star_apply, star_mul, star_star]

end Erasure
