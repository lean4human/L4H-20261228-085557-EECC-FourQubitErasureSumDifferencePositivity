import Forms

open Finset
noncomputable section
namespace Erasure

lemma reverse_psi (u v : State) :
    form false u v (fun x y a b => psi x y b a) = form false u v psi := by
  unfold form
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [twist_false]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma form_alt (u v : State) :
    form false u v (fun x y a b => alt x y * alt a b) = star (spin v) * spin u := by
  simp only [form, twist_false, alt, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, ite_true]
  simp only [spin, star_sum, star_mul, star_sign, sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem spin_form (u v : State) : form false u v psi = star (spin v) * spin u := by
  have hh : form false u v psi + form false u v psi = 2 * (star (spin v) * spin u) := by
    conv_lhs => rhs; rw [← reverse_psi]
    rw [← form_add, ← form_alt, ← form_scale]
    simp only [psi_sum]
  rw [← two_mul] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hh

lemma prod_norm (z : ℂ) : ‖prodM false z‖ = (prodM true z).re := by
  simp [prodM, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]

lemma weight_le (n : ℕ) (u v : State) :
    ‖spectrumSum false n u v‖ ≤ (spectrumSum true n u v).re := by
  simp only [spectrumSum, Complex.re_sum]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun _ _ => (norm_sum_le _ _).trans
    (sum_le_sum fun _ _ => (prod_norm _).le)

theorem spin_null_nonneg (u v : State) (h : spin v = 0) : 0 ≤ (val u v).re := by
  have hs := bilinear_identity u v
  rw [spin_form, h, star_zero, zero_mul, mul_zero, sub_eq_zero] at hs
  have ht := (norm_sub_le (spectrumSum false 2 u v) (spectrumSum false 1 u v)).trans
    (add_le_add (weight_le 2 u v) (weight_le 1 u v))
  rw [hs, norm_mul, Complex.norm_ofNat, prod_norm] at ht
  have hv := congrArg Complex.re (norm_identity u v)
  norm_num [Complex.mul_re] at hv
  linarith

end Erasure
