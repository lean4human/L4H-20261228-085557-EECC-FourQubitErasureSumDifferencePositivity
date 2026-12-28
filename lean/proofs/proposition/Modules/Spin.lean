import Connect
import Mathlib.Tactic.Linarith

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace Erasure

def mass (u : State) : ℝ := ∑ x, Complex.normSq (u x)
def spin (v : State) : ℂ := ∑ i, signQ i * v i * v (flipQ i)
def val (u v : State) : ℂ := star v ⬝ᵥ (out u *ᵥ v)

lemma mass_nonneg (u : State) : 0 ≤ mass u :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (u i)

lemma mass_pos {v : State} (hv : v ≠ 0) : 0 < mass v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (v j))
    ⟨i, mem_univ _, Complex.normSq_pos.mpr hi⟩

lemma coe_mass (u : State) : (mass u : ℂ) = ∑ i, u i * star (u i) := by
  simp [mass, Complex.mul_conj]

lemma swap_phi (x y a b : Q) : phi x y a b = phi a b x y := by
  have h : A x y a b = A a b x y := by
    funext i
    exact congrArg₂ (· * ·) (d_comm _ _) (d_comm _ _)
  have g : B x y a b = B a b x y := by funext i; exact mul_comm _ _
  simp only [phi,h,g]

lemma mirror (x y a b : Q) :
    signQ x * phi (flipQ x) y a b + signQ y * phi (flipQ y) x a b =
      2 * alt x y * (if a=b then 1 else 0) := by
  rw [swap_phi, swap_phi (flipQ y)]
  have h := congrArg (signQ x * ·) (phi_flip a b (flipQ x) y)
  rw [flip_flip, sign_flip, mul_add, ← mul_assoc, ← mul_assoc, sign_sq, one_mul] at h
  rw [h]
  simp only [sameK, B, prod_mul_distrib, delta, alt]
  ring

lemma out_mirror (u : State) (x y : Q) :
    signQ x * out u (flipQ x) y + signQ y * out u (flipQ y) x =
      2 * alt x y * mass u := by
  simp only [apply_out, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, mirror]
  simp [coe_mass, Finset.mul_sum, mul_assoc]

lemma eigen_spin {u v : State} {r : ℝ} (he : out u *ᵥ v = r • v) :
    2 * (r : ℂ) * spin v = 2 * (mass u : ℂ) * spin v := by
  let f (x y : Q) := signQ x * out u (flipQ x) y * (v x * v y)
  have h : (∑ x, ∑ y, f x y) = r * spin v := by
    unfold spin
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have g : ∑ y, out u (flipQ x) y * v y = (r : ℂ) * v (flipQ x) := by
      simpa [mulVec, dotProduct, Complex.real_smul] using congrFun he (flipQ x)
    calc
      _ = signQ x * v x * (∑ y, out u (flipQ x) y * v y) := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by unfold f; ring
      _ = _ := by rw [g]; ring
  have hg : (∑ x, ∑ y, (f x y + f y x)) = 2 * spin v * mass u := by
    have point (x y : Q) : f x y + f y x = 2 * alt x y * mass u * (v x * v y) := by
      rw [← out_mirror]
      unfold f
      ring
    simp only [point, alt, spin, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun i _ => by ring
  rw [show 2 * (r : ℂ) * spin v = r * spin v + r * spin v by ring, ← h]
  conv_lhs => rhs; rw [sum_comm]
  simp only [sum_add_distrib] at hg
  rw [hg]
  ring

lemma spin_of_neg {u v : State} {r : ℝ} (he : out u *ᵥ v = r • v) (hr : r < 0) :
    spin v = 0 := by
  have h : (2 * (r:ℂ) - 2 * mass u) * spin v = 0 := by
    rw [sub_mul, eigen_spin he, sub_self]
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact_mod_cast (ne_of_lt (by linarith [mass_nonneg u] : 2 * r - 2 * mass u < 0))

lemma eigen_val {u v : State} {r : ℝ} (he : out u *ᵥ v = r • v) :
    val u v = ↑(r * mass v) := by
  simp only [val, he, dotProduct, Complex.ofReal_mul, coe_mass, Pi.smul_apply, Pi.star_apply,
    Complex.real_smul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem lift_null (h : ∀ u v : State, spin v = 0 → 0 ≤ (val u v).re) :
    ∀ ρ : FourQubitMatrix, ρ.PosSemidef → (erasureSum 2 ρ - erasureSum 1 ρ).PosSemidef := by
  apply lift_pure
  intro u
  have hh : (out u).IsHermitian := (pure_sum_hermitian 2 u).sub (pure_sum_hermitian 1 u)
  apply hh.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  by_contra! hn
  have he := hh.mulVec_eigenvectorBasis i
  have hi := h u _ (spin_of_neg he hn)
  rw [eigen_val he, Complex.ofReal_re] at hi
  apply (not_lt_of_ge hi)
  exact mul_neg_of_neg_of_pos hn
    (mass_pos ((WithLp.ofLp_eq_zero 2).ne.2 (hh.eigenvectorBasis.orthonormal.ne_zero i)))

end Erasure
