import Sites
import Mathlib.Tactic.FinCases

noncomputable section
namespace Erasure

def d (i j : Bit) : ℂ := if i = j then 1 else 0
def A (x y a b : Q) : Vec := fun i => d (x i) (a i) * d (y i) (b i)
def B (x y a b : Q) : Vec := fun i => d (x i) (y i) * d (a i) (b i)

abbrev Kernel := Q → Q → Q → Q → ℂ
def phi : Kernel := fun x y a b => diff (A x y a b) (B x y a b)
def psi : Kernel := fun x y a b => level (A x y a b) (A x y b a)
def diagK : Kernel := fun x y a b => ∏ i, A x y a b i
def sameK : Kernel := fun x y a b => ∏ i, B x y a b i

def turn (a : Bit) : Bit := if a = 0 then 1 else 0
def sgn (a : Bit) : ℂ := if a = 0 then 1 else -1
def flipQ (x : Q) : Q := turn ∘ x
def signQ (x : Q) : ℂ := ∏ i, sgn (x i)
def alt (x y : Q) : ℂ := signQ x * (if flipQ x = y then 1 else 0)

@[simp] lemma d_self (a : Bit) : d a a = 1 := by simp [d]
lemma d_comm (a b : Bit) : d a b = d b a := by simp [d, eq_comm]
@[simp] lemma turn_turn (a : Bit) : turn (turn a) = a := by fin_cases a <;> decide
@[simp] lemma sgn_turn (a : Bit) : sgn (turn a) = -sgn a := by
  fin_cases a <;> norm_num [sgn, turn]
@[simp] lemma sgn_sq (a : Bit) : sgn a * sgn a = 1 := by
  fin_cases a <;> norm_num [sgn]
@[simp] lemma star_sgn (a : Bit) : star (sgn a) = sgn a := by unfold sgn; split <;> simp
@[simp] lemma flip_flip (x : Q) : flipQ (flipQ x) = x := by ext; simp [flipQ]
@[simp] lemma sign_flip (x : Q) : signQ (flipQ x) = signQ x := by
  simp [signQ, flipQ, Fin.prod_univ_four]
@[simp] lemma sign_sq (x : Q) : signQ x * signQ x = 1 := by
  simp [signQ, ← Finset.prod_mul_distrib]
@[simp] lemma star_sign (x : Q) : star (signQ x) = signQ x := by simp [signQ, star_prod]
lemma delta (x y : Q) : (∏ i, d (x i) (y i)) = if x=y then 1 else 0 := by
  simp [d, Fintype.prod_boole, funext_iff]
lemma kernel_alt (x y a b : Bit) :
    d x a * d y b - d x b * d y a = sgn x * d (turn x) y * (sgn a * d (turn a) b) := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> norm_num [sgn, turn, d]

lemma psi_sum (x y a b : Q) : psi x y a b + psi x y b a = 2 * (alt x y * alt a b) := by
  unfold psi
  rw [count_square]
  simp only [A, kernel_alt, Finset.prod_mul_distrib]
  change 2 * (signQ x * (∏ i, d (flipQ x i) (y i)) *
    (signQ a * (∏ i, d (flipQ a i) (b i)))) = _
  rw [delta, delta]
  rfl

lemma scale_layer (n : ℕ) (p f g : Vec) :
    (∏ i, p i) * layer n f g = layer n (fun i => p i * f i) (fun i => p i * g i) := by
  simp only [layer, Finset.mul_sum, block, ← Finset.prod_mul_distrib, mul_ite]

lemma scale_diff (p f g : Vec) :
    (∏ i, p i) * diff f g = diff (fun i => p i * f i) (fun i => p i * g i) := by
  rw [diff, mul_sub, scale_layer, scale_layer, diff]

lemma turned_A (x y a b : Bit) :
    sgn a * sgn b * (d x (turn b) * d y (turn a)) = d x y * d a b - d x a * d y b := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> norm_num [sgn, turn, d]

lemma turned_B (x y a b : Bit) :
    sgn a * sgn b * (d x y * d (turn b) (turn a)) = d x y * d a b := by
  fin_cases a <;> fin_cases b <;> norm_num [sgn, turn, d]

lemma phi_flip (x y a b : Q) :
    phi x y a b + signQ a * signQ b * phi x y (flipQ b) (flipQ a) = 2 * sameK x y a b := by
  unfold phi signQ sameK
  rw [← Finset.prod_mul_distrib, scale_diff]
  simp only [A, B, flipQ, Function.comp_apply, turned_A, turned_B]
  exact count_flip (A x y a b) (B x y a b)

end Erasure
