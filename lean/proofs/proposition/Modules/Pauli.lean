import Kernel
import Mathlib.Analysis.Complex.Basic
open Finset
noncomputable section
namespace Erasure

abbrev Axis := Fin 3
def pauli (k : Axis) (x a : Bit) : ℂ :=
  if k = 0 then d (turn x) a
  else if k = 1 then sgn x * d x a
  else Complex.I * sgn x * d (turn x) a

def twist (m : Bool) (z : ℂ) : ℂ := if m then star z else z
@[simp] lemma twist_false (z : ℂ) : twist false z = z := rfl
@[simp] lemma twist_true (z : ℂ) : twist true z = star z := rfl
lemma twist_mul (m : Bool) (z w : ℂ) : twist m (z*w) = twist m z * twist m w := by
  cases m <;> simp
lemma twist_prod {ι : Type*} [Fintype ι] (m : Bool) (z : ι → ℂ) :
    twist m (∏ i, z i) = ∏ i, twist m (z i) := by cases m <;> simp [star_prod]
lemma twist_sum {ι : Type*} [Fintype ι] (m : Bool) (z : ι → ℂ) :
    twist m (∑ i, z i) = ∑ i, twist m (z i) := by cases m <;> simp [star_sum]
lemma twist_d (m : Bool) (x a : Bit) : twist m (d x a) = d x a := by
  unfold d
  split <;> cases m <;> simp

def coeff (m : Bool) (x y a b : Bit) : ℂ :=
  2 * (if m then d x y * d a b else d x b * d y a) - d x a * d y b

theorem contraction (m : Bool) (x y a b : Bit) :
    (∑ k, pauli k x a * twist m (pauli k y b)) = coeff m x y a b := by
  cases m <;> fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_succ, pauli, coeff, sgn, turn, d, Complex.I_mul_I]

abbrev Label (S : Set4) := ↥S → Axis
def word (S : Set4) (l : Label S) (x a : Q) : ℂ :=
    (∏ i : S, pauli (l i) (x i) (a i)) * ∏ i ∈ Sᶜ, d (x i) (a i)

def localSum (m : Bool) (S : Set4) : Kernel := fun x y a b =>
  ∑ l : Label S, word S l x a * twist m (word S l y b)
def weight (m : Bool) (n : ℕ) : Kernel := fun x y a b =>
  ∑ S ∈ univ.powersetCard n, localSum m S x y a b

lemma twist_rest (S : Set4) (m : Bool) (y b : Q) :
    twist m (∏ i ∈ Sᶜ, d (y i) (b i)) = ∏ i ∈ Sᶜ, d (y i) (b i) := by
  rw [← Finset.prod_coe_sort]
  simp only [twist_prod,twist_d]

lemma split_block (S : Set4) (f g : Vec) :
    block f g S = (∏ i : S, g i) * ∏ i ∈ Sᶜ, f i := by
  unfold block
  rw [← prod_mul_prod_compl S, Finset.prod_coe_sort]
  congr 1
  · exact prod_congr rfl fun i hi => ite_eq_left hi
  exact prod_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi)

theorem local_block (m : Bool) (S : Set4) (x y a b : Q) :
    localSum m S x y a b = block (A x y a b) (fun i => coeff m (x i) (y i) (a i) (b i)) S := by
  rw [split_block]
  simp only [localSum, word, twist_mul, twist_rest, twist_prod, A, ← contraction, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem unsigned (x y a b : Q) :
    weight true 2 x y a b + weight true 1 x y a b - 2 * diagK x y a b =
      4 * phi x y a b := by
  simp only [weight, local_block]
  exact count_unsigned (A x y a b) (B x y a b)

theorem signed (x y a b : Q) :
    weight false 2 x y a b - weight false 1 x y a b - 2 * diagK x y a b =
      4 * psi x y a b := by
  simp only [weight, local_block]
  exact count_signed (A x y a b) (A x y b a)

end Erasure
