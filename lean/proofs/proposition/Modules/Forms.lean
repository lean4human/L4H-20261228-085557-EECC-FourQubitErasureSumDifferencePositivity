import Spin
import Pauli

open Finset Matrix
noncomputable section
namespace Erasure

def form (m : Bool) (u v : State) (K : Kernel) : ℂ :=
  ∑ x, ∑ y, ∑ a, ∑ b, (star (v x) * u a) * twist m (star (v y) * u b) * K x y a b

lemma form_sum {ι : Type*} (s : Finset ι) (m : Bool) (u v : State) (k : ι → Kernel) :
    form m u v (fun x y a b => ∑ i ∈ s, k i x y a b) =
      ∑ i ∈ s, form m u v (k i) := by
  simp only [form, mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

lemma form_add (m : Bool) (u v : State) (p q : Kernel) :
    form m u v (fun x y a b => p x y a b + q x y a b) =
    form m u v p + form m u v q := by simp only [form, mul_add, sum_add_distrib]

lemma form_sub (m : Bool) (u v : State) (p q : Kernel) :
    form m u v (fun x y a b => p x y a b - q x y a b) =
    form m u v p - form m u v q := by simp only [form, mul_sub, sum_sub_distrib]

lemma form_scale (m : Bool) (u v : State) (k : ℂ) (p : Kernel) :
    form m u v (fun x y a b => k * p x y a b) = k * form m u v p := by
  simp only [form, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

def prodM (m : Bool) (t : ℂ) := t * twist m t
def amplitude (u v : State) (p : Q → Q → ℂ) := ∑ x, ∑ a, star (v x) * u a * p x a

lemma form_prod (m : Bool) (u v : State) (p : Q → Q → ℂ) :
    form m u v (fun x y a b => p x a * twist m (p y b)) =
      prodM m (amplitude u v p) := by
  simp only [form, prodM, amplitude, twist_sum, twist_mul, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

def overlap (u v : State) := ∑ i, star (v i) * u i
lemma form_diag (m : Bool) (u v : State) :
    form m u v diagK = prodM m (overlap u v) := by
  let iden := fun (x a : Q) => if x=a then (1 : ℂ) else 0
  have h : diagK = fun x y a b => iden x a * twist m (iden y b) := by
    funext x y a b
    simp only [diagK, A, Finset.prod_mul_distrib, delta, iden]
    split_ifs <;> cases m <;> simp
  rw [h, form_prod]
  simp [amplitude, iden, overlap]

def spectrumSum (m : Bool) (n : ℕ) (u v : State) : ℂ :=
    ∑ S ∈ univ.powersetCard n, ∑ k : Label S, prodM m (amplitude u v (word S k))

lemma form_weight (m : Bool) (n : ℕ) (u v : State) :
    form m u v (weight m n) = spectrumSum m n u v := by
  unfold weight spectrumSum
  rw [form_sum]
  refine sum_congr rfl fun S _ => ?_
  unfold localSum
  rw [form_sum]
  exact sum_congr rfl fun k _ => form_prod m u v (word S k)

lemma form_phi (u v : State) : form true u v phi = val u v := by
  simp only [form, val, dotProduct, mulVec, Pi.star_apply, apply_out, twist_true,
    star_mul, star_star, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

lemma norm_identity (u v : State) :
    spectrumSum true 2 u v + spectrumSum true 1 u v - 2 * prodM true (overlap u v) =
      4 * val u v := by
  rw [← form_weight, ← form_weight, ← form_diag, ← form_phi, ← form_scale, ← form_add,
    ← form_sub, ← form_scale]
  simp only [unsigned]

lemma bilinear_identity (u v : State) :
    spectrumSum false 2 u v - spectrumSum false 1 u v - 2 * prodM false (overlap u v) =
      4 * form false u v psi := by
  rw [← form_weight, ← form_weight, ← form_diag, ← form_scale, ← form_sub, ← form_sub,
    ← form_scale]
  simp only [signed]

end Erasure
