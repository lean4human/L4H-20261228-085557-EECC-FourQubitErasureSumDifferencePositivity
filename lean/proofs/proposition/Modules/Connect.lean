import Kernel

open Matrix Finset
noncomputable section
namespace Erasure

def valid (S : Set4) (x y a b : Q) : Prop :=
  ∀ i, if i ∈ S then x i = y i ∧ a i = b i else x i = a i ∧ y i = b i

theorem block_eq (S : Set4) (x y a b : Q) :
    block (A x y a b) (B x y a b) S = 1 ↔ valid S x y a b := by
  classical
  have h (i : Site) :
      (if i ∈ S then B x y a b i else A x y a b i) =
      (if (if i ∈ S then x i = y i ∧ a i = b i else x i = a i ∧ y i = b i)
      then (1:ℂ) else 0) := by
    simp only [A,B,d]
    split_ifs <;> simp_all
  simp only [block, h, Fintype.prod_boole, valid, ite_eq_left_iff, zero_ne_one,
    imp_false, not_not]

lemma block_indicator (S : Set4) (x y a b : Q) [Decidable (valid S x y a b)] :
    block (A x y a b) (B x y a b) S = if valid S x y a b then 1 else 0 := by
  classical
  by_cases hv : valid S x y a b
  · rw [ite_eq_left hv, (block_eq S x y a b).mpr hv]
  rw [ite_eq_right hv]
  unfold valid at hv
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  apply Finset.prod_eq_zero (mem_univ i)
  simp only [A,B,d]
  split_ifs at hi ⊢ <;> simp_all

lemma valid_iff (S : Set4) (x y a b : Q) :
    valid S x y a b ↔ (∀ i ∈ S, x i = y i) ∧
      ∃ u : S → Bit, eraseInsert x S u = a ∧ eraseInsert y S u = b := by
  constructor
  · intro h
    refine ⟨fun i hi => (show x i = y i ∧ a i = b i by simpa only [ite_eq_left hi] using h i).1, fun i => a i, ?_, ?_⟩
    · funext i
      have t := h i
      by_cases hi : i ∈ S
      · simp [eraseInsert, hi]
      simp only [ite_eq_right hi] at t
      simp [eraseInsert, hi, t.1]
    funext i
    have t := h i
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi] at t
      simp [eraseInsert, hi, t.2]
    simp only [ite_eq_right hi] at t
    simp [eraseInsert, hi, t.2]
  rintro ⟨h,u,rfl,rfl⟩ i
  by_cases hi : i ∈ S
  · simp [eraseInsert, hi, h i hi]
  simp [eraseInsert, hi]

theorem expand_erase (ρ : FourQubitMatrix) (x y : Q) (S : Set4) :
    eraseSites ρ S x y = ∑ a, ∑ b, block (A x y a b) (B x y a b) S * ρ a b := by
  classical
  simp only [eraseSites, of_apply, block_indicator, valid_iff]
  by_cases h : ∀ i ∈ S, x i = y i
  · simp only [ite_eq_left h, ← Fintype.sum_prod_type']
    symm
    let ins : (↥S → Bit) → Q × Q := fun u => (eraseInsert x S u, eraseInsert y S u)
    have inj : Function.Injective ins := by
      intro u v he
      funext i
      simpa [ins, eraseInsert, i.property] using congrArg (fun z => z.1 i) he
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ins)) (by
      intro p _ hp
      have hn : ¬ ∃ u, eraseInsert x S u = p.1 ∧ eraseInsert y S u = p.2 := by
        simpa [ins, Prod.ext_iff] using hp
      simp [hn])]
    rw [Finset.sum_image inj.injOn]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_left ⟨h, i, rfl, rfl⟩, one_mul]
  simp [h]

theorem expand_sum (ρ : FourQubitMatrix) (x y : Q) (n : ℕ) :
    erasureSum n ρ x y = ∑ a, ∑ b, layer n (A x y a b) (B x y a b) * ρ a b := by
  simp only [erasureSum, Matrix.sum_apply, expand_erase, layer, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => Finset.sum_comm

def out (u : State) := erasureSum 2 (pureM u) - erasureSum 1 (pureM u)

lemma apply_out (u : State) (x y : Q) :
    out u x y = ∑ a, ∑ b, phi x y a b * (u a * star (u b)) := by
  simp only [out, Matrix.sub_apply, expand_sum, pureM, vecMulVec_apply, Pi.star_apply,
    phi, diff, sub_mul, sum_sub_distrib]

end Erasure
