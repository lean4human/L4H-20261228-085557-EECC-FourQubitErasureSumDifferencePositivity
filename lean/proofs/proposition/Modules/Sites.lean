import Pure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
noncomputable section
namespace Erasure

abbrev Q := FourQubitIndex
abbrev Site := Fin 4
abbrev Bit := Fin 2
abbrev Set4 := Finset Site
abbrev Vec := Site → ℂ

def block (A B : Vec) (S : Set4) : ℂ :=
  ∏ i, if i ∈ S then B i else A i

def layer (n : ℕ) (A B : Vec) : ℂ := ∑ S ∈ univ.powersetCard n, block A B S

def diff (A B : Vec) : ℂ := layer 2 A B - layer 1 A B

def level (A B : Vec) : ℂ := layer 2 A B - 2 * layer 1 A B + 2 * ∏ i, A i

theorem one_sets : (univ : Set4).powersetCard 1 = {{0},{1},{2},{3}} := by decide
theorem two_sets : (univ : Set4).powersetCard 2 =
    {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide

theorem first (A B : Vec) :
    layer 1 A B = B 0*A 1*A 2*A 3 + A 0*B 1*A 2*A 3 +
      A 0*A 1*B 2*A 3 + A 0*A 1*A 2*B 3 := by
  rw [layer, one_sets]
  simp [block, Fin.prod_univ_four]
  ring

theorem second (A B : Vec) :
    layer 2 A B = B 0*B 1*A 2*A 3 + B 0*A 1*B 2*A 3 +
      B 0*A 1*A 2*B 3 + A 0*B 1*B 2*A 3 + A 0*B 1*A 2*B 3 + A 0*A 1*B 2*B 3 := by
  rw [layer, two_sets, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [block, Fin.prod_univ_four]
  ring

theorem count_unsigned (A B : Vec) :
    layer 2 A (fun i => 2*B i-A i) + layer 1 A (fun i => 2*B i-A i) - 2 * ∏ i, A i =
      4 * diff A B := by
  simp only [diff, first, second, Fin.prod_univ_four]
  ring

theorem count_signed (A C : Vec) :
    layer 2 A (fun i => 2*C i-A i) - layer 1 A (fun i => 2*C i-A i) - 2 * ∏ i, A i =
      4 * level A C := by
  simp only [level, first, second, Fin.prod_univ_four]
  ring

theorem count_flip (A B : Vec) :
    diff A B + diff (fun i => B i-A i) B = 2 * ∏ i, B i := by
  simp only [diff, first, second, Fin.prod_univ_four]
  ring

theorem count_square (A C : Vec) :
    level A C + level C A = 2 * ∏ i, (A i - C i) := by
  simp only [level, first, second, Fin.prod_univ_four]
  ring

end Erasure
