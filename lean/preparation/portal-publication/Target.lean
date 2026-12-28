import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

open scoped ComplexOrder

abbrev FourQubitIndex := Fin 4 → Fin 2
abbrev FourQubitMatrix := Matrix FourQubitIndex FourQubitIndex ℂ

def eraseInsert (x : FourQubitIndex) (S : Finset (Fin 4)) (b : S → Fin 2) :
    FourQubitIndex :=
  fun i => if h : i ∈ S then b ⟨i, h⟩ else x i

noncomputable def eraseSites (ρ : FourQubitMatrix) (S : Finset (Fin 4)) :
    FourQubitMatrix :=
  Matrix.of fun x y =>
    if ∀ i ∈ S, x i = y i then
      ∑ b : S → Fin 2, ρ (eraseInsert x S b) (eraseInsert y S b)
    else 0

noncomputable def erasureSum (m : ℕ) (ρ : FourQubitMatrix) : FourQubitMatrix :=
  ∑ S ∈ Finset.univ.powersetCard m, eraseSites ρ S

def wishpool_target_prop : Prop :=
  ∀ ρ : FourQubitMatrix, ρ.PosSemidef → ρ.trace = 1 →
    (erasureSum 2 ρ - erasureSum 1 ρ).PosSemidef
