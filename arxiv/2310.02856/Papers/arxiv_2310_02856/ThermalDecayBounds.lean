module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ThermalMasterDecay

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Single-Particle Thermal Decay Corollaries and `α = 3` Thermal ODE Counterexample

This module specializes the master thermal off-diagonal decay theorem
`thermal_matrixElement_sq_le_of_symbol_bound` (from `ThermalMasterDecay`) to:
* the exact Eq. (A11) bounds for `α = 1` (`4 sinh²(μ/2)`) and `α = 2` (`16 sinh⁴(μ/2)`),
* their large-`β` correlation-length specializations at `μ = β^{-1/(2α)}`,
* the universal `α ≥ 1` correlation-length decay bound with `ξ = β^{1/(2α)}`
  for arbitrary nonnegative `V : ℤ → ℝ` (with no upper bound on `V`), and
* the thermal ODE `α = 3` counterexample (`erratum_thermal_walkode_alpha_three_counterexample`)
  refuting the literal `4^α` prefactor in Appendix A Eq. (A10).

## Main declarations

* `thermal_matrixElement_sq_le_alpha_one`, `thermal_matrixElement_sq_le_alpha_two`
* `thermal_matrixElement_le_alpha_one_large_beta`,
  `thermal_matrixElement_le_alpha_two_large_beta`
* `thermalUniversalPrefactor`, `thermalUniversalPrefactor_pos`,
  `thermal_matrixElement_le_universal`
* `erratum_thermal_walkode_alpha_three_counterexample`

## Source correspondence

Corresponds to Appendix A (`\label{eqn:walkode}`,
lines 693–729) of `main.tex` (`arXiv:2310.02856v1`).

## Formalization Notes

* **Appendix A Eq. (A10) (`\label{startarg}`, line 713)**: at `α = 3`,
  `erratum_thermal_walkode_alpha_three_counterexample` shows that the `β = 0` derivative of
  `⟪e^{-β H₀} φ, F e^{-β H₀} φ⟫` strictly exceeds `4^3 sinh^6(μ/2) ⟪φ, F φ⟫`; repaired for all
  `α ≥ 1` in `thermal_matrixElement_le_universal` with `ξ = β^{1/(2α)}`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Corollaries (`α = 1, 2`, Universal `α ≥ 1`), and Thermal ODE `α = 3` Counterexample -/

section KineticOrderCorollaries

private lemma cosh_one_eighth_le : Real.cosh (1 / 8) ≤ 15 / 14 := by
  have h1 : 7 / 8 ≤ Real.exp (-1 / 8) := by
    have := Real.add_one_le_exp (-1 / 8)
    linarith
  have hprod : Real.exp (1 / 8) * Real.exp (-1 / 8) = 1 := by
    rw [← Real.exp_add, show (1 / 8 : ℝ) + (-1 / 8) = 0 by ring, Real.exp_zero]
  have h2 : Real.exp (1 / 8) ≤ 8 / 7 := by
    nlinarith [Real.exp_pos (1 / 8)]
  have h3 : Real.exp (-1 / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rw [Real.cosh_eq, show -(1 / 8 : ℝ) = -1 / 8 by ring]
  linarith

/-- **Exact `α = 1` single-particle thermal matrix-element bound** (Appendix A Eq. A11 at `α = 1`):
for arbitrary `V : ℤ → ℝ` with `∀ k, 0 ≤ V k` (no upper bound), `β > 0`, `μ : ℝ`, and `n, m : ℤ`,
`‖⟪|n⟩, e^{-β H} |m⟩⟫‖² ≤ exp(4 sinh²(μ / 2) β - μ |n - m|)`. -/
theorem thermal_matrixElement_sq_le_alpha_one (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k)
    {β : ℝ} (hβ : 0 < β) (μ : ℝ) (n m : ℤ) :
    let H := latticeHamiltonian 1 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian 1 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ‖⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ‖ ^ 2 ≤
      Real.exp (4 * Real.sinh (μ / 2) ^ 2 * β - μ * |(n - m : ℝ)|) := by
  simpa using thermal_matrixElement_sq_le_of_symbol_bound 1 V hV
    (B := (4 : ℝ) ^ 1 * Real.sinh (μ / 2) ^ (2 * 1))
    (mul_nonneg (by positivity) (sq_nonneg (Real.sinh (μ / 2))))
    (neg_two_mul_re_twistedSymbolReal_le_alpha_one μ) hβ n m

/-- **Exact `α = 2` single-particle thermal matrix-element bound** (Appendix A Eq. A11 at `α = 2`):
for arbitrary `V : ℤ → ℝ` with `∀ k, 0 ≤ V k` (no upper bound), `β > 0`, `μ : ℝ`, and `n, m : ℤ`,
`‖⟪|n⟩, e^{-β H} |m⟩⟫‖² ≤ exp(16 sinh⁴(μ / 2) β - μ |n - m|)`. -/
theorem thermal_matrixElement_sq_le_alpha_two (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k)
    {β : ℝ} (hβ : 0 < β) (μ : ℝ) (n m : ℤ) :
    let H := latticeHamiltonian 2 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian 2 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ‖⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ‖ ^ 2 ≤
      Real.exp (16 * Real.sinh (μ / 2) ^ 4 * β - μ * |(n - m : ℝ)|) := by
  simpa [show (4 : ℝ) ^ 2 = 16 by norm_num] using
    thermal_matrixElement_sq_le_of_symbol_bound 2 V hV
      (B := (4 : ℝ) ^ 2 * Real.sinh (μ / 2) ^ (2 * 2))
      (mul_nonneg (by positivity) (Even.pow_nonneg ⟨2, rfl⟩ _))
      (neg_two_mul_re_twistedSymbolReal_le_alpha_two μ) hβ n m

/-- Large-`β` specialization of Eq. (A11)–(A13) at `μ = 1 / β^(1/2)` for `α = 1` (`16 ≤ β`):
`‖⟪|n⟩, e^{-β H} |m⟩⟫‖ ≤ exp(1 - |n - m| / (2 * β^(1/2)))`. -/
theorem thermal_matrixElement_le_alpha_one_large_beta (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k)
    {β : ℝ} (hβ : 16 ≤ β) (n m : ℤ) :
    let H := latticeHamiltonian 1 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian 1 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ‖⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ‖ ≤
      Real.exp (1 - |(n - m : ℝ)| / (2 * β ^ (1 / (2 : ℝ)))) := by
  intro H hH
  have hβ_pos : 0 < β := by linarith
  set ξ : ℝ := β ^ (1 / (2 : ℝ))
  have hξ_ge4 : 4 ≤ ξ := by
    have h16 : (16 : ℝ) ^ (1 / (2 : ℝ)) = 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h16]
    exact Real.rpow_le_rpow (by norm_num) hβ (by norm_num)
  have hξ_pos : 0 < ξ := by linarith
  have hξ_sq : ξ ^ 2 = β := by
    dsimp only [ξ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    norm_num
  let μ : ℝ := 1 / ξ
  have hu_nn : 0 ≤ μ / 2 := by positivity
  have hu_le : μ / 2 ≤ 1 / 8 := by
    dsimp only [μ]
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsinh_nn : 0 ≤ Real.sinh (μ / 2) := Real.sinh_nonneg_iff.mpr hu_nn
  have hsinh_le : Real.sinh (μ / 2) ≤ (15 / 14) * (μ / 2) :=
    (sinh_le_cosh_mul hu_nn hu_le).trans
      (mul_le_mul_of_nonneg_right cosh_one_eighth_le hu_nn)
  have hterm : 4 * Real.sinh (μ / 2) ^ 2 * β ≤ 2 := by
    calc 4 * Real.sinh (μ / 2) ^ 2 * β
        ≤ 4 * ((15 / 14) * (μ / 2)) ^ 2 * β := by gcongr
      _ = (225 / 196) * (μ ^ 2 * β) := by ring
      _ = 225 / 196 := by
          dsimp only [μ]
          rw [div_pow, one_pow, ← hξ_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hξ_pos.ne'), mul_one]
      _ ≤ 2 := by norm_num
  have hsq := (thermal_matrixElement_sq_le_alpha_one V hV hβ_pos μ n m).trans
    (Real.exp_le_exp.mpr (sub_le_sub_right hterm (μ * |(n - m : ℝ)|)))
  have hrhs_sq : Real.exp (2 - μ * |(n - m : ℝ)|) =
      Real.exp (1 - |(n - m : ℝ)| / (2 * ξ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1; dsimp only [μ]; push_cast; ring
  rw [hrhs_sq] at hsq
  nlinarith [norm_nonneg ⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ,
    Real.exp_pos (1 - |(n - m : ℝ)| / (2 * ξ))]

/-- Large-`β` specialization of Eq. (A11)–(A13) at `μ = 1 / β^(1/4)` for `α = 2` (`256 ≤ β`):
`‖⟪|n⟩, e^{-β H} |m⟩⟫‖ ≤ exp(1 - |n - m| / (2 * β^(1/4)))`. -/
theorem thermal_matrixElement_le_alpha_two_large_beta (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k)
    {β : ℝ} (hβ : 256 ≤ β) (n m : ℤ) :
    let H := latticeHamiltonian 2 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian 2 (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ‖⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ‖ ≤
      Real.exp (1 - |(n - m : ℝ)| / (2 * β ^ (1 / (4 : ℝ)))) := by
  intro H hH
  have hβ_pos : 0 < β := by linarith
  set ξ : ℝ := β ^ (1 / (4 : ℝ))
  have hξ_ge4 : 4 ≤ ξ := by
    have h256 : (256 : ℝ) ^ (1 / (4 : ℝ)) = 4 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h256]
    exact Real.rpow_le_rpow (by norm_num) hβ (by norm_num)
  have hξ_pos : 0 < ξ := by linarith
  have hξ_pow4 : ξ ^ 4 = β := by
    dsimp only [ξ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    norm_num
  let μ : ℝ := 1 / ξ
  have hu_nn : 0 ≤ μ / 2 := by positivity
  have hu_le : μ / 2 ≤ 1 / 8 := by
    dsimp only [μ]
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsinh_nn : 0 ≤ Real.sinh (μ / 2) := Real.sinh_nonneg_iff.mpr hu_nn
  have hsinh_le : Real.sinh (μ / 2) ≤ (15 / 14) * (μ / 2) :=
    (sinh_le_cosh_mul hu_nn hu_le).trans
      (mul_le_mul_of_nonneg_right cosh_one_eighth_le hu_nn)
  have hterm : 16 * Real.sinh (μ / 2) ^ 4 * β ≤ 2 := by
    calc 16 * Real.sinh (μ / 2) ^ 4 * β
        ≤ 16 * ((15 / 14) * (μ / 2)) ^ 4 * β := by gcongr
      _ = (50625 / 38416) * (μ ^ 4 * β) := by ring
      _ = 50625 / 38416 := by
          dsimp only [μ]
          rw [div_pow, one_pow, ← hξ_pow4, div_mul_cancel₀ _ (pow_ne_zero 4 hξ_pos.ne'), mul_one]
      _ ≤ 2 := by norm_num
  have hsq := (thermal_matrixElement_sq_le_alpha_two V hV hβ_pos μ n m).trans
    (Real.exp_le_exp.mpr (sub_le_sub_right hterm (μ * |(n - m : ℝ)|)))
  have hrhs_sq : Real.exp (2 - μ * |(n - m : ℝ)|) =
      Real.exp (1 - |(n - m : ℝ)| / (2 * ξ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1; dsimp only [μ]; push_cast; ring
  rw [hrhs_sq] at hsq
  nlinarith [norm_nonneg ⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ,
    Real.exp_pos (1 - |(n - m : ℝ)| / (2 * ξ))]

/-- Explicit universal amplitude prefactor `c_α = exp(K_α * cosh(1)^(2α) / 2) > 0` for the
single-particle thermal decay bound at kinetic order `α`. -/
def thermalUniversalPrefactor (α : ℕ) : ℝ :=
  Real.exp (thermalUniversalConst α * Real.cosh 1 ^ (2 * α) / 2)

/-- `thermalUniversalPrefactor α` is strictly positive for every `α : ℕ`. -/
theorem thermalUniversalPrefactor_pos (α : ℕ) : 0 < thermalUniversalPrefactor α :=
  Real.exp_pos _

/-- **Universal single-particle thermal decay for all `α ≥ 1`** (Appendix A Eq. A2 & Eq. A13
`\label{endarg}`): for every `α ≥ 1`, arbitrary nonnegative `V : ℤ → ℝ` (no upper bound), `β ≥ 1`,
and `n, m : ℤ`,
`‖⟪|n⟩, e^{-β H} |m⟩⟫‖ ≤ thermalUniversalPrefactor α * exp(-|n - m| / β^(1 / (2 α)))`. -/
theorem thermal_matrixElement_le_universal {α : ℕ} (hα : 1 ≤ α)
    (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k) {β : ℝ} (hβ : 1 ≤ β) (n m : ℤ) :
    let H := latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ‖⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ‖ ≤
      thermalUniversalPrefactor α * Real.exp (-|(n - m : ℝ)| / β ^ (1 / (2 * (α : ℝ)))) := by
  intro H hH
  have hβ_pos : 0 < β := by linarith
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  set ξ : ℝ := β ^ (1 / (2 * (α : ℝ)))
  have hξ_ge1 : 1 ≤ ξ := Real.one_le_rpow hβ (by positivity)
  have hξ_pos : 0 < ξ := by linarith
  have hξ_pow : ξ ^ (2 * α) = β := by
    dsimp only [ξ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    have hexp : 1 / (2 * (α : ℝ)) * ((2 * α : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp [hα_pos.ne']
    rw [hexp, Real.rpow_one]
  let μ : ℝ := 2 / ξ
  have hu_nn : 0 ≤ μ / 2 := by positivity
  have hu_le1 : μ / 2 ≤ 1 := by
    dsimp only [μ]
    rw [div_div, mul_comm, ← div_div, div_self two_ne_zero]
    exact div_le_one_of_le₀ hξ_ge1 hξ_pos.le
  have hsinh_nn : 0 ≤ Real.sinh (μ / 2) := Real.sinh_nonneg_iff.mpr hu_nn
  have hsinh_le : Real.sinh (μ / 2) ≤ Real.cosh 1 * (1 / ξ) := by
    have hμ2 : μ / 2 = 1 / ξ := by dsimp only [μ]; ring
    rw [← hμ2]
    exact sinh_le_cosh_mul hu_nn hu_le1
  have hK_pos : 0 < thermalUniversalConst α := thermalUniversalConst_pos α
  have hB_le :
      thermalUniversalConst α * Real.sinh (μ / 2) ^ (2 * α) * β ≤
        thermalUniversalConst α * Real.cosh 1 ^ (2 * α) := by
    calc thermalUniversalConst α * Real.sinh (μ / 2) ^ (2 * α) * β
        ≤ thermalUniversalConst α * (Real.cosh 1 * (1 / ξ)) ^ (2 * α) * β := by gcongr
      _ = thermalUniversalConst α * Real.cosh 1 ^ (2 * α) * ((1 / ξ) ^ (2 * α) * β) := by
          rw [mul_pow]; ring
      _ = thermalUniversalConst α * Real.cosh 1 ^ (2 * α) := by
          rw [div_pow, one_pow, hξ_pow, one_div_mul_cancel hβ_pos.ne', mul_one]
  have hmaster := thermal_matrixElement_sq_le_of_symbol_bound α V hV
    (B := thermalUniversalConst α * Real.sinh (μ / 2) ^ (2 * α)) (by positivity)
    (neg_two_mul_re_twistedSymbolReal_pow_le_universal hα μ) hβ_pos n m
  have hsq := hmaster.trans (Real.exp_le_exp.mpr (sub_le_sub_right hB_le (μ * |(n - m : ℝ)|)))
  have hrhs : Real.exp (thermalUniversalConst α * Real.cosh 1 ^ (2 * α) - μ * |(n - m : ℝ)|) =
      (thermalUniversalPrefactor α * Real.exp (-|(n - m : ℝ)| / ξ)) ^ 2 := by
    rw [thermalUniversalPrefactor, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; dsimp only [μ]; push_cast; ring
  rw [hrhs] at hsq
  have hrhs_pos : 0 < thermalUniversalPrefactor α * Real.exp (-|(n - m : ℝ)| / ξ) :=
    mul_pos (thermalUniversalPrefactor_pos α) (Real.exp_pos _)
  nlinarith [norm_nonneg ⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ]

/-- **Thermal ODE `α = 3` counterexample (`arXiv:2310.02856v1` Appendix A, `\label{eqn:walkode}`
& `\label{startarg}`, lines 694 & 713)**: for the free `α = 3` lattice Hamiltonian
`H₀ = (∇†)^3 ∇^3` (`V = 0`) and `μ = 2 log(5 / 4) > 0`, there exist a cutoff `R : ℕ`, a nonzero
compactly supported wavepacket `φ ∈ ℓ²(ℤ)` on which `clampedExpWeight R μ` acts identically as
`e^{μ k}`, and a derivative value `D : ℝ` at `β = 0` such that:
1. `β ↦ Re ⟪exp(-β H₀) φ, F_R exp(-β H₀) φ⟫` has two-sided derivative `D` at `0`,
2. `β ↦ Re ⟪thermalSemigroup H₀ hH₀ β φ, F_R (thermalSemigroup H₀ hH₀ β φ)⟫` has right-derivative
   `D` on `[0, ∞)` at `0`, and
3. `D > 4^3 sinh^6(μ / 2) * Re ⟪φ, F_R φ⟫`, refuting Eq. (A10) directly in the thermal ODE. -/
theorem erratum_thermal_walkode_alpha_three_counterexample :
    let μ : ℝ := 2 * Real.log (5 / 4)
    let K₀ : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := latticeLaplacian ^ 3
    let H₀ := latticeHamiltonian 3 (fun _ : ℤ ↦ (1 : ℝ)) (fun _ : ℤ ↦ (0 : ℝ)) zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH₀ := isSelfAdjoint_latticeHamiltonian 3 (fun _ : ℤ ↦ (1 : ℝ)) (fun _ : ℤ ↦ (0 : ℝ))
      zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    0 < μ ∧
      ∃ (R : ℕ) (φ : lp (fun _ : ℤ ↦ ℂ) 2) (D : ℝ),
        φ ≠ 0 ∧
        (∀ k : ℤ, clampedExpWeight R μ φ k = ((Real.exp (μ * (k : ℝ)) : ℝ) : ℂ) * φ k) ∧
        HasDerivAt
          (fun β : ℝ ↦
            (⟪NormedSpace.exp (-(β : ℂ) • K₀) φ,
              clampedExpWeight R μ (NormedSpace.exp (-(β : ℂ) • K₀) φ)⟫_ℂ).re)
          D 0 ∧
        HasDerivWithinAt
          (fun β : ℝ ↦
            (⟪thermalSemigroup H₀ hH₀ β φ,
              clampedExpWeight R μ (thermalSemigroup H₀ hH₀ β φ)⟫_ℂ).re)
          D (Set.Ici 0) 0 ∧
        D > (4 : ℝ) ^ 3 * Real.sinh (μ / 2) ^ (2 * 3) *
          (⟪φ, clampedExpWeight R μ φ⟫_ℂ).re := by
  intro μ K₀ H₀ hH₀
  obtain ⟨hμ_pos, ϕ, hϕ_ne, ⟨N₀, hsupp⟩, hgt⟩ :=
    erratum_thermal_sinh_bound_alpha_three_counterexample
  let R : ℕ := N₀ + 3
  let φ : lp (fun _ : ℤ ↦ ℂ) 2 := clampedExpWeight R (-μ / 2) ϕ
  set F := clampedExpWeight R μ
  have hWφ : clampedExpWeight R (μ / 2) φ = ϕ := by
    dsimp only [φ]
    have hcomp := clampedExpWeight_comp R (μ / 2) (-μ / 2)
    rw [show μ / 2 + -μ / 2 = 0 by ring, clampedExpWeight_zero_right] at hcomp
    have hc := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T ϕ) hcomp
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hc
  have hφ_ne : φ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hWφ; exact hϕ_ne hWφ.symm
  have hFφ_exact (k : ℤ) : F φ k = ((Real.exp (μ * (k : ℝ)) : ℝ) : ℂ) * φ k := by
    rw [clampedExpWeight_apply]
    by_cases hk : k.natAbs ≤ N₀
    · rw [clampInt_eq_of_natAbs_le (by omega : k.natAbs ≤ R)]
    · push Not at hk
      have hφ0 : φ k = 0 := by
        dsimp only [φ]; rw [clampedExpWeight_apply, hsupp k hk, mul_zero]
      rw [hφ0, mul_zero, mul_zero]
  have hF_quad : (⟪φ, F φ⟫_ℂ).re = ‖ϕ‖ ^ 2 := by
    have hF_split : F φ = clampedExpWeight R (μ / 2) (clampedExpWeight R (μ / 2) φ) := by
      have hc := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T φ)
        (clampedExpWeight_comp R (μ / 2) (μ / 2))
      simpa [F, add_halves] using hc.symm
    rw [hF_split, ← ContinuousLinearMap.adjoint_inner_left, adjoint_clampedExpWeight, hWφ,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have hK₀_pos : K₀.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun ψ ↦ ?_⟩
    · simpa [K₀, latticeKinetic_const_one] using
        isSelfAdjoint_latticeKinetic 3 (fun _ : ℤ ↦ (1 : ℝ)) zero_le_one
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    · rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm, RCLike.re_to_complex,
        re_inner_latticeLaplacian_pow 3 ψ]
      exact sq_nonneg _
  have hH₀_eq_top : H₀ = (K₀ : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).toPMap ⊤ := by
    have hdom_top : H₀.domain = ⊤ := by
      ext ψ
      simp only [H₀, latticeHamiltonian_domain, mem_lpRealDiag_domain_iff, Submodule.mem_top,
        iff_true]
      refine (zero_memℓp (α := ℤ) (E := fun _ ↦ ℂ) (p := 2)).mono' fun k ↦ ?_
      simp
    refine LinearPMap.eq_of_le_of_domain_eq ⟨le_of_eq hdom_top, ?_⟩ hdom_top
    intro u v huv
    change latticeKinetic 3 (fun _ : ℤ ↦ (1 : ℝ)) zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
        u.1 + lpRealDiag (fun _ : ℤ ↦ (0 : ℝ)) ⟨u.1, u.2⟩ = K₀ v.1
    have h0 : lpRealDiag (fun _ : ℤ ↦ (0 : ℝ)) ⟨u.1, u.2⟩ = 0 := by
      refine lp.ext <| funext fun k ↦ ?_
      rw [lpRealDiag_apply]
      simp
    rw [latticeKinetic_const_one, h0, add_zero, huv]
  have hsemi_eq : ∀ β : ℝ, 0 ≤ β →
      thermalSemigroup H₀ hH₀ β = NormedSpace.exp (-(β : ℂ) • K₀) := by
    intro β hβ
    have hc := thermalSemigroup_eq_cfc_of_bounded hK₀_pos hβ
    have htr : ∀ (P : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (hP : IsSelfAdjoint P),
        P = H₀ → thermalSemigroup P hP β = NormedSpace.exp (-(β : ℂ) • K₀) →
        thermalSemigroup H₀ hH₀ β = NormedSpace.exp (-(β : ℂ) • K₀) := by
      rintro _ hP rfl h; obtain rfl : hP = hH₀ := Subsingleton.elim _ _; exact h
    exact htr _ _ hH₀_eq_top.symm hc
  have hd_exp_op : HasDerivAt (fun β : ℝ ↦ NormedSpace.exp (-(β : ℂ) • K₀)) (-K₀) 0 := by
    have hd_c : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • K₀)) K₀ 0 := by
      simpa using hasDerivAt_exp_smul_const K₀ (0 : ℂ)
    have hd_neg : HasDerivAt (fun β : ℝ ↦ -(β : ℂ)) (-1 : ℂ) 0 := by
      have h1 : HasDerivAt (fun β : ℝ ↦ -β) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
      exact (h1.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun β ↦ by
        simp only [Complex.ofReal_neg])).congr_deriv (by simp)
    have hcomp := hd_c.scomp_of_eq 0 hd_neg (by simp)
    exact hcomp.congr_deriv (by simp)
  have hd_exp_φ : HasDerivAt (fun β : ℝ ↦ NormedSpace.exp (-(β : ℂ) • K₀) φ) (-K₀ φ) 0 := by
    let ev : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) →L[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 :=
      (ContinuousLinearMap.apply ℂ (lp (fun _ : ℤ ↦ ℂ) 2) φ).restrictScalars ℝ
    exact (ev.hasFDerivAt.comp_hasDerivAt 0 hd_exp_op).congr_deriv rfl
  have hd_Fφ :
      HasDerivAt (fun β : ℝ ↦ F (NormedSpace.exp (-(β : ℂ) • K₀) φ)) (F (-K₀ φ)) 0 :=
    (F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_exp_φ
  let D : ℝ := (⟪-K₀ φ, F φ⟫_ℂ + ⟪φ, F (-K₀ φ)⟫_ℂ).re
  have hd_full :
      HasDerivAt
        (fun β : ℝ ↦
          (⟪NormedSpace.exp (-(β : ℂ) • K₀) φ,
            F (NormedSpace.exp (-(β : ℂ) • K₀) φ)⟫_ℂ).re)
        D 0 := by
    have hu0 : NormedSpace.exp (-((0 : ℝ) : ℂ) • K₀) φ = φ := by simp
    have h1 := hd_exp_φ.inner ℂ hd_Fφ
    rw [hu0] at h1
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1
    exact h2.congr_deriv (by dsimp only [D]; simp only [Complex.reCLM_apply]; rw [add_comm])
  have hd_within :
      HasDerivWithinAt
        (fun β : ℝ ↦ (⟪thermalSemigroup H₀ hH₀ β φ, F (thermalSemigroup H₀ hH₀ β φ)⟫_ℂ).re)
        D (Set.Ici 0) 0 := by
    refine hd_full.hasDerivWithinAt.congr (fun β (hβ : 0 ≤ β) ↦ ?_) ?_
    · rw [hsemi_eq β hβ]
    · rw [hsemi_eq 0 le_rfl]
  have hD_eq :
      D = -(⟪ϕ, ((twistedLaplacian μ ^ 3) +
          (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ 3)) ϕ⟫_ℂ).re := by
    set A_R := clampedTwistedLaplacian R μ ^ 3
    have hF_half : F φ = clampedExpWeight R (μ / 2) ϕ := by
      have hc := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T ϕ)
        (clampedExpWeight_comp R μ (-μ / 2))
      simp only [ContinuousLinearMap.comp_apply, show μ + -μ / 2 = μ / 2 by ring] at hc
      exact hc
    have hAR_ϕ : clampedExpWeight R (μ / 2) (K₀ φ) = A_R ϕ := by
      dsimp only [A_R, K₀, φ]
      rw [← clampedTwistedLaplacian_pow_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
    have h1 : ⟪-K₀ φ, F φ⟫_ℂ = -⟪ϕ, (ContinuousLinearMap.adjoint A_R) ϕ⟫_ℂ := by
      rw [inner_neg_left, hF_half, ← ContinuousLinearMap.adjoint_inner_left,
        adjoint_clampedExpWeight, hAR_ϕ, ContinuousLinearMap.adjoint_inner_right]
    have h2 : ⟪φ, F (-K₀ φ)⟫_ℂ = -⟪ϕ, A_R ϕ⟫_ℂ := by
      have hcomp_F : clampedExpWeight R (-μ / 2) (F (K₀ φ)) = A_R ϕ := by
        have hc := congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T (K₀ φ))
          (clampedExpWeight_comp R (-μ / 2) μ)
        simp only [ContinuousLinearMap.comp_apply, show -μ / 2 + μ = μ / 2 by ring] at hc
        change clampedExpWeight R (-μ / 2) (clampedExpWeight R μ (K₀ φ)) = A_R ϕ
        rw [hc, hAR_ϕ]
      dsimp only [φ]
      rw [map_neg, inner_neg_right, ← ContinuousLinearMap.adjoint_inner_right,
        adjoint_clampedExpWeight, hcomp_F]
    have hinner_agree :
        ⟪ϕ, (A_R + ContinuousLinearMap.adjoint A_R) ϕ⟫_ℂ =
          ⟪ϕ, ((twistedLaplacian μ ^ 3) +
            (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ 3)) ϕ⟫_ℂ := by
      have hadj_AR : ContinuousLinearMap.adjoint A_R = clampedTwistedLaplacian R (-μ) ^ 3 := by
        dsimp only [A_R]
        rw [← ContinuousLinearMap.star_eq_adjoint, star_pow,
          ContinuousLinearMap.star_eq_adjoint, adjoint_clampedTwistedLaplacian]
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : k.natAbs ≤ N₀
      · have hkR : k.natAbs + 3 ≤ R := by omega
        have hmu : A_R ϕ k = (twistedLaplacian μ ^ 3) ϕ k :=
          clampedTwistedLaplacian_pow_agree_interior R μ 3 ϕ hkR
        have hnegmu : (clampedTwistedLaplacian R (-μ) ^ 3) ϕ k =
            (twistedLaplacian (-μ) ^ 3) ϕ k :=
          clampedTwistedLaplacian_pow_agree_interior R (-μ) 3 ϕ hkR
        simp only [add_apply, lp.coeFn_add, Pi.add_apply, hadj_AR, adjoint_twistedLaplacian,
          hmu, hnegmu]
      · push Not at hk
        simp [hsupp k hk]
    dsimp only [D]
    rw [h1, h2, ← hinner_agree, add_apply, inner_add_right, Complex.add_re, Complex.neg_re,
      Complex.neg_re, Complex.add_re]
    ring
  refine ⟨hμ_pos, R, φ, D, hφ_ne, hFφ_exact, hd_full, hd_within, ?_⟩
  rw [hD_eq, hF_quad]
  exact hgt

end KineticOrderCorollaries

end Papers.arxiv_2310_02856
end
