module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Marco Di Renzo, Bruno Clerckx, "A Universal Framework for Multiport Network Analysis of
   Reconfigurable Intelligent Surfaces", arXiv:2311.10561 (v2),
   https://arxiv.org/abs/2311.10561. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10561.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Chi.Moments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# SISO Power Scaling, LoS Channel Repair, and CLT Moments

This module formalizes the second half of Section V-E of *A Universal Framework for Multiport
Network Analysis of Reconfigurable Intelligent Surfaces* (`arXiv:2311.10561v2`) under standard Lean
axioms.

## Main declarations

- `sisoChannel`, `sisoApproxChannel`: exact (`eq:h`) and widely used approximated (`eq:hprime`)
  SISO RIS channels under a completely obstructed direct path, with matrix-entry bridge lemmas
  and constructive/destructive interference (`sisoChannel_neg_one`, `sisoChannel_one`,
  `norm_sisoChannel_neg_one`).
- `sisoMaxPower`, `sisoApproxMaxPower`, `sisoRelDiff`: maximum co-phased received powers
  (`eq:PR`, `eq:PRprime`) and relative difference (`eq:delta`), with sharp upper bounds and exact
  unit-phase achievability.
- `losTypoRI`, `losTypoIT`, `losChannelTypo_counterexample`: counterexample refuting the
  real-exponent typo in the paper's LoS channel display.
- `losRI`, `losIT`, `sisoApproxMaxPower_los`, `sisoMaxPower_los`, `integral_sisoMaxPower_los`:
  repaired unit-modulus LoS channels, exact power identities, and `[0, 2π)` uniform phase
  mean-zero and unit-variance verification.
- `cltSumLaw`, `integral_norm_cltSumLaw`, `integral_norm_sq_cltSumLaw`,
  `expectedPower_cltSumLaw`, `relDiff_cltSumLaw`, `expectedPower_gt_approx_cltSumLaw`,
  `tendsto_relDiff_cltSumLaw`: complex Gaussian `CN(0, N_I)` moments, expected power scaling
  (`eq:EPR-los`), strict advantage over the approximated model, and vanishing relative
  difference as `N_I → ∞`.

## Source correspondence

- `main.tex`, Section V-E, lines 983–1055: equations `eq:h` (line 985), `eq:hprime` (line 989),
  constructive vs. destructive structural-scattering interference at `Θ = ±I` (line 991),
  `eq:PR` (line 999), `eq:PRprime` (line 1007), `eq:delta` (line 1011), `eq:EPR-los` (line 1038),
  `eq:PRprime-los` (line 1042), and the LoS relative-difference formula and asymptotics `δ → 0`
  (lines 1046–1048).

## Formalization Notes

- `main.tex:1028` (`arXiv:2311.10561v2`): the LoS channel vectors are written with real
  exponents `e^{\phi_k}` and `e^{\psi_k}` rather than unit-modulus complex exponentials
  `e^{j \phi_k}` and `e^{j \psi_k}`; the literal real-exponent formula is refuted by
  `losChannelTypo_counterexample` (and `exists_losChannelTypo_counterexample`), and the
  unit-modulus LoS formulation is formalized via `losRI` and `losIT`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_10561

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Topology

/-! ### SISO Channels and Co-Phasing Power (`eq:h`, `eq:hprime`, `eq:PR`, `eq:PRprime`) -/

/-- Exact SISO RIS channel under a completely obstructed direct link (`eq:h`):
`h = -h_RI · h_IT + ∑ k, h_RI k * θ k * h_IT k`. -/
def sisoChannel {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) : ℂ :=
  -(hRI ⬝ᵥ hIT) + ∑ k, hRI k * θ k * hIT k

theorem sisoChannel_def {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) :
    sisoChannel hRI hIT θ = -(hRI ⬝ᵥ hIT) + ∑ k, hRI k * θ k * hIT k := by rfl

/-- Approximated SISO RIS channel neglecting structural scattering (`eq:hprime`):
`h' = ∑ k, h_RI k * θ k * h_IT k`. -/
def sisoApproxChannel {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) : ℂ :=
  ∑ k, hRI k * θ k * hIT k

theorem sisoApproxChannel_def {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) :
    sisoApproxChannel hRI hIT θ = ∑ k, hRI k * θ k * hIT k := by rfl

/-- Matrix-entry bridge identifying the `1 × 1` multiport SISO expression (`eq:h`) with
`sisoChannel`. -/
theorem sisoChannel_eq_matrix_apply {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) :
    (-(replicateRow (Fin 1) hRI * replicateCol (Fin 1) hIT) +
      replicateRow (Fin 1) hRI * diagonal θ * replicateCol (Fin 1) hIT) 0 0 =
      sisoChannel hRI hIT θ := by
  rw [sisoChannel_def]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dotProduct]

/-- Matrix-entry bridge identifying the `1 × 1` approximated SISO expression (`eq:hprime`) with
`sisoApproxChannel`. -/
theorem sisoApproxChannel_eq_matrix_apply {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) :
    (replicateRow (Fin 1) hRI * diagonal θ * replicateCol (Fin 1) hIT) 0 0 =
      sisoApproxChannel hRI hIT θ := by
  rw [sisoApproxChannel_def]
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Under an obstructed direct link `H_RT = -H_RI H_IT`, the simplified SISO channel
`H_RT + H_RI Θ H_IT` evaluates at entry `(0, 0)` to `sisoChannel`. -/
theorem sisoChannel_eq_of_obstructed {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {H_RT : Matrix (Fin 1) (Fin 1) ℂ} (hRI hIT : ιI → ℂ) (θ : ιI → ℂ)
    (hObs : H_RT = -(replicateRow (Fin 1) hRI * replicateCol (Fin 1) hIT)) :
    (H_RT + replicateRow (Fin 1) hRI * diagonal θ * replicateCol (Fin 1) hIT) 0 0 =
      sisoChannel hRI hIT θ := by
  rw [hObs]
  exact sisoChannel_eq_matrix_apply hRI hIT θ

/-- Constructive structural-scattering interference under `eq:h` when `Θ = -I`:
`h = -2 * (h_RI · h_IT)`. -/
theorem sisoChannel_neg_one {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) :
    sisoChannel hRI hIT (fun _ ↦ -1) = -2 * (hRI ⬝ᵥ hIT) := by
  rw [sisoChannel_def, dotProduct]
  simp only [mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Destructive structural-scattering interference under `eq:h` when `Θ = I`: `h = 0`. -/
theorem sisoChannel_one {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) :
    sisoChannel hRI hIT (fun _ ↦ 1) = 0 := by
  rw [sisoChannel_def, dotProduct]
  simp only [mul_one, neg_add_cancel]

/-- Received signal magnitude doubles under constructive interference (`Θ = -I`) in `eq:h`. -/
theorem norm_sisoChannel_neg_one {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) :
    ‖sisoChannel hRI hIT (fun _ ↦ -1)‖ = 2 * ‖hRI ⬝ᵥ hIT‖ := by
  rw [sisoChannel_neg_one, norm_mul, norm_neg]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]

/-- Maximum co-phased received power under the exact SISO channel (`eq:PR`). -/
def sisoMaxPower {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) : ℝ :=
  (‖hRI ⬝ᵥ hIT‖ + ∑ k, ‖hRI k * hIT k‖) ^ 2

theorem sisoMaxPower_def {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) :
    sisoMaxPower hRI hIT = (‖hRI ⬝ᵥ hIT‖ + ∑ k, ‖hRI k * hIT k‖) ^ 2 := by rfl

/-- Maximum co-phased received power under the approximated SISO channel (`eq:PRprime`). -/
def sisoApproxMaxPower {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) : ℝ :=
  (∑ k, ‖hRI k * hIT k‖) ^ 2

theorem sisoApproxMaxPower_def {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) :
    sisoApproxMaxPower hRI hIT = (∑ k, ‖hRI k * hIT k‖) ^ 2 := by rfl

/-- Relative difference `(p - p') / p` between exact and approximated powers (`eq:delta`). -/
def sisoRelDiff (p p' : ℝ) : ℝ :=
  (p - p') / p

theorem sisoRelDiff_def (p p' : ℝ) : sisoRelDiff p p' = (p - p') / p := by rfl

/-- Passive diagonal RIS phase shifts (`‖θ k‖ ≤ 1`) achieve received power bounded above by
`sisoMaxPower hRI hIT` (`eq:PR`). -/
theorem norm_sisoChannel_sq_le {ιI : Type*} [Fintype ιI]
    (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) (hθ : ∀ k, ‖θ k‖ ≤ 1) :
    ‖sisoChannel hRI hIT θ‖ ^ 2 ≤ sisoMaxPower hRI hIT := by
  rw [sisoChannel_def, sisoMaxPower_def]
  have hnorm : ‖-(hRI ⬝ᵥ hIT) + ∑ k, hRI k * θ k * hIT k‖ ≤
      ‖hRI ⬝ᵥ hIT‖ + ∑ k, ‖hRI k * hIT k‖ := by
    calc
      ‖-(hRI ⬝ᵥ hIT) + ∑ k, hRI k * θ k * hIT k‖
        ≤ ‖-(hRI ⬝ᵥ hIT)‖ + ‖∑ k, hRI k * θ k * hIT k‖ := norm_add_le _ _
      _ ≤ ‖hRI ⬝ᵥ hIT‖ + ∑ k, ‖hRI k * θ k * hIT k‖ := by
          rw [norm_neg]
          gcongr
          exact norm_sum_le _ _
      _ ≤ ‖hRI ⬝ᵥ hIT‖ + ∑ k, ‖hRI k * hIT k‖ := by
          gcongr with k _
          calc
            ‖hRI k * θ k * hIT k‖ = ‖θ k‖ * ‖hRI k * hIT k‖ := by
              rw [norm_mul, norm_mul, norm_mul]
              ring
            _ ≤ 1 * ‖hRI k * hIT k‖ := by
              gcongr
              exact hθ k
            _ = ‖hRI k * hIT k‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Co-phasing unit-modulus diagonal phase shifts achieve `sisoMaxPower hRI hIT` (`eq:PR`). -/
theorem exists_unitPhase_sisoChannel_sq_eq {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) :
    ∃ θ : ιI → ℂ, (∀ k, ‖θ k‖ = 1) ∧ ‖sisoChannel hRI hIT θ‖ ^ 2 = sisoMaxPower hRI hIT := by
  classical
  let s : ℂ := -(hRI ⬝ᵥ hIT)
  let u : ℂ := if s = 0 then 1 else (‖s‖ : ℂ) / s
  have hu_norm : ‖u‖ = 1 := by
    by_cases hs : s = 0
    · simp [u, hs]
    · simp [u, hs, Complex.norm_real, norm_ne_zero_iff.mpr hs]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hu_mul_s : u * s = (‖hRI ⬝ᵥ hIT‖ : ℂ) := by
    by_cases hs : s = 0
    · have hdot : hRI ⬝ᵥ hIT = 0 := neg_eq_zero.mp hs
      simp [u, s, hs, hdot]
    · calc
        u * s = ((‖s‖ : ℂ) / s) * s := by simp [u, hs]
        _ = (‖s‖ : ℂ) := div_mul_cancel₀ _ hs
        _ = (‖hRI ⬝ᵥ hIT‖ : ℂ) := by simp [s, norm_neg]
  let θ : ιI → ℂ := fun k ↦
    let a := hRI k * hIT k
    if a = 0 then 1 else u⁻¹ * (‖a‖ : ℂ) / a
  refine ⟨θ, ?_, ?_⟩
  · intro k
    by_cases ha : hRI k * hIT k = 0
    · simp only [θ, ha, ↓reduceIte, norm_one]
    · have hθk : θ k = u⁻¹ * (‖hRI k * hIT k‖ : ℂ) / (hRI k * hIT k) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h ha
      rw [hθk, norm_div, norm_mul, norm_inv, hu_norm, inv_one, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr ha)
  · have hsum : u * sisoChannel hRI hIT θ =
        ((‖hRI ⬝ᵥ hIT‖ + ∑ k, ‖hRI k * hIT k‖ : ℝ) : ℂ) := by
      rw [sisoChannel_def, mul_add, hu_mul_s, Finset.mul_sum]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases ha : hRI k * hIT k = 0
      · have h1 : hRI k * θ k * hIT k = θ k * (hRI k * hIT k) := by ring
        rw [h1, ha, mul_zero, mul_zero, norm_zero, Complex.ofReal_zero]
      · have h1 : hRI k * θ k * hIT k = (u⁻¹ * (‖hRI k * hIT k‖ : ℂ) / (hRI k * hIT k)) *
            (hRI k * hIT k) := by
          simp only [θ, ha, ↓reduceIte]
          ring
        rw [h1, div_mul_cancel₀ _ ha, ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
    have hnorm : ‖sisoChannel hRI hIT θ‖ = ‖hRI ⬝ᵥ hIT‖ + ∑ k, ‖hRI k * hIT k‖ := by
      have h1 := congrArg norm hsum
      rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg] at h1
      · exact h1
      · positivity
    rw [sisoMaxPower_def, hnorm]

/-- Passive diagonal RIS phase shifts (`‖θ k‖ ≤ 1`) achieve approximated received power
bounded above by `sisoApproxMaxPower hRI hIT` (`eq:PRprime`). -/
theorem norm_sisoApproxChannel_sq_le {ιI : Type*} [Fintype ιI]
    (hRI hIT : ιI → ℂ) (θ : ιI → ℂ) (hθ : ∀ k, ‖θ k‖ ≤ 1) :
    ‖sisoApproxChannel hRI hIT θ‖ ^ 2 ≤ sisoApproxMaxPower hRI hIT := by
  rw [sisoApproxChannel_def, sisoApproxMaxPower_def]
  have hnorm : ‖∑ k, hRI k * θ k * hIT k‖ ≤ ∑ k, ‖hRI k * hIT k‖ := by
    calc
      ‖∑ k, hRI k * θ k * hIT k‖ ≤ ∑ k, ‖hRI k * θ k * hIT k‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖hRI k * hIT k‖ := by
          gcongr with k _
          calc
            ‖hRI k * θ k * hIT k‖ = ‖θ k‖ * ‖hRI k * hIT k‖ := by
              rw [norm_mul, norm_mul, norm_mul]
              ring
            _ ≤ 1 * ‖hRI k * hIT k‖ := by
              gcongr
              exact hθ k
            _ = ‖hRI k * hIT k‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Unit-modulus diagonal phase shifts achieve `sisoApproxMaxPower hRI hIT` (`eq:PRprime`). -/
theorem exists_unitPhase_sisoApproxChannel_sq_eq {ιI : Type*} [Fintype ιI] (hRI hIT : ιI → ℂ) :
    ∃ θ : ιI → ℂ, (∀ k, ‖θ k‖ = 1) ∧
      ‖sisoApproxChannel hRI hIT θ‖ ^ 2 = sisoApproxMaxPower hRI hIT := by
  classical
  let θ : ιI → ℂ := fun k ↦
    let a := hRI k * hIT k
    if a = 0 then 1 else (‖a‖ : ℂ) / a
  refine ⟨θ, ?_, ?_⟩
  · intro k
    by_cases ha : hRI k * hIT k = 0
    · simp only [θ, ha, ↓reduceIte, norm_one]
    · have hθk : θ k = (‖hRI k * hIT k‖ : ℂ) / (hRI k * hIT k) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h ha
      rw [hθk, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr ha)
  · have hsum : sisoApproxChannel hRI hIT θ = ((∑ k, ‖hRI k * hIT k‖ : ℝ) : ℂ) := by
      rw [sisoApproxChannel_def]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases ha : hRI k * hIT k = 0
      · have h1 : hRI k * θ k * hIT k = θ k * (hRI k * hIT k) := by ring
        rw [h1, ha, mul_zero, norm_zero, Complex.ofReal_zero]
      · have h1 : hRI k * θ k * hIT k = ((‖hRI k * hIT k‖ : ℂ) / (hRI k * hIT k)) *
            (hRI k * hIT k) := by
          simp only [θ, ha, ↓reduceIte]
          ring
        rw [h1, div_mul_cancel₀ _ ha]
    have hnorm : ‖sisoApproxChannel hRI hIT θ‖ = ∑ k, ‖hRI k * hIT k‖ := by
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg]
      positivity
    rw [sisoApproxMaxPower_def, hnorm]

/-! ### LoS Channel Typo Counterexample and Repaired Unit-Modulus LoS (`eq:PRprime-los`) -/

/-- Literal real-exponent LoS channel `h_RI` containing the missing `j` typo (`e^{φ_k}`). -/
def losTypoRI {ιI : Type*} (φ : ιI → ℝ) : ιI → ℂ :=
  fun k ↦ Complex.exp (φ k)

theorem losTypoRI_def {ιI : Type*} (φ : ιI → ℝ) :
    losTypoRI φ = fun k ↦ Complex.exp (φ k) := by rfl

@[simp] theorem losTypoRI_apply {ιI : Type*} (φ : ιI → ℝ) (k : ιI) :
    losTypoRI φ k = Complex.exp (φ k) := by rfl

/-- Literal real-exponent LoS channel `h_IT` containing the missing `j` typo (`e^{ψ_k}`). -/
def losTypoIT {ιI : Type*} (ψ : ιI → ℝ) : ιI → ℂ :=
  fun k ↦ Complex.exp (ψ k)

theorem losTypoIT_def {ιI : Type*} (ψ : ιI → ℝ) :
    losTypoIT ψ = fun k ↦ Complex.exp (ψ k) := by rfl

@[simp] theorem losTypoIT_apply {ιI : Type*} (ψ : ιI → ℝ) (k : ιI) :
    losTypoIT ψ k = Complex.exp (ψ k) := by rfl

/-- Counterexample refuting `P_R' = N_I^2` under the literal real-exponent LoS typo. -/
theorem losChannelTypo_counterexample :
    let φ : Fin 1 → ℝ := fun _ ↦ 1
    let ψ : Fin 1 → ℝ := fun _ ↦ 0
    sisoApproxMaxPower (losTypoRI φ) (losTypoIT ψ) ≠ (Fintype.card (Fin 1) : ℝ) ^ 2 := by
  intro φ ψ
  rw [sisoApproxMaxPower_def]
  simp only [φ, ψ, losTypoRI_apply, losTypoIT_apply, Complex.ofReal_one, Complex.ofReal_zero,
    Complex.exp_zero, mul_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Fintype.card_fin, Nat.cast_one, one_pow]
  have hexp : ‖Complex.exp (1 : ℂ)‖ = Real.exp 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos 1).le]
  rw [hexp]
  have hlt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hsq : 1 < (Real.exp 1) ^ 2 := by nlinarith
  exact hsq.ne'

/-- Explicit `[0, 2π)` phase witness for the real-exponent LoS typo counterexample. -/
theorem exists_losChannelTypo_counterexample :
    ∃ (φ ψ : Fin 1 → ℝ),
      (∀ k, φ k ∈ Set.Ico 0 (2 * Real.pi) ∧ ψ k ∈ Set.Ico 0 (2 * Real.pi)) ∧
      sisoApproxMaxPower (losTypoRI φ) (losTypoIT ψ) ≠ (Fintype.card (Fin 1) : ℝ) ^ 2 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, ?_, losChannelTypo_counterexample⟩
  intro _
  have hpi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  exact ⟨⟨zero_le_one, hpi⟩, ⟨le_rfl, by positivity⟩⟩

/-- Repaired unit-modulus LoS channel `h_RI` (`e^{j φ_k}`). -/
def losRI {ιI : Type*} (φ : ιI → ℝ) : ιI → ℂ :=
  fun k ↦ Complex.exp (Complex.I * φ k)

theorem losRI_def {ιI : Type*} (φ : ιI → ℝ) :
    losRI φ = fun k ↦ Complex.exp (Complex.I * φ k) := by rfl

@[simp] theorem losRI_apply {ιI : Type*} (φ : ιI → ℝ) (k : ιI) :
    losRI φ k = Complex.exp (Complex.I * φ k) := by rfl

/-- Repaired unit-modulus LoS channel `h_IT` (`e^{j ψ_k}`). -/
def losIT {ιI : Type*} (ψ : ιI → ℝ) : ιI → ℂ :=
  fun k ↦ Complex.exp (Complex.I * ψ k)

theorem losIT_def {ιI : Type*} (ψ : ιI → ℝ) :
    losIT ψ = fun k ↦ Complex.exp (Complex.I * ψ k) := by rfl

@[simp] theorem losIT_apply {ιI : Type*} (ψ : ιI → ℝ) (k : ιI) :
    losIT ψ k = Complex.exp (Complex.I * ψ k) := by rfl

/-- Every entry of the repaired LoS channel `losRI` has unit modulus. -/
theorem norm_losRI_apply {ιI : Type*} (φ : ιI → ℝ) (k : ιI) :
    ‖losRI φ k‖ = 1 := by
  rw [losRI_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (φ k)

/-- Every entry of the repaired LoS channel `losIT` has unit modulus. -/
theorem norm_losIT_apply {ιI : Type*} (ψ : ιI → ℝ) (k : ιI) :
    ‖losIT ψ k‖ = 1 := by
  rw [losIT_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (ψ k)

/-- Each LoS product term `losRI φ k * losIT ψ k` has unit modulus. -/
theorem norm_losRI_mul_losIT {ιI : Type*} (φ ψ : ιI → ℝ) (k : ιI) :
    ‖losRI φ k * losIT ψ k‖ = 1 := by
  rw [norm_mul, norm_losRI_apply, norm_losIT_apply, one_mul]

/-- Squared modulus of each LoS product term equals `1`. -/
theorem norm_sq_losRI_mul_losIT {ιI : Type*} (φ ψ : ιI → ℝ) (k : ιI) :
    ‖losRI φ k * losIT ψ k‖ ^ 2 = 1 := by
  rw [norm_losRI_mul_losIT, one_pow]

/-- Exact approximated LoS power identity `P_R' = N_I^2` (`eq:PRprime-los`). -/
theorem sisoApproxMaxPower_los {ιI : Type*} [Fintype ιI] (φ ψ : ιI → ℝ) :
    sisoApproxMaxPower (losRI φ) (losIT ψ) = (Fintype.card ιI : ℝ) ^ 2 := by
  rw [sisoApproxMaxPower_def]
  simp only [norm_losRI_mul_losIT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Exact deterministic LoS power identity
(`P_R = |h_RI · h_IT|^2 + N_I^2 + 2 N_I |h_RI · h_IT|`). -/
theorem sisoMaxPower_los {ιI : Type*} [Fintype ιI] (φ ψ : ιI → ℝ) :
    sisoMaxPower (losRI φ) (losIT ψ) =
      ‖losRI φ ⬝ᵥ losIT ψ‖ ^ 2 + (Fintype.card ιI : ℝ) ^ 2 +
        2 * (Fintype.card ιI : ℝ) * ‖losRI φ ⬝ᵥ losIT ψ‖ := by
  rw [sisoMaxPower_def]
  have hsum : ∑ k : ιI, ‖losRI φ k * losIT ψ k‖ = (Fintype.card ιI : ℝ) := by
    simp only [norm_losRI_mul_losIT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum]
  ring

/-- Uniform upper bound `‖losRI φ ⬝ᵥ losIT ψ‖ ≤ N_I` for unit-modulus LoS channels. -/
theorem norm_losDotProduct_le {ιI : Type*} [Fintype ιI] (φ ψ : ιI → ℝ) :
    ‖losRI φ ⬝ᵥ losIT ψ‖ ≤ (Fintype.card ιI : ℝ) := by
  rw [dotProduct]
  calc
    ‖∑ k, losRI φ k * losIT ψ k‖ ≤ ∑ k, ‖losRI φ k * losIT ψ k‖ := norm_sum_le _ _
    _ = (Fintype.card ιI : ℝ) := by
        simp only [norm_losRI_mul_losIT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private theorem measurable_losDotProduct {Ω ιI : Type*} [Fintype ιI] [MeasurableSpace Ω]
    {φ ψ : Ω → ιI → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    Measurable (fun ω ↦ losRI (φ ω) ⬝ᵥ losIT (ψ ω)) := by
  simp only [dotProduct, losRI_apply, losIT_apply]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hφk : Measurable (fun ω ↦ φ ω k) := (measurable_pi_apply k).comp hφ
  have hψk : Measurable (fun ω ↦ ψ ω k) := (measurable_pi_apply k).comp hψ
  exact (by fun_prop : Measurable (fun ω ↦ Complex.exp (Complex.I * (φ ω k : ℂ)))).mul
    (by fun_prop : Measurable (fun ω ↦ Complex.exp (Complex.I * (ψ ω k : ℂ))))

/-- Integrability of `‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖` under any probability measure. -/
theorem integrable_norm_losDotProduct {Ω ιI : Type*} [Fintype ιI]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {φ ψ : Ω → ιI → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    Integrable (fun ω ↦ ‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖) μ := by
  refine Integrable.of_bound ?_ (Fintype.card ιI : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact (measurable_losDotProduct hφ hψ).norm.aestronglyMeasurable
  · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using norm_losDotProduct_le (φ ω) (ψ ω)

/-- Integrability of `‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖ ^ 2` under any probability measure. -/
theorem integrable_norm_sq_losDotProduct {Ω ιI : Type*} [Fintype ιI]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {φ ψ : Ω → ιI → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    Integrable (fun ω ↦ ‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖ ^ 2) μ := by
  refine Integrable.of_bound ?_ ((Fintype.card ιI : ℝ) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact (integrable_norm_losDotProduct μ hφ hψ).aestronglyMeasurable.pow 2
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_losDotProduct_le (φ ω) (ψ ω)) 2

/-- Expectation of the approximated LoS power equals `N_I^2` (`eq:PRprime-los`). -/
theorem integral_sisoApproxMaxPower_los {Ω ιI : Type*} [Fintype ιI]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (φ ψ : Ω → ιI → ℝ) :
    ∫ ω, sisoApproxMaxPower (losRI (φ ω)) (losIT (ψ ω)) ∂μ = (Fintype.card ιI : ℝ) ^ 2 := by
  simp_rw [sisoApproxMaxPower_los]
  simp

/-- Expectation identity for `sisoMaxPower` under unit-modulus LoS channels. -/
theorem integral_sisoMaxPower_los {Ω ιI : Type*} [Fintype ιI]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {φ ψ : Ω → ιI → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫ ω, sisoMaxPower (losRI (φ ω)) (losIT (ψ ω)) ∂μ =
      (∫ ω, ‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖ ^ 2 ∂μ) + (Fintype.card ιI : ℝ) ^ 2 +
        2 * (Fintype.card ιI : ℝ) * (∫ ω, ‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖ ∂μ) := by
  simp_rw [sisoMaxPower_los]
  have h1 := integrable_norm_sq_losDotProduct μ hφ hψ
  have h2 := integrable_const (μ := μ) ((Fintype.card ιI : ℝ) ^ 2)
  have h3 := (integrable_norm_losDotProduct μ hφ hψ).const_mul (2 * (Fintype.card ιI : ℝ))
  have h12 : Integrable (fun ω ↦ ‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖ ^ 2 +
      (Fintype.card ιI : ℝ) ^ 2) μ := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, integral_const_mul]
  simp

/-- Uniform probability measure on `[0, 2π)`. -/
def uniformPhaseMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ico (0 : ℝ) (2 * Real.pi))

theorem uniformPhaseMeasure_def :
    uniformPhaseMeasure = ProbabilityTheory.cond volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := by rfl

/-- `uniformPhaseMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_uniformPhaseMeasure : IsProbabilityMeasure uniformPhaseMeasure := by
  rw [uniformPhaseMeasure_def]
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Ico, sub_zero]
    simp [Real.pi_pos]
  · rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top

/-- The identity random variable is uniformly distributed on `[0, 2π)` under `uniformPhaseMeasure`.
-/
theorem isUniform_uniformPhaseMeasure :
    MeasureTheory.pdf.IsUniform id (Set.Ico (0 : ℝ) (2 * Real.pi)) uniformPhaseMeasure := by
  rw [uniformPhaseMeasure_def]
  exact MeasureTheory.pdf.IsUniform.cond

/-- Any `[0, 2π)`-uniform random phase has law `uniformPhaseMeasure`. -/
theorem hasLaw_uniformPhaseMeasure_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Θ : Ω → ℝ} (hΘ : MeasureTheory.pdf.IsUniform Θ (Set.Ico (0 : ℝ) (2 * Real.pi)) μ) :
    HasLaw Θ uniformPhaseMeasure μ :=
  ⟨hΘ.aemeasurable, hΘ.map_eq⟩

/-- The integral of `e^{j θ}` over `[0, 2π]` vanishes. -/
theorem intervalIntegral_exp_I_mul_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * θ) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ -Complex.I * Complex.exp (Complex.I * t))
        (Complex.exp (Complex.I * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    have h2 := (Complex.hasDerivAt_exp (Complex.I * (θ : ℂ))).comp θ h1
    have h3 := h2.const_mul (-Complex.I)
    simp only [Function.comp_def] at h3
    refine h3.congr_deriv ?_
    calc
      -Complex.I * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I)
        = -(Complex.I * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)) := by ring
      _ = Complex.exp (Complex.I * (θ : ℂ)) := by
          rw [Complex.I_mul_I, neg_neg, one_mul]
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) volume 0
      (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]
  rw [mul_comm Complex.I _, Complex.exp_two_pi_mul_I]
  ring

/-- Expectation of `e^{j θ}` under the uniform probability law on `[0, 2π)` is zero. -/
theorem integral_exp_I_mul_uniformPhaseMeasure :
    ∫ θ, Complex.exp (Complex.I * θ) ∂uniformPhaseMeasure = 0 := by
  rw [uniformPhaseMeasure_def, ProbabilityTheory.cond, integral_smul_measure]
  change _ • ∫ θ in Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * θ) = 0
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral_exp_I_mul_zero_two_pi, smul_zero]

/-- Expectation of `e^{j Θ}` vanishes for any random phase `Θ` uniform on `[0, 2π)`. -/
theorem integral_exp_I_mul_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Θ : Ω → ℝ} (hΘ : HasLaw Θ uniformPhaseMeasure μ) :
    ∫ ω, Complex.exp (Complex.I * Θ ω) ∂μ = 0 := by
  have hcomp := hΘ.integral_comp (f := fun θ : ℝ ↦ Complex.exp (Complex.I * θ))
    (Continuous.aestronglyMeasurable (by fun_prop))
  simpa [Function.comp_def, integral_exp_I_mul_uniformPhaseMeasure] using hcomp

/-- Expectation of each LoS summand `losRI φ k * losIT ψ k` vanishes when `φ k` and `ψ k` are
independent and `φ k` is uniformly distributed on `[0, 2π)`. -/
theorem integral_losEntry_eq_zero {Ω ιI : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {φ ψ : Ω → ιI → ℝ} (k : ιI)
    (hIndep : IndepFun (fun ω ↦ φ ω k) (fun ω ↦ ψ ω k) μ)
    (hφ : HasLaw (fun ω ↦ φ ω k) uniformPhaseMeasure μ)
    (hψ : AEMeasurable (fun ω ↦ ψ ω k) μ) :
    ∫ ω, losRI (φ ω) k * losIT (ψ ω) k ∂μ = 0 := by
  simp only [losRI_apply, losIT_apply]
  have hcont : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
  rw [ProbabilityTheory.IndepFun.integral_fun_comp_mul_comp hIndep hφ.aemeasurable hψ
    hcont.aestronglyMeasurable hcont.aestronglyMeasurable,
    integral_exp_I_mul_of_hasLaw μ hφ, zero_mul]

/-- Each LoS summand has constant unit modulus squared and hence unit variance. -/
theorem integral_norm_sq_losEntry_eq_one {Ω ιI : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (φ ψ : Ω → ιI → ℝ) (k : ιI) :
    ∫ ω, ‖losRI (φ ω) k * losIT (ψ ω) k‖ ^ 2 ∂μ = 1 := by
  simp

private theorem integral_finset_sum_real {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) (f : κ → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact ha_int.add hs_int
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int hs_int, hs_eq]

/-- Under independent mean-zero uniform `[0, 2π)` phases across RIS elements, the exact second
moment of `h_RI · h_IT` is `N_I`. -/
theorem integral_norm_sq_losDotProduct_of_indep {Ω ιI : Type*} [Fintype ιI] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {φ ψ : Ω → ιI → ℝ}
    (hIndepEntries : iIndepFun (fun k ω ↦ (φ ω k, ψ ω k)) μ)
    (hIndepPair : ∀ k, IndepFun (fun ω ↦ φ ω k) (fun ω ↦ ψ ω k) μ)
    (hφ : ∀ k, HasLaw (fun ω ↦ φ ω k) uniformPhaseMeasure μ)
    (hψ : ∀ k, AEMeasurable (fun ω ↦ ψ ω k) μ) :
    ∫ ω, ‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖ ^ 2 ∂μ = (Fintype.card ιI : ℝ) := by
  let Z : ιI → Ω → ℂ := fun k ω ↦ losRI (φ ω) k * losIT (ψ ω) k
  have hZm : ∀ k, AEStronglyMeasurable (Z k) μ := fun k ↦ by
    have hm : Measurable (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.1 : ℂ)) * Complex.exp (Complex.I * (p.2 : ℂ))) := by
      fun_prop
    exact (hm.comp_aemeasurable ((hφ k).aemeasurable.prodMk (hψ k))).aestronglyMeasurable
  have hZint : ∀ k l, Integrable (fun ω ↦ (Z k ω * star (Z l ω)).re) μ := fun k l ↦ by
    refine Integrable.of_bound (((hZm k).mul (hZm l).star).re) 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnorm : ‖Z k ω * star (Z l ω)‖ = 1 := by simp [Z]
    calc
      ‖(Z k ω * star (Z l ω)).re‖ ≤ ‖Z k ω * star (Z l ω)‖ := Complex.abs_re_le_norm _
      _ = 1 := hnorm
  have hcross : ∀ k l, k ≠ l → ∫ ω, (Z k ω * star (Z l ω)).re ∂μ = 0 := by
    intro k l hkl
    have hind : IndepFun (Z k) (fun ω ↦ star (Z l ω)) μ := by
      have hf : Measurable (fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.1 : ℂ)) * Complex.exp (Complex.I * (p.2 : ℂ))) := by
        fun_prop
      have hg : Measurable (fun p : ℝ × ℝ ↦
          star (Complex.exp (Complex.I * (p.1 : ℂ)) * Complex.exp (Complex.I * (p.2 : ℂ)))) := by
        fun_prop
      exact (hIndepEntries.indepFun hkl).comp hf hg
    have hint : Integrable (fun ω ↦ Z k ω * star (Z l ω)) μ := by
      refine Integrable.of_bound ((hZm k).mul (hZm l).star) 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [Z]
    have hmul : ∫ ω, Z k ω * star (Z l ω) ∂μ =
        (∫ ω, Z k ω ∂μ) * (∫ ω, star (Z l ω) ∂μ) :=
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind (hZm k) (hZm l).star
    have hzero : ∫ ω, Z k ω ∂μ = 0 :=
      integral_losEntry_eq_zero μ k (hIndepPair k) (hφ k) (hψ k)
    have hre := congrArg Complex.re hmul
    rw [hzero, zero_mul, Complex.zero_re] at hre
    rw [← RCLike.re_eq_complex_re, integral_re hint, RCLike.re_eq_complex_re]
    exact hre
  have hdiag : ∀ k, ∫ ω, (Z k ω * star (Z k ω)).re ∂μ = 1 := by
    intro k
    have h1 : (fun ω ↦ (Z k ω * star (Z k ω)).re) = fun _ ↦ (1 : ℝ) := by
      ext ω
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      exact norm_sq_losRI_mul_losIT (φ ω) (ψ ω) k
    rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hsq : ∀ ω, ‖losRI (φ ω) ⬝ᵥ losIT (ψ ω)‖ ^ 2 =
      ∑ k : ιI, ∑ l : ιI, (Z k ω * star (Z l ω)).re := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, ← Complex.star_def, dotProduct]
    simp only [Z, star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_comm
  simp_rw [hsq]
  have houter := integral_finset_sum_real Finset.univ
    (fun k ω ↦ ∑ l : ιI, (Z k ω * star (Z l ω)).re)
    (fun k _ ↦ (integral_finset_sum_real Finset.univ (fun l ω ↦ (Z k ω * star (Z l ω)).re)
      (fun l _ ↦ hZint k l)).1)
  rw [houter.2]
  have hinner : ∀ k : ιI, ∫ ω, ∑ l : ιI, (Z k ω * star (Z l ω)).re ∂μ = 1 := by
    intro k
    rw [(integral_finset_sum_real Finset.univ (fun l ω ↦ (Z k ω * star (Z l ω)).re)
      (fun l _ ↦ hZint k l)).2]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ hcross k l hlk.symm)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    exact hdiag k
  simp_rw [hinner]
  simp

/-! ### CLT Complex Gaussian Law `CN(0, N_I)` and Moments (`eq:EPR-los`) -/

/-- Centered complex Gaussian law `CN(0, N_I)` modeling the CLT limit of `h_RI · h_IT`. -/
def cltSumLaw (N_I : ℝ) : Measure (Fin 1 → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (diagonal fun _ ↦ (N_I : ℂ))

theorem cltSumLaw_def (N_I : ℝ) :
    cltSumLaw N_I =
      TauCeti.Probability.properComplexGaussianMeasure 0 (diagonal fun _ ↦ (N_I : ℂ)) := by rfl

/-- `cltSumLaw N_I` is a probability measure on `Fin 1 → ℂ`. -/
instance isProbabilityMeasure_cltSumLaw (N_I : ℝ) : IsProbabilityMeasure (cltSumLaw N_I) := by
  rw [cltSumLaw_def]
  infer_instance

/-- For `0 < N_I`, the scalar `1 × 1` covariance matrix `diag(N_I)` is Hermitian positive
semidefinite. -/
theorem posSemidef_cltCovariance {N_I : ℝ} (hN : 0 < N_I) :
    (diagonal fun _ : Fin 1 ↦ (N_I : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro _
  exact RCLike.nonneg_iff.mpr ⟨hN.le, rfl⟩

/-- First absolute moment `E[|h_RI · h_IT|] = √(π N_I / 4)` under `CN(0, N_I)`. -/
theorem integral_norm_cltSumLaw {N_I : ℝ} (hN : 0 < N_I) :
    ∫ z, ‖z 0‖ ∂cltSumLaw N_I = Real.sqrt (Real.pi / 4 * N_I) := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := diagonal fun _ ↦ (N_I : ℂ)
  have hC : C.PosSemidef := posSemidef_cltCovariance hN
  have hi : 0 < (C 0 0).re := by simp [C, hN]
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure 0 hC 0 hi
  simp only [Pi.zero_apply, sub_zero, C, Matrix.diagonal_apply_eq, Complex.ofReal_re] at hmap
  have hid : ∫ x, x ∂((cltSumLaw N_I).map (fun z ↦ ‖z 0‖)) =
      ∫ z, ‖z 0‖ ∂cltSumLaw N_I := by
    rw [integral_map (Continuous.aemeasurable (by fun_prop)) (by fun_prop)]
  rw [← hid, cltSumLaw_def, hmap, TauCeti.Probability.integral_id_chiMeasure (by norm_num)
    (Real.sqrt_pos.mpr (by positivity))]
  have hgamma32 : Real.Gamma ((2 + 1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    have h1 : (2 + 1 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by ring
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hgamma1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
    norm_num [Real.Gamma_one]
  rw [hgamma32, hgamma1, div_one, ← Real.sqrt_mul (by positivity)]
  have h2 : N_I / 2 * 2 = N_I := by ring
  rw [h2]
  have hsq : Real.sqrt (Real.pi / 4 * N_I) = (1 / 2 : ℝ) * Real.sqrt Real.pi * Real.sqrt N_I := by
    have h4 : Real.pi / 4 * N_I = ((1 / 2 : ℝ) ^ 2 * Real.pi) * N_I := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  ring

/-- Second moment `E[|h_RI · h_IT|^2] = N_I` under `CN(0, N_I)`. -/
theorem integral_norm_sq_cltSumLaw {N_I : ℝ} (hN : 0 < N_I) :
    ∫ z, ‖z 0‖ ^ 2 ∂cltSumLaw N_I = N_I := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := diagonal fun _ ↦ (N_I : ℂ)
  have hC : C.PosSemidef := posSemidef_cltCovariance hN
  simpa [cltSumLaw_def, C] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC 0

/-- Expected received signal power under `CN(0, N_I)` (`eq:EPR-los`):
`E[(|z| + N_I)^2] = N_I^2 + √(π N_I) N_I + N_I`. -/
theorem expectedPower_cltSumLaw {N_I : ℝ} (hN : 0 < N_I) :
    ∫ z, (‖z 0‖ + N_I) ^ 2 ∂cltSumLaw N_I = N_I ^ 2 + Real.sqrt (Real.pi * N_I) * N_I + N_I := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := diagonal fun _ ↦ (N_I : ℂ)
  have hint_sq : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2) (cltSumLaw N_I) := by
    simpa [cltSumLaw_def, C] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 C 0
  have hint_norm : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖) (cltSumLaw N_I) := by
    have h1 := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C 0 1 (by simp)
    exact (h1.integrable le_rfl).norm
  have hint_const : Integrable (fun _ : Fin 1 → ℂ ↦ N_I ^ 2) (cltSumLaw N_I) :=
    integrable_const _
  have hint_12 : Integrable (fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2 + (2 * N_I) * ‖z 0‖)
      (cltSumLaw N_I) := hint_sq.add (hint_norm.const_mul _)
  have hexp : (fun z : Fin 1 → ℂ ↦ (‖z 0‖ + N_I) ^ 2) =
      fun z ↦ ‖z 0‖ ^ 2 + (2 * N_I) * ‖z 0‖ + N_I ^ 2 := by
    ext z
    ring
  rw [hexp, integral_add hint_12 hint_const, integral_add hint_sq (hint_norm.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [integral_norm_sq_cltSumLaw hN, integral_norm_cltSumLaw hN]
  have hsqrt : Real.sqrt (Real.pi / 4 * N_I) = (1 / 2 : ℝ) * Real.sqrt (Real.pi * N_I) := by
    have h4 : Real.pi / 4 * N_I = (1 / 2 : ℝ) ^ 2 * (Real.pi * N_I) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  ring

/-- Closed-form relative difference `δ = (√(π N_I) + 1) / (N_I + √(π N_I) + 1)`. -/
theorem relDiff_cltSumLaw {N_I : ℝ} (hN : 0 < N_I) :
    sisoRelDiff (N_I ^ 2 + Real.sqrt (Real.pi * N_I) * N_I + N_I) (N_I ^ 2) =
      (Real.sqrt (Real.pi * N_I) + 1) / (N_I + Real.sqrt (Real.pi * N_I) + 1) := by
  rw [sisoRelDiff_def]
  have hden : N_I ^ 2 + Real.sqrt (Real.pi * N_I) * N_I + N_I ≠ 0 := by positivity
  have hden2 : N_I + Real.sqrt (Real.pi * N_I) + 1 ≠ 0 := by positivity
  have hne : N_I ≠ 0 := hN.ne'
  field_simp
  ring

/-- Relative difference between exact `CN(0, N_I)` expected power and approximated power `N_I^2`. -/
theorem relDiff_expectedPower_cltSumLaw {N_I : ℝ} (hN : 0 < N_I) :
    sisoRelDiff (∫ z, (‖z 0‖ + N_I) ^ 2 ∂cltSumLaw N_I) (N_I ^ 2) =
      (Real.sqrt (Real.pi * N_I) + 1) / (N_I + Real.sqrt (Real.pi * N_I) + 1) := by
  rw [expectedPower_cltSumLaw hN, relDiff_cltSumLaw hN]

/-- Strict inequality `E[P_R] > E[P_R'] = N_I^2` under `CN(0, N_I)`. -/
theorem expectedPower_gt_approx_cltSumLaw {N_I : ℝ} (hN : 0 < N_I) :
    N_I ^ 2 < ∫ z, (‖z 0‖ + N_I) ^ 2 ∂cltSumLaw N_I := by
  rw [expectedPower_cltSumLaw hN]
  have hnonneg : 0 ≤ Real.sqrt (Real.pi * N_I) * N_I := by positivity
  linarith

/-- Vanishing asymptotic relative difference `δ → 0` as `N_I → ∞`. -/
theorem tendsto_relDiff_cltSumLaw :
    Filter.Tendsto
      (fun N_I : ℝ ↦ (Real.sqrt (Real.pi * N_I) + 1) / (N_I + Real.sqrt (Real.pi * N_I) + 1))
      Filter.atTop (𝓝 0) := by
  have hbound : Filter.Tendsto
      (fun N_I : ℝ ↦ Real.sqrt Real.pi * (Real.sqrt N_I)⁻¹ + N_I⁻¹)
      Filter.atTop (𝓝 0) := by
    have hinv_sqrt : Filter.Tendsto (fun N_I : ℝ ↦ (Real.sqrt N_I)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    simpa using (hinv_sqrt.const_mul (Real.sqrt Real.pi)).add tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N_I hN
    positivity
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N_I hN
    have hle : N_I ≤ N_I + Real.sqrt (Real.pi * N_I) + 1 := by
      have hsq : 0 ≤ Real.sqrt (Real.pi * N_I) := Real.sqrt_nonneg _
      linarith
    have hdiv : (Real.sqrt (Real.pi * N_I) + 1) / (N_I + Real.sqrt (Real.pi * N_I) + 1) ≤
        (Real.sqrt (Real.pi * N_I) + 1) / N_I :=
      div_le_div_of_nonneg_left (by positivity) hN hle
    refine hdiv.trans_eq ?_
    rw [Real.sqrt_mul Real.pi_pos.le]
    have hsqrt_ne : Real.sqrt N_I ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    have hN_eq : N_I = Real.sqrt N_I * Real.sqrt N_I := (Real.mul_self_sqrt hN.le).symm
    calc
      (Real.sqrt Real.pi * Real.sqrt N_I + 1) / N_I
        = (Real.sqrt Real.pi * Real.sqrt N_I) / (Real.sqrt N_I * Real.sqrt N_I) + N_I⁻¹ := by
          rw [add_div, one_div, ← hN_eq]
      _ = Real.sqrt Real.pi * (Real.sqrt N_I)⁻¹ + N_I⁻¹ := by
          rw [mul_div_mul_right _ _ hsqrt_ne, div_eq_mul_inv]

/-- Asymptotic vanishing `sisoRelDiff (E[P_R]) (N_I^2) → 0` as `N_I → ∞`. -/
theorem tendsto_relDiff_expectedPower_cltSumLaw :
    Filter.Tendsto
      (fun N_I : ℝ ↦ sisoRelDiff (∫ z, (‖z 0‖ + N_I) ^ 2 ∂cltSumLaw N_I) (N_I ^ 2))
      Filter.atTop (𝓝 0) := by
  refine tendsto_relDiff_cltSumLaw.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N_I hN
  exact (relDiff_expectedPower_cltSumLaw hN).symm

end Papers.arxiv_2311_10561
