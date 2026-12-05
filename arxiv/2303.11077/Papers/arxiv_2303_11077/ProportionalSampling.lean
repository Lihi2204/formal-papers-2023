module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11077.Defs
public import Papers.arxiv_2303_11077.Smoothing
public import Papers.arxiv_2303_11077.PhaseExtraction
public import Papers.arxiv_2303_11077.AmplitudeAmplification
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Papers.arxiv_2303_11077.HaahAlgebra
import Papers.arxiv_2303_11077.HaahDecomposition
import Papers.arxiv_2303_11077.HaahCompletion

/-!
# Proportional Sampling, Error Bounds, Algorithm 1, and Query Lower Bounds (Section 3)

This module formalizes Section 3 (`\label{sec:prop-sampling}`, `main.tex:314-441`), the enhanced
query-complexity corollary (`main.tex:561-565`), the arbitrary-`η` asymptotic corollary
(`main.tex:569-571`), and joint non-vacuity witnesses for Lorenzo Laneve,
*"Quantum Signal Processing, Phase Extraction, and Proportional Sampling"* (`arXiv:2303.11077`):

- **Phase oracle and `m'`-bit truncation** (`sqrtTrunc`, `truncatedOracle`,
  `propSamplingHermitian`, `hermitianApply_diagonal`, `main.tex:341-373`);
- **Pointwise, sub-normalization, and Total Variation error bounds** (`truncation_sq_error`,
  `fourier_sq_approx_error`, `implemented_weight_error`, `subnormalized_norm_bounds`,
  `normalized_prob_error_bound`, and `tv_distance_of_solvesProportionalSampling` using
  `CslibFrontier.Probability.StatisticalDistance.TotalVariation`, `main.tex:339, 368-404`);
- **Algorithm 1**: `SolvesPropSamplingByQSP`,
  `algorithm_prop_sampling_enhanced` (`Õ(c̄^{-(1/2 + 1/(p+1))} ε^{-1/(p+1)})`),
  `algorithm_prop_sampling_qsp` (`p = 1`, `Õ(c̄⁻¹ ε^{-1/2})`), and `algorithm_prop_sampling_eta`
  (arbitrary `η > 0`, `Õ(c̄^{-(1/2 + η)} ε^{-η})`);
- **Theorem 5 (Classical Query Lower Bound, `main.tex:423-441`)**: both the general adaptive
  **randomized** lower bound `classical_query_lower_bound` on `RandomizedQueryAlg N q` and
  Laneve's balanced even-`N` (`c̄ = 3/16`, `ε = 1/(100 N)`) adversary proof
  `deterministic_query_lower_bound_balanced` on `DeterministicQuerySampler N q`;
- **Joint non-vacuity witnesses** on concrete non-degenerate intended-domain objects.
-/

open scoped Matrix ComplexOrder ENNReal Cslib.Probability.PMF
open LaurentPolynomial

namespace Papers.arxiv_2303_11077

public section

/-! ## Section 1: Phase Oracle, `m'`-Bit Truncation, and Diagonal Spectral Identity -/

/-- The `m'`-bit binary truncation of `√(c x)` (`main.tex:346-354`):
`⌊2^{m'} √(c x)⌋ / 2^{m'}`. -/
@[expose] noncomputable def sqrtTrunc {N : ℕ} (c : Fin N → ℝ) (m' : ℕ) (x : Fin N) : ℝ :=
  (Nat.floor ((2 : ℝ) ^ m' * Real.sqrt (c x)) : ℝ) / (2 : ℝ) ^ m'

/-- The squared truncated oracle value `c̃(x) = (sqrtTrunc c m' x)²` (`main.tex:348-371`). -/
@[expose] noncomputable def truncatedOracle {N : ℕ} (c : Fin N → ℝ) (m' : ℕ) (x : Fin N) : ℝ :=
  (sqrtTrunc c m' x) ^ 2

/-- Bit-precision count `m' = ⌈log(4 / r) / log 2⌉` ensuring `2 · 2^{-m'} ≤ r / 2`
(`main.tex:371-373`). -/
@[expose] noncomputable def truncPrecisionBits (r : ℝ) : ℕ :=
  Nat.ceil (Real.log (4 / r) / Real.log 2)

/-- Diagonal Hermitian matrix `H_c = diag(√(c̃(x)) / 2)` whose phase unitary
`U' = hermitianPhaseUnitary hH` acts as `U'|x⟩ = e^{i π √(c̃(x)) / 2} |x⟩` (`main.tex:348, 362`). -/
@[expose] noncomputable def propSamplingHermitian {N : ℕ} (c : Fin N → ℝ) (m' : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun x ↦ ((sqrtTrunc c m' x / 2 : ℝ) : ℂ))

theorem propSamplingHermitian_isHermitian {N : ℕ} (c : Fin N → ℝ) (m' : ℕ) :
    (propSamplingHermitian c m').IsHermitian := by
  rw [Matrix.IsHermitian, propSamplingHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp

/-- For any real-diagonal Hermitian matrix `H = diag(r x)` and any spectral map `f : ℝ → ℂ`,
`hermitianApply hH f = diag(f (r x))` (valid even with repeated eigenvalues). -/
theorem hermitianApply_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) {H : Matrix ι ι ℂ} (hEq : H = Matrix.diagonal (fun x ↦ ((r x : ℝ) : ℂ)))
    (hH : H.IsHermitian) (f : ℝ → ℂ) :
    hermitianApply hH f = Matrix.diagonal (fun x ↦ f (r x)) := by
  let V : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hV_mul : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hV_mul' : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : H = V * Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) * star V := by
    simpa [V, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have hHV : H * V = V * Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) := by
    calc
      H * V = (V * Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) * star V) * V :=
        congrArg (· * V) hspec
      _ = V * Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hV_mul', Matrix.mul_one]
  have heig_match : ∀ x j : ι, V x j * f (hH.eigenvalues j) = f (r x) * V x j := by
    intro x j
    have hent : (Matrix.diagonal (fun k ↦ ((r k : ℝ) : ℂ)) * V) x j =
        (V * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ))) x j :=
      (congrArg (fun M ↦ (M * V) x j) hEq).symm.trans (congrFun (congrFun hHV x) j)
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
    by_cases hv : V x j = 0
    · simp [hv]
    · have hsub : ((r x : ℂ) - (hH.eigenvalues j : ℂ)) * V x j = 0 := by
        linear_combination hent
      have hrc : (r x : ℂ) = (hH.eigenvalues j : ℂ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hv)
      have hr : r x = hH.eigenvalues j := Complex.ofReal_injective hrc
      rw [hr, mul_comm]
  ext x y
  rw [hermitianApply_eq, Matrix.mul_apply]
  have hterm : ∀ j : ι,
      (V * Matrix.diagonal (fun k ↦ f (hH.eigenvalues k))) x j * (star V) j y =
        f (r x) * (V x j * (star V) j y) := by
    intro j
    rw [Matrix.mul_diagonal, heig_match x j, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
  have hvv : ∑ j : ι, V x j * (star V) j y = (1 : Matrix ι ι ℂ) x y := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hV_mul x) y
  rw [hvv]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- Basic bounds on `sqrtTrunc`: for `0 ≤ c x < 1`, `sqrtTrunc c m' x ∈ [0, √(c x)] ⊆ [0, 1)`
and approximates `√(c x)` within `2^{-m'}`. -/
theorem sqrtTrunc_bounds {N : ℕ} {c : Fin N → ℝ} (m' : ℕ) {x : Fin N}
    (hc1 : c x < 1) :
    0 ≤ sqrtTrunc c m' x ∧
    sqrtTrunc c m' x ≤ Real.sqrt (c x) ∧
    sqrtTrunc c m' x < 1 ∧
    Real.sqrt (c x) - sqrtTrunc c m' x ≤ (2 : ℝ)⁻¹ ^ m' := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m' := by positivity
  have hsq_nn : 0 ≤ Real.sqrt (c x) := Real.sqrt_nonneg _
  have hsq_lt1 : Real.sqrt (c x) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hc1
  have hnn : 0 ≤ sqrtTrunc c m' x := div_nonneg (Nat.cast_nonneg _) h2pos.le
  have hle : sqrtTrunc c m' x ≤ Real.sqrt (c x) := by
    rw [sqrtTrunc, div_le_iff₀ h2pos, mul_comm (Real.sqrt (c x))]
    exact Nat.floor_le (mul_nonneg h2pos.le hsq_nn)
  have hlt1 : sqrtTrunc c m' x < 1 := lt_of_le_of_lt hle hsq_lt1
  have herr : Real.sqrt (c x) - sqrtTrunc c m' x ≤ (2 : ℝ)⁻¹ ^ m' := by
    have hfl : (2 : ℝ) ^ m' * Real.sqrt (c x) - 1 <
        (Nat.floor ((2 : ℝ) ^ m' * Real.sqrt (c x)) : ℝ) :=
      Nat.sub_one_lt_floor _
    rw [sqrtTrunc, inv_pow, ← one_div, sub_le_iff_le_add]
    have hdiv : 1 / (2 : ℝ) ^ m' +
        (Nat.floor ((2 : ℝ) ^ m' * Real.sqrt (c x)) : ℝ) / (2 : ℝ) ^ m' =
        ((Nat.floor ((2 : ℝ) ^ m' * Real.sqrt (c x)) : ℝ) + 1) / (2 : ℝ) ^ m' := by ring
    rw [hdiv, le_div_iff₀ h2pos, mul_comm]
    linarith
  exact ⟨hnn, hle, hlt1, herr⟩

/-- **Section 3.2 truncation error bound (`main.tex:370-372`)**:
`|c̃(x) - c(x)| ≤ 2 · 2^{-m'}` whenever `0 ≤ c(x) < 1`. -/
theorem truncation_sq_error {N : ℕ} {c : Fin N → ℝ} (m' : ℕ) {x : Fin N}
    (hc0 : 0 ≤ c x) (hc1 : c x < 1) :
    |truncatedOracle c m' x - c x| ≤ 2 * (2 : ℝ)⁻¹ ^ m' := by
  rcases sqrtTrunc_bounds m' hc1 with ⟨hnn, hle, hlt1, herr⟩
  have hsq_lt1 : Real.sqrt (c x) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hc1
  have hdiff : truncatedOracle c m' x - c x =
      -(Real.sqrt (c x) + sqrtTrunc c m' x) * (Real.sqrt (c x) - sqrtTrunc c m' x) := by
    rw [truncatedOracle]
    have hsq : Real.sqrt (c x) ^ 2 = c x := Real.sq_sqrt hc0
    nlinarith
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
  have hsum_le2 : Real.sqrt (c x) + sqrtTrunc c m' x ≤ 2 := by linarith
  exact mul_le_mul hsum_le2 herr (by linarith) zero_le_two

/-- `truncPrecisionBits r` achieves `2 · 2^{-m'} ≤ r / 2` for every `r > 0` (`main.tex:371-373`). -/
theorem truncPrecisionBits_bound {r : ℝ} (hr : 0 < r) :
    2 * (2 : ℝ)⁻¹ ^ truncPrecisionBits r ≤ r / 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_ge : Real.log (4 / r) / Real.log 2 ≤ (truncPrecisionBits r : ℝ) := Nat.le_ceil _
  have hmul : Real.log (4 / r) ≤ (truncPrecisionBits r : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hm_ge
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log (div_pos (by norm_num) hr)] at hexp
  have h2pow : Real.exp ((truncPrecisionBits r : ℝ) * Real.log 2) =
      (2 : ℝ) ^ truncPrecisionBits r := by
    rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]
  rw [h2pow] at hexp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ truncPrecisionBits r := by positivity
  rw [inv_pow]
  have hstep : 4 / r ≤ (2 : ℝ) ^ truncPrecisionBits r := hexp
  have h4 : 4 ≤ (2 : ℝ) ^ truncPrecisionBits r * r := (div_le_iff₀ hr).mp hstep
  have hinv : 2 * ((2 : ℝ) ^ truncPrecisionBits r)⁻¹ * (2 : ℝ) ^ truncPrecisionBits r = 2 := by
    field_simp [h2pos.ne']
  nlinarith

/-! ## Section 2: Pointwise Approximation Error, Sub-Normalization, and TV Distance -/

/-- **Section 3.2 squared Fourier approximation error (`main.tex:374-378`)**:
if `0 ≤ t < 1`, `ε' ≤ 1`, and `|y - t / 2| ≤ ε' / 16`, then `|y² - t² / 4| ≤ ε' / 8`. -/
theorem fourier_sq_approx_error {t y ε' : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hε'1 : ε' ≤ 1) (hy : |y - t / 2| ≤ ε' / 16) :
    |y ^ 2 - t ^ 2 / 4| ≤ ε' / 8 := by
  have hfac : y ^ 2 - t ^ 2 / 4 = (y + t / 2) * (y - t / 2) := by ring
  rw [hfac, abs_mul]
  have hsum : |y + t / 2| ≤ 2 := by
    have hsplit : y + t / 2 = (y - t / 2) + t := by ring
    rw [hsplit]
    calc
      |(y - t / 2) + t| ≤ |y - t / 2| + |t| := abs_add_le _ _
      _ = |y - t / 2| + t := by rw [abs_of_nonneg ht0]
      _ ≤ ε' / 16 + 1 := by linarith
      _ ≤ 2 := by linarith
  calc
    |y + t / 2| * |y - t / 2| ≤ 2 * (ε' / 16) :=
      mul_le_mul hsum hy (abs_nonneg _) zero_le_two
    _ = ε' / 8 := by ring

/-- **Section 3.2 combined oracle implementation error (`main.tex:384-387`)**:
combining truncation error `|c̃ - c| ≤ ε' / 2` and squared Fourier error `|y² - c̃ / 4| ≤ ε' / 8`
yields `|4 y² - c| ≤ ε'`. -/
theorem implemented_weight_error {c c_tilde y ε' : ℝ}
    (htrunc : |c_tilde - c| ≤ ε' / 2) (hfourier : |y ^ 2 - c_tilde / 4| ≤ ε' / 8) :
    |4 * y ^ 2 - c| ≤ ε' := by
  have hsplit : 4 * y ^ 2 - c = 4 * (y ^ 2 - c_tilde / 4) + (c_tilde - c) := by ring
  rw [hsplit]
  calc
    |4 * (y ^ 2 - c_tilde / 4) + (c_tilde - c)|
      ≤ |4 * (y ^ 2 - c_tilde / 4)| + |c_tilde - c| := abs_add_le _ _
    _ = 4 * |y ^ 2 - c_tilde / 4| + |c_tilde - c| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ 4 * (ε' / 8) + ε' / 2 := by linarith
    _ = ε' := by ring

/-- **Section 3.3 sub-normalized state norm bounds (`main.tex:393-396`)**:
if `|s(x) - c(x)| ≤ ε'` for all `x`, then
`¼ (c̄ - ε') ≤ (1 / (4 N)) ∑_x s(x) ≤ ¼ (c̄ + ε')`. -/
theorem subnormalized_norm_bounds {N : ℕ} (hN : 0 < N)
    (inst : ProportionalSamplingInstance N) {s : Fin N → ℝ} {ε' : ℝ}
    (hs : ∀ x, |s x - inst.oracle x| ≤ ε') :
    (inst.avgOracle - ε') / 4 ≤ (1 / (4 * (N : ℝ))) * ∑ x : Fin N, s x ∧
    (1 / (4 * (N : ℝ))) * ∑ x : Fin N, s x ≤ (inst.avgOracle + ε') / 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlow : ∀ x : Fin N, inst.oracle x - ε' ≤ s x := fun x ↦ by
    have := (abs_le.mp (hs x)).1; linarith
  have hhigh : ∀ x : Fin N, s x ≤ inst.oracle x + ε' := fun x ↦ by
    have := (abs_le.mp (hs x)).2; linarith
  have hsum_low : inst.totalWeight - (N : ℝ) * ε' ≤ ∑ x : Fin N, s x := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hlow x
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    exact h
  have hsum_high : ∑ x : Fin N, s x ≤ inst.totalWeight + (N : ℝ) * ε' := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hhigh x
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    exact h
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  constructor
  · have h1 : (inst.avgOracle - ε') / 4 =
        (1 / (4 * (N : ℝ))) * (inst.totalWeight - (N : ℝ) * ε') := by
      rw [ProportionalSamplingInstance.avgOracle_eq_div]; field_simp [hN_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hsum_low (by positivity)
  · have h2 : (inst.avgOracle + ε') / 4 =
        (1 / (4 * (N : ℝ))) * (inst.totalWeight + (N : ℝ) * ε') := by
      rw [ProportionalSamplingInstance.avgOracle_eq_div]; field_simp [hN_pos.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_left hsum_high (by positivity)

/-- **Section 3.3 post-amplification probability error bound (`main.tex:398-403`)**:
if `s(x) ≥ 0`, `|s(x) - c(x)| ≤ ε'`, and `ε' ≤ c̄ ε / 2` with `0 < ε ≤ 1`, then `∑_x s(x) > 0`
and the normalized distribution `P(x) = s(x) / ∑_y s(y)` solves `SolvesProportionalSampling inst ε`.
-/
theorem normalized_prob_error_bound {N : ℕ} (hN : 0 < N)
    (inst : ProportionalSamplingInstance N) {s : Fin N → ℝ} {ε ε' : ℝ}
    (hε1 : ε ≤ 1) (hε'_le : ε' ≤ inst.avgOracle * ε / 2)
    (hs_nn : ∀ x, 0 ≤ s x) (hs_err : ∀ x, |s x - inst.oracle x| ≤ ε') :
    0 < ∑ x : Fin N, s x ∧
    SolvesProportionalSampling inst ε (fun x ↦ s x / ∑ y : Fin N, s y) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcbar_pos : 0 < inst.avgOracle := div_pos inst.sum_pos hN_pos
  have hε'_half : ε' ≤ inst.avgOracle / 2 := by nlinarith
  have hε'_nn : 0 ≤ ε' := le_trans (abs_nonneg _) (hs_err ⟨0, hN⟩)
  set sStar : ℝ := ∑ y : Fin N, s y
  set cStar : ℝ := inst.totalWeight
  have hcStar_eq : cStar = (N : ℝ) * inst.avgOracle := by
    dsimp only [cStar]
    rw [ProportionalSamplingInstance.avgOracle_eq_div]
    field_simp [hN_pos.ne']
  have hsum_diff : |sStar - cStar| ≤ (N : ℝ) * ε' := by
    have heq : sStar - cStar = ∑ y : Fin N, (s y - inst.oracle y) := by
      simp only [sStar, cStar, ProportionalSamplingInstance.totalWeight_eq_sum,
        Finset.sum_sub_distrib]
    rw [heq]
    calc
      |∑ y : Fin N, (s y - inst.oracle y)|
        ≤ ∑ y : Fin N, |s y - inst.oracle y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y : Fin N, ε' := Finset.sum_le_sum fun y _ ↦ hs_err y
      _ = (N : ℝ) * ε' := by simp
  have hsStar_pos : 0 < sStar := by
    have hlow := (abs_le.mp hsum_diff).1
    nlinarith
  refine ⟨hsStar_pos, fun x ↦ div_nonneg (hs_nn x) hsStar_pos.le, ?_, fun x ↦ ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hsStar_pos.ne'
  · have hcStar_pos : 0 < cStar := inst.sum_pos
    have hsplit : s x / sStar - inst.targetProb x =
        (s x / sStar) * ((cStar - sStar) / cStar) + (s x - inst.oracle x) / cStar := by
      change s x / sStar - inst.oracle x / cStar =
        (s x / sStar) * ((cStar - sStar) / cStar) + (s x - inst.oracle x) / cStar
      field_simp [hsStar_pos.ne', hcStar_pos.ne']
      ring
    have hsx_le : s x / sStar ≤ 1 := by
      rw [div_le_one hsStar_pos]
      exact Finset.single_le_sum (f := s) (fun y _ ↦ hs_nn y) (Finset.mem_univ x)
    rw [hsplit]
    calc
      |(s x / sStar) * ((cStar - sStar) / cStar) + (s x - inst.oracle x) / cStar|
        ≤ |(s x / sStar) * ((cStar - sStar) / cStar)| + |(s x - inst.oracle x) / cStar| :=
          abs_add_le _ _
      _ = (s x / sStar) * (|sStar - cStar| / cStar) + |s x - inst.oracle x| / cStar := by
          rw [abs_mul, abs_div, abs_div, abs_div, abs_of_nonneg (hs_nn x),
            abs_of_pos hsStar_pos, abs_of_pos hcStar_pos, abs_sub_comm]
      _ ≤ 1 * (((N : ℝ) * ε') / cStar) + ε' / cStar := by
          refine add_le_add ?_ (div_le_div_of_nonneg_right (hs_err x) inst.sum_pos.le)
          exact mul_le_mul hsx_le (div_le_div_of_nonneg_right hsum_diff inst.sum_pos.le)
            (div_nonneg (abs_nonneg _) inst.sum_pos.le) zero_le_one
      _ = ((N : ℝ) * ε' + ε') / ((N : ℝ) * inst.avgOracle) := by rw [hcStar_eq]; ring
      _ ≤ (2 * (N : ℝ) * ε') / ((N : ℝ) * inst.avgOracle) := by
          refine div_le_div_of_nonneg_right ?_ (mul_pos hN_pos hcbar_pos).le
          nlinarith
      _ = 2 * ε' / inst.avgOracle := by field_simp [hN_pos.ne', hcbar_pos.ne']
      _ ≤ ε := by rw [div_le_iff₀ hcbar_pos]; linarith

/-- **Total Variation Distance Reduction (`main.tex:339`)** using
`CslibFrontier.Probability.StatisticalDistance.TotalVariation`:
solving `SolvesProportionalSampling inst (ε / N) P` implies total variation distance
`dist μ inst.targetPMF ≤ ε / 2` (hence `≤ ε`), `tvDist μ.toMeasure inst.targetPMF.toMeasure ≤ ε`,
and `Cslib.Probability.CloseTo μ inst.targetPMF (ENNReal.ofReal ε)`. -/
theorem tv_distance_of_solvesProportionalSampling {N : ℕ} (hN : 0 < N)
    (inst : ProportionalSamplingInstance N) {ε : ℝ} (hε : 0 ≤ ε)
    {P : Fin N → ℝ} (hP : SolvesProportionalSampling inst (ε / (N : ℝ)) P) :
    let μ : PMF (Fin N) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (P x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hP.1 x), hP.2.1, ENNReal.ofReal_one])
    dist μ inst.targetPMF ≤ ε / 2 ∧
    MeasureTheory.tvDist μ.toMeasure inst.targetPMF.toMeasure ≤ ε ∧
    Cslib.Probability.CloseTo μ inst.targetPMF (ENNReal.ofReal ε) := by
  intro μ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdist : dist μ inst.targetPMF ≤ ε / 2 := by
    rw [Cslib.Probability.PMF.dist_eq]
    have hterm : ∀ x : Fin N, |(μ x).toReal - (inst.targetPMF x).toReal| ≤ ε / (N : ℝ) := by
      intro x
      simp only [μ, PMF.ofFintype_apply, targetPMF_apply]
      rw [ENNReal.toReal_ofReal (hP.1 x),
        ENNReal.toReal_ofReal (show 0 ≤ inst.targetProb x from
          div_nonneg (inst.nonneg x) inst.sum_pos.le)]
      exact hP.2.2 x
    have hsum : ∑ x : Fin N, |(μ x).toReal - (inst.targetPMF x).toReal| ≤ ε := by
      calc
        ∑ x : Fin N, |(μ x).toReal - (inst.targetPMF x).toReal|
          ≤ ∑ _x : Fin N, (ε / (N : ℝ)) := Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (N : ℝ) * (ε / (N : ℝ)) := by simp
        _ = ε := mul_div_cancel₀ ε hN_pos.ne'
    linarith
  have htv : MeasureTheory.tvDist μ.toMeasure inst.targetPMF.toMeasure ≤ ε := by
    have h2 := Cslib.Probability.PMF.dist_eq_tvDist_toMeasure_div_two μ inst.targetPMF
    linarith
  have hclose : Cslib.Probability.CloseTo μ inst.targetPMF (ENNReal.ofReal ε) :=
    (Cslib.Probability.closeTo_ofReal_iff_dist_le hε).mpr (by linarith)
  exact ⟨hdist, htv, hclose⟩

/-! ## Section 3: Algorithm 1 — Quantum Proportional Sampling -/

/-- Existence of an explicit QSP + LCU + Amplitude Amplification circuit of QSP degree `≤ d`
solving Proportional Sampling for `inst` to error `ε` with constant success probability `≥ 5/8`
and at most `π √2 / √c̄ + 1` amplitude-amplification calls. -/
@[expose] def SolvesPropSamplingByQSP {N : ℕ} (inst : ProportionalSamplingInstance N)
    (d : ℕ) (ε : ℝ) : Prop :=
  let U' : Matrix (Fin N) (Fin N) ℂ :=
    hermitianPhaseUnitary
      (propSamplingHermitian_isHermitian inst.oracle
        (truncPrecisionBits (inst.avgOracle * ε / 2)))
  ∃ (Qs₀ Qs₁ : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀₀ Q₀₁ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
    Qs₀.length ≤ d ∧
    Qs₁.length ≤ d ∧
    let C_U := lcuSumCircuit (qetCircuit Qs₀ Q₀₀ U') (qetCircuit Qs₁ Q₀₁ U')
    let θ : ℝ := Real.arcsin (aaAmplitude C_U)
    let k : ℕ := Nat.floor (Real.pi / (4 * θ))
    let U_amp := aaIterate C_U ^ k * C_U
    let ψ_k :=
      Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ) U_amp (initialAmpState N)
    U_amp ∈ Matrix.unitaryGroup ((Bool × Bool) × Fin N) ℂ ∧
    ‖ψ_k‖ = 1 ∧
    (5 / 8 : ℝ) ≤ Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N) ∧
    SolvesProportionalSampling inst ε
      (fun x : Fin N ↦
        ‖ψ_k.ofLp ((false, false), x)‖ ^ 2 /
          Cslib.Quantum.measureProb ψ_k (ancillaGoodSet N)) ∧
    ((2 * k + 1 : ℕ) : ℝ) ≤ Real.pi * Real.sqrt 2 / Real.sqrt inst.avgOracle + 1

/-- **Enhanced Algorithm 1 (`\label{alg:prop-sampling-qsp}`, `main.tex:405-420, 561-565`)**:
For any `N > 0`, proportional sampling instance `inst`, smoothness order `p ≥ 1`, and accuracy
`0 < ε ≤ 1`, setting `ε' = c̄ ε / 2`, `η = ε' / 80`, `m' = truncPrecisionBits ε'`, and
`d = approxDegree p (π/2) η`, the QSP + LCU + Amplitude Amplification circuit `U_amp = Q^k C_U`
built from `U' = hermitianPhaseUnitary (propSamplingHermitian_isHermitian inst.oracle m')`:
1. is unitary on `(Bool × Bool) × Fin N` with `Qs₀.length ≤ d` and `Qs₁.length ≤ d`;
2. succeeds (measuring `|00⟩` on the two ancilla qubits) with constant probability `≥ 5/8`;
3. outputs a conditioned distribution solving `SolvesProportionalSampling inst ε` (matching
   `Cslib.Quantum.measure`);
4. uses `2k + 1 ≤ π √2 / √c̄ + 1 = O(c̄^{-1/2})` calls to `C_U`/`C_U†` and polynomial degree
   `d = Õ(A_p (√2)^p (c̄ ε)^{-1/(p+1)})`, for total oracle query complexity
   `Õ(c̄^{-(1/2 + 1/(p+1))} ε^{-1/(p+1)})`. -/
theorem algorithm_prop_sampling_enhanced {N : ℕ} (hN : 0 < N)
    (inst : ProportionalSamplingInstance N) {p : ℕ} (hp : 1 ≤ p)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let d : ℕ := approxDegree p (Real.pi / 2) (inst.avgOracle * ε / 160)
    let X₀ : ℝ :=
      (jacksonConst p * (Real.sqrt 2) ^ p / (Real.pi / 2)) *
        (160 / (inst.avgOracle * ε)) ^ (1 / ((p : ℝ) + 1))
    SolvesPropSamplingByQSP inst d ε ∧
      (d : ℝ) ≤ 5 * max X₀ (Real.exp 1) * Real.log (max X₀ (Real.exp 1)) := by
  intro d X₀
  set ε' : ℝ := inst.avgOracle * ε / 2
  set η : ℝ := inst.avgOracle * ε / 160
  set m' : ℕ := truncPrecisionBits ε'
  let U' : Matrix (Fin N) (Fin N) ℂ :=
    hermitianPhaseUnitary (propSamplingHermitian_isHermitian inst.oracle m')
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcbar_pos : 0 < inst.avgOracle := div_pos inst.sum_pos hN_pos
  have hcbar_lt1 : inst.avgOracle < 1 := by
    rw [ProportionalSamplingInstance.avgOracle_eq_div, div_lt_one hN_pos]
    calc
      inst.totalWeight = ∑ x : Fin N, inst.oracle x := inst.totalWeight_eq_sum
      _ < ∑ _x : Fin N, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
            fun x _ ↦ inst.lt_one x
      _ = (N : ℝ) := by simp
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le_half : ε' ≤ inst.avgOracle / 2 := by simp only [ε']; nlinarith
  have hε'_le1 : ε' ≤ 1 := by linarith
  have hη_pos : 0 < η := by positivity
  have hδ0 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hδpi : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hH := propSamplingHermitian_isHermitian inst.oracle m'
  rcases exists_qsp_lcu_block_encoding_smoothedPhase hp hδ0 hδpi hη_pos hH with
    ⟨Qs₀, Qs₁, Q₀₀, Q₀₁, hlen₀, hlen₁, hCU_u, hblock, herr, him0⟩
  have hdeg_bd := (theorem_phase_extraction_jackson_rate_enhanced hp hδ0 hδpi hη_pos).2.2.2
  set C_U := lcuSumCircuit (qetCircuit Qs₀ Q₀₀ U') (qetCircuit Qs₁ Q₀₁ U')
  set γ : ℝ := 1 / (1 + 4 * η)
  set f_impl : Fin N → ℝ := fun x ↦
    γ * (fourierPartialSum (smoothedPhase p (Real.pi / 2)) d
      (Real.pi * (sqrtTrunc inst.oracle m' x / 2))).re
  set s : Fin N → ℝ := fun x ↦ 4 * f_impl x ^ 2
  -- Diagonal evaluation of the ancilla block of C_U
  have hblock_diag : ancillaBlock C_U (false, false) =
      Matrix.diagonal (fun x : Fin N ↦ (f_impl x : ℂ)) := by
    rw [hblock, hermitianApply_diagonal (fun x ↦ sqrtTrunc inst.oracle m' x / 2)
      (H := propSamplingHermitian inst.oracle m') rfl hH]
    congr 1; funext x
    rw [laurentEvalCircle_fourierLaurentPoly_exp]
    have hre : fourierPartialSum (smoothedPhase p (Real.pi / 2)) d
        (Real.pi * (sqrtTrunc inst.oracle m' x / 2)) =
        ((fourierPartialSum (smoothedPhase p (Real.pi / 2)) d
          (Real.pi * (sqrtTrunc inst.oracle m' x / 2))).re : ℂ) :=
      Complex.ext rfl (by simpa using him0 (Real.pi * (sqrtTrunc inst.oracle m' x / 2)))
    rw [hre, ← Complex.ofReal_mul]
  -- Pointwise error |s x - c x| ≤ ε' for all x
  have hs_err : ∀ x : Fin N, |s x - inst.oracle x| ≤ ε' := by
    intro x
    rcases sqrtTrunc_bounds m' (inst.lt_one x) with ⟨ht_nn, _, ht_lt1, _⟩
    have harg1 : -Real.pi + Real.pi / 2 ≤ Real.pi * (sqrtTrunc inst.oracle m' x / 2) := by
      have : 0 ≤ Real.pi * (sqrtTrunc inst.oracle m' x / 2) := by positivity
      linarith [Real.pi_pos]
    have harg2 : Real.pi * (sqrtTrunc inst.oracle m' x / 2) ≤ Real.pi - Real.pi / 2 := by
      nlinarith [Real.pi_pos]
    have hg_eq : smoothedPhase p (Real.pi / 2) (Real.pi * (sqrtTrunc inst.oracle m' x / 2)) =
        sqrtTrunc inst.oracle m' x / 2 := by
      rw [smoothedPhase_eq_div_pi hδ0 hδpi harg1 harg2, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    have hf_err : |f_impl x - sqrtTrunc inst.oracle m' x / 2| ≤ ε' / 16 := by
      have h1 := herr (Real.pi * (sqrtTrunc inst.oracle m' x / 2))
      rw [hg_eq] at h1
      have h5η : 5 * η = ε' / 16 := by simp only [η, ε']; ring
      linarith
    have hfour_err : |f_impl x ^ 2 - truncatedOracle inst.oracle m' x / 4| ≤ ε' / 8 :=
      fourier_sq_approx_error ht_nn ht_lt1 hε'_le1 hf_err
    have htrunc_err : |truncatedOracle inst.oracle m' x - inst.oracle x| ≤ ε' / 2 :=
      le_trans (truncation_sq_error m' (inst.nonneg x) (inst.lt_one x))
        (truncPrecisionBits_bound hε'_pos)
    exact implemented_weight_error htrunc_err hfour_err
  -- Evaluate ‖(ancillaBlock C_U (false, false) |+⟩)_x‖² = s(x) / (4 N)
  have hvec_coord : ∀ x : Fin N,
      ‖(Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (ancillaBlock C_U (false, false))
        (uniformSuperposition N)).ofLp x‖ ^ 2 = s x / (4 * (N : ℝ)) := by
    intro x
    rw [Matrix.ofLp_toEuclideanCLM, hblock_diag, Matrix.mulVec_diagonal]
    simp only [uniformSuperposition_ofLp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), s]
    field_simp [hN_pos.ne']
  have hσ_sq_eq : aaAmplitude C_U ^ 2 = (1 / (4 * (N : ℝ))) * ∑ x : Fin N, s x := by
    rw [aaAmplitude_sq_eq_ancillaBlock_norm_sq, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_congr rfl fun x _ ↦ hvec_coord x, ← Finset.sum_div]
    ring
  have hsub_bds := subnormalized_norm_bounds hN inst hs_err
  have hσ_sq_lb : inst.avgOracle / 8 ≤ aaAmplitude C_U ^ 2 := by
    rw [hσ_sq_eq]; linarith [hsub_bds.1]
  have hσ_sq_ub : aaAmplitude C_U ^ 2 ≤ 3 / 8 := by
    rw [hσ_sq_eq]; linarith [hsub_bds.2]
  have hσ_pos : 0 < aaAmplitude C_U := by
    by_contra hle
    push Not at hle
    have h0 : aaAmplitude C_U = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hσ_sq_lb
    linarith
  -- Apply Appendix B amplitude amplification!
  rcases amplitude_amplification_success_and_queries hN hCU_u hσ_pos hσ_sq_ub with
    ⟨hU_amp_u, hnorm, hq_bd, hprob_lb, hcond, _⟩
  have hnorm_prob := normalized_prob_error_bound hN inst hε1 le_rfl
    (fun x ↦ by positivity) hs_err
  -- Show the conditioned output distribution equals s x / ∑ y, s y
  have hcond_eq : (fun x : Fin N ↦
      ‖(Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
        (aaIterate C_U ^ Nat.floor (Real.pi / (4 * Real.arcsin (aaAmplitude C_U))) * C_U)
        (initialAmpState N)).ofLp ((false, false), x)‖ ^ 2 /
        Cslib.Quantum.measureProb
          (Matrix.toEuclideanCLM (n := (Bool × Bool) × Fin N) (𝕜 := ℂ)
            (aaIterate C_U ^ Nat.floor (Real.pi / (4 * Real.arcsin (aaAmplitude C_U))) * C_U)
            (initialAmpState N)) (ancillaGoodSet N)) =
      fun x : Fin N ↦ s x / ∑ y : Fin N, s y := by
    funext x
    rw [hcond x, hvec_coord x, hσ_sq_eq]
    have hs_pos : ∑ y : Fin N, s y ≠ 0 := hnorm_prob.1.ne'
    field_simp [hN_pos.ne', hs_pos]
  -- Convert O(1/σ) into π √2 / √c̄ + 1
  have hσ_lb : Real.sqrt inst.avgOracle / (2 * Real.sqrt 2) ≤ aaAmplitude C_U := by
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [← sq_le_sq₀ (by positivity) hσ_pos.le, div_pow, Real.sq_sqrt hcbar_pos.le, h8]
    exact hσ_sq_lb
  have hrep_bd : ((2 * Nat.floor (Real.pi / (4 * Real.arcsin (aaAmplitude C_U))) + 1 : ℕ) : ℝ) ≤
      Real.pi * Real.sqrt 2 / Real.sqrt inst.avgOracle + 1 := by
    have hdiv : Real.pi / (2 * aaAmplitude C_U) ≤
        Real.pi * Real.sqrt 2 / Real.sqrt inst.avgOracle := by
      have h2σ : Real.sqrt inst.avgOracle / Real.sqrt 2 ≤ 2 * aaAmplitude C_U := by
        have := mul_le_mul_of_nonneg_left hσ_lb zero_le_two
        have heq : 2 * (Real.sqrt inst.avgOracle / (2 * Real.sqrt 2)) =
            Real.sqrt inst.avgOracle / Real.sqrt 2 := by
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
        linarith
      have hle := div_le_div_of_nonneg_left Real.pi_pos.le
        (div_pos (Real.sqrt_pos.mpr hcbar_pos) (Real.sqrt_pos.mpr zero_lt_two)) h2σ
      have heq : Real.pi / (Real.sqrt inst.avgOracle / Real.sqrt 2) =
          Real.pi * Real.sqrt 2 / Real.sqrt inst.avgOracle := by
        rw [div_div_eq_mul_div]
      linarith
    linarith
  have hX0_eq : 1 / η = 160 / (inst.avgOracle * ε) := by
    simp only [η]; field_simp [hcbar_pos.ne', hε0.ne']
  refine ⟨⟨Qs₀, Qs₁, Q₀₀, Q₀₁, hlen₀, hlen₁, hU_amp_u, hnorm, hprob_lb, ?_, hrep_bd⟩, ?_⟩
  · rw [hcond_eq]; exact hnorm_prob.2
  · simpa only [X₀, hX0_eq] using hdeg_bd

/-- **Base Algorithm 1 (`\label{alg:prop-sampling-qsp}`, `main.tex:405-420`, `p = 1`)**:
solves Proportional Sampling to accuracy `0 < ε ≤ 1` with constant success probability `≥ 5/8`,
`O(1 / √c̄)` amplitude-amplification repetitions, and degree `d = Õ(√(1 / (c̄ ε)))`, giving total
oracle query complexity `Õ(c̄⁻¹ ε^{-1/2})`. -/
theorem algorithm_prop_sampling_qsp {N : ℕ} (hN : 0 < N)
    (inst : ProportionalSamplingInstance N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let d : ℕ := approxDegree 1 (Real.pi / 2) (inst.avgOracle * ε / 160)
    let X₁ : ℝ :=
      (jacksonConst 1 * Real.sqrt 2 / (Real.pi / 2)) * Real.sqrt (160 / (inst.avgOracle * ε))
    SolvesPropSamplingByQSP inst d ε ∧
      (d : ℝ) ≤ 5 * max X₁ (Real.exp 1) * Real.log (max X₁ (Real.exp 1)) := by
  have h := algorithm_prop_sampling_enhanced hN inst (p := 1) le_rfl hε0 hε1
  have hsqrt : (160 / (inst.avgOracle * ε)) ^ (1 / ((1 : ℝ) + 1)) =
      Real.sqrt (160 / (inst.avgOracle * ε)) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  simpa only [pow_one, Nat.cast_one, hsqrt] using h

/-- **Arbitrary-`η` Corollary (`main.tex:569-571`)**:
for any fixed `η_exp > 0`, there is a smoothness order `p` (`p = max 1 ⌈1 / η_exp⌉`) such that
for every `N > 0`, `inst : ProportionalSamplingInstance N`, and `0 < ε ≤ 1`, Algorithm 1 solves
Proportional Sampling with constant success probability `≥ 5/8`, `O(c̄^{-1/2})` amplification
rounds, and polynomial degree `d = Õ((c̄ ε)^{-η_exp})`, achieving total query complexity
`Õ(c̄^{-(1/2 + η_exp)} ε^{-η_exp})`. -/
theorem algorithm_prop_sampling_eta {η_exp : ℝ} (hη : 0 < η_exp) :
    ∃ (p : ℕ) (C_p : ℝ), 1 ≤ p ∧ 0 < C_p ∧
      ∀ {N : ℕ} (_hN : 0 < N) (inst : ProportionalSamplingInstance N)
        {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1),
        let d : ℕ := approxDegree p (Real.pi / 2) (inst.avgOracle * ε / 160)
        let X_eta : ℝ := C_p * (160 / (inst.avgOracle * ε)) ^ η_exp
        SolvesPropSamplingByQSP inst d ε ∧
          (d : ℝ) ≤ 5 * max X_eta (Real.exp 1) * Real.log (max X_eta (Real.exp 1)) := by
  let p : ℕ := max 1 (Nat.ceil (1 / η_exp))
  have hp1 : 1 ≤ p := le_max_left _ _
  let C_p : ℝ := jacksonConst p * (Real.sqrt 2) ^ p / (Real.pi / 2)
  have hCp_pos : 0 < C_p := by
    have hA := jacksonConst_pos p
    have hpi := Real.pi_div_two_pos
    positivity
  have hexp_le : 1 / ((p : ℝ) + 1) ≤ η_exp := by
    have hceil : 1 / η_exp ≤ (p : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / η_exp)))
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (p : ℝ) * η_exp := (div_le_iff₀ hη).mp hceil
    linarith
  refine ⟨p, C_p, hp1, hCp_pos, ?_⟩
  intro N hN inst ε hε0 hε1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcbar_pos : 0 < inst.avgOracle := div_pos inst.sum_pos hN_pos
  have hcbar_lt1 : inst.avgOracle < 1 := by
    rw [ProportionalSamplingInstance.avgOracle_eq_div, div_lt_one hN_pos]
    calc
      inst.totalWeight = ∑ x : Fin N, inst.oracle x := inst.totalWeight_eq_sum
      _ < ∑ _x : Fin N, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
            fun x _ ↦ inst.lt_one x
      _ = (N : ℝ) := by simp
  have hbase_ge1 : (1 : ℝ) ≤ 160 / (inst.avgOracle * ε) := by
    rw [one_le_div (mul_pos hcbar_pos hε0)]
    nlinarith
  rcases algorithm_prop_sampling_enhanced hN inst hp1 hε0 hε1 with ⟨hsol, hd_bd⟩
  refine ⟨hsol, ?_⟩
  set X₀ : ℝ := C_p * (160 / (inst.avgOracle * ε)) ^ (1 / ((p : ℝ) + 1))
  set X_eta : ℝ := C_p * (160 / (inst.avgOracle * ε)) ^ η_exp
  have hX_le : X₀ ≤ X_eta :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le) hCp_pos.le
  have hmax_le : max X₀ (Real.exp 1) ≤ max X_eta (Real.exp 1) := max_le_max_right _ hX_le
  have hY0_pos : 0 < max X₀ (Real.exp 1) := lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)
  have hlog_le : Real.log (max X₀ (Real.exp 1)) ≤ Real.log (max X_eta (Real.exp 1)) :=
    Real.log_le_log hY0_pos hmax_le
  have hlog0_nn : 0 ≤ Real.log (max X₀ (Real.exp 1)) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) (le_max_right X₀ (Real.exp 1))
    rw [Real.log_exp] at h1
    linarith
  have hprod_le : max X₀ (Real.exp 1) * Real.log (max X₀ (Real.exp 1)) ≤
      max X_eta (Real.exp 1) * Real.log (max X_eta (Real.exp 1)) :=
    mul_le_mul hmax_le hlog_le hlog0_nn (le_trans hY0_pos.le hmax_le)
  calc
    (approxDegree p (Real.pi / 2) (inst.avgOracle * ε / 160) : ℝ)
      ≤ 5 * max X₀ (Real.exp 1) * Real.log (max X₀ (Real.exp 1)) := hd_bd
    _ ≤ 5 * max X_eta (Real.exp 1) * Real.log (max X_eta (Real.exp 1)) := by linarith

/-! ## Section 4: Classical Query Lower Bounds (Theorem 5, `main.tex:423-441`) -/

/-- If two real oracles `c` and `c'` agree on every index queried by `t` when executed on `c`,
then `t` follows the identical execution path on `c'` and returns the same output. -/
theorem RealQueryTree.eval_eq_of_eq_on_queried {N : ℕ} {α : Type*}
    (t : RealQueryTree N α) (c c' : Fin N → ℝ)
    (hagree : ∀ i ∈ t.queriedSet c, c' i = c i) :
    t.eval c' = t.eval c ∧ t.queriedSet c' = t.queriedSet c := by
  induction t with
  | leaf a =>
    exact ⟨rfl, rfl⟩
  | query i next ih =>
    have hi : c' i = c i := hagree i (Finset.mem_insert_self i _)
    have hsub : ∀ j ∈ (next (c i)).queriedSet c, c' j = c j :=
      fun j hj ↦ hagree j (Finset.mem_insert_of_mem hj)
    have hrec := ih (c i) hsub
    simp only [RealQueryTree.eval_query, RealQueryTree.queriedSet_query, hi]
    exact ⟨hrec.1, by rw [hrec.2]⟩

/-- A `RealQueryTree` of depth at most `q` queries at most `q` distinct indices. -/
theorem RealQueryTree.card_queriedSet_le {N : ℕ} {α : Type*}
    {q : ℕ} {t : RealQueryTree N α} (hd : t.DepthLe q) (c : Fin N → ℝ) :
    (t.queriedSet c).card ≤ q := by
  induction q generalizing t with
  | zero =>
    cases t with
    | leaf _ => simp [RealQueryTree.queriedSet_leaf]
    | query _ _ => exact False.elim hd
  | succ q ih =>
    cases t with
    | leaf _ => simp [RealQueryTree.queriedSet_leaf]
    | query i next =>
      simp only [RealQueryTree.queriedSet_query]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (hd (c i))))

/-- **Theorem 5 (General Randomized Adaptive Classical Query Lower Bound, `main.tex:434-436`)**:
No randomized adaptive classical query algorithm `A : RandomizedQueryAlg N q` making `q ≤ N - 2`
queries (even when given the exact average oracle value `c̄`) can solve Proportional Sampling
within error `0 < ε < 1 / N` on all instances of size `N ≥ 2`. -/
theorem classical_query_lower_bound {N q : ℕ} (hN : 2 ≤ N) (hq : q ≤ N - 2)
    {ε : ℝ} (hεN : ε < 1 / (N : ℝ))
    (A : RandomizedQueryAlg N q) :
    ¬ ∀ inst : ProportionalSamplingInstance N,
        SolvesProportionalSampling inst ε (A.outputProb inst.avgOracle inst.oracle) := by
  intro hsolve
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let c0 : Fin N → ℝ := fun _ ↦ 0
  let instK : Fin N → ProportionalSamplingInstance N := fun k ↦
    { oracle := fun x ↦ if x = k then (1 / 2 : ℝ) else 0
      nonneg := fun x ↦ by split_ifs <;> norm_num
      lt_one := fun x ↦ by split_ifs <;> norm_num
      sum_pos := by simp }
  have havgK : ∀ k : Fin N, (instK k).avgOracle = 1 / (2 * (N : ℝ)) := by
    intro k
    simp only [ProportionalSamplingInstance.avgOracle_eq_div,
      ProportionalSamplingInstance.totalWeight_eq_sum,
      instK, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have htargetK : ∀ k : Fin N, (instK k).targetProb k = 1 := by
    intro k
    simp only [ProportionalSamplingInstance.targetProb_eq_div,
      ProportionalSamplingInstance.totalWeight_eq_sum,
      instK, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  set avg : ℝ := 1 / (2 * (N : ℝ))
  -- Lower bound: correctness on each instK k forces ∑_k P_A(k | c_k) ≥ N (1 - ε) > N - 1
  have hsum_lb : (N : ℝ) * (1 - ε) ≤
      ∑ k : Fin N, A.outputProb avg (instK k).oracle k := by
    have hterm : ∀ k : Fin N, 1 - ε ≤ A.outputProb avg (instK k).oracle k := by
      intro k
      have hk := (hsolve (instK k)).2.2 k
      rw [havgK k, htargetK k] at hk
      linarith [(abs_le.mp hk).1]
    calc
      (N : ℝ) * (1 - ε) = ∑ _k : Fin N, (1 - ε) := by simp; ring
      _ ≤ ∑ k : Fin N, A.outputProb avg (instK k).oracle k :=
          Finset.sum_le_sum fun k _ ↦ hterm k
  -- Upper bound: for each coin r, at most q + 1 indices k can satisfy eval(c_k) = k
  have hcoin_ub : ∀ r ∈ A.coins,
      (∑ k : Fin N, if (A.tree avg r).eval (instK k).oracle = k then A.weight r else 0) ≤
        ((q + 1 : ℕ) : ℝ) * A.weight r := by
    intro r hr
    let t := A.tree avg r
    let Q := t.queriedSet c0
    let y0 := t.eval c0
    have hcard_Q : Q.card ≤ q := RealQueryTree.card_queriedSet_le (A.depth_le avg r hr) c0
    have hsub : Finset.univ.filter (fun k : Fin N ↦ t.eval (instK k).oracle = k) ⊆
        insert y0 Q := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      by_cases hkq : k ∈ Q
      · exact Finset.mem_insert_of_mem hkq
      · have hagree : ∀ i ∈ Q, (instK k).oracle i = c0 i := by
          intro i hi
          have hik : i ≠ k := fun h ↦ hkq (h ▸ hi)
          simp [instK, c0, hik]
        have heq := (RealQueryTree.eval_eq_of_eq_on_queried t c0 (instK k).oracle hagree).1
        have hky : k = y0 := by rw [← hk, heq]
        exact hky ▸ Finset.mem_insert_self y0 Q
    have hcard_le : (Finset.univ.filter (fun k : Fin N ↦ t.eval (instK k).oracle = k)).card ≤
        q + 1 :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hcard_Q))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (A.weight_nonneg r hr)
  have hsum_ub : ∑ k : Fin N, A.outputProb avg (instK k).oracle k ≤ ((q + 1 : ℕ) : ℝ) := by
    simp only [RandomizedQueryAlg.outputProb_eq_sum]
    rw [Finset.sum_comm]
    calc
      ∑ r ∈ A.coins, ∑ k : Fin N,
          (if (A.tree avg r).eval (instK k).oracle = k then A.weight r else 0)
        ≤ ∑ r ∈ A.coins, ((q + 1 : ℕ) : ℝ) * A.weight r := Finset.sum_le_sum hcoin_ub
      _ = ((q + 1 : ℕ) : ℝ) * ∑ r ∈ A.coins, A.weight r := (Finset.mul_sum _ _ _).symm
      _ = ((q + 1 : ℕ) : ℝ) := by rw [A.sum_weight, mul_one]
  have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : q + 1 + 1 ≤ N := by omega
    have h2 : ((q + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hNε_lt1 : (N : ℝ) * ε < 1 := (lt_div_iff₀' hN_pos).mp hεN
  linarith

/-- **Theorem 5 (Laneve's Balanced Even-`N` Adversary Proof, `main.tex:424-441`)**:
On even `N ≥ 2` with `c̄ = 3 / 16` and `ε = 1 / (100 N)` (where Algorithm 1 uses `Õ(√N)` queries),
no deterministic-query classical sampler `A : DeterministicQuerySampler N q` with `q ≤ N - 2`
queries can solve Proportional Sampling on all instances of average `3 / 16`. -/
theorem deterministic_query_lower_bound_balanced {N q : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (hq : q ≤ N - 2) (A : DeterministicQuerySampler N q) :
    ¬ ∀ inst : ProportionalSamplingInstance N,
        inst.avgOracle = 3 / 16 →
        SolvesProportionalSampling inst (1 / (100 * (N : ℝ)))
          ((A.tree inst.avgOracle).eval inst.oracle) := by
  intro hsolve
  rcases heven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hN_pos : (0 : ℝ) < ((m + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : Fin (m + m) → ℝ := fun x ↦ if x.val < m then (1 / 4 : ℝ) else (1 / 8 : ℝ)
  have hcard_lt : (Finset.univ.filter (fun x : Fin (m + m) ↦ x.val < m)).card = m := by
    have hbij : Finset.univ.filter (fun x : Fin (m + m) ↦ x.val < m) =
        Finset.univ.image (fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin (m + m))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b h; ext; simpa using congrArg Fin.val h
  have hcard_ge : (Finset.univ.filter (fun x : Fin (m + m) ↦ ¬ x.val < m)).card = m := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m + m)))) (p := fun x : Fin (m + m) ↦ x.val < m)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
    omega
  have hc_sum : ∑ x : Fin (m + m), c x = (3 / 16 : ℝ) * ((m + m : ℕ) : ℝ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun x : Fin (m + m) ↦ x.val < m) (f := c)).symm
    rw [hsplit]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (m + m) ↦ x.val < m), c x =
        (m : ℝ) * (1 / 4 : ℝ) := by
      have heq : ∑ x ∈ Finset.univ.filter (fun x : Fin (m + m) ↦ x.val < m), c x =
          ∑ _x ∈ Finset.univ.filter (fun x : Fin (m + m) ↦ x.val < m), (1 / 4 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp only [c, (Finset.mem_filter.mp hx).2, ↓reduceIte]
      rw [heq, Finset.sum_const, hcard_lt, nsmul_eq_mul]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin (m + m) ↦ ¬ x.val < m), c x =
        (m : ℝ) * (1 / 8 : ℝ) := by
      have heq : ∑ x ∈ Finset.univ.filter (fun x : Fin (m + m) ↦ ¬ x.val < m), c x =
          ∑ _x ∈ Finset.univ.filter (fun x : Fin (m + m) ↦ ¬ x.val < m), (1 / 8 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp only [c, (Finset.mem_filter.mp hx).2, ↓reduceIte]
      rw [heq, Finset.sum_const, hcard_ge, nsmul_eq_mul]
    rw [h1, h2]
    push_cast; ring
  let instC : ProportionalSamplingInstance (m + m) :=
    { oracle := c
      nonneg := fun x ↦ by dsimp only [c]; split_ifs <;> norm_num
      lt_one := fun x ↦ by dsimp only [c]; split_ifs <;> norm_num
      sum_pos := by rw [hc_sum]; positivity }
  have havgC : instC.avgOracle = 3 / 16 := by
    simp only [ProportionalSamplingInstance.avgOracle_eq_div,
      ProportionalSamplingInstance.totalWeight_eq_sum, instC, hc_sum]
    field_simp [hN_pos.ne']
  -- Find two distinct unqueried indices x₁, x₂
  let Q : Finset (Fin (m + m)) := (A.tree (3 / 16)).queriedSet c
  have hQ_card : Q.card ≤ m + m - 2 :=
    le_trans (RealQueryTree.card_queriedSet_le (A.depth_le (3 / 16)) c) hq
  have hcompl_card : 2 ≤ Qᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  rcases Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hcompl_card) with ⟨u, hu, v, hv, huv⟩
  have huQ : u ∉ Q := Finset.mem_compl.mp hu
  have hvQ : v ∉ Q := Finset.mem_compl.mp hv
  -- Helper: modifying only u, v while preserving c(u) + c(v) keeps avgOracle = 3/16 and same output
  have hcontra : ∀ (x₁ x₂ : Fin (m + m)), x₁ ≠ x₂ → x₁ ∉ Q → x₂ ∉ Q →
      c x₁ + c x₂ < 1 → False := by
    intro x₁ x₂ hne hx₁Q hx₂Q hsum_lt1
    let c' : Fin (m + m) → ℝ := fun x ↦
      if x = x₁ then 0 else if x = x₂ then c x₁ + c x₂ else c x
    have hc'_sum : ∑ x : Fin (m + m), c' x = ∑ x : Fin (m + m), c x := by
      have hdiff : ∑ x : Fin (m + m), (c' x - c x) = 0 := by
        have hzero : ∀ x : Fin (m + m), x ∉ ({x₁, x₂} : Finset (Fin (m + m))) →
            c' x - c x = 0 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [c', hx.1, hx.2]
        rw [← Finset.sum_subset (Finset.subset_univ {x₁, x₂}) (fun x _ hx ↦ hzero x hx)]
        rw [Finset.sum_pair hne]
        simp only [c', ↓reduceIte, Ne.symm hne]
        ring
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    let instC' : ProportionalSamplingInstance (m + m) :=
      { oracle := c'
        nonneg := fun x ↦ by
          dsimp only [c']
          split_ifs
          · exact le_rfl
          · exact add_nonneg (instC.nonneg x₁) (instC.nonneg x₂)
          · exact instC.nonneg x
        lt_one := fun x ↦ by
          dsimp only [c']
          split_ifs
          · exact zero_lt_one
          · exact hsum_lt1
          · exact instC.lt_one x
        sum_pos := by rw [hc'_sum, hc_sum]; positivity }
    have havgC' : instC'.avgOracle = 3 / 16 := by
      simp only [ProportionalSamplingInstance.avgOracle_eq_div,
        ProportionalSamplingInstance.totalWeight_eq_sum, instC', hc'_sum, hc_sum]
      field_simp [hN_pos.ne']
    have hagree : ∀ i ∈ Q, c' i = c i := by
      intro i hi
      have h1 : i ≠ x₁ := fun h ↦ hx₁Q (h ▸ hi)
      have h2 : i ≠ x₂ := fun h ↦ hx₂Q (h ▸ hi)
      simp [c', h1, h2]
    have heval_eq : (A.tree (3 / 16)).eval c' = (A.tree (3 / 16)).eval c :=
      (RealQueryTree.eval_eq_of_eq_on_queried (A.tree (3 / 16)) c c' hagree).1
    have h1 := (hsolve instC havgC).2.2 x₁
    have h2 := (hsolve instC' havgC').2.2 x₁
    rw [havgC] at h1
    rw [havgC'] at h2
    change |(A.tree (3 / 16)).eval c x₁ - instC.targetProb x₁| ≤ 1 / (100 * ((m + m : ℕ) : ℝ))
      at h1
    change |(A.tree (3 / 16)).eval c' x₁ - instC'.targetProb x₁| ≤ 1 / (100 * ((m + m : ℕ) : ℝ))
      at h2
    rw [heval_eq] at h2
    have hpC'_0 : instC'.targetProb x₁ = 0 := by
      simp [ProportionalSamplingInstance.targetProb_eq_div, instC', c']
    have hpC_lb : 2 / (3 * ((m + m : ℕ) : ℝ)) ≤ instC.targetProb x₁ := by
      simp only [ProportionalSamplingInstance.targetProb_eq_div,
        ProportionalSamplingInstance.totalWeight_eq_sum, instC, hc_sum]
      have hc_lb : (1 / 8 : ℝ) ≤ c x₁ := by
        dsimp only [c]; split_ifs <;> norm_num
      have hdiv := div_le_div_of_nonneg_right hc_lb
        (by positivity : (0 : ℝ) ≤ 3 / 16 * ((m + m : ℕ) : ℝ))
      have heq : (1 / 8 : ℝ) / ((3 / 16 : ℝ) * ((m + m : ℕ) : ℝ)) =
          2 / (3 * ((m + m : ℕ) : ℝ)) := by
        field_simp [hN_pos.ne']; ring
      linarith
    have htri : instC.targetProb x₁ ≤ 2 / (100 * ((m + m : ℕ) : ℝ)) := by
      rw [hpC'_0, sub_zero] at h2
      have hdiff : instC.targetProb x₁ =
          ((A.tree (3 / 16)).eval c x₁) - ((A.tree (3 / 16)).eval c x₁ - instC.targetProb x₁) := by
        ring
      have habs : |instC.targetProb x₁| ≤ 2 / (100 * ((m + m : ℕ) : ℝ)) := by
        calc
          |instC.targetProb x₁|
            ≤ |(A.tree (3 / 16)).eval c x₁| +
                |(A.tree (3 / 16)).eval c x₁ - instC.targetProb x₁| := by
              conv_lhs => rw [hdiff]
              exact abs_sub _ _
          _ ≤ 1 / (100 * ((m + m : ℕ) : ℝ)) + 1 / (100 * ((m + m : ℕ) : ℝ)) := add_le_add h2 h1
          _ = 2 / (100 * ((m + m : ℕ) : ℝ)) := by ring
      exact le_trans (le_abs_self _) habs
    have hgap : 2 / (100 * ((m + m : ℕ) : ℝ)) < 2 / (3 * ((m + m : ℕ) : ℝ)) := by
      exact div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
    linarith
  have hsum_uv : c u + c v < 1 := by
    have hu_le : c u ≤ 1 / 4 := by dsimp only [c]; split_ifs <;> norm_num
    have hv_le : c v ≤ 1 / 4 := by dsimp only [c]; split_ifs <;> norm_num
    linarith
  exact hcontra u v huv huQ hvQ hsum_uv

/-! ## Section 5: Joint Non-Vacuity Witnesses on Intended-Domain Objects -/

/-- Joint non-vacuity witness for **Problem 1** (`solves_phase_extraction_qsp` and
`solves_phase_extraction_qsp_enhanced`): the non-scalar `2 × 2` Hermitian matrix
`H = diag(1/4, -1/3)` satisfies `H.IsHermitian` and `‖H‖ ≤ 1 - (π/4)/π = 3/4`, yielding an
explicit QSP + LCU unitary block encoding solving
`SolvesPhaseExtraction H (1/10) (false, false)`. -/
theorem nonvacuity_phase_extraction :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 / 4 : ℝ) : ℂ), ((-1 / 3 : ℝ) : ℂ)]
    H.IsHermitian ∧
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖ ≤ 1 - (Real.pi / 4) / Real.pi ∧
    ∃ (C_U : Matrix ((Bool × Bool) × Fin 2) ((Bool × Bool) × Fin 2) ℂ),
      SolvesPhaseExtraction H (1 / 10) (false, false) C_U := by
  intro H
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext i; fin_cases i <;> simp
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖ ≤ 1 - (Real.pi / 4) / Real.pi := by
    have hval : 1 - (Real.pi / 4) / Real.pi = 3 / 4 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hval]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.ofLp_toEuclideanCLM]
    simp only [H, Matrix.mulVec_diagonal, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    fin_cases i <;> norm_num
  have hδ0 : 0 < Real.pi / 4 := by positivity
  have hδpi : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  rcases solves_phase_extraction_qsp hδ0 hδpi (by norm_num : (0 : ℝ) < 1 / 10) hH hnorm with
    ⟨Qs₀, Qs₁, Q₀₀, Q₀₁, _, _, hsol, _⟩
  exact ⟨hH, hnorm, _, hsol⟩

/-- Joint non-vacuity witness for **Algorithm 1** (`algorithm_prop_sampling_qsp`) and the
**Total Variation reduction**: Laneve's concrete `N = 4` balanced instance `![1/4, 1/4, 1/8, 1/8]`
(`c̄ = 3/16`, `main.tex:426-432`) is non-degenerate and solved by `algorithm_prop_sampling_qsp` to
error `ε = 1 / 100`. -/
theorem nonvacuity_proportional_sampling :
    ∃ (inst : ProportionalSamplingInstance 4) (P : Fin 4 → ℝ),
      inst.avgOracle = 3 / 16 ∧
      inst.oracle 0 ≠ inst.oracle 2 ∧
      SolvesProportionalSampling inst (1 / 100) P := by
  let c : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 8, 1 / 8]
  let inst : ProportionalSamplingInstance 4 :=
    { oracle := c
      nonneg := fun x ↦ by fin_cases x <;> norm_num [c]
      lt_one := fun x ↦ by fin_cases x <;> norm_num [c]
      sum_pos := by norm_num [c, Fin.sum_univ_four] }
  have havg : inst.avgOracle = 3 / 16 := by
    simp only [ProportionalSamplingInstance.avgOracle_eq_div,
      ProportionalSamplingInstance.totalWeight_eq_sum, inst, c, Fin.sum_univ_four]
    norm_num
  rcases algorithm_prop_sampling_qsp (by norm_num : 0 < 4) inst (ε := 1 / 100)
      (by norm_num) (by norm_num) with
    ⟨⟨_, _, _, _, _, _, _, _, _, hsol, _⟩, _⟩
  exact ⟨inst, _, havg, by norm_num [inst, c], hsol⟩

/-- Joint non-vacuity witness for **Theorem 10** (`haah_completion_definite_parity`) composed with
**Theorem 9** (`haah_decomposition`): the non-constant even real Laurent polynomial
`a(w) = (1/4)(w² + w⁻²)` (`= (1/2) cos(2x)` on `Circle`) completes to a definite-parity unitary
`HaahElem` of degree `≤ 2` and decomposes into an explicit product of `SU(2)` primitive Haah
factors. -/
theorem nonvacuity_haah_completion_and_decomposition :
    let a : LaurentPolynomial ℂ := C ((1 / 4 : ℝ) : ℂ) * (T 2 + T (-2))
    ∃ (u : HaahElem) (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      u.degree ≤ 2 ∧
      u.IsUnitaryOnCircle ∧
      u.HasDefiniteParity ∧
      Qs.length = u.degree ∧
      (∀ w : Circle, u.eval w = haahProduct Qs Q₀ w) ∧
      (∀ w : Circle, u.eval w 0 0 = laurentEvalCircle a w) := by
  intro a
  have hT_coeff : ∀ j k : ℤ, (T j : LaurentPolynomial ℂ).coeff k = if j = k then 1 else 0 :=
    fun j k ↦ by have h := coeff_C_mul_T_eq (1 : ℂ) j k; simp only [map_one, one_mul] at h; exact h
  have ha_real : IsRealValuedOnCircle a := by
    intro w
    simp only [a, laurentEvalCircle_mul, laurentEvalCircle_C, laurentEvalCircle_add,
      laurentEvalCircle_T]
    have hinv : (w : ℂ) ^ (-2 : ℤ) = starRingEnd ℂ ((w : ℂ) ^ (2 : ℤ)) := by
      rw [zpow_neg, ← inv_zpow, ← Circle.coe_inv, Circle.coe_inv_eq_conj, map_zpow₀]
    rw [hinv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simp only [Complex.add_im, Complex.conj_im, add_neg_cancel, mul_zero]
  have ha_recip : IsReciprocal (a ^ 2 + 0 ^ 2) := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hinv_a : LaurentPolynomial.invert a = a := by
      simp only [a, map_mul, map_add, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
        neg_neg, add_comm]
    rw [isReciprocal_iff, sq, map_mul, hinv_a]
  have ha_rc : HasRealCoeffs (a ^ 2 + 0 ^ 2) := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have ha_r : HasRealCoeffs a := fun k ↦ by
      simp only [a, laurentCoeff_C_mul, laurentCoeff_add, hT_coeff]
      split_ifs <;> simp
    intro k
    rw [sq, laurentCoeff_mul, Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Complex.mul_im, ha_r x, ha_r (k - x)]
    ring
  have ha_strict : ∀ w : Circle, (laurentEvalCircle (a ^ 2 + 0 ^ 2) w).re < 1 := by
    intro w
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, sq, laurentEvalCircle_mul, Complex.mul_re,
      ha_real w, mul_zero, sub_zero]
    have hnorm : ‖laurentEvalCircle a w‖ ≤ 1 / 2 := by
      simp only [a, laurentEvalCircle_mul, laurentEvalCircle_C, laurentEvalCircle_add,
        laurentEvalCircle_T, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htri : ‖(w : ℂ) ^ (2 : ℤ) + (w : ℂ) ^ (-2 : ℤ)‖ ≤ 2 := by
        calc
          ‖(w : ℂ) ^ (2 : ℤ) + (w : ℂ) ^ (-2 : ℤ)‖
            ≤ ‖(w : ℂ) ^ (2 : ℤ)‖ + ‖(w : ℂ) ^ (-2 : ℤ)‖ := norm_add_le _ _
          _ = 1 + 1 := by rw [norm_zpow, norm_zpow, Circle.norm_coe]; norm_num
          _ = 2 := by norm_num
      have h14 : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
      rw [h14]
      linarith
    have hre_le : |(laurentEvalCircle a w).re| ≤ 1 / 2 :=
      le_trans (Complex.abs_re_le_norm _) hnorm
    rw [← sq]
    nlinarith [sq_abs (laurentEvalCircle a w).re, abs_nonneg (laurentEvalCircle a w).re]
  have ha_even : IsEvenLaurent a := fun k hk ↦ by
    have hne : a.coeff k ≠ 0 := hk
    simp only [a, laurentCoeff_C_mul, laurentCoeff_add, hT_coeff] at hne
    by_cases h1 : (2 : ℤ) = k
    · rw [← h1]; exact ⟨1, by omega⟩
    · by_cases h2 : (-2 : ℤ) = k
      · rw [← h2]; exact ⟨-1, by omega⟩
      · simp [h1, h2] at hne
  have h0_even : IsEvenLaurent (0 : LaurentPolynomial ℂ) := fun _ hk ↦ absurd (by simp) hk
  have ha_deg : laurentDegree a ≤ 2 := by
    refine le_trans (laurentDegree_C_mul_le _ _) (le_trans (laurentDegree_add_le _ _) ?_)
    have h2 : laurentDegree (T (2 : ℤ) : LaurentPolynomial ℂ) ≤ 2 := by
      rw [laurentDegree_le_iff_gt_zero]; intro k hk; simp only [hT_coeff]
      have : (2 : ℤ) ≠ k := by omega
      simp [this]
    have hm2 : laurentDegree (T (-2 : ℤ) : LaurentPolynomial ℂ) ≤ 2 := by
      rw [laurentDegree_le_iff_gt_zero]; intro k hk; simp only [hT_coeff]
      have : (-2 : ℤ) ≠ k := by omega
      simp [this]
    exact max_le h2 hm2
  rcases haah_completion_definite_parity a 0 ha_real (fun _ ↦ by simp) ha_recip ha_rc ha_strict
      (Or.inl ⟨ha_even, h0_even⟩) with ⟨u, hu_deg, hu_unit, hu_par, hu_00⟩
  rcases haah_decomposition u hu_unit hu_par with ⟨Qs, Q₀, hlen, heval, _⟩
  have hdeg0 : laurentDegree (0 : LaurentPolynomial ℂ) = 0 := by
    simpa using laurentDegree_C (0 : ℂ)
  refine ⟨u, Qs, Q₀, ?_, hu_unit, hu_par, hlen, heval, fun w ↦ by simpa using hu_00 w⟩
  rw [hdeg0] at hu_deg
  omega

end

end Papers.arxiv_2303_11077
