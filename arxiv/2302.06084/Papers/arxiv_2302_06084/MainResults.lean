module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lvzhou Li, Jingquan Luo, "Concise and
   Efficient Quantum Algorithms for Distribution Closeness Testing", arXiv:2302.06084,
   https://arxiv.org/abs/2302.06084. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06084.Algorithm
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Main Theorems and Corollaries (Theorem 1, Corollaries 1 & 2)

This module proves the main results of Lvzhou Li and Jingquan Luo, *Concise and Efficient Quantum
Algorithms for Distribution Closeness Testing* (`arXiv:2302.06084`), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1** (, `main.tex:138-140`, proof `main.tex:259-281`):
  `algorithm1` decides robust $l^2$-closeness (`‖p - q‖₂ ≤ (1 - ν) ε` vs `‖p - q‖₂ ≥ ε`) for
  `ν ∈ (0, 1]` and `ε ∈ (0, 1)` with probability at least `8 / π² > 2 / 3`, using at most
  `260 / (ν * ε)` (i.e., `O(1 / (νε))`) structural calls to `U_p`, `U_q`, their inverses, and
  their controlled versions.
- **Corollary 1** (, `main.tex:142-148`):
  taking `ν = 1`, `algorithm1` decides $l^2$-closeness (`p = q` vs `‖p - q‖₂ ≥ ε`) with
  probability at least `2 / 3` using at most `260 / ε` (`O(1 / ε)`) oracle calls.
- **Corollary 2** (, `main.tex:150-157`):
  combining Cauchy-Schwarz with `ε ← ε / √n`, `algorithm1` decides $l^1$-closeness
  (`p = q` vs `‖p - q‖₁ ≥ ε`) with probability at least `2 / 3` using at most `260 √n / ε`
  (`O(√n / ε)`) oracle calls.

## Main results

- `Papers.arxiv_2302_06084.theorem_one_of_steps`: general correctness of Algorithm 1 for any
  precision step count `t ≥ 10π / (νε)` (covering both `10π / (νε)` in Algorithm 1 and
  `20π / (νε)` in the text proof of Theorem 1).
- `Papers.arxiv_2302_06084.theorem_one`: Theorem 1.
- `Papers.arxiv_2302_06084.corollary_one`: Corollary 1.
- `Papers.arxiv_2302_06084.corollary_two`: Corollary 2.
- `Papers.arxiv_2302_06084.main_results_nonvacuous`: concrete non-degenerate intended-domain
  witness on `Fin 2` demonstrating joint satisfiability of all main theorem hypotheses.
-/

public section

namespace Papers.arxiv_2302_06084

open Finset

/-- The amplitude estimation success probability `8 / π²` strictly exceeds `2 / 3`. -/
theorem two_div_three_lt_eight_div_pi_sq : (2 : ℝ) / 3 < 8 / Real.pi ^ 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos]
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos Real.pi_pos)]
  linarith

/-- General correctness of Algorithm 1 for any integer precision `t ≥ 10π / (νε)`:
for `ν ∈ (0, 1]` and `ε ∈ (0, 1)`, `algorithm1WithSteps ιA a₀ n t ν ε` decides robust
$l^2$-closeness with probability at least `8 / π²` (hence `> 2 / 3`) using exactly `8 * t - 4`
structural oracle calls. -/
theorem theorem_one_of_steps (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] (t : ℕ) [NeZero t] {ν ε : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hε0 : 0 < ε)
    (ht : 10 * Real.pi / (ν * ε) ≤ t) :
    (algorithm1WithSteps ιA a₀ n t ν ε).DecidesRobustLpCloseness 2 ε ν (8 / Real.pi ^ 2) ∧
    (algorithm1WithSteps ιA a₀ n t ν ε).queryCount = 8 * t - 4 := by
  refine ⟨?_, algorithm1WithSteps_queryCount a₀ t ν ε⟩
  have hcase : ∀ (p q : PMF (Fin n))
      (Op : PurifiedQueryOracle ιA a₀ p)
      (Oq : PurifiedQueryOracle ιA a₀ q),
      (lpDist 2 p q ≤ (1 - ν) * ε →
        8 / Real.pi ^ 2 ≤ ((algorithm1WithSteps ιA a₀ n t ν ε).outputPMF
          Op.unitary Oq.unitary .close).toReal) ∧
      (ε ≤ lpDist 2 p q →
        8 / Real.pi ^ 2 ≤ ((algorithm1WithSteps ιA a₀ n t ν ε).outputPMF
          Op.unitary Oq.unitary .far).toReal) := by
    intro p q Op Oq
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
    have hpi_div_t : Real.pi / t ≤ ν * ε / 10 := by
      have hνε : 0 < ν * ε := mul_pos hν0 hε0
      rw [div_le_iff₀ hνε] at ht
      rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 10)]
      nlinarith
    have hΔ_eq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := AlgState ιA n) (alg1Proj a₀ n)
          (Cslib.Quantum.unitaryEquiv (alg1Unitary Op.unitary Oq.unitary)
            (Cslib.Quantum.ket ((a₀, (0 : Fin n)), (0 : Fin n), false)))‖ ^ 2 =
        lpDist 2 p q ^ 2 / 4 :=
      alg1_proj_norm_sq Op Oq
    set Δ : ℝ := lpDist 2 p q ^ 2 / 4 with hΔ_def
    have hΔ0 : 0 ≤ Δ := by positivity
    have hΔ_le_half : Δ ≤ 1 / 2 := by
      have h2 := lpDist_two_sq_le_two p q
      linarith
    have hsqrtΔ : Real.sqrt Δ = lpDist 2 p q / 2 := by
      rw [hΔ_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (lpDist_nonneg 2 p q),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt_prod_le : Real.sqrt (Δ * (1 - Δ)) ≤ Real.sqrt Δ := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hAE := amplitudeEstimation_correct t (alg1Unitary Op.unitary Oq.unitary)
      (alg1Proj a₀ n) (isStarProjection_alg1Proj a₀ n) ((a₀, (0 : Fin n)), (0 : Fin n), false)
    simp only [hΔ_eq] at hAE
    set goodSet : Finset (ZMod t) :=
      univ.filter fun y : ZMod t ↦
        |aeEstimate t y - Δ| ≤
          2 * Real.pi * Real.sqrt (Δ * (1 - Δ)) / t + Real.pi ^ 2 / (t : ℝ) ^ 2
    constructor
    · -- CLOSE case: `‖p - q‖₂ ≤ (1 - ν) ε`
      intro hclose
      rw [algorithm1WithSteps_outputPMF_toReal]
      refine le_trans hAE (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ ENNReal.toReal_nonneg))
      intro y hy
      simp only [goodSet, mem_filter, mem_univ, true_and] at hy ⊢
      have hgood : aeEstimate t y < (1 / 4 - ν / 8) * ε ^ 2 := by
        have hΔ_close : Δ ≤ (1 - ν) * ε ^ 2 / 4 := by
          have hsq : lpDist 2 p q ^ 2 ≤ ((1 - ν) * ε) ^ 2 :=
            pow_le_pow_left₀ (lpDist_nonneg 2 p q) hclose 2
          have h1mν : (1 - ν) ^ 2 ≤ 1 - ν := by nlinarith
          have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
          have hmul : (1 - ν) ^ 2 * ε ^ 2 ≤ (1 - ν) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right h1mν hε2
          rw [hΔ_def]
          nlinarith
        have hsqrt_close : Real.sqrt Δ ≤ ε / 2 := by
          rw [hsqrtΔ]
          nlinarith
        have herr_le :
            2 * Real.pi * Real.sqrt (Δ * (1 - Δ)) / t + Real.pi ^ 2 / (t : ℝ) ^ 2 ≤
            (11 / 100) * ν * ε ^ 2 := by
          have h1 : 2 * Real.pi * Real.sqrt (Δ * (1 - Δ)) / t ≤ (Real.pi / t) * ε := by
            have : 2 * Real.pi * Real.sqrt (Δ * (1 - Δ)) / t =
                (Real.pi / t) * (2 * Real.sqrt (Δ * (1 - Δ))) := by ring
            rw [this]
            have h2le : 2 * Real.sqrt (Δ * (1 - Δ)) ≤ ε := by linarith
            exact mul_le_mul_of_nonneg_left h2le (div_nonneg Real.pi_pos.le ht_pos.le)
          have h2 : Real.pi ^ 2 / (t : ℝ) ^ 2 ≤ (ν * ε / 10) ^ 2 := by
            rw [← div_pow]
            exact pow_le_pow_left₀ (div_nonneg Real.pi_pos.le ht_pos.le) hpi_div_t 2
          have h3 : (Real.pi / t) * ε ≤ (ν * ε / 10) * ε :=
            mul_le_mul_of_nonneg_right hpi_div_t hε0.le
          have hνsq : ν ^ 2 * ε ^ 2 ≤ ν * ε ^ 2 := by nlinarith [sq_nonneg ε]
          nlinarith
        have hupper : aeEstimate t y ≤ Δ + (11 / 100) * ν * ε ^ 2 := by
          linarith [(abs_le.mp hy).2]
        have hνε2 : 0 < ν * ε ^ 2 := by positivity
        linarith
      simp only [hgood, ↓reduceIte]
    · -- FAR case: `ε ≤ ‖p - q‖₂`
      intro hfar
      rw [algorithm1WithSteps_outputPMF_toReal]
      refine le_trans hAE (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ ENNReal.toReal_nonneg))
      intro y hy
      simp only [goodSet, mem_filter, mem_univ, true_and] at hy ⊢
      have hfar_est : (1 / 4 - ν / 8) * ε ^ 2 < aeEstimate t y := by
        set x : ℝ := Real.sqrt Δ with hx_def
        have hx_ge : ε / 2 ≤ x := by linarith
        have hx_sq : x ^ 2 = Δ := Real.sq_sqrt hΔ0
        have hpt0 : 0 ≤ Real.pi / t := div_nonneg Real.pi_pos.le ht_pos.le
        have hdiff_ge : 0 ≤ ε / 2 - Real.pi / t := by nlinarith
        have hmono : (ε / 2 - Real.pi / t) ^ 2 ≤ (x - Real.pi / t) ^ 2 :=
          pow_le_pow_left₀ hdiff_ge (by linarith) 2
        have hΔ_minus :
            ε ^ 2 / 4 - (Real.pi / t) * ε - (Real.pi / t) ^ 2 ≤
              Δ - (2 * Real.pi * x / t + Real.pi ^ 2 / (t : ℝ) ^ 2) := by
          have hId1 : Δ - (2 * Real.pi * x / t + Real.pi ^ 2 / (t : ℝ) ^ 2) =
              (x - Real.pi / t) ^ 2 - 2 * (Real.pi / t) ^ 2 := by
            rw [← hx_sq]; ring
          have hId2 : ε ^ 2 / 4 - (Real.pi / t) * ε - (Real.pi / t) ^ 2 =
              (ε / 2 - Real.pi / t) ^ 2 - 2 * (Real.pi / t) ^ 2 := by
            ring
          linarith
        have herr_le :
            2 * Real.pi * Real.sqrt (Δ * (1 - Δ)) / t + Real.pi ^ 2 / (t : ℝ) ^ 2 ≤
              2 * Real.pi * x / t + Real.pi ^ 2 / (t : ℝ) ^ 2 := by
          gcongr
        have h1 : (Real.pi / t) * ε ≤ (ν * ε / 10) * ε :=
          mul_le_mul_of_nonneg_right hpi_div_t hε0.le
        have h2 : (Real.pi / t) ^ 2 ≤ (ν * ε / 10) ^ 2 :=
          pow_le_pow_left₀ hpt0 hpi_div_t 2
        have hνsq : ν ^ 2 * ε ^ 2 ≤ ν * ε ^ 2 := by nlinarith [sq_nonneg ε]
        have hνε2 : 0 < ν * ε ^ 2 := by positivity
        have hlow : Δ - (2 * Real.pi * Real.sqrt (Δ * (1 - Δ)) / t + Real.pi ^ 2 / (t : ℝ) ^ 2) ≤
            aeEstimate t y := by
          linarith [(abs_le.mp hy).1]
        nlinarith
      have hnot_lt : ¬ aeEstimate t y < (1 / 4 - ν / 8) * ε ^ 2 := not_lt.mpr hfar_est.le
      simp only [hnot_lt, ↓reduceIte]
  exact ⟨fun p q Op Oq ↦ (hcase p q Op Oq).1, fun p q Op Oq ↦ (hcase p q Op Oq).2⟩

/-- Explicit `O(1 / (νε))` structural query complexity bound for Algorithm 1: for all `ν ∈ (0, 1]`
and `ε ∈ (0, 1)`, `(algorithm1 ιA a₀ n ν ε).queryCount ≤ 260 / (ν * ε)`. -/
theorem algorithm1_queryCount_le (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] {ν ε : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((algorithm1 ιA a₀ n ν ε).queryCount : ℝ) ≤ 260 / (ν * ε) := by
  have hcount : (algorithm1 ιA a₀ n ν ε).queryCount = 8 * alg1Steps ν ε - 4 :=
    algorithm1_queryCount ιA a₀ n ν ε
  have hνε_pos : 0 < ν * ε := mul_pos hν0 hε0
  have hνε_lt : ν * ε < 1 := by nlinarith
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hratio_gt : (1 : ℝ) < 10 * Real.pi / (ν * ε) := by
    rw [one_lt_div hνε_pos]
    nlinarith
  have hceil_ge : 1 ≤ ⌈10 * Real.pi / (ν * ε)⌉₊ := by
    have : 0 < ⌈10 * Real.pi / (ν * ε)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  have hsteps_eq : alg1Steps ν ε = ⌈10 * Real.pi / (ν * ε)⌉₊ :=
    alg1Steps_eq_ceil_of_one_le hceil_ge
  have hceil_lt : (⌈10 * Real.pi / (ν * ε)⌉₊ : ℝ) < 10 * Real.pi / (ν * ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsub_le : ((8 * alg1Steps ν ε - 4 : ℕ) : ℝ) ≤ 8 * (alg1Steps ν ε : ℝ) := by
    have hnat : 8 * alg1Steps ν ε - 4 ≤ 8 * alg1Steps ν ε := Nat.sub_le _ _
    exact_mod_cast hnat
  rw [hcount]
  calc
    ((8 * alg1Steps ν ε - 4 : ℕ) : ℝ) ≤ 8 * (alg1Steps ν ε : ℝ) := hsub_le
    _ = 8 * (⌈10 * Real.pi / (ν * ε)⌉₊ : ℝ) := by rw [hsteps_eq]
    _ ≤ 8 * (10 * Real.pi / (ν * ε) + 1) := by linarith
    _ ≤ 260 / (ν * ε) := by
      rw [le_div_iff₀ hνε_pos]
      have hmul : 8 * (10 * Real.pi / (ν * ε) + 1) * (ν * ε) =
          80 * Real.pi + 8 * (ν * ε) := by
        field_simp [hνε_pos.ne']
        ring
      rw [hmul]
      nlinarith

/-- **Theorem 1** (, `main.tex:138-140`):
Given purified quantum query-access oracles `U_p`, `U_q` for two classical distributions `p`, `q`
on `Fin n`, for any `ν ∈ (0, 1]` and `ε ∈ (0, 1)`, Algorithm 1 (`algorithm1 ιA a₀ n ν ε`)
decides whether `‖p - q‖₂ ≤ (1 - ν) ε` or `‖p - q‖₂ ≥ ε` with probability at least `2 / 3`
(in fact `≥ 8 / π²`), using at most `260 / (ν * ε)` (`O(1 / (νε))`) structural calls to `U_p`,
`U_q`, their inverses, and their controlled versions. -/
theorem theorem_one (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] {ν ε : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (algorithm1 ιA a₀ n ν ε).DecidesRobustLpCloseness 2 ε ν (2 / 3) ∧
    ((algorithm1 ιA a₀ n ν ε).queryCount : ℝ) ≤ 260 / (ν * ε) := by
  have ht : 10 * Real.pi / (ν * ε) ≤ (alg1Steps ν ε : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_alg1Steps_ceil ν ε)
  have hmain := (theorem_one_of_steps ιA a₀ n (alg1Steps ν ε) hν0 hν1 hε0 ht).1
  have hprob : (2 : ℝ) / 3 ≤ 8 / Real.pi ^ 2 := two_div_three_lt_eight_div_pi_sq.le
  refine ⟨?_, algorithm1_queryCount_le ιA a₀ n hν0 hν1 hε0 hε1⟩
  rw [algorithm1_eq]
  exact ⟨fun p q Op Oq h ↦ le_trans hprob (hmain.close_prob p q Op Oq h),
    fun p q Op Oq h ↦ le_trans hprob (hmain.far_prob p q Op Oq h)⟩

/-- **Corollary 1** (, `main.tex:142-148`):
Given purified quantum query-access oracles `U_p`, `U_q` for two classical distributions `p`, `q`
on `Fin n`, for any `ε ∈ (0, 1)`, Algorithm 1 with `ν = 1` decides whether `p = q` or
`‖p - q‖₂ ≥ ε` with probability at least `2 / 3`, using at most `260 / ε` (`O(1 / ε)`) structural
calls to `U_p`, `U_q`, their inverses, and their controlled versions. -/
theorem corollary_one (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (algorithm1 ιA a₀ n 1 ε).DecidesLpCloseness 2 ε (2 / 3) ∧
    ((algorithm1 ιA a₀ n 1 ε).queryCount : ℝ) ≤ 260 / ε := by
  obtain ⟨hdec, hq⟩ := theorem_one ιA a₀ n (ν := 1) zero_lt_one le_rfl hε0 hε1
  rw [QuantumPairTester.decidesRobustLpCloseness_one_iff _ (by norm_num : (0 : ℝ) < 2)] at hdec
  simpa only [one_mul] using And.intro hdec hq

/-- **Corollary 2** (, `main.tex:150-157`):
Given purified quantum query-access oracles `U_p`, `U_q` for two classical distributions `p`, `q`
on `Fin n`, for any `ε ∈ (0, 1)`, Algorithm 1 with `ν = 1` and precision parameter `ε / √n`
decides whether `p = q` or `‖p - q‖₁ ≥ ε` with probability at least `2 / 3`, using at most
`260 √n / ε` (`O(√n / ε)`) structural calls to `U_p`, `U_q`, their inverses, and their controlled
versions. -/
theorem corollary_two (ιA : Type*) [Fintype ιA] [DecidableEq ιA] (a₀ : ιA)
    (n : ℕ) [NeZero n] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (algorithm1 ιA a₀ n 1 (ε / Real.sqrt n)).DecidesLpCloseness 1 ε (2 / 3) ∧
    ((algorithm1 ιA a₀ n 1 (ε / Real.sqrt n)).queryCount : ℝ) ≤ 260 * Real.sqrt n / ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt n :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (NeZero.pos n : 1 ≤ n))
  have hε'_pos : 0 < ε / Real.sqrt n := div_pos hε0 hsqrt_pos
  have hε'_lt : ε / Real.sqrt n < 1 := by
    rw [div_lt_one hsqrt_pos]
    linarith
  obtain ⟨hdec2, hq2⟩ := corollary_one ιA a₀ n hε'_pos hε'_lt
  refine ⟨⟨hdec2.close_prob, fun p q Op Oq h1 ↦ hdec2.far_prob p q Op Oq ?_⟩, ?_⟩
  · have hcs := lpDist_one_le_sqrt_mul_lpDist_two p q
    rw [div_le_iff₀ hsqrt_pos]
    linarith
  · convert hq2 using 1
    field_simp [hε0.ne', hsqrt_pos.ne']

/-- Non-degenerate intended-domain joint witness for Theorem 1, Corollary 1, and Corollary 2 on
`Fin 2`: uniform distribution `p₀ = (1/2, 1/2)` and point mass `q₀ = (1, 0)` satisfy
`‖p₀ - q₀‖₁ = 1` and `‖p₀ - q₀‖₂ = √(1/2) ≥ 1/2`, both admit explicit purified quantum query
oracles, and Algorithm 1 distinguishes `(p₀, p₀)` (close) from `(p₀, q₀)` (far) with probability
at least `2 / 3` within the stated query complexity bounds. -/
theorem main_results_nonvacuous :
    ∃ (p₀ q₀ : PMF (Fin 2)) (Op : PurifiedQueryOracle (Fin 2) 0 p₀)
      (Oq : PurifiedQueryOracle (Fin 2) 0 q₀),
      p₀ ≠ q₀ ∧
      lpDist 1 p₀ q₀ = 1 ∧
      (1 / 2 : ℝ) ≤ lpDist 2 p₀ q₀ ∧
      (2 / 3 : ℝ) ≤ ((algorithm1 (Fin 2) 0 2 (1 / 2) (1 / 2)).outputPMF
        Op.unitary Op.unitary .close).toReal ∧
      (2 / 3 : ℝ) ≤ ((algorithm1 (Fin 2) 0 2 (1 / 2) (1 / 2)).outputPMF
        Op.unitary Oq.unitary .far).toReal ∧
      (2 / 3 : ℝ) ≤ ((algorithm1 (Fin 2) 0 2 1 (1 / 2 / Real.sqrt 2)).outputPMF
        Op.unitary Oq.unitary .far).toReal := by
  let p₀ : PMF (Fin 2) :=
    ⟨fun _ ↦ (2 : ENNReal)⁻¹, by
      have h := hasSum_fintype (fun _ : Fin 2 ↦ (2 : ENNReal)⁻¹)
      rwa [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two] at h⟩
  let q₀ : PMF (Fin 2) := PMF.pure 0
  obtain ⟨Op⟩ := PurifiedQueryOracle.exists_of_pmf p₀
  obtain ⟨Oq⟩ := PurifiedQueryOracle.exists_of_pmf q₀
  have hp0 : (p₀ 0).toReal = 1 / 2 := by
    change ((2 : ENNReal)⁻¹).toReal = 1 / 2
    simp
  have hp1 : (p₀ 1).toReal = 1 / 2 := by
    change ((2 : ENNReal)⁻¹).toReal = 1 / 2
    simp
  have hq0 : (q₀ 0).toReal = 1 := by
    simp [q₀, PMF.pure_apply]
  have hq1 : (q₀ 1).toReal = 0 := by
    simp [q₀, PMF.pure_apply]
  have hl1 : lpDist 1 p₀ q₀ = 1 := by
    rw [lpDist_one_eq, Fin.sum_univ_two, hp0, hp1, hq0, hq1]
    norm_num
  have hl2 : (1 / 2 : ℝ) ≤ lpDist 2 p₀ q₀ := by
    have hsq : lpDist 2 p₀ q₀ ^ 2 = 1 / 2 := by
      rw [lpDist_two_sq, Fin.sum_univ_two, hp0, hp1, hq0, hq1]
      norm_num
    nlinarith [lpDist_nonneg 2 p₀ q₀]
  have hne : p₀ ≠ q₀ := by
    intro h
    have h0 := congrArg (fun r : PMF (Fin 2) ↦ (r 0).toReal) h
    rw [hp0, hq0] at h0
    norm_num at h0
  have hT1 := (theorem_one (Fin 2) 0 2 (ν := 1 / 2) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hC2 := (corollary_two (Fin 2) 0 2 (ε := 1 / 2) (by norm_num) (by norm_num)).1
  refine ⟨p₀, q₀, Op, Oq, hne, hl1, hl2, ?_, ?_, ?_⟩
  · exact hT1.close_prob p₀ p₀ Op Op (by rw [lpDist_self (by norm_num : (0 : ℝ) < 2)]; norm_num)
  · exact hT1.far_prob p₀ q₀ Op Oq hl2
  · exact hC2.far_prob p₀ q₀ Op Oq (by linarith)

end Papers.arxiv_2302_06084
