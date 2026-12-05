module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15939.PerturbationBounds
public import Papers.arxiv_2305_15939.SchrodingerBridge

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Global Weakly Turbulent Solution to the 2D Torus Schrödinger Equation

This module completes the formalization of `main.tex` (Sections
5.1–5.4 and Theorem 1.1 `\label{result}`):

1. Passage to the global limit `pertC` (and its bundled Sobolev-weighted $\ell^1_r(\mathbb{Z}^2,
   \mathbb{C})$ trajectories `pertCWeightedLP hr`) of the backward-truncated perturbations
   `pertTrunc N` as `N → ∞` (`main.tex`, Sec. 5.1, ll. 967–973), establishing continuity, uniform
   weighted $\ell^1_r$ convergence on `(-∞, stageTime N]`, global super-exponential decay
   `‖pertCWeightedLP hr t‖ → 0` as `t → +∞`, and the full perturbation ODE `\label{eqpert}`.
2. Construction of the full interaction-picture solution `fullA = resA + pertC` solving
   $(\mathcal{FS})$ (`main.tex`, l. 167) with continuous Sobolev-weighted $\ell^1_r$ regularity for
   every `r ≥ 0`.
3. Synthesis of the global $C^\infty$ $2\pi$-periodic turbulent solution in Sobolev spaces
   (`turbulentSolSobolev`), classical physical space (`turbulentSolPhys`), and quotient 2-torus
   coordinates (`turbulentSolTorus`), solving $i\partial_t u = -\Delta u + V u$
   with exact conserved $L^2$ norm `‖turbulentSolSobolev 0 t‖ = 2 * π`.
4. Qualitative unbounded Sobolev growth `‖turbulentSolSobolev s t‖ → +∞` (`s > 0`) and
   quantitative logarithmic growth `\label{grate}` (`c * (log t)^{s(1-δ)} ≤ ‖u(t)‖_{H^s}` for
   `t ≥ exp 1`, and for `t > 1` when `δ ≤ 1`).
5. Compiling counterexamples documenting **Erratum 1** (failure of the negated-potential PDE on
   `turbulentSolPhys`) and **Erratum 5** (divergence of the Sec. 5.1 backward-Grönwall bound in
   `main.tex`, ll. 964–967, and failure of the `t > 1` bound in ll. 1043 & 1059 when `δ > 1`),
   together with the master Theorem 1.1 (`exists_weakly_turbulent_schrodinger_solution`).

## Main declarations

* Global perturbation limit: `Papers.arxiv_2305_15939.pertCWeightedLP`,
  `Papers.arxiv_2305_15939.pertCLP`, `Papers.arxiv_2305_15939.pertC`,
  `Papers.arxiv_2305_15939.tendsto_pertTruncWeightedLP`,
  `Papers.arxiv_2305_15939.tendsto_pertTrunc`,
  `Papers.arxiv_2305_15939.continuous_pertCWeightedLP`,
  `Papers.arxiv_2305_15939.exists_norm_pertCWeightedLP_le`,
  `Papers.arxiv_2305_15939.tendsto_norm_pertCWeightedLP_zero`,
  `Papers.arxiv_2305_15939.hasDerivAt_pertC`.
* Full interaction-picture solution: `Papers.arxiv_2305_15939.resAWeightedLP`,
  `Papers.arxiv_2305_15939.fullA`, `Papers.arxiv_2305_15939.fullAWeightedLP`,
  `Papers.arxiv_2305_15939.exists_lp_sobolevWeight_fullA`,
  `Papers.arxiv_2305_15939.hasDerivAt_fullA`.
* Turbulent solution & exact $L^2$ norm: `Papers.arxiv_2305_15939.turbulentSolSobolev`,
  `Papers.arxiv_2305_15939.turbulentSolPhys`, `Papers.arxiv_2305_15939.turbulentSolTorus`,
  `Papers.arxiv_2305_15939.contDiff_turbulentSolSobolev`,
  `Papers.arxiv_2305_15939.contDiff_turbulentSolPhys`,
  `Papers.arxiv_2305_15939.classical_schrodinger_turbulentSolPhys`,
  `Papers.arxiv_2305_15939.norm_turbulentSolSobolev_zero`,
  `Papers.arxiv_2305_15939.norm_toL2_turbulentSolSobolev_zero`.
* Sobolev growth & master theorem:
  `Papers.arxiv_2305_15939.exists_norm_turbulentSolSobolev_ge_resM`,
  `Papers.arxiv_2305_15939.exists_norm_turbulentSolSobolev_ge_log_rpow_atTop`,
  `Papers.arxiv_2305_15939.exists_norm_turbulentSolSobolev_ge_log_rpow`,
  `Papers.arxiv_2305_15939.tendsto_norm_turbulentSolSobolev_atTop`,
  `Papers.arxiv_2305_15939.turbulentSolPhys_neg_potential_witness`,
  `Papers.arxiv_2305_15939.tendsto_erratum_five_gronwall_rhs_atTop`,
  `Papers.arxiv_2305_15939.erratum_five_turbulentSolSobolev_counterexample`,
  `Papers.arxiv_2305_15939.erratum_five_resL_activePotIdx_counterexample`,
  `Papers.arxiv_2305_15939.exists_weakly_turbulent_schrodinger_solution`.

## Source correspondence

* `main.tex`:
  * Theorem 1.1 (`\label{result}`, ll. 95–107):
    `Papers.arxiv_2305_15939.exists_weakly_turbulent_schrodinger_solution`.
  * Sec. 5.1 global limit $c(t) = \lim c^N(t)$ and decay (ll. 967–973):
    `Papers.arxiv_2305_15939.pertC`, `Papers.arxiv_2305_15939.pertCWeightedLP`,
    `Papers.arxiv_2305_15939.exists_norm_pertCWeightedLP_le`,
    `Papers.arxiv_2305_15939.hasDerivAt_pertC`.
  * Sec. 5.2–5.3 qualitative and quantitative Sobolev growth (ll. 975–1046):
    `Papers.arxiv_2305_15939.exists_norm_turbulentSolSobolev_ge_resM`,
    `Papers.arxiv_2305_15939.exists_norm_turbulentSolSobolev_ge_log_rpow_atTop`,
    `Papers.arxiv_2305_15939.exists_norm_turbulentSolSobolev_ge_log_rpow`,
    `Papers.arxiv_2305_15939.tendsto_norm_turbulentSolSobolev_atTop`.

## Formalization Notes

* **Erratum 1 (`main.tex`, l. 162)**: `turbulentSolPhys_neg_potential_witness` exhibits a concrete
  `(t, x)` with `potentialPhys t x ≠ 0` and `turbulentSolPhys t x ≠ 0` where the PDE with negated
  potential `-potentialPhys` fails.
* **Erratum 5 (`main.tex`, ll. 964–967, 1043, 1059)**: First, in Sec. 5.1 (ll. 964–967), the
  claimed bound `β_{N-1} e^{C(N-1)} (1 + ∫_t^{T_N} β_{k(s)} e^{C k(s)} ds)` diverges to `+∞` as
  `N → ∞` for every fixed `t : ℝ` and `C > 0` (`tendsto_erratum_five_gronwall_rhs_atTop`);
  `exists_norm_pertCWeightedLP_le` repairs this by integrating `r_{l(s)}(s)` directly. Second, in
  Sec. 5.3–5.4, `main.tex` claims `‖u(t)‖_{H^s} ≥ c_{δ,s} (log t)^{s(1-δ)}` and
  `|l_{k(t)}| ≥ c_δ (log t)^{1-δ}` for all `δ > 0` and all `t > 1`. When `δ > 1`,
  `(log t)^{1-δ} → +∞` as `t → 1⁺`, while both `‖turbulentSolSobolev s t‖` and
  `normZ (resL (activePotIdx t))` are bounded on `(1, 2]`
  (`erratum_five_turbulentSolSobolev_counterexample`,
  `erratum_five_resL_activePotIdx_counterexample`). The repaired bounds hold for all `δ > 0` on
  `t ≥ exp 1` (hence as `t → +∞`, matching Theorem 1.1) and on `t > 1` when `δ ≤ 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

private abbrev L1Seq : Type := lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1

private lemma stageIdx_of_nonpos {t : ℝ} (ht : t ≤ 0) : stageIdx t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · simp [stageIdx_def, not_le.mpr hlt]
  · exact (stageIdx_eq_iff le_rfl 0).mpr
      ⟨stageTime_zero.le, stageTime_zero ▸ stageTime_strictMono Nat.zero_lt_one⟩

private lemma pertTruncWeightedLP_zero_eq_pertTruncLP (N : ℕ) (t : ℝ) :
    pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0) t = pertTruncLP N t := by
  ext n
  rw [pertTruncWeightedLP_apply, PeriodicBox.sobolevWeight_zero_left, Complex.ofReal_one,
    one_mul, pertTrunc_def]

/-! ### 1. Global Perturbation Limit `pertC` and Weighted `ℓ¹_r` Convergence (`main.tex` §5.1) -/

/-- Pointwise convergence of the Cauchy sequence `N ↦ pertTruncWeightedLP N hr t` in
`lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1` for every regularity `r ≥ 0` and time `t : ℝ`. -/
theorem exists_tendsto_pertTruncWeightedLP {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ∃ F : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1,
      Tendsto (fun N : ℕ ↦ pertTruncWeightedLP N hr t) atTop (𝓝 F) := by
  obtain ⟨N₀, hN₀⟩ := exists_gt_stageTime t
  obtain ⟨K, C, hK_pos, _, hsub⟩ := exists_norm_pertTruncWeightedLP_sub_le hr
  obtain ⟨hsum, _⟩ := exists_tsum_rpow_mul_betaSeq_mul_exp_le (2 * r) C
  have hlim0 : Tendsto
      (fun N : ℕ ↦ K * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C * (N : ℝ)))
      atTop (𝓝 0) := by
    have h0 := hsum.tendsto_atTop_zero.const_mul K
    rw [mul_zero] at h0
    exact h0.congr fun N ↦ by ring
  have hcauchy : CauchySeq (fun N : ℕ ↦ pertTruncWeightedLP N hr t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim0.eventually (gt_mem_nhds hε))
    refine ⟨max N₀ N₁, fun M hM N hN ↦ ?_⟩
    rcases le_total M N with hMN | hNM
    · have hM1 : N₁ ≤ M := (le_max_right N₀ N₁).trans hM
      have hMt : t ≤ stageTime M :=
        hN₀.le.trans (stageTime_strictMono.monotone ((le_max_left N₀ N₁).trans hM))
      rw [dist_comm, dist_eq_norm]
      exact (hsub hMN hMt).trans_lt (hN₁ M hM1)
    · have hN1 : N₁ ≤ N := (le_max_right N₀ N₁).trans hN
      have hNt : t ≤ stageTime N :=
        hN₀.le.trans (stageTime_strictMono.monotone ((le_max_left N₀ N₁).trans hN))
      rw [dist_eq_norm]
      exact (hsub hNM hNt).trans_lt (hN₁ N hN1)
  exact cauchySeq_tendsto_of_complete hcauchy

/-- Global limit Sobolev-weighted `ℓ¹` perturbation curve `pertCWeightedLP hr : ℝ → ℓ¹(ℤ², ℂ)` for
every regularity `r ≥ 0`. -/
def pertCWeightedLP {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1 :=
  Classical.choose (exists_tendsto_pertTruncWeightedLP hr t)

/-- Definitional expansion of `pertCWeightedLP`. -/
theorem pertCWeightedLP_def {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    pertCWeightedLP hr t = Classical.choose (exists_tendsto_pertTruncWeightedLP hr t) := rfl

/-- Convergence `pertTruncWeightedLP N hr t → pertCWeightedLP hr t` in `ℓ¹(ℤ², ℂ)` as `N → ∞`. -/
theorem tendsto_pertTruncWeightedLP {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ pertTruncWeightedLP N hr t) atTop (𝓝 (pertCWeightedLP hr t)) :=
  Classical.choose_spec (exists_tendsto_pertTruncWeightedLP hr t)

/-- Global unweighted `ℓ¹(ℤ², ℂ)` perturbation curve `pertCLP`. -/
def pertCLP (t : ℝ) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1 :=
  pertCWeightedLP (le_rfl : (0 : ℝ) ≤ 0) t

/-- Definitional expansion of `pertCLP`. -/
theorem pertCLP_def (t : ℝ) :
    pertCLP t = pertCWeightedLP (le_rfl : (0 : ℝ) ≤ 0) t := rfl

/-- Convergence `pertTruncLP N t → pertCLP t` in `ℓ¹(ℤ², ℂ)` as `N → ∞`. -/
theorem tendsto_pertTruncLP (t : ℝ) :
    Tendsto (fun N : ℕ ↦ pertTruncLP N t) atTop (𝓝 (pertCLP t)) := by
  rw [pertCLP_def]
  simpa only [pertTruncWeightedLP_zero_eq_pertTruncLP] using
    tendsto_pertTruncWeightedLP (le_rfl : (0 : ℝ) ≤ 0) t

/-- Global perturbation mode `pertC n t` at lattice frequency `n : Fin 2 → ℤ` and time `t : ℝ`. -/
def pertC (n : Fin 2 → ℤ) (t : ℝ) : ℂ :=
  (pertCLP t : (Fin 2 → ℤ) → ℂ) n

/-- Definitional expansion of `pertC`. -/
theorem pertC_def (n : Fin 2 → ℤ) (t : ℝ) :
    pertC n t = (pertCLP t : (Fin 2 → ℤ) → ℂ) n := rfl

/-- Coordinate evaluation of `pertCLP t` at mode `n`. -/
@[simp, grind =]
theorem pertCLP_apply (t : ℝ) (n : Fin 2 → ℤ) :
    (pertCLP t : (Fin 2 → ℤ) → ℂ) n = pertC n t := rfl

/-- Coordinatewise convergence `pertTrunc N n t → pertC n t` as `N → ∞`. -/
theorem tendsto_pertTrunc (n : Fin 2 → ℤ) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ pertTrunc N n t) atTop (𝓝 (pertC n t)) :=
  (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n).continuous.tendsto _ |>.comp
    (tendsto_pertTruncLP t)

/-- Coordinate evaluation of `pertCWeightedLP hr t` at mode `n`. -/
@[simp, grind =]
theorem pertCWeightedLP_apply {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (n : Fin 2 → ℤ) :
    (pertCWeightedLP hr t : (Fin 2 → ℤ) → ℂ) n =
      (PeriodicBox.sobolevWeight torusLen r n : ℂ) * pertC n t := by
  let ev := lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n
  have h1 : Tendsto (fun N : ℕ ↦ (pertTruncWeightedLP N hr t : (Fin 2 → ℤ) → ℂ) n)
      atTop (𝓝 ((pertCWeightedLP hr t : (Fin 2 → ℤ) → ℂ) n)) :=
    ev.continuous.tendsto _ |>.comp (tendsto_pertTruncWeightedLP hr t)
  have h2 : Tendsto (fun N : ℕ ↦ (pertTruncWeightedLP N hr t : (Fin 2 → ℤ) → ℂ) n)
      atTop (𝓝 ((PeriodicBox.sobolevWeight torusLen r n : ℂ) * pertC n t)) := by
    simp_rw [pertTruncWeightedLP_apply]
    exact (tendsto_pertTrunc n t).const_mul _
  exact tendsto_nhds_unique h1 h2

/-- Uniform Cauchy tail bound on `pertCWeightedLP hr t - pertTruncWeightedLP N hr t` for all
`t ≤ stageTime N`. -/
theorem exists_norm_pertCWeightedLP_sub_pertTruncWeightedLP_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (N : ℕ) {t : ℝ}, t ≤ stageTime N →
      ‖pertCWeightedLP hr t - pertTruncWeightedLP N hr t‖ ≤
        K * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C * (N : ℝ)) := by
  obtain ⟨K, C, hK, hC, hsub⟩ := exists_norm_pertTruncWeightedLP_sub_le hr
  refine ⟨K, C, hK, hC, fun N {t} htN ↦ ?_⟩
  have hlim : Tendsto
      (fun M : ℕ ↦ ‖pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t‖)
      atTop (𝓝 ‖pertCWeightedLP hr t - pertTruncWeightedLP N hr t‖) :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto _).comp
      (tendsto_pertTruncWeightedLP hr t)
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun M hNM ↦ hsub hNM htN⟩)

/-- Continuity of the global Sobolev-weighted `ℓ¹` perturbation curve `pertCWeightedLP hr`. -/
@[fun_prop]
theorem continuous_pertCWeightedLP {r : ℝ} (hr : 0 ≤ r) : Continuous (pertCWeightedLP hr) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨N₀, ht₀⟩ := exists_gt_stageTime t₀
  obtain ⟨K, C, _, _, htail⟩ := exists_norm_pertCWeightedLP_sub_pertTruncWeightedLP_le hr
  obtain ⟨hsum, _⟩ := exists_tsum_rpow_mul_betaSeq_mul_exp_le (2 * r) C
  have hlim0 : Tendsto
      (fun N : ℕ ↦ K * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C * (N : ℝ)))
      atTop (𝓝 0) := by
    have h0 := hsum.tendsto_atTop_zero.const_mul K
    rw [mul_zero] at h0
    exact h0.congr fun N ↦ by ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hlim0.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  let N := max N₀ N₁
  have hTN : t₀ < stageTime N :=
    ht₀.trans_le (stageTime_strictMono.monotone (le_max_left N₀ N₁))
  have htail_N : ∀ {t : ℝ}, t ≤ stageTime N →
      ‖pertCWeightedLP hr t - pertTruncWeightedLP N hr t‖ < ε / 3 := fun {t} ht ↦
    (htail N ht).trans_lt (hN₁ N (le_max_right N₀ N₁))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_pertTruncWeightedLP N hr).continuousAt (ε / 3) (by positivity)
  refine ⟨min δ (stageTime N - t₀), lt_min hδ_pos (sub_pos.mpr hTN), fun t ht ↦ ?_⟩
  have h1 : dist t t₀ < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have h2 : t < stageTime N := by
    have : |t - t₀| < stageTime N - t₀ := by
      simpa only [Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
    linarith [(abs_lt.mp this).2]
  have htri : dist (pertCWeightedLP hr t) (pertCWeightedLP hr t₀) ≤
      ‖pertCWeightedLP hr t - pertTruncWeightedLP N hr t‖ +
        dist (pertTruncWeightedLP N hr t) (pertTruncWeightedLP N hr t₀) +
        ‖pertCWeightedLP hr t₀ - pertTruncWeightedLP N hr t₀‖ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsplit : pertCWeightedLP hr t - pertCWeightedLP hr t₀ =
        (pertCWeightedLP hr t - pertTruncWeightedLP N hr t) +
          (pertTruncWeightedLP N hr t - pertTruncWeightedLP N hr t₀) -
          (pertCWeightedLP hr t₀ - pertTruncWeightedLP N hr t₀) := by abel
    have hna := norm_add_le
      (pertCWeightedLP hr t - pertTruncWeightedLP N hr t)
      (pertTruncWeightedLP N hr t - pertTruncWeightedLP N hr t₀)
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hna le_rfl)
  linarith [htail_N h2.le, hδ h1, htail_N hTN.le]

/-- Continuity of the global unweighted `ℓ¹(ℤ², ℂ)` perturbation curve `pertCLP`. -/
@[fun_prop]
theorem continuous_pertCLP : Continuous pertCLP :=
  continuous_pertCWeightedLP (le_rfl : (0 : ℝ) ≤ 0)

/-- Continuity of `pertC n` on `ℝ` for every lattice mode `n`. -/
@[fun_prop]
theorem continuous_pertC (n : Fin 2 → ℤ) : Continuous (pertC n) :=
  (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 1 n).continuous.comp continuous_pertCLP

/-- Constancy of `pertCLP` on `(-∞, 0]`. -/
theorem pertCLP_eq_of_nonpos {t : ℝ} (ht : t ≤ 0) : pertCLP t = pertCLP 0 := by
  have heq : (fun N : ℕ ↦ pertTruncLP N t) = fun N : ℕ ↦ pertTruncLP N 0 := funext fun N ↦ by
    rw [← pertTruncWeightedLP_zero_eq_pertTruncLP,
      pertTruncWeightedLP_eq_of_nonpos N (le_rfl : (0 : ℝ) ≤ 0) ht,
      pertTruncWeightedLP_zero_eq_pertTruncLP]
  exact tendsto_nhds_unique (tendsto_pertTruncLP t) (heq ▸ tendsto_pertTruncLP 0)

/-- Constancy of `pertC n` on `(-∞, 0]`. -/
theorem pertC_eq_of_nonpos (n : Fin 2 → ℤ) {t : ℝ} (ht : t ≤ 0) : pertC n t = pertC n 0 := by
  rw [pertC_def, pertC_def, pertCLP_eq_of_nonpos ht]

/-- Global Sobolev-weighted `ℓ¹` bound on `pertCWeightedLP hr t` for every `r ≥ 0`. -/
theorem exists_norm_pertCWeightedLP_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ t : ℝ,
      ‖pertCWeightedLP hr t‖ ≤
        K * (normZ (resL (stageIdx t))) ^ (2 * r) *
          betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) := by
  obtain ⟨K, C, hK, hC, hbound⟩ := exists_norm_pertTruncWeightedLP_le hr
  refine ⟨K, C, hK, hC, fun t ↦ ?_⟩
  exact le_of_tendsto ((continuous_norm.tendsto _).comp (tendsto_pertTruncWeightedLP hr t))
    (Eventually.of_forall fun N ↦ hbound N t)

/-- Global unweighted `ℓ¹` bound on `pertCLP t`. -/
theorem exists_norm_pertCLP_le :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ t : ℝ,
      ‖pertCLP t‖ ≤ K * betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) := by
  obtain ⟨K, C, hK, hC, hbound⟩ := exists_norm_pertCWeightedLP_le (le_rfl : (0 : ℝ) ≤ 0)
  exact ⟨K, C, hK, hC, fun t ↦ by
    rw [pertCLP_def]
    simpa only [mul_zero, Real.rpow_zero, mul_one] using hbound t⟩

/-- Decay `‖pertCWeightedLP hr t‖ → 0` as `t → +∞` for every regularity `r ≥ 0`. -/
theorem tendsto_norm_pertCWeightedLP_zero {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun t : ℝ ↦ ‖pertCWeightedLP hr t‖) atTop (𝓝 0) := by
  obtain ⟨K, C, _, _, hbound⟩ := exists_norm_pertCWeightedLP_le hr
  obtain ⟨hsum, _⟩ := exists_tsum_rpow_mul_betaSeq_mul_exp_le (2 * r) C
  have hseq : Tendsto
      (fun k : ℕ ↦ K * (normZ (resL k)) ^ (2 * r) * betaSeq k * Real.exp (C * (k : ℝ)))
      atTop (𝓝 0) := by
    have h0 := hsum.tendsto_atTop_zero.const_mul K
    rw [mul_zero] at h0
    exact h0.congr fun k ↦ by ring
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hseq.comp tendsto_stageIdx_atTop)

/-- Decay `‖pertCLP t‖ → 0` as `t → +∞`. -/
theorem tendsto_norm_pertCLP_zero : Tendsto (fun t : ℝ ↦ ‖pertCLP t‖) atTop (𝓝 0) :=
  tendsto_norm_pertCWeightedLP_zero (le_rfl : (0 : ℝ) ≤ 0)

private def couplingTerm (c : (Fin 2 → ℤ) → ℝ → ℂ) (n : Fin 2 → ℤ) (s : ℝ) : ℂ :=
  ∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
    c m s * (potV (n - m) s : ℂ) *
      (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
        Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ)))

private lemma activePotIdx_lt_of_le_stageTime {M : ℕ} {s : ℝ} (hs : s ≤ stageTime M) :
    activePotIdx s < M + 2 := by
  have hlt : s < stageTime (M + 1) := hs.trans_lt (stageTime_strictMono (Nat.lt_succ_self M))
  have hidx : stageIdx s ≤ M := by
    by_cases hs0 : 0 ≤ s
    · exact Nat.lt_succ_iff.mp
        (stageTime_strictMono.lt_iff_lt.mp ((stageTime_stageIdx_mem hs0).1.trans_lt hlt))
    · rw [stageIdx_of_nonpos (le_of_not_ge hs0)]; exact Nat.zero_le M
  have hle := (stageIdx_le_activePotIdx s).2
  omega

private lemma couplingTerm_eq_potR (c : (Fin 2 → ℤ) → ℝ → ℂ) (n : Fin 2 → ℤ) (s : ℝ) :
    couplingTerm c n s =
      (potR (activePotIdx s) s : ℂ) *
        (c (n - resL (activePotIdx s)) s *
            (Complex.exp (-Complex.I * (omegaPlus (n - resL (activePotIdx s)) n : ℂ) * (s : ℂ)) -
              Complex.exp (-Complex.I *
                (omegaMinus (n - resL (activePotIdx s)) n : ℂ) * (s : ℂ))) +
          c (n + resL (activePotIdx s)) s *
            (Complex.exp (-Complex.I * (omegaPlus (n + resL (activePotIdx s)) n : ℂ) * (s : ℂ)) -
              Complex.exp (-Complex.I *
                (omegaMinus (n + resL (activePotIdx s)) n : ℂ) * (s : ℂ)))) := by
  set k := activePotIdx s
  have hne : n - resL k ≠ n + resL k := fun h ↦
    resL_neg_ne k k (add_left_cancel (a := n) (by simpa [sub_eq_add_neg] using h)).symm
  rw [couplingTerm, Finset.sum_pair hne, sub_sub_cancel,
    show n - (n + resL k) = -resL k by abel, potV_resL, potV_neg_resL]
  ring

private lemma continuous_couplingTerm {c : (Fin 2 → ℤ) → ℝ → ℂ}
    (hc : ∀ m, Continuous (c m)) (n : Fin 2 → ℤ) :
    Continuous (couplingTerm c n) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let M := stageIdx s₀ + 1
  have hlt : s₀ < stageTime M := by
    by_cases hs0 : 0 ≤ s₀
    · exact (stageTime_stageIdx_mem hs0).2
    · linarith [stageTime_nonneg M]
  let term (m : Fin 2 → ℤ) (s : ℝ) : ℂ :=
    c m s * (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
      Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ)))
  have hterm (m : Fin 2 → ℤ) : Continuous (term m) := by dsimp only [term]; fun_prop
  have hfin : Continuous fun s : ℝ ↦ ∑ k ∈ Finset.range (M + 2),
      (potR k s : ℂ) * (term (n - resL k) s + term (n + resL k) s) :=
    continuous_finsetSum _ fun k _ ↦
      (Complex.continuous_ofReal.comp (continuous_potR k)).mul ((hterm _).add (hterm _))
  refine hfin.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hlt] with s hs
  have hact := activePotIdx_lt_of_le_stageTime hs.le
  rw [couplingTerm_eq_potR, Finset.sum_eq_single (activePotIdx s)]
  · intro k _ hk; simp [potR_eq_zero_of_ne_activePotIdx s hk]
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hact)).elim

private lemma norm_couplingTerm_sub_le (c₁ c₂ : (Fin 2 → ℤ) → ℝ → ℂ) {s : ℝ}
    {F₁ F₂ : L1Seq} (hF₁ : ∀ m, c₁ m s = (F₁ : (Fin 2 → ℤ) → ℂ) m)
    (hF₂ : ∀ m, c₂ m s = (F₂ : (Fin 2 → ℤ) → ℂ) m) (n : Fin 2 → ℤ) :
    ‖couplingTerm c₁ n s - couplingTerm c₂ n s‖ ≤ 32 * ‖F₁ - F₂‖ := by
  have hdiff : couplingTerm c₁ n s - couplingTerm c₂ n s =
      couplingTerm (fun m τ ↦ c₁ m τ - c₂ m τ) n s := by
    simp only [couplingTerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  rw [hdiff, couplingTerm_eq_potR, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (potR_nonneg _ s)]
  have hpot : potR (activePotIdx s) s ≤ 8 := by
    have h1 := potR_le (activePotIdx s) s
    have h2 : betaSeq (activePotIdx s) ≤ 1 :=
      ((betaSeq_strictAnti.antitone (Nat.zero_le _)).trans (betaSeq_lt_inv_thousand 0).le).trans
        (by norm_num)
    linarith
  have hexp (kω : ℤ) : ‖Complex.exp (-Complex.I * (kω : ℂ) * (s : ℂ))‖ = 1 := by
    rw [show -Complex.I * (kω : ℂ) * (s : ℂ) = ((-(kω : ℝ) * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hph (m : Fin 2 → ℤ) :
      ‖Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
        Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [hexp, hexp]; norm_num)
  have hterm (m : Fin 2 → ℤ) :
      ‖(c₁ m s - c₂ m s) *
        (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
          Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ)))‖ ≤ 2 * ‖F₁ - F₂‖ := by
    rw [norm_mul, mul_comm 2]
    refine mul_le_mul ?_ (hph m) (norm_nonneg _) (norm_nonneg _)
    rw [hF₁ m, hF₂ m, ← Pi.sub_apply, ← lp.coeFn_sub]
    exact lp.norm_apply_le_norm one_ne_zero (F₁ - F₂) m
  calc potR (activePotIdx s) s *
        ‖(c₁ (n - resL (activePotIdx s)) s - c₂ (n - resL (activePotIdx s)) s) *
            (Complex.exp (-Complex.I * (omegaPlus (n - resL (activePotIdx s)) n : ℂ) * (s : ℂ)) -
              Complex.exp (-Complex.I *
                (omegaMinus (n - resL (activePotIdx s)) n : ℂ) * (s : ℂ))) +
          (c₁ (n + resL (activePotIdx s)) s - c₂ (n + resL (activePotIdx s)) s) *
            (Complex.exp (-Complex.I * (omegaPlus (n + resL (activePotIdx s)) n : ℂ) * (s : ℂ)) -
              Complex.exp (-Complex.I *
                (omegaMinus (n + resL (activePotIdx s)) n : ℂ) * (s : ℂ)))‖
      ≤ 8 * (2 * ‖F₁ - F₂‖ + 2 * ‖F₁ - F₂‖) :=
        mul_le_mul hpot
          ((norm_add_le _ _).trans
            (add_le_add (hterm (n - resL (activePotIdx s)))
              (hterm (n + resL (activePotIdx s)))))
          (norm_nonneg _) (by positivity)
    _ = 32 * ‖F₁ - F₂‖ := by ring

/-- Global perturbation differential equation satisfied by `pertC n` on all of `ℝ`. -/
theorem hasDerivAt_pertC (n : Fin 2 → ℤ) (t : ℝ) :
    HasDerivAt (pertC n)
      ((∑ m ∈ ({n - resL (activePotIdx t), n + resL (activePotIdx t)} : Finset (Fin 2 → ℤ)),
          pertC m t * (potV (n - m) t : ℂ) *
            (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
              Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) +
        pertForcing n t) t := by
  let R (s : ℝ) : ℂ := couplingTerm pertC n s + pertForcing n s
  have hR_cont : Continuous R :=
    (continuous_couplingTerm continuous_pertC n).add (continuous_pertForcing n)
  obtain ⟨K, C, _, _, htail⟩ :=
    exists_norm_pertCWeightedLP_sub_pertTruncWeightedLP_le (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨hsum, _⟩ := exists_tsum_rpow_mul_betaSeq_mul_exp_le (0 : ℝ) C
  have hlim0 : Tendsto
      (fun N : ℕ ↦ 32 * (K * betaSeq N * Real.exp (C * (N : ℝ)))) atTop (𝓝 0) := by
    have h0 := hsum.tendsto_atTop_zero.const_mul (32 * K)
    rw [mul_zero] at h0
    exact h0.congr fun N ↦ by simp only [Real.rpow_zero, one_mul]; ring
  have hint_eq : ∀ b : ℝ, pertC n b - pertC n 0 = ∫ s in (0 : ℝ)..b, R s := by
    intro b
    obtain ⟨N₀, hN₀⟩ := exists_gt_stageTime (max 0 b)
    have hN₀_0 : 0 ≤ stageTime N₀ := (le_max_left 0 b).trans hN₀.le
    have hN₀_b : b ≤ stageTime N₀ := (le_max_right 0 b).trans hN₀.le
    let RN (N : ℕ) (s : ℝ) : ℂ := couplingTerm (pertTrunc N) n s + pertForcing n s
    have hRN_cont (N : ℕ) : Continuous (RN N) :=
      (continuous_couplingTerm (continuous_pertTrunc N) n).add (continuous_pertForcing n)
    have hftc_N : ∀ N ≥ N₀, pertTrunc N n b - pertTrunc N n 0 = ∫ s in (0 : ℝ)..b, RN N s := by
      intro N hN
      have hTN : stageTime N₀ ≤ stageTime N := stageTime_strictMono.monotone hN
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_)
        ((hRN_cont N).intervalIntegrable 0 b)).symm
      rw [mem_uIcc] at hs
      have hsN : s ≤ stageTime N := by
        rcases hs with ⟨_, hsb⟩ | ⟨_, hs0⟩
        · exact hsb.trans (hN₀_b.trans hTN)
        · exact hs0.trans (hN₀_0.trans hTN)
      exact hasDerivAt_pertTrunc N n hsN
    have hlhs : Tendsto (fun N : ℕ ↦ pertTrunc N n b - pertTrunc N n 0)
        atTop (𝓝 (pertC n b - pertC n 0)) :=
      (tendsto_pertTrunc n b).sub (tendsto_pertTrunc n 0)
    have hrhs : Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..b, RN N s)
        atTop (𝓝 (∫ s in (0 : ℝ)..b, R s)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [zero_mul] using hlim0.mul_const |b - 0|)
      rw [eventually_atTop]
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hTN : stageTime N₀ ≤ stageTime N := stageTime_strictMono.monotone hN
      rw [← intervalIntegral.integral_sub ((hRN_cont N).intervalIntegrable 0 b)
        (hR_cont.intervalIntegrable 0 b)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 32 * (K * betaSeq N * Real.exp (C * (N : ℝ)))) fun s hs ↦ ?_).trans_eq
        (by ring)
      have hsN : s ≤ stageTime N := by
        rcases mem_uIoc.mp hs with ⟨_, hsb⟩ | ⟨_, hs0⟩
        · exact hsb.trans (hN₀_b.trans hTN)
        · exact hs0.trans (hN₀_0.trans hTN)
      have hsub : RN N s - R s = couplingTerm (pertTrunc N) n s - couplingTerm pertC n s := by
        dsimp only [RN, R]; ring
      rw [hsub]
      calc ‖couplingTerm (pertTrunc N) n s - couplingTerm pertC n s‖
          ≤ 32 * ‖pertTruncLP N s - pertCLP s‖ :=
            norm_couplingTerm_sub_le (pertTrunc N) pertC (fun m ↦ rfl) (fun m ↦ rfl) n
        _ = 32 * ‖pertCLP s - pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0) s‖ := by
            rw [pertTruncWeightedLP_zero_eq_pertTruncLP, norm_sub_rev]
        _ ≤ 32 * (K * (normZ (resL N)) ^ (2 * (0 : ℝ)) * betaSeq N * Real.exp (C * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (htail N hsN) (by positivity)
        _ = 32 * (K * betaSeq N * Real.exp (C * (N : ℝ))) := by
            rw [mul_zero, Real.rpow_zero, mul_one]
    exact tendsto_nhds_unique (hlhs.congr' (eventually_atTop.mpr ⟨N₀, hftc_N⟩)) hrhs
  have hI_der : HasDerivAt (fun b : ℝ ↦ pertC n 0 + ∫ s in (0 : ℝ)..b, R s) (R t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hR_cont.intervalIntegrable 0 t)
      (hR_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hR_cont.continuousAt).const_add _
  exact hI_der.congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ by dsimp only; rw [← hint_eq b, add_sub_cancel])

/-! ### 2. Full Interaction-Picture Solution `fullA` and Weighted `ℓ¹_r` Regularity -/

/-- Bundled Sobolev-weighted `ℓ¹(ℤ², ℂ)` lift of the resonant profile `resA` at regularity
`r : ℝ`. -/
def resAWeightedLP (r : ℝ) (t : ℝ) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1 :=
  ∑ n ∈ finsetE resM resL (stageIdx t),
    lp.single 1 n ((PeriodicBox.sobolevWeight torusLen r n : ℂ) * resA n t)

/-- Definitional expansion of `resAWeightedLP`. -/
theorem resAWeightedLP_def (r : ℝ) (t : ℝ) :
    resAWeightedLP r t =
      ∑ n ∈ finsetE resM resL (stageIdx t),
        lp.single 1 n ((PeriodicBox.sobolevWeight torusLen r n : ℂ) * resA n t) := rfl

/-- Coordinate evaluation of `resAWeightedLP r t` at mode `n`. -/
@[simp, grind =]
theorem resAWeightedLP_apply (r : ℝ) (t : ℝ) (n : Fin 2 → ℤ) :
    (resAWeightedLP r t : (Fin 2 → ℤ) → ℂ) n =
      (PeriodicBox.sobolevWeight torusLen r n : ℂ) * resA n t := by
  rw [resAWeightedLP_def, lp.coeFn_sum, Finset.sum_apply]
  by_cases hn : n ∈ finsetE resM resL (stageIdx t)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [Pi.single_eq_of_ne (Ne.symm hmn)]
    · exact fun hnot ↦ (hnot hn).elim
  · rw [resA_eq_zero_of_notMem_finsetE hn, mul_zero]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hne : n ≠ m := by rintro rfl; exact hn hm
      simp [Pi.single_eq_of_ne hne]

/-- Continuity of `resAWeightedLP r : ℝ → ℓ¹(ℤ², ℂ)` for every `r : ℝ`. -/
@[fun_prop]
theorem continuous_resAWeightedLP (r : ℝ) : Continuous (resAWeightedLP r) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let M := stageIdx t₀ + 1
  let S : Finset (Fin 2 → ℤ) := (Finset.range (M + 1)).biUnion (finsetE resM resL)
  have hlt : t₀ < stageTime M := by
    by_cases ht0 : 0 ≤ t₀
    · exact (stageTime_stageIdx_mem ht0).2
    · linarith [stageTime_nonneg M]
  have hS_cont : Continuous fun t : ℝ ↦
      ∑ n ∈ S, lp.single 1 n ((PeriodicBox.sobolevWeight torusLen r n : ℂ) * resA n t) :=
    continuous_finsetSum _ fun n _ ↦
      (lp.isometry_single (E := fun _ : Fin 2 → ℤ ↦ ℂ) (p := 1) n).continuous.comp
        (continuous_const.mul (continuous_resA n))
  refine hS_cont.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hlt] with t ht
  have hidx : stageIdx t < M + 1 := by
    by_cases ht0 : 0 ≤ t
    · exact Nat.lt_succ_of_lt
        (stageTime_strictMono.lt_iff_lt.mp ((stageTime_stageIdx_mem ht0).1.trans_lt ht))
    · rw [stageIdx_of_nonpos (le_of_not_ge ht0)]; exact Nat.succ_pos M
  have hsub : finsetE resM resL (stageIdx t) ⊆ S :=
    Finset.subset_biUnion_of_mem (finsetE resM resL) (Finset.mem_range.mpr hidx)
  ext n
  rw [lp.coeFn_sum, Finset.sum_apply, resAWeightedLP_apply]
  by_cases hn : n ∈ S
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [Pi.single_eq_of_ne (Ne.symm hmn)]
    · exact fun hnot ↦ (hnot hn).elim
  · rw [resA_eq_zero_of_notMem_finsetE (fun hmem ↦ hn (hsub hmem)), mul_zero]
    exact (Finset.sum_eq_zero fun m hm ↦ by
      have hne : n ≠ m := by rintro rfl; exact hn hm
      simp [Pi.single_eq_of_ne hne]).symm

/-- Full interaction-picture Fourier mode `fullA n t = resA n t + pertC n t`. -/
def fullA (n : Fin 2 → ℤ) (t : ℝ) : ℂ :=
  resA n t + pertC n t

/-- Definitional expansion of `fullA`. -/
theorem fullA_def (n : Fin 2 → ℤ) (t : ℝ) : fullA n t = resA n t + pertC n t := rfl

/-- Continuity of `fullA n` on `ℝ` for every lattice mode `n`. -/
@[fun_prop]
theorem continuous_fullA (n : Fin 2 → ℤ) : Continuous (fullA n) :=
  (continuous_resA n).add (continuous_pertC n)

/-- Bundled Sobolev-weighted `ℓ¹(ℤ², ℂ)` trajectory of `fullA` for `r ≥ 0`. -/
def fullAWeightedLP {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1 :=
  resAWeightedLP r t + pertCWeightedLP hr t

/-- Definitional expansion of `fullAWeightedLP`. -/
theorem fullAWeightedLP_def {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    fullAWeightedLP hr t = resAWeightedLP r t + pertCWeightedLP hr t := rfl

/-- Coordinate evaluation of `fullAWeightedLP hr t` at mode `n`. -/
@[simp, grind =]
theorem fullAWeightedLP_apply {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (n : Fin 2 → ℤ) :
    (fullAWeightedLP hr t : (Fin 2 → ℤ) → ℂ) n =
      (PeriodicBox.sobolevWeight torusLen r n : ℂ) * fullA n t := by
  rw [fullAWeightedLP_def, lp.coeFn_add, Pi.add_apply, resAWeightedLP_apply,
    pertCWeightedLP_apply, fullA_def, mul_add]

/-- Continuity of `fullAWeightedLP hr : ℝ → ℓ¹(ℤ², ℂ)` for every regularity `r ≥ 0`. -/
@[fun_prop]
theorem continuous_fullAWeightedLP {r : ℝ} (hr : 0 ≤ r) : Continuous (fullAWeightedLP hr) :=
  (continuous_resAWeightedLP r).add (continuous_pertCWeightedLP hr)

/-- Continuous Sobolev-weighted `ℓ¹` regularity of `fullA` for all `r ≥ 0`, matching the
hypothesis of `modalToSobolev`, `modalToPhys`, and `modalToTorus`. -/
theorem exists_lp_sobolevWeight_fullA (r : ℝ) (hr : 0 ≤ r) :
    ∃ F : ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1, Continuous F ∧
      ∀ (t : ℝ) (n : Fin 2 → ℤ),
        (F t : (Fin 2 → ℤ) → ℂ) n = (PeriodicBox.sobolevWeight torusLen r n : ℂ) * fullA n t :=
  ⟨fullAWeightedLP hr, continuous_fullAWeightedLP hr, fullAWeightedLP_apply hr⟩

private lemma potV_sub_eq_zero_of_notMem {n m : Fin 2 → ℤ} {t : ℝ}
    (hm : m ∉ ({n - resL (activePotIdx t), n + resL (activePotIdx t)} : Finset (Fin 2 → ℤ))) :
    potV (n - m) t = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  by_cases hex : ∃ k : ℕ, n - m = resL k ∨ n - m = -resL k
  · obtain ⟨k, hk⟩ := hex
    have hk_ne : k ≠ activePotIdx t := by
      intro hkt; subst hkt
      rcases hk with h | h
      · exact hm.1 (by rw [show m = n - (n - m) by abel, h])
      · exact hm.2 (by rw [show m = n - (n - m) by abel, h, sub_neg_eq_add])
    rcases hk with h | h <;> simp [h, potR_eq_zero_of_ne_activePotIdx t hk_ne]
  · exact potV_eq_zero_of_forall_ne (fun k ↦ ⟨fun h ↦ hex ⟨k, Or.inl h⟩,
      fun h ↦ hex ⟨k, Or.inr h⟩⟩) t

/-- Full interaction-picture Fourier system `(\mathcal{FS})` solved by `fullA` on all of `ℝ`. -/
theorem hasDerivAt_fullA (n : Fin 2 → ℤ) (t : ℝ) :
    HasDerivAt (fullA n)
      (∑ m ∈ ({n - resL (activePotIdx t), n + resL (activePotIdx t)} : Finset (Fin 2 → ℤ)),
        fullA m t * (potV (n - m) t : ℂ) *
          (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) t := by
  let S_E : Finset (Fin 2 → ℤ) := finsetE resM resL (stageIdx t)
  let S_V : Finset (Fin 2 → ℤ) := {n - resL (activePotIdx t), n + resL (activePotIdx t)}
  let f_res (m : Fin 2 → ℤ) : ℂ :=
    resA m t * (potV (n - m) t : ℂ) *
      (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))
  have hsum_eq : (∑ m ∈ S_E, f_res m) = ∑ m ∈ S_V, f_res m := by
    have h1 : (∑ m ∈ S_E, f_res m) = ∑ m ∈ S_E ∪ S_V, f_res m :=
      Finset.sum_subset Finset.subset_union_left fun m _ hmE ↦ by
        simp [f_res, resA_eq_zero_of_notMem_finsetE hmE]
    have h2 : (∑ m ∈ S_V, f_res m) = ∑ m ∈ S_E ∪ S_V, f_res m :=
      Finset.sum_subset Finset.subset_union_right fun m _ hmV ↦ by
        simp [f_res, potV_sub_eq_zero_of_notMem hmV]
    exact h1.trans h2.symm
  have hres := (hasDerivAt_resA_add_pertForcing n t).1
  rw [show (∑ m ∈ S_E, f_res m) - pertForcing n t = (∑ m ∈ S_V, f_res m) - pertForcing n t from
    congrArg (· - pertForcing n t) hsum_eq] at hres
  refine (hres.add (hasDerivAt_pertC n t)).congr_deriv ?_
  calc ((∑ m ∈ S_V, f_res m) - pertForcing n t) +
        ((∑ m ∈ S_V, pertC m t * (potV (n - m) t : ℂ) *
            (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
              Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ)))) +
          pertForcing n t)
      = (∑ m ∈ S_V, f_res m) +
          ∑ m ∈ S_V, pertC m t * (potV (n - m) t : ℂ) *
            (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
              Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))) := by ring
    _ = ∑ m ∈ S_V, fullA m t * (potV (n - m) t : ℂ) *
          (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (t : ℂ))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [f_res]; rw [fullA_def]; ring

/-! ### 3. Global Smooth Turbulent Solutions and Exact `L²` Norm `2π` -/

/-- Global turbulent solution in periodic Sobolev space `PeriodicBox.PeriodicBoxSobolev torusLen s`
for every regularity `s : ℝ`. -/
def turbulentSolSobolev (s : ℝ) (t : ℝ) : PeriodicBox.PeriodicBoxSobolev torusLen s :=
  modalToSobolev fullA exists_lp_sobolevWeight_fullA s t

/-- Definitional expansion of `turbulentSolSobolev`. -/
theorem turbulentSolSobolev_def (s : ℝ) (t : ℝ) :
    turbulentSolSobolev s t = modalToSobolev fullA exists_lp_sobolevWeight_fullA s t := rfl

/-- Fourier coefficient formula for `turbulentSolSobolev`. -/
@[simp, grind =]
theorem turbulentSolSobolev_coeff (s : ℝ) (t : ℝ) (n : Fin 2 → ℤ) :
    (turbulentSolSobolev s t).coeff n = PeriodicBox.schrodingerPhase torusLen t n * fullA n t :=
  modalToSobolev_coeff exists_lp_sobolevWeight_fullA s t n

/-- Compatibility of `turbulentSolSobolev` with Sobolev inclusions `inclusion h`. -/
@[simp, grind =]
theorem inclusion_turbulentSolSobolev {r s : ℝ} (h : r ≤ s) (t : ℝ) :
    PeriodicBox.inclusion h (turbulentSolSobolev s t) = turbulentSolSobolev r t :=
  inclusion_modalToSobolev exists_lp_sobolevWeight_fullA h t

/-- Smoothness (`ContDiff ℝ n`) of `turbulentSolSobolev s : ℝ → PeriodicBoxSobolev torusLen s` for
every `s : ℝ` and `n : ℕ∞`. -/
theorem contDiff_turbulentSolSobolev (s : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (turbulentSolSobolev s) :=
  contDiff_modalToSobolev exists_lp_sobolevWeight_fullA hasDerivAt_fullA s

/-- Abstract Hilbert-space Schrödinger equation `i ∂_t u(t) = -Δ u(t) + V(t) u(t)` satisfied by
`turbulentSolSobolev s` for every `s > 1`. -/
theorem schrodinger_ode_turbulentSolSobolev {s : ℝ} (hs : (2 : ℝ) / 2 < s) (t : ℝ) :
    Complex.I • deriv (turbulentSolSobolev s) t =
      PeriodicBox.negLaplacian torusLen s (turbulentSolSobolev (s + 2) t) +
        PeriodicBox.mul hs (potentialSobolev s t) (turbulentSolSobolev s t) :=
  schrodinger_ode_modalToSobolev exists_lp_sobolevWeight_fullA hasDerivAt_fullA hs t

/-- Global $C^\infty$ $2\pi$-periodic physical-space turbulent solution `u(t, x)` on `ℝ × ℝ²`. -/
def turbulentSolPhys (t : ℝ) (x : Fin 2 → ℝ) : ℂ :=
  modalToPhys fullA exists_lp_sobolevWeight_fullA t x

/-- Definitional expansion of `turbulentSolPhys`. -/
theorem turbulentSolPhys_def (t : ℝ) (x : Fin 2 → ℝ) :
    turbulentSolPhys t x = modalToPhys fullA exists_lp_sobolevWeight_fullA t x := rfl

/-- Pointwise evaluation of `turbulentSolSobolev s t` agrees with `turbulentSolPhys t` for
every Sobolev level `s : ℝ`. -/
theorem torusEval_turbulentSolSobolev (s : ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    torusEval (turbulentSolSobolev s t) x = turbulentSolPhys t x := by
  have h1 : torusEval (turbulentSolSobolev s t) x =
      torusEval (turbulentSolSobolev (max s 2) t) x := by
    rw [← inclusion_turbulentSolSobolev (le_max_left s 2) t, torusEval_inclusion]
  have h2 : torusEval (turbulentSolSobolev 2 t) x =
      torusEval (turbulentSolSobolev (max s 2) t) x := by
    rw [← inclusion_turbulentSolSobolev (le_max_right s 2) t, torusEval_inclusion]
  rw [h1, ← h2, turbulentSolSobolev_def, turbulentSolPhys_def, modalToPhys_def]

/-- `2π`-periodicity of `turbulentSolPhys t` in each spatial coordinate `j : Fin 2`. -/
theorem turbulentSolPhys_periodic (t : ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    turbulentSolPhys t (Function.update x j (x j + 2 * Real.pi)) = turbulentSolPhys t x :=
  modalToPhys_periodic exists_lp_sobolevWeight_fullA t x j

/-- Joint $C^\infty$ smoothness of `(t, x) ↦ turbulentSolPhys t x` on `ℝ × ℝ²`. -/
theorem contDiff_turbulentSolPhys {n : ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) ↦ turbulentSolPhys p.1 p.2) :=
  contDiff_modalToPhys exists_lp_sobolevWeight_fullA hasDerivAt_fullA

/-- Classical pointwise Schrödinger PDE `i ∂_t u = -Δ_x u + V u` satisfied by `turbulentSolPhys`
everywhere on `ℝ × ℝ²`. -/
theorem classical_schrodinger_turbulentSolPhys (t : ℝ) (x : Fin 2 → ℝ) :
    Complex.I * deriv (fun τ ↦ turbulentSolPhys τ x) t =
      -(iteratedDeriv 2 (fun y ↦ turbulentSolPhys t (Function.update x 0 y)) (x 0) +
        iteratedDeriv 2 (fun y ↦ turbulentSolPhys t (Function.update x 1 y)) (x 1)) +
      (potentialPhys t x : ℂ) * turbulentSolPhys t x :=
  classical_schrodinger_modalToPhys exists_lp_sobolevWeight_fullA hasDerivAt_fullA t x

/-- Almost-everywhere agreement on `(0, 2π)^2` between `toL2` of `turbulentSolSobolev 0 t` and
`turbulentSolPhys t`. -/
theorem toL2_turbulentSolSobolev_ae_eq (t : ℝ) :
    (PeriodicBox.toL2 0 torusLen torusLen_pos
      (torusSubZeroEquiv 0 (turbulentSolSobolev 0 t)) : (Fin 2 → ℝ) → ℂ) =ᵐ[
        volume.restrict (PeriodicBox.boxDomain 0 torusLen)]
      turbulentSolPhys t :=
  toL2_modalToSobolev_ae_eq exists_lp_sobolevWeight_fullA t

/-- Quotient 2-torus turbulent solution on `ℝ × (Fin 2 → AddCircle (2 * π))`. -/
def turbulentSolTorus (t : ℝ) (q : Fin 2 → AddCircle (2 * Real.pi)) : ℂ :=
  modalToTorus fullA exists_lp_sobolevWeight_fullA t q

/-- Definitional expansion of `turbulentSolTorus`. -/
theorem turbulentSolTorus_def (t : ℝ) (q : Fin 2 → AddCircle (2 * Real.pi)) :
    turbulentSolTorus t q = modalToTorus fullA exists_lp_sobolevWeight_fullA t q := rfl

/-- Compatibility of `turbulentSolTorus` with the quotient projection `torusQuotMk`. -/
@[simp, grind =]
theorem turbulentSolTorus_torusQuotMk (t : ℝ) (x : Fin 2 → ℝ) :
    turbulentSolTorus t (torusQuotMk x) = turbulentSolPhys t x :=
  modalToTorus_torusQuotMk exists_lp_sobolevWeight_fullA t x

/-- Joint continuity of `(t, q) ↦ turbulentSolTorus t q` on
`ℝ × (Fin 2 → AddCircle (2 * π))`. -/
theorem continuous_turbulentSolTorus :
    Continuous (fun p : ℝ × (Fin 2 → AddCircle (2 * Real.pi)) ↦ turbulentSolTorus p.1 p.2) :=
  continuous_modalToTorus exists_lp_sobolevWeight_fullA

/-- Exact conserved $L^2$ (`H^0`) norm `‖turbulentSolSobolev 0 t‖ = 2 * π` for all `t : ℝ`. -/
theorem norm_turbulentSolSobolev_zero (t : ℝ) :
    ‖turbulentSolSobolev 0 t‖ = 2 * Real.pi := by
  let aSob (τ : ℝ) : PeriodicBox.PeriodicBoxSobolev torusLen 0 :=
    PeriodicBox.schrodinger torusLen 0 τ (lpOneToSobolev 0 (resAWeightedLP 0 τ))
  let cSob (τ : ℝ) : PeriodicBox.PeriodicBoxSobolev torusLen 0 :=
    PeriodicBox.schrodinger torusLen 0 τ (lpOneToSobolev 0 (pertCLP τ))
  have hdecomp (τ : ℝ) : turbulentSolSobolev 0 τ = aSob τ + cSob τ := by
    ext k
    simp only [turbulentSolSobolev_coeff, PeriodicBox.add_coeff, PeriodicBox.schrodinger_coeff,
      lpOneToSobolev_coeff, resAWeightedLP_apply, pertCLP_def, pertCWeightedLP_apply,
      PeriodicBox.sobolevWeight_zero_left, Complex.ofReal_one, inv_one, one_mul,
      fullA_def, mul_add, aSob, cSob]
  have haSob_norm (τ : ℝ) : ‖aSob τ‖ = 2 * Real.pi := by
    refine (sq_eq_sq₀ (norm_nonneg _) Real.two_pi_pos.le).mp ?_
    dsimp only [aSob]
    rw [PeriodicBox.norm_schrodinger, PeriodicBox.norm_sq_eq_tsum, boxVol_torusLen]
    have htsum : (∑' k : Fin 2 → ℤ,
        (1 + PeriodicBox.freqSq torusLen k) ^ (0 : ℝ) *
          ‖(lpOneToSobolev 0 (resAWeightedLP 0 τ)).coeff k‖ ^ 2) = 1 := by
      have hterm : (fun k : Fin 2 → ℤ ↦
          (1 + PeriodicBox.freqSq torusLen k) ^ (0 : ℝ) *
            ‖(lpOneToSobolev 0 (resAWeightedLP 0 τ)).coeff k‖ ^ 2) =
          fun k ↦ ‖resA k τ‖ ^ 2 := by
        ext k
        simp only [Real.rpow_zero, one_mul, lpOneToSobolev_coeff, resAWeightedLP_apply,
          PeriodicBox.sobolevWeight_zero_left, Complex.ofReal_one, inv_one]
      rw [hterm, tsum_eq_sum (s := finsetE resM resL (stageIdx τ)) fun k hk ↦ by
        simp [resA_eq_zero_of_notMem_finsetE hk], sum_norm_resA_sq τ]
    rw [htsum, mul_one]
  have hcSob_lim : Tendsto (fun τ : ℝ ↦ ‖cSob τ‖) atTop (𝓝 0) := by
    have hbd (τ : ℝ) : ‖cSob τ‖ ≤ 2 * Real.pi * ‖pertCLP τ‖ := by
      dsimp only [cSob]
      rw [PeriodicBox.norm_schrodinger]
      exact norm_lpOneToSobolev_le 0 (pertCLP τ)
    have hlim2 : Tendsto (fun τ : ℝ ↦ 2 * Real.pi * ‖pertCLP τ‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_norm_pertCLP_zero.const_mul (2 * Real.pi)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim2
  have hlim_u : Tendsto (fun τ : ℝ ↦ ‖turbulentSolSobolev 0 τ‖) atTop (𝓝 (2 * Real.pi)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hcSob_lim
    rw [Real.norm_eq_abs, hdecomp τ, ← haSob_norm τ]
    exact (abs_norm_sub_norm_le (aSob τ + cSob τ) (aSob τ)).trans_eq (by rw [add_sub_cancel_left])
  have hconst : Tendsto (fun τ : ℝ ↦ ‖turbulentSolSobolev 0 τ‖) atTop
      (𝓝 ‖turbulentSolSobolev 0 t‖) :=
    tendsto_const_nhds.congr fun τ ↦ by
      rw [turbulentSolSobolev_def, turbulentSolSobolev_def]
      exact (norm_modalToSobolev_zero_eq exists_lp_sobolevWeight_fullA hasDerivAt_fullA τ t).symm
  exact tendsto_nhds_unique hconst hlim_u

/-- Exact conserved physical-space $L^2((0, 2\pi)^2)$ norm of `turbulentSolSobolev 0 t`. -/
theorem norm_toL2_turbulentSolSobolev_zero (t : ℝ) :
    ‖PeriodicBox.toL2 0 torusLen torusLen_pos
      (torusSubZeroEquiv 0 (turbulentSolSobolev 0 t))‖ = 2 * Real.pi := by
  rw [PeriodicBox.norm_toL2, LinearIsometryEquiv.norm_map, norm_turbulentSolSobolev_zero]

/-- Uniform $L^2$-level lower bound `2 * π ≤ ‖turbulentSolSobolev s t‖` for all `s ≥ 0` and all
`t : ℝ`. -/
theorem two_pi_le_norm_turbulentSolSobolev {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    2 * Real.pi ≤ ‖turbulentSolSobolev s t‖ := by
  rw [← norm_turbulentSolSobolev_zero t, ← inclusion_turbulentSolSobolev hs t]
  exact PeriodicBox.norm_inclusion_le hs (turbulentSolSobolev s t)

/-! ### 4. Qualitative and Quantitative Logarithmic `Hˢ` Growth (`\label{grate}`, Sec. 5.2–5.3) -/

private lemma rpow_normZ_le_sobolevWeight {s : ℝ} (hs : 0 ≤ s) (m : Fin 2 → ℤ) :
    (normZ m) ^ s ≤ PeriodicBox.sobolevWeight torusLen s m := by
  rw [PeriodicBox.sobolevWeight_def, freqSq_torusLen, ← normZ_sq]
  have h1 : normZ m ^ 2 ≤ 1 + normZ m ^ 2 := le_add_of_nonneg_left zero_le_one
  have h2 : (normZ m ^ 2) ^ (s / 2) ≤ (1 + normZ m ^ 2) ^ (s / 2) :=
    Real.rpow_le_rpow (sq_nonneg _) h1 (by positivity)
  have h3 : (normZ m ^ 2) ^ (s / 2) = (normZ m) ^ s := by
    rw [← Real.rpow_natCast (normZ m) 2, ← Real.rpow_mul (normZ_nonneg m)]
    congr 1; push_cast; ring
  rwa [h3] at h2

private lemma exists_norm_turbulentSolSobolev_ge_resM_stageIdx {s : ℝ} (hs : 0 ≤ s) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t ≥ T₀,
      (Real.pi / 3) * (normZ (resM (stageIdx t))) ^ s ≤ ‖turbulentSolSobolev s t‖ := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (tendsto_norm_pertCLP_zero.eventually
    ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)).mono fun _ h ↦ h.le))
  refine ⟨max T₁ 0, le_max_right T₁ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₁ 0).trans ht
  have htT : T₁ ≤ t := (le_max_left T₁ 0).trans ht
  obtain ⟨m, _, hm_norm, hm_a⟩ := exists_norm_resA_ge (stageTime_stageIdx_mem ht0).1
  have hc_le : ‖pertC m t‖ ≤ 1 / 6 :=
    (lp.norm_apply_le_norm one_ne_zero (pertCLP t) m).trans (hT₁ t htT)
  have hfull : (1 / 6 : ℝ) ≤ ‖fullA m t‖ := by
    rw [fullA_def]
    linarith [show ‖resA m t‖ - ‖pertC m t‖ ≤ ‖resA m t + pertC m t‖ from by
      simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (resA m t) (-pertC m t)]
  have hcoeff := PeriodicBox.norm_coeff_le (turbulentSolSobolev s t) m
  have hm_coeff : ‖(turbulentSolSobolev s t).coeff m‖ = ‖fullA m t‖ := by
    rw [turbulentSolSobolev_coeff, norm_mul, PeriodicBox.norm_schrodingerPhase, one_mul]
  have hw_ge : 2 * Real.pi * (normZ (resM (stageIdx t))) ^ s ≤
      PeriodicBox.normWeight torusLen s m := by
    rw [PeriodicBox.normWeight_def, boxVol_torusLen, Real.sqrt_sq Real.two_pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    exact (Real.rpow_le_rpow (normZ_nonneg _) hm_norm hs).trans (rpow_normZ_le_sobolevWeight hs m)
  rw [hm_coeff] at hcoeff
  calc (Real.pi / 3) * (normZ (resM (stageIdx t))) ^ s
      = (2 * Real.pi * (normZ (resM (stageIdx t))) ^ s) * (1 / 6) := by ring
    _ ≤ PeriodicBox.normWeight torusLen s m * ‖fullA m t‖ :=
        mul_le_mul hw_ge hfull (by norm_num) (PeriodicBox.normWeight_nonneg torusLen s m)
    _ ≤ ‖turbulentSolSobolev s t‖ := hcoeff

/-- High-frequency Sobolev norm lower bound: for every `s ≥ 0`, there exists `c > 0` such that
`c * (normZ (resM N)) ^ s ≤ ‖turbulentSolSobolev s t‖` for all `N : ℕ` and `t ≥ stageTime N`. -/
theorem exists_norm_turbulentSolSobolev_ge_resM {s : ℝ} (hs : 0 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (t : ℝ), stageTime N ≤ t →
      c * (normZ (resM N)) ^ s ≤ ‖turbulentSolSobolev s t‖ := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (tendsto_norm_pertCLP_zero.eventually
    ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)).mono fun _ h ↦ h.le))
  obtain ⟨N₀, hN₀⟩ := exists_gt_stageTime (max T₁ 0)
  have hM₀_pos : 0 < (normZ (resM N₀)) ^ s := Real.rpow_pos_of_pos
    (lt_of_lt_of_le (by norm_num)
      (normZ_resM_zero ▸ normZ_resM_strictMono.monotone (Nat.zero_le N₀)))
    s
  let c : ℝ := min (Real.pi / 3) (2 * Real.pi / (normZ (resM N₀)) ^ s)
  have hc_pos : 0 < c := lt_min (by positivity) (div_pos Real.two_pi_pos hM₀_pos)
  refine ⟨c, hc_pos, fun N t htN ↦ ?_⟩
  by_cases hN : N₀ ≤ N
  · have htT₁ : T₁ ≤ t := (le_max_left T₁ 0).trans (hN₀.le.trans
      ((stageTime_strictMono.monotone hN).trans htN))
    obtain ⟨m, _, hm_norm, hm_a⟩ := exists_norm_resA_ge htN
    have hc_le : ‖pertC m t‖ ≤ 1 / 6 :=
      (lp.norm_apply_le_norm one_ne_zero (pertCLP t) m).trans (hT₁ t htT₁)
    have hfull : (1 / 6 : ℝ) ≤ ‖fullA m t‖ := by
      rw [fullA_def]
      linarith [show ‖resA m t‖ - ‖pertC m t‖ ≤ ‖resA m t + pertC m t‖ from by
        simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (resA m t) (-pertC m t)]
    have hcoeff := PeriodicBox.norm_coeff_le (turbulentSolSobolev s t) m
    rw [turbulentSolSobolev_coeff, norm_mul, PeriodicBox.norm_schrodingerPhase, one_mul] at hcoeff
    have hw_ge : 2 * Real.pi * (normZ (resM N)) ^ s ≤ PeriodicBox.normWeight torusLen s m := by
      rw [PeriodicBox.normWeight_def, boxVol_torusLen, Real.sqrt_sq Real.two_pi_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
      exact (Real.rpow_le_rpow (normZ_nonneg _) hm_norm hs).trans (rpow_normZ_le_sobolevWeight hs m)
    calc c * (normZ (resM N)) ^ s
        ≤ (Real.pi / 3) * (normZ (resM N)) ^ s :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (normZ_nonneg _) s)
      _ = (2 * Real.pi * (normZ (resM N)) ^ s) * (1 / 6) := by ring
      _ ≤ PeriodicBox.normWeight torusLen s m * ‖fullA m t‖ :=
          mul_le_mul hw_ge hfull (by norm_num) (PeriodicBox.normWeight_nonneg torusLen s m)
      _ ≤ ‖turbulentSolSobolev s t‖ := hcoeff
  · have hMN : (normZ (resM N)) ^ s ≤ (normZ (resM N₀)) ^ s :=
      Real.rpow_le_rpow (normZ_nonneg _) (normZ_resM_strictMono.monotone (le_of_not_ge hN)) hs
    calc c * (normZ (resM N)) ^ s
        ≤ (2 * Real.pi / (normZ (resM N₀)) ^ s) * (normZ (resM N₀)) ^ s :=
          mul_le_mul (min_le_right _ _) hMN (Real.rpow_nonneg (normZ_nonneg _) s)
            (div_pos Real.two_pi_pos hM₀_pos).le
      _ = 2 * Real.pi := div_mul_cancel₀ _ hM₀_pos.ne'
      _ ≤ ‖turbulentSolSobolev s t‖ := two_pi_le_norm_turbulentSolSobolev hs t

/-- Quantitative logarithmic $H^s$ growth on `[Real.exp 1, ∞)`: for every `δ > 0` and `s > 0`,
there exists `c > 0` such that `c * (Real.log t) ^ (s * (1 - δ)) ≤ ‖turbulentSolSobolev s t‖`
for all `t ≥ Real.exp 1`. -/
theorem exists_norm_turbulentSolSobolev_ge_log_rpow_atTop {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≥ Real.exp 1,
      c * (Real.log t) ^ (s * (1 - δ)) ≤ ‖turbulentSolSobolev s t‖ := by
  obtain ⟨T₀, _, hT₀⟩ := exists_norm_turbulentSolSobolev_ge_resM_stageIdx hs.le
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_normZ_resM_stageIdx_ge_log_rpow_atTop hδ
  let T : ℝ := max (Real.exp 1) T₀
  have heT : Real.exp 1 ≤ T := le_max_left _ _
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) heT
  let B : ℝ := (Real.log T) ^ (max (s * (1 - δ)) 0)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hlogT_ge1) _
  let c : ℝ := min ((Real.pi / 3) * c₁ ^ s) (2 * Real.pi / B)
  have hc_pos : 0 < c := lt_min (mul_pos (by positivity) (Real.rpow_pos_of_pos hc₁_pos s))
    (div_pos Real.two_pi_pos hB_pos)
  refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hlogt_ge1 : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ht
  by_cases htT : T ≤ t
  · have hrpow_le : c₁ ^ s * (Real.log t) ^ (s * (1 - δ)) ≤ (normZ (resM (stageIdx t))) ^ s := by
      have h1 : (c₁ * (Real.log t) ^ (1 - δ)) ^ s ≤ (normZ (resM (stageIdx t))) ^ s :=
        Real.rpow_le_rpow (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (by linarith) _))
          (hc₁ t ht) hs.le
      rwa [Real.mul_rpow hc₁_pos.le (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith : 0 ≤ Real.log t), mul_comm (1 - δ) s] at h1
    calc c * (Real.log t) ^ (s * (1 - δ))
        ≤ ((Real.pi / 3) * c₁ ^ s) * (Real.log t) ^ (s * (1 - δ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ = (Real.pi / 3) * (c₁ ^ s * (Real.log t) ^ (s * (1 - δ))) := by ring
      _ ≤ (Real.pi / 3) * (normZ (resM (stageIdx t))) ^ s :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ ≤ ‖turbulentSolSobolev s t‖ := hT₀ t ((le_max_right _ _).trans htT)
  · have ht_le_T : t ≤ T := le_of_not_ge htT
    have hlogt_B : (Real.log t) ^ (s * (1 - δ)) ≤ B :=
      (Real.rpow_le_rpow_of_exponent_le hlogt_ge1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by linarith) (Real.log_le_log ht_pos ht_le_T) (le_max_right _ _))
    calc c * (Real.log t) ^ (s * (1 - δ))
        ≤ (2 * Real.pi / B) * B :=
          mul_le_mul (min_le_right _ _) hlogt_B (Real.rpow_nonneg (by linarith) _)
            (div_pos Real.two_pi_pos hB_pos).le
      _ = 2 * Real.pi := div_mul_cancel₀ _ hB_pos.ne'
      _ ≤ ‖turbulentSolSobolev s t‖ := two_pi_le_norm_turbulentSolSobolev hs.le t

/-- Repaired `t > 1` quantitative logarithmic $H^s$ growth: for `0 < δ ≤ 1` and `s > 0`, there
exists `c > 0` such that `c * (Real.log t) ^ (s * (1 - δ)) ≤ ‖turbulentSolSobolev s t‖` for all
`t > 1`. -/
theorem exists_norm_turbulentSolSobolev_ge_log_rpow {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ t > 1,
      c * (Real.log t) ^ (s * (1 - δ)) ≤ ‖turbulentSolSobolev s t‖ := by
  obtain ⟨T₀, _, hT₀⟩ := exists_norm_turbulentSolSobolev_ge_resM_stageIdx hs.le
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_normZ_resM_stageIdx_ge_log_rpow hδ0 hδ1
  let T : ℝ := max 2 T₀
  have hT_gt1 : 1 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hsδ_nn : 0 ≤ s * (1 - δ) := mul_nonneg hs.le (sub_nonneg.mpr hδ1)
  let B : ℝ := (Real.log T) ^ (s * (1 - δ))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hlogT_pos _
  let c : ℝ := min ((Real.pi / 3) * c₁ ^ s) (2 * Real.pi / B)
  have hc_pos : 0 < c := lt_min (mul_pos (by positivity) (Real.rpow_pos_of_pos hc₁_pos s))
    (div_pos Real.two_pi_pos hB_pos)
  refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht
  by_cases htT : T ≤ t
  · have hrpow_le : c₁ ^ s * (Real.log t) ^ (s * (1 - δ)) ≤ (normZ (resM (stageIdx t))) ^ s := by
      have h1 : (c₁ * (Real.log t) ^ (1 - δ)) ^ s ≤ (normZ (resM (stageIdx t))) ^ s :=
        Real.rpow_le_rpow (mul_nonneg hc₁_pos.le (Real.rpow_nonneg hlogt_pos.le _))
          (hc₁ t ht) hs.le
      rwa [Real.mul_rpow hc₁_pos.le (Real.rpow_nonneg hlogt_pos.le _),
        ← Real.rpow_mul hlogt_pos.le, mul_comm (1 - δ) s] at h1
    calc c * (Real.log t) ^ (s * (1 - δ))
        ≤ ((Real.pi / 3) * c₁ ^ s) * (Real.log t) ^ (s * (1 - δ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hlogt_pos.le _)
      _ = (Real.pi / 3) * (c₁ ^ s * (Real.log t) ^ (s * (1 - δ))) := by ring
      _ ≤ (Real.pi / 3) * (normZ (resM (stageIdx t))) ^ s :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ ≤ ‖turbulentSolSobolev s t‖ := hT₀ t ((le_max_right _ _).trans htT)
  · have hlogt_B : (Real.log t) ^ (s * (1 - δ)) ≤ B :=
      Real.rpow_le_rpow hlogt_pos.le (Real.log_le_log (lt_trans zero_lt_one ht) (le_of_not_ge htT))
        hsδ_nn
    calc c * (Real.log t) ^ (s * (1 - δ))
        ≤ (2 * Real.pi / B) * B :=
          mul_le_mul (min_le_right _ _) hlogt_B (Real.rpow_nonneg hlogt_pos.le _)
            (div_pos Real.two_pi_pos hB_pos).le
      _ = 2 * Real.pi := div_mul_cancel₀ _ hB_pos.ne'
      _ ≤ ‖turbulentSolSobolev s t‖ := two_pi_le_norm_turbulentSolSobolev hs.le t

/-- Qualitative weak turbulence: for every `s > 0`, `‖turbulentSolSobolev s t‖ → +∞` as
`t → +∞`. -/
theorem tendsto_norm_turbulentSolSobolev_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ ‖turbulentSolSobolev s t‖) atTop atTop := by
  obtain ⟨c, hc_pos, hc⟩ := exists_norm_turbulentSolSobolev_ge_log_rpow_atTop
    (δ := 1 / 2) (by norm_num) hs
  have hlim : Tendsto (fun t : ℝ ↦ c * (Real.log t) ^ (s * (1 - 1 / 2))) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < s * (1 - 1 / 2))).comp
      Real.tendsto_log_atTop).const_mul_atTop hc_pos
  exact tendsto_atTop_mono' _ (eventually_atTop.mpr ⟨Real.exp 1, hc⟩) hlim

/-! ### 5. Errata 1 & 5 Counterexamples and Master Theorem 1.1 -/

/-- Negated-potential failure witness: there exists a concrete point `(t, x)` with `t ∈ Icc 1 2`
where `potentialPhys t x ≠ 0` and `turbulentSolPhys t x ≠ 0`, and where `turbulentSolPhys`
therefore fails the negated-potential Schrödinger PDE `i ∂_t u = -Δ_x u - V u`. -/
theorem turbulentSolPhys_neg_potential_witness :
    ∃ (t : ℝ) (x : Fin 2 → ℝ), t ∈ Icc (1 : ℝ) 2 ∧
      potentialPhys t x ≠ 0 ∧ turbulentSolPhys t x ≠ 0 ∧
      Complex.I * deriv (fun τ ↦ turbulentSolPhys τ x) t ≠
        -(iteratedDeriv 2 (fun y ↦ turbulentSolPhys t (Function.update x 0 y)) (x 0) +
          iteratedDeriv 2 (fun y ↦ turbulentSolPhys t (Function.update x 1 y)) (x 1)) +
        ((-potentialPhys t x : ℝ) : ℂ) * turbulentSolPhys t x := by
  set L0sq : ℝ := (normSqZ (resL 0) : ℝ)
  have hL0_20 : (20 : ℝ) ≤ normZ (resL 0) := normZ_resL_ge_twenty 0
  have hL0sq_ge : (400 : ℝ) ≤ L0sq := by
    rw [show L0sq = normZ (resL 0) ^ 2 by rw [normZ_sq]]
    nlinarith
  have hL0sq_pos : 0 < L0sq := by linarith
  let t₁ : ℝ := 1
  let t₂ : ℝ := 1 + Real.pi / (2 * L0sq)
  have ht₁_mem : t₁ ∈ Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have ht₂_mem : t₂ ∈ Icc (1 : ℝ) 2 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hdiv : Real.pi / (2 * L0sq) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ⟨by dsimp only [t₂]; linarith [div_nonneg Real.pi_pos.le (by positivity : 0 ≤ 2 * L0sq)],
      by dsimp only [t₂]; linarith⟩
  have hsin_choice : Real.sin (L0sq * t₁) ≠ 0 ∨ Real.sin (L0sq * t₂) ≠ 0 := by
    by_contra h; push Not at h
    have h2 : Real.sin (L0sq * t₂) = Real.cos (L0sq * t₁) := by
      rw [show L0sq * t₂ = L0sq * t₁ + Real.pi / 2 by
          dsimp only [t₁, t₂]; field_simp [hL0sq_pos.ne'],
        Real.sin_add_pi_div_two]
    have hsq := Real.sin_sq_add_cos_sq (L0sq * t₁)
    rw [h.1, ← h2, h.2] at hsq; norm_num at hsq
  obtain ⟨t, ht_mem, hsin⟩ : ∃ t ∈ Icc (1 : ℝ) 2, Real.sin (L0sq * t) ≠ 0 := by
    rcases hsin_choice with h1 | h2
    · exact ⟨t₁, ht₁_mem, h1⟩
    · exact ⟨t₂, ht₂_mem, h2⟩
  have ht_pos : 0 ≤ t := by linarith [ht_mem.1]
  have hm1_gt3 : 3 < midTime1 0 := by
    have hmul : 2 * betaSeq 0 * (1 + holdTime 0) = 1 := by
      rw [one_add_holdTime 0, mul_inv_cancel₀ (mul_ne_zero two_ne_zero (betaSeq_pos 0).ne')]
    have h0 : 499 < holdTime 0 := by
      nlinarith [betaSeq_pos 0, betaSeq_lt_inv_thousand 0, holdTime_pos 0]
    rw [midTime1_def, stageTime_zero]; linarith
  have hst1 : 2 < stageTime 1 :=
    (by linarith : (2 : ℝ) < midTime1 0).trans
      ((midTime1_lt_midTime2 0).trans (midTime2_lt_stageTime_succ 0))
  have hidx0 : stageIdx t = 0 := (stageIdx_eq_iff ht_pos 0).mpr
    ⟨by simpa only [stageTime_zero] using ht_pos, ht_mem.2.trans_lt hst1⟩
  have hact0 : activePotIdx t = 0 := by
    rw [activePotIdx_def, hidx0]
    simp [show ¬ (0 ≤ t ∧ midTime1 0 < t ∧ t < midTime2 0) from
      fun h ↦ by linarith [h.2.1, ht_mem.2, hm1_gt3]]
  have hpotR_pos : 0 < potR 0 t := by
    have hm1_le : t ≤ midTime1 0 := ht_mem.2.trans (by linarith : 2 ≤ midTime1 0)
    rw [potR_eq_on_substep1 0 (by simpa only [stageTime_zero] using ht_pos) hm1_le,
      bumpUnit_eq_plateau (by linarith [stageTime_zero, ht_mem.1])
        (by linarith [ht_mem.2, hm1_gt3])]
    exact mul_pos (by positivity) (betaSeq_pos 0)
  have hx0 : ∃ x₀ : Fin 2 → ℝ, turbulentSolPhys t x₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hae := toL2_turbulentSolSobolev_ae_eq t
    have hL2_0 : PeriodicBox.toL2 0 torusLen torusLen_pos
        (torusSubZeroEquiv 0 (turbulentSolSobolev 0 t)) = 0 := by
      apply MeasureTheory.Lp.ext
      exact hae.trans ((Filter.EventuallyEq.of_eq (funext hzero)).trans
        (MeasureTheory.Lp.coeFn_zero ℂ 2 _).symm)
    have hnorm := norm_toL2_turbulentSolSobolev_zero t
    rw [hL2_0, norm_zero] at hnorm
    linarith [Real.pi_pos]
  obtain ⟨x₀, hx₀⟩ := hx0
  have hcont_x : Continuous (turbulentSolPhys t) :=
    (continuous_modalToPhys exists_lp_sobolevWeight_fullA).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt
    ‖turbulentSolPhys t x₀‖ (norm_pos_iff.mpr hx₀)
  have hne_near : ∀ x : Fin 2 → ℝ, dist x x₀ < δ → turbulentSolPhys t x ≠ 0 := by
    intro x hx hx_zero
    have hlt := hδ hx
    rw [hx_zero, dist_zero_left] at hlt
    exact lt_irrefl _ hlt
  let θ₀ : ℝ := (resL 0 0 : ℝ) * x₀ 0 + (resL 0 1 : ℝ) * x₀ 1
  let η : ℝ := min (δ / (2 * (normZ (resL 0) + 1))) (Real.pi / (4 * L0sq))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hcos_choice : Real.cos θ₀ ≠ 0 ∨
      Real.cos ((resL 0 0 : ℝ) * (x₀ 0 + η * (resL 0 0 : ℝ)) +
        (resL 0 1 : ℝ) * (x₀ 1 + η * (resL 0 1 : ℝ))) ≠ 0 := by
    by_cases h0 : Real.cos θ₀ ≠ 0
    · exact Or.inl h0
    · right
      rw [not_ne_iff] at h0
      have harg : (resL 0 0 : ℝ) * (x₀ 0 + η * (resL 0 0 : ℝ)) +
          (resL 0 1 : ℝ) * (x₀ 1 + η * (resL 0 1 : ℝ)) = θ₀ + η * L0sq := by
        have hsq : (resL 0 0 : ℝ) ^ 2 + (resL 0 1 : ℝ) ^ 2 = L0sq := by
          dsimp only [L0sq]; rw [normSqZ_eq_sq_add_sq]; push_cast; ring
        dsimp only [θ₀]; linear_combination η * hsq
      rw [harg, Real.cos_add, h0, zero_mul, zero_sub, neg_ne_zero]
      have hsin0 : Real.sin θ₀ ≠ 0 := by
        intro hs0
        have h1 := Real.sin_sq_add_cos_sq θ₀
        rw [hs0, h0] at h1; norm_num at h1
      have hηL_pos : 0 < η * L0sq := mul_pos hη_pos hL0sq_pos
      have hηL_lt : η * L0sq < Real.pi := by
        have h1 : η ≤ Real.pi / (4 * L0sq) := min_le_right _ _
        have h2 : η * L0sq ≤ Real.pi / 4 := by
          calc η * L0sq ≤ (Real.pi / (4 * L0sq)) * L0sq :=
                mul_le_mul_of_nonneg_right h1 hL0sq_pos.le
            _ = Real.pi / 4 := by field_simp [hL0sq_pos.ne']
        linarith [Real.pi_pos]
      exact mul_ne_zero hsin0 (Real.sin_pos_of_pos_of_lt_pi hηL_pos hηL_lt).ne'
  let x₁ : Fin 2 → ℝ := fun j ↦ x₀ j + η * (resL 0 j : ℝ)
  have hx₁_dist : dist x₁ x₀ < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro j
    rw [Real.dist_eq, show x₁ j - x₀ j = η * (resL 0 j : ℝ) by dsimp only [x₁]; ring,
      abs_mul, abs_of_pos hη_pos]
    have hcomp : |(resL 0 j : ℝ)| ≤ normZ (resL 0) := by
      have hsq : |(resL 0 j : ℝ)| ^ 2 ≤ normZ (resL 0) ^ 2 := by
        rw [sq_abs, normZ_sq, normSqZ_eq_sq_add_sq]
        fin_cases j <;> (push_cast; nlinarith [sq_nonneg (resL 0 0 : ℝ), sq_nonneg (resL 0 1 : ℝ)])
      exact (sq_le_sq₀ (abs_nonneg _) (normZ_nonneg _)).mp hsq
    have h1 : η ≤ δ / (2 * (normZ (resL 0) + 1)) := min_le_left _ _
    have hden : 0 < normZ (resL 0) + 1 := by linarith
    calc η * |(resL 0 j : ℝ)|
        ≤ (δ / (2 * (normZ (resL 0) + 1))) * normZ (resL 0) :=
          mul_le_mul h1 hcomp (abs_nonneg _) (by positivity)
      _ < (δ / (2 * (normZ (resL 0) + 1))) * (2 * (normZ (resL 0) + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [normZ_nonneg (resL 0)]) (by positivity)
      _ = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨x, hx_ne, hcos⟩ : ∃ x : Fin 2 → ℝ,
      turbulentSolPhys t x ≠ 0 ∧ Real.cos ((resL 0 0 : ℝ) * x 0 + (resL 0 1 : ℝ) * x 1) ≠ 0 := by
    rcases hcos_choice with h0 | h1
    · exact ⟨x₀, hx₀, h0⟩
    · exact ⟨x₁, hne_near x₁ hx₁_dist, h1⟩
  have hV_ne : potentialPhys t x ≠ 0 := by
    rw [potentialPhys_def, hact0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpotR_pos.ne') hsin) hcos
  exact ⟨t, x, ht_mem, hV_ne, hx_ne,
    classical_schrodinger_neg_potential_ne exists_lp_sobolevWeight_fullA
      hasDerivAt_fullA hV_ne hx_ne⟩

/-- Domain counterexample for `δ > 1` on `turbulentSolSobolev`: for every `δ > 1` and `s > 0`, no
constant `c > 0` can satisfy `c * (Real.log t) ^ (s * (1 - δ)) ≤ ‖turbulentSolSobolev s t‖` for
all `t > 1`. -/
theorem erratum_five_turbulentSolSobolev_counterexample {δ s : ℝ} (hδ : 1 < δ) (hs : 0 < s) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ t > 1,
      c * (Real.log t) ^ (s * (1 - δ)) ≤ ‖turbulentSolSobolev s t‖ := by
  rintro ⟨c, hc_pos, hc⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_turbulentSolSobolev s (n := 0)).continuous.norm.continuousOn (s := Icc (1 : ℝ) 2))
  have hexp_pos : 0 < s * (δ - 1) := mul_pos hs (sub_pos.mpr hδ)
  have hlim : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (s * (δ - 1))) atTop atTop :=
    ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos
  have hinv_0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n, hn_bd, hn_inv, hn_pos⟩ :=
    ((hlim.eventually_gt_atTop (max M 0)).and
      (((hinv_0.eventually (gt_mem_nhds hlog2_pos)).mono fun _ h ↦ h.le).and
        (eventually_ge_atTop 1))).exists
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let t : ℝ := Real.exp ((n : ℝ)⁻¹)
  have ht_gt1 : 1 < t := Real.one_lt_exp_iff.mpr (inv_pos.mpr hn_cast_pos)
  have ht_le2 : t ≤ 2 := by
    calc t ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hn_inv
      _ = 2 := Real.exp_log zero_lt_two
  have hu_le : ‖turbulentSolSobolev s t‖ ≤ M := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM t ⟨ht_gt1.le, ht_le2⟩
  have hlhs_eq : (Real.log t) ^ (s * (1 - δ)) = (n : ℝ) ^ (s * (δ - 1)) := by
    dsimp only [t]
    rw [Real.log_exp, ← Real.rpow_neg_one, ← Real.rpow_mul hn_cast_pos.le]
    congr 1; ring
  have hcontra := hc t ht_gt1
  rw [hlhs_eq] at hcontra
  linarith [le_max_left M 0]

/-- Domain counterexample for `δ > 1` on `activePotIdx`: for every `δ > 1`, no constant `c > 0`
can satisfy `c * (Real.log t) ^ (1 - δ) ≤ normZ (resL (activePotIdx t))` for all `t > 1`. -/
theorem erratum_five_resL_activePotIdx_counterexample {δ : ℝ} (hδ : 1 < δ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ t > 1,
      c * (Real.log t) ^ (1 - δ) ≤ normZ (resL (activePotIdx t)) := by
  rintro ⟨c, hc_pos, hc⟩
  have hst1 : 2 < stageTime 1 := by
    have hmul : 2 * betaSeq 0 * (1 + holdTime 0) = 1 := by
      rw [one_add_holdTime 0, mul_inv_cancel₀ (mul_ne_zero two_ne_zero (betaSeq_pos 0).ne')]
    have h0 : 499 < holdTime 0 := by
      nlinarith [betaSeq_pos 0, betaSeq_lt_inv_thousand 0, holdTime_pos 0]
    have hm1 : 2 < midTime1 0 := by rw [midTime1_def, stageTime_zero]; linarith
    exact hm1.trans ((midTime1_lt_midTime2 0).trans (midTime2_lt_stageTime_succ 0))
  have hexp_pos : 0 < δ - 1 := sub_pos.mpr hδ
  have hlim : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (δ - 1)) atTop atTop :=
    ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos
  have hinv_0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn_bd, hn_inv, hn_pos⟩ :=
    ((hlim.eventually_gt_atTop (normZ (resL 1))).and
      (((hinv_0.eventually (gt_mem_nhds (Real.log_pos one_lt_two))).mono fun _ h ↦ h.le).and
        (eventually_ge_atTop 1))).exists
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let t : ℝ := Real.exp ((n : ℝ)⁻¹)
  have ht_gt1 : 1 < t := Real.one_lt_exp_iff.mpr (inv_pos.mpr hn_cast_pos)
  have ht_le2 : t ≤ 2 := (Real.exp_le_exp.mpr hn_inv).trans_eq (Real.exp_log zero_lt_two)
  have hidx : stageIdx t = 0 := (stageIdx_eq_iff (by linarith : 0 ≤ t) 0).mpr
    ⟨by simpa only [stageTime_zero] using (by linarith : 0 ≤ t), ht_le2.trans_lt hst1⟩
  have hact_le : activePotIdx t ≤ 1 := by linarith [(stageIdx_le_activePotIdx t).2, hidx]
  have hL_le : normZ (resL (activePotIdx t)) ≤ normZ (resL 1) :=
    normZ_resL_strictMono.monotone hact_le
  have hlhs_eq : (Real.log t) ^ (1 - δ) = (n : ℝ) ^ (δ - 1) := by
    dsimp only [t]
    rw [Real.log_exp, ← Real.rpow_neg_one, ← Real.rpow_mul hn_cast_pos.le]
    congr 1; ring
  have hcontra := hc t ht_gt1
  rw [hlhs_eq] at hcontra
  linarith

private lemma stageIdx_monotone : Monotone stageIdx := by
  intro a b hab
  by_cases hb : 0 ≤ b
  · by_cases ha : 0 ≤ a
    · have hlt : stageTime (stageIdx a) < stageTime (stageIdx b + 1) :=
        (stageTime_stageIdx_mem ha).1.trans_lt (hab.trans_lt (stageTime_stageIdx_mem hb).2)
      exact Nat.lt_succ_iff.mp (stageTime_strictMono.lt_iff_lt.mp hlt)
    · rw [stageIdx_of_nonpos (le_of_not_ge ha)]; exact Nat.zero_le _
  · have ha : a ≤ 0 := hab.trans (le_of_not_ge hb)
    rw [stageIdx_of_nonpos ha, stageIdx_of_nonpos (le_of_not_ge hb)]

/-- Backward-Grönwall divergence counterexample: for every fixed `t : ℝ` and `C > 0`, the bound
`β_{N-1} e^{C(N-1)} (1 + ∫_t^{T_N} β_{k(s)} e^{C k(s)} ds)` diverges to `+∞` as `N → ∞` rather
than decaying to `0`. -/
theorem tendsto_erratum_five_gronwall_rhs_atTop (t : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun N : ℕ ↦
        betaSeq (N - 1) * Real.exp (C * ((N - 1 : ℕ) : ℝ)) *
          (1 + ∫ s in t..(stageTime N),
            betaSeq (stageIdx s) * Real.exp (C * (stageIdx s : ℝ))))
      atTop atTop := by
  let g (s : ℝ) : ℝ := betaSeq (stageIdx s) * Real.exp (C * (stageIdx s : ℝ))
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ mul_nonneg (betaSeq_nonneg _) (Real.exp_pos _).le
  have hg_meas : Measurable g :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ betaSeq k * Real.exp (C * (k : ℝ)))).comp
      stageIdx_monotone.measurable
  have hg_int (a b : ℝ) : IntervalIntegrable g volume a b := by
    let B : ℝ := Real.exp (C * (stageIdx (max a b) : ℝ))
    refine (intervalIntegrable_const (c := B)).mono_fun' hg_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun s hs ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hg_nn s)]
    have hs_max : s ≤ max a b := by
      rcases mem_uIoc.mp hs with ⟨_, h⟩ | ⟨_, h⟩
      · exact h.trans (le_max_right a b)
      · exact h.trans (le_max_left a b)
    have hbeta : betaSeq (stageIdx s) ≤ 1 :=
      ((betaSeq_strictAnti.antitone (Nat.zero_le _)).trans
        (betaSeq_lt_inv_thousand 0).le).trans (by norm_num)
    have hexp : Real.exp (C * (stageIdx s : ℝ)) ≤ B :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (stageIdx_monotone hs_max)) hC.le)
    calc g s ≤ 1 * Real.exp (C * (stageIdx s : ℝ)) :=
          mul_le_mul_of_nonneg_right hbeta (Real.exp_pos _).le
      _ ≤ B := by simpa only [one_mul] using hexp
  obtain ⟨N₀, hN₀⟩ := exists_gt_stageTime t
  have hbase : Tendsto
      (fun N : ℕ ↦ (betaSeq (N - 1)) ^ 2 * (stageTime ((N - 1) + 1) - stageTime (N - 1)))
      atTop atTop :=
    tendsto_betaSeq_sq_mul_stageTime_sub_atTop.comp (tendsto_sub_atTop_nat 1)
  refine tendsto_atTop_mono' _ ?_ hbase
  filter_upwards [eventually_ge_atTop (N₀ + 1)] with N hN
  have ht_prev : t ≤ stageTime (N - 1) :=
    hN₀.le.trans (stageTime_strictMono.monotone (by omega))
  have hprev_lt : stageTime (N - 1) < stageTime N :=
    stageTime_strictMono (by omega : N - 1 < N)
  have hsplit : ∫ s in t..(stageTime N), g s =
      (∫ s in t..(stageTime (N - 1)), g s) + ∫ s in (stageTime (N - 1))..(stageTime N), g s :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)).symm
  have hleft_nn : 0 ≤ ∫ s in t..(stageTime (N - 1)), g s :=
    intervalIntegral.integral_nonneg ht_prev fun s _ ↦ hg_nn s
  let val : ℝ := betaSeq (N - 1) * Real.exp (C * ((N - 1 : ℕ) : ℝ))
  have hint_step : ∫ s in (stageTime (N - 1))..(stageTime N), g s =
      (stageTime N - stageTime (N - 1)) * val := by
    have hcongr : ∫ s in (stageTime (N - 1))..(stageTime N), g s =
        ∫ _s in (stageTime (N - 1))..(stageTime N), val := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ s ∂volume, s ≠ stageTime N :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_eq_eq_singleton] using
          measure_singleton (stageTime N))
      filter_upwards [hae] with s hs_ne hs_mem
      rw [uIoc_of_le hprev_lt.le] at hs_mem
      have hs0 : 0 ≤ s := (stageTime_nonneg (N - 1)).trans hs_mem.1.le
      have hslt : s < stageTime ((N - 1) + 1) := by
        simpa only [show (N - 1) + 1 = N by omega] using lt_of_le_of_ne hs_mem.2 hs_ne
      have hidx : stageIdx s = N - 1 := (stageIdx_eq_iff hs0 (N - 1)).mpr ⟨hs_mem.1.le, hslt⟩
      simp [g, val, hidx]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hval_ge : betaSeq (N - 1) ≤ val :=
    le_mul_of_one_le_right (betaSeq_nonneg _)
      (Real.one_le_exp (mul_nonneg hC.le (Nat.cast_nonneg _)))
  have hge_step : (stageTime N - stageTime (N - 1)) * betaSeq (N - 1) ≤
      1 + ∫ s in t..(stageTime N), g s := by
    have hstep_le : (stageTime N - stageTime (N - 1)) * betaSeq (N - 1) ≤
        ∫ s in (stageTime (N - 1))..(stageTime N), g s := by
      rw [hint_step]
      exact mul_le_mul_of_nonneg_left hval_ge (sub_nonneg.mpr hprev_lt.le)
    linarith
  have hN1 : (N - 1) + 1 = N := by omega
  calc (betaSeq (N - 1)) ^ 2 * (stageTime ((N - 1) + 1) - stageTime (N - 1))
      = betaSeq (N - 1) * ((stageTime N - stageTime (N - 1)) * betaSeq (N - 1)) := by
          rw [hN1]; ring
    _ ≤ val * (1 + ∫ s in t..(stageTime N), g s) :=
        mul_le_mul hval_ge hge_step
          (mul_nonneg (sub_nonneg.mpr hprev_lt.le) (betaSeq_nonneg _))
          (mul_nonneg (betaSeq_nonneg _) (Real.exp_pos _).le)

/-- Global weakly turbulent solution existence: there exist a real smooth $2\pi$-periodic potential
`V` (with Sobolev lift `Vs` and quotient-torus descent `Vtorus`) and a smooth $2\pi$-periodic wave
function `u` (with Sobolev tower `us` and quotient-torus descent `utorus`) solving
$i \partial_t u = -\Delta u + V u$ globally with conserved $L^2$ norm `2π`, logarithmic Sobolev norm
growth, and subpolynomial Sobolev decay of `V` and all its time derivatives. -/
theorem exists_weakly_turbulent_schrodinger_solution :
    ∃ (V : ℝ → (Fin 2 → ℝ) → ℝ)
      (Vs : ∀ s : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev torusLen s)
      (Vtorus : ℝ → (Fin 2 → AddCircle (2 * Real.pi)) → ℝ)
      (u : ℝ → (Fin 2 → ℝ) → ℂ)
      (us : ∀ s : ℝ, ℝ → PeriodicBox.PeriodicBoxSobolev torusLen s)
      (utorus : ℝ → (Fin 2 → AddCircle (2 * Real.pi)) → ℂ),
      ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ V p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ u p.1 p.2) ∧
      (∀ (t : ℝ) (x : Fin 2 → ℝ) (j : Fin 2),
        V t (Function.update x j (x j + 2 * Real.pi)) = V t x ∧
        u t (Function.update x j (x j + 2 * Real.pi)) = u t x) ∧
      (∀ (t : ℝ) (x : Fin 2 → ℝ),
        Vtorus t (torusQuotMk x) = V t x ∧ utorus t (torusQuotMk x) = u t x) ∧
      Continuous (fun p : ℝ × (Fin 2 → AddCircle (2 * Real.pi)) ↦ Vtorus p.1 p.2) ∧
      Continuous (fun p : ℝ × (Fin 2 → AddCircle (2 * Real.pi)) ↦ utorus p.1 p.2) ∧
      (∀ {r s : ℝ} (h : r ≤ s) (t : ℝ),
        PeriodicBox.inclusion h (Vs s t) = Vs r t ∧
        PeriodicBox.inclusion h (us s t) = us r t) ∧
      (∀ (s : ℝ) (t : ℝ) (x : Fin 2 → ℝ),
        torusEval (Vs s t) x = (V t x : ℂ) ∧ torusEval (us s t) x = u t x) ∧
      (∀ t : ℝ,
        (PeriodicBox.toL2 0 torusLen torusLen_pos
          (torusSubZeroEquiv 0 (us 0 t)) : (Fin 2 → ℝ) → ℂ) =ᵐ[
            volume.restrict (PeriodicBox.boxDomain 0 torusLen)] u t) ∧
      (∀ s : ℝ, ContDiff ℝ ∞ (Vs s) ∧ ContDiff ℝ ∞ (us s)) ∧
      (∀ (t : ℝ) (x : Fin 2 → ℝ),
        Complex.I * deriv (fun τ ↦ u τ x) t =
          -(iteratedDeriv 2 (fun y ↦ u t (Function.update x 0 y)) (x 0) +
            iteratedDeriv 2 (fun y ↦ u t (Function.update x 1 y)) (x 1)) +
          (V t x : ℂ) * u t x) ∧
      (∀ {s : ℝ} (hs : (2 : ℝ) / 2 < s) (t : ℝ),
        Complex.I • deriv (us s) t =
          PeriodicBox.negLaplacian torusLen s (us (s + 2) t) +
            PeriodicBox.mul hs (Vs s t) (us s t)) ∧
      (∀ t : ℝ, ‖us 0 t‖ = 2 * Real.pi) ∧
      (∀ {s : ℝ}, 0 < s → Tendsto (fun t : ℝ ↦ ‖us s t‖) atTop atTop) ∧
      (∀ {δ s : ℝ}, 0 < δ → 0 < s →
        ∃ c : ℝ, 0 < c ∧ ∀ t ≥ Real.exp 1, c * (Real.log t) ^ (s * (1 - δ)) ≤ ‖us s t‖) ∧
      (∀ {δ s : ℝ}, 0 < δ → δ ≤ 1 → 0 < s →
        ∃ c : ℝ, 0 < c ∧ ∀ t > 1, c * (Real.log t) ^ (s * (1 - δ)) ≤ ‖us s t‖) ∧
      (∀ (k : ℕ) (s : ℝ), Tendsto (fun t : ℝ ↦ ‖iteratedDeriv k (Vs s) t‖) atTop (𝓝 0)) ∧
      (∀ (k : ℕ) (s : ℝ) {δ : ℝ}, 0 < δ →
        ∃ C : ℝ, 0 < C ∧ ∀ t > 1,
          ‖iteratedDeriv k (Vs s) t‖ ≤
            C * Real.exp (-(Real.log t) ^ (1 - δ) * Real.log (Real.log t))) :=
  ⟨potentialPhys, potentialSobolev, potentialTorus,
    turbulentSolPhys, turbulentSolSobolev, turbulentSolTorus,
    contDiff_potentialPhys,
    contDiff_turbulentSolPhys,
    fun t x j ↦ ⟨potentialPhys_periodic t x j, turbulentSolPhys_periodic t x j⟩,
    fun t x ↦ ⟨potentialTorus_torusQuotMk t x, turbulentSolTorus_torusQuotMk t x⟩,
    continuous_potentialTorus,
    continuous_turbulentSolTorus,
    fun h t ↦ ⟨inclusion_potentialSobolev h t, inclusion_turbulentSolSobolev h t⟩,
    fun s t x ↦ ⟨torusEval_potentialSobolev s t x, torusEval_turbulentSolSobolev s t x⟩,
    toL2_turbulentSolSobolev_ae_eq,
    fun s ↦ ⟨contDiff_potentialSobolev s, contDiff_turbulentSolSobolev s⟩,
    classical_schrodinger_turbulentSolPhys,
    fun hs t ↦ schrodinger_ode_turbulentSolSobolev hs t,
    norm_turbulentSolSobolev_zero,
    fun hs ↦ tendsto_norm_turbulentSolSobolev_atTop hs,
    fun hδ hs ↦ exists_norm_turbulentSolSobolev_ge_log_rpow_atTop hδ hs,
    fun hδ0 hδ1 hs ↦ exists_norm_turbulentSolSobolev_ge_log_rpow hδ0 hδ1 hs,
    tendsto_norm_iteratedDeriv_potentialSobolev_zero,
    fun k s {_} hδ ↦ exists_norm_iteratedDeriv_potentialSobolev_le_subpoly k s hδ⟩

end Papers.arxiv_2305_15939
