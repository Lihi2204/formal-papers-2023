module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Blessing, J. D. Mireles James,
   "Weighted Birkhoff Averages and the Parameterization Method", arXiv:2306.16597 (v1),
   https://arxiv.org/abs/2306.16597, DOI: https://doi.org/10.1137/23m1579546. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16597.StandardMapQuadratic
public import TauCeti.Analysis.Sobolev.Circle.Basic

/-!
# Discrete Continuation in $\rho$ and Sobolev Breakdown Diagnostics

Formalization under standard Lean axioms of Section 5 (`\label{sec:continuation}`, lines 3024–3084)
of *Weighted Birkhoff Averages and the Parameterization Method*
(`invCirclesSubmission.tex`, `arXiv:2306.16597v1`), building on
`Papers.«arxiv-2306.16597».StandardMapQuadratic` and `TauCeti.Analysis.Sobolev.Circle.Basic`.

## Main declarations
- `Papers.«arxiv-2306.16597».isDiophantineWith_rat_mul`.
- `Papers.«arxiv-2306.16597».HasFiniteAnalyticStrip`, `Papers.«arxiv-2306.16597».analyticStripNorm`,
  `Papers.«arxiv-2306.16597».memℓp_circleSobolev_of_hasFiniteAnalyticStrip`,
  `Papers.«arxiv-2306.16597».memℓp_one_of_hasFiniteAnalyticStrip`,
  `Papers.«arxiv-2306.16597».sobolev_breakdown_witness`,
  `Papers.«arxiv-2306.16597».printedPaperSobolevNormSq`,
  `Papers.«arxiv-2306.16597».erratum_printed_sobolev_norm_analytic_blowup`.

## Source correspondence
`invCirclesSubmission.tex` (`arXiv:2306.16597v1`), Section 5 (`\label{sec:continuation}`, lines
3024–3084).

## Formalization notes
Counterexample `erratum_printed_sobolev_norm_analytic_blowup` for the exponential weight
$(1 + d^2)^{|n|}$ printed at line 3073 (documented in `README.md#formalization-notes` Item 8).
-/

@[expose] public section

namespace Papers.arxiv_2306_16597

open Dynamics Filter Function MeasureTheory Set
open scoped Topology

section ContinuationDiagnostics
open TauCeti (CircleSobolev)
open TauCeti.CircleSobolev (weight weight_def weight_nonneg weight_add
  memℓp_weight_smul_iff summable_weight summable_weight_mul_exp_neg)
private lemma natAbs_cast_eq_abs (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
/-- Rational scaling of a Diophantine rotation number preserves irrationality and $\tau$. -/
theorem isDiophantineWith_rat_mul {γ τ ρ : ℝ} (h : Real.IsDiophantineWith γ τ ρ)
    {q : ℚ} (hq : q ≠ 0) :
    Irrational ((q : ℝ) * ρ) ∧ ∃ γ' > 0, Real.IsDiophantineWith γ' τ ((q : ℝ) * ρ) := by
  have hm := h.mul_ratCast hq; rw [mul_comm ρ (q : ℝ)] at hm; exact ⟨hm.irrational, _, hm.1, hm⟩
/-- Finiteness of the weighted Fourier analytic-strip series for strip parameter $\nu > 1$. -/
def HasFiniteAnalyticStrip (ν : ℝ) (a b : ℤ → ℂ) : Prop :=
  1 < ν ∧ Summable fun n : ℤ ↦ max ‖a n‖ ‖b n‖ * ν ^ n.natAbs
@[simp, grind =] lemma hasFiniteAnalyticStrip_iff {ν : ℝ} {a b : ℤ → ℂ} :
    HasFiniteAnalyticStrip ν a b ↔
      1 < ν ∧ Summable fun n : ℤ ↦ max ‖a n‖ ‖b n‖ * ν ^ n.natAbs := Iff.rfl
/-- Analytic strip norm $\|K\|_0 = \sum_{n \in \mathbb{Z}} \max(|a_n|, |b_n|) \nu^{|n|}$. -/
noncomputable def analyticStripNorm (ν : ℝ) (a b : ℤ → ℂ) : ℝ :=
  ∑' n : ℤ, max ‖a n‖ ‖b n‖ * ν ^ n.natAbs
@[simp, grind =] lemma analyticStripNorm_apply (ν : ℝ) (a b : ℤ → ℂ) :
    analyticStripNorm ν a b = ∑' n : ℤ, max ‖a n‖ ‖b n‖ * ν ^ n.natAbs := rfl
/-- Any `(a, b)` with a finite analytic strip belongs to `TauCeti.CircleSobolev d ℂ` for every
Sobolev order $d \in \mathbb{R}$. -/
theorem memℓp_circleSobolev_of_hasFiniteAnalyticStrip {ν : ℝ} {a b : ℤ → ℂ}
    (h : HasFiniteAnalyticStrip ν a b) (d : ℝ) :
    Memℓp (fun n : ℤ ↦ weight d n • a n) 2 ∧ Memℓp (fun n : ℤ ↦ weight d n • b n) 2 := by
  obtain ⟨hν, hsum⟩ := h; have hν_pos : 0 < ν := zero_lt_one.trans hν
  let M : ℝ := analyticStripNorm ν a b
  have hsob (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ ≤ max ‖a n‖ ‖b n‖) :
      Memℓp (fun n : ℤ ↦ weight d n • c n) 2 := by
    rw [memℓp_weight_smul_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((summable_weight_mul_exp_neg (2 * d)
        (mul_pos zero_lt_two (Real.log_pos hν))).mul_left (M ^ 2))
    have hcn : ‖c n‖ ≤ M * Real.exp (-(Real.log ν * |(n : ℝ)|)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
        ← Real.rpow_def_of_pos hν_pos, mul_comm, ← natAbs_cast_eq_abs, Real.rpow_natCast, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hν_pos.le _)).trans
        (hsum.le_tsum n (fun _ _ ↦ by positivity))
    have hw0 := weight_nonneg d n
    calc (weight d n * ‖c n‖) ^ 2
        ≤ (weight d n * (M * Real.exp (-(Real.log ν * |(n : ℝ)|)))) ^ 2 := by gcongr
      _ = M ^ 2 * (weight (2 * d) n * Real.exp (-(2 * Real.log ν * |(n : ℝ)|))) := by
          rw [mul_pow, mul_pow, sq (weight d n), ← weight_add, two_mul, sq (Real.exp _),
            ← Real.exp_add, mul_left_comm (weight _ n)]; congr 3; ring
  exact ⟨hsob a (fun _ ↦ le_max_left _ _), hsob b (fun _ ↦ le_max_right _ _)⟩
/-- Every `(a, b)` with a finite analytic strip lies in `AddLpOneAlgebra ℤ` (`Memℓp · 1`). -/
theorem memℓp_one_of_hasFiniteAnalyticStrip {ν : ℝ} {a b : ℤ → ℂ}
    (h : HasFiniteAnalyticStrip ν a b) : Memℓp a 1 ∧ Memℓp b 1 := by
  obtain ⟨hν, hsum⟩ := h
  have h1 (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ ≤ max ‖a n‖ ‖b n‖) : Memℓp c 1 :=
    memℓp_gen <| by simpa using Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
      (hc n).trans (le_mul_of_one_le_right (le_max_of_le_left (norm_nonneg _))
        (one_le_pow₀ hν.le))) hsum
  exact ⟨h1 a (fun _ ↦ le_max_left _ _), h1 b (fun _ ↦ le_max_right _ _)⟩
/-- **Sobolev breakdown witness**: $a_n = (1 + |n|)^{-3}$, $b_n = 0$ lies in `AddLpOneAlgebra ℤ`
and $H^1$, yet blows up in $H^3$ and has no finite analytic strip. -/
theorem sobolev_breakdown_witness :
    let a : ℤ → ℂ := fun n ↦ (((1 + (n.natAbs : ℝ)) ^ 3 : ℝ) : ℂ)⁻¹
    let b : ℤ → ℂ := 0
    Memℓp a 1 ∧ Memℓp b 1 ∧ Memℓp (fun n : ℤ ↦ weight 1 n • a n) 2 ∧
      ¬ Memℓp (fun n : ℤ ↦ weight 3 n • a n) 2 ∧
      ∀ ν : ℝ, 1 < ν → ¬ HasFiniteAnalyticStrip ν a b := by
  intro a b
  have ha_norm (n : ℤ) : ‖a n‖ = weight (-3) n := by
    dsimp only [a]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      weight_def, natAbs_cast_eq_abs, ← Real.rpow_natCast (1 + |(n : ℝ)|) 3,
      Real.rpow_neg (by positivity)]; norm_num
  have hsob3 : ¬ Memℓp (fun n : ℤ ↦ weight 3 n • a n) 2 := by
    rw [memℓp_weight_smul_iff, show (fun n : ℤ ↦ (weight 3 n * ‖a n‖) ^ 2) = fun _ ↦ 1 from
      funext fun n ↦ by rw [ha_norm, ← weight_add]; norm_num]
    intro hsum; obtain ⟨_, hn⟩ := (hsum.tendsto_cofinite_zero.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists; linarith
  refine ⟨memℓp_gen <| by simpa [ha_norm] using summable_weight (r := -3) (by norm_num),
    zero_memℓp, ?_, hsob3, fun _ _ hstrip ↦
      hsob3 (memℓp_circleSobolev_of_hasFiniteAnalyticStrip hstrip 3).1⟩
  rw [memℓp_weight_smul_iff, show (fun n : ℤ ↦ (weight 1 n * ‖a n‖) ^ 2) = weight (-4) from
    funext fun n ↦ by rw [ha_norm, ← weight_add, sq, ← weight_add]; norm_num]
  exact summable_weight (r := -4) (by norm_num)
/-- Exponentially weighted Fourier series
$\sum_{n \in \mathbb{Z}} (1 + d^2)^{|n|} \max(|a_n|^2, |b_n|^2)$. -/
noncomputable def printedPaperSobolevNormSq (d : ℕ) (a b : ℤ → ℂ) : ℝ :=
  ∑' n : ℤ, (1 + (d : ℝ) ^ 2) ^ n.natAbs * max (‖a n‖ ^ 2) (‖b n‖ ^ 2)
/-- **Divergence of exponential weight $(1 + d^2)^{|n|}$ on an analytic sequence**:
$a_n = (4/3)^{-|n|}$, $b_n = 0$ satisfies `HasFiniteAnalyticStrip (5/4) a b`, yet
$\sum_{n \in \mathbb{Z}} (1 + 1^2)^{|n|} \max(|a_n|^2, |b_n|^2)$ diverges. -/
theorem erratum_printed_sobolev_norm_analytic_blowup :
    let a : ℤ → ℂ := fun n ↦ (((4 / 3 : ℝ) ^ n.natAbs : ℝ) : ℂ)⁻¹
    let b : ℤ → ℂ := 0
    HasFiniteAnalyticStrip (5 / 4) a b ∧ ¬ Summable (fun n : ℤ ↦
        (1 + ((1 : ℕ) : ℝ) ^ 2) ^ n.natAbs * max (‖a n‖ ^ 2) (‖b n‖ ^ 2)) := by
  intro a b
  have ha_norm (n : ℤ) : ‖a n‖ = (3 / 4 : ℝ) ^ n.natAbs := by
    dsimp only [a]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← inv_pow]; norm_num
  have hgeom : Summable fun k : ℕ ↦ (15 / 16 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, ?_⟩, fun hsum ↦ ?_⟩
  · rw [show (fun n : ℤ ↦ max ‖a n‖ ‖b n‖ * (5 / 4 : ℝ) ^ n.natAbs) = fun n : ℤ ↦
        (15 / 16 : ℝ) ^ n.natAbs from funext fun n ↦ by
      rw [show ‖b n‖ = 0 by simp [b], ha_norm, max_eq_left (by positivity), ← mul_pow]; norm_num]
    exact Summable.of_nat_of_neg (by simpa using hgeom) (by simpa using hgeom)
  · obtain ⟨n, hn⟩ := (hsum.tendsto_cofinite_zero.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hterm : (1 : ℝ) ≤ (1 + ((1 : ℕ) : ℝ) ^ 2) ^ n.natAbs * max (‖a n‖ ^ 2) (‖b n‖ ^ 2) := by
      rw [show ‖b n‖ ^ 2 = 0 by simp [b], ha_norm, max_eq_left (sq_nonneg _), ← pow_mul,
        mul_comm n.natAbs 2, pow_mul, ← mul_pow]; exact one_le_pow₀ (by norm_num)
    have hbad := hterm.trans_lt hn; norm_num at hbad
end ContinuationDiagnostics
end Papers.arxiv_2306_16597
