module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Yu. Glazyrina, Yu. S. Goryacheva, Sz.
   Gy. Révész, "The growth order of the optimal constants in Tur\'{a}n-Er\H{o}d type
   inequalities in $L^q(K,\mu)$", arXiv:2306.14315, https://arxiv.org/abs/2306.14315. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2306_14315.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Papers.arxiv_2306_14315.ConvexSlices
import Papers.arxiv_2306_14315.Geometry
import Papers.arxiv_2306_14315.MainTheorem

/-!
# Corollaries and Errata Counterexamples for `arXiv:2306.14315`

Formalizes the boundary arc-length and area corollaries (Corollaries 1 and 2) with the
dimensionally consistent $w(K) / d(K)^2$ scaling and corrected radical $4q^2 + 10q + 4$, together
with concrete non-degenerate witnesses and Lean counterexamples for the four verified source
discrepancies
in `main.tex`.

## Main declarations

- **Constants**: `cor1Const`, `cor1Const_def`, `cor1Const_top`, `cor1Const_ofReal`,
  `cor1Const_pos`, `tendsto_cor1Const`, `cor2Const`, `cor2Const_def`, `cor2Const_top`,
  `cor2Const_ofReal`, `cor2Const_pos`, `tendsto_cor2Const`.
- **Repaired Corollaries 1 and 2**: `corollary1`, `corollary2`, `corollary2_volume`.
- **Intended-domain witness & Errata counterexamples**:
  `diamond_non_degenerate_witness`, `cor1_printed_scaling_counterexample`,
  `cor2_printed_scaling_counterexample`, `cor2ConstPrinted`, `cor2ConstPrinted_def`,
  `cor2ConstPrinted_lt_cor2Const`, `cor2ConstPrinted_two_lt_theorem1Const`,
  `normalized_width_gt_one_counterexample`, `lemma2_printed_formula_counterexample`.

## Source correspondence

Source paper: `arXiv:2306.14315`, `main.tex`:
- Section 1 (`\label{cor1}`, `\label{cor2}`, `\label{C1}`, `\label{C2}`, lines 284–311) and
  Section 6 (`Proof of the Corollaries`, lines 1002–1072): `cor1Const`, `cor2Const`, `corollary1`,
  `corollary2`.
- Section 2 (`\label{lemma2}`, lines 405–406), Section 5 (line 953), Section 1/6 (lines 290, 297,
  305, 309, 1011, 1017, 1052): counterexamples verifying the four errata documented in
  `README.md#formalization-notes`.

## Formalization notes

Documents and disproves via explicit Lean counterexamples:
1. $w^2 / d$ vs $w / d^2$ scaling in Corollaries 1 and 2 (`main.tex:290, 297, 305, 1017, 1052`).
2. Missing exponent $q^2$ inside the second radical of `C_q^*` (`main.tex:309`).
3. Claimed $w \le 1$ and $4(1 + w) \le 8$ after $d = 2$ normalization (`main.tex:953, 1011`).
4. Strip-endpoint index $-\ell_0 w$ vs $(\ell_0 - 1) w$ for $\ell_0 \le 0$ (`main.tex:405–406`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2306_14315

/-! ### 1. Optimal corollary constants and $q \to \infty$ limits -/

private lemma tendsto_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun q : ℝ ↦ c ^ (1 / q)) Filter.atTop (𝓝 1) := by
  have hrpow : Filter.Tendsto (fun t : ℝ ↦ c ^ t) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (ContinuousAt.rpow (x := (0 : ℝ)) continuousAt_const continuousAt_id
      (Or.inl hc.ne')).tendsto
  exact hrpow.comp (tendsto_const_nhds.div_atTop tendsto_id)

/-- The optimized boundary arc-length constant $C_q$ (setting $C_\infty = 121$). -/
noncomputable def cor1Const (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 121
  else
    let r := q.toReal
    let Q := Real.sqrt (r ^ 2 + 3 * r + 1)
    121 * ((3 * r + 2 + 2 * Q) / (5 * r)) * (3 + 2 * r + 2 * Q) ^ (1 / r)

/-- Definitional unfolding of `cor1Const`. -/
theorem cor1Const_def (q : ℝ≥0∞) :
    cor1Const q =
      if q = ⊤ then 121
      else
        let r := q.toReal
        let Q := Real.sqrt (r ^ 2 + 3 * r + 1)
        121 * ((3 * r + 2 + 2 * Q) / (5 * r)) * (3 + 2 * r + 2 * Q) ^ (1 / r) := by rfl

@[simp] theorem cor1Const_top : cor1Const ⊤ = 121 := by simp [cor1Const_def]

@[simp] theorem cor1Const_ofReal {r : ℝ} (hr : 0 < r) :
    cor1Const (ENNReal.ofReal r) =
      121 * ((3 * r + 2 + 2 * Real.sqrt (r ^ 2 + 3 * r + 1)) / (5 * r)) *
        (3 + 2 * r + 2 * Real.sqrt (r ^ 2 + 3 * r + 1)) ^ (1 / r) := by
  simp [cor1Const_def, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]

/-- Positivity of `cor1Const q` for every `q > 0`. -/
theorem cor1Const_pos {q : ℝ≥0∞} (hq : 0 < q) : 0 < cor1Const q := by
  by_cases htop : q = ⊤
  · subst htop; norm_num
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have hQ : 0 ≤ Real.sqrt (q.toReal ^ 2 + 3 * q.toReal + 1) := Real.sqrt_nonneg _
    simp only [cor1Const_def, htop, ↓reduceIte]
    positivity

/-- As `r → ∞`, `cor1Const (ENNReal.ofReal r)` converges to `cor1Const ⊤ = 121`. -/
theorem tendsto_cor1Const :
    Filter.Tendsto (fun r : ℝ ↦ cor1Const (ENNReal.ofReal r)) Filter.atTop (𝓝 (cor1Const ⊤)) := by
  have hinv0 : Filter.Tendsto (fun r : ℝ ↦ 1 / r) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv0_sq : Filter.Tendsto (fun r : ℝ ↦ 1 / r ^ 2) Filter.atTop (𝓝 0) := by
    simpa [one_div, pow_two] using hinv0.mul hinv0
  have hrad : Filter.Tendsto (fun r : ℝ ↦ 1 + 3 * (1 / r) + 1 / r ^ 2) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hinv0) |>.add hinv0_sq
  have hsqrt : Filter.Tendsto (fun r : ℝ ↦ Real.sqrt (1 + 3 * (1 / r) + 1 / r ^ 2))
      Filter.atTop (𝓝 1) := by
    simpa using hrad.sqrt
  have hfrac : Filter.Tendsto
      (fun r : ℝ ↦ (3 * r + 2 + 2 * Real.sqrt (r ^ 2 + 3 * r + 1)) / (5 * r))
      Filter.atTop (𝓝 1) := by
    have hlim : Filter.Tendsto
        (fun r : ℝ ↦ (3 + 2 * (1 / r) + 2 * Real.sqrt (1 + 3 * (1 / r) + 1 / r ^ 2)) / 5)
        Filter.atTop (𝓝 1) := by
      have hnum : Filter.Tendsto
          (fun r : ℝ ↦ 3 + 2 * (1 / r) + 2 * Real.sqrt (1 + 3 * (1 / r) + 1 / r ^ 2))
          Filter.atTop (𝓝 5) := by
        have h := (tendsto_const_nhds (x := (3 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv0) |>.add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt)
        convert h using 2; norm_num
      simpa using hnum.div_const 5
    refine hlim.congr' ((Filter.eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    have hsqrt_eq : Real.sqrt (r ^ 2 + 3 * r + 1) =
        r * Real.sqrt (1 + 3 * (1 / r) + 1 / r ^ 2) := by
      calc Real.sqrt (r ^ 2 + 3 * r + 1)
          = Real.sqrt (r ^ 2 * (1 + 3 * (1 / r) + 1 / r ^ 2)) := by
            congr 1; field_simp [hr.ne']
        _ = Real.sqrt (r ^ 2) * Real.sqrt (1 + 3 * (1 / r) + 1 / r ^ 2) :=
            Real.sqrt_mul (sq_nonneg r) _
        _ = r * Real.sqrt (1 + 3 * (1 / r) + 1 / r ^ 2) := by rw [Real.sqrt_sq hr.le]
    dsimp only
    rw [hsqrt_eq]; field_simp [hr.ne']
  have hpow : Filter.Tendsto
      (fun r : ℝ ↦ (3 + 2 * r + 2 * Real.sqrt (r ^ 2 + 3 * r + 1)) ^ (1 / r))
      Filter.atTop (𝓝 1) := by
    have hup : Filter.Tendsto (fun r : ℝ ↦ (11 : ℝ) ^ (1 / r) * r ^ (1 / r))
        Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_rpow_one_div (by norm_num : (0 : ℝ) < 11)).mul
        _root_.tendsto_rpow_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · refine (Filter.eventually_ge_atTop 1).mono fun r hr ↦ ?_
      have hQ_nn : 0 ≤ Real.sqrt (r ^ 2 + 3 * r + 1) := Real.sqrt_nonneg _
      exact Real.one_le_rpow (by linarith) (by positivity)
    · refine (Filter.eventually_ge_atTop 1).mono fun r hr ↦ ?_
      have hQ_le : Real.sqrt (r ^ 2 + 3 * r + 1) ≤ r + 2 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hbase_le : 3 + 2 * r + 2 * Real.sqrt (r ^ 2 + 3 * r + 1) ≤ 11 * r := by linarith
      calc (3 + 2 * r + 2 * Real.sqrt (r ^ 2 + 3 * r + 1)) ^ (1 / r)
          ≤ (11 * r) ^ (1 / r) :=
            Real.rpow_le_rpow (by linarith [Real.sqrt_nonneg (r ^ 2 + 3 * r + 1)]) hbase_le
              (by positivity)
        _ = (11 : ℝ) ^ (1 / r) * r ^ (1 / r) := Real.mul_rpow (by norm_num) (by linarith)
  have hprod : Filter.Tendsto
      (fun r : ℝ ↦ 121 * ((3 * r + 2 + 2 * Real.sqrt (r ^ 2 + 3 * r + 1)) / (5 * r)) *
        (3 + 2 * r + 2 * Real.sqrt (r ^ 2 + 3 * r + 1)) ^ (1 / r))
      Filter.atTop (𝓝 (cor1Const ⊤)) := by
    simpa [cor1Const_top] using ((tendsto_const_nhds (x := (121 : ℝ))).mul hfrac).mul hpow
  exact hprod.congr' ((Filter.eventually_gt_atTop 0).mono fun r hr ↦ (cor1Const_ofReal hr).symm)

/-- The optimized area constant $C_q^*$, using the corrected radical
$Q = \sqrt{4q^2 + 10q + 4}$ (setting $C_\infty^* = 121$). -/
noncomputable def cor2Const (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 121
  else
    let r := q.toReal
    let Q := Real.sqrt (4 * r ^ 2 + 10 * r + 4)
    121 * ((5 * r + 4 + 2 * Q) / (9 * r)) * (4 * r + 5 + 2 * Q) ^ (1 / r)

/-- Definitional unfolding of `cor2Const`. -/
theorem cor2Const_def (q : ℝ≥0∞) :
    cor2Const q =
      if q = ⊤ then 121
      else
        let r := q.toReal
        let Q := Real.sqrt (4 * r ^ 2 + 10 * r + 4)
        121 * ((5 * r + 4 + 2 * Q) / (9 * r)) * (4 * r + 5 + 2 * Q) ^ (1 / r) := by rfl

@[simp] theorem cor2Const_top : cor2Const ⊤ = 121 := by simp [cor2Const_def]

@[simp] theorem cor2Const_ofReal {r : ℝ} (hr : 0 < r) :
    cor2Const (ENNReal.ofReal r) =
      121 * ((5 * r + 4 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) / (9 * r)) *
        (4 * r + 5 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) ^ (1 / r) := by
  simp [cor2Const_def, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]

/-- Positivity of `cor2Const q` for every `q > 0`. -/
theorem cor2Const_pos {q : ℝ≥0∞} (hq : 0 < q) : 0 < cor2Const q := by
  by_cases htop : q = ⊤
  · subst htop; norm_num
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have hQ : 0 ≤ Real.sqrt (4 * q.toReal ^ 2 + 10 * q.toReal + 4) := Real.sqrt_nonneg _
    simp only [cor2Const_def, htop, ↓reduceIte]
    positivity

/-- As `r → ∞`, `cor2Const (ENNReal.ofReal r)` converges to `cor2Const ⊤ = 121`. -/
theorem tendsto_cor2Const :
    Filter.Tendsto (fun r : ℝ ↦ cor2Const (ENNReal.ofReal r)) Filter.atTop (𝓝 (cor2Const ⊤)) := by
  have hinv0 : Filter.Tendsto (fun r : ℝ ↦ 1 / r) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hinv0_sq : Filter.Tendsto (fun r : ℝ ↦ 1 / r ^ 2) Filter.atTop (𝓝 0) := by
    simpa [one_div, pow_two] using hinv0.mul hinv0
  have hrad : Filter.Tendsto (fun r : ℝ ↦ 4 + 10 * (1 / r) + 4 * (1 / r ^ 2))
      Filter.atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).add
      ((tendsto_const_nhds (x := (10 : ℝ))).mul hinv0) |>.add
      ((tendsto_const_nhds (x := (4 : ℝ))).mul hinv0_sq)
  have hsqrt : Filter.Tendsto (fun r : ℝ ↦ Real.sqrt (4 + 10 * (1 / r) + 4 * (1 / r ^ 2)))
      Filter.atTop (𝓝 2) := by
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [h2] using hrad.sqrt
  have hfrac : Filter.Tendsto
      (fun r : ℝ ↦ (5 * r + 4 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) / (9 * r))
      Filter.atTop (𝓝 1) := by
    have hlim : Filter.Tendsto
        (fun r : ℝ ↦ (5 + 4 * (1 / r) + 2 * Real.sqrt (4 + 10 * (1 / r) + 4 * (1 / r ^ 2))) / 9)
        Filter.atTop (𝓝 1) := by
      have hnum : Filter.Tendsto
          (fun r : ℝ ↦ 5 + 4 * (1 / r) + 2 * Real.sqrt (4 + 10 * (1 / r) + 4 * (1 / r ^ 2)))
          Filter.atTop (𝓝 9) := by
        have h := (tendsto_const_nhds (x := (5 : ℝ))).add
          ((tendsto_const_nhds (x := (4 : ℝ))).mul hinv0) |>.add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt)
        convert h using 2; norm_num
      simpa using hnum.div_const 9
    refine hlim.congr' ((Filter.eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    have hsqrt_eq : Real.sqrt (4 * r ^ 2 + 10 * r + 4) =
        r * Real.sqrt (4 + 10 * (1 / r) + 4 * (1 / r ^ 2)) := by
      calc Real.sqrt (4 * r ^ 2 + 10 * r + 4)
          = Real.sqrt (r ^ 2 * (4 + 10 * (1 / r) + 4 * (1 / r ^ 2))) := by
            congr 1; field_simp [hr.ne']
        _ = Real.sqrt (r ^ 2) * Real.sqrt (4 + 10 * (1 / r) + 4 * (1 / r ^ 2)) :=
            Real.sqrt_mul (sq_nonneg r) _
        _ = r * Real.sqrt (4 + 10 * (1 / r) + 4 * (1 / r ^ 2)) := by rw [Real.sqrt_sq hr.le]
    dsimp only
    rw [hsqrt_eq]; field_simp [hr.ne']
  have hpow : Filter.Tendsto
      (fun r : ℝ ↦ (4 * r + 5 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) ^ (1 / r))
      Filter.atTop (𝓝 1) := by
    have hup : Filter.Tendsto (fun r : ℝ ↦ (19 : ℝ) ^ (1 / r) * r ^ (1 / r))
        Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_rpow_one_div (by norm_num : (0 : ℝ) < 19)).mul
        _root_.tendsto_rpow_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · refine (Filter.eventually_ge_atTop 1).mono fun r hr ↦ ?_
      have hQ_nn : 0 ≤ Real.sqrt (4 * r ^ 2 + 10 * r + 4) := Real.sqrt_nonneg _
      exact Real.one_le_rpow (by linarith) (by positivity)
    · refine (Filter.eventually_ge_atTop 1).mono fun r hr ↦ ?_
      have hQ_le : Real.sqrt (4 * r ^ 2 + 10 * r + 4) ≤ 2 * r + 3 :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hbase_le : 4 * r + 5 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4) ≤ 19 * r := by linarith
      calc (4 * r + 5 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) ^ (1 / r)
          ≤ (19 * r) ^ (1 / r) :=
            Real.rpow_le_rpow (by linarith [Real.sqrt_nonneg (4 * r ^ 2 + 10 * r + 4)]) hbase_le
              (by positivity)
        _ = (19 : ℝ) ^ (1 / r) * r ^ (1 / r) := Real.mul_rpow (by norm_num) (by linarith)
  have hprod : Filter.Tendsto
      (fun r : ℝ ↦ 121 * ((5 * r + 4 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) / (9 * r)) *
        (4 * r + 5 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) ^ (1 / r))
      Filter.atTop (𝓝 (cor2Const ⊤)) := by
    simpa [cor2Const_top] using ((tendsto_const_nhds (x := (121 : ℝ))).mul hfrac).mul hpow
  exact hprod.congr' ((Filter.eventually_gt_atTop 0).mono fun r hr ↦ (cor2Const_ofReal hr).symm)

/-! ### 2. Repaired Corollaries 1 and 2 (`Section 6`) -/

private lemma nonempty_of_width_pos {K : Set ℂ} (hw : 0 < width K) : K.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hw0 : width K = 0 := by
    have hdir : ∀ γ : ℝ, dirWidth K γ = 0 := fun γ ↦ by simp [dirWidth_def, h]
    have himg : dirWidth K '' Set.Icc (-Real.pi) Real.pi = {(0 : ℝ)} := by
      ext y; simp only [mem_image, mem_Icc, hdir, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
        fun hy ↦ ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, hy.symm⟩⟩
    rw [width_def, himg, csInf_singleton]
  linarith

private lemma cor1_opt_delta_mem {r : ℝ} (hr : 0 < r) :
    let Q := Real.sqrt (r ^ 2 + 3 * r + 1)
    2 / r * (Q - (r + 1)) ∈ Set.Ioo (0 : ℝ) 1 := by
  intro Q
  have hQ2 : Q ^ 2 = r ^ 2 + 3 * r + 1 := Real.sq_sqrt (by positivity)
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hr1_lt_Q : r + 1 < Q := by
    have hsq : (r + 1) ^ 2 < Q ^ 2 := by linarith
    nlinarith
  have h2Q_lt : 2 * Q < 3 * r + 2 := by
    have hsq : (2 * Q) ^ 2 < (3 * r + 2) ^ 2 := by
      have h5 : 0 < 5 * r ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hr.ne')
      linarith
    nlinarith
  exact ⟨mul_pos (div_pos two_pos hr) (sub_pos.mpr hr1_lt_Q), by
    rw [div_mul_eq_mul_div, div_lt_one hr]; linarith⟩

private lemma theorem1Const_cor1_opt {r : ℝ} (hr : 0 < r) :
    let δ := 2 / r * (Real.sqrt (r ^ 2 + 3 * r + 1) - (r + 1))
    theorem1Const (ENNReal.ofReal r) δ (δ / 2) = cor1Const (ENNReal.ofReal r) := by
  intro δ
  set Q := Real.sqrt (r ^ 2 + 3 * r + 1)
  have hδ_eq : δ = 2 / r * (Q - (r + 1)) := rfl
  have hQ2 : Q ^ 2 = r ^ 2 + 3 * r + 1 := Real.sq_sqrt (by positivity)
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := cor1_opt_delta_mem hr
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_mem.2
  have hQr1_pos : 0 < Q - (r + 1) := by
    have : 0 < 2 / r * (Q - (r + 1)) := hδ_mem.1
    exact (mul_pos_iff_of_pos_left (div_pos two_pos hr)).mp this
  have hden_pos : 0 < 3 * r + 2 - 2 * Q := by
    have h1 : 1 - δ = (3 * r + 2 - 2 * Q) / r := by rw [hδ_eq]; field_simp [hr.ne']; ring
    have : 0 < (3 * r + 2 - 2 * Q) / r := h1 ▸ h1δ_pos
    exact (div_pos_iff_of_pos_right hr).mp this
  have hinv_eq : 1 / (1 - δ) = (3 * r + 2 + 2 * Q) / (5 * r) := by
    have h1 : 1 - δ = (3 * r + 2 - 2 * Q) / r := by rw [hδ_eq]; field_simp [hr.ne']; ring
    have hprod : (3 * r + 2 - 2 * Q) * (3 * r + 2 + 2 * Q) = 5 * r ^ 2 := by
      calc (3 * r + 2 - 2 * Q) * (3 * r + 2 + 2 * Q)
          = (3 * r + 2) ^ 2 - 4 * Q ^ 2 := by ring
        _ = 5 * r ^ 2 := by rw [hQ2]; ring
    rw [h1, one_div_div, div_eq_div_iff hden_pos.ne' (by positivity)]
    calc r * (5 * r) = 5 * r ^ 2 := by ring
      _ = (3 * r + 2 - 2 * Q) * (3 * r + 2 + 2 * Q) := hprod.symm
      _ = (3 * r + 2 + 2 * Q) * (3 * r + 2 - 2 * Q) := by ring
  have hbase_eq : 1 + 2 / (δ / 2) = 3 + 2 * r + 2 * Q := by
    have hprod : (Q - (r + 1)) * (Q + r + 1) = r := by
      calc (Q - (r + 1)) * (Q + r + 1) = Q ^ 2 - (r + 1) ^ 2 := by ring
        _ = r := by rw [hQ2]; ring
    have h4 : 2 / (δ / 2) = 2 * r / (Q - (r + 1)) := by
      rw [hδ_eq]; field_simp [hr.ne', hQr1_pos.ne']
    rw [h4]
    calc 1 + 2 * r / (Q - (r + 1))
        = 1 + 2 * ((Q - (r + 1)) * (Q + r + 1)) / (Q - (r + 1)) := by rw [hprod]
      _ = 1 + 2 * (Q + r + 1) := by field_simp [hQr1_pos.ne']
      _ = 3 + 2 * r + 2 * Q := by ring
  rw [theorem1Const_ofReal hr, cor1Const_ofReal hr]
  change 121 / (1 - δ) * (1 + 2 / (δ / 2)) ^ (1 / r) =
    121 * ((3 * r + 2 + 2 * Q) / (5 * r)) * (3 + 2 * r + 2 * Q) ^ (1 / r)
  rw [hbase_eq, div_eq_mul_one_div 121 (1 - δ), hinv_eq]

private lemma cor2_opt_delta_mem {r : ℝ} (hr : 0 < r) :
    let Q := Real.sqrt (4 * r ^ 2 + 10 * r + 4)
    2 / r * (Q - 2 * r - 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  intro Q
  have hQ2 : Q ^ 2 = 4 * r ^ 2 + 10 * r + 4 := Real.sq_sqrt (by positivity)
  have hQ_pos : 0 < Q := Real.sqrt_pos.mpr (by positivity)
  have hr2_lt_Q : 2 * r + 2 < Q := by
    have hsq : (2 * r + 2) ^ 2 < Q ^ 2 := by linarith
    nlinarith
  have h2Q_lt : 2 * Q < 5 * r + 4 := by
    have hsq : (2 * Q) ^ 2 < (5 * r + 4) ^ 2 := by
      have h9 : 0 < 9 * r ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hr.ne')
      linarith
    nlinarith
  exact ⟨mul_pos (div_pos two_pos hr) (by linarith), by
    rw [div_mul_eq_mul_div, div_lt_one hr]; linarith⟩

private lemma theorem1Const_cor2_opt {r : ℝ} (hr : 0 < r) :
    let δ := 2 / r * (Real.sqrt (4 * r ^ 2 + 10 * r + 4) - 2 * r - 2)
    theorem1Const (ENNReal.ofReal r) δ (δ / 4) = cor2Const (ENNReal.ofReal r) := by
  intro δ
  set Q := Real.sqrt (4 * r ^ 2 + 10 * r + 4)
  have hδ_eq : δ = 2 / r * (Q - 2 * r - 2) := rfl
  have hQ2 : Q ^ 2 = 4 * r ^ 2 + 10 * r + 4 := Real.sq_sqrt (by positivity)
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := cor2_opt_delta_mem hr
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_mem.2
  have hQr2_pos : 0 < Q - (2 * r + 2) := by
    have h1 : 2 / r * (Q - (2 * r + 2)) = δ := by rw [hδ_eq]; ring
    have h2 : 0 < 2 / r * (Q - (2 * r + 2)) := h1.symm ▸ hδ_mem.1
    exact (mul_pos_iff_of_pos_left (div_pos two_pos hr)).mp h2
  have hden_pos : 0 < 5 * r + 4 - 2 * Q := by
    have h1 : 1 - δ = (5 * r + 4 - 2 * Q) / r := by rw [hδ_eq]; field_simp [hr.ne']; ring
    have : 0 < (5 * r + 4 - 2 * Q) / r := h1 ▸ h1δ_pos
    exact (div_pos_iff_of_pos_right hr).mp this
  have hinv_eq : 1 / (1 - δ) = (5 * r + 4 + 2 * Q) / (9 * r) := by
    have h1 : 1 - δ = (5 * r + 4 - 2 * Q) / r := by rw [hδ_eq]; field_simp [hr.ne']; ring
    have hprod : (5 * r + 4 - 2 * Q) * (5 * r + 4 + 2 * Q) = 9 * r ^ 2 := by
      calc (5 * r + 4 - 2 * Q) * (5 * r + 4 + 2 * Q)
          = (5 * r + 4) ^ 2 - 4 * Q ^ 2 := by ring
        _ = 9 * r ^ 2 := by rw [hQ2]; ring
    rw [h1, one_div_div, div_eq_div_iff hden_pos.ne' (by positivity)]
    calc r * (9 * r) = 9 * r ^ 2 := by ring
      _ = (5 * r + 4 - 2 * Q) * (5 * r + 4 + 2 * Q) := hprod.symm
      _ = (5 * r + 4 + 2 * Q) * (5 * r + 4 - 2 * Q) := by ring
  have hbase_eq : 1 + 2 / (δ / 4) = 4 * r + 5 + 2 * Q := by
    have hprod : (Q - (2 * r + 2)) * (Q + 2 * r + 2) = 2 * r := by
      calc (Q - (2 * r + 2)) * (Q + 2 * r + 2) = Q ^ 2 - (2 * r + 2) ^ 2 := by ring
        _ = 2 * r := by rw [hQ2]; ring
    have h8 : 2 / (δ / 4) = 4 * r / (Q - (2 * r + 2)) := by
      rw [hδ_eq, show Q - 2 * r - 2 = Q - (2 * r + 2) by ring]
      field_simp [hr.ne', hQr2_pos.ne']
    rw [h8]
    calc 1 + 4 * r / (Q - (2 * r + 2))
        = 1 + 2 * ((Q - (2 * r + 2)) * (Q + 2 * r + 2)) / (Q - (2 * r + 2)) := by
          rw [hprod]; ring
      _ = 1 + 2 * (Q + 2 * r + 2) := by
          have hne : Q - 2 * (r + 1) ≠ 0 := by linarith
          rw [show Q - (2 * r + 2) = Q - 2 * (r + 1) by ring]
          field_simp [hne]
      _ = 4 * r + 5 + 2 * Q := by ring
  rw [theorem1Const_ofReal hr, cor2Const_ofReal hr]
  change 121 / (1 - δ) * (1 + 2 / (δ / 4)) ^ (1 / r) =
    121 * ((5 * r + 4 + 2 * Q) / (9 * r)) * (4 * r + 5 + 2 * Q) ^ (1 / r)
  rw [hbase_eq, div_eq_mul_one_div 121 (1 - δ), hinv_eq]

/-- **Boundary arc-length Turán–Erőd upper estimate (repaired $w(K) / d(K)^2$ scaling).**
For any compact convex set $K \subset \mathbb{C}$ with $w(K) > 0$, any $0 < q \le \infty$, and any
$n \ge 2(1 + 1/q)\frac{d(K)^2}{w(K)^2}\ln\frac{d(K)}{w(K)}$, the Turán–Erőd constant with
respect to boundary arc-length measure `(μH[1] : Measure ℂ).restrict (frontier K)` satisfies
$$M_{n,q}(K, \mathcal{H}^1|_{\partial K}) \le C_q \frac{w(K)}{d(K)^2} n.$$ -/
theorem corollary1 {K : Set ℂ} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hw : 0 < width K) {n : ℕ} {q : ℝ≥0∞} (hq : 0 < q)
    (hn : theorem1Threshold q (diam K) (width K) ≤ n) :
    turanErodConst n q K ((μH[1] : Measure ℂ).restrict (frontier K)) ≤
      cor1Const q * (width K / diam K ^ 2) * n := by
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_dist_eq_diam hK (nonempty_of_width_pos hw)
  have hd_pos : 0 < diam K := lt_of_lt_of_le hw (width_le_diam hK.isBounded)
  have hBA_ne : B ≠ A := fun h ↦ hd_pos.ne' (by rw [← hAB, h, dist_self])
  let μ : Measure ℂ := (μH[1] : Measure ℂ).restrict (frontier K)
  have hfront_sub : frontier K ⊆ K := by
    rw [frontier_eq_closure_inter_closure, hK.isClosed.closure_eq]
    exact inter_subset_left
  have hμK_eq : μ K = μH[1] (frontier K) := by
    rw [Measure.restrict_apply hK.isClosed.measurableSet, Set.inter_eq_right.mpr hfront_sub]
  have hμ_slice_eq : ∀ δ : ℝ, μ (kSlice K A B δ) = μH[1] (frontier K ∩ kSlice K A B δ) :=
    fun δ ↦ by
      have hk_closed : IsClosed (kSlice K A B δ) := by
        rw [kSlice_eq_exp_arg K hBA_ne δ]
        have hcont : Continuous fun z : ℂ ↦
            ((z - (A + B) / 2) * Complex.exp (-Complex.I * (B - A).arg)).re :=
          Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
        exact hK.isClosed.inter (isClosed_Icc.preimage hcont)
      rw [Measure.restrict_apply hk_closed.measurableSet, inter_comm]
  by_cases htop : q = ⊤
  · subst htop
    have hδ_le : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        turanErodConst n ⊤ K μ ≤ (121 / (1 - δ)) * (width K / diam K ^ 2) * n := by
      intro δ hδ
      have hbounds := arcLength_kSlice_bounds hK hKconv hw hA hB hAB hδ
      have hμ_top : μ K ≠ ⊤ := hμK_eq ▸ hbounds.2.1
      have hslice : ENNReal.ofReal (δ / 2) * μ K ≤ μ (kSlice K A B δ) := by
        rw [hμK_eq, hμ_slice_eq]; exact hbounds.2.2
      have hθ : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
      simpa [theorem1Const_top] using
        theorem1 hK hw hA hB hAB hμ_top hδ hθ hslice (by simp) hn
    have htend : Filter.Tendsto
        (fun δ : ℝ ↦ (121 / (1 - δ)) * (width K / diam K ^ 2) * n)
        (𝓝[>] (0 : ℝ)) (𝓝 (cor1Const ⊤ * (width K / diam K ^ 2) * n)) := by
      have hcont : ContinuousAt
          (fun δ : ℝ ↦ (121 / (1 - δ)) * (width K / diam K ^ 2) * n) 0 := by
        refine ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
          (by norm_num)).mul continuousAt_const).mul continuousAt_const
      simpa [cor1Const_top] using hcont.continuousWithinAt.tendsto
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        turanErodConst n ⊤ K μ ≤ (121 / (1 - δ)) * (width K / diam K ^ 2) * n := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
      exact hδ_le δ hδ
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  · have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal htop
    let δ : ℝ := 2 / q.toReal * (Real.sqrt (q.toReal ^ 2 + 3 * q.toReal + 1) - (q.toReal + 1))
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := cor1_opt_delta_mem hr_pos
    have hθ : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
    have hbounds := arcLength_kSlice_bounds hK hKconv hw hA hB hAB hδ
    have hμ_top : μ K ≠ ⊤ := hμK_eq ▸ hbounds.2.1
    have hslice : ENNReal.ofReal (δ / 2) * μ K ≤ μ (kSlice K A B δ) := by
      rw [hμK_eq, hμ_slice_eq]; exact hbounds.2.2
    have hth1 := theorem1 hK hw hA hB hAB hμ_top hδ hθ hslice hq hn
    have hconst : theorem1Const q δ (δ / 2) = cor1Const q := by
      rw [← hq_eq]; exact theorem1Const_cor1_opt hr_pos
    rwa [hconst] at hth1

/-- **Planar-area Turán–Erőd upper estimate (repaired $w(K) / d(K)^2$ scaling and $C_q^*$).**
For any compact convex set $K \subset \mathbb{C}$ with $w(K) > 0$, any $0 < q \le \infty$, and any
$n \ge 2(1 + 1/q)\frac{d(K)^2}{w(K)^2}\ln\frac{d(K)}{w(K)}$, the Turán–Erőd constant with
respect to planar Lebesgue area measure `volume.restrict K` satisfies
$$M_{n,q}(K, \lambda|_K) \le C_q^* \frac{w(K)}{d(K)^2} n.$$ -/
theorem corollary2 {K : Set ℂ} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hw : 0 < width K) {n : ℕ} {q : ℝ≥0∞} (hq : 0 < q)
    (hn : theorem1Threshold q (diam K) (width K) ≤ n) :
    turanErodConst n q K (volume.restrict K) ≤
      cor2Const q * (width K / diam K ^ 2) * n := by
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_dist_eq_diam hK (nonempty_of_width_pos hw)
  have hd_pos : 0 < diam K := lt_of_lt_of_le hw (width_le_diam hK.isBounded)
  have hBA_ne : B ≠ A := fun h ↦ hd_pos.ne' (by rw [← hAB, h, dist_self])
  let μ : Measure ℂ := volume.restrict K
  have hμK_eq : μ K = volume K := by
    rw [Measure.restrict_apply hK.isClosed.measurableSet, Set.inter_self]
  have hμ_slice_eq : ∀ δ : ℝ, μ (kSlice K A B δ) = volume (kSlice K A B δ) := fun δ ↦ by
    have hk_closed : IsClosed (kSlice K A B δ) := by
      rw [kSlice_eq_exp_arg K hBA_ne δ]
      have hcont : Continuous fun z : ℂ ↦
          ((z - (A + B) / 2) * Complex.exp (-Complex.I * (B - A).arg)).re :=
        Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
      exact hK.isClosed.inter (isClosed_Icc.preimage hcont)
    rw [Measure.restrict_apply hk_closed.measurableSet,
      Set.inter_eq_left.mpr (kSlice_subset K A B δ)]
  by_cases htop : q = ⊤
  · subst htop
    have hδ_le : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        turanErodConst n ⊤ K μ ≤ (121 / (1 - δ)) * (width K / diam K ^ 2) * n := by
      intro δ hδ
      have hbounds := volume_kSlice_bounds hK hKconv hw hA hB hAB hδ
      have hμ_top : μ K ≠ ⊤ := hμK_eq ▸ hbounds.1
      have hslice : ENNReal.ofReal (δ / 4) * μ K ≤ μ (kSlice K A B δ) := by
        rw [hμK_eq, hμ_slice_eq]; exact hbounds.2
      have hθ : δ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      simpa [theorem1Const_top] using
        theorem1 hK hw hA hB hAB hμ_top hδ hθ hslice (by simp) hn
    have htend : Filter.Tendsto
        (fun δ : ℝ ↦ (121 / (1 - δ)) * (width K / diam K ^ 2) * n)
        (𝓝[>] (0 : ℝ)) (𝓝 (cor2Const ⊤ * (width K / diam K ^ 2) * n)) := by
      have hcont : ContinuousAt
          (fun δ : ℝ ↦ (121 / (1 - δ)) * (width K / diam K ^ 2) * n) 0 := by
        refine ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
          (by norm_num)).mul continuousAt_const).mul continuousAt_const
      simpa [cor2Const_top] using hcont.continuousWithinAt.tendsto
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        turanErodConst n ⊤ K μ ≤ (121 / (1 - δ)) * (width K / diam K ^ 2) * n := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
      exact hδ_le δ hδ
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  · have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal htop
    let δ : ℝ :=
      2 / q.toReal * (Real.sqrt (4 * q.toReal ^ 2 + 10 * q.toReal + 4) - 2 * q.toReal - 2)
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := cor2_opt_delta_mem hr_pos
    have hθ : δ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hbounds := volume_kSlice_bounds hK hKconv hw hA hB hAB hδ
    have hμ_top : μ K ≠ ⊤ := hμK_eq ▸ hbounds.1
    have hslice : ENNReal.ofReal (δ / 4) * μ K ≤ μ (kSlice K A B δ) := by
      rw [hμK_eq, hμ_slice_eq]; exact hbounds.2
    have hth1 := theorem1 hK hw hA hB hAB hμ_top hδ hθ hslice hq hn
    have hconst : theorem1Const q δ (δ / 4) = cor2Const q := by
      rw [← hq_eq]; exact theorem1Const_cor2_opt hr_pos
    rwa [hconst] at hth1

/-- Equivalent form of `corollary2` for the ambient Lebesgue measure `volume` on `ℂ`
(using `(volume.restrict K).restrict K = volume.restrict K`). -/
theorem corollary2_volume {K : Set ℂ} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hw : 0 < width K) {n : ℕ} {q : ℝ≥0∞} (hq : 0 < q)
    (hn : theorem1Threshold q (diam K) (width K) ≤ n) :
    turanErodConst n q K volume ≤ cor2Const q * (width K / diam K ^ 2) * n := by
  have hres : (volume.restrict K : Measure ℂ).restrict K = volume.restrict K :=
    Measure.restrict_restrict_of_subset Subset.rfl
  have hnorm_eq : ∀ p : ℂ[X], lpNorm K (volume.restrict K) q p = lpNorm K volume q p := by
    intro p
    by_cases htop : q = ⊤
    · subst htop; simp [lpNorm_top, linfNorm_def, hres]
    · simp [lpNorm_eq_lqNorm _ _ htop, lqNorm_def, hres]
  have hconst_eq : turanErodConst n q K (volume.restrict K) = turanErodConst n q K volume := by
    simp only [turanErodConst_def, hnorm_eq]
  rw [← hconst_eq]
  exact corollary2 hK hKconv hw hq hn

/-! ### 3. Geometric helpers, non-vacuity witness, and Errata 1–4 counterexamples -/

private lemma diam_closedBall_complex {R : ℝ} (hR : 0 ≤ R) :
    diam (Metric.closedBall (0 : ℂ) R) = 2 * R := by
  rw [diam_def]
  refine le_antisymm (Metric.diam_closedBall hR) ?_
  have hmem_pos : (R : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR]
  have hmem_neg : (-R : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR]
  have hdist : dist (R : ℂ) (-R : ℂ) = 2 * R := by
    rw [dist_eq_norm, show (R : ℂ) - (-R : ℂ) = ((2 * R : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact hdist ▸ Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hmem_pos hmem_neg

private lemma width_closedBall_complex {R : ℝ} (hR : 0 ≤ R) :
    width (Metric.closedBall (0 : ℂ) R) = 2 * R := by
  refine le_antisymm ((width_le_diam Metric.isBounded_closedBall).trans_eq
    (diam_closedBall_complex hR)) ?_
  rw [width_def]
  refine le_csInf ⟨dirWidth (Metric.closedBall (0 : ℂ) R) 0, 0,
    ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩ ?_
  rintro _ ⟨γ, -, rfl⟩
  let u : ℂ := Complex.exp (-Complex.I * γ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [show -Complex.I * γ = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let z₁ : ℂ := (R : ℂ) * u
  let z₂ : ℂ := -((R : ℂ) * u)
  have hz₁_mem : z₁ ∈ Metric.closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, hu_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR]
  have hz₂_mem : z₂ ∈ Metric.closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_neg, norm_mul, hu_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR]
  have hexp : u * Complex.exp (Complex.I * γ) = 1 := by
    rw [show u = Complex.exp (-Complex.I * γ) from rfl, ← Complex.exp_add]
    simp
  have hz₁_re : (z₁ * Complex.exp (Complex.I * γ)).re = R := by
    calc (z₁ * Complex.exp (Complex.I * γ)).re
        = ((R : ℂ) * (u * Complex.exp (Complex.I * γ))).re := by dsimp [z₁]; ring_nf
      _ = R := by rw [hexp, mul_one, Complex.ofReal_re]
  have hz₂_re : (z₂ * Complex.exp (Complex.I * γ)).re = -R := by
    have hmul : z₂ * Complex.exp (Complex.I * γ) =
        -((R : ℂ) * (u * Complex.exp (Complex.I * γ))) := by
      dsimp [z₂]; ring
    rw [hmul, hexp, mul_one, Complex.neg_re, Complex.ofReal_re]
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R) |>.exists_norm_le
  have hle : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |(z * Complex.exp (Complex.I * γ)).re| ≤ R₀ :=
    fun z hz ↦ (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR₀ z hz
  let S : Set ℝ := (fun z : ℂ ↦ (z * Complex.exp (Complex.I * γ)).re) ''
    Metric.closedBall (0 : ℂ) R
  have hbddA : BddAbove S := ⟨R₀, fun _ ⟨z, hz, h⟩ ↦ h ▸ (le_abs_self _).trans (hle z hz)⟩
  have hbddB : BddBelow S := ⟨-R₀, fun _ ⟨z, hz, h⟩ ↦ h ▸ neg_le_of_abs_le (hle z hz)⟩
  rw [dirWidth_def]
  change sSup S - sInf S ≥ 2 * R
  linarith [le_csSup hbddA ⟨z₁, hz₁_mem, hz₁_re⟩, csInf_le hbddB ⟨z₂, hz₂_mem, hz₂_re⟩]

private lemma turanErodConst_one_closedBall_ge {R : ℝ} (hR : 0 < R) {q : ℝ≥0∞} (hq : 0 < q)
    {μ : Measure ℂ} (hμ_top : μ (Metric.closedBall (0 : ℂ) R) ≠ ⊤)
    (hX_ne : lpNorm (Metric.closedBall (0 : ℂ) R) μ q Polynomial.X ≠ 0) :
    1 / (2 * R) ≤ turanErodConst 1 q (Metric.closedBall (0 : ℂ) R) μ := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  have hne : ({p ∈ polyZerosIn 1 K | lpNorm K μ q p ≠ 0}).Nonempty := by
    refine ⟨Polynomial.X, mem_polyZerosIn.mpr ⟨Polynomial.X_ne_zero, Polynomial.natDegree_X,
      fun z hz ↦ ?_⟩, hX_ne⟩
    rw [Polynomial.mem_rootSet_of_ne Polynomial.X_ne_zero, Polynomial.aeval_X] at hz
    rw [hz, mem_closedBall_zero_iff, norm_zero]
    exact hR.le
  rw [turanErodConst_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨p, ⟨hp_mem, hp_ne⟩, rfl⟩
  obtain ⟨hp0, hp_deg, hp_roots⟩ := mem_polyZerosIn_iff_eval.mp hp_mem
  let a : ℂ := p.coeff 1
  have ha0 : a ≠ 0 := by
    have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    rwa [hp_deg] at hlead
  let z₀ : ℂ := -p.coeff 0 / a
  have hp_eq : p = Polynomial.C a * (Polynomial.X - Polynomial.C z₀) := by
    ext i
    match i with
    | 0 =>
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, z₀]
      field_simp [ha0]
    | 1 =>
      simp [Polynomial.coeff_C_mul, a]
    | i + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 2)]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X]
  have hz₀_eval : p.eval z₀ = 0 := by rw [hp_eq]; simp
  have hz₀_mem : z₀ ∈ K := hp_roots z₀ hz₀_eval
  have hz₀_norm : ‖z₀‖ ≤ R := mem_closedBall_zero_iff.mp hz₀_mem
  have hp_deriv : p.derivative = Polynomial.C a := by rw [hp_eq]; simp
  have hpt : ∀ z ∈ K, ‖p.eval z‖ ≤ (2 * R) * ‖a‖ := fun z hz ↦ by
    have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have hdiff : ‖z - z₀‖ ≤ 2 * R := (norm_sub_le z z₀).trans (by linarith)
    rw [hp_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul]
    calc ‖a‖ * ‖z - z₀‖ ≤ ‖a‖ * (2 * R) := mul_le_mul_of_nonneg_left hdiff (norm_nonneg a)
      _ = (2 * R) * ‖a‖ := by ring
  have hnorm_p_pos : 0 < lpNorm K μ q p :=
    lt_of_le_of_ne (lpNorm_nonneg K μ q p) hp_ne.symm
  have hle_deriv : lpNorm K μ q p ≤ (2 * R) * lpNorm K μ q p.derivative := by
    by_cases htop : q = ⊤
    · subst htop
      simp only [lpNorm_top] at hnorm_p_pos ⊢
      have hsupp_ne : (μ.restrict K).support.Nonempty := by
        by_contra hs
        rw [Set.not_nonempty_iff_eq_empty] at hs
        have h0 : linfNorm K μ p = 0 := by simp [linfNorm_def, hs]
        linarith
      have h1 : linfNorm K μ 1 = 1 := by
        obtain ⟨z₁, hz₁⟩ := hsupp_ne
        have himg : (fun z : ℂ ↦ ‖(1 : ℂ[X]).eval z‖) '' (μ.restrict K).support = {(1 : ℝ)} := by
          ext y; simp only [Polynomial.eval_one, norm_one, mem_image, mem_singleton_iff]
          exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨z₁, hz₁, hy.symm⟩⟩
        rw [linfNorm_def, himg, csSup_singleton]
      have hderiv_norm : linfNorm K μ p.derivative = ‖a‖ := by
        rw [hp_deriv, ← mul_one (Polynomial.C a), linfNorm_C_mul, h1, mul_one]
      rw [hderiv_norm]
      exact linfNorm_le_of_forall (by positivity) hpt
    · have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      rw [lpNorm_eq_lqNorm _ _ htop, lpNorm_eq_lqNorm _ _ htop, lqNorm_def, lqNorm_def]
      have hint_p : IntegrableOn (fun z : ℂ ↦ ‖p.eval z‖ ^ q.toReal) K μ :=
        integrableOn_norm_rpow_of_isCompact hK_cpt hμ_top hr.le p
      have hmono : ∫ z in K, ‖p.eval z‖ ^ q.toReal ∂μ ≤
          ∫ _ in K, ((2 * R) * ‖a‖) ^ q.toReal ∂μ := by
        refine setIntegral_mono_on hint_p (integrableOn_const hμ_top)
          hK_cpt.isClosed.measurableSet fun z hz ↦ ?_
        exact Real.rpow_le_rpow (norm_nonneg _) (hpt z hz) hr.le
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hmono
      have hpow : (∫ z in K, ‖p.eval z‖ ^ q.toReal ∂μ) ^ (1 / q.toReal) ≤
          (((2 * R) * ‖a‖) ^ q.toReal * (μ K).toReal) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow
          (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hmono (one_div_nonneg.mpr hr.le)
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) ENNReal.toReal_nonneg,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one] at hpow
      have hderiv_eq : (∫ z in K, ‖p.derivative.eval z‖ ^ q.toReal ∂μ) ^ (1 / q.toReal) =
          ‖a‖ * (μ K).toReal ^ (1 / q.toReal) := by
        have hid : (fun z : ℂ ↦ ‖p.derivative.eval z‖ ^ q.toReal) = fun _ ↦ ‖a‖ ^ q.toReal := by
          ext z; simp [hp_deriv]
        rw [hid, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm,
          Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg,
          ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
      rw [hderiv_eq]
      calc (∫ z in K, ‖p.eval z‖ ^ q.toReal ∂μ) ^ (1 / q.toReal)
          ≤ (2 * R * ‖a‖) * (μ K).toReal ^ (1 / q.toReal) := hpow
        _ = (2 * R) * (‖a‖ * (μ K).toReal ^ (1 / q.toReal)) := by ring
  dsimp only
  rw [le_div_iff₀ hnorm_p_pos, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

private lemma closedBall_arcLength_X_ne_zero {R : ℝ} (hR : 0 < R) {q : ℝ≥0∞} (hq : 0 < q) :
    lpNorm (Metric.closedBall (0 : ℂ) R) ((μH[1] : Measure ℂ).restrict
      (frontier (Metric.closedBall (0 : ℂ) R))) q Polynomial.X ≠ 0 := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  let μ : Measure ℂ := (μH[1] : Measure ℂ).restrict (frontier K)
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  have hw_pos : 0 < width K := by rw [width_closedBall_complex hR.le]; positivity
  have hpos_mem : (R : ℂ) ∈ K := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hneg_mem : (-R : ℂ) ∈ K := by
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hdist : dist (-R : ℂ) (R : ℂ) = diam K := by
    rw [diam_closedBall_complex hR.le, dist_eq_norm,
      show (-R : ℂ) - (R : ℂ) = ((-(2 * R) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hbounds := arcLength_kSlice_bounds hK_cpt (convex_closedBall 0 R) hw_pos hneg_mem hpos_mem
    hdist (⟨by norm_num, by norm_num⟩ : ((1 / 2 : ℝ) ∈ Set.Ioo 0 1))
  have hfront_norm : ∀ z ∈ frontier K, ‖z‖ = R := fun z hz ↦ by
    have hcl : z ∈ K := hK_cpt.isClosed.closure_eq ▸ hz.1
    have hnot_ball : z ∉ Metric.ball (0 : ℂ) R := fun hb ↦
      hz.2 (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall hb)
    exact le_antisymm (mem_closedBall_zero_iff.mp hcl)
      (not_lt.mp fun hlt ↦ hnot_ball (mem_ball_zero_iff.mpr hlt))
  have hfront_sub : frontier K ⊆ K := fun _ hz ↦ hK_cpt.isClosed.closure_eq ▸ hz.1
  have hres_eq : μ.restrict K = μ := by
    rw [Measure.restrict_restrict hK_cpt.isClosed.measurableSet, Set.inter_eq_right.mpr hfront_sub]
  by_cases htop : q = ⊤
  · subst htop
    rw [lpNorm_top, linfNorm_def, hres_eq]
    have hsupp_ne : μ.support.Nonempty := by
      refine Measure.nonempty_support fun h0 ↦ ?_
      have h0' : μH[1] (frontier K) = 0 := by
        simpa [μ, Measure.restrict_apply_univ] using congrArg (fun ν : Measure ℂ ↦ ν Set.univ) h0
      exact hbounds.1.ne' h0'
    obtain ⟨z₀, hz₀⟩ := hsupp_ne
    have hz₀_front : z₀ ∈ frontier K :=
      (isClosed_frontier (s := K)).closure_eq ▸ (Measure.support_restrict_subset hz₀).1
    have hR_le : R ≤ sSup ((fun z : ℂ ↦ ‖Polynomial.X.eval z‖) '' μ.support) := by
      refine le_csSup ?_ ⟨z₀, hz₀, by simp [hfront_norm z₀ hz₀_front]⟩
      obtain ⟨M, hM⟩ := (hK_cpt.image Polynomial.X.continuous.norm).bddAbove
      exact ⟨M, fun _ ⟨z, hz, hy⟩ ↦ hy ▸ hM (mem_image_of_mem _
        (hfront_sub ((isClosed_frontier (s := K)).closure_eq ▸
          (Measure.support_restrict_subset hz).1)))⟩
    linarith
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    rw [lpNorm_eq_lqNorm _ _ htop, lqNorm_def]
    have hint_eq : ∫ z in K, ‖Polynomial.X.eval z‖ ^ q.toReal ∂μ =
        R ^ q.toReal * (μH[1] (frontier K)).toReal := by
      have hset : ∫ z in K, ‖Polynomial.X.eval z‖ ^ q.toReal ∂μ =
          ∫ z in frontier K, R ^ q.toReal ∂μH[1] := by
        rw [show μ.restrict K = (μH[1] : Measure ℂ).restrict (frontier K) from hres_eq]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with z hz
        simp [hfront_norm z hz]
      rw [hset, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    rw [hint_eq]
    have hmeas_pos : 0 < (μH[1] (frontier K)).toReal :=
      ENNReal.toReal_pos hbounds.1.ne' hbounds.2.1
    exact (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hR _) hmeas_pos) _).ne'

private lemma closedBall_area_X_ne_zero {R : ℝ} (hR : 0 < R) {q : ℝ≥0∞} (hq : 0 < q) :
    lpNorm (Metric.closedBall (0 : ℂ) R) (volume.restrict (Metric.closedBall (0 : ℂ) R)) q
      Polynomial.X ≠ 0 := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  let c : ℂ := ((3 * R / 4 : ℝ) : ℂ)
  let B : Set ℂ := Metric.ball c (R / 4)
  have hB_sub : B ⊆ K := fun z hz ↦ by
    have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
    have hzc : ‖z - c‖ < R / 4 := mem_ball_iff_norm.mp hz
    have hc_norm : ‖c‖ = 3 * R / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [mem_closedBall_zero_iff]; linarith
  have hB_norm : ∀ z ∈ B, R / 2 ≤ ‖z‖ := fun z hz ↦ by
    have hzc : ‖z - c‖ < R / 4 := mem_ball_iff_norm.mp hz
    have hc_norm : ‖c‖ = 3 * R / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖c‖ ≤ ‖c - z‖ + ‖z‖ := by
      calc ‖c‖ = ‖(c - z) + z‖ := by ring_nf
        _ ≤ ‖c - z‖ + ‖z‖ := norm_add_le _ _
    rw [norm_sub_rev] at htri
    linarith
  have hc_supp : c ∈ (volume.restrict K).support := by
    rw [Measure.support_eq_forall_isOpen]
    intro U hcU hU
    rw [Measure.restrict_apply hU.measurableSet]
    have hopen : IsOpen (U ∩ B) := hU.inter isOpen_ball
    have hc_in : c ∈ U ∩ B := ⟨hcU, mem_ball_self (by positivity)⟩
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen c hc_in
    have hpos_vol : 0 < volume (Metric.ball c r) := Metric.measure_ball_pos volume c hr
    exact hpos_vol.trans_le (measure_mono (hr_sub.trans (inter_subset_inter_right U hB_sub)))
  by_cases htop : q = ⊤
  · subst htop
    rw [lpNorm_top]
    have hres_K : (volume.restrict K).restrict K = volume.restrict K :=
      Measure.restrict_restrict_of_subset Subset.rfl
    have hc_supp' : c ∈ ((volume.restrict K).restrict K).support := hres_K.symm ▸ hc_supp
    have hle := le_linfNorm_of_mem_support (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R))
      (μ := volume.restrict K) (p := Polynomial.X) hc_supp'
    have hc_norm : ‖Polynomial.X.eval c‖ = 3 * R / 4 := by
      simp [c, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · have hr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    rw [lpNorm_eq_lqNorm _ _ htop, lqNorm_def]
    have hK_cpt : IsCompact K := isCompact_closedBall 0 R
    have hK_top : (volume.restrict K) K ≠ ⊤ := by
      rw [Measure.restrict_apply hK_cpt.isClosed.measurableSet, inter_self]
      exact hK_cpt.measure_lt_top.ne
    have hB_vol_pos : 0 < volume B := Metric.measure_ball_pos volume c (by positivity)
    have hB_vol_top : volume B ≠ ⊤ :=
      ne_top_of_le_ne_top hK_cpt.measure_lt_top.ne (measure_mono hB_sub)
    have hB_real_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_vol_pos.ne' hB_vol_top
    have hint_K : IntegrableOn (fun z : ℂ ↦ ‖Polynomial.X.eval z‖ ^ q.toReal) K
        (volume.restrict K) :=
      integrableOn_norm_rpow_of_isCompact hK_cpt hK_top hr.le Polynomial.X
    have hmono1 : (R / 2) ^ q.toReal * (volume B).toReal ≤
        ∫ z in B, ‖Polynomial.X.eval z‖ ^ q.toReal ∂(volume.restrict K) := by
      have hres_B : (volume.restrict K).restrict B = volume.restrict B :=
        Measure.restrict_restrict_of_subset hB_sub
      have hconst_B : ∫ _ in B, (R / 2) ^ q.toReal ∂(volume.restrict K) =
          (R / 2) ^ q.toReal * (volume B).toReal := by
        change ∫ _, (R / 2) ^ q.toReal ∂((volume.restrict K).restrict B) = _
        rw [hres_B, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      rw [← hconst_B]
      refine setIntegral_mono_on (integrableOn_const (by
        rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hB_sub]
        exact hB_vol_top)) (hint_K.mono_set hB_sub) isOpen_ball.measurableSet fun z hz ↦ ?_
      simpa using Real.rpow_le_rpow (by positivity) (hB_norm z hz) hr.le
    have hmono2 : ∫ z in B, ‖Polynomial.X.eval z‖ ^ q.toReal ∂(volume.restrict K) ≤
        ∫ z in K, ‖Polynomial.X.eval z‖ ^ q.toReal ∂(volume.restrict K) :=
      setIntegral_mono_set hint_K (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hB_sub.eventuallySubset
    have hpos_int : 0 < ∫ z in K, ‖Polynomial.X.eval z‖ ^ q.toReal ∂(volume.restrict K) :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hB_real_pos)
        (hmono1.trans hmono2)
    exact (Real.rpow_pos_of_pos hpos_int _).ne'

/-- **Non-vacuity witness on a non-isotropic convex body.**
The compact convex diamond
$K = \{z \in \mathbb{C} : |\mathrm{Re}\,z| + 20\,|\mathrm{Im}\,z| \le 1\}$
has diameter $d(K) = 2$, positive width $0 < w(K) \le 1/10 < d(K)$, positive degree threshold
$0 < \mathrm{threshold}$, and simultaneously satisfies `theorem1`, `corollary1`, and `corollary2`
for every $0 < q \le \infty$ at $n = \lceil \mathrm{threshold} \rceil$. -/
theorem diamond_non_degenerate_witness {q : ℝ≥0∞} (hq : 0 < q) :
    let K : Set ℂ := {z : ℂ | |z.re| + 20 * |z.im| ≤ 1}
    let n : ℕ := Nat.ceil (theorem1Threshold q (diam K) (width K))
    IsCompact K ∧ Convex ℝ K ∧ (-1 : ℂ) ∈ K ∧ (1 : ℂ) ∈ K ∧
      diam K = 2 ∧ 0 < width K ∧ width K ≤ 1 / 10 ∧
      0 < theorem1Threshold q (diam K) (width K) ∧
      theorem1Threshold q (diam K) (width K) ≤ n ∧
      turanErodConst n q K ((μH[1] : Measure ℂ).restrict (frontier K)) ≤
        cor1Const q * (width K / diam K ^ 2) * n ∧
      turanErodConst n q K (volume.restrict K) ≤
        cor2Const q * (width K / diam K ^ 2) * n := by
  intro K n
  have hK_closed : IsClosed K :=
    isClosed_le (Complex.continuous_re.abs.add (continuous_const.mul Complex.continuous_im.abs))
      continuous_const
  have hK_bdd : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun z hz ↦ ?_⟩
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have hz' : |z.re| + 20 * |z.im| ≤ 1 := hz
    have him : 0 ≤ |z.im| := abs_nonneg z.im
    linarith
  have hK_cpt : IsCompact K := isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_conv : Convex ℝ K := fun u hu v hv a b ha hb hab ↦ by
    change |(a • u + b • v).re| + 20 * |(a • u + b • v).im| ≤ 1
    have hre : (a • u + b • v).re = a * u.re + b * v.re := by simp [Complex.real_smul]
    have him : (a • u + b • v).im = a * u.im + b * v.im := by simp [Complex.real_smul]
    have h1 : |a * u.re + b * v.re| ≤ a * |u.re| + b * |v.re| := by
      calc |a * u.re + b * v.re| ≤ |a * u.re| + |b * v.re| := abs_add_le _ _
        _ = a * |u.re| + b * |v.re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : |a * u.im + b * v.im| ≤ a * |u.im| + b * |v.im| := by
      calc |a * u.im + b * v.im| ≤ |a * u.im| + |b * v.im| := abs_add_le _ _
        _ = a * |u.im| + b * |v.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hu' : |u.re| + 20 * |u.im| ≤ 1 := hu
    have hv' : |v.re| + 20 * |v.im| ≤ 1 := hv
    rw [hre, him]
    nlinarith
  have hneg : (-1 : ℂ) ∈ K := by change |(-1 : ℂ).re| + 20 * |(-1 : ℂ).im| ≤ 1; norm_num
  have hpos : (1 : ℂ) ∈ K := by change |(1 : ℂ).re| + 20 * |(1 : ℂ).im| ≤ 1; norm_num
  have hdiam : diam K = 2 := by
    rw [diam_def]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) fun z hz w hw ↦ ?_) ?_
    · have hz' : |z.re| + 20 * |z.im| ≤ 1 := hz
      have hw' : |w.re| + 20 * |w.im| ≤ 1 := hw
      have h1 : dist z w ≤ |(z - w).re| + |(z - w).im| := by
        rw [dist_eq_norm]; exact Complex.norm_le_abs_re_add_abs_im (z - w)
      have h2 : |(z - w).re| ≤ |z.re| + |w.re| := by
        simpa [Complex.sub_re] using abs_sub z.re w.re
      have h3 : |(z - w).im| ≤ |z.im| + |w.im| := by
        simpa [Complex.sub_im] using abs_sub z.im w.im
      linarith [abs_nonneg z.im, abs_nonneg w.im]
    · have hdist : dist (-1 : ℂ) (1 : ℂ) = 2 := by
        rw [dist_eq_norm, show (-1 : ℂ) - 1 = (-2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]
      exact hdist ▸ Metric.dist_le_diam_of_mem hK_bdd hneg hpos
  have hw_pos : 0 < width K := by
    have hball_sub : Metric.closedBall (0 : ℂ) (1 / 21) ⊆ K := fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz
      have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      change |z.re| + 20 * |z.im| ≤ 1
      linarith
    have hw_ball : width (Metric.closedBall (0 : ℂ) (1 / 21)) = 2 / 21 := by
      rw [width_closedBall_complex (by norm_num)]; ring
    have hne_dir : (dirWidth K '' Set.Icc (-Real.pi) Real.pi).Nonempty :=
      ⟨dirWidth K 0, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩
    have hw_le : 2 / 21 ≤ width K := by
      rw [← hw_ball]
      conv_rhs => rw [width_def]
      refine le_csInf hne_dir ?_
      rintro _ ⟨γ, -, rfl⟩
      refine le_trans (width_le_dirWidth Metric.isBounded_closedBall γ) ?_
      obtain ⟨R₀, hR₀⟩ := hK_bdd.exists_norm_le
      let f : ℂ → ℝ := fun z ↦ (z * Complex.exp (Complex.I * γ)).re
      have hle : ∀ z ∈ K, |f z| ≤ R₀ := fun z hz ↦ (Complex.abs_re_le_norm _).trans <| by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR₀ z hz
      have hbddA : BddAbove (f '' K) :=
        ⟨R₀, fun _ ⟨z, hz, h⟩ ↦ h ▸ (le_abs_self _).trans (hle z hz)⟩
      have hbddB : BddBelow (f '' K) :=
        ⟨-R₀, fun _ ⟨z, hz, h⟩ ↦ h ▸ neg_le_of_abs_le (hle z hz)⟩
      have hne_ball : (f '' Metric.closedBall (0 : ℂ) (1 / 21)).Nonempty :=
        ⟨f 0, 0, mem_closedBall_self (by norm_num), rfl⟩
      rw [dirWidth_def, dirWidth_def]
      exact sub_le_sub (csSup_le_csSup hbddA hne_ball (image_mono hball_sub))
        (csInf_le_csInf hbddB hne_ball (image_mono hball_sub))
    linarith
  have hw_le : width K ≤ 1 / 10 := by
    have him_bound : ∀ z ∈ K, |z.im| ≤ 1 / 20 := fun z hz ↦ by
      have hz' : |z.re| + 20 * |z.im| ≤ 1 := hz
      linarith [abs_nonneg z.re]
    have hdir : dirWidth K (-Real.pi / 2) ≤ 1 / 10 := by
      have hexp : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
        rw [mul_comm, Complex.exp_ofReal_mul_I]; simp [neg_div]
      have hre_z : ∀ z : ℂ,
          (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re = z.im := fun z ↦ by
        rw [hexp]; simp
      let S : Set ℝ := (fun z : ℂ ↦
        (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re) '' K
      have hS_ne : S.Nonempty := ⟨_, 1, hpos, rfl⟩
      have hS_up : sSup S ≤ 1 / 20 := csSup_le hS_ne fun _ ⟨z, hz, hy⟩ ↦ by
        rw [← hy]
        change (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re ≤ 1 / 20
        rw [hre_z]; exact (le_abs_self _).trans (him_bound z hz)
      have hS_lo : -(1 / 20 : ℝ) ≤ sInf S := le_csInf hS_ne fun _ ⟨z, hz, hy⟩ ↦ by
        rw [← hy]
        change -(1 / 20 : ℝ) ≤ (z * Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ))).re
        rw [hre_z]; exact neg_le_of_abs_le (him_bound z hz)
      rw [dirWidth_def]
      change sSup S - sInf S ≤ 1 / 10
      linarith
    exact (width_le_dirWidth hK_bdd _).trans hdir
  have hthresh_pos : 0 < theorem1Threshold q (diam K) (width K) := by
    rw [theorem1Threshold_def, hdiam]
    have hlog : 0 < Real.log (2 / width K) :=
      Real.log_pos (by rw [one_lt_div hw_pos]; linarith)
    have hq_nn : 0 ≤ q⁻¹.toReal := ENNReal.toReal_nonneg
    positivity
  have hn_le : theorem1Threshold q (diam K) (width K) ≤ n := Nat.le_ceil _
  exact ⟨hK_cpt, hK_conv, hneg, hpos, hdiam, hw_pos, hw_le, hthresh_pos, hn_le,
    corollary1 hK_cpt hK_conv hw_pos hq hn_le, corollary2 hK_cpt hK_conv hw_pos hq hn_le⟩

/-- **Printed $w^2 / d$ scaling counterexample for boundary arc-length measure.**
For every $0 < q \le \infty$, there exists a radius $R > 0$ such that on the compact convex disk
$K = \overline{B}(0, R)$ all convex-domain and degree-threshold hypotheses hold at degree $n = 1$,
while the printed bound $C_q \frac{w^2}{d} n$ is strictly smaller than
$M_{1,q}(K, \mathcal{H}^1|_{\partial K})$. -/
theorem cor1_printed_scaling_counterexample {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧
      let K : Set ℂ := Metric.closedBall (0 : ℂ) R
      IsCompact K ∧ Convex ℝ K ∧ 0 < width K ∧ diam K = 2 * R ∧ width K = 2 * R ∧
        theorem1Threshold q (diam K) (width K) ≤ (1 : ℕ) ∧
        cor1Const q * (width K ^ 2 / diam K) * (1 : ℕ) <
          turanErodConst 1 q K ((μH[1] : Measure ℂ).restrict (frontier K)) := by
  let C : ℝ := max 1 (cor1Const q)
  have hC_ge : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  let R : ℝ := 1 / (4 * C)
  have hR_pos : 0 < R := by positivity
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  have hdiam : diam K = 2 * R := diam_closedBall_complex hR_pos.le
  have hw : width K = 2 * R := width_closedBall_complex hR_pos.le
  have hw_pos : 0 < width K := by rw [hw]; positivity
  have hthresh : theorem1Threshold q (diam K) (width K) ≤ (1 : ℕ) := by
    simp [theorem1Threshold_def, hdiam, hw, hR_pos.ne']
  have hfront_sub : frontier K ⊆ K := fun _ hz ↦ hK_cpt.isClosed.closure_eq ▸ hz.1
  have hnegR : (-R : ℂ) ∈ K := by
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hposR : (R : ℂ) ∈ K := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hbounds := arcLength_kSlice_bounds hK_cpt (convex_closedBall 0 R) hw_pos hnegR hposR
    (by rw [hdiam, dist_eq_norm, show (-R : ℂ) - R = ((-(2 * R) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)])
    (⟨by norm_num, by norm_num⟩ : ((1 / 2 : ℝ) ∈ Set.Ioo 0 1))
  have hμ_top : ((μH[1] : Measure ℂ).restrict (frontier K)) K ≠ ⊤ := by
    rw [Measure.restrict_apply hK_cpt.isClosed.measurableSet, Set.inter_eq_right.mpr hfront_sub]
    exact hbounds.2.1
  have hlow : 1 / (2 * R) ≤ turanErodConst 1 q K ((μH[1] : Measure ℂ).restrict (frontier K)) :=
    turanErodConst_one_closedBall_ge hR_pos hq hμ_top (closedBall_arcLength_X_ne_zero hR_pos hq)
  have h2R_eq : 2 * R = 1 / (2 * C) := by dsimp [R]; ring
  have hinv_eq : 1 / (2 * R) = 2 * C := by rw [h2R_eq, one_div_one_div]
  have hprinted : cor1Const q * (width K ^ 2 / diam K) * (1 : ℕ) ≤ 1 / 2 := by
    rw [hw, hdiam, Nat.cast_one, mul_one, show (2 * R) ^ 2 / (2 * R) = 2 * R by
      field_simp [hR_pos.ne'], h2R_eq]
    calc cor1Const q * (1 / (2 * C)) ≤ C * (1 / (2 * C)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  refine ⟨R, hR_pos, hK_cpt, convex_closedBall 0 R, hw_pos, hdiam, hw, hthresh, ?_⟩
  linarith

/-- **Printed $w^2 / d$ scaling counterexample for planar area measure.**
For every $0 < q \le \infty$, there exists a radius $R > 0$ such that on the compact convex disk
$K = \overline{B}(0, R)$ all convex-domain and degree-threshold hypotheses hold at degree $n = 1$,
while the printed bound $C_q^* \frac{w^2}{d} n$ is strictly smaller than
$M_{1,q}(K, \lambda|_K)$. -/
theorem cor2_printed_scaling_counterexample {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧
      let K : Set ℂ := Metric.closedBall (0 : ℂ) R
      IsCompact K ∧ Convex ℝ K ∧ 0 < width K ∧ diam K = 2 * R ∧ width K = 2 * R ∧
        theorem1Threshold q (diam K) (width K) ≤ (1 : ℕ) ∧
        cor2Const q * (width K ^ 2 / diam K) * (1 : ℕ) <
          turanErodConst 1 q K (volume.restrict K) := by
  let C : ℝ := max 1 (cor2Const q)
  have hC_ge : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  let R : ℝ := 1 / (4 * C)
  have hR_pos : 0 < R := by positivity
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  have hdiam : diam K = 2 * R := diam_closedBall_complex hR_pos.le
  have hw : width K = 2 * R := width_closedBall_complex hR_pos.le
  have hw_pos : 0 < width K := by rw [hw]; positivity
  have hthresh : theorem1Threshold q (diam K) (width K) ≤ (1 : ℕ) := by
    simp [theorem1Threshold_def, hdiam, hw, hR_pos.ne']
  have hμ_top : (volume.restrict K) K ≠ ⊤ := by
    rw [Measure.restrict_apply hK_cpt.isClosed.measurableSet, inter_self]
    exact hK_cpt.measure_lt_top.ne
  have hlow : 1 / (2 * R) ≤ turanErodConst 1 q K (volume.restrict K) :=
    turanErodConst_one_closedBall_ge hR_pos hq hμ_top (closedBall_area_X_ne_zero hR_pos hq)
  have h2R_eq : 2 * R = 1 / (2 * C) := by dsimp [R]; ring
  have hinv_eq : 1 / (2 * R) = 2 * C := by rw [h2R_eq, one_div_one_div]
  have hprinted : cor2Const q * (width K ^ 2 / diam K) * (1 : ℕ) ≤ 1 / 2 := by
    rw [hw, hdiam, Nat.cast_one, mul_one, show (2 * R) ^ 2 / (2 * R) = 2 * R by
      field_simp [hR_pos.ne'], h2R_eq]
    calc cor2Const q * (1 / (2 * C)) ≤ C * (1 / (2 * C)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  refine ⟨R, hR_pos, hK_cpt, convex_closedBall 0 R, hw_pos, hdiam, hw, hthresh, ?_⟩
  linarith

/-- The misprinted planar-area constant expression where the second radical contains
`4q + 10q + 4` instead of `4q^2 + 10q + 4` (with value `121` at `⊤`). -/
noncomputable def cor2ConstPrinted (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 121
  else
    let r := q.toReal
    121 * ((5 * r + 4 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) / (9 * r)) *
      (4 * r + 5 + 2 * Real.sqrt (4 * r + 10 * r + 4)) ^ (1 / r)

/-- Definitional unfolding of `cor2ConstPrinted`. -/
theorem cor2ConstPrinted_def (q : ℝ≥0∞) :
    cor2ConstPrinted q =
      if q = ⊤ then 121
      else
        let r := q.toReal
        121 * ((5 * r + 4 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) / (9 * r)) *
          (4 * r + 5 + 2 * Real.sqrt (4 * r + 10 * r + 4)) ^ (1 / r) := by rfl

/-- **Strict gap for the misprinted planar-area constant.**
For all finite exponents $r > 1$, the printed formula `cor2ConstPrinted` is strictly smaller than
the true optimized constant `cor2Const`. -/
theorem cor2ConstPrinted_lt_cor2Const {r : ℝ} (hr : 1 < r) :
    cor2ConstPrinted (ENNReal.ofReal r) < cor2Const (ENNReal.ofReal r) := by
  have hr0 : 0 < r := by linarith
  simp only [cor2ConstPrinted_def, ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal hr0.le, cor2Const_ofReal hr0]
  have hpref : 0 < 121 * ((5 * r + 4 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4)) / (9 * r)) := by
    have hQ : 0 ≤ Real.sqrt (4 * r ^ 2 + 10 * r + 4) := Real.sqrt_nonneg _
    positivity
  refine mul_lt_mul_of_pos_left ?_ hpref
  have hsqrt_lt : Real.sqrt (4 * r + 10 * r + 4) < Real.sqrt (4 * r ^ 2 + 10 * r + 4) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith
  have hbase_lt : 4 * r + 5 + 2 * Real.sqrt (4 * r + 10 * r + 4) <
      4 * r + 5 + 2 * Real.sqrt (4 * r ^ 2 + 10 * r + 4) := by linarith
  have hbase_nn : 0 ≤ 4 * r + 5 + 2 * Real.sqrt (4 * r + 10 * r + 4) := by
    have := Real.sqrt_nonneg (4 * r + 10 * r + 4); positivity
  exact Real.rpow_lt_rpow hbase_nn hbase_lt (one_div_pos.mpr hr0)

/-- At $q = 2$, `cor2ConstPrinted (ENNReal.ofReal 2)` is strictly smaller than
`theorem1Const (ENNReal.ofReal 2) δ (δ / 4)` for every $\delta \in (0, 1)$, proving that
`cor2ConstPrinted (ENNReal.ofReal 2)` cannot be obtained from `theorem1Const` via any choice of
$\delta \in (0, 1)$. -/
theorem cor2ConstPrinted_two_lt_theorem1Const {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    cor2ConstPrinted (ENNReal.ofReal 2) < theorem1Const (ENNReal.ofReal 2) δ (δ / 4) := by
  have hlt := cor2ConstPrinted_lt_cor2Const (by norm_num : (1 : ℝ) < 2)
  refine hlt.trans_le ?_
  let δ₁ : ℝ := 2 / (2 : ℝ) * (Real.sqrt (4 * (2 : ℝ) ^ 2 + 10 * 2 + 4) - 2 * 2 - 2)
  have hδ₁_eq : δ₁ = Real.sqrt 40 - 6 := by
    dsimp [δ₁]; norm_num; ring
  have hopt : cor2Const (ENNReal.ofReal 2) = theorem1Const (ENNReal.ofReal 2) δ₁ (δ₁ / 4) :=
    (theorem1Const_cor2_opt (by norm_num : (0 : ℝ) < 2)).symm
  rw [hopt]
  have hδ₁_mem : δ₁ ∈ Set.Ioo (0 : ℝ) 1 := cor2_opt_delta_mem (by norm_num : (0 : ℝ) < 2)
  have hδ₁_lt_half : δ₁ < 1 / 2 := by
    rw [hδ₁_eq]
    have h40 : Real.sqrt 40 < 13 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsq_root : δ₁ ^ 2 + 12 * δ₁ - 4 = 0 := by
    rw [hδ₁_eq]
    have h40 : Real.sqrt 40 ^ 2 = 40 := Real.sq_sqrt (by norm_num)
    linear_combination h40
  have hpoly_diff : (δ + 8) * δ₁ * (1 - δ₁) ^ 2 - (δ₁ + 8) * δ * (1 - δ) ^ 2 =
      (δ₁ + 8) * (2 * (1 - δ₁) - δ) * (δ - δ₁) ^ 2 +
        2 * (1 - δ₁) * (δ - δ₁) * (δ₁ ^ 2 + 12 * δ₁ - 4) := by
    ring
  have hzero : 2 * (1 - δ₁) * (δ - δ₁) * (δ₁ ^ 2 + 12 * δ₁ - 4) = 0 := by
    rw [hsq_root, mul_zero]
  have hpoly_nonneg : (δ₁ + 8) * δ * (1 - δ) ^ 2 ≤ (δ + 8) * δ₁ * (1 - δ₁) ^ 2 := by
    have hpos1 : 0 < δ₁ + 8 := by linarith [hδ₁_mem.1]
    have hpos2 : 0 < 2 * (1 - δ₁) - δ := by linarith [hδ.2, hδ₁_lt_half]
    have hmain : 0 ≤ (δ₁ + 8) * (2 * (1 - δ₁) - δ) * (δ - δ₁) ^ 2 := by positivity
    linarith [hpoly_diff, hzero]
  have hfrac_le : (δ₁ + 8) / (δ₁ * (1 - δ₁) ^ 2) ≤ (δ + 8) / (δ * (1 - δ) ^ 2) := by
    have hden1 : 0 < δ₁ * (1 - δ₁) ^ 2 :=
      mul_pos hδ₁_mem.1 (sq_pos_of_ne_zero (sub_pos.mpr hδ₁_mem.2).ne')
    have hden2 : 0 < δ * (1 - δ) ^ 2 :=
      mul_pos hδ.1 (sq_pos_of_ne_zero (sub_pos.mpr hδ.2).ne')
    rw [div_le_div_iff₀ hden1 hden2]
    linarith
  have hrepr : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      theorem1Const (ENNReal.ofReal 2) x (x / 4) =
        121 * Real.sqrt ((x + 8) / (x * (1 - x) ^ 2)) := fun x hx ↦ by
    rw [theorem1Const_ofReal (by norm_num), ← Real.sqrt_eq_rpow]
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hdiv : 1 + 2 / (x / 4) = (x + 8) / x := by field_simp [hx.1.ne']; ring
    rw [hdiv, div_eq_mul_one_div (x + 8) (x * (1 - x) ^ 2),
      show (x + 8) * (1 / (x * (1 - x) ^ 2)) = ((x + 8) / x) * (1 / (1 - x) ^ 2) by
        field_simp [hx.1.ne', h1x.ne'],
      Real.sqrt_mul (div_nonneg (by linarith [hx.1]) hx.1.le),
      show Real.sqrt (1 / (1 - x) ^ 2) = 1 / (1 - x) by
        rw [one_div, Real.sqrt_inv, Real.sqrt_sq h1x.le, ← one_div]]
    ring
  rw [hrepr δ₁ hδ₁_mem, hrepr δ hδ]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrac_le) (by norm_num)

/-- **Normalized-width counterexample on the closed unit disk.**
The closed unit disk $K = \overline{B}(0, 1)$ is compact, convex, contains $\pm 1$, and has
diameter $d(K) = 2$, yet $w(K) = 2 > 1$ and $4(1 + w(K)) = 12 > 8$. -/
theorem normalized_width_gt_one_counterexample :
    let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
    IsCompact K ∧ Convex ℝ K ∧ (-1 : ℂ) ∈ K ∧ (1 : ℂ) ∈ K ∧
      diam K = 2 ∧ 1 < width K ∧ 8 < 4 * (1 + width K) := by
  intro K
  have hdiam : diam K = 2 := by simpa using diam_closedBall_complex (zero_le_one : (0 : ℝ) ≤ 1)
  have hw : width K = 2 := by simpa using width_closedBall_complex (zero_le_one : (0 : ℝ) ≤ 1)
  exact ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    by rw [mem_closedBall_zero_iff, norm_neg, norm_one],
    by rw [mem_closedBall_zero_iff, norm_one],
    hdiam, by linarith, by linarith⟩

private lemma diamond_strip_ball_subset {w : ℝ} (hw_pos : 0 < w) (hw_le : w ≤ 1 / 10) :
    let K : Set ℂ := {z : ℂ | |z.re| + 20 * |z.im| ≤ 1}
    let S : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (-3 * w / 4) (-w / 4)}
    let c : ℂ := ((-w / 2 : ℝ) : ℂ)
    let r : ℝ := min (w / 8) (1 / 100)
    0 < r ∧ Metric.ball c r ⊆ S := by
  intro K S c r
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  refine ⟨hr_pos, fun z hz ↦ ?_⟩
  have hzc : ‖z - c‖ < r := mem_ball_iff_norm.mp hz
  have hre_diff : |z.re - (-w / 2)| < w / 8 := by
    calc |z.re - (-w / 2)| = |(z - c).re| := by simp [c]
      _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      _ < r := hzc
      _ ≤ w / 8 := min_le_left _ _
  have him : |z.im| < 1 / 100 := by
    calc |z.im| = |(z - c).im| := by simp [c]
      _ ≤ ‖z - c‖ := Complex.abs_im_le_norm _
      _ < r := hzc
      _ ≤ 1 / 100 := min_le_right _ _
  obtain ⟨hre1, hre2⟩ := abs_lt.mp hre_diff
  have hz_re_lo : -3 * w / 4 ≤ z.re := by linarith
  have hz_re_hi : z.re ≤ -w / 4 := by linarith
  have hre_abs : |z.re| ≤ 1 / 10 := by rw [abs_le]; constructor <;> linarith
  have hzK : z ∈ K := by change |z.re| + 20 * |z.im| ≤ 1; linarith
  exact ⟨hzK, hz_re_lo, hz_re_hi⟩

/-- **Strip-endpoint formula counterexample on a thin convex diamond.**
On the compact convex diamond
$K = \{z \in \mathbb{C} : |\mathrm{Re}\,z| + 20\,|\mathrm{Im}\,z| \le 1\}$
of width $w = w(K) \in [2/21, 1/10]$ and diameter $d(K) = 2$, with $\delta = \theta = 1/2$ and
non-atomic Borel measure $\mu = \lambda|_{S}$ supported on
$S = \{z \in K : \mathrm{Re}\,z \in [-3w/4, -w/4]\}$, all strip-selection hypotheses and the
standing non-two-point support condition hold, the unique maximizing strip index is
$\ell_0 = 0 \le 0$, and the printed endpoint formula
$A_{\mathrm{printed}} = w + \max(-\ell_0 w, -\delta) = w$ yields
$Q^* = \{z \in K : 0 \le \mathrm{Re}\,z \le w\}$, which fails both $Q_{\ell_0} \subseteq Q^*$ and
$\mu(Q^*) \ge \frac{w}{2}\theta\,\mu(K)$. -/
theorem lemma2_printed_formula_counterexample :
    let K : Set ℂ := {z : ℂ | |z.re| + 20 * |z.im| ≤ 1}
    let w : ℝ := width K
    let δ : ℝ := 1 / 2
    let θ : ℝ := 1 / 2
    let S : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (-3 * w / 4) (-w / 4)}
    let μ : Measure ℂ := volume.restrict S
    let L : ℕ := Nat.ceil (δ / w)
    let Q : ℤ → Set ℂ := fun ℓ ↦
      {z ∈ K | z.re ∈ Set.Icc (((ℓ : ℝ) - 1) * w) ((ℓ : ℝ) * w) ∩ Set.Icc (-δ) δ}
    IsCompact K ∧ Convex ℝ K ∧ (-1 : ℂ) ∈ K ∧ (1 : ℂ) ∈ K ∧ diam K = 2 ∧
      0 < w ∧ w + δ < 1 ∧ 0 < μ K ∧ μ K ≠ ⊤ ∧
      0 < μ (K \ {(-1 : ℂ), (1 : ℂ)}) ∧
      ENNReal.ofReal θ * μ K ≤ μ (kSlice K (-1) 1 δ) ∧
      ∀ ℓ₀ ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
        (∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ), μ (Q ℓ) ≤ μ (Q ℓ₀)) →
        ℓ₀ = 0 ∧
        let A := w + max (-(ℓ₀ : ℝ) * w) (-δ)
        let Qstar := {z ∈ K | z.re ∈ Set.Icc (A - w) A}
        ¬ (Q ℓ₀ ⊆ Qstar) ∧ (μ Qstar).toReal < w / 2 * θ * (μ K).toReal := by
  intro K w δ θ S μ L Q
  obtain ⟨hK_cpt, hK_conv, hneg, hpos, hdiam, hw_pos, hw_le, _, _, _, _⟩ :=
    diamond_non_degenerate_witness (show (0 : ℝ≥0∞) < ⊤ by simp)
  have hwδ : w + δ < 1 := by dsimp [w, δ]; linarith
  have hS_sub_K : S ⊆ K := fun _ hz ↦ hz.1
  have hS_sub_slice : S ⊆ kSlice K (-1) 1 δ := fun z hz ↦ by
    rw [kSlice_neg_one_one]
    have hz_re := hz.2
    have hlo : -δ ≤ z.re := by dsimp [δ] at *; linarith [hz_re.1]
    have hhi : z.re ≤ δ := by dsimp [δ] at *; linarith [hz_re.2, hw_pos]
    exact ⟨hz.1, hlo, hhi⟩
  have hS_sub_K_diff : S ⊆ K \ {(-1 : ℂ), (1 : ℂ)} := fun z hz ↦ by
    refine ⟨hz.1, fun hmem ↦ ?_⟩
    have hz_re := hz.2
    rcases hmem with rfl | rfl
    · simp only [Complex.neg_re, Complex.one_re, Set.mem_Icc] at hz_re; linarith
    · simp only [Complex.one_re, Set.mem_Icc] at hz_re; linarith
  have hS_sub_Q0 : S ⊆ Q 0 := fun z hz ↦ by
    have hz_re := hz.2
    have hz_slice := hS_sub_slice hz
    rw [kSlice_neg_one_one] at hz_slice
    refine ⟨hz.1, ⟨?_, ?_⟩, hz_slice.2⟩
    · simp only [Int.cast_zero, zero_sub, neg_one_mul]; linarith [hz_re.1]
    · simp only [Int.cast_zero, zero_mul]; linarith [hz_re.2, hw_pos]
  let c : ℂ := ((-w / 2 : ℝ) : ℂ)
  let r : ℝ := min (w / 8) (1 / 100)
  obtain ⟨hr_pos, hball_sub_S⟩ := diamond_strip_ball_subset hw_pos hw_le
  have hS_vol_pos : 0 < volume S :=
    (Metric.measure_ball_pos volume c hr_pos).trans_le (measure_mono hball_sub_S)
  have hS_vol_top : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top hK_cpt.measure_lt_top.ne (measure_mono hS_sub_K)
  have hμK_eq : μ K = volume S := by
    rw [Measure.restrict_apply hK_cpt.isClosed.measurableSet, Set.inter_eq_right.mpr hS_sub_K]
  have hμ_slice_eq : μ (kSlice K (-1) 1 δ) = volume S := by
    have hk_meas : MeasurableSet (kSlice K (-1) 1 δ) := by
      rw [kSlice_neg_one_one]
      exact (hK_cpt.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet
    rw [Measure.restrict_apply hk_meas, Set.inter_eq_right.mpr hS_sub_slice]
  have hμ_diff_eq : μ (K \ {(-1 : ℂ), (1 : ℂ)}) = volume S := by
    have hdiff_meas : MeasurableSet (K \ {(-1 : ℂ), (1 : ℂ)}) :=
      hK_cpt.isClosed.measurableSet.diff
        (IsClosed.measurableSet (isClosed_singleton.union isClosed_singleton))
    rw [Measure.restrict_apply hdiff_meas, Set.inter_eq_right.mpr hS_sub_K_diff]
  have hslice_le : ENNReal.ofReal θ * μ K ≤ μ (kSlice K (-1) 1 δ) := by
    rw [hμK_eq, hμ_slice_eq]
    calc ENNReal.ofReal θ * volume S ≤ 1 * volume S :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr (by dsimp [θ]; norm_num)) bot_le
      _ = volume S := one_mul _
  have hc_mem_S : c ∈ S := hball_sub_S (mem_ball_self hr_pos)
  have hQ0_eq : μ (Q 0) = volume S := by
    have hQ0_meas : MeasurableSet (Q 0) :=
      (hK_cpt.isClosed.inter ((isClosed_Icc.inter isClosed_Icc).preimage
        Complex.continuous_re)).measurableSet
    rw [Measure.restrict_apply hQ0_meas, Set.inter_eq_right.mpr hS_sub_Q0]
  have hQ_zero_of_ne : ∀ ℓ : ℤ, ℓ ≠ 0 → μ (Q ℓ) = 0 := fun ℓ hℓ ↦ by
    have hdisj : Disjoint (Q ℓ) S := Set.disjoint_left.mpr fun z hzQ hzS ↦ by
      have hz_range : z.re ∈ Set.Icc (((ℓ : ℝ) - 1) * w) ((ℓ : ℝ) * w) := hzQ.2.1
      have hz_s : z.re ∈ Set.Icc (-3 * w / 4) (-w / 4) := hzS.2
      rcases lt_or_gt_of_ne hℓ with hlt | hgt
      · have hle_neg1 : (ℓ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have h1 : (ℓ : ℝ) * w ≤ -w := by nlinarith
        linarith [hz_range.2, hz_s.1]
      · have hge_one : (1 : ℝ) ≤ ℓ := by exact_mod_cast hgt
        have h1 : 0 ≤ ((ℓ : ℝ) - 1) * w := by nlinarith
        linarith [hz_range.1, hz_s.2]
    have hQ_meas : MeasurableSet (Q ℓ) :=
      (hK_cpt.isClosed.inter ((isClosed_Icc.inter isClosed_Icc).preimage
        Complex.continuous_re)).measurableSet
    rw [Measure.restrict_apply hQ_meas, hdisj.inter_eq, measure_empty]
  refine ⟨hK_cpt, hK_conv, hneg, hpos, hdiam, hw_pos, hwδ, hμK_eq ▸ hS_vol_pos,
    hμK_eq ▸ hS_vol_top, hμ_diff_eq ▸ hS_vol_pos, hslice_le, fun ℓ₀ hℓ₀ hmax ↦ ?_⟩
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (div_pos (by dsimp [δ]; norm_num) hw_pos)
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hℓ₀_eq : ℓ₀ = 0 := by
    by_contra hne
    have hle := hmax 0 h0_mem
    rw [hQ0_eq, hQ_zero_of_ne ℓ₀ hne] at hle
    exact (not_le_of_gt hS_vol_pos) hle
  refine ⟨hℓ₀_eq, ?_, ?_⟩
  · intro hsub
    have hc_Q0 : c ∈ Q ℓ₀ := hℓ₀_eq ▸ hS_sub_Q0 hc_mem_S
    have hc_Qstar := hsub hc_Q0
    have hA_eq : w + max (-(ℓ₀ : ℝ) * w) (-δ) = w := by simp [hℓ₀_eq, δ]
    have hre_ge : 0 ≤ c.re := by
      have h1 := hc_Qstar.2.1
      rw [hA_eq, sub_self] at h1
      exact h1
    have hc_re : c.re = -w / 2 := by simp [c]
    linarith
  · have hA_eq : w + max (-(ℓ₀ : ℝ) * w) (-δ) = w := by simp [hℓ₀_eq, δ]
    have hdisj : Disjoint {z ∈ K | z.re ∈ Set.Icc (w + max (-(ℓ₀ : ℝ) * w) (-δ) - w)
        (w + max (-(ℓ₀ : ℝ) * w) (-δ))} S := by
      rw [hA_eq, sub_self]
      exact Set.disjoint_left.mpr fun z hzQ hzS ↦ by linarith [hzQ.2.1, hzS.2.2]
    have hQstar_meas : MeasurableSet {z ∈ K | z.re ∈
        Set.Icc (w + max (-(ℓ₀ : ℝ) * w) (-δ) - w) (w + max (-(ℓ₀ : ℝ) * w) (-δ))} :=
      (hK_cpt.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet
    have hμ_zero : μ {z ∈ K | z.re ∈
        Set.Icc (w + max (-(ℓ₀ : ℝ) * w) (-δ) - w) (w + max (-(ℓ₀ : ℝ) * w) (-δ))} = 0 := by
      rw [Measure.restrict_apply hQstar_meas, hdisj.inter_eq, measure_empty]
    rw [hμ_zero, ENNReal.toReal_zero, hμK_eq]
    have hreal_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_vol_pos.ne' hS_vol_top
    have hθ_pos : 0 < θ := by dsimp [θ]; norm_num
    positivity

end Papers.arxiv_2306_14315
