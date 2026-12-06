module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Low-Order Regularization Scale Functions and Asymptotic Preparations

Formalization of the elementary scale functions and asymptotic estimates used for low-order
(logarithmic) source conditions in variational regularization (`arXiv:2305.00232v1`, Section 7.3):

* $\phi(t) = (\log (1 / t))^{-1}$ (`Papers.arxiv_2305_00232.lowOrderPhi`) on $(0, 1)$,
* $\chi_{1, q}(t) = t^q (\log (1 / t))^{-1}$ (`Papers.arxiv_2305_00232.lowOrderChiPos`) for
  $q \ge 0$ and its inverse $\chi_{1, q}^{-1}(s)$ (`Papers.arxiv_2305_00232.lowOrderChiPosInv`)
  on $(0, \infty)$ for $q > 0$,
* $\chi_{-1, q}(t) = t^q \log (1 / t)$ (`Papers.arxiv_2305_00232.lowOrderChiNeg`) for $q > 0$.

## Main declarations

* `Papers.arxiv_2305_00232.lowOrderPhi`, `Papers.arxiv_2305_00232.lowOrderPhi_def`,
  `Papers.arxiv_2305_00232.lowOrderChiPos`, `Papers.arxiv_2305_00232.lowOrderChiPos_def`,
  `Papers.arxiv_2305_00232.lowOrderChiNeg`, `Papers.arxiv_2305_00232.lowOrderChiNeg_def`,
  `Papers.arxiv_2305_00232.lowOrderChiPosInv`, `Papers.arxiv_2305_00232.lowOrderChiPosInv_def`,
  `Papers.arxiv_2305_00232.lowOrderChiPosInv_spec`:
  definitions, `_def`/`_spec` equations, boundary evaluations, positivity, inversion identities
  (`lowOrderChiPos_lowOrderChiPosInv`, `lowOrderChiPosInv_lowOrderChiPos`,
  `lowOrderChiPosInv_eq_iff`, `lowOrderChiPosInv_le_iff`, `le_lowOrderChiPosInv_iff`), and
  strict monotonicity.
* `Papers.arxiv_2305_00232.strictMonoOn_lowOrderChiPos`,
  `Papers.arxiv_2305_00232.tendsto_lowOrderChiPos_zero`,
  `Papers.arxiv_2305_00232.tendsto_lowOrderChiPos_one`,
  `Papers.arxiv_2305_00232.strictMonoOn_lowOrderPhi`,
  `Papers.arxiv_2305_00232.tendsto_lowOrderPhi_zero`: item (a) monotonicity and boundary limits.
* `Papers.arxiv_2305_00232.strictMonoOn_lowOrderChiNeg`,
  `Papers.arxiv_2305_00232.tendsto_lowOrderChiNeg_zero`,
  `Papers.arxiv_2305_00232.antitoneOn_lowOrderPhi_mul_rpow_neg`: item (b) monotonicity of
  $\chi_{-1, q}$ and antitonicity of $t \mapsto \phi(t) t^{-q}$ on $(0, e^{-1/q}]$.
* `Papers.arxiv_2305_00232.tendsto_lowOrderChiPosInv_div`,
  `Papers.arxiv_2305_00232.exists_bounds_lowOrderChiPosInv`: item (c) asymptotic equivalence and
  uniform two-sided comparability for $\chi_{1, q}^{-1}(s)$.
* `Papers.arxiv_2305_00232.tendsto_lowOrderPhi_comp_lowOrderChiPos_div`,
  `Papers.arxiv_2305_00232.tendsto_lowOrderPhi_comp_lowOrderChiNeg_div`,
  `Papers.arxiv_2305_00232.not_tendsto_lowOrderPhi_comp_lowOrderChiPos_div_mul`,
  `Papers.arxiv_2305_00232.not_tendsto_lowOrderPhi_comp_lowOrderChiNeg_div_mul`,
  `Papers.arxiv_2305_00232.exists_lowOrderPhi_comp_lowOrderChiPos_rpow_le`,
  `Papers.arxiv_2305_00232.exists_lowOrderPhi_comp_lowOrderChiNeg_rpow_le`,
  `Papers.arxiv_2305_00232.exists_lowOrderPhi_comp_mul_lowOrderChiPos_rpow_le`,
  `Papers.arxiv_2305_00232.exists_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_le`: item (d)
  composed logarithmic asymptotics, counterexamples at $q = 2$ to the literal prefactor $q$, and
  power-rescaled upper bounds.
* `Papers.arxiv_2305_00232.tendsto_lowOrderPhi_mul_div`,
  `Papers.arxiv_2305_00232.exists_bounds_lowOrderPhi_mul`: item (e) multiplicative invariance
  $\phi(c_2 t) \sim \phi(t)$ and two-sided comparability on $(0, t_2]$.

## Source correspondence

`HKP_arxiv.tex` (`arXiv:2305.00232v1`, Section 7.3):

* Eqs. (26)--(27) (`HKP_arxiv.tex:1160-1166`) — `lowOrderPhi`, `lowOrderChiPos`,
  `lowOrderChiNeg`.
* Section 7.3, item (a) (`HKP_arxiv.tex:1178-1180`) — `strictMonoOn_lowOrderChiPos`,
  `tendsto_lowOrderChiPos_zero`, `tendsto_lowOrderChiPos_one`, `strictMonoOn_lowOrderPhi`,
  `tendsto_lowOrderPhi_zero`.
* Section 7.3, item (b) (`HKP_arxiv.tex:1183-1186`) — `strictMonoOn_lowOrderChiNeg`,
  `tendsto_lowOrderChiNeg_zero`, `antitoneOn_lowOrderPhi_mul_rpow_neg`.
* Section 7.3, item (c) (`HKP_arxiv.tex:1189-1206`) — `lowOrderChiPosInv`, `lowOrderChiPosInv_spec`,
  `tendsto_lowOrderChiPosInv_div`, `exists_bounds_lowOrderChiPosInv`.
* Section 7.3, item (d) (`HKP_arxiv.tex:1209-1220`) — `tendsto_lowOrderPhi_comp_lowOrderChiPos_div`,
  `tendsto_lowOrderPhi_comp_lowOrderChiNeg_div`,
  `not_tendsto_lowOrderPhi_comp_lowOrderChiPos_div_mul`,
  `not_tendsto_lowOrderPhi_comp_lowOrderChiNeg_div_mul`,
  `exists_lowOrderPhi_comp_lowOrderChiPos_rpow_le`,
  `exists_lowOrderPhi_comp_lowOrderChiNeg_rpow_le`,
  `exists_lowOrderPhi_comp_mul_lowOrderChiPos_rpow_le`,
  `exists_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_le`.
* Section 7.3, item (e) (`HKP_arxiv.tex:1225-1237`) — `tendsto_lowOrderPhi_mul_div`,
  `exists_bounds_lowOrderPhi_mul`.

## Formalization Notes

* Item (d) (`arXiv:2305.00232v1`, line 1211) writes $\phi(\chi_{\pm 1, q}(t)) \sim q \phi(t)$ as
  $t \to 0$; for $q > 0$, the asymptotic limit as $t \to 0^+$ is
  $\phi(\chi_{\pm 1, q}(t)) \sim q^{-1} \phi(t)$, proved in
  `tendsto_lowOrderPhi_comp_lowOrderChiPos_div` and `tendsto_lowOrderPhi_comp_lowOrderChiNeg_div`
  (for $q = 2$, the ratio divided by $q \phi(t)$ converges to $1/4 \ne 1$, as shown in
  `not_tendsto_lowOrderPhi_comp_lowOrderChiPos_div_mul` and
  `not_tendsto_lowOrderPhi_comp_lowOrderChiNeg_div_mul`). The subsequent power bound
  $\phi(\chi_{\pm 1, q}(t)^e) \le c_1 \phi(t)$ holds as stated, with $(q e)^{-1}$ asymptotics.
-/

public section
noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_00232

/-! ### 1. Definitions of `lowOrderPhi`, `lowOrderChiPos`, and `lowOrderChiNeg` -/

section Definitions

/-- The logarithmic scale function `φ(t) = (log (1 / t))⁻¹` on `(0, 1)` (totalized outside
`(0, 1)` via `Real.log` and division by zero). -/
def lowOrderPhi (t : ℝ) : ℝ :=
  (Real.log (1 / t))⁻¹

/-- Definitional unfolding of `lowOrderPhi`. -/
theorem lowOrderPhi_def (t : ℝ) : lowOrderPhi t = (Real.log (1 / t))⁻¹ := by
  rw [lowOrderPhi]

/-- Alternative expression `lowOrderPhi t = (-Real.log t)⁻¹`. -/
theorem lowOrderPhi_eq_neg_log_inv (t : ℝ) : lowOrderPhi t = (-Real.log t)⁻¹ := by
  rw [lowOrderPhi_def, one_div, Real.log_inv]

/-- Value of `lowOrderPhi` at `0`. -/
@[simp, grind =]
theorem lowOrderPhi_zero : lowOrderPhi 0 = 0 := by
  simp [lowOrderPhi_def]

/-- Value of `lowOrderPhi` at `1`. -/
@[simp, grind =]
theorem lowOrderPhi_one : lowOrderPhi 1 = 0 := by
  simp [lowOrderPhi_def]

/-- Positivity of `lowOrderPhi` on `(0, 1)`. -/
theorem lowOrderPhi_pos {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) : 0 < lowOrderPhi t := by
  rw [lowOrderPhi_def, inv_pos]
  exact Real.log_pos (one_lt_one_div ht₀ ht₁)

/-- Nonnegativity of `lowOrderPhi` on `[0, 1)`. -/
theorem lowOrderPhi_nonneg {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) : 0 ≤ lowOrderPhi t := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht
  · simp
  · exact (lowOrderPhi_pos ht ht₁).le

/-- The positive-logarithmic-power scale function `χ_{1, q}(t) = t ^ q * (log (1 / t))⁻¹`. -/
def lowOrderChiPos (q t : ℝ) : ℝ :=
  t ^ q * (Real.log (1 / t))⁻¹

/-- Definitional unfolding of `lowOrderChiPos`. -/
theorem lowOrderChiPos_def (q t : ℝ) : lowOrderChiPos q t = t ^ q * (Real.log (1 / t))⁻¹ := by
  rw [lowOrderChiPos]

/-- Representation `lowOrderChiPos q t = t ^ q * lowOrderPhi t`. -/
theorem lowOrderChiPos_eq_rpow_mul_lowOrderPhi (q t : ℝ) :
    lowOrderChiPos q t = t ^ q * lowOrderPhi t := by
  rw [lowOrderChiPos_def, lowOrderPhi_def]

/-- When `q = 0`, `lowOrderChiPos 0 t` agrees with `lowOrderPhi t`. -/
@[simp, grind =]
theorem lowOrderChiPos_zero_left (t : ℝ) : lowOrderChiPos 0 t = lowOrderPhi t := by
  simp [lowOrderChiPos_def, lowOrderPhi_def]

/-- Value of `lowOrderChiPos q` at `0`. -/
@[simp, grind =]
theorem lowOrderChiPos_zero_right (q : ℝ) : lowOrderChiPos q 0 = 0 := by
  simp [lowOrderChiPos_def]

/-- Value of `lowOrderChiPos q` at `1`. -/
@[simp, grind =]
theorem lowOrderChiPos_one_right (q : ℝ) : lowOrderChiPos q 1 = 0 := by
  simp [lowOrderChiPos_def]

/-- Positivity of `lowOrderChiPos q` on `(0, 1)` for every real exponent `q`. -/
theorem lowOrderChiPos_pos {q t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) : 0 < lowOrderChiPos q t := by
  rw [lowOrderChiPos_eq_rpow_mul_lowOrderPhi]
  exact mul_pos (Real.rpow_pos_of_pos ht₀ q) (lowOrderPhi_pos ht₀ ht₁)

/-- The negative-logarithmic-power scale function `χ_{-1, q}(t) = t ^ q * log (1 / t)`. -/
def lowOrderChiNeg (q t : ℝ) : ℝ :=
  t ^ q * Real.log (1 / t)

/-- Definitional unfolding of `lowOrderChiNeg`. -/
theorem lowOrderChiNeg_def (q t : ℝ) : lowOrderChiNeg q t = t ^ q * Real.log (1 / t) := by
  rw [lowOrderChiNeg]

/-- Alternative expression `lowOrderChiNeg q t = -(t ^ q * Real.log t)`. -/
theorem lowOrderChiNeg_eq_neg_rpow_mul_log (q t : ℝ) :
    lowOrderChiNeg q t = -(t ^ q * Real.log t) := by
  rw [lowOrderChiNeg_def, one_div, Real.log_inv, mul_neg]

/-- Representation `lowOrderChiNeg q t = t ^ q / lowOrderPhi t`. -/
theorem lowOrderChiNeg_eq_rpow_div_lowOrderPhi (q t : ℝ) :
    lowOrderChiNeg q t = t ^ q / lowOrderPhi t := by
  rw [lowOrderChiNeg_def, lowOrderPhi_def, div_inv_eq_mul]

/-- Value of `lowOrderChiNeg q` at `0`. -/
@[simp, grind =]
theorem lowOrderChiNeg_zero_right (q : ℝ) : lowOrderChiNeg q 0 = 0 := by
  simp [lowOrderChiNeg_def]

/-- Value of `lowOrderChiNeg q` at `1`. -/
@[simp, grind =]
theorem lowOrderChiNeg_one_right (q : ℝ) : lowOrderChiNeg q 1 = 0 := by
  simp [lowOrderChiNeg_def]

/-- Positivity of `lowOrderChiNeg q` on `(0, 1)` for every real exponent `q`. -/
theorem lowOrderChiNeg_pos {q t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) : 0 < lowOrderChiNeg q t := by
  rw [lowOrderChiNeg_def]
  exact mul_pos (Real.rpow_pos_of_pos ht₀ q) (Real.log_pos (one_lt_one_div ht₀ ht₁))

/-- Reciprocal identity `lowOrderPhi t * t ^ (-q) = (lowOrderChiNeg q t)⁻¹` for `t > 0`. -/
theorem lowOrderPhi_mul_rpow_neg_eq_inv_lowOrderChiNeg {q t : ℝ} (ht : 0 < t) :
    lowOrderPhi t * t ^ (-q) = (lowOrderChiNeg q t)⁻¹ := by
  rw [lowOrderPhi_def, lowOrderChiNeg_def, Real.rpow_neg ht.le, mul_inv, mul_comm]

end Definitions

/-! ### 2. Item (a): Monotonicity, continuity, and limits of `lowOrderChiPos` and `lowOrderPhi` -/

section ItemA

/-- Continuity of `lowOrderPhi` on `(0, 1)`. -/
theorem continuousOn_lowOrderPhi : ContinuousOn lowOrderPhi (Ioo 0 1) := by
  have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (1 / t)) (Ioo 0 1) :=
    (continuousOn_const.div continuousOn_id fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ht.1.ne').log
      fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦ (one_div_pos.mpr ht.1).ne'
  have hinv : ContinuousOn (fun t : ℝ ↦ (Real.log (1 / t))⁻¹) (Ioo 0 1) :=
    hlog.inv₀ fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦
      (Real.log_pos (one_lt_one_div ht.1 ht.2)).ne'
  exact hinv.congr fun t _ ↦ (lowOrderPhi_def t).symm

/-- Continuity of `lowOrderChiPos q` on `(0, 1)` for every real exponent `q`. -/
theorem continuousOn_lowOrderChiPos (q : ℝ) : ContinuousOn (lowOrderChiPos q) (Ioo 0 1) := by
  have hmul : ContinuousOn (fun t : ℝ ↦ t ^ q * lowOrderPhi t) (Ioo 0 1) :=
    (continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦
      Or.inl ht.1.ne').mul continuousOn_lowOrderPhi
  exact hmul.congr fun t _ ↦ (lowOrderChiPos_eq_rpow_mul_lowOrderPhi q t).symm

/-- For `q ≥ 0`, `lowOrderChiPos q` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_lowOrderChiPos {q : ℝ} (hq : 0 ≤ q) :
    StrictMonoOn (lowOrderChiPos q) (Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hpow : t₁ ^ q ≤ t₂ ^ q := Real.rpow_le_rpow ht₁.1.le hlt.le hq
  have hlog : Real.log (1 / t₂) < Real.log (1 / t₁) :=
    Real.log_lt_log (one_div_pos.mpr ht₂.1) (one_div_lt_one_div_of_lt ht₁.1 hlt)
  have hphi : lowOrderPhi t₁ < lowOrderPhi t₂ := by
    rw [lowOrderPhi_def, lowOrderPhi_def]
    exact inv_strictAnti₀ (Real.log_pos (one_lt_one_div ht₂.1 ht₂.2)) hlog
  calc
    lowOrderChiPos q t₁ = t₁ ^ q * lowOrderPhi t₁ :=
      lowOrderChiPos_eq_rpow_mul_lowOrderPhi q t₁
    _ < t₁ ^ q * lowOrderPhi t₂ := mul_lt_mul_of_pos_left hphi (Real.rpow_pos_of_pos ht₁.1 q)
    _ ≤ t₂ ^ q * lowOrderPhi t₂ :=
      mul_le_mul_of_nonneg_right hpow (lowOrderPhi_pos ht₂.1 ht₂.2).le
    _ = lowOrderChiPos q t₂ := (lowOrderChiPos_eq_rpow_mul_lowOrderPhi q t₂).symm

/-- `lowOrderPhi` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_lowOrderPhi : StrictMonoOn lowOrderPhi (Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [← lowOrderChiPos_zero_left t₁, ← lowOrderChiPos_zero_left t₂]
  exact strictMonoOn_lowOrderChiPos le_rfl ht₁ ht₂ hlt

/-- As `t → 0⁺`, `lowOrderPhi t → 0`. -/
theorem tendsto_lowOrderPhi_zero : Tendsto lowOrderPhi (𝓝[>] 0) (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact hneg.inv_tendsto_atTop.congr fun t ↦ (lowOrderPhi_eq_neg_log_inv t).symm

/-- As `t → 1⁻`, `lowOrderPhi t → +∞`. -/
theorem tendsto_lowOrderPhi_one : Tendsto lowOrderPhi (𝓝[<] 1) atTop := by
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.log (1 / t)) 1 := by
    refine ContinuousAt.comp (g := Real.log) (f := fun t : ℝ ↦ 1 / t) ?_ ?_
    · exact Real.continuousAt_log (by norm_num)
    · exact continuousAt_const.div continuousAt_id one_ne_zero
  have htend : Tendsto (fun t : ℝ ↦ Real.log (1 / t)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact Real.log_pos (one_lt_one_div ht.1 ht.2)
  have hinv := tendsto_inv_nhdsGT_zero.comp htend
  refine hinv.congr fun t ↦ (lowOrderPhi_def t).symm

/-- For `q ≥ 0`, `lowOrderChiPos q t → 0` as `t → 0⁺`. -/
theorem tendsto_lowOrderChiPos_zero {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (lowOrderChiPos q) (𝓝[>] 0) (𝓝 0) := by
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ q) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ q)) :=
    (Real.continuousAt_rpow_const 0 q (Or.inr hq)).tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun t : ℝ ↦ t ^ q * lowOrderPhi t) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ q * 0)) :=
    hrpow.mul tendsto_lowOrderPhi_zero
  rw [mul_zero] at hmul
  exact hmul.congr fun t ↦ (lowOrderChiPos_eq_rpow_mul_lowOrderPhi q t).symm

/-- For any real exponent `q`, `lowOrderChiPos q t → +∞` as `t → 1⁻`. -/
theorem tendsto_lowOrderChiPos_one (q : ℝ) :
    Tendsto (lowOrderChiPos q) (𝓝[<] 1) atTop := by
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ q) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Real.continuousAt_rpow_const 1 q (Or.inl one_ne_zero)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hmul := hrpow.pos_mul_atTop zero_lt_one tendsto_lowOrderPhi_one
  exact hmul.congr fun t ↦ (lowOrderChiPos_eq_rpow_mul_lowOrderPhi q t).symm

/-- For `q ≥ 0` and `s > 0`, there is a unique `t ∈ (0, 1)` solving `lowOrderChiPos q t = s`. -/
theorem existsUnique_lowOrderChiPos_eq {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) :
    ∃! t ∈ Ioo (0 : ℝ) 1, lowOrderChiPos q t = s := by
  have himg : Ioi (0 : ℝ) ⊆ lowOrderChiPos q '' Ioo 0 1 :=
    isPreconnected_Ioo.intermediate_value_Ioi
      (le_principal_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))
      (le_principal_iff.mpr (Ioo_mem_nhdsLT zero_lt_one))
      (continuousOn_lowOrderChiPos q)
      (tendsto_lowOrderChiPos_zero hq)
      (tendsto_lowOrderChiPos_one q)
  obtain ⟨t, ht, hts⟩ := himg hs
  refine ⟨t, ⟨ht, hts⟩, fun t' ⟨ht', ht's⟩ ↦ ?_⟩
  exact (strictMonoOn_lowOrderChiPos hq).injOn ht' ht (ht's.trans hts.symm)

end ItemA

/-! ### 3. Inverse function `lowOrderChiPosInv` on `(0, ∞)` -/

section Inverse

/-- For `q > 0` and `s > 0`, the unique `t ∈ (0, 1)` satisfying `lowOrderChiPos q t = s`
(totalized to `0` when `q ≤ 0` or `s ≤ 0`). -/
def lowOrderChiPosInv (q s : ℝ) : ℝ :=
  @dite ℝ (0 < q ∧ 0 < s) (Classical.dec _)
    (fun h ↦ Classical.choose (existsUnique_lowOrderChiPos_eq h.1.le h.2).exists)
    (fun _ ↦ 0)

/-- Definitional unfolding of `lowOrderChiPosInv`. -/
theorem lowOrderChiPosInv_def (q s : ℝ) :
    lowOrderChiPosInv q s =
      @dite ℝ (0 < q ∧ 0 < s) (Classical.dec _)
        (fun h ↦ Classical.choose (existsUnique_lowOrderChiPos_eq h.1.le h.2).exists)
        (fun _ ↦ 0) := by
  rw [lowOrderChiPosInv]

/-- Totalized value of `lowOrderChiPosInv` when `q ≤ 0`. -/
theorem lowOrderChiPosInv_of_nonpos_left {q s : ℝ} (hq : q ≤ 0) : lowOrderChiPosInv q s = 0 := by
  rw [lowOrderChiPosInv_def, dite_eq_right (fun h ↦ absurd h.1 hq.not_gt)]

/-- Totalized value of `lowOrderChiPosInv` when `s ≤ 0`. -/
theorem lowOrderChiPosInv_of_nonpos_right {q s : ℝ} (hs : s ≤ 0) :
    lowOrderChiPosInv q s = 0 := by
  rw [lowOrderChiPosInv_def, dite_eq_right (fun h ↦ absurd h.2 hs.not_gt)]

/-- Value of `lowOrderChiPosInv` at `q = 0`. -/
@[simp, grind =]
theorem lowOrderChiPosInv_zero_left (s : ℝ) : lowOrderChiPosInv 0 s = 0 :=
  lowOrderChiPosInv_of_nonpos_left le_rfl

/-- Value of `lowOrderChiPosInv` at `s = 0`. -/
@[simp, grind =]
theorem lowOrderChiPosInv_zero_right (q : ℝ) : lowOrderChiPosInv q 0 = 0 :=
  lowOrderChiPosInv_of_nonpos_right le_rfl

/-- Specification of `lowOrderChiPosInv`: for `q > 0` and `s > 0`, `lowOrderChiPosInv q s`
lies in `(0, 1)` and satisfies `lowOrderChiPos q (lowOrderChiPosInv q s) = s`. -/
theorem lowOrderChiPosInv_spec {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    lowOrderChiPosInv q s ∈ Ioo (0 : ℝ) 1 ∧ lowOrderChiPos q (lowOrderChiPosInv q s) = s := by
  rw [lowOrderChiPosInv_def, dite_eq_left ⟨hq, hs⟩]
  exact Classical.choose_spec (existsUnique_lowOrderChiPos_eq hq.le hs).exists

/-- For `q > 0` and `s > 0`, `lowOrderChiPosInv q s` lies in `(0, 1)`. -/
theorem lowOrderChiPosInv_mem_Ioo {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    lowOrderChiPosInv q s ∈ Ioo (0 : ℝ) 1 :=
  (lowOrderChiPosInv_spec hq hs).1

/-- Right-inverse identity `lowOrderChiPos q (lowOrderChiPosInv q s) = s` for `q > 0`, `s > 0`. -/
theorem lowOrderChiPos_lowOrderChiPosInv {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    lowOrderChiPos q (lowOrderChiPosInv q s) = s :=
  (lowOrderChiPosInv_spec hq hs).2

/-- Left-inverse identity `lowOrderChiPosInv q (lowOrderChiPos q t) = t` for `q > 0`,
`t ∈ (0, 1)`. -/
theorem lowOrderChiPosInv_lowOrderChiPos {q t : ℝ} (hq : 0 < q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    lowOrderChiPosInv q (lowOrderChiPos q t) = t := by
  have hs : 0 < lowOrderChiPos q t := lowOrderChiPos_pos ht.1 ht.2
  exact (strictMonoOn_lowOrderChiPos hq.le).injOn
    (lowOrderChiPosInv_mem_Ioo hq hs) ht (lowOrderChiPos_lowOrderChiPosInv hq hs)

/-- Equivalence characterizing `lowOrderChiPosInv q s = t` for `q > 0`, `s > 0`, `t ∈ (0, 1)`. -/
theorem lowOrderChiPosInv_eq_iff {q s t : ℝ} (hq : 0 < q) (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    lowOrderChiPosInv q s = t ↔ lowOrderChiPos q t = s := by
  constructor
  · rintro rfl
    exact lowOrderChiPos_lowOrderChiPosInv hq hs
  · rintro rfl
    exact lowOrderChiPosInv_lowOrderChiPos hq ht

/-- For `q > 0`, `lowOrderChiPosInv q` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_lowOrderChiPosInv {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (lowOrderChiPosInv q) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have ht₁ : lowOrderChiPosInv q s₁ ∈ Ioo (0 : ℝ) 1 := lowOrderChiPosInv_mem_Ioo hq hs₁
  have ht₂ : lowOrderChiPosInv q s₂ ∈ Ioo (0 : ℝ) 1 := lowOrderChiPosInv_mem_Ioo hq hs₂
  rw [← (strictMonoOn_lowOrderChiPos hq.le).lt_iff_lt ht₁ ht₂,
    lowOrderChiPos_lowOrderChiPosInv hq hs₁, lowOrderChiPos_lowOrderChiPosInv hq hs₂]
  exact hlt

/-- Order equivalence `lowOrderChiPosInv q s ≤ t ↔ s ≤ lowOrderChiPos q t` for `q > 0`, `s > 0`,
and `t ∈ (0, 1)`. -/
theorem lowOrderChiPosInv_le_iff {q s t : ℝ} (hq : 0 < q) (hs : 0 < s)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    lowOrderChiPosInv q s ≤ t ↔ s ≤ lowOrderChiPos q t := by
  have ht' : lowOrderChiPosInv q s ∈ Ioo (0 : ℝ) 1 := lowOrderChiPosInv_mem_Ioo hq hs
  rw [← (strictMonoOn_lowOrderChiPos hq.le).le_iff_le ht' ht,
    lowOrderChiPos_lowOrderChiPosInv hq hs]

/-- Order equivalence `t ≤ lowOrderChiPosInv q s ↔ lowOrderChiPos q t ≤ s` for `q > 0`, `s > 0`,
and `t ∈ (0, 1)`. -/
theorem le_lowOrderChiPosInv_iff {q s t : ℝ} (hq : 0 < q) (hs : 0 < s)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    t ≤ lowOrderChiPosInv q s ↔ lowOrderChiPos q t ≤ s := by
  have ht' : lowOrderChiPosInv q s ∈ Ioo (0 : ℝ) 1 := lowOrderChiPosInv_mem_Ioo hq hs
  rw [← (strictMonoOn_lowOrderChiPos hq.le).le_iff_le ht ht',
    lowOrderChiPos_lowOrderChiPosInv hq hs]

/-- Monotone inversion bound: `s ≤ lowOrderChiPos q t` implies `lowOrderChiPosInv q s ≤ t`. -/
theorem lowOrderChiPosInv_le_of_le {q s t : ℝ} (hq : 0 < q) (hs : 0 < s)
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : s ≤ lowOrderChiPos q t) :
    lowOrderChiPosInv q s ≤ t :=
  (lowOrderChiPosInv_le_iff hq hs ht).mpr h

/-- Dual inversion bound: `lowOrderChiPos q t ≤ s` implies `t ≤ lowOrderChiPosInv q s`. -/
theorem le_lowOrderChiPosInv_of_le {q s t : ℝ} (hq : 0 < q) (hs : 0 < s)
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : lowOrderChiPos q t ≤ s) :
    t ≤ lowOrderChiPosInv q s :=
  (le_lowOrderChiPosInv_iff hq hs ht).mpr h

/-- For `q > 0`, `lowOrderChiPosInv q s → 0⁺` as `s → 0⁺`. -/
theorem tendsto_lowOrderChiPosInv_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (lowOrderChiPosInv q) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [(nhdsGT_basis 0).tendsto_iff (nhdsGT_basis 0)]
  intro b hb
  set ε : ℝ := min (b / 2) (1 / 2)
  have hε₀ : 0 < ε := lt_min (half_pos hb) one_half_pos
  have hε₁ : ε < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  refine ⟨lowOrderChiPos q ε, lowOrderChiPos_pos hε₀ hε₁, fun s hs ↦ ?_⟩
  have hinv_pos : 0 < lowOrderChiPosInv q s := (lowOrderChiPosInv_mem_Ioo hq hs.1).1
  have hinv_lt : lowOrderChiPosInv q s < ε := by
    rw [← lowOrderChiPosInv_lowOrderChiPos hq ⟨hε₀, hε₁⟩]
    exact strictMonoOn_lowOrderChiPosInv hq hs.1 (lowOrderChiPos_pos hε₀ hε₁) hs.2
  exact ⟨hinv_pos, hinv_lt.trans_le ((min_le_left _ _).trans (half_le_self hb.le))⟩

end Inverse

/-! ### 4. Item (b): Monotonicity and limit of `lowOrderChiNeg` -/

section ItemB

/-- For `q > 0`, `Real.exp (-1 / q) < 1`. -/
private lemma exp_neg_one_div_lt_one {q : ℝ} (hq : 0 < q) : Real.exp (-1 / q) < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hq)

/-- For `q > 0`, `lowOrderChiNeg q` is strictly increasing on `(0, exp (-1 / q)]`. -/
theorem strictMonoOn_lowOrderChiNeg {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (lowOrderChiNeg q) (Ioc 0 (Real.exp (-1 / q))) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hpow_lt : t₁ ^ q < t₂ ^ q := Real.rpow_lt_rpow ht₁.1.le hlt hq
  have hpow_le : t₂ ^ q ≤ Real.exp (-1) := by
    calc
      t₂ ^ q ≤ (Real.exp (-1 / q)) ^ q := Real.rpow_le_rpow ht₂.1.le ht₂.2 hq.le
      _ = Real.exp (-1 / q * q) := (Real.exp_mul _ _).symm
      _ = Real.exp (-1) := by rw [div_mul_cancel₀ _ hq.ne']
  have hmem₁ : t₁ ^ q ∈ Icc (0 : ℝ) (Real.exp (-1)) :=
    ⟨Real.rpow_nonneg ht₁.1.le q, hpow_lt.le.trans hpow_le⟩
  have hmem₂ : t₂ ^ q ∈ Icc (0 : ℝ) (Real.exp (-1)) :=
    ⟨Real.rpow_nonneg ht₂.1.le q, hpow_le⟩
  have hanti : t₂ ^ q * Real.log (t₂ ^ q) < t₁ ^ q * Real.log (t₁ ^ q) :=
    Real.mul_log_strictAntiOn hmem₁ hmem₂ hpow_lt
  have hrew : ∀ {t : ℝ}, 0 < t → t ^ q * Real.log (t ^ q) = -q * lowOrderChiNeg q t := by
    intro t ht
    rw [Real.log_rpow ht, lowOrderChiNeg_eq_neg_rpow_mul_log]
    ring
  rw [hrew ht₁.1, hrew ht₂.1] at hanti
  nlinarith

/-- For `q > 0`, `lowOrderChiNeg q t → 0` as `t → 0⁺`. -/
theorem tendsto_lowOrderChiNeg_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (lowOrderChiNeg q) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ -(Real.log t * t ^ q)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_log_mul_rpow_nhdsGT_zero hq).neg
  refine hlim.congr fun t ↦ ?_
  rw [lowOrderChiNeg_eq_neg_rpow_mul_log, mul_comm]

/-- For `q > 0`, `t ↦ lowOrderPhi t * t ^ (-q)` is strictly antitone on `(0, exp (-1 / q)]`. -/
theorem strictAntiOn_lowOrderPhi_mul_rpow_neg {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (fun t ↦ lowOrderPhi t * t ^ (-q)) (Ioc 0 (Real.exp (-1 / q))) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁_lt : t₁ < 1 := ht₁.2.trans_lt (exp_neg_one_div_lt_one hq)
  have hpos₁ : 0 < lowOrderChiNeg q t₁ := lowOrderChiNeg_pos ht₁.1 ht₁_lt
  have hchi : lowOrderChiNeg q t₁ < lowOrderChiNeg q t₂ :=
    strictMonoOn_lowOrderChiNeg hq ht₁ ht₂ hlt
  dsimp only
  rw [lowOrderPhi_mul_rpow_neg_eq_inv_lowOrderChiNeg ht₁.1,
    lowOrderPhi_mul_rpow_neg_eq_inv_lowOrderChiNeg ht₂.1]
  exact inv_strictAnti₀ hpos₁ hchi

/-- For `q > 0`, `t ↦ lowOrderPhi t * t ^ (-q)` is antitone on `(0, exp (-1 / q)]`. -/
theorem antitoneOn_lowOrderPhi_mul_rpow_neg {q : ℝ} (hq : 0 < q) :
    AntitoneOn (fun t ↦ lowOrderPhi t * t ^ (-q)) (Ioc 0 (Real.exp (-1 / q))) :=
  (strictAntiOn_lowOrderPhi_mul_rpow_neg hq).antitoneOn

end ItemB

/-! ### 5. Private asymptotic and filter-extraction helpers -/

section Helpers

private lemma tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log (1 / t)) (𝓝[>] 0) atTop := by
  have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine h.congr fun t ↦ ?_
  simp [one_div]

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

private lemma exists_nhdsGT_bounds_of_tendsto_div {f g : ℝ → ℝ} {L b : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hg : ∀ x ∈ Ioo 0 b, 0 < g x)
    (htend : Tendsto (fun x ↦ f x / g x) (𝓝[>] 0) (𝓝 L)) :
    ∃ δ ∈ Ioo 0 b, ∀ x ∈ Ioo 0 δ, (L / 2) * g x ≤ f x ∧ f x ≤ (3 * L / 2) * g x := by
  have hmem : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  have hev : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 b ∧ L / 2 ≤ f x / g x ∧ f x / g x ≤ 3 * L / 2 :=
    hmem.and (htend.eventually (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis 0).eventually_iff.mp hev
  set δ : ℝ := min (u / 2) (b / 2)
  have hδ₀ : 0 < δ := lt_min (half_pos hu) (half_pos hb)
  have hδb : δ < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  refine ⟨δ, ⟨hδ₀, hδb⟩, fun x hx ↦ ?_⟩
  have hxu : x ∈ Ioo 0 u := ⟨hx.1, hx.2.trans_le ((min_le_left _ _).trans (half_le_self hu.le))⟩
  obtain ⟨hxb, hlow, hupp⟩ := hsub hxu
  have hgx : 0 < g x := hg x hxb
  exact ⟨(le_div_iff₀ hgx).mp hlow, (div_le_iff₀ hgx).mp hupp⟩

end Helpers

/-! ### 6. Item (c): Asymptotics and comparability of `lowOrderChiPosInv` -/

section ItemC

/-- For `q > 0`, `lowOrderChiPosInv q s ~ q ^ (-(1 / q)) * (lowOrderChiNeg 1 s) ^ (1 / q)`
as `s → 0⁺`. -/
theorem tendsto_lowOrderChiPosInv_div {q : ℝ} (hq : 0 < q) :
    Tendsto
      (fun s ↦ lowOrderChiPosInv q s / (q ^ (-(1 / q)) * (lowOrderChiNeg 1 s) ^ (1 / q)))
      (𝓝[>] 0) (𝓝 1) := by
  let R : ℝ → ℝ := fun s ↦
    lowOrderChiPosInv q s / (q ^ (-(1 / q)) * (lowOrderChiNeg 1 s) ^ (1 / q))
  have hu_atTop :
      Tendsto (fun s ↦ Real.log (1 / lowOrderChiPosInv q s)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, ← one_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_lowOrderChiPosInv_zero hq))
  have hratio :
      Tendsto (fun s ↦
        (1 + q⁻¹ * (Real.log (Real.log (1 / lowOrderChiPosInv q s)) /
          Real.log (1 / lowOrderChiPosInv q s)))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hlog_u :
        Tendsto (fun s ↦ Real.log (Real.log (1 / lowOrderChiPosInv q s)) /
          Real.log (1 / lowOrderChiPosInv q s)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_div_self_atTop.comp hu_atTop
    have hden :
        Tendsto (fun s ↦
          1 + q⁻¹ * (Real.log (Real.log (1 / lowOrderChiPosInv q s)) /
            Real.log (1 / lowOrderChiPosInv q s))) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlog_u)
    simpa using hden.inv₀ one_ne_zero
  have hpow_eq : ∀ᶠ s in 𝓝[>] 0,
      (R s) ^ q =
        (1 + q⁻¹ * (Real.log (Real.log (1 / lowOrderChiPosInv q s)) /
          Real.log (1 / lowOrderChiPosInv q s)))⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    set t : ℝ := lowOrderChiPosInv q s
    have ht : t ∈ Ioo (0 : ℝ) 1 := lowOrderChiPosInv_mem_Ioo hq hs.1
    set u : ℝ := Real.log (1 / t)
    have hu : 0 < u := Real.log_pos (one_lt_one_div ht.1 ht.2)
    have hts : lowOrderChiPos q t = s := lowOrderChiPos_lowOrderChiPosInv hq hs.1
    have htp : t ^ q = s * u := by
      have h1 : t ^ q * u⁻¹ = s := by simpa [lowOrderChiPos_def, u] using hts
      calc
        t ^ q = (t ^ q * u⁻¹) * u := by rw [mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]
        _ = s * u := by rw [h1]
    have hlog_s : Real.log (1 / s) = q * u + Real.log u := by
      have hs_eq : s = t ^ q / u := by rw [htp, mul_div_cancel_right₀ _ hu.ne']
      rw [one_div, Real.log_inv, hs_eq, Real.log_div (Real.rpow_pos_of_pos ht.1 q).ne' hu.ne',
        Real.log_rpow ht.1]
      have hlogt : Real.log t = -u := by simp [u, one_div]
      rw [hlogt]
      ring
    have hchi_s : lowOrderChiNeg 1 s = s * (q * u + Real.log u) := by
      rw [lowOrderChiNeg_def, Real.rpow_one, hlog_s]
    have hchi_pos : 0 < lowOrderChiNeg 1 s := lowOrderChiNeg_pos hs.1 hs.2
    have hD_pow : (q ^ (-(1 / q)) * (lowOrderChiNeg 1 s) ^ (1 / q)) ^ q =
        q⁻¹ * (s * (q * u + Real.log u)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hchi_pos.le _),
        ← Real.rpow_mul hq.le, ← Real.rpow_mul hchi_pos.le,
        neg_mul, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_neg_one, Real.rpow_one, hchi_s]
    have hD_pos : 0 < q ^ (-(1 / q)) * (lowOrderChiNeg 1 s) ^ (1 / q) :=
      mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hchi_pos _)
    have hsum_pos : 0 < q * u + Real.log u := by
      rw [← hlog_s]
      exact Real.log_pos (one_lt_one_div hs.1 hs.2)
    rw [show R s = t / (q ^ (-(1 / q)) * (lowOrderChiNeg 1 s) ^ (1 / q)) from rfl,
      Real.div_rpow ht.1.le hD_pos.le, htp, hD_pow]
    field_simp [hs.1.ne', hq.ne', hu.ne', hsum_pos.ne']
  have hpow_lim : Tendsto (fun s ↦ (R s) ^ q) (𝓝[>] 0) (𝓝 1) :=
    hratio.congr' (hpow_eq.mono fun _ h ↦ h.symm)
  have hR_lim : Tendsto (fun s ↦ ((R s) ^ q) ^ (1 / q)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / q)) 1 :=
      Real.continuousAt_rpow_const 1 (1 / q) (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hpow_lim
  refine hR_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hR_pos : 0 < R s :=
    div_pos (lowOrderChiPosInv_mem_Ioo hq hs.1).1
      (mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos (lowOrderChiNeg_pos hs.1 hs.2) _))
  rw [← Real.rpow_mul hR_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- For `q > 0` and any `s₀ ∈ (0, 1)`, `lowOrderChiPosInv q s` is uniformly comparable to
`(lowOrderChiNeg 1 s) ^ (1 / q)` on `(0, s₀]`. -/
theorem exists_bounds_lowOrderChiPosInv {q s₀ : ℝ} (hq : 0 < q) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ s ∈ Ioc 0 s₀,
      c₁ * (lowOrderChiNeg 1 s) ^ (1 / q) ≤ lowOrderChiPosInv q s ∧
        lowOrderChiPosInv q s ≤ c₂ * (lowOrderChiNeg 1 s) ^ (1 / q) := by
  let g : ℝ → ℝ := fun s ↦ (lowOrderChiNeg 1 s) ^ (1 / q)
  have hg_pos : ∀ s ∈ Ioo 0 s₀, 0 < g s := fun s hs ↦
    Real.rpow_pos_of_pos (lowOrderChiNeg_pos hs.1 (hs.2.trans hs₀.2)) _
  have hlim : Tendsto (fun s ↦ lowOrderChiPosInv q s / g s) (𝓝[>] 0) (𝓝 (q ^ (-(1 / q)))) := by
    have hmul := (tendsto_lowOrderChiPosInv_div hq).const_mul (q ^ (-(1 / q)))
    rw [mul_one] at hmul
    refine hmul.congr fun s ↦ ?_
    dsimp only [g]
    have hqpow : q ^ (-(1 / q)) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    field_simp [hqpow]
  obtain ⟨δ, ⟨hδ₀, hδs₀⟩, hsmall⟩ :=
    exists_nhdsGT_bounds_of_tendsto_div (Real.rpow_pos_of_pos hq _) hs₀.1 hg_pos hlim
  set m : ℝ := (δ * Real.log (1 / s₀)) ^ (1 / q)
  set M : ℝ := (s₀ * Real.log (1 / δ)) ^ (1 / q)
  have hlog_s₀ : 0 < Real.log (1 / s₀) := Real.log_pos (one_lt_one_div hs₀.1 hs₀.2)
  have hδ₁ : δ < 1 := hδs₀.trans hs₀.2
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ₀ hδ₁)
  have hm : 0 < m := Real.rpow_pos_of_pos (mul_pos hδ₀ hlog_s₀) _
  have hM : 0 < M := Real.rpow_pos_of_pos (mul_pos hs₀.1 hlog_δ) _
  have hinv_δ : 0 < lowOrderChiPosInv q δ := (lowOrderChiPosInv_mem_Ioo hq hδ₀).1
  have hinv_s₀ : 0 < lowOrderChiPosInv q s₀ := (lowOrderChiPosInv_mem_Ioo hq hs₀.1).1
  let a₁ : ℝ := q ^ (-(1 / q)) / 2
  let a₂ : ℝ := 3 * q ^ (-(1 / q)) / 2
  let b₁ : ℝ := lowOrderChiPosInv q δ / M
  let b₂ : ℝ := lowOrderChiPosInv q s₀ / m
  have ha₁₂ : a₁ ≤ a₂ := by
    dsimp only [a₁, a₂]
    linarith [Real.rpow_pos_of_pos hq (-(1 / q))]
  refine ⟨min a₁ b₁, max a₂ b₂, lt_min (half_pos (Real.rpow_pos_of_pos hq _)) (div_pos hinv_δ hM),
    (min_le_left a₁ b₁).trans (ha₁₂.trans (le_max_left a₂ b₂)), fun s hs ↦ ?_⟩
  rcases lt_or_ge s δ with hs_lt | hs_ge
  · obtain ⟨hlo, hhi⟩ := hsmall s ⟨hs.1, hs_lt⟩
    have hg_nonneg : 0 ≤ g s :=
      Real.rpow_nonneg (lowOrderChiNeg_pos hs.1 (hs.2.trans_lt hs₀.2)).le _
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left a₁ b₁) hg_nonneg).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left a₂ b₂) hg_nonneg)⟩
  · have hlog_lo : Real.log (1 / s₀) ≤ Real.log (1 / s) :=
      Real.log_le_log (one_div_pos.mpr hs₀.1) (one_div_le_one_div_of_le hs.1 hs.2)
    have hlog_hi : Real.log (1 / s) ≤ Real.log (1 / δ) :=
      Real.log_le_log (one_div_pos.mpr hs.1) (one_div_le_one_div_of_le hδ₀ hs_ge)
    have hm_le : m ≤ g s := by
      refine Real.rpow_le_rpow (mul_pos hδ₀ hlog_s₀).le ?_ (one_div_pos.mpr hq).le
      rw [lowOrderChiNeg_def, Real.rpow_one]
      exact mul_le_mul hs_ge hlog_lo hlog_s₀.le hs.1.le
    have hg_le_M : g s ≤ M := by
      refine Real.rpow_le_rpow (lowOrderChiNeg_pos hs.1 (hs.2.trans_lt hs₀.2)).le ?_
        (one_div_pos.mpr hq).le
      rw [lowOrderChiNeg_def, Real.rpow_one]
      exact mul_le_mul hs.2 hlog_hi (Real.log_pos (one_lt_one_div hs.1 (hs.2.trans_lt hs₀.2))).le
        hs₀.1.le
    have hinv_lo : lowOrderChiPosInv q δ ≤ lowOrderChiPosInv q s :=
      (strictMonoOn_lowOrderChiPosInv hq).monotoneOn hδ₀ hs.1 hs_ge
    have hinv_hi : lowOrderChiPosInv q s ≤ lowOrderChiPosInv q s₀ :=
      (strictMonoOn_lowOrderChiPosInv hq).monotoneOn hs.1 hs₀.1 hs.2
    have hg_nonneg : 0 ≤ g s := hm.le.trans hm_le
    refine ⟨?_, ?_⟩
    · calc
        min a₁ b₁ * g s ≤ b₁ * g s := mul_le_mul_of_nonneg_right (min_le_right a₁ b₁) hg_nonneg
        _ ≤ b₁ * M := mul_le_mul_of_nonneg_left hg_le_M (div_pos hinv_δ hM).le
        _ = lowOrderChiPosInv q δ := div_mul_cancel₀ _ hM.ne'
        _ ≤ lowOrderChiPosInv q s := hinv_lo
    · calc
        lowOrderChiPosInv q s ≤ lowOrderChiPosInv q s₀ := hinv_hi
        _ = b₂ * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ b₂ * g s := mul_le_mul_of_nonneg_left hm_le (div_pos hinv_s₀ hm).le
        _ ≤ max a₂ b₂ * g s := mul_le_mul_of_nonneg_right (le_max_right a₂ b₂) hg_nonneg

end ItemC

/-! ### 7. Item (d): Composed logarithmic asymptotics and power bounds -/

section ItemD

private lemma tendsto_lowOrderPhi_comp_rpow_ratio {g R : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t)
    (hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hR : ∀ t ∈ Ioo (0 : ℝ) 1, Real.log (1 / g t) = a * Real.log (1 / t) + R t)
    (hR_lim : Tendsto (fun t ↦ R t / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t ↦ lowOrderPhi (g t) / (a⁻¹ * lowOrderPhi t)) (𝓝[>] 0) (𝓝 1) := by
  have hg_lt : ∀ᶠ t in 𝓝[>] 0, g t < 1 := hg_zero.eventually (gt_mem_nhds zero_lt_one)
  have htend :
      Tendsto (fun t ↦ (1 + (R t / Real.log (1 / t)) / a)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t ↦ 1 + (R t / Real.log (1 / t)) / a) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hR_lim.div_const a)
    simpa using h1.inv₀ one_ne_zero
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hg_lt] with t ht hgt1
  set u : ℝ := Real.log (1 / t)
  have hu : 0 < u := Real.log_pos (one_lt_one_div ht.1 ht.2)
  have hlog_g : 0 < Real.log (1 / g t) := Real.log_pos (one_lt_one_div (hg_pos t ht) hgt1)
  have hRe : Real.log (1 / g t) = a * u + R t := hR t ht
  rw [lowOrderPhi_def, lowOrderPhi_def, show Real.log (1 / t) = u from rfl, hRe]
  field_simp [ha.ne', hu.ne', hRe ▸ hlog_g.ne']

/-- For `q > 0`, `e > 0`, `c > 0`, `lowOrderPhi (c * lowOrderChiPos q t ^ e) ~ (q * e)⁻¹ *
lowOrderPhi t` as `t → 0⁺`. -/
theorem tendsto_lowOrderPhi_comp_mul_lowOrderChiPos_rpow_div {q e c : ℝ}
    (hq : 0 < q) (he : 0 < e) (hc : 0 < c) :
    Tendsto (fun t ↦ lowOrderPhi (c * lowOrderChiPos q t ^ e) / ((q * e)⁻¹ * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 1) := by
  let g : ℝ → ℝ := fun t ↦ c * lowOrderChiPos q t ^ e
  have hg_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t := fun t ht ↦
    mul_pos hc (Real.rpow_pos_of_pos (lowOrderChiPos_pos ht.1 ht.2) e)
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun t ↦ lowOrderChiPos q t ^ e) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ e)) :=
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp
        (tendsto_lowOrderChiPos_zero hq.le)
    simpa [g, Real.zero_rpow he.ne'] using hrpow.const_mul c
  let R : ℝ → ℝ := fun t ↦ e * Real.log (Real.log (1 / t)) - Real.log c
  have hR : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.log (1 / g t) = (q * e) * Real.log (1 / t) + R t := by
    intro t ht
    have hchi : 0 < lowOrderChiPos q t := lowOrderChiPos_pos ht.1 ht.2
    have hu : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht.1 ht.2)
    rw [one_div, Real.log_inv, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hchi e).ne',
      Real.log_rpow hchi, lowOrderChiPos_def,
      Real.log_mul (Real.rpow_pos_of_pos ht.1 q).ne' (inv_pos.mpr hu).ne',
      Real.log_rpow ht.1, Real.log_inv]
    have hlogt : Real.log t = -Real.log (1 / t) := by simp [one_div]
    rw [hlogt]
    dsimp only [R]
    ring
  have hR_lim : Tendsto (fun t ↦ R t / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Real.log (Real.log (1 / t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_div_self_atTop.comp tendsto_log_one_div_nhdsGT_zero
    have h2 : Tendsto (fun t ↦ Real.log c / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero
    simpa [R, sub_div, mul_div_assoc] using (h1.const_mul e).sub h2
  exact tendsto_lowOrderPhi_comp_rpow_ratio (mul_pos hq he) hg_pos hg_zero hR hR_lim

/-- For `q > 0`, `e > 0`, `c > 0`, `lowOrderPhi (c * lowOrderChiNeg q t ^ e) ~ (q * e)⁻¹ *
lowOrderPhi t` as `t → 0⁺`. -/
theorem tendsto_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_div {q e c : ℝ}
    (hq : 0 < q) (he : 0 < e) (hc : 0 < c) :
    Tendsto (fun t ↦ lowOrderPhi (c * lowOrderChiNeg q t ^ e) / ((q * e)⁻¹ * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 1) := by
  let g : ℝ → ℝ := fun t ↦ c * lowOrderChiNeg q t ^ e
  have hg_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t := fun t ht ↦
    mul_pos hc (Real.rpow_pos_of_pos (lowOrderChiNeg_pos ht.1 ht.2) e)
  have hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun t ↦ lowOrderChiNeg q t ^ e) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ e)) :=
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp
        (tendsto_lowOrderChiNeg_zero hq)
    simpa [g, Real.zero_rpow he.ne'] using hrpow.const_mul c
  let R : ℝ → ℝ := fun t ↦ -(e * Real.log (Real.log (1 / t)) + Real.log c)
  have hR : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.log (1 / g t) = (q * e) * Real.log (1 / t) + R t := by
    intro t ht
    have hchi : 0 < lowOrderChiNeg q t := lowOrderChiNeg_pos ht.1 ht.2
    have hu : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht.1 ht.2)
    rw [one_div, Real.log_inv, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hchi e).ne',
      Real.log_rpow hchi, lowOrderChiNeg_def,
      Real.log_mul (Real.rpow_pos_of_pos ht.1 q).ne' hu.ne', Real.log_rpow ht.1]
    have hlogt : Real.log t = -Real.log (1 / t) := by simp [one_div]
    rw [hlogt]
    dsimp only [R]
    ring
  have hR_lim : Tendsto (fun t ↦ R t / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Real.log (Real.log (1 / t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_div_self_atTop.comp tendsto_log_one_div_nhdsGT_zero
    have h2 : Tendsto (fun t ↦ Real.log c / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero
    simpa [R, neg_div, add_div, mul_div_assoc] using ((h1.const_mul e).add h2).neg
  exact tendsto_lowOrderPhi_comp_rpow_ratio (mul_pos hq he) hg_pos hg_zero hR hR_lim

/-- For `q > 0`, `lowOrderPhi (lowOrderChiPos q t) ~ q⁻¹ * lowOrderPhi t` as `t → 0⁺`. -/
theorem tendsto_lowOrderPhi_comp_lowOrderChiPos_div {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t ↦ lowOrderPhi (lowOrderChiPos q t) / (q⁻¹ * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 1) := by
  simpa using tendsto_lowOrderPhi_comp_mul_lowOrderChiPos_rpow_div hq zero_lt_one zero_lt_one

/-- For `q > 0`, `lowOrderPhi (lowOrderChiNeg q t) ~ q⁻¹ * lowOrderPhi t` as `t → 0⁺`. -/
theorem tendsto_lowOrderPhi_comp_lowOrderChiNeg_div {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t ↦ lowOrderPhi (lowOrderChiNeg q t) / (q⁻¹ * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 1) := by
  simpa using tendsto_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_div hq zero_lt_one zero_lt_one

/-- For `q > 0`, `lowOrderPhi (lowOrderChiPos q t) / (q * lowOrderPhi t) → q⁻¹ ^ 2` as
`t → 0⁺`. -/
theorem tendsto_lowOrderPhi_comp_lowOrderChiPos_div_mul {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t ↦ lowOrderPhi (lowOrderChiPos q t) / (q * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 (q⁻¹ ^ 2)) := by
  have h := (tendsto_lowOrderPhi_comp_lowOrderChiPos_div hq).const_mul (q⁻¹ ^ 2)
  rw [mul_one] at h
  refine h.congr fun t ↦ ?_
  field_simp [hq.ne']

/-- For `q > 0`, `lowOrderPhi (lowOrderChiNeg q t) / (q * lowOrderPhi t) → q⁻¹ ^ 2` as
`t → 0⁺`. -/
theorem tendsto_lowOrderPhi_comp_lowOrderChiNeg_div_mul {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t ↦ lowOrderPhi (lowOrderChiNeg q t) / (q * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 (q⁻¹ ^ 2)) := by
  have h := (tendsto_lowOrderPhi_comp_lowOrderChiNeg_div hq).const_mul (q⁻¹ ^ 2)
  rw [mul_one] at h
  refine h.congr fun t ↦ ?_
  field_simp [hq.ne']

/-- Counterexample at `q = 2` to the literal `q * φ(t)` prefactor in item (d) for
`lowOrderChiPos`: the ratio tends to `1 / 4 ≠ 1`. -/
theorem not_tendsto_lowOrderPhi_comp_lowOrderChiPos_div_mul :
    ¬ Tendsto (fun t ↦ lowOrderPhi (lowOrderChiPos 2 t) / (2 * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 1) := by
  intro h
  have hlim := tendsto_lowOrderPhi_comp_lowOrderChiPos_div_mul zero_lt_two
  have heq : ((2 : ℝ)⁻¹ ^ 2 : ℝ) = 1 := tendsto_nhds_unique hlim h
  norm_num at heq

/-- Counterexample at `q = 2` to the literal `q * φ(t)` prefactor in item (d) for
`lowOrderChiNeg`: the ratio tends to `1 / 4 ≠ 1`. -/
theorem not_tendsto_lowOrderPhi_comp_lowOrderChiNeg_div_mul :
    ¬ Tendsto (fun t ↦ lowOrderPhi (lowOrderChiNeg 2 t) / (2 * lowOrderPhi t))
      (𝓝[>] 0) (𝓝 1) := by
  intro h
  have hlim := tendsto_lowOrderPhi_comp_lowOrderChiNeg_div_mul zero_lt_two
  have heq : ((2 : ℝ)⁻¹ ^ 2 : ℝ) = 1 := tendsto_nhds_unique hlim h
  norm_num at heq

private lemma exists_lowOrderPhi_comp_le_of_tendsto {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t)
    (hg_zero : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hdiv : Tendsto (fun t ↦ lowOrderPhi (g t) / (a * lowOrderPhi t)) (𝓝[>] 0) (𝓝 1)) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ c₁ > 0, ∀ t ∈ Ioc 0 t₁,
      g t ∈ Ioo (0 : ℝ) 1 ∧ lowOrderPhi (g t) ≤ c₁ * lowOrderPhi t := by
  have hmem : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hev : ∀ᶠ t in 𝓝[>] 0,
      t ∈ Ioo (0 : ℝ) 1 ∧ g t < 1 ∧ lowOrderPhi (g t) / (a * lowOrderPhi t) ≤ 2 :=
    hmem.and ((hg_zero.eventually (gt_mem_nhds zero_lt_one)).and
      (hdiv.eventually (ge_mem_nhds one_lt_two)))
  obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis 0).eventually_iff.mp hev
  set t₁ : ℝ := min (u / 2) (1 / 2)
  have ht₁₀ : 0 < t₁ := lt_min (half_pos hu) one_half_pos
  have ht₁₁ : t₁ < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  refine ⟨t₁, ⟨ht₁₀, ht₁₁⟩, 2 * a, mul_pos two_pos ha, fun t ht ↦ ?_⟩
  have htu : t ∈ Ioo 0 u := ⟨ht.1, ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hu))⟩
  obtain ⟨ht01, hgt1, hle2⟩ := hsub htu
  refine ⟨⟨hg_pos t ht01, hgt1⟩, ?_⟩
  have hden : 0 < a * lowOrderPhi t := mul_pos ha (lowOrderPhi_pos ht01.1 ht01.2)
  calc
    lowOrderPhi (g t) ≤ 2 * (a * lowOrderPhi t) := (div_le_iff₀ hden).mp hle2
    _ = (2 * a) * lowOrderPhi t := (mul_assoc _ _ _).symm

/-- For `q > 0`, `e > 0`, `c > 0`, there exist `t₁ ∈ (0, 1)` and `c₁ > 0` such that for all
`t ∈ (0, t₁]`, `c * lowOrderChiPos q t ^ e ∈ (0, 1)` and
`lowOrderPhi (c * lowOrderChiPos q t ^ e) ≤ c₁ * lowOrderPhi t`. -/
theorem exists_lowOrderPhi_comp_mul_lowOrderChiPos_rpow_le {q e c : ℝ}
    (hq : 0 < q) (he : 0 < e) (hc : 0 < c) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ c₁ > 0, ∀ t ∈ Ioc 0 t₁,
      c * lowOrderChiPos q t ^ e ∈ Ioo (0 : ℝ) 1 ∧
        lowOrderPhi (c * lowOrderChiPos q t ^ e) ≤ c₁ * lowOrderPhi t := by
  have hg_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < c * lowOrderChiPos q t ^ e := fun t ht ↦
    mul_pos hc (Real.rpow_pos_of_pos (lowOrderChiPos_pos ht.1 ht.2) e)
  have hg_zero : Tendsto (fun t ↦ c * lowOrderChiPos q t ^ e) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun t ↦ lowOrderChiPos q t ^ e) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ e)) :=
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp
        (tendsto_lowOrderChiPos_zero hq.le)
    simpa [Real.zero_rpow he.ne'] using hrpow.const_mul c
  exact exists_lowOrderPhi_comp_le_of_tendsto (inv_pos.mpr (mul_pos hq he)) hg_pos hg_zero
    (tendsto_lowOrderPhi_comp_mul_lowOrderChiPos_rpow_div hq he hc)

/-- For `q > 0`, `e > 0`, `c > 0`, there exist `t₁ ∈ (0, 1)` and `c₁ > 0` such that for all
`t ∈ (0, t₁]`, `c * lowOrderChiNeg q t ^ e ∈ (0, 1)` and
`lowOrderPhi (c * lowOrderChiNeg q t ^ e) ≤ c₁ * lowOrderPhi t`. -/
theorem exists_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_le {q e c : ℝ}
    (hq : 0 < q) (he : 0 < e) (hc : 0 < c) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ c₁ > 0, ∀ t ∈ Ioc 0 t₁,
      c * lowOrderChiNeg q t ^ e ∈ Ioo (0 : ℝ) 1 ∧
        lowOrderPhi (c * lowOrderChiNeg q t ^ e) ≤ c₁ * lowOrderPhi t := by
  have hg_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < c * lowOrderChiNeg q t ^ e := fun t ht ↦
    mul_pos hc (Real.rpow_pos_of_pos (lowOrderChiNeg_pos ht.1 ht.2) e)
  have hg_zero : Tendsto (fun t ↦ c * lowOrderChiNeg q t ^ e) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun t ↦ lowOrderChiNeg q t ^ e) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ e)) :=
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp
        (tendsto_lowOrderChiNeg_zero hq)
    simpa [Real.zero_rpow he.ne'] using hrpow.const_mul c
  exact exists_lowOrderPhi_comp_le_of_tendsto (inv_pos.mpr (mul_pos hq he)) hg_pos hg_zero
    (tendsto_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_div hq he hc)

/-- For `q > 0` and `e > 0`, there exist `t₁ ∈ (0, 1)` and `c₁ > 0` such that for all
`t ∈ (0, t₁]`, `lowOrderChiPos q t ^ e ∈ (0, 1)` and
`lowOrderPhi (lowOrderChiPos q t ^ e) ≤ c₁ * lowOrderPhi t`. -/
theorem exists_lowOrderPhi_comp_lowOrderChiPos_rpow_le {q e : ℝ} (hq : 0 < q) (he : 0 < e) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ c₁ > 0, ∀ t ∈ Ioc 0 t₁,
      lowOrderChiPos q t ^ e ∈ Ioo (0 : ℝ) 1 ∧
        lowOrderPhi (lowOrderChiPos q t ^ e) ≤ c₁ * lowOrderPhi t := by
  simpa using exists_lowOrderPhi_comp_mul_lowOrderChiPos_rpow_le hq he one_pos

/-- For `q > 0` and `e > 0`, there exist `t₁ ∈ (0, 1)` and `c₁ > 0` such that for all
`t ∈ (0, t₁]`, `lowOrderChiNeg q t ^ e ∈ (0, 1)` and
`lowOrderPhi (lowOrderChiNeg q t ^ e) ≤ c₁ * lowOrderPhi t`. -/
theorem exists_lowOrderPhi_comp_lowOrderChiNeg_rpow_le {q e : ℝ} (hq : 0 < q) (he : 0 < e) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ c₁ > 0, ∀ t ∈ Ioc 0 t₁,
      lowOrderChiNeg q t ^ e ∈ Ioo (0 : ℝ) 1 ∧
        lowOrderPhi (lowOrderChiNeg q t ^ e) ≤ c₁ * lowOrderPhi t := by
  simpa using exists_lowOrderPhi_comp_mul_lowOrderChiNeg_rpow_le hq he one_pos

end ItemD

/-! ### 8. Item (e): Multiplicative rescaling of `lowOrderPhi` -/

section ItemE

/-- For every `c₂ > 0`, `lowOrderPhi (c₂ * t) / lowOrderPhi t → 1` as `t → 0⁺`. -/
theorem tendsto_lowOrderPhi_mul_div {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (fun t ↦ lowOrderPhi (c₂ * t) / lowOrderPhi t) (𝓝[>] 0) (𝓝 1) := by
  have hb : 0 < min (1 : ℝ) (1 / c₂) := lt_min one_pos (one_div_pos.mpr hc₂)
  have htend :
      Tendsto (fun t : ℝ ↦ (1 - Real.log c₂ / Real.log (1 / t))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℝ ↦ Real.log c₂ / Real.log (1 / t)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero
    have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.log c₂ / Real.log (1 / t)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    simpa using hsub.inv₀ one_ne_zero
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  have ht₁ : t < 1 := ht.2.trans_le (min_le_left _ _)
  have hct₁ : c₂ * t < 1 := (lt_div_iff₀' hc₂).mp (ht.2.trans_le (min_le_right _ _))
  have hu : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht.1 ht₁)
  have hcu : 0 < Real.log (1 / (c₂ * t)) := Real.log_pos (one_lt_one_div (mul_pos hc₂ ht.1) hct₁)
  have hlog_eq : Real.log (1 / (c₂ * t)) = Real.log (1 / t) - Real.log c₂ := by
    rw [one_div, Real.log_inv, Real.log_mul hc₂.ne' ht.1.ne', one_div, Real.log_inv]
    ring
  rw [lowOrderPhi_def, lowOrderPhi_def, hlog_eq]
  field_simp [hu.ne', hlog_eq ▸ hcu.ne']

/-- For `c₂ > 0` and `0 < t₂ < min 1 (1 / c₂)`, `lowOrderPhi (c₂ * t)` and `lowOrderPhi t` are
uniformly comparable on `(0, t₂]`. -/
theorem exists_bounds_lowOrderPhi_mul {c₂ t₂ : ℝ} (hc₂ : 0 < c₂) (ht₂₀ : 0 < t₂)
    (ht₂₁ : t₂ < min 1 (1 / c₂)) :
    ∃ c₁ c₃ : ℝ, 0 < c₁ ∧ c₁ ≤ c₃ ∧ ∀ t ∈ Ioc 0 t₂,
      c₁ * lowOrderPhi t ≤ lowOrderPhi (c₂ * t) ∧
        lowOrderPhi (c₂ * t) ≤ c₃ * lowOrderPhi t := by
  have hg_pos : ∀ t ∈ Ioo 0 t₂, 0 < lowOrderPhi t := fun t ht ↦
    lowOrderPhi_pos ht.1 (ht.2.trans (ht₂₁.trans_le (min_le_left _ _)))
  obtain ⟨δ, ⟨hδ₀, hδt₂⟩, hsmall⟩ :=
    exists_nhdsGT_bounds_of_tendsto_div one_pos ht₂₀ hg_pos (tendsto_lowOrderPhi_mul_div hc₂)
  have ht₂_lt1 : t₂ < 1 := ht₂₁.trans_le (min_le_left _ _)
  have hct₂_lt1 : c₂ * t₂ < 1 := (lt_div_iff₀' hc₂).mp (ht₂₁.trans_le (min_le_right _ _))
  have hδ_lt1 : δ < 1 := hδt₂.trans ht₂_lt1
  have hcδ_lt1 : c₂ * δ < 1 := (mul_lt_mul_of_pos_left hδt₂ hc₂).trans hct₂_lt1
  have hcδ_pos : 0 < c₂ * δ := mul_pos hc₂ hδ₀
  have hm : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ₀ hδ_lt1
  have hM : 0 < lowOrderPhi t₂ := lowOrderPhi_pos ht₂₀ ht₂_lt1
  have hcm : 0 < lowOrderPhi (c₂ * δ) := lowOrderPhi_pos hcδ_pos hcδ_lt1
  have hcM : 0 < lowOrderPhi (c₂ * t₂) := lowOrderPhi_pos (mul_pos hc₂ ht₂₀) hct₂_lt1
  let b₁ : ℝ := lowOrderPhi (c₂ * δ) / lowOrderPhi t₂
  let b₂ : ℝ := lowOrderPhi (c₂ * t₂) / lowOrderPhi δ
  refine ⟨min (1 / 2) b₁, max (3 / 2) b₂, lt_min one_half_pos (div_pos hcm hM),
    (min_le_left (1 / 2) b₁).trans ((by norm_num : (1 : ℝ) / 2 ≤ 3 / 2).trans
      (le_max_left (3 / 2) b₂)), fun t ht ↦ ?_⟩
  rcases lt_or_ge t δ with ht_lt | ht_ge
  · obtain ⟨hlo, hhi⟩ := hsmall t ⟨ht.1, ht_lt⟩
    have hlo' : (1 / 2) * lowOrderPhi t ≤ lowOrderPhi (c₂ * t) := by simpa using hlo
    have hhi' : lowOrderPhi (c₂ * t) ≤ (3 / 2) * lowOrderPhi t := by simpa using hhi
    have hphi_nonneg : 0 ≤ lowOrderPhi t :=
      (lowOrderPhi_pos ht.1 (ht.2.trans_lt ht₂_lt1)).le
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left (1 / 2) b₁) hphi_nonneg).trans hlo',
      hhi'.trans (mul_le_mul_of_nonneg_right (le_max_left (3 / 2) b₂) hphi_nonneg)⟩
  · have ht_lt1 : t < 1 := ht.2.trans_lt ht₂_lt1
    have hct_lt1 : c₂ * t < 1 := (mul_le_mul_of_nonneg_left ht.2 hc₂.le).trans_lt hct₂_lt1
    have hphi_le : lowOrderPhi t ≤ lowOrderPhi t₂ :=
      strictMonoOn_lowOrderPhi.monotoneOn ⟨ht.1, ht_lt1⟩ ⟨ht₂₀, ht₂_lt1⟩ ht.2
    have hphi_ge : lowOrderPhi δ ≤ lowOrderPhi t :=
      strictMonoOn_lowOrderPhi.monotoneOn ⟨hδ₀, hδ_lt1⟩ ⟨ht.1, ht_lt1⟩ ht_ge
    have hcphi_ge : lowOrderPhi (c₂ * δ) ≤ lowOrderPhi (c₂ * t) :=
      strictMonoOn_lowOrderPhi.monotoneOn ⟨hcδ_pos, hcδ_lt1⟩
        ⟨mul_pos hc₂ ht.1, hct_lt1⟩ (mul_le_mul_of_nonneg_left ht_ge hc₂.le)
    have hcphi_le : lowOrderPhi (c₂ * t) ≤ lowOrderPhi (c₂ * t₂) :=
      strictMonoOn_lowOrderPhi.monotoneOn ⟨mul_pos hc₂ ht.1, hct_lt1⟩
        ⟨mul_pos hc₂ ht₂₀, hct₂_lt1⟩ (mul_le_mul_of_nonneg_left ht.2 hc₂.le)
    have hphi_nonneg : 0 ≤ lowOrderPhi t := (lowOrderPhi_pos ht.1 ht_lt1).le
    refine ⟨?_, ?_⟩
    · calc
        min (1 / 2) b₁ * lowOrderPhi t ≤ b₁ * lowOrderPhi t :=
          mul_le_mul_of_nonneg_right (min_le_right (1 / 2) b₁) hphi_nonneg
        _ ≤ b₁ * lowOrderPhi t₂ := mul_le_mul_of_nonneg_left hphi_le (div_pos hcm hM).le
        _ = lowOrderPhi (c₂ * δ) := div_mul_cancel₀ _ hM.ne'
        _ ≤ lowOrderPhi (c₂ * t) := hcphi_ge
    · calc
        lowOrderPhi (c₂ * t) ≤ lowOrderPhi (c₂ * t₂) := hcphi_le
        _ = b₂ * lowOrderPhi δ := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ b₂ * lowOrderPhi t := mul_le_mul_of_nonneg_left hphi_ge (div_pos hcM hm).le
        _ ≤ max (3 / 2) b₂ * lowOrderPhi t :=
          mul_le_mul_of_nonneg_right (le_max_right (3 / 2) b₂) hphi_nonneg

end ItemE

end Papers.arxiv_2305_00232
