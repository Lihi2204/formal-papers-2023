module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.ExplodedPGF

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Giant-Component Proportion Bounds and Errata Counterexample

Lower bounds on the half-edge extinction probability $\eta_{\boldsymbol{r}}$, positivity and
antitonicity of the limiting giant vertex/edge proportions $\rho(\boldsymbol{r}),
e(\boldsymbol{r})$, mean-value and $\eta$-free quadratic upper/lower bounds, positive correlation
of top $\alpha$-removal with degree, and the supercritical $3$-regular counterexample from Remco
van der Hofstad and Manish Pandey, *Connectivity of random graphs after centrality-based vertex
removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Main declarations

- `tsum_deg_one_sub_etaParam_pow`, `expectedDegRemoval_div_pmfMean_le_etaParam`,
  `IsAlphaSeq.expectedDegRemoval_div_pmfMean_lt_etaParam`, `IsAlphaSeq.alpha_div_pmfMean_bounds`:
  extinction fixed-point balance $\mathbb{E}[D(1 - r_D)\eta_{\boldsymbol{r}}^{D - 1}] =
  \mathbb{E}[(\eta_{\boldsymbol{r}} - r_D)D]$ and lower bounds
  $0 < \alpha / \mathbb{E}[D] \le \mathbb{E}[D r_D] / \mathbb{E}[D] \le \eta_{\boldsymbol{r}}$.
- `giantEdgeProp_eq_factored`, `giantEdgeProp_nonneg`, `giantEdgeProp_anti`,
  `IsAlphaSeq.giantVertexProp_pos_iff`, `IsAlphaSeq.giantVertexProp_eq_zero_of_le_one`,
  `IsAlphaSeq.giantEdgeProp_pos_iff`, `IsAlphaSeq.giantEdgeProp_eq_zero_of_le_one`:
  supercritical positivity criteria, subcritical vanishing, and antitonicity of $e(\boldsymbol{r})$.
- `giantVertexProp_ge_mvt`, `giantVertexProp_le_mvt`, `giantVertexProp_le_sq_div_pmfMean`,
  `giantEdgeProp_le_sq_div_two_pmfMean`, `IsPositivelyCorrelatedWithDeg`,
  `isPositivelyCorrelatedWithDeg_topRemovalSeq`, `IsAlphaSeq.giantVertexProp_lt_one_sub_alpha`,
  `IsAlphaSeq.giantVertexProp_le_of_positivelyCorrelated`, `giantVertexProp_topRemovalSeq_le`,
  `IsAlphaSeq.giant_proportion_bounds`: mean-value sandwich bounds, quadratic $\eta$-free bounds,
  positive correlation of $\bar{\boldsymbol{r}}(\alpha)$, and repaired $\eta$-free upper bounds.
- `pure3_errata_counterexample`: supercritical $3$-regular random graph witness (`PMF.pure 3` at
  $\alpha = 2 / 5$) demonstrating the sign slip in Theorem A.2 (eq. (1.11)) and its propagation into
  Theorem A.3 (eqs. (1.17)–(1.18)).

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Theorem A.3 and Lemma C.1 (lines 404–427, 813–922).

## Formalization notes

- Expanding the giant vertex proportion formula (`new.tex` line 770) flipped the sign of
  $-(-\eta_{\boldsymbol{r}} \mathbb{E}[D r_D])$, inserting a spurious
  $-2 \mathbb{E}[D r_D] \eta_{\boldsymbol{r}}$ term in Theorem A.2 (eq. (1.11)) and making
  the $\eta$-free expressions in Theorem A.3 (eqs. (1.17)–(1.18))
  strictly negative (`-9 / 25 < 19 / 45 = giantVertexProp p r`) on `p = PMF.pure 3` at
  $\alpha = 2 / 5$ (`pure3_errata_counterexample`). We prove the sharp repaired $\eta$-free bounds
  $\rho(\boldsymbol{r}) < 1 - \alpha$ and, under positive correlation with degree,
  $\rho(\boldsymbol{r}) \le \min(1 - \alpha, (1 - \alpha)^2 \mathbb{E}[D])$.
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal

/-! ### 1. Extinction Fixed-Point Balance and Lower Bounds on $\eta_{\boldsymbol{r}}$ -/

/-- Fixed-point balance identity
$\sum_{j \ge 0} (j + 1)(1 - r_{j + 1}) p_{j + 1} \eta_{\boldsymbol{r}}^j =
\mathbb{E}[D]\eta_{\boldsymbol{r}} - \mathbb{E}[D r_D]$. -/
theorem tsum_deg_one_sub_etaParam_pow {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 - r (j + 1)) * (p (j + 1)).toReal * (etaParam p r) ^ j) =
      pmfMean p * etaParam p r - expectedDegRemoval p r := by
  have hfix := branchingPGF_etaParam hp0 hmean hr
  rw [branchingPGF_def, div_eq_iff (pmfMean_pos hp0 hmean).ne'] at hfix
  linarith

/-- Lower bound $\mathbb{E}[D r_D] / \mathbb{E}[D] \le \eta_{\boldsymbol{r}}$ for any removal
sequence on a positive-degree distribution. -/
theorem expectedDegRemoval_div_pmfMean_le_etaParam {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    expectedDegRemoval p r / pmfMean p ≤ etaParam p r := by
  have hη := etaParam_mem_Icc hp0 hmean hr
  have hnn : 0 ≤ pmfMean p * etaParam p r - expectedDegRemoval p r := by
    rw [← tsum_deg_one_sub_etaParam_pow hp0 hmean hr]
    exact tsum_nonneg fun j ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hr.one_sub_nonneg (Nat.succ_pos j))) ENNReal.toReal_nonneg) (pow_nonneg hη.1 j)
  exact (div_le_iff₀ (pmfMean_pos hp0 hmean)).mpr (by linarith)

/-- Strict lower bound $\mathbb{E}[D r_D] / \mathbb{E}[D] < \eta_{\boldsymbol{r}}$ for every
$\alpha$-sequence on a positive-degree distribution. -/
theorem IsAlphaSeq.expectedDegRemoval_div_pmfMean_lt_etaParam {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) : expectedDegRemoval p r / pmfMean p < etaParam p r := by
  have hr := h.isRemovalSeq
  have hpos := h.etaParam_pos hp0 hmean
  have hη := etaParam_mem_Icc hp0 hmean hr
  obtain ⟨i0, hi0, hpi0⟩ := exists_pos_one_sub_mul_pmf hp0 h
  rw [← branchingPGF_etaParam hp0 hmean hr, branchingPGF_def]
  refine div_lt_div_of_pos_right (lt_add_of_pos_right _ ?_) (pmfMean_pos hp0 hmean)
  have hcpos : 0 < ((i0 - 1 + 1 : ℕ) : ℝ) * (1 - r (i0 - 1 + 1)) * (p (i0 - 1 + 1)).toReal := by
    rw [Nat.sub_add_cancel hi0, mul_assoc]
    exact mul_pos (Nat.cast_pos.mpr hi0) hpi0
  exact (summable_branching_term hmean hr (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩)).tsum_pos
    (fun j ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hr.one_sub_nonneg (Nat.succ_pos j))) ENNReal.toReal_nonneg) (pow_nonneg hη.1 j)) (i0 - 1)
    (mul_pos hcpos (pow_pos hpos (i0 - 1)))

/-- Sequence-independent lower bound chain
$0 < \alpha / \mathbb{E}[D] \le \mathbb{E}[D r_D] / \mathbb{E}[D] \le \eta_{\boldsymbol{r}}$. -/
theorem IsAlphaSeq.alpha_div_pmfMean_bounds {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (h : IsAlphaSeq p α r) :
    0 < α / pmfMean p ∧ α / pmfMean p ≤ expectedDegRemoval p r / pmfMean p ∧
      expectedDegRemoval p r / pmfMean p ≤ etaParam p r :=
  ⟨div_pos h.alpha_pos (pmfMean_pos hp0 hmean),
    div_le_div_of_nonneg_right (h.expectedRemoval_eq ▸
      expectedRemoval_le_expectedDegRemoval hp0 hmean h.isRemovalSeq)
      (pmfMean_pos hp0 hmean).le,
    expectedDegRemoval_div_pmfMean_le_etaParam hp0 hmean h.isRemovalSeq⟩

/-! ### 2. Positivity, Vanishing, and Antitonicity of Giant Proportions -/

/-- Factored algebraic form
$e(\boldsymbol{r}) = (\mathbb{E}[D](1 + \eta_{\boldsymbol{r}}) / 2 - \mathbb{E}[D r_D])
(1 - \eta_{\boldsymbol{r}})$. -/
theorem giantEdgeProp_eq_factored (p : PMF ℕ) (r : ℕ → ℝ) :
    giantEdgeProp p r =
      (pmfMean p * (1 + etaParam p r) / 2 - expectedDegRemoval p r) * (1 - etaParam p r) := by
  rw [giantEdgeProp_def]; ring

/-- Nonnegativity of the limiting giant edge-to-vertex ratio `giantEdgeProp p r`. -/
theorem giantEdgeProp_nonneg {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    0 ≤ giantEdgeProp p r := by
  have hη := etaParam_mem_Icc hp0 hmean hr
  have hlb := (div_le_iff₀ (pmfMean_pos hp0 hmean)).mp
    (expectedDegRemoval_div_pmfMean_le_etaParam hp0 hmean hr)
  have hub := expectedDegRemoval_le_pmfMean hp0 hmean hr
  rw [giantEdgeProp_eq_factored]
  exact mul_nonneg (by linarith) (sub_nonneg.mpr hη.2)

/-- Antitonicity of `giantEdgeProp p` under pointwise dominance of removal sequences. -/
theorem giantEdgeProp_anti {p : PMF ℕ} {r₁ r₂ : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr₁ : IsRemovalSeq r₁)
    (hr₂ : IsRemovalSeq r₂) (hle : ∀ j : ℕ, 1 ≤ j → r₁ j ≤ r₂ j) :
    giantEdgeProp p r₂ ≤ giantEdgeProp p r₁ := by
  have hη : etaParam p r₁ ≤ etaParam p r₂ := etaParam_mono hp0 hmean hr₁ hr₂ hle
  have hη₂ := etaParam_mem_Icc hp0 hmean hr₂
  have hd : expectedDegRemoval p r₁ ≤ expectedDegRemoval p r₂ := by
    rw [expectedDegRemoval_def, expectedDegRemoval_def]
    exact (summable_expectedDegRemoval hp0 hmean hr₁).tsum_le_tsum (fun j ↦ by
      rcases eq_or_ne j 0 with rfl | hj; · simp [hp0]
      · exact mul_le_mul_of_nonneg_left (hle j (Nat.one_le_iff_ne_zero.mpr hj)) (by positivity))
      (summable_expectedDegRemoval hp0 hmean hr₂)
  have hlb : expectedDegRemoval p r₁ ≤ etaParam p r₁ * pmfMean p :=
    (div_le_iff₀ (pmfMean_pos hp0 hmean)).mp
      (expectedDegRemoval_div_pmfMean_le_etaParam hp0 hmean hr₁)
  have hstep1 : giantEdgeProp p r₂ ≤ pmfMean p / 2 * (1 - (etaParam p r₂) ^ 2) -
      expectedDegRemoval p r₁ * (1 - etaParam p r₂) := by
    rw [giantEdgeProp_def]; nlinarith [sub_nonneg.mpr hη₂.2]
  have hstep2 : giantEdgeProp p r₁ - (pmfMean p / 2 * (1 - (etaParam p r₂) ^ 2) -
      expectedDegRemoval p r₁ * (1 - etaParam p r₂)) = (etaParam p r₂ - etaParam p r₁) *
      (pmfMean p * (etaParam p r₁ + etaParam p r₂) / 2 - expectedDegRemoval p r₁) := by
    rw [giantEdgeProp_def]; ring
  have hpos2 : 0 ≤ (etaParam p r₂ - etaParam p r₁) *
      (pmfMean p * (etaParam p r₁ + etaParam p r₂) / 2 - expectedDegRemoval p r₁) :=
    mul_nonneg (sub_nonneg.mpr hη) (by nlinarith [pmfMean_pos hp0 hmean])
  linarith

/-- For an $\alpha$-sequence, `0 < giantVertexProp p r` if and only if `1 < nuENNReal p r`. -/
theorem IsAlphaSeq.giantVertexProp_pos_iff {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (h : IsAlphaSeq p α r) :
    0 < giantVertexProp p r ↔ (1 : ℝ≥0∞) < nuENNReal p r := by
  constructor
  · intro hpos; by_contra hle; rw [not_lt] at hle
    rw [giantVertexProp_eq_tsum hp0 hmean h.isRemovalSeq, h.etaParam_eq_one hp0 hmean hle] at hpos
    simp at hpos
  · intro hnu
    have hη := h.etaParam_mem_Ioo hp0 hmean hnu
    obtain ⟨i0, hi0, hpi0⟩ := exists_pos_one_sub_mul_pmf hp0 h
    rw [giantVertexProp_eq_tsum hp0 hmean h.isRemovalSeq]
    refine (((summable_one_sub_mul_pmf hp0 h.isRemovalSeq).sub
      (summable_giant_term hp0 h.isRemovalSeq ⟨hη.1.le, hη.2.le⟩)).congr fun _ ↦ by ring).tsum_pos
      (fun i ↦ ?_) i0 (mul_pos hpi0 (sub_pos.mpr (pow_lt_one₀ hη.1.le hη.2 (by omega))))
    rcases eq_or_ne i 0 with rfl | hi; · simp [hp0]
    · exact mul_nonneg (mul_nonneg (h.isRemovalSeq.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hi))
        ENNReal.toReal_nonneg) (sub_nonneg.mpr (pow_le_one₀ hη.1.le hη.2.le))

/-- Vanishing `giantVertexProp p r = 0` when `nuENNReal p r ≤ 1`. -/
theorem IsAlphaSeq.giantVertexProp_eq_zero_of_le_one {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : nuENNReal p r ≤ 1) : giantVertexProp p r = 0 := by
  rw [giantVertexProp_eq_tsum hp0 hmean h.isRemovalSeq, h.etaParam_eq_one hp0 hmean hnu]; simp

/-- For an $\alpha$-sequence, `0 < giantEdgeProp p r` if and only if `1 < nuENNReal p r`. -/
theorem IsAlphaSeq.giantEdgeProp_pos_iff {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (h : IsAlphaSeq p α r) :
    0 < giantEdgeProp p r ↔ (1 : ℝ≥0∞) < nuENNReal p r := by
  constructor
  · intro hpos; by_contra hle; rw [not_lt] at hle
    rw [giantEdgeProp_def, h.etaParam_eq_one hp0 hmean hle] at hpos; norm_num at hpos
  · intro hnu
    have hη := h.etaParam_mem_Ioo hp0 hmean hnu
    have hlb := (div_lt_iff₀ (pmfMean_pos hp0 hmean)).mp
      (h.expectedDegRemoval_div_pmfMean_lt_etaParam hp0 hmean)
    have hub : expectedDegRemoval p r < pmfMean p := by
      linarith [one_sub_expectedRemoval_le_pmfMean_sub hp0 hmean h.isRemovalSeq,
        h.expectedRemoval_eq, h.alpha_lt_one]
    rw [giantEdgeProp_eq_factored]
    exact mul_pos (by linarith) (sub_pos.mpr hη.2)

/-- Vanishing `giantEdgeProp p r = 0` when `nuENNReal p r ≤ 1`. -/
theorem IsAlphaSeq.giantEdgeProp_eq_zero_of_le_one {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : nuENNReal p r ≤ 1) : giantEdgeProp p r = 0 := by
  rw [giantEdgeProp_def, h.etaParam_eq_one hp0 hmean hnu]; ring

/-! ### 3. Mean-Value Sandwich Bounds, Quadratic Bounds, and Positive Correlation -/

private lemma giantVertexProp_mvt_aux {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hlt : etaParam p r < 1) :
    ∃ ζ ∈ Set.Ioo (etaParam p r) 1, giantVertexProp p r =
      (betaParam p r * genFunDeriv p r ζ - expectedDegRemoval p r) * (1 - etaParam p r) := by
  have hη := etaParam_mem_Icc hp0 hmean hr
  obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope (genFun p r) (genFunDeriv p r) hlt
    ((continuousOn_genFun hr).mono (Set.Icc_subset_Icc_left hη.1))
    fun x hx ↦ hasDerivAt_genFun hmean hr ⟨by linarith [hη.1, hx.1], hx.2⟩
  rw [genFun_one hp0 hmean hr, eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  refine ⟨ζ, hζ, ?_⟩
  rw [giantVertexProp_eq_genFun hp0 hmean hr, ← hslope]; ring

/-- Mean-value lower bound
$(\mathbb{E}[D]\eta_{\boldsymbol{r}} - \mathbb{E}[D r_D])(1 - \eta_{\boldsymbol{r}})
\le \rho(\boldsymbol{r})$. -/
theorem giantVertexProp_ge_mvt {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    (pmfMean p * etaParam p r - expectedDegRemoval p r) * (1 - etaParam p r) ≤
      giantVertexProp p r := by
  have hη := etaParam_mem_Icc hp0 hmean hr
  rcases eq_or_lt_of_le hη.2 with heq | hlt
  · rw [giantVertexProp_eq_tsum hp0 hmean hr, heq]; simp
  · obtain ⟨ζ, hζ, hmvt⟩ := giantVertexProp_mvt_aux hp0 hmean hr hlt
    have hmono := monotoneOn_genFunDeriv hp0 hmean hr hη ⟨hη.1.trans hζ.1.le, hζ.2.le⟩ hζ.1.le
    have hb := betaParam_pos hp0 hmean hr
    have hmul : pmfMean p * etaParam p r ≤ betaParam p r * genFunDeriv p r ζ :=
      calc pmfMean p * etaParam p r = betaParam p r * genFunDeriv p r (etaParam p r) := by
            rw [genFunDeriv_etaParam hp0 hmean hr]; field_simp [hb.ne']
        _ ≤ betaParam p r * genFunDeriv p r ζ := mul_le_mul_of_nonneg_left hmono hb.le
    rw [hmvt]; exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hlt.le)

/-- Mean-value upper bound
$\rho(\boldsymbol{r}) \le (\mathbb{E}[D] - \mathbb{E}[D r_D])(1 - \eta_{\boldsymbol{r}})$. -/
theorem giantVertexProp_le_mvt {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    giantVertexProp p r ≤ (pmfMean p - expectedDegRemoval p r) * (1 - etaParam p r) := by
  have hη := etaParam_mem_Icc hp0 hmean hr
  rcases eq_or_lt_of_le hη.2 with heq | hlt
  · rw [giantVertexProp_eq_tsum hp0 hmean hr, heq]; simp
  · obtain ⟨ζ, hζ, hmvt⟩ := giantVertexProp_mvt_aux hp0 hmean hr hlt
    have hmono := monotoneOn_genFunDeriv hp0 hmean hr ⟨hη.1.trans hζ.1.le, hζ.2.le⟩
      ⟨zero_le_one, le_rfl⟩ hζ.2.le
    have hb := betaParam_pos hp0 hmean hr
    have hmul : betaParam p r * genFunDeriv p r ζ ≤ pmfMean p :=
      calc betaParam p r * genFunDeriv p r ζ ≤ betaParam p r * genFunDeriv p r 1 :=
            mul_le_mul_of_nonneg_left hmono hb.le
        _ = pmfMean p := by rw [genFunDeriv_one hp0 hmean hr, mul_div_cancel₀ _ hb.ne']
    rw [hmvt]; exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hlt.le)

/-- $\eta$-free quadratic upper bound
$\rho(\boldsymbol{r}) \le (\mathbb{E}[D] - \mathbb{E}[D r_D])^2 / \mathbb{E}[D]$. -/
theorem giantVertexProp_le_sq_div_pmfMean {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    giantVertexProp p r ≤ (pmfMean p - expectedDegRemoval p r) ^ 2 / pmfMean p := by
  have hm := pmfMean_pos hp0 hmean
  have h1 : 1 - etaParam p r ≤ (pmfMean p - expectedDegRemoval p r) / pmfMean p := by
    rw [sub_div, div_self hm.ne']
    exact sub_le_sub_left (expectedDegRemoval_div_pmfMean_le_etaParam hp0 hmean hr) 1
  have hnn : 0 ≤ pmfMean p - expectedDegRemoval p r :=
    sub_nonneg.mpr (expectedDegRemoval_le_pmfMean hp0 hmean hr)
  calc giantVertexProp p r ≤ (pmfMean p - expectedDegRemoval p r) * (1 - etaParam p r) :=
        giantVertexProp_le_mvt hp0 hmean hr
    _ ≤ (pmfMean p - expectedDegRemoval p r) *
          ((pmfMean p - expectedDegRemoval p r) / pmfMean p) :=
        mul_le_mul_of_nonneg_left h1 hnn
    _ = (pmfMean p - expectedDegRemoval p r) ^ 2 / pmfMean p := by ring

/-- $\eta$-free quadratic upper bound
$e(\boldsymbol{r}) \le (\mathbb{E}[D] - \mathbb{E}[D r_D])^2 / (2 \mathbb{E}[D])$. -/
theorem giantEdgeProp_le_sq_div_two_pmfMean {p : PMF ℕ} (r : ℕ → ℝ) (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) :
    giantEdgeProp p r ≤ (pmfMean p - expectedDegRemoval p r) ^ 2 / (2 * pmfMean p) := by
  have hm := pmfMean_pos hp0 hmean
  have hid : (pmfMean p - expectedDegRemoval p r) ^ 2 / (2 * pmfMean p) - giantEdgeProp p r =
      (pmfMean p * etaParam p r - expectedDegRemoval p r) ^ 2 / (2 * pmfMean p) := by
    rw [giantEdgeProp_def]; field_simp [hm.ne']; ring
  linarith [div_nonneg (sq_nonneg (pmfMean p * etaParam p r - expectedDegRemoval p r))
    (by positivity : (0 : ℝ) ≤ 2 * pmfMean p)]

/-- Positive correlation predicate $\mathbb{E}[r_D] \mathbb{E}[D] \le \mathbb{E}[D r_D]$. -/
def IsPositivelyCorrelatedWithDeg (p : PMF ℕ) (r : ℕ → ℝ) : Prop :=
  expectedRemoval p r * pmfMean p ≤ expectedDegRemoval p r

@[simp] theorem isPositivelyCorrelatedWithDeg_iff {p : PMF ℕ} {r : ℕ → ℝ} :
    IsPositivelyCorrelatedWithDeg p r ↔
      expectedRemoval p r * pmfMean p ≤ expectedDegRemoval p r := by
  unfold IsPositivelyCorrelatedWithDeg; rfl

/-- The top $\alpha$-removal sequence $\bar{\boldsymbol{r}}(\alpha)$ is positively correlated with
degree. -/
theorem isPositivelyCorrelatedWithDeg_topRemovalSeq {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsPositivelyCorrelatedWithDeg p (topRemovalSeq p α) := by
  have htop := isAlphaSeq_topRemovalSeq hp0 hα
  set r := topRemovalSeq p α
  set k := topAlphaQuantile p α
  rw [isPositivelyCorrelatedWithDeg_iff, htop.expectedRemoval_eq]
  have hs1 := summable_expectedDegRemoval hp0 hmean htop.isRemovalSeq
  have hs2 := hmean.mul_right α
  have hs3 := (summable_expectedRemoval hp0 htop.isRemovalSeq).mul_left (k : ℝ)
  have hs4 := (summable_pmf_toReal p).mul_left ((k : ℝ) * α)
  have hcov : expectedDegRemoval p r - α * pmfMean p =
      ∑' j : ℕ, (p j).toReal * ((j : ℝ) - (k : ℝ)) * (r j - α) := by
    have hsum : (∑' j : ℕ, (p j).toReal * ((j : ℝ) - (k : ℝ)) * (r j - α)) =
        (∑' j : ℕ, ((j : ℝ) * (p j).toReal * r j - (j : ℝ) * (p j).toReal * α)) -
          ∑' j : ℕ, ((k : ℝ) * ((p j).toReal * r j) - (k : ℝ) * α * (p j).toReal) := by
      rw [← (hs1.sub hs2).tsum_sub (hs3.sub hs4)]; exact tsum_congr fun j ↦ by ring
    rw [hsum, hs1.tsum_sub hs2, hs3.tsum_sub hs4, ← expectedDegRemoval_def, tsum_mul_right,
      ← pmfMean_def, tsum_mul_left, ← expectedRemoval_def, htop.expectedRemoval_eq,
      tsum_mul_left, tsum_pmf_toReal]
    ring
  suffices 0 ≤ ∑' j : ℕ, (p j).toReal * ((j : ℝ) - (k : ℝ)) * (r j - α) by linarith
  refine tsum_nonneg fun j ↦ ?_
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hrj : r j = 0 := by simp [r, k, hlt]
    have hjk : (j : ℝ) < (k : ℝ) := by exact_mod_cast hlt
    rw [hrj, show (p j).toReal * ((j : ℝ) - (k : ℝ)) * (0 - α) =
      (p j).toReal * (((k : ℝ) - (j : ℝ)) * α) by ring]
    exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by linarith) hα.1.le)
  · simp
  · have hrj : r j = 1 := by
      rw [show r j = topRemovalSeq p α j from rfl, topRemovalSeq_apply]
      split_ifs <;> [omega; omega; rfl]
    have hjk : (k : ℝ) < (j : ℝ) := by exact_mod_cast hgt
    rw [hrj, mul_assoc]
    exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by linarith) (by linarith [hα.2]))

/-- Repaired strict $\eta$-free survival upper bound $\rho(\boldsymbol{r}) < 1 - \alpha$. -/
theorem IsAlphaSeq.giantVertexProp_lt_one_sub_alpha {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) : giantVertexProp p r < 1 - α := by
  have hr := h.isRemovalSeq
  have hpos := h.etaParam_pos hp0 hmean
  have hη := etaParam_mem_Icc hp0 hmean hr
  obtain ⟨i0, _, hpi0⟩ := exists_pos_one_sub_mul_pmf hp0 h
  rw [giantVertexProp_def, h.expectedRemoval_eq]
  have htpos : 0 < ∑' i : ℕ, (1 - r i) * (p i).toReal * (etaParam p r) ^ i :=
    (summable_giant_term hp0 hr hη).tsum_pos (fun i ↦ by
      rcases eq_or_ne i 0 with rfl | hi; · simp [hp0]
      · exact mul_nonneg (mul_nonneg (hr.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hi))
          ENNReal.toReal_nonneg) (pow_nonneg hη.1 i)) i0 (mul_pos hpi0 (pow_pos hpos i0))
  linarith

/-- Repaired $\eta$-free upper bound
$\rho(\boldsymbol{r}) \le \min(1 - \alpha, (1 - \alpha)^2 \mathbb{E}[D])$ for positively
correlated $\alpha$-sequences. -/
theorem IsAlphaSeq.giantVertexProp_le_of_positivelyCorrelated {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hcorr : IsPositivelyCorrelatedWithDeg p r) :
    giantVertexProp p r ≤ min (1 - α) ((1 - α) ^ 2 * pmfMean p) := by
  refine le_min (h.giantVertexProp_lt_one_sub_alpha hp0 hmean).le ?_
  rw [isPositivelyCorrelatedWithDeg_iff, h.expectedRemoval_eq] at hcorr
  have hm := pmfMean_pos hp0 hmean
  have hsub : pmfMean p - expectedDegRemoval p r ≤ (1 - α) * pmfMean p := by linarith
  have hnn : 0 ≤ pmfMean p - expectedDegRemoval p r :=
    sub_nonneg.mpr (expectedDegRemoval_le_pmfMean hp0 hmean h.isRemovalSeq)
  calc giantVertexProp p r ≤ (pmfMean p - expectedDegRemoval p r) ^ 2 / pmfMean p :=
        giantVertexProp_le_sq_div_pmfMean hp0 hmean h.isRemovalSeq
    _ ≤ ((1 - α) * pmfMean p) ^ 2 / pmfMean p := by gcongr
    _ = (1 - α) ^ 2 * pmfMean p := by field_simp [hm.ne']

/-- Repaired $\eta$-free upper bound
$\rho(\bar{\boldsymbol{r}}(\alpha)) \le \min(1 - \alpha, (1 - \alpha)^2 \mathbb{E}[D])$ for top
$\alpha$-proportion vertex removal. -/
theorem giantVertexProp_topRemovalSeq_le {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    giantVertexProp p (topRemovalSeq p α) ≤ min (1 - α) ((1 - α) ^ 2 * pmfMean p) :=
  (isAlphaSeq_topRemovalSeq hp0 hα).giantVertexProp_le_of_positivelyCorrelated hp0 hmean
    (isPositivelyCorrelatedWithDeg_topRemovalSeq hp0 hmean hα)

/-- Summary package of giant vertex and edge proportion bounds for any $\alpha$-sequence `r`. -/
theorem IsAlphaSeq.giant_proportion_bounds {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (h : IsAlphaSeq p α r) :
    (pmfMean p * etaParam p r - expectedDegRemoval p r) * (1 - etaParam p r) ≤
        giantVertexProp p r ∧
      giantVertexProp p r ≤ (pmfMean p - expectedDegRemoval p r) * (1 - etaParam p r) ∧
      giantVertexProp p r ≤ (pmfMean p - expectedDegRemoval p r) ^ 2 / pmfMean p ∧
      giantEdgeProp p r ≤ (pmfMean p - expectedDegRemoval p r) ^ 2 / (2 * pmfMean p) ∧
      giantVertexProp p r < 1 - α ∧
      (IsPositivelyCorrelatedWithDeg p r →
        giantVertexProp p r ≤ min (1 - α) ((1 - α) ^ 2 * pmfMean p)) :=
  ⟨giantVertexProp_ge_mvt hp0 hmean h.isRemovalSeq,
    giantVertexProp_le_mvt hp0 hmean h.isRemovalSeq,
    giantVertexProp_le_sq_div_pmfMean hp0 hmean h.isRemovalSeq,
    giantEdgeProp_le_sq_div_two_pmfMean r hp0 hmean,
    h.giantVertexProp_lt_one_sub_alpha hp0 hmean,
    h.giantVertexProp_le_of_positivelyCorrelated hp0 hmean⟩

/-! ### 4. Supercritical $3$-Regular Counterexample Witnessing the Sign Discrepancy -/

/-- Supercritical $3$-regular random graph witness (`p = PMF.pure 3`, $\alpha = 2 / 5$,
`r = topRemovalSeq p α`) where $\eta_{\boldsymbol{r}} = 2 / 3$ and $\rho(\boldsymbol{r}) = 19 / 45
> 0$, whereas the $-2\mathbb{E}[D r_D]\eta_{\boldsymbol{r}}$ sign slip evaluates to $-53 / 45$ and
the resulting $\eta$-free formulas evaluate to $-9 / 25 < 0 < \rho(\boldsymbol{r})$. -/
theorem pure3_errata_counterexample :
    let p : PMF ℕ := PMF.pure 3
    let α : ℝ := 2 / 5
    let r : ℕ → ℝ := topRemovalSeq p α
    p 0 = 0 ∧ Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) ∧ (1 : ℝ≥0∞) < nuOrigENNReal p ∧
      IsAlphaSeq p α r ∧ IsPositivelyCorrelatedWithDeg p r ∧ etaParam p r = 2 / 3 ∧
      giantVertexProp p r = 19 / 45 ∧ 0 < giantVertexProp p r ∧
      1 - α - 2 * expectedDegRemoval p r * etaParam p r -
          (∑' i : ℕ, (1 - r i) * (p i).toReal * (etaParam p r) ^ i) = -53 / 45 ∧
      1 - α - 2 * (expectedDegRemoval p r) ^ 2 / pmfMean p = -9 / 25 ∧
      1 - α - 2 * α ^ 2 * pmfMean p = -9 / 25 ∧
      1 - α - 2 * (expectedDegRemoval p r) ^ 2 / pmfMean p < giantVertexProp p r ∧
      1 - α - 2 * α ^ 2 * pmfMean p < giantVertexProp p r := by
  let p : PMF ℕ := PMF.pure 3; let α : ℝ := 2 / 5; let r : ℕ → ℝ := topRemovalSeq p α
  have hp0 : p 0 = 0 := PMF.pure_apply_of_ne 3 0 (by decide)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [α]; constructor <;> norm_num
  have hp_toReal : ∀ j : ℕ, (p j).toReal = if j = 3 then 1 else 0 := fun j ↦ by
    dsimp [p]; split_ifs <;> simp [*]
  have hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) :=
    summable_of_ne_finset_zero (s := {3}) fun j hj ↦ by simp at hj; simp [hp_toReal, hj]
  have hdm : pmfMean p = 3 := by
    rw [pmfMean_def, tsum_eq_single 3 fun j hj ↦ by simp [hp_toReal, hj]]; simp [hp_toReal]
  have hnu0 : (1 : ℝ≥0∞) < nuOrigENNReal p := by
    have h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal) :=
      summable_of_ne_finset_zero (s := {3}) fun j hj ↦ by simp at hj; simp [hp_toReal, hj]
    rw [nuOrigENNReal_def, one_lt_nuENNReal_iff_of_secondMoment hp0 hmean isRemovalSeq_zero h2,
      nuReal_def, hdm, tsum_eq_single 3 fun j hj ↦ by simp [hp_toReal, hj]]
    simp [hp_toReal]; norm_num
  have hlt3 : probLt p 3 = 0 := by simp [probLt_def, hp_toReal]
  have hle3 : probLe p 3 = 1 := by simp [probLe_def, hp_toReal]
  have hgt3 : probGt p 3 = 0 := by rw [probGt_def, hle3, sub_self]
  have hge3 : probGe p 3 = 1 := by rw [probGe_def, hlt3, sub_zero]
  have hk3 : topAlphaQuantile p α = 3 :=
    (topAlphaQuantile_unique hp0 hα (by rw [hgt3]; exact hα.1) (by rw [hge3]; exact hα.2.le)).symm
  have hr3 : r 3 = 2 / 5 := by
    change topRemovalSeq p α 3 = 2 / 5
    rw [topRemovalSeq_apply, hk3]; split_ifs <;> [omega; skip; omega]
    rw [hgt3, hp_toReal 3]; dsimp [α]; norm_num
  have hed : expectedDegRemoval p r = 6 / 5 := by
    rw [expectedDegRemoval_def, tsum_eq_single 3 fun j hj ↦ by simp [hp_toReal, hj],
      hp_toReal 3, hr3]; norm_num
  have hnu_r : (1 : ℝ≥0∞) < nuENNReal p r := by
    rw [one_lt_nuENNReal_topRemovalSeq_iff hp0 hmean hα, nuReal_def, hdm,
      tsum_eq_single 3 fun j hj ↦ by simp [hp_toReal, hj]]
    change 1 < ↑3 * (↑3 - 1) * (1 - r 3) * (p 3).toReal / 3
    rw [hp_toReal 3, hr3]; norm_num
  have halpha_r : IsAlphaSeq p α r := isAlphaSeq_topRemovalSeq hp0 hα
  have heta : etaParam p r = 2 / 3 := by
    obtain ⟨s, _, huniq⟩ := halpha_r.etaParam_unique_Ioo hp0 hmean hnu_r
    refine (huniq (etaParam p r) ⟨halpha_r.etaParam_mem_Ioo hp0 hmean hnu_r,
      genFunDeriv_etaParam hp0 hmean halpha_r.isRemovalSeq⟩).trans
      (huniq (2 / 3) ⟨by norm_num, ?_⟩).symm
    have hb : betaParam p r = 9 / 5 := by
      rw [betaParam_eq_of_isAlphaSeq halpha_r, hed]; dsimp [α]; norm_num
    change genFunDeriv p r (2 / 3) = pmfMean p / betaParam p r * (2 / 3)
    rw [genFunDeriv_def, hb, hdm, hed, tsum_eq_single 2 fun i hi ↦ by
      have hi3 : i + 1 ≠ 3 := by omega
      simp [hp_toReal, hi3]]
    rw [show (2 + 1 : ℕ) = 3 from rfl, hp_toReal 3, hr3]; norm_num
  have htsum_eta : (∑' i : ℕ, (1 - r i) * (p i).toReal * (etaParam p r) ^ i) = 8 / 45 := by
    rw [tsum_eq_single 3 fun i hi ↦ by simp [hp_toReal, hi], hp_toReal 3, hr3, heta]; norm_num
  have hrho : giantVertexProp p r = 19 / 45 := by
    rw [giantVertexProp_def, halpha_r.expectedRemoval_eq, htsum_eta]; dsimp [α]; norm_num
  refine ⟨hp0, hmean, hnu0, halpha_r, isPositivelyCorrelatedWithDeg_topRemovalSeq hp0 hmean hα,
    heta, hrho, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [p, α, r] at *
    rw [htsum_eta, hed, heta]; norm_num
  · change 1 - α - 2 * (expectedDegRemoval p r) ^ 2 / pmfMean p = -9 / 25
    rw [hed, hdm]; dsimp [α]; norm_num
  · change 1 - α - 2 * α ^ 2 * pmfMean p = -9 / 25
    rw [hdm]; dsimp [α]; norm_num
  · change 1 - α - 2 * (expectedDegRemoval p r) ^ 2 / pmfMean p < giantVertexProp p r
    rw [hed, hdm, hrho]; dsimp [α]; norm_num
  · change 1 - α - 2 * α ^ 2 * pmfMean p < giantVertexProp p r
    rw [hdm, hrho]; dsimp [α]; norm_num

end Papers.arxiv_2303_16596

end
