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

public import Papers.arxiv_2303_16596.DegreeComparison
public import Papers.arxiv_2303_16596.EpsilonTransform

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Monotonicity and Analytic Regularity of Top and Bottom $\alpha$-Removal

Monotonicity in degree and in $\alpha$, exact piecewise-linear formulas for
$p_j \bar{r}_j(\alpha)$ and $p_j \underline{r}_j(\alpha)$, continuity on $(0, 1)$, left-limits at
$1$, and strict decrease of the supercriticality ratios $\nu_{\bar{\boldsymbol{r}}(\alpha)}$ and
$\nu_{\underline{\boldsymbol{r}}(\alpha)}$ (in both finite and infinite second-moment regimes)
from Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs after centrality-based
vertex removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Definition 1.14
  (`\label{def-vertex-rem-degree}`), Definition 1.15
  (`\label{definition: upper and lower removal alpha sequence}`), Corollary 1.16
  (`\label{alpha critical and size of giant k alpha}`) (lines 289–396).
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal

/-! ### 1. Monotonicity and Piecewise-Linear Formulas for Top/Bottom Removal -/

theorem probLt_mono (p : PMF ℕ) : Monotone (probLt p) := fun _ _ hmn ↦ by
  rw [probLt_def, probLt_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

theorem probLe_mono (p : PMF ℕ) : Monotone (probLe p) := fun _ _ hmn ↦ by
  rw [probLe_def, probLe_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmn))
    fun _ _ _ ↦ ENNReal.toReal_nonneg

theorem probGt_anti (p : PMF ℕ) : Antitone (probGt p) := fun _ _ hmn ↦ by
  rw [probGt_def, probGt_def]; exact sub_le_sub_left (probLe_mono p hmn) 1

theorem probGe_anti (p : PMF ℕ) : Antitone (probGe p) := fun _ _ hmn ↦ by
  rw [probGe_def, probGe_def]; exact sub_le_sub_left (probLt_mono p hmn) 1

theorem probLt_nonneg (p : PMF ℕ) (l : ℕ) : 0 ≤ probLt p l := by
  rw [probLt_def]; exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem probLe_le_one (p : PMF ℕ) (l : ℕ) : probLe p l ≤ 1 := by
  rw [probLe_def, ← tsum_pmf_toReal p]
  exact (summable_pmf_toReal p).sum_le_tsum (Finset.range (l + 1))
    fun _ _ ↦ ENNReal.toReal_nonneg

theorem probGt_nonneg (p : PMF ℕ) (k : ℕ) : 0 ≤ probGt p k := by
  rw [probGt_def]; exact sub_nonneg.mpr (probLe_le_one p k)

theorem topAlphaQuantile_anti {p : PMF ℕ} {α₁ α₂ : ℝ} (hp0 : p 0 = 0)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (_hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hle : α₁ ≤ α₂) :
    topAlphaQuantile p α₂ ≤ topAlphaQuantile p α₁ := by
  obtain ⟨_, hgt₁, _, _⟩ := topAlphaQuantile_spec hp0 hα₁
  rw [topAlphaQuantile_def]
  exact Nat.sInf_le (show 1 - α₂ < probLe p (topAlphaQuantile p α₁) by
    rw [probGt_def] at hgt₁; linarith)

theorem bottomAlphaQuantile_mono {p : PMF ℕ} {α₁ α₂ : ℝ} (hp0 : p 0 = 0)
    (_hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hle : α₁ ≤ α₂) :
    bottomAlphaQuantile p α₁ ≤ bottomAlphaQuantile p α₂ := by
  obtain ⟨_, _, hle₂, _⟩ := bottomAlphaQuantile_spec hp0 hα₂
  rw [bottomAlphaQuantile_def]; exact Nat.sInf_le (hle.trans hle₂)

theorem topRemovalSeq_apply_lt {p : PMF ℕ} {α : ℝ} {j : ℕ} (h : j < topAlphaQuantile p α) :
    topRemovalSeq p α j = 0 := by
  rw [topRemovalSeq_apply, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

theorem topRemovalSeq_apply_eq (p : PMF ℕ) (α : ℝ) :
    topRemovalSeq p α (topAlphaQuantile p α) =
      (α - probGt p (topAlphaQuantile p α)) / (p (topAlphaQuantile p α)).toReal := by
  rw [topRemovalSeq_apply, ite_eq_right_iff.mpr fun hm ↦ absurd hm (lt_irrefl _),
    ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]

theorem topRemovalSeq_apply_gt {p : PMF ℕ} {α : ℝ} {j : ℕ} (h : topAlphaQuantile p α < j) :
    topRemovalSeq p α j = 1 := by
  rw [topRemovalSeq_apply, ite_eq_right_iff.mpr fun hn ↦ absurd hn h.not_gt,
    ite_eq_right_iff.mpr fun hn ↦ absurd hn h.ne']

theorem bottomRemovalSeq_apply_lt {p : PMF ℕ} {α : ℝ} {j : ℕ} (h : j < bottomAlphaQuantile p α) :
    bottomRemovalSeq p α j = 1 := by
  rw [bottomRemovalSeq_apply, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

theorem bottomRemovalSeq_apply_eq (p : PMF ℕ) (α : ℝ) :
    bottomRemovalSeq p α (bottomAlphaQuantile p α) =
      (α - probLt p (bottomAlphaQuantile p α)) / (p (bottomAlphaQuantile p α)).toReal := by
  rw [bottomRemovalSeq_apply, ite_eq_right_iff.mpr fun hm ↦ absurd hm (lt_irrefl _),
    ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]

theorem bottomRemovalSeq_apply_gt {p : PMF ℕ} {α : ℝ} {j : ℕ} (h : bottomAlphaQuantile p α < j) :
    bottomRemovalSeq p α j = 0 := by
  rw [bottomRemovalSeq_apply, ite_eq_right_iff.mpr fun hn ↦ absurd hn h.not_gt,
    ite_eq_right_iff.mpr fun hn ↦ absurd hn h.ne']

theorem topRemovalSeq_mono_deg {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : Monotone (topRemovalSeq p α) := by
  have hr := (isAlphaSeq_topRemovalSeq hp0 hα).isRemovalSeq
  obtain ⟨hk1, _, _, _⟩ := topAlphaQuantile_spec hp0 hα
  intro i j hij; rcases lt_trichotomy i (topAlphaQuantile p α) with hik | rfl | hik
  · rw [topRemovalSeq_apply_lt hik]
    rcases eq_or_ne j 0 with rfl | hj0
    · obtain rfl := Nat.le_zero.mp hij; rw [topRemovalSeq_apply_lt hk1]
    · exact hr.nonneg (Nat.one_le_iff_ne_zero.mpr hj0)
  · rcases eq_or_lt_of_le hij with rfl | hlt; · rfl
    · rw [topRemovalSeq_apply_gt hlt]; exact hr.le_one hk1
  · rw [topRemovalSeq_apply_gt hik, topRemovalSeq_apply_gt (hik.trans_le hij)]

theorem bottomRemovalSeq_anti_deg {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : Antitone (bottomRemovalSeq p α) := by
  have hr := (isAlphaSeq_bottomRemovalSeq hp0 hα).isRemovalSeq
  obtain ⟨hl1, _, _, _⟩ := bottomAlphaQuantile_spec hp0 hα
  intro i j hij; rcases lt_trichotomy j (bottomAlphaQuantile p α) with hjl | rfl | hjl
  · rw [bottomRemovalSeq_apply_lt hjl, bottomRemovalSeq_apply_lt (hij.trans_lt hjl)]
  · rcases eq_or_lt_of_le hij with rfl | hlt; · rfl
    · rw [bottomRemovalSeq_apply_lt hlt]; exact hr.le_one hl1
  · rw [bottomRemovalSeq_apply_gt hjl]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [bottomRemovalSeq_apply_lt hl1]; exact zero_le_one
    · exact hr.nonneg (Nat.one_le_iff_ne_zero.mpr hi0)

/-- Pointwise monotonicity of `topRemovalSeq p · j` on `(0, 1)`. -/
theorem topRemovalSeq_mono_alpha {p : PMF ℕ} {α₁ α₂ : ℝ} (hp0 : p 0 = 0)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hle : α₁ ≤ α₂) (j : ℕ) :
    topRemovalSeq p α₁ j ≤ topRemovalSeq p α₂ j := by
  have hk := topAlphaQuantile_anti hp0 hα₁ hα₂ hle
  obtain ⟨hk1, _, _, _⟩ := topAlphaQuantile_spec hp0 hα₁
  obtain ⟨_, _, _, hpk2⟩ := topAlphaQuantile_spec hp0 hα₂
  have hr1 := (isAlphaSeq_topRemovalSeq hp0 hα₁).isRemovalSeq
  have hr2 := (isAlphaSeq_topRemovalSeq hp0 hα₂).isRemovalSeq
  rcases eq_or_lt_of_le hk with heq | hlt
  · rcases lt_trichotomy j (topAlphaQuantile p α₁) with h | h | h
    · rw [topRemovalSeq_apply_lt h, topRemovalSeq_apply_lt (heq ▸ h)]
    · rw [h, topRemovalSeq_apply_eq, ← heq, topRemovalSeq_apply_eq]
      exact div_le_div_of_nonneg_right (by linarith) hpk2.le
    · rw [topRemovalSeq_apply_gt h, topRemovalSeq_apply_gt (heq ▸ h)]
  · rcases lt_trichotomy j (topAlphaQuantile p α₁) with h | h | h
    · rw [topRemovalSeq_apply_lt h]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [topRemovalSeq_apply_lt (by omega : 0 < topAlphaQuantile p α₂)]
      · exact hr2.nonneg (Nat.one_le_iff_ne_zero.mpr hj0)
    · rw [h, topRemovalSeq_apply_gt hlt]; exact hr1.le_one hk1
    · rw [topRemovalSeq_apply_gt h, topRemovalSeq_apply_gt (hlt.trans h)]

/-- Pointwise monotonicity of `bottomRemovalSeq p · j` on `(0, 1)`. -/
theorem bottomRemovalSeq_mono_alpha {p : PMF ℕ} {α₁ α₂ : ℝ} (hp0 : p 0 = 0)
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) (hle : α₁ ≤ α₂) (j : ℕ) :
    bottomRemovalSeq p α₁ j ≤ bottomRemovalSeq p α₂ j := by
  have hl := bottomAlphaQuantile_mono hp0 hα₁ hα₂ hle
  obtain ⟨hl1, _, _, _⟩ := bottomAlphaQuantile_spec hp0 hα₁
  obtain ⟨_, _, _, hpl2⟩ := bottomAlphaQuantile_spec hp0 hα₂
  have hr1 := (isAlphaSeq_bottomRemovalSeq hp0 hα₁).isRemovalSeq
  have hr2 := (isAlphaSeq_bottomRemovalSeq hp0 hα₂).isRemovalSeq
  rcases eq_or_lt_of_le hl with heq | hlt
  · rcases lt_trichotomy j (bottomAlphaQuantile p α₁) with h | h | h
    · rw [bottomRemovalSeq_apply_lt h, bottomRemovalSeq_apply_lt (heq ▸ h)]
    · rw [h, bottomRemovalSeq_apply_eq, heq, bottomRemovalSeq_apply_eq]
      exact div_le_div_of_nonneg_right (by linarith) hpl2.le
    · rw [bottomRemovalSeq_apply_gt h, bottomRemovalSeq_apply_gt (heq ▸ h)]
  · rcases lt_trichotomy j (bottomAlphaQuantile p α₁) with h | h | h
    · rw [bottomRemovalSeq_apply_lt h, bottomRemovalSeq_apply_lt (h.trans hlt)]
    · rw [h, bottomRemovalSeq_apply_lt hlt]; exact hr1.le_one hl1
    · rw [bottomRemovalSeq_apply_gt h]
      rcases eq_or_ne j 0 with rfl | hj0; · omega
      · exact hr2.nonneg (Nat.one_le_iff_ne_zero.mpr hj0)

theorem nuENNReal_anti {p : PMF ℕ} {r₁ r₂ : ℕ → ℝ} (hle : ∀ j : ℕ, 1 ≤ j → r₁ j ≤ r₂ j) :
    nuENNReal p r₂ ≤ nuENNReal p r₁ := by
  rw [nuENNReal_def, nuENNReal_def]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun j ↦ ?_) _
  rcases eq_or_ne j 0 with rfl | hj0; · simp
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    have hc : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) :=
      mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr (by exact_mod_cast hj1))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hle j hj1) 1) hc

theorem nuENNReal_topRemovalSeq_anti {p : PMF ℕ} (hp0 : p 0 = 0) :
    AntitoneOn (fun α ↦ nuENNReal p (topRemovalSeq p α)) (Set.Ioo 0 1) :=
  fun _ hα₁ _ hα₂ hle ↦ nuENNReal_anti fun j _ ↦ topRemovalSeq_mono_alpha hp0 hα₁ hα₂ hle j

theorem nuENNReal_bottomRemovalSeq_anti {p : PMF ℕ} (hp0 : p 0 = 0) :
    AntitoneOn (fun α ↦ nuENNReal p (bottomRemovalSeq p α)) (Set.Ioo 0 1) :=
  fun _ hα₁ _ hα₂ hle ↦ nuENNReal_anti fun j _ ↦ bottomRemovalSeq_mono_alpha hp0 hα₁ hα₂ hle j

/-- Exact piecewise-linear identity
$p_j \bar{r}_j(\alpha) = \max(0, \min(p_j, \alpha - \mathbb{P}(D > j)))$ for all $j \ge 1$
(and $j = 0$). -/
theorem pmf_mul_topRemovalSeq_eq {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    (p j).toReal * topRemovalSeq p α j = max 0 (min (p j).toReal (α - probGt p j)) := by
  obtain ⟨_, hgt, hge, hpk⟩ := topAlphaQuantile_spec hp0 hα
  set k := topAlphaQuantile p α
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · rw [topRemovalSeq_apply_lt hjk, mul_zero]
    have hle : probLe p j ≤ probLt p k := by
      rw [probLe_def, probLt_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
        fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hnonpos : α - probGt p j ≤ 0 := by
      rw [probGt_def]; rw [probGe_def] at hge; linarith
    rw [min_eq_right (hnonpos.trans ENNReal.toReal_nonneg), max_eq_left hnonpos]
  · rw [topRemovalSeq_apply_eq, mul_div_cancel₀ _ hpk.ne']
    rw [probGe_eq_probGt_add] at hge
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [topRemovalSeq_apply_gt hjk, mul_one]
    have hsum : probLe p k + (p j).toReal ≤ probLe p j := by
      rw [probLe_def, probLe_def]
      have hdisj : Disjoint (Finset.range (k + 1)) {j} := by
        simp [Finset.disjoint_singleton_right, Finset.mem_range]; omega
      rw [← Finset.sum_singleton (fun i ↦ (p i).toReal) j, ← Finset.sum_union hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ ENNReal.toReal_nonneg
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hi ⊢; omega
    have hgt' : (p j).toReal < α - probGt p j := by rw [probGt_def] at hgt ⊢; linarith
    rw [min_eq_left hgt'.le, max_eq_right ENNReal.toReal_nonneg]

/-- Exact piecewise-linear identity
$p_j \underline{r}_j(\alpha) = \max(0, \min(p_j, \alpha - \mathbb{P}(D < j)))$ for all $j \ge 1$
(and $j = 0$). -/
theorem pmf_mul_bottomRemovalSeq_eq {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    (p j).toReal * bottomRemovalSeq p α j = max 0 (min (p j).toReal (α - probLt p j)) := by
  obtain ⟨_, hlt, hle, hpl⟩ := bottomAlphaQuantile_spec hp0 hα
  set l := bottomAlphaQuantile p α
  rcases lt_trichotomy j l with hjl | rfl | hjl
  · rw [bottomRemovalSeq_apply_lt hjl, mul_one]
    have hsum : probLt p j + (p j).toReal ≤ probLt p l := by
      rw [← probLe_eq_probLt_add, probLe_def, probLt_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjl)
        fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hlt' : (p j).toReal < α - probLt p j := by linarith
    rw [min_eq_left hlt'.le, max_eq_right ENNReal.toReal_nonneg]
  · rw [bottomRemovalSeq_apply_eq, mul_div_cancel₀ _ hpl.ne']
    rw [probLe_eq_probLt_add] at hle
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [bottomRemovalSeq_apply_gt hjl, mul_zero]
    have hsum : probLe p l ≤ probLt p j := by
      rw [probLe_def, probLt_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjl)
        fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hnonpos : α - probLt p j ≤ 0 := by linarith
    rw [min_eq_right (hnonpos.trans ENNReal.toReal_nonneg), max_eq_left hnonpos]

/-! ### 2. Continuity, Limits, and Strict Monotonicity of $\nu_{\bar{r}(\alpha)}$ and
$\nu_{\underline{r}(\alpha)}$ -/

private noncomputable def topNuApprox (p : PMF ℕ) (K : ℕ) (α : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (K + 1), (j : ℝ) * ((j : ℝ) - 1) *
    ((p j).toReal - max 0 (min (p j).toReal (α - probGt p j)))) / pmfMean p

private lemma nuReal_topRemovalSeq_eq_topNuApprox {p : PMF ℕ} {a α : ℝ} (hp0 : p 0 = 0)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (haα : a ≤ α) :
    nuReal p (topRemovalSeq p α) = topNuApprox p (topAlphaQuantile p a) α := by
  have hkK : topAlphaQuantile p α ≤ topAlphaQuantile p a := topAlphaQuantile_anti hp0 ha hα haα
  rw [nuReal_def, topNuApprox]; congr 1
  rw [tsum_eq_sum (s := Finset.range (topAlphaQuantile p a + 1)) fun j hj ↦ by
    rw [topRemovalSeq_apply_gt (hkK.trans_lt (not_lt.mp (Finset.mem_range.not.mp hj)))]; simp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pmf_mul_topRemovalSeq_eq hp0 hα j]; ring

theorem continuousOn_nuReal_topRemovalSeq {p : PMF ℕ} (hp0 : p 0 = 0)
    (_hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) :
    ContinuousOn (fun α ↦ nuReal p (topRemovalSeq p α)) (Set.Ioo 0 1) := by
  intro α₀ hα₀
  have ha : α₀ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα₀.1], by linarith [hα₀.2]⟩
  have hcont : Continuous (topNuApprox p (topAlphaQuantile p (α₀ / 2))) := by
    unfold topNuApprox; fun_prop
  have hev : (fun α ↦ nuReal p (topRemovalSeq p α)) =ᶠ[𝓝 α₀]
      topNuApprox p (topAlphaQuantile p (α₀ / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show α₀ ∈ Set.Ioo (α₀ / 2) 1 by
      exact ⟨by linarith [hα₀.1], hα₀.2⟩)] with α hα
    exact nuReal_topRemovalSeq_eq_topNuApprox hp0 ha ⟨ha.1.trans hα.1, hα.2⟩ hα.1.le
  exact (hcont.continuousAt.congr hev.symm).continuousWithinAt

theorem tendsto_nuReal_topRemovalSeq_one_left {p : PMF ℕ} (hp0 : p 0 = 0) :
    Tendsto (fun α ↦ nuReal p (topRemovalSeq p α)) (𝓝[<] 1) (𝓝 0) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  let K := topAlphaQuantile p (1 / 2)
  have hcont : Continuous (topNuApprox p K) := by unfold topNuApprox; fun_prop
  have hval : topNuApprox p K 1 = 0 := by
    unfold topNuApprox; rw [Finset.sum_eq_zero (fun j _ ↦ ?_), zero_div]
    have hle : (p j).toReal ≤ 1 - probGt p j := by
      rw [probGt_def, sub_sub_cancel, probLe_eq_probLt_add]; linarith [probLt_nonneg p j]
    rw [min_eq_left hle, max_eq_right ENNReal.toReal_nonneg, sub_self, mul_zero]
  have hlim : Tendsto (topNuApprox p K) (𝓝[<] 1) (𝓝 0) :=
    hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with α hα
  exact (nuReal_topRemovalSeq_eq_topNuApprox hp0 hhalf ⟨by linarith [hα.1], hα.2⟩ hα.1.le).symm

private lemma sum_range_pmf_mul_topRemovalSeq {p : PMF ℕ} {α : ℝ} {K : ℕ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hkK : topAlphaQuantile p α ≤ K) :
    ∑ j ∈ Finset.range (K + 1), (p j).toReal * topRemovalSeq p α j = α - probGt p K := by
  have hr := (isAlphaSeq_topRemovalSeq hp0 hα).isRemovalSeq
  have hsum := (isAlphaSeq_topRemovalSeq hp0 hα).expectedRemoval_eq
  rw [expectedRemoval_def, ← (summable_expectedRemoval hp0 hr).sum_add_tsum_nat_add (K + 1)]
    at hsum
  have htail : (∑' i : ℕ, (p (i + (K + 1))).toReal * topRemovalSeq p α (i + (K + 1))) =
      probGt p K := by
    have hc : (∑' i : ℕ, (p (i + (K + 1))).toReal * topRemovalSeq p α (i + (K + 1))) =
        ∑' i : ℕ, (p (i + (K + 1))).toReal := tsum_congr fun i ↦ by
      rw [topRemovalSeq_apply_gt (hkK.trans_lt (by omega)), mul_one]
    have hp1 := (summable_pmf_toReal p).sum_add_tsum_nat_add (K + 1)
    rw [tsum_pmf_toReal p] at hp1; rw [hc, probGt_def, probLe_def]; linarith
  linarith

theorem strictAntiOn_nuReal_topRemovalSeq {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) :
    StrictAntiOn (fun α ↦ nuReal p (topRemovalSeq p α))
      {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < nuReal p (topRemovalSeq p α)} := by
  intro α₁ h₁ α₂ h₂ hlt
  have hα₁ := h₁.1; have hα₂ := h₂.1
  let k₁ := topAlphaQuantile p α₁
  have hk2_ge : 2 ≤ topAlphaQuantile p α₂ := by
    by_contra hklt; have hk1 : topAlphaQuantile p α₂ ≤ 1 := by omega
    have h0 : nuReal p (topRemovalSeq p α₂) = 0 := by
      rw [nuReal_def, tsum_congr (fun j ↦ ?_), tsum_zero, zero_div]
      rcases j with _ | _ | j; · simp
      · simp
      · rw [topRemovalSeq_apply_gt (hk1.trans_lt (by omega))]; simp
    linarith [h₂.2]
  have hk21 : topAlphaQuantile p α₂ ≤ k₁ := topAlphaQuantile_anti hp0 hα₁ hα₂ hlt.le
  have hnu_eq : ∀ {α : ℝ}, topAlphaQuantile p α ≤ k₁ → nuReal p (topRemovalSeq p α) =
      (∑ j ∈ Finset.range (k₁ + 1),
        (j : ℝ) * ((j : ℝ) - 1) * (1 - topRemovalSeq p α j) * (p j).toReal) / pmfMean p := by
    intro α hk; rw [nuReal_def]; congr 1
    exact tsum_eq_sum fun j hj ↦ by
      rw [topRemovalSeq_apply_gt (hk.trans_lt (not_lt.mp (Finset.mem_range.not.mp hj)))]; simp
  have hex1 := sum_range_pmf_mul_topRemovalSeq hp0 hα₁ (le_rfl : k₁ ≤ k₁)
  have hex2 := sum_range_pmf_mul_topRemovalSeq hp0 hα₂ hk21
  have hdiff_ge :
      2 * (α₂ - α₁) ≤ ∑ j ∈ Finset.range (k₁ + 1),
        ((j : ℝ) * ((j : ℝ) - 1) * (1 - topRemovalSeq p α₁ j) * (p j).toReal -
          (j : ℝ) * ((j : ℝ) - 1) * (1 - topRemovalSeq p α₂ j) * (p j).toReal) := by
    calc 2 * (α₂ - α₁)
        = ∑ j ∈ Finset.range (k₁ + 1),
            2 * ((p j).toReal * topRemovalSeq p α₂ j - (p j).toReal * topRemovalSeq p α₁ j) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hex2, hex1]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
          rcases lt_or_ge j 2 with hj2 | hj2
          · rw [topRemovalSeq_apply_lt (hj2.trans_le (hk2_ge.trans hk21)),
              topRemovalSeq_apply_lt (hj2.trans_le hk2_ge)]
            simp
          · have hdeg : (2 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) := by
              have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
              nlinarith
            have hmass : 0 ≤ (p j).toReal * topRemovalSeq p α₂ j -
                (p j).toReal * topRemovalSeq p α₁ j :=
              mul_nonneg ENNReal.toReal_nonneg
                (sub_nonneg.mpr (topRemovalSeq_mono_alpha hp0 hα₁ hα₂ hlt.le j)) |>.trans_eq
                (by ring)
            rw [show (j : ℝ) * ((j : ℝ) - 1) * (1 - topRemovalSeq p α₁ j) * (p j).toReal -
                (j : ℝ) * ((j : ℝ) - 1) * (1 - topRemovalSeq p α₂ j) * (p j).toReal =
                (j : ℝ) * ((j : ℝ) - 1) * ((p j).toReal * topRemovalSeq p α₂ j -
                  (p j).toReal * topRemovalSeq p α₁ j) by ring]
            exact mul_le_mul_of_nonneg_right hdeg hmass
  rw [Finset.sum_sub_distrib] at hdiff_ge
  dsimp only; rw [hnu_eq le_rfl, hnu_eq hk21]
  exact div_lt_div_of_pos_right (by linarith) (pmfMean_pos hp0 hmean)

/-- When the second moment diverges, $\nu_{\underline{\boldsymbol{r}}(\alpha)} = \infty$ for all
$\alpha \in (0, 1)$. -/
theorem nuENNReal_bottomRemovalSeq_eq_top_of_not_summable_sq {p : PMF ℕ} {α : ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (h2 : ¬ Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    nuENNReal p (bottomRemovalSeq p α) = ⊤ := by
  have hr := (isAlphaSeq_bottomRemovalSeq hp0 hα).isRemovalSeq
  have hns1 : ¬ Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal) := fun hs ↦
    h2 ((hs.add hmean).congr fun j ↦ by ring)
  have hns2 : ¬ Summable
      (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - bottomRemovalSeq p α j) * (p j).toReal) := by
    intro hs
    have hdiff : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (p j).toReal -
        (j : ℝ) * ((j : ℝ) - 1) * (1 - bottomRemovalSeq p α j) * (p j).toReal) := by
      refine summable_of_ne_finset_zero (s := Finset.range (bottomAlphaQuantile p α + 1))
        fun j hj ↦ ?_
      rw [bottomRemovalSeq_apply_gt (not_lt.mp (Finset.mem_range.not.mp hj))]; ring
    exact hns1 ((hdiff.add hs).congr fun j ↦ by ring)
  have hnum_top : (∑' j : ℕ, ENNReal.ofReal
      ((j : ℝ) * ((j : ℝ) - 1) * (1 - bottomRemovalSeq p α j)) * p j) = ⊤ := by
    by_contra hntop
    refine hns2 ((ENNReal.summable_toReal hntop).congr fun j ↦ ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (nu_coef_nonneg hr j)]
  rw [nuENNReal_def, hnum_top, tsum_ennreal_mul_pmf_eq_ofReal_pmfMean hmean,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

private noncomputable def botNuTerm (p : PMF ℕ) (j : ℕ) (α : ℝ) : ℝ :=
  (j : ℝ) * ((j : ℝ) - 1) * ((p j).toReal - max 0 (min (p j).toReal (α - probLt p j))) /
    pmfMean p

private lemma continuous_botNuSum {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    Continuous (fun α : ℝ ↦ ∑' j : ℕ, botNuTerm p j α) := by
  refine continuous_tsum (u := fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal / pmfMean p)
    (fun j ↦ by unfold botNuTerm; fun_prop) (h2.div_const _) fun j α ↦ ?_
  dsimp only [botNuTerm]
  have hm := pmfMean_pos hp0 hmean
  rcases eq_or_ne j 0 with rfl | hj0; · simp
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
    have hdiff_nn : 0 ≤ (p j).toReal - max 0 (min (p j).toReal (α - probLt p j)) := by
      linarith [max_le ENNReal.toReal_nonneg (min_le_left (p j).toReal (α - probLt p j))]
    have hdiff_le : (p j).toReal - max 0 (min (p j).toReal (α - probLt p j)) ≤ (p j).toReal := by
      linarith [le_max_left (0 : ℝ) (min (p j).toReal (α - probLt p j))]
    have hcoef_nn : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg j) (by linarith)
    have hcoef_le : (j : ℝ) * ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hcoef_nn hdiff_nn) hm.le)]
    exact div_le_div_of_nonneg_right (mul_le_mul hcoef_le hdiff_le hdiff_nn (by positivity)) hm.le

private lemma nuReal_bottomRemovalSeq_eq_botNuSum {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    nuReal p (bottomRemovalSeq p α) = ∑' j : ℕ, botNuTerm p j α := by
  rw [nuReal_def, ← tsum_div_const]
  exact tsum_congr fun j ↦ by
    dsimp only [botNuTerm]; congr 1; rw [← pmf_mul_bottomRemovalSeq_eq hp0 hα j]; ring

theorem continuousOn_nuReal_bottomRemovalSeq {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    ContinuousOn (fun α ↦ nuReal p (bottomRemovalSeq p α)) (Set.Ioo 0 1) :=
  (continuous_botNuSum hp0 hmean h2).continuousOn.congr fun _ hα ↦
    nuReal_bottomRemovalSeq_eq_botNuSum hp0 hα

theorem tendsto_nuReal_bottomRemovalSeq_one_left {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    Tendsto (fun α ↦ nuReal p (bottomRemovalSeq p α)) (𝓝[<] 1) (𝓝 0) := by
  have hval : (∑' j : ℕ, botNuTerm p j 1) = 0 := by
    rw [tsum_congr (fun j ↦ ?_), tsum_zero]
    dsimp only [botNuTerm]
    have hle : (p j).toReal ≤ 1 - probLt p j := by
      rw [← probGe_def, probGe_eq_probGt_add]; linarith [probGt_nonneg p j]
    rw [min_eq_left hle, max_eq_right ENNReal.toReal_nonneg, sub_self, mul_zero, zero_div]
  have hlim : Tendsto (fun α : ℝ ↦ ∑' j : ℕ, botNuTerm p j α) (𝓝[<] 1) (𝓝 0) :=
    hval ▸ (continuous_botNuSum hp0 hmean h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  exact (nuReal_bottomRemovalSeq_eq_botNuSum hp0 hα).symm

/-- On `(0, p₁]`, removing the lowest-degree vertices leaves all degrees `≥ 2` intact, so
`nuReal p (bottomRemovalSeq p α) = nuOrigReal p`. -/
theorem nuReal_bottomRemovalSeq_eq_nuOrigReal {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hle : α ≤ (p 1).toReal) :
    nuReal p (bottomRemovalSeq p α) = nuOrigReal p := by
  have hlt1 : probLt p 1 < α := by
    rw [probLt_def, Finset.range_one, Finset.sum_singleton, hp0, ENNReal.toReal_zero]; exact hα.1
  have hle1 : α ≤ probLe p 1 := by
    rw [probLe_eq_probLt_add, probLt_def, Finset.range_one, Finset.sum_singleton, hp0,
      ENNReal.toReal_zero, zero_add]; exact hle
  have hl1 : bottomAlphaQuantile p α = 1 := (bottomAlphaQuantile_unique hp0 hα hlt1 hle1).symm
  rw [nuReal_def, nuOrigReal_def, nuReal_def]; congr 1
  refine tsum_congr fun j ↦ ?_
  rcases lt_or_ge j 2 with hj2 | hj2
  · rcases j with _ | _ | _ <;> [simp; simp; omega]
  · rw [bottomRemovalSeq_apply_gt (by omega)]

theorem strictAntiOn_nuReal_bottomRemovalSeq {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    StrictAntiOn (fun α ↦ nuReal p (bottomRemovalSeq p α))
      {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ probLt p 2 ≤ α} := by
  intro α₁ h₁ α₂ h₂ hlt
  have hα₁ := h₁.1; have hα₂ := h₂.1
  have hr1 := (isAlphaSeq_bottomRemovalSeq hp0 hα₁).isRemovalSeq
  have hr2 := (isAlphaSeq_bottomRemovalSeq hp0 hα₂).isRemovalSeq
  have hs1 := summable_nu_term_of_secondMoment (p := p) hr1 h2
  have hs2 := summable_nu_term_of_secondMoment (p := p) hr2 h2
  have hsub_r : (∑' j : ℕ, ((p j).toReal * bottomRemovalSeq p α₂ j -
      (p j).toReal * bottomRemovalSeq p α₁ j)) = α₂ - α₁ := by
    rw [(summable_expectedRemoval hp0 hr2).tsum_sub (summable_expectedRemoval hp0 hr1),
      ← expectedRemoval_def, ← expectedRemoval_def,
      (isAlphaSeq_bottomRemovalSeq hp0 hα₂).expectedRemoval_eq,
      (isAlphaSeq_bottomRemovalSeq hp0 hα₁).expectedRemoval_eq]
  have hp1_le : (p 1).toReal ≤ α₁ := by
    have hlt2 : probLt p 2 = (p 1).toReal := by
      rw [probLt_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hp0,
        ENNReal.toReal_zero, zero_add]
    linarith [h₁.2]
  have hterm_le (j : ℕ) :
      2 * ((p j).toReal * bottomRemovalSeq p α₂ j - (p j).toReal * bottomRemovalSeq p α₁ j) ≤
      (j : ℝ) * ((j : ℝ) - 1) * (1 - bottomRemovalSeq p α₁ j) * (p j).toReal -
        (j : ℝ) * ((j : ℝ) - 1) * (1 - bottomRemovalSeq p α₂ j) * (p j).toReal := by
    rcases lt_or_ge j 2 with hj2 | hj2
    · rcases j with _ | _ | _; · simp [hp0]
      · have hone {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hle : (p 1).toReal ≤ α) :
            (p 1).toReal * bottomRemovalSeq p α 1 = (p 1).toReal := by
          rw [pmf_mul_bottomRemovalSeq_eq hp0 hα 1, probLt_def, Finset.range_one,
            Finset.sum_singleton, hp0, ENNReal.toReal_zero, sub_zero, min_eq_left hle,
            max_eq_right ENNReal.toReal_nonneg]
        rw [hone hα₁ hp1_le, hone hα₂ (hp1_le.trans hlt.le)]; simp
      · omega
    · have hdeg : (2 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) := by
        have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        nlinarith
      have hmass : 0 ≤ (p j).toReal * bottomRemovalSeq p α₂ j -
          (p j).toReal * bottomRemovalSeq p α₁ j :=
        (mul_nonneg ENNReal.toReal_nonneg
          (sub_nonneg.mpr (bottomRemovalSeq_mono_alpha hp0 hα₁ hα₂ hlt.le j))).trans_eq (by ring)
      rw [show (j : ℝ) * ((j : ℝ) - 1) * (1 - bottomRemovalSeq p α₁ j) * (p j).toReal -
          (j : ℝ) * ((j : ℝ) - 1) * (1 - bottomRemovalSeq p α₂ j) * (p j).toReal =
          (j : ℝ) * ((j : ℝ) - 1) * ((p j).toReal * bottomRemovalSeq p α₂ j -
            (p j).toReal * bottomRemovalSeq p α₁ j) by ring]
      exact mul_le_mul_of_nonneg_right hdeg hmass
  have htsum_le := ((summable_expectedRemoval hp0 hr2).sub
    (summable_expectedRemoval hp0 hr1)).mul_left 2 |>.tsum_le_tsum hterm_le (hs1.sub hs2)
  rw [tsum_mul_left, hsub_r, hs1.tsum_sub hs2] at htsum_le
  dsimp only; rw [nuReal_def, nuReal_def]
  exact div_lt_div_of_pos_right (by linarith) (pmfMean_pos hp0 hmean)

end Papers.arxiv_2303_16596

end
