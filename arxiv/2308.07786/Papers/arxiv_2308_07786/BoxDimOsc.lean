module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07786.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillation, Total Variation, and Box Dimension Estimates for Continuous Graphs

This module formalizes Section 4.1 of Jiang and Ruan (`arXiv:2308.07786v2`), establishing the
subinterval-splitting and monotonicity properties of level-$k$ total oscillation $O_k(g, [a, b])$,
the trivial lower bound $\underline{\dim}_B(\Gamma g) \ge 1$, Lemma 4.2
($\lim_{k \to \infty} O_k(g, [a, b]) = \mathrm{Var}(g, [a, b])$), Lemma 4.1 (upper and lower box
dimension bounds for $\Gamma g$ in terms of $\limsup$/$\liminf$ of
$\log(O_k(g, [a, b]) + 1) / (k \log N)$), and growth-rate corollaries for downstream sections.
All proofs use standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2308_07786.oscSum_add_eq`,
  `Papers.arxiv_2308_07786.GenAffineFIF.oscSum_add_eq_sum_oscVec`,
  `Papers.arxiv_2308_07786.oscSum_mono`: subinterval decomposition and monotonicity of
  $O_k(g, [a, b])$.
- `Papers.arxiv_2308_07786.isBounded_graphSet`,
  `Papers.arxiv_2308_07786.lowerBoxDim_graphSet_ge_one`: boundedness and $\ge 1$ lower box
  dimension bound for graphs on non-degenerate closed intervals.
- `Papers.arxiv_2308_07786.oscSum_le_eVariationOn`,
  `Papers.arxiv_2308_07786.tendsto_oscSum_eVariationOn`,
  `Papers.arxiv_2308_07786.tendsto_oscSum_atTop_of_eVariationOn_eq_top`,
  `Papers.arxiv_2308_07786.oscSum_le_toReal_eVariationOn`: Lemma 4.2 (`lem:VarOinfty`) and
  corollaries.
- `Papers.arxiv_2308_07786.lowerBoxDim_graphSet_ge_liminf_oscSum`,
  `Papers.arxiv_2308_07786.upperBoxDim_graphSet_le_limsup_oscSum`: Lemma 4.1
  (`lem:box-dim-new`).
- `Papers.arxiv_2308_07786.upperBoxDim_graphSet_le_of_oscSum_le_pow`,
  `Papers.arxiv_2308_07786.upperBoxDim_graphSet_le_one_of_oscSum_le_linear`,
  `Papers.arxiv_2308_07786.hasBoxDim_one_of_boundedVariationOn`,
  `Papers.arxiv_2308_07786.lowerBoxDim_graphSet_ge_of_oscSum_ge_pow`: box-dimension corollaries.
-/

public section

open Set Metric Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_07786

/-! ### Helper Lemmas on $N$-adic Subintervals and Oscillations -/

private lemma continuousOn_subIcc {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (k : ℕ) (j : Fin (N ^ k)) :
    ContinuousOn g (Icc (subIccLeft N a b k j) (subIccRight N a b k j)) := by
  rw [← subIcc_eq_Icc]
  exact hg.mono (subIcc_subset_Icc hN hab k j)

private lemma subIcc_nested {N : ℕ} (hN : 0 < N) (a b : ℝ) (k p : ℕ)
    (j : Fin (N ^ k)) (m : Fin (N ^ p)) :
    subIcc N (subIccLeft N a b k j) (subIccRight N a b k j) p m =
      subIcc N a b (k + p) ⟨j.1 * N ^ p + m.1, by
        calc
          j.1 * N ^ p + m.1 < j.1 * N ^ p + N ^ p := Nat.add_lt_add_left m.isLt _
          _ = (j.1 + 1) * N ^ p := by ring
          _ ≤ N ^ k * N ^ p := Nat.mul_le_mul_right (N ^ p) j.isLt
          _ = N ^ (k + p) := by rw [pow_add]⟩ := by
  have hNk : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne')
  have hNp : (N : ℝ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr hN.ne')
  rw [subIcc_def, subIcc_def, subIccRight_sub_subIccLeft hN, subIccLeft_def]
  congr 1
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_add]
    field_simp [hNk, hNp]
    ring
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_add]
    field_simp [hNk, hNp]
    ring

private lemma exists_mem_subIcc {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    {x : ℝ} (hx : x ∈ Icc a b) : ∃ j : Fin (N ^ k), x ∈ subIcc N a b k j := by
  have hNk_pos : 0 < N ^ k := pow_pos hN k
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨⟨0, hNk_pos⟩, ?_⟩
    have hxa : x = a := le_antisymm hx.2 hx.1
    rw [hxa, subIcc_def]
    simp
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hNkR : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · let j : Fin (N ^ k) := ⟨N ^ k - 1, Nat.sub_lt hNk_pos Nat.zero_lt_one⟩
      have hright : subIccRight N a x k j = x := by
        rw [subIccRight_def]
        have h1 : ((j : ℕ) : ℝ) + 1 = (N : ℝ) ^ k := by
          dsimp only [j]
          rw [Nat.cast_sub hNk_pos, Nat.cast_pow, Nat.cast_one]
          ring
        rw [h1, div_self hNkR.ne', one_mul]
        ring
      refine ⟨j, ?_⟩
      rw [subIcc_eq_Icc]
      exact ⟨(subIccLeft_le_subIccRight hab k j).trans_eq hright, hright.ge⟩
    · let t : ℝ := (x - a) / (b - a) * (N : ℝ) ^ k
      have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hba.le) hNkR.le
      have ht_lt : t < (N : ℝ) ^ k := by
        have hfrac : (x - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith)
        simpa [t] using mul_lt_mul_of_pos_right hfrac hNkR
      let m : ℕ := ⌊t⌋₊
      have hm_lt : m < N ^ k := by
        have : (m : ℝ) < (N : ℝ) ^ k := (Nat.floor_le ht0).trans_lt ht_lt
        exact_mod_cast this
      refine ⟨⟨m, hm_lt⟩, ?_⟩
      rw [subIcc_def]
      constructor
      · have hdiv : (m : ℝ) / (N : ℝ) ^ k ≤ (x - a) / (b - a) :=
          (div_le_iff₀ hNkR).mpr (Nat.floor_le ht0)
        have hmul := mul_le_mul_of_nonneg_right hdiv hba.le
        rw [div_mul_cancel₀ _ hba.ne'] at hmul
        linarith
      · have hdiv : (x - a) / (b - a) ≤ ((m : ℝ) + 1) / (N : ℝ) ^ k :=
          (le_div_iff₀ hNkR).mpr (Nat.lt_floor_add_one t).le
        have hmul := mul_le_mul_of_nonneg_right hdiv hba.le
        rw [div_mul_cancel₀ _ hba.ne'] at hmul
        linarith

private lemma subIccRight_eq_subIccLeft_succ {N : ℕ} (a b : ℝ) (k : ℕ)
    {j : Fin (N ^ k)} (hj : j.1 + 1 < N ^ k) :
    subIccRight N a b k j = subIccLeft N a b k ⟨j.1 + 1, hj⟩ := by
  rw [subIccRight_def, subIccLeft_def]
  simp only [Nat.cast_add, Nat.cast_one]

private lemma abs_sub_le_sum_osc_Icc {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (k : ℕ)
    {p q : Fin (N ^ k)} (hpq : p ≤ q) {x y : ℝ}
    (hx : x ∈ subIcc N a b k p) (hy : y ∈ subIcc N a b k q) :
    |g x - g y| ≤ ∑ r ∈ Finset.Icc p q, osc g (subIcc N a b k r) := by
  have hbdd : ∀ r : Fin (N ^ k), Bornology.IsBounded (g '' subIcc N a b k r) := fun r ↦
    ((isCompact_subIcc N a b k r).image_of_continuousOn
      (hg.mono (subIcc_subset_Icc hN hab k r))).isBounded
  suffices h : ∀ d : ℕ, ∀ p q : Fin (N ^ k), p.1 + d = q.1 →
      ∀ x ∈ subIcc N a b k p, ∀ y ∈ subIcc N a b k q,
        |g x - g y| ≤ ∑ r ∈ Finset.Icc p q, osc g (subIcc N a b k r) by
    exact h (q.1 - p.1) p q (Nat.add_sub_of_le hpq) x hx y hy
  intro d
  induction d with
  | zero =>
    intro p q hpq' x hx y hy
    have heq : p = q := Fin.ext (by omega)
    subst heq
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact abs_sub_le_osc (hbdd p) hx hy
  | succ d ih =>
    intro p q hpq' x hx y hy
    have hq_pred_lt : p.1 + d < N ^ k := by omega
    let q' : Fin (N ^ k) := ⟨p.1 + d, hq_pred_lt⟩
    have hq_eq : q = ⟨q'.1 + 1, by dsimp only [q']; omega⟩ := Fin.ext (by dsimp only [q']; omega)
    let z : ℝ := subIccLeft N a b k q
    have hz_q : z ∈ subIcc N a b k q := by
      rw [subIcc_eq_Icc]
      exact ⟨le_rfl, subIccLeft_le_subIccRight hab k q⟩
    have hz_q' : z ∈ subIcc N a b k q' := by
      have hzeq : z = subIccRight N a b k q' := by
        dsimp only [z]
        rw [hq_eq, subIccRight_eq_subIccLeft_succ]
      rw [hzeq, subIcc_eq_Icc]
      exact ⟨subIccLeft_le_subIccRight hab k q', le_rfl⟩
    have h1 : |g x - g z| ≤ ∑ r ∈ Finset.Icc p q', osc g (subIcc N a b k r) :=
      ih p q' rfl x hx z hz_q'
    have h2 : |g z - g y| ≤ osc g (subIcc N a b k q) := abs_sub_le_osc (hbdd q) hz_q hy
    have hsplit : Finset.Icc p q = insert q (Finset.Icc p q') := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, q']
      omega
    have hq_not_mem : q ∉ Finset.Icc p q' := by
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val, q']
      omega
    calc
      |g x - g y| = |(g x - g z) + (g z - g y)| := by ring_nf
      _ ≤ |g x - g z| + |g z - g y| := abs_add_le _ _
      _ ≤ (∑ r ∈ Finset.Icc p q', osc g (subIcc N a b k r)) + osc g (subIcc N a b k q) :=
        add_le_add h1 h2
      _ = ∑ r ∈ Finset.Icc p q, osc g (subIcc N a b k r) := by
        rw [hsplit, Finset.sum_insert hq_not_mem, add_comm]

private lemma exists_min_max_osc {g : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc c d)) :
    ∃ x_min ∈ Icc c d, ∃ x_max ∈ Icc c d,
      (∀ x ∈ Icc c d, g x_min ≤ g x ∧ g x ≤ g x_max) ∧
      osc g (Icc c d) = g x_max - g x_min := by
  have hne : (Icc c d).Nonempty := ⟨c, le_rfl, hcd⟩
  obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg
  obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg
  have hle : g x_min ≤ g x_max := hmin hx_max
  have hbdd : Bornology.IsBounded (g '' Icc c d) :=
    (isCompact_Icc.image_of_continuousOn hg).isBounded
  refine ⟨x_min, hx_min, x_max, hx_max, fun x hx ↦ ⟨hmin hx, hmax hx⟩, le_antisymm ?_ ?_⟩
  · refine osc_le_of_forall_abs_sub_le (sub_nonneg.mpr hle) fun x hx y hy ↦ ?_
    have hx1 : g x_min ≤ g x := hmin hx
    have hx2 : g x ≤ g x_max := hmax hx
    have hy1 : g x_min ≤ g y := hmin hy
    have hy2 : g y ≤ g x_max := hmax hy
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · calc
      g x_max - g x_min = |g x_max - g x_min| := (abs_of_nonneg (sub_nonneg.mpr hle)).symm
      _ ≤ osc g (Icc c d) := abs_sub_le_osc hbdd hx_max hx_min

/-! ### Subinterval-Splitting and Monotonicity of `oscSum` -/

/-- Level-$(k + p)$ total oscillation decomposes as the sum of level-$p$ total oscillations over
the $N^k$ level-$k$ subintervals. -/
theorem oscSum_add_eq {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) (a b : ℝ) (k p : ℕ) :
    oscSum N g a b (k + p) =
      ∑ j : Fin (N ^ k), oscSum N g (subIccLeft N a b k j) (subIccRight N a b k j) p := by
  rw [oscSum_def]
  simp only [oscSum_def]
  have hpow : N ^ (k + p) = N ^ k * N ^ p := pow_add N k p
  let e : Fin (N ^ k) × Fin (N ^ p) ≃ Fin (N ^ (k + p)) :=
    finProdFinEquiv.trans (finCongr hpow.symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have he : e (j, m) = ⟨j.1 * N ^ p + m.1, by
      calc
        j.1 * N ^ p + m.1 < j.1 * N ^ p + N ^ p := Nat.add_lt_add_left m.isLt _
        _ = (j.1 + 1) * N ^ p := by ring
        _ ≤ N ^ k * N ^ p := Nat.mul_le_mul_right (N ^ p) j.isLt
        _ = N ^ (k + p) := by rw [pow_add]⟩ := by
    ext
    simp [e, finProdFinEquiv]
    ring
  rw [he, subIcc_nested hN a b k p j m]

/-- Specialization of `oscSum_add_eq` to `GenAffineFIF.oscVec`. -/
theorem GenAffineFIF.oscSum_add_eq_sum_oscVec (G : GenAffineFIF) (g : ℝ → ℝ) (k p : ℕ) :
    oscSum G.N g G.x₀ G.xN (k + p) = ∑ j : Fin (G.N ^ k), G.oscVec g k p j := by
  rw [oscSum_add_eq G.N_pos]
  simp only [GenAffineFIF.oscVec_apply]

/-- Total oscillation $k \mapsto O_k(g, [a, b])$ is monotone increasing for continuous $g$ on
$[a, b]$. -/
theorem oscSum_mono {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) : Monotone (oscSum N g a b) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [oscSum_add_eq hN g a b k 1, oscSum_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [subIcc_eq_Icc, oscSum_def]
  have hcd := subIccLeft_le_subIccRight hab k j
  have hgc := continuousOn_subIcc hN hab hg k j
  refine osc_le_of_forall_abs_sub_le (Finset.sum_nonneg fun _ _ ↦ osc_nonneg g _) fun x hx y hy ↦ ?_
  obtain ⟨px, hpx⟩ := exists_mem_subIcc hN hcd 1 hx
  obtain ⟨py, hpy⟩ := exists_mem_subIcc hN hcd 1 hy
  rcases le_total px py with hle | hle
  · exact (abs_sub_le_sum_osc_Icc hN hcd hgc 1 hle hpx hpy).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ osc_nonneg g _)
  · rw [abs_sub_comm]
    exact (abs_sub_le_sum_osc_Icc hN hcd hgc 1 hle hpy hpx).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ osc_nonneg g _)

/-! ### Boundedness and Lower Box Dimension $\ge 1$ of Continuous Graphs -/

private lemma isCompact_graphSet {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) :
    IsCompact (graphSet g a b) := by
  rw [graphSet_def]
  exact isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hg)

/-- The graph of a continuous function on a closed interval $[a, b]$ is bounded in
$\mathbb{R} \times \mathbb{R}$. -/
theorem isBounded_graphSet {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) :
    Bornology.IsBounded (graphSet g a b) :=
  (isCompact_graphSet hg).isBounded

private lemma lowerBoxDim_Icc_eq_one {a b : ℝ} (hab : a < b) :
    Metric.lowerBoxDim (Icc a b) = 1 := by
  let φ : ℝ → ℝ := fun t ↦ a + t * (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have himg : φ '' Icc (0 : ℝ) 1 = Icc a b := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro x ⟨hx1, hx2⟩
      refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx1) hba.le,
        (div_le_one hba).mpr (by linarith)⟩, ?_⟩
      dsimp only [φ]
      rw [div_mul_cancel₀ _ hba.ne']
      ring
  have hbilip : BiLipschitzOnWith (Real.toNNReal (b - a)⁻¹) (Real.toNNReal (b - a)) φ
      (Icc (0 : ℝ) 1) := by
    rw [biLipschitzOnWith_iff_dist]
    intro x _ y _
    have hdist : dist (φ x) (φ y) = (b - a) * dist x y := by
      rw [Real.dist_eq, Real.dist_eq]
      dsimp only [φ]
      have : a + x * (b - a) - (a + y * (b - a)) = (b - a) * (x - y) := by ring
      rw [this, abs_mul, abs_of_pos hba]
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hba.le), Real.coe_toNNReal _ hba.le, hdist]
    exact ⟨by rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul], le_rfl⟩
  rw [← himg, hbilip.lowerBoxDim_image, Metric.lowerBoxDim_Icc_zero_one]

/-- The lower box dimension of the graph of any function on a non-degenerate closed interval
$[a, b]$ ($a < b$) is at least $1$. -/
theorem lowerBoxDim_graphSet_ge_one {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    (1 : ℝ≥0∞) ≤ Metric.lowerBoxDim (graphSet g a b) := by
  have hanti : AntilipschitzOnWith 1 (fun x ↦ (x, g x)) (Icc a b) := by
    rw [antilipschitzOnWith_iff_le_mul_dist]
    intro x _ y _
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact le_max_left _ _
  have hle : Metric.lowerBoxDim (Icc a b) ≤ Metric.lowerBoxDim (graphSet g a b) := by
    rw [Metric.lowerBoxDim_def, Metric.lowerBoxDim_def]
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ iInf₂_le_of_le s ⟨C, ?_⟩ le_rfl
    rw [Metric.hasLowerBoxScaling_iff] at hC ⊢
    refine ⟨isBounded_Icc a b, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 hδ
    have hcov' : Metric.coveringNumber ε (Icc a b) ≤ Metric.coveringNumber ε (graphSet g a b) := by
      simpa only [one_mul, graphSet_def] using
        Metric.coveringNumber_le_image_of_antilipschitzOnWith (ε := ε) hanti
    exact ⟨ε, hε0, hεδ, (ENat.toENNReal_mono hcov').trans hcov⟩
  rwa [lowerBoxDim_Icc_eq_one hab] at hle

/-! ### Lemma 2.1: Oscillation Limit Equals Total Variation (`lem:VarOinfty`) -/

/-- Each level-$k$ total oscillation is bounded above by the total variation on $[a, b]$. -/
theorem oscSum_le_eVariationOn {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (k : ℕ) :
    ENNReal.ofReal (oscSum N g a b k) ≤ eVariationOn g (Icc a b) := by
  rw [oscSum_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ osc_nonneg g _]
  have hterm : ∀ j : Fin (N ^ k),
      ENNReal.ofReal (osc g (subIcc N a b k j)) ≤ eVariationOn g (subIcc N a b k j) := fun j ↦ by
    rw [subIcc_eq_Icc]
    obtain ⟨x_min, hx_min, x_max, hx_max, hminmax, hosc⟩ :=
      exists_min_max_osc (subIccLeft_le_subIccRight hab k j) (continuousOn_subIcc hN hab hg k j)
    have hdist : osc g (Icc (subIccLeft N a b k j) (subIccRight N a b k j)) =
        dist (g x_max) (g x_min) := by
      rw [hosc, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hminmax x_max hx_max).1)]
    rw [hdist, ← edist_dist]
    exact eVariationOn.edist_le g hx_max hx_min
  let E : ℕ → ℝ := fun i ↦ a + (i : ℝ) / (N : ℝ) ^ k * (b - a)
  have hE_mono : Monotone E := by
    intro i₁ i₂ hle
    dsimp only [E]
    have hdiv : (i₁ : ℝ) / (N : ℝ) ^ k ≤ (i₂ : ℝ) / (N : ℝ) ^ k :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab)]
  have hE0 : E 0 = a := by simp [E]
  have hEN : E (N ^ k) = b := by
    have hNk : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne')
    dsimp only [E]
    rw [Nat.cast_pow, div_self hNk, one_mul]
    ring
  have hsub_eq : ∀ j : Fin (N ^ k), subIcc N a b k j = Icc (E j.1) (E (j.1 + 1)) := fun j ↦ by
    rw [subIcc_def]
    simp [E]
  calc
    ∑ j : Fin (N ^ k), ENNReal.ofReal (osc g (subIcc N a b k j))
      ≤ ∑ j : Fin (N ^ k), eVariationOn g (subIcc N a b k j) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ i ∈ Finset.range (N ^ k), eVariationOn g (Icc (E i) (E (i + 1))) := by
        simp_rw [hsub_eq]
        exact Fin.sum_univ_eq_sum_range (fun i ↦ eVariationOn g (Icc (E i) (E (i + 1)))) (N ^ k)
    _ = eVariationOn g (Icc (E 0) (E (N ^ k))) := eVariationOn.sum' g hE_mono
    _ = eVariationOn g (Icc a b) := by rw [hE0, hEN]

private lemma sum_Ico_telescope {M : ℕ} (f : Fin M → ℝ) (α : ℕ → Fin M) :
    ∀ n : ℕ, MonotoneOn α (Iic n) →
      ∑ i ∈ Finset.range n, ∑ r ∈ Finset.Ico (α i) (α (i + 1)), f r =
        ∑ r ∈ Finset.Ico (α 0) (α n), f r := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hmono
    rw [Finset.sum_range_succ, ih (hmono.mono (Iic_subset_Iic.mpr (Nat.le_succ n)))]
    have h0n : α 0 ≤ α n :=
      hmono (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr (Nat.le_succ n)) (Nat.zero_le n)
    have hnn1 : α n ≤ α (n + 1) :=
      hmono (mem_Iic.mpr (Nat.le_succ n)) (mem_Iic.mpr le_rfl) (Nat.le_succ n)
    have hdisj : Disjoint (Finset.Ico (α 0) (α n)) (Finset.Ico (α n) (α (n + 1))) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_Ico] at hr1 hr2
      exact absurd (hr1.2.trans_le hr2.1) (lt_irrefl _)
    have hunion : Finset.Ico (α 0) (α n) ∪ Finset.Ico (α n) (α (n + 1)) =
        Finset.Ico (α 0) (α (n + 1)) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans_le hnn1⟩
        · exact ⟨h0n.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases lt_or_ge r (α n) with hlt | hge
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hge, h2⟩
    rw [← Finset.sum_union hdisj, hunion]

/-- For a continuous function $g$ on a non-degenerate closed interval $[a, b]$ and integer
$N \ge 2$, the level-$k$ total oscillation $O_k(g, [a, b])$ converges to the total variation
$\mathrm{Var}(g, [a, b])$ in $[0, \infty]$ as $k \to \infty$. -/
theorem tendsto_oscSum_eVariationOn {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun k ↦ ENNReal.ofReal (oscSum N g a b k)) atTop (𝓝 (eVariationOn g (Icc a b))) := by
  have hNpos : 0 < N := by omega
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hmono : Monotone (fun k ↦ ENNReal.ofReal (oscSum N g a b k)) :=
    fun _ _ h ↦ ENNReal.ofReal_le_ofReal (oscSum_mono hNpos hab.le hg h)
  suffices hsup : ⨆ k, ENNReal.ofReal (oscSum N g a b k) = eVariationOn g (Icc a b) by
    rw [← hsup]
    exact tendsto_atTop_iSup hmono
  refine le_antisymm (iSup_le fun k ↦ oscSum_le_eVariationOn hNpos hab.le hg k) ?_
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, hu_strict, hu_mem⟩ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hunif := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif ((δ : ℝ) / (n : ℝ)) (div_pos hδ_pos hnR_pos)
  have hrange_ne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn_pos.ne'
  let δ₂ : ℝ := (Finset.range n).inf' hrange_ne fun i ↦ u (i + 1) - u i
  have hδ₂_pos : 0 < δ₂ := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    exact sub_pos.mpr (hu_strict (mem_Iic.mpr (Nat.le_of_lt hi)) (mem_Iic.mpr hi)
      (Nat.lt_succ_self i))
  have hmesh_tendsto : Tendsto (fun k : ℕ ↦ (b - a) * ((N : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
        (inv_lt_one_of_one_lt₀ hN_gt_one))
  obtain ⟨k, hk_mesh⟩ :=
    (hmesh_tendsto.eventually (gt_mem_nhds (lt_min hδ₁_pos hδ₂_pos))).exists
  have hlen_lt : (b - a) / (N : ℝ) ^ k < min δ₁ δ₂ := by
    simpa only [div_eq_mul_inv, inv_pow] using hk_mesh
  have hlen_lt1 : (b - a) / (N : ℝ) ^ k < δ₁ := hlen_lt.trans_le (min_le_left _ _)
  have hlen_lt2 : (b - a) / (N : ℝ) ^ k < δ₂ := hlen_lt.trans_le (min_le_right _ _)
  have hex : ∀ i : ℕ, ∃ j : Fin (N ^ k), i ≤ n → u i ∈ subIcc N a b k j := fun i ↦ by
    by_cases hi : i ≤ n
    · obtain ⟨j, hj⟩ := exists_mem_subIcc hNpos hab.le k (hu_mem i hi)
      exact ⟨j, fun _ ↦ hj⟩
    · exact ⟨⟨0, pow_pos hNpos k⟩, fun h ↦ absurd h hi⟩
  choose α hα using hex
  have hα_strict : ∀ i < n, α i < α (i + 1) := fun i hi ↦ by
    have hui : u i ∈ subIcc N a b k (α i) := hα i (Nat.le_of_lt hi)
    have hui1 : u (i + 1) ∈ subIcc N a b k (α (i + 1)) := hα (i + 1) hi
    rw [subIcc_eq_Icc] at hui hui1
    by_contra hnot
    push Not at hnot
    have hgap : δ₂ ≤ u (i + 1) - u i :=
      Finset.inf'_le (f := fun j ↦ u (j + 1) - u j) (Finset.mem_range.mpr hi)
    have hdiff_le : u (i + 1) - u i ≤ (b - a) / (N : ℝ) ^ k := by
      have h3 : subIccRight N a b k (α (i + 1)) ≤ subIccRight N a b k (α i) := by
        rw [subIccRight_def, subIccRight_def]
        have hcast : ((α (i + 1) : ℕ) : ℝ) + 1 ≤ ((α i : ℕ) : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hnot 1
        have hdiv := div_le_div_of_nonneg_right hcast (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ k)
        linarith [mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab.le)]
      linarith [hui1.2, hui.1, subIccRight_sub_subIccLeft hNpos a b k (α i)]
    linarith
  have hα_mono : MonotoneOn α (Iic n) := by
    intro i hi j hj hij
    rw [mem_Iic] at hi hj
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.le_of_lt hj)).trans (hα_strict m hj).le
  have hosc_small : ∀ j : Fin (N ^ k), osc g (subIcc N a b k j) ≤ (δ : ℝ) / (n : ℝ) := fun j ↦ by
    refine osc_le_of_forall_abs_sub_le (div_nonneg hδ_pos.le hnR_pos.le) fun x hx y hy ↦ ?_
    have hxy : dist x y < δ₁ := by
      calc
        dist x y ≤ Metric.diam (subIcc N a b k j) :=
          Metric.dist_le_diam_of_mem (isCompact_subIcc N a b k j).isBounded hx hy
        _ = (b - a) / (N : ℝ) ^ k := diam_subIcc hNpos hab.le k j
        _ < δ₁ := hlen_lt1
    have hgx := hδ₁ x (subIcc_subset_Icc hNpos hab.le k j hx)
      y (subIcc_subset_Icc hNpos hab.le k j hy) hxy
    rw [Real.dist_eq] at hgx
    exact hgx.le
  have hreal_bound :
      ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ≤ oscSum N g a b k + (δ : ℝ) := by
    calc
      ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|
        = ∑ i ∈ Finset.range n, |g (u i) - g (u (i + 1))| :=
          Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
      _ ≤ ∑ i ∈ Finset.range n,
            ∑ r ∈ Finset.Icc (α i) (α (i + 1)), osc g (subIcc N a b k r) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          exact abs_sub_le_sum_osc_Icc hNpos hab.le hg k (hα_strict i hi).le
            (hα i (Nat.le_of_lt hi)) (hα (i + 1) hi)
      _ = ∑ i ∈ Finset.range n,
            ((∑ r ∈ Finset.Ico (α i) (α (i + 1)), osc g (subIcc N a b k r)) +
              osc g (subIcc N a b k (α (i + 1)))) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hlt := hα_strict i hi
          have hins : Finset.Icc (α i) (α (i + 1)) =
              insert (α (i + 1)) (Finset.Ico (α i) (α (i + 1))) := by
            ext r
            simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
            constructor
            · rintro ⟨h1, h2⟩
              rcases eq_or_lt_of_le h2 with rfl | hlt'
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, hlt'⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨hlt.le, le_rfl⟩
              · exact ⟨h1, h2.le⟩
          rw [hins, Finset.sum_insert (by simp), add_comm]
      _ = (∑ i ∈ Finset.range n,
            ∑ r ∈ Finset.Ico (α i) (α (i + 1)), osc g (subIcc N a b k r)) +
          ∑ i ∈ Finset.range n, osc g (subIcc N a b k (α (i + 1))) := Finset.sum_add_distrib
      _ = (∑ r ∈ Finset.Ico (α 0) (α n), osc g (subIcc N a b k r)) +
          ∑ i ∈ Finset.range n, osc g (subIcc N a b k (α (i + 1))) := by
          rw [sum_Ico_telescope (fun r ↦ osc g (subIcc N a b k r)) α n hα_mono]
      _ ≤ oscSum N g a b k + ∑ _i ∈ Finset.range n, ((δ : ℝ) / (n : ℝ)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ hosc_small (α (i + 1)))
          rw [oscSum_def]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ osc_nonneg g _
      _ = oscSum N g a b k + (δ : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hnR_pos.ne']
  calc
    ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal |g (u (i + 1)) - g (u i)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, Real.dist_eq]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm
    _ ≤ ENNReal.ofReal (oscSum N g a b k + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal (oscSum N g a b k) + (δ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (oscSum_nonneg _ _ _ _ _) hδ_pos.le, ENNReal.ofReal_coe_nnreal]
    _ ≤ (⨆ m, ENNReal.ofReal (oscSum N g a b m)) + (δ : ℝ≥0∞) :=
        add_le_add (le_iSup (fun m ↦ ENNReal.ofReal (oscSum N g a b m)) k) le_rfl

/-- If $g$ is continuous on $[a, b]$ with infinite total variation, then
$O_k(g, [a, b]) \to \infty$ as $k \to \infty$. -/
theorem tendsto_oscSum_atTop_of_eVariationOn_eq_top {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (hvar : eVariationOn g (Icc a b) = ⊤) :
    Tendsto (oscSum N g a b) atTop atTop := by
  have ht := tendsto_oscSum_eVariationOn hN hab hg
  rw [hvar] at ht
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hB_lt : ENNReal.ofReal (max M 0 + 1) < ⊤ := ENNReal.ofReal_lt_top
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.eventually (Ioi_mem_nhds hB_lt))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlt : ENNReal.ofReal (max M 0 + 1) < ENNReal.ofReal (oscSum N g a b k) := hK k hk
  have hreal : max M 0 + 1 < oscSum N g a b k :=
    (ENNReal.ofReal_lt_ofReal_iff (by
      by_contra hnot
      push Not at hnot
      have h0 : oscSum N g a b k = 0 := le_antisymm hnot (oscSum_nonneg _ _ _ _ _)
      rw [h0, ENNReal.ofReal_zero] at hlt
      exact not_lt_of_ge zero_le hlt)).mp hlt
  linarith [le_max_left M 0]

/-- If $g$ is continuous and of bounded variation on $[a, b]$, then every level-$k$ total
oscillation is bounded by the finite real total variation. -/
theorem oscSum_le_toReal_eVariationOn {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hbv : BoundedVariationOn g (Icc a b)) (k : ℕ) :
    oscSum N g a b k ≤ (eVariationOn g (Icc a b)).toReal := by
  have hto := ENNReal.toReal_mono hbv (oscSum_le_eVariationOn hN hab hg k)
  rwa [ENNReal.toReal_ofReal (oscSum_nonneg _ _ _ _ _)] at hto

/-! ### Lemma 2.2: Box Dimension Bounds via Oscillation (`lem:box-dim-new`) -/

private lemma coveringNumber_ne_top_of_isCompact {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsCompact A) {ε : ℝ≥0} (hε : 0 < ε) : Metric.coveringNumber ε A ≠ ⊤ := by
  obtain ⟨C, hCA, hCfin, hCcov⟩ := Metric.exists_finite_isCover_of_isCompact hε.ne' hA
  exact ne_top_of_le_ne_top (Set.encard_lt_top_iff.mpr hCfin).ne
    (hCcov.coveringNumber_le_encard hCA)

private lemma packingNumber_ne_top_of_isCompact {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsCompact A) {ε : ℝ≥0} (hε : 0 < ε) : Metric.packingNumber ε A ≠ ⊤ := by
  have htwo : 2 * (ε / 2) = ε := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div]
    ring
  have hle : Metric.packingNumber ε A ≤ Metric.coveringNumber (ε / 2) A := by
    conv_lhs => rw [← htwo]
    exact (Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A).trans
      (Metric.externalCoveringNumber_le_coveringNumber (ε / 2) A)
  exact ne_top_of_le_ne_top (coveringNumber_ne_top_of_isCompact hA (half_pos hε)) hle

private lemma packingNumber_anti_of_ne_top {X : Type*} [PseudoMetricSpace X] {A : Set X}
    {ε₁ ε₂ : ℝ≥0} (h : ε₁ ≤ ε₂) (hfin : Metric.packingNumber ε₂ A ≠ ⊤) :
    Metric.packingNumber ε₂ A ≤ Metric.packingNumber ε₁ A := by
  obtain ⟨C, hCA, _, hsep, hcard⟩ := Metric.exists_set_encard_eq_packingNumber hfin
  rw [← hcard]
  refine Metric.IsSeparated.encard_le_packingNumber hCA fun x hx y hy hxy ↦ ?_
  exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr h) (hsep hx hy hxy)

private lemma tendsto_const_div_mul (C L : ℝ) :
    Tendsto (fun k : ℕ ↦ C / ((k : ℝ) * L)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (C / L) * (1 / (k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact h1.congr fun k ↦ by ring

private lemma tendsto_ofReal_const_div_mul (C L : ℝ) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C / ((k : ℝ) * L))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_div_mul C L)

private lemma limsup_le_add_of_eventually_le_add_zero {u w v : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hle : ∀ᶠ k in atTop, u k ≤ c + w k + v k) (hv : Tendsto v atTop (𝓝 0)) :
    limsup u atTop ≤ c + limsup w atTop := by
  refine le_of_forall_gt fun b hb ↦ ?_
  by_cases hc : c = ⊤
  · rw [hc, top_add] at hb
    exact absurd hb not_top_lt
  by_cases hw : limsup w atTop = ⊤
  · rw [hw, add_top] at hb
    exact absurd hb not_top_lt
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
  have hdiff_pos : 0 < (t : ℝ≥0∞) - (c + limsup w atTop) := tsub_pos_of_lt hlt
  let ε : ℝ≥0∞ := ((t : ℝ≥0∞) - (c + limsup w atTop)) / 2
  have hε_pos : 0 < ε := ENNReal.div_pos hdiff_pos.ne' (by norm_num)
  have h2ε : ε + ε = (t : ℝ≥0∞) - (c + limsup w atTop) := ENNReal.add_halves _
  have hev_w : ∀ᶠ k in atTop, w k < limsup w atTop + ε :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hw hε_pos.ne') (by isBoundedDefault)
  have hev_v : ∀ᶠ k in atTop, v k < ε := hv.eventually (gt_mem_nhds hε_pos)
  have hev_u : ∀ᶠ k in atTop, u k ≤ (t : ℝ≥0∞) := by
    filter_upwards [hle, hev_w, hev_v] with k h1 h2 h3
    calc
      u k ≤ c + w k + v k := h1
      _ ≤ c + (limsup w atTop + ε) + ε := add_le_add (add_le_add le_rfl h2.le) h3.le
      _ = (c + limsup w atTop) + (ε + ε) := by ac_rfl
      _ = (c + limsup w atTop) + ((t : ℝ≥0∞) - (c + limsup w atTop)) := by rw [h2ε]
      _ = (t : ℝ≥0∞) := add_tsub_cancel_of_le hlt.le
  exact (limsup_le_of_le (by isBoundedDefault) hev_u).trans_lt htb

private lemma add_liminf_le_liminf_of_eventually_le_add_zero {u w v : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hle : ∀ᶠ k in atTop, c + u k ≤ w k + v k) (hv : Tendsto v atTop (𝓝 0)) :
    c + liminf u atTop ≤ liminf w atTop := by
  refine le_of_forall_gt fun b hb ↦ ?_
  by_cases hw : liminf w atTop = ⊤
  · rw [hw] at hb
    exact absurd hb not_top_lt
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
  have hdiff_pos : 0 < (t : ℝ≥0∞) - liminf w atTop := tsub_pos_of_lt hlt
  let ε : ℝ≥0∞ := ((t : ℝ≥0∞) - liminf w atTop) / 2
  have hε_pos : 0 < ε := ENNReal.div_pos hdiff_pos.ne' (by norm_num)
  have h2ε : ε + ε = (t : ℝ≥0∞) - liminf w atTop := ENNReal.add_halves _
  have hfreq_w : ∃ᶠ k in atTop, w k < liminf w atTop + ε :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hw hε_pos.ne')
  have hev_v : ∀ᶠ k in atTop, v k < ε := hv.eventually (gt_mem_nhds hε_pos)
  have hfreq_cu : ∃ᶠ k in atTop, c + u k ≤ (t : ℝ≥0∞) := by
    refine (hfreq_w.and_eventually (hle.and hev_v)).mono fun k ⟨hwk, hle_k, hvk⟩ ↦ ?_
    calc
      c + u k ≤ w k + v k := hle_k
      _ ≤ (liminf w atTop + ε) + ε := add_le_add hwk.le hvk.le
      _ = liminf w atTop + (ε + ε) := by ac_rfl
      _ = liminf w atTop + ((t : ℝ≥0∞) - liminf w atTop) := by rw [h2ε]
      _ = (t : ℝ≥0∞) := add_tsub_cancel_of_le hlt.le
  have hcu_le : liminf (fun k ↦ c + u k) atTop ≤ (t : ℝ≥0∞) :=
    liminf_le_of_frequently_le' hfreq_cu
  have hadd_le : c + liminf u atTop ≤ liminf (fun k ↦ c + u k) atTop := by
    by_cases hc : c = ⊤
    · simp [hc]
    · refine le_of_forall_lt_imp_le_of_dense fun d hd ↦ ?_
      rcases le_or_gt d c with hle_c | hlt_c
      · exact le_liminf_of_le (by isBoundedDefault)
          (Eventually.of_forall fun _ ↦ hle_c.trans le_self_add)
      · have hu_gt : d - c < liminf u atTop := by
          by_contra hnot
          push Not at hnot
          have : c + liminf u atTop ≤ d :=
            (add_le_add le_rfl hnot).trans_eq (add_tsub_cancel_of_le hlt_c.le)
          exact not_lt_of_ge this hd
        have hev_u : ∀ᶠ k in atTop, d - c < u k :=
          eventually_lt_of_lt_liminf hu_gt (by isBoundedDefault)
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hev_u] with k huk
        exact (add_tsub_cancel_of_le hlt_c.le).symm.trans_le (add_le_add le_rfl huk.le)
  exact (hadd_le.trans hcu_le).trans_lt htb

private lemma coveringNumber_graphSet_le {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) (k : ℕ) :
    (Metric.coveringNumber (Real.toNNReal (2 * ((b - a) * (N : ℝ)⁻¹ ^ k))) (graphSet g a b) :
        ℕ∞) ≤
      (∑ j : Fin (N ^ k), (⌊osc g (subIcc N a b k j) / ((b - a) * (N : ℝ)⁻¹ ^ k)⌋₊ + 1) : ℕ) := by
  set δ : ℝ := (b - a) * (N : ℝ)⁻¹ ^ k
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := mul_pos hba (pow_pos (inv_pos.mpr hNposR) k)
  have hδ_eq : δ = (b - a) / (N : ℝ) ^ k := by
    dsimp only [δ]
    rw [div_eq_mul_inv, ← inv_pow]
  have h2δ : Real.toNNReal (2 * δ) = 2 * Real.toNNReal δ := by
    ext
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ hδ_pos.le]
  rw [h2δ]
  refine (Metric.coveringNumber_two_mul_le_externalCoveringNumber (Real.toNNReal δ) _).trans ?_
  have hex_mm : ∀ j : Fin (N ^ k), ∃ m : ℝ,
      ∀ x ∈ subIcc N a b k j, m ≤ g x ∧ g x ≤ m + osc g (subIcc N a b k j) := fun j ↦ by
    obtain ⟨x_min, _, x_max, _, hminmax, hosc⟩ :=
      exists_min_max_osc (subIccLeft_le_subIccRight hab.le k j)
        (continuousOn_subIcc hN hab.le hg k j)
    refine ⟨g x_min, fun x hx ↦ ?_⟩
    rw [subIcc_eq_Icc] at hx ⊢
    rw [hosc]
    exact ⟨(hminmax x hx).1, by linarith [(hminmax x hx).2]⟩
  choose m_lo hm_lo using hex_mm
  let M : Fin (N ^ k) → ℕ := fun j ↦ ⌊osc g (subIcc N a b k j) / δ⌋₊ + 1
  classical
  let idx : Finset ((j : Fin (N ^ k)) × ℕ) := Finset.univ.sigma fun j ↦ Finset.range (M j)
  let C : Finset (ℝ × ℝ) := idx.image fun p ↦ (subIccLeft N a b k p.1, m_lo p.1 + (p.2 : ℝ) * δ)
  have hcov : Metric.IsCover (Real.toNNReal δ) (graphSet g a b) (C : Set (ℝ × ℝ)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro ⟨x, y⟩ hxy
    rw [mem_graphSet_iff] at hxy
    dsimp only at hxy
    obtain ⟨hx, rfl⟩ := hxy
    obtain ⟨j, hxj⟩ := exists_mem_subIcc hN hab.le k hx
    obtain ⟨hge, hle⟩ := hm_lo j x hxj
    let t : ℕ := ⌊(g x - m_lo j) / δ⌋₊
    have ht_lt : t < M j := by
      have hdiv_le : (g x - m_lo j) / δ ≤ osc g (subIcc N a b k j) / δ :=
        div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact Nat.lt_succ_of_le (Nat.floor_mono hdiv_le)
    have hp_mem : (subIccLeft N a b k j, m_lo j + (t : ℝ) * δ) ∈ (C : Set (ℝ × ℝ)) := by
      rw [Finset.mem_coe]
      exact Finset.mem_image.mpr ⟨⟨j, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j,
        Finset.mem_range.mpr ht_lt⟩, rfl⟩
    refine mem_iUnion₂.mpr ⟨(subIccLeft N a b k j, m_lo j + (t : ℝ) * δ), hp_mem, ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.coe_toNNReal _ hδ_pos.le, max_le_iff]
    rw [subIcc_eq_Icc] at hxj
    constructor
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxj.1)]
      have hsub := subIccRight_sub_subIccLeft hN a b k j
      linarith [hxj.2, hδ_eq]
    · rw [Real.dist_eq]
      have h1 : (t : ℝ) * δ ≤ g x - m_lo j :=
        (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hge) hδ_pos.le))
      have h2 : g x - m_lo j < ((t : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
      rw [abs_of_nonneg (by linarith)]
      linarith
  calc
    Metric.externalCoveringNumber (Real.toNNReal δ) (graphSet g a b)
      ≤ (C : Set (ℝ × ℝ)).encard := hcov.externalCoveringNumber_le_encard
    _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C
    _ ≤ (idx.card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ = (∑ j : Fin (N ^ k), M j : ℕ) := by
        simp [idx, Finset.card_sigma, Finset.card_range]

private lemma packingNumber_graphSet_ge {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) (k : ℕ) :
    min (1 / (2 * (b - a))) 1 / 6 * (N : ℝ) ^ k * (oscSum N g a b k + 1) ≤
      ((Metric.packingNumber (Real.toNNReal ((b - a) * (N : ℝ)⁻¹ ^ k))
        (graphSet g a b)).toNat : ℝ) := by
  set δ : ℝ := (b - a) * (N : ℝ)⁻¹ ^ k
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := mul_pos hba (pow_pos (inv_pos.mpr hNposR) k)
  have hδ_eq : δ = (b - a) / (N : ℝ) ^ k := by
    dsimp only [δ]
    rw [div_eq_mul_inv, ← inv_pow]
  have hpack_fin : Metric.packingNumber (Real.toNNReal δ) (graphSet g a b) ≠ ⊤ :=
    packingNumber_ne_top_of_isCompact (isCompact_graphSet hg) (Real.toNNReal_pos.mpr hδ_pos)
  let s : Fin (N ^ k) → ℕ := fun j ↦ ⌊osc g (subIcc N a b k j) / (2 * δ)⌋₊
  have hex_pts : ∀ j : Fin (N ^ k), ∃ m_lo : ℝ,
      ∀ m : Fin (s j + 1), ∃ x ∈ subIcc N a b k j, g x = m_lo + (m : ℝ) * (2 * δ) := fun j ↦ by
    obtain ⟨u, hu, v, hv, _, hosc⟩ :=
      exists_min_max_osc (subIccLeft_le_subIccRight hab.le k j)
        (continuousOn_subIcc hN hab.le hg k j)
    refine ⟨g u, fun m ↦ ?_⟩
    let y : ℝ := g u + (m : ℝ) * (2 * δ)
    have hy_lo : g u ≤ y := by
      dsimp only [y]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m.1) (by positivity : (0 : ℝ) ≤ 2 * δ)]
    have hy_hi : y ≤ g v := by
      have hm_le : (m : ℝ) ≤ (s j : ℝ) := by exact_mod_cast Nat.le_of_lt_succ m.isLt
      have hs_le : (s j : ℝ) ≤ osc g (subIcc N a b k j) / (2 * δ) :=
        Nat.floor_le (div_nonneg (osc_nonneg g _) (by positivity))
      have hmul : (m : ℝ) * (2 * δ) ≤ osc g (subIcc N a b k j) := by
        have := mul_le_mul_of_nonneg_right (hm_le.trans hs_le) (by positivity : (0 : ℝ) ≤ 2 * δ)
        rwa [div_mul_cancel₀ _ (by positivity : (2 * δ) ≠ 0)] at this
      rw [subIcc_eq_Icc, hosc] at hmul
      dsimp only [y]
      linarith
    rcases le_total u v with huv | hvu
    · have hsub : Icc u v ⊆ subIcc N a b k j := by
        rw [subIcc_eq_Icc]
        exact Icc_subset_Icc hu.1 hv.2
      obtain ⟨x, hx, hgx⟩ :=
        intermediate_value_Icc huv (hg.mono (hsub.trans (subIcc_subset_Icc hN hab.le k j)))
          ⟨hy_lo, hy_hi⟩
      exact ⟨x, hsub hx, hgx⟩
    · have hsub : Icc v u ⊆ subIcc N a b k j := by
        rw [subIcc_eq_Icc]
        exact Icc_subset_Icc hv.1 hu.2
      obtain ⟨x, hx, hgx⟩ :=
        intermediate_value_Icc' hvu (hg.mono (hsub.trans (subIcc_subset_Icc hN hab.le k j)))
          ⟨hy_lo, hy_hi⟩
      exact ⟨x, hsub hx, hgx⟩
  choose m_lo hex_x using hex_pts
  choose x_pt hx_mem hg_x using hex_x
  classical
  let idx (r₀ : Fin 3) : Finset ((j : Fin (N ^ k)) × Fin (s j + 1)) :=
    (Finset.univ.filter fun j : Fin (N ^ k) ↦ j.1 % 3 = r₀.1).sigma fun _ ↦ Finset.univ
  have hclass_bound : ∀ r₀ : Fin 3,
      ((idx r₀).card : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal δ) (graphSet g a b) := by
    intro r₀
    let f : ((j : Fin (N ^ k)) × Fin (s j + 1)) → ℝ × ℝ :=
      fun p ↦ (x_pt p.1 p.2, g (x_pt p.1 p.2))
    have hdist_gt : ∀ p₁ ∈ idx r₀, ∀ p₂ ∈ idx r₀, p₁ ≠ p₂ → δ < dist (f p₁) (f p₂) := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Prod.dist_eq, lt_max_iff]
      by_cases hj : p₁.1 = p₂.1
      · right
        rcases p₁ with ⟨j₁, m₁⟩
        rcases p₂ with ⟨j₂, m₂⟩
        dsimp only at hj
        subst hj
        have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (by rw [h])
        dsimp only [f]
        rw [Real.dist_eq, hg_x, hg_x]
        have hsub : m_lo j₁ + (m₁ : ℝ) * (2 * δ) - (m_lo j₁ + (m₂ : ℝ) * (2 * δ)) =
            ((m₁ : ℝ) - (m₂ : ℝ)) * (2 * δ) := by ring
        rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
        have hdiff_ge : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
          have : m₁.1 ≠ m₂.1 := fun h ↦ hm_ne (Fin.ext h)
          rcases lt_or_gt_of_ne this with hlt | hgt
          · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
            have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
            linarith
          · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
            have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
            linarith
        nlinarith
      · left
        have hmod1 : p₁.1.1 % 3 = r₀.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2
        have hmod2 : p₂.1.1 % 3 = r₀.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).2
        have hj_ne : p₁.1.1 ≠ p₂.1.1 := fun h ↦ hj (Fin.ext h)
        have hgap : ∀ {j₁ j₂ : Fin (N ^ k)} {x₁ x₂ : ℝ}, j₁.1 + 3 ≤ j₂.1 →
            x₁ ∈ subIcc N a b k j₁ → x₂ ∈ subIcc N a b k j₂ → 2 * δ ≤ x₂ - x₁ := by
          intro j₁ j₂ x₁ x₂ h3 hx₁ hx₂
          rw [subIcc_eq_Icc] at hx₁ hx₂
          have h1 : x₁ ≤ subIccRight N a b k j₁ := hx₁.2
          have h2 : subIccLeft N a b k j₂ ≤ x₂ := hx₂.1
          rw [subIccRight_def] at h1
          rw [subIccLeft_def] at h2
          have hcast : ((j₁ : ℕ) : ℝ) + 3 ≤ (j₂ : ℕ) := by exact_mod_cast h3
          have hdiff : 2 * δ = 2 / (N : ℝ) ^ k * (b - a) := by rw [hδ_eq]; ring
          have hdiv : (((j₁ : ℕ) : ℝ) + 1) / (N : ℝ) ^ k + 2 / (N : ℝ) ^ k ≤
              ((j₂ : ℕ) : ℝ) / (N : ℝ) ^ k := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hmul := mul_le_mul_of_nonneg_right hdiv hba.le
          linarith
        dsimp only [f]
        rw [Real.dist_eq]
        rcases lt_or_gt_of_ne hj_ne with hlt | hgt
        · have h3 : p₁.1.1 + 3 ≤ p₂.1.1 := by omega
          have h2δ := hgap h3 (hx_mem p₁.1 p₁.2) (hx_mem p₂.1 p₂.2)
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have h3 : p₂.1.1 + 3 ≤ p₁.1.1 := by omega
          have h2δ := hgap h3 (hx_mem p₂.1 p₂.2) (hx_mem p₁.1 p₁.2)
          rw [abs_of_nonneg (by linarith)]
          linarith
    let idxSet : Set ((j : Fin (N ^ k)) × Fin (s j + 1)) := ↑(idx r₀)
    have hinj : Set.InjOn f idxSet := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hne
      have hgt := hdist_gt p₁ hp₁ p₂ hp₂ hne
      rw [heq, dist_self] at hgt
      linarith
    have hS_sub : f '' idxSet ⊆ graphSet g a b := by
      rintro _ ⟨p, _, rfl⟩
      exact mem_graphSet_iff.mpr ⟨subIcc_subset_Icc hN hab.le k p.1 (hx_mem p.1 p.2), rfl⟩
    have hS_sep : Metric.IsSeparated (Real.toNNReal δ) (f '' idxSet) := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
      have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (by rw [h])
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hδ_pos.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hδ_pos (hdist_gt p₁ hp₁ p₂ hp₂ hp_ne))).mpr
        (hdist_gt p₁ hp₁ p₂ hp₂ hp_ne)
    calc
      ((idx r₀).card : ℕ∞) = idxSet.encard :=
        (Set.encard_coe_eq_coe_finsetCard (idx r₀)).symm
      _ = (f '' idxSet).encard := hinj.encard_image.symm
      _ ≤ Metric.packingNumber (Real.toNNReal δ) (graphSet g a b) :=
        hS_sep.encard_le_packingNumber hS_sub
  have hsum_classes : ∑ r₀ : Fin 3, (idx r₀).card = ∑ j : Fin (N ^ k), (s j + 1) := by
    simp only [idx, Finset.card_sigma, Finset.card_univ, Fintype.card_fin]
    let mod3 : Fin (N ^ k) → Fin 3 := fun j ↦ ⟨j.1 % 3, Nat.mod_lt _ (by omega)⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := mod3) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [mod3, Fin.ext_iff]
  have hpack_nat : ∀ r₀ : Fin 3,
      (idx r₀).card ≤ (Metric.packingNumber (Real.toNNReal δ) (graphSet g a b)).toNat := by
    intro r₀
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat (hclass_bound r₀) hpack_fin
  have hsum_le : ∑ j : Fin (N ^ k), (s j + 1) ≤
      3 * (Metric.packingNumber (Real.toNNReal δ) (graphSet g a b)).toNat := by
    rw [← hsum_classes]
    calc
      ∑ r₀ : Fin 3, (idx r₀).card
        ≤ ∑ _r₀ : Fin 3, (Metric.packingNumber (Real.toNNReal δ) (graphSet g a b)).toNat :=
          Finset.sum_le_sum fun r₀ _ ↦ hpack_nat r₀
      _ = 3 * (Metric.packingNumber (Real.toNNReal δ) (graphSet g a b)).toNat := by simp
  have hreal_sum :
      (N : ℝ) ^ k * (oscSum N g a b k / (2 * (b - a)) + 1) ≤
        2 * ((∑ j : Fin (N ^ k), (s j + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ j : Fin (N ^ k),
        osc g (subIcc N a b k j) / (2 * δ) + 1 ≤ 2 * ((s j + 1 : ℕ) : ℝ) := fun j ↦ by
      have h1 : osc g (subIcc N a b k j) / (2 * δ) < (s j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (s j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (s j)]
      push_cast
      linarith
    calc
      (N : ℝ) ^ k * (oscSum N g a b k / (2 * (b - a)) + 1)
        = oscSum N g a b k / (2 * δ) + (N : ℝ) ^ k := by
          rw [hδ_eq]
          have hNk : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k hNposR.ne'
          field_simp [hba.ne', hNk]
      _ = ∑ j : Fin (N ^ k), (osc g (subIcc N a b k j) / (2 * δ) + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, oscSum_def]
          simp
      _ ≤ ∑ j : Fin (N ^ k), 2 * ((s j + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
  have hmin_le : min (1 / (2 * (b - a))) 1 * (oscSum N g a b k + 1) ≤
      oscSum N g a b k / (2 * (b - a)) + 1 := by
    have h1 : min (1 / (2 * (b - a))) 1 * oscSum N g a b k ≤ oscSum N g a b k / (2 * (b - a)) :=
      calc
        min (1 / (2 * (b - a))) 1 * oscSum N g a b k
          ≤ 1 / (2 * (b - a)) * oscSum N g a b k :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (oscSum_nonneg _ _ _ _ _)
        _ = oscSum N g a b k / (2 * (b - a)) := by ring
    have h2 : min (1 / (2 * (b - a))) 1 * 1 ≤ 1 := by rw [mul_one]; exact min_le_right _ _
    linarith
  have hsum_leR : ((∑ j : Fin (N ^ k), (s j + 1) : ℕ) : ℝ) ≤
      3 * ((Metric.packingNumber (Real.toNNReal δ) (graphSet g a b)).toNat : ℝ) := by
    exact_mod_cast hsum_le
  have hfinal :
      min (1 / (2 * (b - a))) 1 * ((N : ℝ) ^ k * (oscSum N g a b k + 1)) ≤
        6 * ((Metric.packingNumber (Real.toNNReal δ) (graphSet g a b)).toNat : ℝ) := by
    calc
      min (1 / (2 * (b - a))) 1 * ((N : ℝ) ^ k * (oscSum N g a b k + 1))
        = (N : ℝ) ^ k * (min (1 / (2 * (b - a))) 1 * (oscSum N g a b k + 1)) := by ring
      _ ≤ (N : ℝ) ^ k * (oscSum N g a b k / (2 * (b - a)) + 1) :=
        mul_le_mul_of_nonneg_left hmin_le (by positivity)
      _ ≤ 2 * ((∑ j : Fin (N ^ k), (s j + 1) : ℕ) : ℝ) := hreal_sum
      _ ≤ 2 * (3 * ((Metric.packingNumber (Real.toNNReal δ) (graphSet g a b)).toNat : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_leR (by norm_num)
      _ = 6 * ((Metric.packingNumber (Real.toNNReal δ) (graphSet g a b)).toNat : ℝ) := by ring
  linarith

/-- Lower box dimension bound via total oscillations: for continuous $g$ on $[a, b]$ ($a < b$) and
$N \ge 2$, the lower box dimension of $\Gamma g$ is at least
$1 + \liminf_{k \to \infty} \log(O_k(g, [a, b]) + 1) / (k \log N)$. -/
theorem lowerBoxDim_graphSet_ge_liminf_oscSum {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) :
    1 + Filter.liminf
      (fun k : ℕ ↦
        ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ))))
      Filter.atTop ≤ Metric.lowerBoxDim (graphSet g a b) := by
  have hNpos : 0 < N := by omega
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt_one
  have hba : 0 < b - a := sub_pos.mpr hab
  have hr0 : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hr1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN_gt_one
  let packN : ℝ → ℕ :=
    fun ρ ↦ (Metric.packingNumber (Real.toNNReal ((b - a) * ρ)) (graphSet g a b)).toNat
  have hpack_fin : ∀ ρ : ℝ, 0 < ρ →
      Metric.packingNumber (Real.toNNReal ((b - a) * ρ)) (graphSet g a b) ≠ ⊤ := fun ρ hρ ↦
    packingNumber_ne_top_of_isCompact (isCompact_graphSet hg)
      (Real.toNNReal_pos.mpr (mul_pos hba hρ))
  have hpack_le : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (packN ρ : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal ((b - a) * ρ)) (graphSet g a b) := by
    intro ρ hρ
    rw [ENat.natCast_toNat (hpack_fin ρ hρ.1)]
  have hpack_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → packN ρ₂ ≤ packN ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ hle _
    have hnn : Real.toNNReal ((b - a) * ρ₁) ≤ Real.toNNReal ((b - a) * ρ₂) :=
      Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hle hba.le)
    exact ENat.toNat_le_toNat
      (packingNumber_anti_of_ne_top hnn (hpack_fin ρ₂ (hρ₁.trans_le hle)))
      (hpack_fin ρ₁ hρ₁)
  have hdisc := Metric.liminf_log_div_neg_log_eq_liminf_pow hr0 hr1 hpack_anti
  have hneg_log : -Real.log ((N : ℝ)⁻¹) = Real.log (N : ℝ) := by rw [Real.log_inv, neg_neg]
  have hlower := Metric.liminf_log_div_neg_log_le_lowerBoxDim hba zero_lt_one hpack_le
  rw [hdisc] at hlower
  simp only [hneg_log] at hlower
  refine le_trans ?_ hlower
  let c₀ : ℝ := min (1 / (2 * (b - a))) 1 / 6
  have hc₀_pos : 0 < c₀ :=
    div_pos (lt_min (div_pos one_pos (mul_pos two_pos hba)) one_pos) (by norm_num)
  have hc₀_le_one : c₀ ≤ 1 := by
    dsimp only [c₀]
    linarith [min_le_right (1 / (2 * (b - a))) 1]
  have hneg_log_c₀ : 0 ≤ -Real.log c₀ := neg_nonneg.mpr (Real.log_nonpos hc₀_pos.le hc₀_le_one)
  refine add_liminf_le_liminf_of_eventually_le_add_zero
    (v := fun k : ℕ ↦ ENNReal.ofReal ((-Real.log c₀) / ((k : ℝ) * Real.log (N : ℝ)))) ?_
    (tendsto_ofReal_const_div_mul (-Real.log c₀) (Real.log (N : ℝ)))
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < (k : ℝ) * Real.log (N : ℝ) := mul_pos hk_pos hlogN
  have hosc1 : 1 ≤ oscSum N g a b k + 1 := by linarith [oscSum_nonneg N g a b k]
  have hpack_ge : c₀ * (N : ℝ) ^ k * (oscSum N g a b k + 1) ≤ (packN ((N : ℝ)⁻¹ ^ k) : ℝ) :=
    packingNumber_graphSet_ge hNpos hab hg k
  have hprod_pos : 0 < c₀ * (N : ℝ) ^ k * (oscSum N g a b k + 1) := by positivity
  have hlog_le : Real.log (c₀ * (N : ℝ) ^ k * (oscSum N g a b k + 1)) ≤
      Real.log (packN ((N : ℝ)⁻¹ ^ k) : ℝ) :=
    Real.log_le_log hprod_pos hpack_ge
  have hlog_expand : Real.log (c₀ * (N : ℝ) ^ k * (oscSum N g a b k + 1)) =
      Real.log c₀ + (k : ℝ) * Real.log (N : ℝ) + Real.log (oscSum N g a b k + 1) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hc₀_pos.ne' (by positivity), Real.log_pow]
  have hpack_pos : 1 ≤ packN ((N : ℝ)⁻¹ ^ k) := by
    have hne : (graphSet g a b).Nonempty := ⟨(a, g a), mem_graphSet_iff.mpr ⟨⟨le_rfl, hab.le⟩, rfl⟩⟩
    have hpos : 0 < Metric.packingNumber (Real.toNNReal ((b - a) * (N : ℝ)⁻¹ ^ k))
        (graphSet g a b) := Metric.packingNumber_pos_iff.mpr hne
    have h1 : (1 : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal ((b - a) * (N : ℝ)⁻¹ ^ k))
        (graphSet g a b) := Order.one_le_iff_pos.mpr hpos
    simpa [packN] using ENat.toNat_le_toNat h1 (hpack_fin ((N : ℝ)⁻¹ ^ k) (pow_pos hr0 k))
  have hlog_pack_nonneg : 0 ≤ Real.log (packN ((N : ℝ)⁻¹ ^ k) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hpack_pos)
  have hreal_ineq :
      1 + Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)) ≤
        Real.log (packN ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * Real.log (N : ℝ)) +
          (-Real.log c₀) / ((k : ℝ) * Real.log (N : ℝ)) := by
    rw [hlog_expand] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hdenom_pos.le
    have hsplit : (Real.log c₀ + (k : ℝ) * Real.log (N : ℝ) + Real.log (oscSum N g a b k + 1)) /
        ((k : ℝ) * Real.log (N : ℝ)) =
        1 + Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)) -
          (-Real.log c₀) / ((k : ℝ) * Real.log (N : ℝ)) := by
      field_simp [hdenom_pos.ne']
      ring
    linarith
  calc
    1 + ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)))
      = ENNReal.ofReal (1 + Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ))) := by
        rw [ENNReal.ofReal_add zero_le_one (div_nonneg (Real.log_nonneg hosc1) hdenom_pos.le),
          ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (Real.log (packN ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * Real.log (N : ℝ)) +
          (-Real.log c₀) / ((k : ℝ) * Real.log (N : ℝ))) := ENNReal.ofReal_le_ofReal hreal_ineq
    _ = ENNReal.ofReal (Real.log (packN ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * Real.log (N : ℝ))) +
          ENNReal.ofReal ((-Real.log c₀) / ((k : ℝ) * Real.log (N : ℝ))) :=
        ENNReal.ofReal_add (div_nonneg hlog_pack_nonneg hdenom_pos.le)
          (div_nonneg hneg_log_c₀ hdenom_pos.le)

/-- Upper box dimension bound via total oscillations: for continuous $g$ on $[a, b]$ ($a < b$) and
$N \ge 2$, the upper box dimension of $\Gamma g$ is at most
$1 + \limsup_{k \to \infty} \log(O_k(g, [a, b]) + 1) / (k \log N)$. -/
theorem upperBoxDim_graphSet_le_limsup_oscSum {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) :
    Metric.upperBoxDim (graphSet g a b) ≤
      1 + Filter.limsup
        (fun k : ℕ ↦
          ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ))))
        Filter.atTop := by
  have hNpos : 0 < N := by omega
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt_one
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc_pos : 0 < 2 * (b - a) := mul_pos two_pos hba
  have hr0 : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hr1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN_gt_one
  let covN : ℝ → ℕ :=
    fun ρ ↦ (Metric.coveringNumber (Real.toNNReal (2 * (b - a) * ρ)) (graphSet g a b)).toNat
  have hcov_fin : ∀ ρ : ℝ, 0 < ρ →
      Metric.coveringNumber (Real.toNNReal (2 * (b - a) * ρ)) (graphSet g a b) ≠ ⊤ := fun ρ hρ ↦
    coveringNumber_ne_top_of_isCompact (isCompact_graphSet hg)
      (Real.toNNReal_pos.mpr (mul_pos hc_pos hρ))
  have hcov_le : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      Metric.coveringNumber (Real.toNNReal (2 * (b - a) * ρ)) (graphSet g a b) ≤ covN ρ := by
    intro ρ hρ
    rw [ENat.natCast_toNat (hcov_fin ρ hρ.1)]
  have hcov_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → covN ρ₂ ≤ covN ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ hle _
    have hnn : Real.toNNReal (2 * (b - a) * ρ₁) ≤ Real.toNNReal (2 * (b - a) * ρ₂) :=
      Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hle hc_pos.le)
    exact ENat.toNat_le_toNat (Metric.coveringNumber_anti hnn) (hcov_fin ρ₁ hρ₁)
  have hdisc := Metric.limsup_log_div_neg_log_eq_limsup_pow hr0 hr1 hcov_anti
  have hneg_log : -Real.log ((N : ℝ)⁻¹) = Real.log (N : ℝ) := by rw [Real.log_inv, neg_neg]
  have hupper := Metric.upperBoxDim_le_limsup_log_div_neg_log (isBounded_graphSet hg) hc_pos
    zero_lt_one hcov_le
  rw [hdisc] at hupper
  simp only [hneg_log] at hupper
  refine hupper.trans ?_
  let C₁ : ℝ := max (b - a)⁻¹ 1
  have hC₁_ge_one : 1 ≤ C₁ := le_max_right _ _
  have hlog_C₁ : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁_ge_one
  refine limsup_le_add_of_eventually_le_add_zero
    (v := fun k : ℕ ↦ ENNReal.ofReal (Real.log C₁ / ((k : ℝ) * Real.log (N : ℝ)))) ?_
    (tendsto_ofReal_const_div_mul (Real.log C₁) (Real.log (N : ℝ)))
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < (k : ℝ) * Real.log (N : ℝ) := mul_pos hk_pos hlogN
  have hosc1 : 1 ≤ oscSum N g a b k + 1 := by linarith [oscSum_nonneg N g a b k]
  let δ : ℝ := (b - a) * (N : ℝ)⁻¹ ^ k
  have hδ_pos : 0 < δ := mul_pos hba (pow_pos hr0 k)
  have hδ_eq : δ = (b - a) / (N : ℝ) ^ k := by
    dsimp only [δ]
    rw [div_eq_mul_inv, ← inv_pow]
  have hmul_assoc : 2 * (b - a) * (N : ℝ)⁻¹ ^ k = 2 * δ := by dsimp only [δ]; ring
  have hcov_nat : covN ((N : ℝ)⁻¹ ^ k) ≤
      ∑ j : Fin (N ^ k), (⌊osc g (subIcc N a b k j) / δ⌋₊ + 1) := by
    have h1 := coveringNumber_graphSet_le hNpos hab hg k
    rw [← hmul_assoc] at h1
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
  have hcov_real : (covN ((N : ℝ)⁻¹ ^ k) : ℝ) ≤ C₁ * (N : ℝ) ^ k * (oscSum N g a b k + 1) := by
    calc
      (covN ((N : ℝ)⁻¹ ^ k) : ℝ)
        ≤ ((∑ j : Fin (N ^ k), (⌊osc g (subIcc N a b k j) / δ⌋₊ + 1) : ℕ) : ℝ) := by
          exact_mod_cast hcov_nat
      _ = ∑ j : Fin (N ^ k), ((⌊osc g (subIcc N a b k j) / δ⌋₊ : ℝ) + 1) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
      _ ≤ ∑ j : Fin (N ^ k), (osc g (subIcc N a b k j) / δ + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ add_le_add ?_ le_rfl
          exact Nat.floor_le (div_nonneg (osc_nonneg g _) hδ_pos.le)
      _ = oscSum N g a b k / δ + (N : ℝ) ^ k := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, oscSum_def]
          simp
      _ = (N : ℝ) ^ k * ((b - a)⁻¹ * oscSum N g a b k + 1) := by
          rw [hδ_eq]
          have hNk : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (by positivity)
          field_simp [hba.ne', hNk]
      _ ≤ (N : ℝ) ^ k * (C₁ * oscSum N g a b k + C₁) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hC₁_ge_one) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (oscSum_nonneg _ _ _ _ _)
      _ = C₁ * (N : ℝ) ^ k * (oscSum N g a b k + 1) := by ring
  have hlog_bound : Real.log (covN ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * Real.log (N : ℝ)) ≤
      1 + Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)) +
        Real.log C₁ / ((k : ℝ) * Real.log (N : ℝ)) := by
    rcases Nat.eq_zero_or_pos (covN ((N : ℝ)⁻¹ ^ k)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
      have h1 : 0 ≤ Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)) :=
        div_nonneg (Real.log_nonneg hosc1) hdenom_pos.le
      have h2 : 0 ≤ Real.log C₁ / ((k : ℝ) * Real.log (N : ℝ)) :=
        div_nonneg hlog_C₁ hdenom_pos.le
      linarith
    · have hlog_le : Real.log (covN ((N : ℝ)⁻¹ ^ k) : ℝ) ≤
          Real.log (C₁ * (N : ℝ) ^ k * (oscSum N g a b k + 1)) :=
        Real.log_le_log (Nat.cast_pos.mpr hpos) hcov_real
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hdenom_pos.le
      have hsplit :
          (Real.log C₁ + (k : ℝ) * Real.log (N : ℝ) + Real.log (oscSum N g a b k + 1)) /
            ((k : ℝ) * Real.log (N : ℝ)) =
          1 + Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)) +
            Real.log C₁ / ((k : ℝ) * Real.log (N : ℝ)) := by
        field_simp [hdenom_pos.ne']
        ring
      linarith
  calc
    ENNReal.ofReal (Real.log (covN ((N : ℝ)⁻¹ ^ k) : ℝ) / ((k : ℝ) * Real.log (N : ℝ)))
      ≤ ENNReal.ofReal (1 + Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)) +
          Real.log C₁ / ((k : ℝ) * Real.log (N : ℝ))) := ENNReal.ofReal_le_ofReal hlog_bound
    _ = 1 + ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ))) +
          ENNReal.ofReal (Real.log C₁ / ((k : ℝ) * Real.log (N : ℝ))) := by
        rw [ENNReal.ofReal_add (add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hosc1)
            hdenom_pos.le)) (div_nonneg hlog_C₁ hdenom_pos.le),
          ENNReal.ofReal_add zero_le_one (div_nonneg (Real.log_nonneg hosc1) hdenom_pos.le),
          ENNReal.ofReal_one]

/-! ### Growth-Rate Corollaries for Box Dimension -/

/-- If $O_k(g, [a, b]) \le C r^k$ for all $k \ge 1$ with $r \ge 1$ and $C \ge 0$, then
$\overline{\dim}_B(\Gamma g) \le 1 + \log r / \log N$. -/
theorem upperBoxDim_graphSet_le_of_oscSum_le_pow {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) {r C : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hosc : ∀ k : ℕ, 1 ≤ k → oscSum N g a b k ≤ C * r ^ k) :
    Metric.upperBoxDim (graphSet g a b) ≤ ENNReal.ofReal (1 + Real.log r / Real.log (N : ℝ)) := by
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt_one
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr
  refine (upperBoxDim_graphSet_le_limsup_oscSum hN hab hg).trans ?_
  rw [ENNReal.ofReal_add zero_le_one (div_nonneg hlogr hlogN.le), ENNReal.ofReal_one]
  refine add_le_add le_rfl ?_
  have hle : limsup (fun k : ℕ ↦
      ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)))) atTop ≤
      ENNReal.ofReal (Real.log r / Real.log (N : ℝ)) + limsup (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop := by
    refine limsup_le_add_of_eventually_le_add_zero
      (v := fun k : ℕ ↦ ENNReal.ofReal (Real.log (C + 1) / ((k : ℝ) * Real.log (N : ℝ)))) ?_
      (tendsto_ofReal_const_div_mul (Real.log (C + 1)) (Real.log (N : ℝ)))
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdenom_pos : 0 < (k : ℝ) * Real.log (N : ℝ) := mul_pos hk_pos hlogN
    have hrk : 1 ≤ r ^ k := one_le_pow₀ hr
    have hbound : oscSum N g a b k + 1 ≤ (C + 1) * r ^ k := by
      have := hosc k hk
      nlinarith
    have hlog_le : Real.log (oscSum N g a b k + 1) ≤
        Real.log (C + 1) + (k : ℝ) * Real.log r := by
      calc
        Real.log (oscSum N g a b k + 1) ≤ Real.log ((C + 1) * r ^ k) :=
          Real.log_le_log (by linarith [oscSum_nonneg N g a b k]) hbound
        _ = Real.log (C + 1) + (k : ℝ) * Real.log r := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hreal : Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)) ≤
        Real.log r / Real.log (N : ℝ) + Real.log (C + 1) / ((k : ℝ) * Real.log (N : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right hlog_le hdenom_pos.le
      have hsplit : (Real.log (C + 1) + (k : ℝ) * Real.log r) / ((k : ℝ) * Real.log (N : ℝ)) =
          Real.log r / Real.log (N : ℝ) + Real.log (C + 1) / ((k : ℝ) * Real.log (N : ℝ)) := by
        field_simp [hk_pos.ne', hlogN.ne']
        ring
      linarith
    rw [add_zero]
    calc
      ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)))
        ≤ ENNReal.ofReal (Real.log r / Real.log (N : ℝ) +
            Real.log (C + 1) / ((k : ℝ) * Real.log (N : ℝ))) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (Real.log r / Real.log (N : ℝ)) +
            ENNReal.ofReal (Real.log (C + 1) / ((k : ℝ) * Real.log (N : ℝ))) :=
          ENNReal.ofReal_add (div_nonneg hlogr hlogN.le)
            (div_nonneg (Real.log_nonneg (by linarith)) hdenom_pos.le)
  simpa only [limsup_const, add_zero] using hle

/-- If $O_k(g, [a, b]) \le C k + D$ for all $k \ge 1$ with $C, D \ge 0$, then
$\overline{\dim}_B(\Gamma g) \le 1$. -/
theorem upperBoxDim_graphSet_le_one_of_oscSum_le_linear {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b)) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hosc : ∀ k : ℕ, 1 ≤ k → oscSum N g a b k ≤ C * (k : ℝ) + D) :
    Metric.upperBoxDim (graphSet g a b) ≤ 1 := by
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt_one
  refine (upperBoxDim_graphSet_le_limsup_oscSum hN hab hg).trans ?_
  have hlog_div_tendsto : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2inv : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (Real.sqrt (k : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul hinv
    have hsqrt : Tendsto (fun k : ℕ ↦ 2 / Real.sqrt (k : ℝ)) atTop (𝓝 0) :=
      h2inv.congr fun k ↦ (div_eq_mul_inv 2 _).symm
    refine squeeze_zero' ?_ ?_ hsqrt
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (Nat.cast_nonneg k)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hlog_sq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        calc
          Real.log (k : ℝ) = Real.log (Real.sqrt (k : ℝ) ^ 2) := by rw [Real.sq_sqrt hk_pos.le]
          _ = 2 * Real.log (Real.sqrt (k : ℝ)) := by rw [Real.log_pow]; norm_num
      have hle : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) :=
        (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
      calc
        Real.log (k : ℝ) / (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) / (k : ℝ) := by rw [hlog_sq]
        _ ≤ 2 * Real.sqrt (k : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
        _ = 2 / Real.sqrt (k : ℝ) := by
          rw [mul_div_assoc]
          congr 1
          have hsq2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
            Real.mul_self_sqrt hk_pos.le
          field_simp [hsq_pos.ne', hk_pos.ne']
          linarith
  have hv_tendsto : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((Real.log (C + D + 1) + Real.log (k : ℝ)) / ((k : ℝ) * Real.log (N : ℝ))))
      atTop (𝓝 0) := by
    have h1 := tendsto_const_div_mul (Real.log (C + D + 1)) (Real.log (N : ℝ))
    have h2 : Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ) / (k : ℝ)) / Real.log (N : ℝ))
        atTop (𝓝 0) := by
      simpa only [zero_div] using hlog_div_tendsto.div_const (Real.log (N : ℝ))
    have h12 : Tendsto (fun k : ℕ ↦ Real.log (C + D + 1) / ((k : ℝ) * Real.log (N : ℝ)) +
        (Real.log (k : ℝ) / (k : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    have hsum : Tendsto (fun k : ℕ ↦
        (Real.log (C + D + 1) + Real.log (k : ℝ)) / ((k : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 0) :=
      h12.congr fun k ↦ by ring
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hsum
  have hlim_le : limsup (fun k : ℕ ↦
      ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ))))
      atTop ≤ 0 := by
    have h0 : limsup (fun k : ℕ ↦
        ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)))) atTop ≤
        0 + limsup (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop := by
      refine limsup_le_add_of_eventually_le_add_zero ?_ hv_tendsto
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hdenom_pos : 0 < (k : ℝ) * Real.log (N : ℝ) := mul_pos hk_pos hlogN
      have hbound : oscSum N g a b k + 1 ≤ (C + D + 1) * (k : ℝ) := by
        have := hosc k hk
        nlinarith
      have hlog_le : Real.log (oscSum N g a b k + 1) ≤
          Real.log (C + D + 1) + Real.log (k : ℝ) := by
        calc
          Real.log (oscSum N g a b k + 1) ≤ Real.log ((C + D + 1) * (k : ℝ)) :=
            Real.log_le_log (by linarith [oscSum_nonneg N g a b k]) hbound
          _ = Real.log (C + D + 1) + Real.log (k : ℝ) :=
            Real.log_mul (by positivity) hk_pos.ne'
      simp only [zero_add]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hlog_le hdenom_pos.le)
    simpa only [limsup_const, add_zero] using h0
  calc
    1 + limsup (fun k : ℕ ↦
        ENNReal.ofReal (Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)))) atTop
      ≤ 1 + 0 := add_le_add le_rfl hlim_le
    _ = 1 := add_zero 1

/-- Any continuous function of bounded variation on a non-degenerate closed interval $[a, b]$ has
box dimension $1$. -/
theorem hasBoxDim_one_of_boundedVariationOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hbv : BoundedVariationOn g (Icc a b)) :
    HasBoxDim (graphSet g a b) 1 := by
  have hlo : (1 : ℝ≥0∞) ≤ Metric.lowerBoxDim (graphSet g a b) := lowerBoxDim_graphSet_ge_one hab
  have hhi : Metric.upperBoxDim (graphSet g a b) ≤ 1 :=
    upperBoxDim_graphSet_le_one_of_oscSum_le_linear (N := 2) le_rfl hab hg le_rfl
      ENNReal.toReal_nonneg fun k _ ↦ by
        simpa only [zero_mul, zero_add] using
          oscSum_le_toReal_eVariationOn (by omega : 0 < 2) hab.le hg hbv k
  rw [hasBoxDim_iff]
  exact ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hhi) hlo,
    le_antisymm hhi (hlo.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩

/-- If $O_{k_0 + n}(g, [a, b]) \ge c \tau^n$ for all $n \in \mathbb{N}$ with $\tau \ge 1$ and
$c > 0$, then $\underline{\dim}_B(\Gamma g) \ge 1 + \log \tau / \log N$. -/
theorem lowerBoxDim_graphSet_ge_of_oscSum_ge_pow {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) {τ c : ℝ} (hτ : 1 ≤ τ) (hc : 0 < c) (k₀ : ℕ)
    (hosc : ∀ n : ℕ, c * τ ^ n ≤ oscSum N g a b (k₀ + n)) :
    ENNReal.ofReal (1 + Real.log τ / Real.log (N : ℝ)) ≤ Metric.lowerBoxDim (graphSet g a b) := by
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt_one
  have hlogτ : 0 ≤ Real.log τ := Real.log_nonneg hτ
  refine le_trans ?_ (lowerBoxDim_graphSet_ge_liminf_oscSum hN hab hg)
  rw [ENNReal.ofReal_add zero_le_one (div_nonneg hlogτ hlogN.le), ENNReal.ofReal_one]
  refine add_le_add le_rfl ?_
  let B : ℝ := Real.log c - (k₀ : ℝ) * Real.log τ
  have hlim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (Real.log τ / Real.log (N : ℝ) + B / ((k : ℝ) * Real.log (N : ℝ))))
      atTop (𝓝 (ENNReal.ofReal (Real.log τ / Real.log (N : ℝ)))) := by
    have hadd : Tendsto (fun k : ℕ ↦
        Real.log τ / Real.log (N : ℝ) + B / ((k : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 (Real.log τ / Real.log (N : ℝ))) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_div_mul B (Real.log (N : ℝ)))
    exact (ENNReal.continuous_ofReal.tendsto _).comp hadd
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (max k₀ 1)] with k hk
  have hk₀ : k₀ ≤ k := (le_max_left k₀ 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < (k : ℝ) * Real.log (N : ℝ) := mul_pos hk_pos hlogN
  have hge : c * τ ^ (k - k₀) ≤ oscSum N g a b k + 1 := by
    have h1 := hosc (k - k₀)
    rw [Nat.add_sub_of_le hk₀] at h1
    linarith
  have hlog_ge : Real.log c + ((k - k₀ : ℕ) : ℝ) * Real.log τ ≤
      Real.log (oscSum N g a b k + 1) := by
    calc
      Real.log c + ((k - k₀ : ℕ) : ℝ) * Real.log τ
        = Real.log (c * τ ^ (k - k₀)) := by
          rw [Real.log_mul hc.ne' (by positivity), Real.log_pow]
      _ ≤ Real.log (oscSum N g a b k + 1) := Real.log_le_log (by positivity) hge
  have hcast : ((k - k₀ : ℕ) : ℝ) = (k : ℝ) - (k₀ : ℝ) := Nat.cast_sub hk₀
  rw [hcast] at hlog_ge
  have hreal : Real.log τ / Real.log (N : ℝ) + B / ((k : ℝ) * Real.log (N : ℝ)) ≤
      Real.log (oscSum N g a b k + 1) / ((k : ℝ) * Real.log (N : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hlog_ge hdenom_pos.le
    have hsplit : (Real.log c + ((k : ℝ) - (k₀ : ℝ)) * Real.log τ) /
        ((k : ℝ) * Real.log (N : ℝ)) =
        Real.log τ / Real.log (N : ℝ) + B / ((k : ℝ) * Real.log (N : ℝ)) := by
      dsimp only [B]
      field_simp [hk_pos.ne', hlogN.ne']
      ring
    linarith
  exact ENNReal.ofReal_le_ofReal hreal

end Papers.arxiv_2308_07786
