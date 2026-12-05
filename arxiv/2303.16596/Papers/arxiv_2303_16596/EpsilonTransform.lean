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

public import Papers.arxiv_2303_16596.GiantBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# $\varepsilon$-Transformations and Monotonicity of Extinction and Giant Proportions

Perturbations of degree-based $\alpha$-sequences by left-moving $\varepsilon$-transformations,
monotonicity of $\nu_{\boldsymbol{r}}$, differentiability and strict decrease of
$\eta_\varepsilon$, and positivity of the $\varepsilon$-derivatives of the limiting giant edge and
vertex proportions from Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs
after centrality-based vertex removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Definition C.1, Lemma C.2–C.4, Corollary C.1–C.2, and
  Proposition C.1–C.3 (lines 936–1385).

## Formalization notes

- In Definition C.1 (`new.tex` line 947), the domain of $\varepsilon$ preserving
  $\boldsymbol{r}^{k,l}(\varepsilon) \in [0, 1]^{\mathbb{N}_{\ge 1}}$ is stated as
  $[0, p_{k+l} r_{k+l}]$, omitting $r_k + \varepsilon / p_k \le 1$, i.e.
  $\varepsilon \le p_k (1 - r_k)$. The exact domain is
  $[0, \min(p_k (1 - r_k), p_{k+l} r_{k+l})]$ (`epsMax`), witnessed on a supercritical graph by
  `epsTransform_domain_errata_counterexample`.
- In Proposition C.2 (`new.tex` lines 1287–1293, 1304), differentiating
  $\varepsilon (\eta_\varepsilon^k - \eta_\varepsilon^{k+l})$ omits the chain-rule factor
  $\partial \eta_\varepsilon / \partial \varepsilon$ on
  $\varepsilon (k \eta_\varepsilon^{k-1} - (k + l) \eta_\varepsilon^{k+l-1})$. Including it
  yields the exact derivative
  $-(\mathbb{E}[D]\eta_\varepsilon - \mathbb{E}[D r_D^{k,l}(\varepsilon)])
  \frac{\partial \eta_\varepsilon}{\partial \varepsilon} +
  \eta_\varepsilon^k (1 - \eta_\varepsilon^l)$, which agrees with the $\varepsilon = 0$ derivative
  formula (`new.tex` line 1304) and makes Proposition C.3 hold across the full domain; the nonzero
  discrepancy for $\varepsilon > 0$ is witnessed by `giantVertexProp_deriv_errata_counterexample`.
-/

public section

namespace Papers.arxiv_2303_16596

open scoped ENNReal Topology
open ProbabilityTheory.ConfigurationModel Filter

/-! ### 1. $\varepsilon$-Transformations, Valid Domain, and Exploded PGF Relations -/

/-- Left-moving $\varepsilon$-transformation $\boldsymbol{r}^{k,l}(\varepsilon)$ on coordinates
$(k, k + l)$, shifting probability-weighted removal mass $\varepsilon$ from $k + l$ to $k$. -/
noncomputable def epsTransform (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) (i : ℕ) : ℝ :=
  if i = k then r k + ε / (p k).toReal
  else if i = k + l then r (k + l) - ε / (p (k + l)).toReal
  else r i

/-- Unapplied unfolding formula for `epsTransform`. -/
theorem epsTransform_def (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) :
    epsTransform p r k l ε = fun i ↦ if i = k then r k + ε / (p k).toReal
      else if i = k + l then r (k + l) - ε / (p (k + l)).toReal else r i := by
  unfold epsTransform; rfl

/-- Coordinatewise unfolding formula for `epsTransform`. -/
theorem epsTransform_apply (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) (i : ℕ) :
    epsTransform p r k l ε i = if i = k then r k + ε / (p k).toReal
      else if i = k + l then r (k + l) - ε / (p (k + l)).toReal else r i := by
  unfold epsTransform; rfl

/-- Evaluation of `epsTransform` at the lower coordinate `k`. -/
@[simp] theorem epsTransform_apply_first (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) :
    epsTransform p r k l ε k = r k + ε / (p k).toReal := by simp [epsTransform_apply]

/-- Evaluation of `epsTransform` at the upper coordinate `k + l` when `1 ≤ l`. -/
@[simp] theorem epsTransform_apply_add (p : PMF ℕ) (r : ℕ → ℝ) (k : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (ε : ℝ) : epsTransform p r k l ε (k + l) = r (k + l) - ε / (p (k + l)).toReal := by
  have hne : k + l ≠ k := by omega
  rw [epsTransform_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Outside `{k, k + l}`, `epsTransform` leaves `r` unchanged. -/
theorem epsTransform_apply_of_ne (p : PMF ℕ) (r : ℕ → ℝ) {k l i : ℕ}
    (hik : i ≠ k) (hikl : i ≠ k + l) (ε : ℝ) : epsTransform p r k l ε i = r i := by
  simp [epsTransform_apply, hik, hikl]

/-- At `ε = 0`, `epsTransform` is the identity on removal sequences. -/
@[simp] theorem epsTransform_zero (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    epsTransform p r k l 0 = r := by ext i; simp [epsTransform_apply]; split_ifs <;> simp [*]

/-- Exact upper endpoint $\min(p_k(1 - r_k), p_{k+l} r_{k+l})$ of the valid $\varepsilon$-domain
keeping $\boldsymbol{r}^{k,l}(\varepsilon)$ inside $[0, 1]^{\mathbb{N}_{\ge 1}}$. -/
noncomputable def epsMax (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) : ℝ :=
  min ((p k).toReal * (1 - r k)) ((p (k + l)).toReal * r (k + l))

/-- Unfolding formula for `epsMax`. -/
theorem epsMax_def (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    epsMax p r k l = min ((p k).toReal * (1 - r k)) ((p (k + l)).toReal * r (k + l)) := by
  unfold epsMax; rfl

/-- For any removal sequence `r` and `1 ≤ k`, `0 ≤ epsMax p r k l`. -/
theorem epsMax_nonneg {p : PMF ℕ} {r : ℕ → ℝ} (hr : IsRemovalSeq r) {k l : ℕ} (hk : 1 ≤ k) :
    0 ≤ epsMax p r k l :=
  le_min (mul_nonneg ENNReal.toReal_nonneg (hr.one_sub_nonneg hk))
    (mul_nonneg ENNReal.toReal_nonneg (hr.nonneg (by omega)))

/-- Upper bound `epsMax p r k l ≤ (p k).toReal * (1 - r k)`. -/
theorem epsMax_le_first (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    epsMax p r k l ≤ (p k).toReal * (1 - r k) := min_le_left _ _

/-- Upper bound `epsMax p r k l ≤ (p (k + l)).toReal * r (k + l)`. -/
theorem epsMax_le_second (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    epsMax p r k l ≤ (p (k + l)).toReal * r (k + l) := min_le_right _ _

private lemma pmf_pos_of_eps_pos {p : PMF ℕ} {r : ℕ → ℝ}
    {k l : ℕ} {ε : ℝ} (hεpos : 0 < ε) (hε : ε ≤ epsMax p r k l) :
    0 < (p k).toReal ∧ 0 < (p (k + l)).toReal := by
  have h1 : 0 < (p k).toReal * (1 - r k) := hεpos.trans_le (hε.trans (epsMax_le_first p r k l))
  have h2 : 0 < (p (k + l)).toReal * r (k + l) :=
    hεpos.trans_le (hε.trans (epsMax_le_second p r k l))
  exact ⟨lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by simp [← h0] at h1,
    lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by simp [← h0] at h2⟩

/-- Probability-weighted removal mass at `k` increases by `ε` on `[0, epsMax p r k l]`. -/
theorem pmf_mul_epsTransform_first {p : PMF ℕ} {r : ℕ → ℝ}
    {k l : ℕ} {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    (p k).toReal * epsTransform p r k l ε k = (p k).toReal * r k + ε := by
  rcases eq_or_lt_of_le hε.1 with rfl | hpos
  · simp
  · have hpk := (pmf_pos_of_eps_pos hpos hε.2).1.ne'
    rw [epsTransform_apply_first]; field_simp [hpk]

/-- Probability-weighted removal mass at `k + l` decreases by `ε` on `[0, epsMax p r k l]`. -/
theorem pmf_mul_epsTransform_add {p : PMF ℕ} {r : ℕ → ℝ}
    {k l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    (p (k + l)).toReal * epsTransform p r k l ε (k + l) = (p (k + l)).toReal * r (k + l) - ε := by
  rcases eq_or_lt_of_le hε.1 with rfl | hpos
  · simp
  · have hpkl := (pmf_pos_of_eps_pos hpos hε.2).2.ne'
    rw [epsTransform_apply_add p r k hl]; field_simp [hpkl]

/-- Retained mass `(1 - r_ε k) p_k` decreases by `ε` on `[0, epsMax p r k l]`. -/
theorem one_sub_epsTransform_mul_pmf_first {p : PMF ℕ} {r : ℕ → ℝ}
    {k l : ℕ} {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    (1 - epsTransform p r k l ε k) * (p k).toReal = (1 - r k) * (p k).toReal - ε := by
  have h := pmf_mul_epsTransform_first hε; linarith

/-- Retained mass `(1 - r_ε (k + l)) p_{k+l}` increases by `ε` on `[0, epsMax p r k l]`. -/
theorem one_sub_epsTransform_mul_pmf_add {p : PMF ℕ} {r : ℕ → ℝ}
    {k l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    (1 - epsTransform p r k l ε (k + l)) * (p (k + l)).toReal =
      (1 - r (k + l)) * (p (k + l)).toReal + ε := by
  have h := pmf_mul_epsTransform_add hl hε; linarith

/-- An $\varepsilon$-transformation preserves `IsRemovalSeq` for all `ε ∈ [0, epsMax p r k l]`. -/
theorem isRemovalSeq_epsTransform {p : PMF ℕ} {r : ℕ → ℝ} (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    IsRemovalSeq (epsTransform p r k l ε) := by
  rcases eq_or_lt_of_le hε.1 with rfl | hpos
  · simpa using hr
  · obtain ⟨hpk, hpkl⟩ := pmf_pos_of_eps_pos hpos hε.2
    rw [isRemovalSeq_iff]
    intro j hj
    by_cases hjk : j = k
    · subst hjk; rw [epsTransform_apply_first]
      refine ⟨add_nonneg (hr.nonneg hk) (div_nonneg hε.1 hpk.le), ?_⟩
      have h1 := hε.2.trans (epsMax_le_first p r j l)
      rw [← le_sub_iff_add_le', div_le_iff₀ hpk]; linarith
    · by_cases hjkl : j = k + l
      · subst hjkl; rw [epsTransform_apply_add p r k hl]
        have h2 := hε.2.trans (epsMax_le_second p r k l)
        refine ⟨sub_nonneg.mpr ((div_le_iff₀ hpkl).mpr (by linarith)), ?_⟩
        linarith [hr.le_one (show 1 ≤ k + l by omega), div_nonneg hε.1 hpkl.le]
      · rw [epsTransform_apply_of_ne p r hjk hjkl]
        exact ⟨hr.nonneg hj, hr.le_one hj⟩

private lemma tsum_two_point_diff {f g : ℕ → ℝ} (hf : Summable f) {a b : ℕ} (hab : a ≠ b)
    (heq : ∀ j : ℕ, j ≠ a → j ≠ b → g j = f j) :
    (∑' j : ℕ, g j) = (∑' j : ℕ, f j) + (g a - f a) + (g b - f b) := by
  have hdiff : Summable (fun j : ℕ ↦ g j - f j) :=
    summable_of_ne_finset_zero (s := {a, b}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [heq j hj.1 hj.2, sub_self]
  have hg : Summable g := by simpa using hf.add hdiff
  have htsum : (∑' j : ℕ, (g j - f j)) = (g a - f a) + (g b - f b) := by
    rw [tsum_eq_sum (s := {a, b}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [heq j hj.1 hj.2, sub_self], Finset.sum_pair hab]
  linarith [hg.tsum_sub hf]

private lemma summable_pmf_mul_removal_all (p : PMF ℕ) {r : ℕ → ℝ} (hr : IsRemovalSeq r) :
    Summable (fun j : ℕ ↦ (p j).toReal * r j) := by
  have hbase : Summable (fun j : ℕ ↦ if j = 0 then (0 : ℝ) else (p j).toReal * r j) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (summable_pmf_toReal p)
    · split_ifs with hj
      · exact le_rfl
      · exact mul_nonneg ENNReal.toReal_nonneg (hr.nonneg (Nat.one_le_iff_ne_zero.mpr hj))
    · split_ifs with hj
      · exact ENNReal.toReal_nonneg
      · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (hr.le_one (Nat.one_le_iff_ne_zero.mpr hj))
  have h0 : Summable (fun j : ℕ ↦ if j = 0 then (p 0).toReal * r 0 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by simp at hj; simp [hj]
  refine (hbase.add h0).congr fun j ↦ ?_; by_cases hj : j = 0 <;> simp [hj]

/-- An $\varepsilon$-transformation preserves `expectedRemoval p` on `[0, epsMax p r k l]`. -/
theorem expectedRemoval_epsTransform {p : PMF ℕ} {r : ℕ → ℝ} (hr : IsRemovalSeq r)
    {k l : ℕ} (_hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    expectedRemoval p (epsTransform p r k l ε) = expectedRemoval p r := by
  rw [expectedRemoval_def, expectedRemoval_def,
    tsum_two_point_diff (summable_pmf_mul_removal_all p hr) (show k ≠ k + l by omega)
      fun j hjk hjkl ↦ by rw [epsTransform_apply_of_ne p r hjk hjkl],
    pmf_mul_epsTransform_first hε, pmf_mul_epsTransform_add hl hε]
  ring

/-- An $\varepsilon$-transformation preserves `IsAlphaSeq p α` on `[0, epsMax p r k l]`. -/
theorem isAlphaSeq_epsTransform {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (h : IsAlphaSeq p α r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    IsAlphaSeq p α (epsTransform p r k l ε) := by
  rw [isAlphaSeq_iff]
  exact ⟨h.alpha_mem, isRemovalSeq_epsTransform h.isRemovalSeq hk hl hε,
    (expectedRemoval_epsTransform h.isRemovalSeq hk hl hε).trans h.expectedRemoval_eq⟩

/-- Expected degree removal decreases linearly by $l \varepsilon$:
$\mathbb{E}[D r_D^{k,l}(\varepsilon)] = \mathbb{E}[D r_D] - l\varepsilon$. -/
theorem expectedDegRemoval_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (_hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    expectedDegRemoval p (epsTransform p r k l ε) = expectedDegRemoval p r - (l : ℝ) * ε := by
  have hsum : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * r j) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hmean
    · rcases eq_or_ne j 0 with rfl | hj
      · simp
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg)
          (hr.nonneg (Nat.one_le_iff_ne_zero.mpr hj))
    · rcases eq_or_ne j 0 with rfl | hj
      · simp
      · exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg)
          (hr.le_one (Nat.one_le_iff_ne_zero.mpr hj))
  rw [expectedDegRemoval_def, expectedDegRemoval_def,
    tsum_two_point_diff hsum (show k ≠ k + l by omega)
      fun j hjk hjkl ↦ by rw [epsTransform_apply_of_ne p r hjk hjkl]]
  have h1 : (k : ℝ) * (p k).toReal * epsTransform p r k l ε k =
      (k : ℝ) * (p k).toReal * r k + (k : ℝ) * ε := by
    rw [mul_assoc (k : ℝ), pmf_mul_epsTransform_first hε]; ring
  have h2 : ((k + l : ℕ) : ℝ) * (p (k + l)).toReal * epsTransform p r k l ε (k + l) =
      ((k + l : ℕ) : ℝ) * (p (k + l)).toReal * r (k + l) - ((k + l : ℕ) : ℝ) * ε := by
    rw [mul_assoc ((k + l : ℕ) : ℝ), pmf_mul_epsTransform_add hl hε]; ring
  rw [h1, h2]; push_cast; ring

/-- Under an $\varepsilon$-transformation, $\beta_\varepsilon = \beta - l \varepsilon$. -/
theorem betaParam_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    betaParam p (epsTransform p r k l ε) = betaParam p r - (l : ℝ) * ε := by
  rw [betaParam_def, betaParam_def, expectedDegRemoval_epsTransform hmean hr hk hl hε,
    expectedRemoval_epsTransform hr hk hl hε]
  ring

/-- Formula $\beta_\varepsilon = \mathbb{E}[D r_D^{k,l}(\varepsilon)] + 1 - \alpha$ for an
$\alpha$-sequence. -/
theorem betaParam_epsTransform_eq_of_isAlphaSeq {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (h : IsAlphaSeq p α r) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    betaParam p (epsTransform p r k l ε) =
      expectedDegRemoval p (epsTransform p r k l ε) + 1 - α :=
  betaParam_eq_of_isAlphaSeq (isAlphaSeq_epsTransform h hk hl hε)

/-- Relation $\beta_\varepsilon g_\varepsilon(s) = \beta g(s) - \varepsilon (s^k - s^{k+l} + l s)$
between the exploded generating functions on $[-1, 1]$. -/
theorem betaParam_mul_genFun_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l))
    {s : ℝ} (hs : |s| ≤ 1) :
    betaParam p (epsTransform p r k l ε) * genFun p (epsTransform p r k l ε) s =
      betaParam p r * genFun p r s - ε * (s ^ k - s ^ (k + l) + (l : ℝ) * s) := by
  have hrε := isRemovalSeq_epsTransform hr hk hl hε
  have hb := (betaParam_pos hp0 hmean hr).ne'
  have hbε := (betaParam_pos hp0 hmean hrε).ne'
  rw [genFun_def, genFun_def, mul_div_cancel₀ _ hbε, mul_div_cancel₀ _ hb,
    expectedDegRemoval_epsTransform hmean hr hk hl hε]
  have htsum := tsum_two_point_diff (summable_genFun_term hr hs)
    (show k - 1 ≠ k + l - 1 by omega)
    (g := fun i : ℕ ↦ (1 - epsTransform p r k l ε (i + 1)) * (p (i + 1)).toReal * s ^ (i + 1))
    fun i hik hikl ↦ by rw [epsTransform_apply_of_ne p r (by omega) (by omega)]
  rw [htsum]
  have hk1 : k - 1 + 1 = k := by omega
  have hkl1 : k + l - 1 + 1 = k + l := by omega
  simp only [hk1, hkl1, one_sub_epsTransform_mul_pmf_first hε,
    one_sub_epsTransform_mul_pmf_add hl hε]
  ring

/-- First-derivative relation
$\beta_\varepsilon g_\varepsilon'(s) = \beta g'(s) -
\varepsilon (k s^{k-1} - (k + l) s^{k+l-1} + l)$ on $[-1, 1]$. -/
theorem betaParam_mul_genFunDeriv_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l))
    {s : ℝ} (hs : |s| ≤ 1) :
    betaParam p (epsTransform p r k l ε) * genFunDeriv p (epsTransform p r k l ε) s =
      betaParam p r * genFunDeriv p r s -
        ε * ((k : ℝ) * s ^ (k - 1) - ((k + l : ℕ) : ℝ) * s ^ (k + l - 1) + (l : ℝ)) := by
  have hrε := isRemovalSeq_epsTransform hr hk hl hε
  have hb := (betaParam_pos hp0 hmean hr).ne'
  have hbε := (betaParam_pos hp0 hmean hrε).ne'
  rw [genFunDeriv_def, genFunDeriv_def, mul_div_cancel₀ _ hbε, mul_div_cancel₀ _ hb,
    expectedDegRemoval_epsTransform hmean hr hk hl hε]
  have htsum := tsum_two_point_diff (summable_branching_term hmean hr hs)
    (show k - 1 ≠ k + l - 1 by omega)
    (g := fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * (1 - epsTransform p r k l ε (i + 1)) *
      (p (i + 1)).toReal * s ^ i)
    fun i hik hikl ↦ by rw [epsTransform_apply_of_ne p r (by omega) (by omega)]
  rw [htsum]
  have hk1 : k - 1 + 1 = k := by omega
  have hkl1 : k + l - 1 + 1 = k + l := by omega
  have term1 : ((k - 1 + 1 : ℕ) : ℝ) * (1 - epsTransform p r k l ε (k - 1 + 1)) *
      (p (k - 1 + 1)).toReal * s ^ (k - 1) =
      (k : ℝ) * ((1 - r k) * (p k).toReal - ε) * s ^ (k - 1) := by
    rw [hk1, mul_assoc ((k : ℝ)), one_sub_epsTransform_mul_pmf_first hε]
  have term2 : ((k + l - 1 + 1 : ℕ) : ℝ) * (1 - epsTransform p r k l ε (k + l - 1 + 1)) *
      (p (k + l - 1 + 1)).toReal * s ^ (k + l - 1) =
      ((k + l : ℕ) : ℝ) * ((1 - r (k + l)) * (p (k + l)).toReal + ε) * s ^ (k + l - 1) := by
    rw [hkl1, mul_assoc (((k + l : ℕ) : ℝ)), one_sub_epsTransform_mul_pmf_add hl hε]
  rw [term1, term2, hk1, hkl1]
  ring

private lemma hasDerivAt_natCast_mul_pow_sub_one {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x ^ (m - 1))
      ((m : ℝ) * ((m : ℝ) - 1) * s ^ (m - 2)) s := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simpa using hasDerivAt_const s (1 : ℝ)
  · convert (hasDerivAt_pow (m - 1) s).const_mul (m : ℝ) using 1
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hexp : m - 1 - 1 = m - 2 := by omega
    rw [hcast, hexp]; ring

/-- Second-derivative relation
$\beta_\varepsilon g_\varepsilon''(s) = \beta g''(s) - \varepsilon (k(k - 1)s^{k-2} -
(k + l)(k + l - 1)s^{k+l-2})$ on $(-1, 1)$. -/
theorem betaParam_mul_genFunDeriv2_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l))
    {s : ℝ} (hs : |s| < 1) :
    betaParam p (epsTransform p r k l ε) * genFunDeriv2 p (epsTransform p r k l ε) s =
      betaParam p r * genFunDeriv2 p r s -
        ε * ((k : ℝ) * ((k : ℝ) - 1) * s ^ (k - 2) -
          ((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) * s ^ (k + l - 2)) := by
  have hrε := isRemovalSeq_epsTransform hr hk hl hε
  have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hs
  have dL : HasDerivAt (fun x ↦ betaParam p (epsTransform p r k l ε) *
        genFunDeriv p (epsTransform p r k l ε) x)
      (betaParam p (epsTransform p r k l ε) * genFunDeriv2 p (epsTransform p r k l ε) s) s :=
    (hasDerivAt_genFunDeriv hmean hrε hs').const_mul _
  have dR : HasDerivAt (fun x ↦ betaParam p r * genFunDeriv p r x -
        ε * ((k : ℝ) * x ^ (k - 1) - ((k + l : ℕ) : ℝ) * x ^ (k + l - 1) + (l : ℝ)))
      (betaParam p r * genFunDeriv2 p r s -
        ε * ((k : ℝ) * ((k : ℝ) - 1) * s ^ (k - 2) -
          ((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) * s ^ (k + l - 2))) s := by
    have d1 : HasDerivAt (fun x ↦ betaParam p r * genFunDeriv p r x)
        (betaParam p r * genFunDeriv2 p r s) s :=
      (hasDerivAt_genFunDeriv hmean hr hs').const_mul (betaParam p r)
    have d2 : HasDerivAt (fun x ↦ ε * ((k : ℝ) * x ^ (k - 1) -
          ((k + l : ℕ) : ℝ) * x ^ (k + l - 1) + (l : ℝ)))
        (ε * ((k : ℝ) * ((k : ℝ) - 1) * s ^ (k - 2) -
          ((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) * s ^ (k + l - 2))) s := by
      have d2a := (hasDerivAt_natCast_mul_pow_sub_one hk s).fun_sub
        (hasDerivAt_natCast_mul_pow_sub_one (by omega : 1 ≤ k + l) s)
      have d2b := d2a.fun_add (hasDerivAt_const s (l : ℝ))
      simpa only [add_zero] using d2b.const_mul ε
    exact d1.fun_sub d2
  have heq : (fun x ↦ betaParam p (epsTransform p r k l ε) *
      genFunDeriv p (epsTransform p r k l ε) x) =ᶠ[𝓝 s]
      (fun x ↦ betaParam p r * genFunDeriv p r x -
        ε * ((k : ℝ) * x ^ (k - 1) - ((k + l : ℕ) : ℝ) * x ^ (k + l - 1) + (l : ℝ))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs'] with x hx
    exact betaParam_mul_genFunDeriv_epsTransform hp0 hmean hr hk hl hε (abs_lt.mpr hx).le
  exact (dL.congr_of_eventuallyEq heq.symm).unique dR

/-- Half-edge extinction parameter $\eta_\varepsilon := \eta_{\boldsymbol{r}^{k,l}(\varepsilon)}$
along an $\varepsilon$-transformation. -/
noncomputable def etaEps (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) : ℝ :=
  etaParam p (epsTransform p r k l ε)
/-- Unapplied unfolding formula for `etaEps`. -/
theorem etaEps_def (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    etaEps p r k l = fun ε ↦ etaParam p (epsTransform p r k l ε) := by unfold etaEps; rfl
/-- Pointwise unfolding formula for `etaEps`. -/
theorem etaEps_apply (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) :
    etaEps p r k l ε = etaParam p (epsTransform p r k l ε) := by unfold etaEps; rfl
/-- At `ε = 0`, `etaEps p r k l 0 = etaParam p r`. -/
@[simp]
theorem etaEps_zero (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    etaEps p r k l 0 = etaParam p r := by
  simp [etaEps_apply]

/-- Limiting giant vertex proportion $\rho^{k,l}(\varepsilon)$ via $\beta_\varepsilon
g_\varepsilon(\eta_\varepsilon)$. -/
theorem giantVertexProp_epsTransform_eq_genFun_eps {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    giantVertexProp p (epsTransform p r k l ε) =
      1 - α + (expectedDegRemoval p r - (l : ℝ) * ε) * etaEps p r k l ε -
        betaParam p (epsTransform p r k l ε) *
          genFun p (epsTransform p r k l ε) (etaEps p r k l ε) := by
  have hεα := isAlphaSeq_epsTransform h hk hl hε
  rw [giantVertexProp_eq_genFun hp0 hmean hεα.isRemovalSeq, etaEps_apply]
  have hb := betaParam_eq_of_isAlphaSeq hεα
  have hed := expectedDegRemoval_epsTransform hmean h.isRemovalSeq hk hl hε
  rw [hb, hed]
  ring

/-- Limiting giant vertex proportion $\rho^{k,l}(\varepsilon)$ in terms of the base exploded
PGF $g$: $\rho^{k,l}(\varepsilon) = 1 - \alpha - \beta g(\eta_\varepsilon) + \varepsilon
(\eta_\varepsilon^k - \eta_\varepsilon^{k+l}) + \mathbb{E}[D r_D] \eta_\varepsilon$. -/
theorem giantVertexProp_epsTransform_eq_base_genFun {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    giantVertexProp p (epsTransform p r k l ε) =
      1 - α - betaParam p r * genFun p r (etaEps p r k l ε) +
        ε * ((etaEps p r k l ε) ^ k - (etaEps p r k l ε) ^ (k + l)) +
        expectedDegRemoval p r * etaEps p r k l ε := by
  have hrε := (isAlphaSeq_epsTransform h hk hl hε).isRemovalSeq
  have hη := etaParam_mem_Icc hp0 hmean hrε
  rw [giantVertexProp_epsTransform_eq_genFun_eps hp0 hmean h hk hl hε, etaEps_apply,
    betaParam_mul_genFun_epsTransform hp0 hmean h.isRemovalSeq hk hl hε
      (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩)]
  ring

/-! ### 2. Monotonicity and Preservation of Supercriticality -/

/-- Exact `ℝ≥0∞` supercriticality formula under an $\varepsilon$-transformation:
$\nu_{\boldsymbol{r}^{k,l}(\varepsilon)} = \nu_{\boldsymbol{r}} +
\frac{((k + l)(k + l - 1) - k(k - 1))\varepsilon}{\mathbb{E}[D]}$. -/
theorem nuENNReal_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    nuENNReal p (epsTransform p r k l ε) =
      nuENNReal p r + ENNReal.ofReal
        (((((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1)) * ε) /
          pmfMean p) := by
  have hrε := isRemovalSeq_epsTransform hr hk hl hε
  let s : Finset ℕ := {k, k + l}
  have hne : k ≠ k + l := by omega
  let f : (ℕ → ℝ) → ℕ → ℝ≥0∞ := fun q j ↦
    ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - q j)) * p j
  have hf_toReal : ∀ q : ℕ → ℝ, IsRemovalSeq q → ∀ j : ℕ,
      f q j = ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * ((1 - q j) * (p j).toReal)) := by
    intro q hq j
    have hmul : (j : ℝ) * ((j : ℝ) - 1) * ((1 - q j) * (p j).toReal) =
        ((j : ℝ) * ((j : ℝ) - 1) * (1 - q j)) * (p j).toReal := by ring
    dsimp [f]
    rw [hmul, ENNReal.ofReal_mul (nu_coef_nonneg hq j), ENNReal.ofReal_toReal (p.apply_ne_top j)]
  have hcompl : (∑' j : ↥(s : Set ℕ)ᶜ, f (epsTransform p r k l ε) j) =
      ∑' j : ↥(s : Set ℕ)ᶜ, f r j := by
    refine tsum_congr fun ⟨j, hj⟩ ↦ ?_
    have hj' : j ≠ k ∧ j ≠ k + l := by
      simpa [s, Finset.mem_insert, Finset.mem_singleton, not_or] using hj
    dsimp [f]; rw [epsTransform_apply_of_ne p r hj'.1 hj'.2]
  have hcoef_pos : 0 ≤ (((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) -
      (k : ℝ) * ((k : ℝ) - 1)) * ε := by
    refine mul_nonneg ?_ hε.1
    have hkl_gt : (k : ℝ) ≤ ((k + l : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k l
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hpair : ∑ j ∈ s, f (epsTransform p r k l ε) j =
      ∑ j ∈ s, f r j + ENNReal.ofReal
        ((((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) - (k : ℝ) * ((k : ℝ) - 1)) * ε) := by
    rw [Finset.sum_pair hne, Finset.sum_pair hne,
      hf_toReal _ hrε k, hf_toReal _ hrε (k + l), hf_toReal _ hr k, hf_toReal _ hr (k + l),
      one_sub_epsTransform_mul_pmf_first hε,
      one_sub_epsTransform_mul_pmf_add hl hε]
    have ha1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((1 - r k) * (p k).toReal - ε) := by
      rw [← one_sub_epsTransform_mul_pmf_first hε, ← mul_assoc]
      exact mul_nonneg (nu_coef_nonneg hrε k) ENNReal.toReal_nonneg
    have ha2 : 0 ≤ ((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) *
        ((1 - r (k + l)) * (p (k + l)).toReal + ε) := by
      rw [← one_sub_epsTransform_mul_pmf_add hl hε, ← mul_assoc]
      exact mul_nonneg (nu_coef_nonneg hrε (k + l)) ENNReal.toReal_nonneg
    have hb1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((1 - r k) * (p k).toReal) := by
      rw [← mul_assoc]; exact mul_nonneg (nu_coef_nonneg hr k) ENNReal.toReal_nonneg
    have hb2 : 0 ≤ ((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) *
        ((1 - r (k + l)) * (p (k + l)).toReal) := by
      rw [← mul_assoc]; exact mul_nonneg (nu_coef_nonneg hr (k + l)) ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_add hb1 hb2,
      ← ENNReal.ofReal_add (add_nonneg hb1 hb2) hcoef_pos]
    exact congrArg ENNReal.ofReal (by ring)
  rw [nuENNReal_def, nuENNReal_def, tsum_ennreal_mul_pmf_eq_ofReal_pmfMean hmean]
  change (∑' j : ℕ, f (epsTransform p r k l ε) j) / ENNReal.ofReal (pmfMean p) =
    (∑' j : ℕ, f r j) / ENNReal.ofReal (pmfMean p) + _
  rw [← sum_add_tsum_compl s (f (epsTransform p r k l ε)),
    ← sum_add_tsum_compl s (f r), hcompl, hpair]
  have hcomm : ∑ j ∈ s, f r j +
      ENNReal.ofReal ((((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) -
        (k : ℝ) * ((k : ℝ) - 1)) * ε) + ∑' j : ↥(s : Set ℕ)ᶜ, f r j =
      (∑ j ∈ s, f r j + ∑' j : ↥(s : Set ℕ)ᶜ, f r j) +
      ENNReal.ofReal ((((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) -
        (k : ℝ) * ((k : ℝ) - 1)) * ε) := by ac_rfl
  rw [hcomm, ENNReal.add_div, ← ENNReal.ofReal_div_of_pos (pmfMean_pos hp0 hmean)]

/-- An $\varepsilon$-transformation is nondecreasing in $\nu_{\boldsymbol{r}}$ on
`[0, epsMax p r k l]`. -/
theorem nuENNReal_le_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    nuENNReal p r ≤ nuENNReal p (epsTransform p r k l ε) := by
  rw [nuENNReal_epsTransform hp0 hmean hr hk hl hε]; exact self_le_add_right _ _

/-- Strict increase $\nu_{\boldsymbol{r}} < \nu_{\boldsymbol{r}^{k,l}(\varepsilon)}$ for `0 < ε`
whenever $\nu_{\boldsymbol{r}} \neq \infty$. -/
theorem nuENNReal_lt_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (epsMax p r k l))
    (hfin : nuENNReal p r ≠ ⊤) :
    nuENNReal p r < nuENNReal p (epsTransform p r k l ε) := by
  rw [nuENNReal_epsTransform hp0 hmean hr hk hl ⟨hε.1.le, hε.2⟩]
  refine ENNReal.lt_add_right hfin ?_
  rw [ENNReal.ofReal_ne_zero_iff]
  refine div_pos (mul_pos ?_ hε.1) (pmfMean_pos hp0 hmean)
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hcast : ((k + l : ℕ) : ℝ) = (k : ℝ) + (l : ℝ) := Nat.cast_add k l
  rw [hcast]; nlinarith

/-- Supercriticality is preserved under any $\varepsilon$-transformation on `[0, epsMax p r k l]`:
$\nu_{\boldsymbol{r}} > 1 \implies \nu_{\boldsymbol{r}^{k,l}(\varepsilon)} > 1$. -/
theorem one_lt_nuENNReal_epsTransform {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hnu : (1 : ℝ≥0∞) < nuENNReal p r) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    (1 : ℝ≥0∞) < nuENNReal p (epsTransform p r k l ε) :=
  hnu.trans_le (nuENNReal_le_epsTransform hp0 hmean hr hk hl hε)

/-! ### 3. Polynomial Negativity and Differentiability of $\eta_\varepsilon$ -/

/-- For $1 \le k$, $1 \le l$, and $s \in (0, 1)$,
$(k + l) s^{k+l-1} - k s^{k-1} - l < 0$. -/
theorem poly_eps_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ((k + l : ℕ) : ℝ) * s ^ (k + l - 1) - (k : ℝ) * s ^ (k - 1) - (l : ℝ) < 0 := by
  have hexp : k + l - 1 = (k - 1) + l := by omega
  have hpow : s ^ (k + l - 1) = s ^ (k - 1) * s ^ l := by rw [hexp, pow_add]
  have hid : ((k + l : ℕ) : ℝ) * s ^ (k + l - 1) - (k : ℝ) * s ^ (k - 1) - (l : ℝ) =
      (k : ℝ) * s ^ (k - 1) * (s ^ l - 1) + (l : ℝ) * (s ^ (k + l - 1) - 1) := by
    push_cast; rw [hpow]; ring
  rw [hid]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hsk_pos : 0 < s ^ (k - 1) := pow_pos hs.1 (k - 1)
  have hsl_lt : s ^ l < 1 := pow_lt_one₀ hs.1.le hs.2 (by omega)
  have hskl_lt : s ^ (k + l - 1) < 1 := pow_lt_one₀ hs.1.le hs.2 (by omega)
  exact add_neg (mul_neg_of_pos_of_neg (mul_pos hk_pos hsk_pos) (sub_neg.mpr hsl_lt))
    (mul_neg_of_pos_of_neg hl_pos (sub_neg.mpr hskl_lt))

/-- Strict monotonicity of `genFunDeriv2 p q` on `[0, 1)` when `1 < nuENNReal p q`. -/
theorem strictMonoOn_genFunDeriv2 {p : PMF ℕ} {q : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hq : IsRemovalSeq q) (hnu : (1 : ℝ≥0∞) < nuENNReal p q) :
    StrictMonoOn (genFunDeriv2 p q) (Set.Ico 0 1) := by
  have hsup := (isSupercriticalPMF_iff _).mp
    ((one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF hp0 hmean hq).mp hnu)
  have ⟨m, hm, hpos⟩ : ∃ m : ℕ, 3 ≤ m ∧ 0 < (1 - q m) * (p m).toReal := by
    by_contra! hall
    refine not_lt_zero (lt_of_lt_of_eq hsup (tsum_eq_zero_iff.mpr fun m ↦ ?_))
    split_ifs with hm; swap; · rfl
    have htr : (explodedPMF p q hp0 hmean hq m).toReal = 0 := by
      rw [toReal_explodedPMF_of_ne_one hp0 hmean hq (by omega), le_antisymm (hall m hm)
        (mul_nonneg (hq.one_sub_nonneg (by omega)) ENNReal.toReal_nonneg), zero_div]
    simp [((ENNReal.toReal_eq_zero_iff _).mp htr).resolve_right
      ((explodedPMF p q hp0 hmean hq).apply_ne_top m)]
  intro x hx y hy hxy
  rw [genFunDeriv2_def, genFunDeriv2_def]
  refine div_lt_div_of_pos_right ?_ (betaParam_pos hp0 hmean hq)
  refine Summable.tsum_lt_tsum_of_nonneg (i := m - 2)
    (fun j ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) (hq.one_sub_nonneg (by omega))) ENNReal.toReal_nonneg)
      (pow_nonneg hx.1 j))
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le j)
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (hq.one_sub_nonneg (by omega))) ENNReal.toReal_nonneg))
    ?_ (summable_genFunDeriv2_term hmean hq (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩))
  have hcoef : 0 < ((m - 2 + 2 : ℕ) : ℝ) * ((m - 2 + 1 : ℕ) : ℝ) *
      (1 - q (m - 2 + 2)) * (p (m - 2 + 2)).toReal := by
    rw [mul_assoc (((m - 2 + 2 : ℕ) : ℝ) * ((m - 2 + 1 : ℕ) : ℝ)),
      show m - 2 + 2 = m by omega]
    exact mul_pos (by positivity) hpos
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by omega)) hcoef

/-- For any supercritical $\alpha$-sequence `q`, Rolle's theorem on
$[\eta_{\boldsymbol{q}}, 1]$ yields
$\mathbb{E}[D] - \beta_{\boldsymbol{q}} g_{\boldsymbol{q}}''(\eta_{\boldsymbol{q}}) > 0$. -/
theorem pmfMean_sub_betaParam_mul_genFunDeriv2_pos {p : PMF ℕ} {α : ℝ} {q : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hq : IsAlphaSeq p α q) (hnu : (1 : ℝ≥0∞) < nuENNReal p q) :
    0 < pmfMean p - betaParam p q * genFunDeriv2 p q (etaParam p q) := by
  let η := etaParam p q
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 := hq.etaParam_mem_Ioo hp0 hmean hnu
  have hb : 0 < betaParam p q := betaParam_pos hp0 hmean hq.isRemovalSeq
  let h : ℝ → ℝ := fun x ↦ betaParam p q * genFunDeriv p q x - pmfMean p * x
  have hcont : ContinuousOn h (Set.Icc η 1) :=
    (continuousOn_const.mul ((continuousOn_genFunDeriv hmean hq.isRemovalSeq).mono
      (Set.Icc_subset_Icc_left hη.1.le))).sub (continuousOn_const.mul continuousOn_id)
  have h_eta : h η = 0 := by
    dsimp [h, η]; rw [genFunDeriv_etaParam hp0 hmean hq.isRemovalSeq]; field_simp [hb.ne']; ring
  have h_one : h 1 = 0 := by
    dsimp [h]; rw [genFunDeriv_one hp0 hmean hq.isRemovalSeq]; field_simp [hb.ne']; ring
  have hderiv : ∀ x ∈ Set.Ioo η 1,
      HasDerivAt h (betaParam p q * genFunDeriv2 p q x - pmfMean p) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hη.1, hx.1], hx.2⟩
    have d1 : HasDerivAt (fun y ↦ betaParam p q * genFunDeriv p q y)
        (betaParam p q * genFunDeriv2 p q x) x :=
      (hasDerivAt_genFunDeriv hmean hq.isRemovalSeq hx').const_mul (betaParam p q)
    have d2 : HasDerivAt (fun y ↦ pmfMean p * y) (pmfMean p) x := by
      simpa using (hasDerivAt_id x).const_mul (pmfMean p)
    exact d1.sub d2
  obtain ⟨φ, hφ, hφ0⟩ := exists_hasDerivAt_eq_zero hη.2 hcont (h_eta.trans h_one.symm) hderiv
  have hlt := strictMonoOn_genFunDeriv2 hp0 hmean hq.isRemovalSeq hnu
    ⟨hη.1.le, hη.2⟩ ⟨(hη.1.trans hφ.1).le, hφ.2⟩ hφ.1
  have hmul : betaParam p q * genFunDeriv2 p q η < betaParam p q * genFunDeriv2 p q φ :=
    mul_lt_mul_of_pos_left hlt hb
  linarith

/-- Positivity $\mathbb{E}[D] - \beta_\varepsilon g_\varepsilon''(\eta_\varepsilon) > 0$ of the
denominator of $\partial \eta_\varepsilon / \partial \varepsilon$ across `[0, epsMax p r k l]`. -/
theorem denom_etaEpsDeriv_pos {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    0 < pmfMean p - betaParam p (epsTransform p r k l ε) *
      genFunDeriv2 p (epsTransform p r k l ε) (etaEps p r k l ε) :=
  pmfMean_sub_betaParam_mul_genFunDeriv2_pos hp0 hmean (isAlphaSeq_epsTransform h hk hl hε)
    (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε)

/-- Closed-form derivative expression
$\frac{\partial \eta_\varepsilon}{\partial \varepsilon} =
\frac{(k + l)\eta_\varepsilon^{k+l-1} - k\eta_\varepsilon^{k-1} - l}
{\mathbb{E}[D] - \beta_\varepsilon g_\varepsilon''(\eta_\varepsilon)}$. -/
noncomputable def etaEpsDeriv (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) : ℝ :=
  (((k + l : ℕ) : ℝ) * (etaEps p r k l ε) ^ (k + l - 1) -
      (k : ℝ) * (etaEps p r k l ε) ^ (k - 1) - (l : ℝ)) /
    (pmfMean p - betaParam p (epsTransform p r k l ε) *
      genFunDeriv2 p (epsTransform p r k l ε) (etaEps p r k l ε))

/-- Unapplied unfolding formula for `etaEpsDeriv`. -/
theorem etaEpsDeriv_def (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    etaEpsDeriv p r k l = fun ε ↦
      (((k + l : ℕ) : ℝ) * (etaEps p r k l ε) ^ (k + l - 1) -
          (k : ℝ) * (etaEps p r k l ε) ^ (k - 1) - (l : ℝ)) /
        (pmfMean p - betaParam p (epsTransform p r k l ε) *
          genFunDeriv2 p (epsTransform p r k l ε) (etaEps p r k l ε)) := by
  unfold etaEpsDeriv; rfl

/-- Pointwise unfolding formula for `etaEpsDeriv`. -/
theorem etaEpsDeriv_apply (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) :
    etaEpsDeriv p r k l ε =
      (((k + l : ℕ) : ℝ) * (etaEps p r k l ε) ^ (k + l - 1) -
          (k : ℝ) * (etaEps p r k l ε) ^ (k - 1) - (l : ℝ)) /
        (pmfMean p - betaParam p (epsTransform p r k l ε) *
          genFunDeriv2 p (epsTransform p r k l ε) (etaEps p r k l ε)) := by
  unfold etaEpsDeriv; rfl

/-- Strict negativity $\frac{\partial \eta_\varepsilon}{\partial \varepsilon} < 0$ across
`[0, epsMax p r k l]` when `1 < nuENNReal p r`. -/
theorem etaEpsDeriv_neg {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    etaEpsDeriv p r k l ε < 0 := by
  rw [etaEpsDeriv_apply]
  have hη : etaEps p r k l ε ∈ Set.Ioo (0 : ℝ) 1 :=
    (isAlphaSeq_epsTransform h hk hl hε).etaParam_mem_Ioo hp0 hmean
      (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε)
  exact div_neg_of_neg_of_pos (poly_eps_neg hk hl hη)
    (denom_etaEpsDeriv_pos hp0 hmean h hnu hk hl hε)

private noncomputable def etaImplicitFun (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (y x : ℝ) : ℝ :=
  betaParam p r * genFunDeriv p r x -
    y * ((k : ℝ) * x ^ (k - 1) - ((k + l : ℕ) : ℝ) * x ^ (k + l - 1) + (l : ℝ)) -
    pmfMean p * x

private lemma etaImplicitFun_eq {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {y : ℝ} (hy : y ∈ Set.Icc 0 (epsMax p r k l))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    etaImplicitFun p r k l y x =
      betaParam p (epsTransform p r k l y) * genFunDeriv p (epsTransform p r k l y) x -
        pmfMean p * x := by
  dsimp [etaImplicitFun]
  rw [betaParam_mul_genFunDeriv_epsTransform hp0 hmean hr hk hl hy
    (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)]

private lemma etaImplicitFun_etaEps {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {y : ℝ} (hy : y ∈ Set.Icc 0 (epsMax p r k l)) :
    etaImplicitFun p r k l y (etaEps p r k l y) = 0 := by
  have hry := isRemovalSeq_epsTransform hr hk hl hy
  have hη := etaParam_mem_Icc hp0 hmean hry
  rw [etaEps_apply, etaImplicitFun_eq hp0 hmean hr hk hl hy hη,
    genFunDeriv_etaParam hp0 hmean hry]
  have hb := (betaParam_pos hp0 hmean hry).ne'
  field_simp [hb]; ring

/-- Implicit relation $\beta g'(\eta_\varepsilon) - \varepsilon (k\eta_\varepsilon^{k-1} -
(k + l)\eta_\varepsilon^{k+l-1} + l) = \mathbb{E}[D]\eta_\varepsilon$. -/
theorem betaParam_mul_genFunDeriv_etaEps {p : PMF ℕ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    betaParam p r * genFunDeriv p r (etaEps p r k l ε) -
      ε * ((k : ℝ) * (etaEps p r k l ε) ^ (k - 1) -
        ((k + l : ℕ) : ℝ) * (etaEps p r k l ε) ^ (k + l - 1) + (l : ℝ)) =
      pmfMean p * etaEps p r k l ε := by
  have h0 := etaImplicitFun_etaEps hp0 hmean hr hk hl hε
  dsimp [etaImplicitFun] at h0; linarith

/-- Continuity of $\varepsilon \mapsto \eta_\varepsilon$ on `[0, epsMax p r k l]` when
`1 < nuENNReal p r`. -/
theorem continuousOn_etaEps {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ContinuousOn (etaEps p r k l) (Set.Icc 0 (epsMax p r k l)) := by
  intro ε hε
  rw [Metric.continuousWithinAt_iff]
  intro δ₀ hδ₀
  let rε := epsTransform p r k l ε
  have hεα := isAlphaSeq_epsTransform h hk hl hε
  have hnuε := one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε
  let η := etaEps p r k l ε
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 := hεα.etaParam_mem_Ioo hp0 hmean hnuε
  let d := betaParam p rε * genFunDeriv2 p rε η - pmfMean p
  have hd_neg : d < 0 := by
    dsimp [d, rε, η]; linarith [denom_etaEpsDeriv_pos hp0 hmean h hnu hk hl hε]
  have hf_deriv :
      HasDerivAt (fun x ↦ betaParam p rε * genFunDeriv p rε x - pmfMean p * x) d η := by
    have hη' : η ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hη.1], hη.2⟩
    have d1 : HasDerivAt (fun x ↦ betaParam p rε * genFunDeriv p rε x)
        (betaParam p rε * genFunDeriv2 p rε η) η :=
      (hasDerivAt_genFunDeriv hmean hεα.isRemovalSeq hη').const_mul (betaParam p rε)
    have d2 : HasDerivAt (fun x ↦ pmfMean p * x) (pmfMean p) η := by
      simpa using (hasDerivAt_id η).const_mul (pmfMean p)
    exact d1.sub d2
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hf_deriv) (-d / 2) (by linarith)
  let δ := min (min (δ₀ / 2) (δ₁ / 2)) (min (η / 2) ((1 - η) / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith [hη.1]) (by linarith [hη.2]))
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hδ_lt_η : δ < η :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [hη.1]))
  have hδ_lt_1η : δ < 1 - η :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith [hη.2]))
  have hf_η : betaParam p rε * genFunDeriv p rε η - pmfMean p * η = 0 := by
    have h0 := etaImplicitFun_etaEps hp0 hmean h.isRemovalSeq hk hl hε
    rwa [etaImplicitFun_eq hp0 hmean h.isRemovalSeq hk hl hε ⟨hη.1.le, hη.2.le⟩] at h0
  have h_left_pos : 0 < etaImplicitFun p r k l ε (η - δ) := by
    have hsl := hball (x := η - δ) (fun h ↦ by simp only [Set.mem_singleton_iff] at h; linarith)
      (by rw [Real.dist_eq, show η - δ - η = -δ by ring, abs_neg, abs_of_pos hδ_pos]
          exact hδ_lt_δ₁)
    rw [Real.dist_eq, slope_def_field, hf_η, sub_zero, show η - δ - η = -δ by ring] at hsl
    have hdiv_neg :
        (betaParam p rε * genFunDeriv p rε (η - δ) - pmfMean p * (η - δ)) / (-δ) < 0 := by
      linarith [(abs_lt.mp hsl).2]
    have hval_pos : 0 < betaParam p rε * genFunDeriv p rε (η - δ) - pmfMean p * (η - δ) := by
      by_contra! hle
      have := div_nonneg_of_nonpos hle (show (-δ) ≤ 0 by linarith)
      linarith
    rwa [etaImplicitFun_eq hp0 hmean h.isRemovalSeq hk hl hε ⟨by linarith, by linarith⟩]
  have h_right_neg : etaImplicitFun p r k l ε (η + δ) < 0 := by
    have hsl := hball (x := η + δ) (fun h ↦ by simp only [Set.mem_singleton_iff] at h; linarith)
      (by rw [Real.dist_eq, show η + δ - η = δ by ring, abs_of_pos hδ_pos]; exact hδ_lt_δ₁)
    rw [Real.dist_eq, slope_def_field, hf_η, sub_zero, show η + δ - η = δ by ring] at hsl
    have hdiv_neg : (betaParam p rε * genFunDeriv p rε (η + δ) - pmfMean p * (η + δ)) / δ < 0 :=
      by linarith [(abs_lt.mp hsl).2]
    have hval_neg : betaParam p rε * genFunDeriv p rε (η + δ) - pmfMean p * (η + δ) < 0 := by
      by_contra! hge
      have := div_nonneg hge hδ_pos.le
      linarith
    rwa [etaImplicitFun_eq hp0 hmean h.isRemovalSeq hk hl hε ⟨by linarith, by linarith⟩]
  have hcont_left : Continuous fun y : ℝ ↦ etaImplicitFun p r k l y (η - δ) := by
    dsimp [etaImplicitFun]; fun_prop
  have hcont_right : Continuous fun y : ℝ ↦ etaImplicitFun p r k l y (η + δ) := by
    dsimp [etaImplicitFun]; fun_prop
  obtain ⟨γ₁, hγ₁, hb₁⟩ := Metric.continuous_iff.mp hcont_left ε
    (etaImplicitFun p r k l ε (η - δ)) h_left_pos
  obtain ⟨γ₂, hγ₂, hb₂⟩ := Metric.continuous_iff.mp hcont_right ε
    (-etaImplicitFun p r k l ε (η + δ)) (by linarith)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun {y} hy hdist ↦ ?_⟩
  have hy_left : 0 < etaImplicitFun p r k l y (η - δ) := by
    have := hb₁ y (hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
  have hy_right : etaImplicitFun p r k l y (η + δ) < 0 := by
    have := hb₂ y (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hcont_x : ContinuousOn (etaImplicitFun p r k l y) (Set.Icc (η - δ) (η + δ)) := by
    have hsub : Set.Icc (η - δ) (η + δ) ⊆ Set.Icc 0 1 :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ContinuousOn.congr ?_ fun x hx ↦
      etaImplicitFun_eq hp0 hmean h.isRemovalSeq hk hl hy (hsub hx)
    exact (continuousOn_const.mul ((continuousOn_genFunDeriv hmean
      (isRemovalSeq_epsTransform h.isRemovalSeq hk hl hy)).mono hsub)).sub
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨z, hz, hz0⟩ := isPreconnected_Icc.intermediate_value₂ (a := η - δ) (b := η + δ)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ continuousOn_const hcont_x
    hy_left.le hy_right.le
  have hyα := isAlphaSeq_epsTransform h hk hl hy
  have hnuy := one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hy
  obtain ⟨_, _, huniq⟩ := hyα.etaParam_unique_Ioo hp0 hmean hnuy
  have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hz_eq : genFunDeriv p (epsTransform p r k l y) z =
      (pmfMean p / betaParam p (epsTransform p r k l y)) * z := by
    rw [etaImplicitFun_eq hp0 hmean h.isRemovalSeq hk hl hy ⟨hz_Ioo.1.le, hz_Ioo.2.le⟩] at hz0
    have hby := (betaParam_pos hp0 hmean hyα.isRemovalSeq).ne'
    exact mul_left_cancel₀ hby (by field_simp [hby]; linarith)
  have hzy : etaEps p r k l y = z := by
    rw [etaEps_apply]
    exact (huniq (etaParam p (epsTransform p r k l y))
      ⟨hyα.etaParam_mem_Ioo hp0 hmean hnuy,
        genFunDeriv_etaParam hp0 hmean hyα.isRemovalSeq⟩).trans
      (huniq z ⟨hz_Ioo, hz_eq⟩).symm
  rw [Real.dist_eq, hzy, abs_lt]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Differentiability of $\varepsilon \mapsto \eta_\varepsilon$ on `[0, epsMax p r k l]` with
derivative `etaEpsDeriv p r k l ε < 0` when `1 < nuENNReal p r`. -/
theorem hasDerivWithinAt_etaEps {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    HasDerivWithinAt (etaEps p r k l) (etaEpsDeriv p r k l ε) (Set.Icc 0 (epsMax p r k l)) ε := by
  let S := Set.Icc 0 (epsMax p r k l)
  let η := etaEps p r k l ε
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 :=
    (isAlphaSeq_epsTransform h hk hl hε).etaParam_mem_Ioo hp0 hmean
      (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε)
  let P : ℝ → ℝ := fun x ↦ (k : ℝ) * x ^ (k - 1) - ((k + l : ℕ) : ℝ) * x ^ (k + l - 1) + (l : ℝ)
  let Q : ℝ → ℝ := fun x ↦ (k : ℝ) * ((k : ℝ) - 1) * x ^ (k - 2) -
    ((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) * x ^ (k + l - 2)
  let G : ℝ → ℝ → ℝ := fun y x ↦ betaParam p r * genFunDeriv2 p r x - y * Q x - pmfMean p
  have hG_eq : ∀ {y : ℝ}, y ∈ S → ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      G y x = betaParam p (epsTransform p r k l y) *
        genFunDeriv2 p (epsTransform p r k l y) x - pmfMean p := fun {y} hy {x} hx ↦ by
    dsimp [G, Q]; rw [betaParam_mul_genFunDeriv2_epsTransform hp0 hmean h.isRemovalSeq hk hl hy
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)]
  have hmvt : ∀ y : ℝ, ∃ ξ : ℝ, y ∈ S → ξ ∈ Set.uIcc η (etaEps p r k l y) ∧
      G y ξ * (etaEps p r k l y - η) = (y - ε) * P η := fun y ↦ by
    by_cases hy : y ∈ S
    · let ηy := etaEps p r k l y
      have hry := (isAlphaSeq_epsTransform h hk hl hy).isRemovalSeq
      have hηy : ηy ∈ Set.Ioo (0 : ℝ) 1 :=
        (isAlphaSeq_epsTransform h hk hl hy).etaParam_mem_Ioo hp0 hmean
          (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hy)
      have hdiff : etaImplicitFun p r k l y ηy - etaImplicitFun p r k l y η = (y - ε) * P η := by
        have h1 := etaImplicitFun_etaEps hp0 hmean h.isRemovalSeq hk hl hy
        have h2 := etaImplicitFun_etaEps hp0 hmean h.isRemovalSeq hk hl hε
        dsimp [etaImplicitFun, P, η, ηy] at h1 h2 ⊢; linarith
      let fy : ℝ → ℝ := fun x ↦ betaParam p (epsTransform p r k l y) *
        genFunDeriv p (epsTransform p r k l y) x - pmfMean p * x
      have hfy_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt fy (G y x) x := fun x hx ↦ by
        rw [hG_eq hy hx]
        have d1 := (hasDerivAt_genFunDeriv hmean hry ⟨by linarith [hx.1], hx.2⟩).const_mul
          (betaParam p (epsTransform p r k l y))
        have d2 : HasDerivAt (fun z ↦ pmfMean p * z) (pmfMean p) x := by
          simpa using (hasDerivAt_id x).const_mul (pmfMean p)
        exact d1.sub d2
      have hfy_cont : ContinuousOn fy (Set.Icc 0 1) :=
        (continuousOn_const.mul (continuousOn_genFunDeriv hmean hry)).sub
          (continuousOn_const.mul continuousOn_id)
      have hfy_eq : fy ηy - fy η = (y - ε) * P η := by
        dsimp [fy]
        rw [← etaImplicitFun_eq hp0 hmean h.isRemovalSeq hk hl hy ⟨hηy.1.le, hηy.2.le⟩,
          ← etaImplicitFun_eq hp0 hmean h.isRemovalSeq hk hl hy ⟨hη.1.le, hη.2.le⟩]
        exact hdiff
      rcases lt_trichotomy η ηy with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope fy (G y) hlt
          (hfy_cont.mono (fun x hx ↦ ⟨by linarith [hη.1, hx.1], by linarith [hηy.2, hx.2]⟩))
          fun x hx ↦ hfy_deriv x ⟨by linarith [hη.1, hx.1], by linarith [hηy.2, hx.2]⟩
        refine ⟨ξ, fun _ ↦ ⟨Set.uIcc_of_le hlt.le ▸ Set.Ioo_subset_Icc_self hξ, ?_⟩⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hsl; linarith
      · refine ⟨η, fun _ ↦ ⟨Set.left_mem_uIcc, ?_⟩⟩
        have h0 : fy ηy - fy η = 0 := by rw [heq, sub_self]
        change G y η * (ηy - η) = (y - ε) * P η; rw [← heq, sub_self, mul_zero]; linarith
      · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope fy (G y) hgt
          (hfy_cont.mono (fun x hx ↦ ⟨by linarith [hηy.1, hx.1], by linarith [hη.2, hx.2]⟩))
          fun x hx ↦ hfy_deriv x ⟨by linarith [hηy.1, hx.1], by linarith [hη.2, hx.2]⟩
        refine ⟨ξ, fun _ ↦ ⟨Set.uIcc_of_ge hgt.le ▸ Set.Ioo_subset_Icc_self hξ, ?_⟩⟩
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hsl; linarith
    · exact ⟨η, fun hmem ↦ absurd hmem hy⟩
  let ξ : ℝ → ℝ := fun y ↦ (hmvt y).choose
  have hη_tendsto : Tendsto (etaEps p r k l) (𝓝[S \ {ε}] ε) (𝓝 η) :=
    (continuousOn_etaEps hp0 hmean h hnu hk hl ε hε).mono Set.sdiff_subset
  have hξ_tendsto : Tendsto ξ (𝓝[S \ {ε}] ε) (𝓝 η) := by
    rw [Metric.tendsto_nhds] at hη_tendsto ⊢
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin, hη_tendsto δ hδ] with y hy hyd
    have hmem := ((hmvt y).choose_spec hy.1).1
    rw [Set.mem_uIcc] at hmem; rw [Real.dist_eq] at hyd ⊢
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at hyd ⊢ <;>
      exact ⟨by linarith, by linarith⟩
  have hG_tendsto : Tendsto (fun y ↦ G y (ξ y)) (𝓝[S \ {ε}] ε) (𝓝 (G ε η)) := by
    have hgen_cont : ContinuousAt (genFunDeriv2 p r) η :=
      (continuousOn_genFunDeriv2 hmean h.isRemovalSeq).continuousAt
        (Ioo_mem_nhds (by linarith [hη.1]) hη.2)
    have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
    have hy_tendsto : Tendsto id (𝓝[S \ {ε}] ε) (𝓝 ε) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((tendsto_const_nhds.mul (hgen_cont.tendsto.comp hξ_tendsto)).sub
      (hy_tendsto.mul (hQ_cont.continuousAt.tendsto.comp hξ_tendsto))).sub tendsto_const_nhds
  have hG_neg : G ε η < 0 := by
    rw [hG_eq hε hη]; linarith [denom_etaEpsDeriv_pos hp0 hmean h hnu hk hl hε]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlim : Tendsto (fun y ↦ P η / G y (ξ y)) (𝓝[S \ {ε}] ε) (𝓝 (etaEpsDeriv p r k l ε)) := by
    have htarget : P η / G ε η = etaEpsDeriv p r k l ε := by
      rw [hG_eq hε hη, etaEpsDeriv_apply]
      have hden := (denom_etaEpsDeriv_pos hp0 hmean h hnu hk hl hε).ne'
      have hden' : betaParam p (epsTransform p r k l ε) *
          genFunDeriv2 p (epsTransform p r k l ε) (etaEps p r k l ε) - pmfMean p ≠ 0 := by
        linarith [denom_etaEpsDeriv_pos hp0 hmean h hnu hk hl hε]
      dsimp [P, η]; field_simp [hden, hden']; ring
    rw [← htarget]; exact tendsto_const_nhds.div hG_tendsto hG_neg.ne
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hG_tendsto.eventually_ne hG_neg.ne] with y hy hGy
  rw [slope_def_field]
  have heq := ((hmvt y).choose_spec hy.1).2
  have hyne : y - ε ≠ 0 := sub_ne_zero.mpr hy.2
  field_simp [hGy, hyne]
  linear_combination -heq

/-- Interior differentiability of $\varepsilon \mapsto \eta_\varepsilon$ on
`(0, epsMax p r k l)` when `1 < nuENNReal p r`. -/
theorem hasDerivAt_etaEps {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (epsMax p r k l)) :
    HasDerivAt (etaEps p r k l) (etaEpsDeriv p r k l ε) ε :=
  (hasDerivWithinAt_etaEps hp0 hmean h hnu hk hl ⟨hε.1.le, hε.2.le⟩).hasDerivAt
    (Icc_mem_nhds hε.1 hε.2)

/-- Continuity of $\varepsilon \mapsto \frac{\partial \eta_\varepsilon}{\partial \varepsilon}$
on `[0, epsMax p r k l]` when `1 < nuENNReal p r`. -/
theorem continuousOn_etaEpsDeriv {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ContinuousOn (etaEpsDeriv p r k l) (Set.Icc 0 (epsMax p r k l)) := by
  let S := Set.Icc 0 (epsMax p r k l)
  have hη_cont : ContinuousOn (etaEps p r k l) S := continuousOn_etaEps hp0 hmean h hnu hk hl
  have hmaps : Set.MapsTo (etaEps p r k l) S (Set.Ioo (-1 : ℝ) 1) := by
    intro ε hε
    have hmem : etaEps p r k l ε ∈ Set.Ioo (0 : ℝ) 1 :=
      (isAlphaSeq_epsTransform h hk hl hε).etaParam_mem_Ioo hp0 hmean
        (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε)
    exact ⟨by linarith [hmem.1], hmem.2⟩
  have hnum : ContinuousOn (fun ε ↦ ((k + l : ℕ) : ℝ) * (etaEps p r k l ε) ^ (k + l - 1) -
      (k : ℝ) * (etaEps p r k l ε) ^ (k - 1) - (l : ℝ)) S :=
    ((continuousOn_const.mul (hη_cont.pow (k + l - 1))).sub
      (continuousOn_const.mul (hη_cont.pow (k - 1)))).sub continuousOn_const
  let Q : ℝ → ℝ := fun x ↦ (k : ℝ) * ((k : ℝ) - 1) * x ^ (k - 2) -
    ((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1) * x ^ (k + l - 2)
  have hQ : Continuous Q := by dsimp [Q]; fun_prop
  have hden : ContinuousOn (fun ε ↦ pmfMean p - betaParam p (epsTransform p r k l ε) *
      genFunDeriv2 p (epsTransform p r k l ε) (etaEps p r k l ε)) S := by
    have h1 : ContinuousOn (fun ε ↦ betaParam p r * genFunDeriv2 p r (etaEps p r k l ε)) S :=
      ((continuousOn_genFunDeriv2 hmean h.isRemovalSeq).comp hη_cont hmaps).const_mul
        (betaParam p r)
    have h2 : ContinuousOn (fun ε ↦ ε * Q (etaEps p r k l ε)) S :=
      continuousOn_id.fun_mul (hQ.comp_continuousOn hη_cont)
    have h0 : ContinuousOn (fun _ : ℝ ↦ pmfMean p) S := continuousOn_const
    refine (h0.fun_sub (h1.fun_sub h2)).congr fun ε hε ↦ ?_
    have hmem : etaEps p r k l ε ∈ Set.Ioo (0 : ℝ) 1 :=
      (isAlphaSeq_epsTransform h hk hl hε).etaParam_mem_Ioo hp0 hmean
        (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε)
    dsimp only
    rw [betaParam_mul_genFunDeriv2_epsTransform hp0 hmean h.isRemovalSeq hk hl hε
      (abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩)]
  exact (hnum.div hden fun ε hε ↦ (denom_etaEpsDeriv_pos hp0 hmean h hnu hk hl hε).ne').congr
    fun ε _ ↦ etaEpsDeriv_apply p r k l ε

/-- Uniform negative bounds $\psi_{k,l} < \frac{\partial \eta_\varepsilon}{\partial \varepsilon}
< 0$ across `[0, epsMax p r k l]` when `1 < nuENNReal p r`. -/
theorem exists_neg_lower_bound_etaEpsDeriv {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ ψ : ℝ, ψ < 0 ∧ ∀ ε ∈ Set.Icc 0 (epsMax p r k l),
      ψ < etaEpsDeriv p r k l ε ∧ etaEpsDeriv p r k l ε < 0 := by
  let S := Set.Icc 0 (epsMax p r k l)
  have hne : S.Nonempty := ⟨0, le_rfl, epsMax_nonneg h.isRemovalSeq hk⟩
  obtain ⟨ε₀, hε₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuousOn_etaEpsDeriv hp0 hmean h hnu hk hl)
  have hneg₀ := etaEpsDeriv_neg hp0 hmean h hnu hk hl hε₀
  refine ⟨etaEpsDeriv p r k l ε₀ - 1, by linarith, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · linarith [show etaEpsDeriv p r k l ε₀ ≤ etaEpsDeriv p r k l ε from hmin hε]
  · exact etaEpsDeriv_neg hp0 hmean h hnu hk hl hε

/-! ### 4. Derivatives and Monotonicity of Giant Edge and Vertex Proportions -/

/-- Derivative expression $\frac{\partial e^{k,l}(\varepsilon)}{\partial \varepsilon} =
-\frac{\partial \eta_\varepsilon}{\partial \varepsilon}
\mathbb{E}[D(\eta_\varepsilon - r_D^{k,l}(\varepsilon))] + l(1 - \eta_\varepsilon)$. -/
noncomputable def edgeEpsDeriv (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) : ℝ :=
  -etaEpsDeriv p r k l ε *
      (pmfMean p * etaEps p r k l ε - expectedDegRemoval p (epsTransform p r k l ε)) +
    (l : ℝ) * (1 - etaEps p r k l ε)

/-- Unapplied unfolding formula for `edgeEpsDeriv`. -/
theorem edgeEpsDeriv_def (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    edgeEpsDeriv p r k l = fun ε ↦ -etaEpsDeriv p r k l ε *
        (pmfMean p * etaEps p r k l ε - expectedDegRemoval p (epsTransform p r k l ε)) +
      (l : ℝ) * (1 - etaEps p r k l ε) := by unfold edgeEpsDeriv; rfl

/-- Pointwise unfolding formula for `edgeEpsDeriv`. -/
theorem edgeEpsDeriv_apply (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) :
    edgeEpsDeriv p r k l ε = -etaEpsDeriv p r k l ε *
        (pmfMean p * etaEps p r k l ε - expectedDegRemoval p (epsTransform p r k l ε)) +
      (l : ℝ) * (1 - etaEps p r k l ε) := by unfold edgeEpsDeriv; rfl

/-- Differentiability of $\varepsilon \mapsto e^{k,l}(\varepsilon)$ on `[0, epsMax p r k l]` when
`1 < nuENNReal p r`. -/
theorem hasDerivWithinAt_giantEdgeProp_epsTransform {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    HasDerivWithinAt (fun y ↦ giantEdgeProp p (epsTransform p r k l y))
      (edgeEpsDeriv p r k l ε) (Set.Icc 0 (epsMax p r k l)) ε := by
  let S := Set.Icc 0 (epsMax p r k l)
  have hη_d := hasDerivWithinAt_etaEps hp0 hmean h hnu hk hl hε
  let g : ℝ → ℝ := fun y ↦ pmfMean p / 2 * (1 - (etaEps p r k l y) ^ 2) -
    (expectedDegRemoval p r - (l : ℝ) * y) * (1 - etaEps p r k l y)
  have hg_eq : ∀ y ∈ S, giantEdgeProp p (epsTransform p r k l y) = g y := fun y hy ↦ by
    dsimp [g]
    rw [giantEdgeProp_def, expectedDegRemoval_epsTransform hmean h.isRemovalSeq hk hl hy,
      etaEps_apply]
  have hd1 := ((hasDerivWithinAt_const ε S (1 : ℝ)).sub (hη_d.pow 2)).const_mul (pmfMean p / 2)
  have hd2 := ((hasDerivWithinAt_const ε S (expectedDegRemoval p r)).sub
    ((hasDerivWithinAt_id ε S).const_mul (l : ℝ))).mul
    ((hasDerivWithinAt_const ε S (1 : ℝ)).sub hη_d)
  refine ((hd1.sub hd2).congr_deriv ?_).congr hg_eq (hg_eq ε hε)
  change pmfMean p / 2 * (0 - ((2 : ℕ) : ℝ) * (etaEps p r k l ε) ^ (2 - 1) *
      etaEpsDeriv p r k l ε) -
    ((0 - (l : ℝ) * 1) * (1 - etaEps p r k l ε) +
      (expectedDegRemoval p r - (l : ℝ) * ε) * (0 - etaEpsDeriv p r k l ε)) =
    edgeEpsDeriv p r k l ε
  rw [edgeEpsDeriv_apply, expectedDegRemoval_epsTransform hmean h.isRemovalSeq hk hl hε]
  push_cast; ring

/-- Strict positivity $\frac{\partial e^{k,l}(\varepsilon)}{\partial \varepsilon} > 0$ on
`[0, epsMax p r k l]` when `1 < nuENNReal p r`. -/
theorem edgeEpsDeriv_pos {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    0 < edgeEpsDeriv p r k l ε := by
  rw [edgeEpsDeriv_apply]
  have hεα := isAlphaSeq_epsTransform h hk hl hε
  have hη : etaEps p r k l ε ∈ Set.Ioo (0 : ℝ) 1 :=
    hεα.etaParam_mem_Ioo hp0 hmean
      (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε)
  have hneg := etaEpsDeriv_neg hp0 hmean h hnu hk hl hε
  have hlt := hεα.expectedDegRemoval_div_pmfMean_lt_etaParam hp0 hmean
  rw [div_lt_iff₀ (pmfMean_pos hp0 hmean), ← etaEps_apply] at hlt
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  exact add_pos (mul_pos (neg_pos.mpr hneg) (by linarith)) (mul_pos hl_pos (by linarith [hη.2]))

/-- Exact derivative
$\frac{\partial \rho^{k,l}(\varepsilon)}{\partial \varepsilon} =
-(\mathbb{E}[D]\eta_\varepsilon - \mathbb{E}[D r_D^{k,l}(\varepsilon)])
\frac{\partial \eta_\varepsilon}{\partial \varepsilon} +
\eta_\varepsilon^k (1 - \eta_\varepsilon^l)$. -/
noncomputable def rhoEpsDeriv (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) : ℝ :=
  -(pmfMean p * etaEps p r k l ε - expectedDegRemoval p (epsTransform p r k l ε)) *
      etaEpsDeriv p r k l ε +
    (etaEps p r k l ε) ^ k * (1 - (etaEps p r k l ε) ^ l)

/-- Unapplied unfolding formula for `rhoEpsDeriv`. -/
theorem rhoEpsDeriv_def (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    rhoEpsDeriv p r k l = fun ε ↦
      -(pmfMean p * etaEps p r k l ε - expectedDegRemoval p (epsTransform p r k l ε)) *
          etaEpsDeriv p r k l ε +
        (etaEps p r k l ε) ^ k * (1 - (etaEps p r k l ε) ^ l) := by unfold rhoEpsDeriv; rfl

/-- Pointwise unfolding formula for `rhoEpsDeriv`. -/
theorem rhoEpsDeriv_apply (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) :
    rhoEpsDeriv p r k l ε =
      -(pmfMean p * etaEps p r k l ε - expectedDegRemoval p (epsTransform p r k l ε)) *
          etaEpsDeriv p r k l ε +
        (etaEps p r k l ε) ^ k * (1 - (etaEps p r k l ε) ^ l) := by unfold rhoEpsDeriv; rfl

/-- Evaluation of `rhoEpsDeriv` at `ε = 0`, matching `\label{eq: derivative of rho function}`. -/
@[simp]
theorem rhoEpsDeriv_zero (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) :
    rhoEpsDeriv p r k l 0 =
      -(pmfMean p * etaParam p r - expectedDegRemoval p r) * etaEpsDeriv p r k l 0 +
        (etaParam p r) ^ k * (1 - (etaParam p r) ^ l) := by
  simp [rhoEpsDeriv_apply]

/-- Differentiability of $\varepsilon \mapsto \rho^{k,l}(\varepsilon)$ on
`[0, epsMax p r k l]` when `1 < nuENNReal p r`. -/
theorem hasDerivWithinAt_giantVertexProp_epsTransform {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    HasDerivWithinAt (fun y ↦ giantVertexProp p (epsTransform p r k l y))
      (rhoEpsDeriv p r k l ε) (Set.Icc 0 (epsMax p r k l)) ε := by
  let S := Set.Icc 0 (epsMax p r k l)
  let η := etaEps p r k l ε
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 :=
    (isAlphaSeq_epsTransform h hk hl hε).etaParam_mem_Ioo hp0 hmean
      (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε)
  have hη_d := hasDerivWithinAt_etaEps hp0 hmean h hnu hk hl hε
  let g : ℝ → ℝ := fun y ↦ 1 - α - betaParam p r * genFun p r (etaEps p r k l y) +
    y * ((etaEps p r k l y) ^ k - (etaEps p r k l y) ^ (k + l)) +
    expectedDegRemoval p r * etaEps p r k l y
  have hg_eq : ∀ y ∈ S, giantVertexProp p (epsTransform p r k l y) = g y :=
    fun y hy ↦ giantVertexProp_epsTransform_eq_base_genFun hp0 hmean h hk hl hy
  have hgen_d : HasDerivWithinAt (fun y ↦ genFun p r (etaEps p r k l y))
      (genFunDeriv p r η * etaEpsDeriv p r k l ε) S ε :=
    (hasDerivAt_genFun hmean h.isRemovalSeq ⟨by linarith [hη.1], hη.2⟩).comp_hasDerivWithinAt
      ε hη_d
  have hd_sub : HasDerivWithinAt (fun y ↦ 1 - α - betaParam p r * genFun p r (etaEps p r k l y))
      (0 - betaParam p r * (genFunDeriv p r η * etaEpsDeriv p r k l ε)) S ε :=
    (hasDerivWithinAt_const ε S (1 - α)).sub (hgen_d.const_mul (betaParam p r))
  have hd_prod : HasDerivWithinAt (fun y ↦ y * ((etaEps p r k l y) ^ k -
        (etaEps p r k l y) ^ (k + l)))
      (1 * (η ^ k - η ^ (k + l)) +
        ε * ((k : ℝ) * η ^ (k - 1) * etaEpsDeriv p r k l ε -
          ((k + l : ℕ) : ℝ) * η ^ (k + l - 1) * etaEpsDeriv p r k l ε)) S ε :=
    (hasDerivWithinAt_id ε S).mul ((hη_d.pow k).sub (hη_d.pow (k + l)))
  have hd_lin : HasDerivWithinAt (fun y ↦ expectedDegRemoval p r * etaEps p r k l y)
      (expectedDegRemoval p r * etaEpsDeriv p r k l ε) S ε :=
    hη_d.const_mul (expectedDegRemoval p r)
  refine (((hd_sub.add hd_prod).add hd_lin).congr_deriv ?_).congr hg_eq (hg_eq ε hε)
  have hrel := betaParam_mul_genFunDeriv_etaEps hp0 hmean h.isRemovalSeq hk hl hε
  have hpow : η ^ (k + l) = η ^ k * η ^ l := pow_add η k l
  change (0 - betaParam p r * (genFunDeriv p r η * etaEpsDeriv p r k l ε) +
      (1 * (η ^ k - η ^ (k + l)) +
        ε * ((k : ℝ) * η ^ (k - 1) * etaEpsDeriv p r k l ε -
          ((k + l : ℕ) : ℝ) * η ^ (k + l - 1) * etaEpsDeriv p r k l ε)) +
      expectedDegRemoval p r * etaEpsDeriv p r k l ε) = rhoEpsDeriv p r k l ε
  rw [rhoEpsDeriv_apply, expectedDegRemoval_epsTransform hmean h.isRemovalSeq hk hl hε]
  dsimp [η] at hrel hpow ⊢; rw [hpow]
  linear_combination -etaEpsDeriv p r k l ε * hrel

/-- Strict positivity $\frac{\partial \rho^{k,l}(\varepsilon)}{\partial \varepsilon} > 0$ across
the entire domain `[0, epsMax p r k l]` when `1 < nuENNReal p r`. -/
theorem rhoEpsDeriv_pos {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    0 < rhoEpsDeriv p r k l ε := by
  rw [rhoEpsDeriv_apply]
  have hεα := isAlphaSeq_epsTransform h hk hl hε
  have hη : etaEps p r k l ε ∈ Set.Ioo (0 : ℝ) 1 :=
    hεα.etaParam_mem_Ioo hp0 hmean
      (one_lt_nuENNReal_epsTransform hp0 hmean h.isRemovalSeq hnu hk hl hε)
  have hneg := etaEpsDeriv_neg hp0 hmean h hnu hk hl hε
  have hlt := hεα.expectedDegRemoval_div_pmfMean_lt_etaParam hp0 hmean
  rw [div_lt_iff₀ (pmfMean_pos hp0 hmean), ← etaEps_apply] at hlt
  have hk_pos : 0 < (etaEps p r k l ε) ^ k := pow_pos hη.1 k
  have hl_lt : (etaEps p r k l ε) ^ l < 1 := pow_lt_one₀ hη.1.le hη.2 (by omega)
  exact add_pos (mul_pos_of_neg_of_neg (by linarith) hneg) (mul_pos hk_pos (sub_pos.mpr hl_lt))

/-- Difference between `-A_ε * η'_ε + B_ε` and `rhoEpsDeriv`, isolating the missing chain-rule
residual $\varepsilon (k \eta_\varepsilon^{k-1} - (k + l)\eta_\varepsilon^{k+l-1})
(1 - \eta_\varepsilon')$. -/
theorem rhoEpsDeriv_unchained_diff (p : PMF ℕ) (r : ℕ → ℝ) (k l : ℕ) (ε : ℝ) :
    let A := pmfMean p * etaEps p r k l ε - expectedDegRemoval p (epsTransform p r k l ε) +
      ((k : ℝ) * (etaEps p r k l ε) ^ (k - 1) -
        ((k + l : ℕ) : ℝ) * (etaEps p r k l ε) ^ (k + l - 1)) * ε
    let B := (etaEps p r k l ε) ^ k * (1 - (etaEps p r k l ε) ^ l) +
      ((k : ℝ) * (etaEps p r k l ε) ^ (k - 1) -
        ((k + l : ℕ) : ℝ) * (etaEps p r k l ε) ^ (k + l - 1)) * ε
    (-A * etaEpsDeriv p r k l ε + B) - rhoEpsDeriv p r k l ε =
      ε * ((k : ℝ) * (etaEps p r k l ε) ^ (k - 1) -
        ((k + l : ℕ) : ℝ) * (etaEps p r k l ε) ^ (k + l - 1)) *
        (1 - etaEpsDeriv p r k l ε) := by
  dsimp only; rw [rhoEpsDeriv_apply]; ring

private lemma strictMonoOn_Icc_of_hasDerivWithinAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx ↦ (hd x hx).continuousWithinAt
  intro x hx y hy hxy
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (hcont.mono (fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩))
    (fun z hz ↦ (hd z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hx.1 hz.1) (lt_of_lt_of_le hz.2 hy.2)))
  have hc_pos := hpos c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
  rw [hsl, div_pos_iff_of_pos_right (sub_pos.mpr hxy)] at hc_pos
  linarith

private lemma strictAntiOn_Icc_of_hasDerivWithinAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hneg : ∀ x ∈ Set.Icc a b, f' x < 0) :
    StrictAntiOn f (Set.Icc a b) := by
  have hmono := strictMonoOn_Icc_of_hasDerivWithinAt_pos (f := fun x ↦ -f x)
    (f' := fun x ↦ -f' x) (fun x hx ↦ (hd x hx).neg) (fun x hx ↦ neg_pos.mpr (hneg x hx))
  intro x hx y hy hxy; linarith [hmono hx hy hxy]

/-- Strict decrease of $\varepsilon \mapsto \eta_\varepsilon$ on `[0, epsMax p r k l]` when
`1 < nuENNReal p r`. -/
theorem strictAntiOn_etaEps {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    StrictAntiOn (etaEps p r k l) (Set.Icc 0 (epsMax p r k l)) :=
  strictAntiOn_Icc_of_hasDerivWithinAt_neg
    (fun _ hx ↦ hasDerivWithinAt_etaEps hp0 hmean h hnu hk hl hx)
    (fun _ hx ↦ etaEpsDeriv_neg hp0 hmean h hnu hk hl hx)

/-- Strict increase of $\varepsilon \mapsto e^{k,l}(\varepsilon)$ on `[0, epsMax p r k l]` when
`1 < nuENNReal p r`. -/
theorem strictMonoOn_giantEdgeProp_epsTransform {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    StrictMonoOn (fun ε ↦ giantEdgeProp p (epsTransform p r k l ε))
      (Set.Icc 0 (epsMax p r k l)) :=
  strictMonoOn_Icc_of_hasDerivWithinAt_pos
    (fun _ hx ↦ hasDerivWithinAt_giantEdgeProp_epsTransform hp0 hmean h hnu hk hl hx)
    (fun _ hx ↦ edgeEpsDeriv_pos hp0 hmean h hnu hk hl hx)

/-- Strict increase of $\varepsilon \mapsto \rho^{k,l}(\varepsilon)$ on `[0, epsMax p r k l]` when
`1 < nuENNReal p r`. -/
theorem strictMonoOn_giantVertexProp_epsTransform {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    StrictMonoOn (fun ε ↦ giantVertexProp p (epsTransform p r k l ε))
      (Set.Icc 0 (epsMax p r k l)) :=
  strictMonoOn_Icc_of_hasDerivWithinAt_pos
    (fun _ hx ↦ hasDerivWithinAt_giantVertexProp_epsTransform hp0 hmean h hnu hk hl hx)
    (fun _ hx ↦ rhoEpsDeriv_pos hp0 hmean h hnu hk hl hx)

/-- Unconditional monotonicity
$\eta_{\boldsymbol{r}^{k,l}(\varepsilon)} \le \eta_{\boldsymbol{r}}$ for any $\alpha$-sequence
`r` and `ε ∈ [0, epsMax p r k l]`, without assuming supercriticality. -/
theorem etaParam_epsTransform_le {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    etaParam p (epsTransform p r k l ε) ≤ etaParam p r := by
  rcases lt_or_ge (1 : ℝ≥0∞) (nuENNReal p r) with hnu | hnu
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 (epsMax p r k l) := ⟨le_rfl, epsMax_nonneg h.isRemovalSeq hk⟩
    simpa [etaEps_apply] using
      (strictAntiOn_etaEps hp0 hmean h hnu hk hl).antitoneOn h0 hε hε.1
  · rw [h.etaParam_eq_one hp0 hmean hnu]
    exact (etaParam_mem_Icc hp0 hmean (isAlphaSeq_epsTransform h hk hl hε).isRemovalSeq).2

/-- Unconditional monotonicity
$e(\boldsymbol{r}) \le e(\boldsymbol{r}^{k,l}(\varepsilon))$ for any $\alpha$-sequence `r` and
`ε ∈ [0, epsMax p r k l]`, without assuming supercriticality. -/
theorem giantEdgeProp_le_epsTransform {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    giantEdgeProp p r ≤ giantEdgeProp p (epsTransform p r k l ε) := by
  rcases lt_or_ge (1 : ℝ≥0∞) (nuENNReal p r) with hnu | hnu
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 (epsMax p r k l) := ⟨le_rfl, epsMax_nonneg h.isRemovalSeq hk⟩
    simpa using (strictMonoOn_giantEdgeProp_epsTransform hp0 hmean h hnu hk hl).monotoneOn
      h0 hε hε.1
  · rw [h.giantEdgeProp_eq_zero_of_le_one hp0 hmean hnu]
    exact giantEdgeProp_nonneg hp0 hmean (isAlphaSeq_epsTransform h hk hl hε).isRemovalSeq

/-- Unconditional monotonicity
$\rho(\boldsymbol{r}) \le \rho(\boldsymbol{r}^{k,l}(\varepsilon))$ for any $\alpha$-sequence `r`
and `ε ∈ [0, epsMax p r k l]`, without assuming supercriticality. -/
theorem giantVertexProp_le_epsTransform {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 (epsMax p r k l)) :
    giantVertexProp p r ≤ giantVertexProp p (epsTransform p r k l ε) := by
  rcases lt_or_ge (1 : ℝ≥0∞) (nuENNReal p r) with hnu | hnu
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 (epsMax p r k l) := ⟨le_rfl, epsMax_nonneg h.isRemovalSeq hk⟩
    simpa using (strictMonoOn_giantVertexProp_epsTransform hp0 hmean h hnu hk hl).monotoneOn
      h0 hε hε.1
  · rw [h.giantVertexProp_eq_zero_of_le_one hp0 hmean hnu]
    exact giantVertexProp_nonneg hp0 hmean (isAlphaSeq_epsTransform h hk hl hε).isRemovalSeq

/-! ### 5. Supercritical Counterexamples Witnessing Domain and Derivative Discrepancies -/

private noncomputable def twoPointWitnessPMF : PMF ℕ :=
  PMF.ofFinset (fun j : ℕ ↦ ENNReal.ofReal (if j = 1 then 1 / 4 else if j = 3 then 3 / 4 else 0))
    {1, 3}
    (by
      rw [Finset.sum_pair (by decide), ite_eq_left_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide : (3 : ℕ) = 1 → _),
        ite_eq_left_iff.mpr (by decide), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2])

private lemma twoPointWitnessPMF_toReal (j : ℕ) :
    (twoPointWitnessPMF j).toReal = if j = 1 then 1 / 4 else if j = 3 then 3 / 4 else 0 := by
  change (PMF.ofFinset _ _ _ _ j).toReal = _
  rw [PMF.ofFinset_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

private lemma twoPointWitness_tsum (f : ℕ → ℝ) :
    (∑' j : ℕ, f j * (twoPointWitnessPMF j).toReal) = f 1 * (1 / 4) + f 3 * (3 / 4) := by
  rw [tsum_eq_sum (s := {1, 3}) fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [twoPointWitnessPMF_toReal, hj.1, hj.2], Finset.sum_pair (by decide)]
  simp [twoPointWitnessPMF_toReal]

private noncomputable def twoPointWitnessRemoval (j : ℕ) : ℝ :=
  if j = 1 then 1 / 2 else if j = 3 then 1 / 3 else 0

private lemma twoPointWitness_setup :
    twoPointWitnessPMF 0 = 0 ∧
      Summable (fun j : ℕ ↦ (j : ℝ) * (twoPointWitnessPMF j).toReal) ∧
      pmfMean twoPointWitnessPMF = 5 / 2 ∧
      IsAlphaSeq twoPointWitnessPMF (3 / 8) twoPointWitnessRemoval ∧
      (1 : ℝ≥0∞) < nuENNReal twoPointWitnessPMF twoPointWitnessRemoval ∧
      epsMax twoPointWitnessPMF twoPointWitnessRemoval 1 2 = 1 / 8 := by
  have hp0 : twoPointWitnessPMF 0 = 0 := by
    change PMF.ofFinset _ _ _ _ 0 = 0; rw [PMF.ofFinset_apply]; simp
  have hsum : ∀ f : ℕ → ℝ, Summable (fun j : ℕ ↦ f j * (twoPointWitnessPMF j).toReal) :=
    fun f ↦ summable_of_ne_finset_zero (s := {1, 3}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [twoPointWitnessPMF_toReal, hj.1, hj.2]
  have hmean := hsum (fun j ↦ (j : ℝ))
  have hdm : pmfMean twoPointWitnessPMF = 5 / 2 := by
    rw [pmfMean_def, twoPointWitness_tsum (fun j : ℕ ↦ (j : ℝ))]; norm_num
  have hr : IsRemovalSeq twoPointWitnessRemoval := by
    rw [isRemovalSeq_iff]; intro j _
    dsimp [twoPointWitnessRemoval]; split_ifs <;> constructor <;> norm_num
  have hα : IsAlphaSeq twoPointWitnessPMF (3 / 8) twoPointWitnessRemoval := by
    refine isAlphaSeq_iff.mpr ⟨by constructor <;> norm_num, hr, ?_⟩
    rw [expectedRemoval_def]
    simp_rw [mul_comm (twoPointWitnessPMF _).toReal]
    rw [twoPointWitness_tsum twoPointWitnessRemoval]; simp [twoPointWitnessRemoval]; norm_num
  have hnu : (1 : ℝ≥0∞) < nuENNReal twoPointWitnessPMF twoPointWitnessRemoval := by
    rw [one_lt_nuENNReal_iff_of_secondMoment hp0 hmean hr (hsum (fun j ↦ (j : ℝ) ^ 2)),
      nuReal_def, hdm, twoPointWitness_tsum (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) *
        (1 - twoPointWitnessRemoval j))]
    simp [twoPointWitnessRemoval]; norm_num
  have heps : epsMax twoPointWitnessPMF twoPointWitnessRemoval 1 2 = 1 / 8 := by
    rw [epsMax_def]; simp [twoPointWitnessPMF_toReal, twoPointWitnessRemoval]; norm_num
  exact ⟨hp0, hmean, hdm, hα, hnu, heps⟩

private lemma twoPointWitness_eta_eps :
    etaEps twoPointWitnessPMF twoPointWitnessRemoval 1 2 (1 / 16) = 13 / 27 := by
  obtain ⟨hp0, hmean, hdm, hα, hnu, heps⟩ := twoPointWitness_setup
  have hε : (1 / 16 : ℝ) ∈ Set.Icc 0 (epsMax twoPointWitnessPMF twoPointWitnessRemoval 1 2) := by
    rw [heps]; constructor <;> norm_num
  let q := epsTransform twoPointWitnessPMF twoPointWitnessRemoval 1 2 (1 / 16)
  have hqα := isAlphaSeq_epsTransform hα le_rfl (by decide) hε
  have hnuq := one_lt_nuENNReal_epsTransform hp0 hmean hα.isRemovalSeq hnu le_rfl (by decide) hε
  obtain ⟨_, _, huniq⟩ := hqα.etaParam_unique_Ioo hp0 hmean hnuq
  rw [etaEps_apply]
  refine (huniq (etaParam twoPointWitnessPMF q) ⟨hqα.etaParam_mem_Ioo hp0 hmean hnuq,
    genFunDeriv_etaParam hp0 hmean hqα.isRemovalSeq⟩).trans
    (huniq (13 / 27) ⟨by norm_num, ?_⟩).symm
  have hed_r : expectedDegRemoval twoPointWitnessPMF twoPointWitnessRemoval = 7 / 8 := by
    rw [expectedDegRemoval_def, show (∑' j : ℕ, (j : ℝ) * (twoPointWitnessPMF j).toReal *
        twoPointWitnessRemoval j) = ∑' j : ℕ, (j : ℝ) * twoPointWitnessRemoval j *
        (twoPointWitnessPMF j).toReal from tsum_congr fun j ↦ by ring,
      twoPointWitness_tsum (fun j : ℕ ↦ (j : ℝ) * twoPointWitnessRemoval j)]
    simp [twoPointWitnessRemoval]; norm_num
  have hed_q : expectedDegRemoval twoPointWitnessPMF q = 3 / 4 := by
    dsimp [q]; rw [expectedDegRemoval_epsTransform hmean hα.isRemovalSeq le_rfl (by decide) hε,
      hed_r]; norm_num
  have hbq : betaParam twoPointWitnessPMF q = 11 / 8 := by
    rw [betaParam_eq_of_isAlphaSeq hqα, hed_q]; norm_num
  have hq1 : q 1 = 3 / 4 := by
    dsimp [q]; rw [epsTransform_apply_first]
    simp [twoPointWitnessPMF_toReal, twoPointWitnessRemoval]; norm_num
  have hq3 : q 3 = 1 / 4 := by
    dsimp [q]
    rw [epsTransform_apply_add twoPointWitnessPMF twoPointWitnessRemoval 1 (l := 2) (by decide)]
    simp [twoPointWitnessPMF_toReal, twoPointWitnessRemoval]; norm_num
  have htsum : (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (1 - q (i + 1)) *
      (twoPointWitnessPMF (i + 1)).toReal * (13 / 27 : ℝ) ^ i) =
      ((1 : ℝ) * (1 - q 1) * (twoPointWitnessPMF 1).toReal * (13 / 27 : ℝ) ^ 0) +
      ((3 : ℝ) * (1 - q 3) * (twoPointWitnessPMF 3).toReal * (13 / 27 : ℝ) ^ 2) := by
    rw [tsum_eq_sum (s := {0, 2}) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hpz : (twoPointWitnessPMF (i + 1)).toReal = 0 := by
        simp [twoPointWitnessPMF_toReal, hi.1, hi.2]
      simp [hpz], Finset.sum_pair (by decide)]
    norm_num
  rw [genFunDeriv_def, hbq, hdm, hed_q]; dsimp only [q] at htsum hq1 hq3 ⊢
  rw [htsum, hq1, hq3, twoPointWitnessPMF_toReal 1, twoPointWitnessPMF_toReal 3]; norm_num

/-- Supercritical witness (`p = (1 / 4) δ_1 + (3 / 4) δ_3`, $r_1 = 1 / 2$, $r_3 = 1 / 3$,
$\alpha = 3 / 8$, $k = 1$, $l = 2$) where $\varepsilon = p_{k+l} r_{k+l} = 1 / 4$ exceeds
`epsMax p r 1 2 = 1 / 8` and produces $r_1^{1,2}(\varepsilon) = 3 / 2 > 1$, so
$\boldsymbol{r}^{1,2}(\varepsilon)$ is not a valid removal sequence. -/
theorem epsTransform_domain_errata_counterexample :
    ∃ (p : PMF ℕ) (r : ℕ → ℝ),
      p 0 = 0 ∧ Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) ∧
      IsAlphaSeq p (3 / 8) r ∧ (1 : ℝ≥0∞) < nuENNReal p r ∧
      let ε : ℝ := (p (1 + 2)).toReal * r (1 + 2)
      ε ∈ Set.Icc 0 ((p (1 + 2)).toReal * r (1 + 2)) ∧
      epsMax p r 1 2 < ε ∧
      epsTransform p r 1 2 ε 1 = 3 / 2 ∧
      ¬ IsRemovalSeq (epsTransform p r 1 2 ε) := by
  obtain ⟨hp0, hmean, _, hα, hnu, heps⟩ := twoPointWitness_setup
  refine ⟨twoPointWitnessPMF, twoPointWitnessRemoval, hp0, hmean, hα, hnu, ?_⟩
  dsimp only
  have hε_val : (twoPointWitnessPMF (1 + 2)).toReal * twoPointWitnessRemoval (1 + 2) = 1 / 4 := by
    simp [twoPointWitnessPMF_toReal, twoPointWitnessRemoval]; norm_num
  have hval1 : epsTransform twoPointWitnessPMF twoPointWitnessRemoval 1 2 (1 / 4) 1 = 3 / 2 := by
    rw [epsTransform_apply_first]
    simp [twoPointWitnessPMF_toReal, twoPointWitnessRemoval]; norm_num
  rw [hε_val, heps]
  exact ⟨by constructor <;> norm_num, by norm_num, hval1, fun hrem ↦ by
    linarith [hrem.le_one (j := 1) le_rfl]⟩

/-- Supercritical witness (`p = (1 / 4) δ_1 + (3 / 4) δ_3`, $r_1 = 1 / 2$, $r_3 = 1 / 3$,
$\alpha = 3 / 8$, $k = 1$, $l = 2$, $\varepsilon = 1 / 16 \in (0, \mathrm{epsMax}]$) where
$\eta_\varepsilon = 13 / 27$ and the unchained formula $-A_\varepsilon \eta_\varepsilon' +
B_\varepsilon$ differs strictly from `rhoEpsDeriv p r 1 2 ε`. -/
theorem giantVertexProp_deriv_errata_counterexample :
    ∃ (p : PMF ℕ) (r : ℕ → ℝ) (ε : ℝ),
      p 0 = 0 ∧ Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal) ∧
      IsAlphaSeq p (3 / 8) r ∧ (1 : ℝ≥0∞) < nuENNReal p r ∧
      ε ∈ Set.Ioc 0 (epsMax p r 1 2) ∧
      etaEps p r 1 2 ε = 13 / 27 ∧
      (let A := pmfMean p * etaEps p r 1 2 ε - expectedDegRemoval p (epsTransform p r 1 2 ε) +
          ((1 : ℝ) * (etaEps p r 1 2 ε) ^ (1 - 1) -
            ((1 + 2 : ℕ) : ℝ) * (etaEps p r 1 2 ε) ^ (1 + 2 - 1)) * ε;
        let B := (etaEps p r 1 2 ε) ^ 1 * (1 - (etaEps p r 1 2 ε) ^ 2) +
          ((1 : ℝ) * (etaEps p r 1 2 ε) ^ (1 - 1) -
            ((1 + 2 : ℕ) : ℝ) * (etaEps p r 1 2 ε) ^ (1 + 2 - 1)) * ε;
        -A * etaEpsDeriv p r 1 2 ε + B ≠ rhoEpsDeriv p r 1 2 ε) := by
  obtain ⟨hp0, hmean, _, hα, hnu, heps⟩ := twoPointWitness_setup
  refine ⟨twoPointWitnessPMF, twoPointWitnessRemoval, 1 / 16, hp0, hmean, hα, hnu, ?_,
    twoPointWitness_eta_eps, ?_⟩
  · rw [heps]; constructor <;> norm_num
  · dsimp only
    intro heq
    have hε :
        (1 / 16 : ℝ) ∈ Set.Icc 0 (epsMax twoPointWitnessPMF twoPointWitnessRemoval 1 2) := by
      rw [heps]; constructor <;> norm_num
    have hdiff :=
      rhoEpsDeriv_unchained_diff twoPointWitnessPMF twoPointWitnessRemoval 1 2 (1 / 16)
    dsimp only at heq hdiff; norm_num at heq hdiff
    rw [heq, sub_self, twoPointWitness_eta_eps] at hdiff
    have hneg := etaEpsDeriv_neg hp0 hmean hα hnu le_rfl (by decide) hε
    have hpos : 0 < (1 / 16 : ℝ) *
        ((1 : ℝ) * (13 / 27 : ℝ) ^ (1 - 1) - ((1 + 2 : ℕ) : ℝ) * (13 / 27 : ℝ) ^ (1 + 2 - 1)) *
        (1 - etaEpsDeriv twoPointWitnessPMF twoPointWitnessRemoval 1 2 (1 / 16)) :=
      mul_pos (by norm_num) (by linarith)
    linarith

end Papers.arxiv_2303_16596

end
