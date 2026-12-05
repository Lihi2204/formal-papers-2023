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

public import Papers.arxiv_2303_16596.AlphaSequence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Vertex-Exploded Degree Law, Generating Functions, and Half-Edge Extinction

Vertex-exploded degree law $\tilde{\boldsymbol{p}}$, generating function $g_{\boldsymbol{r}}$ and
derivatives, uniqueness of the half-edge extinction probability $\eta_{\boldsymbol{r}}$, and
limiting giant proportions $\rho(\boldsymbol{r}), e(\boldsymbol{r})$ from Remco van der Hofstad and
Manish Pandey, *Connectivity of random graphs after centrality-based vertex removal*
(`arXiv:2303.16596v1`), proved under standard Lean axioms on canonical `GiantComponent` carriers.

## Main declarations

- `betaParam`, `explodedPMF`, `pmfMean_explodedPMF`, `nuOrigENNReal_explodedPMF`,
  `one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF`, `uniqueness_of_eta`.
- `genFun`, `genFunDeriv`, `genFunDeriv2`, `branchingPGF`, `genFun_eq_pmfPGF_explodedPMF`,
  `genFunDeriv_eq_pmfPGFDeriv_explodedPMF`, `hasDerivAt_genFun`, `hasDerivAt_genFunDeriv`,
  `continuousOn_genFunDeriv2`, `monotoneOn_genFunDeriv2`, `genFunDeriv2_pos`.
- `etaParam`, `etaParam_eq_halfEdgeExtinction_explodedPMF`, `IsAlphaSeq.etaParam_unique_Ioo`,
  `IsAlphaSeq.etaParam_eq_one`, `giantVertexProp`, `giantEdgeProp`, `etaParam_mono`,
  `giantVertexProp_anti`.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Theorem A.2 and Lemma C.2 (lines 258–281, 727–775, 984–1026).

## Formalization notes

- Expanding the giant vertex proportion formula in `new.tex` line 770 flipped the sign of
  $-(-\eta_{\boldsymbol{r}} \mathbb{E}[D r_D])$, inserting a spurious
  $-2 \mathbb{E}[D r_D] \eta_{\boldsymbol{r}}$ term in Theorem A.2 (eq. (1.11)). `giantVertexProp`
  formalizes $1 - \alpha - \sum_{i \ge 1}(1 - r_i)p_i \eta_{\boldsymbol{r}}^i$
  (`giantVertexProp_eq_genFun`).
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal
variable {p : PMF ℕ} {r : ℕ → ℝ}

/-! ### 1. Exploded Degree Distribution, Moments, and Supercriticality -/

/-- Explosion scaling factor $\beta_{\boldsymbol{r}} = \mathbb{E}[D r_D] + 1 - \mathbb{E}[r_D]$. -/
noncomputable def betaParam (p : PMF ℕ) (r : ℕ → ℝ) : ℝ :=
  expectedDegRemoval p r + 1 - expectedRemoval p r
theorem betaParam_def (p : PMF ℕ) (r : ℕ → ℝ) :
    betaParam p r = expectedDegRemoval p r + 1 - expectedRemoval p r := by unfold betaParam; rfl
theorem betaParam_eq_of_isAlphaSeq {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (h : IsAlphaSeq p α r) :
    betaParam p r = expectedDegRemoval p r + 1 - α := by rw [betaParam_def, h.expectedRemoval_eq]
theorem one_le_betaParam (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : 1 ≤ betaParam p r := by
  linarith [betaParam_def p r, expectedRemoval_le_expectedDegRemoval hp0 hmean hr]
theorem betaParam_pos (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : 0 < betaParam p r :=
  lt_of_lt_of_le zero_lt_one (one_le_betaParam hp0 hmean hr)
private noncomputable def explodedRaw (p : PMF ℕ) (r : ℕ → ℝ) (i : ℕ) : ℝ≥0∞ :=
  ((if i = 1 then ENNReal.ofReal (expectedDegRemoval p r) else 0) +
    ENNReal.ofReal (1 - r i) * p i) / ENNReal.ofReal (betaParam p r)
private lemma tsum_explodedRaw (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    (∑' i : ℕ, explodedRaw p r i) = 1 := by
  simp_rw [explodedRaw, div_eq_mul_inv, ENNReal.tsum_mul_right, tsum_add, tsum_ite_eq]
  have h2 : (∑' i : ℕ, ENNReal.ofReal (1 - r i) * p i) =
      ENNReal.ofReal (1 - expectedRemoval p r) := by
    rw [← tsum_one_sub_mul_pmf hp0 hr, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by
      rcases eq_or_ne j 0 with rfl | hj; · simp [hp0]
      · exact mul_nonneg (hr.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hj)) ENNReal.toReal_nonneg)
      (summable_one_sub_mul_pmf hp0 hr)]
    refine tsum_congr fun j ↦ ?_; rcases eq_or_ne j 0 with rfl | hj; · simp [hp0]
    · rw [ENNReal.ofReal_mul (hr.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hj)),
        ENNReal.ofReal_toReal (p.apply_ne_top j)]
  rw [h2, ← ENNReal.ofReal_add (expectedDegRemoval_nonneg hp0 hmean hr)
    (sub_nonneg.mpr (expectedRemoval_le_one hp0 hr)),
    show expectedDegRemoval p r + (1 - expectedRemoval p r) = betaParam p r by
      rw [betaParam_def]; ring]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (betaParam_pos hp0 hmean hr)).ne'
    ENNReal.ofReal_ne_top

/-- Limiting degree distribution $\tilde{\boldsymbol{p}}$ of the vertex-exploded configuration
model $\tilde{G}_n$. -/
noncomputable def explodedPMF (p : PMF ℕ) (r : ℕ → ℝ) (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) : PMF ℕ :=
  ⟨explodedRaw p r, tsum_explodedRaw hp0 hmean hr ▸ CompleteLattice.summable.hasSum⟩
@[simp] theorem explodedPMF_apply_zero (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    explodedPMF p r hp0 hmean hr 0 = 0 := by change explodedRaw p r 0 = 0; simp [explodedRaw, hp0]
theorem explodedPMF_apply_one (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    explodedPMF p r hp0 hmean hr 1 = (ENNReal.ofReal (expectedDegRemoval p r) +
      ENNReal.ofReal (1 - r 1) * p 1) / ENNReal.ofReal (betaParam p r) := by
  change explodedRaw p r 1 = _; unfold explodedRaw; rfl
theorem explodedPMF_apply_of_ne_one (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) {i : ℕ}
    (hi : i ≠ 1) : explodedPMF p r hp0 hmean hr i =
      (ENNReal.ofReal (1 - r i) * p i) / ENNReal.ofReal (betaParam p r) := by
  change explodedRaw p r i = _; simp [explodedRaw, hi]
theorem toReal_explodedPMF_one (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    (explodedPMF p r hp0 hmean hr 1).toReal =
      (expectedDegRemoval p r + (1 - r 1) * (p 1).toReal) / betaParam p r := by
  rw [explodedPMF_apply_one, ENNReal.toReal_div, ENNReal.toReal_ofReal
    (betaParam_pos hp0 hmean hr).le, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top 1)),
    ENNReal.toReal_ofReal (expectedDegRemoval_nonneg hp0 hmean hr), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hr.one_sub_nonneg le_rfl)]
theorem toReal_explodedPMF_of_ne_one (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) {i : ℕ}
    (hi : i ≠ 1) : (explodedPMF p r hp0 hmean hr i).toReal =
      (1 - r i) * (p i).toReal / betaParam p r := by
  rcases eq_or_ne i 0 with rfl | hi0; · simp [hp0]
  · rw [explodedPMF_apply_of_ne_one hp0 hmean hr hi, ENNReal.toReal_div, ENNReal.toReal_ofReal
      (betaParam_pos hp0 hmean hr).le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hr.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hi0))]
theorem explodedPMF_one_pos (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hpos : 0 < expectedRemoval p r) : 0 < explodedPMF p r hp0 hmean hr 1 := by
  refine (ENNReal.toReal_pos_iff.mp ?_).1; rw [toReal_explodedPMF_one]
  exact div_pos (add_pos_of_pos_of_nonneg
    (hpos.trans_le (expectedRemoval_le_expectedDegRemoval hp0 hmean hr))
    (mul_nonneg (hr.one_sub_nonneg le_rfl) ENNReal.toReal_nonneg)) (betaParam_pos hp0 hmean hr)
private lemma exploded_deg_term (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) (j : ℕ) :
    (j : ℝ) * (explodedPMF p r hp0 hmean hr j).toReal =
      (if j = 1 then expectedDegRemoval p r / betaParam p r else 0) +
        ((j : ℝ) * (1 - r j) * (p j).toReal) / betaParam p r := by
  split_ifs with hj
  · subst hj; rw [toReal_explodedPMF_one]; ring
  · rw [toReal_explodedPMF_of_ne_one hp0 hmean hr hj]; ring
theorem summable_pmfMean_explodedPMF (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    Summable (fun j : ℕ ↦ (j : ℝ) * (explodedPMF p r hp0 hmean hr j).toReal) :=
  ((summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by simp at hj; simp [hj]).add
    ((summable_deg_mul_one_sub_pmf hp0 hmean hr).div_const _)).congr fun j ↦
      (exploded_deg_term hp0 hmean hr j).symm
@[simp] theorem pmfMean_explodedPMF (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    pmfMean (explodedPMF p r hp0 hmean hr) = pmfMean p / betaParam p r := by
  rw [pmfMean_def, tsum_congr (exploded_deg_term hp0 hmean hr),
    (summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by simp at hj; simp [hj]).tsum_add
      ((summable_deg_mul_one_sub_pmf hp0 hmean hr).div_const _)]
  simp [tsum_ite_eq, tsum_div_const, tsum_deg_mul_one_sub_pmf hp0 hmean hr]; ring
@[simp] theorem nuOrigENNReal_explodedPMF (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    nuOrigENNReal (explodedPMF p r hp0 hmean hr) = nuENNReal p r := by
  have hb0 := (ENNReal.ofReal_pos.mpr (betaParam_pos hp0 hmean hr)).ne'
  have hnum : (∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - 0)) *
      explodedPMF p r hp0 hmean hr j) =
      (∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - r j)) * p j) /
        ENNReal.ofReal (betaParam p r) := by
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]; refine tsum_congr fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0; · simp [hp0]
    · by_cases hj1 : j = 1; · subst hj1; simp
      · rw [explodedPMF_apply_of_ne_one hp0 hmean hr hj1, div_eq_mul_inv, sub_zero, mul_one,
          ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0)))]; ring
  have hpmf := tsum_ennreal_mul_pmf_eq_ofReal_pmfMean hmean
  have hd0 := hpmf ▸ (ENNReal.ofReal_pos.mpr (pmfMean_pos hp0 hmean)).ne'
  have hdt := hpmf ▸ ENNReal.ofReal_ne_top
  rw [nuOrigENNReal_def, nuENNReal_def, nuENNReal_def, hnum,
    tsum_ennreal_mul_pmf_eq_ofReal_pmfMean (summable_pmfMean_explodedPMF hp0 hmean hr),
    pmfMean_explodedPMF, ENNReal.ofReal_div_of_pos (betaParam_pos hp0 hmean hr), ← hpmf,
    ENNReal.div_eq_div_iff hd0 hdt (ENNReal.div_pos hd0 ENNReal.ofReal_ne_top).ne'
      (ENNReal.div_ne_top hdt hb0)]
  simp_rw [div_eq_mul_inv]; ring
theorem one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    (1 : ℝ≥0∞) < nuENNReal p r ↔ IsSupercriticalPMF (explodedPMF p r hp0 hmean hr) := by
  rw [← nuOrigENNReal_explodedPMF hp0 hmean hr,
    one_lt_nuOrigENNReal_iff_isSupercriticalPMF (summable_pmfMean_explodedPMF hp0 hmean hr)]
theorem exploded_excess_degree_expectation (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hsum : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal)) :
    (∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 2) * (explodedPMF p r hp0 hmean hr j).toReal) =
      ((∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal) - pmfMean p) /
        betaParam p r := by
  let q := explodedPMF p r hp0 hmean hr
  have ht (j : ℕ) : (j : ℝ) * ((j : ℝ) - 1) * (q j).toReal =
      ((j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal) / betaParam p r := by
    by_cases hj : j = 1; · subst hj; simp
    · rw [toReal_explodedPMF_of_ne_one hp0 hmean hr hj]; ring
  rw [tsum_congr fun j : ℕ ↦ show (j : ℝ) * ((j : ℝ) - 2) * (q j).toReal =
      (j : ℝ) * ((j : ℝ) - 1) * (q j).toReal - (j : ℝ) * (q j).toReal by ring,
    ((hsum.div_const _).congr fun j ↦ (ht j).symm).tsum_sub (summable_pmfMean_explodedPMF hp0
      hmean hr), ← pmfMean_def q, pmfMean_explodedPMF, tsum_congr ht, tsum_div_const]; ring

/-- Uniqueness of the half-edge extinction probability `halfEdgeExtinction p` in `(0, 1)` when
`1 < nuOrigENNReal p` and `η = 1` in `(0, 1]` when `nuOrigENNReal p ≤ 1`. -/
theorem uniqueness_of_eta (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hp1 : 0 < p 1) :
    ((1 : ℝ≥0∞) < nuOrigENNReal p → halfEdgeExtinction p ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∃! η : ℝ, η ∈ Set.Ioo (0 : ℝ) 1 ∧ pmfPGFDeriv p η = pmfMean p * η) ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) 1, pmfPGFDeriv p η = pmfMean p * η ↔ η = halfEdgeExtinction p) ∧
    (nuOrigENNReal p ≤ 1 → halfEdgeExtinction p = 1 ∧
      ∀ η ∈ Set.Ioc (0 : ℝ) 1, pmfPGFDeriv p η = pmfMean p * η ↔ η = 1) := by
  refine ⟨fun hnu ↦ ?_, fun hle ↦ ?_⟩
  · have hsup := (one_lt_nuOrigENNReal_iff_isSupercriticalPMF hmean).mp hnu
    have hmem := halfEdgeExtinction_mem_Ioo_of_supercritical hmean hp1 hsup
    have hfp := halfEdgeExtinction_fixed_point hmean hp1 hsup
    exact ⟨hmem, ⟨halfEdgeExtinction p, ⟨hmem, hfp⟩, fun η ⟨hη, hηfp⟩ ↦
      eq_halfEdgeExtinction_of_fixed_point hmean hp1 hsup hη hηfp⟩, fun η hη ↦
      ⟨eq_halfEdgeExtinction_of_fixed_point hmean hp1 hsup hη, fun h ↦ h ▸ hfp⟩⟩
  · have hnsup : ¬ IsSupercriticalPMF p := fun hsup ↦
      not_lt_of_ge hle ((one_lt_nuOrigENNReal_iff_isSupercriticalPMF hmean).mpr hsup)
    exact ⟨halfEdgeExtinction_eq_one_of_not_supercritical hmean hnsup,
      fun η hη ↦ pmfPGFDeriv_eq_mul_iff_of_not_supercritical hmean hp1 hnsup hη⟩

/-! ### 2. Generating Functions, PGF Bridges, and Higher-Derivative Calculus -/

/-- Probability generating function $g_{\boldsymbol{r}}(s)$ of the exploded degree distribution. -/
noncomputable def genFun (p : PMF ℕ) (r : ℕ → ℝ) (s : ℝ) : ℝ :=
  ((∑' i : ℕ, (1 - r (i + 1)) * (p (i + 1)).toReal * s ^ (i + 1)) +
    expectedDegRemoval p r * s) / betaParam p r
theorem genFun_def (p : PMF ℕ) (r : ℕ → ℝ) (s : ℝ) :
    genFun p r s = ((∑' i : ℕ, (1 - r (i + 1)) * (p (i + 1)).toReal * s ^ (i + 1)) +
      expectedDegRemoval p r * s) / betaParam p r := by unfold genFun; rfl
/-- First derivative $g_{\boldsymbol{r}}'(s)$ of `genFun p r`. -/
noncomputable def genFunDeriv (p : PMF ℕ) (r : ℕ → ℝ) (s : ℝ) : ℝ :=
  ((∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (1 - r (i + 1)) * (p (i + 1)).toReal * s ^ i) +
    expectedDegRemoval p r) / betaParam p r
theorem genFunDeriv_def (p : PMF ℕ) (r : ℕ → ℝ) (s : ℝ) :
    genFunDeriv p r s =
      ((∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (1 - r (i + 1)) * (p (i + 1)).toReal * s ^ i) +
        expectedDegRemoval p r) / betaParam p r := by unfold genFunDeriv; rfl
/-- Second derivative $g_{\boldsymbol{r}}''(s)$ of `genFun p r`. -/
noncomputable def genFunDeriv2 (p : PMF ℕ) (r : ℕ → ℝ) (s : ℝ) : ℝ :=
  (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (1 - r (j + 2)) *
    (p (j + 2)).toReal * s ^ j) / betaParam p r
theorem genFunDeriv2_def (p : PMF ℕ) (r : ℕ → ℝ) (s : ℝ) :
    genFunDeriv2 p r s = (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (1 - r (j + 2)) *
      (p (j + 2)).toReal * s ^ j) / betaParam p r := by unfold genFunDeriv2; rfl
/-- Normalized half-edge branching-process generating function on `[0, 1]`. -/
noncomputable def branchingPGF (p : PMF ℕ) (r : ℕ → ℝ) (s : ℝ) : ℝ :=
  (expectedDegRemoval p r +
    ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 - r (j + 1)) * (p (j + 1)).toReal * s ^ j) / pmfMean p
theorem branchingPGF_def (p : PMF ℕ) (r : ℕ → ℝ) (s : ℝ) :
    branchingPGF p r s = (expectedDegRemoval p r +
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 - r (j + 1)) * (p (j + 1)).toReal * s ^ j) / pmfMean p := by
  unfold branchingPGF; rfl
theorem betaParam_mul_genFunDeriv (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) (s : ℝ) :
    betaParam p r * genFunDeriv p r s = pmfMean p * branchingPGF p r s := by
  rw [genFunDeriv_def, branchingPGF_def, mul_div_cancel₀ _ (betaParam_pos hp0 hmean hr).ne',
    mul_div_cancel₀ _ (pmfMean_pos hp0 hmean).ne', add_comm]
private lemma summable_shift_deg_pmf (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (p (j + 1)).toReal) :=
  (summable_nat_add_iff 1).mpr hmean
private lemma norm_branching_term_le (hr : IsRemovalSeq r) {s : ℝ} (hs : |s| ≤ 1) (j : ℕ) :
    ‖((j + 1 : ℕ) : ℝ) * (1 - r (j + 1)) * (p (j + 1)).toReal * s ^ j‖ ≤
      ((j + 1 : ℕ) : ℝ) * (p (j + 1)).toReal := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (hr.one_sub_nonneg (Nat.succ_pos j)), abs_of_nonneg ENNReal.toReal_nonneg,
    abs_pow]
  calc _ ≤ ((j + 1 : ℕ) : ℝ) * 1 * (p (j + 1)).toReal * 1 := by
        gcongr; · exact hr.one_sub_le_one (Nat.succ_pos j)
        · exact pow_le_one₀ (abs_nonneg s) hs
    _ = _ := by ring
private lemma norm_genFun_term_le (hr : IsRemovalSeq r) {s : ℝ} (hs : |s| ≤ 1) (i : ℕ) :
    ‖(1 - r (i + 1)) * (p (i + 1)).toReal * s ^ (i + 1)‖ ≤ (p (i + 1)).toReal := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hr.one_sub_nonneg (Nat.succ_pos i)),
    abs_of_nonneg ENNReal.toReal_nonneg, abs_pow]
  calc _ ≤ 1 * (p (i + 1)).toReal * 1 := by
        gcongr; · exact hr.one_sub_le_one (Nat.succ_pos i)
        · exact pow_le_one₀ (abs_nonneg s) hs
    _ = _ := by ring
theorem summable_branching_term (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) {s : ℝ} (hs : |s| ≤ 1) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (1 - r (j + 1)) * (p (j + 1)).toReal * s ^ j) :=
  Summable.of_norm_bounded (summable_shift_deg_pmf hmean) (norm_branching_term_le hr hs)
theorem summable_genFun_term (hr : IsRemovalSeq r) {s : ℝ} (hs : |s| ≤ 1) :
    Summable (fun i : ℕ ↦ (1 - r (i + 1)) * (p (i + 1)).toReal * s ^ (i + 1)) :=
  Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr (summable_pmf_toReal p))
    (norm_genFun_term_le hr hs)
private lemma summable_deriv2_bound (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : Summable (fun j : ℕ ↦
      ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (p (j + 2)).toReal * c ^ j) := by
  have ht : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * c ^ j) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      (tendsto_self_mul_const_pow_of_lt_one hc0 hc1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
  refine Summable.of_norm_bounded_eventually_nat ((summable_nat_add_iff 2).mpr hmean) ?_
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmul : ((j + 2 : ℕ) : ℝ) * (p (j + 2)).toReal * (((j + 1 : ℕ) : ℝ) * c ^ j) ≤
      ((j + 2 : ℕ) : ℝ) * (p (j + 2)).toReal * 1 :=
    mul_le_mul_of_nonneg_left hj.le (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  linarith
private lemma norm_deriv2_term_le (hr : IsRemovalSeq r) {c y : ℝ} (hy : |y| ≤ c) (j : ℕ) :
    ‖((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (1 - r (j + 2)) * (p (j + 2)).toReal * y ^ j‖ ≤
      ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (p (j + 2)).toReal * c ^ j := by
  have hpow : |y ^ j| ≤ c ^ j := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hy j
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (hr.one_sub_nonneg (by omega)),
    abs_of_nonneg ENNReal.toReal_nonneg]
  calc _ ≤ ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * 1 * (p (j + 2)).toReal * c ^ j := by
        gcongr; exact hr.one_sub_le_one (by omega)
    _ = _ := by ring
theorem summable_genFunDeriv2_term (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) {s : ℝ} (hs : |s| < 1) : Summable (fun j : ℕ ↦
      ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (1 - r (j + 2)) * (p (j + 2)).toReal * s ^ j) :=
  Summable.of_norm_bounded (summable_deriv2_bound hmean (abs_nonneg s) hs)
    (norm_deriv2_term_le hr le_rfl)
/-- Bridge identifying `genFun p r s` with `pmfPGF (explodedPMF ...)` for `|s| ≤ 1`. -/
theorem genFun_eq_pmfPGF_explodedPMF (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {s : ℝ} (hs : |s| ≤ 1) : genFun p r s = pmfPGF (explodedPMF p r hp0 hmean hr) s := by
  let q := explodedPMF p r hp0 hmean hr
  have hsq : Summable (fun i : ℕ ↦ (q i).toReal * s ^ i) :=
    Summable.of_norm_bounded (summable_pmf_toReal q) fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_pow]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (abs_nonneg s) hs)
  rw [pmfPGF_def, hsq.tsum_eq_zero_add, explodedPMF_apply_zero, ENNReal.toReal_zero, zero_mul,
    zero_add, genFun_def, div_eq_mul_inv, add_mul, tsum_congr (fun i : ℕ ↦ show
      (q (i + 1)).toReal * s ^ (i + 1) = (1 - r (i + 1)) * (p (i + 1)).toReal * s ^ (i + 1) *
        (betaParam p r)⁻¹ + if i = 0 then expectedDegRemoval p r * s * (betaParam p r)⁻¹ else 0 by
      split_ifs with hi
      · subst hi; rw [zero_add, toReal_explodedPMF_one hp0 hmean hr]; ring
      · rw [toReal_explodedPMF_of_ne_one hp0 hmean hr (by omega)]; ring),
    ((summable_genFun_term hr hs).mul_right _).tsum_add
      (summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by simp at hi; simp [hi])]
  simp [tsum_mul_right, tsum_ite_eq]
/-- Bridge identifying `genFunDeriv p r s` with `pmfPGFDeriv (explodedPMF ...)` for `|s| ≤ 1`. -/
theorem genFunDeriv_eq_pmfPGFDeriv_explodedPMF (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {s : ℝ} (hs : |s| ≤ 1) : genFunDeriv p r s = pmfPGFDeriv (explodedPMF p r hp0 hmean hr) s := by
  let q := explodedPMF p r hp0 hmean hr
  rw [pmfPGFDeriv_def, genFunDeriv_def, div_eq_mul_inv, add_mul, tsum_congr (fun j : ℕ ↦ show
      ((j + 1 : ℕ) : ℝ) * (q (j + 1)).toReal * s ^ j = ((j + 1 : ℕ) : ℝ) * (1 - r (j + 1)) *
        (p (j + 1)).toReal * s ^ j * (betaParam p r)⁻¹ +
        if j = 0 then expectedDegRemoval p r * (betaParam p r)⁻¹ else 0 by
      split_ifs with hj
      · subst hj; simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one]
        rw [toReal_explodedPMF_one hp0 hmean hr]; ring
      · rw [toReal_explodedPMF_of_ne_one hp0 hmean hr (by omega)]; ring),
    ((summable_branching_term hmean hr hs).mul_right _).tsum_add
      (summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by simp at hj; simp [hj])]
  simp [tsum_mul_right, tsum_ite_eq]
@[simp] theorem genFun_zero (p : PMF ℕ) (r : ℕ → ℝ) : genFun p r 0 = 0 := by simp [genFun_def]
theorem genFun_one (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : genFun p r 1 = 1 := by
  rw [genFun_eq_pmfPGF_explodedPMF hp0 hmean hr (by norm_num), pmfPGF_one]
theorem genFunDeriv_zero (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) :
    genFunDeriv p r 0 = (expectedDegRemoval p r + (1 - r 1) * (p 1).toReal) / betaParam p r := by
  rw [genFunDeriv_eq_pmfPGFDeriv_explodedPMF hp0 hmean hr (by norm_num), pmfPGFDeriv_zero,
    toReal_explodedPMF_one]
theorem genFunDeriv_one (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : genFunDeriv p r 1 = pmfMean p / betaParam p r := by
  rw [genFunDeriv_eq_pmfPGFDeriv_explodedPMF hp0 hmean hr (by norm_num), pmfPGFDeriv_one,
    pmfMean_explodedPMF]
theorem branchingPGF_one (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : branchingPGF p r 1 = 1 := by
  have h := betaParam_mul_genFunDeriv hp0 hmean hr 1
  rw [genFunDeriv_one hp0 hmean hr, mul_div_cancel₀ _ (betaParam_pos hp0 hmean hr).ne'] at h
  exact mul_left_cancel₀ (pmfMean_pos hp0 hmean).ne' (by linarith)
private lemma continuousOn_branching_tsum (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : ContinuousOn
      (fun s : ℝ ↦ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 - r (j + 1)) * (p (j + 1)).toReal * s ^ j)
      (Set.Icc 0 1) :=
  continuousOn_tsum (fun _ ↦ by fun_prop) (summable_shift_deg_pmf hmean) fun j _ hs ↦
    norm_branching_term_le hr (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) j
theorem continuousOn_genFun (hr : IsRemovalSeq r) : ContinuousOn (genFun p r) (Set.Icc 0 1) := by
  unfold genFun; exact ((continuousOn_tsum (s := Set.Icc (0 : ℝ) 1) (fun _ ↦ by fun_prop)
    ((summable_nat_add_iff 1).mpr (summable_pmf_toReal p)) fun i _ hs ↦
      norm_genFun_term_le hr (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) i).add
      (by fun_prop)).div_const _
theorem continuousOn_genFunDeriv (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : ContinuousOn (genFunDeriv p r) (Set.Icc 0 1) := by
  unfold genFunDeriv
  exact ((continuousOn_branching_tsum hmean hr).add continuousOn_const).div_const _
theorem continuousOn_branchingPGF (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : ContinuousOn (branchingPGF p r) (Set.Icc 0 1) := by
  unfold branchingPGF
  exact (continuousOn_const.add (continuousOn_branching_tsum hmean hr)).div_const _
/-- Differentiability of `genFun p r` on `(-1, 1)` with derivative `genFunDeriv p r`. -/
theorem hasDerivAt_genFun (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (genFun p r) (genFunDeriv p r s) s :=
  (((hasDerivAt_tsum_of_isPreconnected (summable_shift_deg_pmf hmean) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ ↦ ((hasDerivAt_pow (i + 1) y).const_mul
      ((1 - r (i + 1)) * (p (i + 1)).toReal)).congr_deriv (by push_cast; ring))
    (fun i _ hy ↦ norm_branching_term_le hr (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) i) (y₀ := (0 : ℝ))
    (by norm_num) (summable_genFun_term hr (by norm_num)) hs).add
      (((hasDerivAt_id s).const_mul (expectedDegRemoval p r)).congr_deriv (mul_one _))).div_const _)
/-- Differentiability of `genFunDeriv p r` on `(-1, 1)` with derivative `genFunDeriv2 p r`. -/
theorem hasDerivAt_genFunDeriv (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (genFunDeriv p r) (genFunDeriv2 p r s) s := by
  let c : ℝ := (|s| + 1) / 2; have hs_abs : |s| < 1 := abs_lt.mpr hs
  have htsum := hasDerivAt_tsum_of_isPreconnected
    (summable_deriv2_bound hmean (by positivity) (by dsimp [c]; linarith)) isOpen_Ioo
    isPreconnected_Ioo (fun j y _ ↦ ((hasDerivAt_pow (j + 1) y).const_mul
      (((j + 2 : ℕ) : ℝ) * (1 - r (j + 2)) * (p (j + 2)).toReal)).congr_deriv (by push_cast; ring))
    (fun j _ hy ↦ norm_deriv2_term_le hr (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) j)
    (y₀ := (0 : ℝ)) (by dsimp [c]; constructor <;> linarith [abs_nonneg s])
    ((summable_nat_add_iff 1).mpr (summable_branching_term hmean hr (by norm_num)))
    (abs_lt.mp (show |s| < c by dsimp [c]; linarith))
  refine (((htsum.const_add ((1 - r 1) * (p 1).toReal)).add_const
    (expectedDegRemoval p r)).div_const (betaParam p r)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
  rw [genFunDeriv_def,
    (summable_branching_term hmean hr (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)).tsum_eq_zero_add]
  simp_rw [Nat.add_assoc]; simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one]
theorem continuousOn_genFunDeriv2 (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : ContinuousOn (genFunDeriv2 p r) (Set.Ioo (-1 : ℝ) 1) := by
  intro s hs; let c : ℝ := (|s| + 1) / 2; have hs_abs : |s| < 1 := abs_lt.mpr hs
  have hcc : ContinuousOn (genFunDeriv2 p r) (Set.Icc (-c) c) := by
    unfold genFunDeriv2; exact (continuousOn_tsum (s := Set.Icc (-c) c) (fun _ ↦ by fun_prop)
      (summable_deriv2_bound hmean (by positivity) (by dsimp [c]; linarith)) fun j _ hy ↦
        norm_deriv2_term_le hr (abs_le.mpr hy) j).div_const _
  exact (hcc.continuousAt (Icc_mem_nhds (by dsimp [c]; linarith [neg_abs_le s])
    (by dsimp [c]; linarith [le_abs_self s]))).continuousWithinAt
theorem genFunDeriv2_nonneg (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ genFunDeriv2 p r s := by
  rw [genFunDeriv2_def]
  exact div_nonneg (tsum_nonneg fun j ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hr.one_sub_nonneg (by omega)))
    ENNReal.toReal_nonneg) (pow_nonneg hs j)) (betaParam_pos hp0 hmean hr).le
/-- Strict positivity of `genFunDeriv2 p r s` on `(0, 1)` when `1 < nuENNReal p r`. -/
theorem genFunDeriv2_pos (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < genFunDeriv2 p r s := by
  have hsup := (isSupercriticalPMF_iff _).mp
    ((one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF hp0 hmean hr).mp hnu)
  have ⟨k, hk, hpos⟩ : ∃ k : ℕ, 3 ≤ k ∧ 0 < (1 - r k) * (p k).toReal := by
    by_contra! hall; refine not_lt_zero (lt_of_lt_of_eq hsup (tsum_eq_zero_iff.mpr fun k ↦ ?_))
    split_ifs with hk; swap; · rfl
    have htr : (explodedPMF p r hp0 hmean hr k).toReal = 0 := by
      rw [toReal_explodedPMF_of_ne_one hp0 hmean hr (by omega), le_antisymm (hall k hk)
        (mul_nonneg (hr.one_sub_nonneg (by omega)) ENNReal.toReal_nonneg), zero_div]
    simp [((ENNReal.toReal_eq_zero_iff _).mp htr).resolve_right
      ((explodedPMF p r hp0 hmean hr).apply_ne_top k)]
  rw [genFunDeriv2_def]; refine div_pos ((summable_genFunDeriv2_term hmean hr
    (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)).tsum_pos (fun j ↦ mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (hr.one_sub_nonneg (by omega))) ENNReal.toReal_nonneg) (pow_nonneg hs.1.le j)) (k - 2) ?_)
    (betaParam_pos hp0 hmean hr)
  have hcoef : 0 < ((k - 2 + 2 : ℕ) : ℝ) * ((k - 2 + 1 : ℕ) : ℝ) *
      ((1 - r (k - 2 + 2)) * (p (k - 2 + 2)).toReal) := by
    rw [show k - 2 + 2 = k by omega]; exact mul_pos (by positivity) hpos
  exact mul_pos (by linarith) (pow_pos hs.1 (k - 2))
theorem monotoneOn_genFunDeriv (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    MonotoneOn (genFunDeriv p r) (Set.Icc 0 1) := by
  intro x hx y hy hxy; rw [genFunDeriv_def, genFunDeriv_def]
  refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (betaParam_pos hp0 hmean hr).le
  exact (summable_branching_term hmean hr (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy i)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hr.one_sub_nonneg (Nat.succ_pos i)))
        ENNReal.toReal_nonneg))
    (summable_branching_term hmean hr (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩))
theorem monotoneOn_genFunDeriv2 (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    MonotoneOn (genFunDeriv2 p r) (Set.Ico 0 1) := by
  intro x hx y hy hxy; rw [genFunDeriv2_def, genFunDeriv2_def]
  refine div_le_div_of_nonneg_right ?_ (betaParam_pos hp0 hmean hr).le
  exact (summable_genFunDeriv2_term hmean hr
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy j)
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (hr.one_sub_nonneg (by omega))) ENNReal.toReal_nonneg))
    (summable_genFunDeriv2_term hmean hr (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩))

/-! ### 3. Extinction Fixed Point $\eta_{\boldsymbol{r}}$, Bridges, and Giant Proportions -/

/-- Half-edge extinction fixed point $\eta_{\boldsymbol{r}}$, the smallest fixed point of
`branchingPGF p r` in `[0, 1]`. -/
noncomputable def etaParam (p : PMF ℕ) (r : ℕ → ℝ) : ℝ :=
  sInf {s : ℝ | s ∈ Set.Icc 0 1 ∧ branchingPGF p r s = s}
theorem etaParam_def (p : PMF ℕ) (r : ℕ → ℝ) :
    etaParam p r = sInf {s : ℝ | s ∈ Set.Icc 0 1 ∧ branchingPGF p r s = s} := by
  unfold etaParam; rfl
theorem isLeast_etaParam (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) :
    IsLeast {s : ℝ | s ∈ Set.Icc 0 1 ∧ branchingPGF p r s = s} (etaParam p r) :=
  (isClosed_Icc.isClosed_eq (continuousOn_branchingPGF hmean hr) continuousOn_id).isLeast_csInf
    ⟨1, ⟨zero_le_one, le_rfl⟩, branchingPGF_one hp0 hmean hr⟩ ⟨0, fun _ h ↦ h.1.1⟩
theorem etaParam_mem_Icc (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (hr : IsRemovalSeq r) : etaParam p r ∈ Set.Icc (0 : ℝ) 1 := (isLeast_etaParam hp0 hmean hr).1.1
theorem branchingPGF_etaParam (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    branchingPGF p r (etaParam p r) = etaParam p r := (isLeast_etaParam hp0 hmean hr).1.2
theorem genFunDeriv_etaParam (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    genFunDeriv p r (etaParam p r) = (pmfMean p / betaParam p r) * etaParam p r := by
  have h := betaParam_mul_genFunDeriv hp0 hmean hr (etaParam p r)
  rw [branchingPGF_etaParam hp0 hmean hr] at h
  exact mul_left_cancel₀ (betaParam_pos hp0 hmean hr).ne' (by
    rw [h]; field_simp [(betaParam_pos hp0 hmean hr).ne'])
private lemma branchingPGF_zero_eq :
    branchingPGF p r 0 = (expectedDegRemoval p r + (1 - r 1) * (p 1).toReal) / pmfMean p := by
  rw [branchingPGF_def, tsum_eq_single 0 fun j hj ↦ by simp [zero_pow hj]]; simp
theorem etaParam_le_of_branchingPGF_le (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hle : branchingPGF p r s ≤ s) : etaParam p r ≤ s := by
  have hz0 : 0 ≤ branchingPGF p r 0 := branchingPGF_zero_eq ▸ div_nonneg (add_nonneg
    (expectedDegRemoval_nonneg hp0 hmean hr) (mul_nonneg (hr.one_sub_nonneg le_rfl)
      ENNReal.toReal_nonneg)) (pmfMean_pos hp0 hmean).le
  obtain ⟨x, hx, hfix⟩ := isPreconnected_Icc.intermediate_value₂ (a := 0) (b := s)
    ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ continuousOn_id
    ((continuousOn_branchingPGF hmean hr).mono (Set.Icc_subset_Icc_right hs.2)) hz0 hle
  exact ((isLeast_etaParam hp0 hmean hr).2 ⟨⟨hx.1, hx.2.trans hs.2⟩, hfix.symm⟩).trans hx.2
private lemma etaParam_pos_of_one_pos (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hq1 : 0 < explodedPMF p r hp0 hmean hr 1) : 0 < etaParam p r := by
  have hqr := ENNReal.toReal_pos hq1.ne' ((explodedPMF p r hp0 hmean hr).apply_ne_top 1)
  rw [toReal_explodedPMF_one hp0 hmean hr, div_pos_iff_of_pos_right
    (betaParam_pos hp0 hmean hr)] at hqr
  have hz : 0 < branchingPGF p r 0 := by
    rw [branchingPGF_zero_eq]; exact div_pos hqr (pmfMean_pos hp0 hmean)
  rcases eq_or_lt_of_le (etaParam_mem_Icc hp0 hmean hr).1 with heq | hlt
  · have hfix := branchingPGF_etaParam hp0 hmean hr; rw [← heq] at hfix; linarith
  · exact hlt
theorem IsAlphaSeq.etaParam_pos {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (h : IsAlphaSeq p α r) :
    0 < etaParam p r :=
  etaParam_pos_of_one_pos hp0 hmean h.isRemovalSeq
    (explodedPMF_one_pos hp0 hmean h.isRemovalSeq (h.expectedRemoval_eq ▸ h.alpha_pos))
private lemma etaParam_eq_halfEdgeExtinction_of_one_pos (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hq1 : 0 < explodedPMF p r hp0 hmean hr 1) :
    etaParam p r = halfEdgeExtinction (explodedPMF p r hp0 hmean hr) := by
  let q := explodedPMF p r hp0 hmean hr; have hη := etaParam_mem_Icc hp0 hmean hr
  have hleast : IsLeast {s : ℝ | s ∈ Set.Ioc 0 1 ∧ pmfPGFDeriv q s = pmfMean q * s}
      (etaParam p r) := by
    refine ⟨⟨⟨etaParam_pos_of_one_pos hp0 hmean hr hq1, hη.2⟩, ?_⟩,
      fun s ⟨hs, hgs⟩ ↦ (isLeast_etaParam hp0 hmean hr).2 ⟨⟨hs.1.le, hs.2⟩, ?_⟩⟩
    · rw [← genFunDeriv_eq_pmfPGFDeriv_explodedPMF hp0 hmean hr
        (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩), pmfMean_explodedPMF]
      exact genFunDeriv_etaParam hp0 hmean hr
    · rw [← genFunDeriv_eq_pmfPGFDeriv_explodedPMF hp0 hmean hr
        (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩), pmfMean_explodedPMF] at hgs
      have hmul := betaParam_mul_genFunDeriv hp0 hmean hr s
      have hb := (betaParam_pos hp0 hmean hr).ne'
      exact mul_left_cancel₀ (pmfMean_pos hp0 hmean).ne' (by rw [← hmul, hgs]; field_simp [hb])
  rw [halfEdgeExtinction_of_pos hq1, hleast.csInf_eq]
/-- Bridge `etaParam p r = halfEdgeExtinction (explodedPMF ...)` when `0 < expectedRemoval p r`. -/
theorem etaParam_eq_halfEdgeExtinction_explodedPMF (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hpos : 0 < expectedRemoval p r) :
    etaParam p r = halfEdgeExtinction (explodedPMF p r hp0 hmean hr) :=
  etaParam_eq_halfEdgeExtinction_of_one_pos hp0 hmean hr (explodedPMF_one_pos hp0 hmean hr hpos)
theorem IsAlphaSeq.etaParam_eq_halfEdgeExtinction_explodedPMF {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hp0 : p 0 = 0) (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal))
    (h : IsAlphaSeq p α r) :
    etaParam p r = halfEdgeExtinction (explodedPMF p r hp0 hmean h.isRemovalSeq) :=
  etaParam_eq_halfEdgeExtinction_of_one_pos hp0 hmean h.isRemovalSeq
    (explodedPMF_one_pos hp0 hmean h.isRemovalSeq (h.expectedRemoval_eq ▸ h.alpha_pos))
theorem etaParam_lt_one_of_one_lt_nuENNReal (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hnu : (1 : ℝ≥0∞) < nuENNReal p r) : etaParam p r < 1 := by
  let q := explodedPMF p r hp0 hmean hr
  rcases eq_or_lt_of_le (zero_le : 0 ≤ q 1) with hq0 | hq1
  · have htr : (q 1).toReal = 0 := by rw [← hq0, ENNReal.toReal_zero]
    rw [toReal_explodedPMF_one hp0 hmean hr, div_eq_zero_iff] at htr
    have hb0 : branchingPGF p r 0 = 0 := by
      rw [branchingPGF_zero_eq, htr.resolve_right (betaParam_pos hp0 hmean hr).ne', zero_div]
    exact ((isLeast_etaParam hp0 hmean hr).2 ⟨⟨le_rfl, zero_le_one⟩, hb0⟩).trans_lt zero_lt_one
  · rw [etaParam_eq_halfEdgeExtinction_of_one_pos hp0 hmean hr hq1]
    exact (halfEdgeExtinction_mem_Ioo_of_supercritical (summable_pmfMean_explodedPMF hp0 hmean hr)
      hq1 ((one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF hp0 hmean hr).mp hnu)).2
theorem IsAlphaSeq.etaParam_mem_Ioo {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (h : IsAlphaSeq p α r)
    (hnu : (1 : ℝ≥0∞) < nuENNReal p r) : etaParam p r ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.etaParam_pos hp0 hmean, etaParam_lt_one_of_one_lt_nuENNReal hp0 hmean h.isRemovalSeq hnu⟩
/-- For an $\alpha$-sequence with `1 < nuENNReal p r`, `etaParam p r` is the unique solution in
`(0, 1)` to `genFunDeriv p r s = (pmfMean p / betaParam p r) * s`. -/
theorem IsAlphaSeq.etaParam_unique_Ioo {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (h : IsAlphaSeq p α r)
    (hnu : (1 : ℝ≥0∞) < nuENNReal p r) :
    ∃! s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 ∧
      genFunDeriv p r s = (pmfMean p / betaParam p r) * s := by
  have hq1 := explodedPMF_one_pos hp0 hmean h.isRemovalSeq (h.expectedRemoval_eq ▸ h.alpha_pos)
  obtain ⟨_, _, hiff⟩ := (uniqueness_of_eta (summable_pmfMean_explodedPMF hp0 hmean h.isRemovalSeq)
    hq1).1 (by rwa [nuOrigENNReal_explodedPMF hp0 hmean h.isRemovalSeq])
  refine ⟨etaParam p r, ⟨h.etaParam_mem_Ioo hp0 hmean hnu,
    genFunDeriv_etaParam hp0 hmean h.isRemovalSeq⟩, fun s ⟨hs, hgs⟩ ↦ ?_⟩
  rw [h.etaParam_eq_halfEdgeExtinction_explodedPMF hp0 hmean]; refine (hiff s hs).mp ?_
  rwa [← genFunDeriv_eq_pmfPGFDeriv_explodedPMF hp0 hmean h.isRemovalSeq
    (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩), pmfMean_explodedPMF]
/-- For an $\alpha$-sequence with `nuENNReal p r ≤ 1`, `etaParam p r = 1`. -/
theorem IsAlphaSeq.etaParam_eq_one {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (h : IsAlphaSeq p α r)
    (hnu : nuENNReal p r ≤ 1) : etaParam p r = 1 := by
  rw [h.etaParam_eq_halfEdgeExtinction_explodedPMF hp0 hmean]
  exact halfEdgeExtinction_eq_one_of_not_supercritical
    (summable_pmfMean_explodedPMF hp0 hmean h.isRemovalSeq) fun hsup ↦ not_lt_of_ge hnu
      ((one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF hp0 hmean h.isRemovalSeq).mpr hsup)
/-- Limiting giant vertex proportion $\rho(\boldsymbol{r})$. -/
noncomputable def giantVertexProp (p : PMF ℕ) (r : ℕ → ℝ) : ℝ :=
  1 - expectedRemoval p r - ∑' i : ℕ, (1 - r i) * (p i).toReal * (etaParam p r) ^ i
theorem giantVertexProp_def (p : PMF ℕ) (r : ℕ → ℝ) : giantVertexProp p r =
    1 - expectedRemoval p r - ∑' i : ℕ, (1 - r i) * (p i).toReal * (etaParam p r) ^ i := by
  unfold giantVertexProp; rfl
/-- Limiting giant edge-to-vertex ratio $e(\boldsymbol{r})$. -/
noncomputable def giantEdgeProp (p : PMF ℕ) (r : ℕ → ℝ) : ℝ :=
  pmfMean p / 2 * (1 - (etaParam p r) ^ 2) - expectedDegRemoval p r * (1 - etaParam p r)
theorem giantEdgeProp_def (p : PMF ℕ) (r : ℕ → ℝ) :
    giantEdgeProp p r = pmfMean p / 2 * (1 - (etaParam p r) ^ 2) -
      expectedDegRemoval p r * (1 - etaParam p r) := by unfold giantEdgeProp; rfl
theorem summable_giant_term (hp0 : p 0 = 0) (hr : IsRemovalSeq r) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : Summable (fun i : ℕ ↦ (1 - r i) * (p i).toReal * s ^ i) := by
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (summable_one_sub_mul_pmf hp0 hr) <;>
    (rcases eq_or_ne i 0 with rfl | hi; · simp [hp0])
  · exact mul_nonneg (mul_nonneg (hr.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hi))
      ENNReal.toReal_nonneg) (pow_nonneg hs.1 i)
  · exact mul_le_of_le_one_right (mul_nonneg (hr.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hi))
      ENNReal.toReal_nonneg) (pow_le_one₀ hs.1 hs.2)
theorem giantVertexProp_eq_tsum (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    giantVertexProp p r = ∑' i : ℕ, (1 - r i) * (p i).toReal * (1 - (etaParam p r) ^ i) := by
  rw [giantVertexProp_def, ← tsum_one_sub_mul_pmf hp0 hr,
    ← (summable_one_sub_mul_pmf hp0 hr).tsum_sub
      (summable_giant_term hp0 hr (etaParam_mem_Icc hp0 hmean hr))]
  exact tsum_congr fun i ↦ by ring
theorem giantVertexProp_eq_genFun (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    giantVertexProp p r = betaParam p r * (1 - genFun p r (etaParam p r)) -
      (1 - etaParam p r) * expectedDegRemoval p r := by
  have hshift := (summable_giant_term hp0 hr (etaParam_mem_Icc hp0 hmean hr)).tsum_eq_zero_add
  simp only [hp0, ENNReal.toReal_zero, mul_zero, zero_mul, zero_add] at hshift
  rw [giantVertexProp_def, genFun_def, mul_sub, mul_one,
    mul_div_cancel₀ _ (betaParam_pos hp0 hmean hr).ne', ← hshift, betaParam_def]; ring
theorem giantVertexProp_eq_pmfPGF_explodedPMF (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hpos : 0 < expectedRemoval p r) : giantVertexProp p r =
      betaParam p r * (1 - pmfPGF (explodedPMF p r hp0 hmean hr)
        (halfEdgeExtinction (explodedPMF p r hp0 hmean hr))) -
        (1 - halfEdgeExtinction (explodedPMF p r hp0 hmean hr)) * expectedDegRemoval p r := by
  have hη := etaParam_mem_Icc hp0 hmean hr
  rw [giantVertexProp_eq_genFun hp0 hmean hr,
    genFun_eq_pmfPGF_explodedPMF hp0 hmean hr (abs_le.mpr ⟨by linarith [hη.1], hη.2⟩),
    etaParam_eq_halfEdgeExtinction_explodedPMF hp0 hmean hr hpos]
theorem giantVertexProp_nonneg (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    0 ≤ giantVertexProp p r := by
  rw [giantVertexProp_eq_tsum hp0 hmean hr]; refine tsum_nonneg fun i ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi; · simp [hp0]
  · have hη := etaParam_mem_Icc hp0 hmean hr
    exact mul_nonneg (mul_nonneg (hr.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hi))
      ENNReal.toReal_nonneg) (sub_nonneg.mpr (pow_le_one₀ hη.1 hη.2))
/-- Pointwise monotonicity of `etaParam p` under pointwise dominance of removal sequences. -/
theorem etaParam_mono {p : PMF ℕ} {r₁ r₂ : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr₁ : IsRemovalSeq r₁)
    (hr₂ : IsRemovalSeq r₂) (hle : ∀ j : ℕ, 1 ≤ j → r₁ j ≤ r₂ j) :
    etaParam p r₁ ≤ etaParam p r₂ := by
  let s := etaParam p r₂; have hs : s ∈ Set.Icc (0 : ℝ) 1 := etaParam_mem_Icc hp0 hmean hr₂
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hsum : ∀ {r}, IsRemovalSeq r → Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) *
      (p (j + 1)).toReal * (s ^ j + r (j + 1) * (1 - s ^ j))) := fun {r} hr ↦
    (((summable_nat_add_iff 1).mpr (summable_expectedDegRemoval hp0 hmean hr)).add
      (summable_branching_term hmean hr hs_abs)).congr fun _ ↦ by ring
  have hid : ∀ {r}, IsRemovalSeq r → branchingPGF p r s = (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) *
      (p (j + 1)).toReal * (s ^ j + r (j + 1) * (1 - s ^ j))) / pmfMean p := fun {r} hr ↦ by
    have hdeg := (summable_expectedDegRemoval hp0 hmean hr).tsum_eq_zero_add
    simp only [← expectedDegRemoval_def, Nat.cast_zero, zero_mul, zero_add] at hdeg
    rw [branchingPGF_def, hdeg, ← ((summable_nat_add_iff 1).mpr
      (summable_expectedDegRemoval hp0 hmean hr)).tsum_add
      (summable_branching_term hmean hr hs_abs)]
    exact congrArg (· / _) (tsum_congr fun _ ↦ by ring)
  refine etaParam_le_of_branchingPGF_le hp0 hmean hr₁ hs ((?_ : branchingPGF p r₁ s ≤
    branchingPGF p r₂ s).trans_eq (branchingPGF_etaParam hp0 hmean hr₂)); rw [hid hr₁, hid hr₂]
  refine div_le_div_of_nonneg_right ((hsum hr₁).tsum_le_tsum (fun j ↦ ?_) (hsum hr₂))
    (pmfMean_pos hp0 hmean).le
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hle _ (Nat.succ_pos j)) (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2)))) (by positivity)
/-- Antitonicity of `giantVertexProp p` under pointwise dominance of removal sequences. -/
theorem giantVertexProp_anti {p : PMF ℕ} {r₁ r₂ : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr₁ : IsRemovalSeq r₁)
    (hr₂ : IsRemovalSeq r₂) (hle : ∀ j : ℕ, 1 ≤ j → r₁ j ≤ r₂ j) :
    giantVertexProp p r₂ ≤ giantVertexProp p r₁ := by
  have hη : etaParam p r₁ ≤ etaParam p r₂ := etaParam_mono hp0 hmean hr₁ hr₂ hle
  have hη₁ := etaParam_mem_Icc hp0 hmean hr₁; have hη₂ := etaParam_mem_Icc hp0 hmean hr₂
  rw [giantVertexProp_eq_tsum hp0 hmean hr₁, giantVertexProp_eq_tsum hp0 hmean hr₂]
  have hs : ∀ {r}, IsRemovalSeq r → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun i : ℕ ↦ (1 - r i) * (p i).toReal * (1 - s ^ i)) := fun {r} hr s hsc ↦
    ((summable_one_sub_mul_pmf hp0 hr).sub (summable_giant_term hp0 hr hsc)).congr fun _ ↦ by ring
  refine (hs hr₂ _ hη₂).tsum_le_tsum (fun i ↦ ?_) (hs hr₁ _ hη₁)
  rcases eq_or_ne i 0 with rfl | hi; · simp [hp0]
  · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    exact mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_sub_left (hle i hi1) 1)
      ENNReal.toReal_nonneg) (sub_le_sub_left (pow_le_pow_left₀ hη₁.1 hη i) 1)
      (sub_nonneg.mpr (pow_le_one₀ hη₂.1 hη₂.2))
      (mul_nonneg (hr₁.one_sub_nonneg hi1) ENNReal.toReal_nonneg)

end Papers.arxiv_2303_16596

end
