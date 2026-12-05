module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13238.Defs
public import Papers.arxiv_2311_13238.IntervalBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Distance-Dependent Hegselmann--Krause Model with Attractive--Repulsive Interaction

Asymptotic consensus and exponential convergence to consensus for the attractive--repulsive
Hegselmann--Krause opinion-formation system on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with
pairwise distance-dependent communication rates
$a_{ij}(s) = \frac{1}{N - 1} \tilde{\psi}(\|x_i(s) - x_j(s)\|)$, formalized under standard Lean
axioms.

Unlike the general state-dependent Hegselmann--Krause model, pairwise distances are translation-
invariant, so a uniform trajectory diameter bound $\tilde{M}^0$ (`distDiamBound`) follows directly
from the repulsive-interval diameter amplification factors without bounding individual agent norms.
Restricting the positive continuous kernel $\tilde{\psi} : \mathbb{R} \to \mathbb{R}$ to
$[-\tilde{M}^0, \tilde{M}^0]$ yields a strictly positive lower bound $\tilde{\psi}_0$
(`distPsiMin`), including radially nonincreasing kernels satisfying
$\tilde{\psi}(r) \to 0$ as $r \to +\infty$.

## Main declarations

* **Interval alignment bridges**:
  `distHK_isPosAlignmentOn_good`, `distHK_isNegAlignmentOn_bad`.
* **Intermediate diameter and lower-bound estimates**:
  `distHK_good_diam_le`, `distHK_bad_diam_le_end`, `distHK_bad_diam_growth`,
  `distHK_diam_le_distDiamBound`, `distHK_psi_ge_distPsiMin`, `distHK_good_diam_contraction`.
* **Asymptotic and exponential consensus**:
  `distHK_converges_to_consensus`, `distHK_tendsto_sum_log_contraction_iff`,
  `distHK_exponential_consensus_uniform_N`, `distHK_exponential_consensus`.
* **Intended-domain non-vacuity**:
  `distHK_main_theorems_nonvacuous`.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`), Section 5 (`lines 649–715`):
  - Distance-dependent rate `\eqref{infnotgen}` (`line 652`): `distRate`, `IsDistHKSolution`,
    `distHK_isPosAlignmentOn_good`, `distHK_isNegAlignmentOn_bad`.
  - Proof diameter and kernel lower-bound estimates (`lines 680–699`):
    `distHK_good_diam_le`, `distHK_bad_diam_le_end`, `distHK_bad_diam_growth`,
    `distHK_diam_le_distDiamBound` (`\eqref{boundunif}`), `distHK_psi_ge_distPsiMin`,
    `distHK_good_diam_contraction`.
  - Theorem 5.1 (`\label{consnotgen}`, `lines 660–679`, conditions `\eqref{tntilde}`,
    `\eqref{sum1tilde}`, `\eqref{sum2nob}`, `\eqref{tildepsi}`, `\eqref{boundunif}`):
    `distHK_converges_to_consensus`, `distHK_tendsto_sum_log_contraction_iff`.
  - Theorem 5.2 (`lines 702–715`, conditions `\eqref{badtilde}`, `\eqref{addcond2}`, estimate
    `\eqref{expestnb}`): `distHK_exponential_consensus`,
    `distHK_exponential_consensus_uniform_N`.
  - Decaying nonincreasing kernel class (`lines 656–658`): `distHK_main_theorems_nonvacuous`.

## Formalization Notes

None requiring statement repair. Two minor typographical slips in Section 5 of
`main.tex` (`arXiv:2311.13238v1`) are clarified by surrounding
definitions:
* Display `\eqref{tildepsi}` (`line 672`) prints the compact-interval radius as $M^0$ without a
  tilde, immediately defined on `lines 674–676` (`being \tilde{M}^0 := ...`) as the uniform
  diameter bound `distDiamBound` (`distHK_tendsto_sum_log_contraction_iff` also shows invariance
  under any radius $M \ge 0$).
* Display `\eqref{boundunif}` (`line 676`) and `line 683` write the summand inside
  $\sum_{p=0}^\infty$ with index $n$ ($t_{2n+2} - t_{2n+1}$) instead of the bound summation
  index $p$ ($t_{2p+2} - t_{2p+1}$, matching `\eqref{sum1tilde}` on `line 666`).
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ### 1. Interval Alignment Bridges -/

private lemma distDiamBound_eq_exp_mul_configDiam {N d : ℕ} (K : ℝ) (t : ℕ → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    distDiamBound K t x₀ =
      Real.exp (∑' p : ℕ, Real.log (badGrowthFactor K t p)) * configDiam x₀ := by
  rw [distDiamBound_def, configDiam_def]

private lemma distHK_ensembleDiam_zero {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDistHKSolution t ψ x₀ x) :
    ensembleDiam x 0 = configDiam x₀ := by
  rw [isDistHKSolution_def] at hsol
  have hx0 : (fun i ↦ x i 0) = x₀ := funext fun i ↦ (hsol i).2.1
  rw [← configDiam_apply_eq, hx0]

private lemma distHK_weight_bounds {N d : ℕ} {ψ : ℝ → ℝ}
    (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (u : ℝ) :
    0 ≤ ψ ‖x i u - x j u‖ ∧ ψ ‖x i u - x j u‖ ≤ influenceSupNorm ψ :=
  ⟨(hpos _).le, le_influenceSupNorm hbdd _⟩

/-- Every solution `x` to the distance-dependent Hegselmann--Krause system with switching sequence
`t` satisfies positive pairwise alignment on each attractive interval
`[t (2 * n), t (2 * n + 1)]` with pairwise weight `(i, j, s) ↦ ψ ‖x i s - x j s‖`. -/
theorem distHK_isPosAlignmentOn_good {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : IsSwitchingSeq t) (hsol : IsDistHKSolution t ψ x₀ x) (n : ℕ) :
    IsPosAlignmentOn (fun i j s ↦ ψ ‖x i s - x j s‖) x (t (2 * n)) (t (2 * n + 1)) := by
  rw [isPosAlignmentOn_iff]
  rw [isDistHKSolution_def] at hsol
  refine ⟨fun i ↦ (hsol i).1.mono fun s hs ↦ (ht.nonneg (2 * n)).trans hs.1, fun i s hs ↦ ?_⟩
  convert (hsol i).2.2 (2 * n) s hs using 1
  rw [distHKRHS_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [switchingWeight_of_mem_good ht hs, one_mul, distRate_apply]

/-- Every solution `x` to the distance-dependent Hegselmann--Krause system with switching sequence
`t` satisfies negative pairwise alignment on each repulsive interval
`[t (2 * n + 1), t (2 * n + 2)]` with pairwise weight `(i, j, s) ↦ ψ ‖x i s - x j s‖`. -/
theorem distHK_isNegAlignmentOn_bad {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : IsSwitchingSeq t) (hsol : IsDistHKSolution t ψ x₀ x) (n : ℕ) :
    IsNegAlignmentOn (fun i j s ↦ ψ ‖x i s - x j s‖) x (t (2 * n + 1)) (t (2 * n + 2)) := by
  rw [isNegAlignmentOn_iff]
  rw [isDistHKSolution_def] at hsol
  refine ⟨fun i ↦ (hsol i).1.mono fun s hs ↦ (ht.nonneg (2 * n + 1)).trans hs.1,
    fun i s hs ↦ ?_⟩
  convert (hsol i).2.2 (2 * n + 1) s hs using 1
  rw [distHKRHS_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [switchingWeight_of_mem_bad ⟨hs.1.le, hs.2.le⟩, distRate_apply]
  congr 1
  ring

/-! ### 2. Intermediate Diameter and Kernel Lower-Bound Estimates -/

/-- On every attractive interval `[t (2 * n), t (2 * n + 1)]`, the ensemble diameter of a
distance-dependent Hegselmann--Krause solution with `2 ≤ N` and positive bounded `ψ` does not
exceed its value at `t (2 * n)`. -/
theorem distHK_good_diam_le {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {s : ℝ}
    (hN : 2 ≤ N) (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (ht : IsSwitchingSeq t) (hsol : IsDistHKSolution t ψ x₀ x)
    (hs : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) :
    ensembleDiam x s ≤ ensembleDiam x (t (2 * n)) := by
  have h := posAlignment_diam_le hN (influenceSupNorm_pos hpos hbdd).le
    (distHK_isPosAlignmentOn_good ht hsol n)
    (fun k l u _ ↦ distHK_weight_bounds hpos hbdd x k l u) hs
  simpa only [configDiam_apply_eq] using h

/-- On every repulsive interval `[t (2 * n + 1), t (2 * n + 2)]`, the ensemble diameter of a
distance-dependent Hegselmann--Krause solution with `2 ≤ N` and positive bounded `ψ` does not
exceed its terminal value at `t (2 * n + 2)`. -/
theorem distHK_bad_diam_le_end {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {n : ℕ} {s : ℝ}
    (hN : 2 ≤ N) (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (ht : IsSwitchingSeq t) (hsol : IsDistHKSolution t ψ x₀ x)
    (hs : s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2))) :
    ensembleDiam x s ≤ ensembleDiam x (t (2 * n + 2)) := by
  have h := negAlignment_diam_le hN (influenceSupNorm_pos hpos hbdd).le
    (distHK_isNegAlignmentOn_bad ht hsol n)
    (fun k l u _ ↦ distHK_weight_bounds hpos hbdd x k l u) hs
  simpa only [configDiam_apply_eq] using h

/-- Across each repulsive interval `[t (2 * n + 1), t (2 * n + 2)]` satisfying
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ`, the ensemble diameter grows by
at most `badGrowthFactor (influenceSupNorm ψ) t n`. -/
theorem distHK_bad_diam_growth {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ N) (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsol : IsDistHKSolution t ψ x₀ x) (n : ℕ) :
    ensembleDiam x (t (2 * n + 2)) ≤
      badGrowthFactor (influenceSupNorm ψ) t n * ensembleDiam x (t (2 * n + 1)) := by
  have h := negAlignment_diam_growth hN (ht.strictMono (by omega)).le
    (influenceSupNorm_pos hpos hbdd) (htn n) (distHK_isNegAlignmentOn_bad ht hsol n)
    (fun k l u _ ↦ distHK_weight_bounds hpos hbdd x k l u)
  rw [configDiam_apply_eq, configDiam_apply_eq, ← badGrowthFactor_def] at h
  exact h

/-- When `Real.log (badGrowthFactor (influenceSupNorm ψ) t p)` is summable and every repulsive
interval satisfies `t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ`, the ensemble
diameter of any distance-dependent Hegselmann--Krause solution is uniformly bounded by
`distDiamBound (influenceSupNorm ψ) t x₀` for all `s ≥ 0`. -/
theorem distHK_diam_le_distDiamBound {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {s : ℝ}
    (hN : 2 ≤ N) (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    (hsol : IsDistHKSolution t ψ x₀ x) (hs : 0 ≤ s) :
    ensembleDiam x s ≤ distDiamBound (influenceSupNorm ψ) t x₀ := by
  set K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hlog_nonneg : ∀ p : ℕ, 0 ≤ Real.log (badGrowthFactor K t p) := fun p ↦
    Real.log_nonneg (one_lt_badGrowthFactor hK ht (htn p)).le
  have hpartial : ∀ m : ℕ, ensembleDiam x (t (2 * m)) ≤
      Real.exp (∑ p ∈ Finset.range m, Real.log (badGrowthFactor K t p)) * ensembleDiam x 0 := by
    intro m
    induction m with
    | zero => simp [ht.zero]
    | succ m ih =>
      have hbgf_pos : 0 < badGrowthFactor K t m := badGrowthFactor_pos hK ht (htn m)
      have hgood : ensembleDiam x (t (2 * m + 1)) ≤ ensembleDiam x (t (2 * m)) :=
        distHK_good_diam_le hN hpos hbdd ht hsol ⟨(ht.strictMono (by omega)).le, le_rfl⟩
      have hbad_step : ensembleDiam x (t (2 * (m + 1))) ≤
          badGrowthFactor K t m * ensembleDiam x (t (2 * m)) :=
        (distHK_bad_diam_growth hN hpos hbdd ht htn hsol m).trans
          (mul_le_mul_of_nonneg_left hgood hbgf_pos.le)
      calc ensembleDiam x (t (2 * (m + 1)))
        _ ≤ badGrowthFactor K t m *
              (Real.exp (∑ p ∈ Finset.range m, Real.log (badGrowthFactor K t p)) *
                ensembleDiam x 0) :=
            hbad_step.trans (mul_le_mul_of_nonneg_left ih hbgf_pos.le)
        _ = (Real.exp (Real.log (badGrowthFactor K t m)) *
              Real.exp (∑ p ∈ Finset.range m, Real.log (badGrowthFactor K t p))) *
                ensembleDiam x 0 := by
            rw [Real.exp_log hbgf_pos, mul_assoc]
        _ = Real.exp (∑ p ∈ Finset.range (m + 1), Real.log (badGrowthFactor K t p)) *
              ensembleDiam x 0 := by
            rw [← Real.exp_add, Finset.sum_range_succ, add_comm]
  have heven : ∀ m : ℕ, ensembleDiam x (t (2 * m)) ≤ distDiamBound K t x₀ := fun m ↦ by
    rw [distDiamBound_eq_exp_mul_configDiam, ← distHK_ensembleDiam_zero hsol]
    exact (hpartial m).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hsum1.sum_le_tsum (Finset.range m) fun p _ ↦ hlog_nonneg p))
      (ensembleDiam_nonneg x 0))
  obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_even hs
  rcases le_or_gt s (t (2 * n + 1)) with hs_good | hs_bad
  · exact (distHK_good_diam_le hN hpos hbdd ht hsol ⟨htn_le, hs_good⟩).trans (heven n)
  · exact (distHK_bad_diam_le_end hN hpos hbdd ht hsol ⟨hs_bad.le, hs_lt.le⟩).trans
      (heven (n + 1))

/-- Under summability of `Real.log (badGrowthFactor (influenceSupNorm ψ) t p)` for a positive,
bounded, continuous influence kernel `ψ`, every pairwise interaction weight `ψ ‖x i s - x j s‖`
along a distance-dependent Hegselmann--Krause trajectory is bounded below by
`distPsiMin ψ (distDiamBound (influenceSupNorm ψ) t x₀)` for all `s ≥ 0`. -/
theorem distHK_psi_ge_distPsiMin {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {s : ℝ}
    (hN : 2 ≤ N) (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    (hsol : IsDistHKSolution t ψ x₀ x) (hs : 0 ≤ s) (i j : Fin N) :
    distPsiMin ψ (distDiamBound (influenceSupNorm ψ) t x₀) ≤ ψ ‖x i s - x j s‖ := by
  refine distPsiMin_le hcont ?_
  rw [abs_norm]
  exact (norm_sub_le_ensembleDiam x i j s).trans
    (distHK_diam_le_distDiamBound hN hpos hbdd ht htn hsum1 hsol hs)

/-- Across each attractive interval `[t (2 * n), t (2 * n + 1)]`, under summability of
`Real.log (badGrowthFactor (influenceSupNorm ψ) t p)` and continuity of `ψ`, the ensemble diameter
contracts by at most
`hkContractionFactor (influenceSupNorm ψ) (distPsiMin ψ (distDiamBound ...)) t n`. -/
theorem distHK_good_diam_contraction {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ N) (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    (hsol : IsDistHKSolution t ψ x₀ x) (n : ℕ) :
    ensembleDiam x (t (2 * n + 1)) ≤
      hkContractionFactor (influenceSupNorm ψ)
        (distPsiMin ψ (distDiamBound (influenceSupNorm ψ) t x₀)) t n *
        ensembleDiam x (t (2 * n)) := by
  set K := influenceSupNorm ψ
  set ψ₀ := distPsiMin ψ (distDiamBound K t x₀)
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hψ₀ : 0 ≤ ψ₀ := (distPsiMin_pos (distDiamBound_nonneg K t x₀) hpos hcont).le
  have h := posAlignment_diam_contraction_const hN (ht.strictMono (by omega)).le hK hψ₀
    (distHK_isPosAlignmentOn_good ht hsol n) fun i j u hu ↦
      ⟨distHK_psi_ge_distPsiMin hN hpos hbdd hcont ht htn hsum1 hsol
        ((ht.nonneg (2 * n)).trans hu.1.le) i j, le_influenceSupNorm hbdd _⟩
  rw [configDiam_apply_eq, configDiam_apply_eq, ← hkContractionFactor_def] at h
  exact h

/-! ### 3. Asymptotic Consensus and Exponential Consensus -/

/-- Divergence to `-∞` of the logarithmic attractive-interval contraction series is invariant under
replacing `distDiamBound (influenceSupNorm ψ) t x₀` by any nonnegative compact-interval radius
`M ≥ 0`. -/
theorem distHK_tendsto_sum_log_contraction_iff {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t) (hM : 0 ≤ M) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (hkContractionFactor (influenceSupNorm ψ)
          (distPsiMin ψ (distDiamBound (influenceSupNorm ψ) t x₀)) t p))
      Filter.atTop Filter.atBot ↔
    Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (hkContractionFactor (influenceSupNorm ψ) (distPsiMin ψ M) t p))
      Filter.atTop Filter.atBot :=
  tendsto_sum_log_hkContractionFactor_iff (influenceSupNorm_pos hpos hbdd)
    (distPsiMin_pos (distDiamBound_nonneg _ t x₀) hpos hcont)
    (distPsiMin_le_influenceSupNorm (distDiamBound_nonneg _ t x₀) hpos hbdd hcont)
    (distPsiMin_pos hM hpos hcont)
    (distPsiMin_le_influenceSupNorm hM hpos hbdd hcont) ht

/-- **Asymptotic consensus for the distance-dependent Hegselmann--Krause model**: if `2 ≤ N`,
`ψ : ℝ → ℝ` is positive, bounded, and continuous, the switching sequence `t` satisfies
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ` for all `n`, the logarithmic
repulsive growth series is summable, and the partial sums of logarithmic attractive contraction
factors diverge to `-∞`, then every solution `x` converges to consensus. -/
theorem distHK_converges_to_consensus {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : 2 ≤ N) (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    (hsum2 : Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
      Real.log (hkContractionFactor (influenceSupNorm ψ)
        (distPsiMin ψ (distDiamBound (influenceSupNorm ψ) t x₀)) t p))
      Filter.atTop Filter.atBot)
    (hsol : IsDistHKSolution t ψ x₀ x) :
    ConvergesToConsensus x := by
  set K := influenceSupNorm ψ
  set ψ₀ := distPsiMin ψ (distDiamBound K t x₀)
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hψ₀_pos : 0 < ψ₀ := distPsiMin_pos (distDiamBound_nonneg K t x₀) hpos hcont
  have hψ₀_le : ψ₀ ≤ K :=
    distPsiMin_le_influenceSupNorm (distDiamBound_nonneg K t x₀) hpos hbdd hcont
  have hlog_nonneg : ∀ p : ℕ, 0 ≤ Real.log (badGrowthFactor K t p) := fun p ↦
    Real.log_nonneg (one_lt_badGrowthFactor hK ht (htn p)).le
  have hcycle : ∀ n : ℕ, ensembleDiam x (t (2 * n)) ≤
      Real.exp ((∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) +
        ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p)) * ensembleDiam x 0 := by
    intro n
    induction n with
    | zero => simp [ht.zero]
    | succ n ih =>
      have hb_pos : 0 < badGrowthFactor K t n := badGrowthFactor_pos hK ht (htn n)
      have hc_pos : 0 < hkContractionFactor K ψ₀ t n :=
        hkContractionFactor_pos hψ₀_pos hψ₀_le (ht.good_pos n)
      have hstep : ensembleDiam x (t (2 * (n + 1))) ≤
          (badGrowthFactor K t n * hkContractionFactor K ψ₀ t n) * ensembleDiam x (t (2 * n)) := by
        calc ensembleDiam x (t (2 * (n + 1)))
          _ ≤ badGrowthFactor K t n * ensembleDiam x (t (2 * n + 1)) :=
              distHK_bad_diam_growth hN hpos hbdd ht htn hsol n
          _ ≤ badGrowthFactor K t n *
                (hkContractionFactor K ψ₀ t n * ensembleDiam x (t (2 * n))) :=
              mul_le_mul_of_nonneg_left
                (distHK_good_diam_contraction hN hpos hbdd hcont ht htn hsum1 hsol n) hb_pos.le
          _ = (badGrowthFactor K t n * hkContractionFactor K ψ₀ t n) *
                ensembleDiam x (t (2 * n)) := (mul_assoc _ _ _).symm
      calc ensembleDiam x (t (2 * (n + 1)))
        _ ≤ (badGrowthFactor K t n * hkContractionFactor K ψ₀ t n) *
              (Real.exp ((∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) +
                ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p)) *
                  ensembleDiam x 0) :=
            hstep.trans (mul_le_mul_of_nonneg_left ih (mul_pos hb_pos hc_pos).le)
        _ = (Real.exp (Real.log (badGrowthFactor K t n) + Real.log (hkContractionFactor K ψ₀ t n)) *
              Real.exp ((∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) +
                ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p))) *
                  ensembleDiam x 0 := by
            rw [Real.exp_add (Real.log (badGrowthFactor K t n)),
              Real.exp_log hb_pos, Real.exp_log hc_pos]
            ring
        _ = Real.exp ((∑ p ∈ Finset.range (n + 1), Real.log (badGrowthFactor K t p)) +
              ∑ p ∈ Finset.range (n + 1), Real.log (hkContractionFactor K ψ₀ t p)) *
                ensembleDiam x 0 := by
            rw [← Real.exp_add, Finset.sum_range_succ, Finset.sum_range_succ]
            congr 2
            ring
  have heven_le : ∀ n : ℕ, ensembleDiam x (t (2 * n)) ≤
      Real.exp ((∑' p : ℕ, Real.log (badGrowthFactor K t p)) +
        ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p)) * ensembleDiam x 0 :=
    fun n ↦ (hcycle n).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (add_le_add
        (hsum1.sum_le_tsum (Finset.range n) fun p _ ↦ hlog_nonneg p) le_rfl))
      (ensembleDiam_nonneg x 0))
  have htend_upper : Filter.Tendsto (fun n : ℕ ↦
      Real.exp ((∑' p : ℕ, Real.log (badGrowthFactor K t p)) +
        ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p)) * ensembleDiam x 0)
      Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun n : ℕ ↦
        (∑' p : ℕ, Real.log (badGrowthFactor K t p)) +
          ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_add_const_left _ _ hsum2
    simpa only [Function.comp_apply, zero_mul] using
      (Real.tendsto_exp_atBot.comp hbot).mul_const (ensembleDiam x 0)
  have htend_even : Filter.Tendsto (fun n : ℕ ↦ ensembleDiam x (t (2 * n)))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_upper
      (fun n ↦ ensembleDiam_nonneg x (t (2 * n))) heven_le
  rw [convergesToConsensus_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend_even ε hε)
  refine ⟨t (2 * N₀), fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := (ht.nonneg (2 * N₀)).trans hs
  obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_even hs0
  have hN₀_le_n : N₀ ≤ n := by
    by_contra hlt
    have hle : t (2 * n + 2) ≤ t (2 * N₀) := ht.strictMono.monotone (by omega)
    linarith
  have hd_lt : ensembleDiam x s < ε := by
    rcases le_or_gt s (t (2 * n + 1)) with hs_good | hs_bad
    · have hn := hN₀ n hN₀_le_n
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg _ _)] at hn
      exact (distHK_good_diam_le hN hpos hbdd ht hsol ⟨htn_le, hs_good⟩).trans_lt hn
    · have hn1 := hN₀ (n + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg _ _)] at hn1
      exact (distHK_bad_diam_le_end hN hpos hbdd ht hsol ⟨hs_bad.le, hs_lt.le⟩).trans_lt hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg x s)]
  exact hd_lt

/-- **Agent-count-uniform exponential consensus for the distance-dependent Hegselmann--Krause
model**: for any initial diameter cap `D₀ ≥ 0`, when the repulsive interval lengths are summable
and the supremum `c` of the two-step product factors evaluated at
`M̃ := Real.exp (∑' p, Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) * D₀` satisfies `c < 1`,
there exist constants `γ > 0` and `T > 0` (independent of both the number of agents `N` and the
initial configuration `x₀`) such that every solution with `2 ≤ N` and `configDiam x₀ ≤ D₀` decays
exponentially at rate `γ`. -/
theorem distHK_exponential_consensus_uniform_N {d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ} {D₀ c : ℝ}
    (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    (hD₀ : 0 ≤ D₀)
    (hlub : IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm ψ) t n *
        hkContractionFactor (influenceSupNorm ψ)
          (distPsiMin ψ
            (Real.exp (∑' p : ℕ, Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) * D₀))
          t n) c)
    (hc : c < 1) :
    ∃ γ > 0, ∃ T > 0, ∀ (N : ℕ), 2 ≤ N →
      ∀ (x₀ : Fin N → EuclideanSpace ℝ (Fin d)), configDiam x₀ ≤ D₀ →
      ∀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d), IsDistHKSolution t ψ x₀ x →
      ∀ s ≥ 0, ensembleDiam x s ≤
        Real.exp (-γ * (s - Real.log 2 / influenceSupNorm ψ - T)) * ensembleDiam x 0 := by
  set K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor K t p) :=
    summable_log_badGrowthFactor_of_summable_bad hK ht hbad
  set M := Real.exp (∑' p : ℕ, Real.log (badGrowthFactor K t p)) * D₀
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le hD₀
  set ψ₀ := distPsiMin ψ M
  have hψ₀_pos : 0 < ψ₀ := distPsiMin_pos hM hpos hcont
  have hψ₀_le : ψ₀ ≤ K := distPsiMin_le_influenceSupNorm hM hpos hbdd hcont
  have hcf_le_c : ∀ n : ℕ, hkContractionFactor K ψ₀ t n ≤ c := fun n ↦ by
    have hbgf : 1 < badGrowthFactor K t n := one_lt_badGrowthFactor hK ht (htn n)
    have hcf_pos : 0 < hkContractionFactor K ψ₀ t n :=
      hkContractionFactor_pos hψ₀_pos hψ₀_le (ht.good_pos n)
    have hprod : badGrowthFactor K t n * hkContractionFactor K ψ₀ t n ≤ c := hlub.1 ⟨n, rfl⟩
    nlinarith
  have hc_pos : 0 < c :=
    (hkContractionFactor_pos hψ₀_pos hψ₀_le (ht.good_pos 0)).trans_le (hcf_le_c 0)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc
  let T : ℝ := (1 / K) * Real.log (1 / (1 - c))
  have hT_pos : 0 < T :=
    mul_pos (one_div_pos.mpr hK) (Real.log_pos ((one_lt_div h1c_pos).mpr (by linarith)))
  have hgood_le_T : ∀ n : ℕ, t (2 * n + 1) - t (2 * n) ≤ T := fun n ↦ by
    have h1 : 1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n))) ≤ c := by
      have hcf := hcf_le_c n
      rw [hkContractionFactor_def] at hcf
      exact (le_max_left _ _).trans hcf
    have hexp_ge : 1 - c ≤ Real.exp (-K * (t (2 * n + 1) - t (2 * n))) := by linarith
    have hexp_prod : (1 - c) * Real.exp (K * (t (2 * n + 1) - t (2 * n))) ≤ 1 := by
      calc (1 - c) * Real.exp (K * (t (2 * n + 1) - t (2 * n)))
        _ ≤ Real.exp (-K * (t (2 * n + 1) - t (2 * n))) *
              Real.exp (K * (t (2 * n + 1) - t (2 * n))) :=
            mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add]
            have hzero : -K * (t (2 * n + 1) - t (2 * n)) + K * (t (2 * n + 1) - t (2 * n)) = 0 :=
              by ring
            rw [hzero, Real.exp_zero]
    have hexp_le : Real.exp (K * (t (2 * n + 1) - t (2 * n))) ≤ 1 / (1 - c) := by
      rw [le_div_iff₀' h1c_pos]
      exact hexp_prod
    have hlog : K * (t (2 * n + 1) - t (2 * n)) ≤ Real.log (1 / (1 - c)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    calc t (2 * n + 1) - t (2 * n)
      _ = (1 / K) * (K * (t (2 * n + 1) - t (2 * n))) := by field_simp [hK.ne']
      _ ≤ (1 / K) * Real.log (1 / (1 - c)) :=
          mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hK).le
  let L : ℝ := Real.log 2 / K + T
  have hL_pos : 0 < L := add_pos (div_pos (Real.log_pos one_lt_two) hK) hT_pos
  let γ : ℝ := Real.log (1 / c) / L
  have hγ_pos : 0 < γ :=
    div_pos (Real.log_pos ((one_lt_div hc_pos).mpr hc)) hL_pos
  have ht_even_le : ∀ k : ℕ, t (2 * k) ≤ (k : ℝ) * L := by
    intro k
    induction k with
    | zero => simp [ht.zero]
    | succ k ih =>
      have hbad_k := (htn k).le
      have hgood_k := hgood_le_T k
      have hstep_k : t (2 * (k + 1)) - t (2 * k) ≤ L := by
        change t (2 * k + 2) - t (2 * k) ≤ Real.log 2 / K + T
        linarith
      push_cast
      linarith
  refine ⟨γ, hγ_pos, T, hT_pos, fun N hN x₀ hx₀ x hsol s hs ↦ ?_⟩
  have hbound_le_M : distDiamBound K t x₀ ≤ M := by
    rw [distDiamBound_eq_exp_mul_configDiam]
    exact mul_le_mul_of_nonneg_left hx₀ (Real.exp_pos _).le
  have hgood_contr : ∀ n : ℕ,
      ensembleDiam x (t (2 * n + 1)) ≤ hkContractionFactor K ψ₀ t n * ensembleDiam x (t (2 * n)) :=
    fun n ↦ by
      have h := posAlignment_diam_contraction_const hN (ht.strictMono (by omega)).le hK hψ₀_pos.le
        (distHK_isPosAlignmentOn_good ht hsol n) fun i j u hu ↦ by
          refine ⟨distPsiMin_le hcont ?_, le_influenceSupNorm hbdd _⟩
          rw [abs_norm]
          exact (norm_sub_le_ensembleDiam x i j u).trans
            ((distHK_diam_le_distDiamBound hN hpos hbdd ht htn hsum1 hsol
              ((ht.nonneg (2 * n)).trans hu.1.le)).trans hbound_le_M)
      rw [configDiam_apply_eq, configDiam_apply_eq, ← hkContractionFactor_def] at h
      exact h
  have hstep_c : ∀ n : ℕ, ensembleDiam x (t (2 * n + 2)) ≤ c * ensembleDiam x (t (2 * n)) :=
    fun n ↦ by
      have hb_pos : 0 < badGrowthFactor K t n := badGrowthFactor_pos hK ht (htn n)
      calc ensembleDiam x (t (2 * n + 2))
        _ ≤ badGrowthFactor K t n * ensembleDiam x (t (2 * n + 1)) :=
            distHK_bad_diam_growth hN hpos hbdd ht htn hsol n
        _ ≤ badGrowthFactor K t n * (hkContractionFactor K ψ₀ t n * ensembleDiam x (t (2 * n))) :=
            mul_le_mul_of_nonneg_left (hgood_contr n) hb_pos.le
        _ = (badGrowthFactor K t n * hkContractionFactor K ψ₀ t n) * ensembleDiam x (t (2 * n)) :=
            (mul_assoc _ _ _).symm
        _ ≤ c * ensembleDiam x (t (2 * n)) :=
            mul_le_mul_of_nonneg_right (hlub.1 ⟨n, rfl⟩) (ensembleDiam_nonneg _ _)
  have hpow : ∀ n : ℕ, ensembleDiam x (t (2 * n)) ≤ c ^ n * ensembleDiam x 0 := by
    intro n
    induction n with
    | zero => simp [ht.zero]
    | succ n ih =>
      calc ensembleDiam x (t (2 * (n + 1)))
        _ ≤ c * ensembleDiam x (t (2 * n)) := hstep_c n
        _ ≤ c * (c ^ n * ensembleDiam x 0) := mul_le_mul_of_nonneg_left ih hc_pos.le
        _ = c ^ (n + 1) * ensembleDiam x 0 := by rw [pow_succ', mul_assoc]
  obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_even hs
  have hs_le_even : ensembleDiam x s ≤ ensembleDiam x (t (2 * n)) := by
    rcases le_or_gt s (t (2 * n + 1)) with hs_good | hs_bad
    · exact distHK_good_diam_le hN hpos hbdd ht hsol ⟨htn_le, hs_good⟩
    · calc ensembleDiam x s
        _ ≤ ensembleDiam x (t (2 * n + 2)) :=
            distHK_bad_diam_le_end hN hpos hbdd ht hsol ⟨hs_bad.le, hs_lt.le⟩
        _ ≤ c * ensembleDiam x (t (2 * n)) := hstep_c n
        _ ≤ 1 * ensembleDiam x (t (2 * n)) :=
            mul_le_mul_of_nonneg_right hc.le (ensembleDiam_nonneg _ _)
        _ = ensembleDiam x (t (2 * n)) := one_mul _
  have hc_eq_exp : c = Real.exp (-Real.log (1 / c)) := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hc_pos]
  have hpow_eq : c ^ n = Real.exp (-(n : ℝ) * Real.log (1 / c)) := by
    conv_lhs => rw [hc_eq_exp]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hs_sub_le : s - Real.log 2 / K - T ≤ (n : ℝ) * L := by
    have ht_bound : t (2 * n + 2) ≤ ((n : ℝ) + 1) * L := by
      have h := ht_even_le (n + 1)
      rw [Nat.mul_add, Nat.mul_one] at h
      simpa [Nat.cast_add, Nat.cast_one] using h
    dsimp only [L] at ht_bound ⊢
    linarith
  have hexp_arg : -(n : ℝ) * Real.log (1 / c) ≤ -γ * (s - Real.log 2 / K - T) := by
    have hγL : γ * L = Real.log (1 / c) := div_mul_cancel₀ _ hL_pos.ne'
    calc -(n : ℝ) * Real.log (1 / c)
      _ = -γ * ((n : ℝ) * L) := by rw [← hγL]; ring
      _ ≤ -γ * (s - Real.log 2 / K - T) := by nlinarith
  calc ensembleDiam x s
    _ ≤ ensembleDiam x (t (2 * n)) := hs_le_even
    _ ≤ c ^ n * ensembleDiam x 0 := hpow n
    _ = Real.exp (-(n : ℝ) * Real.log (1 / c)) * ensembleDiam x 0 := by rw [hpow_eq]
    _ ≤ Real.exp (-γ * (s - Real.log 2 / K - T)) * ensembleDiam x 0 :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg) (ensembleDiam_nonneg x 0)

/-- **Exponential convergence to consensus for the distance-dependent Hegselmann--Krause model**:
if `2 ≤ N`, `ψ : ℝ → ℝ` is positive, bounded, and continuous, `t` is a switching sequence
satisfying `t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ` with summable
repulsive interval lengths, and the supremum `c` of the two-step factors satisfies `c < 1`, then
there exist constants `γ > 0` and `T > 0` such that every solution with initial configuration `x₀`
satisfies the global exponential diameter decay estimate. -/
theorem distHK_exponential_consensus {N d : ℕ} {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hN : 2 ≤ N) (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    (hlub : IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm ψ) t n *
        hkContractionFactor (influenceSupNorm ψ)
          (distPsiMin ψ (distDiamBound (influenceSupNorm ψ) t x₀)) t n) c)
    (hc : c < 1) :
    ∃ γ > 0, ∃ T > 0, ∀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsDistHKSolution t ψ x₀ x →
      ∀ s ≥ 0, ensembleDiam x s ≤
        Real.exp (-γ * (s - Real.log 2 / influenceSupNorm ψ - T)) * ensembleDiam x 0 := by
  have hlub' : IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm ψ) t n *
        hkContractionFactor (influenceSupNorm ψ)
          (distPsiMin ψ (Real.exp (∑' p : ℕ,
            Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) * configDiam x₀)) t n) c := by
    rwa [← distDiamBound_eq_exp_mul_configDiam]
  obtain ⟨γ, hγ, T, hT, h⟩ := distHK_exponential_consensus_uniform_N hpos hbdd hcont ht htn hbad
    (configDiam_nonneg x₀) hlub' hc
  exact ⟨γ, hγ, T, hT, h N hN x₀ le_rfl⟩

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

private noncomputable def witnessPsi (u : ℝ) : ℝ :=
  (max 1 |u|)⁻¹

private lemma witnessPsi_pos (u : ℝ) : 0 < witnessPsi u :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 |u|))

private lemma witnessPsi_le_one (u : ℝ) : witnessPsi u ≤ 1 :=
  inv_le_one_of_one_le₀ (le_max_left 1 |u|)

private lemma witnessPsi_eq_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1) : witnessPsi u = 1 := by
  simp [witnessPsi, max_eq_left hu]

private lemma witnessPsi_continuous : Continuous witnessPsi :=
  (continuous_const.max continuous_abs).inv₀ fun u ↦
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 |u|)).ne'

private lemma witnessPsi_isBounded : Bornology.IsBounded (Set.range witnessPsi) := by
  refine Metric.isBounded_Icc (0 : ℝ) 1 |>.subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨(witnessPsi_pos u).le, witnessPsi_le_one u⟩

private lemma witnessPsi_supNorm : influenceSupNorm witnessPsi = 1 := by
  refine le_antisymm ?_ ?_
  · rw [influenceSupNorm_def]
    refine csSup_le ⟨|witnessPsi 0|, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [abs_of_pos (witnessPsi_pos u)]
    exact witnessPsi_le_one u
  · have h0 : witnessPsi 0 = 1 := witnessPsi_eq_one_of_abs_le (by simp)
    rw [← h0]
    exact le_influenceSupNorm witnessPsi_isBounded 0

private lemma witnessPsi_antitoneOn : AntitoneOn witnessPsi (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  refine inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 |a|)) ?_
  exact max_le_max_left 1 (by rwa [abs_of_nonneg ha', abs_of_nonneg hb'])

private lemma witnessPsi_tendsto_zero : Filter.Tendsto witnessPsi Filter.atTop (nhds 0) := by
  refine Filter.Tendsto.congr' ?_ tendsto_inv_atTop_zero
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  simp [witnessPsi, abs_of_nonneg hu0, max_eq_right hu]

private noncomputable def witnessStep (m : ℕ) : ℝ :=
  if m % 2 = 0 then 1 else (1 / 10) * (1 / 2) ^ (m / 2)

private noncomputable def witnessSeq (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, witnessStep m

private lemma witnessStep_pos (m : ℕ) : 0 < witnessStep m := by
  dsimp [witnessStep]
  split_ifs <;> positivity

private lemma witnessSeq_succ_sub (m : ℕ) : witnessSeq (m + 1) - witnessSeq m = witnessStep m := by
  simp [witnessSeq, Finset.sum_range_succ]

private lemma witnessSeq_good_len (n : ℕ) : witnessSeq (2 * n + 1) - witnessSeq (2 * n) = 1 := by
  rw [witnessSeq_succ_sub]
  have hmod : (2 * n) % 2 = 0 := by omega
  simp [witnessStep, hmod]

private lemma witnessSeq_bad_len (n : ℕ) :
    witnessSeq (2 * n + 2) - witnessSeq (2 * n + 1) = (1 / 10) * (1 / 2) ^ n := by
  have heq : 2 * n + 2 = (2 * n + 1) + 1 := by omega
  rw [heq, witnessSeq_succ_sub]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [witnessStep, hmod, hdiv]

private lemma witnessSeq_isSwitching : IsSwitchingSeq witnessSeq := by
  have hmono : StrictMono witnessSeq :=
    strictMono_nat_of_lt_succ fun m ↦ by linarith [witnessStep_pos m, witnessSeq_succ_sub m]
  have heven_ge : ∀ k : ℕ, (k : ℝ) ≤ witnessSeq (2 * k) := by
    intro k
    induction k with
    | zero => simp [witnessSeq]
    | succ k ih =>
      have h1 := witnessSeq_good_len k
      have h2 := witnessSeq_bad_len k
      have hpos : (0 : ℝ) < (1 / 10) * (1 / 2) ^ k := by positivity
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx]
      push_cast
      linarith
  rw [isSwitchingSeq_iff]
  refine ⟨by simp [witnessSeq], hmono, Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge B
  refine ⟨2 * K, fun m hm ↦ ?_⟩
  exact hK.trans ((heven_ge K).trans (hmono.monotone hm))

private lemma exp_one_tenth_le : Real.exp (1 / 10) ≤ 10 / 9 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have h2 : (9 / 10 : ℝ) * Real.exp (1 / 10) ≤ 1 := by
    calc (9 / 10 : ℝ) * Real.exp (1 / 10)
      _ ≤ Real.exp (-(1 / 10)) * Real.exp (1 / 10) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma witnessSeq_bad_lt_log_two (n : ℕ) :
    witnessSeq (2 * n + 2) - witnessSeq (2 * n + 1) < Real.log 2 / influenceSupNorm witnessPsi := by
  rw [witnessSeq_bad_len, witnessPsi_supNorm, div_one]
  have hpow : ((1 / 2 : ℝ) ^ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hle : (1 / 10 : ℝ) * (1 / 2) ^ n ≤ 1 / 10 := by linarith
  have hexp_lt : Real.exp (1 / 10) < 2 := by linarith [exp_one_tenth_le]
  have hlog : (1 / 10 : ℝ) < Real.log 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 10)) hexp_lt
  linarith

private lemma witnessSeq_summable_bad :
    Summable fun p : ℕ ↦ witnessSeq (2 * p + 2) - witnessSeq (2 * p + 1) := by
  simp only [witnessSeq_bad_len]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 10)

private noncomputable def witnessX0 : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / Real.sqrt 3, 0]
  | 1 => WithLp.toLp 2 ![-1 / (2 * Real.sqrt 3), 1 / 2]
  | 2 => WithLp.toLp 2 ![-1 / (2 * Real.sqrt 3), -(1 / 2)]

private lemma witnessX0_sum_zero : (∑ j : Fin 3, witnessX0 j) = 0 := by
  rw [Fin.sum_univ_three]
  ext k
  fin_cases k
  · simp [witnessX0]
    ring
  · simp [witnessX0]

private lemma witnessX0_dist_eq_one {i j : Fin 3} (hij : i ≠ j) :
    ‖witnessX0 i - witnessX0 j‖ = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ← Real.sqrt_one]
  congr 1
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change ‖(witnessX0 0 - witnessX0 1) 0‖ ^ 2 + ‖(witnessX0 0 - witnessX0 1) 1‖ ^ 2 = 1
    simp only [witnessX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    field_simp [hne3]
    nlinarith [hsq3]
  · change ‖(witnessX0 0 - witnessX0 2) 0‖ ^ 2 + ‖(witnessX0 0 - witnessX0 2) 1‖ ^ 2 = 1
    simp only [witnessX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    field_simp [hne3]
    nlinarith [hsq3]
  · change ‖(witnessX0 1 - witnessX0 0) 0‖ ^ 2 + ‖(witnessX0 1 - witnessX0 0) 1‖ ^ 2 = 1
    simp only [witnessX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    field_simp [hne3]
    nlinarith [hsq3]
  · exact absurd rfl hij
  · change ‖(witnessX0 1 - witnessX0 2) 0‖ ^ 2 + ‖(witnessX0 1 - witnessX0 2) 1‖ ^ 2 = 1
    simp only [witnessX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num
  · change ‖(witnessX0 2 - witnessX0 0) 0‖ ^ 2 + ‖(witnessX0 2 - witnessX0 0) 1‖ ^ 2 = 1
    simp only [witnessX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    field_simp [hne3]
    nlinarith [hsq3]
  · change ‖(witnessX0 2 - witnessX0 1) 0‖ ^ 2 + ‖(witnessX0 2 - witnessX0 1) 1‖ ^ 2 = 1
    simp only [witnessX0, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num
  · exact absurd rfl hij

private lemma witnessX0_configDiam : configDiam witnessX0 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [configDiam_le_iff zero_le_one]
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · exact (witnessX0_dist_eq_one hij).le
  · have h01 : ‖witnessX0 0 - witnessX0 1‖ = 1 := witnessX0_dist_eq_one (by decide)
    rw [← h01]
    exact norm_sub_le_configDiam witnessX0 0 1

private lemma switchingWeight_ae_eq_pow {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → switchingWeight t u = (-1 : ℝ) ^ n := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b := by simp [ae_iff]
  filter_upwards [hne] with u hub hu
  rw [Set.uIoc_of_le hab] at hu
  have hu_Ioo : u ∈ Set.Ioo (t n) (t (n + 1)) := ⟨ha.trans_lt hu.1, (hu.2.lt_of_ne hub).trans_le hb⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow]
    exact switchingWeight_of_mem_good ht hu_Ioo
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    exact switchingWeight_of_mem_bad ⟨hu_Ioo.1.le, hu_Ioo.2.le⟩

private lemma intervalIntegrable_switchingWeight_sub {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    IntervalIntegrable (switchingWeight t) volume a b := by
  refine (intervalIntegrable_const (c := (-1 : ℝ) ^ n)).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [switchingWeight_ae_eq_pow ht ha hab hb] with u hu hmem
  exact (hu hmem).symm

private lemma integral_switchingWeight_sub {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    (∫ u in a..b, switchingWeight t u) = (b - a) * (-1 : ℝ) ^ n := by
  rw [intervalIntegral.integral_congr_ae (switchingWeight_ae_eq_pow ht ha hab hb),
    intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegrable_switchingWeight_zero_step {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    ∀ n : ℕ, IntervalIntegrable (switchingWeight t) volume 0 (t n)
  | 0 => by simp [ht.zero]
  | n + 1 =>
    (intervalIntegrable_switchingWeight_zero_step ht n).trans
      (intervalIntegrable_switchingWeight_sub ht le_rfl
        (ht.strictMono (Nat.lt_succ_self n)).le le_rfl)

private noncomputable def witnessInt (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, switchingWeight witnessSeq u

private lemma witnessInt_piece (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (witnessSeq n) (witnessSeq (n + 1))) :
    witnessInt s = witnessInt (witnessSeq n) + (s - witnessSeq n) * (-1 : ℝ) ^ n := by
  have ht := witnessSeq_isSwitching
  have h1 := intervalIntegrable_switchingWeight_zero_step ht n
  have h2 := intervalIntegrable_switchingWeight_sub ht le_rfl hs.1 hs.2
  dsimp [witnessInt]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    integral_switchingWeight_sub ht le_rfl hs.1 hs.2]

private lemma witnessInt_continuousOn : ContinuousOn witnessInt (Set.Ici 0) := by
  have ht := witnessSeq_isSwitching
  have hgrid : ∀ m : ℕ, ContinuousOn witnessInt (Set.Icc 0 (witnessSeq m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht.zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have hseg : ContinuousOn witnessInt (Set.Icc (witnessSeq m) (witnessSeq (m + 1))) := by
        have haff : ContinuousOn
            (fun s ↦ witnessInt (witnessSeq m) + (s - witnessSeq m) * (-1 : ℝ) ^ m)
            (Set.Icc (witnessSeq m) (witnessSeq (m + 1))) :=
          continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
        exact haff.congr fun s hs ↦ witnessInt_piece m hs
      have hunion : Set.Icc 0 (witnessSeq (m + 1)) =
          Set.Icc 0 (witnessSeq m) ∪ Set.Icc (witnessSeq m) (witnessSeq (m + 1)) :=
        (Set.Icc_union_Icc_eq_Icc (ht.nonneg m)
          (ht.strictMono (Nat.lt_succ_self m)).le).symm
      rw [hunion]
      exact ih.union_of_isClosed hseg isClosed_Icc isClosed_Icc
  intro s hs
  obtain ⟨n, _, hs_lt⟩ := ht.exists_mem_Ico_step hs
  exact (hgrid (n + 1)).continuousWithinAt ⟨hs, hs_lt.le⟩ |>.mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (Iic_mem_nhds hs_lt) |> fun h ↦ inter_mem self_mem_nhdsWithin h)

private lemma witnessInt_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ witnessInt s := by
  have ht := witnessSeq_isSwitching
  have heven : ∀ k : ℕ, 0 ≤ witnessInt (witnessSeq (2 * k)) := by
    intro k
    induction k with
    | zero => simp [witnessInt, ht.zero]
    | succ k ih =>
      have h1 := witnessInt_piece (2 * k) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
      have h2 := witnessInt_piece (2 * k + 1) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
      have hp1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hp2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, hp1, pow_one, one_mul]
      rw [hp1, witnessSeq_good_len] at h1
      rw [hp2, witnessSeq_bad_len] at h2
      have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx]
      linarith
  obtain ⟨k, hk_le, hs_lt⟩ := ht.exists_mem_Ico_even hs
  rcases le_or_gt s (witnessSeq (2 * k + 1)) with hgood | hbad
  · have h1 := witnessInt_piece (2 * k) ⟨hk_le, hgood⟩
    have hp1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hp1, mul_one] at h1
    linarith [heven k]
  · have h0 := witnessInt_piece (2 * k) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
    have h1 := witnessInt_piece (2 * k + 1) ⟨hbad.le, hs_lt.le⟩
    have hp0 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hp1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, hp0, pow_one, one_mul]
    rw [hp0, witnessSeq_good_len, mul_one] at h0
    rw [hp1] at h1
    have hbad_len := witnessSeq_bad_len k
    have hpow : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [heven k]

private noncomputable def witnessX (i : Fin 3) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-(3 / 2) * witnessInt s) • witnessX0 i

private lemma witnessX_isSolution : IsDistHKSolution witnessSeq witnessPsi witnessX0 witnessX := by
  have ht := witnessSeq_isSwitching
  rw [isDistHKSolution_def]
  intro i
  refine ⟨?_, ?_, ?_⟩
  · exact ((continuous_exp.comp_continuousOn
      (continuousOn_const.mul witnessInt_continuousOn)).smul continuousOn_const)
  · simp [witnessX, witnessInt]
  · intro n s hs
    have hs_nonneg : 0 ≤ s := (ht.nonneg n).trans hs.1.le
    have hInt_deriv : HasDerivAt witnessInt (switchingWeight witnessSeq s) s := by
      have hsw : switchingWeight witnessSeq s = (-1 : ℝ) ^ n := by
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [pow_mul, neg_one_sq, one_pow]
          exact switchingWeight_of_mem_good ht hs
        · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
          exact switchingWeight_of_mem_bad ⟨hs.1.le, hs.2.le⟩
      have haff : HasDerivAt
          (fun r ↦ witnessInt (witnessSeq n) + (r - witnessSeq n) * (-1 : ℝ) ^ n)
          ((-1 : ℝ) ^ n) s := by
        simpa using ((hasDerivAt_id s).sub_const (witnessSeq n)).mul_const ((-1 : ℝ) ^ n)
          |>.const_add (witnessInt (witnessSeq n))
      rw [hsw]
      exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
        fun r hr ↦ witnessInt_piece n ⟨hr.1.le, hr.2.le⟩)
    have hscalar_deriv : HasDerivAt (fun r ↦ Real.exp (-(3 / 2) * witnessInt r))
        (Real.exp (-(3 / 2) * witnessInt s) * (-(3 / 2) * switchingWeight witnessSeq s)) s :=
      (hInt_deriv.const_mul (-(3 / 2))).exp
    have hx_deriv : HasDerivAt (witnessX i)
        ((Real.exp (-(3 / 2) * witnessInt s) * (-(3 / 2) * switchingWeight witnessSeq s)) •
          witnessX0 i) s :=
      hscalar_deriv.smul_const (witnessX0 i)
    refine hx_deriv.congr_deriv ?_
    have hexp_le_one : Real.exp (-(3 / 2) * witnessInt s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [witnessInt_nonneg hs_nonneg])
    have hpsi_one : ∀ j : Fin 3, witnessPsi ‖witnessX i s - witnessX j s‖ = 1 := fun j ↦ by
      refine witnessPsi_eq_one_of_abs_le ?_
      rw [abs_norm]
      have hsub : witnessX i s - witnessX j s =
          Real.exp (-(3 / 2) * witnessInt s) • (witnessX0 i - witnessX0 j) := by
        simp [witnessX, smul_sub]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hd0 : ‖witnessX0 i - witnessX0 j‖ ≤ 1 :=
        (norm_sub_le_configDiam witnessX0 i j).trans witnessX0_configDiam.le
      nlinarith [Real.exp_pos (-(3 / 2) * witnessInt s)]
    have hsum_x : ∑ j ∈ Finset.univ.erase i, (witnessX j s - witnessX i s) =
        (-3 : ℝ) • witnessX i s := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ witnessX j s - witnessX i s)
        (Finset.mem_univ i)
      rw [sub_self, zero_add] at hadd
      rw [hadd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin]
      have hsum_zero : (∑ x_1 : Fin 3, witnessX x_1 s) = 0 := by
        simp only [witnessX, ← Finset.smul_sum, witnessX0_sum_zero, smul_zero]
      rw [hsum_zero, zero_sub, ← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul]
      congr 1
    rw [distHKRHS_apply]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        (switchingWeight witnessSeq s * distRate witnessPsi witnessX i j s) •
          (witnessX j s - witnessX i s) =
        (switchingWeight witnessSeq s * (1 / 2)) •
          ∑ j ∈ Finset.univ.erase i, (witnessX j s - witnessX i s) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [distRate_apply, hpsi_one j]
      congr 1
      norm_num
    rw [hcongr, hsum_x, smul_smul]
    dsimp [witnessX]
    rw [smul_smul]
    congr 1
    ring

private lemma witness_lub_lt_one :
    ∃ c : ℝ, IsLUB (Set.range fun n : ℕ ↦
      badGrowthFactor (influenceSupNorm witnessPsi) witnessSeq n *
        hkContractionFactor (influenceSupNorm witnessPsi)
          (distPsiMin witnessPsi
            (distDiamBound (influenceSupNorm witnessPsi) witnessSeq witnessX0))
          witnessSeq n) c ∧ c < 1 := by
  have ht := witnessSeq_isSwitching
  have hK1 : influenceSupNorm witnessPsi = 1 := witnessPsi_supNorm
  have hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor 1 witnessSeq p) :=
    summable_log_badGrowthFactor_of_summable_bad zero_lt_one ht witnessSeq_summable_bad
  have hbgf_bounds : ∀ p : ℕ, badGrowthFactor 1 witnessSeq p ≤ 5 / 4 ∧
      Real.log (badGrowthFactor 1 witnessSeq p) ≤ (1 / 4) * (1 / 2) ^ p := fun p ↦ by
    set δ : ℝ := (1 / 10) * (1 / 2) ^ p
    have hδ_pos : 0 < δ := by positivity
    have hpow : ((1 / 2 : ℝ) ^ p) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hδ_le : δ ≤ 1 / 10 := by dsimp [δ]; linarith
    have hexp_le : Real.exp δ ≤ 10 / 9 :=
      (Real.exp_le_exp.mpr hδ_le).trans exp_one_tenth_le
    have h1_sub : (1 - δ) * Real.exp δ ≤ 1 := by
      calc (1 - δ) * Real.exp δ
        _ ≤ Real.exp (-δ) * Real.exp δ :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-δ)])
              (Real.exp_pos δ).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_sub : Real.exp δ - 1 ≤ (10 / 9) * δ := by nlinarith
    have hden_ge : 8 / 9 ≤ 2 - Real.exp δ := by linarith
    have hden_pos : 0 < 2 - Real.exp δ := by linarith
    have hbgf_eq : badGrowthFactor 1 witnessSeq p = Real.exp δ / (2 - Real.exp δ) := by
      rw [badGrowthFactor_def, one_mul, witnessSeq_bad_len]
    have hbgf_pos : 0 < badGrowthFactor 1 witnessSeq p := by
      rw [hbgf_eq]
      exact div_pos (Real.exp_pos δ) hden_pos
    have hle_54 : badGrowthFactor 1 witnessSeq p ≤ 5 / 4 := by
      rw [hbgf_eq, div_le_iff₀ hden_pos]
      linarith
    have hsub_le : badGrowthFactor 1 witnessSeq p - 1 ≤ (5 / 2) * δ := by
      rw [hbgf_eq, sub_le_iff_le_add, div_le_iff₀ hden_pos]
      nlinarith
    refine ⟨hle_54, ?_⟩
    calc Real.log (badGrowthFactor 1 witnessSeq p)
      _ ≤ badGrowthFactor 1 witnessSeq p - 1 := Real.log_le_sub_one_of_pos hbgf_pos
      _ ≤ (5 / 2) * δ := hsub_le
      _ = (1 / 4) * (1 / 2) ^ p := by dsimp [δ]; ring
  have htsum_le : (∑' p : ℕ, Real.log (badGrowthFactor 1 witnessSeq p)) ≤ 1 / 2 := by
    have hgeo : Summable fun p : ℕ ↦ (1 / 4 : ℝ) * (1 / 2) ^ p :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)
    calc ∑' p : ℕ, Real.log (badGrowthFactor 1 witnessSeq p)
      _ ≤ ∑' p : ℕ, (1 / 4 : ℝ) * (1 / 2) ^ p :=
          hsum1.tsum_le_tsum (fun p ↦ (hbgf_bounds p).2) hgeo
      _ = (1 / 4 : ℝ) * ∑' p : ℕ, ((1 : ℝ) / 2) ^ p := tsum_mul_left
      _ = 1 / 2 := by rw [tsum_geometric_two]; norm_num
  have hexp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half_le : Real.exp (1 / 2) ≤ 2 := by
    have hprod : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2)
        _ ≤ Real.exp (-(1 / 2)) * Real.exp (1 / 2) :=
            mul_le_mul_of_nonneg_right hexp_neg_half (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hM_le : distDiamBound 1 witnessSeq witnessX0 ≤ 2 := by
    rw [distDiamBound_eq_exp_mul_configDiam, witnessX0_configDiam, mul_one]
    exact (Real.exp_le_exp.mpr htsum_le).trans hexp_half_le
  set ψ₀ := distPsiMin witnessPsi (distDiamBound 1 witnessSeq witnessX0)
  have hψ₀_ge : 1 / 2 ≤ ψ₀ := by
    dsimp only [ψ₀]
    rw [distPsiMin_def]
    refine le_csInf ⟨witnessPsi 0, 0, by simp [distDiamBound_nonneg], rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy2 : |y| ≤ 2 := hy.trans hM_le
    have hmax : max 1 |y| ≤ 2 := max_le (by norm_num) hy2
    simpa [witnessPsi] using
      inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 |y|)) hmax
  have hexp_neg_one_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) :=
          mul_le_mul hexp_neg_half hexp_neg_half (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (-1) := by
          rw [← Real.exp_add]
          norm_num
  have hexp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hprod : (2 : ℝ) * Real.exp (-1) ≤ 1 := by
      calc (2 : ℝ) * Real.exp (-1)
        _ ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hcf_le : ∀ n : ℕ, hkContractionFactor 1 ψ₀ witnessSeq n ≤ 3 / 4 := fun n ↦ by
    rw [hkContractionFactor_def, witnessSeq_good_len]
    have harg : (-1 : ℝ) * 1 = -1 := by ring
    rw [harg, div_one]
    refine max_le (by linarith) ?_
    have h1 : (1 / 4 : ℝ) ≤ ψ₀ * (1 - Real.exp (-1)) := by nlinarith
    linarith
  let f : ℕ → ℝ := fun n ↦
    badGrowthFactor (influenceSupNorm witnessPsi) witnessSeq n *
      hkContractionFactor (influenceSupNorm witnessPsi)
        (distPsiMin witnessPsi
          (distDiamBound (influenceSupNorm witnessPsi) witnessSeq witnessX0))
        witnessSeq n
  have hf_le : ∀ n : ℕ, f n ≤ 15 / 16 := fun n ↦ by
    dsimp [f]
    rw [hK1]
    have hb_pos : 0 ≤ badGrowthFactor 1 witnessSeq n :=
      (badGrowthFactor_pos zero_lt_one ht (by
        simpa [hK1] using witnessSeq_bad_lt_log_two n)).le
    have hc_pos : 0 ≤ hkContractionFactor 1 ψ₀ witnessSeq n := by
      rw [hkContractionFactor_def, witnessSeq_good_len]
      have harg : (-1 : ℝ) * 1 = -1 := by ring
      rw [harg]
      exact ( by linarith : (0 : ℝ) ≤ 1 - Real.exp (-1) ).trans (le_max_left _ _)
    calc badGrowthFactor 1 witnessSeq n * hkContractionFactor 1 ψ₀ witnessSeq n
      _ ≤ (5 / 4) * (3 / 4) :=
          mul_le_mul (hbgf_bounds n).1 (hcf_le n) hc_pos (by norm_num)
      _ = 15 / 16 := by norm_num
  have hbdd_f : BddAbove (Set.range f) := ⟨15 / 16, by rintro _ ⟨n, rfl⟩; exact hf_le n⟩
  have hne_f : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  refine ⟨sSup (Set.range f), isLUB_csSup hne_f hbdd_f, ?_⟩
  refine (csSup_le hne_f ?_).trans_lt (by norm_num : (15 / 16 : ℝ) < 1)
  rintro _ ⟨n, rfl⟩
  exact hf_le n

/-- **Intended-domain non-vacuity of the distance-dependent Hegselmann--Krause consensus theorems**:
there exist an admissible switching sequence `t`, a positive continuous bounded radially
nonincreasing influence kernel `ψ : ℝ → ℝ` decaying to `0` at `+∞` with `influenceSupNorm ψ = 1`,
a planar three-agent unit equilateral-triangle initial configuration `x₀` in `ℝ²`, a global
trajectory `x` with positive initial diameter `0 < ensembleDiam x 0`, and a contraction supremum
`c < 1` simultaneously satisfying every hypothesis (and hence the conclusions) of both
`distHK_converges_to_consensus` and `distHK_exponential_consensus`. -/
theorem distHK_main_theorems_nonvacuous :
    ∃ (t : ℕ → ℝ) (ψ : ℝ → ℝ) (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (∀ y : ℝ, 0 < ψ y) ∧
      Bornology.IsBounded (Set.range ψ) ∧
      Continuous ψ ∧
      influenceSupNorm ψ = 1 ∧
      AntitoneOn ψ (Set.Ici 0) ∧
      Filter.Tendsto ψ Filter.atTop (nhds 0) ∧
      IsSwitchingSeq t ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      Summable (fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1)) ∧
      Summable (fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) ∧
      IsLUB (Set.range fun n : ℕ ↦
        badGrowthFactor (influenceSupNorm ψ) t n *
          hkContractionFactor (influenceSupNorm ψ)
            (distPsiMin ψ (distDiamBound (influenceSupNorm ψ) t x₀)) t n) c ∧
      c < 1 ∧
      Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range n,
        Real.log (hkContractionFactor (influenceSupNorm ψ)
          (distPsiMin ψ (distDiamBound (influenceSupNorm ψ) t x₀)) t p))
        Filter.atTop Filter.atBot ∧
      IsDistHKSolution t ψ x₀ x ∧
      (∀ i j : Fin 3, i ≠ j → ‖x₀ i - x₀ j‖ = 1) ∧
      0 < ensembleDiam x 0 ∧
      ConvergesToConsensus x ∧
      (∃ γ > 0, ∃ T > 0, ∀ s ≥ 0, ensembleDiam x s ≤
        Real.exp (-γ * (s - Real.log 2 / influenceSupNorm ψ - T)) * ensembleDiam x 0) := by
  obtain ⟨c, hlub, hc⟩ := witness_lub_lt_one
  have ht := witnessSeq_isSwitching
  have hK : 0 < influenceSupNorm witnessPsi :=
    influenceSupNorm_pos witnessPsi_pos witnessPsi_isBounded
  have hsum1 : Summable fun p : ℕ ↦
      Real.log (badGrowthFactor (influenceSupNorm witnessPsi) witnessSeq p) :=
    summable_log_badGrowthFactor_of_summable_bad hK ht witnessSeq_summable_bad
  have hsum2 := tendsto_sum_log_hkContractionFactor_of_lub_lt_one hK ht
    witnessSeq_bad_lt_log_two hlub hc
  have hsol := witnessX_isSolution
  have hd0 : 0 < ensembleDiam witnessX 0 := by
    rw [distHK_ensembleDiam_zero hsol, witnessX0_configDiam]
    exact zero_lt_one
  have hN : (2 : ℕ) ≤ 3 := by decide
  have hcons := distHK_converges_to_consensus hN witnessPsi_pos witnessPsi_isBounded
    witnessPsi_continuous ht witnessSeq_bad_lt_log_two hsum1 hsum2 hsol
  obtain ⟨γ, hγ, T, hT, hexp⟩ := distHK_exponential_consensus hN witnessPsi_pos
    witnessPsi_isBounded witnessPsi_continuous ht witnessSeq_bad_lt_log_two
    witnessSeq_summable_bad hlub hc
  exact ⟨witnessSeq, witnessPsi, witnessX0, witnessX, c, witnessPsi_pos, witnessPsi_isBounded,
    witnessPsi_continuous, witnessPsi_supNorm, witnessPsi_antitoneOn, witnessPsi_tendsto_zero,
    ht, witnessSeq_bad_lt_log_two, witnessSeq_summable_bad, hsum1, hlub, hc, hsum2, hsol,
    fun _ _ hij ↦ witnessX0_dist_eq_one hij, hd0, hcons, γ, hγ, T, hT, hexp witnessX hsol⟩

end Papers.arxiv_2311_13238
