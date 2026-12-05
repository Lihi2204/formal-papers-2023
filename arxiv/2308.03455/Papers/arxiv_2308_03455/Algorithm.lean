module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Masullo, Fabio Zanolin, Josep
   Bonet Avalos, "Folding Domain Functions (FDF): a Random Variable Transformation technique for
   the non-invertible case, with applications to RDEs", arXiv:2308.03455,
   https://arxiv.org/abs/2308.03455, DOI: https://doi.org/10.1016/j.cnsns.2024.107948. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03455.RVT
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import PaperLib.NumericalAnalysis.TimeIntegration.SecantAdjoint

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation

/-!
# Folding Domain Functions: Discrete FDF Algorithm

Formalization of Section 4.2 of `arXiv:2308.03455` (standard Lean axioms):

- Step 1: Uniform grid `fdfGrid` backed by `NumericalAnalysis.uniformNode`.
- Step 2: Discrete extremum criterion `isDiscreteExtremumIndex` (`\eqref{eq-signi}`), interior local
  extremum existence (`exists_localExtr_of_isDiscreteExtremumIndex`,
  `exists_localExtr_of_fdfGrid_extremum`), and `discreteCumVar`.
- Step 3: Algorithmic active layer set `discreteIndexSet` and equivalence with `fdfIndexSet`.
- Step 4: Piecewise-linear approximation of `η = ĝ⁻¹` via
  `NumericalAnalysis.piecewiseLinearInterp`, strict monotonicity, exact affine-branch recovery
  (`piecewiseLinearInterp_eq_invFDF_of_affine`), and uniform grid convergence.
- Step 5: Exact equivalence `discreteFDFDensity_eq_fdfOutputDensity_of_eqOn` and affine-branch
  recovery `discreteFDFDensity_piecewiseLinear_eq_fdfOutputDensity` (witnessed at `k = 2` on
  `Dynamics.tentMap` in `tentMap_discreteFDFDensity_piecewiseLinear`).
-/

public section

namespace Papers.arxiv_2308_03455

open Set Finset

/-! ### Step 1: Uniform Grid Subdivision -/

/-- Uniform grid `x_i = a + i * ((b - a) / N)` on `[a, b]` for `i : Fin (N + 1)`, wrapping
`NumericalAnalysis.uniformNode`. -/
noncomputable def fdfGrid (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  NumericalAnalysis.uniformNode a b N i.val

/-- Definitional expansion of `fdfGrid`. -/
theorem fdfGrid_def (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    fdfGrid a b N i = NumericalAnalysis.uniformNode a b N i.val := by rfl

/-- Pointwise evaluation of `fdfGrid`. -/
@[simp] theorem fdfGrid_apply (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    fdfGrid a b N i = a + (i.val : ℝ) * ((b - a) / N) := by rfl

/-- The initial uniform grid node `x_0` equals `a`. -/
theorem fdfGrid_zero (a b : ℝ) (N : ℕ) : fdfGrid a b N 0 = a :=
  NumericalAnalysis.uniformNode_zero a b N

/-- For `1 ≤ N`, the final uniform grid node `x_N` equals `b`. -/
theorem fdfGrid_last {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) : fdfGrid a b N (Fin.last N) = b :=
  NumericalAnalysis.uniformNode_self a b (by omega)

/-- On a nondegenerate interval `a < b` with `1 ≤ N`, `fdfGrid a b N` is strictly increasing. -/
theorem strictMono_fdfGrid {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N) :
    StrictMono (fdfGrid a b N) :=
  NumericalAnalysis.strictMono_uniformNode hab hN

/-- For `a < b` and `1 ≤ N`, `fdfGrid a b N` is a strict interval subdivision of `[a, b]`. -/
theorem isStrictIntervalSubdivision_fdfGrid {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N) :
    Order.IsStrictIntervalSubdivision (fdfGrid a b N) a b :=
  Order.isStrictIntervalSubdivision_iff.mpr ⟨strictMono_fdfGrid hab hN, fdfGrid_zero a b N,
    fdfGrid_last hN⟩

/-- Every step of `fdfGrid a b N` has constant length `(b - a) / N`. -/
theorem fdfGrid_step (a b : ℝ) {N : ℕ} (i : Fin N) :
    fdfGrid a b N i.succ - fdfGrid a b N i.castSucc = (b - a) / N :=
  NumericalAnalysis.uniformNode_succ_sub a b N i.val

/-! ### Step 2: Discrete Extremum Criterion and Interior Extremum Existence -/

/-- Discrete extremum criterion `(g(x_i) - g(x_{i-1})) * (g(x_{i+1}) - g(x_i)) ≤ 0`. -/
def isDiscreteExtremumIndex (g : ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) : Prop :=
  (g (x i) - g (x (i - 1))) * (g (x (i + 1)) - g (x i)) ≤ 0

/-- Definitional expansion of `isDiscreteExtremumIndex`. -/
theorem isDiscreteExtremumIndex_def (g : ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) :
    isDiscreteExtremumIndex g x i =
      ((g (x i) - g (x (i - 1))) * (g (x (i + 1)) - g (x i)) ≤ 0) := by rfl

/-- Logical characterization of `isDiscreteExtremumIndex`. -/
@[simp, grind =] theorem isDiscreteExtremumIndex_iff {g : ℝ → ℝ} {x : ℕ → ℝ} {i : ℕ} :
    isDiscreteExtremumIndex g x i ↔
      (g (x i) - g (x (i - 1))) * (g (x (i + 1)) - g (x i)) ≤ 0 := by rfl

private lemma exists_localMax_Ioo {g : ℝ → ℝ} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (hg : ContinuousOn g (Icc a b)) (hga : g a ≤ g m) (hgb : g b ≤ g m) :
    ∃ c ∈ Ioo a b, IsLocalMax g c := by
  obtain ⟨c, hcIcc, hcMax⟩ := isCompact_Icc.exists_isMaxOn ⟨m, ham.le, hmb.le⟩ hg
  by_cases hIoo : c ∈ Ioo a b
  · exact ⟨c, hIoo, hcMax.isLocalMax (Icc_mem_nhds hIoo.1 hIoo.2)⟩
  · have hcm : g c ≤ g m := by
      rcases eq_or_lt_of_le hcIcc.1 with rfl | hac; · exact hga
      rcases eq_or_lt_of_le hcIcc.2 with rfl | hcb <;> [exact hgb; exact absurd ⟨hac, hcb⟩ hIoo]
    exact ⟨m, ⟨ham, hmb⟩, IsMaxOn.isLocalMax (fun _ hz ↦ (hcMax hz).trans hcm)
      (Icc_mem_nhds ham hmb)⟩

/-- Continuous `g` satisfying `isDiscreteExtremumIndex g x i` (`x_{i-1} < x_i < x_{i+1}`) attains a
local extremum in `(x_{i-1}, x_{i+1})`. -/
theorem exists_localExtr_of_isDiscreteExtremumIndex {g : ℝ → ℝ} {x : ℕ → ℝ} {i : ℕ}
    (hx1 : x (i - 1) < x i) (hx2 : x i < x (i + 1))
    (hg : ContinuousOn g (Icc (x (i - 1)) (x (i + 1)))) (hdisc : isDiscreteExtremumIndex g x i) :
    ∃ c ∈ Ioo (x (i - 1)) (x (i + 1)), IsLocalExtr g c := by
  rw [isDiscreteExtremumIndex_iff] at hdisc
  rcases mul_nonpos_iff.mp hdisc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc, hm⟩ := exists_localMax_Ioo hx1 hx2 hg (by linarith) (by linarith)
    exact ⟨c, hc, Or.inr hm⟩
  · obtain ⟨c, hc, hm⟩ := exists_localMax_Ioo hx1 hx2 hg.neg
      (neg_le_neg (by linarith)) (neg_le_neg (by linarith))
    exact ⟨c, hc, Or.inl (hm.mono fun _ h ↦ neg_le_neg_iff.mp h)⟩

/-- Uniform-grid corollary: any interior index `1 ≤ i < N` satisfying `\eqref{eq-signi}` on
`fdfGrid a b N` (`a < b`) yields a local extremum of `g` in `(x_{i-1}, x_{i+1})`. -/
theorem exists_localExtr_of_fdfGrid_extremum {g : ℝ → ℝ} {a b : ℝ} {N i : ℕ}
    (hab : a < b) (hi : 1 ≤ i) (hiN : i < N) (hg : ContinuousOn g (Icc a b))
    (hdisc : (g (fdfGrid a b N ⟨i, by omega⟩) - g (fdfGrid a b N ⟨i - 1, by omega⟩)) *
      (g (fdfGrid a b N ⟨i + 1, by omega⟩) - g (fdfGrid a b N ⟨i, by omega⟩)) ≤ 0) :
    ∃ c ∈ Ioo (fdfGrid a b N ⟨i - 1, by omega⟩) (fdfGrid a b N ⟨i + 1, by omega⟩),
      IsLocalExtr g c := by
  let x : ℕ → ℝ := fun n ↦ fdfGrid a b N ⟨min n N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hx (n : ℕ) (hn : n ≤ N) : x n = fdfGrid a b N ⟨n, Nat.lt_succ_of_le hn⟩ :=
    congrArg (fdfGrid a b N) (Fin.ext (Nat.min_eq_left hn))
  have h1 := hx (i - 1) (by omega); have h2 := hx i (by omega); have h3 := hx (i + 1) (by omega)
  have hsub := isStrictIntervalSubdivision_fdfGrid hab (by omega : 1 ≤ N)
  have hIcc : Icc (x (i - 1)) (x (i + 1)) ⊆ Icc a b := by
    rw [h1, h3]
    exact Set.Icc_subset_Icc (hsub.isIntervalSubdivision.mem_Icc ⟨i - 1, by omega⟩).1
      (hsub.isIntervalSubdivision.mem_Icc ⟨i + 1, by omega⟩).2
  rw [← h1, ← h3]
  exact exists_localExtr_of_isDiscreteExtremumIndex (x := x)
    (h1 ▸ h2 ▸ hsub.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
    (h2 ▸ h3 ▸ hsub.strictMono (Fin.lt_def.mpr (by dsimp; omega))) (hg.mono hIcc)
    (by rw [isDiscreteExtremumIndex_iff, h1, h2, h3]; exact hdisc)

/-! ### Steps 2 & 4: Discrete Cumulative Variation and Piecewise-Linear Interpolant -/

/-- Discrete cumulative variation `∑_{r < i} |g(x_{r+1}) - g(x_r)|` along `x`. -/
def discreteCumVar (g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < i.val), |g (x r.succ) - g (x r.castSucc)|

/-- Definitional expansion of `discreteCumVar`. -/
theorem discreteCumVar_def (g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    discreteCumVar g x i = ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < i.val),
      |g (x r.succ) - g (x r.castSucc)| := by rfl

/-- `discreteCumVar` agrees identically with `fdfCumVar`. -/
theorem discreteCumVar_eq_fdfCumVar (g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    discreteCumVar g x i = fdfCumVar g x i := by
  rw [discreteCumVar_def, fdfCumVar_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [fdfDelta_apply]

/-- At index `0`, `discreteCumVar` equals `0`. -/
@[simp] theorem discreteCumVar_zero (g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) :
    discreteCumVar g x 0 = 0 := by simp [discreteCumVar_def]

/-- Successive recurrence `discreteCumVar g x i.succ = discreteCumVar g x i.castSucc + |Δ_i|`. -/
theorem discreteCumVar_succ (g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin N) :
    discreteCumVar g x i.succ =
      discreteCumVar g x i.castSucc + |g (x i.succ) - g (x i.castSucc)| := by
  have hf : Finset.univ.filter (fun r : Fin N ↦ r.val < i.succ.val) =
      insert i (Finset.univ.filter (fun r : Fin N ↦ r.val < i.castSucc.val)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  rw [discreteCumVar_def, discreteCumVar_def, hf, Finset.sum_insert (by simp), add_comm]

/-- `discreteCumVar g x` is monotone in the node index. -/
theorem monotone_discreteCumVar (g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) :
    Monotone (discreteCumVar g x) := fun _ _ hij ↦ by
  rw [discreteCumVar_def, discreteCumVar_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact lt_of_lt_of_le hr (Fin.le_iff_val_le_val.mp hij)

/-- If every step increment `g(x_{r+1}) - g(x_r)` is nonzero, `discreteCumVar g x` is strictly
monotone. -/
theorem strictMono_discreteCumVar {g : ℝ → ℝ} {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hg : ∀ r : Fin N, g (x r.succ) ≠ g (x r.castSucc)) :
    StrictMono (discreteCumVar g x) := fun i j hij ↦ by
  let r0 : Fin N := ⟨i.val, by have := j.isLt; have := Fin.lt_def.mp hij; omega⟩
  refine Finset.sum_lt_sum_of_subset (fun r hr ↦ ?_)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hij⟩) (by simp [r0])
    (abs_pos.mpr (sub_ne_zero.mpr (hg r0))) (fun _ _ _ ↦ abs_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact hr.trans (Fin.lt_def.mp hij)

private noncomputable def linearSeg {N : ℕ} (u x : Fin (N + 1) → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  x i.castSucc + (t - u i.castSucc) * ((x i.succ - x i.castSucc) / (u i.succ - u i.castSucc))

private lemma piecewiseLinearInterp_eq_linearSeg {N : ℕ} {u x : Fin (N + 1) → ℝ} (hu : StrictMono u)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc (u i.castSucc) (u i.succ)) :
    NumericalAnalysis.piecewiseLinearInterp u x t = linearSeg u x i t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [NumericalAnalysis.piecewiseLinearInterp_apply_node hu x i.castSucc, linearSeg]
    ring
  · let φ : ℝ → ℝ := fun s ↦ NumericalAnalysis.piecewiseLinearInterp u x s - linearSeg u x i s
    have hcont : ContinuousOn φ (Icc (u i.castSucc) t) :=
      (NumericalAnalysis.continuous_piecewiseLinearInterp hu x).continuousOn.sub
        (continuous_const.add
          ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn
    have hderiv : ∀ c ∈ Ioo (u i.castSucc) t, HasDerivAt φ 0 c := fun c hc ↦ by
      have hcI : c ∈ Ioo (u i.castSucc) (u i.succ) := ⟨hc.1, hc.2.trans_le ht.2⟩
      have h1 := NumericalAnalysis.hasDerivAt_piecewiseLinearInterp_of_mem_Ioo hu x i hcI
      rw [smul_eq_mul, inv_mul_eq_div] at h1
      have h2 : HasDerivAt (linearSeg u x i)
          ((x i.succ - x i.castSucc) / (u i.succ - u i.castSucc)) c := by
        convert (((hasDerivAt_id c).sub_const (u i.castSucc)).mul_const
          ((x i.succ - x i.castSucc) / (u i.succ - u i.castSucc))).const_add
            (x i.castSucc) using 1
        · ext s; simp [linearSeg]
        · ring
      convert h1.sub h2 using 1
      · ring
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hlt hcont hderiv
    have hc0 : (φ t - φ (u i.castSucc)) / (t - u i.castSucc) = 0 := hslope.symm
    have hφ0 : φ (u i.castSucc) = 0 := by
      simp [φ, NumericalAnalysis.piecewiseLinearInterp_apply_node hu x i.castSucc, linearSeg]
    have hφt : φ t = 0 := by
      rwa [hφ0, sub_zero, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hlt.ne')] at hc0
    exact sub_eq_zero.mp hφt

/-- When `u` and `x` are strictly monotone and `1 ≤ N`,
`NumericalAnalysis.piecewiseLinearInterp u x` is strictly monotone on `[u 0, u (Fin.last N)]`. -/
theorem strictMonoOn_piecewiseLinearInterp {N : ℕ} {u x : Fin (N + 1) → ℝ}
    (hu : StrictMono u) (hx : StrictMono x) (hN : 1 ≤ N) :
    StrictMonoOn (NumericalAnalysis.piecewiseLinearInterp u x) (Icc (u 0) (u (Fin.last N))) := by
  have hcell : ∀ i : Fin N, StrictMonoOn (NumericalAnalysis.piecewiseLinearInterp u x)
      (Icc (u i.castSucc) (u i.succ)) := fun i t₁ h₁ t₂ h₂ h ↦ by
    rw [piecewiseLinearInterp_eq_linearSeg hu i h₁, piecewiseLinearInterp_eq_linearSeg hu i h₂]
    dsimp only [linearSeg]
    have hs := div_pos (sub_pos.mpr (hx i.castSucc_lt_succ)) (sub_pos.mpr (hu i.castSucc_lt_succ))
    linarith [mul_lt_mul_of_pos_right (sub_lt_sub_right h (u i.castSucc)) hs]
  intro t₁ ht₁ t₂ ht₂ ht
  have hsub := Order.isIntervalSubdivision_iff.mpr ⟨hu.monotone, rfl, rfl⟩
  rw [← hsub.iUnion_Icc_castSucc_succ hN, Set.mem_iUnion] at ht₁ ht₂
  obtain ⟨i, hi⟩ := ht₁; obtain ⟨j, hj⟩ := ht₂
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr hij
    have hnode := NumericalAnalysis.piecewiseLinearInterp_apply_node (E := ℝ) hu x
    have h1 := hnode i.succ ▸ (hcell i).monotoneOn hi ⟨(hu i.castSucc_lt_succ).le, le_rfl⟩ hi.2
    have h2 := hnode j.castSucc ▸ (hcell j).monotoneOn ⟨le_rfl, (hu j.castSucc_lt_succ).le⟩ hj hj.1
    by_cases ha : t₁ < u i.succ
    · exact ((hcell i hi ⟨(hu i.castSucc_lt_succ).le, le_rfl⟩ ha).trans_le
        (by rw [hnode]; exact hx.monotone hle)).trans_le h2
    · by_cases hb : i.succ < j.castSucc
      · exact (h1.trans_lt (hx hb)).trans_le h2
      · have he : i.succ = j.castSucc := le_antisymm hle (not_lt.mp hb)
        exact (h1.trans_eq (congrArg x he)).trans_lt ((hnode j.castSucc).symm ▸
          hcell j ⟨le_rfl, (hu j.castSucc_lt_succ).le⟩ hj (by linarith [hi.2, congrArg u he]))
  · exact hcell i hi hj ht
  · linarith [hj.2, hu.monotone (Fin.le_iff_val_le_val.mpr hji : j.succ ≤ i.castSucc), hi.1]

/-- On each open cell `(u_i, u_{i+1})`, `NumericalAnalysis.piecewiseLinearInterp u x` has
derivative `(x_{i+1} - x_i) / (u_{i+1} - u_i)`. -/
theorem hasDerivAt_piecewiseLinearInterp {N : ℕ} {u x : Fin (N + 1) → ℝ}
    (hu : StrictMono u) (i : Fin N) {t : ℝ} (ht : t ∈ Ioo (u i.castSucc) (u i.succ)) :
    HasDerivAt (NumericalAnalysis.piecewiseLinearInterp u x)
      ((x i.succ - x i.castSucc) / (u i.succ - u i.castSucc)) t := by
  have h := NumericalAnalysis.hasDerivAt_piecewiseLinearInterp_of_mem_Ioo hu x i ht
  rwa [smul_eq_mul, inv_mul_eq_div] at h

private lemma exists_mem_Icc_cell {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : StrictMono u) (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Icc (u 0) (u (Fin.last N))) :
    ∃ j : Fin N, t ∈ Icc (u j.castSucc) (u j.succ) := by
  have hsub := Order.isIntervalSubdivision_iff.mpr ⟨hu.monotone, rfl, rfl⟩
  rw [← hsub.iUnion_Icc_castSucc_succ hN, Set.mem_iUnion] at ht
  exact ht

private lemma unfoldFDF_eq_interp {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hnodes : StrictMono nodes) (hk : 1 ≤ k)
    (hg_aff : ∀ j : Fin k, ∃ m c : ℝ,
      ∀ x ∈ Icc (nodes j.castSucc) (nodes j.succ), g x = m * x + c)
    {x : ℝ} (hx : x ∈ Icc (nodes 0) (nodes (Fin.last k))) :
    unfoldFDF g nodes x =
      NumericalAnalysis.piecewiseLinearInterp nodes (fdfCumVar g nodes) x := by
  classical
  have hsub := Order.isIntervalSubdivision_iff.mpr ⟨hnodes.monotone, rfl, rfl⟩
  obtain ⟨j, hj, -⟩ := existsUnique_mem_fdfCell hsub hk hx
  have hxIcc := fdfCell_subset_Icc j hj
  rw [unfoldFDF_def, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun r _ hrj ↦
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Set.disjoint_right.mp
      (pairwiseDisjoint_fdfCell hnodes.monotone (Set.mem_univ r) (Set.mem_univ j) hrj) hj)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  obtain ⟨m, c, hm⟩ := hg_aff j
  have h_dx := sub_pos.mpr (hnodes j.castSucc_lt_succ); have hle := (hnodes j.castSucc_lt_succ).le
  have habs {y} (hy : nodes j.castSucc ≤ y) (hmy : g y = m * y + c) :
      |g y - g (nodes j.castSucc)| = |m| * (y - nodes j.castSucc) := by
    rw [hmy, hm _ ⟨le_rfl, hle⟩,
      show m * y + c - (m * nodes j.castSucc + c) = m * (y - nodes j.castSucc) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hy)]
  rw [piecewiseLinearInterp_eq_linearSeg hnodes j hxIcc, linearSeg,
    ← discreteCumVar_eq_fdfCumVar, ← discreteCumVar_eq_fdfCumVar, discreteCumVar_succ,
    add_sub_cancel_left, habs hxIcc.1 (hm x hxIcc), habs hle (hm _ ⟨hle, le_rfl⟩)]
  have hne := h_dx.ne'; field_simp

private lemma strictMono_fdfCumVar {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hg_ne : ∀ j : Fin k, fdfDelta g nodes j ≠ 0) : StrictMono (fdfCumVar g nodes) := by
  rw [show fdfCumVar g nodes = discreteCumVar g nodes from
    funext fun i ↦ (discreteCumVar_eq_fdfCumVar g nodes i).symm]
  exact strictMono_discreteCumVar fun r ↦ sub_ne_zero.mp (fdfDelta_apply g nodes r ▸ hg_ne r)

private lemma interp_cell_mem {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} (hk : 1 ≤ k)
    (hnodes : StrictMono nodes) (hg_ne : ∀ j : Fin k, fdfDelta g nodes j ≠ 0)
    {t : ℝ} (ht : t ∈ Icc 0 (fdfTotalVar g nodes)) :
    ∃ j : Fin k, t ∈ Icc (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ) ∧
      NumericalAnalysis.piecewiseLinearInterp (fdfCumVar g nodes) nodes t ∈
        Icc (nodes 0) (nodes (Fin.last k)) ∧
      NumericalAnalysis.piecewiseLinearInterp (fdfCumVar g nodes) nodes t ∈
        Icc (nodes j.castSucc) (nodes j.succ) := by
  let u := fdfCumVar g nodes; have hu := strictMono_fdfCumVar hg_ne
  obtain ⟨j, htIcc⟩ := exists_mem_Icc_cell hu hk
    (by simpa [u, fdfCumVar_zero, fdfCumVar_last] using ht)
  have hdu := sub_pos.mpr (hu j.castSucc_lt_succ)
  have hs := div_nonneg (sub_pos.mpr (hnodes j.castSucc_lt_succ)).le hdu.le
  have h_le := (mul_le_mul_of_nonneg_right (sub_le_sub_right htIcc.2 (u j.castSucc)) hs).trans_eq
    (mul_div_cancel₀ _ hdu.ne')
  have hy : NumericalAnalysis.piecewiseLinearInterp u nodes t ∈
      Icc (nodes j.castSucc) (nodes j.succ) := by
    rw [piecewiseLinearInterp_eq_linearSeg hu j htIcc]; dsimp only [linearSeg]
    exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr htIcc.1) hs], by linarith⟩
  exact ⟨j, htIcc, Icc_subset_Icc (hnodes.monotone (Fin.zero_le _))
    (hnodes.monotone (Fin.le_last _)) hy, hy⟩

/-- Right-inverse property of `NumericalAnalysis.piecewiseLinearInterp (fdfCumVar g nodes) nodes`
for `unfoldFDF` on affine-branch `g`. -/
theorem unfoldFDF_piecewiseLinearInterp_of_affine {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hk : 1 ≤ k) (hnodes : StrictMono nodes) (hg_ne : ∀ j : Fin k, fdfDelta g nodes j ≠ 0)
    (hg_aff : ∀ j : Fin k, ∃ m c : ℝ,
      ∀ x ∈ Icc (nodes j.castSucc) (nodes j.succ), g x = m * x + c)
    {t : ℝ} (ht : t ∈ Icc 0 (fdfTotalVar g nodes)) :
    unfoldFDF g nodes
      (NumericalAnalysis.piecewiseLinearInterp (fdfCumVar g nodes) nodes t) = t := by
  obtain ⟨j, ht_cell, hy_Icc, hy_cell⟩ := interp_cell_mem hk hnodes hg_ne ht
  rw [unfoldFDF_eq_interp hnodes hk hg_aff hy_Icc,
    piecewiseLinearInterp_eq_linearSeg hnodes j hy_cell,
    piecewiseLinearInterp_eq_linearSeg (strictMono_fdfCumVar hg_ne) j ht_cell, linearSeg, linearSeg]
  have hdu0 := (sub_pos.mpr (strictMono_fdfCumVar hg_ne j.castSucc_lt_succ)).ne'
  have hdn0 := (sub_pos.mpr (hnodes j.castSucc_lt_succ)).ne'; field_simp; ring

/-- Agreement of `NumericalAnalysis.piecewiseLinearInterp (fdfCumVar g nodes) nodes` with
`invFDF g nodes` on `[0, fdfTotalVar g nodes]` when `g` is affine on each cell with nonzero
increments. -/
theorem piecewiseLinearInterp_eq_invFDF_of_affine {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ}
    (hk : 1 ≤ k) (hnodes : StrictMono nodes) (hg_ne : ∀ j : Fin k, fdfDelta g nodes j ≠ 0)
    (hg_aff : ∀ j : Fin k, ∃ m c : ℝ,
      ∀ x ∈ Icc (nodes j.castSucc) (nodes j.succ), g x = m * x + c)
    {t : ℝ} (ht : t ∈ Icc 0 (fdfTotalVar g nodes)) :
    NumericalAnalysis.piecewiseLinearInterp (fdfCumVar g nodes) nodes t = invFDF g nodes t := by
  have hinj : InjOn (unfoldFDF g nodes) (Icc (nodes 0) (nodes (Fin.last k))) :=
    StrictMonoOn.injOn fun x₁ hx₁ x₂ hx₂ hlt ↦ by
      rw [unfoldFDF_eq_interp hnodes hk hg_aff hx₁, unfoldFDF_eq_interp hnodes hk hg_aff hx₂]
      exact strictMonoOn_piecewiseLinearInterp hnodes (strictMono_fdfCumVar hg_ne) hk hx₁ hx₂ hlt
  obtain ⟨_, _, hy_Icc, _⟩ := interp_cell_mem hk hnodes hg_ne ht
  have h_unf := unfoldFDF_piecewiseLinearInterp_of_affine hk hnodes hg_ne hg_aff ht
  have hex : ∃ a ∈ Icc (nodes 0) (nodes (Fin.last k)), unfoldFDF g nodes a = t := ⟨_, hy_Icc, h_unf⟩
  rw [invFDF_def]
  exact hinj hy_Icc (Function.invFunOn_mem hex) (h_unf.trans (Function.invFunOn_eq hex).symm)

/-- For a folding domain function `g` on `[a, b]` and `1 ≤ N`, the unfolded values
`i ↦ unfoldFDF g nodes (fdfGrid a b N i)` are strictly increasing. -/
theorem strictMono_unfoldFDF_fdfGrid {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}
    (hg : IsFoldingDomainFunction g a b nodes) {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (fun i : Fin (N + 1) ↦ unfoldFDF g nodes (fdfGrid a b N i)) := by
  have hsub := isStrictIntervalSubdivision_fdfGrid hg.lt hN
  intro i j hij
  exact strictMonoOn_unfoldFDF hg (hsub.isIntervalSubdivision.mem_Icc i)
    (hsub.isIntervalSubdivision.mem_Icc j) (hsub.strictMono hij)

/-- Step 4 grid interpolant of `η = ĝ⁻¹` through `(ĝ(x_i), x_i)` agrees with `fdfGrid` at each
grid point `ĝ(x_i)`. -/
theorem piecewiseLinearInterp_fdfGrid_apply_node {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (N + 1)) :
    NumericalAnalysis.piecewiseLinearInterp
        (fun r : Fin (N + 1) ↦ unfoldFDF g nodes (fdfGrid a b N r)) (fdfGrid a b N)
        (unfoldFDF g nodes (fdfGrid a b N i)) =
      fdfGrid a b N i :=
  NumericalAnalysis.piecewiseLinearInterp_apply_node
    (strictMono_unfoldFDF_fdfGrid hg hN) (fdfGrid a b N) i

/-- Step 4 grid interpolant of `η = ĝ⁻¹` is strictly increasing on `[0, S_Λ]`. -/
theorem strictMonoOn_piecewiseLinearInterp_fdfGrid {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn
      (NumericalAnalysis.piecewiseLinearInterp
        (fun r : Fin (N + 1) ↦ unfoldFDF g nodes (fdfGrid a b N r)) (fdfGrid a b N))
      (Icc 0 (fdfTotalVar g nodes)) := by
  have hu := strictMono_unfoldFDF_fdfGrid hg hN
  have h0 : unfoldFDF g nodes (fdfGrid a b N 0) = 0 := by
    rw [fdfGrid_zero, unfoldFDF_apply_zero hg]
  have hlast : unfoldFDF g nodes (fdfGrid a b N (Fin.last N)) = fdfTotalVar g nodes := by
    rw [fdfGrid_last hN, unfoldFDF_apply_last hg]
  rw [← h0, ← hlast]
  exact strictMonoOn_piecewiseLinearInterp hu (strictMono_fdfGrid hg.lt hN) hN

/-- Step 4 uniform convergence bound: for any folding domain function `g` on `[a, b]`, the
piecewise-linear interpolant through `(ĝ(x_i), x_i)` approximates `η = invFDF g nodes` uniformly on
`[0, S_Λ]` with error at most `(b - a) / N`. -/
theorem abs_piecewiseLinearInterp_fdfGrid_sub_invFDF_le {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : u ∈ Icc 0 (fdfTotalVar g nodes)) :
    |NumericalAnalysis.piecewiseLinearInterp
        (fun r : Fin (N + 1) ↦ unfoldFDF g nodes (fdfGrid a b N r)) (fdfGrid a b N) u -
        invFDF g nodes u| ≤
      (b - a) / N := by
  let uGrid : Fin (N + 1) → ℝ := fun r ↦ unfoldFDF g nodes (fdfGrid a b N r)
  let ηGrid := NumericalAnalysis.piecewiseLinearInterp uGrid (fdfGrid a b N)
  have hu_mono := strictMono_unfoldFDF_fdfGrid hg hN
  have h0 : uGrid 0 = 0 := by dsimp only [uGrid]; rw [fdfGrid_zero, unfoldFDF_apply_zero hg]
  have hlast : uGrid (Fin.last N) = fdfTotalVar g nodes := by
    dsimp only [uGrid]; rw [fdfGrid_last hN, unfoldFDF_apply_last hg]
  have hsubU : Order.IsIntervalSubdivision uGrid 0 (fdfTotalVar g nodes) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hu_mono.monotone, h0, hlast⟩
  have hsubX := (isStrictIntervalSubdivision_fdfGrid hg.lt hN).isIntervalSubdivision
  rw [← hsubU.iUnion_Icc_castSucc_succ hN, mem_iUnion] at hu
  obtain ⟨i, hi⟩ := hu
  have hcell_sub : Icc (uGrid i.castSucc) (uGrid i.succ) ⊆ Icc 0 (fdfTotalVar g nodes) :=
    Icc_subset_Icc (hsubU.mem_Icc i.castSucc).1 (hsubU.mem_Icc i.succ).2
  have hi0 := hcell_sub ⟨le_rfl, (hu_mono i.castSucc_lt_succ).le⟩
  have hi1 := hcell_sub ⟨(hu_mono i.castSucc_lt_succ).le, le_rfl⟩
  have hη_mono := (strictMonoOn_piecewiseLinearInterp_fdfGrid hg hN).monotoneOn
  have hη_lo : fdfGrid a b N i.castSucc ≤ ηGrid u := by
    rw [← piecewiseLinearInterp_fdfGrid_apply_node hg hN i.castSucc]
    exact hη_mono hi0 (hcell_sub hi) hi.1
  have hη_hi : ηGrid u ≤ fdfGrid a b N i.succ := by
    rw [← piecewiseLinearInterp_fdfGrid_apply_node hg hN i.succ]
    exact hη_mono (hcell_sub hi) hi1 hi.2
  have hinv_mono := (strictMonoOn_invFDF hg).monotoneOn
  have hinv_eq (r : Fin (N + 1)) : invFDF g nodes (uGrid r) = fdfGrid a b N r :=
    invFDF_unfoldFDF hg (hsubX.mem_Icc r)
  have hinv_lo : fdfGrid a b N i.castSucc ≤ invFDF g nodes u := by
    rw [← hinv_eq i.castSucc]
    exact hinv_mono hi0 (hcell_sub hi) hi.1
  have hinv_hi : invFDF g nodes u ≤ fdfGrid a b N i.succ := by
    rw [← hinv_eq i.succ]
    exact hinv_mono (hcell_sub hi) hi1 hi.2
  have hstep := fdfGrid_step a b i
  rw [abs_le]
  constructor <;> linarith

/-! ### Steps 3 & 5: Discrete Index Set and Discrete FDF Density Estimator -/

/-- Algorithmic active layer index set `I(y)` via `(y - g(α_j)) * sign(λ_j) ∈ (0, |λ_j|)`. -/
noncomputable def discreteIndexSet (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun j : Fin k ↦ 0 < (y - g (nodes j.castSucc)) *
    Real.sign (fdfDelta g nodes j) ∧ (y - g (nodes j.castSucc)) *
      Real.sign (fdfDelta g nodes j) < |fdfDelta g nodes j|)

/-- Definitional expansion of `discreteIndexSet`. -/
theorem discreteIndexSet_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (y : ℝ) :
    discreteIndexSet g nodes y = by
      classical
      exact Finset.univ.filter (fun j : Fin k ↦ 0 < (y - g (nodes j.castSucc)) *
        Real.sign (fdfDelta g nodes j) ∧ (y - g (nodes j.castSucc)) *
          Real.sign (fdfDelta g nodes j) < |fdfDelta g nodes j|) := by rfl

/-- Membership characterization for `discreteIndexSet`. -/
@[simp] theorem mem_discreteIndexSet_iff {g : ℝ → ℝ} {k : ℕ} {nodes : Fin (k + 1) → ℝ} {y : ℝ}
    {j : Fin k} : j ∈ discreteIndexSet g nodes y ↔ 0 < (y - g (nodes j.castSucc)) *
      Real.sign (fdfDelta g nodes j) ∧ (y - g (nodes j.castSucc)) *
        Real.sign (fdfDelta g nodes j) < |fdfDelta g nodes j| := by
  classical
  simp only [discreteIndexSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Step 3 equivalence: for a folding domain function `g` and every non-critical `y ∉ B`, the
algorithmic index set `discreteIndexSet g nodes y` equals `fdfIndexSet g nodes y`. -/
theorem discreteIndexSet_eq_fdfIndexSet {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}
    (hg : IsFoldingDomainFunction g a b nodes) {y : ℝ}
    (hy : y ∉ (critValFinset g nodes : Set ℝ)) :
    discreteIndexSet g nodes y = fdfIndexSet g nodes y := by
  ext j
  rw [mem_discreteIndexSet_iff, hg.mem_fdfIndexSet_iff_sign hy]

/-- Discrete FDF density estimator `∑_{j ∈ I(y)} μ_X(η_approx(u_j(y))) * η'_approx(u_j(y))`. -/
noncomputable def discreteFDFDensity (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (μX : ℝ → ℝ) (ηApprox ηDerivApprox : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ j ∈ discreteIndexSet g nodes y,
    μX (ηApprox (fdfLayerCoord g nodes j y)) * ηDerivApprox (fdfLayerCoord g nodes j y)

/-- Definitional expansion of `discreteFDFDensity`. -/
theorem discreteFDFDensity_def (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) (μX : ℝ → ℝ)
    (ηApprox ηDerivApprox : ℝ → ℝ) (y : ℝ) :
    discreteFDFDensity g nodes μX ηApprox ηDerivApprox y = ∑ j ∈ discreteIndexSet g nodes y,
      μX (ηApprox (fdfLayerCoord g nodes j y)) * ηDerivApprox (fdfLayerCoord g nodes j y) := by rfl

/-- Pointwise evaluation of `discreteFDFDensity`. -/
@[simp] theorem discreteFDFDensity_apply (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (μX : ℝ → ℝ) (ηApprox ηDerivApprox : ℝ → ℝ) (y : ℝ) :
    discreteFDFDensity g nodes μX ηApprox ηDerivApprox y = ∑ j ∈ discreteIndexSet g nodes y,
      μX (ηApprox (fdfLayerCoord g nodes j y)) * ηDerivApprox (fdfLayerCoord g nodes j y) := by rfl

/-- Step 5 congruence: when `ηApprox` and `ηDerivApprox` agree with `invFDF g nodes` and
`deriv (invFDF g nodes)` on each open unfolded cell `(m_j, m_{j+1})`, `discreteFDFDensity` agrees
with `fdfOutputDensity` on `[g_min, g_max] \ B`. -/
theorem discreteFDFDensity_eq_fdfOutputDensity_of_eqOn {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) (μX : ℝ → ℝ)
    {ηApprox ηDerivApprox : ℝ → ℝ}
    (hη : ∀ j : Fin k, EqOn ηApprox (invFDF g nodes)
      (Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)))
    (hd : ∀ j : Fin k, EqOn ηDerivApprox (deriv (invFDF g nodes))
      (Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)))
    {y : ℝ}
    (hy : y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)) :
    discreteFDFDensity g nodes μX ηApprox ηDerivApprox y = fdfOutputDensity g nodes μX y := by
  rw [discreteFDFDensity_apply, discreteIndexSet_eq_fdfIndexSet hg hy.2, fdfOutputDensity_of_mem hy]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hu := hg.fdfLayerCoord_mem_Ioo_cumVar hy.2 hj
  rw [hη j hu, hd j hu, fdfBranchInv_apply]

/-- Step 5 exact identity using `invFDF` and the analytic inverse-derivative formula
`u ↦ (|deriv g (invFDF g nodes u)|)⁻¹`. -/
theorem discreteFDFDensity_analytic_eq_fdfOutputDensity {g : ℝ → ℝ} {k : ℕ} {a b : ℝ}
    {nodes : Fin (k + 1) → ℝ} (hg : IsFoldingDomainFunction g a b nodes) (μX : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)) :
    discreteFDFDensity g nodes μX (invFDF g nodes)
        (fun u ↦ (|deriv g (invFDF g nodes u)|)⁻¹) y =
      fdfOutputDensity g nodes μX y :=
  discreteFDFDensity_eq_fdfOutputDensity_of_eqOn hg μX (fun _ _ _ ↦ rfl)
    (fun _ _ hu ↦ (deriv_invFDF hg hu).symm) hy

private lemma affine_cell_strictMono_or_strictAnti {g : ℝ → ℝ} {k : ℕ}
    {nodes : Fin (k + 1) → ℝ} (hnodes : StrictMono nodes)
    (hg_ne : ∀ j : Fin k, fdfDelta g nodes j ≠ 0)
    (hg_aff : ∀ j : Fin k, ∃ m c : ℝ,
      ∀ x ∈ Icc (nodes j.castSucc) (nodes j.succ), g x = m * x + c)
    (j : Fin k) :
    StrictMonoOn g (Icc (nodes j.castSucc) (nodes j.succ)) ∨
      StrictAntiOn g (Icc (nodes j.castSucc) (nodes j.succ)) := by
  obtain ⟨m, c, hm⟩ := hg_aff j
  have hlt := hnodes j.castSucc_lt_succ
  have hdelta : fdfDelta g nodes j = m * (nodes j.succ - nodes j.castSucc) := by
    rw [fdfDelta_apply, hm _ ⟨hlt.le, le_rfl⟩, hm _ ⟨le_rfl, hlt.le⟩]
    ring
  have hm_ne : m ≠ 0 := fun hm0 ↦ hg_ne j (by rw [hdelta, hm0, zero_mul])
  rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
  · right; intro x hx y hy hxy; rw [hm x hx, hm y hy]; nlinarith
  · left; intro x hx y hy hxy; rw [hm x hx, hm y hy]; nlinarith

private lemma discreteIndexSet_eq_fdfIndexSet_of_affine {g : ℝ → ℝ} {k : ℕ}
    {nodes : Fin (k + 1) → ℝ} (hnodes : StrictMono nodes)
    (hg_ne : ∀ j : Fin k, fdfDelta g nodes j ≠ 0)
    (hg_aff : ∀ j : Fin k, ∃ m c : ℝ,
      ∀ x ∈ Icc (nodes j.castSucc) (nodes j.succ), g x = m * x + c)
    {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) :
    discreteIndexSet g nodes y = fdfIndexSet g nodes y := by
  ext j
  rw [mem_discreteIndexSet_iff, mem_fdfIndexSet_iff_exists]
  have hlt := hnodes j.castSucc_lt_succ
  have hbetween :
      (0 < (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) ∧
        (y - g (nodes j.castSucc)) * Real.sign (fdfDelta g nodes j) < |fdfDelta g nodes j|) ↔
      (min (g (nodes j.castSucc)) (g (nodes j.succ)) < y ∧
        y < max (g (nodes j.castSucc)) (g (nodes j.succ))) := by
    rcases lt_or_gt_of_ne (hg_ne j) with hn | hp
    · have hglt : g (nodes j.succ) < g (nodes j.castSucc) := by
        rw [fdfDelta_apply] at hn; linarith
      rw [min_eq_right hglt.le, max_eq_left hglt.le, Real.sign_of_neg hn, abs_of_neg hn,
        fdfDelta_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · have hglt : g (nodes j.castSucc) < g (nodes j.succ) := by
        rw [fdfDelta_apply] at hp; linarith
      rw [min_eq_left hglt.le, max_eq_right hglt.le, Real.sign_of_pos hp, abs_of_pos hp,
        fdfDelta_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hbetween]
  constructor
  · rintro ⟨hlo, hhi⟩
    obtain ⟨m, c, hm⟩ := hg_aff j
    have hcont : ContinuousOn g (Icc (nodes j.castSucc) (nodes j.succ)) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn.congr hm
    have hex : ∃ x ∈ Icc (nodes j.castSucc) (nodes j.succ), g x = y := by
      rcases le_total (g (nodes j.castSucc)) (g (nodes j.succ)) with hle | hle
      · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
        exact intermediate_value_Icc hlt.le hcont ⟨hlo.le, hhi.le⟩
      · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
        exact intermediate_value_Icc' hlt.le hcont ⟨hlo.le, hhi.le⟩
    obtain ⟨x, hxI, rfl⟩ := hex
    have ho : x ∈ Ioo (nodes j.castSucc) (nodes j.succ) :=
      ⟨lt_of_le_of_ne hxI.1 fun h ↦ hy (Finset.mem_coe.mpr (mem_critValFinset_iff.mpr
        ⟨j.castSucc, congrArg g h⟩)),
       lt_of_le_of_ne hxI.2 fun h ↦ hy (Finset.mem_coe.mpr (mem_critValFinset_iff.mpr
        ⟨j.succ, congrArg g h.symm⟩))⟩
    exact ⟨x, Ioo_subset_fdfCell nodes j ho, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxI := fdfCell_subset_Icc j hx
    have ho : x ∈ Ioo (nodes j.castSucc) (nodes j.succ) :=
      ⟨lt_of_le_of_ne hxI.1 fun h ↦ hy (Finset.mem_coe.mpr (mem_critValFinset_iff.mpr
        ⟨j.castSucc, congrArg g h⟩)),
       lt_of_le_of_ne hxI.2 fun h ↦ hy (Finset.mem_coe.mpr (mem_critValFinset_iff.mpr
        ⟨j.succ, congrArg g h.symm⟩))⟩
    rcases affine_cell_strictMono_or_strictAnti hnodes hg_ne hg_aff j with hmo | han
    · have h1 := hmo ⟨le_rfl, hlt.le⟩ hxI ho.1
      have h2 := hmo hxI ⟨hlt.le, le_rfl⟩ ho.2
      rw [min_eq_left (h1.trans h2).le, max_eq_right (h1.trans h2).le]
      exact ⟨h1, h2⟩
    · have h1 := han ⟨le_rfl, hlt.le⟩ hxI ho.1
      have h2 := han hxI ⟨hlt.le, le_rfl⟩ ho.2
      rw [min_eq_right (h2.trans h1).le, max_eq_left (h2.trans h1).le]
      exact ⟨h2, h1⟩

/-- Step 5 exact recovery for piecewise-affine `g` (`k ≥ 1`, strictly increasing `nodes`, nonzero
branch increments `λ_j`): running the piecewise-linear interpolant
`η_approx = NumericalAnalysis.piecewiseLinearInterp (fdfCumVar g nodes) nodes` and its derivative
reproduces `fdfOutputDensity g nodes μX y` identically on `[g_min, g_max] \ B`. -/
theorem discreteFDFDensity_piecewiseLinear_eq_fdfOutputDensity {g : ℝ → ℝ} {k : ℕ}
    {nodes : Fin (k + 1) → ℝ} (hk : 1 ≤ k) (hnodes : StrictMono nodes)
    (hg_ne : ∀ j : Fin k, fdfDelta g nodes j ≠ 0) (μX : ℝ → ℝ)
    (hg_aff : ∀ j : Fin k, ∃ m c : ℝ,
      ∀ x ∈ Icc (nodes j.castSucc) (nodes j.succ), g x = m * x + c)
    {y : ℝ}
    (hy : y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)) :
    let ηApprox := NumericalAnalysis.piecewiseLinearInterp (fdfCumVar g nodes) nodes
    discreteFDFDensity g nodes μX ηApprox (deriv ηApprox) y = fdfOutputDensity g nodes μX y := by
  intro ηApprox
  rw [discreteFDFDensity_apply,
    discreteIndexSet_eq_fdfIndexSet_of_affine hnodes hg_ne hg_aff hy.2, fdfOutputDensity_of_mem hy]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdisc : j ∈ discreteIndexSet g nodes y :=
    (discreteIndexSet_eq_fdfIndexSet_of_affine hnodes hg_ne hg_aff hy.2).symm ▸ hj
  obtain ⟨h1, h2⟩ := mem_discreteIndexSet_iff.mp hdisc
  have hu : fdfLayerCoord g nodes j y ∈
      Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ) := by
    rw [fdfLayerCoord_apply, fdfCumVar_succ]
    exact ⟨by linarith, by linarith⟩
  have hcum := strictMono_fdfCumVar hg_ne
  have hsubIcc : Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ) ⊆
      Icc 0 (fdfTotalVar g nodes) := fun v hv ↦ by
    have h0 : (0 : ℝ) ≤ fdfCumVar g nodes j.castSucc :=
      fdfCumVar_zero g nodes ▸ hcum.monotone (Fin.zero_le _)
    have h1' : fdfCumVar g nodes j.succ ≤ fdfTotalVar g nodes :=
      fdfCumVar_last g nodes ▸ hcum.monotone (Fin.le_last _)
    exact ⟨h0.trans hv.1.le, hv.2.le.trans h1'⟩
  have h_eq : ηApprox (fdfLayerCoord g nodes j y) = invFDF g nodes (fdfLayerCoord g nodes j y) :=
    piecewiseLinearInterp_eq_invFDF_of_affine hk hnodes hg_ne hg_aff (hsubIcc hu)
  have hev : ηApprox =ᶠ[nhds (fdfLayerCoord g nodes j y)] invFDF g nodes := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact piecewiseLinearInterp_eq_invFDF_of_affine hk hnodes hg_ne hg_aff (hsubIcc hv)
  rw [h_eq, hev.deriv_eq, fdfBranchInv_apply]

/-- Non-vacuity witness at `k = 2` for `discreteFDFDensity_piecewiseLinear_eq_fdfOutputDensity`
using the canonical folded piecewise-affine tent map `Dynamics.tentMap` on `[0, 1]`. -/
theorem tentMap_discreteFDFDensity_piecewiseLinear (μX : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    let nodes : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let ηApprox :=
      NumericalAnalysis.piecewiseLinearInterp (fdfCumVar Dynamics.tentMap nodes) nodes
    discreteFDFDensity Dynamics.tentMap nodes μX ηApprox (deriv ηApprox) y =
        fdfOutputDensity Dynamics.tentMap nodes μX y ∧
      discreteIndexSet Dynamics.tentMap nodes y = Finset.univ := by
  intro nodes ηApprox
  have hnodes : StrictMono nodes :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [nodes]
  have h0 : Dynamics.tentMap (nodes 0) = 0 := by
    change Dynamics.tentMap 0 = 0
    rw [Dynamics.tentMap_of_le_half (by norm_num)]; norm_num
  have h1 : Dynamics.tentMap (nodes 1) = 1 := by
    change Dynamics.tentMap (1 / 2) = 1
    rw [Dynamics.tentMap_of_le_half le_rfl]; norm_num
  have h2 : Dynamics.tentMap (nodes 2) = 0 := by
    change Dynamics.tentMap 1 = 0
    rw [Dynamics.tentMap_of_half_le (by norm_num)]; norm_num
  have hg_ne : ∀ j : Fin 2, fdfDelta Dynamics.tentMap nodes j ≠ 0 := by
    intro j
    fin_cases j
    · rw [fdfDelta_apply]; change Dynamics.tentMap (nodes 1) - Dynamics.tentMap (nodes 0) ≠ 0
      rw [h0, h1]; norm_num
    · rw [fdfDelta_apply]; change Dynamics.tentMap (nodes 2) - Dynamics.tentMap (nodes 1) ≠ 0
      rw [h1, h2]; norm_num
  have hg_aff : ∀ j : Fin 2, ∃ m c : ℝ,
      ∀ x ∈ Icc (nodes j.castSucc) (nodes j.succ), Dynamics.tentMap x = m * x + c := by
    intro j; fin_cases j
    · refine ⟨2, 0, fun x hx ↦ ?_⟩
      dsimp [nodes] at hx
      rw [Dynamics.tentMap_of_le_half hx.2]; ring
    · refine ⟨-2, 2, fun x hx ↦ ?_⟩
      dsimp [nodes] at hx
      rw [Dynamics.tentMap_of_half_le hx.1]; ring
  have hcrit : critValFinset Dynamics.tentMap nodes = ({0, 1} : Finset ℝ) := by
    ext v
    simp only [mem_critValFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> [exact Or.inl h0; exact Or.inr h1; exact Or.inl h2]
    · rintro (rfl | rfl)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  have hmin : critValMin Dynamics.tentMap nodes = 0 := by
    rw [critValMin_def]
    refine le_antisymm (Finset.min'_le _ 0 (by rw [hcrit]; simp)) ?_
    refine Finset.le_min' _ _ 0 fun v hv ↦ ?_
    rw [hcrit] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rfl
    · rw [Finset.mem_singleton.mp hv]; norm_num
  have hmax : critValMax Dynamics.tentMap nodes = 1 := by
    rw [critValMax_def]
    refine le_antisymm ?_ (Finset.le_max' _ 1 (by rw [hcrit]; simp))
    refine Finset.max'_le _ _ 1 fun v hv ↦ ?_
    rw [hcrit] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · norm_num
    · rw [Finset.mem_singleton.mp hv]
  constructor
  · refine discreteFDFDensity_piecewiseLinear_eq_fdfOutputDensity (by decide) hnodes hg_ne μX
      hg_aff ?_
    rw [hmin, hmax, hcrit]
    refine ⟨⟨hy.1.le, hy.2.le⟩, ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hy.1.ne', hy.2.ne⟩
  · ext j
    simp only [mem_discreteIndexSet_iff, Finset.mem_univ, iff_true, fdfDelta_apply]
    fin_cases j
    · dsimp [nodes]
      norm_num [Real.sign_of_pos]
      exact ⟨hy.1, hy.2⟩
    · dsimp [nodes]
      norm_num [Real.sign_of_neg]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

end Papers.arxiv_2308_03455
