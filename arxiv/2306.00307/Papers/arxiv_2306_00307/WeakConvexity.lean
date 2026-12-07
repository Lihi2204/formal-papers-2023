module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianjin Yang, Houman Owhadi, "A Mini-Batch
   Method for Solving Nonlinear PDEs with Gaussian Processes", arXiv:2306.00307v3,
   https://arxiv.org/abs/2306.00307, DOI: https://doi.org/10.1137/23m1576372. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.Bilevel.BivariateWeakConvexity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2306_00307.Representer

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Three-Point Inequality, Weak Convexity, and Tuple Minimizers (`arXiv:2306.00307v3`)

This module formalizes the Section 3.1 proximal three-point inequality, the Section 3.3
regularity assumptions, Lemma 3.4, Corollary 3.5, and existence
and uniqueness of proximal minimizers for tuple-indexed mini-batches and the full-sample relaxed
objective in Xianjin Yang and Houman Owhadi, *A Mini-Batch Method for Solving Nonlinear PDEs with
Gaussian Processes* (`arXiv:2306.00307v3`, `MinibatchGP.tex`):

1. **Bivariate strongly/weakly convex proximal three-point inequality (Lemma 3.1)**:
   `three_point_of_isBivariateWeaklyConvexOn` and `unique_isMinOn_of_isBivariateWeaklyConvexOn`,
   proved on arbitrary real inner product spaces directly via `IsBivariateWeaklyConvexOn`.
2. **Regularity assumptions (Assumptions 1 and 2) and Remark 3.3**:
   `BoundedDualOps`, RKHS point-evaluation and PDE collocation operator-norm
   bounds (`norm_eval_eq_norm_kerFun`, `norm_eval_le_of_isScalarIdKernel`,
   `boundedDualOps_pointEval_of_isScalarIdKernel`, `boundedDualOps_pdeCollocationFunctional`), and
   `RegularObservations`.
3. **Weak convexity of squared nonlinear residuals and GP objectives (Lemma 3.4 & Corollary 3.5)**:
   `isWeaklyConvexOn_lossTerm`, `isWeaklyConvexOn_avg_lossTerm`,
   `isWeaklyConvexOn_tupleAvg_lossTerm`, `isWeaklyConvexOn_fullAvg_lossTerm`,
   `isBivariateWeaklyConvexOn_miniBatchObj`, `isBivariateWeaklyConvexOn_miniBatchTupleObj`,
   `isBivariateWeaklyConvexOn_relaxedObj`, `isBivariateWeaklyConvexOn_sampleObj`, and
   `isWeaklyConvexOn_reducedFullObj`.
4. **Existence and uniqueness of tuple-batch and full-sample proximal minimizers**:
   `TupleBlockSpace`, `tupleRestrictBox`, `tupleSamplingOp`, `tupleRepresenterMap`,
   `miniBatchTupleObj_add_prox_eq`, `exists_isMinOn_miniBatchTupleObj`,
   `existsUnique_isMinOn_miniBatchTupleObj`, `exists_isMinOn_relaxedObj`, and
   `existsUnique_isMinOn_relaxedObj`.

## Main declarations

- `three_point_of_isBivariateWeaklyConvexOn`, `unique_isMinOn_of_isBivariateWeaklyConvexOn`.
- `BoundedDualOps`, `boundedDualOps_def`, `boundedDualOps_iff`, `norm_eval_eq_norm_kerFun`,
  `norm_eval_le_of_isScalarIdKernel`, `boundedDualOps_pointEval_of_isScalarIdKernel`,
  `boundedDualOps_pdeCollocationFunctional`, `RegularObservations`, `regularObservations_def`,
  `regularObservations_iff`.
- `isWeaklyConvexOn_lossTerm`, `isWeaklyConvexOn_avg_lossTerm`,
  `isWeaklyConvexOn_tupleAvg_lossTerm`, `isWeaklyConvexOn_fullAvg_lossTerm`.
- `isBivariateWeaklyConvexOn_miniBatchObj`, `isBivariateWeaklyConvexOn_miniBatchTupleObj`,
  `isBivariateWeaklyConvexOn_relaxedObj`, `isBivariateWeaklyConvexOn_sampleObj`,
  `isWeaklyConvexOn_reducedFullObj`.
- `TupleBlockSpace`, `tupleRestrictBox`, `tupleSamplingOp`, `tupleRepresenterMap`,
  `miniBatchTupleObj_add_prox_eq`, `exists_isMinOn_miniBatchTupleObj`,
  `existsUnique_isMinOn_miniBatchTupleObj`, `exists_isMinOn_relaxedObj`,
  `existsUnique_isMinOn_relaxedObj`.

## Source correspondence

- Lemma 3.1 (`MinibatchGP.tex:522-546`, Eq. (3.1)):
  `three_point_of_isBivariateWeaklyConvexOn`, `unique_isMinOn_of_isBivariateWeaklyConvexOn`.
- Assumption 1 (`MinibatchGP.tex:606-609`): `BoundedDualOps`.
- Remark 3.3 (`MinibatchGP.tex:610-617`): `norm_eval_eq_norm_kerFun`,
  `norm_eval_le_of_isScalarIdKernel`, `boundedDualOps_pointEval_of_isScalarIdKernel`,
  `boundedDualOps_pdeCollocationFunctional`.
- Assumption 2 (`MinibatchGP.tex:620-628`, Eq. (3.9)): `RegularObservations`.
- Lemma 3.4 (`MinibatchGP.tex:631-650`): `isWeaklyConvexOn_lossTerm`,
  `isWeaklyConvexOn_avg_lossTerm`, `isWeaklyConvexOn_tupleAvg_lossTerm`,
  `isWeaklyConvexOn_fullAvg_lossTerm`.
- Corollary 3.5 (`MinibatchGP.tex:654-660`):
  `isBivariateWeaklyConvexOn_miniBatchObj`, `isBivariateWeaklyConvexOn_miniBatchTupleObj`,
  `isBivariateWeaklyConvexOn_relaxedObj`, `isBivariateWeaklyConvexOn_sampleObj`,
  `isWeaklyConvexOn_reducedFullObj`.

## Formalization Notes

None in the results formalized in this module. Note that `three_point_of_isBivariateWeaklyConvexOn`
does not require `varpi < tau` (while `unique_isMinOn_of_isBivariateWeaklyConvexOn` uses
`0 < gamma` and `varpi < tau`), and `RegularObservations` includes explicit nonnegativity
`0 ≤ U_f` and `0 ≤ H_f` matching the intended meaning of Assumption 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00307

open Filter InnerProductSpace Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

/-! ### Lemma `wc3plemma`: Bivariate proximal three-point inequality -/

section LemmaWC3P

private lemma norm_convex_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

/-- Proximal three-point inequality (Lemma 3.1, `MinibatchGP.tex:522`):
if `ϑ : U → Z → ℝ` is `gamma`-strongly convex in `u` and `varpi`-weakly convex in `z` on
`Set.univ ×ˢ Xset` (i.e. `IsBivariateWeaklyConvexOn (-gamma) varpi Set.univ Xset`), and
`(uHat, zHat) ∈ Set.univ ×ˢ Xset` minimizes `(u, z) ↦ ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2`
over `Set.univ ×ˢ Xset`, then for every `(u, z) ∈ U × Xset`,
`ϑ uHat zHat + (tau / 2) * ‖zHat - zBar‖ ^ 2 ≤ ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2`
`- (gamma / 2) * ‖u - uHat‖ ^ 2 - ((tau - varpi) / 2) * ‖z - zHat‖ ^ 2`. -/
theorem three_point_of_isBivariateWeaklyConvexOn
    {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {Xset : Set Z} {ϑ : U → Z → ℝ} {gamma varpi tau : ℝ} {zBar : Z} {uHat : U} {zHat : Z}
    (hϑ : Optimization.Bilevel.IsBivariateWeaklyConvexOn (-gamma) varpi Set.univ Xset
      (fun p ↦ ϑ p.1 p.2))
    (hzHat : zHat ∈ Xset)
    (hmin : IsMinOn (fun p : U × Z ↦ ϑ p.1 p.2 + (tau / 2) * ‖p.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Xset) (uHat, zHat))
    {u : U} {z : Z} (hz : z ∈ Xset) :
    ϑ uHat zHat + (tau / 2) * ‖zHat - zBar‖ ^ 2 ≤
      ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2 -
        (gamma / 2) * ‖u - uHat‖ ^ 2 - ((tau - varpi) / 2) * ‖z - zHat‖ ^ 2 := by
  have hsec := (Optimization.Bilevel.isBivariateWeaklyConvexOn_iff_secant.mp hϑ).2
  have hXconv : Convex ℝ Xset := fun x hx y hy a b ha hb hab ↦
    (hϑ.1 (Set.mk_mem_prod (Set.mem_univ (0 : U)) hx)
      (Set.mk_mem_prod (Set.mem_univ (0 : U)) hy) ha hb hab).2
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hstep : ∀ k : ℕ,
      ϑ uHat zHat + (tau / 2) * ‖zHat - zBar‖ ^ 2 ≤
        ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2 -
          (gamma / 2) * (1 - t k) * ‖u - uHat‖ ^ 2 -
          ((tau - varpi) / 2) * (1 - t k) * ‖z - zHat‖ ^ 2 := by
    intro k
    have ht_pos : 0 < t k := by dsimp [t]; positivity
    have ht_lt : t k < 1 := by
      dsimp [t]
      rw [inv_lt_one_iff₀]
      right
      linarith
    have h1t_nn : 0 ≤ 1 - t k := by linarith
    have hsum : (1 - t k) + t k = 1 := by ring
    let ut : U := (1 - t k) • uHat + t k • u
    let zt : Z := (1 - t k) • zHat + t k • z
    have hzt_mem : zt ∈ Xset := hXconv hzHat hz h1t_nn ht_pos.le hsum
    have hmin_t : ϑ uHat zHat + (tau / 2) * ‖zHat - zBar‖ ^ 2 ≤
        ϑ ut zt + (tau / 2) * ‖zt - zBar‖ ^ 2 :=
      hmin (Set.mk_mem_prod (Set.mem_univ ut) hzt_mem)
    have hϑ_sec := hsec uHat (Set.mem_univ uHat) zHat hzHat u (Set.mem_univ u) z hz
      h1t_nn ht_pos.le hsum
    dsimp only at hϑ_sec
    have hnorm_t : ‖zt - zBar‖ ^ 2 =
        (1 - t k) * ‖zHat - zBar‖ ^ 2 + t k * ‖z - zBar‖ ^ 2 -
          (1 - t k) * t k * ‖zHat - z‖ ^ 2 := by
      have hdiff : zt - zBar = (1 - t k) • (zHat - zBar) + t k • (z - zBar) := by
        dsimp [zt]
        rw [smul_sub, smul_sub]
        rw [show (1 - t k) • zHat - (1 - t k) • zBar + (t k • z - t k • zBar) =
            (1 - t k) • zHat + t k • z - ((1 - t k) + t k) • zBar by
          rw [add_smul]; abel]
        rw [hsum, one_smul]
      rw [hdiff, norm_convex_combo_sq (zHat - zBar) (z - zBar) h1t_nn ht_pos.le hsum]
      congr 2
      have hsub : (zHat - zBar) - (z - zBar) = zHat - z := by abel
      rw [hsub]
    have hcomb :
        t k * (ϑ uHat zHat + (tau / 2) * ‖zHat - zBar‖ ^ 2) ≤
          t k * (ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2 -
            (gamma / 2) * (1 - t k) * ‖u - uHat‖ ^ 2 -
            ((tau - varpi) / 2) * (1 - t k) * ‖z - zHat‖ ^ 2) := by
      rw [norm_sub_rev u uHat, norm_sub_rev z zHat]
      have h_ut : ut = (1 - t k) • uHat + t k • u := rfl
      have h_zt : zt = (1 - t k) • zHat + t k • z := rfl
      rw [← h_ut, ← h_zt] at hϑ_sec
      have halg :
          (1 - t k) * ϑ uHat zHat + t k * ϑ u z +
              (-gamma / 2) * (1 - t k) * t k * ‖uHat - u‖ ^ 2 +
              (varpi / 2) * (1 - t k) * t k * ‖zHat - z‖ ^ 2 +
              (tau / 2) * ((1 - t k) * ‖zHat - zBar‖ ^ 2 + t k * ‖z - zBar‖ ^ 2 -
                (1 - t k) * t k * ‖zHat - z‖ ^ 2) =
            (1 - t k) * (ϑ uHat zHat + (tau / 2) * ‖zHat - zBar‖ ^ 2) +
              t k * (ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2 -
                (gamma / 2) * (1 - t k) * ‖uHat - u‖ ^ 2 -
                ((tau - varpi) / 2) * (1 - t k) * ‖zHat - z‖ ^ 2) := by ring
      have hstep1 : ϑ ut zt + (tau / 2) * ‖zt - zBar‖ ^ 2 ≤
          (1 - t k) * (ϑ uHat zHat + (tau / 2) * ‖zHat - zBar‖ ^ 2) +
            t k * (ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2 -
              (gamma / 2) * (1 - t k) * ‖uHat - u‖ ^ 2 -
              ((tau - varpi) / 2) * (1 - t k) * ‖zHat - z‖ ^ 2) := by
        rw [hnorm_t, ← halg]
        linarith [hϑ_sec]
      linarith [hmin_t, hstep1]
    exact le_of_mul_le_mul_left hcomb ht_pos
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    have ht_eq : t = (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (fun k : ℕ ↦ k + 1) := by
      ext k
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, t, one_div]
      ring
    rw [ht_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hrhs_lim :
      Tendsto (fun k : ℕ ↦
        ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2 -
          (gamma / 2) * (1 - t k) * ‖u - uHat‖ ^ 2 -
          ((tau - varpi) / 2) * (1 - t k) * ‖z - zHat‖ ^ 2)
        atTop
        (𝓝 (ϑ u z + (tau / 2) * ‖z - zBar‖ ^ 2 -
          (gamma / 2) * ‖u - uHat‖ ^ 2 - ((tau - varpi) / 2) * ‖z - zHat‖ ^ 2)) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - t k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht_lim
    have h2 : Tendsto (fun k : ℕ ↦ (gamma / 2) * (1 - t k) * ‖u - uHat‖ ^ 2) atTop
        (𝓝 ((gamma / 2) * 1 * ‖u - uHat‖ ^ 2)) :=
      ((tendsto_const_nhds.mul h1).mul tendsto_const_nhds)
    have h3 : Tendsto (fun k : ℕ ↦ ((tau - varpi) / 2) * (1 - t k) * ‖z - zHat‖ ^ 2) atTop
        (𝓝 (((tau - varpi) / 2) * 1 * ‖z - zHat‖ ^ 2)) :=
      ((tendsto_const_nhds.mul h1).mul tendsto_const_nhds)
    simpa [mul_one] using (tendsto_const_nhds.sub h2).sub h3
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (Eventually.of_forall hstep)

/-- Uniqueness of the proximal minimizer when `0 < gamma` and `varpi < tau`
(Lemma 3.1, `MinibatchGP.tex:522`). -/
theorem unique_isMinOn_of_isBivariateWeaklyConvexOn
    {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {Xset : Set Z} {ϑ : U → Z → ℝ} {gamma varpi tau : ℝ}
    (hgamma : 0 < gamma) (htau : varpi < tau)
    (hϑ : Optimization.Bilevel.IsBivariateWeaklyConvexOn (-gamma) varpi Set.univ Xset
      (fun p ↦ ϑ p.1 p.2))
    {zBar : Z} {u₁ u₂ : U} {z₁ z₂ : Z} (hz₁ : z₁ ∈ Xset) (hz₂ : z₂ ∈ Xset)
    (hmin₁ : IsMinOn (fun p : U × Z ↦ ϑ p.1 p.2 + (tau / 2) * ‖p.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Xset) (u₁, z₁))
    (hmin₂ : IsMinOn (fun p : U × Z ↦ ϑ p.1 p.2 + (tau / 2) * ‖p.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Xset) (u₂, z₂)) :
    u₁ = u₂ ∧ z₁ = z₂ := by
  have h12 := three_point_of_isBivariateWeaklyConvexOn hϑ hz₁ hmin₁ (u := u₂) hz₂
  have h21 : ϑ u₂ z₂ + (tau / 2) * ‖z₂ - zBar‖ ^ 2 ≤ ϑ u₁ z₁ + (tau / 2) * ‖z₁ - zBar‖ ^ 2 :=
    hmin₂ (Set.mk_mem_prod (Set.mem_univ u₁) hz₁)
  have hquad : (gamma / 2) * ‖u₂ - u₁‖ ^ 2 + ((tau - varpi) / 2) * ‖z₂ - z₁‖ ^ 2 ≤ 0 := by
    linarith
  have h1 : 0 ≤ (gamma / 2) * ‖u₂ - u₁‖ ^ 2 := by positivity
  have h2 : 0 ≤ ((tau - varpi) / 2) * ‖z₂ - z₁‖ ^ 2 := by
    have htv : 0 < tau - varpi := sub_pos.mpr htau
    positivity
  have hu_sq : ‖u₂ - u₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (half_pos hgamma)
  have hz_sq : ‖z₂ - z₁‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) (half_pos (sub_pos.mpr htau))
  have hu_eq : u₁ = u₂ := by
    have hn : ‖u₂ - u₁‖ = 0 := by nlinarith [norm_nonneg (u₂ - u₁)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  have hz_eq : z₁ = z₂ := by
    have hn : ‖z₂ - z₁‖ = 0 := by nlinarith [norm_nonneg (z₂ - z₁)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  exact ⟨hu_eq, hz_eq⟩

end LemmaWC3P

/-! ### Assumptions 1 and 2 (`MinibatchGP.tex:606` and `MinibatchGP.tex:620`) -/

section Assumptions

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- Assumption 1: uniform operator-norm bound `0 < L` and
`dualVecNorm (phi i) ≤ L` for all `i : Fin N`. -/
def BoundedDualOps (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U) (L : ℝ) : Prop :=
  0 < L ∧ ∀ i : Fin N, dualVecNorm (phi i) ≤ L

/-- Definitional unfolding of `BoundedDualOps`. -/
theorem boundedDualOps_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U) (L : ℝ) :
    BoundedDualOps phi L = (0 < L ∧ ∀ i : Fin N, dualVecNorm (phi i) ≤ L) := by rfl

/-- Logical characterization of `BoundedDualOps`. -/
@[grind =]
theorem boundedDualOps_iff {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U} {L : ℝ} :
    BoundedDualOps phi L ↔ 0 < L ∧ ∀ i : Fin N, dualVecNorm (phi i) ≤ L := by
  exact Iff.rfl

/-- Dual operator norm of an RKHS point-evaluation functional `δ_x` equals the RKHS norm of its
reproducing kernel section `κ(·, x)` (`MinibatchGP.tex:612-615`). -/
theorem norm_eval_eq_norm_kerFun {E : Type*} [CompleteSpace U] [RKHS ℝ U E ℝ] (x : E) :
    ‖RKHS.eval U x‖ = ‖RKHS.kerFun U x 1‖ := by
  rw [← (covOp U).norm_map (RKHS.eval U x), covOp_eval_eq_kerFun]

/-- On an RKHS with scalar-times-identity kernel `k`, `k x x ≤ C ^ 2` with `0 ≤ C` implies
`‖RKHS.eval U x‖ ≤ C` (`MinibatchGP.tex:612-615`). -/
theorem norm_eval_le_of_isScalarIdKernel {E : Type*} [CompleteSpace U] [RKHS ℝ U E ℝ]
    {k : E → E → ℝ} (hk : RKHS.IsScalarIdKernel U k) (x : E) {C : ℝ} (hC : 0 ≤ C)
    (hkx : k x x ≤ C ^ 2) :
    ‖RKHS.eval U x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ ?_
  rw [RKHS.eval_apply]
  calc ‖u x‖ ≤ Real.sqrt (k x x) * ‖u‖ := hk.norm_apply_le u x
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hC, hkx⟩) (norm_nonneg u)

/-- Uniformly bounded diagonal kernel entries `k (pts i) (pts i) ≤ L ^ 2` with `0 < L` imply
`BoundedDualOps` for a family of point-evaluation functionals (`MinibatchGP.tex:611-616`). -/
theorem boundedDualOps_pointEval_of_isScalarIdKernel {E : Type*} [CompleteSpace U] [RKHS ℝ U E ℝ]
    {k : E → E → ℝ} (hk : RKHS.IsScalarIdKernel U k) (pts : Fin N → E) {L : ℝ} (hL : 0 < L)
    (hk_bd : ∀ i : Fin N, k (pts i) (pts i) ≤ L ^ 2) :
    BoundedDualOps (n := fun _ ↦ 1) (fun i _ ↦ RKHS.eval U (pts i)) L := by
  refine ⟨hL, fun i ↦ ?_⟩
  rw [dualVecNorm_def, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  exact norm_eval_le_of_isScalarIdKernel hk (pts i) hL.le (hk_bd i)

/-- Compositions `δ_{x_j} ∘ L_i` of point evaluations with bounded linear differential/boundary
operators into `BoundedContinuousFunction E ℝ` satisfy `BoundedDualOps` whenever the operator-norm
sums of `L_int` and `L_bdry` are bounded by `L > 0` (`MinibatchGP.tex:616`). -/
theorem boundedDualOps_pdeCollocationFunctional {E : Type*} [TopologicalSpace E]
    {N_Ω N_b D_b D_Ω : ℕ}
    (L_bdry : Fin D_b → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (L_int : Fin D_Ω → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (x_int : Fin N_Ω → E) (x_bdry : Fin N_b → E) {L : ℝ} (hL : 0 < L)
    (hint : ∑ j : Fin D_Ω, ‖L_int j‖ ≤ L) (hbdry : ∑ j : Fin D_b, ‖L_bdry j‖ ≤ L) :
    let e := finSumFinEquiv (m := N_Ω) (n := N_b)
    BoundedDualOps
      (n := fun k : Fin (N_Ω + N_b) ↦
        match e.symm k with | Sum.inl _ => D_Ω | Sum.inr _ => D_b)
      (fun k : Fin (N_Ω + N_b) ↦
        pdeCollocationFunctional L_bdry L_int x_int x_bdry (e.symm k)) L := by
  intro e
  refine ⟨hL, fun k ↦ ?_⟩
  suffices ∀ s : Fin N_Ω ⊕ Fin N_b,
      dualVecNorm (pdeCollocationFunctional L_bdry L_int x_int x_bdry s) ≤ L from
    this (e.symm k)
  rintro (i | i)
  · rw [dualVecNorm_def]
    refine Real.sqrt_le_iff.mpr ⟨hL.le, ?_⟩
    calc ∑ j : Fin D_Ω,
          ‖pdeCollocationFunctional L_bdry L_int x_int x_bdry (Sum.inl i) j‖ ^ 2
        ≤ ∑ j : Fin D_Ω, ‖L_int j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (L_int j)) fun {u} ↦ ?_
          rw [(pdeCollocationFunctional_def L_bdry L_int x_int x_bdry).1 i j u]
          exact (BoundedContinuousFunction.norm_coe_le_norm (L_int j u) (x_int i)).trans
            ((L_int j).le_opNorm u)
      _ ≤ (∑ j : Fin D_Ω, ‖L_int j‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ norm_nonneg _)
      _ ≤ L ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) hint 2
  · rw [dualVecNorm_def]
    refine Real.sqrt_le_iff.mpr ⟨hL.le, ?_⟩
    calc ∑ j : Fin D_b,
          ‖pdeCollocationFunctional L_bdry L_int x_int x_bdry (Sum.inr i) j‖ ^ 2
        ≤ ∑ j : Fin D_b, ‖L_bdry j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (L_bdry j)) fun {u} ↦ ?_
          rw [(pdeCollocationFunctional_def L_bdry L_int x_int x_bdry).2 i j u]
          exact (BoundedContinuousFunction.norm_coe_le_norm (L_bdry j u) (x_bdry i)).trans
            ((L_bdry j).le_opNorm u)
      _ ≤ (∑ j : Fin D_b, ‖L_bdry j‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ norm_nonneg _)
      _ ≤ L ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) hbdry 2

/-- Assumption 2 (`MinibatchGP.tex:620-628`, Eq. (3.9)): each `f i` is `C¹` on
`EuclideanSpace ℝ (Fin (n i))`, uniformly bounded on `X i` via `|f i x - y i| ≤ U_f`, and has
quadratic Taylor remainder bounded by `(H_f / 2) * ‖w - x‖ ^ 2` on `X i`. -/
def RegularObservations
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (y : Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))) (U_f H_f : ℝ) : Prop :=
  0 ≤ U_f ∧ 0 ≤ H_f ∧
    (∀ i : Fin N, ContDiff ℝ 1 (f i)) ∧
    (∀ i : Fin N, ∀ x ∈ X i, |f i x - y i| ≤ U_f) ∧
    (∀ i : Fin N, ∀ x ∈ X i, ∀ w ∈ X i,
      |f i w - f i x - ⟪gradient (f i) x, w - x⟫_ℝ| ≤ (H_f / 2) * ‖w - x‖ ^ 2)

/-- Definitional unfolding of `RegularObservations`. -/
theorem regularObservations_def
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (y : Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))) (U_f H_f : ℝ) :
    RegularObservations f y X U_f H_f =
      (0 ≤ U_f ∧ 0 ≤ H_f ∧
        (∀ i : Fin N, ContDiff ℝ 1 (f i)) ∧
        (∀ i : Fin N, ∀ x ∈ X i, |f i x - y i| ≤ U_f) ∧
        (∀ i : Fin N, ∀ x ∈ X i, ∀ w ∈ X i,
          |f i w - f i x - ⟪gradient (f i) x, w - x⟫_ℝ| ≤ (H_f / 2) * ‖w - x‖ ^ 2)) := by rfl

/-- Logical characterization of `RegularObservations`. -/
@[grind =]
theorem regularObservations_iff
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ} :
    RegularObservations f y X U_f H_f ↔
      0 ≤ U_f ∧ 0 ≤ H_f ∧
        (∀ i : Fin N, ContDiff ℝ 1 (f i)) ∧
        (∀ i : Fin N, ∀ x ∈ X i, |f i x - y i| ≤ U_f) ∧
        (∀ i : Fin N, ∀ x ∈ X i, ∀ w ∈ X i,
          |f i w - f i x - ⟪gradient (f i) x, w - x⟫_ℝ| ≤ (H_f / 2) * ‖w - x‖ ^ 2) := by
  exact Iff.rfl

end Assumptions

/-! ### Lemma `wcvxt` & Corollary `corovarphicv`: Weak convexity of objectives -/

section WeakConvexityObjectives

variable {N : ℕ} {n : Fin N → ℕ}

private lemma convexOn_of_grad_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {g : E → ℝ} {grad : E → E}
    (hbound : ∀ w ∈ C, ∀ x ∈ C, g w + ⟪grad w, x - w⟫_ℝ ≤ g x) :
    ConvexOn ℝ C g := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let w : E := a • x + b • y
  have hw : w ∈ C := hC hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (hbound w hw x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hbound w hw y hy) hb
  have hlin : a * ⟪grad w, x - w⟫_ℝ + b * ⟪grad w, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (x - w) + b • (y - w) = 0 := by
      dsimp [w]
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
    rw [hzero, inner_zero_right]
  have hgw : a * g w + b * g w = g w := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

private lemma convexOn_sum_finset {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) {ι : Type*} (t : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ i ∈ t, ConvexOn ℝ s (g i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, g i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hs
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma convexOn_norm_sq_latent
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hC : Convex ℝ (Optimization.productSet X)) (i : Fin N) :
    ConvexOn ℝ (Optimization.productSet X) (fun z : LatentSpace n ↦ ‖z i‖ ^ 2) := by
  let L : LatentSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin (n i)) :=
    { toFun := fun z ↦ z i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsq : ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin (n i)) ↦ ‖w‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [norm_convex_combo_sq x y ha hb hab]
    have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    linarith
  have hcomp : ConvexOn ℝ (L ⁻¹' Set.univ)
      ((fun w : EuclideanSpace ℝ (Fin (n i)) ↦ ‖w‖ ^ 2) ∘ L) :=
    hsq.comp_linearMap L
  rw [Set.preimage_univ] at hcomp
  exact hcomp.subset (Set.subset_univ _) hC

private lemma convexOn_coord_of_convexOn {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hX : ∀ i, Convex ℝ (X i)) (i : Fin N)
    {g : EuclideanSpace ℝ (Fin (n i)) → ℝ} (hg : ConvexOn ℝ (X i) g) :
    ConvexOn ℝ (Optimization.productSet X) (fun z : LatentSpace n ↦ g (z i)) :=
  ⟨Optimization.convex_productSet hX, fun _ hz _ hw _ _ ha hb hab ↦ hg.2 (hz i) (hw i) ha hb hab⟩

/-- Single-coordinate nonlinear residual `z_i ↦ (1 / 2) * (f i z_i - y i) ^ 2` is
`(U_f * H_f)`-weakly convex on `X i` (Lemma 3.4, `MinibatchGP.tex:631`). -/
theorem isWeaklyConvexOn_lossTerm
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f) (i : Fin N) :
    PaperLib.Optimization.IsWeaklyConvexOn (U_f * H_f)
      (fun w : EuclideanSpace ℝ (Fin (n i)) ↦ (1 / 2 : ℝ) * (f i w - y i) ^ 2) (X i) := by
  rcases regularObservations_iff.mp hf with ⟨hUf, hHf, _, hbd, htay⟩
  refine PaperLib.Optimization.isWeaklyConvexOn_iff.mpr ⟨mul_nonneg hUf hHf, ?_⟩
  refine convexOn_of_grad_lower_bound (hX i)
    (grad := fun w ↦ (f i w - y i) • gradient (f i) w + (U_f * H_f) • w) ?_
  intro w hw x hx
  have h1 : |f i w - y i| * |f i x - f i w - ⟪gradient (f i) w, x - w⟫_ℝ| ≤
      U_f * ((H_f / 2) * ‖x - w‖ ^ 2) :=
    mul_le_mul (hbd i w hw) (htay i w hw x hx) (abs_nonneg _) hUf
  have hprod : -(U_f * ((H_f / 2) * ‖x - w‖ ^ 2)) ≤
      (f i w - y i) * (f i x - f i w - ⟪gradient (f i) w, x - w⟫_ℝ) := by
    have habs : -(|f i w - y i| * |f i x - f i w - ⟪gradient (f i) w, x - w⟫_ℝ|) ≤
        (f i w - y i) * (f i x - f i w - ⟪gradient (f i) w, x - w⟫_ℝ) := by
      rw [← abs_mul]
      exact neg_abs_le _
    linarith
  have hsq : 0 ≤ (1 / 2 : ℝ) * (f i x - f i w) ^ 2 := by positivity
  have hdiff_sq : (1 / 2 : ℝ) * (f i x - y i) ^ 2 - (1 / 2 : ℝ) * (f i w - y i) ^ 2 =
      (1 / 2 : ℝ) * (f i x - f i w) ^ 2 +
        (f i w - y i) * ⟪gradient (f i) w, x - w⟫_ℝ +
        (f i w - y i) * (f i x - f i w - ⟪gradient (f i) w, x - w⟫_ℝ) := by
    ring
  have hnorm_id : ‖x‖ ^ 2 - ‖w‖ ^ 2 - ‖x - w‖ ^ 2 = 2 * ⟪w, x - w⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x w]
    ring
  have hinner_grad :
      ⟪(f i w - y i) • gradient (f i) w + (U_f * H_f) • w, x - w⟫_ℝ =
        (f i w - y i) * ⟪gradient (f i) w, x - w⟫_ℝ + (U_f * H_f) * ⟪w, x - w⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hmu_norm : (U_f * H_f / 2) * ‖x‖ ^ 2 - (U_f * H_f / 2) * ‖w‖ ^ 2 -
      (U_f * H_f / 2) * ‖x - w‖ ^ 2 = (U_f * H_f) * ⟪w, x - w⟫_ℝ := by
    rw [← mul_sub, ← mul_sub, hnorm_id]
    ring
  have hrem : (U_f * H_f / 2) * ‖x - w‖ ^ 2 = U_f * ((H_f / 2) * ‖x - w‖ ^ 2) := by ring
  linarith

private lemma isWeaklyConvexOn_weighted_lossTerm
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f)
    (w : Fin N → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    PaperLib.Optimization.IsWeaklyConvexOn (U_f * H_f)
      (fun z : LatentSpace n ↦ ∑ i : Fin N, w i * ((1 / 2 : ℝ) * (f i (z i) - y i) ^ 2))
      (Optimization.productSet X) := by
  have hmu : 0 ≤ U_f * H_f := mul_nonneg hf.1 hf.2.1
  have hXc := Optimization.convex_productSet hX
  have hloss_lift : ∀ i : Fin N,
      ConvexOn ℝ (Optimization.productSet X)
        (fun z : LatentSpace n ↦
          w i * ((1 / 2 : ℝ) * (f i (z i) - y i) ^ 2 + ((U_f * H_f) / 2) * ‖z i‖ ^ 2)) :=
    fun i ↦ (convexOn_coord_of_convexOn hX i
      (PaperLib.Optimization.isWeaklyConvexOn_iff.mp
        (isWeaklyConvexOn_lossTerm hX hf i)).2).smul (hw0 i)
  have hrem_lift : ∀ i : Fin N,
      ConvexOn ℝ (Optimization.productSet X)
        (fun z : LatentSpace n ↦ ((U_f * H_f) / 2 * (1 - w i)) * ‖z i‖ ^ 2) := fun i ↦
    (convexOn_norm_sq_latent hXc i).smul
      (mul_nonneg (div_nonneg hmu zero_le_two) (sub_nonneg.mpr (hw1 i)))
  have hsum1 : ConvexOn ℝ (Optimization.productSet X)
      (fun z : LatentSpace n ↦
        ∑ i : Fin N,
          w i * ((1 / 2 : ℝ) * (f i (z i) - y i) ^ 2 + ((U_f * H_f) / 2) * ‖z i‖ ^ 2)) :=
    convexOn_sum_finset hXc Finset.univ fun i _ ↦ hloss_lift i
  have hsum2 : ConvexOn ℝ (Optimization.productSet X)
      (fun z : LatentSpace n ↦ ∑ i : Fin N, ((U_f * H_f) / 2 * (1 - w i)) * ‖z i‖ ^ 2) :=
    convexOn_sum_finset hXc Finset.univ fun i _ ↦ hrem_lift i
  refine PaperLib.Optimization.isWeaklyConvexOn_iff.mpr ⟨hmu, (hsum1.add hsum2).congr fun z _ ↦ ?_⟩
  simp only [Pi.add_apply]
  have hnorm : ‖z‖ ^ 2 = ∑ i : Fin N, ‖z i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  have hcombine :
      (∑ i : Fin N,
          w i * ((1 / 2 : ℝ) * (f i (z i) - y i) ^ 2 + ((U_f * H_f) / 2) * ‖z i‖ ^ 2)) +
        ∑ i : Fin N, ((U_f * H_f) / 2 * (1 - w i)) * ‖z i‖ ^ 2 =
      (∑ i : Fin N, w i * ((1 / 2 : ℝ) * (f i (z i) - y i) ^ 2)) +
        ((U_f * H_f) / 2) * ∑ i : Fin N, ‖z i‖ ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [add_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcombine, ← hnorm]

/-- Average nonlinear residual `(I.card : ℝ)⁻¹ * ∑ i ∈ I, (1 / 2) * (f i (z i) - y i) ^ 2` is
`(U_f * H_f)`-weakly convex on `Optimization.productSet X` (Lemma 3.4, `MinibatchGP.tex:631`). -/
theorem isWeaklyConvexOn_avg_lossTerm
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f)
    (I : Finset (Fin N)) :
    PaperLib.Optimization.IsWeaklyConvexOn (U_f * H_f)
      (fun z : LatentSpace n ↦ (I.card : ℝ)⁻¹ * ∑ i ∈ I, (1 / 2 : ℝ) * (f i (z i) - y i) ^ 2)
      (Optimization.productSet X) := by
  have hmu : 0 ≤ U_f * H_f := mul_nonneg hf.1 hf.2.1
  by_cases hI : I.Nonempty
  · let w : Fin N → ℝ := fun i ↦ if i ∈ I then (I.card : ℝ)⁻¹ else 0
    have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; split_ifs <;> positivity
    have hw1 : ∀ i, w i ≤ 1 := fun i ↦ by
      dsimp [w]
      split_ifs with hi
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast hI.card_pos)
      · exact zero_le_one
    have hw := PaperLib.Optimization.isWeaklyConvexOn_iff.mp
      (isWeaklyConvexOn_weighted_lossTerm hX hf w hw0 hw1)
    refine PaperLib.Optimization.isWeaklyConvexOn_iff.mpr ⟨hw.1, hw.2.congr fun z _ ↦ ?_⟩
    simp only [w, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    have hconst : PaperLib.Optimization.IsWeaklyConvexOn (U_f * H_f)
        (fun _ : LatentSpace n ↦ (0 : ℝ)) (Optimization.productSet X) :=
      (PaperLib.Optimization.isWeaklyConvexOn_of_convexOn
        (convexOn_const (0 : ℝ) (Optimization.convex_productSet hX))).mono
        hmu
    have hconst' := PaperLib.Optimization.isWeaklyConvexOn_iff.mp hconst
    refine PaperLib.Optimization.isWeaklyConvexOn_iff.mpr ⟨hconst'.1, hconst'.2.congr fun z _ ↦ ?_⟩
    simp

/-- Tuple-averaged nonlinear residual
`(M : ℝ)⁻¹ * ∑ j : Fin M, (1 / 2) * (f (batch j) (z (batch j)) - y (batch j)) ^ 2` is
`(U_f * H_f)`-weakly convex on `Optimization.productSet X`, even when `batch` has repeated indices
(Lemma 3.4, `MinibatchGP.tex:631`). -/
theorem isWeaklyConvexOn_tupleAvg_lossTerm
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f)
    {M : ℕ} (batch : Fin M → Fin N) :
    PaperLib.Optimization.IsWeaklyConvexOn (U_f * H_f)
      (fun z : LatentSpace n ↦
        (M : ℝ)⁻¹ * ∑ j : Fin M, (1 / 2 : ℝ) * (f (batch j) (z (batch j)) - y (batch j)) ^ 2)
      (Optimization.productSet X) := by
  classical
  have hmu : 0 ≤ U_f * H_f := mul_nonneg hf.1 hf.2.1
  by_cases hM : M = 0
  · subst hM
    have hconst : PaperLib.Optimization.IsWeaklyConvexOn (U_f * H_f)
        (fun _ : LatentSpace n ↦ (0 : ℝ)) (Optimization.productSet X) :=
      (PaperLib.Optimization.isWeaklyConvexOn_of_convexOn
        (convexOn_const (0 : ℝ) (Optimization.convex_productSet hX))).mono
        hmu
    have hconst' := PaperLib.Optimization.isWeaklyConvexOn_iff.mp hconst
    refine PaperLib.Optimization.isWeaklyConvexOn_iff.mpr ⟨hconst'.1, hconst'.2.congr fun z _ ↦ ?_⟩
    simp
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    let mult : Fin N → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin M ↦ batch j = i).card
    let w : Fin N → ℝ := fun i ↦ (mult i : ℝ) / (M : ℝ)
    have hw0 : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; positivity
    have hw1 : ∀ i, w i ≤ 1 := fun i ↦ by
      dsimp [w, mult]
      rw [div_le_one hMpos]
      have hcard : (Finset.univ.filter fun j : Fin M ↦ batch j = i).card ≤
          (Finset.univ : Finset (Fin M)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simpa using (Nat.cast_le (α := ℝ)).mpr hcard
    have hw := PaperLib.Optimization.isWeaklyConvexOn_iff.mp
      (isWeaklyConvexOn_weighted_lossTerm hX hf w hw0 hw1)
    refine PaperLib.Optimization.isWeaklyConvexOn_iff.mpr ⟨hw.1, hw.2.congr fun z _ ↦ ?_⟩
    have hfiber :
        ∑ j : Fin M, (1 / 2 : ℝ) * (f (batch j) (z (batch j)) - y (batch j)) ^ 2 =
          ∑ i : Fin N, (mult i : ℝ) * ((1 / 2 : ℝ) * (f i (z i) - y i) ^ 2) := by
      have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
        (t := (Finset.univ : Finset (Fin N))) (g := batch) (fun j _ ↦ Finset.mem_univ (batch j))
        (fun j ↦ (1 / 2 : ℝ) * (f (batch j) (z (batch j)) - y (batch j)) ^ 2)
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcon :
          ∑ x ∈ Finset.univ.filter (fun j : Fin M ↦ batch j = i),
              (1 / 2 : ℝ) * (f (batch x) (z (batch x)) - y (batch x)) ^ 2 =
            ∑ _x ∈ Finset.univ.filter (fun j : Fin M ↦ batch j = i),
              (1 / 2 : ℝ) * (f i (z i) - y i) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hbi : batch j = i := (Finset.mem_filter.mp hj).2
        rw [hbi]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
    dsimp only
    congr 1
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w]
    ring

/-- Full-sample nonlinear residual
`(N : ℝ)⁻¹ * ∑ i : Fin N, (1 / 2) * (f i (z i) - y i) ^ 2` is `(U_f * H_f)`-weakly convex
on `Optimization.productSet X` (Lemma 3.4, `MinibatchGP.tex:631`). -/
theorem isWeaklyConvexOn_fullAvg_lossTerm
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f) :
    PaperLib.Optimization.IsWeaklyConvexOn (U_f * H_f)
      (fun z : LatentSpace n ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (1 / 2 : ℝ) * (f i (z i) - y i) ^ 2)
      (Optimization.productSet X) := by
  simpa using isWeaklyConvexOn_avg_lossTerm hX hf Finset.univ

private lemma isBivariateWeaklyConvexOn_uNormSq {U Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {Xset : Set Z} (hX : Convex ℝ Xset) {lam : ℝ} :
    Optimization.Bilevel.IsBivariateWeaklyConvexOn (-lam) 0 Set.univ Xset
      (fun p : U × Z ↦ (lam / 2) * ‖p.1‖ ^ 2) := by
  rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff]
  refine (convexOn_const (0 : ℝ) (convex_univ.prod hX)).congr fun p _ ↦ ?_
  ring

private lemma isBivariateWeaklyConvexOn_linearNormSq {U Z V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Xset : Set Z} (hX : Convex ℝ Xset) (T : U × Z →ₗ[ℝ] V) :
    Optimization.Bilevel.IsBivariateWeaklyConvexOn 0 0 Set.univ Xset
      (fun p : U × Z ↦ ‖T p‖ ^ 2) := by
  rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff]
  have hsq : ConvexOn ℝ Set.univ (fun v : V ↦ ‖v‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [norm_convex_combo_sq x y ha hb hab]
    have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    linarith
  have hcomp : ConvexOn ℝ (T ⁻¹' Set.univ) ((fun v : V ↦ ‖v‖ ^ 2) ∘ T) :=
    hsq.comp_linearMap T
  rw [Set.preimage_univ] at hcomp
  refine (hcomp.subset (Set.subset_univ _) (convex_univ.prod hX)).congr fun p _ ↦ ?_
  simp

private lemma isBivariateWeaklyConvexOn_of_right {U Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {Xset : Set Z} {mu : ℝ} {h : Z → ℝ} (hh : PaperLib.Optimization.IsWeaklyConvexOn mu h Xset) :
    Optimization.Bilevel.IsBivariateWeaklyConvexOn 0 mu Set.univ Xset
      (fun p : U × Z ↦ h p.2) := by
  rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff]
  have hh' := PaperLib.Optimization.isWeaklyConvexOn_iff.mp hh
  have hconv : ConvexOn ℝ (Set.univ ×ˢ Xset)
      (fun p : U × Z ↦ h p.2 + (mu / 2) * ‖p.2‖ ^ 2) := by
    refine ⟨convex_univ.prod hh'.2.1, fun p hp q hq a b ha hb hab ↦ ?_⟩
    exact hh'.2.2 hp.2 hq.2 ha hb hab
  refine hconv.congr fun p _ ↦ ?_
  ring

/-- `miniBatchObj` is `lam`-strongly convex in `u` and `(U_f * H_f)`-weakly convex in `z` on
`Set.univ ×ˢ Optimization.productSet X` (Corollary 3.5, `MinibatchGP.tex:654`). -/
theorem isBivariateWeaklyConvexOn_miniBatchObj
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    {lam beta : ℝ} (hbeta : 0 ≤ beta)
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f)
    (I : Finset (Fin N)) :
    Optimization.Bilevel.IsBivariateWeaklyConvexOn (-lam) (U_f * H_f)
      Set.univ (Optimization.productSet X)
      (fun p : U × LatentSpace n ↦ miniBatchObj phi f y lam beta I p.1 p.2) := by
  have hXc := Optimization.convex_productSet hX
  have h1 : Optimization.Bilevel.IsBivariateWeaklyConvexOn (-lam) 0 Set.univ
    (Optimization.productSet X)
      (fun p : U × LatentSpace n ↦ (lam / 2) * ‖p.1‖ ^ 2) :=
    isBivariateWeaklyConvexOn_uNormSq hXc
  have h2_each : ∀ i ∈ I,
      Optimization.Bilevel.IsBivariateWeaklyConvexOn 0 0 Set.univ (Optimization.productSet X)
        (fun p : U × LatentSpace n ↦ ‖evalVec (phi i) p.1 - p.2 i‖ ^ 2) := fun i _ ↦ by
    let T : U × LatentSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin (n i)) :=
      { toFun := fun p ↦ evalVec (phi i) p.1 - p.2 i
        map_add' := fun p q ↦ by
          ext j
          simp only [Prod.fst_add, Prod.snd_add, evalVec_add, PiLp.add_apply, PiLp.sub_apply]
          ring
        map_smul' := fun c p ↦ by
          ext j
          simp only [Prod.smul_fst, Prod.smul_snd, evalVec_smul, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul, RingHom.id_apply]
          ring }
    exact isBivariateWeaklyConvexOn_linearNormSq hXc T
  have h2_sum :
      Optimization.Bilevel.IsBivariateWeaklyConvexOn 0 0 Set.univ (Optimization.productSet X)
        (fun p : U × LatentSpace n ↦
          (beta / (2 * (I.card : ℝ))) * ∑ i ∈ I, ‖evalVec (phi i) p.1 - p.2 i‖ ^ 2) := by
    have hcoeff : 0 ≤ beta / (2 * (I.card : ℝ)) := by positivity
    rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff]
    refine (convexOn_sum_finset (convex_univ.prod hXc) I fun i hi ↦
        (Optimization.Bilevel.isBivariateWeaklyConvexOn_iff.mp (h2_each i hi))).smul hcoeff
      |>.congr fun p _ ↦ ?_
    simp [smul_eq_mul, zero_mul, zero_div, add_zero]
  have h3 : Optimization.Bilevel.IsBivariateWeaklyConvexOn 0 (U_f * H_f)
      Set.univ (Optimization.productSet X)
      (fun p : U × LatentSpace n ↦
        (2 * (I.card : ℝ))⁻¹ * ∑ i ∈ I, (f i (p.2 i) - y i) ^ 2) := by
    have heq : (fun z : LatentSpace n ↦ (2 * (I.card : ℝ))⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2) =
        fun z ↦ (I.card : ℝ)⁻¹ * ∑ i ∈ I, (1 / 2 : ℝ) * (f i (z i) - y i) ^ 2 := by
      ext z
      rw [← Finset.mul_sum]
      ring
    have havg := isWeaklyConvexOn_avg_lossTerm hX hf I
    rw [← heq] at havg
    exact isBivariateWeaklyConvexOn_of_right havg
  have hadd := (h1.add h2_sum).add h3
  have hmod1 : (-lam) + 0 + 0 = -lam := by ring
  have hmod2 : (0 : ℝ) + 0 + U_f * H_f = U_f * H_f := by ring
  rw [hmod1, hmod2] at hadd
  rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff] at hadd ⊢
  refine hadd.congr fun p _ ↦ ?_
  simp only [Pi.add_apply, miniBatchObj_def]

/-- `miniBatchTupleObj` is `lam`-strongly convex in `u` and `(U_f * H_f)`-weakly convex in `z` on
`Set.univ ×ˢ Optimization.productSet X` (Corollary 3.5, `MinibatchGP.tex:654`). -/
theorem isBivariateWeaklyConvexOn_miniBatchTupleObj
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    {lam beta : ℝ} (hbeta : 0 ≤ beta)
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f)
    {M : ℕ} (batch : Fin M → Fin N) :
    Optimization.Bilevel.IsBivariateWeaklyConvexOn (-lam) (U_f * H_f)
      Set.univ (Optimization.productSet X)
      (fun p : U × LatentSpace n ↦ miniBatchTupleObj phi f y lam beta batch p.1 p.2) := by
  have hXc := Optimization.convex_productSet hX
  have h1 : Optimization.Bilevel.IsBivariateWeaklyConvexOn (-lam) 0 Set.univ
    (Optimization.productSet X)
      (fun p : U × LatentSpace n ↦ (lam / 2) * ‖p.1‖ ^ 2) :=
    isBivariateWeaklyConvexOn_uNormSq hXc
  have h2_each : ∀ j : Fin M,
      Optimization.Bilevel.IsBivariateWeaklyConvexOn 0 0 Set.univ (Optimization.productSet X)
        (fun p : U × LatentSpace n ↦ ‖evalVec (phi (batch j)) p.1 - p.2 (batch j)‖ ^ 2) :=
    fun j ↦ by
      let T : U × LatentSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin (n (batch j))) :=
        { toFun := fun p ↦ evalVec (phi (batch j)) p.1 - p.2 (batch j)
          map_add' := fun p q ↦ by
            ext k
            simp only [Prod.fst_add, Prod.snd_add, evalVec_add, PiLp.add_apply, PiLp.sub_apply]
            ring
          map_smul' := fun c p ↦ by
            ext k
            simp only [Prod.smul_fst, Prod.smul_snd, evalVec_smul, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul, RingHom.id_apply]
            ring }
      exact isBivariateWeaklyConvexOn_linearNormSq hXc T
  have h2_sum :
      Optimization.Bilevel.IsBivariateWeaklyConvexOn 0 0 Set.univ (Optimization.productSet X)
        (fun p : U × LatentSpace n ↦
          (beta / (2 * (M : ℝ))) *
            ∑ j : Fin M, ‖evalVec (phi (batch j)) p.1 - p.2 (batch j)‖ ^ 2) := by
    have hcoeff : 0 ≤ beta / (2 * (M : ℝ)) := by positivity
    rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff]
    refine (convexOn_sum_finset (convex_univ.prod hXc) Finset.univ fun j _ ↦
        (Optimization.Bilevel.isBivariateWeaklyConvexOn_iff.mp (h2_each j))).smul hcoeff
      |>.congr fun p _ ↦ ?_
    simp [smul_eq_mul, zero_mul, zero_div, add_zero]
  have h3 : Optimization.Bilevel.IsBivariateWeaklyConvexOn 0 (U_f * H_f)
      Set.univ (Optimization.productSet X)
      (fun p : U × LatentSpace n ↦
        (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (p.2 (batch j)) - y (batch j)) ^ 2) := by
    have heq :
        (fun z : LatentSpace n ↦
          (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (z (batch j)) - y (batch j)) ^ 2) =
          fun z ↦ (M : ℝ)⁻¹ * ∑ j : Fin M,
            (1 / 2 : ℝ) * (f (batch j) (z (batch j)) - y (batch j)) ^ 2 := by
      ext z
      rw [← Finset.mul_sum]
      ring
    have havg := isWeaklyConvexOn_tupleAvg_lossTerm hX hf batch
    rw [← heq] at havg
    exact isBivariateWeaklyConvexOn_of_right havg
  have hadd := (h1.add h2_sum).add h3
  have hmod1 : (-lam) + 0 + 0 = -lam := by ring
  have hmod2 : (0 : ℝ) + 0 + U_f * H_f = U_f * H_f := by ring
  rw [hmod1, hmod2] at hadd
  rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff] at hadd ⊢
  refine hadd.congr fun p _ ↦ ?_
  simp only [Pi.add_apply, miniBatchTupleObj_def]

/-- `relaxedObj` is `lam`-strongly convex in `u` and `(U_f * H_f)`-weakly convex in `z` on
`Set.univ ×ˢ Optimization.productSet X` (Corollary 3.5, `MinibatchGP.tex:654`). -/
theorem isBivariateWeaklyConvexOn_relaxedObj
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    {lam beta : ℝ} (hbeta : 0 ≤ beta)
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f) :
    Optimization.Bilevel.IsBivariateWeaklyConvexOn (-lam) (U_f * H_f)
      Set.univ (Optimization.productSet X)
      (fun p : U × LatentSpace n ↦ relaxedObj phi f y lam beta p.1 p.2) := by
  have h := isBivariateWeaklyConvexOn_miniBatchObj phi (lam := lam) hbeta hX hf Finset.univ
  rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff] at h ⊢
  refine h.congr fun p _ ↦ ?_
  simp only [miniBatchObj_univ]

/-- `sampleObj · · ξ` is `lam`-strongly convex in `u` and `(U_f * H_f)`-weakly convex in `z` on
`Set.univ ×ˢ Optimization.productSet X` (Corollary 3.5, `MinibatchGP.tex:654`). -/
theorem isBivariateWeaklyConvexOn_sampleObj
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    {lam beta : ℝ} (hbeta : 0 ≤ beta)
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f) (ξ : Fin N) :
    Optimization.Bilevel.IsBivariateWeaklyConvexOn (-lam) (U_f * H_f)
      Set.univ (Optimization.productSet X)
      (fun p : U × LatentSpace n ↦ sampleObj phi f y lam beta p.1 p.2 ξ) := by
  have h := isBivariateWeaklyConvexOn_miniBatchObj phi (lam := lam) hbeta hX hf {ξ}
  rw [Optimization.Bilevel.isBivariateWeaklyConvexOn_iff] at h ⊢
  refine h.congr fun p _ ↦ ?_
  simp only [miniBatchObj_singleton]

/-- The reduced full-sample finite-dimensional objective `reducedFullObj` is `(U_f * H_f)`-weakly
convex on `Optimization.productSet X` (Corollary 3.5 & Corollary 3.9,
`MinibatchGP.tex:654,710`). -/
theorem isWeaklyConvexOn_reducedFullObj
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    (hX : ∀ i, Convex ℝ (X i)) (hf : RegularObservations f y X U_f H_f) :
    PaperLib.Optimization.IsWeaklyConvexOn (U_f * H_f) (reducedFullObj phi f y lam beta)
      (Optimization.productSet X) := by
  have hquad : PaperLib.Optimization.IsWeaklyConvexOn 0
      (fun z : LatentSpace n ↦
        (lam / 2) *
          (toFlatVec Finset.univ (restrictBox Finset.univ z) ⬝ᵥ
            ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
              toFlatVec Finset.univ (restrictBox Finset.univ z))))
      (Optimization.productSet X) :=
    PaperLib.Optimization.isWeaklyConvexOn_of_convexOn
      ((convexOn_reducedFullQuad phi hlam hbeta).subset (Set.subset_univ _)
        (Optimization.convex_productSet hX))
  have hloss := isWeaklyConvexOn_fullAvg_lossTerm hX hf
  have hsum := PaperLib.Optimization.isWeaklyConvexOn_iff.mp (by simpa using hquad.add hloss)
  refine PaperLib.Optimization.isWeaklyConvexOn_iff.mpr ⟨hsum.1, hsum.2.congr fun z _ ↦ ?_⟩
  simp only [reducedFullObj_def]
  rw [← Finset.mul_sum]
  ring

end WeakConvexityObjectives

/-! ### Tuple-batch representer and minimizer existence/uniqueness -/

section TupleAndFullMinimizers

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- The $L^2$-direct-sum block space indexed by a tuple mini-batch `batch : Fin M → Fin N`. -/
abbrev TupleBlockSpace {N : ℕ} (n : Fin N → ℕ) {M : ℕ}
    (batch : Fin M → Fin N) : Type _ :=
  PiLp 2 (fun j : Fin M ↦ EuclideanSpace ℝ (Fin (n (batch j))))

/-- Continuous linear restriction `z ↦ (z (batch j))_{j}` from `LatentSpace n` to
`TupleBlockSpace n batch`. -/
def tupleRestrictBox {M : ℕ} (batch : Fin M → Fin N) :
    LatentSpace n →L[ℝ] TupleBlockSpace n batch :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun j : Fin M ↦ z (batch j)
      map_add' := fun _ _ ↦ by ext j k; rfl
      map_smul' := fun _ _ ↦ by ext j k; rfl }
    (Real.sqrt M)
    fun z ↦ by
      have hsq : ‖WithLp.toLp 2 (fun j : Fin M ↦ z (batch j))‖ ^ 2 ≤
          (Real.sqrt M * ‖z‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
        calc ∑ j : Fin M, ‖z (batch j)‖ ^ 2
            ≤ ∑ _j : Fin M, ‖z‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hz : ‖z‖ ^ 2 = ∑ i : Fin N, ‖z i‖ ^ 2 := by
                rw [PiLp.norm_sq_eq_of_L2]
              rw [hz]
              exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖z i‖) (Finset.mem_univ (batch j))
          _ = (M : ℝ) * ‖z‖ ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg z))).2

/-- Definitional unfolding of `tupleRestrictBox`. -/
theorem tupleRestrictBox_def {M : ℕ} (batch : Fin M → Fin N) (z : LatentSpace n) :
    tupleRestrictBox batch z = WithLp.toLp 2 fun j : Fin M ↦ z (batch j) := by rfl

/-- Coordinate evaluation of `tupleRestrictBox`. -/
@[simp, grind =]
theorem tupleRestrictBox_apply {M : ℕ} (batch : Fin M → Fin N) (z : LatentSpace n) (j : Fin M) :
    tupleRestrictBox batch z j = z (batch j) := by rfl

/-- Continuous linear tuple sampling operator `S_batch : U →L[ℝ] TupleBlockSpace n batch`. -/
def tupleSamplingOp (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {M : ℕ} (batch : Fin M → Fin N) : U →L[ℝ] TupleBlockSpace n batch :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun j : Fin M ↦ EuclideanSpace ℝ (Fin (n (batch j))))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin M ↦ evalVecCLM (phi (batch j)))

/-- Definitional unfolding of `tupleSamplingOp`. -/
theorem tupleSamplingOp_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {M : ℕ} (batch : Fin M → Fin N) (u : U) :
    tupleSamplingOp phi batch u = WithLp.toLp 2 fun j : Fin M ↦ evalVec (phi (batch j)) u := by
  ext j k
  simp [tupleSamplingOp, evalVecCLM_apply]

/-- Coordinate evaluation of `tupleSamplingOp`. -/
@[simp, grind =]
theorem tupleSamplingOp_apply (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {M : ℕ} (batch : Fin M → Fin N) (u : U) (j : Fin M) :
    tupleSamplingOp phi batch u j = evalVec (phi (batch j)) u := by
  simp [tupleSamplingOp, evalVecCLM_apply]

private lemma norm_sq_tupleSamplingOp_sub
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {M : ℕ} (batch : Fin M → Fin N) (u : U) (z : LatentSpace n) :
    ‖tupleSamplingOp phi batch u - tupleRestrictBox batch z‖ ^ 2 =
      ∑ j : Fin M, ‖evalVec (phi (batch j)) u - z (batch j)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.sub_apply, tupleSamplingOp_apply, tupleRestrictBox_apply]

section CompleteTuple

variable [CompleteSpace U]

/-- Hilbert-space resolvent representer map for tuple-indexed mini-batches with `0 < M`,
`0 < lam`, and `0 < beta`. -/
def tupleRepresenterMap (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {M : ℕ} (batch : Fin M → Fin N) {lam beta : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hbeta : 0 < beta) (z : LatentSpace n) : U :=
  let δ : ℝ := lam * (M : ℝ) / beta
  have hδ : 0 < δ := div_pos (mul_pos hlam (Nat.cast_pos.mpr hM)) hbeta
  (ContinuousLinearMap.posAddSmulEquiv
      ((tupleSamplingOp phi batch).adjoint.comp (tupleSamplingOp phi batch))
      (ContinuousLinearMap.isPositive_adjoint_comp_self _) hδ).symm
    ((tupleSamplingOp phi batch).adjoint (tupleRestrictBox batch z))

/-- Definitional unfolding of `tupleRepresenterMap`. -/
theorem tupleRepresenterMap_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {M : ℕ} (batch : Fin M → Fin N) {lam beta : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hbeta : 0 < beta) (z : LatentSpace n) :
    tupleRepresenterMap phi batch hM hlam hbeta z =
      (ContinuousLinearMap.posAddSmulEquiv
          ((tupleSamplingOp phi batch).adjoint.comp (tupleSamplingOp phi batch))
          (ContinuousLinearMap.isPositive_adjoint_comp_self _)
          (div_pos (mul_pos hlam (Nat.cast_pos.mpr hM)) hbeta)).symm
        ((tupleSamplingOp phi batch).adjoint (tupleRestrictBox batch z)) := by rfl

/-- Continuity of `z ↦ tupleRepresenterMap phi batch hM hlam hbeta z`. -/
theorem continuous_tupleRepresenterMap (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {M : ℕ} (batch : Fin M → Fin N) {lam beta : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hbeta : 0 < beta) :
    Continuous (tupleRepresenterMap phi batch hM hlam hbeta) := by
  have heq : tupleRepresenterMap phi batch hM hlam hbeta =
      (ContinuousLinearMap.posAddSmulEquiv
          ((tupleSamplingOp phi batch).adjoint.comp (tupleSamplingOp phi batch))
          (ContinuousLinearMap.isPositive_adjoint_comp_self _)
          (div_pos (mul_pos hlam (Nat.cast_pos.mpr hM)) hbeta)).symm.toContinuousLinearMap.comp
        ((tupleSamplingOp phi batch).adjoint.comp (tupleRestrictBox batch)) := rfl
  rw [heq]
  exact ContinuousLinearMap.continuous _

/-- Completing-the-square identity in `u` for the proximal tuple mini-batch objective. -/
theorem miniBatchTupleObj_add_prox_eq
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {M : ℕ} (batch : Fin M → Fin N) {lam beta : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hbeta : 0 < beta)
    (gamma : ℝ) (zBar : LatentSpace n) (u : U) (z : LatentSpace n) :
    miniBatchTupleObj phi f y lam beta batch u z + (gamma / 2) * ‖z - zBar‖ ^ 2 =
      miniBatchTupleObj phi f y lam beta batch
          (tupleRepresenterMap phi batch hM hlam hbeta z) z +
        (gamma / 2) * ‖z - zBar‖ ^ 2 +
        (lam / 2) * ‖u - tupleRepresenterMap phi batch hM hlam hbeta z‖ ^ 2 +
        (beta / (2 * (M : ℝ))) *
          ‖tupleSamplingOp phi batch (u - tupleRepresenterMap phi batch hM hlam hbeta z)‖ ^ 2 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set δ : ℝ := lam * (M : ℝ) / beta
  have hδ : 0 < δ := div_pos (mul_pos hlam hMpos) hbeta
  set S := tupleSamplingOp phi batch
  set zB := tupleRestrictBox batch z
  set uHat := tupleRepresenterMap phi batch hM hlam hbeta z
  set v := u - uHat
  set E_adj := ContinuousLinearMap.posAddSmulEquiv (S.adjoint.comp S)
    (ContinuousLinearMap.isPositive_adjoint_comp_self S) hδ
  have hnorm : S.adjoint (S uHat) + δ • uHat = S.adjoint zB := by
    have hE := E_adj.apply_symm_apply (S.adjoint zB)
    simpa only [uHat, tupleRepresenterMap_def, E_adj, S, zB,
      ContinuousLinearMap.posAddSmulEquiv_apply, ContinuousLinearMap.comp_apply] using hE
  have horth : lam * ⟪uHat, v⟫_ℝ + (beta / (M : ℝ)) * ⟪S uHat - zB, S v⟫_ℝ = 0 := by
    have h1 := congrArg (fun x : U ↦ ⟪x, v⟫_ℝ) hnorm
    rw [inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left] at h1
    rw [inner_sub_left]
    have hdiff : ⟪S uHat, S v⟫_ℝ - ⟪zB, S v⟫_ℝ = -δ * ⟪uHat, v⟫_ℝ := by linarith
    rw [hdiff]
    have hcoeff : lam + (beta / (M : ℝ)) * (-δ) = 0 := by
      simp only [δ]
      field_simp [hMpos.ne', hbeta.ne']
      ring
    calc lam * ⟪uHat, v⟫_ℝ + (beta / (M : ℝ)) * (-δ * ⟪uHat, v⟫_ℝ)
        = (lam + (beta / (M : ℝ)) * (-δ)) * ⟪uHat, v⟫_ℝ := by ring
      _ = 0 := by rw [hcoeff, zero_mul]
  have hu_eq : u = uHat + v := by simp [v]
  have hnorm_u : ‖u‖ ^ 2 = ‖uHat‖ ^ 2 + 2 * ⟪uHat, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [hu_eq, norm_add_sq_real]
  have hnorm_Su : ‖S u - zB‖ ^ 2 =
      ‖S uHat - zB‖ ^ 2 + 2 * ⟪S uHat - zB, S v⟫_ℝ + ‖S v‖ ^ 2 := by
    have hsplit : S u - zB = (S uHat - zB) + S v := by
      rw [hu_eq, map_add]
      abel
    rw [hsplit, norm_add_sq_real]
  rw [miniBatchTupleObj_def, miniBatchTupleObj_def,
    ← norm_sq_tupleSamplingOp_sub phi batch u z,
    ← norm_sq_tupleSamplingOp_sub phi batch uHat z]
  change (lam / 2) * ‖u‖ ^ 2 + (beta / (2 * (M : ℝ))) * ‖S u - zB‖ ^ 2 +
      (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (z (batch j)) - y (batch j)) ^ 2 +
      (gamma / 2) * ‖z - zBar‖ ^ 2 =
    (lam / 2) * ‖uHat‖ ^ 2 + (beta / (2 * (M : ℝ))) * ‖S uHat - zB‖ ^ 2 +
      (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (z (batch j)) - y (batch j)) ^ 2 +
      (gamma / 2) * ‖z - zBar‖ ^ 2 +
      (lam / 2) * ‖v‖ ^ 2 + (beta / (2 * (M : ℝ))) * ‖S v‖ ^ 2
  rw [hnorm_u, hnorm_Su]
  have hcross : (lam / 2) * (2 * ⟪uHat, v⟫_ℝ) +
      (beta / (2 * (M : ℝ))) * (2 * ⟪S uHat - zB, S v⟫_ℝ) = 0 := by
    have h1 : (lam / 2) * (2 * ⟪uHat, v⟫_ℝ) +
        (beta / (2 * (M : ℝ))) * (2 * ⟪S uHat - zB, S v⟫_ℝ) =
        lam * ⟪uHat, v⟫_ℝ + (beta / (M : ℝ)) * ⟪S uHat - zB, S v⟫_ℝ := by
      field_simp [hMpos.ne']
    rw [h1, horth]
  linarith

/-- Existence of a constrained minimizer `(uHat, zHat)` for the proximal tuple mini-batch
objective over `Set.univ ×ˢ Optimization.productSet X`. -/
theorem exists_isMinOn_miniBatchTupleObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {M : ℕ} (batch : Fin M → Fin N) {lam beta : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hbeta : 0 < beta) (gamma : ℝ) (zBar : LatentSpace n)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) :
    ∃ uHat : U, ∃ zHat ∈ Optimization.productSet X,
      IsMinOn
        (fun p : U × LatentSpace n ↦
          miniBatchTupleObj phi f y lam beta batch p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) (uHat, zHat) := by
  have hcomp : IsCompact (Optimization.productSet X) := isCompact_productSet hXc
  have hne : (Optimization.productSet X).Nonempty := Optimization.nonempty_productSet_iff.mpr hXn
  let g : LatentSpace n → ℝ := fun z ↦
    miniBatchTupleObj phi f y lam beta batch
        (tupleRepresenterMap phi batch hM hlam hbeta z) z +
      (gamma / 2) * ‖z - zBar‖ ^ 2
  have hcont_u : Continuous (tupleRepresenterMap phi batch hM hlam hbeta) :=
    continuous_tupleRepresenterMap phi batch hM hlam hbeta
  have hcont_norm_u : Continuous fun z : LatentSpace n ↦
      (lam / 2) * ‖tupleRepresenterMap phi batch hM hlam hbeta z‖ ^ 2 :=
    continuous_const.mul (hcont_u.norm.pow 2)
  have hcont_sam : Continuous fun z : LatentSpace n ↦
      (beta / (2 * (M : ℝ))) *
        ∑ j : Fin M,
          ‖evalVec (phi (batch j)) (tupleRepresenterMap phi batch hM hlam hbeta z) -
            z (batch j)‖ ^ 2 := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    have h1 : Continuous fun z : LatentSpace n ↦
        evalVec (phi (batch j)) (tupleRepresenterMap phi batch hM hlam hbeta z) := by
      simp_rw [← evalVecCLM_apply]
      exact (evalVecCLM (phi (batch j))).continuous.comp hcont_u
    have h2 : Continuous fun z : LatentSpace n ↦ z (batch j) :=
      (continuous_apply (batch j)).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
    exact (h1.sub h2).norm.pow 2
  have hcont_loss : ContinuousOn
      (fun z : LatentSpace n ↦
        (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (z (batch j)) - y (batch j)) ^ 2)
      (Optimization.productSet X) := by
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
    have hcoord : Continuous fun z : LatentSpace n ↦ z (batch j) :=
      (continuous_apply (batch j)).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
    have hmaps : MapsTo (fun z : LatentSpace n ↦
      z (batch j)) (Optimization.productSet X) (X (batch j)) :=
      fun z hz ↦ (Optimization.mem_productSet_iff.mp hz) (batch j)
    exact (((hf (batch j)).comp hcoord.continuousOn hmaps).sub continuousOn_const).pow 2
  have hcont_prox : Continuous fun z : LatentSpace n ↦ (gamma / 2) * ‖z - zBar‖ ^ 2 :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hcont_g : ContinuousOn g (Optimization.productSet X) := by
    have hfun : g = fun z : LatentSpace n ↦
        (lam / 2) * ‖tupleRepresenterMap phi batch hM hlam hbeta z‖ ^ 2 +
          (beta / (2 * (M : ℝ))) *
            ∑ j : Fin M,
              ‖evalVec (phi (batch j)) (tupleRepresenterMap phi batch hM hlam hbeta z) -
                z (batch j)‖ ^ 2 +
          (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (z (batch j)) - y (batch j)) ^ 2 +
          (gamma / 2) * ‖z - zBar‖ ^ 2 := by
      ext z
      simp [g, miniBatchTupleObj_def]
    rw [hfun]
    exact ((hcont_norm_u.continuousOn.add hcont_sam.continuousOn).add hcont_loss).add
      hcont_prox.continuousOn
  obtain ⟨zHat, hzHat, hmin_g⟩ := hcomp.exists_isMinOn hne hcont_g
  refine ⟨tupleRepresenterMap phi batch hM hlam hbeta zHat, zHat, hzHat, fun p hp ↦ ?_⟩
  rcases hp with ⟨_, hpz⟩
  change miniBatchTupleObj phi f y lam beta batch
      (tupleRepresenterMap phi batch hM hlam hbeta zHat) zHat + (gamma / 2) * ‖zHat - zBar‖ ^ 2 ≤
    miniBatchTupleObj phi f y lam beta batch p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2
  rw [miniBatchTupleObj_add_prox_eq phi f y batch hM hlam hbeta gamma zBar p.1 p.2]
  have h1 : 0 ≤ (lam / 2) * ‖p.1 - tupleRepresenterMap phi batch hM hlam hbeta p.2‖ ^ 2 := by
    positivity
  have h2 : 0 ≤ (beta / (2 * (M : ℝ))) *
      ‖tupleSamplingOp phi batch (p.1 - tupleRepresenterMap phi batch hM hlam hbeta p.2)‖ ^ 2 := by
    positivity
  have hle : g zHat ≤ g p.2 := hmin_g hpz
  dsimp [g] at hle
  linarith

/-- Existence and uniqueness of the constrained proximal minimizer for `miniBatchTupleObj` when
`U_f * H_f < gamma`. -/
theorem existsUnique_isMinOn_miniBatchTupleObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    {M : ℕ} (batch : Fin M → Fin N) {lam beta gamma : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) (zBar : LatentSpace n) :
    ∃! p : U × LatentSpace n, p ∈ Set.univ ×ˢ Optimization.productSet X ∧
      IsMinOn
        (fun q : U × LatentSpace n ↦
          miniBatchTupleObj phi f y lam beta batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p := by
  have hcont : ∀ i, ContinuousOn (f i) (X i) := fun i ↦
    (hf.2.2.1 i).continuous.continuousOn
  obtain ⟨uHat, zHat, hzHat, hmin⟩ :=
    exists_isMinOn_miniBatchTupleObj phi f y batch hM hlam hbeta gamma zBar hXc hXn hcont
  have hwc := isBivariateWeaklyConvexOn_miniBatchTupleObj phi (lam := lam) hbeta.le hXconv hf batch
  refine ⟨(uHat, zHat), ⟨⟨Set.mem_univ _, hzHat⟩, hmin⟩, ?_⟩
  rintro ⟨u', z'⟩ ⟨⟨_, hz'⟩, hmin'⟩
  obtain ⟨hu_eq, hz_eq⟩ := unique_isMinOn_of_isBivariateWeaklyConvexOn hlam hgamma hwc
    hz' hzHat hmin' hmin
  exact Prod.ext hu_eq hz_eq

/-- Existence of a constrained proximal minimizer for the full-sample `relaxedObj` over
`Set.univ ×ˢ Optimization.productSet X`. -/
theorem exists_isMinOn_relaxedObj (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (rho : ℝ) (zBar : LatentSpace n)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) :
    ∃ uHat : U, ∃ zHat ∈ Optimization.productSet X,
      IsMinOn
        (fun p : U × LatentSpace n ↦
          relaxedObj phi f y lam beta p.1 p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) (uHat, zHat) := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  obtain ⟨uHat, zHat, hzHat, hmin⟩ :=
    exists_isMinOn_miniBatchObj phi f y hlam hbeta huniv rho zBar hXc hXn hf
  refine ⟨uHat, zHat, hzHat, ?_⟩
  have hfun : (fun p : U × LatentSpace n ↦
      relaxedObj phi f y lam beta p.1 p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2) =
      fun p : U × LatentSpace n ↦
        miniBatchObj phi f y lam beta Finset.univ p.1 p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2 := by
    ext p
    simp [miniBatchObj_univ]
  rw [hfun]
  exact hmin

/-- Existence and uniqueness of the constrained proximal minimizer for `relaxedObj` when
`U_f * H_f < rho`. -/
theorem existsUnique_isMinOn_relaxedObj (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    {lam beta rho : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : U_f * H_f < rho)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) (zBar : LatentSpace n) :
    ∃! p : U × LatentSpace n, p ∈ Set.univ ×ˢ Optimization.productSet X ∧
      IsMinOn
        (fun q : U × LatentSpace n ↦
          relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p := by
  have hcont : ∀ i, ContinuousOn (f i) (X i) := fun i ↦
    (hf.2.2.1 i).continuous.continuousOn
  obtain ⟨uHat, zHat, hzHat, hmin⟩ :=
    exists_isMinOn_relaxedObj hN phi f y hlam hbeta rho zBar hXc hXn hcont
  have hwc := isBivariateWeaklyConvexOn_relaxedObj phi (lam := lam) hbeta.le hXconv hf
  refine ⟨(uHat, zHat), ⟨⟨Set.mem_univ _, hzHat⟩, hmin⟩, ?_⟩
  rintro ⟨u', z'⟩ ⟨⟨_, hz'⟩, hmin'⟩
  obtain ⟨hu_eq, hz_eq⟩ := unique_isMinOn_of_isBivariateWeaklyConvexOn hlam hrho hwc
    hz' hzHat hmin' hmin
  exact Prod.ext hu_eq hz_eq

end CompleteTuple

end TupleAndFullMinimizers

end Papers.arxiv_2306_00307
