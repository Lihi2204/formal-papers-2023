module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some generalizations of
   Hadamard's inversion theorem beyond differentiability", arXiv:2309.12277v1,
   https://arxiv.org/abs/2309.12277v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import Papers.arxiv_2309_12277.Defs

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2309_12277.CoderivativeRegularity
import Papers.arxiv_2309_12277.Section1
import Papers.arxiv_2309_12277.Section2A
import Papers.arxiv_2309_12277.Section2B

/-!
# Global Invertibility via Pairs of Convex Compacta (Section 3)

Formalization of Section 3 (`Pall2.tex:1252-1517`) of Amos Uderzo, *"On some generalizations of
Hadamard's inversion theorem beyond differentiability"* (`arXiv:2309.12277`, `Pall2.tex`),
under standard Lean axioms only:

1. **Hörmander quotient and coquasiderivative calculus (`Pall2.tex:1258-1386`)**: scaling of
   `subdiffZero`, positive homogeneity of the scalarized coquasiderivative `sqdcoder` and the
   $\stardif$-coquasiderivative `starcoder`, compactness and convexity of `starcoder` values, and
   vanishing at `w = 0`.
2. **Scalarly d.s. regularity and coderivative inclusion (`Pall2.tex:1387-1446`)**: positive
   homogeneity, global Lipschitz continuity, everywhere scalar quasidifferentiability of
   scalarly d.s. maps, and the inclusion
   `innerRegularCoderivative (fun z ↦ {g z}) x (g x) w ⊆ starcoder g x w`.
3. **Linear openness of scalarly d.s. mappings (`pro:scadslop`, `Pall2.tex:1393-1446`)**:
   direct proof of `flatStarZero h ≤ lopBound h 0` and `isLinearlyOpenAround h 0` via
   `ofReal_le_lopBound_of_innerRegularCoderivative_bound`.
4. **Global invertibility (`thm:gloinvconvcomp`, `Pall2.tex:1452-1499`) & Remark
   (`Pall2.tex:1501-1517`)**: translation invariance of `lopBound` and `injBound`, global
   Lipschitz invertibility via `globallyInvertible_of_stronglyRegular_estimators` (both general
   and nontrivial `LipschitzWith` forms), local Lipschitz regularity of `f` under scalarly d.s.
   estimators, and a nonsmooth joint non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2309.12277».coe_nnreal_smul_convexBody`,
  `Papers.«arxiv-2309.12277».subdiffZero_smul_of_pos`,
  `Papers.«arxiv-2309.12277».subdiffZero_const_mul`,
  `Papers.«arxiv-2309.12277».sqdcoder_zero`,
  `Papers.«arxiv-2309.12277».sqdcoder_smul_of_pos`,
  `Papers.«arxiv-2309.12277».starcoder_zero`,
  `Papers.«arxiv-2309.12277».starcoder_smul_of_pos`,
  `Papers.«arxiv-2309.12277».isCompact_starcoder`,
  `Papers.«arxiv-2309.12277».convex_starcoder`
- `Papers.«arxiv-2309.12277».isPositivelyHomogeneous_of_scalarly_ds`,
  `Papers.«arxiv-2309.12277».lipschitz_of_isSublinear`,
  `Papers.«arxiv-2309.12277».lipschitz_of_scalarly_ds`,
  `Papers.«arxiv-2309.12277».continuous_of_scalarly_ds`,
  `Papers.«arxiv-2309.12277».locallyLipschitzAt_of_scalarly_ds`,
  `Papers.«arxiv-2309.12277».isScalarlyQuasidiffAt_of_scalarly_ds`,
  `Papers.«arxiv-2309.12277».innerRegularCoderivative_subset_starcoder`
- `Papers.«arxiv-2309.12277».le_lopBound_of_scalarly_ds_condC`,
  `Papers.«arxiv-2309.12277».isLinearlyOpenAround_of_scalarly_ds_flatStarZero_pos`
- `Papers.«arxiv-2309.12277».lopBound_add_comp_sub_const`,
  `Papers.«arxiv-2309.12277».injBound_add_comp_sub_const`,
  `Papers.«arxiv-2309.12277».globallyInvertible_of_starcoder_pos`,
  `Papers.«arxiv-2309.12277».globallyInvertible_of_starcoder_pos_of_nontrivial`,
  `Papers.«arxiv-2309.12277».locallyLipschitz_of_scalarly_ds_estimators`,
  `Papers.«arxiv-2309.12277».starcoder_globalInversion_witness`

## Source correspondence

Corresponds to Section `\ref{Sect:3}` (`Pall2.tex:1252-1517`), including the scaling remark
(`Pall2.tex:1305-1325`), Definition `\ref{def:starcoqdder}` properties (`Pall2.tex:1356-1368`),
Condition `(C)` (`Pall2.tex:1372-1386`), Proposition `\ref{pro:scadslop}` (`Pall2.tex:1393-1446`),
Theorem `\ref{thm:gloinvconvcomp}` (`Pall2.tex:1452-1499`), and the concluding remark
(`Pall2.tex:1501-1517`) of `Pall2.tex` (`arXiv:2309.12277`).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2309_12277

/-! ### 1. Hörmander Quotient and Coquasiderivative Properties (`Pall2.tex:1258-1386`) -/

section CoquasiderivativeProperties

/-- Nonnegative scalar multiplication on a `ConvexBody` scales its underlying set by `(c : ℝ)`. -/
theorem coe_nnreal_smul_convexBody {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] (c : ℝ≥0) (K : ConvexBody E) :
    ((c • K : ConvexBody E) : Set E) = (c : ℝ) • (K : Set E) := by
  rw [ConvexBody.coe_smul']
  ext x
  simp only [Set.mem_smul_set, NNReal.smul_def]

/-- Positive scalar multiplication of a sublinear functional scales its Minkowski dual body
`subdiffZero p hp` by `(c : ℝ≥0)`. -/
theorem subdiffZero_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : Subadditive.IsSublinear p)
    {c : ℝ} (hc : 0 < c) :
    subdiffZero (fun v ↦ c * p v) (hp.smul_of_nonneg hc.le) =
      NNReal.mk c hc.le • subdiffZero p hp := by
  ext u
  rw [coe_nnreal_smul_convexBody]
  simp only [SetLike.mem_coe, mem_subdiffZero_iff, Set.mem_smul_set, NNReal.coe_mk]
  constructor
  · intro hu
    refine ⟨c⁻¹ • u, fun v ↦ ?_, smul_inv_smul₀ hc.ne' u⟩
    rw [real_inner_smul_left]
    exact (inv_mul_le_iff₀ hc).2 (hu v)
  · rintro ⟨w, hw, rfl⟩ v
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hw v) hc.le

/-- `ℝ≥0`-indexed scaling laws for `subdiffZero`: underlying-set scaling and body equality for
`0 < c : ℝ≥0` (`Pall2.tex:1311-1319`). -/
theorem subdiffZero_smul_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : Subadditive.IsSublinear p)
    {c : ℝ≥0} (hc : 0 < c) :
    ((c • subdiffZero p hp : ConvexBody E) : Set E) =
        (c : ℝ) • (subdiffZero p hp : Set E) ∧
      subdiffZero (fun v ↦ (c : ℝ) * p v) (hp.smul_of_nonneg c.coe_nonneg) =
        c • subdiffZero p hp :=
  ⟨coe_nnreal_smul_convexBody c (subdiffZero p hp), subdiffZero_const_mul hp hc⟩

private lemma isSublinear_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    Subadditive.IsSublinear (0 : E → ℝ) :=
  ⟨Subadditive.zero, fun _ _ _ ↦ by simp⟩

private lemma subdiffZero_zero_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    subdiffZero (0 : E → ℝ) isSublinear_zero = 0 := by
  ext u
  rw [ConvexBody.coe_zero, show (0 : Set E) = {0} from rfl]
  simp only [SetLike.mem_coe, mem_subdiffZero_iff, Pi.zero_apply, Set.mem_singleton_iff]
  constructor
  · intro hu
    have h1 := hu u
    have h2 := hu (-u)
    rw [inner_neg_right] at h2
    have hnorm : ‖u‖ ^ 2 = 0 := by
      have : ⟪u, u⟫_ℝ = 0 := le_antisymm h1 (by linarith)
      rwa [real_inner_self_eq_norm_sq] at this
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · rintro rfl v
    simp

/-- At `w = 0`, the scalarized coquasiderivative vanishes: `sqdcoder g xBar 0 = 0`. -/
theorem sqdcoder_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : E → F) (xBar : E) :
    sqdcoder g xBar 0 = 0 := by
  have hdir : ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪(0 : F), g x⟫_ℝ)
      ((0 : E → ℝ) v - (0 : E → ℝ) v) xBar v := fun v ↦ by
    simpa [inner_zero_left] using Optimization.hasDirDerivAt_const 0 xBar v
  rw [sqdcoder_eq_mkHormander isSublinear_zero isSublinear_zero hdir,
    subdiffZero_zero_eq, zero_def_hormander]

/-- At `w = 0`, the $\stardif$-coquasiderivative collapses to `{0}`:
`starcoder g xBar 0 = {0}`. -/
theorem starcoder_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : E → F) (xBar : E) :
    starcoder g xBar 0 = {0} := by
  rw [starcoder_def, sqdcoder_zero, zero_def_hormander, minkowskiDiffHormander_mk,
    ConvexBody.coe_zero, show (0 : Set E) = {0} from rfl, Set.minkowskiSub_singleton_zero]

/-- Pointwise positive homogeneity of `sqdcoder g xBar` at any direction `w` admitting a
Demyanov–Rubinov representation (`Pall2.tex:1305-1325`). -/
theorem sqdcoder_smul_of_pos_at {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : E → F) (xBar : E) {lam : ℝ} (hlam : 0 < lam) {w : F}
    (hw : ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪w, g x⟫_ℝ) (gp v - gm v) xBar v) :
    sqdcoder g xBar (lam • w) = NNReal.mk lam hlam.le • sqdcoder g xBar w := by
  obtain ⟨gp, gm, hgp, hgm, hdir⟩ := hw
  have hgp_l : Subadditive.IsSublinear (fun v ↦ lam * gp v) := hgp.smul_of_nonneg hlam.le
  have hgm_l : Subadditive.IsSublinear (fun v ↦ lam * gm v) := hgm.smul_of_nonneg hlam.le
  have hdir_l : ∀ v : E, Optimization.HasDirDerivAt (fun x ↦ ⟪lam • w, g x⟫_ℝ)
      ((fun u ↦ lam * gp u) v - (fun u ↦ lam * gm u) v) xBar v := fun v ↦ by
    have heq : (fun x ↦ ⟪lam • w, g x⟫_ℝ) = fun x ↦ lam * ⟪w, g x⟫_ℝ :=
      funext fun x ↦ real_inner_smul_left w (g x) lam
    rw [heq, show lam * gp v - lam * gm v = lam * (gp v - gm v) by ring]
    exact (hdir v).const_mul lam
  rw [sqdcoder_eq_mkHormander hgp_l hgm_l hdir_l,
    sqdcoder_eq_mkHormander hgp hgm hdir,
    subdiffZero_const_mul hgp hlam, subdiffZero_const_mul hgm hlam,
    nnreal_smul_mkHormander]

/-- Positive homogeneity of the scalarized coquasiderivative `sqdcoder g xBar` for scalarly
quasidifferentiable `g` (`Pall2.tex:1305-1325`). -/
theorem sqdcoder_smul_of_pos {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {xBar : E} (hg : isScalarlyQuasidiffAt g xBar)
    {lam : ℝ} (hlam : 0 < lam) (w : F) :
    sqdcoder g xBar (lam • w) = NNReal.mk lam hlam.le • sqdcoder g xBar w :=
  sqdcoder_smul_of_pos_at g xBar hlam (isScalarlyQuasidiffAt_iff.mp hg w)

/-- Positive homogeneity of the $\stardif$-coquasiderivative `starcoder g xBar`
(`Pall2.tex:1367-1368`). -/
theorem starcoder_smul_of_pos {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {xBar : E} (hg : isScalarlyQuasidiffAt g xBar)
    {lam : ℝ} (hlam : 0 < lam) (w : F) :
    starcoder g xBar (lam • w) = lam • starcoder g xBar w := by
  obtain ⟨gp, gm, hgp, hgm, hdir⟩ := isScalarlyQuasidiffAt_iff.mp hg w
  rw [starcoder_def, sqdcoder_smul_of_pos hg hlam w, sqdcoder_eq_mkHormander hgp hgm hdir,
    nnreal_smul_mkHormander, minkowskiDiffHormander_mk,
    coe_nnreal_smul_convexBody, coe_nnreal_smul_convexBody, NNReal.coe_mk,
    ← Set.smul_minkowskiSub hlam, ← starcoder_eq_minkowskiSub hgp hgm hdir]

/-- Every value `starcoder g xBar w` is compact (`Pall2.tex:1358`). -/
theorem isCompact_starcoder {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {xBar : E} (hg : isScalarlyQuasidiffAt g xBar) (w : F) :
    IsCompact (starcoder g xBar w) := by
  obtain ⟨gp, gm, hgp, hgm, hdir⟩ := isScalarlyQuasidiffAt_iff.mp hg w
  rw [starcoder_eq_minkowskiSub hgp hgm hdir]
  exact (subdiffZero gp hgp).isCompact.minkowskiSub (subdiffZero gm hgm).nonempty

/-- Every value `starcoder g xBar w` is convex (`Pall2.tex:1358`). -/
theorem convex_starcoder {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {xBar : E} (hg : isScalarlyQuasidiffAt g xBar) (w : F) :
    Convex ℝ (starcoder g xBar w) := by
  obtain ⟨gp, gm, hgp, hgm, hdir⟩ := isScalarlyQuasidiffAt_iff.mp hg w
  rw [starcoder_eq_minkowskiSub hgp hgm hdir]
  exact (subdiffZero gp hgp).convex.minkowskiSub (subdiffZero gm hgm : Set E)

/-- Every value `starcoder g xBar w` is closed (`Pall2.tex:1358`). -/
theorem isClosed_starcoder {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {xBar : E} (hg : isScalarlyQuasidiffAt g xBar) (w : F) :
    IsClosed (starcoder g xBar w) :=
  (isCompact_starcoder hg w).isClosed

end CoquasiderivativeProperties

/-! ### 2. Scalarly d.s. Regularity, Quasidifferentiability & Coderivative Inclusion -/

section ScalarlyDSRegularity

/-- Every scalarly d.s. mapping `h : E → F` is positively homogeneous. -/
theorem isPositivelyHomogeneous_of_scalarly_ds
    {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {h : E → F}
    (hds : ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h v⟫_ℝ = gp v - gm v) :
    isPositivelyHomogeneous h := by
  rw [isPositivelyHomogeneous_iff]
  intro lam hlam x
  let w : F := h (lam • x) - lam • h x
  obtain ⟨gp, gm, hgp, hgm, hw⟩ := hds w
  have hinner : ⟪w, w⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_sub_right, real_inner_smul_right, hw (lam • x), hw x,
      hgp.map_smul_of_nonneg hlam x, hgm.map_smul_of_nonneg hlam x]
    ring
  rw [real_inner_self_eq_norm_sq] at hinner
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))

/-- Every sublinear functional on a finite-dimensional real inner product space is globally
Lipschitz continuous. -/
theorem lipschitz_of_isSublinear
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ} (hp : Subadditive.IsSublinear p) :
    ∃ K : ℝ≥0, LipschitzWith K p := by
  have hne : (p '' Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨p 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hcomp : IsCompact (p '' Metric.closedBall (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).image (isSublinear_continuous hp)
  let C : ℝ := sSup (p '' Metric.closedBall (0 : E) 1)
  have hC : 0 ≤ C := by
    rw [← hp.map_zero]
    exact le_csSup hcomp.bddAbove ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hbd : ∀ v : E, p v ≤ C * ‖v‖ := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hp.map_zero]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_mem : ‖v‖⁻¹ • v ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hpu : p (‖v‖⁻¹ • v) ≤ C := le_csSup hcomp.bddAbove ⟨_, hu_mem, rfl⟩
      calc p v = p (‖v‖ • (‖v‖⁻¹ • v)) := by rw [smul_inv_smul₀ hv_pos.ne']
        _ = ‖v‖ * p (‖v‖⁻¹ • v) := hp.map_smul_of_nonneg hv_pos.le _
        _ ≤ ‖v‖ * C := mul_le_mul_of_nonneg_left hpu hv_pos.le
        _ = C * ‖v‖ := mul_comm _ _
  let K : ℝ≥0 := ⟨C, hC⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, show (K : ℝ) = C from rfl, abs_sub_le_iff]
  exact ⟨(hp.subadditive.sub_le x y).trans (hbd (x - y)),
    (hp.subadditive.sub_le y x).trans ((hbd (y - x)).trans_eq (by rw [norm_sub_rev]))⟩

/-- Every scalarly d.s. mapping between finite-dimensional real inner product spaces is globally
Lipschitz continuous (`Pall2.tex:1420-1422`). -/
theorem lipschitz_of_scalarly_ds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E → F}
    (hds : ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h v⟫_ℝ = gp v - gm v) :
    ∃ K : ℝ≥0, LipschitzWith K h := by
  let b := stdOrthonormalBasis ℝ F
  have hcomp : ∀ i : Fin (Module.finrank ℝ F), ∃ K : ℝ≥0,
      LipschitzWith K (fun v : E ↦ ⟪b i, h v⟫_ℝ) := fun i ↦ by
    obtain ⟨gp, gm, hgp, hgm, hw⟩ := hds (b i)
    obtain ⟨Kp, hKp⟩ := lipschitz_of_isSublinear hgp
    obtain ⟨Km, hKm⟩ := lipschitz_of_isSublinear hgm
    refine ⟨Kp + Km, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, hw x, hw y, NNReal.coe_add]
    calc |(gp x - gm x) - (gp y - gm y)|
        = |(gp x - gp y) - (gm x - gm y)| := by ring_nf
      _ ≤ |gp x - gp y| + |gm x - gm y| := abs_sub _ _
      _ ≤ (Kp : ℝ) * dist x y + (Km : ℝ) * dist x y :=
          add_le_add (by simpa [Real.dist_eq] using hKp.dist_le_mul x y)
            (by simpa [Real.dist_eq] using hKm.dist_le_mul x y)
      _ = ((Kp : ℝ) + (Km : ℝ)) * dist x y := (add_mul _ _ _).symm
  choose Ki hKi using hcomp
  refine ⟨∑ i : Fin (Module.finrank ℝ F), Ki i, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, ← b.sum_repr' (h x - h y)]
  calc ‖∑ i : Fin (Module.finrank ℝ F), ⟪b i, h x - h y⟫_ℝ • b i‖
      ≤ ∑ i : Fin (Module.finrank ℝ F), ‖⟪b i, h x - h y⟫_ℝ • b i‖ := norm_sum_le _ _
    _ = ∑ i : Fin (Module.finrank ℝ F), |⟪b i, h x⟫_ℝ - ⟪b i, h y⟫_ℝ| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one i, mul_one, inner_sub_right]
    _ ≤ ∑ i : Fin (Module.finrank ℝ F), (Ki i : ℝ) * dist x y :=
        Finset.sum_le_sum fun i _ ↦ by simpa [Real.dist_eq] using (hKi i).dist_le_mul x y
    _ = (∑ i : Fin (Module.finrank ℝ F), (Ki i : ℝ)) * dist x y := (Finset.sum_mul _ _ _).symm
    _ = ((∑ i : Fin (Module.finrank ℝ F), Ki i : ℝ≥0) : ℝ) * dist x y := by push_cast; rfl

/-- Every scalarly d.s. mapping between finite-dimensional real inner product spaces is continuous
(`Pall2.tex:1420-1422`). -/
theorem continuous_of_scalarly_ds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E → F}
    (hds : ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h v⟫_ℝ = gp v - gm v) :
    Continuous h :=
  let ⟨_, hLip⟩ := lipschitz_of_scalarly_ds hds
  hLip.continuous

/-- Every scalarly d.s. mapping between finite-dimensional real inner product spaces is locally
Lipschitz at every point (`Pall2.tex:1420-1422`). -/
theorem locallyLipschitzAt_of_scalarly_ds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E → F}
    (hds : ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h v⟫_ℝ = gp v - gm v)
    (x : E) :
    VariationalAnalysis.LocallyLipschitzAt h x :=
  let ⟨_, hLip⟩ := lipschitz_of_scalarly_ds hds
  hLip.locallyLipschitzAt x

private lemma isSublinear_rightDirDeriv_of_isSublinear
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : E → ℝ} (hq : Subadditive.IsSublinear q) (x : E) :
    Subadditive.IsSublinear (TauCeti.rightDirDeriv q x) ∧
      ∀ v : E, Optimization.HasDirDerivAt q (TauCeti.rightDirDeriv q x v) x v := by
  have hq_conv : ConvexOn ℝ Set.univ q := isSublinear_convexOn hq
  refine ⟨⟨fun u w ↦ ?_,
      fun c v hc ↦ TauCeti.rightDirDeriv_smul_of_nonneg q x v hc⟩, fun v ↦ ?_⟩
  · have hrad :
        ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → x + t • u ∈ (Set.univ : Set E) :=
      fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩
    simpa only [TauCeti.rightDirDerivOn_univ] using
      TauCeti.rightDirDerivOn_add_le hq_conv hrad u w
  · exact Optimization.hasDirDerivAt_iff_tendsto.2 <| by
      simpa only [TauCeti.rightDirDerivOn_univ] using
        TauCeti.tendsto_rightDirDerivOn hq_conv (Set.mem_univ x)
          ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩

/-- Every scalarly d.s. mapping is scalarly quasidifferentiable at every point
(`Pall2.tex:1419-1420`). -/
theorem isScalarlyQuasidiffAt_of_scalarly_ds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {h : E → F}
    (hds : ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h v⟫_ℝ = gp v - gm v)
    (x : E) :
    isScalarlyQuasidiffAt h x := by
  rw [isScalarlyQuasidiffAt_iff]
  intro w
  obtain ⟨gp, gm, hgp, hgm, hw⟩ := hds w
  obtain ⟨hgp', hgp_dir⟩ := isSublinear_rightDirDeriv_of_isSublinear hgp x
  obtain ⟨hgm', hgm_dir⟩ := isSublinear_rightDirDeriv_of_isSublinear hgm x
  refine ⟨TauCeti.rightDirDeriv gp x, TauCeti.rightDirDeriv gm x, hgp', hgm', fun v ↦ ?_⟩
  have heq : (fun z ↦ ⟪w, h z⟫_ℝ) = gp - gm := funext hw
  rw [heq]
  exact (hgp_dir v).sub (hgm_dir v)

/-- Regular coderivative inclusion into the $\stardif$-coquasiderivative (`[Uder07]`):
for a mapping `g : E → F` that is locally Lipschitz and scalarly quasidifferentiable at `x`,
`innerRegularCoderivative (fun z ↦ {g z}) x (g x) w ⊆ starcoder g x w` for every `w : F`. -/
theorem innerRegularCoderivative_subset_starcoder
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} {x : E}
    (hg_lip : VariationalAnalysis.LocallyLipschitzAt g x)
    (hg_qd : isScalarlyQuasidiffAt g x) (w : F) :
    VariationalAnalysis.innerRegularCoderivative (fun z ↦ {g z}) x (g x) w ⊆
      starcoder g x w := by
  intro u hu
  have hu_fre :
      u ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (⟪w, g z⟫_ℝ : EReal)) x :=
    (mem_innerRegularCoderivative_iff_mem_innerFrechetSubdiff_inner hg_lip w).1 hu
  obtain ⟨gp, gm, hgp, hgm, hdir⟩ := isScalarlyQuasidiffAt_iff.mp hg_qd w
  rw [starcoder_eq_minkowskiSub hgp hgm hdir, Set.mem_minkowskiSub]
  intro b hb
  rw [SetLike.mem_coe, mem_subdiffZero_iff] at hb ⊢
  intro v
  have huv : ⟪u, v⟫_ℝ ≤ gp v - gm v := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let ε : ℝ := η / (‖v‖ + 1)
    have hε : 0 < ε := div_pos hη (by positivity)
    obtain ⟨_, _, hfre⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hu_fre
    obtain ⟨δ, hδ, hball⟩ := hfre ε hε
    have htend : Tendsto (fun t : ℝ ↦ (⟪w, g (x + t • v)⟫_ℝ - ⟪w, g x⟫_ℝ) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (gp v - gm v)) :=
      Optimization.hasDirDerivAt_iff_tendsto.1 (hdir v)
    have hle_slope : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ⟪u, v⟫_ℝ - ε * ‖v‖ ≤ (⟪w, g (x + t • v)⟫_ℝ - ⟪w, g x⟫_ℝ) / t := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by positivity : 0 < ‖v‖ + 1))] with t ht
      have ht_pos : 0 < t := ht.1
      have hnorm : ‖(x + t • v) - x‖ < δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖v‖ ≤ (δ / (‖v‖ + 1)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
          _ < (δ / (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hδ (by positivity))
          _ = δ := div_mul_cancel₀ δ (by positivity)
      have h1 := hball (x + t • v) hnorm
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff, add_sub_cancel_left,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
      rw [le_div_iff₀ ht_pos]
      linarith
    have hle_lim : ⟪u, v⟫_ℝ - ε * ‖v‖ ≤ gp v - gm v :=
      ge_of_tendsto htend hle_slope
    have hεv : ε * ‖v‖ ≤ η := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [inner_add_left]
  linarith [hb v]

end ScalarlyDSRegularity

/-! ### 3. Proposition `pro:scadslop` (`Pall2.tex:1393-1446`) -/

section PropositionScadslop

private lemma isScalarlyQuasidiffAt_zero_of_posHom_scalarly_ds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {h : E → F} (hph : isPositivelyHomogeneous h)
    (hds : ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h v⟫_ℝ = gp v - gm v) :
    isScalarlyQuasidiffAt h 0 := by
  rw [isScalarlyQuasidiffAt_iff]
  intro w
  obtain ⟨gp, gm, hgp, hgm, hw⟩ := hds w
  refine ⟨gp, gm, hgp, hgm, fun v ↦ Optimization.hasDirDerivAt_iff_tendsto.2 ?_⟩
  have hph' := isPositivelyHomogeneous_iff.mp hph
  have h0 : h 0 = 0 := by simpa using hph' 0 le_rfl 0
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  rw [zero_add, hph' t ht_pos.le v, h0, inner_zero_right, sub_zero,
    real_inner_smul_right, mul_div_cancel_left₀ _ ht_pos.ne', hw v]

/-- Quantitative linear-openness lower bound from Condition `(C)` (`Pall2.tex`, Proposition
`\ref{pro:scadslop}`, `Pall2.tex:1393-1409`): `flatStarZero h ≤ lopBound h 0` unconditionally
(including `flatStarZero h = 0` and `flatStarZero h = ⊤`). -/
theorem le_lopBound_of_scalarly_ds_condC
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E → F}
    (hph : isPositivelyHomogeneous h)
    (hds : ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h v⟫_ℝ = gp v - gm v)
    (hC : satisfiesCondC h 0) :
    flatStarZero h ≤ lopBound h 0 := by
  refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · exact zero_le
  · have hq_top : q ≠ ⊤ := (hq.trans_le le_top).ne
    have hc : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    let c : ℝ := q.toReal
    have hq_eq : ENNReal.ofReal c = q := ENNReal.ofReal_toReal hq_top
    have hc_lt : ENNReal.ofReal c < flatStarZero h := hq_eq.symm ▸ hq
    let O : Set E := (Metric.closedBall (0 : E) c)ᶜ
    have hO_open : IsOpen O := isClosed_closedBall.isOpen_compl
    have hO_sub : SetValuedMap.image (starcoder h 0) (Metric.sphere (0 : F) 1) ⊆ O := by
      intro u hu
      have hdist_lt : ENNReal.ofReal c < edist (0 : E) u := by
        rw [flatStarZero_def] at hc_lt
        exact hc_lt.trans_le (Metric.infEDist_le_edist_of_mem hu)
      rw [edist_dist, dist_zero_left] at hdist_lt
      intro hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hdist_lt.not_ge (ENNReal.ofReal_le_ofReal hmem)
    obtain ⟨_, _, _, hcond⟩ := satisfiesCondC_iff.mp hC
    obtain ⟨δ, hδ, hball⟩ := hcond O hO_open hO_sub
    have hcont : Continuous h := continuous_of_scalarly_ds hds
    have hbd : ∀ z ∈ Metric.closedBall (0 : E) δ, ∀ w ∈ Metric.sphere (0 : F) 1,
        ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {h t}) z (h z) w,
          c ≤ ‖u‖ := by
      intro z hz w hw u hu
      have hz_qd : isScalarlyQuasidiffAt h z := by
        rcases eq_or_ne z 0 with rfl | _
        · exact isScalarlyQuasidiffAt_zero_of_posHom_scalarly_ds hph hds
        · exact isScalarlyQuasidiffAt_of_scalarly_ds hds z
      have hu_star : u ∈ starcoder h z w :=
        innerRegularCoderivative_subset_starcoder
          (locallyLipschitzAt_of_scalarly_ds hds z) hz_qd w hu
      have hu_O : u ∈ O := hball z hz (SetValuedMap.mem_image_iff.mpr ⟨w, hw, hu_star⟩)
      have hnot : ¬ ‖u‖ ≤ c := by
        intro hle
        exact hu_O (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
      exact le_of_not_ge hnot
    rw [← hq_eq]
    exact ofReal_le_lopBound_of_innerRegularCoderivative_bound
      (Metric.closedBall_mem_nhds 0 hδ) hcont.continuousOn hc hbd

/-- **Proposition `pro:scadslop`** (`Pall2.tex:1393-1446`, proved directly under standard Lean
axioms): a positively homogeneous scalarly d.s. map satisfying Condition `(C)` around `0` with
`0 < flatStarZero h` is linearly open around `0` and satisfies `flatStarZero h ≤ lopBound h 0`. -/
theorem isLinearlyOpenAround_of_scalarly_ds_flatStarZero_pos
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {h : E → F}
    (hph : isPositivelyHomogeneous h)
    (hds : ∀ w : F, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h v⟫_ℝ = gp v - gm v)
    (hC : satisfiesCondC h 0)
    (hflat : 0 < flatStarZero h) :
    isLinearlyOpenAround h 0 ∧ flatStarZero h ≤ lopBound h 0 := by
  have hle : flatStarZero h ≤ lopBound h 0 := le_lopBound_of_scalarly_ds_condC hph hds hC
  exact ⟨(lopBound_pos_iff h 0).mp (hflat.trans_le hle), hle⟩

end PropositionScadslop

/-! ### 4. Theorem `thm:gloinvconvcomp` and Remark (`Pall2.tex:1452-1517`) -/

section TheoremGloinvconvcomp

private lemma isLinearlyOpenAtRateAround_add_comp_sub_const
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f₀ : F) (g : E → F) (x : E) (α : ℝ) :
    isLinearlyOpenAtRateAround α (fun t ↦ f₀ + g (t - x)) x ↔
      isLinearlyOpenAtRateAround α g 0 := by
  rw [isLinearlyOpenAtRateAround_iff, isLinearlyOpenAtRateAround_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, V, hV, hinc⟩
    let U' : Set E := (fun t ↦ t + x) ⁻¹' U
    let V' : Set F := (fun y ↦ f₀ + y) ⁻¹' V
    have hU' : U' ∈ 𝓝 (0 : E) :=
      (continuous_add_const x).continuousAt.preimage_mem_nhds (by simpa using hU)
    have hV' : V' ∈ 𝓝 (g 0) :=
      (continuous_const_add f₀).continuousAt.preimage_mem_nhds (by simpa [sub_self] using hV)
    refine ⟨U', hU', V', hV', fun z hz r hr y ⟨hy_b, hy_V⟩ ↦ ?_⟩
    have hmem_ball : f₀ + y ∈ Metric.ball (f₀ + g ((z + x) - x)) (α * r) := by
      simpa [add_sub_cancel_right, dist_eq_norm] using hy_b
    obtain ⟨w, hw_b, hw_eq⟩ := hinc (z + x) hz r hr ⟨hmem_ball, hy_V⟩
    refine ⟨w - x, by simpa [dist_eq_norm, sub_add_eq_sub_sub_swap] using hw_b, ?_⟩
    dsimp only at hw_eq
    exact add_left_cancel hw_eq
  · rintro ⟨U, hU, V, hV, hinc⟩
    let U' : Set E := (fun t ↦ t - x) ⁻¹' U
    let V' : Set F := (fun y ↦ y - f₀) ⁻¹' V
    have hU' : U' ∈ 𝓝 x :=
      (continuous_sub_right x).continuousAt.preimage_mem_nhds (by simpa [sub_self] using hU)
    have hV' : V' ∈ 𝓝 (f₀ + g (x - x)) :=
      (continuous_sub_right f₀).continuousAt.preimage_mem_nhds (by simpa [sub_self] using hV)
    refine ⟨U', hU', V', hV', fun z hz r hr y ⟨hy_b, hy_V⟩ ↦ ?_⟩
    have hmem_ball : y - f₀ ∈ Metric.ball (g (z - x)) (α * r) := by
      simpa [dist_eq_norm, show y - f₀ - g (z - x) = y - (f₀ + g (z - x)) by abel] using hy_b
    obtain ⟨w, hw_b, hw_eq⟩ := hinc (z - x) hz r hr ⟨hmem_ball, hy_V⟩
    refine ⟨w + x, ?_, ?_⟩
    · simpa [dist_eq_norm, show w + x - z = w - (z - x) by abel] using hw_b
    · dsimp only
      rw [add_sub_cancel_right, hw_eq, add_sub_cancel]

/-- Translation invariance of `lopBound`: `lopBound (fun t ↦ f₀ + g (t - x)) x = lopBound g 0`.
-/
theorem lopBound_add_comp_sub_const
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f₀ : F) (g : E → F) (x : E) :
    lopBound (fun t ↦ f₀ + g (t - x)) x = lopBound g 0 := by
  simp only [lopBound_def, isLinearlyOpenAtRateAround_add_comp_sub_const]

private lemma isMetricallyInjectiveWithAround_add_comp_sub_const
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f₀ : F) (g : E → F) (x : E) (β : ℝ) :
    isMetricallyInjectiveWithAround β (fun t ↦ f₀ + g (t - x)) x ↔
      isMetricallyInjectiveWithAround β g 0 := by
  simp only [isMetricallyInjectiveWithAround_iff, add_sub_add_left_eq_sub]
  refine and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hinj u₁ hu₁ u₂ hu₂
    have h1 : u₁ + x ∈ Metric.closedBall x δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁
    have h2 : u₂ + x ∈ Metric.closedBall x δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂
    simpa [add_sub_cancel_right] using hinj (u₁ + x) h1 (u₂ + x) h2
  · intro hinj t₁ ht₁ t₂ ht₂
    have h1 : t₁ - x ∈ Metric.closedBall (0 : E) δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ht₁
    have h2 : t₂ - x ∈ Metric.closedBall (0 : E) δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ht₂
    simpa [sub_sub_sub_cancel_right] using hinj (t₁ - x) h1 (t₂ - x) h2

/-- Translation invariance of `injBound`: `injBound (fun t ↦ f₀ + g (t - x)) x = injBound g 0`.
-/
theorem injBound_add_comp_sub_const
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f₀ : F) (g : E → F) (x : E) :
    injBound (fun t ↦ f₀ + g (t - x)) x = injBound g 0 := by
  simp only [injBound_def, isMetricallyInjectiveWithAround_add_comp_sub_const]

private lemma stronglyRegular_shifted_estimator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {h : E → E → E} {μ : ℝ}
    (hds : ∀ x w : E, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h x v⟫_ℝ = gp v - gm v)
    (hC : ∀ x : E, satisfiesCondC (h x) 0)
    (hflat : ENNReal.ofReal μ < ⨅ x : E, flatStarZero (h x))
    (hinj : ∀ x : E, ENNReal.ofReal μ < injBound (h x) 0) :
    (∀ x : E, isStronglyRegularAround (fun t ↦ f x + h x (t - x)) x) ∧
      (⨅ x : E, flatStarZero (h x)) ≤ ⨅ x : E, lopBound (fun t ↦ f x + h x (t - x)) x := by
  have hle_pt : ∀ x : E, flatStarZero (h x) ≤ lopBound (fun t ↦ f x + h x (t - x)) x :=
    fun x ↦ by
      rw [lopBound_add_comp_sub_const]
      exact le_lopBound_of_scalarly_ds_condC
        (isPositivelyHomogeneous_of_scalarly_ds (hds x)) (hds x) (hC x)
  have hle_inf : (⨅ x : E, flatStarZero (h x)) ≤
      ⨅ x : E, lopBound (fun t ↦ f x + h x (t - x)) x :=
    le_iInf fun x ↦ (iInf_le _ x).trans (hle_pt x)
  refine ⟨fun x ↦ ?_, hle_inf⟩
  have hcont_hx : ContinuousAt (fun t ↦ f x + h x (t - x)) x :=
    (continuous_const.add ((continuous_of_scalarly_ds (hds x)).comp
      (continuous_id.sub continuous_const))).continuousAt
  have hflat_pos : 0 < flatStarZero (h x) :=
    lt_of_le_of_lt zero_le (hflat.trans_le (iInf_le _ x))
  have hlop_pos : 0 < lopBound (fun t ↦ f x + h x (t - x)) x :=
    hflat_pos.trans_le (hle_pt x)
  have hmreg : isMetricallyRegularAround (fun t ↦ f x + h x (t - x)) x :=
    (isLinearlyOpenAround_iff_isMetricallyRegularAround _ x).mp
      ((lopBound_pos_iff _ x).mp hlop_pos)
  have hinj_pos : 0 < injBound (fun t ↦ f x + h x (t - x)) x := by
    rw [injBound_add_comp_sub_const]
    exact zero_le.trans_lt (hinj x)
  have hminj : isMetricallyInjectiveAround (fun t ↦ f x + h x (t - x)) x :=
    (injBound_pos_iff _ x).mp hinj_pos
  exact (isStronglyRegularAround_iff_metricallyRegular_and_metricallyInjective hcont_hx).mpr
    ⟨hmreg, hminj⟩

/-- **Theorem `thm:gloinvconvcomp`** (`Pall2.tex:1452-1499`, proved under standard Lean axioms):
if `f : E → E` is continuous on a finite-dimensional real inner product space and admits strict
`μ`-estimators `t ↦ f x + h x (t - x)` where each `h x` is scalarly d.s., satisfies
Condition `(C)` around `0`, has `ENNReal.ofReal μ < injBound (h x) 0`, and satisfies
`ENNReal.ofReal μ < ⨅ x, flatStarZero (h x)`, then `f` admits a global inverse `finv : E → E` with
Lipschitz constant `((⨅ x, flatStarZero (h x)) - ENNReal.ofReal μ)⁻¹.toReal`. -/
theorem globallyInvertible_of_starcoder_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {μ : ℝ} {h : E → E → E}
    (hf : Continuous f) (hμ : 0 ≤ μ)
    (hest : ∀ x : E, isStrictMuEstimator μ f (fun t ↦ f x + h x (t - x)) x)
    (hds : ∀ x w : E, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h x v⟫_ℝ = gp v - gm v)
    (hC : ∀ x : E, satisfiesCondC (h x) 0)
    (hflat : ENNReal.ofReal μ < ⨅ x : E, flatStarZero (h x))
    (hinj : ∀ x : E, ENNReal.ofReal μ < injBound (h x) 0) :
    ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      ∀ y₁ y₂ : E, ‖finv y₁ - finv y₂‖ ≤
        ((⨅ x : E, flatStarZero (h x)) - ENNReal.ofReal μ)⁻¹.toReal * ‖y₁ - y₂‖ := by
  obtain ⟨hsr, hle_inf⟩ := stronglyRegular_shifted_estimator hds hC hflat hinj
  obtain ⟨finv, hleft, hright, hlip⟩ :=
    globallyInvertible_of_stronglyRegular_estimators hf hμ (fun x ↦ ⟨hest x, hsr x⟩)
      (hflat.trans_le hle_inf)
  refine ⟨finv, hleft, hright, fun y₁ y₂ ↦ (hlip y₁ y₂).trans ?_⟩
  have hinv_le :
      ((⨅ x : E, lopBound (fun t ↦ f x + h x (t - x)) x) - ENNReal.ofReal μ)⁻¹.toReal ≤
        ((⨅ x : E, flatStarZero (h x)) - ENNReal.ofReal μ)⁻¹.toReal :=
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hflat).ne')
      (ENNReal.inv_le_inv.mpr (tsub_le_tsub_right hle_inf _))
  exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)

/-- Nontrivial-space `LipschitzWith` variant of `thm:gloinvconvcomp` (`Pall2.tex:1452-1499`). -/
theorem globallyInvertible_of_starcoder_pos_of_nontrivial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {f : E → E} {μ : ℝ} {h : E → E → E}
    (hf : Continuous f) (hμ : 0 ≤ μ)
    (hest : ∀ x : E, isStrictMuEstimator μ f (fun t ↦ f x + h x (t - x)) x)
    (hds : ∀ x w : E, ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : E, ⟪w, h x v⟫_ℝ = gp v - gm v)
    (hC : ∀ x : E, satisfiesCondC (h x) 0)
    (hflat : ENNReal.ofReal μ < ⨅ x : E, flatStarZero (h x))
    (hinj : ∀ x : E, ENNReal.ofReal μ < injBound (h x) 0) :
    (⨅ x : E, flatStarZero (h x)) < ⊤ ∧
      ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
        LipschitzWith (Real.toNNReal (((⨅ x : E, flatStarZero (h x)).toReal - μ)⁻¹)) finv := by
  obtain ⟨hsr, hle_inf⟩ := stronglyRegular_shifted_estimator hds hC hflat hinj
  obtain ⟨hlop_lt, finv, hleft, hright, hlip⟩ :=
    globallyInvertible_of_stronglyRegular_estimators_of_nontrivial hf hμ
      (fun x ↦ ⟨hest x, hsr x⟩) (hflat.trans_le hle_inf)
  have hflat_lt : (⨅ x : E, flatStarZero (h x)) < ⊤ := hle_inf.trans_lt hlop_lt
  have hflat_gt : μ < (⨅ x : E, flatStarZero (h x)).toReal := by
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hflat_lt.ne).mpr hflat
    rwa [ENNReal.toReal_ofReal hμ] at hlt
  have hflat_le_lop : (⨅ x : E, flatStarZero (h x)).toReal ≤
      (⨅ x : E, lopBound (fun t ↦ f x + h x (t - x)) x).toReal :=
    ENNReal.toReal_mono hlop_lt.ne hle_inf
  have hnn_le :
      Real.toNNReal (((⨅ x : E, lopBound (fun t ↦ f x + h x (t - x)) x).toReal - μ)⁻¹) ≤
        Real.toNNReal (((⨅ x : E, flatStarZero (h x)).toReal - μ)⁻¹) :=
    Real.toNNReal_mono (inv_anti₀ (sub_pos.mpr hflat_gt) (sub_le_sub_right hflat_le_lop μ))
  exact ⟨hflat_lt, finv, hleft, hright, hlip.weaken hnn_le⟩

/-- **Remark (`Pall2.tex:1501-1517`)**: if `f : E → F` admits strict `μ`-estimators of the form
`t ↦ f x + h x (t - x)` with each `h x` scalarly d.s., then `f` is automatically locally Lipschitz
at every point `x : E` (`lipBound f x < ⊤` and `VariationalAnalysis.LocallyLipschitzAt f x`). -/
theorem locallyLipschitz_of_scalarly_ds_estimators
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {μ : ℝ} {h : E → E → F}
    (hest : ∀ x : E, isStrictMuEstimator μ f (fun t ↦ f x + h x (t - x)) x)
    (hds : ∀ (x : E) (w : F),
      ∃ gp gm : E → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
        ∀ v : E, ⟪w, h x v⟫_ℝ = gp v - gm v) :
    ∀ x : E, lipBound f x < ⊤ ∧ VariationalAnalysis.LocallyLipschitzAt f x := by
  intro x
  obtain ⟨K, hLip⟩ := lipschitz_of_scalarly_ds (hds x)
  have hLip_shift : LipschitzWith K (fun t ↦ f x + h x (t - x)) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      simpa [dist_eq_norm, show (t₁ - x) - (t₂ - x) = t₁ - t₂ by abel] using
        hLip.dist_le_mul (t₁ - x) (t₂ - x)
  have hlt_est : lipBound (fun t ↦ f x + h x (t - x)) x < ⊤ :=
    locallyLipschitzAt_iff_lipBound_lt_top.mp (hLip_shift.locallyLipschitzAt x)
  have hlt_f : lipBound f x < ⊤ := (rem_strmuestpro_i_lipBound_lt_top_iff (hest x)).mp hlt_est
  exact ⟨hlt_f, locallyLipschitzAt_iff_lipBound_lt_top.mpr hlt_f⟩

/-- Joint nonsmooth non-vacuity witness for `pro:scadslop` and `thm:gloinvconvcomp`:
`f x := 2 * x + |x| / 2` is continuous, non-differentiable at `0`, admits the linear scalarly d.s.
estimator family `h x v := 2 * v` with `μ = 1 / 2`, `flatStarZero (h x) = 2 > 1 / 2`, and
`injBound (h x) 0 = 2 > 1 / 2`, yielding a global `(2 / 3)`-Lipschitz inverse. -/
theorem starcoder_globalInversion_witness :
    let f : ℝ → ℝ := fun x ↦ 2 * x + |x| / 2
    let h : ℝ → ℝ → ℝ := fun _ v ↦ 2 * v
    ¬ DifferentiableAt ℝ f 0 ∧
      Continuous f ∧
      (∀ x : ℝ, isStrictMuEstimator (1 / 2) f (fun t ↦ f x + h x (t - x)) x) ∧
      (∀ x w : ℝ, ∃ gp gm : ℝ → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
        ∀ v : ℝ, ⟪w, h x v⟫_ℝ = gp v - gm v) ∧
      (∀ x : ℝ, satisfiesCondC (h x) 0) ∧
      ENNReal.ofReal (1 / 2 : ℝ) < ⨅ x : ℝ, flatStarZero (h x) ∧
      (∀ x : ℝ, ENNReal.ofReal (1 / 2 : ℝ) < injBound (h x) 0) ∧
      ∃ finv : ℝ → ℝ, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
        LipschitzWith (Real.toNNReal (2 / 3 : ℝ)) finv := by
  intro f h
  have hndiff : ¬ DifferentiableAt ℝ f 0 := by
    intro hd
    have hderiv := hd.hasDerivAt
    have hr : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) (𝓝[>] 0) (𝓝 (5 / 2 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htp : 0 < t := ht
      dsimp [f]
      simp only [zero_add, abs_zero, zero_div, add_zero, mul_zero, sub_zero]
      rw [abs_of_pos htp]
      field_simp [htp.ne']
      ring
    have hl : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) (𝓝[<] 0) (𝓝 (3 / 2 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htn : t < 0 := ht
      dsimp [f]
      simp only [zero_add, abs_zero, zero_div, add_zero, mul_zero, sub_zero]
      rw [abs_of_neg htn]
      field_simp [htn.ne]
      ring
    linarith [tendsto_nhds_unique hderiv.tendsto_slope_zero_right hr,
      tendsto_nhds_unique hderiv.tendsto_slope_zero_left hl]
  have hf_cont : Continuous f := by dsimp [f]; continuity
  have hest : ∀ x : ℝ, isStrictMuEstimator (1 / 2) f (fun t ↦ f x + h x (t - x)) x :=
    fun x ↦ by
      rw [isStrictMuEstimator_iff]
      refine ⟨by norm_num, by simp [h], lipBound_le_ofReal (isLocallyLipschitzWithAt_iff.mpr
        ⟨by norm_num, Set.univ, Filter.univ_mem, fun t₁ _ t₂ _ ↦ ?_⟩)⟩
      have hdiff :
          (f - fun t ↦ f x + h x (t - x)) t₁ - (f - fun t ↦ f x + h x (t - x)) t₂ =
            (|t₁| - |t₂|) / 2 := by
        dsimp [f, h]
        ring
      simp only [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |(|t₁| - |t₂|)| / 2 ≤ |t₁ - t₂| / 2 :=
            div_le_div_of_nonneg_right (abs_abs_sub_abs_le t₁ t₂) (by norm_num)
        _ = (1 / 2 : ℝ) * |t₁ - t₂| := by ring
  have hds : ∀ x w : ℝ, ∃ gp gm : ℝ → ℝ, Subadditive.IsSublinear gp ∧ Subadditive.IsSublinear gm ∧
      ∀ v : ℝ, ⟪w, h x v⟫_ℝ = gp v - gm v := fun x w ↦ by
    rcases le_or_gt 0 w with hw | hw
    · refine ⟨fun v ↦ (2 * w) * v, 0, ⟨fun _ _ ↦ by ring_nf; rfl, fun c v _ ↦ by
        simp [smul_eq_mul]; ring⟩, isSublinear_zero, fun v ↦ ?_⟩
      simp [h, RCLike.inner_apply, conj_trivial]; ring
    · refine ⟨0, fun v ↦ (-2 * w) * v, isSublinear_zero,
        ⟨fun _ _ ↦ by ring_nf; rfl, fun c v _ ↦ by simp [smul_eq_mul]; ring⟩, fun v ↦ ?_⟩
      simp [h, RCLike.inner_apply, conj_trivial]; ring
  have hqd_const : ∀ x z : ℝ, isScalarlyQuasidiffAt (h x) z := fun x z ↦
    isScalarlyQuasidiffAt_of_scalarly_ds (hds x) z
  have hstar_eq : ∀ x z w : ℝ, starcoder (h x) z w = {2 * w} := fun x z w ↦ by
    have hlin :
        HasFDerivAt (fun t : ℝ ↦ ⟪w, h x t⟫_ℝ) ((2 * w) • ContinuousLinearMap.id ℝ ℝ) z :=
      ((hasFDerivAt_id z).const_mul (2 * w)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [h, RCLike.inner_apply, conj_trivial]; ring)
    have hdir : ∀ v : ℝ, Optimization.HasDirDerivAt (fun t : ℝ ↦ ⟪w, h x t⟫_ℝ)
        ((fun u ↦ (2 * w) * u) v - (0 : ℝ → ℝ) v) z v := fun v ↦ by
      simpa [sub_zero] using hlin.hasDirDerivAt v
    have hsub : Subadditive.IsSublinear (fun u : ℝ ↦ (2 * w) * u) :=
      ⟨fun _ _ ↦ by ring_nf; rfl, fun c u _ ↦ by simp [smul_eq_mul]; ring⟩
    rw [starcoder_eq_minkowskiSub hsub isSublinear_zero hdir, subdiffZero_zero_eq,
      ConvexBody.coe_zero, show (0 : Set ℝ) = {0} from rfl, Set.minkowskiSub_singleton_zero]
    ext u
    simp only [SetLike.mem_coe, mem_subdiffZero_iff, Set.mem_singleton_iff,
      RCLike.inner_apply, conj_trivial]
    refine ⟨fun hu ↦ ?_, fun hu v ↦ le_of_eq (by rw [hu]; ring)⟩
    have h1 := hu 1
    have h2 := hu (-1)
    linarith
  have hC : ∀ x : ℝ, satisfiesCondC (h x) 0 := fun x ↦ by
    rw [satisfiesCondC_iff]
    refine ⟨Set.univ, Filter.univ_mem, fun z _ ↦ hqd_const x z, fun O _ hO ↦ ⟨1, zero_lt_one,
      fun z _ y hy ↦ ?_⟩⟩
    rw [SetValuedMap.mem_image_iff] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    exact hO (SetValuedMap.mem_image_iff.mpr ⟨w, hw, by rwa [hstar_eq x 0 w, ← hstar_eq x z w]⟩)
  have hflat_eq : ∀ x : ℝ, flatStarZero (h x) = 2 := fun x ↦ by
    have himg :
        SetValuedMap.image (starcoder (h x) 0) (Metric.sphere (0 : ℝ) 1) = {-2, 2} := by
      ext u
      simp only [SetValuedMap.mem_image_iff, Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs,
        abs_eq zero_le_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, hw, hu⟩
        rcases hw with rfl | rfl
        · rw [hstar_eq x 0 1, Set.mem_singleton_iff] at hu; right; linarith
        · rw [hstar_eq x 0 (-1), Set.mem_singleton_iff] at hu; left; linarith
      · rintro (rfl | rfl)
        · exact ⟨-1, Or.inr rfl, by rw [hstar_eq x 0 (-1), Set.mem_singleton_iff]; norm_num⟩
        · exact ⟨1, Or.inl rfl, by rw [hstar_eq x 0 1, Set.mem_singleton_iff]; norm_num⟩
    rw [flatStarZero_def, himg]
    refine le_antisymm ?_ (le_infEDist.mpr fun y hy ↦ ?_)
    · exact (Metric.infEDist_le_edist_of_mem (y := (2 : ℝ)) (by simp)).trans_eq (by
        rw [edist_dist, dist_zero_left, Real.norm_eq_abs]; norm_num)
    · rcases hy with rfl | rfl <;>
        rw [edist_dist, dist_zero_left, Real.norm_eq_abs] <;> norm_num
  have hflat : ENNReal.ofReal (1 / 2 : ℝ) < ⨅ x : ℝ, flatStarZero (h x) := by
    simp only [hflat_eq, ciInf_const]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hinj : ∀ x : ℝ, ENNReal.ofReal (1 / 2 : ℝ) < injBound (h x) 0 := fun x ↦ by
    have heq : injBound (h x) 0 = 2 := by
      have hgm : isGloballyMetricallyInjectiveWith 2 (h x) :=
        isGloballyMetricallyInjectiveWith_iff.mpr ⟨by norm_num, fun x₁ x₂ ↦ by
          dsimp [h]
          rw [← mul_sub]
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_refl]⟩
      refine le_antisymm ?_ ?_
      · rw [injBound_def]
        refine sSup_le ?_
        rintro _ ⟨β, hβ, rfl⟩
        obtain ⟨_, δ, hδ, hbd⟩ := isMetricallyInjectiveWithAround_iff.mp hβ
        have h1 := hbd δ (by simp [abs_of_pos hδ]) 0 (Metric.mem_closedBall_self hδ.le)
        dsimp [h] at h1
        simp only [sub_zero, mul_zero, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ] at h1
        have hle2 : β ≤ 2 := le_of_mul_le_mul_right (by linarith) hδ
        simpa using ENNReal.ofReal_le_ofReal hle2
      · simpa using (globalInjBound_le_injBound (h x) 0).trans' (ofReal_le_globalInjBound hgm)
    rw [heq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  obtain ⟨_, finv, hleft, hright, hlip⟩ :=
    globallyInvertible_of_starcoder_pos_of_nontrivial
      hf_cont (by norm_num) hest hds hC hflat hinj
  simp only [hflat_eq, ciInf_const] at hlip
  rw [show ((2 : ℝ≥0∞).toReal - 1 / 2)⁻¹ = (2 / 3 : ℝ) by norm_num] at hlip
  exact ⟨hndiff, hf_cont, hest, hds, hC, hflat, hinj, finv, hleft, hright, hlip⟩

end TheoremGloinvconvcomp

end Papers.arxiv_2309_12277
