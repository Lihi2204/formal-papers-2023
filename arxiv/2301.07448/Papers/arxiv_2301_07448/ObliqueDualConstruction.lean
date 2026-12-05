module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07448.ObliqueDuals
public import Papers.arxiv_2301_07448.CounterexampleModels
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Explicit Pseudoinverse Oblique MG-Dual Construction and Literal Typo Counterexample

Formalization of the explicit Moore–Penrose pseudoinverse oblique MG-dual construction and an
explicit counterexample disproving the literal typographic self-Gramian variant of the oblique
decomposition norm bound, from S. Sarkar and N. K. Shukla, *A characterization of MG Dual frames
using infimum cosine angle* (`arXiv:2301.07448v1`).

## Main declarations

* `Papers.«arxiv-2301.07448».obliqueDualFun`,
  `Papers.«arxiv-2301.07448».obliqueDualFun_def`,
  `Papers.«arxiv-2301.07448».obliqueDualFun_apply`,
  `Papers.«arxiv-2301.07448».obliqueDualFun_of_mem_mgSupport`,
  `Papers.«arxiv-2301.07448».obliqueDualFun_of_notMem_mgSupport`.
* `Papers.«arxiv-2301.07448».memLp_obliqueDualFun`,
  `Papers.«arxiv-2301.07448».obliqueDualFamily`,
  `Papers.«arxiv-2301.07448».coeFn_obliqueDualFamily_ae`.
* `Papers.«arxiv-2301.07448».prop_2_7_rangeFunction_ae`,
  `Papers.«arxiv-2301.07448».prop_2_7_isContinuousFrame`,
  `Papers.«arxiv-2301.07448».prop_2_7_obliqueDualConstruction`.
* `Papers.«arxiv-2301.07448».prop_2_6_literal_typo_counterexample`,
  `Papers.«arxiv-2301.07448».exists_nondegenerate_prop_2_7_witness`.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:2301.07448v1`):
  - Proposition 2.7 (`\label{Oblique-Dual-Construction}`, equation `\label{dualisation}`,
    lines 743–757) is formalized by `obliqueDualFun`, `memLp_obliqueDualFun`,
    `obliqueDualFamily`, and `prop_2_7_obliqueDualConstruction` (valid for arbitrary `σ`-finite
    measures without requiring `μX Set.univ < ⊤`).
  - Proposition 2.6 literal typo (`\label{ObliqueDecomp}`, line 728 writing
    `G_{\msc A, \msc A}(x)^\dagger` instead of `G_{\msc A, \msc A'}(x)^\dagger`) is refuted by
    `prop_2_6_literal_typo_counterexample`.
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section PseudoinverseConstruction

/-- Pointwise Moore–Penrose oblique dual generator function
`h_i(x) = ∑ j, star (G_{A, A'}(x)^†_{i, j}) • A'_j(x)` on `mgSupport A`, and `0` outside. -/
def obliqueDualFun {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι]
    (A A' : ι → Lp H 2 μX) (i : ι) (x : X) : H :=
  (mgSupport A).indicator
    (fun y ↦
      ∑ j : ι, star ((mixedGramMatrix A A' y).pinv i j) • (A' j : X → H) y) x

/-- Definitional characterization of `obliqueDualFun`. -/
theorem obliqueDualFun_def {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι]
    (A A' : ι → Lp H 2 μX) (i : ι) :
    obliqueDualFun A A' i = (mgSupport A).indicator
      (fun y ↦
        ∑ j : ι, star ((mixedGramMatrix A A' y).pinv i j) • (A' j : X → H) y) := by
  rfl

/-- Evaluation formula for `obliqueDualFun`. -/
@[simp, grind =]
theorem obliqueDualFun_apply {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι]
    (A A' : ι → Lp H 2 μX) (i : ι) (x : X) :
    obliqueDualFun A A' i x = (mgSupport A).indicator
      (fun y ↦ ∑ j : ι,
        star ((mixedGramMatrix A A' y).pinv i j) • (A' j : X → H) y) x := by
  rfl

/-- Explicit expansion of `obliqueDualFun` at points in `mgSupport A`. -/
theorem obliqueDualFun_of_mem_mgSupport {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι]
    {A A' : ι → Lp H 2 μX} {x : X} (hx : x ∈ mgSupport A) (i : ι) :
    obliqueDualFun A A' i x =
      ∑ j : ι, star ((mixedGramMatrix A A' x).pinv i j) • (A' j : X → H) x := by
  rw [obliqueDualFun_apply, Set.indicator_of_mem hx]

/-- `obliqueDualFun` vanishes outside `mgSupport A`. -/
theorem obliqueDualFun_of_notMem_mgSupport {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι]
    {A A' : ι → Lp H 2 μX} {x : X} (hx : x ∉ mgSupport A) (i : ι) :
    obliqueDualFun A A' i x = 0 := by
  rw [obliqueDualFun_apply, Set.indicator_of_notMem hx]

private lemma stronglyMeasurable_obliqueDualFun {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι]
    (A A' : ι → Lp H 2 μX) (i : ι) :
    StronglyMeasurable (obliqueDualFun A A' i) := by
  have hm_mix : Measurable (fun x : X ↦ mixedGramMatrix A A' x) :=
    Matrix.measurable_iff.2 fun a b ↦ by
      simp_rw [mixedGramMatrix_apply]
      exact ((Lp.stronglyMeasurable (A' a)).inner (Lp.stronglyMeasurable (A b))).measurable
  have hm_mp : Measurable (fun x : X ↦ (mixedGramMatrix A A' x).pinv) :=
    measurable_matrix_pinv.comp hm_mix
  have hsum : StronglyMeasurable (fun x : X ↦
      ∑ j : ι, star ((mixedGramMatrix A A' x).pinv i j) • (A' j : X → H) x) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((continuous_star.measurable.comp
        (hm_mp.eval_matrix (i := i) (j := j))).stronglyMeasurable).smul
        (Lp.stronglyMeasurable (A' j))
  exact hsum.indicator (measurableSet_mgSupport A)

private lemma sum_norm_sq_matrix_row_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i : ι) :
    ∑ j : ι, ‖M i j‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ^ 2 := by
  let e : EuclideanSpace ℂ ι := EuclideanSpace.single i (1 : ℂ)
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hrow : ∑ j : ι, ‖M i j‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ e‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply]
    have heval : (∑ k : ι, Mᴴ j k * e k) = star (M i j) := by
      simp [e, PiLp.single_apply, Matrix.conjTranspose_apply]
    rw [heval, norm_star]
  rw [hrow, ← Matrix.adjoint_toEuclideanCLM]
  calc ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M).adjoint e‖ ^ 2
      ≤ (‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M).adjoint‖ * ‖e‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, he_norm, mul_one]

/-- When the fiberwise Moore–Penrose pseudoinverse `G_{A, A'}(x)^†` is essentially uniformly
bounded on `mgSupport A`, each coordinate function `obliqueDualFun A A' i` belongs to `Lp H 2 μX`.
-/
theorem memLp_obliqueDualFun {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A A' : ι → Lp H 2 μX)
    (hC : ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C)
    (i : ι) :
    MemLp (obliqueDualFun A A' i) 2 μX := by
  obtain ⟨C, _hC_pos, hC_ae⟩ := hC
  have hasm : AEStronglyMeasurable (obliqueDualFun A A' i) μX :=
    (stronglyMeasurable_obliqueDualFun A A' i).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hasm).2 ⟨hasm.norm.pow 2, ?_⟩
  have hae_le : (fun x : X ↦ ‖‖obliqueDualFun A A' i x‖ ^ 2‖ₑ) ≤ᵐ[μX]
      fun x : X ↦ ENNReal.ofReal (C ^ 2) * ∑ j : ι, ‖(A' j : X → H) x‖ₑ ^ 2 := by
    filter_upwards [hC_ae] with x hxC
    rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    have hpt : ‖obliqueDualFun A A' i x‖ ^ 2 ≤ C ^ 2 * ∑ j : ι, ‖(A' j : X → H) x‖ ^ 2 := by
      by_cases hx : x ∈ mgSupport A
      · rw [obliqueDualFun_of_mem_mgSupport hx]
        have htri : ‖∑ j : ι, star ((mixedGramMatrix A A' x).pinv i j) •
            (A' j : X → H) x‖ ≤
            ∑ j : ι, ‖(mixedGramMatrix A A' x).pinv i j‖ * ‖(A' j : X → H) x‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, norm_star]
        calc ‖∑ j : ι, star ((mixedGramMatrix A A' x).pinv i j) •
                (A' j : X → H) x‖ ^ 2
            ≤ (∑ j : ι, ‖(mixedGramMatrix A A' x).pinv i j‖ *
                ‖(A' j : X → H) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (∑ j : ι, ‖(mixedGramMatrix A A' x).pinv i j‖ ^ 2) *
                (∑ j : ι, ‖(A' j : X → H) x‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
                (mixedGramMatrix A A' x).pinv‖ ^ 2 *
                (∑ j : ι, ‖(A' j : X → H) x‖ ^ 2) := by
              gcongr; exact sum_norm_sq_matrix_row_le _ i
          _ ≤ C ^ 2 * ∑ j : ι, ‖(A' j : X → H) x‖ ^ 2 := by
              gcongr; exact hxC hx
      · rw [obliqueDualFun_of_notMem_mgSupport hx, norm_zero, sq, mul_zero]
        exact mul_nonneg (sq_nonneg C) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal hpt).trans_eq ?_
    rw [ENNReal.ofReal_mul (sq_nonneg C),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfin : (∫⁻ x : X, ENNReal.ofReal (C ^ 2) * ∑ j : ι, ‖(A' j : X → H) x‖ₑ ^ 2 ∂μX) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ fun j _ ↦
        (Lp.aestronglyMeasurable (A' j)).eNorm.pow_const 2]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun j _ ↦ ?_)
    have hsq : (∫⁻ x : X, ‖(A' j : X → H) x‖ₑ ^ 2 ∂μX) = ‖A' j‖ₑ ^ 2 := by
      simpa [Lp.eNorm_def, ENNReal.rpow_natCast] using
        (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
          (Lp.aestronglyMeasurable (A' j))).symm
    rw [hsq]
    exact ENNReal.pow_lt_top eNorm_lt_top
  exact (lintegral_mono_ae hae_le).trans_lt hfin

/-- The `Lp H 2 μX` generator family induced by `obliqueDualFun A A'`. -/
def obliqueDualFamily {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A A' : ι → Lp H 2 μX)
    (hC : ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C) :
    ι → Lp H 2 μX :=
  fun i ↦ (memLp_obliqueDualFun A A' hC i).toLp (obliqueDualFun A A' i)

/-- Almost-everywhere equality between `(obliqueDualFamily A A' hC i : X → H)` and
`obliqueDualFun A A' i`. -/
theorem coeFn_obliqueDualFamily_ae {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (A A' : ι → Lp H 2 μX)
    (hC : ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C)
    (i : ι) :
    (obliqueDualFamily A A' hC i : X → H) =ᵐ[μX] obliqueDualFun A A' i :=
  (memLp_obliqueDualFun A A' hC i).coeFn_toLp

end PseudoinverseConstruction

section ObliqueDualConstructionTheorem

private lemma localAnalysis_obliqueDualFun_mem {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    {A A' h : ι → Lp H 2 μX} {x : X} (hx : x ∈ mgSupport A)
    (hEq : ∀ i : ι, (h i : X → H) x = obliqueDualFun A A' i x) (u : H) :
    localAnalysis h x u =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv
        (localAnalysis A' x u) := by
  ext i
  rw [localAnalysis_apply, hEq i, obliqueDualFun_of_mem_mgSupport hx, sum_inner,
    Matrix.toEuclideanCLM_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_star, localAnalysis_apply]

private lemma localSynthesis_localAnalysis_obliqueDualFun_eq_self {X H ι : Type*}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X}
    [Fintype ι] {A A' h : ι → Lp H 2 μX} {x : X}
    (hEq : ∀ i : ι, (h i : X → H) x = obliqueDualFun A A' i x)
    (hrank : (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
      Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x))
    {u : H} (hu : u ∈ rangeFunction A x) :
    localSynthesis A x (localAnalysis h x u) = u := by
  classical
  by_cases hx : x ∈ mgSupport A
  · obtain ⟨c, hc⟩ : u ∈ LinearMap.range (localSynthesis A x).toLinearMap := by
      rwa [localSynthesis_toLinearMap, TauCeti.range_synthesisMap, ← rangeFunction_def]
    let M : Matrix ι ι ℂ := mixedGramMatrix A A' x
    have hana : localAnalysis A' x u = M.toEuclideanLin c := by
      rw [← hc, ← mixedGramOp_eq_toEuclideanLin, mixedGramOp_def]; rfl
    have hloc_h : localAnalysis h x u =
        M.toEuclideanLin.moorePenroseInverse (M.toEuclideanLin c) := by
      rw [localAnalysis_obliqueDualFun_mem hx hEq u, hana, Matrix.toEuclideanCLM_apply,
        toEuclideanLin_matrix_pinv]
    set d := M.toEuclideanLin.moorePenroseInverse (M.toEuclideanLin c)
    have hM_diff : M.toEuclideanLin (d - c) = 0 := by
      have hmp := (LinearMap.isMoorePenroseInverse_moorePenroseInverse M.toEuclideanLin)
      rw [map_sub, hmp.apply_apply_apply c, sub_self]
    let v : H := localSynthesis A x (d - c)
    have hv_mem : v ∈ rangeFunction A x := by
      dsimp only [v]
      rw [localSynthesis_apply]
      exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction A x i)
    have hv_ana : localAnalysis A' x v = 0 := by
      have heq : localAnalysis A' x v = M.toEuclideanLin (d - c) := by
        rw [← mixedGramOp_eq_toEuclideanLin, mixedGramOp_def]; rfl
      rw [heq, hM_diff]
    let W := rangeFunction A' x
    have hproj_orth : W.starProjection v ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      dsimp only [W] at hy
      rw [rangeFunction_def] at hy
      induction hy using Submodule.span_induction with
      | mem _ hi =>
          rcases hi with ⟨k, rfl⟩
          rw [← W.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.2 (generator_mem_rangeFunction A' x k)]
          have hk := congrArg (fun z : EuclideanSpace ℂ ι ↦ z k) hv_ana
          simpa [localAnalysis_apply] using hk
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
    have hproj0 : W.starProjection v = 0 :=
      inner_self_eq_zero.mp ((W.mem_orthogonal _).1 hproj_orth _ (W.starProjection_apply_mem v))
    have hbij := (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' x).2 hrank
    have hP0 : Submodule.restrictedOrthogonalProj (rangeFunction A x) W ⟨v, hv_mem⟩ = 0 :=
      Subtype.ext (by rwa [Submodule.coe_restrictedOrthogonalProj_apply])
    have hv0 : v = 0 := congrArg Subtype.val (hbij.1 (hP0.trans (map_zero _).symm))
    have hdc : localSynthesis A x d = localSynthesis A x c := sub_eq_zero.mp (by
      simpa [v, map_sub] using hv0)
    rw [hloc_h, hdc]
    exact hc
  · rw [mem_mgSupport_iff, not_not] at hx
    rw [hx, Submodule.mem_bot] at hu
    simp [hu]

private lemma norm_localSynthesis_le_of_sum_inner_sq_le {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    [Fintype ι] (A : ι → Lp H 2 μX) {B : ℝ} (hB : 0 ≤ B) (x : X)
    (hle : ∀ u ∈ rangeFunction A x, ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2)
    (c : EuclideanSpace ℂ ι) :
    ‖localSynthesis A x c‖ ≤ √B * ‖c‖ := by
  have hnorm_ana : ‖localAnalysis A x‖ ≤ √B := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg B) fun u ↦ ?_
    have hsq : ‖localAnalysis A x u‖ ^ 2 ≤ (√B * ‖u‖) ^ 2 := by
      have hall : ∀ w : H, ∑ i : ι, ‖⟪(A i : X → H) x, w⟫_ℂ‖ ^ 2 ≤ B * ‖w‖ ^ 2 := by
        intro w
        set w₁ := (rangeFunction A x).starProjection w
        have hin : ∀ i : ι, ⟪(A i : X → H) x, w⟫_ℂ = ⟪(A i : X → H) x, w₁⟫_ℂ := fun i ↦ by
          have ho := (Submodule.mem_orthogonal _ _).1
            (Submodule.sub_starProjection_mem_orthogonal w) _ (generator_mem_rangeFunction A x i)
          rwa [inner_sub_right, sub_eq_zero] at ho
        simp_rw [hin]
        exact (hle w₁ (Submodule.starProjection_apply_mem _ _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            ((rangeFunction A x).norm_starProjection_apply_le w) 2) hB)
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [localAnalysis_apply]
      rw [mul_pow, Real.sq_sqrt hB]
      exact hall u
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  calc ‖localSynthesis A x c‖
      ≤ ‖localSynthesis A x‖ * ‖c‖ := ContinuousLinearMap.le_opNorm _ c
    _ = ‖localAnalysis A x‖ * ‖c‖ := by
        rw [← adjoint_localAnalysis A x, LinearIsometryEquiv.norm_map]
    _ ≤ √B * ‖c‖ := mul_le_mul_of_nonneg_right hnorm_ana (norm_nonneg c)

private lemma isContinuousBessel_obliqueDualFamily {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μX] [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {A A' : ι → Lp H 2 μX} {B' : ℝ}
    (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B')
    {C : ℝ} (hC_ae : ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C)
    (hC_ev : ∃ C₀ > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C₀) :
    IsContinuousBessel (μM.prod Measure.count) (mgSystem g (obliqueDualFamily A A' hC_ev))
      (C ^ 2 * B') := by
  let h := obliqueDualFamily A A' hC_ev
  rw [isContinuousBessel_mgSystem_iff_ae hg h (C ^ 2 * B')]
  refine ⟨mul_nonneg (sq_nonneg C) hA'.nonneg, ?_⟩
  have hB'_ae := ((isContinuousBessel_mgSystem_iff_ae hg A' B').1 hA').2
  filter_upwards [ae_all_iff.2 (coeFn_obliqueDualFamily_ae A A' hC_ev), hC_ae, hB'_ae]
    with x hxEq hxC hxB' u
  by_cases hx : x ∈ mgSupport A
  · have hloc := localAnalysis_obliqueDualFun_mem hx hxEq u
    have hnorm : ‖localAnalysis h x u‖ ^ 2 ≤ C ^ 2 * ‖localAnalysis A' x u‖ ^ 2 := by
      have h1 : ‖localAnalysis h x u‖ ≤ C * ‖localAnalysis A' x u‖ := by
        rw [hloc]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hxC hx) (norm_nonneg _))
      calc ‖localAnalysis h x u‖ ^ 2
          ≤ (C * ‖localAnalysis A' x u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * ‖localAnalysis A' x u‖ ^ 2 := by ring
    have hsq_h : ∑ i : ι, ‖⟪(h i : X → H) x, u⟫_ℂ‖ ^ 2 = ‖localAnalysis h x u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [localAnalysis_apply]
    have hsq_A' : ∑ i : ι, ‖⟪(A' i : X → H) x, u⟫_ℂ‖ ^ 2 = ‖localAnalysis A' x u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [localAnalysis_apply]
    rw [hsq_h]
    refine hnorm.trans ?_
    rw [← hsq_A']
    calc C ^ 2 * ∑ i : ι, ‖⟪(A' i : X → H) x, u⟫_ℂ‖ ^ 2
        ≤ C ^ 2 * (B' * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left (hxB' u) (sq_nonneg C)
      _ = C ^ 2 * B' * ‖u‖ ^ 2 := by ring
  · have hzero : ∀ i : ι, (h i : X → H) x = 0 := fun i ↦ by
      rw [hxEq i, obliqueDualFun_of_notMem_mgSupport hx]
    simp only [hzero, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg C) hA'.nonneg) (sq_nonneg _)

private lemma lower_bound_obliqueDualFun_ae {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μX] [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {A A' : ι → Lp H 2 μX} {A₀ B : ℝ}
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hrank : ∀ᵐ x ∂μX, (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
      Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x))
    (hC : ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C) :
    ∀ᵐ x ∂μX, ∀ v ∈ rangeFunction A' x,
      B⁻¹ * ‖v‖ ^ 2 ≤ ∑ i : ι, ‖⟪(obliqueDualFamily A A' hC i : X → H) x, v⟫_ℂ‖ ^ 2 := by
  let h := obliqueDualFamily A A' hC
  have hA_ae := (isContinuousFrame_mgSpace_iff_ae hg A A₀ B).1 hA
  have hB_pos : 0 < B := hA.pos.trans_le hA.le
  filter_upwards [ae_all_iff.2 (coeFn_obliqueDualFamily_ae A A' hC), hrank, hA_ae.2.2]
    with x hxEq hxRank hxFrame v hv
  by_cases hx : x ∈ mgSupport A
  · have hbij := (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' x).2 hxRank
    obtain ⟨u_sub, hu_eq⟩ := hbij.2 ⟨v, hv⟩
    let u : H := (u_sub : H)
    have hproj_u : (rangeFunction A' x).starProjection u = v := by
      have heq := congrArg Subtype.val hu_eq
      rwa [Submodule.coe_restrictedOrthogonalProj_apply] at heq
    have hv_le_u : ‖v‖ ≤ ‖u‖ := by
      rw [← hproj_u]
      exact (rangeFunction A' x).norm_starProjection_apply_le u
    have hana_uv : localAnalysis A' x u = localAnalysis A' x v := by
      ext j
      simp only [localAnalysis_apply, ← hproj_u]
      rw [← (rangeFunction A' x).inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (generator_mem_rangeFunction A' x j)]
    have hana_h : localAnalysis h x u = localAnalysis h x v := by
      rw [localAnalysis_obliqueDualFun_mem hx hxEq u,
        localAnalysis_obliqueDualFun_mem hx hxEq v, hana_uv]
    have hrep : localSynthesis A x (localAnalysis h x v) = u := by
      rw [← hana_h]
      exact localSynthesis_localAnalysis_obliqueDualFun_eq_self hxEq hxRank u_sub.2
    have hsyn_le : ‖localSynthesis A x (localAnalysis h x v)‖ ≤ √B * ‖localAnalysis h x v‖ :=
      norm_localSynthesis_le_of_sum_inner_sq_le A hB_pos.le x
        (fun w hw ↦ (hxFrame w hw).2) _
    have hu_le : ‖v‖ ≤ √B * ‖localAnalysis h x v‖ :=
      hv_le_u.trans (by rwa [← hrep])
    have hsq : ‖v‖ ^ 2 ≤ B * ∑ i : ι, ‖⟪(h i : X → H) x, v⟫_ℂ‖ ^ 2 := by
      calc ‖v‖ ^ 2 ≤ (√B * ‖localAnalysis h x v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
        _ = B * ‖localAnalysis h x v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB_pos.le]
        _ = B * ∑ i : ι, ‖⟪(h i : X → H) x, v⟫_ℂ‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [localAnalysis_apply]
    exact (inv_mul_le_iff₀ hB_pos).mpr hsq
  · rw [mem_mgSupport_iff, not_not] at hx
    have hfin_W : Module.finrank ℂ (rangeFunction A' x) = 0 := by
      rw [← hxRank.2, hx, finrank_bot]
    have hW_bot : rangeFunction A' x = ⊥ := Submodule.finrank_eq_zero.mp hfin_W
    rw [hW_bot, Submodule.mem_bot] at hv
    simp [hv]

/-- A.e. pointwise range-function equality `J_h(x) = J_{A'}(x)` for the Moore–Penrose oblique dual
family `h = obliqueDualFamily A A' hC`. -/
theorem prop_2_7_rangeFunction_ae {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    {μM : Measure M} [SigmaFinite μX] [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {A A' : ι → Lp H 2 μX} {A₀ B : ℝ}
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hrank : ∀ᵐ x ∂μX, (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
      Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x))
    (hC : ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C) :
    ∀ᵐ x ∂μX, rangeFunction (obliqueDualFamily A A' hC) x = rangeFunction A' x := by
  let h := obliqueDualFamily A A' hC
  have hB_pos : 0 < B := hA.pos.trans_le hA.le
  filter_upwards [ae_all_iff.2 (coeFn_obliqueDualFamily_ae A A' hC),
    lower_bound_obliqueDualFun_ae hg hA hrank hC] with x hxEq hxLow
  have hle : rangeFunction h x ≤ rangeFunction A' x := by
    rw [rangeFunction_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only [h]
    rw [hxEq i]
    by_cases hx : x ∈ mgSupport A
    · rw [obliqueDualFun_of_mem_mgSupport hx]
      exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction A' x j)
    · rw [obliqueDualFun_of_notMem_mgSupport hx]
      exact Submodule.zero_mem _
  refine le_antisymm hle fun v hv ↦ ?_
  let w := v - (rangeFunction h x).starProjection v
  have hw_W : w ∈ rangeFunction A' x :=
    Submodule.sub_mem _ hv (hle (Submodule.starProjection_apply_mem _ _))
  have hw_orth : w ∈ (rangeFunction h x)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hsum0 : ∑ i : ι, ‖⟪(h i : X → H) x, w⟫_ℂ‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 := (Submodule.mem_orthogonal _ _).1 hw_orth _ (generator_mem_rangeFunction h x i)
    simp [hi0]
  have hnorm0 : B⁻¹ * ‖w‖ ^ 2 ≤ 0 := (hxLow w hw_W).trans_eq hsum0
  have hw0 : w = 0 := by
    have hnorm_le : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnorm0 (inv_pos.mpr hB_pos)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _)))
  have hveq : v = (rangeFunction h x).starProjection v := sub_eq_zero.mp hw0
  rw [hveq]
  exact Submodule.starProjection_apply_mem _ _

/-- The Moore–Penrose dual system `E_D(h)` is a continuous frame for `S_D(h)` with lower frame
bound `B⁻¹`. -/
theorem prop_2_7_isContinuousFrame {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    {μM : Measure M} [SigmaFinite μX] [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {A A' : ι → Lp H 2 μX} {A₀ B B' : ℝ}
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B')
    (hrank : ∀ᵐ x ∂μX, (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
      Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x))
    (hC : ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C) :
    ∃ B₁ : ℝ, IsContinuousFrame (μM.prod Measure.count)
      (mgSystem g (obliqueDualFamily A A' hC))
      (mgSpace g (obliqueDualFamily A A' hC)) B⁻¹ B₁ := by
  obtain ⟨C, hC_pos, hC_ae⟩ := hC
  let h := obliqueDualFamily A A' ⟨C, hC_pos, hC_ae⟩
  let B₁ : ℝ := max B⁻¹ (C ^ 2 * B')
  refine ⟨B₁, ?_⟩
  have hB_pos : 0 < B := hA.pos.trans_le hA.le
  have hBessel := isContinuousBessel_obliqueDualFamily hg hA' hC_ae ⟨C, hC_pos, hC_ae⟩
  have hBessel_ae := ((isContinuousBessel_mgSystem_iff_ae hg h (C ^ 2 * B')).1 hBessel).2
  rw [isContinuousFrame_mgSpace_iff_ae hg h B⁻¹ B₁]
  refine ⟨inv_pos.mpr hB_pos, le_max_left _ _, ?_⟩
  filter_upwards [prop_2_7_rangeFunction_ae hg hA hrank ⟨C, hC_pos, hC_ae⟩,
    lower_bound_obliqueDualFun_ae hg hA hrank ⟨C, hC_pos, hC_ae⟩, hBessel_ae]
    with x hxRange hxLow hxUpp u hu
  refine ⟨hxLow u (hxRange ▸ hu), (hxUpp u).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Explicit Moore–Penrose pseudoinverse construction of an oblique MG-dual family generating the
same closed multiplication-invariant subspace `S_D(h) = S_D(A')`. -/
theorem prop_2_7_obliqueDualConstruction {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    {μM : Measure M} [SigmaFinite μX] [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {A A' : ι → Lp H 2 μX} {A₀ B B' : ℝ}
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B')
    (hrank : ∀ᵐ x ∂μX, (mixedGramMatrix A A' x).rank = Module.finrank ℂ (rangeFunction A x) ∧
      Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction A' x))
    (hC : ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' x).pinv‖ ≤ C) :
    IsObliqueMGDual μM g A (obliqueDualFamily A A' hC) ∧
      mgSpace g (obliqueDualFamily A A' hC) = mgSpace g A' := by
  let h := obliqueDualFamily A A' hC
  have hrange_ae := prop_2_7_rangeFunction_ae hg hA hrank hC
  have hmgSpace : mgSpace g h = mgSpace g A' := by
    ext f
    rw [mem_mgSpace_iff_ae hg h f, mem_mgSpace_iff_ae hg A' f]
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩ <;> filter_upwards [hf, hrange_ae] with x hfx hrx
    · rwa [← hrx]
    · rwa [hrx]
  obtain ⟨B₁, hh_frame⟩ := prop_2_7_isContinuousFrame hg hA hA' hrank hC
  have halt : IsAlternateMGDual μM g A h := by
    refine ((prop_2_4_isAlternateMGDual_tfae hg hA hh_frame.isContinuousBessel).out 1 2).2 ?_
    filter_upwards [ae_all_iff.2 (coeFn_obliqueDualFamily_ae A A' hC), hrank] with x hxEq hxRank
    exact fun _ hu ↦ localSynthesis_localAnalysis_obliqueDualFun_eq_self hxEq hxRank hu
  have hrank_h : ∀ᵐ x ∂μX,
      (mixedGramMatrix A h x).rank = Module.finrank ℂ (rangeFunction A x) ∧
        Module.finrank ℂ (rangeFunction A x) = Module.finrank ℂ (rangeFunction h x) := by
    filter_upwards [hrank, hrange_ae] with x hxRank hxRange
    have hbij : Function.Bijective
        (Submodule.restrictedOrthogonalProj (rangeFunction A x) (rangeFunction A' x)) :=
      (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' x).2 hxRank
    have hbij_h : Function.Bijective
        (Submodule.restrictedOrthogonalProj (rangeFunction A x) (rangeFunction h x)) := by
      have hcongr : ∀ W₁ W₂ : Submodule ℂ H,
          [W₁.HasOrthogonalProjection] → [W₂.HasOrthogonalProjection] → W₁ = W₂ →
          Function.Bijective (Submodule.restrictedOrthogonalProj (rangeFunction A x) W₁) →
          Function.Bijective (Submodule.restrictedOrthogonalProj (rangeFunction A x) W₂) := by
        rintro _ _ _ _ rfl h0; exact h0
      exact hcongr (rangeFunction A' x) (rangeFunction h x) hxRange.symm hbij
    exact (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A h x).1 hbij_h
  exact ⟨prop_2_5_isObliqueMGDual hg hA hh_frame halt hrank_h, hmgSpace⟩

end ObliqueDualConstructionTheorem

section LiteralTypoCounterexample

private lemma memLp_dFun_smul_e₀ :
    MemLp (fun α : XDual ↦ ((dFun α : ℝ) : ℂ) • e₀) 2 μDual := by
  have hasm : AEStronglyMeasurable (fun α : XDual ↦ ((dFun α : ℝ) : ℂ) • e₀) μDual :=
    (Complex.continuous_ofReal.comp continuous_dFun).aestronglyMeasurable.smul_const e₀
  refine MemLp.of_bound hasm 1 (Eventually.of_forall fun α ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dFun_nonneg α), norm_e₀,
    mul_one]
  exact dFun_le_one α

private lemma posSemidef_finOne_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (Matrix.of (fun _ _ : Fin 1 ↦ ((r : ℝ) : ℂ))).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Fin.eq_zero i, Fin.eq_zero j]
  · have hsum : star x ⬝ᵥ (Matrix.of (fun _ _ : Fin 1 ↦ ((r : ℝ) : ℂ))).mulVec x =
        ((r : ℝ) : ℂ) * (x 0 * star (x 0)) := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [hsum]
    have hnorm : x 0 * star (x 0) = ((Complex.normSq (x 0) : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.mul_conj]
    rw [hnorm, ← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (mul_nonneg hr (Complex.normSq_nonneg _))

private lemma sqrt_finOne_diag {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (hM00 : M 0 0 = ((r ^ 2 : ℝ) : ℂ)) :
    CFC.sqrt M 0 0 = ((r : ℝ) : ℂ) := by
  set S := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hS_re : ((RCLike.re (S 0 0) : ℝ) : ℂ) = S 0 0 := by
    have hh : star (S 0 0) = S 0 0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS_psd.isHermitian.eq 0) 0
    have him : (S 0 0).im = 0 := by
      have := congrArg Complex.im hh
      simp at this
      linarith
    exact Complex.ext rfl him.symm
  have hmul : (S 0 0) * (S 0 0) = ((r ^ 2 : ℝ) : ℂ) := by
    have h00 := congrFun (congrFun hS_sq 0) 0
    simpa [Matrix.mul_apply, hM00] using h00
  have hre_sq : RCLike.re (S 0 0) ^ 2 = r ^ 2 := by
    rw [← hS_re, ← Complex.ofReal_mul, ← sq] at hmul
    exact Complex.ofReal_inj.mp hmul
  have hre_nonneg : 0 ≤ RCLike.re (S 0 0) := by
    have h0le : (0 : ℂ) ≤ S 0 0 := hS_psd.diag_nonneg
    rw [← hS_re] at h0le
    exact Complex.zero_le_real.mp h0le
  have hre_eq : RCLike.re (S 0 0) = r := (sq_eq_sq₀ hre_nonneg hr).mp hre_sq
  rw [← hS_re, hre_eq]

private lemma matrix_pinv_finOne_of_pos {M : Matrix (Fin 1) (Fin 1) ℂ}
    {r : ℝ} (hr : 0 < r) (hM00 : M 0 0 = ((r : ℝ) : ℂ)) :
    M.pinv = Matrix.of (fun _ _ : Fin 1 ↦ ((r⁻¹ : ℝ) : ℂ)) := by
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _ : Fin 1 ↦ ((r⁻¹ : ℝ) : ℂ))
  have hMD : M * D = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [D, Matrix.mul_apply, hM00, hr.ne']
  have hDM : D * M = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [D, Matrix.mul_apply, hM00, hr.ne']
  have hMP : Matrix.IsMoorePenroseInverse M D :=
    ⟨by rw [hMD, Matrix.one_mul], by rw [hDM, Matrix.one_mul],
      by rw [hMD]; exact Matrix.isHermitian_one, by rw [hDM]; exact Matrix.isHermitian_one⟩
  exact hMP.eq_pinv.symm

/-- Concrete harmonic-analysis counterexample showing that the literal self-Gramian expression
`G_A(x)^{1/2} G_{A, A}(x)^† G_{A'}(x)^{1/2}` (with `G_{A, A}` in place of `G_{A, A'}`) fails
to be essentially uniformly bounded on `mgSupport A` even when `A` and `A'` satisfy all hypotheses
of the oblique decomposition equivalence (`S_D(A) = S_D(A')`, `R = 1 > 0`, and full mixed-Gramian
rank a.e.). -/
theorem prop_2_6_literal_typo_counterexample :
    ∃ A A' : Fin 1 → Lp HCoset 2 μDual,
      IsParsevalDetermining μDual (Measure.count : Measure Γℤ)
        (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) ∧
      IsContinuousBessel ((Measure.count : Measure Γℤ).prod Measure.count)
        (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A) 1 ∧
      IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
        (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A')
        (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A') 1 1 ∧
      0 < (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A).infCosineAngle
        (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A') ∧
      0 < (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A').infCosineAngle
        (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A) ∧
      (∀ᵐ α ∂μDual,
        (mixedGramMatrix A A' α).rank = Module.finrank ℂ (rangeFunction A α) ∧
          Module.finrank ℂ (rangeFunction A α) = Module.finrank ℂ (rangeFunction A' α)) ∧
      ¬ ∃ C > 0, ∀ᵐ α ∂μDual, α ∈ mgSupport A →
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A α))).comp
            ((Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A α).pinv).comp
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A' α))))‖ ≤ C := by
  let g : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  let A : Fin 1 → Lp HCoset 2 μDual :=
    fun _ ↦ memLp_dFun_smul_e₀.toLp (fun α ↦ ((dFun α : ℝ) : ℂ) • e₀)
  let A' : Fin 1 → Lp HCoset 2 μDual := A_e₀
  have hA_coe : (A 0 : XDual → HCoset) =ᵐ[μDual] fun α ↦ ((dFun α : ℝ) : ℂ) • e₀ :=
    memLp_dFun_smul_e₀.coeFn_toLp
  have hBessel_A : IsContinuousBessel ((Measure.count : Measure Γℤ).prod Measure.count)
      (mgSystem g A) 1 := by
    rw [isContinuousBessel_mgSystem_iff_ae isParsevalDetermining_XDual A 1]
    refine ⟨zero_le_one, ?_⟩
    filter_upwards [hA_coe] with α hα u
    have hfin1 : ∀ i : Fin 1, (A i : XDual → HCoset) α = ((dFun α : ℝ) : ℂ) • e₀ := fun i ↦ by
      rw [Fin.eq_zero i, hα]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      hfin1 0, one_mul]
    have hle : ‖⟪((dFun α : ℝ) : ℂ) • e₀, u⟫_ℂ‖ ≤ ‖u‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dFun_nonneg α), norm_e₀,
        mul_one]
      exact mul_le_of_le_one_left (norm_nonneg u) (dFun_le_one α)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hrange_ae : ∀ᵐ α ∂μDual, rangeFunction A α = rangeFunction A' α := by
    filter_upwards [ae_dFun_pos, hA_coe, coeFn_A_e₀] with α hα_pos hαA hαA'
    rw [rangeFunction_def, rangeFunction_def]
    have hs1 : Set.range (fun i : Fin 1 ↦ (A i : XDual → HCoset) α) =
        {((dFun α : ℝ) : ℂ) • e₀} := by
      ext v; simp [Fin.exists_fin_one, hαA, eq_comm]
    have hs2 : Set.range (fun i : Fin 1 ↦ (A' i : XDual → HCoset) α) = {e₀} := by
      ext v; dsimp only [A']; simp [Fin.exists_fin_one, hαA', eq_comm]
    rw [hs1, hs2, Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (Complex.ofReal_ne_zero.mpr hα_pos.ne'))]
  have hmgSpace_eq : mgSpace g A = mgSpace g A' := by
    ext f
    rw [mem_mgSpace_iff_ae isParsevalDetermining_XDual A f,
      mem_mgSpace_iff_ae isParsevalDetermining_XDual A' f]
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩ <;> filter_upwards [hf, hrange_ae] with α hfa hra
    · rwa [← hra]
    · rwa [hra]
  have hinf_eq : ∀ V W : Submodule ℂ (Lp HCoset 2 μDual),
      [V.HasOrthogonalProjection] → [W.HasOrthogonalProjection] → V = W →
      0 < V.infCosineAngle W := by
    rintro _ _ _ _ rfl
    rw [Submodule.infCosineAngle_self]
    exact zero_lt_one
  have hcos1 : 0 < (mgSpace g A).infCosineAngle (mgSpace g A') :=
    hinf_eq (mgSpace g A) (mgSpace g A') hmgSpace_eq
  have hcos2 : 0 < (mgSpace g A').infCosineAngle (mgSpace g A) :=
    hinf_eq (mgSpace g A') (mgSpace g A) hmgSpace_eq.symm
  have hrank_ae : ∀ᵐ α ∂μDual,
      (mixedGramMatrix A A' α).rank = Module.finrank ℂ (rangeFunction A α) ∧
        Module.finrank ℂ (rangeFunction A α) = Module.finrank ℂ (rangeFunction A' α) := by
    filter_upwards [hrange_ae] with α hα
    have hbij : Function.Bijective
        (Submodule.restrictedOrthogonalProj (rangeFunction A α) (rangeFunction A' α)) := by
      rw [Submodule.bijective_restrictedOrthogonalProj_iff]
      have hpos : ∀ W₁ W₂ : Submodule ℂ HCoset,
          [W₁.HasOrthogonalProjection] → [W₂.HasOrthogonalProjection] → W₁ = W₂ →
          0 < W₁.infCosineAngle W₂ ∧ 0 < W₂.infCosineAngle W₁ := by
        rintro _ _ _ _ rfl
        rw [Submodule.infCosineAngle_self]
        exact ⟨zero_lt_one, zero_lt_one⟩
      exact hpos (rangeFunction A α) (rangeFunction A' α) hα
    exact (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' α).1 hbij
  refine ⟨A, A', isParsevalDetermining_XDual, hBessel_A, isContinuousFrame_mgSpace_A_e₀,
    hcos1, hcos2, hrank_ae, ?_⟩
  rintro ⟨C, hC_pos, hC_ae⟩
  have hae_bd : ∀ᵐ α ∂μDual, C⁻¹ ≤ dFun α := by
    filter_upwards [ae_dFun_pos, hA_coe, coeFn_A_e₀, hC_ae] with α hα_pos hαA hαA' hCα
    have hmem_supp : α ∈ mgSupport A := by
      rw [mem_mgSupport_iff_exists]
      refine ⟨0, ?_⟩
      rw [hαA]
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne')
        (norm_ne_zero_iff.mp (by rw [norm_e₀]; exact one_ne_zero))
    have hnormC := hCα hmem_supp
    have hGA00 : gramMatrix A α 0 0 = ((dFun α ^ 2 : ℝ) : ℂ) := by
      rw [gramMatrix_apply, hαA, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        norm_e₀, Complex.conj_ofReal]
      push_cast; ring
    have hGA'00 : gramMatrix A' α 0 0 = ((1 ^ 2 : ℝ) : ℂ) := by
      rw [gramMatrix_apply, hαA', inner_self_eq_norm_sq_to_K, norm_e₀]
      norm_num
    have hGA_psd : (gramMatrix A α).PosSemidef := by
      have hmat : gramMatrix A α = Matrix.of (fun _ _ : Fin 1 ↦ ((dFun α ^ 2 : ℝ) : ℂ)) := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact hGA00
      rw [hmat]; exact posSemidef_finOne_of_nonneg (sq_nonneg _)
    have hGA'_psd : (gramMatrix A' α).PosSemidef := by
      have hmat : gramMatrix A' α = Matrix.of (fun _ _ : Fin 1 ↦ ((1 : ℝ) : ℂ)) := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simpa using hGA'00
      rw [hmat]; exact posSemidef_finOne_of_nonneg zero_le_one
    have hS_A : CFC.sqrt (gramMatrix A α) 0 0 = ((dFun α : ℝ) : ℂ) :=
      sqrt_finOne_diag hGA_psd (dFun_nonneg α) hGA00
    have hS_A' : CFC.sqrt (gramMatrix A' α) 0 0 = (1 : ℂ) :=
      sqrt_finOne_diag hGA'_psd zero_le_one hGA'00
    have hMP : (mixedGramMatrix A A α).pinv =
        Matrix.of (fun _ _ : Fin 1 ↦ (((dFun α ^ 2)⁻¹ : ℝ) : ℂ)) :=
      matrix_pinv_finOne_of_pos (sq_pos_of_pos hα_pos)
        (by simpa [mixedGramMatrix_self] using hGA00)
    let v₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
    have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
    let T := (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A α))).comp
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A α).pinv).comp
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix A' α))))
    have hTv₀ : T v₀ = (((dFun α)⁻¹ : ℝ) : ℂ) • v₀ := by
      ext i
      rw [Fin.eq_zero i]
      simp only [T, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply_apply,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hS_A, hMP,
        Matrix.of_apply, hS_A', PiLp.smul_apply, smul_eq_mul, v₀, PiLp.single_apply]
      push_cast
      field_simp [hα_pos.ne']
    have hinv_le : (dFun α)⁻¹ ≤ C := by
      have h1 : (dFun α)⁻¹ = ‖T v₀‖ := by
        rw [hTv₀, norm_smul, hv₀_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      calc (dFun α)⁻¹ = ‖T v₀‖ := h1
        _ ≤ ‖T‖ * ‖v₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖T‖ := by rw [hv₀_norm, mul_one]
        _ ≤ C := hnormC
    exact (inv_le_comm₀ hC_pos hα_pos).mpr hinv_le
  have hmeas0 : μDual {α : XDual | dFun α < C⁻¹} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (Eventually.mono hae_bd fun _ h ↦ not_lt.mpr h)
  exact (measure_dFun_lt_pos (inv_pos.mpr hC_pos)).ne' hmeas0

end LiteralTypoCounterexample

section NondegenerateWitness

/-- Non-degenerate standing-hypothesis witness for Proposition 2.7
(`prop_2_7_obliqueDualConstruction`) on `(XDual, μDual, dualEvalLp, HCoset)` with `A = A_e₀` and
`A' = B_rot (fun _ ↦ 1 / 2)`: jointly witnesses `IsParsevalDetermining`, `(1, 1)`-continuous
frames for `mgSpace g A` and `mgSpace g A'`, a.e. full mixed-Gramian rank, the uniform
Moore–Penrose pseudoinverse bound `hC`, oblique MG-duality of `obliqueDualFamily A A' hC`,
non-triviality `mgSpace ≠ ⊥`, and strict subspace separation
`mgSpace g (obliqueDualFamily A A' hC) = mgSpace g A' ≠ mgSpace g A`. -/
theorem exists_nondegenerate_prop_2_7_witness :
    ∃ (A A' : Fin 1 → Lp HCoset 2 μDual)
      (hC : ∃ C > 0, ∀ᵐ α ∂μDual, α ∈ mgSupport A →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' α).pinv‖ ≤ C),
      IsParsevalDetermining μDual (Measure.count : Measure Γℤ)
        (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) ∧
      IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
        (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A)
        (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A) 1 1 ∧
      IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
        (mgSystem (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A')
        (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A') 1 1 ∧
      (∀ᵐ α ∂μDual,
        (mixedGramMatrix A A' α).rank = Fintype.card (Fin 1) ∧
        (mixedGramMatrix A A' α).rank = Module.finrank ℂ (rangeFunction A α) ∧
        Module.finrank ℂ (rangeFunction A α) = Module.finrank ℂ (rangeFunction A' α)) ∧
      IsObliqueMGDual (Measure.count : Measure Γℤ)
        (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A (obliqueDualFamily A A' hC) ∧
      mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A ≠ ⊥ ∧
      mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A' ≠ ⊥ ∧
      mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) (obliqueDualFamily A A' hC) =
        mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A' ∧
      mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) (obliqueDualFamily A A' hC) ≠
        mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A := by
  let g : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  let w : XDual → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hw_meas : AEStronglyMeasurable w μDual := aestronglyMeasurable_const
  have hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  let A : Fin 1 → Lp HCoset 2 μDual := A_e₀
  let A' : Fin 1 → Lp HCoset 2 μDual := B_rot w hw_meas hw_bnd
  have hg : IsParsevalDetermining μDual (Measure.count : Measure Γℤ) g :=
    isParsevalDetermining_XDual
  have hA : IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (mgSystem g A) (mgSpace g A) 1 1 :=
    isContinuousFrame_mgSpace_A_e₀
  have hA' : IsContinuousFrame ((Measure.count : Measure Γℤ).prod Measure.count)
      (mgSystem g A') (mgSpace g A') 1 1 :=
    isContinuousFrame_mgSpace_B_rot w hw_meas hw_bnd
  have hrank_full : ∀ᵐ α ∂μDual,
      (mixedGramMatrix A A' α).rank = Fintype.card (Fin 1) ∧
      (mixedGramMatrix A A' α).rank = Module.finrank ℂ (rangeFunction A α) ∧
      Module.finrank ℂ (rangeFunction A α) = Module.finrank ℂ (rangeFunction A' α) := by
    filter_upwards [rangeFunction_A_e₀_ae, rangeFunction_B_rot_ae w hw_meas hw_bnd,
      infCosineAngle_rangeFunction_A_e₀_B_rot_ae w hw_meas hw_bnd,
      infCosineAngle_rangeFunction_B_rot_A_e₀_ae w hw_meas hw_bnd]
      with α hRA hRA' hcos1 hcos2
    have hfinA : Module.finrank ℂ (rangeFunction A α) = 1 := by
      rw [hRA]
      exact finrank_span_singleton (norm_ne_zero_iff.mp (by rw [norm_e₀]; exact one_ne_zero))
    have hfinA' : Module.finrank ℂ (rangeFunction A' α) = 1 := by
      rw [hRA']
      exact finrank_span_singleton
        (norm_ne_zero_iff.mp (by rw [norm_rotVec (hw_bnd α).1 (hw_bnd α).2]; exact one_ne_zero))
    have hbij : Function.Bijective
        (Submodule.restrictedOrthogonalProj (rangeFunction A α) (rangeFunction A' α)) :=
      (Submodule.bijective_restrictedOrthogonalProj_iff _ _).2
        ⟨by rw [hcos1]; norm_num, by rw [hcos2]; norm_num⟩
    have hrank := (bijective_restrictedOrthogonalProj_iff_rank_mixedGramMatrix A A' α).1 hbij
    exact ⟨hrank.1.trans (hfinA.trans (Fintype.card_fin 1).symm), hrank⟩
  have hrank : ∀ᵐ α ∂μDual,
      (mixedGramMatrix A A' α).rank = Module.finrank ℂ (rangeFunction A α) ∧
      Module.finrank ℂ (rangeFunction A α) = Module.finrank ℂ (rangeFunction A' α) :=
    Eventually.mono hrank_full fun _ h ↦ h.2
  have hC : ∃ C > 0, ∀ᵐ α ∂μDual, α ∈ mgSupport A →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix A A' α).pinv‖ ≤ C := by
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [coeFn_A_e₀, coeFn_B_rot w hw_meas hw_bnd] with α hαA hαA' _
    have hM00 : mixedGramMatrix A A' α 0 0 = ((1 / 2 : ℝ) : ℂ) := by
      rw [mixedGramMatrix_apply, hαA, hαA', inner_rotVec_e₀]
    have hpinv : (mixedGramMatrix A A' α).pinv =
        Matrix.of (fun _ _ : Fin 1 ↦ ((2 : ℝ) : ℂ)) := by
      have h := matrix_pinv_finOne_of_pos (by norm_num : (0 : ℝ) < 1 / 2) hM00
      simpa using h
    rw [hpinv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.of (fun _ _ : Fin 1 ↦ ((2 : ℝ) : ℂ))) v‖ ^ 2 = (2 * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Matrix.mulVec, dotProduct]
      ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq.le
  obtain ⟨hObl, hSpaceEq⟩ :=
    prop_2_7_obliqueDualConstruction hg hA hA'.isContinuousBessel hrank hC
  have hneA : mgSpace g A ≠ ⊥ := by
    intro hbot
    have horth := orthonormal_mgSystem_of_ae_norm_eq_one A
      (Eventually.mono coeFn_A_e₀ fun _ h ↦ by rw [h, norm_e₀])
    have hmem : mgSystem g A (1, 0) ∈ mgSpace g A := mgSystem_mem_mgSpace g A (1, 0)
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := horth.norm_eq_one (1, 0)
    rw [hmem, norm_zero] at h1
    exact zero_ne_one h1
  have hneA' : mgSpace g A' ≠ ⊥ := by
    intro hbot
    have horth := orthonormal_mgSystem_of_ae_norm_eq_one A'
      (Eventually.mono (coeFn_B_rot w hw_meas hw_bnd) fun α h ↦ by
        rw [h]; exact norm_rotVec (hw_bnd α).1 (hw_bnd α).2)
    have hmem : mgSystem g A' (1, 0) ∈ mgSpace g A' := mgSystem_mem_mgSpace g A' (1, 0)
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := horth.norm_eq_one (1, 0)
    rw [hmem, norm_zero] at h1
    exact zero_ne_one h1
  have hsupp_ae : ∀ᵐ α ∂μDual, α ∈ mgSupport A := by
    filter_upwards [rangeFunction_A_e₀_ae] with α hα
    rw [mem_mgSupport_iff, hα]
    intro hbot
    have he0 : e₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self e₀)
    have hnorm0 := norm_e₀
    rw [he0, norm_zero] at hnorm0
    exact zero_ne_one hnorm0
  have hleAA' : (mgSpace g A).infCosineAngle (mgSpace g A') ≤ 1 / 2 := by
    by_contra! hlt
    have hae := (le_infCosineAngle_mgSpace_iff_ae hg A A'
      (Submodule.infCosineAngle_nonneg _ _) (Submodule.infCosineAngle_le_one _ _)).1 le_rfl
    obtain ⟨α, hα1, hα2, hα3⟩ :=
      (hae.and (hsupp_ae.and (infCosineAngle_rangeFunction_A_e₀_B_rot_ae w hw_meas hw_bnd))).exists
    have hle := hα1 hα2
    rw [hα3] at hle
    exact (hle.trans_lt hlt).false
  have hSpaceNe : mgSpace g (obliqueDualFamily A A' hC) ≠ mgSpace g A := by
    rw [hSpaceEq]
    intro heq
    have hinf : ∀ W₁ W₂ : Submodule ℂ (Lp HCoset 2 μDual),
        [W₁.HasOrthogonalProjection] → [W₂.HasOrthogonalProjection] →
        W₁ = W₂ → W₁.infCosineAngle W₂ = 1 := by
      rintro _ _ _ _ rfl; exact Submodule.infCosineAngle_self _
    rw [hinf (mgSpace g A) (mgSpace g A') heq.symm] at hleAA'
    norm_num at hleAA'
  exact ⟨A, A', hC, hg, hA, hA', hrank_full, hObl, hneA, hneA', hSpaceEq, hSpaceNe⟩

end NondegenerateWitness

end Papers.arxiv_2301_07448
