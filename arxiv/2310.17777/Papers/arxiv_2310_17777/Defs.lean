module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v2, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LinearInformation
public import Mathlib.Data.PNat.Interval
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Foundations for Generalized Tractability of Linear Approximation Problems

This module formalizes the foundational definitions and shared analytical lemmas for generalized
tractability of linear approximation problems between Hilbert spaces, following Sections 1 and 2.1
of Emenike, Hickernell, and Kritzer (*A Unified Treatment of Tractability for Approximation
Problems Defined on Hilbert Spaces*).

Given a sequence of compact linear solution operators `sol d : F d →L[𝕜] G d` indexed by dimension
`d : ℕ+`, we bridge the 0-indexed approximation numbers `ContinuousLinearMap.singularValue` to
1-indexed singular values `Papers.arxiv_2310_17777.singVal`, relate them to
`ContinuousLinearMap.infoComplexity`, and build compact diagonal operators
`Papers.arxiv_2310_17777.diagOp` on `ℓ²(ℕ, ℝ)` for counterexamples and sharpness witnesses. We
formulate both the literal paper tractability conditions
`Papers.arxiv_2310_17777.IsRawPaperTractabilityFun` and the repaired conditions
`Papers.arxiv_2310_17777.IsBaseTractabilityFun` / `Papers.arxiv_2310_17777.IsTractabilityFun`,
together with `Papers.arxiv_2310_17777.IsTractable` /
`Papers.arxiv_2310_17777.IsStronglyTractable`, the adaptive linear-information equivalence,
optimal parameter sets, restricted/tail index sums, and the core upper and lower
information-complexity bounds shared across the main tractability characterizations.

## Main declarations

* 1-indexed singular values and diagonal operators: `Papers.arxiv_2310_17777.singVal`,
  `Papers.arxiv_2310_17777.singVal_def`, `Papers.arxiv_2310_17777.singVal_nonneg`,
  `Papers.arxiv_2310_17777.singVal_antitone`, `Papers.arxiv_2310_17777.tendsto_singVal`,
  `Papers.arxiv_2310_17777.singVal_pos_iff_infinite`,
  `Papers.arxiv_2310_17777.infoComplexity_le_iff_singVal`,
  `Papers.arxiv_2310_17777.lt_infoComplexity_iff_singVal`,
  `Papers.arxiv_2310_17777.singVal_infoComplexity_succ_le`, `Papers.arxiv_2310_17777.diagOp`,
  `Papers.arxiv_2310_17777.diagOp_def`, `Papers.arxiv_2310_17777.diagOp_apply`,
  `Papers.arxiv_2310_17777.singularValue_diagOp`,
  `Papers.arxiv_2310_17777.isCompactOperator_diagOp`,
  `Papers.arxiv_2310_17777.infinite_pos_singularValue_diagOp`.
* Tractability functions and small-error limit: `Papers.arxiv_2310_17777.TZero`,
  `Papers.arxiv_2310_17777.TZero_def`, `Papers.arxiv_2310_17777.IsRawPaperTractabilityFun`,
  `Papers.arxiv_2310_17777.IsBaseTractabilityFun`,
  `Papers.arxiv_2310_17777.IsTractabilityFun`,
  `Papers.arxiv_2310_17777.IsBaseTractabilityFun.TZero_pos`,
  `Papers.arxiv_2310_17777.IsBaseTractabilityFun.TZero_le_apply`,
  `Papers.arxiv_2310_17777.IsBaseTractabilityFun.TZero_mono`,
  `Papers.arxiv_2310_17777.IsBaseTractabilityFun.TZero_eq_tendsto`,
  `Papers.arxiv_2310_17777.IsBaseTractabilityFun.tendsto_inv_atTop_TZero`.
* Parameter orders, tractability, and optimal sets: `Papers.arxiv_2310_17777.paramNonneg`,
  `Papers.arxiv_2310_17777.paramLt`, `Papers.arxiv_2310_17777.paramLe`,
  `Papers.arxiv_2310_17777.exists_paramLt_smul_eq`, `Papers.arxiv_2310_17777.IsTractable`,
  `Papers.arxiv_2310_17777.IsStronglyTractable`, `Papers.arxiv_2310_17777.IsTractable.mono`,
  `Papers.arxiv_2310_17777.IsStronglyTractable.mono`,
  `Papers.arxiv_2310_17777.IsStronglyTractable.isTractable`,
  `Papers.arxiv_2310_17777.isTractable_iff_exists_adaptiveLinearAlgorithm`,
  `Papers.arxiv_2310_17777.isStronglyTractable_iff_exists_adaptiveLinearAlgorithm`,
  `Papers.arxiv_2310_17777.tractableClosure`,
  `Papers.arxiv_2310_17777.stronglyTractableClosure`, `Papers.arxiv_2310_17777.optParams`.
* Tail and restricted index sums and shared core bounds: `Papers.arxiv_2310_17777.TailSummable`,
  `Papers.arxiv_2310_17777.tailSum`, `Papers.arxiv_2310_17777.RestSummable`,
  `Papers.arxiv_2310_17777.restSum`, `Papers.arxiv_2310_17777.restSum_top`,
  `Papers.arxiv_2310_17777.restSummable_top`, `Papers.arxiv_2310_17777.tailSummable_one`,
  `Papers.arxiv_2310_17777.tailSum_one`, `Papers.arxiv_2310_17777.restSum_eq_zero_of_lt`,
  `Papers.arxiv_2310_17777.restSummable_of_lt`, `Papers.arxiv_2310_17777.restSummable_nat`,
  `Papers.arxiv_2310_17777.restSum_nat_eq_finset_sum`, `Papers.arxiv_2310_17777.restSum_self`,
  `Papers.arxiv_2310_17777.restSum_nonneg`, `Papers.arxiv_2310_17777.tailSum_nonneg`,
  `Papers.arxiv_2310_17777.restSum_le_tailSum`, `Papers.arxiv_2310_17777.restSum_le_of_le`,
  `Papers.arxiv_2310_17777.tailSum_le_of_le`,
  `Papers.arxiv_2310_17777.tailSum_le_tailSum_of_le`,
  `Papers.arxiv_2310_17777.restSum_le_restSum_of_subset`,
  `Papers.arxiv_2310_17777.infoComplexity_le_of_restSum_bound`,
  `Papers.arxiv_2310_17777.nat_le_mul_apply_of_rightContinuous`.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v2`): Section 1
  (`eq:errcrit`, `eq:comp_def`, `eq:Tspec`) and Subsection 2.1 (`sec:not`, `eq:tract_def`,
  `eq:strong_tract_def`, `eq:Tconditions`, `eq:Tnondecreasing`, `eq:Tlim`, `eq:T0`,
  `eq:ptauassume`, `eq:Poptdef`, `eq:Psoptdef`), plus shared upper/lower complexity bounds
  supporting `thm_main_strong_tract2`, `thm_main_tract2`, `thm:subhT`,
  `thm_main_rest_strong_tract`, and `thm_main_rest_tract`.

## Formalization Notes

* In `\eqref{eq:Tlim}`, the paper assumes `\lim_{\varepsilon \to 0} T(\varepsilon^{-1}, d, \vp) =
  \infty` for all `\vp \in [0, \infty)^s` including `\vp = 0`, which conflicts with
  `\eqref{eq:ptauassume}` at `\vp = 0` (`\tau = 2` forces `T(x, d, 0)` to be bounded) and fails on
  the polynomial and quasi-polynomial examples in `tab:commonT`. `IsBaseTractabilityFun` and
  `IsTractabilityFun` scope `tendsto_top` to strictly positive parameters `\forall j, 0 < p j`,
  while `IsRawPaperTractabilityFun` retains the literal conditions.
* In the necessity proofs of `thm_main_strong_tract2`, `thm_main_tract2`,
  `thm_main_rest_strong_tract`, and `thm_main_rest_tract`, passing from pointwise bounds to
  `\lambda_{i,d}^{-1}` uses right-continuity of `x \mapsto T(x, d', p)` (`rightContinuous` in
  `IsBaseTractabilityFun`).
-/

public section

namespace Papers.arxiv_2310_17777

open Filter Topology
open scoped InnerProductSpace NNReal

/-! ### 1. One-Indexed Singular Values and Information Complexity Bridges -/

section SingVal

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- The `1`-indexed `i`-th singular value `\lambda_{i, d}` of `sol d`, shifted from the
`0`-indexed approximation number `ContinuousLinearMap.singularValue`. -/
noncomputable def singVal (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (d i : ℕ+) : ℝ :=
  ((sol d).singularValue ((i : ℕ) - 1) : ℝ)

/-- Definitional formula for `singVal`. -/
theorem singVal_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (d i : ℕ+) :
    singVal sol d i = ((sol d).singularValue ((i : ℕ) - 1) : ℝ) := by
  rw [singVal]

/-- Every `1`-indexed singular value is nonnegative. -/
theorem singVal_nonneg (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (d i : ℕ+) :
    0 ≤ singVal sol d i := by
  rw [singVal_def]
  exact NNReal.coe_nonneg _

/-- The `1`-indexed singular values of `sol d` form an antitone sequence. -/
theorem singVal_antitone (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (d : ℕ+) :
    Antitone (singVal sol d) := by
  intro i j hij
  rw [singVal_def, singVal_def]
  exact NNReal.coe_le_coe.mpr ((sol d).antitone_singularValue (Nat.sub_le_sub_right hij 1))

/-- For a compact operator `sol d`, its `1`-indexed singular values tend to `0`. -/
theorem tendsto_singVal {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {d : ℕ+}
    (hcomp : IsCompactOperator (sol d)) :
    Tendsto (fun i : ℕ+ ↦ singVal sol d i) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ ((sol d).singularValue n : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mpr hcomp.tendsto_singularValue
  have hsub : Tendsto (fun i : ℕ+ ↦ (i : ℕ) - 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun n ↦
      Filter.eventually_atTop.mpr ⟨Nat.succPNat n, fun i hi ↦ by
        have hi' : n + 1 ≤ (i : ℕ) := hi
        omega⟩
  simp_rw [singVal_def]
  exact hlim.comp hsub

/-- Every `1`-indexed singular value of `sol d` is positive if and only if infinitely many
`0`-indexed approximation numbers of `sol d` are positive. -/
theorem singVal_pos_iff_infinite (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (d : ℕ+) :
    (∀ i : ℕ+, 0 < singVal sol d i) ↔ Set.Infinite {n : ℕ | 0 < (sol d).singularValue n} := by
  constructor
  · intro hpos
    have huniv : {n : ℕ | 0 < (sol d).singularValue n} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h := hpos (Nat.succPNat n)
      rw [singVal_def, Nat.succPNat_coe, Nat.succ_sub_one] at h
      exact NNReal.coe_pos.mp h
    rw [huniv]
    exact Set.infinite_univ
  · intro hinf i
    obtain ⟨n, hn, hgt⟩ := hinf.exists_gt ((i : ℕ) - 1)
    rw [singVal_def]
    have hle : (sol d).singularValue n ≤ (sol d).singularValue ((i : ℕ) - 1) :=
      (sol d).antitone_singularValue hgt.le
    exact NNReal.coe_pos.mpr (lt_of_lt_of_le hn hle)

/-- Bridge relating `(sol d).infoComplexity ε ≤ n` to the `(n + 1)`-st singular value. -/
theorem infoComplexity_le_iff_singVal {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {d : ℕ+}
    (hcomp : IsCompactOperator (sol d)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (sol d).infoComplexity ε ≤ n ↔ singVal sol d (Nat.succPNat n) ≤ ε := by
  rw [singVal_def, Nat.succPNat_coe, Nat.succ_sub_one]
  exact ContinuousLinearMap.infoComplexity_le_iff hcomp.tendsto_singularValue hε

/-- Bridge relating `n < (sol d).infoComplexity ε` to the `(n + 1)`-st singular value. -/
theorem lt_infoComplexity_iff_singVal {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {d : ℕ+}
    (hcomp : IsCompactOperator (sol d)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    n < (sol d).infoComplexity ε ↔ ε < singVal sol d (Nat.succPNat n) := by
  rw [singVal_def, Nat.succPNat_coe, Nat.succ_sub_one]
  exact ContinuousLinearMap.lt_infoComplexity_iff hcomp.tendsto_singularValue hε

/-- For a compact operator `sol d` and `0 < ε`, the `(infoComplexity ε + 1)`-st singular value is
at most `ε`. -/
theorem singVal_infoComplexity_succ_le {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {d : ℕ+}
    (hcomp : IsCompactOperator (sol d)) {ε : ℝ} (hε : 0 < ε) :
    singVal sol d (Nat.succPNat ((sol d).infoComplexity ε)) ≤ ε := by
  rw [singVal_def, Nat.succPNat_coe, Nat.succ_sub_one]
  exact ContinuousLinearMap.singularValue_infoComplexity_le hcomp.tendsto_singularValue hε

end SingVal

/-! ### 2. Diagonal Compact Operators on `ℓ²(ℕ, ℝ)` -/

section DiagOp

/-- Diagonal bounded linear operator on `ℓ²(ℕ, ℝ)` acting by pointwise multiplication
`x n ↦ w n * x n`. -/
noncomputable def diagOp (w : ℕ → ℝ) (hbdd : ∃ C, ∀ n, |w n| ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) ⟨w, memℓp_infty (by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C, by rintro _ ⟨n, rfl⟩; simpa [Real.norm_eq_abs] using hC n⟩)⟩

/-- Definitional formula for `diagOp`. -/
theorem diagOp_def (w : ℕ → ℝ) (hbdd : ∃ C, ∀ n, |w n| ≤ C) :
    diagOp w hbdd = lp.diagonalCLM (p := 2) ⟨w, memℓp_infty (by
      obtain ⟨C, hC⟩ := hbdd
      exact ⟨C, by rintro _ ⟨n, rfl⟩; simpa [Real.norm_eq_abs] using hC n⟩)⟩ := by
  rw [diagOp]

/-- Pointwise coordinate evaluation of `diagOp`. -/
@[simp]
theorem diagOp_apply (w : ℕ → ℝ) (hbdd : ∃ C, ∀ n, |w n| ≤ C)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagOp w hbdd x n = w n * x n := by
  rw [diagOp_def, lp.diagonalCLM_apply]

private lemma decreasingRearrangement_eq_of_antitone {w : ℕ → ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (hw_anti : Antitone w) (n : ℕ) :
    TauCeti.decreasingRearrangement w n = w n := by
  have hbdd : BddAbove (Set.range w) := ⟨w 0, by rintro _ ⟨i, rfl⟩; exact hw_anti i.zero_le⟩
  refine le_antisymm ?_ ?_
  · refine TauCeti.decreasingRearrangement_le_of_card_le (hw0 n) (s := Finset.range n)
      (by simp) fun i hi ↦ ?_
    simp only [Finset.mem_range, not_lt] at hi
    exact hw_anti hi
  · refine TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (n + 1)) (by simp)
      fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi
    exact hw_anti (Nat.le_of_lt_succ hi)

/-- For a nonnegative antitone bounded weight sequence `w`, the `n`-th approximation number of
`diagOp w hbdd` equals `w n`. -/
theorem singularValue_diagOp {w : ℕ → ℝ} (hbdd : ∃ C, ∀ n, |w n| ≤ C)
    (hw0 : ∀ n, 0 ≤ w n) (hw_anti : Antitone w) (n : ℕ) :
    ((diagOp w hbdd).singularValue n : ℝ) = w n := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  have hb_apply (i : ℕ) : diagOp w hbdd (b i) = w i • b i := by
    ext k
    simp only [diagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hbi : b i = lp.single 2 i (1 : ℝ) := by
      rw [← b.repr_symm_single i]
      rfl
    rw [hbi, lp.single_apply, Pi.single_apply]
    split_ifs with hk
    · subst hk; simp
    · simp
  have horth : Pairwise fun i j ↦ ⟪diagOp w hbdd (b i), diagOp w hbdd (b j)⟫_ℝ = 0 := by
    intro i j hij
    rw [hb_apply i, hb_apply j, inner_smul_left, inner_smul_right,
      b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  rw [b.singularValue_eq_decreasingRearrangement horth n]
  have hnorm : (fun i ↦ ‖diagOp w hbdd (b i)‖) = w := by
    ext i
    rw [hb_apply i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_of_nonneg (hw0 i)]
  rw [hnorm]
  exact decreasingRearrangement_eq_of_antitone hw0 hw_anti n

/-- If `w n → 0`, then `diagOp w hbdd` is a compact operator. -/
theorem isCompactOperator_diagOp {w : ℕ → ℝ} (hbdd : ∃ C, ∀ n, |w n| ≤ C)
    (hw_lim : Tendsto w atTop (𝓝 0)) :
    IsCompactOperator (diagOp w hbdd) := by
  rw [diagOp_def]
  refine lp.isCompactOperator_diagonalCLM (𝕜 := ℝ) (p := 2) _ ?_
  rw [Nat.cofinite_eq_atTop]
  simpa using hw_lim.norm

/-- If every weight `w n` is strictly positive, then `diagOp w hbdd` has infinitely many positive
approximation numbers. -/
theorem infinite_pos_singularValue_diagOp {w : ℕ → ℝ} (hbdd : ∃ C, ∀ n, |w n| ≤ C)
    (hw_pos : ∀ n, 0 < w n) :
    Set.Infinite {n : ℕ | 0 < (diagOp w hbdd).singularValue n} := by
  have huniv : {n : ℕ | 0 < (diagOp w hbdd).singularValue n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [pos_iff_ne_zero]
    intro hzero
    have hrank : (diagOp w hbdd).rank ≤ n :=
      ContinuousLinearMap.singularValue_eq_zero_iff_rank_le.mp hzero
    let e : Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun j ↦ lp.single 2 (j : ℕ) 1
    have he_li : LinearIndependent ℝ e :=
      (lp.linearIndependent_single_one (p := 2) (𝕜 := ℝ)).comp _ Fin.val_injective
    have himg : (fun j : Fin (n + 1) ↦ diagOp w hbdd (e j)) =
        (fun j : Fin (n + 1) ↦ Units.mk0 (w j) (hw_pos j).ne') • e := by
      funext j
      rw [Pi.smul_apply', Units.smul_def]
      ext k
      rw [diagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst hk
        simp [e]
      · simp [e, lp.single_apply, Pi.single_eq_of_ne hk]
    have himg_li : LinearIndependent ℝ (fun j : Fin (n + 1) ↦ diagOp w hbdd (e j)) := by
      rw [himg]
      exact he_li.units_smul _
    have hsub : Submodule.span ℝ (Set.range (fun j : Fin (n + 1) ↦ diagOp w hbdd (e j))) ≤
        LinearMap.range (diagOp w hbdd : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    have hfin : FiniteDimensional ℝ
        (Submodule.span ℝ (Set.range (fun j : Fin (n + 1) ↦ diagOp w hbdd (e j)))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hrank_span : ((n + 1 : ℕ) : Cardinal) ≤
        Module.rank ℝ
          (Submodule.span ℝ (Set.range (fun j : Fin (n + 1) ↦ diagOp w hbdd (e j)))) := by
      rw [← Module.finrank_eq_rank, finrank_span_eq_card himg_li, Fintype.card_fin]
    have hle : ((n + 1 : ℕ) : Cardinal) ≤ (n : Cardinal) :=
      hrank_span.trans ((Submodule.rank_mono hsub).trans (by exact_mod_cast hrank))
    exact absurd (Nat.cast_le.mp hle) (by omega)
  rw [huniv]
  exact Set.infinite_univ

end DiagOp

/-! ### 3. Tractability Function Conditions and Small-Error Limit -/

section TractabilityFun

/-- Small-error infimum limit `T(0, d, p) = inf_{x > 0} T(x, d, p)` of a tractability function. -/
noncomputable def TZero {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (d : ℕ+)
    (p : Fin s → ℝ) : ℝ :=
  sInf ((fun x ↦ T x d p) '' Set.Ioi 0)

/-- Definitional formula for `TZero`. -/
theorem TZero_def {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (d : ℕ+) (p : Fin s → ℝ) :
    TZero T d p = sInf ((fun x ↦ T x d p) '' Set.Ioi 0) := by
  rw [TZero]

/-- Literal tractability function axioms from the source paper, requiring divergence to `∞` for
all nonnegative parameters `p` (including `p = 0`) together with supermultiplicative scaling in
`τ`. -/
structure IsRawPaperTractabilityFun {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) : Prop where
  /-- Positivity of `T(x, d, p)` for `0 < x` and nonnegative `p`. -/
  pos : ∀ {x : ℝ} {d : ℕ+} {p : Fin s → ℝ}, 0 < x → (∀ j, 0 ≤ p j) → 0 < T x d p
  /-- Monotonicity of `T` in `x > 0`, `d`, and nonnegative `p`. -/
  mono : ∀ {x₁ x₂ : ℝ} {d₁ d₂ : ℕ+} {p₁ p₂ : Fin s → ℝ},
    0 < x₁ → x₁ ≤ x₂ → d₁ ≤ d₂ → (∀ j, 0 ≤ p₁ j) → (∀ j, p₁ j ≤ p₂ j) →
      T x₁ d₁ p₁ ≤ T x₂ d₂ p₂
  /-- Divergence `T(x, d, p) → ∞` as `x → ∞` for every nonnegative parameter `p`. -/
  tendsto_top : ∀ (d : ℕ+) (p : Fin s → ℝ), (∀ j, 0 ≤ p j) →
    Tendsto (fun x ↦ T x d p) atTop atTop
  /-- Positivity of the infimum limit `T(0, 1, 0)`. -/
  tZero_pos : 0 < TZero T 1 0
  /-- Power-scaling bound `T(x, d, p) ^ τ ≤ K * T(x, d, τ • p)` for `1 ≤ τ` and `p ≥ 0`. -/
  pow_le : ∀ (p : Fin s → ℝ) (τ : ℝ), (∀ j, 0 ≤ p j) → 1 ≤ τ →
    ∃ K > 0, ∀ (x : ℝ) (d : ℕ+), 0 < x → T x d p ^ τ ≤ K * T x d (τ • p)

/-- Repaired base tractability function axioms (without the `pow_le` scaling law), scoping
divergence `T(x, d, p) → ∞` to strictly positive parameters `∀ j, 0 < p j` and requiring
right-continuity in `x > 0`. -/
structure IsBaseTractabilityFun {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) : Prop where
  /-- Positivity of `T(x, d, p)` for `0 < x` and nonnegative `p`. -/
  pos : ∀ {x : ℝ} {d : ℕ+} {p : Fin s → ℝ}, 0 < x → (∀ j, 0 ≤ p j) → 0 < T x d p
  /-- Monotonicity of `T` in `x > 0`, `d`, and nonnegative `p`. -/
  mono : ∀ {x₁ x₂ : ℝ} {d₁ d₂ : ℕ+} {p₁ p₂ : Fin s → ℝ},
    0 < x₁ → x₁ ≤ x₂ → d₁ ≤ d₂ → (∀ j, 0 ≤ p₁ j) → (∀ j, p₁ j ≤ p₂ j) →
      T x₁ d₁ p₁ ≤ T x₂ d₂ p₂
  /-- Positivity of the infimum limit `T(0, 1, 0)`. -/
  tZero_pos : 0 < TZero T 1 0
  /-- Divergence `T(x, d, p) → ∞` as `x → ∞` for every strictly positive parameter `p`. -/
  tendsto_top : ∀ (d : ℕ+) (p : Fin s → ℝ), (∀ j, 0 < p j) →
    Tendsto (fun x ↦ T x d p) atTop atTop
  /-- Right-continuity of `t ↦ T(t, d, p)` on `(0, ∞)` for nonnegative `p`. -/
  rightContinuous : ∀ (d : ℕ+) (p : Fin s → ℝ) (x : ℝ), (∀ j, 0 ≤ p j) → 0 < x →
    ContinuousWithinAt (fun t ↦ T t d p) (Set.Ici x) x

/-- Full repaired tractability function axioms, extending `IsBaseTractabilityFun` with the
power-scaling bound `pow_le` for `1 ≤ τ` and nonnegative `p`. -/
structure IsTractabilityFun {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) : Prop
    extends IsBaseTractabilityFun T where
  /-- Power-scaling bound `T(x, d, p) ^ τ ≤ K * T(x, d, τ • p)` for `1 ≤ τ` and `p ≥ 0`. -/
  pow_le : ∀ (p : Fin s → ℝ) (τ : ℝ), (∀ j, 0 ≤ p j) → 1 ≤ τ →
    ∃ K > 0, ∀ (x : ℝ) (d : ℕ+), 0 < x → T x d p ^ τ ≤ K * T x d (τ • p)

namespace IsBaseTractabilityFun

private lemma bddBelow_image_Ioi {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    (hT : IsBaseTractabilityFun T) (d : ℕ+) {p : Fin s → ℝ} (hp : ∀ j, 0 ≤ p j) :
    BddBelow ((fun x ↦ T x d p) '' Set.Ioi 0) :=
  ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hT.pos hx hp).le⟩

private lemma nonempty_image_Ioi {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ)
    (d : ℕ+) (p : Fin s → ℝ) :
    ((fun x ↦ T x d p) '' Set.Ioi 0).Nonempty :=
  ⟨T 1 d p, 1, zero_lt_one, rfl⟩

/-- `TZero T d p ≤ T x d p` for every `x > 0`, `d : ℕ+`, and nonnegative `p`. -/
theorem TZero_le_apply {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    (hT : IsBaseTractabilityFun T) {x : ℝ} (hx : 0 < x) (d : ℕ+) {p : Fin s → ℝ}
    (hp : ∀ j, 0 ≤ p j) :
    TZero T d p ≤ T x d p := by
  rw [TZero_def]
  exact csInf_le (hT.bddBelow_image_Ioi d hp) ⟨x, hx, rfl⟩

/-- `TZero T d p` is monotone in `d` and nonnegative `p`. -/
theorem TZero_mono {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    (hT : IsBaseTractabilityFun T) {d₁ d₂ : ℕ+} (hd : d₁ ≤ d₂)
    {p₁ p₂ : Fin s → ℝ} (hp₁ : ∀ j, 0 ≤ p₁ j) (hp : ∀ j, p₁ j ≤ p₂ j) :
    TZero T d₁ p₁ ≤ TZero T d₂ p₂ := by
  rw [TZero_def]
  refine le_csInf (nonempty_image_Ioi T d₂ p₂) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hT.TZero_le_apply hx d₁ hp₁).trans (hT.mono hx le_rfl hd hp₁ hp)

/-- `TZero T d p` is strictly positive for every `d : ℕ+` and nonnegative `p`. -/
theorem TZero_pos {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    (hT : IsBaseTractabilityFun T) (d : ℕ+) {p : Fin s → ℝ} (hp : ∀ j, 0 ≤ p j) :
    0 < TZero T d p := by
  refine lt_of_lt_of_le hT.tZero_pos ?_
  exact hT.TZero_mono d.pos (fun _ ↦ le_rfl) hp

/-- `T(x, d, p)` tends to `TZero T d p` as `x → 0⁺`. -/
theorem TZero_eq_tendsto {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    (hT : IsBaseTractabilityFun T) (d : ℕ+) {p : Fin s → ℝ} (hp : ∀ j, 0 ≤ p j) :
    Tendsto (fun x ↦ T x d p) (𝓝[>] 0) (𝓝 (TZero T d p)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ha.trans_le (hT.TZero_le_apply hx d hp)
  · rw [TZero_def] at hb
    obtain ⟨y, ⟨x₀, hx₀, rfl⟩, hyb⟩ :=
      (csInf_lt_iff (hT.bddBelow_image_Ioi d hp) (nonempty_image_Ioi T d p)).mp hb
    filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
    exact (hT.mono hx.1 hx.2.le le_rfl hp (fun _ ↦ le_rfl)).trans_lt hyb

/-- `T(ε⁻¹, d, p)` tends to `TZero T d p` as `ε → ∞`. -/
theorem tendsto_inv_atTop_TZero {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    (hT : IsBaseTractabilityFun T) (d : ℕ+) {p : Fin s → ℝ} (hp : ∀ j, 0 ≤ p j) :
    Tendsto (fun ε : ℝ ↦ T ε⁻¹ d p) atTop (𝓝 (TZero T d p)) :=
  (hT.TZero_eq_tendsto d hp).comp tendsto_inv_atTop_nhdsGT_zero

end IsBaseTractabilityFun

end TractabilityFun

/-! ### 4. Parameter Orders, Tractability, Adaptive Bridge, and Optimal Sets -/

section TractabilityDefs

/-- Nonnegativity of every coordinate of a parameter vector `p : Fin s → ℝ`. -/
def paramNonneg {s : ℕ+} (p : Fin s → ℝ) : Prop :=
  ∀ j : Fin s, 0 ≤ p j

/-- Definitional equivalence for `paramNonneg`. -/
theorem paramNonneg_def {s : ℕ+} (p : Fin s → ℝ) :
    paramNonneg p ↔ ∀ j : Fin s, 0 ≤ p j := by
  rw [paramNonneg]

/-- Componentwise strict inequality `p₁ < p₂` on `Fin s → ℝ`. -/
def paramLt {s : ℕ+} (p₁ p₂ : Fin s → ℝ) : Prop :=
  ∀ j : Fin s, p₁ j < p₂ j

/-- Definitional equivalence for `paramLt`. -/
theorem paramLt_def {s : ℕ+} (p₁ p₂ : Fin s → ℝ) :
    paramLt p₁ p₂ ↔ ∀ j : Fin s, p₁ j < p₂ j := by
  rw [paramLt]

/-- Componentwise non-strict inequality `p₁ ≤ p₂` on `Fin s → ℝ`. -/
def paramLe {s : ℕ+} (p₁ p₂ : Fin s → ℝ) : Prop :=
  ∀ j : Fin s, p₁ j ≤ p₂ j

/-- Definitional equivalence for `paramLe`. -/
theorem paramLe_def {s : ℕ+} (p₁ p₂ : Fin s → ℝ) :
    paramLe p₁ p₂ ↔ ∀ j : Fin s, p₁ j ≤ p₂ j := by
  rw [paramLe]

/-- The zero parameter vector is nonnegative. -/
theorem paramNonneg_zero {s : ℕ+} : paramNonneg (0 : Fin s → ℝ) :=
  (paramNonneg_def _).mpr fun _ ↦ le_rfl

/-- Scaling a nonnegative parameter vector by a nonnegative scalar preserves nonnegativity. -/
theorem paramNonneg_smul {s : ℕ+} {τ : ℝ} (hτ : 0 ≤ τ) {p : Fin s → ℝ}
    (hp : paramNonneg p) : paramNonneg (τ • p) :=
  (paramNonneg_def _).mpr fun j ↦ mul_nonneg hτ ((paramNonneg_def _).mp hp j)

/-- Reflexivity of `paramLe`. -/
theorem paramLe_refl {s : ℕ+} (p : Fin s → ℝ) : paramLe p p :=
  (paramLe_def _ _).mpr fun _ ↦ le_rfl

/-- Transitivity of `paramLe`. -/
theorem paramLe_trans {s : ℕ+} {p₁ p₂ p₃ : Fin s → ℝ}
    (h₁₂ : paramLe p₁ p₂) (h₂₃ : paramLe p₂ p₃) : paramLe p₁ p₃ :=
  (paramLe_def _ _).mpr fun j ↦
    ((paramLe_def _ _).mp h₁₂ j).trans ((paramLe_def _ _).mp h₂₃ j)

/-- Antisymmetry of `paramLe`. -/
theorem paramLe_antisymm {s : ℕ+} {p₁ p₂ : Fin s → ℝ}
    (h₁₂ : paramLe p₁ p₂) (h₂₁ : paramLe p₂ p₁) : p₁ = p₂ :=
  funext fun j ↦ le_antisymm ((paramLe_def _ _).mp h₁₂ j) ((paramLe_def _ _).mp h₂₁ j)

/-- Componentwise strict inequality implies componentwise non-strict inequality. -/
theorem paramLe_of_paramLt {s : ℕ+} {p₁ p₂ : Fin s → ℝ} (h : paramLt p₁ p₂) :
    paramLe p₁ p₂ :=
  (paramLe_def _ _).mpr fun j ↦ ((paramLt_def _ _).mp h j).le

/-- Nonnegativity transfers upward along `paramLe`. -/
theorem paramNonneg_of_paramLe {s : ℕ+} {p₁ p₂ : Fin s → ℝ}
    (hp₁ : paramNonneg p₁) (h : paramLe p₁ p₂) : paramNonneg p₂ :=
  (paramNonneg_def _).mpr fun j ↦
    ((paramNonneg_def _).mp hp₁ j).trans ((paramLe_def _ _).mp h j)

/-- Nonnegativity transfers upward along `paramLt`. -/
theorem paramNonneg_of_paramLt {s : ℕ+} {p₁ p₂ : Fin s → ℝ}
    (hp₁ : paramNonneg p₁) (h : paramLt p₁ p₂) : paramNonneg p₂ :=
  paramNonneg_of_paramLe hp₁ (paramLe_of_paramLt h)

/-- Transitivity of `paramLt`. -/
theorem paramLt_trans {s : ℕ+} {p₁ p₂ p₃ : Fin s → ℝ}
    (h₁₂ : paramLt p₁ p₂) (h₂₃ : paramLt p₂ p₃) : paramLt p₁ p₃ :=
  (paramLt_def _ _).mpr fun j ↦
    ((paramLt_def _ _).mp h₁₂ j).trans ((paramLt_def _ _).mp h₂₃ j)

/-- Irreflexivity of `paramLt`. -/
theorem paramLt_irrefl {s : ℕ+} (p : Fin s → ℝ) : ¬ paramLt p p := by
  intro h
  exact lt_irrefl (p ⟨0, s.pos⟩) ((paramLt_def _ _).mp h ⟨0, s.pos⟩)

/-- For `0 ≤ pStar < p'`, there exist `p` and `τ > 1` with `pStar < p < p'` and `τ • p = p'`. -/
theorem exists_paramLt_smul_eq {s : ℕ+} {pStar p' : Fin s → ℝ}
    (hpStar : paramNonneg pStar) (hlt : paramLt pStar p') :
    ∃ (p : Fin s → ℝ) (τ : ℝ), 1 < τ ∧ paramNonneg p ∧
      paramLt pStar p ∧ paramLt p p' ∧ τ • p = p' := by
  have hnonneg_j (j : Fin s) : 0 ≤ pStar j := (paramNonneg_def _).mp hpStar j
  have hlt_j (j : Fin s) : pStar j < p' j := (paramLt_def _ _).mp hlt j
  have hp'_pos (j : Fin s) : 0 < p' j := (hnonneg_j j).trans_lt (hlt_j j)
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin s ↦ pStar j / p' j
  have hm_nonneg : 0 ≤ m := by
    have h0 := Finset.le_sup' (fun j : Fin s ↦ pStar j / p' j) (Finset.mem_univ ⟨0, s.pos⟩)
    exact (div_nonneg (hnonneg_j ⟨0, s.pos⟩) (hp'_pos ⟨0, s.pos⟩).le).trans h0
  have hm_lt : m < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ (div_lt_one (hp'_pos j)).mpr (hlt_j j)
  let r : ℝ := (1 + m) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hm_lt_r : m < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  refine ⟨r • p', r⁻¹, one_lt_inv₀ hr_pos |>.mpr hr_lt_one, ?_, ?_, ?_, ?_⟩
  · exact paramNonneg_smul hr_pos.le (paramNonneg_of_paramLt hpStar hlt)
  · refine (paramLt_def _ _).mpr fun j ↦ ?_
    have hdiv : pStar j / p' j < r :=
      (Finset.le_sup' (fun k : Fin s ↦ pStar k / p' k) (Finset.mem_univ j)).trans_lt hm_lt_r
    simpa [Pi.smul_apply, smul_eq_mul] using (div_lt_iff₀ (hp'_pos j)).mp hdiv
  · refine (paramLt_def _ _).mpr fun j ↦ ?_
    simpa [Pi.smul_apply, smul_eq_mul] using mul_lt_of_lt_one_left (hp'_pos j) hr_lt_one
  · ext j
    simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hr_pos.ne']

section TractableDef

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- A sequence of linear solution operators `sol` is `T`-tractable with parameter `p` if `p ≥ 0`
and there exists `C > 0` independent of `ε` and `d` such that `comp(ε, d) ≤ C * T(ε⁻¹, d, p)` for
all `ε > 0` and `d : ℕ+`. -/
def IsTractable (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) : Prop :=
  paramNonneg p ∧
    ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), 0 < ε →
      ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ d p

/-- Definitional equivalence for `IsTractable`. -/
theorem isTractable_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) :
    IsTractable sol T p ↔
      paramNonneg p ∧ ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), 0 < ε →
        ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ d p := by
  rw [IsTractable]

/-- A sequence of linear solution operators `sol` is strongly `T`-tractable with parameter `p` if
`p ≥ 0` and there exists `C > 0` independent of `ε` and `d` such that
`comp(ε, d) ≤ C * T(ε⁻¹, 1, p)` for all `ε > 0` and `d : ℕ+`. -/
def IsStronglyTractable (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) : Prop :=
  paramNonneg p ∧
    ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), 0 < ε →
      ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ 1 p

/-- Definitional equivalence for `IsStronglyTractable`. -/
theorem isStronglyTractable_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) :
    IsStronglyTractable sol T p ↔
      paramNonneg p ∧ ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), 0 < ε →
        ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ 1 p := by
  rw [IsStronglyTractable]

/-- `T`-tractability is monotone upward in `p` under a base tractability function. -/
theorem IsTractable.mono {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T) {p₁ p₂ : Fin s → ℝ}
    (htract : IsTractable sol T p₁) (hle : paramLe p₁ p₂) :
    IsTractable sol T p₂ := by
  rw [isTractable_def] at htract ⊢
  rcases htract with ⟨hp₁, C, hC, hbound⟩
  refine ⟨paramNonneg_of_paramLe hp₁ hle, C, hC, fun ε d hε ↦ (hbound ε d hε).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact hT.mono (inv_pos.mpr hε) le_rfl le_rfl ((paramNonneg_def _).mp hp₁)
    ((paramLe_def _ _).mp hle)

/-- Strong `T`-tractability is monotone upward in `p` under a base tractability function. -/
theorem IsStronglyTractable.mono {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T) {p₁ p₂ : Fin s → ℝ}
    (htract : IsStronglyTractable sol T p₁) (hle : paramLe p₁ p₂) :
    IsStronglyTractable sol T p₂ := by
  rw [isStronglyTractable_def] at htract ⊢
  rcases htract with ⟨hp₁, C, hC, hbound⟩
  refine ⟨paramNonneg_of_paramLe hp₁ hle, C, hC, fun ε d hε ↦ (hbound ε d hε).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact hT.mono (inv_pos.mpr hε) le_rfl le_rfl ((paramNonneg_def _).mp hp₁)
    ((paramLe_def _ _).mp hle)

/-- Strong `T`-tractability implies `T`-tractability under a base tractability function. -/
theorem IsStronglyTractable.isTractable {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T) {p : Fin s → ℝ}
    (hstrong : IsStronglyTractable sol T p) :
    IsTractable sol T p := by
  rw [isStronglyTractable_def] at hstrong
  rw [isTractable_def]
  rcases hstrong with ⟨hp, C, hC, hbound⟩
  refine ⟨hp, C, hC, fun ε d hε ↦ (hbound ε d hε).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact hT.mono (inv_pos.mpr hε) le_rfl d.pos ((paramNonneg_def _).mp hp) fun _ ↦ le_rfl

private lemma infoComplexity_le_iff_exists_adaptiveLinearAlgorithm
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (Aop : E →L[𝕜] H) (hcomp : IsCompactOperator Aop) {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    (Aop.infoComplexity ε : ℝ) ≤ b ↔
      ∃ (n : ℕ) (A : ContinuousLinearMap.AdaptiveLinearAlgorithm 𝕜 E H n),
        (∀ x ∈ Metric.closedBall (0 : E) 1, ‖Aop x - A.eval x‖ ≤ ε) ∧ (n : ℝ) ≤ b := by
  let S : Set ℕ := {n : ℕ | ∃ A : ContinuousLinearMap.AdaptiveLinearAlgorithm 𝕜 E H n,
    ∀ x ∈ Metric.closedBall (0 : E) 1, ‖Aop x - A.eval x‖ ≤ ε}
  have hsInf : Aop.infoComplexity ε = sInf S :=
    ContinuousLinearMap.infoComplexity_eq_sInf_adaptiveLinearAlgorithm Aop hcomp hε
  constructor
  · intro hle
    have hSne : S.Nonempty := by
      obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_adaptiveLinearAlgorithm_error_le_singularValue
        Aop hcomp (Aop.infoComplexity ε)
      refine ⟨Aop.infoComplexity ε, A, fun x hx ↦ (hA x hx).trans ?_⟩
      exact ContinuousLinearMap.singularValue_infoComplexity_le hcomp.tendsto_singularValue hε
    obtain ⟨A, hA⟩ := Nat.sInf_mem hSne
    exact ⟨sInf S, A, hA, by simpa only [hsInf] using hle⟩
  · rintro ⟨n, A, hA, hnb⟩
    rw [hsInf]
    exact (Nat.cast_le.mpr (Nat.sInf_le (s := S) (m := n) ⟨A, hA⟩)).trans hnb

/-- For compact operators `sol d` from Hilbert spaces, `T`-tractability is equivalent to the
existence of deterministic adaptive linear-information algorithms of budget at most
`C * T(ε⁻¹, d, p)` achieving worst-case unit-ball error at most `ε`. -/
theorem isTractable_iff_exists_adaptiveLinearAlgorithm [∀ d, CompleteSpace (F d)]
    (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (hcomp : ∀ d, IsCompactOperator (sol d)) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) :
    IsTractable sol T p ↔
      paramNonneg p ∧ ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), 0 < ε →
        ∃ (n : ℕ) (A : ContinuousLinearMap.AdaptiveLinearAlgorithm 𝕜 (F d) (G d) n),
          (∀ x ∈ Metric.closedBall (0 : F d) 1, ‖sol d x - A.eval x‖ ≤ ε) ∧
            (n : ℝ) ≤ C * T ε⁻¹ d p := by
  rw [isTractable_def]
  constructor
  · rintro ⟨hp, C, hC, hbound⟩
    refine ⟨hp, C, hC, fun ε d hε ↦ ?_⟩
    exact (infoComplexity_le_iff_exists_adaptiveLinearAlgorithm (sol d) (hcomp d) hε
      (C * T ε⁻¹ d p)).mp (hbound ε d hε)
  · rintro ⟨hp, C, hC, halg⟩
    refine ⟨hp, C, hC, fun ε d hε ↦ ?_⟩
    exact (infoComplexity_le_iff_exists_adaptiveLinearAlgorithm (sol d) (hcomp d) hε
      (C * T ε⁻¹ d p)).mpr (halg ε d hε)

/-- For compact operators `sol d` from Hilbert spaces, strong `T`-tractability is equivalent to
the existence of deterministic adaptive linear-information algorithms of budget at most
`C * T(ε⁻¹, 1, p)` achieving worst-case unit-ball error at most `ε`. -/
theorem isStronglyTractable_iff_exists_adaptiveLinearAlgorithm [∀ d, CompleteSpace (F d)]
    (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (hcomp : ∀ d, IsCompactOperator (sol d)) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (p : Fin s → ℝ) :
    IsStronglyTractable sol T p ↔
      paramNonneg p ∧ ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), 0 < ε →
        ∃ (n : ℕ) (A : ContinuousLinearMap.AdaptiveLinearAlgorithm 𝕜 (F d) (G d) n),
          (∀ x ∈ Metric.closedBall (0 : F d) 1, ‖sol d x - A.eval x‖ ≤ ε) ∧
            (n : ℝ) ≤ C * T ε⁻¹ 1 p := by
  rw [isStronglyTractable_def]
  constructor
  · rintro ⟨hp, C, hC, hbound⟩
    refine ⟨hp, C, hC, fun ε d hε ↦ ?_⟩
    exact (infoComplexity_le_iff_exists_adaptiveLinearAlgorithm (sol d) (hcomp d) hε
      (C * T ε⁻¹ 1 p)).mp (hbound ε d hε)
  · rintro ⟨hp, C, hC, halg⟩
    refine ⟨hp, C, hC, fun ε d hε ↦ ?_⟩
    exact (infoComplexity_le_iff_exists_adaptiveLinearAlgorithm (sol d) (hcomp d) hε
      (C * T ε⁻¹ 1 p)).mpr (halg ε d hε)

/-- Closure of the set of `T`-tractable parameter vectors `p* ≥ 0` such that every `p > p*`
witnesses `IsTractable sol T p`. -/
def tractableClosure (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) : Set (Fin s → ℝ) :=
  {pStar | paramNonneg pStar ∧ ∀ p, paramLt pStar p → IsTractable sol T p}

/-- Definitional characterization of membership in `tractableClosure`. -/
theorem tractableClosure_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (pStar : Fin s → ℝ) :
    pStar ∈ tractableClosure sol T ↔
      paramNonneg pStar ∧ ∀ p, paramLt pStar p → IsTractable sol T p := by
  rw [tractableClosure, Set.mem_ofPred_eq]

/-- Closure of the set of strongly `T`-tractable parameter vectors `p* ≥ 0` such that every
`p > p*` witnesses `IsStronglyTractable sol T p`. -/
def stronglyTractableClosure (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) : Set (Fin s → ℝ) :=
  {pStar | paramNonneg pStar ∧ ∀ p, paramLt pStar p → IsStronglyTractable sol T p}

/-- Definitional characterization of membership in `stronglyTractableClosure`. -/
theorem stronglyTractableClosure_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (pStar : Fin s → ℝ) :
    pStar ∈ stronglyTractableClosure sol T ↔
      paramNonneg pStar ∧ ∀ p, paramLt pStar p → IsStronglyTractable sol T p := by
  rw [stronglyTractableClosure, Set.mem_ofPred_eq]

/-- Set of Pareto-minimal (optimal) parameter vectors in `S`: elements `pStar ∈ S` such that no
distinct `p ∈ S` satisfies `paramLe p pStar`. -/
def optParams {s : ℕ+} (S : Set (Fin s → ℝ)) : Set (Fin s → ℝ) :=
  {pStar ∈ S | ∀ p ∈ S, p ≠ pStar → ¬ paramLe p pStar}

/-- Definitional characterization of membership in `optParams`. -/
theorem optParams_def {s : ℕ+} (S : Set (Fin s → ℝ)) (pStar : Fin s → ℝ) :
    pStar ∈ optParams S ↔ pStar ∈ S ∧ ∀ p ∈ S, p ≠ pStar → ¬ paramLe p pStar := by
  rw [optParams, Set.mem_ofPred_eq]

end TractableDef

end TractabilityDefs

/-! ### 5. Tail and Restricted Index Sums and Shared Core Bounds -/

section Sums

/-- Summability of the tail series `∑_{i ≥ N} f i` over `ℕ+`. -/
def TailSummable (f : ℕ+ → ℝ) (N : ℕ) : Prop :=
  Summable fun i : ℕ+ ↦ if N ≤ (i : ℕ) then f i else 0

/-- Definitional equivalence for `TailSummable`. -/
theorem tailSummable_def (f : ℕ+ → ℝ) (N : ℕ) :
    TailSummable f N ↔ Summable fun i : ℕ+ ↦ if N ≤ (i : ℕ) then f i else 0 := by
  rw [TailSummable]

/-- Unconditional tail series `∑_{i ≥ N} f i` over `ℕ+`. -/
noncomputable def tailSum (f : ℕ+ → ℝ) (N : ℕ) : ℝ :=
  ∑' i : ℕ+, if N ≤ (i : ℕ) then f i else 0

/-- Definitional formula for `tailSum`. -/
theorem tailSum_def (f : ℕ+ → ℝ) (N : ℕ) :
    tailSum f N = ∑' i : ℕ+, if N ≤ (i : ℕ) then f i else 0 := by
  rw [tailSum]

/-- Summability of the restricted series `∑_{N ≤ i ≤ U} f i` over `ℕ+` with upper bound
`U : WithTop ℕ`. -/
def RestSummable (f : ℕ+ → ℝ) (N : ℕ) (U : WithTop ℕ) : Prop :=
  Summable fun i : ℕ+ ↦ if N ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U then f i else 0

/-- Definitional equivalence for `RestSummable`. -/
theorem restSummable_def (f : ℕ+ → ℝ) (N : ℕ) (U : WithTop ℕ) :
    RestSummable f N U ↔
      Summable fun i : ℕ+ ↦ if N ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U then f i else 0 := by
  rw [RestSummable]

/-- Unconditional restricted series `∑_{N ≤ i ≤ U} f i` over `ℕ+` with upper bound
`U : WithTop ℕ`. -/
noncomputable def restSum (f : ℕ+ → ℝ) (N : ℕ) (U : WithTop ℕ) : ℝ :=
  ∑' i : ℕ+, if N ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U then f i else 0

/-- Definitional formula for `restSum`. -/
theorem restSum_def (f : ℕ+ → ℝ) (N : ℕ) (U : WithTop ℕ) :
    restSum f N U =
      ∑' i : ℕ+, if N ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U then f i else 0 := by
  rw [restSum]

/-- With upper bound `⊤`, `restSum` reduces to `tailSum`. -/
@[simp]
theorem restSum_top (f : ℕ+ → ℝ) (N : ℕ) :
    restSum f N ⊤ = tailSum f N := by
  simp [restSum_def, tailSum_def]

/-- With upper bound `⊤`, `RestSummable` reduces to `TailSummable`. -/
@[simp]
theorem restSummable_top (f : ℕ+ → ℝ) (N : ℕ) :
    RestSummable f N ⊤ ↔ TailSummable f N := by
  simp [restSummable_def, tailSummable_def]

/-- Starting at `1`, `TailSummable f 1` is unconditional summability of `f` over `ℕ+`. -/
@[simp]
theorem tailSummable_one (f : ℕ+ → ℝ) :
    TailSummable f 1 ↔ Summable f := by
  simp [tailSummable_def, show ∀ i : ℕ+, 1 ≤ (i : ℕ) from fun i ↦ i.pos]

/-- Starting at `1`, `tailSum f 1` is the full series `∑' i : ℕ+, f i`. -/
@[simp]
theorem tailSum_one (f : ℕ+ → ℝ) :
    tailSum f 1 = ∑' i : ℕ+, f i := by
  simp [tailSum_def, show ∀ i : ℕ+, 1 ≤ (i : ℕ) from fun i ↦ i.pos]

/-- When `U < N`, every summand in `restSum f N U` vanishes, so `restSum f N U = 0`. -/
theorem restSum_eq_zero_of_lt (f : ℕ+ → ℝ) {N : ℕ} {U : WithTop ℕ}
    (h : U < (N : WithTop ℕ)) :
    restSum f N U = 0 := by
  rw [restSum_def]
  have hzero : (fun i : ℕ+ ↦ if N ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U then f i else 0) =
      fun _ ↦ 0 := by
    ext i
    split_ifs with hcond
    · exact absurd ((Nat.cast_le.mpr hcond.1).trans hcond.2) h.not_ge
    · rfl
  rw [hzero, tsum_zero]

/-- When `U < N`, `RestSummable f N U` holds trivially. -/
theorem restSummable_of_lt (f : ℕ+ → ℝ) {N : ℕ} {U : WithTop ℕ}
    (h : U < (N : WithTop ℕ)) :
    RestSummable f N U := by
  rw [restSummable_def]
  refine summable_of_ne_finset_zero (s := ∅) fun i _ ↦ ?_
  split_ifs with hcond
  · exact absurd ((Nat.cast_le.mpr hcond.1).trans hcond.2) h.not_ge
  · rfl

/-- For any finite upper bound `u : ℕ`, `RestSummable f N (u : WithTop ℕ)` holds. -/
theorem restSummable_nat (f : ℕ+ → ℝ) (N u : ℕ) :
    RestSummable f N (u : WithTop ℕ) := by
  rw [restSummable_def]
  refine summable_of_ne_finset_zero
    (s := (Finset.Iio (Nat.succPNat u)).filter (fun i : ℕ+ ↦ N ≤ (i : ℕ))) fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Iio, not_and, not_le] at hi
  split_ifs with hcond
  · have hiu : i < Nat.succPNat u := by
      rw [← PNat.coe_lt_coe, Nat.succPNat_coe]
      exact Nat.lt_succ_of_le (WithTop.coe_le_coe.mp hcond.2)
    exact absurd hcond.1 (not_le_of_gt (hi hiu))
  · rfl

/-- For any finite upper bound `u : ℕ`, `restSum f N (u : WithTop ℕ)` equals the finite sum over
positive integers `i` with `N ≤ i ≤ u`. -/
theorem restSum_nat_eq_finset_sum (f : ℕ+ → ℝ) (N u : ℕ) :
    restSum f N (u : WithTop ℕ) =
      ∑ i ∈ (Finset.Iio (Nat.succPNat u)).filter (fun i : ℕ+ ↦ N ≤ (i : ℕ)), f i := by
  let s : Finset ℕ+ := (Finset.Iio (Nat.succPNat u)).filter (fun i : ℕ+ ↦ N ≤ (i : ℕ))
  rw [restSum_def, tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Iio, ← PNat.coe_lt_coe, Nat.succPNat_coe,
      Nat.lt_succ_iff] at hi
    simp [hi.1, hi.2]
  · intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_Iio, not_and, not_le] at hi
    split_ifs with hcond
    · have hiu : i < Nat.succPNat u := by
        rw [← PNat.coe_lt_coe, Nat.succPNat_coe]
        exact Nat.lt_succ_of_le (WithTop.coe_le_coe.mp hcond.2)
      exact absurd hcond.1 (not_le_of_gt (hi hiu))
    · rfl

/-- When the lower and upper bounds coincide at a positive integer `n`, `restSum` evaluates to
the single term `f ⟨n, hn⟩`. -/
theorem restSum_self (f : ℕ+ → ℝ) {n : ℕ} (hn : 0 < n) :
    restSum f n (n : WithTop ℕ) = f ⟨n, hn⟩ := by
  let np : ℕ+ := ⟨n, hn⟩
  rw [restSum_nat_eq_finset_sum]
  have hs : (Finset.Iio (Nat.succPNat n)).filter (fun i : ℕ+ ↦ n ≤ (i : ℕ)) = {np} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_singleton, ← PNat.coe_lt_coe,
      Nat.succPNat_coe, Nat.lt_succ_iff]
    constructor
    · intro hi
      exact PNat.eq (le_antisymm hi.1 hi.2)
    · intro hi
      subst hi
      exact ⟨le_rfl, le_rfl⟩
  rw [hs, Finset.sum_singleton]

/-- `restSum` is nonnegative when `f` is nonnegative on the restricted index range. -/
theorem restSum_nonneg {f : ℕ+ → ℝ} {N : ℕ} {U : WithTop ℕ}
    (hf : ∀ i : ℕ+, N ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ U → 0 ≤ f i) :
    0 ≤ restSum f N U := by
  rw [restSum_def]
  refine tsum_nonneg fun i ↦ ?_
  split_ifs with hcond
  · exact hf i hcond.1 hcond.2
  · exact le_rfl

/-- `tailSum` is nonnegative when `f` is nonnegative on the tail index range. -/
theorem tailSum_nonneg {f : ℕ+ → ℝ} {N : ℕ}
    (hf : ∀ i : ℕ+, N ≤ (i : ℕ) → 0 ≤ f i) :
    0 ≤ tailSum f N := by
  rw [← restSum_top]
  exact restSum_nonneg fun i hi _ ↦ hf i hi

/-- `restSum` is bounded above by `tailSum` when `f` is nonnegative on `N ≤ i` and
`TailSummable f N` holds. -/
theorem restSum_le_tailSum {f : ℕ+ → ℝ} {N : ℕ} (U : WithTop ℕ)
    (hf : ∀ i : ℕ+, N ≤ (i : ℕ) → 0 ≤ f i) (hs : TailSummable f N) :
    restSum f N U ≤ tailSum f N := by
  rw [restSum_def, tailSum_def]
  rw [tailSummable_def] at hs
  have hle : ∀ i : ℕ+,
      (if N ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U then f i else 0) ≤
        (if N ≤ (i : ℕ) then f i else 0) := by
    intro i
    by_cases h1 : N ≤ (i : ℕ)
    · by_cases h2 : ((i : ℕ) : WithTop ℕ) ≤ U
      · simp [h1, h2]
      · simp [h1, h2, hf i h1]
    · simp [h1]
  have hs_rest : Summable fun i : ℕ+ ↦
      if N ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U then f i else 0 := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) hle hs
    split_ifs with hcond
    · exact hf i hcond.1
    · exact le_rfl
  exact hs_rest.tsum_le_tsum hle hs

/-- Monotonicity of `restSum` under pointwise domination on the restricted index range. -/
theorem restSum_le_of_le {f g : ℕ+ → ℝ} {N : ℕ} {U : WithTop ℕ}
    (hfg : ∀ i : ℕ+, N ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ U → f i ≤ g i)
    (hf : RestSummable f N U) (hg : RestSummable g N U) :
    restSum f N U ≤ restSum g N U := by
  rw [restSum_def, restSum_def]
  rw [restSummable_def] at hf hg
  refine hf.tsum_le_tsum (fun i ↦ ?_) hg
  split_ifs with hcond
  · exact hfg i hcond.1 hcond.2
  · exact le_rfl

/-- Monotonicity of `tailSum` under pointwise domination on the tail index range. -/
theorem tailSum_le_of_le {f g : ℕ+ → ℝ} {N : ℕ}
    (hfg : ∀ i : ℕ+, N ≤ (i : ℕ) → f i ≤ g i)
    (hf : TailSummable f N) (hg : TailSummable g N) :
    tailSum f N ≤ tailSum g N := by
  rw [← restSum_top, ← restSum_top]
  rw [← restSummable_top] at hf hg
  exact restSum_le_of_le (fun i hi _ ↦ hfg i hi) hf hg

/-- `TailSummable` passes to larger starting indices when terms are nonnegative. -/
theorem tailSummable_of_le {f : ℕ+ → ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hf : ∀ i : ℕ+, N₁ ≤ (i : ℕ) → 0 ≤ f i) (hs : TailSummable f N₁) :
    TailSummable f N₂ := by
  rw [tailSummable_def] at hs ⊢
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hs
  · split_ifs with h2
    · exact hf i (hN.trans h2)
    · exact le_rfl
  · by_cases h2 : N₂ ≤ (i : ℕ)
    · simp [h2, hN.trans h2]
    · by_cases h1 : N₁ ≤ (i : ℕ)
      · simp [h2, h1, hf i h1]
      · simp [h2, h1]

/-- `tailSum` is antitone in the starting index when terms are nonnegative. -/
theorem tailSum_le_tailSum_of_le {f : ℕ+ → ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hf : ∀ i : ℕ+, N₁ ≤ (i : ℕ) → 0 ≤ f i) (hs : TailSummable f N₁) :
    tailSum f N₂ ≤ tailSum f N₁ := by
  have hs₂ : TailSummable f N₂ := tailSummable_of_le hN hf hs
  rw [tailSum_def, tailSum_def]
  rw [tailSummable_def] at hs hs₂
  refine hs₂.tsum_le_tsum (fun i ↦ ?_) hs
  by_cases h2 : N₂ ≤ (i : ℕ)
  · simp [h2, hN.trans h2]
  · by_cases h1 : N₁ ≤ (i : ℕ)
    · simp [h2, h1, hf i h1]
    · simp [h2, h1]

/-- Comparison test for `TailSummable`. -/
theorem tailSummable_of_nonneg_of_le {f g : ℕ+ → ℝ} {N : ℕ}
    (hf0 : ∀ i : ℕ+, N ≤ (i : ℕ) → 0 ≤ f i)
    (hfg : ∀ i : ℕ+, N ≤ (i : ℕ) → f i ≤ g i)
    (hg : TailSummable g N) :
    TailSummable f N := by
  rw [tailSummable_def] at hg ⊢
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hg <;>
    split_ifs with h
  · exact hf0 i h
  · exact le_rfl
  · exact hfg i h
  · exact le_rfl

/-- Comparison test for `RestSummable`. -/
theorem restSummable_of_nonneg_of_le {f g : ℕ+ → ℝ} {N : ℕ} {U : WithTop ℕ}
    (hf0 : ∀ i : ℕ+, N ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ U → 0 ≤ f i)
    (hfg : ∀ i : ℕ+, N ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ U → f i ≤ g i)
    (hg : RestSummable g N U) :
    RestSummable f N U := by
  rw [restSummable_def] at hg ⊢
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hg <;>
    split_ifs with h
  · exact hf0 i h.1 h.2
  · exact le_rfl
  · exact hfg i h.1 h.2
  · exact le_rfl

/-- `RestSummable` passes to narrower index intervals when terms are nonnegative. -/
theorem restSummable_of_subset {f : ℕ+ → ℝ} {N₁ N₂ : ℕ} {U₁ U₂ : WithTop ℕ}
    (hN : N₂ ≤ N₁) (hU : U₁ ≤ U₂)
    (hf : ∀ i : ℕ+, N₂ ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ U₂ → 0 ≤ f i)
    (hs : RestSummable f N₂ U₂) :
    RestSummable f N₁ U₁ := by
  rw [restSummable_def] at hs ⊢
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hs
  · split_ifs with h1
    · exact hf i (hN.trans h1.1) (h1.2.trans hU)
    · exact le_rfl
  · by_cases h1 : N₁ ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U₁
    · have h2 : N₂ ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U₂ := ⟨hN.trans h1.1, h1.2.trans hU⟩
      simp [h1, h2]
    · by_cases h2 : N₂ ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U₂
      · simp [h1, h2, hf i h2.1 h2.2]
      · simp [h1, h2]

/-- `restSum` increases with the index interval when terms are nonnegative. -/
theorem restSum_le_restSum_of_subset {f : ℕ+ → ℝ} {N₁ N₂ : ℕ} {U₁ U₂ : WithTop ℕ}
    (hN : N₂ ≤ N₁) (hU : U₁ ≤ U₂)
    (hf : ∀ i : ℕ+, N₂ ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ U₂ → 0 ≤ f i)
    (hs : RestSummable f N₂ U₂) :
    restSum f N₁ U₁ ≤ restSum f N₂ U₂ := by
  have hs₁ := restSummable_of_subset hN hU hf hs
  rw [restSum_def, restSum_def]
  rw [restSummable_def] at hs hs₁
  refine hs₁.tsum_le_tsum (fun i ↦ ?_) hs
  by_cases h1 : N₁ ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U₁
  · have h2 : N₂ ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U₂ := ⟨hN.trans h1.1, h1.2.trans hU⟩
    simp [h1, h2]
  · by_cases h2 : N₂ ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ U₂
    · simp [h1, h2, hf i h2.1 h2.2]
    · simp [h1, h2]

end Sums

/-! ### 6. Shared Upper and Lower Complexity Bounds -/

section CoreBounds

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- Shared upper bound on `(sol d).infoComplexity ε` via a restricted sum of
`(T (λ_{i,d}⁻¹) d' p)⁻¹` for a compact operator `sol d` and base tractability function `T`. -/
theorem infoComplexity_le_of_restSum_bound
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T)
    {p : Fin s → ℝ} (hp : paramNonneg p)
    {d d' : ℕ+} (hcomp : IsCompactOperator (sol d))
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) {U : WithTop ℕ}
    (hU : ((sol d).infoComplexity ε : WithTop ℕ) ≤ U)
    (hpos : ∀ i : ℕ+, N ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ U → 0 < singVal sol d i)
    (hsum : RestSummable (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U) :
    ((sol d).infoComplexity ε : ℝ) ≤
      T ε⁻¹ d' p * ((N : ℝ) / T ε⁻¹ d' p +
        restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U) := by
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  have hTε_pos : 0 < T ε⁻¹ d' p := hT.pos (inv_pos.mpr hε) hp'
  have hterm_nonneg : ∀ i : ℕ+, N ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ U →
      0 ≤ (T (singVal sol d i)⁻¹ d' p)⁻¹ := by
    intro i hiN hiU
    exact (inv_pos.mpr (hT.pos (inv_pos.mpr (hpos i hiN hiU)) hp')).le
  have hrest_nonneg : 0 ≤ restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U :=
    restSum_nonneg hterm_nonneg
  set c : ℕ := (sol d).infoComplexity ε
  rcases lt_or_ge c N with hcN | hcN
  · have hc_le : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcN.le
    calc (c : ℝ) ≤ (N : ℝ) := hc_le
      _ ≤ (N : ℝ) + T ε⁻¹ d' p * restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U :=
          le_add_of_nonneg_right (mul_nonneg hTε_pos.le hrest_nonneg)
      _ = T ε⁻¹ d' p * ((N : ℝ) / T ε⁻¹ d' p +
            restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U) := by
          rw [mul_add, mul_div_cancel₀ _ hTε_pos.ne']
  · let t : Finset ℕ+ := (Finset.Iio (Nat.succPNat c)).filter (fun i : ℕ+ ↦ N ≤ (i : ℕ))
    have ht_map : t.map ⟨PNat.val, PNat.coe_injective⟩ = Finset.Icc N c := by
      ext k
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_Iio,
        Finset.mem_Icc, t]
      constructor
      · rintro ⟨i, ⟨hi_lt, hi_N⟩, rfl⟩
        rw [← PNat.coe_lt_coe, Nat.succPNat_coe, Nat.lt_succ_iff] at hi_lt
        exact ⟨hi_N, hi_lt⟩
      · rintro ⟨hkN, hkc⟩
        have hk_pos : 0 < k := lt_of_lt_of_le (by omega : 0 < N) hkN
        exact ⟨(⟨k, hk_pos⟩ : ℕ+), ⟨Nat.lt_succ_of_le hkc, hkN⟩, rfl⟩
    have ht_card : t.card = c + 1 - N := by
      rw [← Finset.card_map ⟨PNat.val, PNat.coe_injective⟩, ht_map, Nat.card_Icc]
    have ht_bound : ∀ i ∈ t, (T ε⁻¹ d' p)⁻¹ ≤ (T (singVal sol d i)⁻¹ d' p)⁻¹ := by
      intro i hi
      have hi' : N ≤ (i : ℕ) ∧ (i : ℕ) ≤ c := by
        simpa only [t, Finset.mem_filter, Finset.mem_Iio, ← PNat.coe_lt_coe,
          Nat.succPNat_coe, Nat.lt_succ_iff, and_comm] using hi
      have hi_pred : (i : ℕ) - 1 < (sol d).infoComplexity ε := by
        have hic : (i : ℕ) ≤ (sol d).infoComplexity ε := hi'.2
        have hipos : 0 < (i : ℕ) := i.pos
        omega
      have hε_lt : ε < singVal sol d i := by
        have hlt := (lt_infoComplexity_iff_singVal hcomp hε ((i : ℕ) - 1)).mp hi_pred
        have hsucc : Nat.succPNat ((i : ℕ) - 1) = i := PNat.succPNat_natPred i
        rwa [hsucc] at hlt
      have hlam_pos : 0 < singVal sol d i := hε.trans hε_lt
      have hinv_le : (singVal sol d i)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hε_lt.le
      have hTlam_pos : 0 < T (singVal sol d i)⁻¹ d' p := hT.pos (inv_pos.mpr hlam_pos) hp'
      have hTle : T (singVal sol d i)⁻¹ d' p ≤ T ε⁻¹ d' p :=
        hT.mono (inv_pos.mpr hlam_pos) hinv_le le_rfl hp' (fun _ ↦ le_rfl)
      exact inv_anti₀ hTlam_pos hTle
    have hsum_t : (t.card : ℝ) * (T ε⁻¹ d' p)⁻¹ ≤
        ∑ i ∈ t, (T (singVal sol d i)⁻¹ d' p)⁻¹ := by
      calc (t.card : ℝ) * (T ε⁻¹ d' p)⁻¹ = ∑ _i ∈ t, (T ε⁻¹ d' p)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ t, (T (singVal sol d i)⁻¹ d' p)⁻¹ := Finset.sum_le_sum ht_bound
    have hsum_le_rest : ∑ i ∈ t, (T (singVal sol d i)⁻¹ d' p)⁻¹ ≤
        restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U := by
      dsimp only [t]
      rw [← restSum_nat_eq_finset_sum]
      exact restSum_le_restSum_of_subset le_rfl hU hterm_nonneg hsum
    have hcard_mul : (c + 1 - N : ℝ) * (T ε⁻¹ d' p)⁻¹ ≤
        restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U := by
      have hcast : (t.card : ℝ) = (c + 1 - N : ℝ) := by
        rw [ht_card, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      exact (hcast ▸ hsum_t).trans hsum_le_rest
    have hsub_le : (c : ℝ) + 1 - (N : ℝ) ≤
        T ε⁻¹ d' p * restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U := by
      have := mul_le_mul_of_nonneg_left hcard_mul hTε_pos.le
      rwa [mul_left_comm, mul_inv_cancel₀ hTε_pos.ne', mul_one] at this
    calc (c : ℝ) ≤ (c : ℝ) + 1 := by linarith
      _ ≤ (N : ℝ) + T ε⁻¹ d' p * restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U := by
          linarith
      _ = T ε⁻¹ d' p * ((N : ℝ) / T ε⁻¹ d' p +
            restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N U) := by
          rw [mul_add, mul_div_cancel₀ _ hTε_pos.ne']

/-- Shared lower-type bound: if `(sol d).infoComplexity ε ≤ C * T(ε⁻¹, d', p)` for all
`ε ∈ (E, singVal sol d i)` where `0 ≤ E < singVal sol d i` and `T(·, d', p)` is right-continuous
at `(singVal sol d i)⁻¹`, then `(i : ℝ) ≤ C * T((singVal sol d i)⁻¹, d', p)`. -/
theorem nat_le_mul_apply_of_rightContinuous
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} {p : Fin s → ℝ}
    {d d' i : ℕ+} (hcomp : IsCompactOperator (sol d))
    {E C : ℝ} (hE0 : 0 ≤ E) (hEi : E < singVal sol d i)
    (hrc : ContinuousWithinAt (fun t ↦ T t d' p)
      (Set.Ici (singVal sol d i)⁻¹) (singVal sol d i)⁻¹)
    (hbound : ∀ ε : ℝ, E < ε → ε < singVal sol d i →
      ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ d' p) :
    (i : ℝ) ≤ C * T (singVal sol d i)⁻¹ d' p := by
  set lam : ℝ := singVal sol d i
  have hlam : 0 < lam := hE0.trans_lt hEi
  have hev : ∀ᶠ ε in 𝓝[<] lam, (i : ℝ) ≤ C * T ε⁻¹ d' p := by
    filter_upwards [Ioo_mem_nhdsLT hEi] with ε hε
    have hε_pos : 0 < ε := hE0.trans_lt hε.1
    have hlt : (i : ℕ) - 1 < (sol d).infoComplexity ε := by
      refine (lt_infoComplexity_iff_singVal hcomp hε_pos ((i : ℕ) - 1)).mpr ?_
      have hsucc : Nat.succPNat ((i : ℕ) - 1) = i := PNat.succPNat_natPred i
      rw [hsucc]
      exact hε.2
    have hi_le : (i : ℝ) ≤ ((sol d).infoComplexity ε : ℝ) := by
      exact_mod_cast (by omega : (i : ℕ) ≤ (sol d).infoComplexity ε)
    exact hi_le.trans (hbound ε hε.1 hε.2)
  have hinv_tendsto : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[<] lam) (𝓝[Set.Ici lam⁻¹] lam⁻¹) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_inv₀ hlam.ne').tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hlam] with ε hε
    exact inv_anti₀ hε.1 hε.2.le
  have htendsto : Tendsto (fun ε : ℝ ↦ C * T ε⁻¹ d' p) (𝓝[<] lam) (𝓝 (C * T lam⁻¹ d' p)) :=
    (hrc.tendsto.comp hinv_tendsto).const_mul C
  exact ge_of_tendsto htendsto hev

end CoreBounds

end Papers.arxiv_2310_17777
