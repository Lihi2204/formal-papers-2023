module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Reproducing Kernel Hilbert Spaces, Worst-Case Errors, and Widths

Defines the reproducing kernel Hilbert space approximation framework, general linear versus
standard information algorithms, $n$-th minimal worst-case errors, sampling and linear
approximation numbers, Novak–Woźniakowski linear optimality (`[NW1, Theorem 4.8]`), singular
systems, and the Nikolskii / Christoffel constant $N_{\varrho_d}(m)$.

## Main declarations

* `Papers.arxiv_2304_14748.InfoClass`, `IsAdmFunctional`, `worstCaseErr`, `eMinWorstCaseErr`,
  `minWorstCaseErr`, `samplingNumber`, `initialErr`, `approxNumber`,
  `minWorstCaseErr_all_eq_approxNumber`: worst-case approximation algorithms, sampling numbers
  $g_n$, approximation numbers $a_{n+1}$, and `e(n, S; Λ^all) = a_{n+1}(S)`.
* `Papers.arxiv_2304_14748.SingularSystem`, `christoffelAt`, `christoffelSup`,
  `christoffelSup_eq_nikolskii`: singular decomposition of $I_{2,d} : H(K_d) \to L_2(\varrho_d)$
  and the Nikolskii constant $N_{\varrho_d}(m)$.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 2, Subsection 2.1,
`\label{2.1}`–`\label{2.6}`):
* `kernelSupNorm`, `rkhs_norm_apply_le_kernelSupNorm`, `rkhs_integral_diag_le`, `InfoClass`,
  `IsAdmFunctional`, `worstCaseErr`, `eMinWorstCaseErr`, `minWorstCaseErr`, `samplingNumber`,
  `initialErr`, `approxNumber`, `minWorstCaseErr_all_eq_approxNumber`, `SingularSystem`,
  `christoffelAt`, `christoffelSup`, `christoffelSup_eq_nikolskii`.

## Formalization notes

* In `main.tex:394`, the initial error formula prints $e(0,S_d):=e(n,S_d;\Lambda)$; this is
  formalized with $n = 0$, matching the displayed supremum over $\|f\|_{H(K_d)} \le 1$.
* In `main.tex:421`, $\mathrm{Tr}(K_d) \le \|K_d\|_\infty$ omits the square on $\|K_d\|_\infty$;
  `rkhs_integral_diag_le` records the sharp bound $\le \|K_d\|_\infty^2$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2304_14748

/-! ### 1. Reproducing Kernel Hilbert Spaces and Worst-Case Errors (Subsection 2.1) -/

section RKHSApprox

/-- Supremum diagonal norm $\|K_d\|_\infty := \sup_{x \in D} \sqrt{\|K(x, x)\|}$ of a reproducing
kernel on `D`. -/
noncomputable def kernelSupNorm (𝕜 : Type*) (H : Type*) (D : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] : ℝ :=
  sSup (Set.range fun x : D ↦ Real.sqrt ‖RKHS.kernel H x x‖)

/-- Definitional unfolding of `kernelSupNorm`. -/
theorem kernelSupNorm_def (𝕜 : Type*) (H : Type*) (D : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] :
    kernelSupNorm 𝕜 H D = sSup (Set.range fun x : D ↦ Real.sqrt ‖RKHS.kernel H x x‖) := by rfl

/-- Nonnegativity of `kernelSupNorm` on nonempty domains with bounded diagonal kernel. -/
theorem kernelSupNorm_nonneg (𝕜 : Type*) (H : Type*) (D : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [Nonempty D]
    (hbdd : BddAbove (Set.range fun x : D ↦ Real.sqrt ‖RKHS.kernel H x x‖)) :
    0 ≤ kernelSupNorm 𝕜 H D := by
  obtain ⟨x₀⟩ := ‹Nonempty D›
  exact le_trans (Real.sqrt_nonneg _) (le_csSup hbdd ⟨x₀, rfl⟩)

/-- Continuous embedding bound `‖f x‖ ≤ kernelSupNorm 𝕜 H D * ‖f‖` for an RKHS with continuous
kernel on a compact domain `D`. -/
theorem rkhs_norm_apply_le_kernelSupNorm {𝕜 : Type*} {H : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    [TopologicalSpace D] [CompactSpace D]
    (hK_cont : Continuous fun p : D × D ↦ RKHS.kernel H p.1 p.2) (f : H) (x : D) :
    ‖f x‖ ≤ kernelSupNorm 𝕜 H D * ‖f‖ := by
  have hdiag_cont : Continuous fun y : D ↦ Real.sqrt ‖RKHS.kernel H y y‖ :=
    Real.continuous_sqrt.comp
      (continuous_norm.comp (hK_cont.comp (continuous_id.prodMk continuous_id)))
  have hbdd : BddAbove (Set.range fun y : D ↦ Real.sqrt ‖RKHS.kernel H y y‖) :=
    (isCompact_range hdiag_cont).bddAbove
  have hle : Real.sqrt ‖RKHS.kernel H x x‖ ≤ kernelSupNorm 𝕜 H D :=
    le_csSup hbdd ⟨x, rfl⟩
  calc ‖f x‖
      ≤ ‖f‖ * Real.sqrt ‖RKHS.kernel H x x‖ := RKHS.norm_apply_le f x
    _ = Real.sqrt ‖RKHS.kernel H x x‖ * ‖f‖ := mul_comm _ _
    _ ≤ kernelSupNorm 𝕜 H D * ‖f‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg f)

/-- Trace bound `∫ x, Re (K(x, x) 1) ∂ϱ ≤ kernelSupNorm 𝕜 H D ^ 2` for a continuous kernel on a
compact probability space `(D, ϱ)`. -/
theorem rkhs_integral_diag_le {𝕜 : Type*} {H : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    (ϱ : Measure D) [IsProbabilityMeasure ϱ]
    (hK_cont : Continuous fun p : D × D ↦ RKHS.kernel H p.1 p.2) :
    ∫ x : D, RCLike.re (RKHS.kernel H x x 1) ∂ϱ ≤ kernelSupNorm 𝕜 H D ^ 2 := by
  have hdiag_cont : Continuous fun y : D ↦ Real.sqrt ‖RKHS.kernel H y y‖ :=
    Real.continuous_sqrt.comp
      (continuous_norm.comp (hK_cont.comp (continuous_id.prodMk continuous_id)))
  have hbdd : BddAbove (Set.range fun y : D ↦ Real.sqrt ‖RKHS.kernel H y y‖) :=
    (isCompact_range hdiag_cont).bddAbove
  have hint_cont : Continuous fun x : D ↦ RCLike.re (RKHS.kernel H x x 1) :=
    RCLike.continuous_re.comp
      ((ContinuousLinearMap.apply 𝕜 𝕜 (1 : 𝕜)).continuous.comp
        (hK_cont.comp (continuous_id.prodMk continuous_id)))
  have hpt : ∀ x : D, RCLike.re (RKHS.kernel H x x 1) ≤ kernelSupNorm 𝕜 H D ^ 2 := fun x ↦ by
    have h1 : RCLike.re (RKHS.kernel H x x 1) ≤ ‖RKHS.kernel H x x 1‖ := RCLike.re_le_norm _
    have h2 : ‖RKHS.kernel H x x 1‖ ≤ ‖RKHS.kernel H x x‖ := by
      simpa using ContinuousLinearMap.le_opNorm (RKHS.kernel H x x) (1 : 𝕜)
    have h3 : ‖RKHS.kernel H x x‖ = Real.sqrt ‖RKHS.kernel H x x‖ ^ 2 :=
      (Real.sq_sqrt (norm_nonneg _)).symm
    have h4 : Real.sqrt ‖RKHS.kernel H x x‖ ≤ kernelSupNorm 𝕜 H D := le_csSup hbdd ⟨x, rfl⟩
    nlinarith [Real.sqrt_nonneg ‖RKHS.kernel H x x‖]
  have hint : Integrable (fun x : D ↦ RCLike.re (RKHS.kernel H x x 1)) ϱ := by
    refine (MemLp.of_bound hint_cont.measurable.aestronglyMeasurable (kernelSupNorm 𝕜 H D ^ 2)
      (Eventually.of_forall fun x ↦ ?_)).integrable le_rfl
    have h1 : ‖RCLike.re (RKHS.kernel H x x 1)‖ ≤ ‖RKHS.kernel H x x 1‖ := by
      simpa [Real.norm_eq_abs] using RCLike.abs_re_le_norm (RKHS.kernel H x x 1)
    have h2 : ‖RKHS.kernel H x x 1‖ ≤ ‖RKHS.kernel H x x‖ := by
      simpa using ContinuousLinearMap.le_opNorm (RKHS.kernel H x x) (1 : 𝕜)
    have h3 : ‖RKHS.kernel H x x‖ = Real.sqrt ‖RKHS.kernel H x x‖ ^ 2 :=
      (Real.sq_sqrt (norm_nonneg _)).symm
    have h4 : Real.sqrt ‖RKHS.kernel H x x‖ ≤ kernelSupNorm 𝕜 H D := le_csSup hbdd ⟨x, rfl⟩
    nlinarith [Real.sqrt_nonneg ‖RKHS.kernel H x x‖]
  calc ∫ x : D, RCLike.re (RKHS.kernel H x x 1) ∂ϱ
      ≤ ∫ _ : D, kernelSupNorm 𝕜 H D ^ 2 ∂ϱ :=
        integral_mono hint (integrable_const _) hpt
    _ = kernelSupNorm 𝕜 H D ^ 2 := by simp

/-- Information class: general continuous linear functionals (`all`) versus point evaluations
(`std`). -/
inductive InfoClass : Type
  | all
  | std
  deriving DecidableEq, Repr

/-- Admissibility of an information functional `L : H → 𝕜` in class `Λ`. -/
def IsAdmFunctional (𝕜 : Type*) (H : Type*) (D : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    (Λ : InfoClass) (L : H → 𝕜) : Prop :=
  match Λ with
  | InfoClass.all => ∃ φ : H →L[𝕜] 𝕜, L = φ
  | InfoClass.std => ∃ x : D, L = fun f : H ↦ f x

/-- Standard information (point evaluation) is a subclass of general linear information. -/
theorem isAdmFunctional_all_of_std {𝕜 : Type*} {H : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜] {L : H → 𝕜}
    (hL : IsAdmFunctional 𝕜 H D InfoClass.std L) :
    IsAdmFunctional 𝕜 H D InfoClass.all L := by
  obtain ⟨x, rfl⟩ := hL
  exact ⟨RKHS.eval H x, funext fun f ↦ (RKHS.eval_apply x f).symm⟩

/-- Extended worst-case approximation error `sup_{‖f‖ ≤ 1} ‖S f - A f‖ₑ` in `ℝ≥0∞`, evaluating to
`⊤` on unbounded nonlinear algorithms rather than junk-clamping to `0`. -/
noncomputable def eWorstCaseErr (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (A : H → G) : ℝ≥0∞ :=
  ⨆ (f : H) (_ : ‖f‖ ≤ 1), ‖S f - A f‖ₑ

/-- Definitional unfolding of `eWorstCaseErr`. -/
theorem eWorstCaseErr_def (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (A : H → G) :
    eWorstCaseErr 𝕜 S A = ⨆ (f : H) (_ : ‖f‖ ≤ 1), ‖S f - A f‖ₑ := by rfl

/-- Real-valued worst-case approximation error `(eWorstCaseErr 𝕜 S A).toReal`. -/
noncomputable def worstCaseErr (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (A : H → G) : ℝ :=
  (eWorstCaseErr 𝕜 S A).toReal

/-- Definitional unfolding of `worstCaseErr`. -/
theorem worstCaseErr_def (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (A : H → G) :
    worstCaseErr 𝕜 S A = (eWorstCaseErr 𝕜 S A).toReal := by rfl

/-- Extended `n`-th minimal worst-case error `e(n, S; Λ)` in `ℝ≥0∞`. -/
noncomputable def eMinWorstCaseErr (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) (Λ : InfoClass) : ℝ≥0∞ :=
  ⨅ (L : Fin n → H → 𝕜) (_ : ∀ i, IsAdmFunctional 𝕜 H D Λ (L i)) (φ : (Fin n → 𝕜) → G),
    eWorstCaseErr 𝕜 S fun f ↦ φ fun i ↦ L i f

/-- Real-valued `n`-th minimal worst-case error `e(n, S; Λ)`. -/
noncomputable def minWorstCaseErr (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) (Λ : InfoClass) : ℝ :=
  (eMinWorstCaseErr 𝕜 H D S n Λ).toReal

/-- `n`-th sampling number `g_n(S) := e(n, S; Λ^std)`. -/
noncomputable def samplingNumber (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) : ℝ :=
  minWorstCaseErr 𝕜 H D S n InfoClass.std

/-- Definitional unfolding of `samplingNumber`. -/
theorem samplingNumber_def (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) :
    samplingNumber 𝕜 H D S n = minWorstCaseErr 𝕜 H D S n InfoClass.std := by rfl

/-- Initial error `e(0, S) := sup_{‖f‖ ≤ 1} ‖S f‖ = ‖S‖`. -/
noncomputable def initialErr (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) : ℝ :=
  ‖S‖

/-- Linear approximation number `a_{n+1}(S) := (S.singularValue n : ℝ) = inf_{rank R ≤ n} ‖S - R‖`,
defined on the canonical upstream `ContinuousLinearMap.singularValue` carrier. -/
noncomputable def approxNumber (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) : ℝ :=
  (S.singularValue n : ℝ)

/-- Definitional unfolding of `approxNumber` to `ContinuousLinearMap.singularValue`. -/
theorem approxNumber_def (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) :
    approxNumber 𝕜 S n = (S.singularValue n : ℝ) := by rfl

/-- Nonnegativity of `minWorstCaseErr`. -/
theorem minWorstCaseErr_nonneg (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) (Λ : InfoClass) :
    0 ≤ minWorstCaseErr 𝕜 H D S n Λ :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `samplingNumber`. -/
theorem samplingNumber_nonneg (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) :
    0 ≤ samplingNumber 𝕜 H D S n :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `approxNumber`. -/
theorem approxNumber_nonneg (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) :
    0 ≤ approxNumber 𝕜 S n :=
  NNReal.coe_nonneg _

/-- Upper bound `approxNumber 𝕜 S n ≤ ‖S - R‖` for any operator `R` of rank at most `n`. -/
theorem approxNumber_le_norm_sub {𝕜 : Type*} {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S R : H →L[𝕜] G) {n : ℕ} (hR : R.rank ≤ n) :
    approxNumber 𝕜 S n ≤ ‖S - R‖ := by
  exact_mod_cast S.singularValue_le_nnnorm_sub hR

/-- Pointwise bound on `eWorstCaseErr`. -/
theorem eWorstCaseErr_le_of_forall {𝕜 : Type*} {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {S : H →L[𝕜] G} {A : H → G} {c : ℝ}
    (herr : ∀ f : H, ‖f‖ ≤ 1 → ‖S f - A f‖ ≤ c) :
    eWorstCaseErr 𝕜 S A ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun f hf ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (herr f hf)

/-- Finiteness of `eMinWorstCaseErr` on nonempty domains (bounded by `ENNReal.ofReal ‖S‖` via the
zero recovery map). -/
theorem eMinWorstCaseErr_le_ofReal_norm (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜] [Nonempty D]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) (Λ : InfoClass) :
    eMinWorstCaseErr 𝕜 H D S n Λ ≤ ENNReal.ofReal ‖S‖ := by
  obtain ⟨x₀⟩ := ‹Nonempty D›
  let L₀ : H → 𝕜 := match Λ with
    | InfoClass.all => (0 : H →L[𝕜] 𝕜)
    | InfoClass.std => fun f : H ↦ f x₀
  have hL₀ : IsAdmFunctional 𝕜 H D Λ L₀ := by
    cases Λ with
    | all => exact ⟨0, rfl⟩
    | std => exact ⟨x₀, rfl⟩
  have herr₀ : eWorstCaseErr 𝕜 S (fun _ : H ↦ (0 : G)) ≤ ENNReal.ofReal ‖S‖ := by
    refine eWorstCaseErr_le_of_forall fun f hf ↦ ?_
    simp only [sub_zero]
    exact (S.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg S) hf)
  exact (iInf₂_le_of_le (fun _ ↦ L₀) (fun _ ↦ hL₀) (iInf_le _ (fun _ ↦ (0 : G)))).trans herr₀

/-- Non-topness of `eMinWorstCaseErr` on nonempty domains. -/
theorem eMinWorstCaseErr_ne_top (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜] [Nonempty D]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) (Λ : InfoClass) :
    eMinWorstCaseErr 𝕜 H D S n Λ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eMinWorstCaseErr_le_ofReal_norm 𝕜 H D S n Λ)

/-- Upper bound `minWorstCaseErr 𝕜 H D S n Λ ≤ c` from a single admissible algorithm achieving
worst-case error `≤ c`. -/
theorem minWorstCaseErr_le_of_algorithm {𝕜 : Type*} {H : Type*} {D : Type*} {G : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) (Λ : InfoClass)
    (L : Fin n → H → 𝕜) (hL : ∀ i, IsAdmFunctional 𝕜 H D Λ (L i))
    (φ : (Fin n → 𝕜) → G) {c : ℝ} (hc : 0 ≤ c)
    (herr : ∀ f : H, ‖f‖ ≤ 1 → ‖S f - φ fun i ↦ L i f‖ ≤ c) :
    minWorstCaseErr 𝕜 H D S n Λ ≤ c := by
  have hle_enn : eMinWorstCaseErr 𝕜 H D S n Λ ≤ ENNReal.ofReal c :=
    (iInf₂_le_of_le L hL (iInf_le _ φ)).trans (eWorstCaseErr_le_of_forall herr)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq (ENNReal.toReal_ofReal hc)

/-- Upper bound `samplingNumber 𝕜 H D S n ≤ c` from sample nodes `x : Fin n → D` and recovery map
`φ : (Fin n → 𝕜) → G`. -/
theorem samplingNumber_le_of_nodes {𝕜 : Type*} {H : Type*} {D : Type*} {G : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) (x : Fin n → D) (φ : (Fin n → 𝕜) → G) {c : ℝ} (hc : 0 ≤ c)
    (herr : ∀ f : H, ‖f‖ ≤ 1 → ‖S f - φ fun i ↦ f (x i)‖ ≤ c) :
    samplingNumber 𝕜 H D S n ≤ c :=
  minWorstCaseErr_le_of_algorithm S n InfoClass.std (fun i f ↦ f (x i))
    (fun i ↦ ⟨x i, rfl⟩) φ hc herr

/-- Comparison `e(n, S; Λ^all) ≤ e(n, S; Λ^std)` (equation `(2.4)`). -/
theorem minWorstCaseErr_all_le_std (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜] [Nonempty D]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) :
    minWorstCaseErr 𝕜 H D S n InfoClass.all ≤ minWorstCaseErr 𝕜 H D S n InfoClass.std := by
  have hle :
      eMinWorstCaseErr 𝕜 H D S n InfoClass.all ≤ eMinWorstCaseErr 𝕜 H D S n InfoClass.std := by
    refine le_iInf₂ fun L hL ↦ le_iInf fun φ ↦ ?_
    exact iInf₂_le_of_le L (fun i ↦ isAdmFunctional_all_of_std (hL i)) (iInf_le _ φ)
  exact ENNReal.toReal_mono (eMinWorstCaseErr_ne_top 𝕜 H D S n _) hle

/-- Antitonicity `m ≤ n → e(n, S; Λ) ≤ e(m, S; Λ)` in the information budget. -/
theorem antitone_minWorstCaseErr (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜] [Nonempty D]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (Λ : InfoClass) {m n : ℕ} (hmn : m ≤ n) :
    minWorstCaseErr 𝕜 H D S n Λ ≤ minWorstCaseErr 𝕜 H D S m Λ := by
  obtain ⟨x₀⟩ := ‹Nonempty D›
  let L₀ : H → 𝕜 := match Λ with
    | InfoClass.all => (0 : H →L[𝕜] 𝕜)
    | InfoClass.std => fun f : H ↦ f x₀
  have hL₀ : IsAdmFunctional 𝕜 H D Λ L₀ := by
    cases Λ with
    | all => exact ⟨0, rfl⟩
    | std => exact ⟨x₀, rfl⟩
  have hle : eMinWorstCaseErr 𝕜 H D S n Λ ≤ eMinWorstCaseErr 𝕜 H D S m Λ := by
    refine le_iInf₂ fun L hL ↦ le_iInf fun φ ↦ ?_
    let L' : Fin n → H → 𝕜 := fun i ↦ if h : i.1 < m then L ⟨i.1, h⟩ else L₀
    have hL' : ∀ i, IsAdmFunctional 𝕜 H D Λ (L' i) := fun i ↦ by
      dsimp [L']
      split_ifs with h
      · exact hL _
      · exact hL₀
    let φ' : (Fin n → 𝕜) → G := fun y ↦ φ fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
    have heq : (fun f : H ↦ φ' fun i ↦ L' i f) = fun f : H ↦ φ fun j ↦ L j f := by
      ext f; dsimp [φ', L']
      congr 1; ext j; simp [j.2]
    calc eMinWorstCaseErr 𝕜 H D S n Λ
        ≤ eWorstCaseErr 𝕜 S fun f ↦ φ' fun i ↦ L' i f :=
          iInf₂_le_of_le L' hL' (iInf_le _ φ')
      _ = eWorstCaseErr 𝕜 S fun f ↦ φ fun j ↦ L j f := by rw [heq]
  exact ENNReal.toReal_mono (eMinWorstCaseErr_ne_top 𝕜 H D S m Λ) hle

/-- Antitonicity `m ≤ n → g_n(S) ≤ g_m(S)` of sampling numbers. -/
theorem antitone_samplingNumber (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜] [Nonempty D]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) {m n : ℕ} (hmn : m ≤ n) :
    samplingNumber 𝕜 H D S n ≤ samplingNumber 𝕜 H D S m :=
  antitone_minWorstCaseErr 𝕜 H D S InfoClass.std hmn

/-- Antitonicity `m ≤ n → a_{n+1}(S) ≤ a_{m+1}(S)` of linear approximation numbers. -/
theorem antitone_approxNumber (𝕜 : Type*) {H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) {m n : ℕ} (hmn : m ≤ n) :
    approxNumber 𝕜 S n ≤ approxNumber 𝕜 S m := by
  exact_mod_cast S.antitone_singularValue hmn

/-- Upper bound `e(n, S; Λ^all) ≤ a_{n+1}(S)` comparing general linear information with linear
approximation numbers for operators `S : H →L[𝕜] G` into a normed space `G`. -/
theorem minWorstCaseErr_all_le_approxNumber (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H D 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) :
    minWorstCaseErr 𝕜 H D S n InfoClass.all ≤ approxNumber 𝕜 S n := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt_nn : S.singularValue n < S.singularValue n + ⟨ε, hε.le⟩ := by
    exact_mod_cast lt_add_of_pos_right (S.singularValue n : ℝ) hε
  obtain ⟨R, hR_rank, hR_norm⟩ := S.exists_rank_le_nnnorm_sub_lt hlt_nn
  set K : Submodule 𝕜 H := LinearMap.ker (R : H →ₗ[𝕜] G)
  have hK_closed : IsClosed (K : Set H) := by
    have hpre : (K : Set H) = R ⁻¹' {0} := by ext x; simp [K]
    rw [hpre]
    exact isClosed_singleton.preimage R.continuous
  let _ : CompleteSpace K := hK_closed.completeSpace_coe
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hcodim : Module.rank 𝕜 Kᗮ ≤ n := by
    let ψ : Kᗮ →ₗ[𝕜] LinearMap.range (R : H →ₗ[𝕜] G) :=
      ((R : H →ₗ[𝕜] G).domRestrict Kᗮ).codRestrict (LinearMap.range (R : H →ₗ[𝕜] G))
        fun x ↦ ⟨x.1, rfl⟩
    have hinj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨x, hxperp⟩ hψx
      have hxK : x ∈ K := congrArg Subtype.val hψx
      exact Subtype.ext (Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint x hxK hxperp)
    have hψ_le : Module.rank 𝕜 (LinearMap.range ψ) ≤
        Module.rank 𝕜 (LinearMap.range (R : H →ₗ[𝕜] G)) :=
      Submodule.rank_le _
    have hr := (LinearEquiv.ofInjective ψ hinj).lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr (hψ_le.trans hR_rank))
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hr
  let _ : FiniteDimensional 𝕜 Kᗮ :=
    Module.rank_lt_aleph0_iff.mp (hcodim.trans_lt Cardinal.natCast_lt_aleph0)
  set m : ℕ := Module.finrank 𝕜 Kᗮ
  have hmn : m ≤ n := by
    have h1 : (m : Cardinal) = Module.rank 𝕜 Kᗮ := Module.finrank_eq_rank 𝕜 Kᗮ
    exact_mod_cast h1.trans_le hcodim
  let b : OrthonormalBasis (Fin m) 𝕜 Kᗮ := stdOrthonormalBasis 𝕜 Kᗮ
  let L : Fin n → H → 𝕜 := fun i ↦
    if h : i.1 < m then innerSL 𝕜 (b ⟨i.1, h⟩ : H) else 0
  have hL : ∀ i, IsAdmFunctional 𝕜 H D InfoClass.all (L i) := fun i ↦ by
    dsimp [L]
    split_ifs with h
    · exact ⟨innerSL 𝕜 (b ⟨i.1, h⟩ : H), rfl⟩
    · exact ⟨0, rfl⟩
  let φ : (Fin n → 𝕜) → G := fun y ↦
    ∑ j : Fin m, y ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ • R (b j : H)
  have hRf : ∀ f : H, R f = φ (fun i ↦ L i f) := fun f ↦ by
    have hdecomp : f - Kᗮ.starProjection f = K.starProjection f := by
      have hsum := K.starProjection_add_starProjection_orthogonal f
      exact sub_eq_of_eq_add hsum.symm
    have hR_eq : R f = R (Kᗮ.starProjection f) := by
      have hK_mem : K.starProjection f ∈ K := K.starProjection_apply_mem f
      have hsub0 : R (f - Kᗮ.starProjection f) = 0 := by rw [hdecomp]; exact hK_mem
      rw [map_sub, sub_eq_zero] at hsub0
      exact hsub0
    let w : Kᗮ := Kᗮ.orthogonalProjectionOnto f
    have hw_coe : (w : H) = Kᗮ.starProjection f := Kᗮ.coe_orthogonalProjectionOnto_apply f
    have hsum := congrArg (fun z : Kᗮ ↦ R (z : H)) (b.sum_repr' w).symm
    rw [hw_coe, ← hR_eq] at hsum
    refine hsum.trans ?_
    rw [Submodule.coe_sum, map_sum]
    dsimp [φ, L]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Submodule.coe_inner, map_smul]
    congr 1
    simp only [j.2]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b j) f
  have hle_alg : minWorstCaseErr 𝕜 H D S n InfoClass.all ≤ ‖S - R‖ := by
    refine minWorstCaseErr_le_of_algorithm S n InfoClass.all L hL φ (norm_nonneg _) fun f hf ↦ ?_
    rw [← hRf f]
    exact ((S - R).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf)
  have hR_lt : ‖S - R‖ < approxNumber 𝕜 S n + ε := by
    exact_mod_cast hR_norm
  exact hle_alg.trans_lt hR_lt

/-- Gelfand number lower bound `(S.gelfandNumber n : ℝ) ≤ e(n, S; Λ^all)` via the antipodal kernel
bound on any `n`-functional information map. -/
theorem gelfandNumber_le_minWorstCaseErr_all (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜] [Nonempty D]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) :
    (S.gelfandNumber n : ℝ) ≤ minWorstCaseErr 𝕜 H D S n InfoClass.all := by
  have hle : (S.gelfandNumber n : ℝ≥0∞) ≤ eMinWorstCaseErr 𝕜 H D S n InfoClass.all := by
    refine le_iInf₂ fun L hL ↦ le_iInf fun φ ↦ ?_
    set W_enn : ℝ≥0∞ := eWorstCaseErr 𝕜 S fun f ↦ φ fun i ↦ L i f
    rcases eq_or_ne W_enn ⊤ with htop | hfin
    · simp [htop]
    set c : ℝ≥0 := W_enn.toNNReal
    have hc : (c : ℝ≥0∞) = W_enn := ENNReal.coe_toNNReal hfin
    choose ψ hψ using hL
    let Φ : H →ₗ[𝕜] (Fin n → 𝕜) := LinearMap.pi fun i : Fin n ↦ (ψ i : H →ₗ[𝕜] 𝕜)
    set M : Submodule 𝕜 H := LinearMap.ker Φ
    have hM_codim : Module.rank 𝕜 (H ⧸ M) ≤ n := by
      have hfn : Module.rank 𝕜 (Fin n → 𝕜) = n := by simp
      have hr := Φ.quotKerEquivRange.lift_rank_eq.le.trans
        (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans_eq hfn))
      rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hr
    rw [← hc, ENNReal.coe_le_coe]
    refine (S.gelfandNumber_le hM_codim).trans ((S ∘L M.subtypeL).opNNNorm_le_bound c fun m ↦ ?_)
    rcases eq_or_ne (m : H) 0 with hm0 | hm0
    · simp [hm0]
    have hpos : 0 < ‖(m : H)‖ := norm_pos_iff.mpr hm0
    let g : H := ((‖(m : H)‖⁻¹ : ℝ) : 𝕜) • (m : H)
    have hg_norm : ‖g‖ ≤ 1 := by
      simp [g, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hgM : g ∈ M := M.smul_mem _ m.2
    have hb (x : H) (hx : x ∈ M) (hxn : ‖x‖ ≤ 1) : ‖S x - φ 0‖ ≤ c := by
      have hΦx : Φ x = 0 := LinearMap.mem_ker.mp hx
      have hLx : (fun i ↦ L i x) = 0 := funext fun i ↦ by rw [hψ i]; exact congrFun hΦx i
      have h1 : ‖S x - φ (fun i ↦ L i x)‖ₑ ≤ (c : ℝ≥0∞) :=
        hc ▸ le_iSup₂_of_le x hxn le_rfl
      rwa [hLx, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at h1
    have htwo : 2 * ‖S g‖ ≤ 2 * (c : ℝ) := by
      have heq : (2 : 𝕜) • S g = (S g - φ 0) - (S (-g) - φ 0) := by
        rw [map_neg, two_smul]; abel_nf
      calc 2 * ‖S g‖ = ‖(2 : 𝕜) • S g‖ := by simp [norm_smul]
        _ = ‖(S g - φ 0) - (S (-g) - φ 0)‖ := by rw [heq]
        _ ≤ ‖S g - φ 0‖ + ‖S (-g) - φ 0‖ := norm_sub_le _ _
        _ ≤ c + c := add_le_add (hb g hgM hg_norm)
              (hb (-g) (M.neg_mem hgM) (by simpa using hg_norm))
        _ = 2 * (c : ℝ) := (two_mul _).symm
    have hSg : ‖S g‖ ≤ c := by linarith
    have hSm : S (m : H) = ((‖(m : H)‖ : ℝ) : 𝕜) • S g := by
      dsimp [g]
      rw [← map_smul, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne',
        RCLike.ofReal_one, one_smul]
    change ‖S (m : H)‖ ≤ c * ‖(m : H)‖
    rw [hSm, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right hSg hpos.le
  rw [minWorstCaseErr, ← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono (eMinWorstCaseErr_ne_top 𝕜 H D S n _) hle

/-- Novak–Woźniakowski linear optimality (`[NW1, Theorem 4.8]`, equation `(2.5)`): on any
reproducing kernel Hilbert space `H`, linear algorithms are worst-case optimal for `Λ^all`, so
`e(n, S; Λ^all) = a_{n+1}(S)` unconditionally for every continuous linear operator `S : H →L[𝕜] G`
into a normed space `G`. -/
theorem minWorstCaseErr_all_eq_approxNumber (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H D 𝕜] [Nonempty D]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (n : ℕ) :
    minWorstCaseErr 𝕜 H D S n InfoClass.all = approxNumber 𝕜 S n := by
  apply le_antisymm (minWorstCaseErr_all_le_approxNumber 𝕜 H D S n)
  have hle : (S.singularValue n : ℝ≥0∞) ≤ eMinWorstCaseErr 𝕜 H D S n InfoClass.all := by
    refine le_iInf₂ fun L hL ↦ le_iInf fun φ ↦ ?_
    set W_enn : ℝ≥0∞ := eWorstCaseErr 𝕜 S fun f ↦ φ fun i ↦ L i f
    rcases eq_or_ne W_enn ⊤ with htop | hfin
    · simp [htop]
    set c : ℝ≥0 := W_enn.toNNReal
    have hc : (c : ℝ≥0∞) = W_enn := ENNReal.coe_toNNReal hfin
    choose ψ hψ using hL
    let Φ_clm : H →L[𝕜] (Fin n → 𝕜) := ContinuousLinearMap.pi ψ
    set M : Submodule 𝕜 H := LinearMap.ker (Φ_clm : H →ₗ[𝕜] (Fin n → 𝕜))
    have hM_closed : IsClosed (M : Set H) := by
      have hpre : (M : Set H) = Φ_clm ⁻¹' {0} := by ext x; simp [M]
      rw [hpre]
      exact isClosed_singleton.preimage Φ_clm.continuous
    let _ : CompleteSpace M := hM_closed.completeSpace_coe
    let _ : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
    have hM_perp_rank : Module.rank 𝕜 Mᗮ ≤ n := by
      let θ : Mᗮ →ₗ[𝕜] (Fin n → 𝕜) := (Φ_clm : H →ₗ[𝕜] (Fin n → 𝕜)).domRestrict Mᗮ
      have hinj : Function.Injective θ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨x, hxperp⟩ hθx
        have hxM : x ∈ M := hθx
        exact Subtype.ext (Submodule.disjoint_def.mp M.isCompl_orthogonal.disjoint x hxM hxperp)
      have hfn : Module.rank 𝕜 (Fin n → 𝕜) = n := by simp
      have hr := (LinearEquiv.ofInjective θ hinj).lift_rank_eq.le.trans
        (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans_eq hfn))
      rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hr
    let R : H →L[𝕜] G := S ∘L Mᗮ.starProjection
    have hR_rank : R.rank ≤ n := by
      let σ : Mᗮ →ₗ[𝕜] LinearMap.range (R : H →ₗ[𝕜] G) :=
        ((S : H →ₗ[𝕜] G).domRestrict Mᗮ).codRestrict (LinearMap.range (R : H →ₗ[𝕜] G))
          fun x ↦ ⟨x.1, by simp [R, Submodule.starProjection_mem_subspace_eq_self x]⟩
      have hσ_surj : Function.Surjective σ := by
        rintro ⟨_, ⟨f, rfl⟩⟩
        refine ⟨Mᗮ.orthogonalProjectionOnto f, Subtype.ext ?_⟩
        change S (Mᗮ.orthogonalProjectionOnto f : H) = S (Mᗮ.starProjection f)
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
      have hr := LinearMap.lift_rank_le_of_surjective σ hσ_surj
      have hr2 := hr.trans (Cardinal.lift_le.mpr hM_perp_rank)
      rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hr2
    rw [← hc, ENNReal.coe_le_coe]
    refine (S.singularValue_le_nnnorm_sub hR_rank).trans ((S - R).opNNNorm_le_bound c fun f ↦ ?_)
    have hsub_eq : (S - R) f = S (M.starProjection f) := by
      have hp : f - Mᗮ.starProjection f = M.starProjection f :=
        sub_eq_of_eq_add (M.starProjection_add_starProjection_orthogonal f).symm
      change S f - S (Mᗮ.starProjection f) = S (M.starProjection f)
      rw [← map_sub, hp]
    change ‖(S - R) f‖ ≤ c * ‖f‖
    rw [hsub_eq]
    set m : H := M.starProjection f
    have hmM : m ∈ M := Submodule.starProjection_apply_mem M f
    have hm_le : ‖m‖ ≤ ‖f‖ := M.norm_starProjection_apply_le f
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0, map_zero, norm_zero]
      exact mul_nonneg c.2 (norm_nonneg f)
    have hpos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
    let g : H := ((‖m‖⁻¹ : ℝ) : 𝕜) • m
    have hg_norm : ‖g‖ ≤ 1 := by
      simp [g, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hgM : g ∈ M := M.smul_mem _ hmM
    have hb (x : H) (hx : x ∈ M) (hxn : ‖x‖ ≤ 1) : ‖S x - φ 0‖ ≤ c := by
      have hΦx : Φ_clm x = 0 := hx
      have hLx : (fun i ↦ L i x) = 0 := funext fun i ↦ by rw [hψ i]; exact congrFun hΦx i
      have h1 : ‖S x - φ (fun i ↦ L i x)‖ₑ ≤ (c : ℝ≥0∞) :=
        hc ▸ le_iSup₂_of_le x hxn le_rfl
      rwa [hLx, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at h1
    have htwo : 2 * ‖S g‖ ≤ 2 * (c : ℝ) := by
      have heq : (2 : 𝕜) • S g = (S g - φ 0) - (S (-g) - φ 0) := by
        rw [map_neg, two_smul]; abel_nf
      calc 2 * ‖S g‖ = ‖(2 : 𝕜) • S g‖ := by simp [norm_smul]
        _ = ‖(S g - φ 0) - (S (-g) - φ 0)‖ := by rw [heq]
        _ ≤ ‖S g - φ 0‖ + ‖S (-g) - φ 0‖ := norm_sub_le _ _
        _ ≤ c + c := add_le_add (hb g hgM hg_norm)
              (hb (-g) (M.neg_mem hgM) (by simpa using hg_norm))
        _ = 2 * (c : ℝ) := (two_mul _).symm
    have hSg : ‖S g‖ ≤ c := by linarith
    have hSm : S m = ((‖m‖ : ℝ) : 𝕜) • S g := by
      dsimp [g]
      rw [← map_smul, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne',
        RCLike.ofReal_one, one_smul]
    rw [hSm, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos, mul_comm]
    calc (‖S g‖ : ℝ) * ‖m‖
        ≤ (c : ℝ) * ‖m‖ := mul_le_mul_of_nonneg_right hSg hpos.le
      _ ≤ (c : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_left hm_le c.2
  rw [minWorstCaseErr, approxNumber, ← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono (eMinWorstCaseErr_ne_top 𝕜 H D S n _) hle

/-- Zero-information minimal error equals the initial error `e(0, S; Λ) = ‖S‖`. -/
theorem minWorstCaseErr_zero_eq_initialErr (𝕜 : Type*) (H : Type*) (D : Type*) {G : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D 𝕜] [Nonempty D]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : H →L[𝕜] G) (Λ : InfoClass) :
    minWorstCaseErr 𝕜 H D S 0 Λ = initialErr 𝕜 S := by
  apply le_antisymm
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eMinWorstCaseErr_le_ofReal_norm 𝕜 H D S 0 Λ)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg S))
  · calc initialErr 𝕜 S
        = (S.gelfandNumber 0 : ℝ) := by simp [initialErr]
      _ ≤ minWorstCaseErr 𝕜 H D S 0 InfoClass.all :=
          gelfandNumber_le_minWorstCaseErr_all 𝕜 H D S 0
      _ ≤ minWorstCaseErr 𝕜 H D S 0 Λ := by
          cases Λ with
          | all => exact le_rfl
          | std => exact minWorstCaseErr_all_le_std 𝕜 H D S 0

/-- Singular system `(σ, e, η)` of the compact embedding `I_{2,d} : H(K_d) → L_2(ϱ)` with
nonincreasing positive singular values `σ k = √λ_{k+1, d}` (0-indexed `k : ℕ`). -/
structure SingularSystem (𝕜 : Type*) (H : Type*) (D : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    [MeasurableSpace D] (ϱ : Measure D) where
  /-- Singular values `σ_k > 0` in nonincreasing order (`k = 0` corresponds to `k = 1`). -/
  σ : ℕ → ℝ
  /-- Positivity of every singular value. -/
  σ_pos : ∀ k : ℕ, 0 < σ k
  /-- Nonincreasing ordering `σ 0 ≥ σ 1 ≥ ...`. -/
  σ_antitone : Antitone σ
  /-- Finite trace condition `∑_{k=0}^∞ σ_k^2 < ∞`. -/
  summable_σ_sq : Summable fun k : ℕ ↦ σ k ^ 2
  /-- Orthonormal basis `{e_k}_{k ∈ ℕ}` of the RKHS `H`. -/
  e : HilbertBasis ℕ 𝕜 H
  /-- Pointwise singular functions `η_k : D → 𝕜`. -/
  η : ℕ → D → 𝕜
  /-- Measurability of `η_k`. -/
  measurable_η : ∀ k : ℕ, Measurable (η k)
  /-- Square-integrability of `η_k` with respect to `ϱ`. -/
  memLp_η : ∀ k : ℕ, MemLp (η k) 2 ϱ
  /-- Orthonormality of `{η_k}` in `Lp 𝕜 2 ϱ`. -/
  orthonormal_η : Orthonormal 𝕜 (fun k : ℕ ↦ (memLp_η k).toLp (η k))
  /-- Scaling relation `e_k(x) = σ_k η_k(x)`. -/
  e_apply : ∀ (k : ℕ) (x : D), e k x = (σ k : 𝕜) * η k x

/-- Christoffel sum `N_{ϱ}(m, x) := ∑_{k < m} ‖η_k(x)‖^2` (reciprocal of the Christoffel
function). -/
def christoffelAt {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (x : D) : ℝ :=
  ∑ k ∈ Finset.range m, ‖sys.η k x‖ ^ 2

/-- Definitional unfolding of `christoffelAt`. -/
theorem christoffelAt_def {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (x : D) :
    christoffelAt sys m x = ∑ k ∈ Finset.range m, ‖sys.η k x‖ ^ 2 := by rfl

/-- Nikolskii constant `N_{ϱ}(m) := sup_{x ∈ D} N_{ϱ}(m, x)`. -/
noncomputable def christoffelSup {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) : ℝ :=
  sSup (Set.range fun x : D ↦ christoffelAt sys m x)

/-- Definitional unfolding of `christoffelSup`. -/
theorem christoffelSup_def {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) :
    christoffelSup sys m = sSup (Set.range fun x : D ↦ christoffelAt sys m x) := by rfl

/-- Nonnegativity of `christoffelAt`. -/
theorem christoffelAt_nonneg {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) (x : D) :
    0 ≤ christoffelAt sys m x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonicity of `christoffelAt` in `m`. -/
theorem christoffelAt_mono {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) {m n : ℕ} (hmn : m ≤ n) (x : D) :
    christoffelAt sys m x ≤ christoffelAt sys n x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ sq_nonneg _

private lemma integrable_norm_sq_eta {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) (k : ℕ) :
    Integrable (fun x : D ↦ ‖sys.η k x‖ ^ 2) ϱ := by
  let g : Lp 𝕜 2 ϱ := (sys.memLp_η k).toLp (sys.η k)
  have hae : (g : D → 𝕜) =ᵐ[ϱ] sys.η k := (sys.memLp_η k).coeFn_toLp
  have hint_inner : Integrable (fun x : D ↦ star (sys.η k x) * sys.η k x) ϱ :=
    (L2.integrable_inner g g).congr <| hae.mono fun x hx ↦ by
      simp only [RCLike.inner_apply, RCLike.star_def, hx, mul_comm]
  exact (RCLike.reCLM.integrable_comp hint_inner).congr <|
    Eventually.of_forall fun x ↦ by
      simp only [RCLike.reCLM_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]

private lemma integral_norm_sq_eta {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) (k : ℕ) :
    ∫ x : D, ‖sys.η k x‖ ^ 2 ∂ϱ = 1 := by
  let g : Lp 𝕜 2 ϱ := (sys.memLp_η k).toLp (sys.η k)
  have hae : (g : D → 𝕜) =ᵐ[ϱ] sys.η k := (sys.memLp_η k).coeFn_toLp
  have hint_inner : Integrable (fun x : D ↦ star (sys.η k x) * sys.η k x) ϱ :=
    (L2.integrable_inner g g).congr <| hae.mono fun x hx ↦ by
      simp only [RCLike.inner_apply, RCLike.star_def, hx, mul_comm]
  have h_inner : ∫ x : D, star (sys.η k x) * sys.η k x ∂ϱ = ⟪g, g⟫_𝕜 := by
    rw [L2.inner_def]
    exact integral_congr_ae <| hae.mono fun x hx ↦ by
      simp only [RCLike.inner_apply, RCLike.star_def, hx, mul_comm]
  have h_eq : (fun x : D ↦ ‖sys.η k x‖ ^ 2) =
      fun x : D ↦ RCLike.reCLM (star (sys.η k x) * sys.η k x) := funext fun x ↦ by
    simp only [RCLike.reCLM_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  rw [h_eq, RCLike.reCLM.integral_comp_comm hint_inner, h_inner, RCLike.reCLM_apply,
    inner_self_eq_norm_sq_to_K, sys.orthonormal_η.1 k]
  simp

/-- Integral of `christoffelAt sys m` against `ϱ` equals `m`. -/
theorem integral_christoffelAt {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D] {ϱ : Measure D}
    (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ) :
    ∫ x : D, christoffelAt sys m x ∂ϱ = (m : ℝ) := by
  simp only [christoffelAt]
  rw [integral_finsetSum (Finset.range m) fun k _ ↦ integrable_norm_sq_eta sys k]
  simp [integral_norm_sq_eta sys]

/-- Lower bound `(m : ℝ) ≤ christoffelSup sys m` when `christoffelAt sys m` is bounded above on a
probability space `(D, ϱ)`. -/
theorem natCast_le_christoffelSup {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ)
    (hbdd : BddAbove (Set.range fun x : D ↦ christoffelAt sys m x)) :
    (m : ℝ) ≤ christoffelSup sys m := by
  have hint_sum : Integrable (fun x : D ↦ christoffelAt sys m x) ϱ :=
    integrable_finsetSum (Finset.range m) fun k _ ↦ integrable_norm_sq_eta sys k
  calc (m : ℝ)
      = ∫ x : D, christoffelAt sys m x ∂ϱ := (integral_christoffelAt sys m).symm
    _ ≤ ∫ _ : D, christoffelSup sys m ∂ϱ :=
        integral_mono hint_sum (integrable_const _) fun x ↦ le_csSup hbdd ⟨x, rfl⟩
    _ = christoffelSup sys m := by simp

/-- Exact Nikolskii identity `christoffelSup sys m = sup_{c ≠ 0} ‖∑_{k < m} c_k η_k‖_∞^2 /
∑_{k < m} ‖c_k‖^2` on `V_m = span {η_0, ..., η_{m-1}}`. -/
theorem christoffelSup_eq_nikolskii {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ} (hm : 1 ≤ m)
    (hbdd : BddAbove (Set.range fun x : D ↦ christoffelAt sys m x)) :
    christoffelSup sys m =
      sSup {r : ℝ | ∃ (c : Fin m → 𝕜) (x : D), c ≠ 0 ∧
        r = ‖∑ k : Fin m, c k * sys.η k.1 x‖ ^ 2 / ∑ k : Fin m, ‖c k‖ ^ 2} := by
  have hD_ne : Nonempty D := by
    refine isEmpty_or_nonempty D |>.resolve_left fun hempty ↦ ?_
    have hsub : Subsingleton H :=
      (RKHS.coeCLM_injective (𝕜 := 𝕜) (H := H) (X := D) (V := 𝕜)).subsingleton
    have he0 : sys.e 0 = 0 := Subsingleton.elim _ _
    have hnorm1 : ‖sys.e 0‖ = 1 := sys.e.orthonormal.1 0
    rw [he0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  let S_rhs := {r : ℝ | ∃ (c : Fin m → 𝕜) (x : D), c ≠ 0 ∧
    r = ‖∑ k : Fin m, c k * sys.η k.1 x‖ ^ 2 / ∑ k : Fin m, ‖c k‖ ^ 2}
  have h_upper : ∀ r ∈ S_rhs, r ≤ christoffelSup sys m := by
    rintro r ⟨c, x, hc, rfl⟩
    have hcs : ‖∑ k : Fin m, c k * sys.η k.1 x‖ ^ 2 ≤
        (∑ k : Fin m, ‖c k‖ ^ 2) * (∑ k : Fin m, ‖sys.η k.1 x‖ ^ 2) := by
      calc ‖∑ k : Fin m, c k * sys.η k.1 x‖ ^ 2
          ≤ (∑ k : Fin m, ‖c k‖ * ‖sys.η k.1 x‖) ^ 2 := by
            have htri : ‖∑ k : Fin m, c k * sys.η k.1 x‖ ≤ ∑ k : Fin m, ‖c k‖ * ‖sys.η k.1 x‖ :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_mul _ _)
            exact pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ k : Fin m, ‖c k‖ ^ 2) * (∑ k : Fin m, ‖sys.η k.1 x‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖c k‖) (fun k ↦ ‖sys.η k.1 x‖)
    have hc_pos : 0 < ∑ k : Fin m, ‖c k‖ ^ 2 := by
      have hex : ∃ k : Fin m, c k ≠ 0 := by by_contra! h; exact hc (funext h)
      obtain ⟨k₀, hk₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖c k‖) (Finset.mem_univ k₀))
    have hsum_eq : (∑ k : Fin m, ‖sys.η k.1 x‖ ^ 2) = christoffelAt sys m x := by
      simp [christoffelAt, Finset.sum_range]
    rw [div_le_iff₀ hc_pos, mul_comm]
    calc ‖∑ k : Fin m, c k * sys.η k.1 x‖ ^ 2
        ≤ (∑ k : Fin m, ‖c k‖ ^ 2) * christoffelAt sys m x := hsum_eq ▸ hcs
      _ ≤ (∑ k : Fin m, ‖c k‖ ^ 2) * christoffelSup sys m :=
          mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, rfl⟩) hc_pos.le
  have hbdd_rhs : BddAbove S_rhs := ⟨christoffelSup sys m, h_upper⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro y ⟨x, rfl⟩
    by_cases hx0 : christoffelAt sys m x = 0
    · change christoffelAt sys m x ≤ sSup S_rhs
      rw [hx0]
      let c₁ : Fin m → 𝕜 := fun _ ↦ 1
      have hc₁ : c₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hm⟩)
      have h0_mem : (0 : ℝ) ∈ S_rhs := ⟨c₁, x, hc₁, by
        have hzero_k : ∀ k : Fin m, sys.η k.1 x = 0 := fun k ↦ by
          have hsum0 : ∑ j ∈ Finset.range m, ‖sys.η j x‖ ^ 2 = 0 := hx0
          have hmem : k.1 ∈ Finset.range m := Finset.mem_range.mpr k.2
          have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k.1 hmem
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        simp [hzero_k]⟩
      exact le_csSup hbdd_rhs h0_mem
    · change christoffelAt sys m x ≤ sSup S_rhs
      let c : Fin m → 𝕜 := fun k ↦ star (sys.η k.1 x)
      have hsum_c : (∑ k : Fin m, ‖c k‖ ^ 2) = christoffelAt sys m x := by
        simp [c, christoffelAt, Finset.sum_range]
      have hsum_pos : 0 < christoffelAt sys m x :=
        lt_of_le_of_ne (christoffelAt_nonneg sys m x) (Ne.symm hx0)
      have hc_ne : c ≠ 0 := fun hc0 ↦ hx0 (by rw [← hsum_c]; simp [hc0])
      have hval : ‖∑ k : Fin m, c k * sys.η k.1 x‖ ^ 2 / ∑ k : Fin m, ‖c k‖ ^ 2 =
          christoffelAt sys m x := by
        have hdot : (∑ k : Fin m, c k * sys.η k.1 x) = ((christoffelAt sys m x : ℝ) : 𝕜) := by
          rw [← hsum_c, RCLike.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change star (sys.η k.1 x) * sys.η k.1 x = ((‖star (sys.η k.1 x)‖ ^ 2 : ℝ) : 𝕜)
          rw [norm_star, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
        rw [hdot, RCLike.norm_ofReal, abs_of_nonneg hsum_pos.le, hsum_c, sq,
          mul_div_cancel_right₀ _ hsum_pos.ne']
      exact le_csSup hbdd_rhs ⟨c, x, hc_ne, hval.symm⟩
  · obtain ⟨x₀⟩ := hD_ne
    let c₁ : Fin m → 𝕜 := fun _ ↦ 1
    have hc₁ : c₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hm⟩)
    exact csSup_le ⟨_, ⟨c₁, x₀, hc₁, rfl⟩⟩ h_upper

end RKHSApprox

end Papers.arxiv_2304_14748
