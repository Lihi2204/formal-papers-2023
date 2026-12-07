module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On a Dini
   type blow-up condition for nonlinear higher order differential inequalities",
   arXiv:2312.17326v1, https://arxiv.org/abs/2312.17326. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17326.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Radial Cutoff Test Function Estimate (Lemma 3.1)

Constructs smooth compactly supported radial cutoff test functions
$\varphi_{r_1, r_2}(x) = \eta_0\!\left(\frac{\|x\|^2 - r_1^2}{r_2^2 - r_1^2}\right)$
supported in $B_{r_2}$ and identically $1$ on $B_{r_1}$, establishes uniform scaling bounds
$|\partial^\alpha \varphi_{r_1, r_2}(x)| \le B_m (r_2 - r_1)^{-m}$ for $|\alpha| = m$ and
$0 < r_1 < r_2 \le 2 r_1$, and deduces Lemma 3.1 of Kon'kov and Shishkov (`arXiv:2312.17326v1`).

## Main declarations

- `Papers.arxiv_2312_17326.lemma_3_1`: Caccioppoli-type radial test function energy estimate
  $C (r_2 - r_1)^m \int_{B_{r_1}} g(|u|) \, dx \le \int_{B_{r_2} \setminus B_{r_1}} |u| \, dx$
  for any global weak solution $u$ of $\sum_{|\alpha|=m} \partial^\alpha a_\alpha(x, u) \ge g(|u|)$.

## Source correspondence

- `main.tex`, Section 3, Lemma 3.1.
- Target source version: `arXiv:2312.17326v1`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Real Topology

namespace Papers.arxiv_2312_17326

/-! ### 1. One-dimensional smooth transition cutoff -/

private def cutoff1D (t : ℝ) : ℝ :=
  1 - Real.smoothTransition t

private theorem cutoff1D_contDiff : ContDiff ℝ ∞ cutoff1D :=
  contDiff_const.sub Real.smoothTransition.contDiff

private theorem iteratedDeriv_iteratedDeriv_cutoff1D (r k : ℕ) :
    iteratedDeriv r (iteratedDeriv k cutoff1D) = iteratedDeriv (r + k) cutoff1D := by
  induction k generalizing r with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ← iteratedDeriv_succ', ih]
    ring_nf

private theorem contDiff_iteratedDeriv_cutoff1D (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k cutoff1D) :=
  contDiff_infty.mpr fun _ ↦ contDiff_of_differentiable_iteratedDeriv fun r _ ↦ by
    rw [iteratedDeriv_iteratedDeriv_cutoff1D]
    exact cutoff1D_contDiff.differentiable_iteratedDeriv (r + k)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (r + k)))

private theorem cutoff1D_nonneg (t : ℝ) : 0 ≤ cutoff1D t :=
  sub_nonneg.mpr (Real.smoothTransition.le_one t)

private theorem cutoff1D_le_one (t : ℝ) : cutoff1D t ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg t)

private theorem cutoff1D_eq_one_of_nonpos {t : ℝ} (ht : t ≤ 0) : cutoff1D t = 1 := by
  simp [cutoff1D, Real.smoothTransition.zero_of_nonpos ht]

private theorem cutoff1D_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : cutoff1D t = 0 := by
  simp [cutoff1D, Real.smoothTransition.one_of_one_le ht]

private theorem iteratedDeriv_cutoff1D_eq_zero_of_lt_zero {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : t < 0) : iteratedDeriv k cutoff1D t = 0 := by
  have hev : cutoff1D =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact cutoff1D_eq_one_of_nonpos hs.le
  rw [hev.iteratedDeriv_eq]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  rw [iteratedDeriv_succ']
  simp

private theorem iteratedDeriv_cutoff1D_eq_zero_of_one_lt {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : 1 < t) : iteratedDeriv k cutoff1D t = 0 := by
  have hev : cutoff1D =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact cutoff1D_eq_zero_of_one_le hs.le
  rw [hev.iteratedDeriv_eq]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  rw [iteratedDeriv_succ']
  simp

private theorem exists_iteratedDeriv_cutoff1D_bound (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, |iteratedDeriv k cutoff1D t| ≤ M := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, le_rfl, fun t ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (cutoff1D_nonneg t)]
    exact cutoff1D_le_one t
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hcont : Continuous (iteratedDeriv k cutoff1D) :=
      cutoff1D_contDiff.continuous_iteratedDeriv k (by simp)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M₀ 1, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simpa [Real.norm_eq_abs] using (hM₀ t ht).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht0 | ht1
      · rw [iteratedDeriv_cutoff1D_eq_zero_of_lt_zero hk1 ht0, abs_zero]
        positivity
      · rw [iteratedDeriv_cutoff1D_eq_zero_of_one_lt hk1 ht1, abs_zero]
        positivity

/-! ### 2. Coordinate partial derivatives and polynomial-cutoff expansions -/

private def coordCLM {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ({ toFun := fun y ↦ y j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem coordCLM_apply {n : ℕ} (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    coordCLM j y = y j := rfl

private theorem contDiff_coord {n : ℕ} (j : Fin n) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) :=
  (coordCLM j).contDiff

private theorem coordDeriv_coord {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordDeriv i (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x = if j = i then 1 else 0 := by
  rw [TauCeti.coordDeriv_def]
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x = coordCLM j :=
    (coordCLM j).hasFDerivAt.fderiv
  rw [hf, coordCLM_apply]
  simp [EuclideanSpace.single, eq_comm]

private theorem coordDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) :
    TauCeti.coordDeriv i (fun y ↦ c * φ y) x = c * TauCeti.coordDeriv i φ x := by
  rw [TauCeti.coordDeriv_def, TauCeti.coordDeriv_def, fderiv_const_mul hφ]
  rfl

private theorem coordDeriv_add {n : ℕ} (i : Fin n)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    TauCeti.coordDeriv i (fun y ↦ φ y + ψ y) x =
      TauCeti.coordDeriv i φ x + TauCeti.coordDeriv i ψ x := by
  rw [TauCeti.coordDeriv_def, TauCeti.coordDeriv_def, TauCeti.coordDeriv_def, fderiv_fun_add hφ hψ]
  rfl

private theorem coordDeriv_mul {n : ℕ} (i : Fin n)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    TauCeti.coordDeriv i (fun y ↦ φ y * ψ y) x =
      TauCeti.coordDeriv i φ x * ψ x + φ x * TauCeti.coordDeriv i ψ x := by
  rw [TauCeti.coordDeriv_def, TauCeti.coordDeriv_def, TauCeti.coordDeriv_def, fderiv_fun_mul hφ hψ]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem norm_sq_eq_sum {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ^ 2 = ∑ j : Fin n, y j * y j := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private theorem contDiff_norm_sq {n : ℕ} :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
      fun y ↦ ∑ j : Fin n, y j * y j := funext norm_sq_eq_sum
  rw [heq]
  exact ContDiff.sum fun j _ ↦ (contDiff_coord j).mul (contDiff_coord j)

private theorem coordDeriv_finset_sum_sq {n : ℕ} (i : Fin n) (s : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordDeriv i (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, y j * y j) x =
      ∑ j ∈ s, if j = i then 2 * x i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [TauCeti.coordDeriv_const]
  | @insert a t ha ih =>
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ insert a t, y j * y j) =
        fun y ↦ y a * y a + ∑ j ∈ t, y j * y j := by
      ext y; exact Finset.sum_insert ha
    have hda : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y a * y a) x :=
      ((contDiff_coord a).mul (contDiff_coord a)).differentiable (by simp) x
    have hdt : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ t, y j * y j) x :=
      (ContDiff.sum fun j _ ↦ (contDiff_coord j).mul (contDiff_coord j)).differentiable
        (by simp) x
    rw [heq, coordDeriv_add i hda hdt, Finset.sum_insert ha, ih]
    congr 1
    have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y a) x :=
      (contDiff_coord a).differentiable (by simp) x
    rw [coordDeriv_mul i hd hd, coordDeriv_coord]
    split_ifs with hai
    · subst hai; linarith
    · simp

private theorem coordDeriv_norm_sq {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordDeriv i (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x = 2 * x i := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
      fun y ↦ ∑ j : Fin n, y j * y j := funext norm_sq_eq_sum
  rw [heq, coordDeriv_finset_sum_sq]
  simp

private theorem coordDeriv_comp_rescaledNormSq {n : ℕ} (i : Fin n)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordDeriv i (fun y : EuclideanSpace ℝ (Fin n) ↦ η ((‖y‖ ^ 2 - 1) / δ)) x =
      δ⁻¹ * (deriv η ((‖x‖ ^ 2 - 1) / δ) * (2 * x i)) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (‖y‖ ^ 2 - 1) / δ
  have hg_cont : ContDiff ℝ ∞ g :=
    (contDiff_norm_sq.sub contDiff_const).div_const δ
  have hg_diff : DifferentiableAt ℝ g x := hg_cont.differentiable (by simp) x
  have hη_diff : DifferentiableAt ℝ η (g x) := hη.differentiable (by simp) (g x)
  have hcomp : fderiv ℝ (fun y ↦ η (g y)) x =
      deriv η (g x) • fderiv ℝ g x :=
    (hη_diff.hasDerivAt.comp_hasFDerivAt x hg_diff.hasFDerivAt).fderiv
  have hg_deriv : fderiv ℝ g x (EuclideanSpace.single i 1) = δ⁻¹ * (2 * x i) := by
    have hg_eq : g = fun y ↦ δ⁻¹ * (‖y‖ ^ 2 - 1) := by
      ext y; simp [g, div_eq_inv_mul]
    rw [hg_eq,
      fderiv_const_mul ((contDiff_norm_sq.sub contDiff_const).differentiable (by simp) x),
      smul_apply, smul_eq_mul]
    congr 1
    have hsub : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 - 1) x =
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x :=
      fderiv_sub_const 1
    rw [hsub, ← TauCeti.coordDeriv_def]
    exact coordDeriv_norm_sq i x
  rw [TauCeti.coordDeriv_def]
  change fderiv ℝ (fun y ↦ η (g y)) x (EuclideanSpace.single i 1) = _
  rw [hcomp, smul_apply, smul_eq_mul, hg_deriv]
  ring

private inductive IsCoordPoly {n : ℕ} : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop
  | const (c : ℝ) : IsCoordPoly (fun _ ↦ c)
  | coord (j : Fin n) : IsCoordPoly (fun y ↦ y j)
  | add {P Q} : IsCoordPoly P → IsCoordPoly Q → IsCoordPoly (fun y ↦ P y + Q y)
  | mul {P Q} : IsCoordPoly P → IsCoordPoly Q → IsCoordPoly (fun y ↦ P y * Q y)

private theorem IsCoordPoly.contDiff {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : IsCoordPoly P) : ContDiff ℝ ∞ P := by
  induction hP with
  | const c => exact contDiff_const
  | coord j => exact contDiff_coord j
  | add _ _ ihP ihQ => exact ihP.add ihQ
  | mul _ _ ihP ihQ => exact ihP.mul ihQ

private theorem IsCoordPoly.coordDeriv {n : ℕ} (i : Fin n)
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsCoordPoly P) :
    IsCoordPoly (TauCeti.coordDeriv i P) := by
  induction hP with
  | const c =>
    have heq : TauCeti.coordDeriv i (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = fun _ ↦ 0 :=
      funext (TauCeti.coordDeriv_const i c)
    rw [heq]
    exact IsCoordPoly.const 0
  | coord j =>
    have heq : TauCeti.coordDeriv i (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) =
        fun _ ↦ if j = i then 1 else 0 :=
      funext (coordDeriv_coord i j)
    rw [heq]
    exact IsCoordPoly.const _
  | @add P Q hP hQ ihP ihQ =>
    have heq : TauCeti.coordDeriv i (fun y ↦ P y + Q y) =
        fun y ↦ TauCeti.coordDeriv i P y + TauCeti.coordDeriv i Q y :=
      funext fun y ↦ coordDeriv_add i (hP.contDiff.differentiable (by simp) y)
        (hQ.contDiff.differentiable (by simp) y)
    rw [heq]
    exact IsCoordPoly.add ihP ihQ
  | @mul P Q hP hQ ihP ihQ =>
    have heq : TauCeti.coordDeriv i (fun y ↦ P y * Q y) =
        fun y ↦ TauCeti.coordDeriv i P y * Q y + P y * TauCeti.coordDeriv i Q y :=
      funext fun y ↦ coordDeriv_mul i (hP.contDiff.differentiable (by simp) y)
        (hQ.contDiff.differentiable (by simp) y)
    rw [heq]
    exact IsCoordPoly.add (IsCoordPoly.mul ihP hQ) (IsCoordPoly.mul hP ihQ)

private theorem IsCoordPoly.exists_bound_closedBall_two {n : ℕ}
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hP : IsCoordPoly P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2, |P y| ≤ C := by
  induction hP with
  | const c =>
    exact ⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩
  | coord j =>
    refine ⟨2, by norm_num, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    calc |y j| = ‖y j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖y‖ := PiLp.norm_apply_le y j
      _ ≤ 2 := hy
  | add _ _ ihP ihQ =>
    obtain ⟨CP, hCP0, hCP⟩ := ihP
    obtain ⟨CQ, hCQ0, hCQ⟩ := ihQ
    refine ⟨CP + CQ, add_nonneg hCP0 hCQ0, fun y hy ↦ ?_⟩
    exact (abs_add_le _ _).trans (add_le_add (hCP y hy) (hCQ y hy))
  | mul _ _ ihP ihQ =>
    obtain ⟨CP, hCP0, hCP⟩ := ihP
    obtain ⟨CQ, hCQ0, hCQ⟩ := ihQ
    refine ⟨CP * CQ, mul_nonneg hCP0 hCQ0, fun y hy ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hCP y hy) (hCQ y hy) (abs_nonneg _) hCP0

private structure CutoffTerm (n : ℕ) where
  order : ℕ
  poly : EuclideanSpace ℝ (Fin n) → ℝ
  isPoly : IsCoordPoly poly

private def evalCutoffTerm {n : ℕ} (t : CutoffTerm n) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  δ⁻¹ ^ t.order * (iteratedDeriv t.order cutoff1D ((‖y‖ ^ 2 - 1) / δ) * t.poly y)

private theorem evalCutoffTerm_contDiff {n : ℕ} (t : CutoffTerm n) (δ : ℝ) :
    ContDiff ℝ ∞ (evalCutoffTerm t δ) :=
  contDiff_const.mul
    (((contDiff_iteratedDeriv_cutoff1D t.order).comp
      ((contDiff_norm_sq.sub contDiff_const).div_const δ)).mul t.isPoly.contDiff)

private def diffCutoffTerm {n : ℕ} (i : Fin n) (t : CutoffTerm n) : List (CutoffTerm n) :=
  [ ⟨t.order + 1, fun y ↦ (2 * y i) * t.poly y,
      IsCoordPoly.mul (IsCoordPoly.mul (IsCoordPoly.const 2) (IsCoordPoly.coord i)) t.isPoly⟩,
    ⟨t.order, TauCeti.coordDeriv i t.poly, t.isPoly.coordDeriv i⟩ ]

private def evalCutoffTerms {n : ℕ} (L : List (CutoffTerm n)) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (L.map fun t ↦ evalCutoffTerm t δ y).sum

private theorem evalCutoffTerms_contDiff {n : ℕ} (L : List (CutoffTerm n)) (δ : ℝ) :
    ContDiff ℝ ∞ (evalCutoffTerms L δ) := by
  induction L with
  | nil =>
    exact contDiff_const
  | cons t ts ih =>
    have hcons : evalCutoffTerms (t :: ts) δ =
        fun z ↦ evalCutoffTerm t δ z + evalCutoffTerms ts δ z := by
      ext z; simp [evalCutoffTerms]
    rw [hcons]
    exact (evalCutoffTerm_contDiff t δ).add ih

private def diffCutoffTerms {n : ℕ} (i : Fin n) (L : List (CutoffTerm n)) : List (CutoffTerm n) :=
  L.flatMap (diffCutoffTerm i)

private theorem coordDeriv_evalCutoffTerm {n : ℕ} (i : Fin n) (t : CutoffTerm n) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordDeriv i (evalCutoffTerm t δ) y = evalCutoffTerms (diffCutoffTerm i t) δ y := by
  let η : ℝ → ℝ := iteratedDeriv t.order cutoff1D
  have hη : ContDiff ℝ ∞ η := contDiff_iteratedDeriv_cutoff1D t.order
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ η ((‖z‖ ^ 2 - 1) / δ)
  have hf₁_cont : ContDiff ℝ ∞ f₁ :=
    hη.comp ((contDiff_norm_sq.sub contDiff_const).div_const δ)
  have hf₁_diff : DifferentiableAt ℝ f₁ y := hf₁_cont.differentiable (by simp) y
  have hf₂_diff : DifferentiableAt ℝ t.poly y := t.isPoly.contDiff.differentiable (by simp) y
  have hprod_diff : DifferentiableAt ℝ (fun z ↦ f₁ z * t.poly z) y := hf₁_diff.mul hf₂_diff
  have heq : evalCutoffTerm t δ = fun z ↦ δ⁻¹ ^ t.order * (f₁ z * t.poly z) := rfl
  rw [heq, coordDeriv_const_mul i _ hprod_diff, coordDeriv_mul i hf₁_diff hf₂_diff]
  have hf₁_deriv : TauCeti.coordDeriv i f₁ y =
      δ⁻¹ * (iteratedDeriv (t.order + 1) cutoff1D ((‖y‖ ^ 2 - 1) / δ) * (2 * y i)) := by
    rw [coordDeriv_comp_rescaledNormSq i hη δ y]
    have hsucc : deriv (iteratedDeriv t.order cutoff1D) = iteratedDeriv (t.order + 1) cutoff1D :=
      (iteratedDeriv_succ (n := t.order) (f := cutoff1D)).symm
    dsimp [η]
    rw [hsucc]
  rw [hf₁_deriv]
  dsimp only [f₁, η]
  simp only [evalCutoffTerms, diffCutoffTerm, evalCutoffTerm, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, pow_succ']
  set c₁ : ℝ := iteratedDeriv (t.order + 1) cutoff1D ((‖y‖ ^ 2 - 1) / δ)
  set c₀ : ℝ := iteratedDeriv t.order cutoff1D ((‖y‖ ^ 2 - 1) / δ)
  ring

private theorem coordDeriv_evalCutoffTerms {n : ℕ} (i : Fin n) (L : List (CutoffTerm n)) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordDeriv i (evalCutoffTerms L δ) y = evalCutoffTerms (diffCutoffTerms i L) δ y := by
  induction L with
  | nil =>
    simp only [evalCutoffTerms, diffCutoffTerms, List.map_nil, List.sum_nil, List.flatMap_nil]
    exact TauCeti.coordDeriv_const i 0 y
  | cons t ts ih =>
    have hcons : evalCutoffTerms (t :: ts) δ =
        fun z ↦ evalCutoffTerm t δ z + evalCutoffTerms ts δ z := by
      ext z; simp [evalCutoffTerms]
    rw [hcons,
      coordDeriv_add i ((evalCutoffTerm_contDiff t δ).differentiable (by simp) y)
        ((evalCutoffTerms_contDiff ts δ).differentiable (by simp) y),
      coordDeriv_evalCutoffTerm, ih]
    simp [evalCutoffTerms, diffCutoffTerms, List.map_append, List.sum_append]

private def rescaledCutoff {n : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cutoff1D ((‖y‖ ^ 2 - 1) / δ)

private theorem contDiff_rescaledCutoff {n : ℕ} (δ : ℝ) :
    ContDiff ℝ ∞ (rescaledCutoff (n := n) δ) :=
  cutoff1D_contDiff.comp ((contDiff_norm_sq.sub contDiff_const).div_const δ)

private theorem exists_cutoffTerms_iteratedPartialDeriv {n : ℕ} (α : Fin n → ℕ) :
    ∃ L : List (CutoffTerm n),
      (∀ t ∈ L, t.order ≤ ∑ i : Fin n, α i) ∧
      ∀ (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)),
        TauCeti.iteratedPartialDeriv α (rescaledCutoff δ) y = evalCutoffTerms L δ y := by
  simp only [TauCeti.iteratedPartialDeriv_def]
  have hfold : ∀ l : List (Fin n),
      ∃ L : List (CutoffTerm n),
        (∀ t ∈ L, t.order ≤ (l.map α).sum) ∧
        ∀ (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)),
          l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) (rescaledCutoff δ) y =
            evalCutoffTerms L δ y := by
    intro l
    induction l with
    | nil =>
      refine ⟨[⟨0, fun _ ↦ 1, IsCoordPoly.const 1⟩], ?_, ?_⟩
      · intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        simp
      · intro δ y
        simp [evalCutoffTerms, evalCutoffTerm, rescaledCutoff]
    | cons i is ih =>
      obtain ⟨L₀, hord₀, heval₀⟩ := ih
      have hiter : ∀ s : ℕ,
          ∃ L : List (CutoffTerm n),
            (∀ t ∈ L, t.order ≤ s + (is.map α).sum) ∧
            ∀ (δ : ℝ) (y : EuclideanSpace ℝ (Fin n)),
              (TauCeti.coordDeriv i)^[s]
                (is.foldr (fun j f ↦ (TauCeti.coordDeriv j)^[α j] f) (rescaledCutoff δ)) y =
                  evalCutoffTerms L δ y := by
        intro s
        induction s with
        | zero =>
          exact ⟨L₀, fun t ht ↦ by simpa using hord₀ t ht, heval₀⟩
        | succ s ihs =>
          obtain ⟨Ls, hords, hevals⟩ := ihs
          refine ⟨diffCutoffTerms i Ls, ?_, ?_⟩
          · intro t ht
            simp only [diffCutoffTerms, List.mem_flatMap] at ht
            obtain ⟨u, huL, htu⟩ := ht
            have hu_ord := hords u huL
            simp only [diffCutoffTerm, List.mem_cons, List.not_mem_nil, or_false] at htu
            rcases htu with rfl | rfl <;> dsimp <;> omega
          · intro δ y
            rw [Function.iterate_succ_apply']
            have heq_fn : (TauCeti.coordDeriv i)^[s]
                (is.foldr (fun j f ↦ (TauCeti.coordDeriv j)^[α j] f) (rescaledCutoff δ)) =
                  evalCutoffTerms Ls δ := funext (hevals δ)
            rw [heq_fn, coordDeriv_evalCutoffTerms]
      obtain ⟨L', hord', heval'⟩ := hiter (α i)
      refine ⟨L', ?_, ?_⟩
      · intro t ht
        simpa [List.map_cons, List.sum_cons] using hord' t ht
      · intro δ y
        rw [List.foldr_cons]
        exact heval' δ y
  obtain ⟨L, hord, heval⟩ := hfold (List.finRange n)
  refine ⟨L, ?_, heval⟩
  intro t ht
  have hsum : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := by
    rw [← Fin.sum_univ_def]
  exact hsum ▸ hord t ht

private theorem exists_evalCutoffTerms_bound {n k : ℕ} (L : List (CutoffTerm n))
    (hord : ∀ t ∈ L, t.order ≤ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 3 →
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        |evalCutoffTerms L δ y| ≤ B / δ ^ k := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun {δ} _ _ _ _ ↦ ?_⟩
    simp [evalCutoffTerms]
  | cons t ts ih =>
    obtain ⟨Bts, hBts0, hBts⟩ := ih fun s hs ↦ hord s (List.mem_cons_of_mem t hs)
    obtain ⟨M, hM1, hM⟩ := exists_iteratedDeriv_cutoff1D_bound t.order
    obtain ⟨CP, hCP0, hCP⟩ := t.isPoly.exists_bound_closedBall_two
    have ht_ord : t.order ≤ k := hord t List.mem_cons_self
    refine ⟨(3 : ℝ) ^ k * (M * CP) + Bts, by positivity, fun {δ} hδ0 hδ3 y hy ↦ ?_⟩
    have hpow : δ⁻¹ ^ t.order ≤ (3 : ℝ) ^ k / δ ^ k := by
      have h1 : 1 ≤ 3 * δ⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hδ0]
        exact hδ3
      calc δ⁻¹ ^ t.order ≤ (3 * δ⁻¹) ^ t.order := by
            gcongr
            exact le_mul_of_one_le_left (inv_nonneg.mpr hδ0.le) (by norm_num)
        _ ≤ (3 * δ⁻¹) ^ k :=
            pow_le_pow_right₀ (by linarith) ht_ord
        _ = (3 : ℝ) ^ k / δ ^ k := by
            rw [mul_pow, inv_pow, div_eq_mul_inv]
    have ht_bound : |evalCutoffTerm t δ y| ≤ (3 : ℝ) ^ k * (M * CP) / δ ^ k := by
      simp only [evalCutoffTerm, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hδ0)]
      have hinner : |iteratedDeriv t.order cutoff1D ((‖y‖ ^ 2 - 1) / δ)| * |t.poly y| ≤ M * CP :=
        mul_le_mul (hM _) (hCP y hy) (abs_nonneg _) (by linarith)
      calc δ⁻¹ ^ t.order * (|iteratedDeriv t.order cutoff1D ((‖y‖ ^ 2 - 1) / δ)| * |t.poly y|)
          ≤ ((3 : ℝ) ^ k / δ ^ k) * (M * CP) :=
            mul_le_mul hpow hinner (by positivity) (by positivity)
        _ = (3 : ℝ) ^ k * (M * CP) / δ ^ k := by ring
    have hcons : evalCutoffTerms (t :: ts) δ y =
        evalCutoffTerm t δ y + evalCutoffTerms ts δ y := by
      simp [evalCutoffTerms]
    rw [hcons, add_div]
    exact (abs_add_le _ _).trans (add_le_add ht_bound (hBts hδ0 hδ3 y hy))

private theorem exists_rescaledCutoff_uniform_bound (n m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (α : TauCeti.MultiIndex n m) {δ : ℝ}, 0 < δ → δ ≤ 3 →
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        |TauCeti.iteratedPartialDeriv α.1 (rescaledCutoff δ) y| ≤ B / δ ^ m := by
  have hα : ∀ α : TauCeti.MultiIndex n m, ∃ B : ℝ, 0 ≤ B ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 3 →
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
          |TauCeti.iteratedPartialDeriv α.1 (rescaledCutoff δ) y| ≤ B / δ ^ m := by
    intro α
    obtain ⟨L, hord, heval⟩ := exists_cutoffTerms_iteratedPartialDeriv α.1
    obtain ⟨B, hB0, hB⟩ := exists_evalCutoffTerms_bound L fun t ht ↦ α.2 ▸ hord t ht
    refine ⟨B, hB0, fun {δ} hδ0 hδ3 y hy ↦ ?_⟩
    rw [heval δ y]
    exact hB hδ0 hδ3 y hy
  choose B hB0 hB using hα
  refine ⟨1 + ∑ α : TauCeti.MultiIndex n m, B α, by
    have : 0 ≤ ∑ α : TauCeti.MultiIndex n m, B α := Finset.sum_nonneg fun α _ ↦ hB0 α
    linarith, fun α {δ} hδ0 hδ3 y hy ↦ ?_⟩
  refine (hB α hδ0 hδ3 y hy).trans ?_
  gcongr
  have hle : B α ≤ ∑ β : TauCeti.MultiIndex n m, B β :=
    Finset.single_le_sum (fun β _ ↦ hB0 β) (Finset.mem_univ α)
  linarith

/-! ### 3. Radial cutoff test function on `ℝⁿ` -/

private def radialCutoff {n : ℕ} (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cutoff1D ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

private theorem radialCutoff_contDiff {n : ℕ} (r₁ r₂ : ℝ) :
    ContDiff ℝ ∞ (radialCutoff (n := n) r₁ r₂) :=
  cutoff1D_contDiff.comp ((contDiff_norm_sq.sub contDiff_const).div_const _)

private theorem radialCutoff_nonneg {n : ℕ} (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialCutoff r₁ r₂ x :=
  cutoff1D_nonneg _

private theorem radialCutoff_le_one {n : ℕ} (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialCutoff r₁ r₂ x ≤ 1 :=
  cutoff1D_le_one _

private theorem radialCutoff_eq_one_of_mem_ball {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁) :
    radialCutoff r₁ r₂ x = 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  apply cutoff1D_eq_one_of_nonpos
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  apply div_nonpos_of_nonpos_of_nonneg _ hden.le
  nlinarith [norm_nonneg x]

private theorem radialCutoff_eq_zero_of_le_norm {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : r₂ ≤ ‖x‖) :
    radialCutoff r₁ r₂ x = 0 := by
  apply cutoff1D_eq_zero_of_one_le
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  rw [one_le_div hden]
  nlinarith

private theorem radialCutoff_hasCompactSupport {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    HasCompactSupport (radialCutoff (n := n) r₁ r₂) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r₂) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (radialCutoff_eq_zero_of_le_norm hr₁ hr hgt.le)

private def radialTestFun {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  ⟨radialCutoff r₁ r₂, radialCutoff_contDiff r₁ r₂,
    radialCutoff_hasCompactSupport hr₁ hr, Set.subset_univ _⟩

private theorem contDiff_scale_arg {n : ℕ} (c : ℝ) :
    ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin n) ↦ c • u) :=
  (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff

private theorem coordDeriv_scale {n : ℕ} (i : Fin n) (c : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hψ : DifferentiableAt ℝ ψ (c • x)) :
    TauCeti.coordDeriv i (fun z ↦ ψ (c • z)) x = c * TauCeti.coordDeriv i ψ (c • x) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hcomp : fderiv ℝ (fun z ↦ ψ (c • z)) x = (fderiv ℝ ψ (c • x)).comp L :=
    (hψ.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [TauCeti.coordDeriv_def, TauCeti.coordDeriv_def, hcomp, ContinuousLinearMap.comp_apply]
  have hL : L (EuclideanSpace.single i 1) = c • EuclideanSpace.single i 1 := by
    simp [L]
  rw [hL, map_smul, smul_eq_mul]

private theorem contDiff_iter_coordDeriv {n : ℕ} (i : Fin n) (s : ℕ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ ((TauCeti.coordDeriv i)^[s] ψ) := by
  induction s with
  | zero => exact hψ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact TauCeti.contDiff_coordDeriv ih i

private theorem contDiff_foldr_coordDeriv {n : ℕ} (α : Fin n → ℕ) (l : List (Fin n))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) ψ) := by
  induction l with
  | nil => exact hψ
  | cons i is ih =>
    rw [List.foldr_cons]
    exact contDiff_iter_coordDeriv i (α i) ih

private theorem iter_coordDeriv_const_mul {n : ℕ} (i : Fin n) (s : ℕ) (c : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.coordDeriv i)^[s] (fun z ↦ c * ψ z) x =
      c * (TauCeti.coordDeriv i)^[s] ψ x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq_fn : (TauCeti.coordDeriv i)^[s] (fun z ↦ c * ψ z) =
        fun z ↦ c * (TauCeti.coordDeriv i)^[s] ψ z := funext ih
    have hiter_cont : ContDiff ℝ ∞ ((TauCeti.coordDeriv i)^[s] ψ) :=
      contDiff_iter_coordDeriv i s hψ
    rw [heq_fn, coordDeriv_const_mul i c (hiter_cont.differentiable (by simp) x)]

private theorem iter_coordDeriv_scale {n : ℕ} (i : Fin n) (s : ℕ) (c : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.coordDeriv i)^[s] (fun z ↦ ψ (c • z)) x =
      c ^ s * (TauCeti.coordDeriv i)^[s] ψ (c • x) := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq_fn : (TauCeti.coordDeriv i)^[s] (fun z ↦ ψ (c • z)) =
        fun z ↦ c ^ s * (TauCeti.coordDeriv i)^[s] ψ (c • z) := funext ih
    have hiter_cont : ContDiff ℝ ∞ ((TauCeti.coordDeriv i)^[s] ψ) :=
      contDiff_iter_coordDeriv i s hψ
    have hcomp_cont : ContDiff ℝ ∞ (fun z ↦ (TauCeti.coordDeriv i)^[s] ψ (c • z)) :=
      hiter_cont.comp (contDiff_scale_arg c)
    rw [heq_fn,
      coordDeriv_const_mul i (c ^ s) (hcomp_cont.differentiable (by simp) x),
      coordDeriv_scale i c (hiter_cont.differentiable (by simp) (c • x)), pow_succ, mul_assoc]

private theorem iteratedPartialDeriv_scale {n : ℕ} (α : Fin n → ℕ) (c : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedPartialDeriv α (fun z ↦ ψ (c • z)) x =
      c ^ (∑ i : Fin n, α i) * TauCeti.iteratedPartialDeriv α ψ (c • x) := by
  rw [TauCeti.iteratedPartialDeriv_def, TauCeti.iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin n)) (z : EuclideanSpace ℝ (Fin n)),
      l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) (fun w ↦ ψ (c • w)) z =
        c ^ (l.map α).sum * l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) ψ (c • z) := by
    intro l
    induction l with
    | nil =>
      intro z; simp
    | cons i is ih =>
      intro z
      rw [List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons, pow_add]
      set ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
        is.foldr (fun j f ↦ (TauCeti.coordDeriv j)^[α j] f) ψ
      have hψ₁ : ContDiff ℝ ∞ ψ₁ := contDiff_foldr_coordDeriv α is hψ
      have hψ₁_comp : ContDiff ℝ ∞ (fun w ↦ ψ₁ (c • w)) :=
        hψ₁.comp (contDiff_scale_arg c)
      have h1 : is.foldr (fun j f ↦ (TauCeti.coordDeriv j)^[α j] f) (fun w ↦ ψ (c • w)) =
          fun w ↦ c ^ (is.map α).sum * ψ₁ (c • w) := funext ih
      rw [h1,
        iter_coordDeriv_const_mul i (α i) (c ^ (is.map α).sum) hψ₁_comp z,
        iter_coordDeriv_scale i (α i) c hψ₁ z, mul_left_comm, ← mul_assoc]
  have hres := hfold (List.finRange n) x
  have hsum : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := by
    rw [← Fin.sum_univ_def]
  rwa [hsum] at hres

private theorem radialCutoff_eq_rescaledCutoff {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    radialCutoff (n := n) r₁ r₂ =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        rescaledCutoff ((r₂ ^ 2 - r₁ ^ 2) / r₁ ^ 2) (r₁⁻¹ • x) := by
  ext x
  simp only [radialCutoff, rescaledCutoff]
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₁), mul_pow, inv_pow]
  field_simp [hr₁.ne']

private theorem radialCutoff_deriv_bound {n m : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (α : TauCeti.MultiIndex n m) {δ : ℝ}, 0 < δ → δ ≤ 3 →
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2,
        |TauCeti.iteratedPartialDeriv α.1 (rescaledCutoff δ) y| ≤ B / δ ^ m)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hr₂ : r₂ ≤ 2 * r₁)
    (α : TauCeti.MultiIndex n m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂) :
    |TauCeti.iteratedPartialDeriv α.1 (radialCutoff r₁ r₂) x| ≤ B / (r₂ - r₁) ^ m := by
  let δ : ℝ := (r₂ ^ 2 - r₁ ^ 2) / r₁ ^ 2
  have hδ_pos : 0 < δ := div_pos (by nlinarith) (sq_pos_of_pos hr₁)
  have hδ_le : δ ≤ 3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hr₁)]
    nlinarith
  have hy_mem : r₁⁻¹ • x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr₁)]
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [inv_mul_le_iff₀ hr₁]
    linarith
  rw [radialCutoff_eq_rescaledCutoff hr₁]
  change |TauCeti.iteratedPartialDeriv α.1 (fun z ↦ rescaledCutoff δ (r₁⁻¹ • z)) x| ≤ _
  rw [iteratedPartialDeriv_scale α.1 r₁⁻¹ (contDiff_rescaledCutoff δ) x, α.2,
    abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hr₁)]
  have h1 := hB α hδ_pos hδ_le (r₁⁻¹ • x) hy_mem
  have hdiff_ne : r₂ ^ 2 - r₁ ^ 2 ≠ 0 := by nlinarith
  have hratio : r₁ / (r₂ ^ 2 - r₁ ^ 2) ≤ (r₂ - r₁)⁻¹ := by
    have hfac : r₂ ^ 2 - r₁ ^ 2 = (r₂ - r₁) * (r₂ + r₁) := by ring
    rw [hfac, ← div_div, div_le_iff₀ (by linarith), div_le_iff₀ (by linarith),
      mul_right_comm, inv_mul_cancel₀ (by linarith : r₂ - r₁ ≠ 0), one_mul]
    linarith
  calc r₁⁻¹ ^ m * |TauCeti.iteratedPartialDeriv α.1 (rescaledCutoff δ) (r₁⁻¹ • x)|
      ≤ r₁⁻¹ ^ m * (B / δ ^ m) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B * (r₁⁻¹ * δ⁻¹) ^ m := by
        rw [div_eq_mul_inv, ← inv_pow, mul_pow, mul_left_comm]
    _ = B * (r₁ / (r₂ ^ 2 - r₁ ^ 2)) ^ m := by
        congr 2
        dsimp [δ]
        field_simp [hr₁.ne', hdiff_ne]
    _ ≤ B * ((r₂ - r₁)⁻¹) ^ m :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg hr₁.le (by nlinarith)) hratio m) hB0
    _ = B / (r₂ - r₁) ^ m := by
        rw [inv_pow, div_eq_mul_inv]

private theorem eventuallyEq_coordDeriv {n : ℕ} (i : Fin n)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : φ =ᶠ[𝓝 x] ψ) :
    TauCeti.coordDeriv i φ =ᶠ[𝓝 x] TauCeti.coordDeriv i ψ := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := h.exists_mem
  filter_upwards [interior_mem_nhds.mpr hU_nhds] with y hy
  have hy_eq : φ =ᶠ[𝓝 y] ψ :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hy) (interior_subset.trans hU_eq)
  rw [TauCeti.coordDeriv_def, TauCeti.coordDeriv_def, hy_eq.fderiv_eq]

private theorem eventuallyEq_iteratedPartialDeriv {n : ℕ} (α : Fin n → ℕ)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : φ =ᶠ[𝓝 x] ψ) :
    TauCeti.iteratedPartialDeriv α φ x = TauCeti.iteratedPartialDeriv α ψ x := by
  rw [TauCeti.iteratedPartialDeriv_def, TauCeti.iteratedPartialDeriv_def]
  have hfold : ∀ l : List (Fin n),
      l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) φ =ᶠ[𝓝 x]
        l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) ψ := by
    intro l
    induction l with
    | nil => exact h
    | cons i is ih =>
      rw [List.foldr_cons, List.foldr_cons]
      induction (α i) with
      | zero => exact ih
      | succ s ihs =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact eventuallyEq_coordDeriv i ihs
  exact (hfold (List.finRange n)).self_of_nhds

private theorem iteratedPartialDeriv_const_eq_zero {n : ℕ} {α : Fin n → ℕ}
    (hα : 1 ≤ ∑ i : Fin n, α i) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.iteratedPartialDeriv α (fun _ ↦ c) x = 0 := by
  have hex : ∃ i₀ : Fin n, 1 ≤ α i₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : Fin n, α i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hall i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  rw [TauCeti.iteratedPartialDeriv_def]
  have hfold : ∀ (l : List (Fin n)) (v : ℝ),
      (l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) (fun _ ↦ v) = fun _ ↦ v) ∨
      (l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) (fun _ ↦ v) = fun _ ↦ 0) := by
    intro l
    induction l with
    | nil => intro v; exact Or.inl rfl
    | cons i is ih =>
      intro v
      rw [List.foldr_cons]
      rcases ih v with h1 | h0
      · rw [h1]
        rcases eq_or_ne (α i) 0 with hzero | hnz
        · rw [hzero]; exact Or.inl rfl
        · rcases Nat.exists_eq_succ_of_ne_zero hnz with ⟨s, hs⟩
          rw [hs, Function.iterate_succ_apply]
          have h1step : TauCeti.coordDeriv i (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) = fun _ ↦ 0 :=
            funext (TauCeti.coordDeriv_const i v)
          rw [h1step]
          refine Or.inr ?_
          clear ih h1 hs hnz
          induction s with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk]
            exact funext (TauCeti.coordDeriv_const i 0)
      · rw [h0]
        refine Or.inr ?_
        clear ih h0
        induction (α i) with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk]
          exact funext (TauCeti.coordDeriv_const i 0)
  have hfold_zero : ∀ l : List (Fin n), i₀ ∈ l →
      l.foldr (fun i f ↦ (TauCeti.coordDeriv i)^[α i] f) (fun _ ↦ c) = fun _ ↦ 0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons i is ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl | hmem
      · rcases hfold is c with h1 | h0
        · rw [h1]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : α i₀ ≠ 0) with ⟨s, hs⟩
          rw [hs, Function.iterate_succ_apply]
          have h1step : TauCeti.coordDeriv i₀ (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = fun _ ↦ 0 :=
            funext (TauCeti.coordDeriv_const i₀ c)
          rw [h1step]
          clear ih h1 hs
          induction s with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk]
            exact funext (TauCeti.coordDeriv_const i₀ 0)
        · rw [h0]
          clear ih h0
          induction (α i₀) with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk]
            exact funext (TauCeti.coordDeriv_const i₀ 0)
      · rw [ih hmem]
        clear ih hmem
        induction (α i) with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk]
          exact funext (TauCeti.coordDeriv_const i 0)
  exact congrFun (hfold_zero (List.finRange n) (List.mem_finRange i₀)) x

private theorem radialCutoff_deriv_eq_zero_of_not_mem_shell {n m : ℕ} (hm : 1 ≤ m)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (α : TauCeti.MultiIndex n m)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁) :
    TauCeti.iteratedPartialDeriv α.1 (radialCutoff r₁ r₂) x = 0 := by
  have hα : 1 ≤ ∑ i : Fin n, α.1 i := by
    rw [α.2]
    exact hm
  simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_and_or,
    not_le, not_lt] at hx
  rcases hx with hgt | hlt
  · have hev : radialCutoff r₁ r₂ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | r₂ < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hgt] with z hz
      exact radialCutoff_eq_zero_of_le_norm hr₁ hr hz.le
    rw [eventuallyEq_iteratedPartialDeriv α.1 hev]
    exact iteratedPartialDeriv_const_eq_zero hα 0 x
  · have hev : radialCutoff r₁ r₂ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have hxball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁ :=
        Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hlt)
      filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with z hz
      exact radialCutoff_eq_one_of_mem_ball hr₁ hr hz
    rw [eventuallyEq_iteratedPartialDeriv α.1 hev]
    exact iteratedPartialDeriv_const_eq_zero hα 1 x

/-! ### 4. Proof of Lemma 3.1 -/

/-- **Lemma 3.1** (Kon'kov–Shishkov, `arXiv:2312.17326v1`, Section 3):
There exists a constant `C > 0` depending only on `A`, `m`, and `n` such that for any
Carathéodory coefficients `a` with linear growth bound `A`, any admissible nonlinearity `g`,
and any global weak solution `u` of `∑_{|α| = m} ∂^α a_α(x, u) ≥ g(|u|)` in `ℝⁿ`,
`C (r₂ - r₁)^m ∫_{B_{r₁}} g(|u|) dx ≤ ∫_{B_{r₂} \ B_{r₁}} |u| dx`
for all `0 < r₁ < r₂ ≤ 2 r₁`. -/
theorem lemma_3_1 {n m : ℕ} (hm : 1 ≤ m) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        (∀ α, IsCaratheodory (a α)) →
        HasLinearGrowthBound A a →
        ∀ {g : ℝ → ℝ}, AdmissibleNonlinearity g →
        ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        IsGlobalWeakSolution m a g u →
        ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ 2 * r₁ →
          C * (r₂ - r₁) ^ m * ballEnergy g u r₁ ≤
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \
              Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁, |u x| ∂volume := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, zero_lt_one, fun {a} _ha_meas _ha_bound {g} hg {u} hu r₁ r₂ hr₁ hr _ ↦ ?_⟩
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 0)) := volume
    have hemp : IsEmpty (TauCeti.MultiIndex 0 m) := ⟨fun α ↦ by
      have h0 := α.2
      simp at h0
      omega⟩
    let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 0))), ℝ) := radialTestFun hr₁ hr
    have hφ0 : ∀ x : EuclideanSpace ℝ (Fin 0), 0 ≤ φ x := radialCutoff_nonneg r₁ r₂
    have hweak : ∫ x, g |u x| * φ x ∂μ₀ ≤
        ∫ x, (∑ α : TauCeti.MultiIndex 0 m,
          (-1 : ℝ) ^ m * a α x (u x) * TauCeti.iteratedPartialDeriv α.1 φ x) ∂μ₀ :=
      hu.2.2 φ hφ0
    have hweak0 : ∫ x, g |u x| * φ x ∂μ₀ ≤ 0 := by
      refine hweak.trans_eq ?_
      simp
    have hlhs0 : ballEnergy g u r₁ ≤ 0 := by
      rw [ballEnergy_def, ← integral_indicator measurableSet_ball]
      have hint_g : IntegrableOn (fun x ↦ g |u x|)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r₁) μ₀ :=
        (hu.2.1.integrableOn_isCompact (isCompact_closedBall 0 r₁)).mono_set
          Metric.ball_subset_closedBall
      have hint_ind_g : Integrable
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r₁).indicator (fun x ↦ g |u x|)) μ₀ :=
        (integrable_indicator_iff measurableSet_ball).mpr hint_g
      have hint_ind_B₂ : Integrable
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) r₂).indicator (fun x ↦ g |u x|)) μ₀ :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (hu.2.1.integrableOn_isCompact (isCompact_closedBall 0 r₂))
      have hint_φ : Integrable (fun x ↦ g |u x| * φ x) μ₀ := by
        refine hint_ind_B₂.mono'
          (hu.2.1.aestronglyMeasurable.mul
            (radialCutoff_contDiff (n := 0) r₁ r₂).continuous.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg_abs (u x)),
          abs_of_nonneg (hφ0 x)]
        by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) r₂
        · rw [Set.indicator_of_mem hx]
          exact mul_le_of_le_one_right (hg.nonneg_abs (u x)) (radialCutoff_le_one r₁ r₂ x)
        · rw [Set.indicator_of_notMem hx]
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          change g |u x| * radialCutoff r₁ r₂ x ≤ 0
          rw [radialCutoff_eq_zero_of_le_norm hr₁ hr hx.le, mul_zero]
      refine (integral_mono hint_ind_g hint_φ fun x ↦ ?_).trans hweak0
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r₁
      · rw [Set.indicator_of_mem hx]
        change g |u x| ≤ g |u x| * radialCutoff r₁ r₂ x
        rw [radialCutoff_eq_one_of_mem_ball hr₁ hr hx, mul_one]
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (hg.nonneg_abs (u x)) (hφ0 x)
    have hrhs0 : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r₂ \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r₁, |u x| ∂μ₀ :=
      setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun _ _ ↦ abs_nonneg _
    have hmul0 : 1 * (r₂ - r₁) ^ m * ballEnergy g u r₁ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlhs0
    exact hmul0.trans hrhs0
  have : NeZero n := ⟨hn⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  obtain ⟨Bm, hBm_pos, hBm⟩ := exists_rescaledCutoff_uniform_bound n m
  let N : ℝ := (Fintype.card (TauCeti.MultiIndex n m) : ℝ) + 1
  have hN_pos : 0 < N := by
    have : (0 : ℝ) ≤ Fintype.card (TauCeti.MultiIndex n m) := Nat.cast_nonneg _
    linarith
  let K : ℝ := N * A * Bm
  have hK_pos : 0 < K := mul_pos (mul_pos hN_pos hA) hBm_pos
  refine ⟨K⁻¹, inv_pos.mpr hK_pos,
    fun {a} ha_meas ha_bound {g} hg {u} hu r₁ r₂ hr₁ hr hr₂ ↦ ?_⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := radialTestFun hr₁ hr
  have hφ_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ φ x := radialCutoff_nonneg r₁ r₂
  have hweak := hu.2.2 φ hφ_nonneg
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r₁
  let B₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r₂
  let S : Set (EuclideanSpace ℝ (Fin n)) := B₂ \ B₁
  have hS_meas : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hint_g_B₂ : IntegrableOn (fun x ↦ g |u x|) (Metric.closedBall 0 r₂) μ :=
    hu.2.1.integrableOn_isCompact (isCompact_closedBall 0 r₂)
  have hint_ind_B₂ : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂).indicator
      (fun x ↦ g |u x|)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr hint_g_B₂
  have hint_lhs : Integrable (fun x ↦ g |u x| * φ x) μ := by
    refine hint_ind_B₂.mono'
      (hu.2.1.aestronglyMeasurable.mul
        (radialCutoff_contDiff (n := n) r₁ r₂).continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg_abs (u x)),
      abs_of_nonneg (hφ_nonneg x)]
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂
    · rw [Set.indicator_of_mem hx]
      exact mul_le_of_le_one_right (hg.nonneg_abs (u x)) (radialCutoff_le_one r₁ r₂ x)
    · rw [Set.indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      change g |u x| * radialCutoff r₁ r₂ x ≤ 0
      rw [radialCutoff_eq_zero_of_le_norm hr₁ hr hx.le, mul_zero]
  have hint_g_B₁ : IntegrableOn (fun x ↦ g |u x|) B₁ μ :=
    hint_g_B₂.mono_set (Metric.ball_subset_ball hr.le |>.trans Metric.ball_subset_closedBall)
  have hint_ind_B₁ : Integrable (B₁.indicator (fun x ↦ g |u x|)) μ :=
    (integrable_indicator_iff measurableSet_ball).mpr hint_g_B₁
  have hlhs : ballEnergy g u r₁ ≤ ∫ x, g |u x| * φ x ∂μ := by
    rw [ballEnergy_def, ← integral_indicator measurableSet_ball]
    refine integral_mono hint_ind_B₁ hint_lhs fun x ↦ ?_
    by_cases hx : x ∈ B₁
    · rw [Set.indicator_of_mem hx]
      change g |u x| ≤ g |u x| * radialCutoff r₁ r₂ x
      rw [radialCutoff_eq_one_of_mem_ball hr₁ hr hx, mul_one]
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (hg.nonneg_abs (u x)) (hφ_nonneg x)
  let M : ℝ := K / (r₂ - r₁) ^ m
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ∑ α : TauCeti.MultiIndex n m,
      (-1 : ℝ) ^ m * a α x (u x) * TauCeti.iteratedPartialDeriv α.1 φ x
  have hF_meas : AEStronglyMeasurable F μ := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun α _ ↦ ?_
    exact (aestronglyMeasurable_const.mul
      ((ha_meas α).aestronglyMeasurable_comp hu.1.aestronglyMeasurable)).mul
      (TauCeti.contDiff_iteratedPartialDeriv α.1
        (radialCutoff_contDiff (n := n) r₁ r₂)).continuous.aestronglyMeasurable
  have hae_bound : ∀ᵐ x ∂μ,
      ∀ α : TauCeti.MultiIndex n m, ∀ ζ : ℝ, |a α x ζ| ≤ A * |ζ| :=
    ae_all_iff.mpr ha_bound.2
  have hae_not_sphere : ∀ᵐ x ∂μ,
      x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_sphere μ 0 r₂
  have hF_ae : ∀ᵐ x ∂μ, ‖F x‖ ≤ S.indicator (fun y ↦ M * |u y|) x := by
    filter_upwards [hae_bound, hae_not_sphere] with x hx_bound hx_sph
    rw [Real.norm_eq_abs]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      have hxB₂ : x ∈ B₂ := hxS.1
      have hsum : |F x| ≤
          ∑ α : TauCeti.MultiIndex n m, A * |u x| * (Bm / (r₂ - r₁) ^ m) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact mul_le_mul (hx_bound α (u x))
          (radialCutoff_deriv_bound hBm_pos.le hBm hr₁ hr hr₂ α hxB₂)
          (abs_nonneg _) (mul_nonneg ha_bound.1.le (abs_nonneg _))
      refine hsum.trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (TauCeti.MultiIndex n m) : ℝ) ≤ N :=
        le_add_of_nonneg_right zero_le_one
      have hfactor_nonneg : 0 ≤ A * |u x| * (Bm / (r₂ - r₁) ^ m) :=
        mul_nonneg (mul_nonneg ha_bound.1.le (abs_nonneg _))
          (div_nonneg hBm_pos.le (pow_nonneg (by linarith) m))
      calc (Fintype.card (TauCeti.MultiIndex n m) : ℝ) * (A * |u x| * (Bm / (r₂ - r₁) ^ m))
          ≤ N * (A * |u x| * (Bm / (r₂ - r₁) ^ m)) :=
            mul_le_mul_of_nonneg_right hcard hfactor_nonneg
        _ = M * |u x| := by
            dsimp [M, K]
            rw [mul_div_assoc', mul_div_assoc']
            ring
    · rw [Set.indicator_of_notMem hxS]
      have hx_not_closed : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ \ B₁ := by
        intro hmem
        apply hxS
        refine ⟨?_, hmem.2⟩
        have hle : ‖x‖ ≤ r₂ := by
          have h1 := hmem.1
          rwa [Metric.mem_closedBall, dist_zero_right] at h1
        have hne : ‖x‖ ≠ r₂ := by
          rwa [Metric.mem_sphere, dist_zero_right] at hx_sph
        exact Metric.mem_ball.mpr (by rw [dist_zero_right]; exact lt_of_le_of_ne hle hne)
      have hF0 : F x = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        change (-1 : ℝ) ^ m * a α x (u x) *
          TauCeti.iteratedPartialDeriv α.1 (radialCutoff r₁ r₂) x = 0
        rw [radialCutoff_deriv_eq_zero_of_not_mem_shell hm hr₁ hr α hx_not_closed, mul_zero]
      rw [hF0, abs_zero]
  have hint_u_closed : IntegrableOn (fun y ↦ M * |u y|) (Metric.closedBall 0 r₂) μ :=
    (hu.1.integrableOn_isCompact (isCompact_closedBall 0 r₂)).norm.const_mul M
  have hint_u_S : IntegrableOn (fun y ↦ M * |u y|) S μ :=
    hint_u_closed.mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
  have hint_ind_u_S : Integrable (S.indicator (fun y ↦ M * |u y|)) μ :=
    (integrable_indicator_iff hS_meas).mpr hint_u_S
  have hint_rhs : Integrable F μ :=
    hint_ind_u_S.mono' hF_meas hF_ae
  have hrhs : ∫ x, F x ∂μ ≤ M * ∫ x in S, |u x| ∂μ := by
    calc ∫ x, F x ∂μ ≤ ∫ x, S.indicator (fun y ↦ M * |u y|) x ∂μ := by
          refine integral_mono_ae hint_rhs hint_ind_u_S ?_
          filter_upwards [hF_ae] with x hx
          rw [Real.norm_eq_abs] at hx
          exact (le_abs_self (F x)).trans hx
      _ = ∫ x in S, M * |u x| ∂μ := integral_indicator hS_meas
      _ = M * ∫ x in S, |u x| ∂μ := integral_const_mul M _
  have hcomb : ballEnergy g u r₁ ≤ (K / (r₂ - r₁) ^ m) * ∫ x in S, |u x| ∂μ :=
    hlhs.trans (hweak.trans hrhs)
  have hr_pow_pos : 0 < (r₂ - r₁) ^ m := pow_pos (by linarith) m
  calc K⁻¹ * (r₂ - r₁) ^ m * ballEnergy g u r₁
      ≤ K⁻¹ * (r₂ - r₁) ^ m * ((K / (r₂ - r₁) ^ m) * ∫ x in S, |u x| ∂μ) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = ∫ x in S, |u x| ∂μ := by
        field_simp [hK_pos.ne', hr_pow_pos.ne']

end Papers.arxiv_2312_17326
