module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_11646.RoughPathDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Iterated Integrals, Lévy Area, Geometric Rough Paths, and Nonlinearity

Formalization of smooth step-two iterated integrals, uncentered Lévy area, continuous linear
inclusions across Hölder exponents, canonical smooth rough-path lifts, the geometric rough-path
closure $\mathscr{C}_g^\alpha$, and nonlinearity of the Euclidean rough-path space
$\mathscr{C}^\alpha([0, T], \mathbb{R}^d)$ from Section 2 (lines 151–166) of `arXiv:2304.11646`
(`main.tex`).

## Main declarations

- **Smooth iterated integrals and Lévy area**: `smoothIteratedIntegral`, `uncenteredLevyArea`,
  `uncenteredLevyArea_smoothIteratedIntegral`, `smoothIteratedIntegral_sub_sub_eq`,
  `smoothIteratedIntegral_add_transpose_eq`.
- **Hölder exponent inclusions, smooth lifts, and geometric closure**:
  `twoParamHolderWith_of_le_Icc`, `recastTwoParamHolderCLM`, `recastRoughPathCLM`,
  `memTwoParamHolder_smooth_fst`, `memTwoParamHolder_smooth_snd`, `smoothRoughPathLift`,
  `smoothRoughPathSet`, `closureSmoothRoughPathSet`,
  `closureSmoothRoughPathSet_subset_geometricHolderRoughPathSet`,
  `recastRoughPathCLM_mem_closureSmoothRoughPathSet`.
- **Nonlinearity of Euclidean rough-path spaces**:
  `exists_euclidHolderRoughPath_add_not_mem`.

## Source correspondence

- Rem. 2.5 (`\label{remark:Levy-area}`, lines 151–156): `uncenteredLevyArea`,
  `uncenteredLevyArea_smoothIteratedIntegral`.
- Def. 2.6 (lines 160–162): `smoothRoughPathLift`, `smoothRoughPathSet`,
  `closureSmoothRoughPathSet`,
  `closureSmoothRoughPathSet_subset_geometricHolderRoughPathSet`.
- Rem. 2.7 (lines 164–166): `exists_euclidHolderRoughPath_add_not_mem`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2304_11646

open RoughPath

/-! ### 1. Smooth iterated integrals, Lévy area, smooth rough-path lifts, and geometric closure -/

section SmoothLiftsAndLevyArea

/-- Smooth step-two iterated integral matrix of $f : \mathbb{R} \to \mathbb{R}^d$ over $[s, t]$,
with $(i, j)$-entry $\int_s^t (f_i(r) - f_i(s)) f_j'(r) \, \mathrm{d}r$. -/
noncomputable def smoothIteratedIntegral (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d))
    (s t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ r in s..t, (f r - f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r

theorem smoothIteratedIntegral_def (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    smoothIteratedIntegral d f s t =
      Matrix.of fun i j ↦ ∫ r in s..t, (f r - f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r := rfl

@[simp, grind =]
theorem smoothIteratedIntegral_apply (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d))
    (s t : ℝ) (i j : Fin d) :
    smoothIteratedIntegral d f s t i j =
      ∫ r in s..t, (f r - f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r := rfl

/-- The uncentered Lévy area $L^{i, j}(s, t)$ associated with a rough path $(X, \mathbb{X})$. -/
def uncenteredLevyArea {T : ℝ} (d : ℕ) (X : ℝ → EuclideanSpace ℝ (Fin d))
    (𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (s t : Set.Icc (0 : ℝ) T) : ℝ :=
  (𝕏 (s, t) i j + (X s).ofLp i * (X t - X s).ofLp j) -
    (𝕏 (s, t) j i + (X s).ofLp j * (X t - X s).ofLp i)

theorem uncenteredLevyArea_def {T : ℝ} (d : ℕ) (X : ℝ → EuclideanSpace ℝ (Fin d))
    (𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (s t : Set.Icc (0 : ℝ) T) :
    uncenteredLevyArea d X 𝕏 i j s t = (𝕏 (s, t) i j + (X s).ofLp i * (X t - X s).ofLp j) -
      (𝕏 (s, t) j i + (X s).ofLp j * (X t - X s).ofLp i) := rfl

@[simp, grind =]
theorem uncenteredLevyArea_apply {T : ℝ} (d : ℕ) (X : ℝ → EuclideanSpace ℝ (Fin d))
    (𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (s t : Set.Icc (0 : ℝ) T) :
    uncenteredLevyArea d X 𝕏 i j s t = (𝕏 (s, t) i j + (X s).ofLp i * (X t - X s).ofLp j) -
      (𝕏 (s, t) j i + (X s).ofLp j * (X t - X s).ofLp i) := rfl

private lemma contDiff_coord {d : ℕ} {n : WithTop ℕ∞} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ n f) (i : Fin d) : ContDiff ℝ n (fun u ↦ (f u).ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf

private lemma hasDerivAt_coord {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (i : Fin d) (r : ℝ) :
    HasDerivAt (fun u ↦ (f u).ofLp i) (deriv (fun u ↦ (f u).ofLp i) r) r :=
  ((contDiff_coord hf i).differentiable one_ne_zero r).hasDerivAt

private lemma deriv_coord_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (i : Fin d) (r : ℝ) :
    deriv (fun u ↦ (f u).ofLp i) r = (deriv f r).ofLp i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt r
    (hf.differentiable one_ne_zero r).hasDerivAt :
      HasDerivAt (fun u ↦ (f u).ofLp i) ((deriv f r).ofLp i) r).deriv

private lemma smoothIteratedIntegral_add_basepoint {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (s t : ℝ) (i j : Fin d) :
    smoothIteratedIntegral d f s t i j + (f s).ofLp i * (f t - f s).ofLp j =
      ∫ r in s..t, (f r).ofLp i * deriv (fun u ↦ (f u).ofLp j) r := by
  have hdfj := (contDiff_coord hf j).continuous_deriv_one
  have hint1 : IntervalIntegrable
      (fun r ↦ (f r - f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r) MeasureTheory.volume s t :=
    (((contDiff_coord hf i).continuous.sub continuous_const).mul hdfj).intervalIntegrable s t
  have hint2 : IntervalIntegrable
      (fun r ↦ (f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r) MeasureTheory.volume s t :=
    (continuous_const.mul hdfj).intervalIntegrable s t
  have hconst : (f s).ofLp i * (f t - f s).ofLp j =
      ∫ r in s..t, (f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_coord hf j r) (hdfj.intervalIntegrable s t), PiLp.sub_apply]
  rw [smoothIteratedIntegral_apply, hconst, ← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun r _ ↦ by rw [PiLp.sub_apply]; ring

/-- For any $C^1$ path $f$, the uncentered Lévy area of its smooth iterated integral equals
$\int_s^t f^i(r)(f^j)'(r)\,\mathrm{d}r - \int_s^t f^j(r)(f^i)'(r)\,\mathrm{d}r$. -/
theorem uncenteredLevyArea_smoothIteratedIntegral {T : ℝ} {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) (i j : Fin d)
    (s t : Set.Icc (0 : ℝ) T) :
    uncenteredLevyArea d f (fun st ↦ smoothIteratedIntegral d f st.1 st.2) i j s t =
      (∫ r in (s : ℝ)..(t : ℝ), (f r).ofLp i * deriv (fun u ↦ (f u).ofLp j) r) -
        (∫ r in (s : ℝ)..(t : ℝ), (f r).ofLp j * deriv (fun u ↦ (f u).ofLp i) r) := by
  rw [uncenteredLevyArea_apply, smoothIteratedIntegral_add_basepoint hf s t i j,
    smoothIteratedIntegral_add_basepoint hf s t j i]

/-- Chen's relation for the smooth iterated integral of a $C^1$ path $f$. -/
theorem smoothIteratedIntegral_sub_sub_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (s u t : ℝ) :
    smoothIteratedIntegral d f s t - smoothIteratedIntegral d f s u -
        smoothIteratedIntegral d f u t = euclidOuterProdCLM d (f u - f s) (f t - f u) := by
  ext i j
  have hcont : Continuous (fun r ↦ (f r).ofLp i * deriv (fun v ↦ (f v).ofLp j) r) :=
    (contDiff_coord hf i).continuous.mul (contDiff_coord hf j).continuous_deriv_one
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) s u)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) u t)
  have hst := smoothIteratedIntegral_add_basepoint hf s t i j
  have hsu := smoothIteratedIntegral_add_basepoint hf s u i j
  have hut := smoothIteratedIntegral_add_basepoint hf u t i j
  simp only [Matrix.sub_apply, euclidOuterProdCLM_apply, PiLp.sub_apply] at hst hsu hut ⊢
  linarith [hadj]

/-- Step-two shuffle identity for the smooth iterated integral of a $C^1$ path $f$. -/
theorem smoothIteratedIntegral_add_transpose_eq {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (s t : ℝ) :
    smoothIteratedIntegral d f s t + euclidTransposeCLM d (smoothIteratedIntegral d f s t) =
      euclidOuterProdCLM d (f t - f s) (f t - f s) := by
  ext i j
  simp only [Matrix.add_apply, euclidTransposeCLM_apply, Matrix.transpose_apply,
    smoothIteratedIntegral_apply, euclidOuterProdCLM_apply]
  have hint1 : IntervalIntegrable
      (fun r ↦ (f r - f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r) MeasureTheory.volume s t :=
    (((contDiff_coord hf i).continuous.sub continuous_const).mul
      (contDiff_coord hf j).continuous_deriv_one).intervalIntegrable s t
  have hint2 : IntervalIntegrable
      (fun r ↦ (f r - f s).ofLp j * deriv (fun u ↦ (f u).ofLp i) r) MeasureTheory.volume s t :=
    (((contDiff_coord hf j).continuous.sub continuous_const).mul
      (contDiff_coord hf i).continuous_deriv_one).intervalIntegrable s t
  rw [← intervalIntegral.integral_add hint1 hint2]
  let g : ℝ → ℝ := fun r ↦ ((f r).ofLp i - (f s).ofLp i) * ((f r).ofLp j - (f s).ofLp j)
  have hg_deriv : ∀ r ∈ Set.uIcc s t, HasDerivAt g
      ((f r - f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r +
        (f r - f s).ofLp j * deriv (fun u ↦ (f u).ofLp i) r) r := fun r _ ↦ by
    convert ((hasDerivAt_coord hf i r).sub_const ((f s).ofLp i)).mul
      ((hasDerivAt_coord hf j r).sub_const ((f s).ofLp j)) using 1
    simp only [PiLp.sub_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hint1.add hint2)]; simp [g]

private lemma dist_le_on_Icc {T : ℝ} (s t : Set.Icc (0 : ℝ) T) : dist s t ≤ T := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [s.2.1, s.2.2, t.2.1, t.2.2], by linarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩

/-- Monotonicity of `RoughPath.TwoParamHolderWith` across exponents $\gamma \le \delta$ on
$[0, T]$. -/
theorem twoParamHolderWith_of_le_Icc {T : ℝ} (hT : 0 ≤ T) {γ δ C : ℝ≥0} (hγδ : γ ≤ δ)
    {E : Type*} [SeminormedAddCommGroup E] {A : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → E}
    (hA : TwoParamHolderWith C δ A) :
    TwoParamHolderWith (C * (Real.toNNReal T) ^ ((δ : ℝ) - (γ : ℝ))) γ A := by
  rw [twoParamHolderWith_iff] at hA ⊢
  intro s t
  have hsub : 0 ≤ (δ : ℝ) - (γ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hγδ)
  by_cases hd : dist s t = 0
  · rcases eq_zero_or_pos δ with rfl | hδ_pos
    · have hγ0 : γ = 0 := nonpos_iff_eq_zero.mp hγδ
      subst hγ0; simpa [hd] using hA s t
    · exact ((by simpa [hd, Real.zero_rpow (NNReal.coe_ne_zero.mpr hδ_pos.ne')] using hA s t :
        ‖A (s, t)‖ ≤ 0)).trans (by positivity)
  · have hd_pos : 0 < dist s t := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    calc
      ‖A (s, t)‖ ≤ (C : ℝ) * dist s t ^ (δ : ℝ) := hA s t
      _ = (C : ℝ) * (dist s t ^ ((δ : ℝ) - (γ : ℝ)) * dist s t ^ (γ : ℝ)) := by
        rw [← Real.rpow_add hd_pos, sub_add_cancel]
      _ ≤ (C : ℝ) * (T ^ ((δ : ℝ) - (γ : ℝ)) * dist s t ^ (γ : ℝ)) := by
        gcongr; exact dist_le_on_Icc s t
      _ = ((C * (Real.toNNReal T) ^ ((δ : ℝ) - (γ : ℝ)) : ℝ≥0) : ℝ) * dist s t ^ (γ : ℝ) := by
        rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal T hT]; ring

/-- Continuous linear inclusion $\mathcal{C}_2^\delta([0, T], E) \toL[\mathbb{R}]
\mathcal{C}_2^\gamma([0, T], E)$ across exponents $\gamma \le \delta$ on $[0, T]$. -/
noncomputable def recastTwoParamHolderCLM {T : ℝ} (hT : 0 ≤ T) {γ δ : ℝ≥0} (hγδ : γ ≤ δ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TwoParamHolderSpace δ (Set.Icc (0 : ℝ) T) E →L[ℝ]
      TwoParamHolderSpace γ (Set.Icc (0 : ℝ) T) E :=
  LinearMap.mkContinuous
    ({ toFun := fun A : TwoParamHolderSpace δ (Set.Icc (0 : ℝ) T) E ↦
         TwoParamHolderSpace.ofMem A
           (twoParamHolderWith_of_le_Icc hT hγδ A.twoParamHolderWith).memTwoParamHolder
       map_add' := fun _ _ ↦ by ext; rfl
       map_smul' := fun _ _ ↦ by ext; rfl } :
      TwoParamHolderSpace δ (Set.Icc (0 : ℝ) T) E →ₗ[ℝ]
        TwoParamHolderSpace γ (Set.Icc (0 : ℝ) T) E)
    (T ^ ((δ : ℝ) - (γ : ℝ))) fun A ↦ by
      have hbound := TwoParamHolderSpace.norm_le_of_twoParamHolderWith
        (A := TwoParamHolderSpace.ofMem A
          (twoParamHolderWith_of_le_Icc hT hγδ A.twoParamHolderWith).memTwoParamHolder)
        (twoParamHolderWith_of_le_Icc hT hγδ A.twoParamHolderWith)
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, NNReal.coe_mul, NNReal.coe_rpow,
        Real.coe_toNNReal T hT, ← TwoParamHolderSpace.norm_def, mul_comm] using hbound

@[simp, grind =]
theorem recastTwoParamHolderCLM_apply {T : ℝ} (hT : 0 ≤ T) {γ δ : ℝ≥0} (hγδ : γ ≤ δ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : TwoParamHolderSpace δ (Set.Icc (0 : ℝ) T) E)
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) :
    recastTwoParamHolderCLM hT hγδ E A st = A st := rfl

/-- Continuous linear inclusion of ambient rough-path Banach products across exponents
$\alpha \le \beta$ on $[0, T]$. -/
noncomputable def recastRoughPathCLM (d : ℕ) {T : ℝ} (hT : 0 ≤ T) {α β : ℝ≥0} (hαβ : α ≤ β) :
    (TwoParamHolderSpace β (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
        TwoParamHolderSpace (2 * β) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)) →L[ℝ]
      (TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
        TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)) :=
  (recastTwoParamHolderCLM hT hαβ (EuclideanSpace ℝ (Fin d))).prodMap
    (recastTwoParamHolderCLM hT (mul_le_mul_of_nonneg_left hαβ zero_le_two)
      (Matrix (Fin d) (Fin d) ℝ))

theorem recastRoughPathCLM_def (d : ℕ) {T : ℝ} (hT : 0 ≤ T) {α β : ℝ≥0} (hαβ : α ≤ β) :
    recastRoughPathCLM d hT hαβ =
      (recastTwoParamHolderCLM hT hαβ (EuclideanSpace ℝ (Fin d))).prodMap
        (recastTwoParamHolderCLM hT (mul_le_mul_of_nonneg_left hαβ zero_le_two)
          (Matrix (Fin d) (Fin d) ℝ)) := rfl

@[simp, grind =]
theorem fst_recastRoughPathCLM_apply (d : ℕ) {T : ℝ} (hT : 0 ≤ T) {α β : ℝ≥0} (hαβ : α ≤ β)
    (Z : TwoParamHolderSpace β (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * β) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ))
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) :
    (recastRoughPathCLM d hT hαβ Z).1 st = Z.1 st := rfl

@[simp, grind =]
theorem snd_recastRoughPathCLM_apply (d : ℕ) {T : ℝ} (hT : 0 ≤ T) {α β : ℝ≥0} (hαβ : α ≤ β)
    (Z : TwoParamHolderSpace β (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * β) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ))
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) :
    (recastRoughPathCLM d hT hαβ Z).2 st = Z.2 st := rfl

/-- First-level chordal increments of a $C^1$ path belong to `RoughPath.MemTwoParamHolder α` for
$T \ge 0$ and $\alpha \le 1$. -/
theorem memTwoParamHolder_smooth_fst {d : ℕ} {α : ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hα : (α : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) :
    MemTwoParamHolder α
      (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ f st.2 - f st.1) := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    hf.continuous_deriv_one.nnNorm.continuousOn
  have hderiv_le : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖deriv f r‖ ≤ (L : ℝ) := fun r hr ↦
    NNReal.coe_le_coe.mpr (hL ⟨r, hr, rfl⟩)
  have hlip : TwoParamHolderWith L 1
      (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ f st.2 - f st.1) :=
    twoParamHolderWith_iff.mpr fun s t ↦ by
      simpa only [NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        abs_sub_comm] using (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
          (fun x _ ↦ hf.differentiable one_ne_zero x) hderiv_le s.2 t.2
  exact (twoParamHolderWith_of_le_Icc hT (NNReal.coe_le_coe.mp (by simpa using hα))
    hlip).memTwoParamHolder

/-- Smooth step-two iterated integrals of a $C^1$ path belong to
`RoughPath.MemTwoParamHolder (2 * α)` for $T \ge 0$ and $\alpha \le 1$. -/
theorem memTwoParamHolder_smooth_snd {d : ℕ} {α : ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hα : (α : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) :
    MemTwoParamHolder (2 * α)
      (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦
        smoothIteratedIntegral d f st.1 st.2) := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    hf.continuous_deriv_one.nnNorm.continuousOn
  have hderiv_le : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖deriv f r‖ ≤ (L : ℝ) := fun r hr ↦
    NNReal.coe_le_coe.mpr (hL ⟨r, hr, rfl⟩)
  have h2 : TwoParamHolderWith (L ^ 2) 2
      (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦
        smoothIteratedIntegral d f st.1 st.2) := by
    rw [twoParamHolderWith_iff]
    intro s t
    have hnonneg : 0 ≤ ((L ^ 2 : ℝ≥0) : ℝ) * dist s t ^ ((2 : ℝ≥0) : ℝ) := by positivity
    refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg hnonneg).mpr fun j ↦ ?_
    rw [smoothIteratedIntegral_apply]
    have hsub_uIcc := (convex_Icc (0 : ℝ) T).ordConnected.uIcc_subset s.2 t.2
    have hint_bound : ∀ r ∈ Set.uIoc (s : ℝ) (t : ℝ),
        ‖(f r - f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r‖ ≤
          (L : ℝ) ^ 2 * |(t : ℝ) - (s : ℝ)| := fun r hr ↦ by
      have hr_uIcc := Set.uIoc_subset_uIcc hr
      have hr_Icc := hsub_uIcc hr_uIcc
      have hrs_le : |r - (s : ℝ)| ≤ |(t : ℝ) - (s : ℝ)| := by
        rcases Set.mem_uIcc.mp hr_uIcc with ⟨_, _⟩ | ⟨_, _⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hmvt := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ hf.differentiable one_ne_zero x) hderiv_le s.2 hr_Icc
      rw [Real.norm_eq_abs] at hmvt
      have hfi_le := (PiLp.norm_apply_le (f r - f s) i).trans
        (hmvt.trans (mul_le_mul_of_nonneg_left hrs_le L.coe_nonneg))
      have hdj_le : |deriv (fun u ↦ (f u).ofLp j) r| ≤ (L : ℝ) :=
        deriv_coord_eq hf j r ▸ (PiLp.norm_apply_le (deriv f r) j).trans (hderiv_le r hr_Icc)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hfi_le hdj_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hint_bound).trans_eq (by
      rw [NNReal.coe_pow, NNReal.coe_ofNat, Real.rpow_ofNat, Subtype.dist_eq, Real.dist_eq,
        abs_sub_comm]; ring)
  exact (twoParamHolderWith_of_le_Icc hT
    (NNReal.coe_le_coe.mp (by push_cast; linarith) : 2 * α ≤ 2) h2).memTwoParamHolder

/-- Canonical rough-path lift $\iota(f)$ of a $C^1$ path $f : \mathbb{R} \to \mathbb{R}^d$. -/
noncomputable def smoothRoughPathLift (d : ℕ) (α : ℝ≥0) (T : ℝ) (hT : 0 ≤ T)
    (hα : (α : ℝ) ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 1 f) :
    TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ) :=
  (TwoParamHolderSpace.ofMem (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ f st.2 - f st.1)
      (memTwoParamHolder_smooth_fst hT hα hf),
    TwoParamHolderSpace.ofMem
      (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ smoothIteratedIntegral d f st.1 st.2)
      (memTwoParamHolder_smooth_snd hT hα hf))

theorem smoothRoughPathLift_def (d : ℕ) (α : ℝ≥0) (T : ℝ) (hT : 0 ≤ T)
    (hα : (α : ℝ) ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 1 f) :
    smoothRoughPathLift d α T hT hα f hf =
      (TwoParamHolderSpace.ofMem (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ f st.2 - f st.1)
          (memTwoParamHolder_smooth_fst hT hα hf),
        TwoParamHolderSpace.ofMem
          (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ smoothIteratedIntegral d f st.1 st.2)
          (memTwoParamHolder_smooth_snd hT hα hf)) := rfl

@[simp, grind =]
theorem fst_smoothRoughPathLift_apply (d : ℕ) (α : ℝ≥0) (T : ℝ) (hT : 0 ≤ T)
    (hα : (α : ℝ) ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 1 f)
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) :
    (smoothRoughPathLift d α T hT hα f hf).1 st = f st.2 - f st.1 := rfl

@[simp, grind =]
theorem snd_smoothRoughPathLift_apply (d : ℕ) (α : ℝ≥0) (T : ℝ) (hT : 0 ≤ T)
    (hα : (α : ℝ) ≤ 1) (f : ℝ → EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 1 f)
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) :
    (smoothRoughPathLift d α T hT hα f hf).2 st = smoothIteratedIntegral d f st.1 st.2 := rfl

/-- The set $\mathring{\mathscr{C}}_g^\alpha$ of smooth rough-path lifts of $C^\infty$ paths. -/
def smoothRoughPathSet (d : ℕ) (α : ℝ≥0) (T : ℝ) :
    Set (TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)) :=
  {Z | ∃ f : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ s t : Set.Icc (0 : ℝ) T, Z.1 (s, t) = f t - f s) ∧
    (∀ s t : Set.Icc (0 : ℝ) T, Z.2 (s, t) = smoothIteratedIntegral d f s t)}

theorem smoothRoughPathSet_def (d : ℕ) (α : ℝ≥0) (T : ℝ) :
    smoothRoughPathSet d α T = {Z | ∃ f : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ s t : Set.Icc (0 : ℝ) T, Z.1 (s, t) = f t - f s) ∧
      (∀ s t : Set.Icc (0 : ℝ) T, Z.2 (s, t) = smoothIteratedIntegral d f s t)} := rfl

@[simp, grind =]
theorem mem_smoothRoughPathSet_iff {d : ℕ} {α : ℝ≥0} {T : ℝ}
    {Z : TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)} :
    Z ∈ smoothRoughPathSet d α T ↔ ∃ f : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ s t : Set.Icc (0 : ℝ) T, Z.1 (s, t) = f t - f s) ∧
      (∀ s t : Set.Icc (0 : ℝ) T, Z.2 (s, t) = smoothIteratedIntegral d f s t) := Iff.rfl

/-- The geometric rough-path space $\mathscr{C}_g^\alpha$, defined as the rough-topology closure of
`smoothRoughPathSet`. -/
noncomputable def closureSmoothRoughPathSet (d : ℕ) (α : ℝ≥0) (T : ℝ) :
    Set (TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)) :=
  closure (smoothRoughPathSet d α T)

theorem closureSmoothRoughPathSet_def (d : ℕ) (α : ℝ≥0) (T : ℝ) :
    closureSmoothRoughPathSet d α T = closure (smoothRoughPathSet d α T) := rfl

@[simp, grind =]
theorem mem_closureSmoothRoughPathSet_iff {d : ℕ} {α : ℝ≥0} {T : ℝ}
    {Z : TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)} :
    Z ∈ closureSmoothRoughPathSet d α T ↔ Z ∈ closure (smoothRoughPathSet d α T) := Iff.rfl

/-- Every $C^\infty$ path's `smoothRoughPathLift` belongs to `smoothRoughPathSet d α T`. -/
theorem smoothRoughPathLift_mem_smoothRoughPathSet (d : ℕ) {α : ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hα : (α : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    smoothRoughPathLift d α T hT hα f (hf.of_le (by simp)) ∈ smoothRoughPathSet d α T :=
  ⟨f, hf, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every smooth rough-path lift satisfies Chen's relation and the shuffle identity, hence belongs
to `RoughPath.geometricHolderRoughPathSet`. -/
theorem smoothRoughPathSet_subset_geometricHolderRoughPathSet (d : ℕ) (α : ℝ≥0) (T : ℝ) :
    smoothRoughPathSet d α T ⊆
      geometricHolderRoughPathSet (euclidOuterProdCLM d) (euclidTransposeCLM d) α
        (Set.Icc (0 : ℝ) T) := by
  rintro Z ⟨f, hf, hfst, hsnd⟩
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  refine mem_geometricHolderRoughPathSet_iff.mpr ⟨isChenMultiplicative_iff.mpr fun s u t ↦ ?_,
    fun s t ↦ ?_⟩
  · ext1
    · simp only [fst_chenMul, hfst]; abel
    · simp only [snd_chenMul, hsnd, hfst]
      change smoothIteratedIntegral d f s t = smoothIteratedIntegral d f s u +
        smoothIteratedIntegral d f u t + euclidOuterProdCLM d (f u - f s) (f t - f u)
      rw [← smoothIteratedIntegral_sub_sub_eq hf1 s u t]; abel
  · refine isGeometricStepTwo_iff.mpr ?_
    simp only [hsnd, hfst, ContinuousLinearMap.coe_coe]
    exact smoothIteratedIntegral_add_transpose_eq hf1 s t

/-- The closure $\mathscr{C}_g^\alpha$ of smooth rough paths is contained in
`RoughPath.geometricHolderRoughPathSet`. -/
theorem closureSmoothRoughPathSet_subset_geometricHolderRoughPathSet (d : ℕ) (α : ℝ≥0) (T : ℝ) :
    closureSmoothRoughPathSet d α T ⊆
      geometricHolderRoughPathSet (euclidOuterProdCLM d) (euclidTransposeCLM d) α
        (Set.Icc (0 : ℝ) T) :=
  closure_minimal (smoothRoughPathSet_subset_geometricHolderRoughPathSet d α T)
    (isClosed_geometricHolderRoughPathSet (euclidOuterProdCLM d) (euclidTransposeCLM d) α
      (Set.Icc (0 : ℝ) T))

/-- Inclusion across Hölder exponents $\alpha \le \beta$ preserves `smoothRoughPathSet`. -/
theorem recastRoughPathCLM_mem_smoothRoughPathSet (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {α β : ℝ≥0} (hαβ : α ≤ β)
    {Z : TwoParamHolderSpace β (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * β) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)}
    (hZ : Z ∈ smoothRoughPathSet d β T) :
    recastRoughPathCLM d hT hαβ Z ∈ smoothRoughPathSet d α T :=
  let ⟨f, hf, hfst, hsnd⟩ := hZ; ⟨f, hf, hfst, hsnd⟩

/-- Inclusion across Hölder exponents $\alpha \le \beta$ maps $\mathscr{C}_g^\beta$ into
$\mathscr{C}_g^\alpha$. -/
theorem recastRoughPathCLM_mem_closureSmoothRoughPathSet (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {α β : ℝ≥0} (hαβ : α ≤ β)
    {Z : TwoParamHolderSpace β (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * β) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)}
    (hZ : Z ∈ closureSmoothRoughPathSet d β T) :
    recastRoughPathCLM d hT hαβ Z ∈ closureSmoothRoughPathSet d α T :=
  closure_mono (Set.image_subset_iff.mpr fun _ hW ↦
    Set.mem_preimage.mpr (recastRoughPathCLM_mem_smoothRoughPathSet d hT hαβ hW))
    (image_closure_subset_closure_image (recastRoughPathCLM d hT hαβ).continuous
      (Set.mem_image_of_mem _ hZ))

end SmoothLiftsAndLevyArea

/-! ### 2. Nonlinearity of Euclidean rough-path spaces -/

section EuclidNonlinearity

private lemma abs_rpow_sub_rpow_le {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |b ^ (α : ℝ) - a ^ (α : ℝ)| ≤ |b - a| ^ (α : ℝ) := by
  rcases le_total a b with hab | hba
  · have hconc := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) α.coe_nonneg hα
    rw [add_sub_cancel] at hconc
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab α.coe_nonneg)),
      abs_of_nonneg (sub_nonneg.mpr hab)]; linarith
  · have hconc := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hba) α.coe_nonneg hα
    rw [add_sub_cancel] at hconc
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba α.coe_nonneg)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]; linarith

private noncomputable def rpowRayRoughPath {d : ℕ} {α : ℝ≥0} {T : ℝ}
    (hα : (α : ℝ) ≤ 1) (w : EuclideanSpace ℝ (Fin d)) :
    HolderRoughPath (euclidOuterProdCLM d) α (Set.Icc (0 : ℝ) T) :=
  ⟨(TwoParamHolderSpace.ofHolderWith ‖w‖₊
      (fun st ↦ ((st.2 : ℝ) ^ (α : ℝ) - (st.1 : ℝ) ^ (α : ℝ)) • w)
      (twoParamHolderWith_iff.mpr fun s t ↦ by
        dsimp only
        have hstep : |(t : ℝ) ^ (α : ℝ) - (s : ℝ) ^ (α : ℝ)| ≤ dist s t ^ (α : ℝ) := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm (s : ℝ) (t : ℝ)]
          exact abs_rpow_sub_rpow_le hα s.2.1 t.2.1
        rw [norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm]
        exact mul_le_mul_of_nonneg_left hstep (norm_nonneg w)),
    TwoParamHolderSpace.ofHolderWith ‖euclidOuterProdCLM d w w‖₊
      (fun st ↦ ((1 / 2 : ℝ) * ((st.2 : ℝ) ^ (α : ℝ) - (st.1 : ℝ) ^ (α : ℝ)) ^ 2) •
        euclidOuterProdCLM d w w)
      (twoParamHolderWith_iff.mpr fun s t ↦ by
        dsimp only
        have hstep : |(t : ℝ) ^ (α : ℝ) - (s : ℝ) ^ (α : ℝ)| ≤ dist s t ^ (α : ℝ) := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm (s : ℝ) (t : ℝ)]
          exact abs_rpow_sub_rpow_le hα s.2.1 t.2.1
        have hsq : ((t : ℝ) ^ (α : ℝ) - (s : ℝ) ^ (α : ℝ)) ^ 2 ≤
            dist s t ^ ((2 * α : ℝ≥0) : ℝ) :=
          ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hstep 2)).trans_eq (by
            rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul dist_nonneg,
              NNReal.coe_mul, NNReal.coe_ofNat, mul_comm])
        have hhalf : |(1 / 2 : ℝ) * ((t : ℝ) ^ (α : ℝ) - (s : ℝ) ^ (α : ℝ)) ^ 2| ≤
            dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          linarith [Real.rpow_nonneg (dist_nonneg (x := s) (y := t)) ((2 * α : ℝ≥0) : ℝ)]
        rw [norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm]
        exact mul_le_mul_of_nonneg_left hhalf (norm_nonneg _))),
    isChenMultiplicative_iff.mpr fun s u t ↦ by
      ext1
      · refine PiLp.ext fun i ↦ ?_
        simp only [fst_chenMul, TwoParamHolderSpace.ofHolderWith_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [snd_chenMul, TwoParamHolderSpace.ofHolderWith_apply]
        change ((1 / 2 : ℝ) * ((t : ℝ) ^ (α : ℝ) - (s : ℝ) ^ (α : ℝ)) ^ 2) •
            euclidOuterProdCLM d w w =
          ((1 / 2 : ℝ) * ((u : ℝ) ^ (α : ℝ) - (s : ℝ) ^ (α : ℝ)) ^ 2) •
              euclidOuterProdCLM d w w +
            ((1 / 2 : ℝ) * ((t : ℝ) ^ (α : ℝ) - (u : ℝ) ^ (α : ℝ)) ^ 2) •
              euclidOuterProdCLM d w w +
            euclidOuterProdCLM d (((u : ℝ) ^ (α : ℝ) - (s : ℝ) ^ (α : ℝ)) • w)
              (((t : ℝ) ^ (α : ℝ) - (u : ℝ) ^ (α : ℝ)) • w)
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, euclidOuterProdCLM_apply, PiLp.smul_apply,
          smul_eq_mul]; ring⟩

/-- Nonlinearity of $\mathscr{C}^\alpha([0, T], \mathbb{R}^d)$: whenever $d \ge 2$, $T > 0$, and
$0 < \alpha \le 1$, there exist two $\alpha$-Hölder rough paths whose sum leaves
`RoughPath.holderRoughPathSet`. -/
theorem exists_euclidHolderRoughPath_add_not_mem {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : (α : ℝ) ≤ 1) :
    ∃ X Y : HolderRoughPath (euclidOuterProdCLM d) α (Set.Icc (0 : ℝ) T),
      X.1 + Y.1 ∉ holderRoughPathSet (euclidOuterProdCLM d) α (Set.Icc (0 : ℝ) T) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by injection h with h'; omega
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  let X := rpowRayRoughPath hα1 (T := T) e₀
  let Y := rpowRayRoughPath hα1 (T := T) e₁
  refine ⟨X, Y, fun hmem ↦ ?_⟩
  let s₀ : Set.Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let u₀ : Set.Icc (0 : ℝ) T := ⟨T / 2, ⟨by linarith, by linarith⟩⟩
  let t₀ : Set.Icc (0 : ℝ) T := ⟨T, ⟨hT.le, le_rfl⟩⟩
  have hsnd_mat : (X.1.2 + Y.1.2) (s₀, t₀) = (X.1.2 + Y.1.2) (s₀, u₀) +
      (X.1.2 + Y.1.2) (u₀, t₀) + euclidOuterProdCLM d ((X.1.1 + Y.1.1) (s₀, u₀))
        ((X.1.1 + Y.1.1) (u₀, t₀)) := (mem_holderRoughPathSet_iff.mp hmem).snd_eq s₀ u₀ t₀
  have hsnd := congrFun (congrFun hsnd_mat i₀) i₁
  have he₀₀ : e₀.ofLp i₀ = 1 := by simp [e₀]
  have he₀₁ : e₀.ofLp i₁ = 0 := by simp [e₀, hi₀₁.symm]
  have he₁₀ : e₁.ofLp i₀ = 0 := by simp [e₁, hi₀₁]
  have he₁₁ : e₁.ofLp i₁ = 1 := by simp [e₁]
  simp only [TwoParamHolderSpace.add_apply, X, Y, rpowRayRoughPath,
    TwoParamHolderSpace.ofHolderWith_apply, Matrix.add_apply, Matrix.smul_apply,
    euclidOuterProdCLM_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀₀, he₀₁, he₁₀, he₁₁,
    mul_zero, add_zero, zero_add, mul_one] at hsnd
  have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα0
  have hc1 : 0 < (u₀ : ℝ) ^ (α : ℝ) - (s₀ : ℝ) ^ (α : ℝ) := by
    change 0 < (T / 2) ^ (α : ℝ) - (0 : ℝ) ^ (α : ℝ)
    rw [Real.zero_rpow hα_pos.ne', sub_zero]; exact Real.rpow_pos_of_pos (half_pos hT) _
  have hc2 : 0 < (t₀ : ℝ) ^ (α : ℝ) - (u₀ : ℝ) ^ (α : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_rpow (half_pos hT).le (half_lt_self hT) hα_pos)
  nlinarith [mul_pos hc1 hc2]

end EuclidNonlinearity

end Papers.arxiv_2304_11646
