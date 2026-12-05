module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Adaptive choice of near-optimal expansion points for interpolation-based
   structure-preserving model reduction", arXiv:2305.10806, https://arxiv.org/abs/2305.10806,
   DOI: https://doi.org/10.1007/s10444-024-10166-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10806.StructuredProjection
public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Structured Dynamical Models, Reflection Principle, and Error Metrics

Formalization of Sections 1, 2.1, 2.2, and 4 of Aumann & Werner (`arXiv:2305.10806`):

1. **Reflection principle (`main.tex:736`)**: `HasReflectionPrincipleOn` and
   `HasReflectionPrinciple`, closure under `structuredTransfer`, and preservation under
   Petrov–Galerkin projection by real matrices.
2. **First-order descriptor model (`eqn:fosys`, Section 4.1 ISS)**: `firstOrderK`, equivalence
   with `pencilTransfer`, `freqAffineMatrix` form, projection preservation, complex analyticity,
   real-matrix reflection, and Erratum 1 (`erratum_firstOrderK_mismatch`, `main.tex:375-379`).
3. **Second-order dynamical model (`eqn:sotf`, `main.tex:551-554`)**: `secondOrderK`,
   `secondOrderC`, `secondOrderTransfer`, frequency-affine decompositions, projection
   preservation, complex analyticity, and real-matrix reflection.
4. **Time-delay system model (`eqn:tdtf`, Section 4.2 Heated Rod)**: `timeDelayK`,
   `timeDelayTransfer`, frequency-affine form, delay-preserving projection, complex analyticity,
   real reflection, and a nontrivial `Fin 2` witness with `τ = 1`.
5. **Viscoelastic beam fractional model (Section 4.3, `main.tex:1572-1575`)**:
   `viscoelasticCoeff`, `viscoelasticK`, `viscoelasticTransfer`, frequency-affine form,
   projection preservation, slit-plane complex analyticity, and slit-plane reflection.
6. **Radio frequency gun square-root model (Section 4.4, `main.tex:1673-1675`)**: `rfGunSqrt`,
   `rfGunK`, `rfGunTransfer`, frequency-affine form, projection preservation, slit-plane complex
   analyticity, and imaginary-axis reality and reflection.
7. **Frequency-domain error metrics (Section 4, `main.tex:1360-1376`)**: `pointwiseRelErr`,
   `localLInfRelErr`, nonnegativity, vanishing at interpolation points, and guarded upper bounds.

## Main declarations

* `Papers.arxiv_2305_10806.HasReflectionPrincipleOn`,
  `Papers.arxiv_2305_10806.HasReflectionPrinciple`,
  `Papers.arxiv_2305_10806.hasReflectionPrincipleOn_structuredTransfer`,
  `Papers.arxiv_2305_10806.hasReflectionPrincipleOn_projected_structuredTransfer_ofReal`.
* `Papers.arxiv_2305_10806.firstOrderK`,
  `Papers.arxiv_2305_10806.erratum_firstOrderK_mismatch`.
* `Papers.arxiv_2305_10806.secondOrderK`, `Papers.arxiv_2305_10806.secondOrderC`,
  `Papers.arxiv_2305_10806.secondOrderTransfer`.
* `Papers.arxiv_2305_10806.timeDelayK`, `Papers.arxiv_2305_10806.timeDelayTransfer`,
  `Papers.arxiv_2305_10806.timeDelay_witness_fin_two`.
* `Papers.arxiv_2305_10806.viscoelasticCoeff`, `Papers.arxiv_2305_10806.viscoelasticK`,
  `Papers.arxiv_2305_10806.viscoelasticTransfer`.
* `Papers.arxiv_2305_10806.rfGunSqrt`, `Papers.arxiv_2305_10806.rfGunK`,
  `Papers.arxiv_2305_10806.rfGunTransfer`, `Papers.arxiv_2305_10806.rfGun_mul_sqrt_im_axis`.
* `Papers.arxiv_2305_10806.pointwiseRelErr`, `Papers.arxiv_2305_10806.localLInfRelErr`,
  `Papers.arxiv_2305_10806.localLInfRelErr_le_of_pointwiseRelErr_le`.

## Source correspondence

`main.tex` (`arXiv:2305.10806`):
* Section 1 `(eqn:fosys)` and Section 4.1: `firstOrderK` and `pencilTransfer`.
* `main.tex:375-379` (formula for `K(s)` in first-order systems): `erratum_firstOrderK_mismatch`.
* Section 1 `(eqn:sotf)` and Section 2.1 (`main.tex:551-554`): `secondOrderK`, `secondOrderC`,
  `secondOrderTransfer`, `projected_secondOrderTransfer`.
* Section 1 `(eqn:tdtf)` and Section 4.2: `timeDelayK`, `timeDelayTransfer`,
  `timeDelay_witness_fin_two`.
* Section 2.2 (`main.tex:735-737`): `HasReflectionPrincipleOn`, `HasReflectionPrinciple`.
* Section 4 (`main.tex:1360-1376`): `pointwiseRelErr`, `localLInfRelErr`.
* Section 4.3 (`main.tex:1572-1575`): `viscoelasticCoeff`, `viscoelasticK`,
  `viscoelasticTransfer`.
* Section 4.4 (`main.tex:1673-1675`): `rfGunSqrt`, `rfGunK`, `rfGunTransfer`.

## Formalization Notes

* **Erratum 1 (`main.tex:375`)**: The text writes `K(s) = (s E - A)⁻¹` alongside
  `H(s) = C(s) K(s)⁻¹ B(s)`. Under `(eqn:transfun)`, substituting `K(s) = (s E - A)⁻¹` yields
  `C (s E - A) B` rather than `C (s E - A)⁻¹ B`; see `erratum_firstOrderK_mismatch`.
-/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_10806

/-! ### Helper Lemmas -/

private lemma map_star_add {p q : Type*} (A B : Matrix p q ℂ) :
    (A + B).map star = A.map star + B.map star := by
  ext i j; simp

private lemma map_star_sub {p q : Type*} (A B : Matrix p q ℂ) :
    (A - B).map star = A.map star - B.map star := by
  ext i j; simp

private lemma map_star_smul {p q : Type*} (c : ℂ) (A : Matrix p q ℂ) :
    (c • A).map star = star c • A.map star := by
  ext i j; simp

private lemma map_star_mul {p q r : Type*} [Fintype q] (A : Matrix p q ℂ) (B : Matrix q r ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_star_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℂ).map star = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_star_inv {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (M⁻¹).map star = (M.map star)⁻¹ := by
  have hmap : M.map (starRingEnd ℂ) = M.map star := by ext i j; rfl
  by_cases hM : IsUnit M.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    calc M.map star * (M⁻¹).map star
        = (M * M⁻¹).map star := (map_star_mul M M⁻¹).symm
      _ = (1 : Matrix n n ℂ).map star := by rw [Matrix.mul_nonsing_inv M hM]
      _ = 1 := map_star_one
  · have hM' : ¬ IsUnit (M.map star).det := by
      have hdet : (M.map star).det = starRingEnd ℂ M.det := by
        rw [← hmap]; exact (RingHom.map_det (starRingEnd ℂ) M).symm
      rw [hdet]
      intro hu
      exact hM (isUnit_iff_ne_zero.2 fun hz ↦
        (isUnit_iff_ne_zero.1 hu) (by rw [hz, map_zero]))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hM']
    ext i j; simp

private lemma map_star_ofReal {p q : Type*} (A : Matrix p q ℝ) :
    (A.map Complex.ofReal).map star = A.map Complex.ofReal := by
  ext i j; simp

private lemma map_star_conjTranspose_ofReal {p q : Type*} (A : Matrix p q ℝ) :
    ((A.map Complex.ofReal)ᴴ).map star = (A.map Complex.ofReal)ᴴ := by
  ext i j; simp

private lemma analyticAt_cpow_const' {f : ℂ → ℂ} {c x : ℂ}
    (hf : AnalyticAt ℂ f x) (hx : f x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun z ↦ f z ^ c) x :=
  hf.cpow analyticAt_const hx

private lemma isUnit_diagonal_fin_two {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (diagonal ![a, b]) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
  exact (mul_ne_zero ha hb).isUnit

private lemma inv_diagonal_fin_two {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

/-! ### 1. Reflection Principle -/

section ReflectionPrinciple

/-- Reflection principle for a matrix-valued transfer function `H` on a domain `S ⊆ ℂ`:
`(H s).map star = H (star s)` for every `s ∈ S`. -/
def HasReflectionPrincipleOn {p m : Type*} (H : ℂ → Matrix p m ℂ) (S : Set ℂ) : Prop :=
  ∀ s ∈ S, (H s).map star = H (star s)

/-- Definitional expansion of `HasReflectionPrincipleOn`. -/
theorem hasReflectionPrincipleOn_def {p m : Type*} (H : ℂ → Matrix p m ℂ) (S : Set ℂ) :
    HasReflectionPrincipleOn H S = (∀ s ∈ S, (H s).map star = H (star s)) := (rfl)

/-- Definitional equivalence for `HasReflectionPrincipleOn`. -/
@[simp, grind =]
theorem hasReflectionPrincipleOn_iff {p m : Type*} (H : ℂ → Matrix p m ℂ) (S : Set ℂ) :
    HasReflectionPrincipleOn H S ↔ ∀ s ∈ S, (H s).map star = H (star s) := by
  exact Iff.rfl

/-- Global reflection principle for `H : ℂ → Matrix p m ℂ` across all of `ℂ`. -/
def HasReflectionPrinciple {p m : Type*} (H : ℂ → Matrix p m ℂ) : Prop :=
  HasReflectionPrincipleOn H Set.univ

/-- Definitional expansion of `HasReflectionPrinciple`. -/
theorem hasReflectionPrinciple_def {p m : Type*} (H : ℂ → Matrix p m ℂ) :
    HasReflectionPrinciple H = HasReflectionPrincipleOn H Set.univ := (rfl)

/-- Definitional equivalence for `HasReflectionPrinciple`. -/
@[simp, grind =]
theorem hasReflectionPrinciple_iff {p m : Type*} (H : ℂ → Matrix p m ℂ) :
    HasReflectionPrinciple H ↔ ∀ s : ℂ, (H s).map star = H (star s) := by
  simp [HasReflectionPrinciple, HasReflectionPrincipleOn]

/-- A global reflection principle restricts to any subset `S ⊆ ℂ`. -/
theorem HasReflectionPrinciple.hasReflectionPrincipleOn {p m : Type*}
    {H : ℂ → Matrix p m ℂ} (hH : HasReflectionPrinciple H) (S : Set ℂ) :
    HasReflectionPrincipleOn H S :=
  fun s _ ↦ (hasReflectionPrinciple_iff H).1 hH s

/-- Monotonicity of `HasReflectionPrincipleOn` under domain inclusion. -/
theorem HasReflectionPrincipleOn.mono {p m : Type*} {H : ℂ → Matrix p m ℂ}
    {S₁ S₂ : Set ℂ} (hsub : S₁ ⊆ S₂) (hH : HasReflectionPrincipleOn H S₂) :
    HasReflectionPrincipleOn H S₁ :=
  fun s hs ↦ hH s (hsub hs)

/-- Any constant real-valued matrix function satisfies the global reflection principle. -/
theorem hasReflectionPrinciple_const_ofReal {p m : Type*} (A₀ : Matrix p m ℝ) :
    HasReflectionPrinciple (fun _ ↦ A₀.map Complex.ofReal) :=
  fun _ _ ↦ map_star_ofReal A₀

/-- A frequency-affine combination of real matrices satisfies the reflection principle on `S`
whenever all scalar coefficient functions commute with conjugation on `S`. -/
theorem hasReflectionPrincipleOn_freqAffineMatrix_ofReal {ι p q : Type*} [Fintype ι]
    (g : ι → ℂ → ℂ) (M₀ : ι → Matrix p q ℝ) (S : Set ℂ)
    (hg : ∀ j, ∀ s ∈ S, star (g j s) = g j (star s)) :
    HasReflectionPrincipleOn (freqAffineMatrix g (fun j ↦ (M₀ j).map Complex.ofReal)) S := by
  intro s hs
  simp only [freqAffineMatrix_def]
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.star_def, hg k s hs]

/-- **General structured reflection principle**: if `K`, `B`, and `C` each satisfy the
reflection principle on `S`, then so does `structuredTransfer K B C` on `S`. -/
theorem hasReflectionPrincipleOn_structuredTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    {K : ℂ → Matrix n n ℂ} {B : ℂ → Matrix n m ℂ} {C : ℂ → Matrix p n ℂ} {S : Set ℂ}
    (hK : HasReflectionPrincipleOn K S) (hB : HasReflectionPrincipleOn B S)
    (hC : HasReflectionPrincipleOn C S) :
    HasReflectionPrincipleOn (structuredTransfer K B C) S := by
  intro s hs
  rw [structuredTransfer_def, structuredTransfer_def, map_star_mul, map_star_mul, map_star_inv,
    hC s hs, hK s hs, hB s hs]

/-- Global structured reflection principle across all of `ℂ`. -/
theorem hasReflectionPrinciple_structuredTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    {K : ℂ → Matrix n n ℂ} {B : ℂ → Matrix n m ℂ} {C : ℂ → Matrix p n ℂ}
    (hK : HasReflectionPrinciple K) (hB : HasReflectionPrinciple B)
    (hC : HasReflectionPrinciple C) :
    HasReflectionPrinciple (structuredTransfer K B C) :=
  hasReflectionPrincipleOn_structuredTransfer hK hB hC

/-- Petrov–Galerkin projection by real matrices preserves the reflection principle of `K`
on `S`. -/
theorem hasReflectionPrincipleOn_projectedK_ofReal {n r : Type*} [Fintype n]
    {K : ℂ → Matrix n n ℂ} (V₀ W₀ : Matrix n r ℝ) {S : Set ℂ}
    (hK : HasReflectionPrincipleOn K S) :
    HasReflectionPrincipleOn
      (projectedK K (V₀.map Complex.ofReal) (W₀.map Complex.ofReal)) S := by
  intro s hs
  rw [projectedK_def, projectedK_def, map_star_mul, map_star_mul,
    map_star_conjTranspose_ofReal W₀, hK s hs, map_star_ofReal V₀]

/-- Petrov–Galerkin projection by real matrices preserves the reflection principle of `B`
on `S`. -/
theorem hasReflectionPrincipleOn_projectedB_ofReal {n m r : Type*} [Fintype n]
    {B : ℂ → Matrix n m ℂ} (W₀ : Matrix n r ℝ) {S : Set ℂ}
    (hB : HasReflectionPrincipleOn B S) :
    HasReflectionPrincipleOn (projectedB B (W₀.map Complex.ofReal)) S := by
  intro s hs
  rw [projectedB_def, projectedB_def, map_star_mul, map_star_conjTranspose_ofReal W₀, hB s hs]

/-- Petrov–Galerkin projection by real matrices preserves the reflection principle of `C`
on `S`. -/
theorem hasReflectionPrincipleOn_projectedC_ofReal {n p r : Type*} [Fintype n]
    {C : ℂ → Matrix p n ℂ} (V₀ : Matrix n r ℝ) {S : Set ℂ}
    (hC : HasReflectionPrincipleOn C S) :
    HasReflectionPrincipleOn (projectedC C (V₀.map Complex.ofReal)) S := by
  intro s hs
  rw [projectedC_def, projectedC_def, map_star_mul, hC s hs, map_star_ofReal V₀]

/-- Petrov–Galerkin projection by real matrices preserves the reflection principle of
`structuredTransfer K B C` on `S`. -/
theorem hasReflectionPrincipleOn_projected_structuredTransfer_ofReal {n m p r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    {K : ℂ → Matrix n n ℂ} {B : ℂ → Matrix n m ℂ} {C : ℂ → Matrix p n ℂ}
    (V₀ W₀ : Matrix n r ℝ) {S : Set ℂ}
    (hK : HasReflectionPrincipleOn K S) (hB : HasReflectionPrincipleOn B S)
    (hC : HasReflectionPrincipleOn C S) :
    HasReflectionPrincipleOn
      (structuredTransfer
        (projectedK K (V₀.map Complex.ofReal) (W₀.map Complex.ofReal))
        (projectedB B (W₀.map Complex.ofReal))
        (projectedC C (V₀.map Complex.ofReal)))
      S :=
  hasReflectionPrincipleOn_structuredTransfer
    (hasReflectionPrincipleOn_projectedK_ofReal V₀ W₀ hK)
    (hasReflectionPrincipleOn_projectedB_ofReal W₀ hB)
    (hasReflectionPrincipleOn_projectedC_ofReal V₀ hC)

/-- Global reflection preservation for projected structured transfer functions with real bases. -/
theorem hasReflectionPrinciple_projected_structuredTransfer_ofReal {n m p r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r]
    {K : ℂ → Matrix n n ℂ} {B : ℂ → Matrix n m ℂ} {C : ℂ → Matrix p n ℂ}
    (V₀ W₀ : Matrix n r ℝ)
    (hK : HasReflectionPrinciple K) (hB : HasReflectionPrinciple B)
    (hC : HasReflectionPrinciple C) :
    HasReflectionPrinciple
      (structuredTransfer
        (projectedK K (V₀.map Complex.ofReal) (W₀.map Complex.ofReal))
        (projectedB B (W₀.map Complex.ofReal))
        (projectedC C (V₀.map Complex.ofReal))) :=
  hasReflectionPrincipleOn_projected_structuredTransfer_ofReal V₀ W₀ hK hB hC

end ReflectionPrinciple

/-! ### 2. First-Order Descriptor Model -/

section FirstOrder

/-- First-order descriptor system matrix `K(s) = s • E - A`. -/
def firstOrderK {n 𝕜 : Type*} [CommRing 𝕜] (E A : Matrix n n 𝕜) (s : 𝕜) : Matrix n n 𝕜 :=
  s • E - A

/-- Definitional expansion of `firstOrderK`. -/
theorem firstOrderK_def {n 𝕜 : Type*} [CommRing 𝕜] (E A : Matrix n n 𝕜) (s : 𝕜) :
    firstOrderK E A s = s • E - A := (rfl)

/-- Entrywise formula for `firstOrderK`. -/
@[simp, grind =]
theorem firstOrderK_apply {n 𝕜 : Type*} [CommRing 𝕜] (E A : Matrix n n 𝕜) (s : 𝕜) (i j : n) :
    firstOrderK E A s i j = s * E i j - A i j := by
  simp [firstOrderK]

/-- The structured transfer function associated with `firstOrderK E A` equals
`Matrix.pencilTransfer E A B C`. -/
theorem structuredTransfer_firstOrderK {n m p 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (s : 𝕜) :
    structuredTransfer (firstOrderK E A) (fun _ ↦ B) (fun _ ↦ C) s =
      pencilTransfer E A B C s := by
  rw [structuredTransfer_def, firstOrderK_def, pencilTransfer_def]

/-- Frequency-affine decomposition of `firstOrderK E A`. -/
theorem firstOrderK_eq_freqAffineMatrix {n 𝕜 : Type*} [CommRing 𝕜]
    (E A : Matrix n n 𝕜) (s : 𝕜) :
    firstOrderK E A s =
      freqAffineMatrix (fun j z ↦ if j = (0 : Fin 2) then z else (-1 : 𝕜))
        (fun j ↦ if j = 0 then E else A) s := by
  rw [firstOrderK_def, freqAffineMatrix_def, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Petrov–Galerkin projection preserves the first-order descriptor structure `s • E - A`. -/
theorem projectedK_firstOrderK {n r 𝕜 : Type*} [Fintype n] [CommRing 𝕜] [StarRing 𝕜]
    (E A : Matrix n n 𝕜) (V W : Matrix n r 𝕜) (s : 𝕜) :
    projectedK (firstOrderK E A) V W s = firstOrderK (Wᴴ * E * V) (Wᴴ * A * V) s := by
  simp only [projectedK_def, firstOrderK_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Petrov–Galerkin projection of a first-order descriptor system equals the descriptor transfer
function of `(Wᴴ * E * V, Wᴴ * A * V, Wᴴ * B, C * V)`. -/
theorem projected_firstOrder_transfer {n m p r 𝕜 : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [CommRing 𝕜] [StarRing 𝕜]
    (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (s : 𝕜) :
    structuredTransfer (projectedK (firstOrderK E A) V W) (projectedB (fun _ ↦ B) W)
        (projectedC (fun _ ↦ C) V) s =
      pencilTransfer (Wᴴ * E * V) (Wᴴ * A * V) (Wᴴ * B) (C * V) s := by
  rw [structuredTransfer_def, projectedK_firstOrderK, firstOrderK_def, projectedB_def,
    projectedC_def, pencilTransfer_def]

/-- `firstOrderK E A` is complex analytic everywhere on `ℂ`. -/
theorem analyticAt_firstOrderK {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (s : ℂ) :
    AnalyticAt ℂ (firstOrderK E A) s := by
  have hfun : firstOrderK E A = fun z ↦ z • E - A := funext fun z ↦ firstOrderK_def E A z
  rw [hfun]
  exact (analyticAt_id.smul analyticAt_const).sub analyticAt_const

/-- `(firstOrderK E A)⁻¹` is analytic at every `s` where `s • E - A` is invertible. -/
theorem analyticAt_firstOrderK_inv {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) {s : ℂ} (hs : IsUnit (firstOrderK E A s)) :
    AnalyticAt ℂ (fun z ↦ (firstOrderK E A z)⁻¹) s :=
  analyticAt_matrix_inv hs (analyticAt_firstOrderK E A s)

/-- The first-order transfer function is complex analytic at every regular frequency `s`. -/
theorem analyticAt_firstOrderTransfer {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) {s : ℂ}
    (hs : IsUnit (s • E - A)) :
    AnalyticAt ℂ (structuredTransfer (firstOrderK E A) (fun _ ↦ B) (fun _ ↦ C)) s :=
  structuredTransfer_analyticAt hs (analyticAt_firstOrderK_inv E A hs)
    analyticAt_const analyticAt_const

/-- For real matrices `E₀, A₀`, `firstOrderK` satisfies the reflection principle. -/
theorem hasReflectionPrinciple_firstOrderK_ofReal {n : Type*} (E₀ A₀ : Matrix n n ℝ) :
    HasReflectionPrinciple (firstOrderK (E₀.map Complex.ofReal) (A₀.map Complex.ofReal)) := by
  intro s _
  rw [firstOrderK_def, firstOrderK_def, map_star_sub, map_star_smul, map_star_ofReal,
    map_star_ofReal]

/-- For real matrices `(E₀, A₀, B₀, C₀)`, the first-order descriptor transfer function satisfies
the global reflection principle. -/
theorem hasReflectionPrinciple_firstOrderTransfer_ofReal {n m p : Type*}
    [Fintype n] [DecidableEq n]
    (E₀ A₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ) (C₀ : Matrix p n ℝ) :
    HasReflectionPrinciple
      (structuredTransfer (firstOrderK (E₀.map Complex.ofReal) (A₀.map Complex.ofReal))
        (fun _ ↦ B₀.map Complex.ofReal) (fun _ ↦ C₀.map Complex.ofReal)) :=
  hasReflectionPrinciple_structuredTransfer
    (hasReflectionPrinciple_firstOrderK_ofReal E₀ A₀)
    (hasReflectionPrinciple_const_ofReal B₀)
    (hasReflectionPrinciple_const_ofReal C₀)

/-- **Erratum 1 Disproof**: Using `K(z) = (z • E - A)⁻¹` inside
`structuredTransfer K (fun _ ↦ B) (fun _ ↦ C)` yields `C * (z • E - A) * B`, which does not
agree with `pencilTransfer E A B C z = C * (z • E - A)⁻¹ * B` even when both `s • E - A` and
`(s • E - A)⁻¹` are invertible. By contrast, `firstOrderK E A` gives exact equality. -/
theorem erratum_firstOrderK_mismatch :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := 0
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let s : ℂ := 2
    IsUnit (s • E - A) ∧
      IsUnit (s • E - A)⁻¹ ∧
      structuredTransfer (fun z ↦ (z • E - A)⁻¹) (fun _ ↦ B) (fun _ ↦ C) s ≠
        pencilTransfer E A B C s ∧
      structuredTransfer (firstOrderK E A) (fun _ ↦ B) (fun _ ↦ C) s =
        pencilTransfer E A B C s := by
  intro E A B C s
  have hKeq : s • E - A = diagonal ![(2 : ℂ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, A, s]
  have hunit : IsUnit (s • E - A) := by
    rw [hKeq]; exact isUnit_diagonal_fin_two (by norm_num) (by norm_num)
  have hinv_eq : (s • E - A)⁻¹ = diagonal ![(2 : ℂ)⁻¹, 2⁻¹] := by
    rw [hKeq]; exact inv_diagonal_fin_two (by norm_num) (by norm_num)
  have hinv_unit : IsUnit (s • E - A)⁻¹ := by
    rw [hinv_eq]; exact isUnit_diagonal_fin_two (by norm_num) (by norm_num)
  have hinv_inv_eq : ((s • E - A)⁻¹)⁻¹ = diagonal ![(2 : ℂ), 2] := by
    rw [hinv_eq, inv_diagonal_fin_two (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hneq :
      structuredTransfer (fun z ↦ (z • E - A)⁻¹) (fun _ ↦ B) (fun _ ↦ C) s ≠
        pencilTransfer E A B C s := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [structuredTransfer_def, pencilTransfer_def, hinv_inv_eq, hinv_eq] at h00
    simp [B, C] at h00
    norm_num at h00
  exact ⟨hunit, hinv_unit, hneq, structuredTransfer_firstOrderK E A B C s⟩

end FirstOrder

/-! ### 3. Second-Order Dynamical Model -/

section SecondOrder

/-- Second-order dynamic stiffness matrix `K(s) = s^2 • M + s • D + Kmat`. -/
def secondOrderK {n 𝕜 : Type*} [CommRing 𝕜] (M D Kmat : Matrix n n 𝕜) (s : 𝕜) :
    Matrix n n 𝕜 :=
  s ^ 2 • M + s • D + Kmat

/-- Definitional expansion of `secondOrderK`. -/
theorem secondOrderK_def {n 𝕜 : Type*} [CommRing 𝕜] (M D Kmat : Matrix n n 𝕜) (s : 𝕜) :
    secondOrderK M D Kmat s = s ^ 2 • M + s • D + Kmat := (rfl)

/-- Entrywise formula for `secondOrderK`. -/
@[simp, grind =]
theorem secondOrderK_apply {n 𝕜 : Type*} [CommRing 𝕜] (M D Kmat : Matrix n n 𝕜) (s : 𝕜)
    (i j : n) :
    secondOrderK M D Kmat s i j = s ^ 2 * M i j + s * D i j + Kmat i j := by
  simp [secondOrderK]

/-- Second-order output matrix `C(s) = Cp + s • Cv`. -/
def secondOrderC {n p 𝕜 : Type*} [CommRing 𝕜] (Cp Cv : Matrix p n 𝕜) (s : 𝕜) :
    Matrix p n 𝕜 :=
  Cp + s • Cv

/-- Definitional expansion of `secondOrderC`. -/
theorem secondOrderC_def {n p 𝕜 : Type*} [CommRing 𝕜] (Cp Cv : Matrix p n 𝕜) (s : 𝕜) :
    secondOrderC Cp Cv s = Cp + s • Cv := (rfl)

/-- Entrywise formula for `secondOrderC`. -/
@[simp, grind =]
theorem secondOrderC_apply {n p 𝕜 : Type*} [CommRing 𝕜] (Cp Cv : Matrix p n 𝕜) (s : 𝕜)
    (i : p) (j : n) :
    secondOrderC Cp Cv s i j = Cp i j + s * Cv i j := by
  simp [secondOrderC]

/-- Transfer function `(Cp + s • Cv) * (s^2 • M + s • D + Kmat)⁻¹ * B` of a second-order
dynamical system. -/
noncomputable def secondOrderTransfer {n m p 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (M D Kmat : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Cp Cv : Matrix p n 𝕜) (s : 𝕜) :
    Matrix p m 𝕜 :=
  structuredTransfer (secondOrderK M D Kmat) (fun _ ↦ B) (secondOrderC Cp Cv) s

/-- Definitional expansion of `secondOrderTransfer`. -/
theorem secondOrderTransfer_def {n m p 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (M D Kmat : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Cp Cv : Matrix p n 𝕜) (s : 𝕜) :
    secondOrderTransfer M D Kmat B Cp Cv s =
      structuredTransfer (secondOrderK M D Kmat) (fun _ ↦ B) (secondOrderC Cp Cv) s := (rfl)

/-- Entrywise formula for `secondOrderTransfer`. -/
@[simp, grind =]
theorem secondOrderTransfer_apply {n m p 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (M D Kmat : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Cp Cv : Matrix p n 𝕜) (s : 𝕜)
    (i : p) (j : m) :
    secondOrderTransfer M D Kmat B Cp Cv s i j =
      ((Cp + s • Cv) * (s ^ 2 • M + s • D + Kmat)⁻¹ * B) i j := by
  rw [secondOrderTransfer_def, structuredTransfer_apply, secondOrderC_def, secondOrderK_def]

/-- Frequency-affine decomposition of `secondOrderK M D Kmat`. -/
theorem secondOrderK_eq_freqAffineMatrix {n 𝕜 : Type*} [CommRing 𝕜]
    (M D Kmat : Matrix n n 𝕜) (s : 𝕜) :
    secondOrderK M D Kmat s =
      freqAffineMatrix
        (fun j z ↦ if j = (0 : Fin 3) then z ^ 2 else if j = 1 then z else 1)
        (fun j ↦ if j = 0 then M else if j = 1 then D else Kmat) s := by
  rw [secondOrderK_def, freqAffineMatrix_def, Fin.sum_univ_three]
  simp

/-- Frequency-affine decomposition of `secondOrderC Cp Cv`. -/
theorem secondOrderC_eq_freqAffineMatrix {n p 𝕜 : Type*} [CommRing 𝕜]
    (Cp Cv : Matrix p n 𝕜) (s : 𝕜) :
    secondOrderC Cp Cv s =
      freqAffineMatrix (fun j z ↦ if j = (0 : Fin 2) then 1 else z)
        (fun j ↦ if j = 0 then Cp else Cv) s := by
  rw [secondOrderC_def, freqAffineMatrix_def, Fin.sum_univ_two]
  simp

/-- Petrov–Galerkin projection preserves the second-order matrix polynomial `secondOrderK`. -/
theorem projectedK_secondOrderK {n r 𝕜 : Type*} [Fintype n] [CommRing 𝕜] [StarRing 𝕜]
    (M D Kmat : Matrix n n 𝕜) (V W : Matrix n r 𝕜) (s : 𝕜) :
    projectedK (secondOrderK M D Kmat) V W s =
      secondOrderK (Wᴴ * M * V) (Wᴴ * D * V) (Wᴴ * Kmat * V) s := by
  simp only [projectedK_def, secondOrderK_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Petrov–Galerkin projection preserves the second-order output pencil `secondOrderC`. -/
theorem projectedC_secondOrderC {n p r 𝕜 : Type*} [Fintype n] [CommRing 𝕜]
    (Cp Cv : Matrix p n 𝕜) (V : Matrix n r 𝕜) (s : 𝕜) :
    projectedC (secondOrderC Cp Cv) V s = secondOrderC (Cp * V) (Cv * V) s := by
  simp only [projectedC_def, secondOrderC_def, Matrix.add_mul, Matrix.smul_mul]

/-- Petrov–Galerkin projection of a second-order system yields a second-order system with
projected matrices `(Wᴴ M V, Wᴴ D V, Wᴴ Kmat V, Wᴴ B, Cp V, Cv V)`. -/
theorem projected_secondOrderTransfer {n m p r 𝕜 : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [CommRing 𝕜] [StarRing 𝕜]
    (M D Kmat : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Cp Cv : Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (s : 𝕜) :
    structuredTransfer (projectedK (secondOrderK M D Kmat) V W) (projectedB (fun _ ↦ B) W)
        (projectedC (secondOrderC Cp Cv) V) s =
      secondOrderTransfer (Wᴴ * M * V) (Wᴴ * D * V) (Wᴴ * Kmat * V) (Wᴴ * B)
        (Cp * V) (Cv * V) s := by
  rw [secondOrderTransfer_def, structuredTransfer_def, structuredTransfer_def,
    projectedK_secondOrderK, projectedB_def, projectedC_secondOrderC]

/-- `secondOrderK M D Kmat` is complex analytic everywhere on `ℂ`. -/
theorem analyticAt_secondOrderK {n : Type*} [Fintype n] [DecidableEq n]
    (M D Kmat : Matrix n n ℂ) (s : ℂ) :
    AnalyticAt ℂ (secondOrderK M D Kmat) s := by
  have hfun : secondOrderK M D Kmat = fun z ↦ z ^ 2 • M + z • D + Kmat :=
    funext fun z ↦ secondOrderK_def M D Kmat z
  rw [hfun]
  exact (((analyticAt_id.pow 2).smul analyticAt_const).add
    (analyticAt_id.smul analyticAt_const)).add analyticAt_const

/-- `secondOrderC Cp Cv` is complex analytic everywhere on `ℂ`. -/
theorem analyticAt_secondOrderC {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (Cp Cv : Matrix p n ℂ) (s : ℂ) :
    AnalyticAt ℂ (secondOrderC Cp Cv) s := by
  have hfun : secondOrderC Cp Cv = fun z ↦ Cp + z • Cv :=
    funext fun z ↦ secondOrderC_def Cp Cv z
  rw [hfun]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

/-- `(secondOrderK M D Kmat)⁻¹` is analytic at every `s` where `secondOrderK M D Kmat s` is
invertible. -/
theorem analyticAt_secondOrderK_inv {n : Type*} [Fintype n] [DecidableEq n]
    (M D Kmat : Matrix n n ℂ) {s : ℂ} (hs : IsUnit (secondOrderK M D Kmat s)) :
    AnalyticAt ℂ (fun z ↦ (secondOrderK M D Kmat z)⁻¹) s :=
  analyticAt_matrix_inv hs (analyticAt_secondOrderK M D Kmat s)

/-- The second-order transfer function is complex analytic at every regular frequency `s`. -/
theorem analyticAt_secondOrderTransfer {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (M D Kmat : Matrix n n ℂ) (B : Matrix n m ℂ) (Cp Cv : Matrix p n ℂ) {s : ℂ}
    (hs : IsUnit (secondOrderK M D Kmat s)) :
    AnalyticAt ℂ (secondOrderTransfer M D Kmat B Cp Cv) s := by
  have hfun : secondOrderTransfer M D Kmat B Cp Cv =
      structuredTransfer (secondOrderK M D Kmat) (fun _ ↦ B) (secondOrderC Cp Cv) :=
    funext fun z ↦ secondOrderTransfer_def M D Kmat B Cp Cv z
  rw [hfun]
  exact structuredTransfer_analyticAt hs (analyticAt_secondOrderK_inv M D Kmat hs)
    analyticAt_const (analyticAt_secondOrderC Cp Cv s)

/-- Real-matrix second-order dynamic stiffness satisfies the reflection principle. -/
theorem hasReflectionPrinciple_secondOrderK_ofReal {n : Type*} (M₀ D₀ Kmat₀ : Matrix n n ℝ) :
    HasReflectionPrinciple
      (secondOrderK (M₀.map Complex.ofReal) (D₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal)) := by
  intro s _
  rw [secondOrderK_def, secondOrderK_def, map_star_add, map_star_add, map_star_smul,
    map_star_smul, map_star_ofReal, map_star_ofReal, map_star_ofReal, star_pow]

/-- Real-matrix second-order output pencil satisfies the reflection principle. -/
theorem hasReflectionPrinciple_secondOrderC_ofReal {n p : Type*}
    (Cp₀ Cv₀ : Matrix p n ℝ) :
    HasReflectionPrinciple (secondOrderC (Cp₀.map Complex.ofReal) (Cv₀.map Complex.ofReal)) := by
  intro s _
  rw [secondOrderC_def, secondOrderC_def, map_star_add, map_star_smul, map_star_ofReal,
    map_star_ofReal]

/-- Real-matrix second-order transfer function satisfies the reflection principle. -/
theorem hasReflectionPrinciple_secondOrderTransfer_ofReal {n m p : Type*}
    [Fintype n] [DecidableEq n]
    (M₀ D₀ Kmat₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ) (Cp₀ Cv₀ : Matrix p n ℝ) :
    HasReflectionPrinciple
      (secondOrderTransfer (M₀.map Complex.ofReal) (D₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) (B₀.map Complex.ofReal)
        (Cp₀.map Complex.ofReal) (Cv₀.map Complex.ofReal)) := by
  have hfun :
      secondOrderTransfer (M₀.map Complex.ofReal) (D₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) (B₀.map Complex.ofReal)
        (Cp₀.map Complex.ofReal) (Cv₀.map Complex.ofReal) =
      structuredTransfer
        (secondOrderK (M₀.map Complex.ofReal) (D₀.map Complex.ofReal)
          (Kmat₀.map Complex.ofReal))
        (fun _ ↦ B₀.map Complex.ofReal)
        (secondOrderC (Cp₀.map Complex.ofReal) (Cv₀.map Complex.ofReal)) :=
    funext fun z ↦ secondOrderTransfer_def _ _ _ _ _ _ z
  rw [hfun]
  exact hasReflectionPrinciple_structuredTransfer
    (hasReflectionPrinciple_secondOrderK_ofReal M₀ D₀ Kmat₀)
    (hasReflectionPrinciple_const_ofReal B₀)
    (hasReflectionPrinciple_secondOrderC_ofReal Cp₀ Cv₀)

end SecondOrder

/-! ### 4. Time-Delay System Model -/

section TimeDelay

/-- Time-delay dynamic matrix `K(s) = s • E - A0 - exp (-τ * s) • Ad`. -/
noncomputable def timeDelayK {n : Type*} (τ : ℝ) (E A0 Ad : Matrix n n ℂ) (s : ℂ) :
    Matrix n n ℂ :=
  s • E - A0 - Complex.exp (-((τ : ℂ) * s)) • Ad

/-- Definitional expansion of `timeDelayK`. -/
theorem timeDelayK_def {n : Type*} (τ : ℝ) (E A0 Ad : Matrix n n ℂ) (s : ℂ) :
    timeDelayK τ E A0 Ad s = s • E - A0 - Complex.exp (-((τ : ℂ) * s)) • Ad := (rfl)

/-- Entrywise formula for `timeDelayK`. -/
@[simp, grind =]
theorem timeDelayK_apply {n : Type*} (τ : ℝ) (E A0 Ad : Matrix n n ℂ) (s : ℂ) (i j : n) :
    timeDelayK τ E A0 Ad s i j =
      s * E i j - A0 i j - Complex.exp (-((τ : ℂ) * s)) * Ad i j := by
  simp [timeDelayK]

/-- Time-delay transfer function `C * (s • E - A0 - exp (-τ * s) • Ad)⁻¹ * B`. -/
noncomputable def timeDelayTransfer {n m p : Type*} [Fintype n] [DecidableEq n] (τ : ℝ)
    (E A0 Ad : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ) : Matrix p m ℂ :=
  structuredTransfer (timeDelayK τ E A0 Ad) (fun _ ↦ B) (fun _ ↦ C) s

/-- Definitional expansion of `timeDelayTransfer`. -/
theorem timeDelayTransfer_def {n m p : Type*} [Fintype n] [DecidableEq n] (τ : ℝ)
    (E A0 Ad : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ) :
    timeDelayTransfer τ E A0 Ad B C s =
      structuredTransfer (timeDelayK τ E A0 Ad) (fun _ ↦ B) (fun _ ↦ C) s := (rfl)

/-- Entrywise formula for `timeDelayTransfer`. -/
@[simp, grind =]
theorem timeDelayTransfer_apply {n m p : Type*} [Fintype n] [DecidableEq n] (τ : ℝ)
    (E A0 Ad : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ)
    (i : p) (j : m) :
    timeDelayTransfer τ E A0 Ad B C s i j =
      (C * (s • E - A0 - Complex.exp (-((τ : ℂ) * s)) • Ad)⁻¹ * B) i j := by
  rw [timeDelayTransfer_def, structuredTransfer_apply, timeDelayK_def]

/-- Frequency-affine decomposition of `timeDelayK`. -/
theorem timeDelayK_eq_freqAffineMatrix {n : Type*} (τ : ℝ) (E A0 Ad : Matrix n n ℂ) (s : ℂ) :
    timeDelayK τ E A0 Ad s =
      freqAffineMatrix
        (fun j z ↦ if j = (0 : Fin 3) then z
          else if j = 1 then -1 else -Complex.exp (-((τ : ℂ) * z)))
        (fun j ↦ if j = 0 then E else if j = 1 then A0 else Ad) s := by
  rw [timeDelayK_def, freqAffineMatrix_def, Fin.sum_univ_three]
  simp [sub_eq_add_neg, add_assoc]

/-- Petrov–Galerkin projection preserves the time-delay structure and exact delay
parameter `τ`. -/
theorem projectedK_timeDelayK {n r : Type*} [Fintype n] (τ : ℝ) (E A0 Ad : Matrix n n ℂ)
    (V W : Matrix n r ℂ) (s : ℂ) :
    projectedK (timeDelayK τ E A0 Ad) V W s =
      timeDelayK τ (Wᴴ * E * V) (Wᴴ * A0 * V) (Wᴴ * Ad * V) s := by
  simp only [projectedK_def, timeDelayK_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Petrov–Galerkin projection of a time-delay transfer function yields a time-delay system with
the same delay `τ` and projected matrices `(Wᴴ E V, Wᴴ A0 V, Wᴴ Ad V, Wᴴ B, C V)`. -/
theorem projected_timeDelayTransfer {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (τ : ℝ) (E A0 Ad : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    (V W : Matrix n r ℂ) (s : ℂ) :
    structuredTransfer (projectedK (timeDelayK τ E A0 Ad) V W) (projectedB (fun _ ↦ B) W)
        (projectedC (fun _ ↦ C) V) s =
      timeDelayTransfer τ (Wᴴ * E * V) (Wᴴ * A0 * V) (Wᴴ * Ad * V) (Wᴴ * B) (C * V) s := by
  rw [timeDelayTransfer_def, structuredTransfer_def, structuredTransfer_def,
    projectedK_timeDelayK, projectedB_def, projectedC_def]

/-- `timeDelayK τ E A0 Ad` is complex analytic everywhere on `ℂ`. -/
theorem analyticAt_timeDelayK {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℝ) (E A0 Ad : Matrix n n ℂ) (s : ℂ) :
    AnalyticAt ℂ (timeDelayK τ E A0 Ad) s := by
  have hfun : timeDelayK τ E A0 Ad = fun z ↦ z • E - A0 - Complex.exp (-((τ : ℂ) * z)) • Ad :=
    funext fun z ↦ timeDelayK_def τ E A0 Ad z
  rw [hfun]
  have hexp : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (-((τ : ℂ) * z))) s :=
    ((analyticAt_const.mul analyticAt_id).neg).cexp
  exact ((analyticAt_id.smul analyticAt_const).sub analyticAt_const).sub
    (hexp.smul analyticAt_const)

/-- `(timeDelayK τ E A0 Ad)⁻¹` is complex analytic at every invertible frequency `s`. -/
theorem analyticAt_timeDelayK_inv {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℝ) (E A0 Ad : Matrix n n ℂ) {s : ℂ} (hs : IsUnit (timeDelayK τ E A0 Ad s)) :
    AnalyticAt ℂ (fun z ↦ (timeDelayK τ E A0 Ad z)⁻¹) s :=
  analyticAt_matrix_inv hs (analyticAt_timeDelayK τ E A0 Ad s)

/-- `timeDelayTransfer τ E A0 Ad B C` is complex analytic at every invertible frequency `s`. -/
theorem analyticAt_timeDelayTransfer {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (τ : ℝ) (E A0 Ad : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) {s : ℂ}
    (hs : IsUnit (timeDelayK τ E A0 Ad s)) :
    AnalyticAt ℂ (timeDelayTransfer τ E A0 Ad B C) s := by
  have hfun : timeDelayTransfer τ E A0 Ad B C =
      structuredTransfer (timeDelayK τ E A0 Ad) (fun _ ↦ B) (fun _ ↦ C) :=
    funext fun z ↦ timeDelayTransfer_def τ E A0 Ad B C z
  rw [hfun]
  exact structuredTransfer_analyticAt hs (analyticAt_timeDelayK_inv τ E A0 Ad hs)
    analyticAt_const analyticAt_const

/-- For real delay `τ` and real matrices `(E₀, A0₀, Ad₀)`, `timeDelayK` satisfies the global
reflection principle. -/
theorem hasReflectionPrinciple_timeDelayK_ofReal {n : Type*} (τ : ℝ)
    (E₀ A0₀ Ad₀ : Matrix n n ℝ) :
    HasReflectionPrinciple
      (timeDelayK τ (E₀.map Complex.ofReal) (A0₀.map Complex.ofReal)
        (Ad₀.map Complex.ofReal)) := by
  intro s _
  have hstar : star (Complex.exp (-((τ : ℂ) * s))) = Complex.exp (-((τ : ℂ) * star s)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]
  rw [timeDelayK_def, timeDelayK_def, map_star_sub, map_star_sub, map_star_smul, map_star_smul,
    hstar, map_star_ofReal, map_star_ofReal, map_star_ofReal]

/-- For real delay `τ` and real matrices `(E₀, A0₀, Ad₀, B₀, C₀)`, `timeDelayTransfer`
satisfies the global reflection principle. -/
theorem hasReflectionPrinciple_timeDelayTransfer_ofReal {n m p : Type*}
    [Fintype n] [DecidableEq n] (τ : ℝ)
    (E₀ A0₀ Ad₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ) (C₀ : Matrix p n ℝ) :
    HasReflectionPrinciple
      (timeDelayTransfer τ (E₀.map Complex.ofReal) (A0₀.map Complex.ofReal)
        (Ad₀.map Complex.ofReal) (B₀.map Complex.ofReal) (C₀.map Complex.ofReal)) := by
  have hfun :
      timeDelayTransfer τ (E₀.map Complex.ofReal) (A0₀.map Complex.ofReal)
        (Ad₀.map Complex.ofReal) (B₀.map Complex.ofReal) (C₀.map Complex.ofReal) =
      structuredTransfer
        (timeDelayK τ (E₀.map Complex.ofReal) (A0₀.map Complex.ofReal)
          (Ad₀.map Complex.ofReal))
        (fun _ ↦ B₀.map Complex.ofReal) (fun _ ↦ C₀.map Complex.ofReal) :=
    funext fun z ↦ timeDelayTransfer_def _ _ _ _ _ _ z
  rw [hfun]
  exact hasReflectionPrinciple_structuredTransfer
    (hasReflectionPrinciple_timeDelayK_ofReal τ E₀ A0₀ Ad₀)
    (hasReflectionPrinciple_const_ofReal B₀)
    (hasReflectionPrinciple_const_ofReal C₀)

/-- **Concrete `Fin 2` time-delay witness** with `τ = 1` and `s = 1`: establishes
invertibility of full and projected `timeDelayK`, complex analyticity, the global reflection
principle, exact transfer matching under oblique projection, preservation of the time-delay form,
and non-degeneracy (`H(1) ≠ 0`). -/
theorem timeDelay_witness_fin_two :
    let E₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let A0₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
    let Ad₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let B₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
    let V₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let E := E₀.map Complex.ofReal
    let A0 := A0₀.map Complex.ofReal
    let Ad := Ad₀.map Complex.ofReal
    let B := B₀.map Complex.ofReal
    let C := C₀.map Complex.ofReal
    let V := V₀.map Complex.ofReal
    let W := W₀.map Complex.ofReal
    let τ : ℝ := 1
    let s : ℂ := 1
    IsUnit (timeDelayK τ E A0 Ad s) ∧
      IsUnit (projectedK (timeDelayK τ E A0 Ad) V W s) ∧
      AnalyticAt ℂ (timeDelayTransfer τ E A0 Ad B C) s ∧
      HasReflectionPrinciple (timeDelayTransfer τ E A0 Ad B C) ∧
      timeDelayTransfer τ E A0 Ad B C s =
        timeDelayTransfer τ (Wᴴ * E * V) (Wᴴ * A0 * V) (Wᴴ * Ad * V) (Wᴴ * B) (C * V) s ∧
      timeDelayTransfer τ E A0 Ad B C s ≠ 0 := by
  intro E₀ A0₀ Ad₀ B₀ C₀ V₀ W₀ E A0 Ad B C V W τ s
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h1ne : (1 - Complex.exp (-1) : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.sub_re, ← Complex.ofReal_neg, ← Complex.ofReal_one,
      ← Complex.ofReal_exp, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have h2ne : (-2 - 2 * Complex.exp (-1) : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      ← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  have hKeq : timeDelayK τ E A0 Ad s =
      diagonal ![1 - Complex.exp (-1), -2 - 2 * Complex.exp (-1)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [timeDelayK, E, A0, Ad, E₀, A0₀, Ad₀, τ, s] <;> ring
  have hKunit : IsUnit (timeDelayK τ E A0 Ad s) := by
    rw [hKeq]; exact isUnit_diagonal_fin_two h1ne h2ne
  have hKinv : (timeDelayK τ E A0 Ad s)⁻¹ =
      diagonal ![(1 - Complex.exp (-1))⁻¹, (-2 - 2 * Complex.exp (-1))⁻¹] := by
    rw [hKeq]; exact inv_diagonal_fin_two h1ne h2ne
  have hKhat_eq : projectedK (timeDelayK τ E A0 Ad) V W s =
      (1 - Complex.exp (-1)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [projectedK_def, hKeq]
    ext i j; fin_cases i; fin_cases j
    simp [V, W, V₀, W₀, Matrix.mul_apply]
  have hKhat_unit : IsUnit (projectedK (timeDelayK τ E A0 Ad) V W s) := by
    rw [hKhat_eq, isUnit_iff_isUnit_det]
    simpa using h1ne.isUnit
  have hrange :
      LinearMap.range ((timeDelayK τ E A0 Ad s)⁻¹ * B).mulVecLin ≤
        LinearMap.range V.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨![(1 - Complex.exp (-1))⁻¹ * u 0], ?_⟩
    rw [hKinv]
    ext i; fin_cases i <;> simp [B, V, B₀, V₀, mulVec, dotProduct]
  have hmatch := structuredTransfer_eq_projected_right (timeDelayK τ E A0 Ad) (fun _ ↦ B)
    (fun _ ↦ C) V W s hKunit hKhat_unit hrange
  rw [← timeDelayTransfer_def, projected_timeDelayTransfer] at hmatch
  have hne : timeDelayTransfer τ E A0 Ad B C s ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    rw [timeDelayTransfer_def, structuredTransfer_def, hKinv] at h00
    simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.mul_apply, map_apply,
      of_apply, Fin.sum_univ_two, ↓reduceIte, Complex.ofReal_one, one_mul, one_ne_zero,
      Complex.ofReal_ofNat, diagonal_apply_eq, cons_val_zero, ne_eq, not_false_eq_true,
      diagonal_apply_ne, mul_zero, add_zero, mul_one, zero_ne_one, cons_val_one,
      cons_val_fin_one, zero_add, Complex.ofReal_zero, Matrix.zero_apply, inv_eq_zero,
      C, C₀, B, B₀] at h00
    exact h1ne h00
  exact ⟨hKunit, hKhat_unit, analyticAt_timeDelayTransfer τ E A0 Ad B C hKunit,
    hasReflectionPrinciple_timeDelayTransfer_ofReal τ E₀ A0₀ Ad₀ B₀ C₀, hmatch, hne⟩

end TimeDelay

/-! ### 5. Viscoelastic Beam Fractional Model -/

section ViscoelasticBeam

/-- Scalar fractional viscoelastic modulus coefficient
`(G0 + Ginf * (s * τ) ^ α) / (1 + (s * τ) ^ α)`. -/
noncomputable def viscoelasticCoeff (G0 Ginf τ α s : ℂ) : ℂ :=
  (G0 + Ginf * (s * τ) ^ α) / (1 + (s * τ) ^ α)

/-- Definitional expansion of `viscoelasticCoeff`. -/
theorem viscoelasticCoeff_def (G0 Ginf τ α s : ℂ) :
    viscoelasticCoeff G0 Ginf τ α s = (G0 + Ginf * (s * τ) ^ α) / (1 + (s * τ) ^ α) := (rfl)

/-- Viscoelastic beam dynamic stiffness matrix
`K(s) = s^2 • M + Kmat + viscoelasticCoeff G0 Ginf τ α s • G`. -/
noncomputable def viscoelasticK {n : Type*} (M Kmat G : Matrix n n ℂ)
    (G0 Ginf τ α s : ℂ) : Matrix n n ℂ :=
  s ^ 2 • M + Kmat + viscoelasticCoeff G0 Ginf τ α s • G

/-- Definitional expansion of `viscoelasticK`. -/
theorem viscoelasticK_def {n : Type*} (M Kmat G : Matrix n n ℂ)
    (G0 Ginf τ α s : ℂ) :
    viscoelasticK M Kmat G G0 Ginf τ α s =
      s ^ 2 • M + Kmat + viscoelasticCoeff G0 Ginf τ α s • G := (rfl)

/-- Entrywise formula for `viscoelasticK`. -/
@[simp, grind =]
theorem viscoelasticK_apply {n : Type*} (M Kmat G : Matrix n n ℂ)
    (G0 Ginf τ α s : ℂ) (i j : n) :
    viscoelasticK M Kmat G G0 Ginf τ α s i j =
      s ^ 2 * M i j + Kmat i j + viscoelasticCoeff G0 Ginf τ α s * G i j := by
  simp [viscoelasticK]

/-- Transfer function of the fractional viscoelastic beam model. -/
noncomputable def viscoelasticTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (M Kmat G : Matrix n n ℂ) (G0 Ginf τ α : ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ) : Matrix p m ℂ :=
  structuredTransfer (viscoelasticK M Kmat G G0 Ginf τ α) (fun _ ↦ B) (fun _ ↦ C) s

/-- Definitional expansion of `viscoelasticTransfer`. -/
theorem viscoelasticTransfer_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (M Kmat G : Matrix n n ℂ) (G0 Ginf τ α : ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ) :
    viscoelasticTransfer M Kmat G G0 Ginf τ α B C s =
      structuredTransfer (viscoelasticK M Kmat G G0 Ginf τ α) (fun _ ↦ B) (fun _ ↦ C) s := (rfl)

/-- Entrywise formula for `viscoelasticTransfer`. -/
@[simp, grind =]
theorem viscoelasticTransfer_apply {n m p : Type*} [Fintype n] [DecidableEq n]
    (M Kmat G : Matrix n n ℂ) (G0 Ginf τ α : ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ) (i : p) (j : m) :
    viscoelasticTransfer M Kmat G G0 Ginf τ α B C s i j =
      (C * (s ^ 2 • M + Kmat + viscoelasticCoeff G0 Ginf τ α s • G)⁻¹ * B) i j := by
  rw [viscoelasticTransfer_def, structuredTransfer_apply, viscoelasticK_def]

/-- Frequency-affine decomposition of `viscoelasticK`. -/
theorem viscoelasticK_eq_freqAffineMatrix {n : Type*} (M Kmat G : Matrix n n ℂ)
    (G0 Ginf τ α s : ℂ) :
    viscoelasticK M Kmat G G0 Ginf τ α s =
      freqAffineMatrix
        (fun j z ↦ if j = (0 : Fin 3) then z ^ 2
          else if j = 1 then 1 else viscoelasticCoeff G0 Ginf τ α z)
        (fun j ↦ if j = 0 then M else if j = 1 then Kmat else G) s := by
  rw [viscoelasticK_def, freqAffineMatrix_def, Fin.sum_univ_three]
  simp

/-- Petrov–Galerkin projection preserves the fractional viscoelastic stiffness structure and
scalar parameters `(G0, Ginf, τ, α)`. -/
theorem projectedK_viscoelasticK {n r : Type*} [Fintype n]
    (M Kmat G : Matrix n n ℂ) (G0 Ginf τ α : ℂ) (V W : Matrix n r ℂ) (s : ℂ) :
    projectedK (viscoelasticK M Kmat G G0 Ginf τ α) V W s =
      viscoelasticK (Wᴴ * M * V) (Wᴴ * Kmat * V) (Wᴴ * G * V) G0 Ginf τ α s := by
  simp only [projectedK_def, viscoelasticK_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Petrov–Galerkin projection of a viscoelastic beam system yields a viscoelastic beam system
with projected matrices `(Wᴴ M V, Wᴴ Kmat V, Wᴴ G V, Wᴴ B, C V)` and identical parameters. -/
theorem projected_viscoelasticTransfer {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M Kmat G : Matrix n n ℂ) (G0 Ginf τ α : ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (V W : Matrix n r ℂ) (s : ℂ) :
    structuredTransfer (projectedK (viscoelasticK M Kmat G G0 Ginf τ α) V W)
        (projectedB (fun _ ↦ B) W) (projectedC (fun _ ↦ C) V) s =
      viscoelasticTransfer (Wᴴ * M * V) (Wᴴ * Kmat * V) (Wᴴ * G * V) G0 Ginf τ α
        (Wᴴ * B) (C * V) s := by
  rw [viscoelasticTransfer_def, structuredTransfer_def, structuredTransfer_def,
    projectedK_viscoelasticK, projectedB_def, projectedC_def]

/-- `viscoelasticCoeff G0 Ginf τ α` is complex analytic at `s` whenever
`s * τ ∈ Complex.slitPlane` and `1 + (s * τ) ^ α ≠ 0`. -/
theorem analyticAt_viscoelasticCoeff {G0 Ginf τ α s : ℂ}
    (hslit : s * τ ∈ Complex.slitPlane) (hden : 1 + (s * τ) ^ α ≠ 0) :
    AnalyticAt ℂ (viscoelasticCoeff G0 Ginf τ α) s := by
  have hfun : viscoelasticCoeff G0 Ginf τ α =
      fun z ↦ (G0 + Ginf * (z * τ) ^ α) / (1 + (z * τ) ^ α) :=
    funext fun z ↦ viscoelasticCoeff_def G0 Ginf τ α z
  rw [hfun]
  have hpow : AnalyticAt ℂ (fun z ↦ (z * τ) ^ α) s :=
    analyticAt_cpow_const' (analyticAt_id.mul analyticAt_const) hslit
  exact (analyticAt_const.add (analyticAt_const.mul hpow)).div
    (analyticAt_const.add hpow) hden

/-- `viscoelasticK` is complex analytic at `s` whenever `s * τ ∈ Complex.slitPlane` and
`1 + (s * τ) ^ α ≠ 0`. -/
theorem analyticAt_viscoelasticK {n : Type*} [Fintype n] [DecidableEq n]
    (M Kmat G : Matrix n n ℂ) {G0 Ginf τ α s : ℂ}
    (hslit : s * τ ∈ Complex.slitPlane) (hden : 1 + (s * τ) ^ α ≠ 0) :
    AnalyticAt ℂ (viscoelasticK M Kmat G G0 Ginf τ α) s := by
  have hfun : viscoelasticK M Kmat G G0 Ginf τ α =
      fun z ↦ z ^ 2 • M + Kmat + viscoelasticCoeff G0 Ginf τ α z • G :=
    funext fun z ↦ viscoelasticK_def M Kmat G G0 Ginf τ α z
  rw [hfun]
  exact (((analyticAt_id.pow 2).smul analyticAt_const).add analyticAt_const).add
    ((analyticAt_viscoelasticCoeff hslit hden).smul analyticAt_const)

/-- `(viscoelasticK ... )⁻¹` is complex analytic at `s` whenever `s * τ ∈ Complex.slitPlane`,
`1 + (s * τ) ^ α ≠ 0`, and `viscoelasticK ... s` is invertible. -/
theorem analyticAt_viscoelasticK_inv {n : Type*} [Fintype n] [DecidableEq n]
    (M Kmat G : Matrix n n ℂ) {G0 Ginf τ α s : ℂ}
    (hslit : s * τ ∈ Complex.slitPlane) (hden : 1 + (s * τ) ^ α ≠ 0)
    (hs : IsUnit (viscoelasticK M Kmat G G0 Ginf τ α s)) :
    AnalyticAt ℂ (fun z ↦ (viscoelasticK M Kmat G G0 Ginf τ α z)⁻¹) s :=
  analyticAt_matrix_inv hs (analyticAt_viscoelasticK M Kmat G hslit hden)

/-- `viscoelasticTransfer` is complex analytic at `s` whenever `s * τ ∈ Complex.slitPlane`,
`1 + (s * τ) ^ α ≠ 0`, and `viscoelasticK ... s` is invertible. -/
theorem analyticAt_viscoelasticTransfer {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (M Kmat G : Matrix n n ℂ) {G0 Ginf τ α : ℂ}
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) {s : ℂ}
    (hslit : s * τ ∈ Complex.slitPlane) (hden : 1 + (s * τ) ^ α ≠ 0)
    (hs : IsUnit (viscoelasticK M Kmat G G0 Ginf τ α s)) :
    AnalyticAt ℂ (viscoelasticTransfer M Kmat G G0 Ginf τ α B C) s := by
  have hfun : viscoelasticTransfer M Kmat G G0 Ginf τ α B C =
      structuredTransfer (viscoelasticK M Kmat G G0 Ginf τ α) (fun _ ↦ B) (fun _ ↦ C) :=
    funext fun z ↦ viscoelasticTransfer_def M Kmat G G0 Ginf τ α B C z
  rw [hfun]
  exact structuredTransfer_analyticAt hs
    (analyticAt_viscoelasticK_inv M Kmat G hslit hden hs)
    analyticAt_const analyticAt_const

/-- For real parameters `(G0, Ginf, τ, α)`, `viscoelasticCoeff` commutes with complex conjugation
whenever `s * (τ : ℂ) ∈ Complex.slitPlane`. -/
theorem star_viscoelasticCoeff_ofReal (G0 Ginf τ α : ℝ) {s : ℂ}
    (hslit : s * (τ : ℂ) ∈ Complex.slitPlane) :
    star (viscoelasticCoeff G0 Ginf τ α s) = viscoelasticCoeff G0 Ginf τ α (star s) := by
  have harg : (s * (τ : ℂ)).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hslit
  have hcpow : star ((s * (τ : ℂ)) ^ (α : ℂ)) = (star s * (τ : ℂ)) ^ (α : ℂ) := by
    have h := Complex.conj_cpow (s * (τ : ℂ)) (α : ℂ) harg
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal] at h ⊢
    exact h.symm
  rw [viscoelasticCoeff_def, viscoelasticCoeff_def, Complex.star_def, map_div₀, map_add,
    map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def,
    hcpow]

/-- For real parameters `(G0, Ginf, τ, α)` and real matrices, `viscoelasticK` satisfies the
reflection principle on `{s : ℂ | s * (τ : ℂ) ∈ Complex.slitPlane}`. -/
theorem hasReflectionPrincipleOn_viscoelasticK_ofReal {n : Type*}
    (M₀ Kmat₀ Gmat₀ : Matrix n n ℝ) (G0 Ginf τ α : ℝ) :
    HasReflectionPrincipleOn
      (viscoelasticK (M₀.map Complex.ofReal) (Kmat₀.map Complex.ofReal)
        (Gmat₀.map Complex.ofReal) G0 Ginf τ α)
      {s : ℂ | s * (τ : ℂ) ∈ Complex.slitPlane} := by
  intro s hs
  rw [viscoelasticK_def, viscoelasticK_def, map_star_add, map_star_add, map_star_smul,
    map_star_smul, map_star_ofReal, map_star_ofReal, map_star_ofReal, star_pow,
    star_viscoelasticCoeff_ofReal G0 Ginf τ α hs]

/-- For real parameters `(G0, Ginf, τ, α)` and real matrices, `viscoelasticTransfer` satisfies the
reflection principle on `{s : ℂ | s * (τ : ℂ) ∈ Complex.slitPlane}`. -/
theorem hasReflectionPrincipleOn_viscoelasticTransfer_ofReal {n m p : Type*}
    [Fintype n] [DecidableEq n]
    (M₀ Kmat₀ Gmat₀ : Matrix n n ℝ) (G0 Ginf τ α : ℝ)
    (B₀ : Matrix n m ℝ) (C₀ : Matrix p n ℝ) :
    HasReflectionPrincipleOn
      (viscoelasticTransfer (M₀.map Complex.ofReal) (Kmat₀.map Complex.ofReal)
        (Gmat₀.map Complex.ofReal) G0 Ginf τ α (B₀.map Complex.ofReal)
        (C₀.map Complex.ofReal))
      {s : ℂ | s * (τ : ℂ) ∈ Complex.slitPlane} := by
  have hfun :
      viscoelasticTransfer (M₀.map Complex.ofReal) (Kmat₀.map Complex.ofReal)
        (Gmat₀.map Complex.ofReal) G0 Ginf τ α (B₀.map Complex.ofReal)
        (C₀.map Complex.ofReal) =
      structuredTransfer
        (viscoelasticK (M₀.map Complex.ofReal) (Kmat₀.map Complex.ofReal)
          (Gmat₀.map Complex.ofReal) G0 Ginf τ α)
        (fun _ ↦ B₀.map Complex.ofReal) (fun _ ↦ C₀.map Complex.ofReal) :=
    funext fun z ↦ viscoelasticTransfer_def _ _ _ _ _ _ _ _ _ z
  rw [hfun]
  exact hasReflectionPrincipleOn_structuredTransfer
    (hasReflectionPrincipleOn_viscoelasticK_ofReal M₀ Kmat₀ Gmat₀ G0 Ginf τ α)
    ((hasReflectionPrinciple_const_ofReal B₀).hasReflectionPrincipleOn _)
    ((hasReflectionPrinciple_const_ofReal C₀).hasReflectionPrincipleOn _)

end ViscoelasticBeam

/-! ### 6. Radio Frequency Gun Square-Root Model -/

section RFGun

/-- Square-root frequency factor `(s^2 - σ^2)^(1/2)` appearing in the RF gun waveguide terms. -/
noncomputable def rfGunSqrt (σ : ℝ) (s : ℂ) : ℂ :=
  (s ^ 2 - (σ : ℂ) ^ 2) ^ ((1 / 2 : ℂ))

/-- Definitional expansion of `rfGunSqrt`. -/
theorem rfGunSqrt_def (σ : ℝ) (s : ℂ) :
    rfGunSqrt σ s = (s ^ 2 - (σ : ℂ) ^ 2) ^ ((1 / 2 : ℂ)) := (rfl)

/-- RF gun dynamic stiffness matrix
`K(s) = s^2 • M + (I * rfGunSqrt σ1 s) • W1 + (I * rfGunSqrt σ2 s) • W2 + Kmat`. -/
noncomputable def rfGunK {n : Type*} (M W1 W2 Kmat : Matrix n n ℂ) (σ1 σ2 : ℝ) (s : ℂ) :
    Matrix n n ℂ :=
  s ^ 2 • M + (Complex.I * rfGunSqrt σ1 s) • W1 + (Complex.I * rfGunSqrt σ2 s) • W2 + Kmat

/-- Definitional expansion of `rfGunK`. -/
theorem rfGunK_def {n : Type*} (M W1 W2 Kmat : Matrix n n ℂ) (σ1 σ2 : ℝ) (s : ℂ) :
    rfGunK M W1 W2 Kmat σ1 σ2 s =
      s ^ 2 • M + (Complex.I * rfGunSqrt σ1 s) • W1 + (Complex.I * rfGunSqrt σ2 s) • W2 +
        Kmat := (rfl)

/-- Entrywise formula for `rfGunK`. -/
@[simp, grind =]
theorem rfGunK_apply {n : Type*} (M W1 W2 Kmat : Matrix n n ℂ) (σ1 σ2 : ℝ) (s : ℂ)
    (i j : n) :
    rfGunK M W1 W2 Kmat σ1 σ2 s i j =
      s ^ 2 * M i j + (Complex.I * rfGunSqrt σ1 s) * W1 i j +
        (Complex.I * rfGunSqrt σ2 s) * W2 i j + Kmat i j := by
  simp [rfGunK]

/-- Transfer function of the radio frequency gun model. -/
noncomputable def rfGunTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (M W1 W2 Kmat : Matrix n n ℂ) (σ1 σ2 : ℝ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ) : Matrix p m ℂ :=
  structuredTransfer (rfGunK M W1 W2 Kmat σ1 σ2) (fun _ ↦ B) (fun _ ↦ C) s

/-- Definitional expansion of `rfGunTransfer`. -/
theorem rfGunTransfer_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (M W1 W2 Kmat : Matrix n n ℂ) (σ1 σ2 : ℝ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ) :
    rfGunTransfer M W1 W2 Kmat σ1 σ2 B C s =
      structuredTransfer (rfGunK M W1 W2 Kmat σ1 σ2) (fun _ ↦ B) (fun _ ↦ C) s := (rfl)

/-- Entrywise formula for `rfGunTransfer`. -/
@[simp, grind =]
theorem rfGunTransfer_apply {n m p : Type*} [Fintype n] [DecidableEq n]
    (M W1 W2 Kmat : Matrix n n ℂ) (σ1 σ2 : ℝ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (s : ℂ) (i : p) (j : m) :
    rfGunTransfer M W1 W2 Kmat σ1 σ2 B C s i j =
      (C * (s ^ 2 • M + (Complex.I * rfGunSqrt σ1 s) • W1 +
        (Complex.I * rfGunSqrt σ2 s) • W2 + Kmat)⁻¹ * B) i j := by
  rw [rfGunTransfer_def, structuredTransfer_apply, rfGunK_def]

/-- Frequency-affine decomposition of `rfGunK`. -/
theorem rfGunK_eq_freqAffineMatrix {n : Type*} (M W1 W2 Kmat : Matrix n n ℂ)
    (σ1 σ2 : ℝ) (s : ℂ) :
    rfGunK M W1 W2 Kmat σ1 σ2 s =
      freqAffineMatrix
        (fun j z ↦ if j = (0 : Fin 4) then z ^ 2
          else if j = 1 then Complex.I * rfGunSqrt σ1 z
          else if j = 2 then Complex.I * rfGunSqrt σ2 z else 1)
        (fun j ↦ if j = 0 then M else if j = 1 then W1 else if j = 2 then W2 else Kmat) s := by
  rw [rfGunK_def, freqAffineMatrix_def, Fin.sum_univ_four]
  simp [add_assoc]

/-- Petrov–Galerkin projection preserves the RF gun stiffness structure and cutoff frequencies
`σ1, σ2`. -/
theorem projectedK_rfGunK {n r : Type*} [Fintype n]
    (M W1 W2 Kmat : Matrix n n ℂ) (σ1 σ2 : ℝ) (V W : Matrix n r ℂ) (s : ℂ) :
    projectedK (rfGunK M W1 W2 Kmat σ1 σ2) V W s =
      rfGunK (Wᴴ * M * V) (Wᴴ * W1 * V) (Wᴴ * W2 * V) (Wᴴ * Kmat * V) σ1 σ2 s := by
  simp only [projectedK_def, rfGunK_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Petrov–Galerkin projection of an RF gun system yields an RF gun system with projected matrices
and identical cutoff parameters `(σ1, σ2)`. -/
theorem projected_rfGunTransfer {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M W1 W2 Kmat : Matrix n n ℂ) (σ1 σ2 : ℝ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (V W : Matrix n r ℂ) (s : ℂ) :
    structuredTransfer (projectedK (rfGunK M W1 W2 Kmat σ1 σ2) V W)
        (projectedB (fun _ ↦ B) W) (projectedC (fun _ ↦ C) V) s =
      rfGunTransfer (Wᴴ * M * V) (Wᴴ * W1 * V) (Wᴴ * W2 * V) (Wᴴ * Kmat * V)
        σ1 σ2 (Wᴴ * B) (C * V) s := by
  rw [rfGunTransfer_def, structuredTransfer_def, structuredTransfer_def,
    projectedK_rfGunK, projectedB_def, projectedC_def]

/-- `rfGunSqrt σ` is complex analytic at `s` whenever `s^2 - σ^2 ∈ Complex.slitPlane`. -/
theorem analyticAt_rfGunSqrt {σ : ℝ} {s : ℂ}
    (hslit : s ^ 2 - (σ : ℂ) ^ 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (rfGunSqrt σ) s := by
  have hfun : rfGunSqrt σ = fun z ↦ (z ^ 2 - (σ : ℂ) ^ 2) ^ ((1 / 2 : ℂ)) :=
    funext fun z ↦ rfGunSqrt_def σ z
  rw [hfun]
  exact analyticAt_cpow_const' ((analyticAt_id.pow 2).sub analyticAt_const) hslit

/-- `rfGunK` is complex analytic at `s` whenever both `s^2 - σ1^2` and `s^2 - σ2^2` lie in
`Complex.slitPlane`. -/
theorem analyticAt_rfGunK {n : Type*} [Fintype n] [DecidableEq n]
    (M W1 W2 Kmat : Matrix n n ℂ) {σ1 σ2 : ℝ} {s : ℂ}
    (h1 : s ^ 2 - (σ1 : ℂ) ^ 2 ∈ Complex.slitPlane)
    (h2 : s ^ 2 - (σ2 : ℂ) ^ 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (rfGunK M W1 W2 Kmat σ1 σ2) s := by
  have hfun : rfGunK M W1 W2 Kmat σ1 σ2 =
      fun z ↦ z ^ 2 • M + (Complex.I * rfGunSqrt σ1 z) • W1 +
        (Complex.I * rfGunSqrt σ2 z) • W2 + Kmat :=
    funext fun z ↦ rfGunK_def M W1 W2 Kmat σ1 σ2 z
  rw [hfun]
  have hs1 : AnalyticAt ℂ (fun z ↦ Complex.I * rfGunSqrt σ1 z) s :=
    analyticAt_const.mul (analyticAt_rfGunSqrt h1)
  have hs2 : AnalyticAt ℂ (fun z ↦ Complex.I * rfGunSqrt σ2 z) s :=
    analyticAt_const.mul (analyticAt_rfGunSqrt h2)
  exact ((((analyticAt_id.pow 2).smul analyticAt_const).add (hs1.smul analyticAt_const)).add
    (hs2.smul analyticAt_const)).add analyticAt_const

/-- `(rfGunK ...)⁻¹` is complex analytic at `s` whenever `s^2 - σ1^2, s^2 - σ2^2 ∈ slitPlane`
and `rfGunK ... s` is invertible. -/
theorem analyticAt_rfGunK_inv {n : Type*} [Fintype n] [DecidableEq n]
    (M W1 W2 Kmat : Matrix n n ℂ) {σ1 σ2 : ℝ} {s : ℂ}
    (h1 : s ^ 2 - (σ1 : ℂ) ^ 2 ∈ Complex.slitPlane)
    (h2 : s ^ 2 - (σ2 : ℂ) ^ 2 ∈ Complex.slitPlane)
    (hs : IsUnit (rfGunK M W1 W2 Kmat σ1 σ2 s)) :
    AnalyticAt ℂ (fun z ↦ (rfGunK M W1 W2 Kmat σ1 σ2 z)⁻¹) s :=
  analyticAt_matrix_inv hs (analyticAt_rfGunK M W1 W2 Kmat h1 h2)

/-- `rfGunTransfer` is complex analytic at `s` whenever `s^2 - σ1^2, s^2 - σ2^2 ∈ slitPlane`
and `rfGunK ... s` is invertible. -/
theorem analyticAt_rfGunTransfer {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (M W1 W2 Kmat : Matrix n n ℂ) {σ1 σ2 : ℝ}
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) {s : ℂ}
    (h1 : s ^ 2 - (σ1 : ℂ) ^ 2 ∈ Complex.slitPlane)
    (h2 : s ^ 2 - (σ2 : ℂ) ^ 2 ∈ Complex.slitPlane)
    (hs : IsUnit (rfGunK M W1 W2 Kmat σ1 σ2 s)) :
    AnalyticAt ℂ (rfGunTransfer M W1 W2 Kmat σ1 σ2 B C) s := by
  have hfun : rfGunTransfer M W1 W2 Kmat σ1 σ2 B C =
      structuredTransfer (rfGunK M W1 W2 Kmat σ1 σ2) (fun _ ↦ B) (fun _ ↦ C) :=
    funext fun z ↦ rfGunTransfer_def M W1 W2 Kmat σ1 σ2 B C z
  rw [hfun]
  exact structuredTransfer_analyticAt hs (analyticAt_rfGunK_inv M W1 W2 Kmat h1 h2 hs)
    analyticAt_const analyticAt_const

private lemma complex_I_mul_nonpos_cpow_half {r : ℝ} (hr : r ≤ 0) :
    Complex.I * ((r : ℂ) ^ ((1 / 2 : ℂ))) = -(Real.sqrt (-r) : ℂ) := by
  rw [Complex.ofReal_cpow_of_nonpos hr]
  have hnonneg : 0 ≤ -r := neg_nonneg.2 hr
  have hrpow : (-(r : ℂ)) ^ ((1 / 2 : ℂ)) = (Real.sqrt (-r) : ℂ) := by
    rw [← Complex.ofReal_neg, Real.sqrt_eq_rpow,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hnonneg (1 / 2 : ℝ)]
  have hexp : Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    have hmul : (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by ring
    rw [hmul]
    exact Complex.exp_pi_div_two_mul_I
  rw [hrpow, hexp]
  calc Complex.I * ((Real.sqrt (-r) : ℂ) * Complex.I)
      = (Complex.I * Complex.I) * (Real.sqrt (-r) : ℂ) := by ring
    _ = -(Real.sqrt (-r) : ℂ) := by rw [Complex.I_mul_I]; ring

/-- Along the imaginary axis `s = I * ω` (`ω : ℝ`), the RF gun factor `I * rfGunSqrt σ (I * ω)`
evaluates to the real scalar `-√(ω^2 + σ^2)`. -/
theorem rfGun_mul_sqrt_im_axis (σ ω : ℝ) :
    Complex.I * rfGunSqrt σ (Complex.I * (ω : ℂ)) = -(Real.sqrt (ω ^ 2 + σ ^ 2) : ℂ) := by
  rw [rfGunSqrt_def]
  have hsq : (Complex.I * (ω : ℂ)) ^ 2 - (σ : ℂ) ^ 2 =
      ((-(ω ^ 2 + σ ^ 2) : ℝ) : ℂ) := by
    calc (Complex.I * (ω : ℂ)) ^ 2 - (σ : ℂ) ^ 2
        = (Complex.I ^ 2) * (ω : ℂ) ^ 2 - (σ : ℂ) ^ 2 := by ring
      _ = -((ω : ℂ) ^ 2) - (σ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = ((-(ω ^ 2 + σ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hr : -(ω ^ 2 + σ ^ 2) ≤ 0 := neg_nonpos.2 (add_nonneg (sq_nonneg ω) (sq_nonneg σ))
  rw [hsq, complex_I_mul_nonpos_cpow_half hr, neg_neg]

/-- On the imaginary axis `s = I * ω`, `rfGunK` with real matrices equals the lift of a purely
real matrix. -/
theorem rfGunK_im_axis_ofReal {n : Type*} (M₀ W1₀ W2₀ Kmat₀ : Matrix n n ℝ)
    (σ1 σ2 ω : ℝ) :
    rfGunK (M₀.map Complex.ofReal) (W1₀.map Complex.ofReal) (W2₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) σ1 σ2 (Complex.I * (ω : ℂ)) =
      ((-(ω ^ 2)) • M₀ - Real.sqrt (ω ^ 2 + σ1 ^ 2) • W1₀ -
        Real.sqrt (ω ^ 2 + σ2 ^ 2) • W2₀ + Kmat₀).map Complex.ofReal := by
  have hiw : (Complex.I * (ω : ℂ)) ^ 2 = ((-(ω ^ 2) : ℝ) : ℂ) := by
    calc (Complex.I * (ω : ℂ)) ^ 2
        = (Complex.I ^ 2) * (ω : ℂ) ^ 2 := by ring
      _ = ((-(ω ^ 2) : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [rfGunK_def, hiw, rfGun_mul_sqrt_im_axis σ1 ω, rfGun_mul_sqrt_im_axis σ2 ω]
  ext i j
  simp [sub_eq_add_neg]

private lemma map_ofReal_mul {p q r : Type*} [Fintype q]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_inv {p : Type*} [Fintype p] [DecidableEq p] (M : Matrix p p ℝ) :
    (M⁻¹).map Complex.ofReal = (M.map Complex.ofReal)⁻¹ := by
  have hmap : ∀ X : Matrix p p ℝ, X.map Complex.ofRealHom = X.map Complex.ofReal :=
    fun X ↦ by ext i j; rfl
  by_cases hM : IsUnit M.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    calc M.map Complex.ofReal * (M⁻¹).map Complex.ofReal
        = (M * M⁻¹).map Complex.ofReal := (map_ofReal_mul M M⁻¹).symm
      _ = (1 : Matrix p p ℝ).map Complex.ofReal := by rw [Matrix.mul_nonsing_inv M hM]
      _ = 1 := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hM' : ¬ IsUnit (M.map Complex.ofReal).det := by
      have hdet : (M.map Complex.ofReal).det = Complex.ofRealHom M.det := by
        rw [← hmap]; exact (RingHom.map_det Complex.ofRealHom M).symm
      rw [hdet]
      intro hu
      exact hM (isUnit_iff_ne_zero.2 fun hz ↦
        (isUnit_iff_ne_zero.1 hu) (by rw [hz, map_zero]))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hM']
    ext i j; simp

/-- On the imaginary axis `s = I * ω`, `rfGunTransfer` with real matrices equals the lift of a
purely real matrix. -/
theorem rfGunTransfer_im_axis_ofReal {n m p : Type*} [Fintype n] [DecidableEq n]
    (M₀ W1₀ W2₀ Kmat₀ : Matrix n n ℝ) (σ1 σ2 : ℝ)
    (B₀ : Matrix n m ℝ) (C₀ : Matrix p n ℝ) (ω : ℝ) :
    rfGunTransfer (M₀.map Complex.ofReal) (W1₀.map Complex.ofReal) (W2₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) σ1 σ2 (B₀.map Complex.ofReal) (C₀.map Complex.ofReal)
        (Complex.I * (ω : ℂ)) =
      (C₀ * ((-(ω ^ 2)) • M₀ - Real.sqrt (ω ^ 2 + σ1 ^ 2) • W1₀ -
        Real.sqrt (ω ^ 2 + σ2 ^ 2) • W2₀ + Kmat₀)⁻¹ * B₀).map Complex.ofReal := by
  rw [rfGunTransfer_def, structuredTransfer_def, rfGunK_im_axis_ofReal, ← map_ofReal_inv,
    ← map_ofReal_mul, ← map_ofReal_mul]

/-- With real matrices, `rfGunK` satisfies the reflection principle along the imaginary axis
`{s : ℂ | s.re = 0}`. -/
theorem hasReflectionPrincipleOn_rfGunK_im_axis_ofReal {n : Type*}
    (M₀ W1₀ W2₀ Kmat₀ : Matrix n n ℝ) (σ1 σ2 : ℝ) :
    HasReflectionPrincipleOn
      (rfGunK (M₀.map Complex.ofReal) (W1₀.map Complex.ofReal) (W2₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) σ1 σ2)
      {s : ℂ | s.re = 0} := by
  intro s hs
  have hre : s.re = 0 := hs
  have hs_eq : s = Complex.I * (s.im : ℂ) := by
    apply Complex.ext
    · simp [hre]
    · simp
  have hstar_eq : star s = Complex.I * ((-s.im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hre]
    · simp
  have hlhs :
      (rfGunK (M₀.map Complex.ofReal) (W1₀.map Complex.ofReal) (W2₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) σ1 σ2 s).map star =
      ((-(s.im ^ 2)) • M₀ - Real.sqrt (s.im ^ 2 + σ1 ^ 2) • W1₀ -
        Real.sqrt (s.im ^ 2 + σ2 ^ 2) • W2₀ + Kmat₀).map Complex.ofReal := by
    conv_lhs => rw [hs_eq]
    rw [rfGunK_im_axis_ofReal, map_star_ofReal]
  have hrhs :
      rfGunK (M₀.map Complex.ofReal) (W1₀.map Complex.ofReal) (W2₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) σ1 σ2 (star s) =
      ((-(s.im ^ 2)) • M₀ - Real.sqrt (s.im ^ 2 + σ1 ^ 2) • W1₀ -
        Real.sqrt (s.im ^ 2 + σ2 ^ 2) • W2₀ + Kmat₀).map Complex.ofReal := by
    rw [hstar_eq, rfGunK_im_axis_ofReal, neg_sq]
  exact hlhs.trans hrhs.symm

/-- With real matrices, `rfGunTransfer` satisfies the reflection principle along the imaginary
axis `{s : ℂ | s.re = 0}`. -/
theorem hasReflectionPrincipleOn_rfGunTransfer_im_axis_ofReal {n m p : Type*}
    [Fintype n] [DecidableEq n]
    (M₀ W1₀ W2₀ Kmat₀ : Matrix n n ℝ) (σ1 σ2 : ℝ)
    (B₀ : Matrix n m ℝ) (C₀ : Matrix p n ℝ) :
    HasReflectionPrincipleOn
      (rfGunTransfer (M₀.map Complex.ofReal) (W1₀.map Complex.ofReal) (W2₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) σ1 σ2 (B₀.map Complex.ofReal) (C₀.map Complex.ofReal))
      {s : ℂ | s.re = 0} := by
  have hfun :
      rfGunTransfer (M₀.map Complex.ofReal) (W1₀.map Complex.ofReal) (W2₀.map Complex.ofReal)
        (Kmat₀.map Complex.ofReal) σ1 σ2 (B₀.map Complex.ofReal) (C₀.map Complex.ofReal) =
      structuredTransfer
        (rfGunK (M₀.map Complex.ofReal) (W1₀.map Complex.ofReal) (W2₀.map Complex.ofReal)
          (Kmat₀.map Complex.ofReal) σ1 σ2)
        (fun _ ↦ B₀.map Complex.ofReal) (fun _ ↦ C₀.map Complex.ofReal) :=
    funext fun z ↦ rfGunTransfer_def _ _ _ _ _ _ _ _ z
  rw [hfun]
  exact hasReflectionPrincipleOn_structuredTransfer
    (hasReflectionPrincipleOn_rfGunK_im_axis_ofReal M₀ W1₀ W2₀ Kmat₀ σ1 σ2)
    ((hasReflectionPrinciple_const_ofReal B₀).hasReflectionPrincipleOn _)
    ((hasReflectionPrinciple_const_ofReal C₀).hasReflectionPrincipleOn _)

end RFGun

/-! ### 7. Frequency-Domain Error Metrics -/

section ErrorMetrics

variable {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]

/-- Pointwise relative approximation error `‖H(i ω) - Hr(i ω)‖₂ / ‖H(i ω)‖₂`. -/
noncomputable def pointwiseRelErr (H Hr : ℂ → Matrix p m ℂ) (ω : ℝ) : ℝ :=
  ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖ / ‖H (Complex.I * (ω : ℂ))‖

/-- Definitional expansion of `pointwiseRelErr`. -/
theorem pointwiseRelErr_def (H Hr : ℂ → Matrix p m ℂ) (ω : ℝ) :
    pointwiseRelErr H Hr ω =
      ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖ / ‖H (Complex.I * (ω : ℂ))‖ := (rfl)

/-- Local relative `L_inf` approximation error over a frequency set `Ω`:
`(⨆ ω ∈ Ω, ‖H(i ω) - Hr(i ω)‖₂) / (⨆ ω ∈ Ω, ‖H(i ω)‖₂)`. -/
noncomputable def localLInfRelErr (H Hr : ℂ → Matrix p m ℂ) (Ω : Set ℝ) : ℝ :=
  (⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖) /
    (⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ))‖)

/-- Definitional expansion of `localLInfRelErr`. -/
theorem localLInfRelErr_def (H Hr : ℂ → Matrix p m ℂ) (Ω : Set ℝ) :
    localLInfRelErr H Hr Ω =
      (⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖) /
        (⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ))‖) := (rfl)

/-- Pointwise relative error is always nonnegative. -/
theorem pointwiseRelErr_nonneg (H Hr : ℂ → Matrix p m ℂ) (ω : ℝ) :
    0 ≤ pointwiseRelErr H Hr ω :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Local `L_inf` relative error is always nonnegative. -/
theorem localLInfRelErr_nonneg (H Hr : ℂ → Matrix p m ℂ) (Ω : Set ℝ) :
    0 ≤ localLInfRelErr H Hr Ω :=
  div_nonneg
    (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)

/-- Pointwise relative error vanishes at any interpolation frequency `ω` where
`H(i ω) = Hr(i ω)`. -/
theorem pointwiseRelErr_eq_zero_of_eq (H Hr : ℂ → Matrix p m ℂ) {ω : ℝ}
    (heq : H (Complex.I * (ω : ℂ)) = Hr (Complex.I * (ω : ℂ))) :
    pointwiseRelErr H Hr ω = 0 := by
  simp [pointwiseRelErr_def, heq]

/-- If a projected structured transfer function matches the full system at `s = I * ω`, then the
pointwise relative error at `ω` vanishes. -/
theorem pointwiseRelErr_structuredTransfer_projected_eq_zero {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ)
    (V W : Matrix n r ℂ) {ω : ℝ}
    (hK : IsUnit (K (Complex.I * (ω : ℂ))))
    (hKr : IsUnit (projectedK K V W (Complex.I * (ω : ℂ))))
    (hrange : LinearMap.range ((K (Complex.I * (ω : ℂ)))⁻¹ * B (Complex.I * (ω : ℂ))).mulVecLin ≤
      LinearMap.range V.mulVecLin) :
    pointwiseRelErr (structuredTransfer K B C)
      (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) ω = 0 :=
  pointwiseRelErr_eq_zero_of_eq _ _
    (structuredTransfer_eq_projected_right K B C V W (Complex.I * (ω : ℂ)) hK hKr hrange)

/-- Local `L_inf` relative error vanishes whenever `H(i ω) = Hr(i ω)` everywhere on `Ω`. -/
theorem localLInfRelErr_eq_zero_of_eqOn (H Hr : ℂ → Matrix p m ℂ) {Ω : Set ℝ}
    (heq : ∀ ω ∈ Ω, H (Complex.I * (ω : ℂ)) = Hr (Complex.I * (ω : ℂ))) :
    localLInfRelErr H Hr Ω = 0 := by
  have hnum : (⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖) = 0 := by
    apply le_antisymm
    · refine Real.iSup_le (fun ω ↦ Real.iSup_le (fun hω ↦ ?_) le_rfl) le_rfl
      simp [heq ω hω]
    · exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  rw [localLInfRelErr_def, hnum, zero_div]

private lemma bddAbove_biSup_of_bddAbove_image {f : ℝ → ℝ} {Ω : Set ℝ}
    (hbdd : BddAbove (f '' Ω)) :
    BddAbove (Set.range fun ω ↦ ⨆ (_ : ω ∈ Ω), f ω) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨ω, rfl⟩
  dsimp only
  by_cases hω : ω ∈ Ω
  · rw [ciSup_pos (f := fun _ ↦ f ω) hω]
    exact le_trans (hM ⟨ω, hω, rfl⟩) (le_max_left M 0)
  · rw [ciSup_neg (f := fun _ ↦ f ω) hω, Real.sSup_empty]
    exact le_max_right M 0

private lemma le_biSup_of_mem {f : ℝ → ℝ} {Ω : Set ℝ}
    (hbdd : BddAbove (f '' Ω)) {ω : ℝ} (hω : ω ∈ Ω) :
    f ω ≤ ⨆ ω' ∈ Ω, f ω' := by
  have hrange : BddAbove (Set.range fun ω' ↦ ⨆ (_ : ω' ∈ Ω), f ω') :=
    bddAbove_biSup_of_bddAbove_image hbdd
  calc f ω = ⨆ (_ : ω ∈ Ω), f ω := (ciSup_pos (f := fun _ ↦ f ω) hω).symm
    _ ≤ ⨆ ω' ∈ Ω, f ω' := le_ciSup hrange ω

/-- Pointwise bound `‖H(i ω) - Hr(i ω)‖₂ ≤ ε * ‖H(i ω)‖₂` on `Ω` yields
`localLInfRelErr H Hr Ω ≤ ε`, guarded against totalized supremum and division-by-zero defaults. -/
theorem localLInfRelErr_le_of_forall_norm_sub_le (H Hr : ℂ → Matrix p m ℂ) {Ω : Set ℝ}
    {ε : ℝ} (hbdd : BddAbove ((fun ω : ℝ ↦ ‖H (Complex.I * (ω : ℂ))‖) '' Ω))
    (hpos : 0 < ⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ))‖)
    (hε : 0 ≤ ε)
    (hbound : ∀ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖ ≤
      ε * ‖H (Complex.I * (ω : ℂ))‖) :
    localLInfRelErr H Hr Ω ≤ ε := by
  have hden_nonneg : 0 ≤ ⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ))‖ := hpos.le
  have hnum_le :
      (⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖) ≤
        ε * (⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ))‖) := by
    refine Real.iSup_le (fun ω ↦ Real.iSup_le (fun hω ↦ ?_) (mul_nonneg hε hden_nonneg))
      (mul_nonneg hε hden_nonneg)
    calc ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖
        ≤ ε * ‖H (Complex.I * (ω : ℂ))‖ := hbound ω hω
      _ ≤ ε * (⨆ ω' ∈ Ω, ‖H (Complex.I * (ω' : ℂ))‖) :=
          mul_le_mul_of_nonneg_left (le_biSup_of_mem hbdd hω) hε
  rw [localLInfRelErr_def, div_le_iff₀ hpos]
  exact hnum_le

/-- Uniform pointwise relative error bound `pointwiseRelErr H Hr ω ≤ ε` on `Ω` implies
`localLInfRelErr H Hr Ω ≤ ε` when `H(i ω) ≠ 0` on `Ω`, `‖H‖₂` is bounded above on `Ω`, and
`0 < ⨆ ω ∈ Ω, ‖H(i ω)‖₂`. -/
theorem localLInfRelErr_le_of_pointwiseRelErr_le (H Hr : ℂ → Matrix p m ℂ) {Ω : Set ℝ}
    {ε : ℝ} (hbdd : BddAbove ((fun ω : ℝ ↦ ‖H (Complex.I * (ω : ℂ))‖) '' Ω))
    (hpos : 0 < ⨆ ω ∈ Ω, ‖H (Complex.I * (ω : ℂ))‖)
    (hne : ∀ ω ∈ Ω, H (Complex.I * (ω : ℂ)) ≠ 0)
    (hε : 0 ≤ ε)
    (hbound : ∀ ω ∈ Ω, pointwiseRelErr H Hr ω ≤ ε) :
    localLInfRelErr H Hr Ω ≤ ε := by
  refine localLInfRelErr_le_of_forall_norm_sub_le H Hr hbdd hpos hε fun ω hω ↦ ?_
  have hnorm_pos : 0 < ‖H (Complex.I * (ω : ℂ))‖ := norm_pos_iff.2 (hne ω hω)
  have hp := hbound ω hω
  rw [pointwiseRelErr_def, div_le_iff₀ hnorm_pos] at hp
  exact hp

/-- Lower bound for `localLInfRelErr` by the normalized error at any frequency `ω ∈ Ω`, provided
the numerator error is bounded above on `Ω`. -/
theorem norm_sub_div_iSup_le_localLInfRelErr (H Hr : ℂ → Matrix p m ℂ) {Ω : Set ℝ}
    (hbddNum :
      BddAbove ((fun ω : ℝ ↦ ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖) '' Ω))
    {ω : ℝ} (hω : ω ∈ Ω) :
    ‖H (Complex.I * (ω : ℂ)) - Hr (Complex.I * (ω : ℂ))‖ /
        (⨆ ω' ∈ Ω, ‖H (Complex.I * (ω' : ℂ))‖) ≤
      localLInfRelErr H Hr Ω := by
  rw [localLInfRelErr_def]
  exact div_le_div_of_nonneg_right
    (le_biSup_of_mem hbddNum hω)
    (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)

end ErrorMetrics

end Papers.arxiv_2305_10806
