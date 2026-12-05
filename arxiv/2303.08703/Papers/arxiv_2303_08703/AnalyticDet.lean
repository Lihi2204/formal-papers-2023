module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. A. Veliev, "On the differential
   operators of odd order with PT-symmetric periodic matrix coefficients", arXiv:2303.08703,
   https://arxiv.org/abs/2303.08703. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2303_08703.FirstOrderSystem

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2303_08703.WholeLineMaximal
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Characteristic Determinant, Holomorphicity, and High-Energy Non-Vanishing

Defines the Floquet characteristic determinant `charDet`, establishes joint continuity and entire
complex holomorphicity in `lam` via the Duhamel Fréchet derivative of `TauCeti.dysonSeriesLeft`,
and proves uniform high-energy non-vanishing on the imaginary axis under standard Lean axioms.

## Main declarations

* `charDet`, `charDet_def`, `charDet_eq_zero_iff`, `charDet_add_two_pi`,
  `charDet_eq_det_fundMatrixSol`: determinant `det (X(1, λ) - e^{it} I)` and Floquet multipliers.
* `continuous_fundMatrix_prod`, `continuous_fundMatrix_apply`, `continuous_fundMatrix_lam`,
  `continuous_charDet`, `continuous_charDet_lam`: joint continuity in `(t, λ)`.
* `differentiable_fundMatrix_apply`, `differentiable_fundMatrix_one`, `differentiable_charDet`,
  `analyticOnNhd_charDet`: entire complex differentiability and holomorphicity.
* `im_integral_inner_I_pow_iteratedDeriv_eq_zero`, `exists_imag_forall_charDet_ne_zero`,
  `exists_charDet_ne_zero`: integration-by-parts symmetry of `(i d/dx)^n` and uniform
  non-vanishing on `{i η | η > 0}` for all `t : ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 241–255, 272–280,
  290–305): characteristic equations `Eq. (8)`, `Eq. (11)`, holomorphicity, and non-vanishing
  (`charDet`, `charDet_eq_zero_iff`, `analyticOnNhd_charDet`,
  `exists_imag_forall_charDet_ne_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.Operator Topology

/-! ### 1. Characteristic Determinant and Joint Continuity -/

section Continuity

private lemma continuous_matrix_of_apply_on {X I J : Type*} [TopologicalSpace X]
    [Finite I] [Finite J] {M : X → Matrix I J ℂ}
    (h : ∀ i j, Continuous (fun x ↦ M x i j)) : Continuous M := by
  cases nonempty_fintype I; cases nonempty_fintype J
  exact (⟨⟨Matrix.of, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
    (I → J → ℂ) →ₗ[ℂ] Matrix I J ℂ).continuous_of_finiteDimensional.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ h i j)

private lemma continuous_companionMat_prod {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) :
    Continuous (fun q : ℂ × ℝ ↦ companionMat P q.1 q.2) := by
  refine continuous_matrix_of_apply_on fun ja kb ↦ ?_
  simp only [companionMat_apply]
  have hcont_entry : Continuous (fun x : ℝ ↦ P kb.1.rev x ja.2 kb.2) :=
    (⟨⟨fun A : Matrix (Fin m) (Fin m) ℂ ↦ A ja.2 kb.2, fun _ _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ℂ).continuous_of_finiteDimensional.comp
      (hP_cont kb.1.rev)
  by_cases hlt : ja.1.val + 1 < n
  · simp only [hlt, ↓reduceIte]
    by_cases hsub : kb.1.val = ja.1.val + 1 ∧ ja.2 = kb.2 <;>
      simp only [hsub, ↓reduceIte] <;> exact continuous_const
  · simp only [hlt, ↓reduceIte]
    refine continuous_const.mul (Continuous.sub ?_
      (continuous_const.mul (hcont_entry.comp continuous_snd)))
    by_cases hkb : kb.1.val = 0 ∧ ja.2 = kb.2
    · simpa only [hkb, and_self, ↓reduceIte] using continuous_fst
    · simpa only [hkb, ↓reduceIte] using continuous_const

/-- Characteristic determinant `det (fundMatrix P lam 1 - exp (i t) • 1)` of the monodromy
matrix at Floquet parameter `t` and spectral parameter `lam`. -/
def charDet {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (t lam : ℂ) : ℂ :=
  (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det

/-- Definitional expansion of `charDet`. -/
theorem charDet_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (t lam : ℂ) :
    charDet P t lam = (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det := by rfl

/-- Equivalence between vanishing of `charDet P t lam` and Floquet multiplier membership. -/
@[simp, grind =]
theorem charDet_eq_zero_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {t lam : ℂ} :
    charDet P t lam = 0 ↔ Complex.exp (Complex.I * t) ∈ floquetMultipliers P lam := by
  rw [charDet_def, mem_floquetMultipliers_iff]

/-- Periodicity of `charDet P · lam` under shifts by `2π`. -/
theorem charDet_add_two_pi {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (t lam : ℂ) :
    charDet P (t + 2 * Real.pi) lam = charDet P t lam := by
  rw [charDet_def, charDet_def, mul_add, Complex.exp_add,
    show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I, mul_one]

/-- Coincidence of `charDet` with the matrix fundamental-solution boundary determinant. -/
theorem charDet_eq_det_fundMatrixSol {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ r, Continuous (P r)) (t lam : ℂ) :
    charDet P t lam =
      (Matrix.of fun νa jb : Fin n × Fin m ↦
        (iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 1 -
          Complex.exp (Complex.I * t) •
            iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 0) νa.2 jb.2).det := by
  rw [charDet_def, det_fundMatrixSol_eq_det_fundMatrix_sub P hP_cont lam
    (Complex.exp (Complex.I * t))]

/-- Joint continuity of `(lam, x) ↦ fundMatrix P lam x` on `ℂ × ℝ`. -/
theorem continuous_fundMatrix_prod {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) :
    Continuous (fun q : ℂ × ℝ ↦ fundMatrix P q.1 q.2) := by
  rw [show (fun q : ℂ × ℝ ↦ fundMatrix P q.1 q.2) =
    fun q : ℂ × ℝ ↦ TauCeti.dysonSeriesLeft (companionMat P q.1) q.2 from
    funext fun q ↦ fundMatrix_def P q.1 q.2]
  exact TauCeti.continuous_parametric_dysonSeriesLeft (continuous_companionMat_prod P hP_cont)

/-- Continuity of `lam ↦ fundMatrix P lam x` for any fixed spatial point `x : ℝ`. -/
theorem continuous_fundMatrix_apply {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (x : ℝ) :
    Continuous (fun lam : ℂ ↦ fundMatrix P lam x) :=
  (continuous_fundMatrix_prod P hP_cont).comp (continuous_id.prodMk continuous_const)

/-- Continuity of the monodromy matrix `lam ↦ fundMatrix P lam 1`. -/
theorem continuous_fundMatrix_lam {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) :
    Continuous (fun lam : ℂ ↦ fundMatrix P lam 1) :=
  continuous_fundMatrix_apply P hP_cont 1

/-- Joint continuity of `(t, lam) ↦ charDet P t lam` on `ℂ × ℂ`. -/
theorem continuous_charDet {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) :
    Continuous (fun q : ℂ × ℂ ↦ charDet P q.1 q.2) := by
  unfold charDet
  exact (Matrix.differentiable_det (n := Fin n × Fin m) (𝕜 := ℂ)).continuous.comp
    (((continuous_fundMatrix_lam P hP_cont).comp continuous_snd).sub
      ((Complex.continuous_exp.comp (continuous_const.mul continuous_fst)).smul continuous_const))

/-- Continuity of `lam ↦ charDet P t lam` for any fixed `t : ℂ`. -/
theorem continuous_charDet_lam {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (t : ℂ) :
    Continuous (charDet P t) :=
  (continuous_charDet P hP_cont).comp (continuous_const.prodMk continuous_id)

end Continuity

/-! ### 2. Complex Differentiability and Entire Analyticity -/

section Holomorphicity

private def companionLamMat (n m : ℕ) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.of fun ja kb ↦
    if ¬ (ja.1.val + 1 < n) ∧ kb.1.val = 0 ∧ ja.2 = kb.2 then (-Complex.I) ^ n else 0

private lemma companionMat_eq_zero_add_smul {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) (x : ℝ) :
    companionMat P lam x = companionMat P 0 x + lam • companionLamMat n m := by
  ext ja kb
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, companionMat_apply, companionMat_apply]
  dsimp [companionLamMat]
  by_cases hlt : ja.1.val + 1 < n
  · simp [hlt]
  · by_cases hkb : kb.1.val = 0 ∧ ja.2 = kb.2
    · simp only [hlt, ↓reduceIte, hkb, not_false_eq_true, and_self, mul_sub]; ring
    · simp [hlt, hkb]

private lemma differentiable_dysonSeriesLeft_affine {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B]
    {M₀ : ℝ → B} (hM₀ : Continuous M₀) (J : B) (x : ℝ) :
    Differentiable ℂ (fun lam : ℂ ↦ TauCeti.dysonSeriesLeft (fun s ↦ M₀ s + lam • J) x) := by
  let Jclm : ℂ →L[ℂ] B := (ContinuousLinearMap.id ℂ ℂ).smulRight J
  let M : ℂ → ℝ → B := fun z s ↦ M₀ s + z • J
  let DM : ℂ → ℝ → (ℂ →L[ℝ] B) := fun _ _ ↦ Jclm.restrictScalars ℝ
  have hM : ContinuousOn (fun q : ℂ × ℝ ↦ M q.1 q.2) (Set.univ ×ˢ Set.univ) :=
    ((hM₀.comp continuous_snd).add (continuous_fst.smul continuous_const)).continuousOn
  have hDM : ContinuousOn (fun q : ℂ × ℝ ↦ DM q.1 q.2) (Set.univ ×ˢ Set.univ) :=
    continuousOn_const
  have hderiv : ∀ p ∈ (Set.univ : Set ℂ), ∀ s : ℝ,
      HasFDerivAt (fun z : ℂ ↦ M z s) (DM p s) p := fun p _ s ↦ by
    change HasFDerivAt (fun z : ℂ ↦ M₀ s + Jclm z) (Jclm.restrictScalars ℝ) p
    exact (Jclm.hasFDerivAt.const_add (M₀ s)).restrictScalars ℝ
  intro lam
  have hreal := TauCeti.hasFDerivAt_dysonSeriesLeft (M := M) (DM := DM)
    isOpen_univ hM hDM hderiv (Set.mem_univ lam) x
  have hI : TauCeti.dysonLeftFDeriv M DM lam x Complex.I =
      Complex.I • TauCeti.dysonLeftFDeriv M DM lam x 1 := by
    have hMp : Continuous (M lam) := hM₀.add continuous_const
    have hDMp : Continuous (DM lam) := continuous_const
    rw [TauCeti.dysonLeftFDeriv_apply hMp hDMp x Complex.I,
      TauCeti.dysonLeftFDeriv_apply hMp hDMp x 1, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hclm : DM lam s Complex.I = Complex.I • DM lam s 1 := by simp [DM, Jclm]
    rw [hclm, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  exact (hreal.complexOfReal_hasFDerivAt hI).differentiableAt

/-- Complex differentiability of `lam ↦ fundMatrix P lam x` on `ℂ` for any fixed `x : ℝ`. -/
theorem differentiable_fundMatrix_apply {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (x : ℝ) :
    Differentiable ℂ (fun lam : ℂ ↦ fundMatrix P lam x) := by
  rw [show (fun lam : ℂ ↦ fundMatrix P lam x) = fun lam : ℂ ↦
      TauCeti.dysonSeriesLeft (fun s ↦ companionMat P 0 s + lam • companionLamMat n m) x by
    ext lam; rw [fundMatrix_def, funext (companionMat_eq_zero_add_smul P lam)] ]
  exact differentiable_dysonSeriesLeft_affine (continuous_companionMat P 0 hP_cont)
    (companionLamMat n m) x

/-- Complex differentiability of the monodromy matrix `lam ↦ fundMatrix P lam 1` on `ℂ`. -/
theorem differentiable_fundMatrix_one {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) :
    Differentiable ℂ (fun lam : ℂ ↦ fundMatrix P lam 1) :=
  differentiable_fundMatrix_apply P hP_cont 1

/-- Entire complex differentiability of `lam ↦ charDet P t lam` for any fixed `t : ℂ`. -/
theorem differentiable_charDet {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (t : ℂ) :
    Differentiable ℂ (charDet P t) := by
  unfold charDet
  exact (Matrix.differentiable_det (n := Fin n × Fin m) (𝕜 := ℂ)).comp
    ((differentiable_fundMatrix_one P hP_cont).sub_const _)

/-- Entire analyticity of `lam ↦ charDet P t lam` on `Set.univ` for any fixed `t : ℂ`. -/
theorem analyticOnNhd_charDet {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (t : ℂ) :
    AnalyticOnNhd ℂ (charDet P t) Set.univ := fun _ _ ↦
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Filter.Eventually.of_forall (differentiable_charDet P hP_cont t))

end Holomorphicity

/-! ### 3. Integration by Parts and Uniform High-Energy Non-Vanishing -/

section NonVanishing

private lemma integral_inner_I_smul_deriv_eq {m : ℕ} {f g : ℝ → Vec m}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Continuous (deriv f)) (hg' : Continuous (deriv g))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hf_bd : f 1 = μ • f 0) (hg_bd : g 1 = μ • g 0) :
    ∫ x in (0 : ℝ)..1, ⟪Complex.I • deriv f x, g x⟫_ℂ =
      ∫ x in (0 : ℝ)..1, ⟪f x, Complex.I • deriv g x⟫_ℂ := by
  let F : ℝ → ℂ := fun x ↦ Complex.I * ⟪f x, g x⟫_ℂ
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F
      (⟪f x, Complex.I • deriv g x⟫_ℂ - ⟪Complex.I • deriv f x, g x⟫_ℂ) x := fun x _ ↦ by
    refine (((hf x).hasDerivAt.inner ℂ (hg x).hasDerivAt).const_mul Complex.I).congr_deriv ?_
    rw [mul_add, ← inner_smul_right, inner_smul_left, Complex.conj_I, neg_mul, sub_eq_add_neg]
    ring
  have hc₁ : Continuous (fun x ↦ ⟪Complex.I • deriv f x, g x⟫_ℂ) :=
    (hf'.const_smul Complex.I).inner hg.continuous
  have hc₂ : Continuous (fun x ↦ ⟪f x, Complex.I • deriv g x⟫_ℂ) :=
    hf.continuous.inner (hg'.const_smul Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc₂.sub hc₁).intervalIntegrable 0 1)
  have hconj_eq : (starRingEnd ℂ) μ * μ = 1 := by rw [RCLike.conj_mul, hμ]; norm_num
  have hbd : F 1 - F 0 = 0 := by
    dsimp [F]
    rw [hf_bd, hg_bd, inner_smul_left, inner_smul_right,
      show Complex.I * ((starRingEnd ℂ) μ * (μ * ⟪f 0, g 0⟫_ℂ)) =
        Complex.I * (((starRingEnd ℂ) μ * μ) * ⟪f 0, g 0⟫_ℂ) by ring,
      hconj_eq, one_mul, sub_self]
  rw [hbd, intervalIntegral.integral_sub (hc₂.intervalIntegrable 0 1)
    (hc₁.intervalIntegrable 0 1), sub_eq_zero] at hftc
  exact hftc.symm

/-- For a `Cⁿ` function `y : ℝ → Vec m` satisfying `y (x + 1) = μ • y x` with `‖μ‖ = 1`, the
boundary-symmetric pairing `∫_0^1 ⟪i^n y^(n)(x), y(x)⟫ dx` is real. -/
theorem im_integral_inner_I_pow_iteratedDeriv_eq_zero {n m : ℕ} {y : ℝ → Vec m}
    (hy_diff : ∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y))
    (hy_cont_n : Continuous (iteratedDeriv n y))
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hper : ∀ x : ℝ, y (x + 1) = μ • y x) :
    (∫ x in (0 : ℝ)..1, ⟪Complex.I ^ n • iteratedDeriv n y x, y x⟫_ℂ).im = 0 := by
  have hcont_le : ∀ k : ℕ, k ≤ n → Continuous (iteratedDeriv k y) := fun k hk ↦
    (Nat.lt_or_eq_of_le hk).elim (fun h ↦ (hy_diff ⟨k, h⟩).continuous) (fun h ↦ h ▸ hy_cont_n)
  have hbd : ∀ k : ℕ, iteratedDeriv k y 1 = μ • iteratedDeriv k y 0 := fun k ↦ by
    have hshift : (fun x : ℝ ↦ y (x + 1)) = μ • y := funext hper
    simpa [iteratedDeriv_comp_add_const, iteratedDeriv_const_smul_field] using
      congrFun (congrArg (iteratedDeriv k) hshift) 0
  let I : ℕ → ℂ := fun j ↦ ∫ x in (0 : ℝ)..1,
    ⟪Complex.I ^ (n - j) • iteratedDeriv (n - j) y x, Complex.I ^ j • iteratedDeriv j y x⟫_ℂ
  have hstep : ∀ j : ℕ, j ≤ n → I j = I 0 := fun j hj ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
        have hj_lt : j < n := hj
        have hnj_lt : n - (j + 1) < n := by omega
        have hnj_eq : n - (j + 1) + 1 = n - j := by omega
        let f : ℝ → Vec m :=
          fun x ↦ Complex.I ^ (n - (j + 1)) • iteratedDeriv (n - (j + 1)) y x
        let g : ℝ → Vec m := fun x ↦ Complex.I ^ j • iteratedDeriv j y x
        have hf_diff : Differentiable ℝ f :=
          (hy_diff ⟨n - (j + 1), hnj_lt⟩).const_smul (Complex.I ^ (n - (j + 1)))
        have hg_diff : Differentiable ℝ g := (hy_diff ⟨j, hj_lt⟩).const_smul (Complex.I ^ j)
        have hf_deriv : deriv f =
            fun x ↦ Complex.I ^ (n - (j + 1)) • iteratedDeriv (n - j) y x := by
          ext x
          rw [show f = (Complex.I ^ (n - (j + 1))) • iteratedDeriv (n - (j + 1)) y by rfl,
            deriv_const_smul _ ((hy_diff ⟨n - (j + 1), hnj_lt⟩) x)]
          simp [← iteratedDeriv_succ, hnj_eq]
        have hg_deriv : deriv g = fun x ↦ Complex.I ^ j • iteratedDeriv (j + 1) y x := by
          ext x
          rw [show g = (Complex.I ^ j) • iteratedDeriv j y by rfl,
            deriv_const_smul _ ((hy_diff ⟨j, hj_lt⟩) x)]
          simp [← iteratedDeriv_succ]
        have hfc : Continuous (deriv f) := by
          rw [hf_deriv]; exact (hcont_le (n - j) (Nat.sub_le _ _)).const_smul
            (Complex.I ^ (n - (j + 1)))
        have hgc : Continuous (deriv g) := by
          rw [hg_deriv]; exact (hcont_le (j + 1) hj).const_smul (Complex.I ^ j)
        have hibp := integral_inner_I_smul_deriv_eq hf_diff hg_diff hfc hgc
          hμ (by dsimp [f]; rw [hbd, smul_comm]) (by dsimp [g]; rw [hbd, smul_comm])
        rw [show (fun x ↦ ⟪Complex.I • deriv f x, g x⟫_ℂ) = fun x ↦
              ⟪Complex.I ^ (n - j) • iteratedDeriv (n - j) y x,
                Complex.I ^ j • iteratedDeriv j y x⟫_ℂ by
              ext x; rw [hf_deriv]; dsimp only; rw [smul_smul, ← pow_succ', hnj_eq],
          show (fun x ↦ ⟪f x, Complex.I • deriv g x⟫_ℂ) = fun x ↦
              ⟪Complex.I ^ (n - (j + 1)) • iteratedDeriv (n - (j + 1)) y x,
                Complex.I ^ (j + 1) • iteratedDeriv (j + 1) y x⟫_ℂ by
              ext x; rw [hg_deriv]; dsimp only [f]; rw [smul_smul, ← pow_succ'] ] at hibp
        exact hibp.symm.trans (ih (Nat.le_of_lt hj_lt))
  have hsymm := hstep n le_rfl
  dsimp [I] at hsymm
  simp only [Nat.sub_self, pow_zero, one_smul, iteratedDeriv_zero] at hsymm
  have hconj :
      ∫ x in (0 : ℝ)..1, ⟪y x, Complex.I ^ n • iteratedDeriv n y x⟫_ℂ =
        (starRingEnd ℂ) (∫ x in (0 : ℝ)..1, ⟪Complex.I ^ n • iteratedDeriv n y x, y x⟫_ℂ) := by
    have hcont : Continuous (fun x ↦ ⟪Complex.I ^ n • iteratedDeriv n y x, y x⟫_ℂ) :=
      ((hcont_le n le_rfl).const_smul (Complex.I ^ n)).inner
        ((hcont_le 0 (Nat.zero_le n)).congr fun x ↦ by simp)
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 1)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
    rw [intervalIntegral.integral_congr (g := fun x ↦ (starRingEnd ℂ)
        ⟪Complex.I ^ n • iteratedDeriv n y x, y x⟫_ℂ) fun x _ ↦ by
      simpa only [Complex.star_def] using (inner_conj_symm _ _).symm]
    exact hcomm
  rw [hconj] at hsymm
  have him := congrArg Complex.im hsymm
  simp only [Complex.conj_im] at him
  linarith

private lemma integrableOn_sq_Ioo_of_continuous {m : ℕ} {u : ℝ → Vec m} (hu : Continuous u) :
    IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (Ioo 0 1) volume :=
  (hu.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma memLp_Ioo_of_continuous {m : ℕ} {u : ℝ → Vec m} (hu : Continuous u)
    (α β : ℝ) : MemLp u 2 (volume.restrict (Ioo α β)) :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
    ((hu.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)

private lemma setIntegral_Ioo_unit_split (N : ℕ) (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) :
    ∫ x in Ioo (0 : ℝ) 1, f x =
      ∑ i ∈ Finset.range N, ∫ x in Ioo ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N), f x := by
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) / N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by dsimp [a]; field_simp
  have hle : ∀ i, a i ≤ a (i + 1) := fun i ↦ by dsimp [a]; push_cast; gcongr; linarith
  have hsub : ∀ i < N, Ioo (a i) (a (i + 1)) ⊆ Ioo (0 : ℝ) 1 := fun i hi ↦
    Ioo_subset_Ioo (by dsimp [a]; positivity)
      (by dsimp [a]; rw [← haN]; dsimp [a]; gcongr; exact_mod_cast hi)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hle i)).2 (hf.mono_set (hsub i hi))
  rw [ha0, haN, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [intervalIntegral.integral_of_le (hle i), integral_Ioc_eq_integral_Ioo]

private lemma unit_Ioo_interp_sq_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {u₀ u₁ u₂ : ℝ → Vec m},
      Continuous u₀ → Continuous u₁ → Continuous u₂ →
      TauCeti.HasWeakLineDerivOn volume ⊤ u₀ u₁ 1 →
      TauCeti.HasWeakLineDerivOn volume ⊤ u₁ u₂ 1 →
      ∫ x in Ioo (0 : ℝ) 1, ‖u₁ x‖ ^ 2 ≤
        ε * (∫ x in Ioo (0 : ℝ) 1, ‖u₂ x‖ ^ 2) + C * (∫ x in Ioo (0 : ℝ) 1, ‖u₀ x‖ ^ 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (27 / ε))
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt <| Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; simp only [Nat.cast_zero] at hN; exact not_le_of_gt hN (Real.sqrt_nonneg _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  have h27 : 27 / (N : ℝ) ^ 2 ≤ ε := by
    have hsq : 27 / ε < (N : ℝ) ^ 2 := by
      have hsq' := pow_lt_pow_left₀ hN (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq'
    rw [div_le_iff₀ (sq_pos_of_pos hN_pos)]; rw [div_lt_iff₀ hε] at hsq; linarith
  refine ⟨162 * (N : ℝ) ^ 2, by positivity, fun {u₀ u₁ u₂} c₀ c₁ c₂ h₀₁ h₁₂ ↦ ?_⟩
  rw [setIntegral_Ioo_unit_split N hN1 (integrableOn_sq_Ioo_of_continuous c₁),
    setIntegral_Ioo_unit_split N hN1 (integrableOn_sq_Ioo_of_continuous c₀),
    setIntegral_Ioo_unit_split N hN1 (integrableOn_sq_Ioo_of_continuous c₂),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let α : ℝ := (i : ℝ) / N
  let β : ℝ := ((i + 1 : ℕ) : ℝ) / N
  have hab : α < β := by
    dsimp [α, β]; push_cast; rw [add_div]; linarith [div_pos zero_lt_one hN_pos]
  have hinterp := interval_interp_sq_le hab (h₀₁.mono le_top) (h₁₂.mono le_top)
    (memLp_Ioo_of_continuous c₀ α β) (memLp_Ioo_of_continuous c₁ α β)
    (memLp_Ioo_of_continuous c₂ α β)
  rw [show β - α = 1 / (N : ℝ) by dsimp [α, β]; push_cast; ring,
    show (162 : ℝ) / (1 / (N : ℝ)) ^ 2 = 162 * (N : ℝ) ^ 2 by simp,
    show 27 * (1 / (N : ℝ)) ^ 2 = 27 / (N : ℝ) ^ 2 by ring] at hinterp
  have hnn2 : 0 ≤ ∫ x in Ioo α β, ‖u₂ x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right h27 hnn2]

private lemma hasWeakLineDerivOn_iteratedDeriv {n m : ℕ} {y : ℝ → Vec m}
    (hy_diff : ∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y))
    (hy_cont_n : Continuous (iteratedDeriv n y)) (j : ℕ) (hj : j < n) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (iteratedDeriv j y) (iteratedDeriv (j + 1) y) 1 := by
  have hj_cont : Continuous (iteratedDeriv j y) := (hy_diff ⟨j, hj⟩).continuous
  have hj1_cont : Continuous (iteratedDeriv (j + 1) y) :=
    (Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj)).elim
      (fun h ↦ (hy_diff ⟨j + 1, h⟩).continuous)
      (fun h ↦ by rw [show j + 1 = n from h]; exact hy_cont_n)
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hj_cont.locallyIntegrable.locallyIntegrableOn _)
    (hj1_cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
  rw [iteratedDeriv_succ]
  simpa using (hy_diff ⟨j, hj⟩ x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)

private lemma finite_unit_interp_sq_le {m n : ℕ} :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C ≥ 0,
      ∀ {y : ℝ → Vec m}, (∀ j : Fin n, Differentiable ℝ (iteratedDeriv (j : ℕ) y)) →
        Continuous (iteratedDeriv n y) → ∀ r : ℕ, r < k →
        ∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv r y x‖ ^ 2 ≤
          ε * (∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv k y x‖ ^ 2) +
            C * (∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2)
  | 0, hk, _, _, _ => absurd hk (by omega)
  | 1, _, _, ε, hε => ⟨1, zero_le_one, fun {y} _ _ r hr ↦ by
      have hr0 : r = 0 := by omega
      subst hr0
      have hnn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv 1 y x‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      simp only [iteratedDeriv_zero, one_mul]; linarith [mul_nonneg hε.le hnn]⟩
  | k + 2, _, hk_le, ε, hε => by
      obtain ⟨C₁, hC₁, hunit⟩ := unit_Ioo_interp_sq_le (m := m) (ε := ε / 2) (by positivity)
      obtain ⟨C₀, hC₀, hIH₁⟩ := finite_unit_interp_sq_le (m := m) (n := n) (k + 1) (by omega)
        (by omega) (1 / (2 * (C₁ + 1))) (by positivity)
      obtain ⟨C₂, hC₂, hIH₂⟩ := finite_unit_interp_sq_le (m := m) (n := n) (k + 1) (by omega)
        (by omega) 1 zero_lt_one
      refine ⟨max (2 * C₁ * C₀) (2 * C₁ * C₀ + C₂), by positivity,
        fun {y} hy_diff hy_cont_n r hr ↦ ?_⟩
      let Φ : ℕ → ℝ := fun s ↦ ∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv s y x‖ ^ 2
      have hΦ_nn : ∀ s, 0 ≤ Φ s := fun _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      have hΦ0 : Φ 0 = ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 := by simp [Φ]
      have hc : ∀ s : ℕ, s ≤ n → Continuous (iteratedDeriv s y) := fun s hs ↦
        (Nat.lt_or_eq_of_le hs).elim (fun h ↦ (hy_diff ⟨s, h⟩).continuous) (fun h ↦ h ▸ hy_cont_n)
      have hs := hunit (hc k (by omega)) (hc (k + 1) (by omega)) (hc (k + 2) hk_le)
        (hasWeakLineDerivOn_iteratedDeriv hy_diff hy_cont_n k (by omega))
        (hasWeakLineDerivOn_iteratedDeriv hy_diff hy_cont_n (k + 1) (by omega))
      have hi := hIH₁ hy_diff hy_cont_n k (by omega)
      change Φ (k + 1) ≤ (ε / 2) * Φ (k + 2) + C₁ * Φ k at hs
      change Φ k ≤ (1 / (2 * (C₁ + 1))) * Φ (k + 1) + C₀ * Φ 0 at hi
      have hC₁_bd : C₁ * (1 / (2 * (C₁ + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      have hmul : C₁ * Φ k ≤ (1 / 2) * Φ (k + 1) + C₁ * C₀ * Φ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hi hC₁,
          mul_le_mul_of_nonneg_right hC₁_bd (hΦ_nn (k + 1))]
      have htop : Φ (k + 1) ≤ ε * Φ (k + 2) + (2 * C₁ * C₀) * Φ 0 := by linarith
      change Φ r ≤ ε * Φ (k + 2) + max (2 * C₁ * C₀) (2 * C₁ * C₀ + C₂) * Φ 0
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
      · have hr_le := hIH₂ hy_diff hy_cont_n r hr'
        change Φ r ≤ 1 * Φ (k + 1) + C₂ * Φ 0 at hr_le
        linarith [mul_le_mul_of_nonneg_right (le_max_right (2 * C₁ * C₀) (2 * C₁ * C₀ + C₂))
          (hΦ_nn 0)]
      · linarith [mul_le_mul_of_nonneg_right (le_max_left (2 * C₁ * C₀) (2 * C₁ * C₀ + C₂))
          (hΦ_nn 0)]

private lemma energy_pythagoras_Ioo {n m : ℕ} {y : ℝ → Vec m}
    (hy_cont_n : Continuous (iteratedDeriv n y)) (hy_cont_0 : Continuous y)
    (him : (∫ x in (0 : ℝ)..1, ⟪Complex.I ^ n • iteratedDeriv n y x, y x⟫_ℂ).im = 0)
    (η : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, ‖Complex.I ^ n • iteratedDeriv n y x - (Complex.I * (η : ℂ)) • y x‖ ^ 2 =
      (∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv n y x‖ ^ 2) +
        η ^ 2 * (∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2) := by
  let u : ℝ → Vec m := fun x ↦ Complex.I ^ n • iteratedDeriv n y x
  let v : ℝ → Vec m := fun x ↦ (Complex.I * (η : ℂ)) • y x
  have hu : Continuous u := hy_cont_n.const_smul (Complex.I ^ n)
  have hv : Continuous v := hy_cont_0.const_smul (Complex.I * (η : ℂ))
  have h1 : Continuous (fun x ↦ ‖u x‖ ^ 2) := hu.norm.pow 2
  have h2 : Continuous (fun x ↦ 2 * (⟪u x, v x⟫_ℂ).re) :=
    continuous_const.mul (Complex.continuous_re.comp (hu.inner hv))
  have h3 : Continuous (fun x ↦ ‖v x‖ ^ 2) := hv.norm.pow 2
  have hint_cross : ∫ x in (0 : ℝ)..1, 2 * (⟪u x, v x⟫_ℂ).re = 0 := by
    have hconst : (fun x ↦ ⟪u x, v x⟫_ℂ) = fun x ↦ (Complex.I * (η : ℂ)) * ⟪u x, y x⟫_ℂ := by
      ext x; exact inner_smul_right _ _ _
    have hre : ∫ x in (0 : ℝ)..1, (⟪u x, v x⟫_ℂ).re = (∫ x in (0 : ℝ)..1, ⟪u x, v x⟫_ℂ).re := by
      simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm
        ((hu.inner hv).intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_const_mul, hre, hconst, intervalIntegral.integral_const_mul]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_im, sub_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_sub, mul_neg]
    rw [him]; ring
  have hnorm_u : (fun x ↦ ‖u x‖ ^ 2) = fun x ↦ ‖iteratedDeriv n y x‖ ^ 2 := by
    ext x; simp [u, norm_smul]
  have hnorm_v : (fun x ↦ ‖v x‖ ^ 2) = fun x ↦ η ^ 2 * ‖y x‖ ^ 2 := by
    ext x; rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hpt : (fun x ↦ ‖u x - v x‖ ^ 2) =
      fun x ↦ (‖u x‖ ^ 2 - 2 * (⟪u x, v x⟫_ℂ).re) + ‖v x‖ ^ 2 := by
    ext x; simpa using norm_sub_sq (𝕜 := ℂ) (u x) (v x)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hpt,
    intervalIntegral.integral_add ((h1.intervalIntegrable 0 1).sub (h2.intervalIntegrable 0 1))
      (h3.intervalIntegrable 0 1),
    intervalIntegral.integral_sub (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
    hint_cross, sub_zero, hnorm_u, hnorm_v, intervalIntegral.integral_const_mul]

private lemma l2_tail_bound_Ioo {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) :
    ∃ C_P ≥ 0, ∀ (η : ℝ) {y : ℝ → Vec m}, IsODESolution P (Complex.I * (η : ℂ)) y →
      ∫ x in Ioo (0 : ℝ) 1,
          ‖Complex.I ^ n • iteratedDeriv n y x - (Complex.I * (η : ℂ)) • y x‖ ^ 2 ≤
        (1 / 2) * (∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv n y x‖ ^ 2) +
          C_P * (∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2) := by
  obtain ⟨M, hM_nonneg, hM_le⟩ := exists_coeff_norm_le P hP_cont hP_per
  let ε : ℝ := 1 / (2 * (M ^ 2 * (n : ℝ) ^ 2 + 1))
  obtain ⟨C, hC_nonneg, hinterp⟩ := finite_unit_interp_sq_le (m := m) n hn le_rfl ε (by positivity)
  refine ⟨M ^ 2 * (n : ℝ) ^ 2 * C, by positivity, fun η {y} hy_sol ↦ ?_⟩
  obtain ⟨hy_diff, hy_ode⟩ := isODESolution_iff.mp hy_sol
  have hy_cont_n : Continuous (iteratedDeriv n y) :=
    (contDiff_of_isODESolution hn hP_cont hy_sol).continuous_iteratedDeriv' n
  have hy_cont_0 : Continuous y := by
    simpa only [iteratedDeriv_zero] using (hy_diff ⟨0, hn⟩).continuous
  have hdiff_pt : ∀ x : ℝ,
      ‖Complex.I ^ n • iteratedDeriv n y x - (Complex.I * (η : ℂ)) • y x‖ ^ 2 ≤
        M ^ 2 * (n : ℝ) * ∑ r : Fin n, ‖iteratedDeriv (r : ℕ) y x‖ ^ 2 := fun x ↦ by
    have hode : Complex.I ^ n • iteratedDeriv n y x - (Complex.I * (η : ℂ)) • y x =
        -∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y x) := by
      rw [← hy_ode x, diffExpr_def]; abel
    have hsum_le :
        ‖∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y x)‖ ≤
          M * ∑ r : Fin n, ‖iteratedDeriv (r : ℕ) y x‖ := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ ↦ (matCLM (P r.rev x)).le_of_opNorm_le (hM_le _ _) _
    have hcs : (∑ r : Fin n, ‖iteratedDeriv (r : ℕ) y x‖) ^ 2 ≤
        (n : ℝ) * ∑ r : Fin n, ‖iteratedDeriv (r : ℕ) y x‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun r ↦ ‖iteratedDeriv (r : ℕ) y x‖)
    rw [hode, norm_neg]
    calc
      ‖∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y x)‖ ^ 2
          ≤ (M * ∑ r : Fin n, ‖iteratedDeriv (r : ℕ) y x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      _ ≤ M ^ 2 * (n : ℝ) * ∑ r : Fin n, ‖iteratedDeriv (r : ℕ) y x‖ ^ 2 := by
          rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
  have hr_int : ∀ r : Fin n,
      IntegrableOn (fun x ↦ ‖iteratedDeriv (r : ℕ) y x‖ ^ 2) (Ioo 0 1) volume := fun r ↦
    integrableOn_sq_Ioo_of_continuous (hy_diff r).continuous
  have hmono := setIntegral_mono_on
    (integrableOn_sq_Ioo_of_continuous
      ((hy_cont_n.const_smul (Complex.I ^ n)).sub (hy_cont_0.const_smul (Complex.I * (η : ℂ)))))
    ((integrable_finsetSum Finset.univ fun r _ ↦ hr_int r).const_mul (M ^ 2 * (n : ℝ)))
    measurableSet_Ioo fun x _ ↦ hdiff_pt x
  rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hr_int r] at hmono
  have hsum_bd :
      ∑ r : Fin n, ∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv (r : ℕ) y x‖ ^ 2 ≤
        (n : ℝ) * (ε * (∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv n y x‖ ^ 2) +
          C * (∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2)) :=
    (Finset.sum_le_sum fun r _ ↦ hinterp hy_diff hy_cont_n r.val r.isLt).trans_eq (by simp; ring)
  have h_eps_le : M ^ 2 * (n : ℝ) * ((n : ℝ) * ε) ≤ 1 / 2 := by
    have hden : (0 : ℝ) < 2 * (M ^ 2 * (n : ℝ) ^ 2 + 1) := by positivity
    rw [show M ^ 2 * (n : ℝ) * ((n : ℝ) * ε) =
        (M ^ 2 * (n : ℝ) ^ 2) / (2 * (M ^ 2 * (n : ℝ) ^ 2 + 1)) by dsimp [ε]; ring,
      div_le_div_iff₀ hden zero_lt_two]
    linarith
  have hIn_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv n y x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  calc
    ∫ x in Ioo (0 : ℝ) 1,
        ‖Complex.I ^ n • iteratedDeriv n y x - (Complex.I * (η : ℂ)) • y x‖ ^ 2
        ≤ (M ^ 2 * (n : ℝ) * ((n : ℝ) * ε)) * (∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv n y x‖ ^ 2) +
          (M ^ 2 * (n : ℝ) ^ 2 * C) * (∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2) :=
        hmono.trans ((mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by ring))
    _ ≤ (1 / 2) * (∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv n y x‖ ^ 2) +
          (M ^ 2 * (n : ℝ) ^ 2 * C) * (∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right h_eps_le hIn_nn) le_rfl

/-- Uniform high-energy non-vanishing on the imaginary axis: for any `n > 0` and continuous
`1`-periodic coefficients `P`, there exists `η > 0` such that `charDet P (t : ℂ) (i η) ≠ 0`
for every real Floquet exponent `t : ℝ`. -/
theorem exists_imag_forall_charDet_ne_zero {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, charDet P (t : ℂ) (Complex.I * (η : ℂ)) ≠ 0 := by
  obtain ⟨C_P, hC_P, htail⟩ := l2_tail_bound_Ioo P hn hP_cont hP_per
  have hη_sq : (Real.sqrt (C_P + 1)) ^ 2 = C_P + 1 := Real.sq_sqrt (by linarith)
  refine ⟨Real.sqrt (C_P + 1), Real.sqrt_pos.mpr (by linarith), fun t hchar ↦ ?_⟩
  rw [charDet_eq_zero_iff, mem_floquetMultipliers_iff_exists_quasiperiodic_sol hn hP_cont hP_per]
    at hchar
  obtain ⟨y, hy_mem, hy_ne, hy_qper⟩ := hchar
  have hy_sol : IsODESolution P (Complex.I * (Real.sqrt (C_P + 1) : ℂ)) y :=
    mem_solSubmodule_iff.mp hy_mem
  obtain ⟨hy_diff, _⟩ := isODESolution_iff.mp hy_sol
  have hy_cont_n := (contDiff_of_isODESolution hn hP_cont hy_sol).continuous_iteratedDeriv' n
  have hy_cont_0 : Continuous y := by
    simpa only [iteratedDeriv_zero] using (hy_diff ⟨0, hn⟩).continuous
  have hμ_norm : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  have him := im_integral_inner_I_pow_iteratedDeriv_eq_zero hy_diff hy_cont_n hμ_norm hy_qper
  have hcomb := (energy_pythagoras_Ioo hy_cont_n hy_cont_0 him (Real.sqrt (C_P + 1))).symm.trans_le
    (htail (Real.sqrt (C_P + 1)) hy_sol)
  rw [hη_sq] at hcomb
  have hI0_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hIn_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, ‖iteratedDeriv n y x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hI0_eq : ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 = 0 := le_antisymm (by linarith) hI0_nn
  have hae_zero : (fun x ↦ ‖y x‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrableOn_sq_Ioo_of_continuous hy_cont_0)).mp hI0_eq
  exact hy_ne (eq_zero_of_isODESolution_ae_eq_zero_Ioo hn hP_cont hy_sol <| by
    filter_upwards [hae_zero] with x hx; simpa [sq_eq_zero_iff, norm_eq_zero] using hx)

/-- For every real Floquet exponent `t : ℝ`, `charDet P (t : ℂ)` does not vanish identically. -/
theorem exists_charDet_ne_zero {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (t : ℝ) :
    ∃ lam : ℂ, charDet P (t : ℂ) lam ≠ 0 := by
  obtain ⟨η, _, hη⟩ := exists_imag_forall_charDet_ne_zero P hn hP_cont hP_per
  exact ⟨Complex.I * (η : ℂ), hη t⟩

end NonVanishing

end Papers.arxiv_2303_08703

end
