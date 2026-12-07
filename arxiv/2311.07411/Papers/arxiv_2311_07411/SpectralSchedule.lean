module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftmaxPolicyGradient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_07411.Defs

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Row-Centered Hessian Diagonalization, Dual Vector Schedule, and Power-Scaled Operator

This module formalizes the row-centered invariant subspace `rowCenterSubmodule`, the
orthonormal spectral diagonalization of `softmaxOptHessian`, the backward dual vector sequence
`hessStepDualVec` (Step 0 of Theorem 1), and the limiting power-scaled operator `hessPowerScale`
of Jongeneel, Kuhn, and Li, *A Large Deviations Perspective on Policy Gradient Algorithms*
(`arXiv:2311.07411v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_07411.rowCenterSubmodule`,
  `Papers.arxiv_2311_07411.rowCenterHessianEigenBasis`,
  `Papers.arxiv_2311_07411.rowCenterHessianEigenvalues`.
- `Papers.arxiv_2311_07411.hessStepProd`, `Papers.arxiv_2311_07411.hessStepDualVec`,
  `Papers.arxiv_2311_07411.hessPowerScale`.
- `Papers.arxiv_2311_07411.norm_hessPowerScale_le`,
  `Papers.arxiv_2311_07411.continuous_condLMGF_hessPowerScale`,
  `Papers.arxiv_2311_07411.intervalIntegrable_condLMGF_hessPowerScale`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Theorem 1 (`\label{lem:cumulant:LMGF}`,
  lines 460–491) and limiting integrand `condLMGF` along $Q D(x) Q^\top P_0 \lambda$ (lines
  580–585).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Row-Centered Spectral Diagonalization of `softmaxOptHessian` -/

section SpectralDiagonalization

/-- The row-centered invariant subspace $\mathrm{im}(P_0) \subseteq \mathbb{R}^{S \times A}$
orthogonal to state-only logit shifts. -/
def rowCenterSubmodule (S A : Type*) [Fintype S] [Fintype A] :
    Submodule ℝ (EuclideanSpace ℝ (S × A)) :=
  LinearMap.range (rowCenterLogits (S := S) (A := A)).toLinearMap

lemma rowCenterSubmodule_def (S A : Type*) [Fintype S] [Fintype A] :
    rowCenterSubmodule S A = LinearMap.range (rowCenterLogits (S := S) (A := A)).toLinearMap :=
  by rw [rowCenterSubmodule]

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

@[simp, grind =]
lemma mem_rowCenterSubmodule_iff {v : EuclideanSpace ℝ (S × A)} :
    v ∈ rowCenterSubmodule S A ↔ rowCenterLogits v = v := by
  rw [rowCenterSubmodule_def]
  refine ⟨?_, fun hv ↦ ⟨v, hv⟩⟩
  rintro ⟨w, rfl⟩
  exact rowCenterLogits_idem w

section HessianEigen
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

private def rowCenterHessianLM :
    rowCenterSubmodule S A →ₗ[ℝ] rowCenterSubmodule S A :=
  (softmaxOptHessian P c hγ₀ hγ₁ hτ ρ).toLinearMap.restrict
    (fun u _ ↦ mem_rowCenterSubmodule_iff.mpr
      (rowCenterLogits_softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u))

private lemma isSymm_rowCenterHessianLM :
    (rowCenterHessianLM P c hγ₀ hγ₁ hτ ρ).IsSymmetric := by
  have hsymm : ((softmaxOptHessian P c hγ₀ hγ₁ hτ ρ).toLinearMap).IsSymmetric :=
    isSymm_softmaxOptHessian P c hγ₀ hγ₁ hτ ρ
  exact hsymm.restrict_invariant _

/-- Orthonormal eigenbasis of `softmaxOptHessian` restricted to `rowCenterSubmodule S A`. -/
def rowCenterHessianEigenBasis :
    OrthonormalBasis (Fin (Module.finrank ℝ (rowCenterSubmodule S A))) ℝ
      (rowCenterSubmodule S A) :=
  (isSymm_rowCenterHessianLM P c hγ₀ hγ₁ hτ ρ).eigenvectorBasis rfl

/-- Real eigenvalues of `softmaxOptHessian` on `rowCenterSubmodule S A`, sorted in decreasing
order and indexed alongside `rowCenterHessianEigenBasis`. -/
def rowCenterHessianEigenvalues :
    Fin (Module.finrank ℝ (rowCenterSubmodule S A)) → ℝ :=
  (isSymm_rowCenterHessianLM P c hγ₀ hγ₁ hτ ρ).eigenvalues rfl

@[simp]
theorem rowCenterLogits_rowCenterHessianEigenBasis
    (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    rowCenterLogits ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A)) =
      ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A)) :=
  mem_rowCenterSubmodule_iff.mp (rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i).2

@[simp]
theorem softmaxOptHessian_rowCenterHessianEigenBasis
    (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    softmaxOptHessian P c hγ₀ hγ₁ hτ ρ
        ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
          EuclideanSpace ℝ (S × A)) =
      rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i •
        ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
          EuclideanSpace ℝ (S × A)) := by
  have happ := (isSymm_rowCenterHessianLM P c hγ₀ hγ₁ hτ ρ).apply_eigenvectorBasis rfl i
  exact congr_arg Subtype.val happ

theorem orthonormal_rowCenterHessianEigenBasis :
    Orthonormal ℝ (fun i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)) ↦
      ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A))) := by
  have horth := (rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ).orthonormal
  rw [orthonormal_iff_ite] at horth ⊢
  intro i j
  exact horth i j

theorem inner_rowCenterHessianEigenBasis
    (i j : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    ⟪((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A)),
      ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ j : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A))⟫_ℝ = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp (orthonormal_rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ)) i j

theorem norm_rowCenterHessianEigenBasis
    (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    ‖((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
      EuclideanSpace ℝ (S × A))‖ = 1 :=
  (orthonormal_rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ).1 i

theorem rowCenterLogits_eq_sum_eigenBasis (u : EuclideanSpace ℝ (S × A)) :
    rowCenterLogits u =
      ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
        ⟪u, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A))⟫_ℝ •
          ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A)) := by
  let b := rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ
  let u₀ : rowCenterSubmodule S A := ⟨rowCenterLogits u, mem_rowCenterSubmodule_iff.mpr
    (rowCenterLogits_idem u)⟩
  have hrep : ∑ i, ⟪b i, u₀⟫_ℝ • b i = u₀ := b.sum_repr' u₀
  have hcoe := congr_arg Subtype.val hrep
  simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
  change (u₀ : EuclideanSpace ℝ (S × A)) = _
  rw [← hcoe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ⟪b i, u₀⟫_ℝ = ⟪u, (b i : EuclideanSpace ℝ (S × A))⟫_ℝ := by
    rw [Submodule.coe_inner, real_inner_comm]
    change ⟪rowCenterLogits u, (b i : EuclideanSpace ℝ (S × A))⟫_ℝ =
      ⟪u, (b i : EuclideanSpace ℝ (S × A))⟫_ℝ
    rw [inner_rowCenterLogits_left, rowCenterLogits_rowCenterHessianEigenBasis]
  rw [hinner]

theorem norm_sq_sum_smul_rowCenterHessianEigenBasis
    (f : Fin (Module.finrank ℝ (rowCenterSubmodule S A)) → ℝ) :
    ‖∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
        f i • ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
          EuclideanSpace ℝ (S × A))‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)), f i ^ 2 := by
  let b := rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ
  have hvec : (∑ i, f i • (b i : EuclideanSpace ℝ (S × A))) =
      ((b.repr.symm (WithLp.toLp 2 f) : rowCenterSubmodule S A) : EuclideanSpace ℝ (S × A)) := by
    rw [← b.sum_repr_symm (WithLp.toLp 2 f), Submodule.coe_sum]
    simp
  have hnorm : ‖((b.repr.symm (WithLp.toLp 2 f) : rowCenterSubmodule S A) :
      EuclideanSpace ℝ (S × A))‖ = ‖b.repr.symm (WithLp.toLp 2 f)‖ := rfl
  rw [hvec, hnorm, b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

theorem norm_sq_rowCenterLogits_eq_sum_eigenBasis (u : EuclideanSpace ℝ (S × A)) :
    ‖rowCenterLogits u‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
        ⟪u, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
          EuclideanSpace ℝ (S × A))⟫_ℝ ^ 2 := by
  conv_lhs => rw [rowCenterLogits_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ u]
  exact norm_sq_sum_smul_rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ _

theorem rowCenterHessianEigenvalues_nonneg
    (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    0 ≤ rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i := by
  let v : EuclideanSpace ℝ (S × A) := (rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : _)
  have h0 := inner_softmaxOptHessian_self_nonneg P c hγ₀ hγ₁ hτ ρ v
  rw [softmaxOptHessian_rowCenterHessianEigenBasis, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_rowCenterHessianEigenBasis, one_pow, mul_one] at h0
  exact h0

theorem exists_pos_le_rowCenterHessianEigenvalues (hρ : ∀ s : S, 0 < (ρ s).toReal) :
    ∃ μMin : ℝ, 0 < μMin ∧
      ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
        μMin ≤ rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i := by
  obtain ⟨μMin, hμ, hcoerc⟩ :=
    exists_pos_le_inner_rowCenterLogits_softmaxOptHessian P c hγ₀ hγ₁ hτ ρ hρ
  refine ⟨μMin, hμ, fun i ↦ ?_⟩
  let v : EuclideanSpace ℝ (S × A) := (rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : _)
  have h := hcoerc v
  rw [rowCenterLogits_rowCenterHessianEigenBasis,
    softmaxOptHessian_rowCenterHessianEigenBasis, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_rowCenterHessianEigenBasis, one_pow, mul_one, mul_one] at h
  exact h

theorem rowCenterHessianEigenvalues_le_lipschitz {L : ℝ≥0}
    (hL : LipschitzWith L (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i ≤ (L : ℝ) := by
  let v : EuclideanSpace ℝ (S × A) := (rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : _)
  have h := (inner_softmaxOptHessian_le_lipschitz P c hγ₀ hγ₁ hτ ρ hL v).2
  rw [softmaxOptHessian_rowCenterHessianEigenBasis, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_rowCenterHessianEigenBasis, one_pow, mul_one, mul_one] at h
  exact h

end HessianEigen
end SpectralDiagonalization

/-! ### 2. Step 0 Linear Step Products and Power-Scaled Diagonal Operator -/

section StepProductsAndPowerScale
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S)

/-- Backward matrix product $\prod_{k=n}^{t-1} (I - \eta_k H^\star)$ for Step 0 of Theorem 1. -/
def hessStepProd (η t₀ : ℝ) (n t : ℕ) :
    EuclideanSpace ℝ (S × A) →L[ℝ] EuclideanSpace ℝ (S × A) :=
  if h : n < t then
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (S × A)) -
      (spgStepSize η t₀ n) • softmaxOptHessian P c hγ₀ hγ₁ hτ ρ).comp
      (hessStepProd η t₀ (n + 1) t)
  else
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (S × A))
termination_by t - n

@[simp]
lemma hessStepProd_of_le (η t₀ : ℝ) {n t : ℕ} (h : t ≤ n) :
    hessStepProd P c hγ₀ hγ₁ hτ ρ η t₀ n t =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (S × A)) := by
  rw [hessStepProd, dite_eq_right (not_lt.mpr h)]

lemma hessStepProd_of_lt (η t₀ : ℝ) {n t : ℕ} (h : n < t) :
    hessStepProd P c hγ₀ hγ₁ hτ ρ η t₀ n t =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (S × A)) -
        (spgStepSize η t₀ n) • softmaxOptHessian P c hγ₀ hγ₁ hτ ρ).comp
        (hessStepProd P c hγ₀ hγ₁ hτ ρ η t₀ (n + 1) t) := by
  conv_lhs => rw [hessStepProd, dite_eq_left h]

theorem hessStepProd_apply_eigenBasis (η t₀ : ℝ) (n t : ℕ)
    (i : Fin (Module.finrank ℝ (rowCenterSubmodule S A))) :
    hessStepProd P c hγ₀ hγ₁ hτ ρ η t₀ n t
        ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
          EuclideanSpace ℝ (S × A)) =
      (∏ k ∈ Finset.Ico n t,
          (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) •
        ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
          EuclideanSpace ℝ (S × A)) := by
  generalize hd : t - n = d
  induction d generalizing n with
  | zero =>
    have htn : t ≤ n := Nat.sub_eq_zero_iff_le.mp hd
    rw [hessStepProd_of_le P c hγ₀ hγ₁ hτ ρ η t₀ htn, ContinuousLinearMap.id_apply,
      Finset.Ico_eq_empty_of_le htn, Finset.prod_empty, one_smul]
  | succ d ih =>
    have hnt : n < t := by omega
    have hnext : t - (n + 1) = d := by omega
    rw [hessStepProd_of_lt P c hγ₀ hγ₁ hτ ρ η t₀ hnt, ContinuousLinearMap.comp_apply,
      ih (n + 1) hnext, map_smul]
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      softmaxOptHessian_rowCenterHessianEigenBasis]
    rw [smul_sub, smul_smul, smul_smul, ← sub_smul, Finset.prod_eq_prod_Ico_succ_bot hnt]
    congr 1; ring

/-- Step 0 dual vector $\zeta_n = \bigl(\prod_{k=n}^{t-1} (I - \eta_k H^\star)\bigr)(t P_0 \lambda)$
for $n \le t$, and $0$ for $n > t$. -/
def hessStepDualVec (η t₀ : ℝ) (t n : ℕ) (lam : EuclideanSpace ℝ (S × A)) :
    EuclideanSpace ℝ (S × A) :=
  if n ≤ t then
    hessStepProd P c hγ₀ hγ₁ hτ ρ η t₀ n t ((t : ℝ) • rowCenterLogits lam)
  else
    0

lemma hessStepDualVec_def (η t₀ : ℝ) (t n : ℕ) (lam : EuclideanSpace ℝ (S × A)) :
    hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam =
      if n ≤ t then
        hessStepProd P c hγ₀ hγ₁ hτ ρ η t₀ n t ((t : ℝ) • rowCenterLogits lam)
      else
        0 := by rw [hessStepDualVec]

@[simp]
lemma hessStepDualVec_self (η t₀ : ℝ) (t : ℕ) (lam : EuclideanSpace ℝ (S × A)) :
    hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t t lam = (t : ℝ) • rowCenterLogits lam := by
  rw [hessStepDualVec_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    hessStepProd_of_le P c hγ₀ hγ₁ hτ ρ η t₀ le_rfl, ContinuousLinearMap.id_apply]

@[simp]
lemma hessStepDualVec_of_gt (η t₀ : ℝ) {t n : ℕ} (h : t < n)
    (lam : EuclideanSpace ℝ (S × A)) :
    hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam = 0 := by
  rw [hessStepDualVec_def, ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)]

theorem hessStepDualVec_eq_sub_hessian_succ (η t₀ : ℝ) {t n : ℕ} (h : n < t)
    (lam : EuclideanSpace ℝ (S × A)) :
    hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam =
      hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam -
        (spgStepSize η t₀ n) •
          softmaxOptHessian P c hγ₀ hγ₁ hτ ρ
            (hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t (n + 1) lam) := by
  rw [hessStepDualVec_def, ite_eq_left_iff.mpr fun hne ↦ absurd h.le hne,
    hessStepDualVec_def, ite_eq_left_iff.mpr fun hne ↦ absurd (Nat.succ_le_of_lt h) hne,
    hessStepProd_of_lt P c hγ₀ hγ₁ hτ ρ η t₀ h]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply]

theorem hessStepDualVec_eq_sum_eigenBasis (η t₀ : ℝ) {t n : ℕ} (h : n ≤ t)
    (lam : EuclideanSpace ℝ (S × A)) :
    hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam =
      ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
        (((t : ℝ) * ∏ k ∈ Finset.Ico n t,
            (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) *
          ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A))⟫_ℝ) •
          ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A)) := by
  rw [hessStepDualVec_def, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
  conv_lhs => rw [rowCenterLogits_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ lam]
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, map_smul, hessStepProd_apply_eigenBasis, smul_smul]
  congr 1; ring

@[simp]
theorem rowCenterLogits_hessStepDualVec (η t₀ : ℝ) (t n : ℕ)
    (lam : EuclideanSpace ℝ (S × A)) :
    rowCenterLogits (hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam) =
      hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam := by
  by_cases h : n ≤ t
  · rw [hessStepDualVec_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ η t₀ h lam, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, rowCenterLogits_rowCenterHessianEigenBasis]
  · rw [hessStepDualVec_of_gt P c hγ₀ hγ₁ hτ ρ η t₀ (not_le.mp h), map_zero]

@[simp]
theorem hessStepDualVec_rowCenterLogits (η t₀ : ℝ) (t n : ℕ)
    (lam : EuclideanSpace ℝ (S × A)) :
    hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n (rowCenterLogits lam) =
      hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam := by
  rw [hessStepDualVec_def, hessStepDualVec_def, rowCenterLogits_idem]

theorem norm_sq_hessStepDualVec_eq (η t₀ : ℝ) {t n : ℕ} (h : n ≤ t)
    (lam : EuclideanSpace ℝ (S × A)) :
    ‖hessStepDualVec P c hγ₀ hγ₁ hτ ρ η t₀ t n lam‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
        ((t : ℝ) * ∏ k ∈ Finset.Ico n t,
            (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) ^ 2 *
          ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A))⟫_ℝ ^ 2 := by
  rw [hessStepDualVec_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ η t₀ h lam]
  let f : Fin (Module.finrank ℝ (rowCenterSubmodule S A)) → ℝ := fun i ↦
    ((t : ℝ) * ∏ k ∈ Finset.Ico n t,
      (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) *
      ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A))⟫_ℝ
  have hsum : (∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      (((t : ℝ) * ∏ k ∈ Finset.Ico n t,
          (1 - spgStepSize η t₀ k * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)) *
        ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
          EuclideanSpace ℝ (S × A))⟫_ℝ) •
        ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
          EuclideanSpace ℝ (S × A))) =
      ∑ i, f i • ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A)) := rfl
  rw [hsum, norm_sq_sum_smul_rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f]; ring

/-- Power-scaled limiting diagonal operator $Q D(x) Q^\top P_0 \lambda$ where
$D(x)_{ii} = x^{\eta \rho_i - 1}$. -/
def hessPowerScale (η x : ℝ) (lam : EuclideanSpace ℝ (S × A)) :
    EuclideanSpace ℝ (S × A) :=
  ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
    (x ^ (η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1) *
      ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A))⟫_ℝ) •
      ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
        EuclideanSpace ℝ (S × A))

lemma hessPowerScale_def (η x : ℝ) (lam : EuclideanSpace ℝ (S × A)) :
    hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam =
      ∑ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
        (x ^ (η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1) *
          ⟪lam, ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A))⟫_ℝ) •
          ((rowCenterHessianEigenBasis P c hγ₀ hγ₁ hτ ρ i : rowCenterSubmodule S A) :
            EuclideanSpace ℝ (S × A)) := by rw [hessPowerScale]

@[simp]
lemma hessPowerScale_zero {η : ℝ}
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 < η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam : EuclideanSpace ℝ (S × A)) :
    hessPowerScale P c hγ₀ hγ₁ hτ ρ η 0 lam = 0 := by
  rw [hessPowerScale_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hpos : η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1 ≠ 0 :=
    (sub_pos.mpr (hη_eig i)).ne'
  rw [Real.zero_rpow hpos, zero_mul, zero_smul]

@[simp]
lemma hessPowerScale_one (η : ℝ) (lam : EuclideanSpace ℝ (S × A)) :
    hessPowerScale P c hγ₀ hγ₁ hτ ρ η 1 lam = rowCenterLogits lam := by
  rw [hessPowerScale_def, rowCenterLogits_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ lam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.one_rpow, one_mul]

@[simp]
theorem rowCenterLogits_hessPowerScale (η x : ℝ) (lam : EuclideanSpace ℝ (S × A)) :
    rowCenterLogits (hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) =
      hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam := by
  rw [hessPowerScale_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, rowCenterLogits_rowCenterHessianEigenBasis]

theorem norm_hessPowerScale_le {η x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam : EuclideanSpace ℝ (S × A)) :
    ‖hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam‖ ≤ ‖rowCenterLogits lam‖ := by
  have hsq : ‖hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam‖ ^ 2 ≤ ‖rowCenterLogits lam‖ ^ 2 := by
    rw [hessPowerScale_def, norm_sq_sum_smul_rowCenterHessianEigenBasis,
      norm_sq_rowCenterLogits_eq_sum_eigenBasis P c hγ₀ hγ₁ hτ ρ]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpow0 : 0 ≤ x ^ (η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1) :=
      Real.rpow_nonneg hx₀ _
    have hpow1 : x ^ (η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1) ≤ 1 :=
      Real.rpow_le_one hx₀ hx₁ (sub_nonneg.mpr (hη_eig i))
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hpow0 hpow1)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact hsq

theorem continuous_hessPowerScale (η : ℝ)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam : EuclideanSpace ℝ (S × A)) :
    Continuous (fun x : ℝ ↦ hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) := by
  simp_rw [hessPowerScale_def]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hcont : Continuous (fun x : ℝ ↦
      x ^ (η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr (hη_eig i))
  exact (hcont.mul continuous_const).smul continuous_const

theorem continuous_condLMGF_hessPowerScale
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) (η : ℝ)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam θStar : EuclideanSpace ℝ (S × A)) :
    Continuous (fun x : ℝ ↦ condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar) :=
  (continuous_condLMGF_left hSG θStar).comp
    ((continuous_const (y := η)).smul (continuous_hessPowerScale P c hγ₀ hγ₁ hτ ρ η hη_eig lam))

theorem continuousOn_condLMGF_hessPowerScale
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) (η : ℝ)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam θStar : EuclideanSpace ℝ (S × A)) :
    ContinuousOn (fun x : ℝ ↦ condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar)
      (Set.Icc 0 1) :=
  (continuous_condLMGF_hessPowerScale P c hγ₀ hγ₁ hτ ρ hSG η hη_eig lam θStar).continuousOn

theorem intervalIntegrable_condLMGF_hessPowerScale
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) (η : ℝ)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam θStar : EuclideanSpace ℝ (S × A)) :
    IntervalIntegrable
      (fun x : ℝ ↦ condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar)
      volume 0 1 :=
  (continuous_condLMGF_hessPowerScale P c hγ₀ hγ₁ hτ ρ hSG η hη_eig lam θStar).intervalIntegrable
    0 1

theorem condLMGF_hessPowerScale_nonneg
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    [IsMarkovKernel κ] {σ : ℝ} (hSG : IsSubGaussianNoise κ σ)
    {θStar : EuclideanSpace ℝ (S × A)}
    (hid : Integrable id (κ θStar)) (hmean : ∫ z, z ∂(κ θStar) = 0)
    (η x : ℝ) (lam : EuclideanSpace ℝ (S × A)) :
    0 ≤ condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar :=
  condLMGF_nonneg (hSG.integrable_exp_inner _ θStar) hid hmean

theorem condLMGF_hessPowerScale_le
    {κ : Kernel (EuclideanSpace ℝ (S × A)) (EuclideanSpace ℝ (S × A))}
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) {η x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hη_eig : ∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule S A)),
      1 ≤ η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i)
    (lam θStar : EuclideanSpace ℝ (S × A)) :
    condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar ≤
      (1 / 2 : ℝ) * σ ^ 2 * η ^ 2 * ‖rowCenterLogits lam‖ ^ 2 := by
  have h1 := hSG.condLMGF_le (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar
  have hnorm : ‖η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam‖ ^ 2 ≤
      (η * ‖rowCenterLogits lam‖) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_hessPowerScale_le P c hγ₀ hγ₁ hτ ρ hx₀ hx₁ hη_eig lam) 2) (sq_nonneg η)
  calc condLMGF κ (η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam) θStar
      ≤ (1 / 2 : ℝ) * σ ^ 2 * ‖η • hessPowerScale P c hγ₀ hγ₁ hτ ρ η x lam‖ ^ 2 := h1
    _ ≤ (1 / 2 : ℝ) * σ ^ 2 * (η * ‖rowCenterLogits lam‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (1 / 2 : ℝ) * σ ^ 2 * η ^ 2 * ‖rowCenterLogits lam‖ ^ 2 := by ring

end StepProductsAndPowerScale

end Papers.arxiv_2311_07411

end
end
