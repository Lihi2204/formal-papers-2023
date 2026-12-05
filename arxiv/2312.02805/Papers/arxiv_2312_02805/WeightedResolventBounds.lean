module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.DiagonalResolventApprox
public import Papers.arxiv_2312_02805.ResolventConcentration

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mean Weighted Resolvent Elements and Derivative-Free Lemma 4.6 Bounds

Mean `WeightedContSpace` elements (`meanWeightedResolventElem`, `meanConstResolventElem`),
pointwise and Banach-norm bounds, equicontinuity in the first coordinate, a non-differentiable
Lipschitz kernel witness (`lipschitzIERKernel_not_differentiableAt_witness`), and derivative-free
Lemma 4.6 (`\label{pap1-gyLipschitz}`) Lipschitz bounds for Bessel–Khorunzhy integrands, proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».meanWeightedResolventElem`, `meanConstResolventElem`,
  `meanWeightedResolventElem_apply`, `meanConstResolventElem_apply`,
  `norm_meanWeightedResolventElem_apply_le`,
  `norm_meanWeightedResolventElem_apply_le_empiricalSum`, `norm_meanWeightedResolventElem_le`,
  `norm_meanWeightedResolventElem_sub_x_le`, `norm_meanConstResolventElem_apply_le_one`,
  `norm_meanConstResolventElem_le_one`.
* `Papers.«arxiv-2312.02805».lipschitzIERKernel_not_differentiableAt_witness`,
  `norm_expectedExp_le`, `norm_expectedExpBessel_le`, `norm_expectedExpBessel_sub_le`,
  `norm_kernel_mul_expectedExpBessel_le`, `norm_kernel_mul_expectedExpBessel_sub_le`,
  `norm_expDegree_bessel_exp_le`, `norm_expDegree_bessel_exp_sub_le`.

## Source correspondence & errata

`main.tex` (`arXiv:2312.02805v1`), Section 4.1 & Section 4.4:
* Eq. (4.17), Lemma 4.6 (`\label{pap1-gyLipschitz}`), and Eq. (4.31).
* `lipschitzIERKernel_not_differentiableAt_witness` records that `main.tex:1882` assumes
  `∂_y f(x, y)` exists everywhere under Lipschitz Assumption A.4; Section 2 avoids derivatives.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

private lemma prob_ier_bounds {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) :
    IsProbabilityMeasure (P N) :=
  (isSymmetricBernoulliMatrix_def (P N) (M N) _ ▸ hM.symmBernoulli N).1

private lemma continuous_finset_sum_bounds {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {F : ι → α → ℂ} (hF : ∀ k ∈ s, Continuous (F k)) :
    Continuous (fun x ↦ ∑ k ∈ s, F k x) := by
  classical
  have h := Finset.sum_induction (s := s) F Continuous
    (fun _ _ hf hg ↦ hf.add hg) continuous_const fun k hk ↦ hF k hk
  have hfn : (fun x ↦ ∑ k ∈ s, F k x) = ∑ k ∈ s, F k := by ext x; simp
  rwa [hfn]

private lemma abs_exp_neg_sub_exp_neg_le_bounds {a b c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : |Real.exp (-c * a) - Real.exp (-c * b)| ≤ c * |a - b| := by
  have h := norm_exp_sub_exp_le_of_re_nonpos (w₁ := ((-c * a : ℝ) : ℂ))
    (w₂ := ((-c * b : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; nlinarith)
    (by rw [Complex.ofReal_re]; nlinarith)
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [show -c * a - -c * b = -c * (a - b) by ring, abs_mul, abs_neg, abs_of_nonneg hc]

/-! ### Section 1: Mean Banach-space resolvent elements -/

/-- Ensemble expectation `E[g_N(·, ·, z)]` in `WeightedContSpace`. -/
def meanWeightedResolventElem {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f) (w : ℕ → ℕ → ℝ)
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hMs : ∀ N ω, (M N ω).IsSymm)
    (N : ℕ) {z : ℂ} (hz : 0 < z.im) : WeightedContSpace :=
  ∫ ω, weightedResolventElem f hf w (hw (N + 1)) (sparseScaledAdj lam (M (N + 1) ω))
    (isSymm_sparseScaledAdj lam (hMs (N + 1) ω)) hz ∂(P (N + 1))

theorem meanWeightedResolventElem_def {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f) (w : ℕ → ℕ → ℝ)
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hMs : ∀ N ω, (M N ω).IsSymm)
    (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    meanWeightedResolventElem P M lam f hf w hw hMs N hz =
      ∫ ω, weightedResolventElem f hf w (hw (N + 1)) (sparseScaledAdj lam (M (N + 1) ω))
        (isSymm_sparseScaledAdj lam (hMs (N + 1) ω)) hz ∂(P (N + 1)) := by rfl

/-- Ensemble expectation `E[G_N(·, z)]` in `WeightedContSpace`. -/
def meanConstResolventElem {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (hMs : ∀ N ω, (M N ω).IsSymm) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    WeightedContSpace :=
  ∫ ω, constResolventElem (sparseScaledAdj lam (M (N + 1) ω))
    (isSymm_sparseScaledAdj lam (hMs (N + 1) ω)) hz ∂(P (N + 1))

theorem meanConstResolventElem_def {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) (hMs : ∀ N ω, (M N ω).IsSymm) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    meanConstResolventElem P M lam hMs N hz =
      ∫ ω, constResolventElem (sparseScaledAdj lam (M (N + 1) ω))
        (isSymm_sparseScaledAdj lam (hMs (N + 1) ω)) hz ∂(P (N + 1)) := by rfl

private lemma integrable_weightedResolventElem_local {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsIERKernel f) {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (lam : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun ω ↦ weightedResolventElem f hf w (hw (N + 1))
      (sparseScaledAdj lam (M (N + 1) ω))
      (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz) (P (N + 1)) :=
  integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
    weightedResolventElem f hf w (hw (N + 1)) (sparseScaledAdj lam B.1)
      (isSymm_sparseScaledAdj lam B.2) hz

private lemma integrable_constResolventElem_local {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (lam : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun ω ↦ constResolventElem (sparseScaledAdj lam (M (N + 1) ω))
      (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω)) hz) (P (N + 1)) :=
  integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
    constResolventElem (sparseScaledAdj lam B.1) (isSymm_sparseScaledAdj lam B.2) hz

theorem meanWeightedResolventElem_apply {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    (meanWeightedResolventElem P M lam f hf w hw
      (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz) p =
      ∫ ω, weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω))
        z (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1)) := by
  rw [meanWeightedResolventElem_def,
    integral_weightedContSpace_apply (integrable_weightedResolventElem_local hf hw hM lam N hz)]
  simp [weightedResolventElem_apply]

theorem meanConstResolventElem_apply {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    (meanConstResolventElem P M lam (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz) p =
      ∫ ω, resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (p.2 : ℝ) z ∂(P (N + 1)) := by
  rw [meanConstResolventElem_def,
    integral_weightedContSpace_apply (integrable_constResolventElem_local hM lam N hz)]
  simp [constResolventElem_apply]

/-- Pointwise bound `‖E[g_N](x, u, z)‖ ≤ C_f`. -/
theorem norm_meanWeightedResolventElem_apply_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    ‖meanWeightedResolventElem P M lam f hf w hw
      (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz p‖ ≤ C_f := by
  have hP := prob_ier_bounds hM (N + 1); rw [meanWeightedResolventElem_apply hf hw hM]
  exact (norm_integral_le_of_norm_le (integrable_const C_f)
    (Filter.Eventually.of_forall fun ω ↦ norm_weightedResolventFunctional_le hf hCf hf_bdd
      (hw (N + 1)) (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω))
      hz p.1.coe_nonneg p.2.coe_nonneg)).trans_eq (by simp)

/-- Pointwise empirical sum bound `‖E[g_N](x, u, z)‖ ≤ (N + 1)⁻¹ ∑_k f(x, w_{N+1,k})`. -/
theorem norm_meanWeightedResolventElem_apply_le_empiricalSum {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsIERKernel f) {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (x u : ℝ≥0) :
    ‖meanWeightedResolventElem P M lam f hf w hw
      (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x, u)‖ ≤
      (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ k : Fin (N + 1), f (x : ℝ) (w (N + 1) k) := by
  have hP := prob_ier_bounds hM (N + 1); rw [meanWeightedResolventElem_apply hf hw hM]
  exact (norm_integral_le_of_norm_le (integrable_const _)
    (Filter.Eventually.of_forall fun ω ↦ norm_weightedResolventFunctional_le_sum hf (hw (N + 1))
      (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω))
      hz x.coe_nonneg u.coe_nonneg)).trans_eq (by simp)

/-- Banach-norm bound `‖E[g_N]‖ ≤ C_f` in `WeightedContSpace`. -/
theorem norm_meanWeightedResolventElem_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ‖meanWeightedResolventElem P M lam f hf w hw
      (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz‖ ≤ C_f := by
  rw [WeightedContSpace.norm_le_iff hCf]; intro p
  exact (norm_meanWeightedResolventElem_apply_le hf hCf hf_bdd hw hM N hz p).trans
    (le_mul_of_one_le_right hCf (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg])))

private lemma norm_weightedResolventFunctional_sub_x_le {N : ℕ} {f : ℝ → ℝ → ℝ} {C_L : ℝ}
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {w : ℕ → ℕ → ℝ} (hw : ∀ k : Fin (N + 1), 0 ≤ w (N + 1) k)
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im)
    {x₁ x₂ u : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hu : 0 ≤ u) :
    ‖weightedResolventFunctional f w A z x₁ u - weightedResolventFunctional f w A z x₂ u‖ ≤
      C_L * |x₁ - x₂| := by
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [weightedResolventFunctional_apply, weightedResolventFunctional_apply, ← mul_sub, norm_mul,
    norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
  have hterm (k : Fin (N + 1)) :
      ‖(f x₁ (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * matResolvent A z k k) -
        (f x₂ (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * matResolvent A z k k)‖ ≤
        C_L * |x₁ - x₂| := by
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_exp_I_mul_le_one hu
      (im_matResolvent_self_pos hA hz k).le)).trans (hf_lip hx₁ hx₂ (hw k))
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
    hterm k).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]))) (inv_nonneg.mpr hN_pos.le)).trans_eq (by field_simp [hN_pos.ne'])

/-- First-coordinate Lipschitz bound for `meanWeightedResolventElem` uniform in `N` and `u`. -/
theorem norm_meanWeightedResolventElem_sub_x_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_L : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (x₁ x₂ u : ℝ≥0) :
    ‖meanWeightedResolventElem P M lam f hf w hw
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x₁, u) -
      meanWeightedResolventElem P M lam f hf w hw
        (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz (x₂, u)‖ ≤
      C_L * |(x₁ : ℝ) - (x₂ : ℝ)| := by
  have hP := prob_ier_bounds hM (N + 1)
  have hint (x : ℝ≥0) : Integrable (fun ω ↦ weightedResolventFunctional f w
      (sparseScaledAdj lam (M (N + 1) ω)) z (x : ℝ) (u : ℝ)) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      weightedResolventFunctional f w (sparseScaledAdj lam B.1) z (x : ℝ) (u : ℝ)
  rw [meanWeightedResolventElem_apply hf hw hM, meanWeightedResolventElem_apply hf hw hM,
    ← integral_sub (hint x₁) (hint x₂)]
  exact (norm_integral_le_of_norm_le (integrable_const (C_L * |(x₁ : ℝ) - (x₂ : ℝ)|))
    (Filter.Eventually.of_forall fun ω ↦ norm_weightedResolventFunctional_sub_x_le hf_lip
      (hw (N + 1)) (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω))
      hz x₁.coe_nonneg x₂.coe_nonneg u.coe_nonneg)).trans_eq (by simp)

/-- Pointwise bound `‖E[G_N](x, u, z)‖ ≤ 1`. -/
theorem norm_meanConstResolventElem_apply_le_one {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    ‖meanConstResolventElem P M lam (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz p‖ ≤ 1 := by
  have hP := prob_ier_bounds hM (N + 1); rw [meanConstResolventElem_apply hM]
  exact (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun ω ↦ norm_resolventFunctionalG_le_one _
      (isSymm_sparseScaledAdj lam ((hM.symmBernoulli (N + 1)).isSymm ω))
      p.2.coe_nonneg hz)).trans_eq (by simp)

/-- Banach-norm bound `‖E[G_N]‖ ≤ 1` in `WeightedContSpace`. -/
theorem norm_meanConstResolventElem_le_one {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ‖meanConstResolventElem P M lam (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz‖ ≤ 1 := by
  rw [WeightedContSpace.norm_le_iff zero_le_one]; intro p; rw [one_mul]
  exact (norm_meanConstResolventElem_apply_le_one hM N hz p).trans
    (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg]))

/-! ### Section 2: Lemma 4.6 (`\label{pap1-gyLipschitz}`) and differentiability witness -/

/-- Counterexample witnessing that Assumption A.4 (`IsLipschitzIERKernel`) does not imply
everywhere partial differentiability `∂_y f(x, y)` (literal gap in `main.tex:1882`). -/
theorem lipschitzIERKernel_not_differentiableAt_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ max (1 - |x - 1| - |y - 1|) 0
    IsLipschitzIERKernel f ∧ ¬ DifferentiableAt ℝ (fun y ↦ f 1 y) 1 := by
  intro f; rw [isLipschitzIERKernel_def, isIERKernel_def]
  refine ⟨⟨⟨fun x y _ _ ↦ by dsimp [f]; ring_nf, fun _ _ _ _ ↦ le_max_right _ _,
      (by fun_prop : Continuous (Function.uncurry f)).continuousOn,
      ⟨1, zero_lt_one, fun x y _ _ ↦ max_le (by linarith [abs_nonneg (x - 1), abs_nonneg (y - 1)])
        zero_le_one⟩⟩,
    ⟨1, zero_le_one, fun x₁ x₂ y _ _ _ ↦ ?_⟩⟩, fun hdiff ↦ ?_⟩
  · have hmax := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul
      (1 - |x₁ - 1| - |y - 1|) (1 - |x₂ - 1| - |y - 1|)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hmax
    refine hmax.trans ?_
    rw [show (1 - |x₁ - 1| - |y - 1|) - (1 - |x₂ - 1| - |y - 1|) = |x₂ - 1| - |x₁ - 1| by ring,
      one_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by
      rw [show (x₂ - 1) - (x₁ - 1) = -(x₁ - x₂) by ring, abs_neg])
  · have hev : (fun y : ℝ ↦ 1 - f 1 y) =ᶠ[𝓝 (1 : ℝ)] fun y : ℝ ↦ |y - 1| := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) zero_lt_one] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      dsimp [f]; simp [abs_zero, sub_zero, max_eq_left (by linarith : 0 ≤ 1 - |y - 1|)]
    have habs : DifferentiableAt ℝ (fun y : ℝ ↦ |y - 1|) ((0 : ℝ) + 1) := by
      simpa using ((differentiableAt_const (1 : ℝ)).sub hdiff).congr_of_eventuallyEq hev.symm
    exact not_differentiableAt_abs_zero (by
      simpa [Function.comp_def] using DifferentiableAt.comp (0 : ℝ) habs
        ((differentiableAt_id (𝕜 := ℝ)).add (differentiableAt_const (1 : ℝ))))

private lemma continuous_expectedExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (lam : ℝ) (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ)
    (z : ℂ) (y : ℝ) :
    Continuous fun v : ℝ ↦ ∫ ω, Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z y (v / lam)) ∂P := by
  let μ := canonicalBernoulliMeasure p
  have hP := (isSymmetricBernoulliMatrix_def P M p ▸ hM).1
  have heq (v : ℝ) : ∫ ω, Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z y (v / lam)) ∂P =
      ∑ σ : canonicalBernoulliSpace N, μ.real {σ} • Complex.exp ((lam : ℂ) *
        weightedResolventFunctional f w (sparseScaledAdj lam (canonicalBernoulliMatrix N σ))
          z y (v / lam)) := by
    rw [integral_eq_canonicalBernoulli hM fun B ↦ Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam B.1) z y (v / lam)),
      integral_fintype (integrable_of_fintype_discrete μ _)]
  simp_rw [heq]; exact continuous_finset_sum_bounds Finset.univ fun σ _ ↦ by
    simp only [weightedResolventFunctional_apply]; fun_prop

private lemma norm_expDegreeBessel_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_nn : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y) {H : ℝ → ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH_bnd : ∀ ⦃y v : ℝ⦄, 0 ≤ y → 0 < v → ‖H y v‖ ≤ M) {y : ℝ} (hy : 0 ≤ y) (u : ℝ) :
    ‖(Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z (H y) u‖ ≤
      (3 * M / Real.sqrt z.im) * Real.sqrt u := by
  have hexp : ‖(Real.exp (-lam * degreeFn f μ_w y) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [degreeFn_nonneg hμ hf_nn hy]
  rw [norm_mul]
  exact (mul_le_mul hexp (norm_besselTransform_le_sqrt hz hM
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hH_bnd hy hv) u)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma norm_expDegreeBessel_sub_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f C_L M L_H : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hf : IsIERKernel f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (hCL : 0 ≤ C_L)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {H : ℝ → ℝ → ℂ} (hM : 0 ≤ M) (hL_H : 0 ≤ L_H)
    (hH_meas : ∀ ⦃y : ℝ⦄, 0 ≤ y → AEStronglyMeasurable (H y) (volume.restrict (Set.Ioi 0)))
    (hH_bnd : ∀ ⦃y v : ℝ⦄, 0 ≤ y → 0 < v → ‖H y v‖ ≤ M)
    (hH_lip : ∀ ⦃y₁ y₂ v : ℝ⦄, 0 ≤ y₁ → 0 ≤ y₂ → 0 < v → ‖H y₁ v - H y₂ v‖ ≤ L_H * |y₁ - y₂|)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (u : ℝ) :
    ‖(Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) * besselTransform z (H y₁) u -
      (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) * besselTransform z (H y₂) u‖ ≤
      (3 * (lam * C_L * M + L_H) / Real.sqrt z.im) * Real.sqrt u * |y₁ - y₂| := by
  have hd_lip := abs_degreeFn_sub_le hμ (fun _ _ hx hy ↦ hf.symm hx hy) hf.continuousOn
    (fun _ _ hx hy ↦ ⟨hf.nonneg hx hy, hf_bdd hx hy⟩) hf_lip hy₁ hy₂
  have hexp_diff : ‖(Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) -
      (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ)‖ ≤ lam * C_L * |y₁ - y₂| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_exp_neg_sub_exp_neg_le_bounds hlam.le
      (degreeFn_nonneg hμ (fun _ _ hx hy ↦ hf.nonneg hx hy) hy₁)
      (degreeFn_nonneg hμ (fun _ _ hx hy ↦ hf.nonneg hx hy) hy₂)).trans
      ((mul_le_mul_of_nonneg_left hd_lip hlam.le).trans_eq (by ring))
  have hexp2 : ‖(Real.exp (-lam * degreeFn f μ_w y₂) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [degreeFn_nonneg hμ (fun _ _ hx hy ↦ hf.nonneg hx hy) hy₂]
  have hb1 := norm_besselTransform_le_sqrt hz hM
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hH_bnd hy₁ hv) u
  have hb_diff : ‖besselTransform z (H y₁) u - besselTransform z (H y₂) u‖ ≤
      (3 * (L_H * |y₁ - y₂|) / Real.sqrt z.im) * Real.sqrt u := by
    rw [besselTransform_sub_of_bdd hz (hH_meas hy₁) (hH_meas hy₂)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hH_bnd hy₁ hv)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hH_bnd hy₂ hv) u]
    exact norm_besselTransform_le_sqrt hz (mul_nonneg hL_H (abs_nonneg _))
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hH_lip hy₁ hy₂ hv) u
  rw [show (Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) * besselTransform z (H y₁) u -
      (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) * besselTransform z (H y₂) u =
      ((Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) - (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ)) *
        besselTransform z (H y₁) u +
      (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) *
        (besselTransform z (H y₁) u - besselTransform z (H y₂) u) by ring]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
  calc _ ≤ (lam * C_L * |y₁ - y₂|) * ((3 * M / Real.sqrt z.im) * Real.sqrt u) +
        1 * ((3 * (L_H * |y₁ - y₂|) / Real.sqrt z.im) * Real.sqrt u) :=
      add_le_add (mul_le_mul hexp_diff hb1 (norm_nonneg _) (by positivity))
        (mul_le_mul hexp2 hb_diff (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Pointwise bound `‖E[exp(λ g_N(·, y, v/λ, z))]‖ ≤ exp(λ C_f)`. -/
theorem norm_expectedExp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    {p : Fin N → Fin N → ℝ} (hM : IsSymmetricBernoulliMatrix P M p)
    {lam C_f : ℝ} {f : ℝ → ℝ → ℝ} (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hf : IsIERKernel f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ k : Fin N, 0 ≤ w N k) {z : ℂ} (hz : 0 < z.im) {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    ‖∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
      (sparseScaledAdj lam (M ω)) z y (v / lam)) ∂P‖ ≤ Real.exp (lam * C_f) := by
  refine (norm_integral_le_of_norm_le (integrable_const (Real.exp (lam * C_f)))
    (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  exact mul_le_mul_of_nonneg_left (norm_weightedResolventFunctional_le hf hCf hf_bdd hw
    (isSymm_sparseScaledAdj lam (hM.isSymm ω)) hz hy (div_nonneg hv hlam.le)) hlam.le

private lemma norm_expectedExp_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {M : Ω → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → Fin (N + 1) → ℝ} (hM : IsSymmetricBernoulliMatrix P M p)
    {lam C_f C_L : ℝ} {f : ℝ → ℝ → ℝ} (hlam : 0 < lam) (hCf : 0 ≤ C_f) (hCL : 0 ≤ C_L)
    (hf : IsIERKernel f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {w : ℕ → ℕ → ℝ} (hw : ∀ k : Fin (N + 1), 0 ≤ w (N + 1) k) {z : ℂ} (hz : 0 < z.im)
    {y₁ y₂ v : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hv : 0 ≤ v) :
    ‖∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
        (sparseScaledAdj lam (M ω)) z y₁ (v / lam)) ∂P -
      ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
        (sparseScaledAdj lam (M ω)) z y₂ (v / lam)) ∂P‖ ≤
      lam * Real.exp (2 * lam * C_f) * C_L * |y₁ - y₂| := by
  have hint (y : ℝ) : Integrable (fun ω ↦ Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z y (v / lam))) P :=
    integrable_of_symmBernoulli hM fun B ↦ Complex.exp ((lam : ℂ) *
      weightedResolventFunctional f w (sparseScaledAdj lam B.1) z y (v / lam))
  rw [← integral_sub (hint y₁) (hint y₂)]
  refine (norm_integral_le_of_norm_le (integrable_const (lam * Real.exp (2 * lam * C_f) * C_L *
    |y₁ - y₂|)) (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
  have hA := isSymm_sparseScaledAdj lam (hM.isSymm ω)
  have hb (y : ℝ) (hy : 0 ≤ y) :
      ‖(lam : ℂ) * weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z y (v / lam)‖ ≤
        lam * C_f := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left (norm_weightedResolventFunctional_le hf hCf hf_bdd hw hA hz hy
      (div_nonneg hv hlam.le)) hlam.le
  refine (norm_exp_sub_exp_le _ _).trans ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hdiff := norm_weightedResolventFunctional_sub_x_le hf_lip hw hA hz hy₁ hy₂
    (div_nonneg hv hlam.le)
  calc _ ≤ (lam * (C_L * |y₁ - y₂|)) * Real.exp (2 * lam * C_f) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiff hlam.le)
          (Real.exp_le_exp.mpr (by linarith [hb y₁ hy₁, hb y₂ hy₂])) (Real.exp_pos _).le
          (by positivity)
    _ = _ := by ring

/-- Uniform `O(√u)` bound on `[0, ∞)` for the `E[exp(λ g_N)]` Bessel integrand (Lemma 4.6). -/
theorem norm_expectedExpBessel_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f : ℝ} {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) {y u : ℝ} (hy : 0 ≤ y) :
    ‖(Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z (fun v ↦ ∫ ω, Complex.exp
        ((lam : ℂ) * weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω))
          z y (v / lam)) ∂(P (N + 1))) u‖ ≤
      (3 * Real.exp (lam * C_f) / Real.sqrt z.im) * Real.sqrt u := by
  have hP := prob_ier_bounds hM (N + 1)
  exact norm_expDegreeBessel_le hlam hz hμ (fun _ _ hx hy' ↦ hf.nonneg hx hy')
    (Real.exp_pos _).le (fun y' v' hy' hv' ↦ norm_expectedExp_le (hM.symmBernoulli (N + 1))
      hlam hCf hf hf_bdd (hw (N + 1)) hz hy' hv'.le) hy u

/-- Uniform `O(√u)` Lipschitz bound in `y ≥ 0` for the `E[exp(λ g_N)]` Bessel factor. -/
theorem norm_expectedExpBessel_sub_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f C_L : ℝ} {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (hCL : 0 ≤ C_L)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {y₁ y₂ u : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    ‖(Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) * besselTransform z (fun v ↦ ∫ ω, Complex.exp
          ((lam : ℂ) * weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω))
            z y₁ (v / lam)) ∂(P (N + 1))) u -
      (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) * besselTransform z (fun v ↦ ∫ ω, Complex.exp
          ((lam : ℂ) * weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω))
            z y₂ (v / lam)) ∂(P (N + 1))) u‖ ≤
      (3 * lam * C_L * (Real.exp (lam * C_f) + Real.exp (2 * lam * C_f)) / Real.sqrt z.im) *
        Real.sqrt u * |y₁ - y₂| := by
  have hP := prob_ier_bounds hM (N + 1)
  refine (norm_expDegreeBessel_sub_le hlam hz hμ hf hf_bdd hCL hf_lip
    (M := Real.exp (lam * C_f)) (L_H := lam * Real.exp (2 * lam * C_f) * C_L)
    (Real.exp_pos _).le (by positivity)
    (fun y _ ↦ (continuous_expectedExp (hM.symmBernoulli (N + 1)) lam f w z y)
      |>.aestronglyMeasurable)
    (fun y v hy hv ↦ norm_expectedExp_le (hM.symmBernoulli (N + 1)) hlam hCf hf hf_bdd
      (hw (N + 1)) hz hy hv.le)
    (fun y₁' y₂' v hy₁' hy₂' hv ↦ norm_expectedExp_sub_le (hM.symmBernoulli (N + 1)) hlam hCf hCL
      hf hf_bdd hf_lip (hw (N + 1)) hz hy₁' hy₂' hv.le) hy₁ hy₂ u).trans_eq (by ring)

/-- Uniform `O(√u)` bound on `[0, ∞)` for `I_g(y)` (Lemma 4.6). -/
theorem norm_kernel_mul_expectedExpBessel_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f : ℝ} {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (N : ℕ) {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖(f x y : ℂ) * (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z
        (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
          (sparseScaledAdj lam (M (N + 1) ω)) z y (v / lam)) ∂(P (N + 1))) u‖ ≤
      (3 * C_f * Real.exp (lam * C_f) / Real.sqrt z.im) * Real.sqrt u := by
  rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg hx hy)]
  exact (mul_le_mul (hf_bdd hx hy)
    (norm_expectedExpBessel_le hlam hz hμ hf hCf hf_bdd hw hM N hy)
    (norm_nonneg _) hCf).trans_eq (by ring)

/-- Derivative-free Lemma 4.6 (`\label{pap1-gyLipschitz}`): `I_g(y)` is uniformly `O(√u)`
Lipschitz on `[0, ∞)` in `y`, independently of `N`, `x ≥ 0`, and `u ≥ 0`. -/
theorem norm_kernel_mul_expectedExpBessel_sub_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam C_f C_L : ℝ} {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (hCL : 0 ≤ C_L)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {w : ℕ → ℕ → ℝ} (hw : ∀ N : ℕ, ∀ i : Fin N, 0 ≤ w N i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) {x y₁ y₂ u : ℝ}
    (hx : 0 ≤ x) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    ‖(f x y₁ : ℂ) * (Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) * besselTransform z
          (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
            (sparseScaledAdj lam (M (N + 1) ω)) z y₁ (v / lam)) ∂(P (N + 1))) u -
      (f x y₂ : ℂ) * (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) * besselTransform z
          (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
            (sparseScaledAdj lam (M (N + 1) ω)) z y₂ (v / lam)) ∂(P (N + 1))) u‖ ≤
      (3 * (C_L * Real.exp (lam * C_f) +
          C_f * lam * C_L * (Real.exp (lam * C_f) + Real.exp (2 * lam * C_f))) /
        Real.sqrt z.im) * Real.sqrt u * |y₁ - y₂| := by
  set B₁ := (Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) * besselTransform z (fun v ↦ ∫ ω,
    Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
      (sparseScaledAdj lam (M (N + 1) ω)) z y₁ (v / lam)) ∂(P (N + 1))) u
  set B₂ := (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) * besselTransform z (fun v ↦ ∫ ω,
    Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
      (sparseScaledAdj lam (M (N + 1) ω)) z y₂ (v / lam)) ∂(P (N + 1))) u
  rw [mul_assoc (f x y₁ : ℂ), mul_assoc (f x y₂ : ℂ),
    show (f x y₁ : ℂ) * B₁ - (f x y₂ : ℂ) * B₂ =
      ((f x y₁ - f x y₂ : ℝ) : ℂ) * B₁ + (f x y₂ : ℂ) * (B₁ - B₂) by push_cast; ring]
  have hf_r : |f x y₁ - f x y₂| ≤ C_L * |y₁ - y₂| := by
    rw [hf.symm hx hy₁, hf.symm hx hy₂]; exact hf_lip hy₁ hy₂ hx
  have h1 := norm_expectedExpBessel_le hlam hz hμ hf hCf hf_bdd hw hM N hy₁ (u := u)
  have h2 := norm_expectedExpBessel_sub_le hlam hz hμ hf hCf hf_bdd hCL hf_lip hw hM N
    hy₁ hy₂ (u := u)
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf.nonneg hx hy₂)]
  calc _ ≤ (C_L * |y₁ - y₂|) * ((3 * Real.exp (lam * C_f) / Real.sqrt z.im) * Real.sqrt u) +
        f x y₂ * ((3 * lam * C_L * (Real.exp (lam * C_f) + Real.exp (2 * lam * C_f)) /
          Real.sqrt z.im) * Real.sqrt u * |y₁ - y₂|) :=
      add_le_add (mul_le_mul hf_r h1 (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left h2 (hf.nonneg hx hy₂))
    _ ≤ (C_L * |y₁ - y₂|) * ((3 * Real.exp (lam * C_f) / Real.sqrt z.im) * Real.sqrt u) +
        C_f * ((3 * lam * C_L * (Real.exp (lam * C_f) + Real.exp (2 * lam * C_f)) /
          Real.sqrt z.im) * Real.sqrt u * |y₁ - y₂|) := by
      gcongr; exact hf_bdd hx hy₂
    _ = _ := by ring

/-- Uniform `O(√u)` bound on `[0, ∞)` for the `exp(λ φ)` Bessel integrand when `φ` is pointwise
bounded by `R`. -/
theorem norm_expDegree_bessel_exp_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam R : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hf : IsIERKernel f)
    {φ : WeightedContSpace} (hφ_bdd : ∀ p, ‖φ p‖ ≤ R) {y u : ℝ} (hy : 0 ≤ y) :
    ‖(Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z (fun v ↦
        Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam)))) u‖ ≤
      (3 * Real.exp (lam * R) / Real.sqrt z.im) * Real.sqrt u := by
  refine norm_expDegreeBessel_le (H := fun y' v' ↦ Complex.exp ((lam : ℂ) *
    φ (Real.toNNReal y', Real.toNNReal (v' / lam))))
    hlam hz hμ (fun _ _ hx hy' ↦ hf.nonneg hx hy')
    (M := Real.exp (lam * R)) (Real.exp_pos _).le (fun y' v' _ _ ↦ ?_) hy u
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  exact mul_le_mul_of_nonneg_left (hφ_bdd _) hlam.le

/-- Uniform `O(√u)` Lipschitz bound in `y ≥ 0` for the `exp(λ φ)` Bessel integrand when `φ` is
pointwise bounded by `R` and `L`-Lipschitz in its first coordinate. -/
theorem norm_expDegree_bessel_exp_sub_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f C_L R L : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hf : IsIERKernel f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) (hCL : 0 ≤ C_L)
    (hf_lip : ∀ ⦃x₁ x₂ y : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y → |f x₁ y - f x₂ y| ≤ C_L * |x₁ - x₂|)
    {φ : WeightedContSpace} (hφ_bdd : ∀ p, ‖φ p‖ ≤ R) (hL : 0 ≤ L)
    (hφ_lip : ∀ x₁ x₂ u : ℝ≥0, ‖φ (x₁, u) - φ (x₂, u)‖ ≤ L * |(x₁ : ℝ) - (x₂ : ℝ)|)
    {y₁ y₂ u : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    ‖(Real.exp (-lam * degreeFn f μ_w y₁) : ℂ) * besselTransform z (fun v ↦
          Complex.exp ((lam : ℂ) * φ (Real.toNNReal y₁, Real.toNNReal (v / lam)))) u -
      (Real.exp (-lam * degreeFn f μ_w y₂) : ℂ) * besselTransform z (fun v ↦
          Complex.exp ((lam : ℂ) * φ (Real.toNNReal y₂, Real.toNNReal (v / lam)))) u‖ ≤
      (3 * (lam * C_L * Real.exp (lam * R) + lam * Real.exp (2 * lam * R) * L) /
        Real.sqrt z.im) * Real.sqrt u * |y₁ - y₂| := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hφ_bdd (0, 0))
  have hc (y : ℝ) : Continuous fun v : ℝ ↦
      Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))) :=
    Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
      (continuous_const.prodMk (continuous_real_toNNReal.comp (continuous_id.div_const lam)))))
  refine (norm_expDegreeBessel_sub_le hlam hz hμ hf hf_bdd hCL hf_lip
    (M := Real.exp (lam * R)) (L_H := lam * Real.exp (2 * lam * R) * L)
    (Real.exp_pos _).le (by positivity) (fun y _ ↦ (hc y).aestronglyMeasurable)
    (fun y v _ _ ↦ by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      exact mul_le_mul_of_nonneg_left (hφ_bdd _) hlam.le)
    (fun y₁' y₂' v hy₁' hy₂' _ ↦ ?_) hy₁ hy₂ u).trans_eq (by ring)
  refine (norm_exp_sub_exp_le _ _).trans ?_
  have hb (y : ℝ) : ‖(lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))‖ ≤ lam * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left (hφ_bdd _) hlam.le
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hdiff := hφ_lip (Real.toNNReal y₁') (Real.toNNReal y₂') (Real.toNNReal (v / lam))
  rw [Real.coe_toNNReal y₁' hy₁', Real.coe_toNNReal y₂' hy₂'] at hdiff
  calc _ ≤ (lam * (L * |y₁' - y₂'|)) * Real.exp (2 * lam * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiff hlam.le)
          (Real.exp_le_exp.mpr (by linarith [hb y₁', hb y₂'])) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end Papers.arxiv_2312_02805

end
