module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhankar Mondal, M. Thamban Nair, "A
   source identification problem in a bi-parabolic equation: convergence rates and some optimal
   results", arXiv:2304.08035 (v2), https://arxiv.org/abs/2304.08035v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08035.StabilityEstimate

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Quasi-Reversibility Method and A Priori Error Estimates

Formalization of Section 4 (intro and Subsection 4.1) of Subhankar Mondal and M. Thamban Nair,
*A source identification problem in a bi-parabolic equation: convergence rates and some optimal
results* (`arXiv:2304.08035v2`).

## Main declarations

- **Ill-posedness counterexample**: `illPosedData`, `illPosedSource`, `illPosedness_example`,
  `illPosedness_example_of_piecewise`, `illPosedness_example_of_assumptionMain`.
- **QRM mild solution, forward operator $\mathbb{T}_\alpha$, and bounded inverse
  $\mathbb{T}_\alpha^{-1}$**: `IsQrmMildSolution`, `qrmMildSolution`,
  `isQrmMildSolution_qrmMildSolution`, `unique_isQrmMildSolution`, `qrmForwardOp`,
  `mul_norm_le_norm_qrmForwardOp`, `qrmRegularizer`, `norm_qrmRegularizer_le`,
  `qrmRegularizerScale`, `qrmForwardOp_qrmRegularizerScale`, `qrmRegularizerScale_qrmForwardOp`.
- **A priori error estimates**: `norm_qrmRegularizer_sub_noisy_le`,
  `norm_sub_qrmRegularizer_le_lt`, `norm_sub_qrmRegularizer_le_ge`, `apriori_preparatory`,
  `qrm_err_est_apriori_lt_exact`, `qrm_err_est_apriori_lt`, `qrm_err_est_apriori_ge_exact`,
  `qrm_err_est_apriori_ge`, `qrm_err_est_apriori`, `qrm_err_est_apriori_of_piecewise`,
  `qrm_err_est_apriori_of_assumptionMain`, `apriori_rate_b_eq_two`, `apriori_rate_four_le`,
  `exists_unitSquareDomain_qrm_witness`.

## Source correspondence

Corresponds to compiled `main.tex` (`arXiv:2304.08035v2`),
Section 4 intro and Subsection 4.1 (lines 456–636):
- Example 4.1: `illPosedData`, `illPosedSource`, `illPosedness_example`,
  `illPosedness_example_of_piecewise`, `illPosedness_example_of_assumptionMain`.
- Definition 4.2, equations (4.3) and (4.4):
  `IsQrmMildSolution`, `qrmMildSolution`, `isQrmMildSolution_qrmMildSolution`,
  `unique_isQrmMildSolution`, `qrmForwardOp`, `mul_norm_le_norm_qrmForwardOp`, `qrmRegularizer`,
  `qrmRegularizerScale`, `qrmForwardOp_qrmRegularizerScale`, `qrmRegularizerScale_qrmForwardOp`,
  `norm_qrmRegularizer_le`.
- Theorem 4.3: `norm_qrmRegularizer_sub_noisy_le`,
  `norm_sub_qrmRegularizer_le_lt`, `norm_sub_qrmRegularizer_le_ge`, `apriori_preparatory`.
- Theorem 4.4: `qrm_err_est_apriori_lt_exact`,
  `qrm_err_est_apriori_lt`, `qrm_err_est_apriori_ge_exact`, `qrm_err_est_apriori_ge`,
  `qrm_err_est_apriori`, `qrm_err_est_apriori_of_piecewise`,
  `qrm_err_est_apriori_of_assumptionMain`.
- Remark 4.5: `apriori_rate_b_eq_two`, `apriori_rate_four_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_08035

open DirichletLaplacian Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Example 4.1: Ill-Posedness of the Inverse Source Problem -/

section IllPosedness

/-- Perturbed final-time data $\tilde{h}_k = \frac{1}{\kappa_k} \varphi_k$ for the
ill-posedness counterexample. -/
noncomputable def illPosedData {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (k : ℕ) : L2Space Ω :=
  (κ k)⁻¹ • basis k

/-- Definitional expansion of `illPosedData`. -/
theorem illPosedData_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (k : ℕ) :
    illPosedData basis κ k = (κ k)⁻¹ • basis k := by
  unfold illPosedData; rfl

/-- Exact source $\tilde{f}_k = \frac{1}{\kappa_k \mu_k} \varphi_k$ corresponding to
$\tilde{h}_k$ in the ill-posedness counterexample. -/
noncomputable def illPosedSource {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ) (k : ℕ) :
    L2Space Ω :=
  (κ k * modalEigenvalue κ ψ τ k)⁻¹ • basis k

/-- Definitional expansion of `illPosedSource`. -/
theorem illPosedSource_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ) (k : ℕ) :
    illPosedSource basis κ ψ τ k = (κ k * modalEigenvalue κ ψ τ k)⁻¹ • basis k := by
  unfold illPosedSource; rfl

/-- Ill-posedness of the inverse source problem: the sequence
$\tilde{h}_k = \kappa_k^{-1} \varphi_k$ satisfies $\mathbb{T} \tilde{f}_k = \tilde{h}_k$ and
$\|\tilde{h}_k - 0\|_{L^2(\Omega)} \to 0$, while
$\|\tilde{f}_k - 0\|_{L^2(\Omega)} \ge \|\psi\|_\infty^{-1} \kappa_k \to \infty$ as
$k \to \infty$. -/
theorem illPosedness_example {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hpsi_pos : 0 < psiSupNorm ψ τ) (hne : ∀ k, modalEigenvalue κ ψ τ k ≠ 0) :
    (∀ k, forwardOp basis κ ψ τ (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ)
        (illPosedSource basis κ ψ τ k) = illPosedData basis κ k) ∧
      Tendsto (fun k ↦ ‖illPosedData basis κ k - 0‖) atTop (𝓝 0) ∧
      (∀ k, (psiSupNorm ψ τ)⁻¹ * κ k ≤ ‖illPosedSource basis κ ψ τ k - 0‖) ∧
      Tendsto (fun k ↦ ‖illPosedSource basis κ ψ τ k - 0‖) atTop atTop := by
  let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
  have hnorm_basis : ∀ k, ‖basis k‖ = 1 := fun k ↦ basis.orthonormal.1 k
  have hfwd : ∀ k, forwardOp basis κ ψ τ hbdd (illPosedSource basis κ ψ τ k) =
      illPosedData basis κ k := fun k ↦ by
    rw [illPosedSource_def, illPosedData_def, map_smul, forwardOp_basis, smul_smul]
    congr 1
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (hne k), mul_one]
  have hdata_norm : ∀ k, ‖illPosedData basis κ k - 0‖ = (κ k)⁻¹ := fun k ↦ by
    rw [sub_zero, illPosedData_def, norm_smul, Real.norm_eq_abs, hnorm_basis k, mul_one,
      abs_of_pos (inv_pos.mpr (heig.eigval_pos k))]
  have htend_data : Tendsto (fun k ↦ ‖illPosedData basis κ k - 0‖) atTop (𝓝 0) := by
    simpa only [hdata_norm, Function.comp_def] using
      tendsto_inv_atTop_zero.comp heig.eigval_tendsto
  have hsrc_lb : ∀ k, (psiSupNorm ψ τ)⁻¹ * κ k ≤ ‖illPosedSource basis κ ψ τ k - 0‖ := fun k ↦ by
    have hκk : 0 < κ k := heig.eigval_pos k
    have hμk : 0 < |modalEigenvalue κ ψ τ k| := abs_pos.mpr (hne k)
    have hnorm_eq : ‖illPosedSource basis κ ψ τ k - 0‖ =
        (κ k * |modalEigenvalue κ ψ τ k|)⁻¹ := by
      rw [sub_zero, illPosedSource_def, norm_smul, Real.norm_eq_abs, hnorm_basis k, mul_one,
        abs_inv, abs_mul, abs_of_pos hκk]
    have hμ_ub := abs_modalEigenvalue_le hκk hτ.le hψ
    have hprod_ub : κ k * |modalEigenvalue κ ψ τ k| ≤ psiSupNorm ψ τ / κ k := by
      calc κ k * |modalEigenvalue κ ψ τ k|
          ≤ κ k * (psiSupNorm ψ τ / (κ k) ^ 2) := mul_le_mul_of_nonneg_left hμ_ub hκk.le
        _ = psiSupNorm ψ τ / κ k := by field_simp [hκk.ne']
    have hinv_lb : (psiSupNorm ψ τ / κ k)⁻¹ ≤ (κ k * |modalEigenvalue κ ψ τ k|)⁻¹ :=
      inv_anti₀ (mul_pos hκk hμk) hprod_ub
    calc (psiSupNorm ψ τ)⁻¹ * κ k
        = (psiSupNorm ψ τ / κ k)⁻¹ := by field_simp [hpsi_pos.ne', hκk.ne']
      _ ≤ ‖illPosedSource basis κ ψ τ k - 0‖ := hnorm_eq ▸ hinv_lb
  have htend_src : Tendsto (fun k ↦ ‖illPosedSource basis κ ψ τ k - 0‖) atTop atTop :=
    tendsto_atTop_mono hsrc_lb
      (heig.eigval_tendsto.const_mul_atTop (inv_pos.mpr hpsi_pos))
  exact ⟨hfwd, htend_data, hsrc_lb, htend_src⟩

/-- Ill-posedness of the inverse source problem under `PiecewiseAssumptionMain ψ τ`, deriving
`0 < psiSupNorm ψ τ` and `μ_k ≠ 0` automatically. -/
theorem illPosedness_example_of_piecewise {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ : ℝ} (hpiece : PiecewiseAssumptionMain ψ τ) :
    (∀ k, forwardOp basis κ ψ τ
        (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hpiece.pos_tau.le hpiece.continuousOn)
        (illPosedSource basis κ ψ τ k) = illPosedData basis κ k) ∧
      Tendsto (fun k ↦ ‖illPosedData basis κ k - 0‖) atTop (𝓝 0) ∧
      (∀ k, (psiSupNorm ψ τ)⁻¹ * κ k ≤ ‖illPosedSource basis κ ψ τ k - 0‖) ∧
      Tendsto (fun k ↦ ‖illPosedSource basis κ ψ τ k - 0‖) atTop atTop := by
  have hτ : 0 < τ := hpiece.pos_tau
  have hψ : ContinuousOn ψ (Set.Icc 0 τ) := hpiece.continuousOn
  have hpsi_pos : 0 < psiSupNorm ψ τ := by
    rw [piecewiseAssumptionMain_def] at hpiece
    obtain ⟨_, τ₀, hτ₀, κ₁, hκ₁, hlow, _⟩ := hpiece
    have hτ_mem : τ ∈ Set.Icc τ₀ τ := ⟨hτ₀.2.le, le_rfl⟩
    exact lt_of_lt_of_le hκ₁ ((hlow τ hτ_mem).trans (abs_le_psiSupNorm hψ ⟨hτ.le, le_rfl⟩))
  have hne : ∀ k, modalEigenvalue κ ψ τ k ≠ 0 :=
    modalEigenvalue_ne_zero_of_piecewise hτ hψ hpiece heig.eigval_zero_pos heig.eigval_mono
  exact illPosedness_example heig hτ hψ hpsi_pos hne

/-- Ill-posedness of the inverse source problem under `AssumptionMain ψ τ` and continuity on
`[0, τ]`. -/
theorem illPosedness_example_of_assumptionMain {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ : ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hassump : AssumptionMain ψ τ) :
    (∀ k, forwardOp basis κ ψ τ
        (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hassump.pos_tau.le hψ)
        (illPosedSource basis κ ψ τ k) = illPosedData basis κ k) ∧
      Tendsto (fun k ↦ ‖illPosedData basis κ k - 0‖) atTop (𝓝 0) ∧
      (∀ k, (psiSupNorm ψ τ)⁻¹ * κ k ≤ ‖illPosedSource basis κ ψ τ k - 0‖) ∧
      Tendsto (fun k ↦ ‖illPosedSource basis κ ψ τ k - 0‖) atTop atTop :=
  illPosedness_example_of_piecewise heig (hassump.toPiecewise hψ)

end IllPosedness

/-! ### 2. QRM Mild Solution, Forward Operator $\mathbb{T}_\alpha$, and Bounded Inverse
$\mathbb{T}_\alpha^{-1}$ -/

section QrmMildAndOperators

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- QRM mild solution predicate: a function $v \in C([0, \tau]; L^2(\Omega))$ is a QRM mild
solution for source data $\tilde{f} \in L^2(\Omega)$ if
$\langle v(t), \varphi_n \rangle = (1 + \alpha \kappa_n^b) \mu_n(t) \langle \tilde{f}, \varphi_n
\rangle$ for all $t \in [0, \tau]$ and $n \in \mathbb{N}$ (constructed on $\mathbb{H}_{b - 2}$).
-/
def IsQrmMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ)
    (τ b α : ℝ) (fTilde : L2Space Ω) (v : ℝ → L2Space Ω) : Prop :=
  ContinuousOn v (Set.Icc 0 τ) ∧
    ∀ t ∈ Set.Icc 0 τ, ∀ n : ℕ,
      basis.repr (v t) n = (1 + α * (κ n) ^ b) * modalKernel κ ψ n t * basis.repr fTilde n

/-- Definitional expansion of `IsQrmMildSolution`. -/
theorem isQrmMildSolution_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ)
    (τ b α : ℝ) (fTilde : L2Space Ω) (v : ℝ → L2Space Ω) :
    IsQrmMildSolution basis κ ψ τ b α fTilde v ↔
      ContinuousOn v (Set.Icc 0 τ) ∧
        ∀ t ∈ Set.Icc 0 τ, ∀ n : ℕ,
          basis.repr (v t) n = (1 + α * (κ n) ^ b) * modalKernel κ ψ n t * basis.repr fTilde n := by
  unfold IsQrmMildSolution; rfl

/-- Canonical QRM mild solution
$v(t) = \sum_{n=0}^\infty (1 + \alpha \kappa_n^b) \mu_n(t) \langle \tilde{f}, \varphi_n \rangle
\varphi_n$ on $[0, \tau]$, totalized by `0` outside $[0, \tau]$ or when coefficients fail to be
square-summable. -/
noncomputable def qrmMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ)
    (τ b α : ℝ) (fTilde : L2Space Ω) (t : ℝ) : L2Space Ω := by
  classical
  exact if h : t ∈ Set.Icc 0 τ ∧
      Memℓp (fun n ↦ (1 + α * (κ n) ^ b) * modalKernel κ ψ n t * basis.repr fTilde n) 2 then
    basis.repr.symm ⟨_, h.2⟩
  else 0

/-- Initial condition $v(0) = 0$ for `qrmMildSolution`. -/
@[simp]
theorem qrmMildSolution_zero
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ)
    (τ b α : ℝ) (fTilde : L2Space Ω) :
    qrmMildSolution basis κ ψ τ b α fTilde 0 = 0 := by
  classical
  rw [qrmMildSolution]
  split_ifs with h
  · apply basis.repr.injective
    ext n
    simp [modalKernel_zero]
  · rfl

private lemma abs_qrmWeight_mul_modalKernel_le
    {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ b α t : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 0 ≤ b) (hα : 0 ≤ α) (ht : t ∈ Set.Icc 0 τ) (n : ℕ) :
    |(1 + α * (κ n) ^ b) * modalKernel κ ψ n t| ≤
      ((κ 0) ^ (-b) + α) * psiSupNorm ψ τ * (κ n) ^ (b - 2) := by
  have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
  have hκn_le : (κ n) ^ (-b) ≤ (κ 0) ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hκ0 (hmono (Nat.zero_le n)) (neg_nonpos.mpr hb)
  have h1_eq : (1 : ℝ) = (κ n) ^ (-b) * (κ n) ^ b := by
    rw [← Real.rpow_add hκn, neg_add_cancel, Real.rpow_zero]
  have hwt_pos : 0 ≤ 1 + α * (κ n) ^ b := add_nonneg zero_le_one
    (mul_nonneg hα (Real.rpow_nonneg hκn.le b))
  have hwt_le : 1 + α * (κ n) ^ b ≤ ((κ 0) ^ (-b) + α) * (κ n) ^ b := by
    calc 1 + α * (κ n) ^ b
        = ((κ n) ^ (-b) + α) * (κ n) ^ b := by rw [add_mul, ← h1_eq]
      _ ≤ ((κ 0) ^ (-b) + α) * (κ n) ^ b :=
          mul_le_mul_of_nonneg_right (add_le_add hκn_le le_rfl) (Real.rpow_nonneg hκn.le b)
  have hker := abs_modalKernel_le_div hκn hψ ht
  have hpow_split : (κ n) ^ b / (κ n) ^ 2 = (κ n) ^ (b - 2) := by
    rw [show (κ n) ^ 2 = (κ n) ^ (2 : ℝ) from (Real.rpow_two (κ n)).symm,
      ← Real.rpow_sub hκn]
  rw [abs_mul, abs_of_nonneg hwt_pos]
  calc (1 + α * (κ n) ^ b) * |modalKernel κ ψ n t|
      ≤ (((κ 0) ^ (-b) + α) * (κ n) ^ b) * (psiSupNorm ψ τ / (κ n) ^ 2) :=
        mul_le_mul hwt_le hker (abs_nonneg _)
          (mul_nonneg (add_nonneg (Real.rpow_nonneg hκ0.le _) hα) (Real.rpow_nonneg hκn.le _))
    _ = ((κ 0) ^ (-b) + α) * psiSupNorm ψ τ * ((κ n) ^ b / (κ n) ^ 2) := by ring
    _ = ((κ 0) ^ (-b) + α) * psiSupNorm ψ τ * (κ n) ^ (b - 2) := by rw [hpow_split]

private lemma memℓp_qrmMildSolution_coeff
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ b α t : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 0 ≤ b) (hα : 0 ≤ α) {fTilde : L2Space Ω} (hf : basis.MemHilbertScale κ (b - 2) fTilde)
    (ht : t ∈ Set.Icc 0 τ) :
    Memℓp (fun n ↦ (1 + α * (κ n) ^ b) * modalKernel κ ψ n t * basis.repr fTilde n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  let M : ℝ := ((κ 0) ^ (-b) + α) * psiSupNorm ψ τ
  rw [HilbertBasis.memHilbertScale_def] at hf
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hf.mul_left (M ^ 2))
  have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
  have hbd := abs_qrmWeight_mul_modalKernel_le hκ0 hmono hψ hb hα ht n
  have hsq : ((1 + α * (κ n) ^ b) * modalKernel κ ψ n t) ^ 2 ≤
      M ^ 2 * (κ n) ^ (2 * (b - 2)) := by
    rw [← sq_abs ((1 + α * (κ n) ^ b) * modalKernel κ ψ n t)]
    calc |(1 + α * (κ n) ^ b) * modalKernel κ ψ n t| ^ 2
        ≤ (M * (κ n) ^ (b - 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      _ = M ^ 2 * (κ n) ^ (2 * (b - 2)) := by
          rw [mul_pow, ← Real.rpow_two ((κ n) ^ (b - 2)), ← Real.rpow_mul hκn.le, mul_comm (b - 2)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [mul_pow]
  calc ((1 + α * (κ n) ^ b) * modalKernel κ ψ n t) ^ 2 * (basis.repr fTilde n) ^ 2
      ≤ (M ^ 2 * (κ n) ^ (2 * (b - 2))) * (basis.repr fTilde n) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = M ^ 2 * ((κ n) ^ (2 * (b - 2)) * (basis.repr fTilde n) ^ 2) := by ring

/-- Modal coordinate formula for `qrmMildSolution`: for $t \in [0, \tau]$ and
$\tilde{f} \in \mathbb{H}_{b - 2}$,
$\langle \varphi_n, v(t) \rangle = (1 + \alpha \kappa_n^b) \mu_n(t) \langle \varphi_n,
\tilde{f} \rangle$. -/
theorem repr_qrmMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ b α t : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hα : 0 ≤ α) {fTilde : L2Space Ω} (hf : basis.MemHilbertScale κ (b - 2) fTilde)
    (ht : t ∈ Set.Icc 0 τ) (n : ℕ) :
    basis.repr (qrmMildSolution basis κ ψ τ b α fTilde t) n =
      (1 + α * (κ n) ^ b) * modalKernel κ ψ n t * basis.repr fTilde n := by
  classical
  have hmem := memℓp_qrmMildSolution_coeff basis hκ0 hmono hψ (by linarith) hα hf ht
  rw [qrmMildSolution]
  split_ifs with h
  · simp
  · exact (h ⟨ht, hmem⟩).elim

/-- Time continuity $v \in C([0, \tau]; L^2(\Omega))$ of `qrmMildSolution` for $b \ge 2$,
$\alpha \ge 0$, $\psi \in C([0, \tau])$, and $\tilde{f} \in \mathbb{H}_{b - 2}$. -/
theorem continuousOn_qrmMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ b α : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hα : 0 ≤ α) {fTilde : L2Space Ω} (hf : basis.MemHilbertScale κ (b - 2) fTilde) :
    ContinuousOn (qrmMildSolution basis κ ψ τ b α fTilde) (Set.Icc 0 τ) := by
  intro t₀ ht₀
  have hnorm_sq : Tendsto
      (fun t ↦ ‖qrmMildSolution basis κ ψ τ b α fTilde t -
        qrmMildSolution basis κ ψ τ b α fTilde t₀‖ ^ 2)
      (𝓝[Set.Icc 0 τ] t₀) (𝓝 0) := by
    let M : ℝ := ((κ 0) ^ (-b) + α) * psiSupNorm ψ τ
    let bound : ℕ → ℝ :=
      fun n ↦ (2 * M) ^ 2 * ((κ n) ^ (2 * (b - 2)) * (basis.repr fTilde n) ^ 2)
    have hsum_f : Summable fun n ↦ (κ n) ^ (2 * (b - 2)) * (basis.repr fTilde n) ^ 2 := by
      rwa [HilbertBasis.memHilbertScale_def] at hf
    have hsum_bound : Summable bound := hsum_f.mul_left ((2 * M) ^ 2)
    let g : ℝ → ℕ → ℝ := fun t n ↦
      ((1 + α * (κ n) ^ b) * (modalKernel κ ψ n t - modalKernel κ ψ n t₀)) ^ 2 *
        (basis.repr fTilde n) ^ 2
    have hterm : ∀ n : ℕ, Tendsto (g · n) (𝓝[Set.Icc 0 τ] t₀) (𝓝 0) := fun n ↦ by
      have hcont := (continuousOn_modalKernel (κ := κ) (n := n) hψ t₀ ht₀).tendsto
      have hsub : Tendsto (fun t ↦ ((1 + α * (κ n) ^ b) *
          (modalKernel κ ψ n t - modalKernel κ ψ n t₀)) ^ 2 * (basis.repr fTilde n) ^ 2)
          (𝓝[Set.Icc 0 τ] t₀)
          (𝓝 (((1 + α * (κ n) ^ b) * (modalKernel κ ψ n t₀ - modalKernel κ ψ n t₀)) ^ 2 *
            (basis.repr fTilde n) ^ 2)) :=
        (((hcont.sub_const _).const_mul _).pow 2).mul_const _
      simpa only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] using hsub
    have hle : ∀ᶠ t in 𝓝[Set.Icc 0 τ] t₀, ∀ n, ‖g t n‖ ≤ bound n := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht n
      have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
      have hb0 : 0 ≤ b := by linarith
      have hbt := abs_qrmWeight_mul_modalKernel_le hκ0 hmono hψ hb0 hα ht n
      have hbt₀ := abs_qrmWeight_mul_modalKernel_le hκ0 hmono hψ hb0 hα ht₀ n
      have hdiff : |(1 + α * (κ n) ^ b) * (modalKernel κ ψ n t - modalKernel κ ψ n t₀)| ≤
          2 * M * (κ n) ^ (b - 2) := by
        calc |(1 + α * (κ n) ^ b) * (modalKernel κ ψ n t - modalKernel κ ψ n t₀)|
            = |(1 + α * (κ n) ^ b) * modalKernel κ ψ n t -
                (1 + α * (κ n) ^ b) * modalKernel κ ψ n t₀| := by ring_nf
          _ ≤ |(1 + α * (κ n) ^ b) * modalKernel κ ψ n t| +
                |(1 + α * (κ n) ^ b) * modalKernel κ ψ n t₀| := abs_sub _ _
          _ ≤ M * (κ n) ^ (b - 2) + M * (κ n) ^ (b - 2) := add_le_add hbt hbt₀
          _ = 2 * M * (κ n) ^ (b - 2) := by ring
      have hsq : ((1 + α * (κ n) ^ b) * (modalKernel κ ψ n t - modalKernel κ ψ n t₀)) ^ 2 ≤
          (2 * M) ^ 2 * (κ n) ^ (2 * (b - 2)) := by
        rw [← sq_abs ((1 + α * (κ n) ^ b) * (modalKernel κ ψ n t - modalKernel κ ψ n t₀))]
        calc |(1 + α * (κ n) ^ b) * (modalKernel κ ψ n t - modalKernel κ ψ n t₀)| ^ 2
            ≤ (2 * M * (κ n) ^ (b - 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          _ = (2 * M) ^ 2 * (κ n) ^ (2 * (b - 2)) := by
              rw [mul_pow, ← Real.rpow_two ((κ n) ^ (b - 2)), ← Real.rpow_mul hκn.le,
                mul_comm (b - 2)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      calc ((1 + α * (κ n) ^ b) * (modalKernel κ ψ n t - modalKernel κ ψ n t₀)) ^ 2 *
            (basis.repr fTilde n) ^ 2
          ≤ ((2 * M) ^ 2 * (κ n) ^ (2 * (b - 2))) * (basis.repr fTilde n) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = bound n := by dsimp only [bound]; ring
    have htsum : Tendsto (fun t ↦ ∑' n, g t n) (𝓝[Set.Icc 0 τ] t₀) (𝓝 (∑' _ : ℕ, (0 : ℝ))) :=
      tendsto_tsum_of_dominated_convergence hsum_bound hterm hle
    rw [tsum_zero] at htsum
    refine htsum.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [← basis.tsum_norm_sq_inner]
    refine tsum_congr fun n ↦ ?_
    change g t n = ‖⟪basis n, qrmMildSolution basis κ ψ τ b α fTilde t -
      qrmMildSolution basis κ ψ τ b α fTilde t₀⟫_ℝ‖ ^ 2
    rw [← basis.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
      repr_qrmMildSolution basis hκ0 hmono hψ hb hα hf ht n,
      repr_qrmMildSolution basis hκ0 hmono hψ hb hα hf ht₀ n, Real.norm_eq_abs, sq_abs]
    dsimp only [g]
    ring
  have hnorm : Tendsto
      (fun t ↦ ‖qrmMildSolution basis κ ψ τ b α fTilde t -
        qrmMildSolution basis κ ψ τ b α fTilde t₀‖)
      (𝓝[Set.Icc 0 τ] t₀) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- `qrmMildSolution` satisfies `IsQrmMildSolution` whenever `0 < κ 0`, `Monotone κ`,
`ContinuousOn ψ (Set.Icc 0 τ)`, `2 ≤ b`, `0 ≤ α`, and `basis.MemHilbertScale κ (b - 2) fTilde`.
-/
theorem isQrmMildSolution_qrmMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ b α : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hα : 0 ≤ α) {fTilde : L2Space Ω}
    (hf : basis.MemHilbertScale κ (b - 2) fTilde) :
    IsQrmMildSolution basis κ ψ τ b α fTilde (qrmMildSolution basis κ ψ τ b α fTilde) :=
  ⟨continuousOn_qrmMildSolution basis hκ0 hmono hψ hb hα hf,
    fun _ ht n ↦ repr_qrmMildSolution basis hκ0 hmono hψ hb hα hf ht n⟩

/-- Uniqueness of QRM mild solutions on $[0, \tau]$. -/
theorem unique_isQrmMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ b α : ℝ}
    {fTilde : L2Space Ω} {v₁ v₂ : ℝ → L2Space Ω}
    (hv₁ : IsQrmMildSolution basis κ ψ τ b α fTilde v₁)
    (hv₂ : IsQrmMildSolution basis κ ψ τ b α fTilde v₂) :
    ∀ t ∈ Set.Icc 0 τ, v₁ t = v₂ t := fun t ht ↦ by
  apply basis.repr.injective
  ext n
  rw [hv₁.2 t ht n, hv₂.2 t ht n]

/-- Elementary QRM coercivity inequality: for $b \ge 2$, $\alpha \ge 0$, and $\lambda \ge 0$,
$\alpha^{2/b} \lambda^2 \le 1 + \alpha \lambda^b$. -/
theorem one_add_mul_rpow_ge {α b lam : ℝ} (hb : 2 ≤ b) (hα : 0 ≤ α) (hlam : 0 ≤ lam) :
    α ^ (2 / b) * lam ^ 2 ≤ 1 + α * lam ^ b := by
  have hb_pos : 0 < b := by linarith
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [Real.zero_rpow (div_pos two_pos hb_pos).ne', zero_mul, zero_mul, add_zero]
    exact zero_le_one
  · rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [sq, mul_zero, mul_zero, Real.zero_rpow hb_pos.ne', mul_zero, add_zero]
      exact zero_le_one
    · have hge1 : 1 ≤ 1 + α * lam ^ b := by linarith [mul_nonneg hα (Real.rpow_nonneg hlam b)]
      have h1 : (α * lam ^ b) ^ (2 : ℝ) ≤ (1 + α * lam ^ b) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : (1 + α * lam ^ b) ^ (2 : ℝ) ≤ (1 + α * lam ^ b) ^ b :=
        Real.rpow_le_rpow_of_exponent_le hge1 hb
      have h3 : ((α * lam ^ b) ^ (2 : ℝ)) ^ (1 / b) ≤ ((1 + α * lam ^ b) ^ b) ^ (1 / b) :=
        Real.rpow_le_rpow (by positivity) (h1.trans h2) (by positivity)
      have hL : ((α * lam ^ b) ^ (2 : ℝ)) ^ (1 / b) = α ^ (2 / b) * lam ^ 2 := by
        rw [← Real.rpow_mul (by positivity), mul_one_div,
          Real.mul_rpow hα (Real.rpow_nonneg hlam b), ← Real.rpow_mul hlam,
          show b * (2 / b) = (2 : ℝ) by field_simp [hb_pos.ne'], Real.rpow_two]
      have hR : ((1 + α * lam ^ b) ^ b) ^ (1 / b) = 1 + α * lam ^ b := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hb_pos.ne', Real.rpow_one]
      rwa [hL, hR] at h3

/-- The QRM forward operator $\mathbb{T}_\alpha : \mathbb{H}_{b - 2} \to_L L^2(\Omega)$
mapping $\tilde{f} \in \mathbb{H}_{b - 2}$ to $v(\tau) = \sum_{n=0}^\infty
(1 + \alpha \kappa_n^b) \mu_n \langle \tilde{f}, \varphi_n \rangle \varphi_n$. -/
noncomputable def qrmForwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) (ψ : ℝ → ℝ) (τ b α : ℝ)
    (hb : 2 ≤ b) (hα : 0 ≤ α) (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    HilbertBasis.HilbertScale basis κ hκ (b - 2) →L[ℝ] L2Space Ω :=
  let M : ℝ := ((κ 0) ^ (-b) + α) * psiSupNorm ψ τ
  have hM_nn : 0 ≤ M :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg (hκ 0).le _) hα) (psiSupNorm_nonneg ψ τ)
  have hbound : ∀ fTilde : HilbertBasis.HilbertScale basis κ hκ (b - 2),
      ‖qrmMildSolution basis κ ψ τ b α fTilde.val τ‖ ≤ M * ‖fTilde‖ := fun fTilde ↦ by
    have hτ_mem : τ ∈ Set.Icc 0 τ := ⟨hτ.le, le_rfl⟩
    have hsum_v : Summable fun n ↦
        (basis.repr (qrmMildSolution basis κ ψ τ b α fTilde.val τ) n) ^ 2 := by
      simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        basis.summable_norm_sq_inner (qrmMildSolution basis κ ψ τ b α fTilde.val τ)
    have hsum_f : Summable fun n ↦ (κ n) ^ (2 * (b - 2)) * (basis.repr fTilde.val n) ^ 2 :=
      fTilde.mem
    have hsq : ‖qrmMildSolution basis κ ψ τ b α fTilde.val τ‖ ^ 2 ≤ (M * ‖fTilde‖) ^ 2 := by
      rw [← basis.tsum_norm_sq_inner, mul_pow,
        HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
        basis.hilbertScaleNorm_sq (fun n ↦ (hκ n).le) (b - 2) fTilde.val, ← tsum_mul_left]
      have hnorm_eq :
          (∑' n, ‖⟪basis n, qrmMildSolution basis κ ψ τ b α fTilde.val τ⟫_ℝ‖ ^ 2) =
            ∑' n, (basis.repr (qrmMildSolution basis κ ψ τ b α fTilde.val τ) n) ^ 2 :=
        tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      rw [hnorm_eq]
      refine hsum_v.tsum_le_tsum (fun n ↦ ?_) (hsum_f.mul_left (M ^ 2))
      rw [repr_qrmMildSolution basis (hκ 0) hmono hψ hb hα fTilde.mem hτ_mem n, mul_pow]
      have hb0 : 0 ≤ b := by linarith
      have hbd := abs_qrmWeight_mul_modalKernel_le (hκ 0) hmono hψ hb0 hα hτ_mem n
      have hcoeff_sq : ((1 + α * (κ n) ^ b) * modalKernel κ ψ n τ) ^ 2 ≤
          M ^ 2 * (κ n) ^ (2 * (b - 2)) := by
        rw [← sq_abs ((1 + α * (κ n) ^ b) * modalKernel κ ψ n τ)]
        calc |(1 + α * (κ n) ^ b) * modalKernel κ ψ n τ| ^ 2
            ≤ (M * (κ n) ^ (b - 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
          _ = M ^ 2 * (κ n) ^ (2 * (b - 2)) := by
              rw [mul_pow, ← Real.rpow_two ((κ n) ^ (b - 2)), ← Real.rpow_mul (hκ n).le,
                mul_comm (b - 2)]
      calc ((1 + α * (κ n) ^ b) * modalKernel κ ψ n τ) ^ 2 * (basis.repr fTilde.val n) ^ 2
          ≤ (M ^ 2 * (κ n) ^ (2 * (b - 2))) * (basis.repr fTilde.val n) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff_sq (sq_nonneg _)
        _ = M ^ 2 * ((κ n) ^ (2 * (b - 2)) * (basis.repr fTilde.val n) ^ 2) := by ring
    nlinarith [norm_nonneg (qrmMildSolution basis κ ψ τ b α fTilde.val τ),
      mul_nonneg hM_nn (norm_nonneg fTilde)]
  LinearMap.mkContinuous
    { toFun := fun fTilde ↦ qrmMildSolution basis κ ψ τ b α fTilde.val τ
      map_add' := fun f₁ f₂ ↦ by
        apply basis.repr.injective
        ext n
        rw [map_add, lp.coeFn_add, Pi.add_apply,
          repr_qrmMildSolution basis (hκ 0) hmono hψ hb hα (f₁ + f₂).mem ⟨hτ.le, le_rfl⟩ n,
          repr_qrmMildSolution basis (hκ 0) hmono hψ hb hα f₁.mem ⟨hτ.le, le_rfl⟩ n,
          repr_qrmMildSolution basis (hκ 0) hmono hψ hb hα f₂.mem ⟨hτ.le, le_rfl⟩ n,
          HilbertBasis.HilbertScale.val_add, map_add, lp.coeFn_add, Pi.add_apply]
        ring
      map_smul' := fun r fTilde ↦ by
        apply basis.repr.injective
        ext n
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          repr_qrmMildSolution basis (hκ 0) hmono hψ hb hα (r • fTilde).mem ⟨hτ.le, le_rfl⟩ n,
          repr_qrmMildSolution basis (hκ 0) hmono hψ hb hα fTilde.mem ⟨hτ.le, le_rfl⟩ n,
          HilbertBasis.HilbertScale.val_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    M hbound

/-- Definitional expansion of `qrmForwardOp`. -/
theorem qrmForwardOp_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) (ψ : ℝ → ℝ) (τ b α : ℝ)
    (hb : 2 ≤ b) (hα : 0 ≤ α) (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (fTilde : HilbertBasis.HilbertScale basis κ hκ (b - 2)) :
    qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde =
      qrmMildSolution basis κ ψ τ b α fTilde.val τ := by
  unfold qrmForwardOp; rfl

/-- Evaluating the QRM mild solution at final time $\tau$ equals `qrmForwardOp`. -/
theorem qrmForwardOp_apply_eq_qrmMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) (ψ : ℝ → ℝ) (τ b α : ℝ)
    (hb : 2 ≤ b) (hα : 0 ≤ α) (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (fTilde : HilbertBasis.HilbertScale basis κ hκ (b - 2)) :
    qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde =
      qrmMildSolution basis κ ψ τ b α fTilde.val τ := by
  rw [qrmForwardOp_def]

/-- Modal coordinate formula for `qrmForwardOp`:
$\langle \varphi_n, \mathbb{T}_\alpha \tilde{f} \rangle =
(1 + \alpha \kappa_n^b) \mu_n \langle \varphi_n, \tilde{f} \rangle$. -/
@[simp, grind =]
theorem repr_qrmForwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) (ψ : ℝ → ℝ) (τ b α : ℝ)
    (hb : 2 ≤ b) (hα : 0 ≤ α) (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (fTilde : HilbertBasis.HilbertScale basis κ hκ (b - 2)) (n : ℕ) :
    basis.repr (qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde) n =
      (1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n * basis.repr fTilde.val n := by
  rw [qrmForwardOp_def, repr_qrmMildSolution basis (hκ 0) hmono hψ hb hα fTilde.mem
    ⟨hτ.le, le_rfl⟩ n, modalEigenvalue_def]

/-- Coercivity bound for $\mathbb{T}_\alpha$: when $|\mu_n| \ge C / \kappa_n^2$ for all $n$ with
$C > 0$,
$C \alpha^{2/b} \|\tilde{f}\|_{L^2(\Omega)} \le \|\mathbb{T}_\alpha \tilde{f}\|_{L^2(\Omega)}$. -/
theorem mul_norm_le_norm_qrmForwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b α C : ℝ}
    (hb : 2 ≤ b) (hα : 0 ≤ α) (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (fTilde : HilbertBasis.HilbertScale basis κ hκ (b - 2)) :
    C * α ^ (2 / b) * ‖fTilde.val‖ ≤
      ‖qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde‖ := by
  have hsum_f : Summable fun n ↦ (basis.repr fTilde.val n) ^ 2 := by
    simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      basis.summable_norm_sq_inner fTilde.val
  have hsum_T : Summable fun n ↦
      (basis.repr (qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde) n) ^ 2 := by
    simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      basis.summable_norm_sq_inner (qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde)
  have hsq : (C * α ^ (2 / b) * ‖fTilde.val‖) ^ 2 ≤
      ‖qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde‖ ^ 2 := by
    rw [mul_pow, ← basis.tsum_norm_sq_inner fTilde.val,
      ← basis.tsum_norm_sq_inner (qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde)]
    have hnorm_f : (∑' n, ‖⟪basis n, fTilde.val⟫_ℝ‖ ^ 2) =
        ∑' n, (basis.repr fTilde.val n) ^ 2 :=
      tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have hnorm_T :
        (∑' n, ‖⟪basis n, qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde⟫_ℝ‖ ^ 2) =
          ∑' n, (basis.repr (qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde) n) ^ 2 :=
      tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm_f, hnorm_T, ← tsum_mul_left]
    refine (hsum_f.mul_left ((C * α ^ (2 / b)) ^ 2)).tsum_le_tsum (fun n ↦ ?_) hsum_T
    rw [repr_qrmForwardOp, mul_pow]
    have hκn : 0 < κ n := hκ n
    have hlow1 : α ^ (2 / b) * (κ n) ^ 2 ≤ 1 + α * (κ n) ^ b :=
      one_add_mul_rpow_ge hb hα hκn.le
    have hlow2 : C ≤ (κ n) ^ 2 * |modalEigenvalue κ ψ τ n| :=
      (div_le_iff₀' (sq_pos_of_pos hκn)).mp (hC n)
    have hcoeff : C * α ^ (2 / b) ≤ |(1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n| := by
      have h1 : α ^ (2 / b) * C ≤ α ^ (2 / b) * ((κ n) ^ 2 * |modalEigenvalue κ ψ τ n|) :=
        mul_le_mul_of_nonneg_left hlow2 (Real.rpow_nonneg hα _)
      have h2 : (α ^ (2 / b) * (κ n) ^ 2) * |modalEigenvalue κ ψ τ n| ≤
          (1 + α * (κ n) ^ b) * |modalEigenvalue κ ψ τ n| :=
        mul_le_mul_of_nonneg_right hlow1 (abs_nonneg _)
      have hpos_wt : 0 ≤ 1 + α * (κ n) ^ b :=
        add_nonneg zero_le_one (mul_nonneg hα (Real.rpow_nonneg hκn.le b))
      rw [abs_mul, abs_of_nonneg hpos_wt]
      linarith
    have hcoeff_sq : (C * α ^ (2 / b)) ^ 2 ≤
        ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n) ^ 2 := by
      rw [← sq_abs ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)]
      exact pow_le_pow_left₀ (mul_nonneg hC_pos.le (Real.rpow_nonneg hα _)) hcoeff 2
    have hmul := mul_le_mul_of_nonneg_right hcoeff_sq (sq_nonneg (basis.repr fTilde.val n))
    calc C ^ 2 * (α ^ (2 / b)) ^ 2 * (basis.repr fTilde.val n) ^ 2
        = (C * α ^ (2 / b)) ^ 2 * (basis.repr fTilde.val n) ^ 2 := by ring
      _ ≤ ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n) ^ 2 * (basis.repr fTilde.val n) ^ 2 :=
          hmul
      _ = ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n * basis.repr fTilde.val n) ^ 2 := by
          ring
  have hlhs_nn : 0 ≤ C * α ^ (2 / b) * ‖fTilde.val‖ :=
    mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hα _)) (norm_nonneg _)
  nlinarith [norm_nonneg (qrmForwardOp basis κ hκ hmono ψ τ b α hb hα hτ hψ fTilde)]

private lemma abs_inv_qrmEigenvalue_le
    {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) {ψ : ℝ → ℝ} {τ b α C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (n : ℕ) :
    |((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹| ≤ (C * α ^ (2 / b))⁻¹ := by
  have hκn : 0 < κ n := hκ n
  have hlow1 : α ^ (2 / b) * (κ n) ^ 2 ≤ 1 + α * (κ n) ^ b :=
    one_add_mul_rpow_ge hb hα.le hκn.le
  have hlow2 : C ≤ (κ n) ^ 2 * |modalEigenvalue κ ψ τ n| :=
    (div_le_iff₀' (sq_pos_of_pos hκn)).mp (hC n)
  have hprod_pos : 0 < C * α ^ (2 / b) := mul_pos hC_pos (Real.rpow_pos_of_pos hα _)
  have hpos_wt : 0 ≤ 1 + α * (κ n) ^ b :=
    add_nonneg zero_le_one (mul_nonneg hα.le (Real.rpow_nonneg hκn.le b))
  have hge : C * α ^ (2 / b) ≤ |(1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n| := by
    rw [abs_mul, abs_of_nonneg hpos_wt]
    calc C * α ^ (2 / b)
        = α ^ (2 / b) * C := mul_comm _ _
      _ ≤ α ^ (2 / b) * ((κ n) ^ 2 * |modalEigenvalue κ ψ τ n|) :=
          mul_le_mul_of_nonneg_left hlow2 (Real.rpow_nonneg hα.le _)
      _ = (α ^ (2 / b) * (κ n) ^ 2) * |modalEigenvalue κ ψ τ n| := by ring
      _ ≤ (1 + α * (κ n) ^ b) * |modalEigenvalue κ ψ τ n| :=
          mul_le_mul_of_nonneg_right hlow1 (abs_nonneg _)
  rw [abs_inv]
  exact inv_anti₀ hprod_pos hge

/-- Uniform boundedness of the QRM inverse modal multipliers
$|((1 + \alpha \kappa_n^b) \mu_n)^{-1}|$. -/
theorem bddAbove_abs_inv_qrmEigenvalue
    {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) {ψ : ℝ → ℝ} {τ b α C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    BddAbove (Set.range fun n ↦ |((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹|) :=
  HilbertBasis.bddAbove_abs_of_forall_le (abs_inv_qrmEigenvalue_le hκ hb hα hC_pos hC)

/-- The bounded QRM inverse operator $\mathbb{T}_\alpha^{-1} : L^2(\Omega) \to_L L^2(\Omega)$
sending $h$ to $\sum_{n=0}^\infty \frac{\langle h, \varphi_n \rangle}{(1 + \alpha \kappa_n^b)
\mu_n} \varphi_n$. -/
noncomputable def qrmRegularizer
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    L2Space Ω →L[ℝ] L2Space Ω :=
  basis.diagonalCLM (fun n ↦ ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹)
    (bddAbove_abs_inv_qrmEigenvalue hκ hb hα hC_pos hC)

/-- Definitional expansion of `qrmRegularizer`. -/
theorem qrmRegularizer_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC =
      basis.diagonalCLM (fun n ↦ ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹)
        (bddAbove_abs_inv_qrmEigenvalue hκ hb hα hC_pos hC) := by
  unfold qrmRegularizer; rfl

/-- Modal coordinate formula for `qrmRegularizer`:
$\langle \varphi_n, \mathbb{T}_\alpha^{-1} h \rangle =
\frac{\langle \varphi_n, h \rangle}{(1 + \alpha \kappa_n^b) \mu_n}$. -/
@[simp, grind =]
theorem repr_qrmRegularizer
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (h : L2Space Ω) (n : ℕ) :
    basis.repr (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n =
      ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹ * basis.repr h n := by
  rw [qrmRegularizer_def, HilbertBasis.repr_diagonalCLM_apply]

/-- Operator norm bound for `qrmRegularizer`:
$\|\mathbb{T}_\alpha^{-1} h\|_{L^2(\Omega)} \le \frac{1}{C \alpha^{2/b}} \|h\|_{L^2(\Omega)}$. -/
theorem norm_qrmRegularizer_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (h : L2Space Ω) :
    ‖qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤
      (1 / (C * α ^ (2 / b))) * ‖h‖ := by
  have hprod_pos : 0 < C * α ^ (2 / b) := mul_pos hC_pos (Real.rpow_pos_of_pos hα _)
  have hop : ‖qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC‖ ≤ 1 / (C * α ^ (2 / b)) := by
    rw [qrmRegularizer_def, one_div]
    exact basis.norm_diagonalCLM_le _ _ (inv_nonneg.mpr hprod_pos.le)
      (abs_inv_qrmEigenvalue_le hκ hb hα hC_pos hC)
  exact (ContinuousLinearMap.le_opNorm _ h).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg h))

private lemma scale_qrm_coeff_bound
    {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) {ψ : ℝ → ℝ} {τ b α C : ℝ}
    (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (n : ℕ) :
    (κ n) ^ (2 * (b - 2)) *
        ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹ ^ 2 ≤
      (C * α)⁻¹ ^ 2 := by
  have hκn : 0 < κ n := hκ n
  have hμ_lb : C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n| := hC n
  have hμ_pos : 0 < |modalEigenvalue κ ψ τ n| :=
    lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos hκn)) hμ_lb
  have hwt_lb : α * (κ n) ^ b ≤ 1 + α * (κ n) ^ b := by linarith
  have hwt_pos : 0 < 1 + α * (κ n) ^ b := by
    have : 0 < α * (κ n) ^ b := mul_pos hα (Real.rpow_pos_of_pos hκn b)
    linarith
  have hden_lb : C * α * (κ n) ^ (b - 2) ≤
      (1 + α * (κ n) ^ b) * |modalEigenvalue κ ψ τ n| := by
    have hpow_eq : (κ n) ^ b / (κ n) ^ 2 = (κ n) ^ (b - 2) := by
      rw [show (κ n) ^ 2 = (κ n) ^ (2 : ℝ) from (Real.rpow_two (κ n)).symm, ← Real.rpow_sub hκn]
    calc C * α * (κ n) ^ (b - 2)
        = (α * (κ n) ^ b) * (C / (κ n) ^ 2) := by rw [← hpow_eq]; ring
      _ ≤ (1 + α * (κ n) ^ b) * |modalEigenvalue κ ψ τ n| :=
          mul_le_mul hwt_lb hμ_lb (div_nonneg hC_pos.le (sq_nonneg _)) hwt_pos.le
  have hratio : (κ n) ^ (b - 2) * |((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹| ≤
      (C * α)⁻¹ := by
    rw [abs_inv, abs_mul, abs_of_pos hwt_pos]
    have hpos_den : 0 < (1 + α * (κ n) ^ b) * |modalEigenvalue κ ψ τ n| := mul_pos hwt_pos hμ_pos
    have hpos_ca : 0 < C * α := mul_pos hC_pos hα
    rw [← div_eq_mul_inv, div_le_iff₀ hpos_den]
    calc (κ n) ^ (b - 2)
        = (C * α)⁻¹ * (C * α * (κ n) ^ (b - 2)) := by field_simp [hpos_ca.ne']
      _ ≤ (C * α)⁻¹ * ((1 + α * (κ n) ^ b) * |modalEigenvalue κ ψ τ n|) :=
          mul_le_mul_of_nonneg_left hden_lb (inv_pos.mpr hpos_ca).le
  have hsq : ((κ n) ^ (b - 2) * |((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹|) ^ 2 ≤
      (C * α)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hκn.le _) (abs_nonneg _)) hratio 2
  calc (κ n) ^ (2 * (b - 2)) * ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹ ^ 2
      = ((κ n) ^ (b - 2)) ^ 2 * |((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹| ^ 2 := by
          rw [sq_abs, ← Real.rpow_two ((κ n) ^ (b - 2)), ← Real.rpow_mul hκn.le,
            mul_comm (b - 2)]
    _ = ((κ n) ^ (b - 2) * |((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹|) ^ 2 := by ring
    _ ≤ (C * α)⁻¹ ^ 2 := hsq

/-- Regularity $\mathbb{T}_\alpha^{-1} h \in \mathbb{H}_{b - 2}$ for every
$h \in L^2(\Omega)$. -/
theorem memHilbertScale_qrmRegularizer
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (h : L2Space Ω) :
    basis.MemHilbertScale κ (b - 2)
      (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) := by
  rw [HilbertBasis.memHilbertScale_def]
  have hsum_h : Summable fun n ↦ (basis.repr h n) ^ 2 := by
    simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      basis.summable_norm_sq_inner h
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (hκ n).le _) (sq_nonneg _))
    (fun n ↦ ?_) (hsum_h.mul_left ((C * α)⁻¹ ^ 2))
  rw [repr_qrmRegularizer, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scale_qrm_coeff_bound hκ hα hC_pos hC n) (sq_nonneg _)

/-- $\mathbb{H}_{b - 2}$-norm bound
$\|\mathbb{T}_\alpha^{-1} h\|_{\mathbb{H}_{b - 2}} \le (C \alpha)^{-1} \|h\|_{L^2(\Omega)}$. -/
theorem hilbertScaleNorm_qrmRegularizer_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (h : L2Space Ω) :
    basis.hilbertScaleNorm κ (b - 2)
        (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) ≤
      (C * α)⁻¹ * ‖h‖ := by
  have hsum_h : Summable fun n ↦ (basis.repr h n) ^ 2 := by
    simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      basis.summable_norm_sq_inner h
  have hmem := memHilbertScale_qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h
  rw [HilbertBasis.memHilbertScale_def] at hmem
  have hsq : (basis.hilbertScaleNorm κ (b - 2)
      (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h)) ^ 2 ≤ ((C * α)⁻¹ * ‖h‖) ^ 2 := by
    rw [basis.hilbertScaleNorm_sq (fun n ↦ (hκ n).le) (b - 2), mul_pow,
      ← basis.tsum_norm_sq_inner h]
    have hnorm_h : (∑' n, ‖⟪basis n, h⟫_ℝ‖ ^ 2) = ∑' n, (basis.repr h n) ^ 2 :=
      tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm_h, ← tsum_mul_left]
    refine hmem.tsum_le_tsum (fun n ↦ ?_) (hsum_h.mul_left ((C * α)⁻¹ ^ 2))
    rw [repr_qrmRegularizer, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scale_qrm_coeff_bound hκ hα hC_pos hC n) (sq_nonneg _)
  have hlhs_nn : 0 ≤ basis.hilbertScaleNorm κ (b - 2)
      (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) :=
    basis.hilbertScaleNorm_nonneg _ _ _
  have hrhs_nn : 0 ≤ (C * α)⁻¹ * ‖h‖ := mul_nonneg (inv_nonneg.mpr (mul_pos hC_pos hα).le)
    (norm_nonneg _)
  nlinarith

/-- The QRM inverse lifted into the domain $\mathbb{H}_{b - 2}$:
$\mathbb{T}_\alpha^{-1} : L^2(\Omega) \to_L \mathbb{H}_{b - 2}$. -/
noncomputable def qrmRegularizerScale
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    L2Space Ω →L[ℝ] HilbertBasis.HilbertScale basis κ hκ (b - 2) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        ⟨qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h,
          memHilbertScale_qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h⟩
      map_add' := fun h₁ h₂ ↦ by ext1; exact map_add _ h₁ h₂
      map_smul' := fun r h ↦ by ext1; exact map_smul _ r h }
    (C * α)⁻¹
    fun h ↦ by
      rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm]
      exact hilbertScaleNorm_qrmRegularizer_le basis κ hκ ψ τ b α C hb hα hC_pos hC h

/-- Definitional expansion of `qrmRegularizerScale`. -/
theorem qrmRegularizerScale_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (h : L2Space Ω) :
    (qrmRegularizerScale basis κ hκ ψ τ b α C hb hα hC_pos hC h) =
      ⟨qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h,
        memHilbertScale_qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h⟩ := by
  unfold qrmRegularizerScale; rfl

/-- Underlying $L^2(\Omega)$ vector of `qrmRegularizerScale` coincides with `qrmRegularizer`. -/
@[simp, grind =]
theorem val_qrmRegularizerScale
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (h : L2Space Ω) :
    (qrmRegularizerScale basis κ hκ ψ τ b α C hb hα hC_pos hC h).val =
      qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h := by
  rw [qrmRegularizerScale_def]

/-- Modal coordinate formula for `qrmRegularizerScale`. -/
theorem repr_qrmRegularizerScale
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (h : L2Space Ω) (n : ℕ) :
    basis.repr (qrmRegularizerScale basis κ hκ ψ τ b α C hb hα hC_pos hC h).val n =
      ((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹ * basis.repr h n := by
  rw [val_qrmRegularizerScale, repr_qrmRegularizer]

/-- Scale-norm bound `‖qrmRegularizerScale ... h‖ ≤ (C * α)⁻¹ * ‖h‖`. -/
theorem norm_qrmRegularizerScale_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b α C : ℝ) (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (h : L2Space Ω) :
    ‖qrmRegularizerScale basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤ (C * α)⁻¹ * ‖h‖ := by
  rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, val_qrmRegularizerScale]
  exact hilbertScaleNorm_qrmRegularizer_le basis κ hκ ψ τ b α C hb hα hC_pos hC h

/-- Right-inverse identity $\mathbb{T}_\alpha (\mathbb{T}_\alpha^{-1} h) = h$ for every
$h \in L^2(\Omega)$. -/
theorem qrmForwardOp_qrmRegularizerScale
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) (ψ : ℝ → ℝ) (τ b α C : ℝ)
    (hb : 2 ≤ b) (hα : 0 < α) (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (h : L2Space Ω) :
    qrmForwardOp basis κ hκ hmono ψ τ b α hb hα.le hτ hψ
        (qrmRegularizerScale basis κ hκ ψ τ b α C hb hα hC_pos hC h) = h := by
  apply basis.repr.injective
  ext n
  rw [repr_qrmForwardOp, repr_qrmRegularizerScale]
  have hwt_pos : 0 < 1 + α * (κ n) ^ b := by
    have : 0 < α * (κ n) ^ b := mul_pos hα (Real.rpow_pos_of_pos (hκ n) b)
    linarith
  have hμ_ne : modalEigenvalue κ ψ τ n ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (hκ n))) (hC n))
  rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hwt_pos.ne' hμ_ne), one_mul]

/-- Left-inverse identity $\mathbb{T}_\alpha^{-1} (\mathbb{T}_\alpha \tilde{f}) = \tilde{f}$ for
every $\tilde{f} \in \mathbb{H}_{b - 2}$. -/
theorem qrmRegularizerScale_qrmForwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) (ψ : ℝ → ℝ) (τ b α C : ℝ)
    (hb : 2 ≤ b) (hα : 0 < α) (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (fTilde : HilbertBasis.HilbertScale basis κ hκ (b - 2)) :
    qrmRegularizerScale basis κ hκ ψ τ b α C hb hα hC_pos hC
        (qrmForwardOp basis κ hκ hmono ψ τ b α hb hα.le hτ hψ fTilde) = fTilde := by
  ext1
  apply basis.repr.injective
  ext n
  rw [repr_qrmRegularizerScale, repr_qrmForwardOp]
  have hwt_pos : 0 < 1 + α * (κ n) ^ b := by
    have : 0 < α * (κ n) ^ b := mul_pos hα (Real.rpow_pos_of_pos (hκ n) b)
    linarith
  have hμ_ne : modalEigenvalue κ ψ τ n ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (hκ n))) (hC n))
  rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hwt_pos.ne' hμ_ne), one_mul]

end QrmMildAndOperators

/-! ### 3. Theorem 4.3: Preparatory A Priori Error Estimates -/

section AprioriPreparatory

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Noise propagation estimate for the QRM regularizer:
$\|f_\alpha - f_\alpha^\delta\|_{L^2(\Omega)} \le \frac{1}{C} \frac{\delta}{\alpha^{2/b}}$
whenever $\|h - h^\delta\|_{L^2(\Omega)} \le \delta$. -/
theorem norm_qrmRegularizer_sub_noisy_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α δ C : ℝ} (hb : 2 ≤ b) (hα : 0 < α)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {h hNoisy : L2Space Ω} (hnoise : ‖h - hNoisy‖ ≤ δ) :
    ‖qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h -
        qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
      (1 / C) * (δ / α ^ (2 / b)) := by
  have hpos_rpow : 0 < α ^ (2 / b) := Real.rpow_pos_of_pos hα _
  have hpos_den : 0 < C * α ^ (2 / b) := mul_pos hC_pos hpos_rpow
  rw [← map_sub]
  refine (norm_qrmRegularizer_le basis κ hκ ψ τ b α C hb hα hC_pos hC (h - hNoisy)).trans ?_
  calc (1 / (C * α ^ (2 / b))) * ‖h - hNoisy‖
      ≤ (1 / (C * α ^ (2 / b))) * δ :=
        mul_le_mul_of_nonneg_left hnoise (div_nonneg zero_le_one hpos_den.le)
    _ = (1 / C) * (δ / α ^ (2 / b)) := by ring

private lemma norm_sub_qrmRegularizer_le_of_eta_bound
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α ϱ p C M : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hϱ : 0 < ϱ) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f)
    (hM : 0 ≤ M) (hη : ∀ n, etaAlphaBP α b p (κ n) ≤ M) :
    ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤ M * ϱ := by
  rw [mem_sourceSet_iff] at hf
  have hsum_err : Summable fun n ↦
      (basis.repr (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n) ^ 2 := by
    simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      basis.summable_norm_sq_inner (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h)
  have hsum_f : Summable fun n ↦ (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 := hf.1
  have hcoord : ∀ n,
      basis.repr (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n =
        etaAlphaBP α b p (κ n) * ((κ n) ^ p * basis.repr f n) := fun n ↦ by
    have hκn : 0 < κ n := hκ n
    have hμ_ne : modalEigenvalue κ ψ τ n ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos hκn)) (hC n))
    have hwt_pos : 0 < 1 + α * (κ n) ^ b := by
      have : 0 < α * (κ n) ^ b := mul_pos hα (Real.rpow_pos_of_pos hκn b)
      linarith
    have hpow_split : (κ n) ^ (b - p) * (κ n) ^ p = (κ n) ^ b := by
      rw [← Real.rpow_add hκn, sub_add_cancel]
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_qrmRegularizer, hh, repr_forwardOp]
    rw [etaAlphaBP_def]
    field_simp [hμ_ne, hwt_pos.ne']
    rw [mul_assoc, hpow_split]
    ring
  have hsq : ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ^ 2 ≤ (M * ϱ) ^ 2 := by
    rw [← basis.tsum_norm_sq_inner, mul_pow]
    have hnorm_eq :
        (∑' n, ‖⟪basis n, f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h⟫_ℝ‖ ^ 2) =
          ∑' n, (basis.repr (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n) ^ 2 :=
      tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have hhs_le : (basis.hilbertScaleNorm κ p f) ^ 2 ≤ ϱ ^ 2 :=
      pow_le_pow_left₀ (basis.hilbertScaleNorm_nonneg κ p f) hf.2 2
    have htsum_le :
        (∑' n, (basis.repr (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n) ^ 2) ≤
          M ^ 2 * ∑' n, (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 := by
      rw [← tsum_mul_left]
      refine hsum_err.tsum_le_tsum (fun n ↦ ?_) (hsum_f.mul_left (M ^ 2))
      rw [hcoord n, mul_pow, mul_pow]
      have hκn : 0 < κ n := hκ n
      have hκp_sq : ((κ n) ^ p) ^ 2 = (κ n) ^ (2 * p) := by
        rw [← Real.rpow_two ((κ n) ^ p), ← Real.rpow_mul hκn.le, mul_comm p]
      have hη_sq : (etaAlphaBP α b p (κ n)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (etaAlphaBP_nonneg hα.le hκn.le) (hη n) 2
      rw [hκp_sq]
      exact mul_le_mul_of_nonneg_right hη_sq
        (mul_nonneg (Real.rpow_nonneg hκn.le _) (sq_nonneg _))
    rw [hnorm_eq]
    calc (∑' n, (basis.repr (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n) ^ 2)
        ≤ M ^ 2 * ∑' n, (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 := htsum_le
      _ = M ^ 2 * (basis.hilbertScaleNorm κ p f) ^ 2 := by
          rw [basis.hilbertScaleNorm_sq (fun n ↦ (hκ n).le) p f]
      _ ≤ M ^ 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left hhs_le (sq_nonneg M)
  nlinarith [norm_nonneg (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h),
    mul_nonneg hM hϱ.le]

/-- Bias estimate in the regime $0 < p < b$:
$\|f - f_\alpha\|_{L^2(\Omega)} \le \frac{p}{b} \left(\frac{b - p}{p}\right)^{\frac{b - p}{b}}
\varrho \alpha^{\frac{p}{b}}$. -/
theorem norm_sub_qrmRegularizer_le_lt
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α ϱ p C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) :
    ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤
      ((p / b) * ((b - p) / p) ^ ((b - p) / b)) * ϱ * α ^ (p / b) := by
  have hb_pos : 0 < b := hp.trans hpb
  have hbp : 0 < b - p := sub_pos.mpr hpb
  let M : ℝ := (p / b) * ((b - p) / p) ^ ((b - p) / b) * α ^ (p / b)
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hle := norm_sub_qrmRegularizer_le_of_eta_bound basis hκ hb hα hϱ hC_pos hC hf hh hM
    fun n ↦ etaAlphaBP_le hα hp hpb (hκ n).le
  refine hle.trans_eq ?_
  dsimp only [M]
  ring

/-- Bias estimate in the regime $p \ge b$:
$\|f - f_\alpha\|_{L^2(\Omega)} \le \kappa_0^{b - p} \varrho \alpha$. -/
theorem norm_sub_qrmRegularizer_le_ge
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b α ϱ p C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hϱ : 0 < ϱ) (hbp : b ≤ p)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) :
    ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤
      (κ 0) ^ (b - p) * ϱ * α := by
  let M : ℝ := (κ 0) ^ (b - p) * α
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (hκ 0).le _) hα.le
  have hη : ∀ n, etaAlphaBP α b p (κ n) ≤ M := fun n ↦ by
    have hκn : 0 < κ n := hκ n
    have hden : 1 ≤ 1 + α * (κ n) ^ b := by
      linarith [mul_nonneg hα.le (Real.rpow_nonneg hκn.le b)]
    have hpow_le : (κ n) ^ (b - p) ≤ (κ 0) ^ (b - p) :=
      Real.rpow_le_rpow_of_nonpos (hκ 0) (hmono (Nat.zero_le n)) (sub_nonpos.mpr hbp)
    rw [etaAlphaBP_def]
    calc α * (κ n) ^ (b - p) / (1 + α * (κ n) ^ b)
        ≤ α * (κ n) ^ (b - p) :=
          div_le_self (mul_nonneg hα.le (Real.rpow_nonneg hκn.le _)) hden
      _ ≤ α * (κ 0) ^ (b - p) := mul_le_mul_of_nonneg_left hpow_le hα.le
      _ = M := mul_comm _ _
  have hle := norm_sub_qrmRegularizer_le_of_eta_bound basis hκ hb hα hϱ hC_pos hC hf hh hM hη
  refine hle.trans_eq ?_
  dsimp only [M]
  ring

/-- Preparatory a priori QRM estimates: combined noise-propagation bound and bias bound for the
QRM regularizer $f_\alpha = \mathbb{T}_\alpha^{-1} h$, $f_\alpha^\delta =
\mathbb{T}_\alpha^{-1} h^\delta$. -/
theorem apriori_preparatory
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b α δ ϱ p C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hϱ : 0 < ϱ) (hp : 0 < p)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) (hnoise : ‖h - hNoisy‖ ≤ δ) :
    ‖qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h -
          qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
        (1 / C) * (δ / α ^ (2 / b)) ∧
      if p < b then
        ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤
          ((p / b) * ((b - p) / p) ^ ((b - p) / b)) * ϱ * α ^ (p / b)
      else
        ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤
          (κ 0) ^ (b - p) * ϱ * α := by
  refine ⟨norm_qrmRegularizer_sub_noisy_le basis hκ hb hα hC_pos hC hnoise, ?_⟩
  split_ifs with hpb
  · exact norm_sub_qrmRegularizer_le_lt basis hκ hb hα hϱ hp hpb hC_pos hC hf hh
  · exact norm_sub_qrmRegularizer_le_ge basis hκ hmono hb hα hϱ (le_of_not_gt hpb) hC_pos hC hf hh

end AprioriPreparatory

/-! ### 4. Theorem 4.4: A Priori Convergence Rates and Domain Witness -/

section AprioriErrorEstimate

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma rpow_sub_one_mul_rpow_eq {ϱ δ a : ℝ} (hϱ : 0 < ϱ) (hδ : 0 < δ) :
    ϱ * (δ / ϱ) ^ a = ϱ ^ (1 - a) * δ ^ a := by
  rw [Real.div_rpow hδ.le hϱ.le]
  have h1 : ϱ / ϱ ^ a = ϱ ^ (1 - a) := by
    calc ϱ / ϱ ^ a = ϱ ^ (1 : ℝ) / ϱ ^ a := by rw [Real.rpow_one]
      _ = ϱ ^ (1 - a) := (Real.rpow_sub hϱ 1 a).symm
  calc ϱ * (δ ^ a / ϱ ^ a)
      = (ϱ / ϱ ^ a) * δ ^ a := by ring
    _ = ϱ ^ (1 - a) * δ ^ a := by rw [h1]

private lemma qrm_err_combine_apriori {E : Type*} [NormedAddCommGroup E]
    {b α δ ϱ q C c₁ M_bias c_bias : ℝ} {f fα fαδ : E}
    (hb : 0 < b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hq : 0 < q) (hC_pos : 0 < C) (hc₁ : 0 < c₁)
    (hα_low : c₁ * (δ / ϱ) ^ (b / (q + 2)) ≤ α)
    (hbias : ‖f - fα‖ ≤ M_bias * (c_bias * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2)))))
    (hnoise : ‖fα - fαδ‖ ≤ (1 / C) * (δ / α ^ (2 / b))) :
    ‖f - fαδ‖ ≤
      (M_bias * c_bias + C⁻¹ * c₁ ^ (-(2 / b))) *
        ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2)) := by
  have hq2 : 0 < q + 2 := by linarith
  have hα₀_pos : 0 < (δ / ϱ) ^ (b / (q + 2)) := Real.rpow_pos_of_pos (div_pos hδ hϱ) _
  have hc₁α_pos : 0 < c₁ * (δ / ϱ) ^ (b / (q + 2)) := mul_pos hc₁ hα₀_pos
  have hrpow_le : (c₁ * (δ / ϱ) ^ (b / (q + 2))) ^ (2 / b) ≤ α ^ (2 / b) :=
    Real.rpow_le_rpow hc₁α_pos.le hα_low (div_nonneg zero_le_two hb.le)
  have hrpow_pos : 0 < (c₁ * (δ / ϱ) ^ (b / (q + 2))) ^ (2 / b) :=
    Real.rpow_pos_of_pos hc₁α_pos _
  have hdiv_le : δ / α ^ (2 / b) ≤ δ / (c₁ * (δ / ϱ) ^ (b / (q + 2))) ^ (2 / b) :=
    div_le_div_of_nonneg_left hδ.le hrpow_pos hrpow_le
  have hsplit : (c₁ * (δ / ϱ) ^ (b / (q + 2))) ^ (2 / b) =
      c₁ ^ (2 / b) * (δ / ϱ) ^ (2 / (q + 2)) := by
    rw [Real.mul_rpow hc₁.le hα₀_pos.le, ← Real.rpow_mul (div_pos hδ hϱ).le,
      show b / (q + 2) * (2 / b) = 2 / (q + 2) by field_simp [hb.ne', hq2.ne']]
  have hδ_pow : δ / (δ / ϱ) ^ (2 / (q + 2)) =
      ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2)) := by
    rw [Real.div_rpow hδ.le hϱ.le, div_div_eq_mul_div,
      show δ * ϱ ^ (2 / (q + 2)) / δ ^ (2 / (q + 2)) =
        ϱ ^ (2 / (q + 2)) * (δ ^ (1 : ℝ) / δ ^ (2 / (q + 2))) by
          rw [Real.rpow_one]; ring,
      ← Real.rpow_sub hδ, show 1 - 2 / (q + 2) = q / (q + 2) by
        field_simp [hq2.ne']; ring]
  have hα_noise : δ / α ^ (2 / b) ≤
      c₁ ^ (-(2 / b)) * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2))) := by
    refine hdiv_le.trans_eq ?_
    rw [hsplit, Real.rpow_neg hc₁.le]
    calc δ / (c₁ ^ (2 / b) * (δ / ϱ) ^ (2 / (q + 2)))
        = (c₁ ^ (2 / b))⁻¹ * (δ / (δ / ϱ) ^ (2 / (q + 2))) := by ring
      _ = (c₁ ^ (2 / b))⁻¹ * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2))) := by rw [hδ_pow]
  have hnoise_term : (1 / C) * (δ / α ^ (2 / b)) ≤
      (C⁻¹ * c₁ ^ (-(2 / b))) * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2))) := by
    have hmul := mul_le_mul_of_nonneg_left hα_noise (inv_pos.mpr hC_pos).le
    rw [← one_div] at hmul
    linarith [show (1 / C) * (c₁ ^ (-(2 / b)) * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2)))) =
        (C⁻¹ * c₁ ^ (-(2 / b))) * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2))) by
          rw [one_div]; ring]
  calc ‖f - fαδ‖
      ≤ ‖f - fα‖ + ‖fα - fαδ‖ := norm_sub_le_norm_sub_add_norm_sub f fα fαδ
    _ ≤ M_bias * (c_bias * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2)))) +
          (1 / C) * (δ / α ^ (2 / b)) := add_le_add hbias hnoise
    _ ≤ M_bias * (c_bias * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2)))) +
          (C⁻¹ * c₁ ^ (-(2 / b))) * (ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2))) :=
        add_le_add_right hnoise_term _
    _ = (M_bias * c_bias + C⁻¹ * c₁ ^ (-(2 / b))) *
          ϱ ^ (2 / (q + 2)) * δ ^ (q / (q + 2)) := by ring

/-- Asymptotic a priori error estimate for $0 < p < b$: for $0 < c_1 \le c_2$ and
$c_1 (\delta / \varrho)^{b / (p + 2)} \le \alpha \le c_2 (\delta / \varrho)^{b / (p + 2)}$,
$$\|f - f_\alpha^\delta\|_{L^2(\Omega)} \le
  C_1 \varrho^{\frac{2}{p + 2}} \delta^{\frac{p}{p + 2}}$$
with explicit positive constant
$C_1(C, p, b, c_1, c_2) =
\frac{p}{b}\left(\frac{b-p}{p}\right)^{\frac{b-p}{b}} c_2^{\frac{p}{b}} +
C^{-1} c_1^{-\frac{2}{b}}$. -/
theorem qrm_err_est_apriori_lt
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α δ ϱ p C c₁ c₂ : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hα_low : c₁ * (δ / ϱ) ^ (b / (p + 2)) ≤ α)
    (hα_high : α ≤ c₂ * (δ / ϱ) ^ (b / (p + 2)))
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) (hnoise : ‖h - hNoisy‖ ≤ δ) :
    let C₁ : ℝ :=
      (p / b) * ((b - p) / p) ^ ((b - p) / b) * c₂ ^ (p / b) + C⁻¹ * c₁ ^ (-(2 / b))
    0 < C₁ ∧
      ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
        C₁ * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have hb_pos : 0 < b := hp.trans hpb
  have hbp : 0 < b - p := sub_pos.mpr hpb
  have hp2 : 0 < p + 2 := by linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  let C₁ : ℝ :=
    (p / b) * ((b - p) / p) ^ ((b - p) / b) * c₂ ^ (p / b) + C⁻¹ * c₁ ^ (-(2 / b))
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨hC₁_pos, ?_⟩
  have hnoise_bd := norm_qrmRegularizer_sub_noisy_le basis hκ hb hα hC_pos hC hnoise
  have hbias_bd := norm_sub_qrmRegularizer_le_lt basis hκ hb hα hϱ hp hpb hC_pos hC hf hh
  have hα_bias : ϱ * α ^ (p / b) ≤
      c₂ ^ (p / b) * (ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) := by
    have hrpow_le : α ^ (p / b) ≤ (c₂ * (δ / ϱ) ^ (b / (p + 2))) ^ (p / b) :=
      Real.rpow_le_rpow hα.le hα_high (div_nonneg hp.le hb_pos.le)
    have hsplit : (c₂ * (δ / ϱ) ^ (b / (p + 2))) ^ (p / b) =
        c₂ ^ (p / b) * (δ / ϱ) ^ (p / (p + 2)) := by
      rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg (div_pos hδ hϱ).le _),
        ← Real.rpow_mul (div_pos hδ hϱ).le,
        show b / (p + 2) * (p / b) = p / (p + 2) by field_simp [hb_pos.ne', hp2.ne']]
    calc ϱ * α ^ (p / b)
        ≤ ϱ * (c₂ * (δ / ϱ) ^ (b / (p + 2))) ^ (p / b) :=
          mul_le_mul_of_nonneg_left hrpow_le hϱ.le
      _ = c₂ ^ (p / b) * (ϱ * (δ / ϱ) ^ (p / (p + 2))) := by rw [hsplit]; ring
      _ = c₂ ^ (p / b) * (ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) := by
          rw [rpow_sub_one_mul_rpow_eq hϱ hδ,
            show 1 - p / (p + 2) = 2 / (p + 2) by field_simp [hp2.ne']; ring]
  have hcoeff_nn : 0 ≤ (p / b) * ((b - p) / p) ^ ((b - p) / b) :=
    mul_nonneg (div_nonneg hp.le hb_pos.le)
      (Real.rpow_nonneg (div_nonneg hbp.le hp.le) ((b - p) / b))
  have hbias_scaled :
      ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤
        ((p / b) * ((b - p) / p) ^ ((b - p) / b)) *
          (c₂ ^ (p / b) * (ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)))) :=
    hbias_bd.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hα_bias hcoeff_nn)
  exact qrm_err_combine_apriori hb_pos hδ hϱ hp hC_pos hc₁ hα_low hbias_scaled hnoise_bd

/-- Exact-choice a priori error estimate for $0 < p < b$: with
$\alpha = (\delta / \varrho)^{b / (p + 2)}$,
$$\|f - f_\alpha^\delta\|_{L^2(\Omega)} \le
  \left(\frac{p}{b}\left(\frac{b-p}{p}\right)^{\frac{b-p}{b}} + C^{-1}\right)
  \varrho^{\frac{2}{p + 2}} \delta^{\frac{p}{p + 2}}.$$ -/
theorem qrm_err_est_apriori_lt_exact
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α δ ϱ p C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hpb : p < b)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hα_eq : α = (δ / ϱ) ^ (b / (p + 2)))
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) (hnoise : ‖h - hNoisy‖ ≤ δ) :
    ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
      ((p / b) * ((b - p) / p) ^ ((b - p) / b) + C⁻¹) *
        ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have hmain := qrm_err_est_apriori_lt basis hκ hb hα hδ hϱ hp hpb hC_pos hC
    zero_lt_one le_rfl (by rw [one_mul]; exact hα_eq.ge) (by rw [one_mul]; exact hα_eq.le)
    hf hh hnoise
  simpa only [Real.one_rpow, mul_one] using hmain.2

/-- Asymptotic a priori error estimate for $p \ge b$: for $0 < c_1 \le c_2$ and
$c_1 (\delta / \varrho)^{b / (b + 2)} \le \alpha \le c_2 (\delta / \varrho)^{b / (b + 2)}$,
$$\|f - f_\alpha^\delta\|_{L^2(\Omega)} \le
  C_2 \varrho^{\frac{2}{b + 2}} \delta^{\frac{b}{b + 2}}$$
with explicit positive constant
$C_2(C, \kappa_0, p, b, c_1, c_2) = \kappa_0^{b - p} c_2 + C^{-1} c_1^{-\frac{2}{b}}$. -/
theorem qrm_err_est_apriori_ge
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b α δ ϱ p C c₁ c₂ : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hbp : b ≤ p)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hα_low : c₁ * (δ / ϱ) ^ (b / (b + 2)) ≤ α)
    (hα_high : α ≤ c₂ * (δ / ϱ) ^ (b / (b + 2)))
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) (hnoise : ‖h - hNoisy‖ ≤ δ) :
    let C₂ : ℝ := (κ 0) ^ (b - p) * c₂ + C⁻¹ * c₁ ^ (-(2 / b))
    0 < C₂ ∧
      ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
        C₂ * ϱ ^ (2 / (b + 2)) * δ ^ (b / (b + 2)) := by
  have hb_pos : 0 < b := by linarith
  have hb2 : 0 < b + 2 := by linarith
  let C₂ : ℝ := (κ 0) ^ (b - p) * c₂ + C⁻¹ * c₁ ^ (-(2 / b))
  have hC₂_pos : 0 < C₂ := by
    have hκ0_pos : 0 < κ 0 := hκ 0
    have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
    dsimp only [C₂]
    positivity
  refine ⟨hC₂_pos, ?_⟩
  have hnoise_bd := norm_qrmRegularizer_sub_noisy_le basis hκ hb hα hC_pos hC hnoise
  have hbias_bd := norm_sub_qrmRegularizer_le_ge basis hκ hmono hb hα hϱ hbp hC_pos hC hf hh
  have hα_bias : ϱ * α ≤ c₂ * (ϱ ^ (2 / (b + 2)) * δ ^ (b / (b + 2))) := by
    calc ϱ * α
        ≤ ϱ * (c₂ * (δ / ϱ) ^ (b / (b + 2))) := mul_le_mul_of_nonneg_left hα_high hϱ.le
      _ = c₂ * (ϱ * (δ / ϱ) ^ (b / (b + 2))) := by ring
      _ = c₂ * (ϱ ^ (2 / (b + 2)) * δ ^ (b / (b + 2))) := by
          rw [rpow_sub_one_mul_rpow_eq hϱ hδ,
            show 1 - b / (b + 2) = 2 / (b + 2) by field_simp [hb2.ne']; ring]
  have hbias_scaled :
      ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h‖ ≤
        (κ 0) ^ (b - p) * (c₂ * (ϱ ^ (2 / (b + 2)) * δ ^ (b / (b + 2)))) :=
    hbias_bd.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hα_bias (Real.rpow_nonneg (hκ 0).le (b - p)))
  exact qrm_err_combine_apriori hb_pos hδ hϱ hb_pos hC_pos hc₁ hα_low hbias_scaled hnoise_bd

/-- Exact-choice a priori error estimate for $p \ge b$: with
$\alpha = (\delta / \varrho)^{b / (b + 2)}$,
$$\|f - f_\alpha^\delta\|_{L^2(\Omega)} \le
  \left(\kappa_0^{b - p} + C^{-1}\right)
  \varrho^{\frac{2}{b + 2}} \delta^{\frac{b}{b + 2}}.$$ -/
theorem qrm_err_est_apriori_ge_exact
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b α δ ϱ p C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hbp : b ≤ p)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hα_eq : α = (δ / ϱ) ^ (b / (b + 2)))
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) (hnoise : ‖h - hNoisy‖ ≤ δ) :
    ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
      ((κ 0) ^ (b - p) + C⁻¹) * ϱ ^ (2 / (b + 2)) * δ ^ (b / (b + 2)) := by
  have hmain := qrm_err_est_apriori_ge basis hκ hmono hb hα hδ hϱ hbp hC_pos hC
    zero_lt_one le_rfl (by rw [one_mul]; exact hα_eq.ge) (by rw [one_mul]; exact hα_eq.le)
    hf hh hnoise
  simpa only [Real.one_rpow, mul_one] using hmain.2

/-- Combined a priori QRM convergence estimate: for fixed $b \ge 2$, $p > 0$, lower-bound
constant $C > 0$, and asymptotic scaling constants $0 < c_1 \le c_2$, there exist constants
$C_1(C, p, b, c_1, c_2) > 0$ (when $p < b$) and $C_2(C, \kappa_0, p, b, c_1, c_2) > 0$
(when $b \le p$) independent of $\delta, \varrho, \alpha, f, h, h^\delta$ giving the respective
Hölder error rates. -/
theorem qrm_err_est_apriori
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b p C c₁ c₂ : ℝ}
    (hb : 2 ≤ b) (hp : 0 < p) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)} :
    (p < b → ∃ C₁ > 0, ∀ {δ ϱ α : ℝ}, 0 < δ → 0 < ϱ → ∀ (hα : 0 < α),
      c₁ * (δ / ϱ) ^ (b / (p + 2)) ≤ α → α ≤ c₂ * (δ / ϱ) ^ (b / (p + 2)) →
      ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
        h = forwardOp basis κ ψ τ hbdd f → ‖h - hNoisy‖ ≤ δ →
        ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
          C₁ * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) ∧
    (b ≤ p → ∃ C₂ > 0, ∀ {δ ϱ α : ℝ}, 0 < δ → 0 < ϱ → ∀ (hα : 0 < α),
      c₁ * (δ / ϱ) ^ (b / (b + 2)) ≤ α → α ≤ c₂ * (δ / ϱ) ^ (b / (b + 2)) →
      ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
        h = forwardOp basis κ ψ τ hbdd f → ‖h - hNoisy‖ ≤ δ →
        ‖f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
          C₂ * ϱ ^ (2 / (b + 2)) * δ ^ (b / (b + 2))) := by
  constructor
  · intro hpb
    have hbp : 0 < b - p := sub_pos.mpr hpb
    have hb_pos : 0 < b := hp.trans hpb
    have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
    refine ⟨(p / b) * ((b - p) / p) ^ ((b - p) / b) * c₂ ^ (p / b) + C⁻¹ * c₁ ^ (-(2 / b)),
      by positivity, ?_⟩
    intro δ ϱ α hδ hϱ hα hlow hhigh f h hNoisy hf hh hnoise
    exact (qrm_err_est_apriori_lt basis hκ hb hα hδ hϱ hp hpb hC_pos hC hc₁ hc₁₂
      hlow hhigh hf hh hnoise).2
  · intro hbp
    have hκ0 : 0 < κ 0 := hκ 0
    have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
    refine ⟨(κ 0) ^ (b - p) * c₂ + C⁻¹ * c₁ ^ (-(2 / b)), by positivity, ?_⟩
    intro δ ϱ α hδ hϱ hα hlow hhigh f h hNoisy hf hh hnoise
    exact (qrm_err_est_apriori_ge basis hκ hmono hb hα hδ hϱ hbp hC_pos hC hc₁ hc₁₂
      hlow hhigh hf hh hnoise).2

/-- Combined a priori QRM convergence estimate under `PiecewiseAssumptionMain ψ τ`, deriving the
modal eigenvalue lower bound automatically. -/
theorem qrm_err_est_apriori_of_piecewise [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b p c₁ c₂ : ℝ} (hpiece : PiecewiseAssumptionMain ψ τ)
    (hb : 2 ≤ b) (hp : 0 < p) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hpiece.pos_tau.le
      hpiece.continuousOn
    ∃ (C : ℝ) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|),
      (p < b → ∃ C₁ > 0, ∀ {δ ϱ α : ℝ}, 0 < δ → 0 < ϱ → ∀ (hα : 0 < α),
        c₁ * (δ / ϱ) ^ (b / (p + 2)) ≤ α → α ≤ c₂ * (δ / ϱ) ^ (b / (p + 2)) →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ hbdd f → ‖h - hNoisy‖ ≤ δ →
          ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
            C₁ * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) ∧
      (b ≤ p → ∃ C₂ > 0, ∀ {δ ϱ α : ℝ}, 0 < δ → 0 < ϱ → ∀ (hα : 0 < α),
        c₁ * (δ / ϱ) ^ (b / (b + 2)) ≤ α → α ≤ c₂ * (δ / ϱ) ^ (b / (b + 2)) →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ hbdd f → ‖h - hNoisy‖ ≤ δ →
          ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
            C₂ * ϱ ^ (2 / (b + 2)) * δ ^ (b / (b + 2))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound_of_piecewise hpiece.pos_tau
    hpiece.continuousOn hpiece heig.eigval_zero_pos heig.eigval_mono
  exact ⟨C, hC_pos, hC, qrm_err_est_apriori basis heig.eigval_pos heig.eigval_mono hb hp
    hC_pos hC hc₁ hc₁₂⟩

/-- Combined a priori QRM convergence estimate under `AssumptionMain ψ τ` and continuity on
`[0, τ]`, deriving the modal eigenvalue lower bound automatically. -/
theorem qrm_err_est_apriori_of_assumptionMain [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b p c₁ c₂ : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hassump : AssumptionMain ψ τ)
    (hb : 2 ≤ b) (hp : 0 < p) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
    ∃ (C : ℝ) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|),
      (p < b → ∃ C₁ > 0, ∀ {δ ϱ α : ℝ}, 0 < δ → 0 < ϱ → ∀ (hα : 0 < α),
        c₁ * (δ / ϱ) ^ (b / (p + 2)) ≤ α → α ≤ c₂ * (δ / ϱ) ^ (b / (p + 2)) →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ hbdd f → ‖h - hNoisy‖ ≤ δ →
          ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
            C₁ * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) ∧
      (b ≤ p → ∃ C₂ > 0, ∀ {δ ϱ α : ℝ}, 0 < δ → 0 < ϱ → ∀ (hα : 0 < α),
        c₁ * (δ / ϱ) ^ (b / (b + 2)) ≤ α → α ≤ c₂ * (δ / ϱ) ^ (b / (b + 2)) →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ hbdd f → ‖h - hNoisy‖ ≤ δ →
          ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
            C₂ * ϱ ^ (2 / (b + 2)) * δ ^ (b / (b + 2))) :=
  qrm_err_est_apriori_of_piecewise heig (hassump.toPiecewise hψ) hb hp hc₁ hc₁₂

/-- Rate comparison for `b = 2`: the a priori Hölder exponent is at most $1/2$ (attained for
$p \ge 2$), strictly exceeding $1/3$ and $1/4$. -/
theorem apriori_rate_b_eq_two {p : ℝ} (hp : 0 < p) :
    (if p < 2 then p / (p + 2) else (2 : ℝ) / (2 + 2)) ≤ 1 / 2 ∧
      (2 ≤ p → (if p < 2 then p / (p + 2) else (2 : ℝ) / (2 + 2)) = 1 / 2) ∧
      (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 4 : ℝ) < 1 / 2 := by
  refine ⟨?_, fun hge ↦ ?_, by norm_num, by norm_num⟩
  · split_ifs with hlt
    · rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
    · norm_num
  · simp only [not_lt.mpr hge, ↓reduceIte]; norm_num

/-- Rate comparison for `b ≥ 4`: the saturated exponent $b / (b + 2)$ is at least $2/3$
(strictly exceeding $2/3$ whenever $b > 4$ and $p > 4$). -/
theorem apriori_rate_four_le {b p : ℝ} (hb : 4 ≤ b) :
    (2 / 3 : ℝ) ≤ b / (b + 2) ∧
      (4 < b → 4 < p → (2 / 3 : ℝ) < if p < b then p / (p + 2) else b / (b + 2)) := by
  refine ⟨?_, fun hb4 hp4 ↦ ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · split_ifs with hpb
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

/-- Concrete joint non-vacuity witness on `unitSquareDomain = (0, 1)²` inhabiting ill-posedness
(`illPosedSource` / `illPosedData`), QRM mild solutions and operators
(`qrmForwardOp` / `qrmRegularizerScale`), and a priori convergence rates (both $0 < p < b$ and
$b \le p$ regimes) with nonzero source $f = \varphi_0$ and nonzero noise $h^\delta = h + \varphi_0$.
-/
theorem exists_unitSquareDomain_qrm_witness :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (heig : IsDirichletLaplacianEigensystem unitSquareDomain basis κ u)
      (f h hNoisy : L2Space unitSquareDomain)
      (fTilde : HilbertBasis.HilbertScale basis κ heig.eigval_pos ((4 : ℝ) - 2))
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ examplePsi Real.pi n|))
      (C : ℝ) (hC_pos : 0 < C)
      (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ examplePsi Real.pi n|)
      (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂),
      f ≠ 0 ∧ fTilde.val = f ∧ h ≠ hNoisy ∧ ‖h - hNoisy‖ ≤ 1 ∧
      h = forwardOp basis κ examplePsi Real.pi hbdd f ∧
      f ∈ sourceSet basis κ (κ 0) 1 ∧
      f ∈ sourceSet basis κ ((κ 0) ^ (4 : ℝ)) 4 ∧
      α₁ = (1 / κ 0) ^ ((4 : ℝ) / (1 + 2)) ∧
      α₂ = (1 / (κ 0) ^ (4 : ℝ)) ^ ((4 : ℝ) / (4 + 2)) ∧
      (∀ k, forwardOp basis κ examplePsi Real.pi hbdd
          (illPosedSource basis κ examplePsi Real.pi k) = illPosedData basis κ k) ∧
      qrmForwardOp basis κ heig.eigval_pos heig.eigval_mono examplePsi Real.pi 4 α₁
          (by norm_num) hα₁.le Real.pi_pos continuous_examplePsi.continuousOn fTilde =
        qrmMildSolution basis κ examplePsi Real.pi 4 α₁ fTilde.val Real.pi ∧
      qrmRegularizerScale basis κ heig.eigval_pos examplePsi Real.pi 4 α₁ C
          (by norm_num) hα₁ hC_pos hC
          (qrmForwardOp basis κ heig.eigval_pos heig.eigval_mono examplePsi Real.pi 4 α₁
            (by norm_num) hα₁.le Real.pi_pos continuous_examplePsi.continuousOn fTilde) = fTilde ∧
      ‖f - qrmRegularizer basis κ heig.eigval_pos examplePsi Real.pi 4 α₁ C
          (by norm_num) hα₁ hC_pos hC hNoisy‖ ≤
        ((1 / (4 : ℝ)) * ((4 - 1) / (1 : ℝ)) ^ ((4 - 1) / (4 : ℝ)) + C⁻¹) *
          (κ 0) ^ (2 / (1 + 2 : ℝ)) * (1 : ℝ) ^ (1 / (1 + 2 : ℝ)) ∧
      ‖f - qrmRegularizer basis κ heig.eigval_pos examplePsi Real.pi 4 α₂ C
          (by norm_num) hα₂ hC_pos hC hNoisy‖ ≤
        ((κ 0) ^ ((4 : ℝ) - 4) + C⁻¹) *
          ((κ 0) ^ (4 : ℝ)) ^ (2 / (4 + 2 : ℝ)) * (1 : ℝ) ^ (4 / (4 + 2 : ℝ)) := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto Real.pi_pos.le
    continuous_examplePsi.continuousOn
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound_of_piecewise Real.pi_pos
    continuous_examplePsi.continuousOn piecewiseAssumptionMain_examplePsi
    heig.eigval_zero_pos heig.eigval_mono
  let f : L2Space unitSquareDomain := basis 0
  let h : L2Space unitSquareDomain := forwardOp basis κ examplePsi Real.pi hbdd f
  let hNoisy : L2Space unitSquareDomain := h + basis 0
  let fTilde : HilbertBasis.HilbertScale basis κ heig.eigval_pos ((4 : ℝ) - 2) :=
    ⟨f, basis.memHilbertScale_basis κ ((4 : ℝ) - 2) 0⟩
  let α₁ : ℝ := (1 / κ 0) ^ ((4 : ℝ) / (1 + 2))
  let α₂ : ℝ := (1 / (κ 0) ^ (4 : ℝ)) ^ ((4 : ℝ) / (4 + 2))
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  have hf_ne : f ≠ 0 := basis.orthonormal.ne_zero 0
  have hnoise_ne : h ≠ hNoisy := fun heq ↦ by
    have h0 : basis 0 = 0 := by
      have : h - hNoisy = 0 := sub_eq_zero.mpr heq
      simpa [hNoisy] using this
    exact hf_ne h0
  have hnoise_le : ‖h - hNoisy‖ ≤ 1 := by
    have hsub : h - hNoisy = -(basis 0) := by simp [hNoisy]
    rw [hsub, norm_neg, basis.orthonormal.1 0]
  have hf_mem1 : f ∈ sourceSet basis κ (κ 0) 1 := by
    rw [mem_sourceSet_iff, basis.hilbertScaleNorm_basis hκ0_pos.le 1, Real.rpow_one]
    exact ⟨basis.memHilbertScale_basis κ 1 0, le_rfl⟩
  have hf_mem4 : f ∈ sourceSet basis κ ((κ 0) ^ (4 : ℝ)) 4 := by
    rw [mem_sourceSet_iff, basis.hilbertScaleNorm_basis hκ0_pos.le 4]
    exact ⟨basis.memHilbertScale_basis κ 4 0, le_rfl⟩
  have hill := illPosedness_example_of_piecewise heig piecewiseAssumptionMain_examplePsi
  have hϱ₂ : 0 < (κ 0) ^ (4 : ℝ) := Real.rpow_pos_of_pos hκ0_pos 4
  exact ⟨basis, κ, u, heig, f, h, hNoisy, fTilde, hbdd, C, hC_pos, hC, α₁, α₂, hα₁, hα₂,
    hf_ne, rfl, hnoise_ne, hnoise_le, rfl, hf_mem1, hf_mem4, rfl, rfl, hill.1, rfl,
    qrmRegularizerScale_qrmForwardOp basis κ heig.eigval_pos heig.eigval_mono examplePsi
      Real.pi 4 α₁ C (by norm_num) hα₁ Real.pi_pos continuous_examplePsi.continuousOn
      hC_pos hC fTilde,
    qrm_err_est_apriori_lt_exact basis heig.eigval_pos (by norm_num) hα₁ zero_lt_one hκ0_pos
      zero_lt_one (by norm_num) hC_pos hC rfl hf_mem1 rfl hnoise_le,
    qrm_err_est_apriori_ge_exact basis heig.eigval_pos heig.eigval_mono (by norm_num) hα₂
      zero_lt_one hϱ₂ le_rfl hC_pos hC rfl hf_mem4 rfl hnoise_le⟩

end AprioriErrorEstimate

end Papers.arxiv_2304_08035
