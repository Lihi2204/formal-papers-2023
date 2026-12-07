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

public import Papers.arxiv_2304_08035.QuasiReversibility

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Morozov Discrepancy Functional and Parameter Bounds

Formalization of the discrepancy operator $\mathbb{B}_\alpha$, Morozov discrepancy functional
$\zeta(\alpha)$, Lemma 4.6, and the discrepancy parameter bounds from
Subsection 4.2 of Subhankar Mondal and M. Thamban Nair, *A source identification problem in a
bi-parabolic equation: convergence rates and some optimal results* (`arXiv:2304.08035v2`).

## Main declarations

- **Discrepancy operator $\mathbb{B}_\alpha$ and mild-solution bridges**:
  `bddAbove_abs_discrepancyCoeff`, `qrmDiscrepancyOp`, `norm_qrmDiscrepancyOp_le`,
  `forwardOp_qrmRegularizer`, `forwardMildSolution_qrmRegularizer`,
  `forwardMildSolution_sub_qrmRegularizer`.
- **Discrepancy functional $\zeta(\alpha)$ and root selection**: `discrepancyVal`,
  `continuousOn_discrepancyVal`, `tendsto_discrepancyVal_zero_right`,
  `tendsto_discrepancyVal_atTop`, `strictMonoOn_discrepancyVal`, `discrepancyVal_lt_norm`,
  `not_strictMonoOn_discrepancyVal_zero`, `existsUnique_discrepancyParam`, `discrepancyParam`.
- **Residual stability and parameter upper bounds**: `mem_sourceSet_sub_qrmRegularizer`,
  `norm_sub_qrmRegularizer_apost_le`, `inv_discrepancyParam_le_of_lt`,
  `inv_discrepancyParam_le_of_ge`, `inv_discrepancyParam_le_of_eq_two`.

## Source correspondence

Corresponds to compiled `main.tex` (`arXiv:2304.08035v2`),
Subsection 4.2 (lines 638–806):
- Discrepancy operator $\mathbb{B}_\alpha$ and Lemma 4.6:
  `qrmDiscrepancyOp`, `discrepancyVal`, `continuousOn_discrepancyVal`,
  `tendsto_discrepancyVal_zero_right`, `tendsto_discrepancyVal_atTop`,
  `strictMonoOn_discrepancyVal`, `discrepancyVal_lt_norm`,
  `not_strictMonoOn_discrepancyVal_zero`.
- Residual stability (equations (4.10) and (4.11))
  and discrepancy parameter bounds in Theorem 4.7:
  `existsUnique_discrepancyParam`, `discrepancyParam`,
  `mem_sourceSet_sub_qrmRegularizer`, `norm_sub_qrmRegularizer_apost_le`,
  `inv_discrepancyParam_le_of_lt`, `inv_discrepancyParam_le_of_ge`,
  `inv_discrepancyParam_le_of_eq_two`.

## Formalization Notes

- **Lemma 4.6(ii) codomain typo and (iii) missing nonzero-data hypothesis** (lines 640–647):
  Lemma 4.6(ii) prints $\lim_{\alpha \to +\infty} \zeta(\alpha) = h^\delta \in L^2(\Omega)$ in
  place of the real norm $\|h^\delta\|_{L^2(\Omega)}$ (`tendsto_discrepancyVal_atTop`), and
  Lemma 4.6(iii) claims $\zeta$ is strictly increasing without requiring $h^\delta \ne 0$: at
  $h^\delta = 0$, $\zeta \equiv 0$ (`not_strictMonoOn_discrepancyVal_zero`).
-/

public section

namespace Papers.arxiv_2304_08035

open DirichletLaplacian Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Discrepancy Operator $\mathbb{B}_\alpha$ and PDE Identities -/

section DiscrepancyOp

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma abs_inv_one_add_mul_rpow_le {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) {b α : ℝ}
    (hα : 0 ≤ α) (n : ℕ) :
    |(1 + α * (κ n) ^ b)⁻¹| ≤ 1 := by
  have hden : 1 ≤ 1 + α * (κ n) ^ b := by
    have : 0 ≤ α * (κ n) ^ b := mul_nonneg hα (Real.rpow_nonneg (hκ n) b)
    linarith
  have hpos : 0 < 1 + α * (κ n) ^ b := lt_of_lt_of_le zero_lt_one hden
  rw [abs_of_pos (inv_pos.mpr hpos)]
  exact inv_le_one_of_one_le₀ hden

/-- Uniform boundedness of the discrepancy operator modal multipliers
$|(1 + \alpha \kappa_n^b)^{-1}| \le 1$. -/
theorem bddAbove_abs_discrepancyCoeff
    {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) {b α : ℝ} (hα : 0 ≤ α) :
    BddAbove (Set.range fun n ↦ |(1 + α * (κ n) ^ b)⁻¹|) :=
  HilbertBasis.bddAbove_abs_of_forall_le (abs_inv_one_add_mul_rpow_le hκ hα)

/-- The QRM discrepancy operator
$\mathbb{B}_\alpha \tilde{h} = \sum_{n=0}^\infty (1 + \alpha \kappa_n^b)^{-1}
\langle \tilde{h}, \varphi_n \rangle \varphi_n$ on $L^2(\Omega)$ for $\alpha \ge 0$. -/
noncomputable def qrmDiscrepancyOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b α : ℝ) (hα : 0 ≤ α) : L2Space Ω →L[ℝ] L2Space Ω :=
  basis.diagonalCLM (fun n ↦ (1 + α * (κ n) ^ b)⁻¹)
    (bddAbove_abs_discrepancyCoeff hκ hα)

/-- Definitional expansion of `qrmDiscrepancyOp`. -/
theorem qrmDiscrepancyOp_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b α : ℝ) (hα : 0 ≤ α) :
    qrmDiscrepancyOp basis κ hκ b α hα =
      basis.diagonalCLM (fun n ↦ (1 + α * (κ n) ^ b)⁻¹)
        (bddAbove_abs_discrepancyCoeff hκ hα) := by
  unfold qrmDiscrepancyOp; rfl

/-- Modal coordinate formula for `qrmDiscrepancyOp`:
$\langle \varphi_n, \mathbb{B}_\alpha h \rangle =
(1 + \alpha \kappa_n^b)^{-1} \langle \varphi_n, h \rangle$. -/
@[simp, grind =]
theorem repr_qrmDiscrepancyOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b α : ℝ) (hα : 0 ≤ α) (h : L2Space Ω) (n : ℕ) :
    basis.repr (qrmDiscrepancyOp basis κ hκ b α hα h) n =
      (1 + α * (κ n) ^ b)⁻¹ * basis.repr h n := by
  rw [qrmDiscrepancyOp_def, HilbertBasis.repr_diagonalCLM_apply]

/-- Eigenbasis action $\mathbb{B}_\alpha \varphi_n = (1 + \alpha \kappa_n^b)^{-1} \varphi_n$. -/
@[simp, grind =]
theorem qrmDiscrepancyOp_basis
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b α : ℝ) (hα : 0 ≤ α) (n : ℕ) :
    qrmDiscrepancyOp basis κ hκ b α hα (basis n) = (1 + α * (κ n) ^ b)⁻¹ • basis n := by
  rw [qrmDiscrepancyOp_def, HilbertBasis.diagonalCLM_basis]

/-- At $\alpha = 0$, $\mathbb{B}_0 = \mathrm{id}$. -/
@[simp]
theorem qrmDiscrepancyOp_zero
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n) (b : ℝ) :
    qrmDiscrepancyOp basis κ hκ b 0 le_rfl = ContinuousLinearMap.id ℝ (L2Space Ω) := by
  ext1 u
  apply basis.repr.injective
  ext n
  simp

/-- Contraction bound $\|\mathbb{B}_\alpha\| \le 1$ for $\alpha \ge 0$. -/
theorem norm_qrmDiscrepancyOp_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b α : ℝ) (hα : 0 ≤ α) :
    ‖qrmDiscrepancyOp basis κ hκ b α hα‖ ≤ 1 := by
  rw [qrmDiscrepancyOp_def]
  exact basis.norm_diagonalCLM_le _ _ zero_le_one (abs_inv_one_add_mul_rpow_le hκ hα)

/-- Vectorwise contraction bound $\|\mathbb{B}_\alpha h\|_{L^2(\Omega)} \le \|h\|_{L^2(\Omega)}$.
-/
theorem norm_qrmDiscrepancyOp_apply_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b α : ℝ) (hα : 0 ≤ α) (h : L2Space Ω) :
    ‖qrmDiscrepancyOp basis κ hκ b α hα h‖ ≤ ‖h‖ := by
  refine (ContinuousLinearMap.le_opNorm _ h).trans ?_
  calc ‖qrmDiscrepancyOp basis κ hκ b α hα‖ * ‖h‖
      ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right (norm_qrmDiscrepancyOp_le basis κ hκ b α hα)
          (norm_nonneg h)
    _ = ‖h‖ := one_mul _

/-- Operator identity $\mathbb{T} (\mathbb{T}_\alpha^{-1} h) = \mathbb{B}_\alpha h$. -/
theorem forwardOp_qrmRegularizer
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α C : ℝ} (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) (h : L2Space Ω) :
    forwardOp basis κ ψ τ hbdd (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) =
      qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα.le h := by
  apply basis.repr.injective
  ext n
  have hμ_ne : modalEigenvalue κ ψ τ n ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (hκ n))) (hC n))
  rw [repr_forwardOp, repr_qrmRegularizer, repr_qrmDiscrepancyOp]
  calc modalEigenvalue κ ψ τ n *
          (((1 + α * (κ n) ^ b) * modalEigenvalue κ ψ τ n)⁻¹ * basis.repr h n)
      = (modalEigenvalue κ ψ τ n * (modalEigenvalue κ ψ τ n)⁻¹) *
          ((1 + α * (κ n) ^ b)⁻¹ * basis.repr h n) := by rw [mul_inv]; ring
    _ = (1 + α * (κ n) ^ b)⁻¹ * basis.repr h n := by rw [mul_inv_cancel₀ hμ_ne, one_mul]

/-- Mild-solution identity $z(t) = \mathbb{B}_\alpha w(t)$: applying $\mathbb{B}_\alpha$ to the
QRM mild solution $w$ driven by $f_\alpha = \mathbb{T}_\alpha^{-1} h$ yields the exact forward
mild solution $u_{f_\alpha}(t)$ with final value $\mathbb{B}_\alpha h$. -/
theorem forwardMildSolution_qrmRegularizer
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b α C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (h : L2Space Ω) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    forwardMildSolution basis κ ψ τ
        (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) t =
      qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα.le
        (qrmMildSolution basis κ ψ τ b α
          (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) t) := by
  have hmem := memHilbertScale_qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h
  apply basis.repr.injective
  ext n
  rw [repr_forwardMildSolution basis (hκ 0) hmono hψ ht _ n,
    repr_qrmDiscrepancyOp, repr_qrmMildSolution basis (hκ 0) hmono hψ hb hα.le hmem ht n]
  have hwt_pos : 0 < 1 + α * (κ n) ^ b := by
    have : 0 < α * (κ n) ^ b := mul_pos hα (Real.rpow_pos_of_pos (hκ n) b)
    linarith
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hwt_pos.ne', one_mul]

/-- Linearity identity $(u - z)(t) = u_{f - f_\alpha}(t)$ for the residual mild solution. -/
theorem forwardMildSolution_sub_qrmRegularizer
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b α C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    (f h : L2Space Ω) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    forwardMildSolution basis κ ψ τ f t -
        forwardMildSolution basis κ ψ τ
          (qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) t =
      forwardMildSolution basis κ ψ τ
        (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) t := by
  apply basis.repr.injective
  ext n
  simp only [map_sub, lp.coeFn_sub, Pi.sub_apply,
    repr_forwardMildSolution basis (hκ 0) hmono hψ ht]
  ring

end DiscrepancyOp

/-! ### 2. Discrepancy Functional $\zeta(\alpha)$, Lemma 4.6, and Unique Parameter Selection -/

section DiscrepancyFunction

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The Morozov discrepancy functional $\zeta(\alpha) = \|\mathbb{B}_\alpha h^\delta -
h^\delta\|_{L^2(\Omega)}$ for $\alpha \ge 0$, totalized by `0` for $\alpha < 0$. -/
noncomputable def discrepancyVal
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) (α : ℝ) : ℝ :=
  if hα : 0 ≤ α then ‖qrmDiscrepancyOp basis κ hκ b α hα hNoisy - hNoisy‖ else 0

/-- Definitional expansion of `discrepancyVal`. -/
theorem discrepancyVal_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) (α : ℝ) :
    discrepancyVal basis κ hκ b hNoisy α =
      if hα : 0 ≤ α then ‖qrmDiscrepancyOp basis κ hκ b α hα hNoisy - hNoisy‖ else 0 := by
  unfold discrepancyVal; rfl

/-- On $[0, \infty)$, `discrepancyVal` agrees with $\|\mathbb{B}_\alpha h^\delta -
h^\delta\|_{L^2(\Omega)}$. -/
theorem discrepancyVal_of_nonneg
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) {α : ℝ} (hα : 0 ≤ α) :
    discrepancyVal basis κ hκ b hNoisy α =
      ‖qrmDiscrepancyOp basis κ hκ b α hα hNoisy - hNoisy‖ :=
  dite_eq_left hα

/-- For $\alpha < 0$, the totalized default `discrepancyVal` equals `0`. -/
theorem discrepancyVal_of_neg
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) {α : ℝ} (hα : α < 0) :
    discrepancyVal basis κ hκ b hNoisy α = 0 :=
  dite_eq_right (not_le.mpr hα)

/-- Initial value $\zeta(0) = 0$. -/
@[simp]
theorem discrepancyVal_zero
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) :
    discrepancyVal basis κ hκ b hNoisy 0 = 0 := by
  rw [discrepancyVal_of_nonneg basis κ hκ b hNoisy le_rfl, qrmDiscrepancyOp_zero]
  simp

/-- Nonnegativity of `discrepancyVal`. -/
theorem discrepancyVal_nonneg
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) (α : ℝ) :
    0 ≤ discrepancyVal basis κ hκ b hNoisy α := by
  by_cases hα : 0 ≤ α
  · rw [discrepancyVal_of_nonneg basis κ hκ b hNoisy hα]; exact norm_nonneg _
  · rw [discrepancyVal_of_neg basis κ hκ b hNoisy (lt_of_not_ge hα)]

private lemma discrepancy_coeff_nonneg {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (b : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (n : ℕ) :
    0 ≤ α * (κ n) ^ b / (1 + α * (κ n) ^ b) :=
  div_nonneg (mul_nonneg hα (Real.rpow_nonneg (hκ n) b))
    (by linarith [mul_nonneg hα (Real.rpow_nonneg (hκ n) b)])

private lemma discrepancy_coeff_le_one {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (b : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (n : ℕ) :
    α * (κ n) ^ b / (1 + α * (κ n) ^ b) ≤ 1 := by
  have hnn : 0 ≤ α * (κ n) ^ b := mul_nonneg hα (Real.rpow_nonneg (hκ n) b)
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Parseval series identity for `(discrepancyVal basis κ hκ b hNoisy α) ^ 2` on $[0, \infty)$. -/
theorem discrepancyVal_sq_of_nonneg
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) {α : ℝ} (hα : 0 ≤ α) :
    discrepancyVal basis κ hκ b hNoisy α ^ 2 =
      ∑' n, (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 * (basis.repr hNoisy n) ^ 2 := by
  rw [discrepancyVal_of_nonneg basis κ hκ b hNoisy hα, ← basis.tsum_norm_sq_inner]
  refine tsum_congr fun n ↦ ?_
  have hden : 1 + α * (κ n) ^ b ≠ 0 := by
    have : 0 ≤ α * (κ n) ^ b := mul_nonneg hα (Real.rpow_nonneg (hκ n) b)
    linarith
  have hcoord : basis.repr (qrmDiscrepancyOp basis κ hκ b α hα hNoisy - hNoisy) n =
      -(α * (κ n) ^ b / (1 + α * (κ n) ^ b)) * basis.repr hNoisy n := by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_qrmDiscrepancyOp]
    field_simp [hden]
    ring
  rw [← basis.repr_apply_apply, hcoord, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq]

/-- Global upper bound `discrepancyVal basis κ hκ b hNoisy α ≤ ‖hNoisy‖`. -/
theorem discrepancyVal_le_norm
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) (α : ℝ) :
    discrepancyVal basis κ hκ b hNoisy α ≤ ‖hNoisy‖ := by
  by_cases hα : 0 ≤ α
  · have hsum_h : Summable fun n ↦ (basis.repr hNoisy n) ^ 2 := by
      simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        basis.summable_norm_sq_inner hNoisy
    have hsum_d : Summable fun n ↦
        (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 * (basis.repr hNoisy n) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_h
      have hsq : (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 ≤ 1 := by
        have h0 := discrepancy_coeff_nonneg hκ b hα n
        have h1 := discrepancy_coeff_le_one hκ b hα n
        nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    have hsq : discrepancyVal basis κ hκ b hNoisy α ^ 2 ≤ ‖hNoisy‖ ^ 2 := by
      rw [discrepancyVal_sq_of_nonneg basis κ hκ b hNoisy hα, ← basis.tsum_norm_sq_inner hNoisy]
      have hnorm : (∑' n, ‖⟪basis n, hNoisy⟫_ℝ‖ ^ 2) = ∑' n, (basis.repr hNoisy n) ^ 2 :=
        tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      refine hsum_d.tsum_le_tsum (fun n ↦ ?_) hsum_h
      have hsq1 : (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 ≤ 1 := by
        have h0 := discrepancy_coeff_nonneg hκ b hα n
        have h1 := discrepancy_coeff_le_one hκ b hα n
        nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    nlinarith [discrepancyVal_nonneg basis κ hκ b hNoisy α, norm_nonneg hNoisy]
  · rw [discrepancyVal_of_neg basis κ hκ b hNoisy (lt_of_not_ge hα)]
    exact norm_nonneg hNoisy

private lemma summable_repr_sq_L2 (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (h : L2Space Ω) :
    Summable fun n ↦ (basis.repr h n) ^ 2 := by
  simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
    basis.summable_norm_sq_inner h

/-- Continuity of the Morozov discrepancy functional $\zeta$ on $[0, \infty)$. -/
theorem continuousOn_discrepancyVal
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) :
    ContinuousOn (discrepancyVal basis κ hκ b hNoisy) (Set.Ici 0) := by
  intro α₀ hα₀
  have hsum_h := summable_repr_sq_L2 basis hNoisy
  let g : ℝ → ℕ → ℝ := fun α n ↦
    (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 * (basis.repr hNoisy n) ^ 2
  have hterm : ∀ n : ℕ, Tendsto (g · n) (𝓝[Set.Ici 0] α₀) (𝓝 (g α₀ n)) := fun n ↦ by
    have hden : 1 + α₀ * (κ n) ^ b ≠ 0 := by
      have : 0 ≤ α₀ * (κ n) ^ b := mul_nonneg hα₀ (Real.rpow_nonneg (hκ n) b)
      linarith
    have hcont_num : ContinuousWithinAt (fun α : ℝ ↦ α * (κ n) ^ b) (Set.Ici 0) α₀ :=
      continuousWithinAt_id.mul_const _
    have hcont_den : ContinuousWithinAt (fun α : ℝ ↦ 1 + α * (κ n) ^ b) (Set.Ici 0) α₀ :=
      continuousWithinAt_const.add hcont_num
    exact (((hcont_num.div hcont_den hden).pow 2).mul_const _).tendsto
  have hle : ∀ᶠ α in 𝓝[Set.Ici 0] α₀, ∀ n, ‖g α n‖ ≤ (basis.repr hNoisy n) ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin] with α hα n
    have h0 := discrepancy_coeff_nonneg hκ b hα n
    have h1 := discrepancy_coeff_le_one hκ b hα n
    have hsq : (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq
  have htsum : Tendsto (fun α ↦ ∑' n, g α n) (𝓝[Set.Ici 0] α₀) (𝓝 (∑' n, g α₀ n)) :=
    tendsto_tsum_of_dominated_convergence hsum_h hterm hle
  have hsqrt : Tendsto (fun α ↦ Real.sqrt (∑' n, g α n)) (𝓝[Set.Ici 0] α₀)
      (𝓝 (Real.sqrt (∑' n, g α₀ n))) :=
    (Real.continuous_sqrt.tendsto _).comp htsum
  have hcongr : Tendsto (discrepancyVal basis κ hκ b hNoisy) (𝓝[Set.Ici 0] α₀)
      (𝓝 (discrepancyVal basis κ hκ b hNoisy α₀)) := by
    have hlim : Real.sqrt (∑' n, g α₀ n) = discrepancyVal basis κ hκ b hNoisy α₀ := by
      rw [← discrepancyVal_sq_of_nonneg basis κ hκ b hNoisy hα₀,
        Real.sqrt_sq (discrepancyVal_nonneg basis κ hκ b hNoisy α₀)]
    rw [← hlim]
    refine hsqrt.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with α hα
    rw [← discrepancyVal_sq_of_nonneg basis κ hκ b hNoisy hα,
      Real.sqrt_sq (discrepancyVal_nonneg basis κ hκ b hNoisy α)]
  exact hcongr

/-- Right-hand limit at zero: $\lim_{\alpha \to 0^+} \zeta(\alpha) = 0$. -/
theorem tendsto_discrepancyVal_zero_right
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) (hNoisy : L2Space Ω) :
    Tendsto (discrepancyVal basis κ hκ b hNoisy) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Tendsto (discrepancyVal basis κ hκ b hNoisy) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
    simpa [discrepancyVal_zero] using
      (continuousOn_discrepancyVal basis κ hκ b hNoisy 0 le_rfl).tendsto
  exact hcont.mono_left (nhdsWithin_mono 0 fun _ hx ↦ hx.le)

/-- Limit at infinity: when $\kappa_n > 0$ for all $n$,
$\lim_{\alpha \to +\infty} \zeta(\alpha) = \|h^\delta\|_{L^2(\Omega)}$. -/
theorem tendsto_discrepancyVal_atTop
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (b : ℝ) (hNoisy : L2Space Ω) :
    Tendsto (discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy) atTop (𝓝 ‖hNoisy‖) := by
  have hsum_h := summable_repr_sq_L2 basis hNoisy
  let g : ℝ → ℕ → ℝ := fun α n ↦
    (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 * (basis.repr hNoisy n) ^ 2
  have hterm : ∀ n : ℕ, Tendsto (g · n) atTop (𝓝 ((basis.repr hNoisy n) ^ 2)) := fun n ↦ by
    have hc : 0 < (κ n) ^ b := Real.rpow_pos_of_pos (hκ n) b
    have hadd : Tendsto (fun α : ℝ ↦ 1 + α * (κ n) ^ b) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hc)
    have hinv : Tendsto (fun α : ℝ ↦ (1 + α * (κ n) ^ b)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hadd
    have hratio : Tendsto (fun α : ℝ ↦ α * (κ n) ^ b / (1 + α * (κ n) ^ b)) atTop (𝓝 1) := by
      have h1sub : Tendsto (fun α : ℝ ↦ 1 - (1 + α * (κ n) ^ b)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at h1sub
      refine h1sub.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
      have hden : 1 + α * (κ n) ^ b ≠ 0 := by
        have : 0 ≤ α * (κ n) ^ b := mul_nonneg hα hc.le; linarith
      field_simp [hden]
      ring
    simpa only [one_pow, one_mul] using (hratio.pow 2).mul_const ((basis.repr hNoisy n) ^ 2)
  have hle : ∀ᶠ α in atTop, ∀ n, ‖g α n‖ ≤ (basis.repr hNoisy n) ^ 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα n
    have h0 := discrepancy_coeff_nonneg (fun k ↦ (hκ k).le) b hα n
    have h1 := discrepancy_coeff_le_one (fun k ↦ (hκ k).le) b hα n
    have hsq : (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq
  have htsum : Tendsto (fun α ↦ ∑' n, g α n) atTop (𝓝 (∑' n, (basis.repr hNoisy n) ^ 2)) :=
    tendsto_tsum_of_dominated_convergence hsum_h hterm hle
  have hnorm_sq : ∑' n, (basis.repr hNoisy n) ^ 2 = ‖hNoisy‖ ^ 2 := by
    rw [← basis.tsum_norm_sq_inner hNoisy]
    exact tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq] at htsum
  have hsqrt : Tendsto (fun α ↦ Real.sqrt (∑' n, g α n)) atTop (𝓝 (Real.sqrt (‖hNoisy‖ ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp htsum
  rw [Real.sqrt_sq (norm_nonneg hNoisy)] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
  rw [← discrepancyVal_sq_of_nonneg basis κ (fun k ↦ (hκ k).le) b hNoisy hα,
    Real.sqrt_sq (discrepancyVal_nonneg basis κ (fun k ↦ (hκ k).le) b hNoisy α)]

/-- Strict monotonicity of the Morozov discrepancy functional on $[0, \infty)$ whenever
$\kappa_n > 0$ for all $n$ and $h^\delta \ne 0$. -/
theorem strictMonoOn_discrepancyVal
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (b : ℝ) {hNoisy : L2Space Ω} (hne : hNoisy ≠ 0) :
    StrictMonoOn (discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hne_coord : ∃ n₀ : ℕ, basis.repr hNoisy n₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (basis.repr.injective (by ext n; simpa using hall n))
  obtain ⟨n₀, hn₀⟩ := hne_coord
  have hterm_lt : ∀ n,
      α₁ * (κ n) ^ b / (1 + α₁ * (κ n) ^ b) < α₂ * (κ n) ^ b / (1 + α₂ * (κ n) ^ b) := by
    intro n
    have hc : 0 < (κ n) ^ b := Real.rpow_pos_of_pos (hκ n) b
    have hd1 : 0 < 1 + α₁ * (κ n) ^ b := by
      have : 0 ≤ α₁ * (κ n) ^ b := mul_nonneg hα₁ hc.le; linarith
    have hd2 : 0 < 1 + α₂ * (κ n) ^ b := by
      have : 0 ≤ α₂ * (κ n) ^ b := mul_nonneg hα₂ hc.le; linarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [mul_lt_mul_of_pos_right hlt hc]
  have hsq_lt : ∀ n,
      (α₁ * (κ n) ^ b / (1 + α₁ * (κ n) ^ b)) ^ 2 <
        (α₂ * (κ n) ^ b / (1 + α₂ * (κ n) ^ b)) ^ 2 := fun n ↦ by
    have h0 := discrepancy_coeff_nonneg (fun k ↦ (hκ k).le) b hα₁ n
    have h1 := discrepancy_coeff_nonneg (fun k ↦ (hκ k).le) b hα₂ n
    exact pow_lt_pow_left₀ (hterm_lt n) h0 two_ne_zero
  have hsum_h := summable_repr_sq_L2 basis hNoisy
  have hsum_bd : ∀ (α : ℝ), 0 ≤ α → Summable fun n ↦
      (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 * (basis.repr hNoisy n) ^ 2 := fun α hα ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_h
    have ha := discrepancy_coeff_nonneg (fun k ↦ (hκ k).le) b hα n
    have hb1 := discrepancy_coeff_le_one (fun k ↦ (hκ k).le) b hα n
    have hsq : (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq
  have htsum_lt :
      discrepancyVal basis κ (fun k ↦ (hκ k).le) b hNoisy α₁ ^ 2 <
        discrepancyVal basis κ (fun k ↦ (hκ k).le) b hNoisy α₂ ^ 2 := by
    rw [discrepancyVal_sq_of_nonneg basis κ (fun k ↦ (hκ k).le) b hNoisy hα₁,
      discrepancyVal_sq_of_nonneg basis κ (fun k ↦ (hκ k).le) b hNoisy hα₂]
    refine Summable.tsum_lt_tsum (i := n₀)
      (fun n ↦ mul_le_mul_of_nonneg_right (hsq_lt n).le (sq_nonneg _))
      (mul_lt_mul_of_pos_right (hsq_lt n₀) (sq_pos_of_ne_zero hn₀))
      (hsum_bd α₁ hα₁) (hsum_bd α₂ hα₂)
  have h1_nn := discrepancyVal_nonneg basis κ (fun k ↦ (hκ k).le) b hNoisy α₁
  have h2_nn := discrepancyVal_nonneg basis κ (fun k ↦ (hκ k).le) b hNoisy α₂
  rw [← Real.sqrt_sq h1_nn, ← Real.sqrt_sq h2_nn]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) htsum_lt

/-- Strict inequality $\zeta(\alpha) < \|h^\delta\|_{L^2(\Omega)}$ for every $\alpha \ge 0$
whenever $\kappa_n > 0$ for all $n$ and $h^\delta \ne 0$. -/
theorem discrepancyVal_lt_norm
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (b : ℝ) {hNoisy : L2Space Ω} (hne : hNoisy ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy α < ‖hNoisy‖ := by
  have hne_coord : ∃ n₀ : ℕ, basis.repr hNoisy n₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (basis.repr.injective (by ext n; simpa using hall n))
  obtain ⟨n₀, hn₀⟩ := hne_coord
  have hlt1 : ∀ n, α * (κ n) ^ b / (1 + α * (κ n) ^ b) < 1 := fun n ↦ by
    have hden : 0 < 1 + α * (κ n) ^ b := by
      have : 0 ≤ α * (κ n) ^ b := mul_nonneg hα (Real.rpow_nonneg (hκ n).le b); linarith
    rw [div_lt_one hden]
    linarith
  have hsq1 : ∀ n, (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 < 1 := fun n ↦ by
    have h0 := discrepancy_coeff_nonneg (fun k ↦ (hκ k).le) b hα n
    have hlt := hlt1 n
    nlinarith
  have hsum_h := summable_repr_sq_L2 basis hNoisy
  have hsum_d : Summable fun n ↦
      (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 * (basis.repr hNoisy n) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_h
    exact mul_le_of_le_one_left (sq_nonneg _) (hsq1 n).le
  have hsq_lt : discrepancyVal basis κ (fun k ↦ (hκ k).le) b hNoisy α ^ 2 < ‖hNoisy‖ ^ 2 := by
    rw [discrepancyVal_sq_of_nonneg basis κ (fun k ↦ (hκ k).le) b hNoisy hα,
      ← basis.tsum_norm_sq_inner hNoisy]
    have hnorm : (∑' n, ‖⟪basis n, hNoisy⟫_ℝ‖ ^ 2) = ∑' n, (basis.repr hNoisy n) ^ 2 :=
      tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    refine Summable.tsum_lt_tsum (i := n₀)
      (fun n ↦ mul_le_of_le_one_left (sq_nonneg _) (hsq1 n).le)
      (by simpa using mul_lt_mul_of_pos_right (hsq1 n₀) (sq_pos_of_ne_zero hn₀))
      hsum_d hsum_h
  nlinarith [discrepancyVal_nonneg basis κ (fun k ↦ (hκ k).le) b hNoisy α, norm_nonneg hNoisy]

/-- Degeneracy at zero data: when $h^\delta = 0$, `discrepancyVal` vanishes identically and fails
to be strictly increasing on $(0, \infty)$. -/
theorem not_strictMonoOn_discrepancyVal_zero
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n) (b : ℝ) :
    (∀ α : ℝ, discrepancyVal basis κ hκ b 0 α = 0) ∧
      ¬ StrictMonoOn (discrepancyVal basis κ hκ b 0) (Set.Ioi 0) := by
  have hzero : ∀ α : ℝ, discrepancyVal basis κ hκ b 0 α = 0 := fun α ↦ by
    by_cases hα : 0 ≤ α
    · rw [discrepancyVal_of_nonneg basis κ hκ b 0 hα, map_zero, sub_self, norm_zero]
    · rw [discrepancyVal_of_neg basis κ hκ b 0 (lt_of_not_ge hα)]
  refine ⟨hzero, fun hmono ↦ ?_⟩
  have hlt := hmono (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    one_lt_two
  rw [hzero 1, hzero 2] at hlt
  exact lt_irrefl 0 hlt

/-- Unique existence of the Morozov discrepancy parameter $\alpha > 0$ solving
$\zeta(\alpha) = \mathrm{target}$ whenever $0 < \mathrm{target} < \|h^\delta\|_{L^2(\Omega)}$,
$h^\delta \ne 0$, and $\kappa_n > 0$ for all $n$. -/
theorem existsUnique_discrepancyParam
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (b : ℝ) {hNoisy : L2Space Ω} (hne : hNoisy ≠ 0) {target : ℝ}
    (ht_pos : 0 < target) (ht_lt : target < ‖hNoisy‖) :
    ∃! α : ℝ, 0 < α ∧ discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy α = target := by
  have htend := tendsto_discrepancyVal_atTop basis hκ b hNoisy
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp htend (‖hNoisy‖ - target) (sub_pos.mpr ht_lt)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_ge : target ≤ discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy R := by
    have hdist := hR₀ R (le_max_left _ _)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  have hcont := (continuousOn_discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy).mono
    (fun _ h ↦ h.1 : Set.Icc 0 R ⊆ Set.Ici 0)
  have hivt : target ∈ Set.Icc (discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy 0)
      (discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy R) := by
    rw [discrepancyVal_zero]
    exact ⟨ht_pos.le, hR_ge⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hR_pos.le hcont hivt
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_mem.1 with rfl | hgt
    · rw [discrepancyVal_zero] at hα_eq; linarith
    · exact hgt
  refine ⟨α, ⟨hα_pos, hα_eq⟩, ?_⟩
  rintro α' ⟨hα'_pos, hα'_eq⟩
  have hmono := strictMonoOn_discrepancyVal basis hκ b hne
  rcases lt_trichotomy α' α with hlt | heq | hgt
  · have := hmono hα'_pos.le hα_pos.le hlt; linarith
  · exact heq
  · have := hmono hα_pos.le hα'_pos.le hgt; linarith

/-- Canonical Morozov discrepancy parameter $\alpha_\delta > 0$ solving
$\zeta(\alpha) = \mathrm{target}$, totalized by `0` outside the valid regime. -/
noncomputable def discrepancyParam
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (b : ℝ) (hNoisy : L2Space Ω) (target : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if h : hNoisy ≠ 0 ∧ 0 < target ∧ target < ‖hNoisy‖ then
    Classical.choose
      (existsUnique_discrepancyParam basis hκ b h.1 h.2.1 h.2.2).exists
  else 0

/-- Definitional expansion of `discrepancyParam`. -/
theorem discrepancyParam_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (b : ℝ) (hNoisy : L2Space Ω) (target : ℝ) :
    discrepancyParam basis κ hκ b hNoisy target =
      let _ := Classical.propDecidable
      if h : hNoisy ≠ 0 ∧ 0 < target ∧ target < ‖hNoisy‖ then
        Classical.choose
          (existsUnique_discrepancyParam basis hκ b h.1 h.2.1 h.2.2).exists
      else 0 := by
  unfold discrepancyParam; rfl

/-- Positivity of `discrepancyParam` whenever $h^\delta \ne 0$ and
$0 < \mathrm{target} < \|h^\delta\|_{L^2(\Omega)}$. -/
theorem discrepancyParam_pos
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (b : ℝ) {hNoisy : L2Space Ω} (hne : hNoisy ≠ 0) {target : ℝ}
    (ht_pos : 0 < target) (ht_lt : target < ‖hNoisy‖) :
    0 < discrepancyParam basis κ hκ b hNoisy target := by
  classical
  rw [discrepancyParam_def, dite_eq_left ⟨hne, ht_pos, ht_lt⟩]
  exact (Classical.choose_spec
    (existsUnique_discrepancyParam basis hκ b hne ht_pos ht_lt).exists).1

/-- Discrepancy equation satisfied by `discrepancyParam`:
$\zeta(\alpha_\delta) = \mathrm{target}$. -/
theorem discrepancyVal_discrepancyParam
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (b : ℝ) {hNoisy : L2Space Ω} (hne : hNoisy ≠ 0) {target : ℝ}
    (ht_pos : 0 < target) (ht_lt : target < ‖hNoisy‖) :
    discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy
        (discrepancyParam basis κ hκ b hNoisy target) = target := by
  classical
  rw [discrepancyParam_def, dite_eq_left ⟨hne, ht_pos, ht_lt⟩]
  exact (Classical.choose_spec
    (existsUnique_discrepancyParam basis hκ b hne ht_pos ht_lt).exists).2

/-- Uniqueness characterization of `discrepancyParam`. -/
theorem discrepancyParam_eq_of_eq
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (b : ℝ) {hNoisy : L2Space Ω} (hne : hNoisy ≠ 0) {target α : ℝ}
    (ht_pos : 0 < target) (ht_lt : target < ‖hNoisy‖)
    (hα : 0 < α) (heq : discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy α = target) :
    α = discrepancyParam basis κ hκ b hNoisy target :=
  (existsUnique_discrepancyParam basis hκ b hne ht_pos ht_lt).unique ⟨hα, heq⟩
    ⟨discrepancyParam_pos basis hκ b hne ht_pos ht_lt,
      discrepancyVal_discrepancyParam basis hκ b hne ht_pos ht_lt⟩

end DiscrepancyFunction

/-! ### 3. Residual Stability and Discrepancy Parameter Bounds -/

section ApostErrorEstimate

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Regularization residual stability: for $f \in S_{\varrho, p}$ and $h = \mathbb{T} f$,
$f - f_\alpha \in S_{\varrho, p}$ (i.e., $\|f - f_\alpha\|_{\mathbb{H}_p} \le \varrho$). -/
theorem mem_sourceSet_sub_qrmRegularizer
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α ϱ p C : ℝ}
    (hb : 2 ≤ b) (hα : 0 < α) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) :
    f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h ∈ sourceSet basis κ ϱ p := by
  rw [mem_sourceSet_iff] at hf ⊢
  have hsum_f : Summable fun n ↦ (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 := hf.1
  have hcoord : ∀ n,
      basis.repr (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n =
        (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) * basis.repr f n := fun n ↦ by
    have hμ_ne : modalEigenvalue κ ψ τ n ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos (hκ n))) (hC n))
    have hwt : 1 + α * (κ n) ^ b ≠ 0 := by
      have : 0 ≤ α * (κ n) ^ b := mul_nonneg hα.le (Real.rpow_nonneg (hκ n).le b); linarith
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_qrmRegularizer, hh, repr_forwardOp]
    field_simp [hμ_ne, hwt]
    ring
  have hwt_sq : ∀ n, (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 ≤ 1 := fun n ↦ by
    have h0 := discrepancy_coeff_nonneg (fun k ↦ (hκ k).le) b hα.le n
    have h1 := discrepancy_coeff_le_one (fun k ↦ (hκ k).le) b hα.le n
    nlinarith
  have hterm_le : ∀ n,
      (κ n) ^ (2 * p) *
          (basis.repr (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n) ^ 2 ≤
        (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 := fun n ↦ by
    rw [hcoord n, mul_pow]
    calc (κ n) ^ (2 * p) *
          ((α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 * (basis.repr f n) ^ 2)
        = (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) ^ 2 *
            ((κ n) ^ (2 * p) * (basis.repr f n) ^ 2) := by ring
      _ ≤ 1 * ((κ n) ^ (2 * p) * (basis.repr f n) ^ 2) :=
          mul_le_mul_of_nonneg_right (hwt_sq n)
            (mul_nonneg (Real.rpow_nonneg (hκ n).le _) (sq_nonneg _))
      _ = (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 := one_mul _
  have hmem : basis.MemHilbertScale κ p
      (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) := by
    rw [HilbertBasis.memHilbertScale_def]
    exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (Real.rpow_nonneg (hκ n).le _) (sq_nonneg _)) hterm_le hsum_f
  refine ⟨hmem, ?_⟩
  have hsq :
      basis.hilbertScaleNorm κ p
          (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) ^ 2 ≤ ϱ ^ 2 := by
    rw [basis.hilbertScaleNorm_sq (fun n ↦ (hκ n).le) p]
    rw [HilbertBasis.memHilbertScale_def] at hmem
    calc ∑' n, (κ n) ^ (2 * p) *
            (basis.repr (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h) n) ^ 2
        ≤ ∑' n, (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 := hmem.tsum_le_tsum hterm_le hsum_f
      _ = basis.hilbertScaleNorm κ p f ^ 2 :=
          (basis.hilbertScaleNorm_sq (fun n ↦ (hκ n).le) p f).symm
      _ ≤ ϱ ^ 2 := pow_le_pow_left₀ (basis.hilbertScaleNorm_nonneg _ _ _) hf.2 2
  have hϱ_nn : 0 ≤ ϱ := (basis.hilbertScaleNorm_nonneg κ p f).trans hf.2
  nlinarith [basis.hilbertScaleNorm_nonneg κ p
    (f - qrmRegularizer basis κ hκ ψ τ b α C hb hα hC_pos hC h)]

/-- Bias estimate via conditional stability for the residual $f - f_\alpha$:
if $\|h - \mathbb{B}_\alpha h\|_{L^2(\Omega)} \le (\xi + 2) r$, then
$\|f - f_\alpha\|_{L^2(\Omega)} \le ((\xi + 2) / C)^{\frac{p}{p+2}} \varrho^{\frac{2}{p+2}}
r^{\frac{p}{p+2}}$. -/
theorem norm_sub_qrmRegularizer_apost_le [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b α δ ϱ p C ξ res : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hα : 0 < α) (hϱ : 0 < ϱ) (hp : 0 < p) (hξ : 0 < ξ) (hres : 0 ≤ res)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ
      (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f)
    (hnoise : ‖h - hNoisy‖ ≤ δ)
    (hdisc : discrepancyVal basis κ heig.eigval_nonneg b hNoisy α ≤ ξ * res)
    (hδ_res : δ ≤ res) :
    ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC h‖ ≤
      ((ξ + 2) / C) ^ (p / (p + 2)) * ϱ ^ (2 / (p + 2)) * res ^ (p / (p + 2)) := by
  let hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ
  let fα := qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC h
  have hfα : f - fα ∈ sourceSet basis κ ϱ p :=
    mem_sourceSet_sub_qrmRegularizer basis heig.eigval_pos hb hα hC_pos hC hf hh
  let h_err := h - qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le h
  have hh_err : h_err = forwardOp basis κ ψ τ hbdd (f - fα) := by
    dsimp only [h_err, fα]
    rw [map_sub, ← hh, forwardOp_qrmRegularizer basis heig.eigval_pos hb hα hC_pos hC hbdd h]
  have hnorm_err : ‖h_err‖ ≤ (ξ + 2) * res := by
    have hsplit : h_err = qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le (hNoisy - h) +
        (hNoisy - qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le hNoisy) +
        (h - hNoisy) := by
      dsimp only [h_err]
      rw [map_sub]
      abel
    have h1 : ‖qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le (hNoisy - h)‖ ≤ δ := by
      refine (norm_qrmDiscrepancyOp_apply_le basis κ heig.eigval_nonneg b α hα.le _).trans ?_
      rwa [norm_sub_rev]
    have h2 : ‖hNoisy - qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le hNoisy‖ ≤
        ξ * res := by
      rwa [norm_sub_rev, ← discrepancyVal_of_nonneg basis κ heig.eigval_nonneg b hNoisy hα.le]
    calc ‖h_err‖
        ≤ ‖qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le (hNoisy - h) +
            (hNoisy - qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le hNoisy)‖ +
            ‖h - hNoisy‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ (‖qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le (hNoisy - h)‖ +
            ‖hNoisy - qrmDiscrepancyOp basis κ heig.eigval_nonneg b α hα.le hNoisy‖) +
            ‖h - hNoisy‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (δ + ξ * res) + δ := add_le_add (add_le_add h1 h2) hnoise
      _ ≤ (res + ξ * res) + res := by linarith
      _ = (ξ + 2) * res := by ring
  have hstab := conditional_stability_estimate heig hτ hψ hϱ hp hfα hh_err hC_pos hC
  have hrpow_err : ‖h_err‖ ^ (p / (p + 2)) ≤ ((ξ + 2) * res) ^ (p / (p + 2)) :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm_err (by positivity)
  have hdiv_rpow : C ^ (-(p / (p + 2))) * ((ξ + 2) * res) ^ (p / (p + 2)) =
      ((ξ + 2) / C) ^ (p / (p + 2)) * res ^ (p / (p + 2)) := by
    rw [Real.mul_rpow (by linarith) hres, Real.div_rpow (by linarith) hC_pos.le,
      Real.rpow_neg hC_pos.le, div_eq_mul_inv]
    ring
  calc ‖f - fα‖
      ≤ C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ‖h_err‖ ^ (p / (p + 2)) := hstab
    _ ≤ C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ((ξ + 2) * res) ^ (p / (p + 2)) :=
        mul_le_mul_of_nonneg_left hrpow_err (by positivity)
    _ = ϱ ^ (2 / (p + 2)) * (C ^ (-(p / (p + 2))) * ((ξ + 2) * res) ^ (p / (p + 2))) := by ring
    _ = ϱ ^ (2 / (p + 2)) * (((ξ + 2) / C) ^ (p / (p + 2)) * res ^ (p / (p + 2))) := by
        rw [hdiv_rpow]
    _ = ((ξ + 2) / C) ^ (p / (p + 2)) * ϱ ^ (2 / (p + 2)) * res ^ (p / (p + 2)) := by ring

private lemma discrepancy_sub_noise_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 ≤ κ n)
    (b : ℝ) {α δ : ℝ} (hα : 0 ≤ α) {h hNoisy : L2Space Ω} (hnoise : ‖h - hNoisy‖ ≤ δ) :
    discrepancyVal basis κ hκ b hNoisy α - δ ≤
      ‖qrmDiscrepancyOp basis κ hκ b α hα h - h‖ := by
  have hsplit : qrmDiscrepancyOp basis κ hκ b α hα hNoisy - hNoisy =
      (qrmDiscrepancyOp basis κ hκ b α hα h - h) +
        (qrmDiscrepancyOp basis κ hκ b α hα (hNoisy - h) - (hNoisy - h)) := by
    rw [map_sub]; abel
  have htri : discrepancyVal basis κ hκ b hNoisy α ≤
      ‖qrmDiscrepancyOp basis κ hκ b α hα h - h‖ +
        ‖qrmDiscrepancyOp basis κ hκ b α hα (hNoisy - h) - (hNoisy - h)‖ := by
    rw [discrepancyVal_of_nonneg basis κ hκ b hNoisy hα, hsplit]
    exact norm_add_le _ _
  have hrem : ‖qrmDiscrepancyOp basis κ hκ b α hα (hNoisy - h) - (hNoisy - h)‖ ≤ δ := by
    rw [← discrepancyVal_of_nonneg basis κ hκ b (hNoisy - h) hα]
    exact (discrepancyVal_le_norm basis κ hκ b (hNoisy - h) α).trans (by rwa [norm_sub_rev])
  linarith

private lemma norm_discrepancy_sub_forwardOp_le_of_bound
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α ϱ p M : ℝ} (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hα : 0 ≤ α) (hϱ : 0 ≤ ϱ) (hM : 0 ≤ M)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f)
    (hcoef : ∀ n, α * (κ n) ^ (b - 2) / (1 + α * (κ n) ^ b) ≤ M * (κ n) ^ p) :
    ‖qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h‖ ≤
      psiSupNorm ψ τ * M * ϱ := by
  rw [mem_sourceSet_iff] at hf
  have hsum_f : Summable fun n ↦ (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 := hf.1
  have hsum_err : Summable fun n ↦
      (basis.repr (qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h) n) ^ 2 :=
    summable_repr_sq_L2 basis _
  have hterm_le : ∀ n,
      (basis.repr (qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h) n) ^ 2 ≤
        (psiSupNorm ψ τ * M) ^ 2 * ((κ n) ^ (2 * p) * (basis.repr f n) ^ 2) := fun n ↦ by
    have hκn : 0 < κ n := hκ n
    have hden : 0 < 1 + α * (κ n) ^ b := by
      have : 0 ≤ α * (κ n) ^ b := mul_nonneg hα (Real.rpow_nonneg hκn.le b); linarith
    have hcoord :
        basis.repr (qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h) n =
          -(α * (κ n) ^ b / (1 + α * (κ n) ^ b)) *
            modalEigenvalue κ ψ τ n * basis.repr f n := by
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_qrmDiscrepancyOp, hh, repr_forwardOp]
      field_simp [hden.ne']
      ring
    have hμ : |modalEigenvalue κ ψ τ n| ≤ psiSupNorm ψ τ / (κ n) ^ 2 :=
      abs_modalEigenvalue_le hκn hτ.le hψ
    have hmul_abs :
        |-(α * (κ n) ^ b / (1 + α * (κ n) ^ b)) * modalEigenvalue κ ψ τ n| ≤
          psiSupNorm ψ τ * M * (κ n) ^ p := by
      have hratio_nn : 0 ≤ α * (κ n) ^ b / (1 + α * (κ n) ^ b) :=
        discrepancy_coeff_nonneg (fun k ↦ (hκ k).le) b hα n
      rw [abs_mul, abs_neg, abs_of_nonneg hratio_nn]
      have hpow_div : (κ n) ^ b / (κ n) ^ 2 = (κ n) ^ (b - 2) := by
        rw [show (κ n) ^ 2 = (κ n) ^ (2 : ℝ) from (Real.rpow_two (κ n)).symm,
          ← Real.rpow_sub hκn]
      calc (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) * |modalEigenvalue κ ψ τ n|
          ≤ (α * (κ n) ^ b / (1 + α * (κ n) ^ b)) * (psiSupNorm ψ τ / (κ n) ^ 2) :=
            mul_le_mul_of_nonneg_left hμ hratio_nn
        _ = psiSupNorm ψ τ * (α * ((κ n) ^ b / (κ n) ^ 2) / (1 + α * (κ n) ^ b)) := by ring
        _ = psiSupNorm ψ τ * (α * (κ n) ^ (b - 2) / (1 + α * (κ n) ^ b)) := by rw [hpow_div]
        _ ≤ psiSupNorm ψ τ * (M * (κ n) ^ p) :=
            mul_le_mul_of_nonneg_left (hcoef n) (psiSupNorm_nonneg ψ τ)
        _ = psiSupNorm ψ τ * M * (κ n) ^ p := by ring
    have hsq_coeff :
        (-(α * (κ n) ^ b / (1 + α * (κ n) ^ b)) * modalEigenvalue κ ψ τ n) ^ 2 ≤
          (psiSupNorm ψ τ * M * (κ n) ^ p) ^ 2 := by
      rw [← sq_abs (-(α * (κ n) ^ b / (1 + α * (κ n) ^ b)) * modalEigenvalue κ ψ τ n)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmul_abs 2
    have hκp_sq : ((κ n) ^ p) ^ 2 = (κ n) ^ (2 * p) := by
      rw [← Real.rpow_two ((κ n) ^ p), ← Real.rpow_mul hκn.le, mul_comm p]
    rw [hcoord, mul_pow]
    calc (-(α * (κ n) ^ b / (1 + α * (κ n) ^ b)) * modalEigenvalue κ ψ τ n) ^ 2 *
          (basis.repr f n) ^ 2
        ≤ (psiSupNorm ψ τ * M * (κ n) ^ p) ^ 2 * (basis.repr f n) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_coeff (sq_nonneg _)
      _ = (psiSupNorm ψ τ * M) ^ 2 * (((κ n) ^ p) ^ 2 * (basis.repr f n) ^ 2) := by ring
      _ = (psiSupNorm ψ τ * M) ^ 2 * ((κ n) ^ (2 * p) * (basis.repr f n) ^ 2) := by rw [hκp_sq]
  have hsq : ‖qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h‖ ^ 2 ≤
      (psiSupNorm ψ τ * M * ϱ) ^ 2 := by
    rw [← basis.tsum_norm_sq_inner]
    have hnorm :
        (∑' n, ‖⟪basis n, qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h⟫_ℝ‖ ^ 2) =
          ∑' n, (basis.repr (qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h) n) ^ 2 :=
      tsum_congr fun n ↦ by rw [← basis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm, mul_pow]
    calc ∑' n, (basis.repr (qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h) n) ^ 2
        ≤ ∑' n, (psiSupNorm ψ τ * M) ^ 2 * ((κ n) ^ (2 * p) * (basis.repr f n) ^ 2) :=
          hsum_err.tsum_le_tsum hterm_le (hsum_f.mul_left _)
      _ = (psiSupNorm ψ τ * M) ^ 2 * ∑' n, (κ n) ^ (2 * p) * (basis.repr f n) ^ 2 :=
          tsum_mul_left
      _ = (psiSupNorm ψ τ * M) ^ 2 * basis.hilbertScaleNorm κ p f ^ 2 := by
          rw [basis.hilbertScaleNorm_sq (fun n ↦ (hκ n).le) p f]
      _ ≤ (psiSupNorm ψ τ * M) ^ 2 * ϱ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (basis.hilbertScaleNorm_nonneg _ _ _) hf.2 2)
            (sq_nonneg _)
  nlinarith [norm_nonneg (qrmDiscrepancyOp basis κ (fun n ↦ (hκ n).le) b α hα h - h),
    mul_nonneg (mul_nonneg (psiSupNorm_nonneg ψ τ) hM) hϱ]


/-- Discrepancy parameter bound (`b > 2`, `0 < p < b - 2`):
`α⁻¹ ≤ (‖ψ‖_∞ / (ξ - 1)) ^ (b / (p + 2)) * (ϱ / δ) ^ (b / (p + 2))`. -/
theorem inv_discrepancyParam_le_of_lt
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    {ψ : ℝ → ℝ} {τ b α δ ϱ p ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hα : 0 < α) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hp_lt : p < b - 2) (hξ : 1 < ξ)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) (hnoise : ‖h - hNoisy‖ ≤ δ)
    (hdisc : discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy α = ξ * δ) :
    α⁻¹ ≤ (psiSupNorm ψ τ / (ξ - 1)) ^ (b / (p + 2)) * (ϱ / δ) ^ (b / (p + 2)) := by
  have hb_pos : 0 < b := by linarith
  have hp2_pos : 0 < p + 2 := by linarith
  have hcoef : ∀ n, α * (κ n) ^ (b - 2) / (1 + α * (κ n) ^ b) ≤ α ^ ((p + 2) / b) * (κ n) ^ p :=
    fun n ↦ by
      have hκn := hκ n
      let w₁ : ℝ := (b - 2 - p) / b
      let w₂ : ℝ := (p + 2) / b
      have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hb_pos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg hp2_pos.le hb_pos.le
      have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hb_pos.ne']; ring
      have hακ_pos : 0 < α * (κ n) ^ b := mul_pos hα (Real.rpow_pos_of_pos hκn b)
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hακ_pos.le zero_le_one hw
      rw [Real.one_rpow, mul_one] at hgm
      have hden_ge : (α * (κ n) ^ b) ^ w₁ ≤ 1 + α * (κ n) ^ b := by
        calc (α * (κ n) ^ b) ^ w₁
            ≤ w₁ * (α * (κ n) ^ b) + w₂ * 1 := hgm
          _ ≤ 1 * (α * (κ n) ^ b) + 1 * 1 := by
              refine add_le_add (mul_le_mul_of_nonneg_right ?_ hακ_pos.le)
                (mul_le_mul_of_nonneg_right ?_ zero_le_one)
              · dsimp only [w₁]; rw [div_le_one hb_pos]; linarith
              · dsimp only [w₂]; rw [div_le_one hb_pos]; linarith
          _ = 1 + α * (κ n) ^ b := by ring
      have hgm_pos : 0 < (α * (κ n) ^ b) ^ w₁ := Real.rpow_pos_of_pos hακ_pos w₁
      have hdiv : α * (κ n) ^ (b - 2) / (1 + α * (κ n) ^ b) ≤
          α * (κ n) ^ (b - 2) / (α * (κ n) ^ b) ^ w₁ :=
        div_le_div_of_nonneg_left (mul_nonneg hα.le (Real.rpow_nonneg hκn.le _)) hgm_pos hden_ge
      refine hdiv.trans_eq ?_
      rw [Real.mul_rpow hα.le (Real.rpow_nonneg hκn.le b), ← Real.rpow_mul hκn.le]
      have hα_exp : α / α ^ w₁ = α ^ ((p + 2) / b) := by
        calc α / α ^ w₁ = α ^ (1 : ℝ) / α ^ w₁ := by rw [Real.rpow_one]
          _ = α ^ (1 - w₁) := (Real.rpow_sub hα 1 w₁).symm
          _ = α ^ ((p + 2) / b) := by congr 1; dsimp only [w₁]; field_simp [hb_pos.ne']; ring
      have hκ_exp : (κ n) ^ (b - 2) / (κ n) ^ (b * w₁) = (κ n) ^ p := by
        rw [← Real.rpow_sub hκn]
        congr 1
        dsimp only [w₁]
        field_simp [hb_pos.ne']
        ring
      calc α * (κ n) ^ (b - 2) / (α ^ w₁ * (κ n) ^ (b * w₁))
          = (α / α ^ w₁) * ((κ n) ^ (b - 2) / (κ n) ^ (b * w₁)) := by ring
        _ = α ^ ((p + 2) / b) * (κ n) ^ p := by rw [hα_exp, hκ_exp]
  have hsub := discrepancy_sub_noise_le basis κ (fun n ↦ (hκ n).le) b hα.le hnoise
  have hbd := norm_discrepancy_sub_forwardOp_le_of_bound basis hκ hτ hψ hα.le hϱ.le
    (Real.rpow_nonneg hα.le _) hf hh hcoef
  rw [hdisc] at hsub
  have hξ_pos : 0 < ξ - 1 := sub_pos.mpr hξ
  have h_le : (ξ - 1) * δ ≤ psiSupNorm ψ τ * α ^ ((p + 2) / b) * ϱ := by linarith
  have hpsi_pos : 0 < psiSupNorm ψ τ := by
    by_contra hle
    have h0 : psiSupNorm ψ τ = 0 := le_antisymm (not_lt.mp hle) (psiSupNorm_nonneg ψ τ)
    rw [h0, zero_mul, zero_mul] at h_le
    nlinarith [mul_pos hξ_pos hδ]
  have hratio_le : ((ξ - 1) / psiSupNorm ψ τ) * (δ / ϱ) ≤ α ^ ((p + 2) / b) := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hpsi_pos hϱ)]
    linarith
  have hα_ge : ((ξ - 1) / psiSupNorm ψ τ * (δ / ϱ)) ^ (b / (p + 2)) ≤ α := by
    have hr := Real.rpow_le_rpow (by positivity) hratio_le (div_pos hb_pos hp2_pos).le
    rwa [← Real.rpow_mul hα.le, div_mul_div_cancel₀ hb_pos.ne',
      div_self hp2_pos.ne', Real.rpow_one] at hr
  have hpos_lhs : 0 < ((ξ - 1) / psiSupNorm ψ τ * (δ / ϱ)) ^ (b / (p + 2)) := by
    positivity
  have hinv := inv_anti₀ hpos_lhs hα_ge
  refine hinv.trans_eq ?_
  have hpsi_nn : 0 ≤ psiSupNorm ψ τ := psiSupNorm_nonneg ψ τ
  rw [Real.mul_rpow (div_nonneg hξ_pos.le hpsi_nn) (div_pos hδ hϱ).le, mul_inv,
    ← Real.inv_rpow (div_nonneg hξ_pos.le hpsi_nn), ← Real.inv_rpow (div_pos hδ hϱ).le,
    inv_div, inv_div]

/-- Discrepancy parameter bound for `b - 2 ≤ p`:
`α⁻¹ ≤ (‖ψ‖_∞ / ((ξ - 1) * κ_0 ^ (p - b + 2))) * (ϱ / δ)`. -/
theorem inv_discrepancyParam_le_of_ge
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ b α δ ϱ p ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hα : 0 < α) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hbp : b - 2 ≤ p) (hξ : 1 < ξ)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) (hnoise : ‖h - hNoisy‖ ≤ δ)
    (hdisc : discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy α = ξ * δ) :
    α⁻¹ ≤ (psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) * (ϱ / δ) := by
  have hκ0 := hκ 0
  have hcoef : ∀ n,
      α * (κ n) ^ (b - 2) / (1 + α * (κ n) ^ b) ≤
        (α / (κ 0) ^ (p - b + 2)) * (κ n) ^ p := fun n ↦ by
    have hκn := hκ n
    have hden : 1 ≤ 1 + α * (κ n) ^ b := by
      linarith [mul_nonneg hα.le (Real.rpow_nonneg hκn.le b)]
    have hκ_le : (κ n) ^ (b - 2 - p) ≤ (κ 0) ^ (b - 2 - p) :=
      Real.rpow_le_rpow_of_nonpos hκ0 (hmono (Nat.zero_le n)) (by linarith)
    have hpow_split : (κ n) ^ (b - 2) = (κ n) ^ (b - 2 - p) * (κ n) ^ p := by
      rw [← Real.rpow_add hκn, sub_add_cancel]
    have hκ0_neg : (κ 0) ^ (b - 2 - p) = ((κ 0) ^ (p - b + 2))⁻¹ := by
      rw [← Real.rpow_neg hκ0.le]; congr 1; ring
    calc α * (κ n) ^ (b - 2) / (1 + α * (κ n) ^ b)
        ≤ α * (κ n) ^ (b - 2) :=
          div_le_self (mul_nonneg hα.le (Real.rpow_nonneg hκn.le _)) hden
      _ = α * (κ n) ^ (b - 2 - p) * (κ n) ^ p := by rw [hpow_split]; ring
      _ ≤ α * (κ 0) ^ (b - 2 - p) * (κ n) ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_le hα.le)
            (Real.rpow_nonneg hκn.le _)
      _ = (α / (κ 0) ^ (p - b + 2)) * (κ n) ^ p := by rw [hκ0_neg]; ring
  have hsub := discrepancy_sub_noise_le basis κ (fun n ↦ (hκ n).le) b hα.le hnoise
  have hbd := norm_discrepancy_sub_forwardOp_le_of_bound basis hκ hτ hψ hα.le hϱ.le
    (div_nonneg hα.le (Real.rpow_nonneg hκ0.le _)) hf hh hcoef
  rw [hdisc] at hsub
  have h_le : (ξ - 1) * δ ≤ psiSupNorm ψ τ * (α / (κ 0) ^ (p - b + 2)) * ϱ := by linarith
  have hξ_pos : 0 < ξ - 1 := sub_pos.mpr hξ
  have hκ0_pow : 0 < (κ 0) ^ (p - b + 2) := Real.rpow_pos_of_pos hκ0 _
  rw [inv_le_iff_one_le_mul₀ hα]
  have hdiv : 1 ≤ ((psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) * (ϱ / δ)) * α := by
    have hmul : (ξ - 1) * (κ 0) ^ (p - b + 2) * δ ≤ psiSupNorm ψ τ * ϱ * α := by
      have := mul_le_mul_of_nonneg_right h_le hκ0_pow.le
      have heq : psiSupNorm ψ τ * (α / (κ 0) ^ (p - b + 2)) * ϱ * (κ 0) ^ (p - b + 2) =
          psiSupNorm ψ τ * ϱ * α := by field_simp [hκ0_pow.ne']
      linarith
    calc 1 = ((ξ - 1) * (κ 0) ^ (p - b + 2) * δ) / ((ξ - 1) * (κ 0) ^ (p - b + 2) * δ) :=
          (div_self (by positivity)).symm
      _ ≤ (psiSupNorm ψ τ * ϱ * α) / ((ξ - 1) * (κ 0) ^ (p - b + 2) * δ) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = ((psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) * (ϱ / δ)) * α := by
          field_simp [hξ_pos.ne', hκ0_pow.ne', hδ.ne']
  exact hdiv

/-- Discrepancy parameter bound (`b = 2`, `0 < δ ≤ 1`, `σ < 1`):
`α⁻¹ ≤ (‖ψ‖_∞ / ((ξ - 1) * κ_0 ^ p)) * (ϱ / δ ^ σ)`. -/
theorem inv_discrepancyParam_le_of_eq_two
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hmono : Monotone κ) {ψ : ℝ → ℝ} {τ α δ ϱ p σ ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hϱ : 0 < ϱ) (hp : 0 < p)
    (hσ1 : σ < 1) (hξ : 1 < ξ)
    {hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)}
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ hbdd f) (hnoise : ‖h - hNoisy‖ ≤ δ)
    (hdisc : discrepancyVal basis κ (fun n ↦ (hκ n).le) 2 hNoisy α = ξ * δ ^ σ) :
    α⁻¹ ≤ (psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ p)) * (ϱ / δ ^ σ) := by
  have hκ0 := hκ 0
  have hcoef : ∀ n, α * (κ n) ^ ((2 : ℝ) - 2) / (1 + α * (κ n) ^ (2 : ℝ)) ≤
      (α / (κ 0) ^ p) * (κ n) ^ p := fun n ↦ by
    have hκn := hκ n
    have hden : 1 ≤ 1 + α * (κ n) ^ (2 : ℝ) := by
      linarith [mul_nonneg hα.le (Real.rpow_nonneg hκn.le 2)]
    have hκ_le : (κ n) ^ (-p) ≤ (κ 0) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hκ0 (hmono (Nat.zero_le n)) (neg_nonpos.mpr hp.le)
    have hcancel : (κ n) ^ (-p) * (κ n) ^ p = 1 := by
      rw [← Real.rpow_add hκn, neg_add_cancel, Real.rpow_zero]
    rw [sub_self, Real.rpow_zero, mul_one]
    calc α / (1 + α * (κ n) ^ (2 : ℝ))
        ≤ α := div_le_self hα.le hden
      _ = α * ((κ n) ^ (-p) * (κ n) ^ p) := by rw [hcancel, mul_one]
      _ ≤ α * ((κ 0) ^ (-p) * (κ n) ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ_le (Real.rpow_nonneg hκn.le p))
            hα.le
      _ = (α / (κ 0) ^ p) * (κ n) ^ p := by rw [Real.rpow_neg hκ0.le]; ring
  have hsub := discrepancy_sub_noise_le basis κ (fun n ↦ (hκ n).le) 2 hα.le hnoise
  have hbd := norm_discrepancy_sub_forwardOp_le_of_bound basis hκ hτ hψ hα.le hϱ.le
    (div_nonneg hα.le (Real.rpow_nonneg hκ0.le p)) hf hh hcoef
  rw [hdisc] at hsub
  have hδ_le_rpow : δ ≤ δ ^ σ := by
    have h := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hσ1.le
    simpa only [Real.rpow_one] using h
  have h_le : (ξ - 1) * δ ^ σ ≤ psiSupNorm ψ τ * (α / (κ 0) ^ p) * ϱ := by linarith
  have hξ_pos : 0 < ξ - 1 := sub_pos.mpr hξ
  have hκ0_pow : 0 < (κ 0) ^ p := Real.rpow_pos_of_pos hκ0 p
  have hδσ_pos : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ σ
  rw [inv_le_iff_one_le_mul₀ hα]
  have hmul : (ξ - 1) * (κ 0) ^ p * δ ^ σ ≤ psiSupNorm ψ τ * ϱ * α := by
    have := mul_le_mul_of_nonneg_right h_le hκ0_pow.le
    have heq : psiSupNorm ψ τ * (α / (κ 0) ^ p) * ϱ * (κ 0) ^ p =
        psiSupNorm ψ τ * ϱ * α := by field_simp [hκ0_pow.ne']
    linarith
  calc 1 = ((ξ - 1) * (κ 0) ^ p * δ ^ σ) / ((ξ - 1) * (κ 0) ^ p * δ ^ σ) :=
        (div_self (by positivity)).symm
    _ ≤ (psiSupNorm ψ τ * ϱ * α) / ((ξ - 1) * (κ 0) ^ p * δ ^ σ) :=
        div_le_div_of_nonneg_right hmul (by positivity)
    _ = ((psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ p)) * (ϱ / δ ^ σ)) * α := by
        field_simp [hξ_pos.ne', hκ0_pow.ne', hδσ_pos.ne']


end ApostErrorEstimate

end Papers.arxiv_2304_08035
