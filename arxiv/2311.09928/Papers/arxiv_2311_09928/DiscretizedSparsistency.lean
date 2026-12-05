module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.Defs
public import Papers.arxiv_2311_09928.DiscretizedCertPerturbation
public import Papers.arxiv_2311_09928.GroupLassoIFT

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quantitative Sparsistency for Discretized Group-Lasso and SR-Lasso

Quantitative non-degeneracy sparsistency results for discretized continuous group-Lasso problems
and their specialization to the 1D super-resolved Lasso (SR-Lasso), combining the maximal `C¹`
KKT continuation of `GroupLassoIFT` with the dual-certificate perturbation bounds of
`DiscretizedCertPerturbation`.

## Main declarations

- `discretizedRadius`, `discretizedRadius_def`, `discretizedRadius_pos`: corrected perturbation
  radius `R` controlling off-support certificate preservation.
- `discretizedStabilityRegion`, `mem_discretizedStabilityRegion`: repaired quantitative stability
  region `V` of Proposition 2 and Theorem 2.
- `prop_discretized_stability`: Proposition 2 (`thm:stability1`), showing that any KKT continuation
  branch on `kktBox r_bar` yields the unique group-Lasso minimizer with exact support `I` and
  strict off-support dual certificate on `discretizedStabilityRegion`.
- `thm_nondegen_of_kktBall_bound`, `thm_nondegen`: Theorem 2 (`thm:nondegen`), establishing
  existence of a strictly Fréchet differentiable unique minimizer branch on
  `discretizedStabilityRegion` with exact support recovery and linear error bounds.
- `thm_nondegen_srLasso`, `thm_nondegen_srLasso_noiseless`: specialization of Theorem 2 to the 1D
  SR-Lasso problem `(φ, τ ψ)`, including noiseless stable support recovery with `ℓ²` error
  bounds matching `StableSupportRecoveryAt`.
- `deriv_dualCertificateFn_zero_on_grid`, `deriv_dualCertificateFn_preCertificate_zero_on_grid`:
  Remark 2, showing `f_0'(x_i) = 0` at every active grid point when the off-the-grid shift
  vanishes.

## Source correspondence

- `arXiv:2311.09928`, Section 4 (`sections/sparsitency-discretized.tex`): Theorem 2
  (`thm:nondegen`, lines 103–121), Remark 2 (lines 123–125), and Proposition 2
  (`thm:stability1`, lines 175–184), with the corrected perturbation radius `min` and derivative
  factors documented in `Papers/arxiv-2311.09928/README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

/-! ### Perturbation Radius and Quantitative Stability Region -/

section StabilityRegion

/-- Corrected quantitative certificate perturbation radius `R` for discretized group-Lasso
sparsistency (with `min` in place of `max` and the exact factor `2` on `B₁`, `B₂`). -/
noncomputable def discretizedRadius (p₀_norm B₀ B₁ B₂ ε₁ M μ δ₂ h : ℝ) : ℝ :=
  min 1 ((1 + 2 * p₀_norm)⁻¹ *
    min (μ / B₀) (min (δ₂ * M / (2 * B₂)) ((M * (1 - δ₂) * (h / 2) - ε₁) / (2 * B₁))))

/-- Definitional unfolding of `discretizedRadius`. -/
@[simp]
lemma discretizedRadius_def (p₀_norm B₀ B₁ B₂ ε₁ M μ δ₂ h : ℝ) :
    discretizedRadius p₀_norm B₀ B₁ B₂ ε₁ M μ δ₂ h =
      min 1 ((1 + 2 * p₀_norm)⁻¹ *
        min (μ / B₀)
          (min (δ₂ * M / (2 * B₂)) ((M * (1 - δ₂) * (h / 2) - ε₁) / (2 * B₁)))) := by
  rfl

/-- Positivity of `discretizedRadius` under the non-degeneracy parameter assumptions. -/
theorem discretizedRadius_pos {p₀_norm B₀ B₁ B₂ ε₁ M μ δ₂ h : ℝ}
    (hp₀ : 0 ≤ p₀_norm) (hB₀ : 0 < B₀) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hM : 0 < M) (hμ : 0 < μ) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2) :
    0 < discretizedRadius p₀_norm B₀ B₁ B₂ ε₁ M μ δ₂ h := by
  rw [discretizedRadius_def]
  have hM1_pos : 0 < M * (1 - δ₂) := mul_pos hM (sub_pos.mpr hδ₂_lt)
  have hnum_pos : 0 < M * (1 - δ₂) * (h / 2) - ε₁ := by
    have hlt := (div_lt_iff₀ hM1_pos).mp hh_gt
    linarith
  have h1p₀_pos : 0 < 1 + 2 * p₀_norm := by linarith
  refine lt_min zero_lt_one (mul_pos (inv_pos.mpr h1p₀_pos) ?_)
  exact lt_min (div_pos hμ hB₀)
    (lt_min (div_pos (mul_pos hδ₂_pos hM) (by positivity))
      (div_pos hnum_pos (by positivity)))

/-- Repaired quantitative stability region `V` of Proposition 2 and Theorem 2: parameter pairs
`(λ, w)` lying in `kktBox r_bar` with `‖w‖ ≤ λ` and `‖w‖ / λ + cBar * λ < R`. -/
def discretizedStabilityRegion {H : Type*} [NormedAddCommGroup H]
    (r_bar cBar R : ℝ) : Set (ℝ × H) :=
  {p : ℝ × H | p ∈ kktBox r_bar ∧ ‖p.2‖ ≤ p.1 ∧ ‖p.2‖ / p.1 + cBar * p.1 < R}

/-- Membership characterization for `discretizedStabilityRegion`. -/
@[simp]
lemma mem_discretizedStabilityRegion {H : Type*} [NormedAddCommGroup H]
    {r_bar cBar R : ℝ} {p : ℝ × H} :
    p ∈ discretizedStabilityRegion r_bar cBar R ↔
      p ∈ kktBox r_bar ∧ ‖p.2‖ ≤ p.1 ∧ ‖p.2‖ / p.1 + cBar * p.1 < R := by
  rfl

end StabilityRegion

/-! ### Proposition 2 and Theorem 2 for Discretized Group-Lasso -/

section DiscretizedSparsistency

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proposition 2** (`thm:stability1`): given a KKT continuation branch `g` on `kktBox r_bar`
satisfying the linear Lipschitz estimate `‖g p - z^*_I‖ ≤ C * (p.1 + ‖p.2‖)`, block nonvanishing,
`(N)`, and `kktMap = 0`, together with the quantitative non-degeneracy bounds on `f_0`, every
`p = (λ, w) ∈ discretizedStabilityRegion r_bar cBar R` yields the unique discretized group-Lasso
minimizer `extendByZero I (g p)` with exact support `I` and strict off-support dual certificate
`f_{λ,w}(x_j) < 1`. -/
theorem prop_discretized_stability {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (xGrid : ι → ℝ)
    {I : Finset ι} {zStar : GroupSpace (fun _ : ι ↦ q)} (hSupp : groupSupport zStar = I)
    {B₀ B₁ B₂ ε₁ M r μ δ₂ h m r_bar C : ℝ}
    {g : ℝ × H → GroupSubspace (fun _ : ι ↦ q) I}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ,
      ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ,
      ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 2 x).adjoint‖ +
        ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hf₀_deriv : ∀ i ∈ I,
      |deriv (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn γ (preCertificate (discretizedGamma γ xGrid) I zStar) x < 1 - μ)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hM_pos : 0 < M) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hε₁_nonneg : 0 ≤ ε₁) (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2)
    (hm : 0 < m) (hzStar : ∀ i : I, m ≤ ‖zStar i.1‖)
    (hg_lip : ∀ p ∈ kktBox r_bar, ‖g p - restrictToSupport I zStar‖ ≤ C * (p.1 + ‖p.2‖))
    (hg_ne : ∀ p ∈ kktBox r_bar, ∀ i : I, g p i ≠ 0)
    (hg_N : ∀ p ∈ kktBox r_bar,
      SatisfiesNullspaceCondition (discretizedGamma γ xGrid) I (extendByZero I (g p)))
    (hg_kkt : ∀ p ∈ kktBox r_bar,
      kktMap (discretizedGamma γ xGrid) I zStar (p, g p) = 0) :
    ∀ p ∈ discretizedStabilityRegion r_bar
      (4 * C *
        ‖(groupOpRestrict (discretizedGamma γ xGrid) I).moorePenrose
          (groupOpRestrict_isClosed_range (discretizedGamma γ xGrid) I)‖ / m)
      (discretizedRadius ‖preCertificate (discretizedGamma γ xGrid) I zStar‖
        B₀ B₁ B₂ ε₁ M μ δ₂ h),
      IsGroupLassoMinimizer (discretizedGamma γ xGrid)
          (groupOp (discretizedGamma γ xGrid) zStar + p.2) p.1 (extendByZero I (g p)) ∧
        (∀ z' : GroupSpace (fun _ : ι ↦ q),
          IsGroupLassoMinimizer (discretizedGamma γ xGrid)
            (groupOp (discretizedGamma γ xGrid) zStar + p.2) p.1 z' →
          z' = extendByZero I (g p)) ∧
        groupSupport (extendByZero I (g p)) = I ∧
        (∀ j ∉ I, dualCertificateFn γ
          (p.1⁻¹ • (groupOp (discretizedGamma γ xGrid) zStar + p.2 -
            groupOpRestrict (discretizedGamma γ xGrid) I (g p))) (xGrid j) < 1) := by
  intro p hp
  obtain ⟨hp_box, hw_le, hcond⟩ := (mem_discretizedStabilityRegion).mp hp
  have hlam_pos : 0 < p.1 := (mem_kktBox.mp hp_box).1
  have hlip_p : ‖g p - restrictToSupport I zStar‖ ≤ C * (p.1 + ‖p.2‖) := hg_lip p hp_box
  have hC_nonneg : 0 ≤ C :=
    nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hlip_p)
      (add_pos_of_pos_of_nonneg hlam_pos (norm_nonneg p.2))
  have hlip_2C : ‖g p - restrictToSupport I zStar‖ ≤ (2 * C) * p.1 := by
    nlinarith
  have hcond' :
      ‖p.2‖ / p.1 +
          (2 * (2 * C) *
            ‖(groupOpRestrict (discretizedGamma γ xGrid) I).moorePenrose
              (groupOpRestrict_isClosed_range (discretizedGamma γ xGrid) I)‖ / m) * p.1 <
        min 1 ((1 + 2 * ‖preCertificate (discretizedGamma γ xGrid) I zStar‖)⁻¹ *
          min (μ / B₀) (min (δ₂ * M / (2 * B₂))
            ((M * (1 - δ₂) * (h / 2) - ε₁) / (2 * B₁)))) := by
    have heq : 2 * (2 * C) *
        ‖(groupOpRestrict (discretizedGamma γ xGrid) I).moorePenrose
          (groupOpRestrict_isClosed_range (discretizedGamma γ xGrid) I)‖ / m =
        4 * C *
          ‖(groupOpRestrict (discretizedGamma γ xGrid) I).moorePenrose
            (groupOpRestrict_isClosed_range (discretizedGamma γ xGrid) I)‖ / m := by
      ring
    rwa [heq, ← discretizedRadius_def]
  obtain ⟨hcert, hmin, hsupp_g, huniq⟩ :=
    discretized_certificate_stability_of_lip hγ xGrid hSupp hB₀_pos hB₁_pos hB₂_pos
      hB₀ hB₁ hB₂ hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos hδ₂_pos hδ₂_lt hε₁_nonneg hh_gt
      hlam_pos hm (hg_ne p hp_box) hzStar (hg_kkt p hp_box) hlip_2C hcond'
  exact ⟨hmin, huniq (hg_N p hp_box), hsupp_g, hcert⟩

/-- Explicit-constant form of **Theorem 2** (`thm:nondegen`): given any `(c_N, C_N)` satisfying
the `(Γ_I, z^*_I)` ball-and-derivative bound from `exists_kktBall_bound`, there exists a strictly
Fréchet differentiable branch `g` with `g (0, 0) = restrictToSupport I zStar` recovering the
unique group-Lasso minimizer on `discretizedStabilityRegion (min c_N (c_N / (4 * C_N))) cBar R`.
-/
theorem thm_nondegen_of_kktBall_bound {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (xGrid : ι → ℝ)
    {I : Finset ι} {zStar : GroupSpace (fun _ : ι ↦ q)} (hSupp : groupSupport zStar = I)
    (hN : SatisfiesNullspaceCondition (discretizedGamma γ xGrid) I zStar)
    (hIC : SatisfiesIC (discretizedGamma γ xGrid) I zStar)
    {B₀ B₁ B₂ ε₁ M r μ δ₂ h m c_N C_N : ℝ}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ,
      ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ,
      ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 2 x).adjoint‖ +
        ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hf₀_deriv : ∀ i ∈ I,
      |deriv (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn γ (preCertificate (discretizedGamma γ xGrid) I zStar) x < 1 - μ)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hM_pos : 0 < M) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hε₁_nonneg : 0 ≤ ε₁) (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2)
    (hm : 0 < m) (hzStar : ∀ i : I, m ≤ ‖zStar i.1‖)
    (hcN : 0 < c_N) (hCN : 0 < C_N)
    (hBall : ∀ z : GroupSubspace (fun _ : ι ↦ q) I, ‖z - restrictToSupport I zStar‖ ≤ c_N →
      (∀ i : I, ‖z i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖) ∧
      (∀ i : I, z i ≠ 0) ∧
      SatisfiesNullspaceCondition (discretizedGamma γ xGrid) I (extendByZero I z) ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ c_N →
        ‖kktSolFDeriv (discretizedGamma γ xGrid) I z lam‖ ≤ C_N) :
    ∃ g : ℝ × H → GroupSubspace (fun _ : ι ↦ q) I,
      g (0, 0) = restrictToSupport I zStar ∧
      ∀ p ∈ discretizedStabilityRegion (min c_N (c_N / (4 * C_N)))
        (4 * C_N *
          ‖(groupOpRestrict (discretizedGamma γ xGrid) I).moorePenrose
            (groupOpRestrict_isClosed_range (discretizedGamma γ xGrid) I)‖ / m)
        (discretizedRadius ‖preCertificate (discretizedGamma γ xGrid) I zStar‖
          B₀ B₁ B₂ ε₁ M μ δ₂ h),
        IsGroupLassoMinimizer (discretizedGamma γ xGrid)
          (groupOp (discretizedGamma γ xGrid) zStar + p.2) p.1 (extendByZero I (g p)) ∧
        (∀ z' : GroupSpace (fun _ : ι ↦ q),
          IsGroupLassoMinimizer (discretizedGamma γ xGrid)
            (groupOp (discretizedGamma γ xGrid) zStar + p.2) p.1 z' →
          z' = extendByZero I (g p)) ∧
        groupSupport (extendByZero I (g p)) = I ∧
        ‖g p - restrictToSupport I zStar‖ ≤ C_N * (p.1 + ‖p.2‖) ∧
        ‖g p - restrictToSupport I zStar‖ ≤ 2 * C_N * p.1 ∧
        HasStrictFDerivAt g
          (kktSolFDeriv (discretizedGamma γ xGrid) I (g p) p.1) p := by
  obtain ⟨g, hg_zero, hg_box, _⟩ :=
    kktContinuation_of_bound (discretizedGamma γ xGrid) hSupp hN hIC hcN hCN hBall
  have hstab := prop_discretized_stability hγ xGrid hSupp hB₀_pos hB₁_pos hB₂_pos
    hB₀ hB₁ hB₂ hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos hδ₂_pos hδ₂_lt hε₁_nonneg hh_gt
    hm hzStar
    (fun p hp ↦ (hg_box p hp).1)
    (fun p hp ↦ (hg_box p hp).2.2.2.1)
    (fun p hp ↦ (hg_box p hp).2.2.2.2.1)
    (fun p hp ↦ (hg_box p hp).2.2.2.2.2.1)
  refine ⟨g, hg_zero, fun p hp ↦ ?_⟩
  obtain ⟨hp_box, hw_le, _⟩ := (mem_discretizedStabilityRegion).mp hp
  obtain ⟨hmin, huniq, hsupp_g, _⟩ := hstab p hp
  have hbox_p := hg_box p hp_box
  refine ⟨hmin, huniq, hsupp_g, hbox_p.1, ?_, hbox_p.2.2.2.2.2.2.1⟩
  nlinarith [hbox_p.1]

/-- **Theorem 2** (`thm:nondegen`): under `(N)`, `(IC)`, and the quantitative near/far bounds on
the precertificate function `f_0`, there exist `r_bar > 0`, `C > 0`, and a strictly Fréchet
differentiable branch `g` with `g (0, 0) = restrictToSupport I zStar` such that for every
`(λ, w) ∈ discretizedStabilityRegion r_bar cBar R`, `extendByZero I (g (λ, w))` is the unique
minimizer of the discretized group-Lasso problem with exact support `I` and linear error
`‖g (λ, w) - z^*_I‖ ≤ C * (λ + ‖w‖) ≤ 2 * C * λ`. -/
theorem thm_nondegen {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (xGrid : ι → ℝ)
    {I : Finset ι} {zStar : GroupSpace (fun _ : ι ↦ q)} (hSupp : groupSupport zStar = I)
    (hN : SatisfiesNullspaceCondition (discretizedGamma γ xGrid) I zStar)
    (hIC : SatisfiesIC (discretizedGamma γ xGrid) I zStar)
    {B₀ B₁ B₂ ε₁ M r μ δ₂ h m : ℝ}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ,
      ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ,
      ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 2 x).adjoint‖ +
        ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hf₀_deriv : ∀ i ∈ I,
      |deriv (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn γ (preCertificate (discretizedGamma γ xGrid) I zStar) x < 1 - μ)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hM_pos : 0 < M) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hε₁_nonneg : 0 ≤ ε₁) (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2)
    (hm : 0 < m) (hzStar : ∀ i : I, m ≤ ‖zStar i.1‖) :
    ∃ r_bar > 0, ∃ C > 0, ∃ g : ℝ × H → GroupSubspace (fun _ : ι ↦ q) I,
      g (0, 0) = restrictToSupport I zStar ∧
      ∀ p ∈ discretizedStabilityRegion r_bar
        (4 * C *
          ‖(groupOpRestrict (discretizedGamma γ xGrid) I).moorePenrose
            (groupOpRestrict_isClosed_range (discretizedGamma γ xGrid) I)‖ / m)
        (discretizedRadius ‖preCertificate (discretizedGamma γ xGrid) I zStar‖
          B₀ B₁ B₂ ε₁ M μ δ₂ h),
        IsGroupLassoMinimizer (discretizedGamma γ xGrid)
          (groupOp (discretizedGamma γ xGrid) zStar + p.2) p.1 (extendByZero I (g p)) ∧
        (∀ z' : GroupSpace (fun _ : ι ↦ q),
          IsGroupLassoMinimizer (discretizedGamma γ xGrid)
            (groupOp (discretizedGamma γ xGrid) zStar + p.2) p.1 z' →
          z' = extendByZero I (g p)) ∧
        groupSupport (extendByZero I (g p)) = I ∧
        ‖g p - restrictToSupport I zStar‖ ≤ C * (p.1 + ‖p.2‖) ∧
        ‖g p - restrictToSupport I zStar‖ ≤ 2 * C * p.1 ∧
        HasStrictFDerivAt g
          (kktSolFDeriv (discretizedGamma γ xGrid) I (g p) p.1) p := by
  obtain ⟨c_N, hcN, C_N, hCN, hBall⟩ :=
    exists_kktBall_bound (discretizedGamma γ xGrid) hSupp hN
  obtain ⟨g, hg⟩ :=
    thm_nondegen_of_kktBall_bound hγ xGrid hSupp hN hIC hB₀_pos hB₁_pos hB₂_pos
      hB₀ hB₁ hB₂ hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos hδ₂_pos hδ₂_lt hε₁_nonneg hh_gt
      hm hzStar hcN hCN hBall
  exact ⟨min c_N (c_N / (4 * C_N)), lt_min hcN (by positivity), C_N, hCN, g, hg⟩

end DiscretizedSparsistency

/-! ### Specialization to 1D SR-Lasso and Remark 2 -/

section SRLassoSpecialization

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [Fintype ι] [CompleteSpace H] in
private lemma contDiff_two_srAtoms {φ : ℝ → H} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 2 (normalizedDeriv φ)) (τ : ℝ) :
    ∀ k : Fin 2, ContDiff ℝ 2 (srAtoms φ τ k) := by
  intro k
  fin_cases k
  · change ContDiff ℝ 2 (srAtoms φ τ 0)
    rwa [show srAtoms φ τ 0 = φ from funext (srAtoms_zero φ τ)]
  · change ContDiff ℝ 2 (srAtoms φ τ 1)
    rw [show srAtoms φ τ 1 = fun x ↦ τ • normalizedDeriv φ x from funext (srAtoms_one φ τ)]
    exact contDiff_const.smul hψ

private lemma norm_srUnpack_sq_sum_eq {I : Finset ι} {a b : ι → ℝ}
    (hSupp : groupSupport (srPack a b) = I) (z : GroupSubspace (fun _ : ι ↦ 2) I) :
    ‖WithLp.toLp 2 (srUnpackA (extendByZero I z) - a)‖ ^ 2 +
        ‖WithLp.toLp 2 (srUnpackB (extendByZero I z) - b)‖ ^ 2 =
      ‖z - restrictToSupport I (srPack a b)‖ ^ 2 := by
  classical
  set zHat : GroupSpace (fun _ : ι ↦ 2) := extendByZero I z
  have hA_eq : ∀ i : ι, srUnpackA zHat i = zHat i 0 := fun i ↦ by
    rw [← srPack_apply_zero (srUnpackA zHat) (srUnpackB zHat) i, srPack_unpack]
  have hB_eq : ∀ i : ι, srUnpackB zHat i = zHat i 1 := fun i ↦ by
    rw [← srPack_apply_one (srUnpackA zHat) (srUnpackB zHat) i, srPack_unpack]
  have hA : ‖WithLp.toLp 2 (srUnpackA zHat - a)‖ ^ 2 =
      ∑ i : ι, (zHat i 0 - a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hA_eq i, sq]
  have hB : ‖WithLp.toLp 2 (srUnpackB zHat - b)‖ ^ 2 =
      ∑ i : ι, (zHat i 1 - b i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hB_eq i, sq]
  have hZ : ‖z - restrictToSupport I (srPack a b)‖ ^ 2 =
      ∑ i : I, ((z i 0 - a i.1) ^ 2 + (z i 1 - b i.1) ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [sq]
  rw [hA, hB, hZ, ← Finset.sum_add_distrib]
  have hsub : ∑ i : ι, ((zHat i 0 - a i) ^ 2 + (zHat i 1 - b i) ^ 2) =
      ∑ i ∈ I, ((zHat i 0 - a i) ^ 2 + (zHat i 1 - b i) ^ 2) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
    have hzHat0 : zHat i = 0 := extendByZero_apply_of_not_mem z hi
    have hzStar0 : srPack a b i = 0 := by
      by_contra hne
      exact hi (hSupp ▸ mem_groupSupport.mpr hne)
    have ha0 : a i = 0 := by
      simpa only [srPack_apply_zero, PiLp.zero_apply] using congrArg (fun v ↦ v 0) hzStar0
    have hb0 : b i = 0 := by
      simpa only [srPack_apply_one, PiLp.zero_apply] using congrArg (fun v ↦ v 1) hzStar0
    simp [hzHat0, ha0, hb0]
  rw [hsub, ← Finset.sum_attach I]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [zHat, i.2]

private lemma norm_srUnpack_add_le {I : Finset ι} {a b : ι → ℝ}
    (hSupp : groupSupport (srPack a b) = I) (z : GroupSubspace (fun _ : ι ↦ 2) I) :
    ‖WithLp.toLp 2 (srUnpackA (extendByZero I z) - a)‖ +
        ‖WithLp.toLp 2 (srUnpackB (extendByZero I z) - b)‖ ≤
      2 * ‖z - restrictToSupport I (srPack a b)‖ := by
  have hsq := norm_srUnpack_sq_sum_eq hSupp z
  have h1 : ‖WithLp.toLp 2 (srUnpackA (extendByZero I z) - a)‖ ≤
      ‖z - restrictToSupport I (srPack a b)‖ :=
    le_of_sq_le_sq (by linarith [sq_nonneg ‖WithLp.toLp 2 (srUnpackB (extendByZero I z) - b)‖])
      (norm_nonneg _)
  have h2 : ‖WithLp.toLp 2 (srUnpackB (extendByZero I z) - b)‖ ≤
      ‖z - restrictToSupport I (srPack a b)‖ :=
    le_of_sq_le_sq (by linarith [sq_nonneg ‖WithLp.toLp 2 (srUnpackA (extendByZero I z) - a)‖])
      (norm_nonneg _)
  linarith

/-- Specialization of **Theorem 2** (`thm:nondegen`) to the 1D SR-Lasso problem with atoms
`(φ, τ ψ)`: on `discretizedStabilityRegion`, the unique SR-Lasso minimizer `(aHat, bHat)` has
exact joint support `I`, satisfies the linear `ℓ²` error bounds
`‖WithLp.toLp 2 (aHat - a)‖ + ‖WithLp.toLp 2 (bHat - b)‖ ≤ 2 * C * (p.1 + ‖p.2‖) ≤ 4 * C * p.1`,
and varies strictly Fréchet differentiably with `(λ, w)`. -/
theorem thm_nondegen_srLasso {φ : ℝ → H} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 2 (normalizedDeriv φ)) (xGrid : ι → ℝ) {τ : ℝ}
    {I : Finset ι} {a b : ι → ℝ} (hSupp : groupSupport (srPack a b) = I)
    (hN : SatisfiesNullspaceCondition (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b))
    (hIC : SatisfiesIC (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b))
    {B₀ B₁ B₂ ε₁ M r μ δ₂ h m : ℝ}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ,
      ‖(discretizedBlockOp (srAtoms φ τ) x).comp
        (discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ,
      ‖(discretizedBlockOp (srAtoms φ τ) x).comp
          (discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ +
        ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hf₀_deriv : ∀ i ∈ I,
      |deriv (dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b))) (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b))) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b)) x < 1 - μ)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hM_pos : 0 < M) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hε₁_nonneg : 0 ≤ ε₁) (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2)
    (hm : 0 < m) (hab : ∀ i : I, m ≤ Real.sqrt (a i.1 ^ 2 + b i.1 ^ 2)) :
    ∃ r_bar > 0, ∃ C > 0, ∃ g : ℝ × H → GroupSubspace (fun _ : ι ↦ 2) I,
      g (0, 0) = restrictToSupport I (srPack a b) ∧
      ∀ p ∈ discretizedStabilityRegion r_bar
        (4 * C *
          ‖(groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I).moorePenrose
            (groupOpRestrict_isClosed_range (discretizedGamma (srAtoms φ τ) xGrid) I)‖ / m)
        (discretizedRadius
          ‖preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b)‖
          B₀ B₁ B₂ ε₁ M μ δ₂ h),
        let zHat := extendByZero I (g p)
        let aHat := srUnpackA zHat
        let bHat := srUnpackB zHat
        IsSRLassoMinimizer φ xGrid τ p.1
          (groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b) + p.2) aHat bHat ∧
        (∀ a' b' : ι → ℝ,
          IsSRLassoMinimizer φ xGrid τ p.1
            (groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b) + p.2) a' b' →
          a' = aHat ∧ b' = bHat) ∧
        groupSupport (srPack aHat bHat) = I ∧
        ‖WithLp.toLp 2 (aHat - a)‖ + ‖WithLp.toLp 2 (bHat - b)‖ ≤ 2 * C * (p.1 + ‖p.2‖) ∧
        ‖WithLp.toLp 2 (aHat - a)‖ + ‖WithLp.toLp 2 (bHat - b)‖ ≤ 4 * C * p.1 ∧
        HasStrictFDerivAt g
          (kktSolFDeriv (discretizedGamma (srAtoms φ τ) xGrid) I (g p) p.1) p := by
  have hzStar : ∀ i : I, m ≤ ‖srPack a b i.1‖ := fun i ↦ by
    rw [norm_srPack_apply]; exact hab i
  obtain ⟨r_bar, hr_pos, C, hC_pos, g, hg_zero, hg_stab⟩ :=
    thm_nondegen (contDiff_two_srAtoms hφ hψ τ) xGrid hSupp hN hIC hB₀_pos hB₁_pos hB₂_pos
      hB₀ hB₁ hB₂ hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos hδ₂_pos hδ₂_lt hε₁_nonneg hh_gt
      hm hzStar
  refine ⟨r_bar, hr_pos, C, hC_pos, g, hg_zero, fun p hp ↦ ?_⟩
  obtain ⟨hmin, huniq, hsupp_g, hlip1, hlip2, hfderiv⟩ := hg_stab p hp
  set zHat : GroupSpace (fun _ : ι ↦ 2) := extendByZero I (g p)
  set aHat : ι → ℝ := srUnpackA zHat
  set bHat : ι → ℝ := srUnpackB zHat
  have hmin_sr : IsSRLassoMinimizer φ xGrid τ p.1
      (groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b) + p.2) aHat bHat := by
    rw [isSRLassoMinimizer_iff_isGroupLassoMinimizer, srPack_unpack]
    exact hmin
  have huniq_sr : ∀ a' b' : ι → ℝ,
      IsSRLassoMinimizer φ xGrid τ p.1
        (groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b) + p.2) a' b' →
      a' = aHat ∧ b' = bHat := fun a' b' h' ↦ by
    have hz' : srPack a' b' = zHat :=
      huniq (srPack a' b') ((isSRLassoMinimizer_iff_isGroupLassoMinimizer _ _ _ _ _ _ _).mp h')
    exact ⟨by simpa only [srUnpackA_srPack] using congrArg srUnpackA hz',
      by simpa only [srUnpackB_srPack] using congrArg srUnpackB hz'⟩
  have hsupp_sr : groupSupport (srPack aHat bHat) = I := by
    rw [srPack_unpack]; exact hsupp_g
  have herr_base := norm_srUnpack_add_le hSupp (g p)
  have herr1 : ‖WithLp.toLp 2 (aHat - a)‖ + ‖WithLp.toLp 2 (bHat - b)‖ ≤
      2 * C * (p.1 + ‖p.2‖) := by
    linarith
  have herr2 : ‖WithLp.toLp 2 (aHat - a)‖ + ‖WithLp.toLp 2 (bHat - b)‖ ≤ 4 * C * p.1 := by
    linarith
  exact ⟨hmin_sr, huniq_sr, hsupp_sr, herr1, herr2, hfderiv⟩

/-- Noiseless (`w = 0`) specialization of `thm_nondegen_srLasso`, establishing unique exact
support recovery with `O(λ)` `ℓ²` error for all sufficiently small `λ > 0` when `μ > 0`. -/
theorem thm_nondegen_srLasso_noiseless {φ : ℝ → H} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 2 (normalizedDeriv φ)) (xGrid : ι → ℝ) {τ : ℝ}
    {I : Finset ι} {a b : ι → ℝ} (hSupp : groupSupport (srPack a b) = I)
    (hN : SatisfiesNullspaceCondition (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b))
    (hIC : SatisfiesIC (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b))
    {B₀ B₁ B₂ ε₁ M r μ δ₂ h m : ℝ}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ,
      ‖(discretizedBlockOp (srAtoms φ τ) x).comp
        (discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ,
      ‖(discretizedBlockOp (srAtoms φ τ) x).comp
          (discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ +
        ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hf₀_deriv : ∀ i ∈ I,
      |deriv (dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b))) (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b))) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b)) x < 1 - μ)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hM_pos : 0 < M) (hμ_pos : 0 < μ) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hε₁_nonneg : 0 ≤ ε₁) (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2)
    (hm : 0 < m) (hab : ∀ i : I, m ≤ Real.sqrt (a i.1 ^ 2 + b i.1 ^ 2)) :
    ∃ lam0 > 0, ∃ C ≥ 0, ∀ lam, 0 < lam → lam ≤ lam0 →
      ∃ q : (ι → ℝ) × (ι → ℝ),
        IsSRLassoMinimizer φ xGrid τ lam
          (groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b)) q.1 q.2 ∧
        (∀ q' : (ι → ℝ) × (ι → ℝ),
          IsSRLassoMinimizer φ xGrid τ lam
            (groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b)) q'.1 q'.2 →
          q' = q) ∧
        groupSupport (srPack q.1 q.2) = I ∧
        ‖WithLp.toLp 2 (q.1 - a)‖ + ‖WithLp.toLp 2 (q.2 - b)‖ ≤ C * lam := by
  obtain ⟨r_bar, hr_pos, C, hC_pos, g, _, hg_stab⟩ :=
    thm_nondegen_srLasso hφ hψ xGrid hSupp hN hIC hB₀_pos hB₁_pos hB₂_pos
      hB₀ hB₁ hB₂ hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos hδ₂_pos hδ₂_lt hε₁_nonneg hh_gt
      hm hab
  set cBar : ℝ := 4 * C *
    ‖(groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I).moorePenrose
      (groupOpRestrict_isClosed_range (discretizedGamma (srAtoms φ τ) xGrid) I)‖ / m
  set R : ℝ := discretizedRadius
    ‖preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I (srPack a b)‖
    B₀ B₁ B₂ ε₁ M μ δ₂ h
  have hcBar_nonneg : 0 ≤ cBar := by positivity
  have hR_pos : 0 < R :=
    discretizedRadius_pos (norm_nonneg _) hB₀_pos hB₁_pos hB₂_pos hM_pos hμ_pos hδ₂_pos hδ₂_lt
      hh_gt
  set lam0 : ℝ := min (r_bar / 2) (R / (2 * (cBar + 1)))
  have hlam0_pos : 0 < lam0 := lt_min (by positivity) (by positivity)
  refine ⟨lam0, hlam0_pos, 4 * C, by positivity, fun lam hlam_pos hlam_le ↦ ?_⟩
  have hmem : (lam, (0 : H)) ∈ discretizedStabilityRegion r_bar cBar R := by
    refine mem_discretizedStabilityRegion.mpr ⟨mem_kktBox.mpr ⟨hlam_pos, ?_, by simpa using hr_pos⟩,
      by simpa using le_of_lt hlam_pos, ?_⟩
    · have h1 : lam0 ≤ r_bar / 2 := min_le_left _ _
      linarith
    · rw [norm_zero, zero_div, zero_add]
      have h2 : lam ≤ R / (2 * (cBar + 1)) := le_trans hlam_le (min_le_right _ _)
      have h3 : cBar * lam ≤ cBar * (R / (2 * (cBar + 1))) :=
        mul_le_mul_of_nonneg_left h2 hcBar_nonneg
      have h4 : cBar * (R / (2 * (cBar + 1))) < R := by
        have hden : 0 < 2 * (cBar + 1) := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith
      exact lt_of_le_of_lt h3 h4
  obtain ⟨hmin_sr, huniq_sr, hsupp_sr, _, herr2, _⟩ := hg_stab (lam, (0 : H)) hmem
  rw [add_zero] at hmin_sr
  refine ⟨(srUnpackA (extendByZero I (g (lam, (0 : H)))),
      srUnpackB (extendByZero I (g (lam, (0 : H))))),
    hmin_sr, fun q' hq' ↦ ?_, hsupp_sr, herr2⟩
  have hq'_min : IsSRLassoMinimizer φ xGrid τ lam
      (groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a b) + (0 : H)) q'.1 q'.2 := by
    simpa only [add_zero] using hq'
  obtain ⟨ha', hb'⟩ := huniq_sr q'.1 q'.2 hq'_min
  exact Prod.ext ha' hb'

/-- **Remark 2** (`sections/sparsitency-discretized.tex`): in the 1D SR-Lasso setting with
`τ ≠ 0`, if `p₀` interpolates the blockwise sign of `zStar` on `I`, the off-the-grid shift
vanishes on `I` (`zStar i 1 = 0`), and `φ'(x_i) ≠ 0`, then the continuous dual certificate
satisfies `f_0'(x_i) = 0` for every `i ∈ I`. -/
theorem deriv_dualCertificateFn_zero_on_grid {φ : ℝ → H} {τ : ℝ}
    (hγ : ∀ k : Fin 2, ContDiff ℝ 2 (srAtoms φ τ k)) (hτ : τ ≠ 0)
    (xGrid : ι → ℝ) {I : Finset ι} {zStar : GroupSpace (fun _ : ι ↦ 2)} {p₀ : H}
    (hp₀ : ∀ i (hi : i ∈ I),
      (discretizedBlockOp (srAtoms φ τ) (xGrid i)).adjoint p₀ =
        groupSignOn (restrictToSupport I zStar) ⟨i, hi⟩)
    (hzStar_shift : ∀ i ∈ I, zStar i 1 = 0)
    (hderiv_ne : ∀ i ∈ I, deriv φ (xGrid i) ≠ 0) :
    ∀ i ∈ I, deriv (dualCertificateFn (srAtoms φ τ) p₀) (xGrid i) = 0 := by
  intro i hi
  rw [deriv_dualCertificateFn hγ p₀ (xGrid i), PiLp.inner_apply, Fin.sum_univ_two]
  have h1_zero : (discretizedBlockOp (srAtoms φ τ) (xGrid i)).adjoint p₀ 1 = 0 := by
    rw [hp₀ i hi, groupSignOn_apply, restrictToSupport_apply, PiLp.smul_apply, smul_eq_mul,
      hzStar_shift i hi, mul_zero]
  have hinner_deriv : ⟪deriv φ (xGrid i), p₀⟫ = 0 := by
    have h1_eval : (discretizedBlockOp (srAtoms φ τ) (xGrid i)).adjoint p₀ 1 =
        τ * (‖deriv φ (xGrid i)‖)⁻¹ * ⟪deriv φ (xGrid i), p₀⟫ := by
      rw [discretizedBlockOp_adjoint_apply, srAtoms_one, normalizedDeriv_def,
        inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, mul_assoc]
    rw [h1_eval] at h1_zero
    have hcoeff_ne : τ * (‖deriv φ (xGrid i)‖)⁻¹ ≠ 0 :=
      mul_ne_zero hτ (inv_ne_zero (norm_ne_zero_iff.mpr (hderiv_ne i hi)))
    exact (mul_eq_zero.mp h1_zero).resolve_left hcoeff_ne
  have h0_eq : srAtoms φ τ 0 = φ := funext (srAtoms_zero φ τ)
  have hd0_zero : (discretizedBlockDerivOp (srAtoms φ τ) 1 (xGrid i)).adjoint p₀ 0 = 0 := by
    rw [discretizedBlockDerivOp_adjoint_apply, iteratedDeriv_one, h0_eq]
    exact hinner_deriv
  simp [h1_zero, hd0_zero]

/-- Corollary of **Remark 2** specialized to the minimal-norm precertificate `p_0` under `(IC)`:
when the off-the-grid shift vanishes on `I` (`zStar i 1 = 0`) and `φ'(x_i) ≠ 0`, `f_0'(x_i) = 0`
for all `i ∈ I`. -/
theorem deriv_dualCertificateFn_preCertificate_zero_on_grid {φ : ℝ → H} {τ : ℝ}
    (hγ : ∀ k : Fin 2, ContDiff ℝ 2 (srAtoms φ τ k)) (hτ : τ ≠ 0)
    (xGrid : ι → ℝ) {I : Finset ι} {zStar : GroupSpace (fun _ : ι ↦ 2)}
    (hIC : SatisfiesIC (discretizedGamma (srAtoms φ τ) xGrid) I zStar)
    (hzStar_shift : ∀ i ∈ I, zStar i 1 = 0)
    (hderiv_ne : ∀ i ∈ I, deriv φ (xGrid i) ≠ 0) :
    ∀ i ∈ I,
      deriv (dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I zStar)) (xGrid i) = 0 := by
  refine deriv_dualCertificateFn_zero_on_grid hγ hτ xGrid (fun i hi ↦ ?_) hzStar_shift hderiv_ne
  have h1 := ((satisfiesIC_iff (discretizedGamma (srAtoms φ τ) xGrid) I zStar).mp hIC).1 i hi
  simpa only [discretizedGamma_apply, groupSignOn_restrictToSupport, restrictToSupport_apply]
    using h1

end SRLassoSpecialization

end

end Papers.arxiv_2311_09928
