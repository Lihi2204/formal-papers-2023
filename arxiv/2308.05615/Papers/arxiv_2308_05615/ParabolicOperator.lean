module

public import Papers.arxiv_2308_05615.ComparisonTheorem
public import Papers.arxiv_2308_05615.ParabolicSpaces

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.Normed.Operator.Resolvent.Perturbation
import TauCeti.LinearAlgebra.LinearPMap.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Section 5 Parabolic Spatial Operators, Sectoriality, and Commutators

Formalizes the spatial differential and jump operators of Section 5 (`revision.tex:480-519`) of
Bivziuk–Dashkovskiy–Slynko (`arXiv:2308.05615`):
- Spatial operators `parabolicRealOp`, `parabolicComplexOp`, and `parabolicJumpComplexOp`, plus
  conjugation symmetry `parabolicComplexOp_conjL2`.
- Pazy sectoriality `isPazySectorial_parabolicComplexOp` (`a = 4 * matL2Norm A_mat + 1`,
  `φ = 3π/4`, `K = 4`).
- Exact matrix identification `nestedCommutator_parabolicComplexOp`, `\eqref{ComIneq}`
  (`hasNestedCommutatorBound_parabolicComplexOp`), `\eqref{convergence}`
  (`comparisonConvergenceCond_parabolicComplexOp`), and the Hadamard jump representation
  `hadamardSeriesOp_parabolicComplexOp_apply`.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal InnerProductSpace Matrix Real

/-! ### 1. Parabolic Operators and Conjugation Symmetry -/

section ParabolicOperators

/-- Real spatial operator `A_real = μ² Δ_n + M_A` on `ParabolicL2Space n ℓ`. -/
def parabolicRealOp {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    ParabolicL2Space n ℓ →ₗ.[ℝ] ParabolicL2Space n ℓ :=
  ((matLpOp ℓ A_mat : ParabolicL2Space n ℓ →ₗ[ℝ] ParabolicL2Space n ℓ)) +ᵥ
    ((μ ^ 2) • vecDirichletLaplacianL2 n ℓ)

/-- Complexified spatial operator `A = (μ² Δ_n + M_A)_ℂ` on `ParabolicComplexL2 n ℓ`. -/
def parabolicComplexOp {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    ParabolicComplexL2 n ℓ →ₗ.[ℂ] ParabolicComplexL2 n ℓ :=
  (parabolicRealOp A_mat ℓ μ).complexifyL2

/-- Complexified bounded jump operator `B = (M_B)_ℂ` on `⊤` in `ParabolicComplexL2 n ℓ`. -/
def parabolicJumpComplexOp {n : ℕ} (B_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ : ℝ) :
    ParabolicComplexL2 n ℓ →ₗ.[ℂ] ParabolicComplexL2 n ℓ :=
  (matComplexLpOp ℓ B_mat).toLinearMap.toPMap ⊤

lemma parabolicRealOp_def {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    parabolicRealOp A_mat ℓ μ =
      ((matLpOp ℓ A_mat : ParabolicL2Space n ℓ →ₗ[ℝ] ParabolicL2Space n ℓ)) +ᵥ
        ((μ ^ 2) • vecDirichletLaplacianL2 n ℓ) := by rfl

lemma parabolicComplexOp_def {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    parabolicComplexOp A_mat ℓ μ = (parabolicRealOp A_mat ℓ μ).complexifyL2 := by rfl

lemma parabolicJumpComplexOp_def {n : ℕ} (B_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ : ℝ) :
    parabolicJumpComplexOp B_mat ℓ = (matComplexLpOp ℓ B_mat).toLinearMap.toPMap ⊤ := by rfl

lemma parabolicRealOp_domain {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    (parabolicRealOp A_mat ℓ μ).domain = (vecDirichletLaplacianL2 n ℓ).domain := by
  rfl

lemma parabolicComplexOp_domain {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    (parabolicComplexOp A_mat ℓ μ).domain = (vecDirichletLaplacianL2 n ℓ).domain.complexifyL2 := by
  rw [parabolicComplexOp_def, LinearPMap.complexifyL2_domain, parabolicRealOp_domain]

lemma parabolicComplexOp_eq_vadd {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    parabolicComplexOp A_mat ℓ μ =
      (matComplexLpOp ℓ A_mat : ParabolicComplexL2 n ℓ →ₗ[ℂ] ParabolicComplexL2 n ℓ) +ᵥ
        (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2) := by
  have hdom : (parabolicComplexOp A_mat ℓ μ).domain =
      ((matComplexLpOp ℓ A_mat : ParabolicComplexL2 n ℓ →ₗ[ℂ] ParabolicComplexL2 n ℓ) +ᵥ
        (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2)).domain := by
    rw [parabolicComplexOp_domain]
    change (vecDirichletLaplacianL2 n ℓ).domain.complexifyL2 =
      (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2).domain
    rw [LinearPMap.complexifyL2_domain]
    rfl
  refine LinearPMap.ext hdom fun z hz1 hz2 ↦ ?_
  have hz1_c : z ∈ (parabolicRealOp A_mat ℓ μ).complexifyL2.domain :=
    (parabolicComplexOp_def A_mat ℓ μ) ▸ hz1
  have hz1' := (LinearPMap.mem_complexifyL2_domain _ _).mp hz1_c
  have hz2_c : z ∈ (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2).domain := hz2
  have hz2' := (LinearPMap.mem_complexifyL2_domain _ _).mp hz2_c
  rw [LinearPMap.congr_fun (parabolicComplexOp_def A_mat ℓ μ) hz1 hz1_c, LinearPMap.vadd_apply]
  apply WithLp.ofLp_injective
  apply Complexification.ext
  · rw [LinearPMap.complexifyL2_apply_re]
    dsimp only
    conv_rhs =>
      rw [WithLp.ofLp_add, ← Complexification.reCLM_apply, map_add,
        Complexification.reCLM_apply, Complexification.reCLM_apply,
        LinearPMap.complexifyL2_apply_re, matComplexLpOp_def, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]
      dsimp only
    rw [LinearPMap.congr_fun (parabolicRealOp_def A_mat ℓ μ) hz1'.1 hz2'.1,
      LinearPMap.vadd_apply]
    rfl
  · rw [LinearPMap.complexifyL2_apply_im]
    dsimp only
    conv_rhs =>
      rw [WithLp.ofLp_add, ← Complexification.imCLM_apply, map_add,
        Complexification.imCLM_apply, Complexification.imCLM_apply,
        LinearPMap.complexifyL2_apply_im, matComplexLpOp_def, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]
      dsimp only
    rw [LinearPMap.congr_fun (parabolicRealOp_def A_mat ℓ μ) hz1'.2 hz2'.2,
      LinearPMap.vadd_apply]
    rfl

lemma parabolicComplexOp_conjL2 {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ)
    {z : ParabolicComplexL2 n ℓ} (hz : z ∈ (parabolicComplexOp A_mat ℓ μ).domain) :
    conjL2 n ℓ z ∈ (parabolicComplexOp A_mat ℓ μ).domain ∧
      parabolicComplexOp A_mat ℓ μ ⟨conjL2 n ℓ z, by
        rw [parabolicComplexOp_def, LinearPMap.mem_complexifyL2_domain, conjL2_apply_re,
          conjL2_apply_im]
        have hz' := (LinearPMap.mem_complexifyL2_domain _ _).mp
          ((parabolicComplexOp_def A_mat ℓ μ) ▸ hz)
        exact ⟨hz'.1, (parabolicRealOp A_mat ℓ μ).domain.neg_mem hz'.2⟩⟩ =
        conjL2 n ℓ (parabolicComplexOp A_mat ℓ μ ⟨z, hz⟩) := by
  have hz_c : z ∈ (parabolicRealOp A_mat ℓ μ).complexifyL2.domain :=
    (parabolicComplexOp_def A_mat ℓ μ) ▸ hz
  have hz' := (LinearPMap.mem_complexifyL2_domain _ _).mp hz_c
  have hconj_c : conjL2 n ℓ z ∈ (parabolicRealOp A_mat ℓ μ).complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain, conjL2_apply_re, conjL2_apply_im]
    exact ⟨hz'.1, (parabolicRealOp A_mat ℓ μ).domain.neg_mem hz'.2⟩
  have hconj_dom : conjL2 n ℓ z ∈ (parabolicComplexOp A_mat ℓ μ).domain :=
    (parabolicComplexOp_def A_mat ℓ μ).symm ▸ hconj_c
  refine ⟨hconj_dom, ?_⟩
  apply WithLp.ofLp_injective
  apply Complexification.ext
  · rw [LinearPMap.congr_fun (parabolicComplexOp_def A_mat ℓ μ) _ hconj_c,
      LinearPMap.congr_fun (parabolicComplexOp_def A_mat ℓ μ) hz hz_c,
      conjL2_apply_re, LinearPMap.complexifyL2_apply_re, LinearPMap.complexifyL2_apply_re]
    dsimp only
    exact congrArg (parabolicRealOp A_mat ℓ μ) (Subtype.ext (conjL2_apply_re n ℓ z))
  · rw [LinearPMap.congr_fun (parabolicComplexOp_def A_mat ℓ μ) _ hconj_c,
      LinearPMap.congr_fun (parabolicComplexOp_def A_mat ℓ μ) hz hz_c,
      conjL2_apply_im, LinearPMap.complexifyL2_apply_im, LinearPMap.complexifyL2_apply_im]
    dsimp only
    have hneg : (⟨(conjL2 n ℓ z).ofLp.im, ((LinearPMap.mem_complexifyL2_domain
        (parabolicRealOp A_mat ℓ μ) _).mp hconj_c).2⟩ :
        (parabolicRealOp A_mat ℓ μ).domain) = -⟨z.ofLp.im, hz'.2⟩ :=
      Subtype.ext (conjL2_apply_im n ℓ z)
    rw [hneg, (parabolicRealOp A_mat ℓ μ).map_neg]

end ParabolicOperators

/-! ### 2. Pazy Sectoriality of `parabolicComplexOp` -/

section ParabolicSectoriality

private lemma mem_pazySector_zero_three_pi_div_four_iff {z : ℂ} :
    z ∈ pazySector 0 (3 * Real.pi / 4) ↔ -|z.im| < z.re := by
  rw [mem_pazySector_iff, Complex.ofReal_zero, sub_zero]
  constructor
  · rintro ⟨hz0, harg⟩
    have hcos_gt : -(Real.sqrt 2 / 2) < Real.cos z.arg := by
      have hlt := Real.strictAntiOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four] at hlt
      rwa [Real.cos_abs] at hlt
    rw [Complex.cos_arg hz0] at hcos_gt
    have hre : -(Real.sqrt 2 / 2) * ‖z‖ < z.re :=
      (lt_div_iff₀ (norm_pos_iff.mpr hz0)).mp hcos_gt
    rcases le_or_gt 0 z.re with h0 | h0
    · by_cases hre0 : z.re = 0
      · have him0 : z.im ≠ 0 := fun h ↦ hz0 (Complex.ext hre0 h)
        linarith [abs_pos.mpr him0]
      · exact (neg_nonpos.mpr (abs_nonneg z.im)).trans_lt (lt_of_le_of_ne h0 (Ne.symm hre0))
    · have h1 : -z.re < (Real.sqrt 2 / 2) * ‖z‖ := by linarith
      have hsq : (-z.re) ^ 2 < ((Real.sqrt 2 / 2) * ‖z‖) ^ 2 :=
        sq_lt_sq₀ (by linarith) (by positivity) |>.mpr h1
      have h2 : ((Real.sqrt 2 / 2) * ‖z‖) ^ 2 = (z.re ^ 2 + z.im ^ 2) / 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        ring
      rw [neg_sq, h2] at hsq
      have hlt_sq : (-z.re) ^ 2 < |z.im| ^ 2 := by rw [sq_abs, neg_sq]; linarith
      have habs : -z.re < |z.im| := (sq_lt_sq₀ (by linarith) (abs_nonneg _)).mp hlt_sq
      linarith
  · intro hlt
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hlt
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hre_gt : -(Real.sqrt 2 / 2) * ‖z‖ < z.re := by
      rcases le_or_gt 0 z.re with h0 | h0
      · have hpos : 0 < (Real.sqrt 2 / 2) * ‖z‖ :=
          mul_pos (div_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_two) hnorm_pos
        linarith
      · have h1 : (-z.re) ^ 2 < |z.im| ^ 2 :=
          sq_lt_sq₀ (by linarith) (abs_nonneg _) |>.mpr (by linarith)
        rw [neg_sq, sq_abs] at h1
        have h2 : (-z.re) ^ 2 < ((Real.sqrt 2 / 2) * ‖z‖) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, neg_sq]
          linarith
        have h3 := (sq_lt_sq₀ (by linarith) (by positivity)).mp h2
        linarith
    have hcos_gt : Real.cos (3 * Real.pi / 4) < Real.cos |z.arg| := by
      rw [Real.cos_abs, Complex.cos_arg hz0, show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by
        ring, Real.cos_pi_sub, Real.cos_pi_div_four, lt_div_iff₀ hnorm_pos]
      exact hre_gt
    refine ⟨hz0, ?_⟩
    by_contra! hle
    exact not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hle) hcos_gt

private lemma pazySector_three_pi_div_four_add_of_nonneg {a : ℝ} (ha : 0 ≤ a) {lam : ℂ}
    (hlam : lam ∈ pazySector a (3 * Real.pi / 4)) :
    lam ∈ pazySector 0 (3 * Real.pi / 4) ∧
      ‖lam - (a : ℂ)‖ ≤ Real.sqrt 2 * ‖lam‖ ∧ a ≤ Real.sqrt 2 * ‖lam‖ := by
  have hw : lam - (a : ℂ) ∈ pazySector 0 (3 * Real.pi / 4) := by
    rw [mem_pazySector_iff, Complex.ofReal_zero, sub_zero]
    rw [mem_pazySector_iff] at hlam
    exact ⟨sub_ne_zero.mpr hlam.1, hlam.2⟩
  set w : ℂ := lam - (a : ℂ)
  have hre_w : -|w.im| < w.re := mem_pazySector_zero_three_pi_div_four_iff.mp hw
  have hlam_eq : lam = w + (a : ℂ) := by ring
  have him_sq : w.re < 0 → w.re ^ 2 < w.im ^ 2 := fun hw0 ↦ by
    have h1 : (-w.re) ^ 2 < |w.im| ^ 2 :=
      sq_lt_sq₀ (by linarith) (abs_nonneg _) |>.mpr (by linarith)
    rwa [neg_sq, sq_abs] at h1
  have hlam_sec : lam ∈ pazySector 0 (3 * Real.pi / 4) := by
    rw [mem_pazySector_zero_three_pi_div_four_iff, hlam_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    linarith
  have hnorm_w_sq : ‖w‖ ^ 2 ≤ 2 * ‖lam‖ ^ 2 := by
    rw [hlam_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
      ← sq]
    rcases le_or_gt 0 w.re with h0 | h0
    · nlinarith [sq_nonneg w.re, sq_nonneg w.im, sq_nonneg a]
    · have h2 : w.re ^ 2 < w.im ^ 2 := him_sq h0
      nlinarith [sq_nonneg (w.re + a)]
  have ha_sq : a ^ 2 ≤ 2 * ‖lam‖ ^ 2 := by
    rw [hlam_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
      ← sq]
    rcases le_or_gt 0 w.re with h0 | h0
    · nlinarith [sq_nonneg w.re, sq_nonneg w.im, sq_nonneg a]
    · have h2 : w.re ^ 2 < w.im ^ 2 := him_sq h0
      nlinarith [sq_nonneg (2 * w.re + a)]
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine ⟨hlam_sec, ?_, ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [mul_pow, hsqrt2]; exact hnorm_w_sq)
  · exact (sq_le_sq₀ ha (by positivity)).mp (by
      rw [mul_pow, hsqrt2]; exact ha_sq)

/-- The scaled complexified Dirichlet Laplacian `L = (μ² Δ_n)_ℂ` is Pazy sectorial of parameters
`(a = 0, φ = 3π/4, K = √2)` for any `μ > 0`. -/
lemma isPazySectorial_parabolicDiffusion {n : ℕ} {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) :
    IsPazySectorial (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2)
      0 (3 * Real.pi / 4) (Real.sqrt 2) := by
  let L₀ : ParabolicL2Space n ℓ →ₗ.[ℝ] ParabolicL2Space n ℓ :=
    (μ ^ 2) • vecDirichletLaplacianL2 n ℓ
  let L := L₀.complexifyL2
  have hL₀_sa : IsSelfAdjoint L₀ := by
    rw [LinearPMap.isSelfAdjoint_def, LinearPMap.adjoint_smul _ (pow_pos hμ 2).ne']
    have hsa := isSelfAdjoint_vecDirichletLaplacianL2 n ℓ
    rw [LinearPMap.isSelfAdjoint_def] at hsa
    simp [L₀, hsa]
  have hL_sa : IsSelfAdjoint L := (LinearPMap.isSelfAdjoint_complexifyL2_iff L₀).mpr hL₀_sa
  have hL_dense : Dense (L.domain : Set (ParabolicComplexL2 n ℓ)) :=
    (LinearPMap.dense_domain_complexifyL2_iff L₀).mpr (dense_vecDirichletLaplacianL2_domain n ℓ)
  have hL_closed : L.IsClosed := hL_sa.isClosed
  have hbound : ∀ lam ∈ pazySector 0 (3 * Real.pi / 4), ∀ z : L.domain,
      (‖lam‖ / Real.sqrt 2) * ‖(z : ParabolicComplexL2 n ℓ)‖ ≤ ‖lam • (z : _) - L z‖ := by
    intro lam hlam z
    have hre_lam : -|lam.im| < lam.re := mem_pazySector_zero_three_pi_div_four_iff.mp hlam
    let zr : (vecDirichletLaplacianL2 n ℓ).domain :=
      ⟨z.1.ofLp.re, ((LinearPMap.mem_complexifyL2_domain L₀ z.1).mp z.2).1⟩
    let zi : (vecDirichletLaplacianL2 n ℓ).domain :=
      ⟨z.1.ofLp.im, ((LinearPMap.mem_complexifyL2_domain L₀ z.1).mp z.2).2⟩
    have hLz_re : (⟪L z, (z : ParabolicComplexL2 n ℓ)⟫_ℂ).re ≤ 0 := by
      rw [WithLp.complexification_re_inner, LinearPMap.complexifyL2_apply_re,
        LinearPMap.complexifyL2_apply_im]
      have h1 : ⟪L₀ ⟨z.1.ofLp.re, ((L₀.mem_complexifyL2_domain z.1).mp z.2).1⟩, z.1.ofLp.re⟫_ℝ =
          μ ^ 2 * ⟪vecDirichletLaplacianL2 n ℓ zr, (zr : ParabolicL2Space n ℓ)⟫_ℝ := by
        change ⟪μ ^ 2 • vecDirichletLaplacianL2 n ℓ zr, _⟫_ℝ = _
        rw [real_inner_smul_left]
      have h2 : ⟪L₀ ⟨z.1.ofLp.im, ((L₀.mem_complexifyL2_domain z.1).mp z.2).2⟩, z.1.ofLp.im⟫_ℝ =
          μ ^ 2 * ⟪vecDirichletLaplacianL2 n ℓ zi, (zi : ParabolicL2Space n ℓ)⟫_ℝ := by
        change ⟪μ ^ 2 • vecDirichletLaplacianL2 n ℓ zi, _⟫_ℝ = _
        rw [real_inner_smul_left]
      have hp1 := poincare_vecDirichletLaplacianL2 hℓ zr
      have hp2 := poincare_vecDirichletLaplacianL2 hℓ zi
      have hle1 : ⟪vecDirichletLaplacianL2 n ℓ zr, (zr : ParabolicL2Space n ℓ)⟫_ℝ ≤ 0 := by
        linarith [mul_nonneg (sq_nonneg (Real.pi / ℓ)) (sq_nonneg ‖(zr : ParabolicL2Space n ℓ)‖)]
      have hle2 : ⟪vecDirichletLaplacianL2 n ℓ zi, (zi : ParabolicL2Space n ℓ)⟫_ℝ ≤ 0 := by
        linarith [mul_nonneg (sq_nonneg (Real.pi / ℓ)) (sq_nonneg ‖(zi : ParabolicL2Space n ℓ)‖)]
      rw [h1, h2]
      nlinarith [sq_nonneg μ]
    have him_Lz : (⟪L z, (z : ParabolicComplexL2 n ℓ)⟫_ℂ).im = 0 := by
      have h0 : RCLike.im ⟪(z : ParabolicComplexL2 n ℓ), L z⟫_ℂ = 0 :=
        hL_sa.isFormalAdjoint.im_inner_self_apply z
      rw [RCLike.im_eq_complex_im] at h0
      have hconj : ⟪L z, (z : ParabolicComplexL2 n ℓ)⟫_ℂ =
          starRingEnd ℂ ⟪(z : ParabolicComplexL2 n ℓ), L z⟫_ℂ := (inner_conj_symm _ _).symm
      rw [hconj, Complex.conj_im, neg_eq_zero]
      exact h0
    let s : ℝ := -(⟪L z, (z : ParabolicComplexL2 n ℓ)⟫_ℂ).re
    have hs0 : 0 ≤ s := neg_nonneg.mpr hLz_re
    have hinner : ‖⟪lam • (z : ParabolicComplexL2 n ℓ) - L z, (z : ParabolicComplexL2 n ℓ)⟫_ℂ‖ ^ 2 ≥
        (‖lam‖ ^ 2 / 2) * (‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 := by
      have hzz : ⟪(z : ParabolicComplexL2 n ℓ), (z : ParabolicComplexL2 n ℓ)⟫_ℂ =
          ((‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [Complex.ofReal_pow]
      rw [inner_sub_left, inner_smul_left, hzz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre_s : (⟪L z, (z : ParabolicComplexL2 n ℓ)⟫_ℂ).re = -s := by simp [s]
      have hsub_re : ((starRingEnd ℂ) lam * ((‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 : ℝ) : ℂ) -
          ⟪L z, (z : ParabolicComplexL2 n ℓ)⟫_ℂ).re =
          lam.re * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 + s := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, hre_s]
        ring
      have hsub_im : ((starRingEnd ℂ) lam * ((‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 : ℝ) : ℂ) -
          ⟪L z, (z : ParabolicComplexL2 n ℓ)⟫_ℂ).im =
          -lam.im * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 := by
        simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, him_Lz]
        ring
      rw [hsub_re, hsub_im, ← sq, ← sq]
      have hnorm_lam : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rcases le_or_gt 0 lam.re with hre0 | hre0
      · have hre_ge : (lam.re * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 + s) ^ 2 ≥
            (lam.re * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 := by
          nlinarith [mul_nonneg hre0 (sq_nonneg ‖(z : ParabolicComplexL2 n ℓ)‖)]
        have hsum : (lam.re * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 + s) ^ 2 +
            (-lam.im * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 ≥
            ‖lam‖ ^ 2 * (‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 := by
          calc (lam.re * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 + s) ^ 2 +
                (-lam.im * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2
              ≥ (lam.re * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 +
                  (-lam.im * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 := by linarith
            _ = (lam.re ^ 2 + lam.im ^ 2) * (‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 := by ring
            _ = ‖lam‖ ^ 2 * (‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 := by rw [hnorm_lam]
        nlinarith [sq_nonneg (‖lam‖ * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2)]
      · have hre_sq : lam.re ^ 2 < lam.im ^ 2 := by
          have h1 : (-lam.re) ^ 2 < |lam.im| ^ 2 :=
            (sq_lt_sq₀ (by linarith) (abs_nonneg _)).mpr (by linarith)
          rwa [neg_sq, sq_abs] at h1
        have him_ge : ‖lam‖ ^ 2 / 2 ≤ lam.im ^ 2 := by rw [hnorm_lam]; linarith
        calc (lam.re * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 + s) ^ 2 +
              (-lam.im * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2
            ≥ (-lam.im * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 :=
              le_add_of_nonneg_left (sq_nonneg _)
          _ = lam.im ^ 2 * (‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 := by ring
          _ ≥ (‖lam‖ ^ 2 / 2) * (‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_right him_ge (sq_nonneg _)
    by_cases hz0 : (z : ParabolicComplexL2 n ℓ) = 0
    · simp [hz0]
    · have hzn_pos : 0 < ‖(z : ParabolicComplexL2 n ℓ)‖ := norm_pos_iff.mpr hz0
      have hcs : ‖⟪lam • (z : ParabolicComplexL2 n ℓ) - L z,
          (z : ParabolicComplexL2 n ℓ)⟫_ℂ‖ ^ 2 ≤
          ‖lam • (z : ParabolicComplexL2 n ℓ) - L z‖ ^ 2 * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      have hsq : ((‖lam‖ / Real.sqrt 2) * ‖(z : ParabolicComplexL2 n ℓ)‖) ^ 2 ≤
          ‖lam • (z : ParabolicComplexL2 n ℓ) - L z‖ ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]
        have h4 : (‖lam‖ ^ 2 / 2 * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) *
            ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 ≤
            ‖lam • (z : ParabolicComplexL2 n ℓ) - L z‖ ^ 2 *
              ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 := by
          linarith [hinner.trans hcs, show (‖lam‖ ^ 2 / 2 * ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) *
            ‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2 =
            (‖lam‖ ^ 2 / 2) * (‖(z : ParabolicComplexL2 n ℓ)‖ ^ 2) ^ 2 by ring]
        exact le_of_mul_le_mul_right h4 (sq_pos_of_pos hzn_pos)
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  rw [isPazySectorial_iff]
  refine ⟨hL_closed, hL_dense, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    Real.sqrt_pos.mpr zero_lt_two, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hc_pos : 0 < ‖lam‖ / Real.sqrt 2 :=
      div_pos (norm_pos_iff.mpr (mem_pazySector_iff.mp hlam).1) (Real.sqrt_pos.mpr zero_lt_two)
    exact hL_sa.mem_resolventSet_of_norm_le hc_pos (hbound lam hlam)
  · have hc_pos : 0 < ‖lam‖ / Real.sqrt 2 :=
      div_pos (norm_pos_iff.mpr (mem_pazySector_iff.mp hlam).1) (Real.sqrt_pos.mpr zero_lt_two)
    rw [Complex.ofReal_zero, sub_zero, ← inv_div]
    exact hL_sa.norm_resolvent_le_of_norm_le hc_pos (hbound lam hlam)

private lemma isClosed_vadd_of_isClosed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {L : X →ₗ.[ℂ] X} (hL : L.IsClosed) :
    ((T : X →ₗ[ℂ] X) +ᵥ L).IsClosed := by
  let shift : X × X → X × X := fun p ↦ (p.1, p.2 - T p.1)
  have hpre : (((T : X →ₗ[ℂ] X) +ᵥ L).graph : Set (X × X)) = shift ⁻¹' (L.graph : Set (X × X)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff, shift]
    constructor
    · rintro ⟨w, hw1, hw2⟩
      refine ⟨w, hw1, ?_⟩
      rw [← hw2, LinearPMap.vadd_apply, hw1, ContinuousLinearMap.coe_coe]
      abel
    · rintro ⟨w, hw1, hw2⟩
      refine ⟨w, hw1, ?_⟩
      rw [LinearPMap.vadd_apply, hw1, hw2, ContinuousLinearMap.coe_coe]
      abel
  rw [LinearPMap.IsClosed, hpre]
  exact hL.preimage (continuous_fst.prodMk (continuous_snd.sub (T.continuous.comp continuous_fst)))

/-- The perturbed spatial operator `parabolicComplexOp A_mat ℓ μ` is Pazy sectorial with
parameters `a = 4 * matL2Norm A_mat + 1`, `φ = 3π/4`, `K = 4`. -/
theorem isPazySectorial_parabolicComplexOp {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) :
    IsPazySectorial (parabolicComplexOp A_mat ℓ μ)
      (4 * matL2Norm A_mat + 1) (3 * Real.pi / 4) 4 := by
  let L := ((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2
  have hL := isPazySectorial_parabolicDiffusion (n := n) hℓ hμ
  let a : ℝ := 4 * matL2Norm A_mat + 1
  have ha0 : 0 ≤ a := by linarith [matL2Norm_nonneg A_mat]
  have ha_pos : 0 < a := by linarith [matL2Norm_nonneg A_mat]
  let B := matComplexLpOp ℓ A_mat
  have hB_le : ‖B‖ ≤ matL2Norm A_mat := norm_matComplexLpOp_le ℓ A_mat
  rw [parabolicComplexOp_eq_vadd, isPazySectorial_iff]
  refine ⟨isClosed_vadd_of_isClosed B hL.isClosed, by simpa using hL.dense_domain,
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], by norm_num, fun lam hlam ↦ ?_,
    fun lam hlam ↦ ?_⟩
  · obtain ⟨hlam0, _, ha_bd⟩ := pazySector_three_pi_div_four_add_of_nonneg ha0 hlam
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr (mem_pazySector_iff.mp hlam0).1
    have hr := hL.norm_resolvent_le hlam0
    rw [Complex.ofReal_zero, sub_zero] at hr
    have hBr : ‖B‖ * (Real.sqrt 2 / ‖lam‖) < 1 := by
      have h1 : Real.sqrt 2 / ‖lam‖ ≤ 2 / a := by
        rw [div_le_div_iff₀ hlam_pos ha_pos]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        nlinarith [Real.sqrt_pos.mpr zero_lt_two]
      have h2 : matL2Norm A_mat * (2 / a) < 1 := by
        rw [mul_div_assoc', div_lt_one ha_pos]; dsimp only [a]; linarith [matL2Norm_nonneg A_mat]
      exact (mul_le_mul hB_le h1 (by positivity) (matL2Norm_nonneg _)).trans_lt h2
    exact B.mem_resolventSet_vadd (hL.pazySector_subset hlam0) hr hBr
  · obtain ⟨hlam0, hw_bd, ha_bd⟩ := pazySector_three_pi_div_four_add_of_nonneg ha0 hlam
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr (mem_pazySector_iff.mp hlam0).1
    have hw_pos : 0 < ‖lam - (a : ℂ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (mem_pazySector_iff.mp hlam).1)
    have hr := hL.norm_resolvent_le hlam0
    rw [Complex.ofReal_zero, sub_zero] at hr
    have h1 : Real.sqrt 2 / ‖lam‖ ≤ 2 / a := by
      rw [div_le_div_iff₀ hlam_pos ha_pos]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    have hBr_half : ‖B‖ * (Real.sqrt 2 / ‖lam‖) ≤ 1 / 2 := by
      have h2 : matL2Norm A_mat * (2 / a) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ ha_pos]; dsimp only [a]; linarith [matL2Norm_nonneg A_mat]
      exact (mul_le_mul hB_le h1 (by positivity) (matL2Norm_nonneg _)).trans h2
    have hv := B.norm_resolvent_vadd_le (hL.pazySector_subset hlam0) hr (by linarith)
    have hv2 : (Real.sqrt 2 / ‖lam‖) / (1 - ‖B‖ * (Real.sqrt 2 / ‖lam‖)) ≤
        2 * Real.sqrt 2 / ‖lam‖ := by
      rw [div_le_div_iff₀ (by linarith) hlam_pos, div_mul_cancel₀ _ hlam_pos.ne']
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    have hv3 : 2 * Real.sqrt 2 / ‖lam‖ ≤ 4 / ‖lam - (a : ℂ)‖ := by
      rw [div_le_div_iff₀ hlam_pos hw_pos]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    exact hv.trans (hv2.trans hv3)

end ParabolicSectoriality

/-! ### 3. Nested Commutators, `\eqref{ComIneq}`, `\eqref{convergence}`, and Hadamard Jumps -/

section ParabolicCommutators

private lemma isClosed_toPMap_top_parabolic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : (T.toLinearMap.toPMap ⊤).IsClosed := by
  rw [LinearPMap.IsClosed, show ((T.toLinearMap.toPMap ⊤).graph : Set (X × X)) =
      (fun p : X × X ↦ p.2 - T p.1) ⁻¹' {0} from by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨w, hw1, hw2⟩ ↦ by
        rw [← hw2, show (T.toLinearMap.toPMap ⊤) w = T x from by rw [← hw1]; rfl, sub_self],
      fun h ↦ ⟨⟨x, Submodule.mem_top⟩, rfl, (sub_eq_zero.mp h).symm⟩⟩]
  exact isClosed_singleton.preimage (continuous_snd.sub (T.continuous.comp continuous_fst))

private lemma closure_toPMap_eq_top_of_dense {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {D : Submodule ℂ X} (hD : Dense (D : Set X)) :
    (T.toLinearMap.toPMap D).closure = T.toLinearMap.toPMap ⊤ := by
  have hcl := isClosed_toPMap_top_parabolic T
  have hle : T.toLinearMap.toPMap D ≤ T.toLinearMap.toPMap ⊤ :=
    ⟨le_top, fun _ _ hxy ↦ congrArg T hxy⟩
  have htop_closure : (T.toLinearMap.toPMap ⊤).closure = T.toLinearMap.toPMap ⊤ :=
    (LinearPMap.le_of_le_graph (by
      rw [← hcl.isClosable.graph_closure_eq_closure_graph,
        hcl.submodule_topologicalClosure_eq])).antisymm (LinearPMap.le_closure _)
  have hcl_le : (T.toLinearMap.toPMap D).closure ≤ T.toLinearMap.toPMap ⊤ :=
    (hcl.isClosable.closure_mono hle).trans_eq htop_closure
  refine le_antisymm hcl_le ⟨fun y _ ↦ ?_, fun x y hxy ↦ (hcl_le.2 hxy.symm).symm⟩
  have hcl_graph : ((T.toLinearMap.toPMap D).closure.graph : Set (X × X)) =
      _root_.closure ((T.toLinearMap.toPMap D).graph : Set (X × X)) := by
    have h := congrArg (SetLike.coe : Submodule ℂ (X × X) → Set (X × X))
      (hcl.isClosable.leIsClosable hle).graph_closure_eq_closure_graph.symm
    simpa only [Submodule.topologicalClosure_coe] using h
  have hy_mem : (y, T y) ∈ _root_.closure ((T.toLinearMap.toPMap D).graph : Set (X × X)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε' : 0 < ε / (‖T‖ + 1) := div_pos hε (by positivity)
    obtain ⟨x, hx_ball, hx_D⟩ := Metric.dense_iff.mp hD y (ε / (‖T‖ + 1)) hε'
    refine ⟨(x, T x), ((T.toLinearMap.toPMap D).mem_graph_iff).mpr ⟨⟨x, hx_D⟩, rfl, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    have hdx : dist y x < ε / (‖T‖ + 1) := Metric.mem_ball'.mp hx_ball
    have hdx1 : dist y x < ε := hdx.trans_le (div_le_self hε.le (by linarith [norm_nonneg T]))
    have hdTx : dist (T y) (T x) < ε := by
      rw [dist_eq_norm, ← T.map_sub]
      calc ‖T (y - x)‖ ≤ ‖T‖ * ‖y - x‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (ε / (‖T‖ + 1)) :=
            mul_le_mul_of_nonneg_left (dist_eq_norm y x ▸ hdx.le) (norm_nonneg T)
        _ < (‖T‖ + 1) * (ε / (‖T‖ + 1)) := by
            have : (‖T‖ : ℝ) < ‖T‖ + 1 := lt_add_one _
            exact mul_lt_mul_of_pos_right this hε'
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact ⟨hdx1, hdTx⟩
  exact LinearPMap.mem_domain_of_mem_graph (hcl_graph.symm ▸ hy_mem)

private lemma matComplexLpOp_comm_diffusion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ℓ μ : ℝ) {z : ParabolicComplexL2 n ℓ}
    (hz : z ∈ (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2).domain) :
    matComplexLpOp ℓ M z ∈ (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2).domain ∧
      ((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2 ⟨matComplexLpOp ℓ M z, by
          rw [LinearPMap.mem_complexifyL2_domain] at hz ⊢
          rw [matComplexLpOp_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
            ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
          exact ⟨matLpOp_mem_vecDirichletLaplacianL2_domain ℓ M hz.1,
            matLpOp_mem_vecDirichletLaplacianL2_domain ℓ M hz.2⟩⟩ =
        matComplexLpOp ℓ M (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2 ⟨z, hz⟩) := by
  have hz' := (LinearPMap.mem_complexifyL2_domain _ _).mp hz
  have hmem : matComplexLpOp ℓ M z ∈
      (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2).domain := by
    rw [LinearPMap.mem_complexifyL2_domain, matComplexLpOp_def,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im]
    exact ⟨matLpOp_mem_vecDirichletLaplacianL2_domain ℓ M hz'.1,
      matLpOp_mem_vecDirichletLaplacianL2_domain ℓ M hz'.2⟩
  refine ⟨hmem, ?_⟩
  apply WithLp.ofLp_injective
  apply Complexification.ext
  · have hre_eq : (matComplexLpOp ℓ M z).ofLp.re = matLpOp ℓ M z.ofLp.re := by
      rw [matComplexLpOp_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re]
    have hsub :
        (⟨(matComplexLpOp ℓ M z).ofLp.re,
            ((LinearPMap.mem_complexifyL2_domain _ _).mp hmem).1⟩ :
          (vecDirichletLaplacianL2 n ℓ).domain) =
          ⟨matLpOp ℓ M z.ofLp.re, matLpOp_mem_vecDirichletLaplacianL2_domain ℓ M hz'.1⟩ :=
      Subtype.ext hre_eq
    rw [LinearPMap.complexifyL2_apply_re, LinearPMap.smul_apply]
    change (μ ^ 2) • vecDirichletLaplacianL2 n ℓ
        ⟨(matComplexLpOp ℓ M z).ofLp.re,
          ((LinearPMap.mem_complexifyL2_domain _ _).mp hmem).1⟩ = _
    rw [congrArg (vecDirichletLaplacianL2 n ℓ) hsub]
    rw [matComplexLpOp_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, LinearPMap.complexifyL2_apply_re,
      LinearPMap.smul_apply, map_smul]
    exact congrArg ((μ ^ 2) • ·) (vecDirichletLaplacianL2_matLpOp ℓ M ⟨z.ofLp.re, hz'.1⟩)
  · have him_eq : (matComplexLpOp ℓ M z).ofLp.im = matLpOp ℓ M z.ofLp.im := by
      rw [matComplexLpOp_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im]
    have hsub :
        (⟨(matComplexLpOp ℓ M z).ofLp.im,
            ((LinearPMap.mem_complexifyL2_domain _ _).mp hmem).2⟩ :
          (vecDirichletLaplacianL2 n ℓ).domain) =
          ⟨matLpOp ℓ M z.ofLp.im, matLpOp_mem_vecDirichletLaplacianL2_domain ℓ M hz'.2⟩ :=
      Subtype.ext him_eq
    rw [LinearPMap.complexifyL2_apply_im, LinearPMap.smul_apply]
    change (μ ^ 2) • vecDirichletLaplacianL2 n ℓ
        ⟨(matComplexLpOp ℓ M z).ofLp.im,
          ((LinearPMap.mem_complexifyL2_domain _ _).mp hmem).2⟩ = _
    rw [congrArg (vecDirichletLaplacianL2 n ℓ) hsub]
    rw [matComplexLpOp_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_im, LinearPMap.complexifyL2_apply_im,
      LinearPMap.smul_apply, map_smul]
    exact congrArg ((μ ^ 2) • ·) (vecDirichletLaplacianL2_matLpOp ℓ M ⟨z.ofLp.im, hz'.2⟩)

/-- Exact identification of the iterated unbounded nested commutators `{B, A^m}` with the matrix
multiplication operators `(matNestedCommutator B_mat A_mat m)_ℂ` on `ParabolicComplexL2 n ℓ`. -/
theorem nestedCommutator_parabolicComplexOp {n : ℕ}
    (A_mat B_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) (m : ℕ) :
    nestedCommutator (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ) m =
      (matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m)).toLinearMap.toPMap ⊤ := by
  induction m with
  | zero =>
    rw [nestedCommutator_zero, matNestedCommutator_zero, parabolicJumpComplexOp_def]
  | succ m ih =>
    rw [nestedCommutator_succ, ih]
    set Q_mat := matNestedCommutator B_mat A_mat m
    set A := parabolicComplexOp A_mat ℓ μ
    have hdom_diff : A.domain =
        (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2).domain := by
      dsimp only [A]
      rw [parabolicComplexOp_domain, LinearPMap.complexifyL2_domain]
      rfl
    have hdom : (rawCommutatorStep A ((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤)).domain =
        A.domain := by
      ext z
      simp only [rawCommutatorStep_domain, mem_commutatorPreDomain_iff, LinearMap.toPMap_domain]
      refine ⟨fun ⟨hzA, _⟩ ↦ hzA, fun hzA ↦ ⟨hzA, Submodule.mem_top, Submodule.mem_top, ?_⟩⟩
      rw [LinearMap.toPMap_apply]
      exact hdom_diff ▸ (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).1
    have hraw : rawCommutatorStep A ((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤) =
        (matComplexLpOp ℓ (matNestedCommutator B_mat A_mat (m + 1))).toLinearMap.toPMap
          A.domain := by
      refine LinearPMap.ext hdom fun z hz1 hz2 ↦ ?_
      have hz1_pre :
          z ∈ commutatorPreDomain A ((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤) :=
        rawCommutatorStep_domain A _ ▸ hz1
      obtain ⟨hzA, _, hAz, hQz⟩ := mem_commutatorPreDomain_iff.mp hz1_pre
      rw [rawCommutatorStep_apply A _ hzA Submodule.mem_top hAz hQz (hx := hz1)]
      have hQ1 : ((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤) ⟨A ⟨z, hzA⟩, hAz⟩ =
          matComplexLpOp ℓ Q_mat (A ⟨z, hzA⟩) :=
        LinearMap.toPMap_apply _ _ ⟨A ⟨z, hzA⟩, hAz⟩
      have hQz_dom : matComplexLpOp ℓ Q_mat z ∈ A.domain :=
        hdom_diff ▸ (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).1
      have hQ2 :
          A ⟨((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤) ⟨z, Submodule.mem_top⟩, hQz⟩ =
            A ⟨matComplexLpOp ℓ Q_mat z, hQz_dom⟩ :=
        congrArg A (Subtype.ext (LinearMap.toPMap_apply _ _ ⟨z, Submodule.mem_top⟩))
      have hR :
          ((matComplexLpOp ℓ (matNestedCommutator B_mat A_mat (m + 1))).toLinearMap.toPMap
            A.domain) ⟨z, hz2⟩ =
            matComplexLpOp ℓ (matNestedCommutator B_mat A_mat (m + 1)) z :=
        LinearMap.toPMap_apply _ _ ⟨z, hz2⟩
      rw [hQ1, hQ2, hR, matNestedCommutator_succ]
      have hcomm := (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).2
      have hAz' : A ⟨z, hzA⟩ = matComplexLpOp ℓ A_mat z +
          ((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2 ⟨z, hdom_diff ▸ hzA⟩ := by
        rw [LinearPMap.congr_fun (parabolicComplexOp_eq_vadd A_mat ℓ μ) hzA (hdom_diff ▸ hzA),
          LinearPMap.vadd_apply]
        rfl
      have hAQz : A ⟨matComplexLpOp ℓ Q_mat z, hQz_dom⟩ =
          matComplexLpOp ℓ A_mat (matComplexLpOp ℓ Q_mat z) +
          ((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2 ⟨matComplexLpOp ℓ Q_mat z,
            (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).1⟩ := by
        rw [LinearPMap.congr_fun (parabolicComplexOp_eq_vadd A_mat ℓ μ) hQz_dom
            (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).1,
          LinearPMap.vadd_apply]
        rfl
      rw [hAz', hAQz, map_add, hcomm, matComplexLpOp_sub, matComplexLpOp_mul, matComplexLpOp_mul]
      simp [Q_mat, ContinuousLinearMap.comp_apply]
    rw [hraw]
    exact closure_toPMap_eq_top_of_dense _ <| by
      change Dense (A.domain : Set (ParabolicComplexL2 n ℓ))
      rw [show A = parabolicComplexOp A_mat ℓ μ from rfl, parabolicComplexOp_domain]
      exact (Submodule.dense_complexifyL2_iff _).mpr (dense_vecDirichletLaplacianL2_domain n ℓ)

/-- Existence and closability of all nested commutators `{B, A^m}` for the parabolic system. -/
theorem hasNestedCommutators_parabolicComplexOp {n : ℕ}
    (A_mat B_mat : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    HasNestedCommutators (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ) := by
  have hdom_diff : (parabolicComplexOp A_mat ℓ μ).domain =
      (((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2).domain := by
    rw [parabolicComplexOp_domain, LinearPMap.complexifyL2_domain]
    rfl
  rw [hasNestedCommutators_iff]
  refine ⟨isClosed_toPMap_top_parabolic _, fun m ↦ ⟨fun z hzA ↦ ?_, ?_⟩⟩
  · rw [nestedCommutator_parabolicComplexOp, rawCommutatorStep_domain, mem_commutatorPreDomain_iff]
    have htop1 : z ∈ ((matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m)).toLinearMap.toPMap
        ⊤).domain := by
      rw [LinearMap.toPMap_domain]; exact Submodule.mem_top
    have htop2 : parabolicComplexOp A_mat ℓ μ ⟨z, hzA⟩ ∈
        ((matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m)).toLinearMap.toPMap
          ⊤).domain := by
      rw [LinearMap.toPMap_domain]; exact Submodule.mem_top
    refine ⟨hzA, htop1, htop2, ?_⟩
    have hval : ((matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m)).toLinearMap.toPMap ⊤)
        ⟨z, htop1⟩ = matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m) z :=
      LinearMap.toPMap_apply _ _ ⟨z, Submodule.mem_top⟩
    rw [hval]
    exact hdom_diff ▸ (matComplexLpOp_comm_diffusion _ ℓ μ (hdom_diff ▸ hzA)).1
  · have hle : rawCommutatorStep (parabolicComplexOp A_mat ℓ μ)
        (nestedCommutator (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ) m) ≤
        (matComplexLpOp ℓ (matNestedCommutator B_mat A_mat (m + 1))).toLinearMap.toPMap ⊤ := by
      rw [nestedCommutator_parabolicComplexOp]
      set Q_mat := matNestedCommutator B_mat A_mat m
      refine ⟨fun _ _ ↦ Submodule.mem_top, fun z w hzw ↦ ?_⟩
      have hz_pre : z.1 ∈ commutatorPreDomain (parabolicComplexOp A_mat ℓ μ)
          ((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤) :=
        (congrArg (z.1 ∈ ·) (rawCommutatorStep_domain (parabolicComplexOp A_mat ℓ μ)
          ((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤))).mp z.2
      obtain ⟨hzA, _, hAz, hQz⟩ := mem_commutatorPreDomain_iff.mp hz_pre
      rw [rawCommutatorStep_apply _ _ hzA Submodule.mem_top hAz hQz (hx := z.2)]
      have hQ1 : ((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤)
          ⟨parabolicComplexOp A_mat ℓ μ ⟨z.1, hzA⟩, hAz⟩ =
          matComplexLpOp ℓ Q_mat (parabolicComplexOp A_mat ℓ μ ⟨z.1, hzA⟩) :=
        LinearMap.toPMap_apply _ _ ⟨parabolicComplexOp A_mat ℓ μ ⟨z.1, hzA⟩, hAz⟩
      have hQz_dom : matComplexLpOp ℓ Q_mat z.1 ∈ (parabolicComplexOp A_mat ℓ μ).domain :=
        hdom_diff ▸ (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).1
      have hQ2 : parabolicComplexOp A_mat ℓ μ
          ⟨((matComplexLpOp ℓ Q_mat).toLinearMap.toPMap ⊤) ⟨z.1, Submodule.mem_top⟩, hQz⟩ =
          parabolicComplexOp A_mat ℓ μ ⟨matComplexLpOp ℓ Q_mat z.1, hQz_dom⟩ :=
        congrArg (parabolicComplexOp A_mat ℓ μ)
          (Subtype.ext (LinearMap.toPMap_apply _ _ ⟨z.1, Submodule.mem_top⟩))
      have hR :
          ((matComplexLpOp ℓ (matNestedCommutator B_mat A_mat (m + 1))).toLinearMap.toPMap ⊤) w =
            matComplexLpOp ℓ (matNestedCommutator B_mat A_mat (m + 1)) w.1 :=
        LinearMap.toPMap_apply _ _ w
      rw [hQ1, hQ2, hR, ← hzw]
      have hcomm := (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).2
      have hAz' : parabolicComplexOp A_mat ℓ μ ⟨z.1, hzA⟩ = matComplexLpOp ℓ A_mat z.1 +
          ((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2 ⟨z.1, hdom_diff ▸ hzA⟩ := by
        rw [LinearPMap.congr_fun (parabolicComplexOp_eq_vadd A_mat ℓ μ) hzA (hdom_diff ▸ hzA),
          LinearPMap.vadd_apply]
        rfl
      have hAQz : parabolicComplexOp A_mat ℓ μ ⟨matComplexLpOp ℓ Q_mat z.1, hQz_dom⟩ =
          matComplexLpOp ℓ A_mat (matComplexLpOp ℓ Q_mat z.1) +
          ((μ ^ 2) • vecDirichletLaplacianL2 n ℓ).complexifyL2 ⟨matComplexLpOp ℓ Q_mat z.1,
            (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).1⟩ := by
        rw [LinearPMap.congr_fun (parabolicComplexOp_eq_vadd A_mat ℓ μ) hQz_dom
            (matComplexLpOp_comm_diffusion Q_mat ℓ μ (hdom_diff ▸ hzA)).1,
          LinearPMap.vadd_apply]
        rfl
      change matComplexLpOp ℓ Q_mat (parabolicComplexOp A_mat ℓ μ ⟨z.1, hzA⟩) -
          parabolicComplexOp A_mat ℓ μ ⟨matComplexLpOp ℓ Q_mat z.1, hQz_dom⟩ = _
      rw [hAz', hAQz, map_add, hcomm, matNestedCommutator_succ, matComplexLpOp_sub,
        matComplexLpOp_mul, matComplexLpOp_mul]
      simp [Q_mat, ContinuousLinearMap.comp_apply]
    exact (isClosed_toPMap_top_parabolic _).isClosable.leIsClosable hle

/-- Exponential commutator bound `\eqref{ComIneq}` for the parabolic spatial operators. -/
theorem hasNestedCommutatorBound_parabolicComplexOp {n : ℕ}
    (A_mat B_mat : Matrix (Fin n) (Fin n) ℝ) {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) :
    HasNestedCommutatorBound (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ)
      (hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ)
      (4 * matL2Norm A_mat + 1) (3 * Real.pi / 4) (4 * (matL2Norm B_mat + 1))
      (2 * matL2Norm A_mat + 1) := by
  have hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
  rw [hasNestedCommutatorBound_iff]
  refine ⟨by linarith [matL2Norm_nonneg B_mat], by linarith [matL2Norm_nonneg A_mat],
    fun m {lam} hsec hlam ↦ ?_⟩
  have hres := hA.norm_resolvent_le hsec
  have hC : nestedCommutatorResolvent (parabolicComplexOp A_mat ℓ μ)
      (parabolicJumpComplexOp B_mat ℓ)
      (hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ) m hlam =
      (matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m)).comp
        ((parabolicComplexOp A_mat ℓ μ).resolvent lam) := by
    ext1 y
    rw [nestedCommutatorResolvent_apply, ContinuousLinearMap.comp_apply]
    exact (LinearPMap.dExt_iff.mp (nestedCommutator_parabolicComplexOp A_mat B_mat ℓ μ m)).2
      (y := ⟨_, Submodule.mem_top⟩) rfl
  rw [hC]
  have h1 : ‖matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m)‖ ≤
      (2 * matL2Norm A_mat) ^ m * matL2Norm B_mat :=
    (norm_matComplexLpOp_le ℓ _).trans (matL2Norm_matNestedCommutator_le B_mat A_mat m)
  have hnn_lhs : 0 ≤ (2 * matL2Norm A_mat + 1) ^ m * (matL2Norm B_mat + 1) :=
    mul_nonneg (pow_nonneg (by linarith [matL2Norm_nonneg A_mat]) m)
      (by linarith [matL2Norm_nonneg B_mat])
  have h2 : (2 * matL2Norm A_mat) ^ m * matL2Norm B_mat ≤
      (2 * matL2Norm A_mat + 1) ^ m * (matL2Norm B_mat + 1) :=
    mul_le_mul (pow_le_pow_left₀ (by linarith [matL2Norm_nonneg A_mat]) (by linarith) m)
      (by linarith) (matL2Norm_nonneg _) (pow_nonneg (by linarith [matL2Norm_nonneg A_mat]) m)
  calc ‖(matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m)).comp
          ((parabolicComplexOp A_mat ℓ μ).resolvent lam)‖
      ≤ ‖matComplexLpOp ℓ (matNestedCommutator B_mat A_mat m)‖ *
          ‖(parabolicComplexOp A_mat ℓ μ).resolvent lam‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((2 * matL2Norm A_mat + 1) ^ m * (matL2Norm B_mat + 1)) *
          (4 / ‖lam - ((4 * matL2Norm A_mat + 1 : ℝ) : ℂ)‖) :=
        mul_le_mul (h1.trans h2) hres
          (norm_nonneg ((parabolicComplexOp A_mat ℓ μ).resolvent lam)) hnn_lhs
    _ = 4 * (matL2Norm B_mat + 1) * (2 * matL2Norm A_mat + 1) ^ m /
          ‖lam - ((4 * matL2Norm A_mat + 1 : ℝ) : ℂ)‖ := by ring

/-- Root-test convergence condition `\eqref{convergence}` holds automatically for the parabolic
system because `{B, A^m} T_{θ - χmax}` grows at most geometrically in `m`. -/
theorem comparisonConvergenceCond_parabolicComplexOp {n : ℕ}
    (A_mat B_mat : Matrix (Fin n) (Fin n) ℝ) {ℓ μ θ χmax : ℝ}
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hθχ : 0 < θ - χmax) :
    comparisonConvergenceCond (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ)
      (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)
      (hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ) θ χmax hθχ := by
  have hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
  have hAB := hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ
  have hB := hasNestedCommutatorBound_parabolicComplexOp A_mat B_mat hℓ hμ
  let C : ℝ := 4 * (matL2Norm B_mat + 1) *
    ‖(semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA).realOperator (θ - χmax)‖ + 1
  have hC1 : 1 ≤ C := by
    have hnn : 0 ≤ 4 * (matL2Norm B_mat + 1) *
        ‖(semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA).realOperator (θ - χmax)‖ :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [matL2Norm_nonneg B_mat])) (norm_nonneg _)
    dsimp only [C]; linarith
  have hC : 0 < C := lt_of_lt_of_le one_pos hC1
  let η : ℝ := 2 * matL2Norm A_mat + 1
  have hη : 1 ≤ η := by linarith [matL2Norm_nonneg A_mat]
  let op := nestedCommutatorSemigroupOp (parabolicComplexOp A_mat ℓ μ)
    (parabolicJumpComplexOp B_mat ℓ) hA hAB (θ - χmax) hθχ
  have hlim0 : Tendsto (fun m : ℕ ↦ ‖op m‖ ^ ((m : ℝ)⁻¹) / (m : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun m : ℕ ↦ (C * η) / (m : ℝ))
      (Eventually.of_forall fun m ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Nat.cast_nonneg _)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hbd : ‖op m‖ ≤ (C * η) ^ m := by
        have hb := norm_nestedCommutatorSemigroupOp_le_of_bound _ _ hA hAB hB hθχ m
        have hC_ge : 4 * (matL2Norm B_mat + 1) *
            ‖(semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA).realOperator (θ - χmax)‖ ≤
            C := by linarith
        have hC_pow : C ≤ C ^ m := le_self_pow₀ hC1 (by omega)
        calc ‖op m‖ ≤ C * η ^ m := hb.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
          _ ≤ C ^ m * η ^ m := mul_le_mul_of_nonneg_right hC_pow (by positivity)
          _ = (C * η) ^ m := (mul_pow C η m).symm
      have hroot : ‖op m‖ ^ ((m : ℝ)⁻¹) ≤ C * η := by
        have h1 := Real.rpow_le_rpow (norm_nonneg _) hbd (inv_nonneg.mpr hm_pos.le)
        rwa [← Real.rpow_natCast (C * η) m, ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ hm_pos.ne', Real.rpow_one] at h1
      exact div_le_div_of_nonneg_right hroot hm_pos.le
    · simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C * η)
  have htend_e : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (‖op m‖ ^ ((m : ℝ)⁻¹) / (m : ℝ)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim0
  rw [comparisonConvergenceCond_iff, htend_e.limsup_eq, mul_zero]
  exact zero_lt_one

/-- Matrix perturbation `G(s) = ∑' m, (s^{m+1} / (m+1)!) • {B, A^{m+1}}` appearing in
`\eqref{CS-1}`. -/
def hadamardMatrixTail {n : ℕ} (B_mat A_mat : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑' m : ℕ, (s ^ (m + 1) / ((m + 1).factorial : ℝ)) • matNestedCommutator B_mat A_mat (m + 1)

private lemma summable_hadamardMatrixTail_terms {n : ℕ}
    (B_mat A_mat : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Summable (fun m : ℕ ↦ (s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      matNestedCommutator B_mat A_mat (m + 1)) := by
  let c : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap,
      Matrix.continuous_toEuclideanCLM⟩
  let cinv : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
    ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap,
      Matrix.continuous_toEuclideanCLM_symm⟩
  have hsum_op : Summable (fun m : ℕ ↦ (s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      c (matNestedCommutator B_mat A_mat (m + 1))) := by
    refine Summable.of_norm_bounded
      (((Real.summable_pow_div_factorial (|s| * (2 * matL2Norm A_mat))).comp_injective
        Nat.succ_injective).mul_left (matL2Norm B_mat)) fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hnorm : ‖c (matNestedCommutator B_mat A_mat (m + 1))‖ =
        matL2Norm (matNestedCommutator B_mat A_mat (m + 1)) := (matL2Norm_def _).symm
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left (matL2Norm_matNestedCommutator_le B_mat A_mat (m + 1))
      (by positivity)).trans_eq (by
        simp only [Function.comp_def, Nat.succ_eq_add_one, div_eq_inv_mul, mul_pow]; ring)
  have hmap := hsum_op.map cinv cinv.continuous
  refine hmap.congr fun m ↦ ?_
  change cinv ((s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      c (matNestedCommutator B_mat A_mat (m + 1))) = _
  rw [map_smul]
  congr 1
  exact StarAlgEquiv.symm_apply_apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) _

lemma norm_hadamardMatrixTail_le {n : ℕ} (B_mat A_mat : Matrix (Fin n) (Fin n) ℝ)
    {s χmax : ℝ} (hs : |s| ≤ 2 * χmax) :
    matL2Norm (hadamardMatrixTail B_mat A_mat s) ≤ matOmega B_mat A_mat χmax := by
  let c : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap,
      Matrix.continuous_toEuclideanCLM⟩
  have hsum := summable_hadamardMatrixTail_terms B_mat A_mat s
  have hterm (m : ℕ) : ‖c ((s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      matNestedCommutator B_mat A_mat (m + 1))‖ ≤
      ((2 * χmax) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        matL2Norm (matNestedCommutator B_mat A_mat (m + 1)) := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hnorm : ‖c (matNestedCommutator B_mat A_mat (m + 1))‖ =
        matL2Norm (matNestedCommutator B_mat A_mat (m + 1)) := (matL2Norm_def _).symm
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg s) hs (m + 1)) (Nat.cast_nonneg _)) (matL2Norm_nonneg _)
  have hsum_norm : Summable (fun m : ℕ ↦ ‖c ((s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
      matNestedCommutator B_mat A_mat (m + 1))‖) :=
    (summable_matOmega B_mat A_mat χmax).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [matL2Norm_def, hadamardMatrixTail]
  change ‖c (∑' m : ℕ, _)‖ ≤ _
  rw [c.map_tsum hsum, matOmega_def]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (hsum_norm.tsum_le_tsum hterm (summable_matOmega B_mat A_mat χmax))

/-- The Hadamard comparison jump operator for `parabolicComplexOp` acts on `D(A)` as multiplication
by `B_mat + hadamardMatrixTail B_mat A_mat s`. -/
theorem hadamardSeriesOp_parabolicComplexOp_apply {n : ℕ}
    (A_mat B_mat : Matrix (Fin n) (Fin n) ℝ) {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (s : ℝ)
    (z : (hadamardSeriesOp (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ)
      (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)
      (hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ) s
      (hadamardSeriesWellPosed_of_bound (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)
        (hasNestedCommutatorBound_parabolicComplexOp A_mat B_mat hℓ hμ) s)).domain) :
    hadamardSeriesOp (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)
        (hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ) s
        (hadamardSeriesWellPosed_of_bound (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)
          (hasNestedCommutatorBound_parabolicComplexOp A_mat B_mat hℓ hμ) s) z =
      matComplexLpOp ℓ (B_mat + hadamardMatrixTail B_mat A_mat s) (z : ParabolicComplexL2 n ℓ) := by
  have hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
  have hAB := hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ
  have hB := hasNestedCommutatorBound_parabolicComplexOp A_mat B_mat hℓ hμ
  have hwp := hadamardSeriesWellPosed_of_bound hA hB s
  have hzA : (z : ParabolicComplexL2 n ℓ) ∈ (parabolicComplexOp A_mat ℓ μ).domain :=
    (mem_semigroupOfPazy_domain_iff _ hA _).mp
      ((hadamardSeriesOp_domain _ _ hA hAB s hwp) ▸ z.2)
  have hsum_mat := summable_hadamardMatrixTail_terms B_mat A_mat s
  let evalMat : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ParabolicComplexL2 n ℓ :=
    ((ContinuousLinearMap.apply ℂ (ParabolicComplexL2 n ℓ)
      (z : ParabolicComplexL2 n ℓ)).restrictScalars ℝ).comp
      (ContinuousLinearMap.comp
        ((ContinuousLinearMap.complexifyL2ₗᵢ (ParabolicL2Space n ℓ)
          (ParabolicL2Space n ℓ)).toContinuousLinearMap)
        (matLpOpCLM n ℓ))
  have heval : evalMat (hadamardMatrixTail B_mat A_mat s) =
      ∑' m : ℕ, (s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
        nestedCommutator (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ) (m + 1)
          ⟨(z : ParabolicComplexL2 n ℓ), hAB.domain_le (m + 1) hzA⟩ := by
    rw [hadamardMatrixTail, evalMat.map_tsum hsum_mat]
    refine tsum_congr fun m ↦ ?_
    simp only [evalMat, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.complexifyL2ₗᵢ_apply,
      ContinuousLinearMap.apply_apply, matLpOpCLM_apply]
    rw [← matComplexLpOp_def, matComplexLpOp_smul, smul_apply]
    congr 1
    exact ((LinearPMap.dExt_iff.mp (nestedCommutator_parabolicComplexOp A_mat B_mat ℓ μ
      (m + 1))).2 (y := ⟨(z : ParabolicComplexL2 n ℓ), Submodule.mem_top⟩) rfl).symm
  have hzS : (z : ParabolicComplexL2 n ℓ) ∈
      (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA).domain :=
    (mem_semigroupOfPazy_domain_iff _ hA _).mpr hzA
  have htsum := hadamardSeriesOp_apply_eq_add_tsum (parabolicComplexOp A_mat ℓ μ)
    (parabolicJumpComplexOp B_mat ℓ) hA hAB s hwp ⟨(z : ParabolicComplexL2 n ℓ), hzA⟩
  have hz_eq : z = ⟨(z : ParabolicComplexL2 n ℓ),
      (congrArg ((z : ParabolicComplexL2 n ℓ) ∈ ·) (hadamardSeriesOp_domain
        (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ) hA hAB s hwp)).mpr
        hzS⟩ := rfl
  rw [hz_eq, htsum, ← heval, matComplexLpOp_add, add_apply]
  congr 1
  simp only [evalMat, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.complexifyL2ₗᵢ_apply,
    ContinuousLinearMap.apply_apply, matLpOpCLM_apply, ← matComplexLpOp_def]

end ParabolicCommutators

end Papers.arxiv_2308_05615
end
