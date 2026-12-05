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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_09928.DiscretizedCertPerturbation
public import Papers.arxiv_2311_09928.GaussianKernel
public import Papers.arxiv_2311_09928.TranslationInvariantCalculus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2311_09928.GroupLassoDuality

/-!
# Errata Counterexamples and Non-Injective Support Witness

Formalizes concrete counterexamples to the literal source discrepancies logged in
`Papers/arxiv-2311.09928/README.md#formalization-notes`,
together with an explicit finite-dimensional witness showing that the refined nullspace condition
`(N)` and irrepresentability condition `(IC)` hold even when the restricted operator `Γ_I` has a
nontrivial kernel (Section 3.3). All results use only standard Lean axioms.

## Main declarations

- `exists_noninjective_satisfiesNullspaceCondition_and_IC`: Section 3.3 witness with
  `ker(Γ_I) ≠ ⊥`, `(N)`, and `(IC)`.
- `exists_noninjective_nonunique_at_lambda_zero`: at `λ = 0` and `w = 0`, the same non-injective
  witness admits two distinct minimizers, showing why `λ > 0` is required for uniqueness.
- `erratum_thm1_no_full_neighborhood`: counterexample to the literal full-neighborhood support
  stability claim in Theorem `thm:group_IFT`.
- `erratum_thm2_literal_max_fails`: counterexample to the literal `max` radius in Theorem
  `thm:nondegen` and Proposition `thm:stability1`.
- `erratum_lem_lipschitz_p_missing_factor_two`: counterexample to the literal factor-1 first- and
  second-derivative perturbation bounds in Lemma `lem:lipschitz_p`.
- `erratum_lem_close_missing_scale`: counterexample to the unscaled gradient identity in Lemma
  `lem:close` on the Gaussian deconvolution operator with `σ = 1/2`.
- `erratum_remark4_K1_second_deriv`: proof that `K_1''(0) = 0` (so `K_1''(0) < 0` fails) while
  `K_0''(0) < 0` for `0 < τ < 1`, addressing Remark 4.
- `erratum_cbp_taylor_minus_arg`: counterexample to the literal `η_V(x - h) + (h/2) η_V'(x + h)`
  Taylor expansion in the Continuous Basis Pursuit discussion.
- `erratum_cbp_taylor_cubic_signs`: counterexample to the reversed cubic signs in the literal
  Continuous Basis Pursuit Taylor expansions (`sections/cBP.tex:32-36`).
- `erratum_normKernel_two_zero`, `erratum_normKernel_two_zero_gaussian`: proof that
  `κ̃_2(0) = -1 ≠ 1` whenever `κ''(0) < 0` (and for `gaussianKernel 1`), refuting `κ̃_2(0) = 1`.
- `erratum_lem_property_G_endpoints`, `erratum_lem_property_G_endpoints_gaussian`: proof that
  `G_i''(0) = 0` at both endpoints of `[κ''(0)² / κ''''(0), 1]` (and for `gaussianKernel 1`),
  refuting strict negativity in Lemma `lem:property_G` (iii).

## Source correspondence

- `arXiv:2311.09928`, Section 3 (`sections/sparsitency-group-lasso.tex`: Section 3.3, Theorem 1).
- `arXiv:2311.09928`, Section 4 (`sections/sparsitency-discretized.tex`: Theorem 2,
  Proposition 2, Lemma `lem:lipschitz_p`).
- `arXiv:2311.09928`, Section 5 (`sections/trans-inv-kernels.tex`: Section 5.1, Remark 4,
  Lemma `lem:property_G`).
- `arXiv:2311.09928`, Section 6 (`sections/cBP.tex`: Taylor expansion of `η_V`).
- `arXiv:2311.09928`, Appendix A (`sections/appendix-bound-coefs.tex`: Lemma `lem:close`).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace Topology Asymptotics

public section

/-! ### Shared Finite-Dimensional Helpers -/

section Helpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def e20 : E2 := WithLp.toLp 2 ![1, 0]
private def e21 : E2 := WithLp.toLp 2 ![0, 1]
private def e10 : E1 := WithLp.toLp 2 ![1]

private lemma e20_apply (k : Fin 2) : e20 k = if k = 0 then 1 else 0 := by fin_cases k <;> rfl
private lemma e21_apply (k : Fin 2) : e21 k = if k = 1 then 1 else 0 := by fin_cases k <;> rfl
private lemma e10_apply : e10 0 = 1 := rfl

private lemma inner_e2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_e2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e2]; ring

private lemma norm_e20 : ‖e20‖ = 1 := by
  have h : ‖e20‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_e2]; simp [e20_apply]
  nlinarith [norm_nonneg e20]

private lemma norm_e21 : ‖e21‖ = 1 := by
  have h : ‖e21‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_e2]; simp [e21_apply]
  nlinarith [norm_nonneg e21]

private lemma norm_e1 (x : E1) : ‖x‖ = |x 0| := by
  have h : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, sq_abs]; ring
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma norm_e10 : ‖e10‖ = 1 := by rw [norm_e1, e10_apply, abs_one]

private lemma e2_decomp (a b : ℝ) :
    (a • e20 + b • e21) 0 = a ∧ (a • e20 + b • e21) 1 = b := by
  constructor <;> simp [e20_apply, e21_apply]

private lemma norm_sq_e2_combo (a b : ℝ) : ‖a • e20 + b • e21‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_e2, (e2_decomp a b).1, (e2_decomp a b).2]

private lemma inner_e2_e20 (p : E2) : ⟪e20, p⟫ = p 0 := by rw [inner_e2]; simp [e20_apply]
private lemma inner_e2_e21 (p : E2) : ⟪e21, p⟫ = p 1 := by rw [inner_e2]; simp [e21_apply]

private lemma preCertificate_eq_of_mem_range {ι : Type*} [Fintype ι] {n : ι → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} {p : H}
    (hp_adj : (groupOpRestrict Γ I).adjoint p = groupSignOn (restrictToSupport I zStar))
    (hp_range : p ∈ (groupOpRestrict Γ I).range) :
    preCertificate Γ I zStar = p := by
  rw [preCertificate_def, ← hp_adj, groupOpRestrict_moorePenrose_gramRestrict_adjoint_apply,
    Submodule.starProjection_eq_self_iff.mpr hp_range]

private lemma satisfiesIC_of_mem_range {ι : Type*} [Fintype ι] {n : ι → ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} {p : H}
    (hp_on : ∀ i ∈ I, (Γ i).adjoint p = groupSign zStar i)
    (hp_range : p ∈ (groupOpRestrict Γ I).range)
    (hp_off : ∀ i ∉ I, ‖(Γ i).adjoint p‖ < 1) :
    preCertificate Γ I zStar = p ∧ SatisfiesIC Γ I zStar := by
  have hp_adj : (groupOpRestrict Γ I).adjoint p = groupSignOn (restrictToSupport I zStar) := by
    ext ⟨i, hi⟩ k
    rw [groupOpRestrict_adjoint_apply, hp_on i hi, groupSignOn_apply, restrictToSupport_apply,
      groupSign_apply]
  have hp0 := preCertificate_eq_of_mem_range Γ hp_adj hp_range
  exact ⟨hp0, (satisfiesIC_iff Γ I zStar).mpr
    ⟨by simpa [hp0] using hp_on, by simpa [hp0] using hp_off⟩⟩

private lemma opNorm_discretizedBlockOp_one_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : Fin 1 → ℝ → H) (x : ℝ) : ‖discretizedBlockOp γ x‖ ≤ ‖γ 0 x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [discretizedBlockOp_apply, Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, norm_e1, mul_comm]

private lemma opNorm_discretizedBlockOp_one_adjoint_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (γ : Fin 1 → ℝ → H) (x : ℝ) : ‖(discretizedBlockOp γ x).adjoint‖ ≤ ‖γ 0 x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_
  rw [norm_e1, discretizedBlockOp_adjoint_apply]
  exact abs_real_inner_le_norm (γ 0 x) p

private def singleI : Finset (Fin 2) := {0}
private def singleZStar : GroupSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => e10 | 1 => 0

private lemma single_support : groupSupport singleZStar = singleI := by
  ext i; rw [mem_groupSupport]; fin_cases i
  · exact ⟨fun _ ↦ by decide, fun _ h ↦ by
      change e10 = 0 at h; have := norm_e10; rw [h, norm_zero] at this; norm_num at this⟩
  · simp [singleZStar, singleI]

end Helpers

/-! ### Non-Injective `Γ_I` Satisfying `(N)` and `(IC)` -/

section NonInjectiveWitness

private noncomputable def proj0 : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0 • e20
      map_add' := fun u v ↦ by simp [add_smul]
      map_smul' := fun c u ↦ by simp [mul_smul] }

private noncomputable def proj1 : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 1 • e21
      map_add' := fun u v ↦ by simp [add_smul]
      map_smul' := fun c u ↦ by simp [mul_smul] }

private noncomputable def halfId : E2 →L[ℝ] E2 := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E2

private noncomputable def noninjGamma : ∀ _ : Fin 3, E2 →L[ℝ] E2
  | 0 => proj0 | 1 => proj1 | 2 => halfId

private def noninjI : Finset (Fin 3) := {0, 1}
private def noninjZStar : GroupSpace (fun _ : Fin 3 ↦ 2) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ match i with | 0 => e20 | 1 => e21 | 2 => 0

private lemma noninj_adjoints :
    proj0.adjoint = proj0 ∧ proj1.adjoint = proj1 ∧ halfId.adjoint = halfId := by
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro p; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪p, v 0 • e20⟫ = ⟪p 0 • e20, v⟫
    rw [inner_smul_right, inner_smul_left, conj_trivial, real_inner_comm,
      inner_e2_e20, inner_e2_e20]; ring
  · apply ContinuousLinearMap.ext; intro p; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪p, v 1 • e21⟫ = ⟪p 1 • e21, v⟫
    rw [inner_smul_right, inner_smul_left, conj_trivial, real_inner_comm,
      inner_e2_e21, inner_e2_e21]; ring
  · apply ContinuousLinearMap.ext; intro p; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪p, (1 / 2 : ℝ) • v⟫ = ⟪(1 / 2 : ℝ) • p, v⟫
    rw [inner_smul_right, inner_smul_left, conj_trivial]

private lemma noninj_support : groupSupport noninjZStar = noninjI := by
  ext i; rw [mem_groupSupport]; fin_cases i
  · exact ⟨fun _ ↦ by decide, fun _ h ↦ by
      change e20 = 0 at h; have := norm_e20; rw [h, norm_zero] at this; norm_num at this⟩
  · exact ⟨fun _ ↦ by decide, fun _ h ↦ by
      change e21 = 0 at h; have := norm_e21; rw [h, norm_zero] at this; norm_num at this⟩
  · simp [noninjZStar, noninjI]

private lemma noninj_groupOpRestrict_apply (v : GroupSubspace (fun _ : Fin 3 ↦ 2) noninjI) :
    groupOpRestrict noninjGamma noninjI v =
      (v ⟨0, by decide⟩ 0) • e20 + (v ⟨1, by decide⟩ 1) • e21 := by
  rw [groupOpRestrict_apply]
  have huniv : (Finset.univ : Finset noninjI) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)]; rfl

private def noninjKerVec : GroupSubspace (fun _ : Fin 3 ↦ 2) noninjI :=
  WithLp.toLp 2 fun i : noninjI ↦ if i.1 = 0 then e21 else 0

private lemma noninj_groupOpRestrict_kerVec :
    groupOpRestrict noninjGamma noninjI noninjKerVec = 0 := by
  rw [noninj_groupOpRestrict_apply]; simp [noninjKerVec, e21_apply]

private lemma noninj_witness_props :
    groupSupport noninjZStar = noninjI ∧
    ¬ Function.Injective (groupOpRestrict noninjGamma noninjI) ∧
    SatisfiesNullspaceCondition noninjGamma noninjI noninjZStar ∧
    SatisfiesIC noninjGamma noninjI noninjZStar := by
  obtain ⟨h0a, h1a, h2a⟩ := noninj_adjoints
  refine ⟨noninj_support, ?_, ?_, ?_⟩
  · intro hinj
    have hEq := hinj (by rw [noninj_groupOpRestrict_kerVec, map_zero] :
      groupOpRestrict noninjGamma noninjI noninjKerVec = groupOpRestrict noninjGamma noninjI 0)
    have h1 := congrArg (fun v : GroupSubspace (fun _ : Fin 3 ↦ 2) noninjI ↦
      v ⟨0, by decide⟩ 1) hEq
    simp [noninjKerVec, e21_apply] at h1
  · rw [satisfiesNullspaceCondition_iff]; intro v hv_op hv_perp
    rw [noninj_groupOpRestrict_apply] at hv_op
    have hv00 : v ⟨0, by decide⟩ 0 = 0 := by
      simpa [(e2_decomp _ _).1] using congrArg (fun x : E2 ↦ x 0) hv_op
    have hv11 : v ⟨1, by decide⟩ 1 = 0 := by
      simpa [(e2_decomp _ _).2] using congrArg (fun x : E2 ↦ x 1) hv_op
    have hv01 : v ⟨0, by decide⟩ 1 = 0 := by
      have h := congrArg (fun w : GroupSubspace (fun _ : Fin 3 ↦ 2) noninjI ↦
        w ⟨0, by decide⟩ 1) hv_perp
      simp only [groupOrthProjPerp_apply, restrictToSupport_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
      change v ⟨0, by decide⟩ 1 -
        ((‖e20‖ ^ 2)⁻¹ * ⟪e20, v ⟨0, by decide⟩⟫) * e20 1 = 0 at h
      simpa [e20_apply] using h
    have hv10 : v ⟨1, by decide⟩ 0 = 0 := by
      have h := congrArg (fun w : GroupSubspace (fun _ : Fin 3 ↦ 2) noninjI ↦
        w ⟨1, by decide⟩ 0) hv_perp
      simp only [groupOrthProjPerp_apply, restrictToSupport_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
      change v ⟨1, by decide⟩ 0 -
        ((‖e21‖ ^ 2)⁻¹ * ⟪e21, v ⟨1, by decide⟩⟫) * e21 0 = 0 at h
      simpa [e21_apply] using h
    ext ⟨i, hi⟩ k; fin_cases i
    · fin_cases k
      · exact hv00
      · exact hv01
    · fin_cases k
      · exact hv10
      · exact hv11
    · simp [noninjI] at hi
  · refine (satisfiesIC_of_mem_range noninjGamma (p := e20 + e21) ?_ ?_ ?_).2
    · intro i hi; fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, groupSign_apply]
        change proj0.adjoint (e20 + e21) = (‖e20‖)⁻¹ • e20
        rw [h0a, norm_e20, inv_one, one_smul]
        ext k; change ((e20 + e21) 0 • e20) k = e20 k; simp [e20_apply, e21_apply]
      · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, groupSign_apply]
        change proj1.adjoint (e20 + e21) = (‖e21‖)⁻¹ • e21
        rw [h1a, norm_e21, inv_one, one_smul]
        ext k; change ((e20 + e21) 1 • e21) k = e21 k; simp [e20_apply, e21_apply]
      · simp [noninjI] at hi
    · refine ⟨restrictToSupport noninjI noninjZStar, ?_⟩
      change groupOpRestrict noninjGamma noninjI
        (restrictToSupport noninjI noninjZStar) = e20 + e21
      rw [noninj_groupOpRestrict_apply, restrictToSupport_apply, restrictToSupport_apply]
      change e20 0 • e20 + e21 1 • e21 = e20 + e21; simp [e20_apply, e21_apply]
    · intro i hi; fin_cases i
      · simp [noninjI] at hi
      · simp [noninjI] at hi
      · change ‖halfId.adjoint (e20 + e21)‖ < 1; rw [h2a]
        have hsq : ‖halfId (e20 + e21)‖ ^ 2 = 1 / 2 := by
          rw [norm_sq_e2]
          change ((1 / 2 : ℝ) * (e20 0 + e21 0)) ^ 2 +
            ((1 / 2 : ℝ) * (e20 1 + e21 1)) ^ 2 = 1 / 2
          simp [e20_apply, e21_apply]; norm_num
        nlinarith [norm_nonneg (halfId (e20 + e21))]

/-- Witness that there exist `Γ`, `z^*`, and `I = supp(z^*)` such that `Γ_I` is not injective yet
both the refined nullspace condition `(N)` and the irrepresentability condition `(IC)` hold. -/
theorem exists_noninjective_satisfiesNullspaceCondition_and_IC :
    ∃ (Γ : ∀ _ : Fin 3, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (zStar : GroupSpace (fun _ : Fin 3 ↦ 2)) (I : Finset (Fin 3)),
      groupSupport zStar = I ∧
      ¬ Function.Injective (groupOpRestrict Γ I) ∧
      SatisfiesNullspaceCondition Γ I zStar ∧
      SatisfiesIC Γ I zStar :=
  ⟨noninjGamma, noninjZStar, noninjI, noninj_witness_props⟩

/-- At `λ = 0` and `w = 0`, the non-injective witness admits two distinct global minimizers of
`groupLassoObj Γ (groupOp Γ zStar) 0`, demonstrating why `λ = 0` must be excluded from uniqueness
in `thm:group_IFT`. -/
theorem exists_noninjective_nonunique_at_lambda_zero :
    ∃ (Γ : ∀ _ : Fin 3, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (zStar : GroupSpace (fun _ : Fin 3 ↦ 2)) (I : Finset (Fin 3)),
      groupSupport zStar = I ∧
      ¬ Function.Injective (groupOpRestrict Γ I) ∧
      SatisfiesNullspaceCondition Γ I zStar ∧
      SatisfiesIC Γ I zStar ∧
      ∃ z₁ z₂ : GroupSpace (fun _ : Fin 3 ↦ 2),
        z₁ ≠ z₂ ∧
        IsGroupLassoMinimizer Γ (groupOp Γ zStar) 0 z₁ ∧
        IsGroupLassoMinimizer Γ (groupOp Γ zStar) 0 z₂ := by
  obtain ⟨hsupp, hni, hN, hIC⟩ := noninj_witness_props
  refine ⟨noninjGamma, noninjZStar, noninjI, hsupp, hni, hN, hIC,
    noninjZStar, noninjZStar + extendByZero noninjI noninjKerVec, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun z : GroupSpace (fun _ : Fin 3 ↦ 2) ↦ z 0 1) h
    have hext := extendByZero_apply_of_mem noninjKerVec (show (0 : Fin 3) ∈ noninjI by decide)
    simp only [PiLp.add_apply, hext] at h0; change e20 1 = e20 1 + e21 1 at h0
    simp [e20_apply, e21_apply] at h0
  · rw [isGroupLassoMinimizer_iff]; intro z'
    rw [groupLassoObj_def, groupLassoObj_def, zero_mul, zero_mul, zero_add, zero_add, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  · rw [isGroupLassoMinimizer_iff]; intro z'
    have hOp : groupOp noninjGamma (noninjZStar + extendByZero noninjI noninjKerVec) =
        groupOp noninjGamma noninjZStar := by
      rw [map_add, groupOp_extendByZero, noninj_groupOpRestrict_kerVec, add_zero]
    rw [groupLassoObj_def, groupLassoObj_def, hOp, zero_mul, zero_mul, zero_add, zero_add,
      sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity

end NonInjectiveWitness

/-! ### Erratum 1: Literal Full-Neighborhood Claim in Theorem 1 Fails -/

section Erratum1

private noncomputable def e1Col (b : E2) : E1 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ u 0 • b
      map_add' := fun u v ↦ by simp [add_smul]
      map_smul' := fun c u ↦ by simp [mul_smul] }

private noncomputable def err1Gamma : ∀ _ : Fin 2, E1 →L[ℝ] E2
  | 0 => e1Col e20 | 1 => e1Col e21

private lemma e1Col_adjoint_apply (b p : E2) : (e1Col b).adjoint p 0 = ⟪b, p⟫ := by
  have h := ContinuousLinearMap.adjoint_inner_left (e1Col b) e10 p
  rw [PiLp.inner_apply, Fin.sum_univ_one] at h; simp only [RCLike.inner_apply, conj_trivial] at h
  change e10 0 * (e1Col b).adjoint p 0 = ⟪p, e10 0 • b⟫ at h
  rw [e10_apply, one_mul, one_smul, real_inner_comm] at h; exact h

/-- Counterexample to the literal full-neighborhood claim in `thm:group_IFT`: under `(N)` and
`(IC)`, there is no full open neighborhood `0 < λ < ε`, `‖w‖ < ε` on which support stability holds
without a conical condition `‖w‖ / λ ≤ c`. Taking `λ = ε / 4` and `w = (0, ε / 2)` forces every
minimizer to violate `supp(z) = I`. -/
theorem erratum_thm1_no_full_neighborhood :
    ∃ (Γ : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (zStar : GroupSpace (fun _ : Fin 2 ↦ 1)) (I : Finset (Fin 2)),
      groupSupport zStar = I ∧
      SatisfiesNullspaceCondition Γ I zStar ∧
      SatisfiesIC Γ I zStar ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (lam : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
          0 < lam ∧ lam < ε ∧ ‖w‖ < ε ∧
          ∀ z : GroupSpace (fun _ : Fin 2 ↦ 1),
            IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam z →
            groupSupport z ≠ I := by
  have huniv : (Finset.univ : Finset singleI) = {⟨0, by decide⟩} := by decide
  refine ⟨err1Gamma, singleZStar, singleI, single_support, ?_, ?_, ?_⟩
  · rw [satisfiesNullspaceCondition_iff]; intro v hv_op _
    rw [groupOpRestrict_apply, huniv, Finset.sum_singleton] at hv_op
    have h0 : v ⟨0, by decide⟩ 0 = 0 := by
      have := congrArg (fun x : E2 ↦ x 0) hv_op
      change (v ⟨0, by decide⟩ 0 • e20) 0 = 0 at this; simpa [e20_apply] using this
    ext ⟨i, hi⟩ k; fin_cases i
    · fin_cases k; exact h0
    · simp [singleI] at hi
  · refine (satisfiesIC_of_mem_range err1Gamma (p := e20) ?_ ?_ ?_).2
    · intro i hi; fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, groupSign_apply]
        ext k; fin_cases k; rw [show (⟨0, by decide⟩ : Fin 1) = 0 from rfl]
        change (e1Col e20).adjoint e20 0 = ((‖e10‖)⁻¹ • e10) 0
        rw [e1Col_adjoint_apply, inner_e2_e20, norm_e10, inv_one, one_smul, e10_apply, e20_apply]
        rfl
      · simp [singleI] at hi
    · refine ⟨restrictToSupport singleI singleZStar, ?_⟩
      change groupOpRestrict err1Gamma singleI (restrictToSupport singleI singleZStar) = e20
      rw [groupOpRestrict_apply, huniv, Finset.sum_singleton, restrictToSupport_apply]
      change e10 0 • e20 = e20; rw [e10_apply, one_smul]
    · intro i hi; fin_cases i
      · simp [singleI] at hi
      · change ‖(e1Col e21).adjoint e20‖ < 1
        rw [norm_e1, e1Col_adjoint_apply, inner_e2_e21, e20_apply]; norm_num
  · intro ε hε
    refine ⟨ε / 4, (ε / 2) • e21, by linarith, by linarith, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_e21, mul_one]; linarith
    · intro z hmin hsupp
      have hsub := (isGroupLassoMinimizer_iff_kkt err1Gamma _ (by linarith) z).mp hmin
      have hbound := ((isGroupLassoSubgrad_iff _ _).mp hsub).2 1
      rw [groupOp_adjoint_apply] at hbound
      have hz1 : z 1 = 0 := by
        by_contra hne
        have hmem : (1 : Fin 2) ∈ groupSupport z := mem_groupSupport.mpr hne
        rw [hsupp] at hmem; simp [singleI] at hmem
      have hOpZStar : groupOp err1Gamma singleZStar = e20 := by
        rw [groupOp_apply, Fin.sum_univ_two]
        change e10 0 • e20 + (0 : E1) 0 • e21 = e20; simp [e10_apply]
      have hOpZ : groupOp err1Gamma z = z 0 0 • e20 := by
        rw [groupOp_apply, Fin.sum_univ_two, hz1]
        change z 0 0 • e20 + (0 : E1) 0 • e21 = z 0 0 • e20; simp
      have hcoord1 : ((ε / 4)⁻¹ • (groupOp err1Gamma singleZStar + (ε / 2) • e21 -
          groupOp err1Gamma z)) 1 = 2 := by
        rw [hOpZStar, hOpZ]; simp [e20_apply, e21_apply]; field_simp [hε.ne']; norm_num
      have hnorm_eq : ‖(err1Gamma 1).adjoint ((ε / 4)⁻¹ • (groupOp err1Gamma singleZStar +
          (ε / 2) • e21 - groupOp err1Gamma z))‖ = 2 := by
        rw [norm_e1]; change |(e1Col e21).adjoint _ 0| = 2
        rw [e1Col_adjoint_apply, inner_e2_e21, hcoord1]; norm_num
      linarith

end Erratum1

/-! ### Erratum 2: Literal `max` Bound in Theorem 2 and Proposition 2 Fails -/

section Erratum2

private noncomputable def err2Atom : Fin 1 → ℝ → E2 :=
  fun _ x ↦ Real.exp (-x ^ 2 / 2) • e20 + ((1 / 2 : ℝ) * Real.sin x) • e21

private noncomputable def err2H : ℝ := 200 * Real.pi + Real.pi / 2
private noncomputable def err2Grid (i : Fin 2) : ℝ := if i = 0 then 0 else err2H

private lemma sin_err2H : Real.sin err2H = 1 := by
  have hrew : err2H = Real.pi / 2 + (100 : ℕ) * (2 * Real.pi) := by
    simp only [err2H, Nat.cast_ofNat]; ring
  rw [hrew, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

private lemma err2H_gt_600 : (600 : ℝ) < err2H := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; simp only [err2H]; linarith

private lemma contDiff_err2Atom (k : Fin 1) : ContDiff ℝ 2 (err2Atom k) :=
  (((Real.contDiff_exp (n := 2)).comp (((contDiff_id.pow 2).neg).div_const 2)).smul
    contDiff_const).add ((contDiff_const.mul (Real.contDiff_sin (n := 2))).smul contDiff_const)

private lemma hasDerivAt_exp_neg_half_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert (((hasDerivAt_pow 2 x).neg).div_const 2) using 1; ring
  simpa [mul_comm] using h1.exp

private lemma deriv_err2Atom (x : ℝ) :
    deriv (err2Atom 0) x =
      (-x * Real.exp (-x ^ 2 / 2)) • e20 + ((1 / 2 : ℝ) * Real.cos x) • e21 :=
  (((hasDerivAt_exp_neg_half_sq x).smul_const e20).add
    (((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)).smul_const e21)).deriv

private lemma iteratedDeriv_two_err2Atom (x : ℝ) :
    iteratedDeriv 2 (err2Atom 0) x =
      ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) • e20 + (-(1 / 2 : ℝ) * Real.sin x) • e21 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_err2Atom]
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).fun_neg
  have h1 : HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-t ^ 2 / 2))
      ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) x := by
    convert hneg.mul (hasDerivAt_exp_neg_half_sq x) using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos t) (-(1 / 2 : ℝ) * Real.sin x) x := by
    convert (Real.hasDerivAt_cos x).const_mul (1 / 2 : ℝ) using 1; ring
  exact ((h1.smul_const e20).add (h2.smul_const e21)).deriv

private lemma err2_atom_norm_bounds (x : ℝ) :
    ‖err2Atom 0 x‖ ^ 2 ≤ 2 ∧ ‖deriv (err2Atom 0) x‖ ^ 2 ≤ 2 ∧
      ‖iteratedDeriv 2 (err2Atom 0) x‖ ^ 2 ≤ 4 := by
  have hexp_inv : Real.exp (-x ^ 2 / 2) ^ 2 = (Real.exp (x ^ 2))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · change ‖Real.exp (-x ^ 2 / 2) • e20 + ((1 / 2 : ℝ) * Real.sin x) • e21‖ ^ 2 ≤ 2
    rw [norm_sq_e2_combo]
    have hle := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x] : -x ^ 2 / 2 ≤ 0)
    nlinarith [Real.exp_pos (-x ^ 2 / 2), Real.sin_sq_le_one x]
  · rw [deriv_err2Atom, norm_sq_e2_combo]
    have hsq : (-x * Real.exp (-x ^ 2 / 2)) ^ 2 ≤ 1 := by
      calc (-x * Real.exp (-x ^ 2 / 2)) ^ 2 = x ^ 2 * (Real.exp (x ^ 2))⁻¹ := by
            rw [← hexp_inv]; ring
        _ ≤ 1 := by
          rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; linarith [Real.add_one_le_exp (x ^ 2)]
    nlinarith [Real.cos_sq_le_one x]
  · rw [iteratedDeriv_two_err2Atom, norm_sq_e2_combo]
    have hsq : ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) ^ 2 ≤ 2 := by
      calc ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) ^ 2
            = (x ^ 2 - 1) ^ 2 * (Real.exp (x ^ 2))⁻¹ := by rw [← hexp_inv]; ring
        _ ≤ 2 := by
          rw [mul_inv_le_iff₀ (Real.exp_pos _)]
          nlinarith [exp_ge_poly_two (sq_nonneg x), sq_nonneg x]
    nlinarith [Real.sin_sq_le_one x]

private lemma err2_dualCert_formula (x : ℝ) :
    dualCertificateFn err2Atom e20 x = Real.exp (-x ^ 2) := by
  rw [dualCertificateFn_eq_sum, Fin.sum_univ_one]
  change ⟪Real.exp (-x ^ 2 / 2) • e20 + ((1 / 2 : ℝ) * Real.sin x) • e21, e20⟫ ^ 2 =
    Real.exp (-x ^ 2)
  rw [real_inner_comm, inner_e2_e20, (e2_decomp _ _).1, ← Real.exp_nat_mul]; congr 1; ring

private lemma err2_exp_neg_sq_deriv (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (-t ^ 2)) x = -2 * x * Real.exp (-x ^ 2) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * x) x := by
    convert (hasDerivAt_pow 2 x).neg using 1; ring
  linarith [h1.exp.deriv]

private lemma err2_exp_neg_sq_iteratedDeriv_two (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (-t ^ 2)) x = (4 * x ^ 2 - 2) * Real.exp (-x ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext err2_exp_neg_sq_deriv]
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * x) x := by
      convert (hasDerivAt_pow 2 x).neg using 1; ring
    convert hp.exp using 1; ring
  convert (h1.mul h2).deriv using 1; ring

/-- Counterexample to the literal `max` radius in `thm:nondegen` and `thm:stability1`: replacing
`min` by `max` in the perturbation radius allows `(λ, w)` with `‖w‖ / λ = 3` (which satisfies the
literal `max` inequality when the grid spacing `h` is large) while destroying support recovery. -/
theorem erratum_thm2_literal_max_fails :
    ∃ (γ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2)) (xGrid : Fin 2 → ℝ)
      (zStar : GroupSpace (fun _ : Fin 2 ↦ 1)) (I : Finset (Fin 2))
      (B₀ B₁ B₂ ε₁ M r μ δ₂ h : ℝ),
      let Γ := discretizedGamma γ xGrid
      let p₀ := preCertificate Γ I zStar
      (∀ k : Fin 1, ContDiff ℝ 2 (γ k)) ∧
      groupSupport zStar = I ∧
      SatisfiesNullspaceCondition Γ I zStar ∧
      SatisfiesIC Γ I zStar ∧
      (∀ x : ℝ, dualCertificateFn γ p₀ x = Real.exp (-x ^ 2)) ∧
      0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂ ∧ 0 < M ∧ 0 < r ∧ 0 < μ ∧ 0 < δ₂ ∧ δ₂ < 1 ∧ 0 < ε₁ ∧
      (∀ x : ℝ, ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀) ∧
      (∀ x : ℝ, ‖(discretizedBlockOp γ x).comp
        (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁) ∧
      (∀ x : ℝ, ‖discretizedBlockDerivOp γ 2 x‖ ^ 2 +
        ‖discretizedBlockDerivOp γ 1 x‖ ^ 2 ≤ B₂) ∧
      (∀ x : ℝ, ‖(discretizedBlockOp γ x).comp
        (discretizedBlockDerivOp γ 2 x).adjoint‖ +
        ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂) ∧
      (∀ i ∈ I, |deriv (dualCertificateFn γ p₀) (xGrid i)| ≤ ε₁) ∧
      (∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
        iteratedDeriv 2 (dualCertificateFn γ p₀) x ≤ -M) ∧
      (∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
        dualCertificateFn γ p₀ x < 1 - μ) ∧
      |xGrid 1 - xGrid 0| = h ∧
      (∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|) ∧
      ε₁ / (M * (1 - δ₂)) < h / 2 ∧
      (∀ i : I, (1 : ℝ) ≤ ‖zStar i.1‖) ∧
      ∀ C : ℝ, 0 < C →
        ∃ (lam : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
          0 < lam ∧
          ‖w‖ / lam +
              (2 * C *
                ‖(groupOpRestrict Γ I).moorePenrose
                  (groupOpRestrict_isClosed_range Γ I)‖ / 1) * lam <
            (1 + 2 * ‖p₀‖)⁻¹ *
              max (μ / B₀) (max (δ₂ * M / B₂) ((M * (1 - δ₂) * (h / 2) - ε₁) / B₁)) ∧
          ∀ z : GroupSpace (fun _ : Fin 2 ↦ 1),
            IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam z →
            groupSupport z ≠ I := by
  have huniv : (Finset.univ : Finset singleI) = {⟨0, by decide⟩} := by decide
  set Γ := discretizedGamma err2Atom err2Grid
  have hp0_ic : preCertificate Γ singleI singleZStar = e20 ∧
      SatisfiesIC Γ singleI singleZStar := by
    refine satisfiesIC_of_mem_range Γ (p := e20) ?_ ?_ ?_
    · intro i hi; fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        ext k; fin_cases k; rw [show (⟨0, by decide⟩ : Fin 1) = 0 from rfl]
        simp only [Γ, discretizedGamma_apply, discretizedBlockOp_adjoint_apply, groupSign_apply]
        change ⟪err2Atom 0 0, e20⟫ = ((‖e10‖)⁻¹ • e10) 0
        simp [err2Atom, norm_e20, norm_e10, e10_apply]
      · simp [singleI] at hi
    · refine ⟨restrictToSupport singleI singleZStar, ?_⟩
      change groupOpRestrict Γ singleI (restrictToSupport singleI singleZStar) = e20
      rw [groupOpRestrict_apply, huniv, Finset.sum_singleton]
      simp only [Γ, discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_one,
        restrictToSupport_apply]
      change e10 0 • err2Atom 0 0 = e20; simp [err2Atom, e10_apply]
    · intro i hi; fin_cases i
      · simp [singleI] at hi
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        simp only [Γ, discretizedGamma_apply, norm_e1, discretizedBlockOp_adjoint_apply]
        have hinner : ⟪err2Atom 0 (err2Grid 1), e20⟫ = Real.exp (-err2H ^ 2 / 2) := by
          simp only [err2Grid, one_ne_zero, ↓reduceIte]
          rw [real_inner_comm, inner_e2_e20]; exact (e2_decomp _ _).1
        rw [hinner, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; nlinarith [err2H_gt_600]
  have hp0 : preCertificate Γ singleI singleZStar = e20 := hp0_ic.1
  refine ⟨err2Atom, err2Grid, singleZStar, singleI, 2, 2, 6, 1 / 10, 1 / 2, 1 / 2, 1 / 5, 1 / 2,
    err2H, contDiff_err2Atom, single_support, ?_, hp0_ic.2,
    fun x ↦ by rw [hp0, err2_dualCert_formula], by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by linarith [err2H_gt_600], ?_, ?_⟩
  · rw [satisfiesNullspaceCondition_iff]; intro v hv_op _
    rw [groupOpRestrict_apply, huniv, Finset.sum_singleton, discretizedGamma_apply,
      discretizedBlockOp_apply, Fin.sum_univ_one] at hv_op
    have h0 : v ⟨0, by decide⟩ 0 = 0 := by
      have := congrArg (fun x : E2 ↦ x 0) hv_op; simpa [err2Grid, err2Atom, e20_apply] using this
    ext ⟨i, hi⟩ k; fin_cases i
    · fin_cases k; exact h0
    · simp [singleI] at hi
  · intro x
    have h1 := opNorm_discretizedBlockOp_one_adjoint_le err2Atom x
    nlinarith [(err2_atom_norm_bounds x).1, norm_nonneg (discretizedBlockOp err2Atom x).adjoint,
      norm_nonneg (err2Atom 0 x)]
  · intro x
    have h0 := opNorm_discretizedBlockOp_one_le err2Atom x
    have h1 : ‖(discretizedBlockDerivOp err2Atom 1 x).adjoint‖ ≤ ‖deriv (err2Atom 0) x‖ := by
      simpa [discretizedBlockDerivOp_def, iteratedDeriv_one] using
        opNorm_discretizedBlockOp_one_adjoint_le (fun k ↦ iteratedDeriv 1 (err2Atom k)) x
    have hprod : ‖err2Atom 0 x‖ * ‖deriv (err2Atom 0) x‖ ≤ 2 := by
      nlinarith [(err2_atom_norm_bounds x).1, (err2_atom_norm_bounds x).2.1,
        sq_nonneg (‖err2Atom 0 x‖ - ‖deriv (err2Atom 0) x‖)]
    exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (le_trans (mul_le_mul h0 h1 (norm_nonneg _) (norm_nonneg _)) hprod)
  · intro x
    obtain ⟨_, hb1, hb2⟩ := err2_atom_norm_bounds x
    have h1 : ‖discretizedBlockDerivOp err2Atom 1 x‖ ≤ ‖deriv (err2Atom 0) x‖ := by
      simpa [discretizedBlockDerivOp_def, iteratedDeriv_one] using
        opNorm_discretizedBlockOp_one_le (fun k ↦ iteratedDeriv 1 (err2Atom k)) x
    have h2 : ‖discretizedBlockDerivOp err2Atom 2 x‖ ≤
        ‖iteratedDeriv 2 (err2Atom 0) x‖ := by
      simpa [discretizedBlockDerivOp_def] using
        opNorm_discretizedBlockOp_one_le (fun k ↦ iteratedDeriv 2 (err2Atom k)) x
    have hsq1 : ‖discretizedBlockDerivOp err2Atom 1 x‖ ^ 2 ≤ 2 := by
      nlinarith [norm_nonneg (deriv (err2Atom 0) x),
        norm_nonneg (discretizedBlockDerivOp err2Atom 1 x)]
    have hsq2 : ‖discretizedBlockDerivOp err2Atom 2 x‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (iteratedDeriv 2 (err2Atom 0) x),
        norm_nonneg (discretizedBlockDerivOp err2Atom 2 x)]
    linarith
  · intro x
    obtain ⟨hb0, hb1, hb2⟩ := err2_atom_norm_bounds x
    have h0 := opNorm_discretizedBlockOp_one_le err2Atom x
    have h1 : ‖(discretizedBlockDerivOp err2Atom 1 x).adjoint‖ ≤ ‖deriv (err2Atom 0) x‖ := by
      simpa [discretizedBlockDerivOp_def, iteratedDeriv_one] using
        opNorm_discretizedBlockOp_one_adjoint_le (fun k ↦ iteratedDeriv 1 (err2Atom k)) x
    have h2 : ‖(discretizedBlockDerivOp err2Atom 2 x).adjoint‖ ≤
        ‖iteratedDeriv 2 (err2Atom 0) x‖ := by
      simpa [discretizedBlockDerivOp_def] using
        opNorm_discretizedBlockOp_one_adjoint_le (fun k ↦ iteratedDeriv 2 (err2Atom k)) x
    have hprod2 : ‖err2Atom 0 x‖ * ‖iteratedDeriv 2 (err2Atom 0) x‖ ≤ 4 := by
      nlinarith [norm_nonneg (err2Atom 0 x), norm_nonneg (iteratedDeriv 2 (err2Atom 0) x)]
    have hterm1 : ‖(discretizedBlockOp err2Atom x).comp
        (discretizedBlockDerivOp err2Atom 2 x).adjoint‖ ≤ 4 :=
      le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (le_trans (mul_le_mul h0 h2 (norm_nonneg _) (norm_nonneg _)) hprod2)
    have hterm2 : ‖(discretizedBlockDerivOp err2Atom 1 x).adjoint‖ ^ 2 ≤ 2 := by
      nlinarith [norm_nonneg (deriv (err2Atom 0) x),
        norm_nonneg (discretizedBlockDerivOp err2Atom 1 x).adjoint]
    linarith
  · intro i hi; rw [Finset.mem_singleton.mp hi, hp0, funext err2_dualCert_formula,
      err2_exp_neg_sq_deriv]; simp [err2Grid]
  · intro i hi x hx
    rw [Finset.mem_singleton.mp hi] at hx
    rw [hp0, funext err2_dualCert_formula, err2_exp_neg_sq_iteratedDeriv_two]
    simp only [err2Grid, ↓reduceIte, zero_sub, zero_add, Set.mem_Icc] at hx
    have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hexp_le : Real.exp (x ^ 2) ≤ 2 := by
      have h1 : Real.exp (x ^ 2) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-x ^ 2) := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.exp_pos _) hexp_le
    nlinarith
  · intro x hfar
    rw [hp0, err2_dualCert_formula]
    have hx : x ∉ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      simpa [err2Grid] using hfar 0 (by decide)
    have hxsq : (1 / 4 : ℝ) < x ^ 2 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt <;> nlinarith
    have hexp_gt : (5 / 4 : ℝ) < Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
    rw [Real.exp_neg]
    have hinv : (Real.exp (x ^ 2))⁻¹ < (5 / 4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp_gt
    linarith [show (5 / 4 : ℝ)⁻¹ = 4 / 5 by norm_num]
  · simp only [err2Grid, one_ne_zero, ↓reduceIte, sub_zero]
    rw [abs_of_pos (by linarith [err2H_gt_600])]
  · intro i hi j hj; rw [Finset.mem_singleton.mp hi]; fin_cases j
    · simp [singleI] at hj
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      simp only [err2Grid, one_ne_zero, ↓reduceIte, sub_zero]
      rw [abs_of_pos (by linarith [err2H_gt_600])]
  · rintro ⟨i, hi⟩; have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0; change (1 : ℝ) ≤ ‖e10‖; rw [norm_e10]
  · intro C hC
    set K : ℝ := 2 * C *
      ‖(groupOpRestrict Γ singleI).moorePenrose (groupOpRestrict_isClosed_range Γ singleI)‖
    have hK_nonneg : 0 ≤ K := by positivity
    set lam : ℝ := (K + 1)⁻¹
    have hlam_pos : 0 < lam := inv_pos.mpr (by linarith)
    refine ⟨lam, (3 * lam) • e21, hlam_pos, ?_, ?_⟩
    · have hnorm_w : ‖(3 * lam) • e21‖ / lam = 3 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_e21, mul_one]
        field_simp [hlam_pos.ne']
      have hKlam : (K / 1) * lam < 1 := by
        rw [div_one]; change K * (K + 1)⁻¹ < 1
        rw [mul_inv_lt_iff₀ (by linarith), one_mul]; linarith
      rw [hp0, norm_e20, hnorm_w]
      have hmax : (1 / 2 * (1 - 1 / 2) * (err2H / 2) - 1 / 10) / 2 ≤
          max ((1 / 5 : ℝ) / 2)
            (max ((1 / 2) * (1 / 2) / 6) ((1 / 2 * (1 - 1 / 2) * (err2H / 2) - 1 / 10) / 2)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hstep := mul_le_mul_of_nonneg_left hmax
        (by positivity : (0 : ℝ) ≤ (1 + 2 * (1 : ℝ))⁻¹)
      linarith [err2H_gt_600]
    · intro z hmin hsupp
      have hsub := (isGroupLassoMinimizer_iff_kkt Γ _ hlam_pos z).mp hmin
      have hnorm := ((isGroupLassoSubgrad_iff _ _).mp hsub).2
      set p : E2 := lam⁻¹ • (groupOp Γ singleZStar + (3 * lam) • e21 - groupOp Γ z)
      have hp0_le : |p 0| ≤ 1 := by
        have h0 := hnorm 0
        simp only [Γ, groupOp_adjoint_apply, discretizedGamma_apply, norm_e1,
          discretizedBlockOp_adjoint_apply] at h0
        have hinner0 : ⟪err2Atom 0 (err2Grid 0), p⟫ = p 0 := by
          simp [err2Grid, err2Atom, inner_e2_e20]
        rwa [hinner0] at h0
      have hz1 : z 1 = 0 := by
        by_contra hne
        have hmem : (1 : Fin 2) ∈ groupSupport z := mem_groupSupport.mpr hne
        rw [hsupp] at hmem; simp [singleI] at hmem
      have hOpZStar : groupOp Γ singleZStar = e20 := by
        rw [groupOp_apply, Fin.sum_univ_two]
        simp only [Γ, discretizedGamma_apply, err2Grid, ↓reduceIte, one_ne_zero]
        change discretizedBlockOp err2Atom 0 e10 + discretizedBlockOp err2Atom err2H 0 = e20
        rw [map_zero, add_zero, discretizedBlockOp_apply, Fin.sum_univ_one]
        simp [err2Atom, e10_apply]
      have hOpZ : groupOp Γ z = z 0 0 • e20 := by
        rw [groupOp_apply, Fin.sum_univ_two, hz1]
        simp only [Γ, discretizedGamma_apply, err2Grid, ↓reduceIte, one_ne_zero]
        rw [map_zero, add_zero, discretizedBlockOp_apply, Fin.sum_univ_one]; simp [err2Atom]
      have hp1 : p 1 = 3 := by
        simp only [p, hOpZStar, hOpZ]; simp [e20_apply, e21_apply]; field_simp [hlam_pos.ne']
      have h1 := hnorm 1
      simp only [Γ, groupOp_adjoint_apply, discretizedGamma_apply, norm_e1,
        discretizedBlockOp_adjoint_apply] at h1
      have hinner1 : ⟪err2Atom 0 (err2Grid 1), p⟫ = Real.exp (-err2H ^ 2 / 2) * p 0 + 3 / 2 := by
        simp only [err2Grid, one_ne_zero, ↓reduceIte]
        change ⟪Real.exp (-err2H ^ 2 / 2) • e20 + ((1 / 2 : ℝ) * Real.sin err2H) • e21, p⟫ = _
        rw [sin_err2H, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial,
          conj_trivial, inner_e2_e20, inner_e2_e21, hp1]; ring
      have hexp_small : Real.exp (-err2H ^ 2 / 2) < 1 / 4 := by
        have hgt4 : (4 : ℝ) < Real.exp (err2H ^ 2 / 2) := by
          nlinarith [Real.add_one_le_exp (err2H ^ 2 / 2), err2H_gt_600]
        rw [show -err2H ^ 2 / 2 = -(err2H ^ 2 / 2) by ring, Real.exp_neg]
        exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; linarith)
      have hterm : |Real.exp (-err2H ^ 2 / 2) * p 0| < 1 / 4 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; nlinarith [Real.exp_pos (-err2H ^ 2 / 2)]
      have hgt1 : 1 < ⟪err2Atom 0 (err2Grid 1), p⟫ := by
        rw [hinner1]; linarith [(abs_lt.mp hterm).1]
      linarith [le_abs_self ⟪err2Atom 0 (err2Grid 1), p⟫]

end Erratum2

/-! ### Erratum 3: Missing Factor of `2` in Lemma `lem:lipschitz_p` -/

section Erratum3

private noncomputable def err3Atom : Fin 1 → ℝ → ℝ := fun _ x ↦ Real.sin x

private lemma err3_dualCert (p x : ℝ) :
    dualCertificateFn err3Atom p x = p ^ 2 * Real.sin x ^ 2 := by
  rw [dualCertificateFn_eq_sum, Fin.sum_univ_one]
  simp only [err3Atom, RCLike.inner_apply, conj_trivial]; ring

private lemma err3_deriv_dualCert (p x : ℝ) :
    deriv (dualCertificateFn err3Atom p) x = 2 * p ^ 2 * Real.sin x * Real.cos x := by
  rw [funext (err3_dualCert p)]
  convert (((Real.hasDerivAt_sin x).pow 2).const_mul (p ^ 2)).deriv using 1; ring

private lemma err3_iteratedDeriv_two_dualCert (p x : ℝ) :
    iteratedDeriv 2 (dualCertificateFn err3Atom p) x =
      2 * p ^ 2 * (Real.cos x ^ 2 - Real.sin x ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (err3_deriv_dualCert p)]
  have heq : (fun t : ℝ ↦ 2 * p ^ 2 * Real.sin t * Real.cos t) =
      fun t : ℝ ↦ (2 * p ^ 2) * (Real.sin t * Real.cos t) := by ext t; ring
  rw [heq]
  convert (((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).const_mul (2 * p ^ 2)).deriv
    using 1; ring

/-- Counterexample to the literal factor-1 derivative perturbation bounds in `lem:lipschitz_p`:
for `γ(x) = sin x` on `H = ℝ`, the sharp uniform bounds are `B₁ = 1/2` and `B₂ = 1`, yet for
`p₀ = 1` and `p = 2` (`‖p - p₀‖ = 1`), `|f'(π/4) - f₀'(π/4)| = 3 > 3/2 = B₁ (1 + 2‖p₀‖) ‖p - p₀‖`
and `|f''(0) - f₀''(0)| = 6 > 3 = B₂ (1 + 2‖p₀‖) ‖p - p₀‖`, showing that the factor `2` is
necessary. -/
theorem erratum_lem_lipschitz_p_missing_factor_two :
    let γ : Fin 1 → ℝ → ℝ := fun _ x ↦ Real.sin x
    let p₀ : ℝ := 1
    let p : ℝ := 2
    (∀ k : Fin 1, ContDiff ℝ 2 (γ k)) ∧
    (∀ x : ℝ, ‖(discretizedBlockOp γ x).comp
      (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ 1 / 2) ∧
    (∀ x : ℝ, ‖(discretizedBlockOp γ x).comp
      (discretizedBlockDerivOp γ 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ 1) ∧
    ‖p - p₀‖ ≤ 1 ∧
    |deriv (dualCertificateFn γ p) (Real.pi / 4) -
      deriv (dualCertificateFn γ p₀) (Real.pi / 4)| = 3 ∧
    (1 / 2 : ℝ) * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ <
      |deriv (dualCertificateFn γ p) (Real.pi / 4) -
        deriv (dualCertificateFn γ p₀) (Real.pi / 4)| ∧
    |iteratedDeriv 2 (dualCertificateFn γ p) 0 -
      iteratedDeriv 2 (dualCertificateFn γ p₀) 0| = 6 ∧
    (1 : ℝ) * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ <
      |iteratedDeriv 2 (dualCertificateFn γ p) 0 -
        iteratedDeriv 2 (dualCertificateFn γ p₀) 0| := by
  have hd1 : ∀ x : ℝ, iteratedDeriv 1 (err3Atom 0) x = Real.cos x := fun x ↦ by
    rw [iteratedDeriv_one]; exact congrFun Real.deriv_sin x
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 (err3Atom 0) x = -Real.sin x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (deriv Real.sin) x = -Real.sin x
    rw [Real.deriv_sin]; exact Real.deriv_cos
  have hB1 : ∀ x : ℝ, ‖(discretizedBlockOp err3Atom x).comp
      (discretizedBlockDerivOp err3Atom 1 x).adjoint‖ ≤ 1 / 2 := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, discretizedBlockOp_apply, Fin.sum_univ_one,
      discretizedBlockDerivOp_adjoint_apply, hd1]
    simp only [err3Atom, RCLike.inner_apply, conj_trivial, smul_eq_mul, Real.norm_eq_abs]
    have hmul : |v * Real.cos x * Real.sin x| = |Real.sin x * Real.cos x| * |v| := by
      rw [← abs_mul]; congr 1; ring
    have hsc : |Real.sin x * Real.cos x| ≤ 1 / 2 := by
      have h2 : 2 * (Real.sin x * Real.cos x) = Real.sin (2 * x) := by rw [Real.sin_two_mul]; ring
      have habs : |Real.sin (2 * x)| ≤ 1 := Real.abs_sin_le_one (2 * x)
      rw [← h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs; linarith
    rw [hmul]; exact mul_le_mul_of_nonneg_right hsc (abs_nonneg v)
  have hB2 : ∀ x : ℝ, ‖(discretizedBlockOp err3Atom x).comp
      (discretizedBlockDerivOp err3Atom 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp err3Atom 1 x).adjoint‖ ^ 2 ≤ 1 := fun x ↦ by
    have ht1 : ‖(discretizedBlockOp err3Atom x).comp
        (discretizedBlockDerivOp err3Atom 2 x).adjoint‖ ≤ Real.sin x ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, discretizedBlockOp_apply, Fin.sum_univ_one,
        discretizedBlockDerivOp_adjoint_apply, hd2]
      simp only [err3Atom, RCLike.inner_apply, conj_trivial, smul_eq_mul, Real.norm_eq_abs]
      rw [show v * -Real.sin x * Real.sin x = -(Real.sin x ^ 2) * v by ring,
        abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have ht2 : ‖(discretizedBlockDerivOp err3Atom 1 x).adjoint‖ ≤ |Real.cos x| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
      rw [norm_e1, discretizedBlockDerivOp_adjoint_apply, hd1]
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]; rw [abs_mul, mul_comm]
    have ht2sq : ‖(discretizedBlockDerivOp err3Atom 1 x).adjoint‖ ^ 2 ≤ Real.cos x ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ht2 2; rwa [sq_abs] at this
    linarith [Real.sin_sq_add_cos_sq x]
  have hderiv_diff : |deriv (dualCertificateFn err3Atom 2) (Real.pi / 4) -
      deriv (dualCertificateFn err3Atom 1) (Real.pi / 4)| = 3 := by
    rw [err3_deriv_dualCert, err3_deriv_dualCert, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hval : 2 * (2 : ℝ) ^ 2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) -
        2 * (1 : ℝ) ^ 2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 3 := by
      linear_combination 6 * hsq
    rw [hval]; norm_num
  have hhess_diff : |iteratedDeriv 2 (dualCertificateFn err3Atom 2) 0 -
      iteratedDeriv 2 (dualCertificateFn err3Atom 1) 0| = 6 := by
    rw [err3_iteratedDeriv_two_dualCert, err3_iteratedDeriv_two_dualCert,
      Real.cos_zero, Real.sin_zero]; norm_num
  refine ⟨fun _ ↦ Real.contDiff_sin (n := 2), hB1, hB2, by norm_num, hderiv_diff, ?_,
    hhess_diff, ?_⟩
  · change (1 / 2 : ℝ) * (1 + 2 * ‖(1 : ℝ)‖) * ‖(2 : ℝ) - 1‖ <
      |deriv (dualCertificateFn err3Atom 2) (Real.pi / 4) -
        deriv (dualCertificateFn err3Atom 1) (Real.pi / 4)|
    rw [hderiv_diff]; norm_num
  · change (1 : ℝ) * (1 + 2 * ‖(1 : ℝ)‖) * ‖(2 : ℝ) - 1‖ <
      |iteratedDeriv 2 (dualCertificateFn err3Atom 2) 0 -
        iteratedDeriv 2 (dualCertificateFn err3Atom 1) 0|
    rw [hhess_diff]; norm_num

end Erratum3

/-! ### Erratum 4: Missing `|κ''(0)|` Scaling in Lemma `lem:close` -/

section Erratum4

private def err4I : Finset (Fin 1) := Finset.univ
private def err4Grid : Fin 1 → ℝ := fun _ ↦ 0
private noncomputable def err4ZStar : GroupSpace (fun _ : Fin 1 ↦ 2) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (4 / 5 : ℝ) • e20 + (3 / 5 : ℝ) • e21
private noncomputable def err4W : GroupSubspace (fun _ : Fin 1 ↦ 2) err4I :=
  WithLp.toLp 2 fun _ : err4I ↦ (4 / 5 : ℝ) • e20 + (12 / 5 : ℝ) • e21

private lemma norm_err4ZStar : ‖err4ZStar 0‖ = 1 := by
  have h : ‖err4ZStar 0‖ ^ 2 = 1 ^ 2 := by
    change ‖(4 / 5 : ℝ) • e20 + (3 / 5 : ℝ) • e21‖ ^ 2 = 1 ^ 2
    rw [norm_sq_e2_combo]; norm_num
  nlinarith [norm_nonneg (err4ZStar 0)]

/-- Counterexample to the literal unscaled gradient identity in `lem:close`: for the Gaussian
deconvolution atom with `σ = 1/2` (`|κ''(0)| = 4`), single spike `I = {0}` at `x_0 = 0`,
`τ = 1/2`, and unit sign `(4/5, 3/5)`, the true derivative `f_0'(0)` equals `72/25` whereas the
literal unscaled right-hand side `2 (s_b / τ) (s_a + τ² η''(0))` equals `0`. -/
theorem erratum_lem_close_missing_scale :
    ∃ (I : Finset (Fin 1)) (xGrid : Fin 1 → ℝ) (zStar : GroupSpace (fun _ : Fin 1 ↦ 2))
      (w : GroupSubspace (fun _ : Fin 1 ↦ 2) I),
      let φ := gaussianAtom (1 / 2 : ℝ) (by positivity)
      let κ := gaussianKernel (1 / 2 : ℝ)
      let τ : ℝ := 1 / 2
      let Γ := discretizedGamma (srAtoms φ τ) xGrid
      let p₀ := preCertificate Γ I zStar
      let η : ℝ → ℝ := fun x ↦ ⟪φ x, p₀⟫
      IsTranslationInvariantKernel φ κ ∧
      ContDiff ℝ 2 φ ∧
      ContDiff ℝ 4 κ ∧
      iteratedDeriv 2 κ 0 < 0 ∧
      xGrid 0 = 0 ∧
      groupSupport zStar = I ∧
      groupSign zStar 0 0 = 4 / 5 ∧
      groupSign zStar 0 1 = 3 / 5 ∧
      gramRestrict Γ I w = groupSignOn (restrictToSupport I zStar) ∧
      p₀ = groupOpRestrict Γ I w ∧
      deriv (dualCertificateFn (srAtoms φ τ) p₀) 0 = 72 / 25 ∧
      2 * (groupSign zStar 0 1 / τ) *
        (groupSign zStar 0 0 + τ ^ 2 * iteratedDeriv 2 η 0) = 0 ∧
      deriv (dualCertificateFn (srAtoms φ τ) p₀) 0 ≠
        2 * (groupSign zStar 0 1 / τ) *
          (groupSign zStar 0 0 + τ ^ 2 * iteratedDeriv 2 η 0) := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  set φ := gaussianAtom (1 / 2 : ℝ) hσ
  set κ := gaussianKernel (1 / 2 : ℝ)
  set τ : ℝ := 1 / 2
  set Γ := discretizedGamma (srAtoms φ τ) err4Grid
  have hφ : IsTranslationInvariantKernel φ κ := isTranslationInvariantKernel_gaussianAtom hσ
  have hφ2 : ContDiff ℝ 2 φ := contDiff_two_gaussianAtom hσ
  have hκ4 : ContDiff ℝ 4 κ := contDiff_four_gaussianKernel (1 / 2)
  have hκ2c : ContDiff ℝ 2 κ := hκ4.of_le (by decide)
  have hκ0 : κ 0 = 1 := gaussianKernel_zero (1 / 2)
  have hκ2val : iteratedDeriv 2 κ 0 = -4 := by
    rw [iteratedDeriv_two_gaussianKernel_zero hσ]; norm_num
  have hκ2neg : iteratedDeriv 2 κ 0 < 0 := by linarith
  have hsqrt : Real.sqrt |iteratedDeriv 2 κ 0| = 2 := by
    rw [sqrt_abs_iteratedDeriv_two_gaussianKernel_zero hσ]; norm_num
  have heven : ∀ x, κ (-x) = κ x := gaussianKernel_neg (1 / 2)
  have hsupp : groupSupport err4ZStar = err4I := by
    ext i; rw [mem_groupSupport]; fin_cases i
    rw [show (⟨0, by decide⟩ : Fin 1) = 0 from rfl]
    refine ⟨fun _ ↦ Finset.mem_univ 0, fun _ h ↦ ?_⟩
    have hn := norm_err4ZStar; rw [h, norm_zero] at hn; norm_num at hn
  have hsign0 : groupSign err4ZStar 0 0 = 4 / 5 := by
    rw [groupSign_apply, norm_err4ZStar, inv_one, one_smul]; exact (e2_decomp _ _).1
  have hsign1 : groupSign err4ZStar 0 1 = 3 / 5 := by
    rw [groupSign_apply, norm_err4ZStar, inv_one, one_smul]; exact (e2_decomp _ _).2
  have h0mem : (0 : Fin 1) ∈ err4I := Finset.mem_univ 0
  have hw0 : err4W ⟨0, h0mem⟩ 0 = 4 / 5 := (e2_decomp (4 / 5) (12 / 5)).1
  have hw1 : err4W ⟨0, h0mem⟩ 1 = 12 / 5 := (e2_decomp (4 / 5) (12 / 5)).2
  have hOpW : groupOpRestrict Γ err4I err4W =
      (4 / 5 : ℝ) • φ 0 + (6 / 5 : ℝ) • normalizedDeriv φ 0 := by
    rw [groupOpRestrict_apply]
    have huniv : (Finset.univ : Finset err4I) = {⟨0, h0mem⟩} := by
      ext ⟨x, _⟩; fin_cases x; simp
    rw [huniv, Finset.sum_singleton]
    change discretizedGamma (srAtoms φ τ) err4Grid 0 (err4W ⟨0, h0mem⟩) = _
    rw [discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_two,
      srAtoms_zero, srAtoms_one, hw0, hw1]
    change (4 / 5 : ℝ) • φ 0 + (12 / 5 : ℝ) • ((1 / 2 : ℝ) • normalizedDeriv φ 0) = _
    rw [smul_smul]; norm_num
  have hφ_in : ⟪φ 0, φ 0⟫ = 1 := by
    have := (isTranslationInvariantKernel_iff φ κ).mp hφ 0 0; rwa [sub_self, hκ0] at this
  have hφψ_in : ⟪φ 0, normalizedDeriv φ 0⟫ = 0 := by
    rw [inner_normalizedDeriv_right hφ hφ2 hκ2c hκ2neg 0 0, sub_self,
      normKernel_one_zero heven, neg_zero]
  have hψψ_in : ⟪normalizedDeriv φ 0, normalizedDeriv φ 0⟫ = 1 := by
    rw [inner_normalizedDeriv_normalizedDeriv hφ hφ2 hκ2c hκ2neg 0 0, sub_self,
      normKernel_two_zero hκ2neg, neg_neg]
  have hgram : gramRestrict Γ err4I err4W = groupSignOn (restrictToSupport err4I err4ZStar) := by
    ext ⟨i, hi⟩ k; fin_cases i
    have hi_eq : (⟨⟨0, by decide⟩, hi⟩ : err4I) = ⟨0, h0mem⟩ := rfl
    rw [hi_eq, gramRestrict_apply, groupOpRestrict_adjoint_apply, hOpW, groupSignOn_apply,
      restrictToSupport_apply, norm_err4ZStar, inv_one, one_smul]
    change (discretizedGamma (srAtoms φ τ) err4Grid 0).adjoint _ k = _
    rw [discretizedGamma_apply, discretizedBlockOp_adjoint_apply]
    fin_cases k
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, srAtoms_zero]
      change ⟪φ 0, (4 / 5 : ℝ) • φ 0 + (6 / 5 : ℝ) • normalizedDeriv φ 0⟫ =
        ((4 / 5 : ℝ) • e20 + (3 / 5 : ℝ) • e21) 0
      rw [inner_add_right, inner_smul_right, inner_smul_right, hφ_in, hφψ_in, (e2_decomp _ _).1]
      ring
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, srAtoms_one]
      change ⟪(1 / 2 : ℝ) • normalizedDeriv φ 0,
        (4 / 5 : ℝ) • φ 0 + (6 / 5 : ℝ) • normalizedDeriv φ 0⟫ =
        ((4 / 5 : ℝ) • e20 + (3 / 5 : ℝ) • e21) 1
      rw [inner_smul_left, conj_trivial, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (φ 0) (normalizedDeriv φ 0), hφψ_in, hψψ_in, (e2_decomp _ _).2]
      ring
  have hp0_eq : preCertificate Γ err4I err4ZStar = groupOpRestrict Γ err4I err4W :=
    preCertificate_eq_of_mem_range Γ (by rwa [← gramRestrict_apply]) ⟨err4W, rfl⟩
  set p₀ := preCertificate Γ err4I err4ZStar
  set η : ℝ → ℝ := fun x ↦ ⟪φ x, p₀⟫
  have heta_eq : η = fun x : ℝ ↦ (4 / 5 : ℝ) * κ x - (6 / 5 : ℝ) * normKernel κ 1 x := by
    ext x; have hφ' := (isTranslationInvariantKernel_iff φ κ).mp hφ
    change ⟪φ x, p₀⟫ = _
    rw [hp0_eq, hOpW, inner_add_right, inner_smul_right, inner_smul_right, hφ' x 0,
      inner_normalizedDeriv_right hφ hφ2 hκ2c hκ2neg x 0, sub_zero]; ring
  have hnk1_c2 : ContDiff ℝ 2 (normKernel κ 1) :=
    (contDiff_normKernel_le (m := 4) (j := 1) hκ4 (by decide)).of_le (by decide)
  have hnk2_c1 : ContDiff ℝ 1 (normKernel κ 2) :=
    (contDiff_normKernel_le (m := 4) (j := 2) hκ4 (by decide)).of_le (by decide)
  have heta2_val : iteratedDeriv 2 η 0 = -(16 / 5 : ℝ) := by
    rw [heta_eq, iteratedDeriv_fun_sub ((contDiff_const.mul hκ2c).contDiffAt)
        ((contDiff_const.mul hnk1_c2).contDiffAt),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hκ2val,
      iteratedDeriv_normKernel hκ2neg 2 1 0, normKernel_three_zero heven]; ring
  set g : ℝ → ℝ := fun x ↦ (2 / 5 : ℝ) * normKernel κ 1 x - (3 / 5 : ℝ) * normKernel κ 2 x
  have hcert_eq : dualCertificateFn (srAtoms φ τ) p₀ = fun x ↦ η x ^ 2 + g x ^ 2 := by
    ext x; rw [dualCertificateFn_eq_sum, Fin.sum_univ_two, srAtoms_zero, srAtoms_one]
    have hg_eq : ⟪τ • normalizedDeriv φ x, p₀⟫ = g x := by
      rw [hp0_eq, hOpW, inner_smul_left, conj_trivial, inner_add_right, inner_smul_right,
        inner_smul_right, inner_normalizedDeriv_left hφ hφ2 hκ2c hκ2neg x 0,
        inner_normalizedDeriv_normalizedDeriv hφ hφ2 hκ2c hκ2neg x 0, sub_zero]
      simp only [g, τ]; ring
    rw [hg_eq]
  have heta_d : DifferentiableAt ℝ η 0 := by
    rw [heta_eq]
    exact ((contDiff_const.mul hκ2c).sub (contDiff_const.mul hnk1_c2)).differentiable
      (by decide) 0
  have hg_d : DifferentiableAt ℝ g 0 :=
    ((contDiff_const.mul (hnk1_c2.of_le (by decide))).sub
      (contDiff_const.mul hnk2_c1)).differentiable (by decide) 0
  have heta0 : η 0 = 4 / 5 := by
    rw [heta_eq]; dsimp only; rw [hκ0, normKernel_one_zero heven]; ring
  have hg0 : g 0 = 3 / 5 := by
    simp only [g, normKernel_one_zero heven, normKernel_two_zero hκ2neg]; ring
  have hd_eta0 : deriv η 0 = 12 / 5 := by
    rw [heta_eq, deriv_fun_sub ((hκ2c.differentiable (by decide) 0).const_mul _)
        ((hnk1_c2.differentiable (by decide) 0).const_mul _),
      deriv_const_mul_field, deriv_const_mul_field, deriv_even_zero heven,
      deriv_normKernel hκ2neg 1 0, hsqrt, normKernel_two_zero hκ2neg]; ring
  have hd_g0 : deriv g 0 = -(4 / 5 : ℝ) := by
    simp only [g]
    rw [deriv_fun_sub ((hnk1_c2.differentiable (by decide) 0).const_mul _)
        ((hnk2_c1.differentiable (by decide) 0).const_mul _),
      deriv_const_mul_field, deriv_const_mul_field, deriv_normKernel hκ2neg 1 0,
      deriv_normKernel hκ2neg 2 0, hsqrt, normKernel_two_zero hκ2neg,
      normKernel_three_zero heven]; ring
  have hlhs : deriv (dualCertificateFn (srAtoms φ τ) p₀) 0 = 72 / 25 := by
    rw [hcert_eq]; have hsum := ((heta_d.hasDerivAt.pow 2).add (hg_d.hasDerivAt.pow 2)).deriv
    change deriv (η ^ 2 + g ^ 2) 0 = 72 / 25; rw [hsum, heta0, hd_eta0, hg0, hd_g0]; norm_num
  have hrhs : 2 * (groupSign err4ZStar 0 1 / τ) *
      (groupSign err4ZStar 0 0 + τ ^ 2 * iteratedDeriv 2 η 0) = 0 := by
    rw [hsign0, hsign1, heta2_val]; norm_num [τ]
  refine ⟨err4I, err4Grid, err4ZStar, err4W, hφ, hφ2, hκ4, hκ2neg, rfl, hsupp,
    hsign0, hsign1, hgram, hp0_eq, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

end Erratum4

/-! ### Erratum 5: `K_1''(0) = 0` in Remark 4 -/

section Erratum5

/-- For any `C⁴` even kernel `κ` with `κ(0) = 1`, `κ''(0) < 0`, and `0 < τ < 1`, the odd kernel
`K_1` satisfies `K_1''(0) = 0` (so `K_1''(0) < 0` fails), whereas
`K_0''(0) = 2 κ''(0) (1 - τ²) < 0`. -/
theorem erratum_remark4_K1_second_deriv {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    iteratedDeriv 2 (kernelK1 κ τ) 0 = 0 ∧
    ¬ (iteratedDeriv 2 (kernelK1 κ τ) 0 < 0) ∧
    iteratedDeriv 2 (kernelK0 κ τ) 0 < 0 := by
  have hK1 : iteratedDeriv 2 (kernelK1 κ τ) 0 = 0 := iteratedDeriv_two_kernelK1_zero heven τ
  have hK0 : iteratedDeriv 2 (kernelK0 κ τ) 0 = 2 * iteratedDeriv 2 κ 0 * (1 - τ ^ 2) :=
    iteratedDeriv_two_kernelK0_zero hκ heven hκ0 hκ2 τ
  refine ⟨hK1, by rw [hK1]; exact lt_irrefl 0, ?_⟩
  rw [hK0]; have h1 : 0 < 1 - τ ^ 2 := by nlinarith
  nlinarith

end Erratum5

/-! ### Erratum 7: Sign Typo in the Continuous Basis Pursuit Taylor Expansion -/

section Erratum7

/-- Counterexample to the literal Taylor expansion `η_V(0 - h) + (h / 2) η_V'(0 + h)`: for
`η_V(x) = 1 - x²` (which is `C⁴` with `η_V(0) = 1`, `η_V'(0) = 0`, `η_V'''(0) = 0`), the literal
expression equals `1 - 2 h²` and is not `1 + O(h⁴)` as `h → 0`, whereas the repaired expression
`η_V(0 - h) + (h / 2) η_V'(0 - h)` equals `1` identically. -/
theorem erratum_cbp_taylor_minus_arg :
    let ηV : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    ContDiff ℝ 4 ηV ∧
    ηV 0 = 1 ∧
    deriv ηV 0 = 0 ∧
    iteratedDeriv 3 ηV 0 = 0 ∧
    (∀ h : ℝ, ηV (0 - h) + (h / 2) * deriv ηV (0 + h) = 1 - 2 * h ^ 2) ∧
    (∀ h : ℝ, ηV (0 - h) + (h / 2) * deriv ηV (0 - h) = 1) ∧
    ¬ ((fun h : ℝ ↦ (ηV (0 - h) + (h / 2) * deriv ηV (0 + h)) - 1) =O[nhds 0]
      (fun h : ℝ ↦ h ^ 4)) := by
  let ηV : ℝ → ℝ := fun x ↦ 1 - x ^ 2
  have hcd : ContDiff ℝ 4 ηV := contDiff_const.sub (contDiff_id.pow 2)
  have hd1 : ∀ x : ℝ, deriv ηV x = -2 * x := fun x ↦ by
    convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).deriv using 1; ring
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 ηV x = -2 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]; simp
  have hd3 : iteratedDeriv 3 ηV 0 = 0 := by rw [iteratedDeriv_succ, funext hd2, deriv_const]
  have hlit : ∀ h : ℝ, ηV (0 - h) + (h / 2) * deriv ηV (0 + h) = 1 - 2 * h ^ 2 := fun h ↦ by
    rw [hd1]; simp only [ηV]; ring
  have hrep : ∀ h : ℝ, ηV (0 - h) + (h / 2) * deriv ηV (0 - h) = 1 := fun h ↦ by
    rw [hd1]; simp only [ηV]; ring
  refine ⟨hcd, by simp, by rw [hd1]; ring, hd3, hlit, hrep, ?_⟩
  intro hO
  rw [Asymptotics.isBigO_iff] at hO; rcases hO with ⟨C, hEv⟩
  rw [Metric.eventually_nhds_iff] at hEv; rcases hEv with ⟨δ, hδ, hbound⟩
  set h : ℝ := min (δ / 2) ((|C| + 1)⁻¹)
  have hh_pos : 0 < h := lt_min (by linarith) (inv_pos.mpr (by positivity))
  have hh_dist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hb := hbound hh_dist; rw [hlit h] at hb; simp only [Real.norm_eq_abs] at hb
  have hlhs : |1 - 2 * h ^ 2 - 1| = 2 * h ^ 2 := by
    rw [show 1 - 2 * h ^ 2 - 1 = -(2 * h ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  rw [hlhs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4)] at hb
  have hh_le_inv : h ≤ (|C| + 1)⁻¹ := min_le_right _ _
  have hpos : (0 : ℝ) < |C| + 1 := by positivity
  have hCh : |C| * h ≤ 1 := by
    have hmul : h * (|C| + 1) ≤ 1 := by
      simpa [inv_mul_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_right hh_le_inv hpos.le
    nlinarith [abs_nonneg C]
  have hhh : h ≤ 1 := le_trans hh_le_inv (inv_le_one_of_one_le₀ (by linarith [abs_nonneg C]))
  have hCsq : C * h ^ 2 ≤ 1 := by
    calc C * h ^ 2 ≤ |C| * h ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg h)
      _ = (|C| * h) * h := by ring
      _ ≤ 1 * 1 := mul_le_mul hCh hhh hh_pos.le zero_le_one
      _ = 1 := one_mul 1
  have hcontra : 2 * h ^ 2 ≤ 1 * h ^ 2 := by
    calc 2 * h ^ 2 ≤ C * h ^ 4 := hb
      _ = (C * h ^ 2) * h ^ 2 := by ring
      _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hCsq (sq_nonneg h)
  nlinarith [sq_pos_of_pos hh_pos]

private lemma not_isBigO_pow_four_of_eq_mul_pow_three {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : ∀ h : ℝ, f h = c * h ^ 3) :
    ¬ (f =O[nhds 0] (fun h : ℝ ↦ h ^ 4)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO; rcases hO with ⟨C, hEv⟩
  rw [Metric.eventually_nhds_iff] at hEv; rcases hEv with ⟨δ, hδ, hbound⟩
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hden_pos : 0 < 2 * (|C| + 1) := by positivity
  set h : ℝ := min (δ / 2) (|c| / (2 * (|C| + 1)))
  have hh_pos : 0 < h := lt_min (by linarith) (div_pos hc_pos hden_pos)
  have hh_dist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hb := hbound hh_dist; rw [hf h] at hb
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hh_pos] at hb
  have hh_le : h ≤ |c| / (2 * (|C| + 1)) := min_le_right _ _
  have hCh : |C| * h ≤ |c| / 2 := by
    have hmul : h * (2 * (|C| + 1)) ≤ |c| := (le_div_iff₀ hden_pos).mp hh_le
    have hring : h * (2 * (|C| + 1)) = 2 * (|C| * h) + 2 * h := by ring
    linarith
  have hC4 : C * h ^ 4 ≤ (|c| / 2) * h ^ 3 := by
    calc C * h ^ 4 ≤ |C| * h ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = (|C| * h) * h ^ 3 := by ring
      _ ≤ (|c| / 2) * h ^ 3 := mul_le_mul_of_nonneg_right hCh (pow_nonneg hh_pos.le 3)
  have hh3_pos : 0 < h ^ 3 := pow_pos hh_pos 3
  have hlt : (|c| / 2) * h ^ 3 < |c| * h ^ 3 :=
    mul_lt_mul_of_pos_right (by linarith) hh3_pos
  linarith

/-- Counterexample to the reversed cubic signs in the Continuous Basis Pursuit Taylor expansions:
for `η_V(x) = 1 + x³` (which is `C⁴` with `η_V(0) = 1`, `η_V'(0) = 0`, `η_V'''(0) = 6`), the true
expansions give `1 ∓ (h³ / 12) η_V'''(0)`, whereas the literal signs `1 ± (h³ / 12) η_V'''(0)`
differ by `∓ h³ ≠ O(h⁴)` as `h → 0`. -/
theorem erratum_cbp_taylor_cubic_signs :
    let ηV : ℝ → ℝ := fun x ↦ 1 + x ^ 3
    ContDiff ℝ 4 ηV ∧
    ηV 0 = 1 ∧
    deriv ηV 0 = 0 ∧
    iteratedDeriv 3 ηV 0 = 6 ∧
    (∀ h : ℝ, ηV (0 + h) - (h / 2) * deriv ηV (0 + h) =
      1 - (h ^ 3 / 12) * iteratedDeriv 3 ηV 0) ∧
    (∀ h : ℝ, ηV (0 - h) + (h / 2) * deriv ηV (0 - h) =
      1 + (h ^ 3 / 12) * iteratedDeriv 3 ηV 0) ∧
    ¬ ((fun h : ℝ ↦ (ηV (0 + h) - (h / 2) * deriv ηV (0 + h)) -
      (1 + (h ^ 3 / 12) * iteratedDeriv 3 ηV 0)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4)) ∧
    ¬ ((fun h : ℝ ↦ (ηV (0 - h) + (h / 2) * deriv ηV (0 - h)) -
      (1 - (h ^ 3 / 12) * iteratedDeriv 3 ηV 0)) =O[nhds 0] (fun h : ℝ ↦ h ^ 4)) := by
  let ηV : ℝ → ℝ := fun x ↦ 1 + x ^ 3
  have hcd : ContDiff ℝ 4 ηV := contDiff_const.add (contDiff_id.pow 3)
  have hd1 : ∀ x : ℝ, deriv ηV x = 3 * x ^ 2 := fun x ↦ by
    convert ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 3 x)).deriv using 1; ring
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 ηV x = 6 * x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    convert ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).deriv using 1; ring
  have hd3 : iteratedDeriv 3 ηV 0 = 6 := by
    rw [iteratedDeriv_succ, funext hd2]
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (6 : ℝ)).deriv using 1; ring
  have hplus : ∀ h : ℝ, ηV (0 + h) - (h / 2) * deriv ηV (0 + h) =
      1 - (h ^ 3 / 12) * iteratedDeriv 3 ηV 0 := fun h ↦ by
    rw [hd1, hd3]; simp only [ηV]; ring
  have hminus : ∀ h : ℝ, ηV (0 - h) + (h / 2) * deriv ηV (0 - h) =
      1 + (h ^ 3 / 12) * iteratedDeriv 3 ηV 0 := fun h ↦ by
    rw [hd1, hd3]; simp only [ηV]; ring
  refine ⟨hcd, by simp, by rw [hd1]; ring, hd3, hplus, hminus, ?_, ?_⟩
  · exact not_isBigO_pow_four_of_eq_mul_pow_three (by norm_num : (-1 : ℝ) ≠ 0) fun h ↦ by
      rw [hplus h, hd3]; ring
  · exact not_isBigO_pow_four_of_eq_mul_pow_three (by norm_num : (1 : ℝ) ≠ 0) fun h ↦ by
      rw [hminus h, hd3]; ring

end Erratum7

/-! ### Erratum 8: Sign of `κ̃_2(0)` in Section 5.1 -/

section Erratum8

/-- Counterexample to the literal normalized-kernel sign claim `κ̃_2(0) = 1`: whenever
`κ''(0) < 0`, the second normalized kernel derivative satisfies `κ̃_2(0) = -1 ≠ 1`. -/
theorem erratum_normKernel_two_zero {κ : ℝ → ℝ} (hκ2 : iteratedDeriv 2 κ 0 < 0) :
    normKernel κ 2 0 = -1 ∧ normKernel κ 2 0 ≠ 1 := by
  have h := normKernel_two_zero hκ2
  exact ⟨h, by rw [h]; norm_num⟩

/-- Concrete Gaussian (`σ = 1`) specialization of `erratum_normKernel_two_zero`, proving
`κ̃_2(0) = -1 ≠ 1`. -/
theorem erratum_normKernel_two_zero_gaussian :
    normKernel (gaussianKernel 1) 2 0 = -1 ∧ normKernel (gaussianKernel 1) 2 0 ≠ 1 := by
  have hκ2 : iteratedDeriv 2 (gaussianKernel 1) 0 < 0 := by
    rw [iteratedDeriv_two_gaussianKernel_zero (by positivity : (0 : ℝ) < 1)]; norm_num
  exact erratum_normKernel_two_zero hκ2

end Erratum8

/-! ### Erratum 9: Closed Interval Endpoints in Lemma `lem:property_G` (iii) -/

section Erratum9

/-- Counterexample to strict negativity `G_i''(0) < 0` on the closed interval
`[κ''(0)² / κ''''(0), 1]` in Lemma `lem:property_G` (iii): `G_i''(0) = 0` at the right endpoint
`(τ, s_a, s_b) = (1, 1, 0)` and at the left endpoint
`(τ_lo, s_a, s_b) = (√(κ''(0)² / κ''''(0)), 0, 1)`. -/
theorem erratum_lem_property_G_endpoints {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    (hκ4 : 0 < iteratedDeriv 4 κ 0)
    (hlo : iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 < 1) :
    let τ_lo : ℝ := Real.sqrt (iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0)
    iteratedDeriv 2 (approxCertFn κ 1 1 0) 0 = 0 ∧
    ¬ (iteratedDeriv 2 (approxCertFn κ 1 1 0) 0 < 0) ∧
    τ_lo ^ 2 = iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 ∧
    0 < τ_lo ∧
    τ_lo < 1 ∧
    iteratedDeriv 2 (approxCertFn κ τ_lo 0 1) 0 = 0 ∧
    ¬ (iteratedDeriv 2 (approxCertFn κ τ_lo 0 1) 0 < 0) := by
  set τ_lo : ℝ := Real.sqrt (iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0)
  have hr_pos : 0 < iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 :=
    div_pos (sq_pos_of_neg hκ2) hκ4
  have hτ_sq : τ_lo ^ 2 = iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 :=
    Real.sq_sqrt hr_pos.le
  have hτ_pos : 0 < τ_lo := Real.sqrt_pos.mpr hr_pos
  have hτ_lt : τ_lo < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hlo)
  have hright : iteratedDeriv 2 (approxCertFn κ 1 1 0) 0 = 0 := by
    rw [iteratedDeriv_two_approxCertFn_zero hκ heven hκ0 hκ2 one_ne_zero 1 0]; ring
  have hleft : iteratedDeriv 2 (approxCertFn κ τ_lo 0 1) 0 = 0 := by
    rw [iteratedDeriv_two_approxCertFn_zero hκ heven hκ0 hκ2 hτ_pos.ne' 0 1, inv_pow, hτ_sq,
      inv_div]
    ring
  refine ⟨hright, by rw [hright]; exact lt_irrefl 0, hτ_sq, hτ_pos, hτ_lt, hleft, ?_⟩
  rw [hleft]; exact lt_irrefl 0

/-- Concrete Gaussian (`σ = 1`) specialization of `erratum_lem_property_G_endpoints`, verifying
joint satisfiability of the hypotheses (`κ''(0)² / κ''''(0) = 1 / 3 < 1`) and failure of strict
negativity `G_i''(0) < 0` at `τ = 1` (`s_a = 1, s_b = 0`) and `τ = √(1 / 3)` (`s_a = 0, s_b = 1`).
-/
theorem erratum_lem_property_G_endpoints_gaussian :
    let κ := gaussianKernel 1
    let τ_lo : ℝ := Real.sqrt (iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0)
    ContDiff ℝ 4 κ ∧
    (∀ x, κ (-x) = κ x) ∧
    κ 0 = 1 ∧
    iteratedDeriv 2 κ 0 < 0 ∧
    0 < iteratedDeriv 4 κ 0 ∧
    iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 = 1 / 3 ∧
    τ_lo = Real.sqrt (1 / 3) ∧
    0 < τ_lo ∧
    τ_lo < 1 ∧
    iteratedDeriv 2 (approxCertFn κ 1 1 0) 0 = 0 ∧
    ¬ (iteratedDeriv 2 (approxCertFn κ 1 1 0) 0 < 0) ∧
    iteratedDeriv 2 (approxCertFn κ τ_lo 0 1) 0 = 0 ∧
    ¬ (iteratedDeriv 2 (approxCertFn κ τ_lo 0 1) 0 < 0) := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hκ : ContDiff ℝ 4 (gaussianKernel 1) := contDiff_four_gaussianKernel 1
  have heven : ∀ x, gaussianKernel 1 (-x) = gaussianKernel 1 x := gaussianKernel_neg 1
  have hκ0 : gaussianKernel 1 0 = 1 := gaussianKernel_zero 1
  have hκ2 : iteratedDeriv 2 (gaussianKernel 1) 0 < 0 := by
    rw [iteratedDeriv_two_gaussianKernel_zero h1]; norm_num
  have hκ4 : 0 < iteratedDeriv 4 (gaussianKernel 1) 0 := by
    rw [iteratedDeriv_four_gaussianKernel_zero h1]; norm_num
  have hratio : iteratedDeriv 2 (gaussianKernel 1) 0 ^ 2 /
      iteratedDeriv 4 (gaussianKernel 1) 0 = 1 / 3 := gaussianKernel_curvature_ratio h1
  have hlo : iteratedDeriv 2 (gaussianKernel 1) 0 ^ 2 /
      iteratedDeriv 4 (gaussianKernel 1) 0 < 1 := by rw [hratio]; norm_num
  have hmain := erratum_lem_property_G_endpoints hκ heven hκ0 hκ2 hκ4 hlo
  dsimp only at hmain
  obtain ⟨hr, hnr, _, hpos, hlt, hl, hnl⟩ := hmain
  exact ⟨hκ, heven, hκ0, hκ2, hκ4, hratio, by rw [hratio], hpos, hlt, hr, hnr, hl,
    hnl⟩

end Erratum9

end

end Papers.arxiv_2311_09928
