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

public import Papers.arxiv_2311_09928.AppendixCertificateBounds
public import Papers.arxiv_2311_09928.DiscretizedSparsistency
public import Papers.arxiv_2311_09928.MultivariateAndCBP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Dual Certificate and Conditioning Bounds for Translation-Invariant SR-Lasso

Formalizes the uniform shift-independent KKT derivative bound when the restricted Gram operator
`Υ_I` is bijective, operator-norm conditioning bounds for translation-invariant SR-Lasso atoms,
verification of the quantitative dual-certificate hypotheses of Theorem 2 (`thm:nondegen`) from
the single-spike approximant bounds on `K_0, K_1, K_2`, used to establish Theorem 3 (`thm_G`) in
`TranslationInvariantMain` under standard Lean axioms.

## Main declarations

- `exists_uniform_kktBall_bound_of_gram_bijective`: shift-independent KKT ball and derivative
  bound `(c_N, C_N)` whenever `gramRestrict Γ I` is bijective.
- `srAtoms_operator_bounds_of_ti`: `C²` regularity and uniform operator-norm bounds `B₀, B₁, B₂`
  for translation-invariant SR-Lasso atoms `(φ, τ ψ)`.
- `thmGDeltaThreshold`, `thmGDeltaThreshold_pos`: explicit `O(min(1 - τ², μ))` decay threshold
  for `δ_min` in Theorem 3.
- `thm_G_certificate`: verification of `(N)`, `(IC)`, and the quantitative near/far bounds on
  `f_0` under the hypotheses of Theorem 3.

## Source correspondence

- `arXiv:2311.09928`, Section 5 (`sections/trans-inv-kernels.tex`: Theorem `thm_G`, L78–98,
  L201–257).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

/-! ### Part 1: Uniform Shift-Independent KKT Derivative Bound When `Υ_I` Is Bijective -/

section UniformKKTBound

variable {ι : Type*} {n : ι → ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma inner_self_groupOrthProjPerp_nonneg {I : Finset ι}
    (z v : GroupSubspace n I) (i : I) :
    0 ≤ ⟪v i, groupOrthProjPerp z v i⟫ := by
  have horth : ⟪z i, groupOrthProjPerp z v i⟫ = 0 := by
    by_cases hzi : z i = 0
    · simp [hzi]
    · rw [groupOrthProjPerp_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hne : ‖z i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hzi)
      field_simp [hne]
      ring
  have hdecomp : v i = groupOrthProjPerp z v i + ((‖z i‖ ^ 2)⁻¹ * ⟪z i, v i⟫) • z i := by
    rw [groupOrthProjPerp_apply]
    abel
  conv_rhs => rw [hdecomp]
  rw [inner_add_left, inner_smul_left, conj_trivial, horth, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private lemma groupOpRestrict_injective_of_gram_bijective
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    (hbij : Function.Bijective (gramRestrict Γ I)) :
    Function.Injective (groupOpRestrict Γ I) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hg : gramRestrict Γ I v = 0 := by
    rw [gramRestrict_apply, hv, map_zero]
  exact hbij.1 (by rw [hg, map_zero])

private lemma satisfiesNullspaceCondition_of_gram_bijective [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    (hbij : Function.Bijective (gramRestrict Γ I)) (z : GroupSpace n) :
    SatisfiesNullspaceCondition Γ I z := by
  rw [satisfiesNullspaceCondition_iff]
  intro v hv _
  exact groupOpRestrict_injective_of_gram_bijective Γ hbij (by rw [hv, map_zero])

omit [CompleteSpace H] in
private lemma exists_coercivity_of_injective_groupOpRestrict
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    (hinj : Function.Injective (groupOpRestrict Γ I)) :
    ∃ α > 0, ∀ v : GroupSubspace n I, α * ‖v‖ ≤ ‖groupOpRestrict Γ I v‖ := by
  set A := groupOpRestrict Γ I
  set S : Set (GroupSubspace n I) := Metric.sphere 0 1
  by_cases hS : S.Nonempty
  · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : GroupSubspace n I) 1).exists_isMinOn hS
        A.continuous.norm.continuousOn
    have hα_pos : 0 < ‖A v₀‖ := by
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have h1 : ‖v₀‖ = 1 := by
          simpa only [S, Metric.mem_sphere, dist_zero_right] using hv₀_mem
        rw [h0, norm_zero] at h1
        norm_num at h1
      exact norm_pos_iff.mpr fun hA ↦ hv₀_ne (hinj (by rw [hA, map_zero]))
    refine ⟨‖A v₀‖, hα_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : GroupSubspace n I := (‖v‖)⁻¹ • v
      have hu_mem : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
          inv_mul_cancel₀ (ne_of_gt hv_pos)]
      have hle : ‖A v₀‖ ≤ ‖A u‖ := hv₀_min hu_mem
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        inv_mul_eq_div, le_div_iff₀ hv_pos] at hle
      exact hle
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · exfalso
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine hS ⟨(‖v‖)⁻¹ • v, ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        inv_mul_cancel₀ (ne_of_gt hv_pos)]

/-- The group sign vector on `I` has Euclidean norm at most `√|I|`. -/
theorem norm_groupSignOn_le_sqrt_card {I : Finset ι} {z : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) :
    ‖groupSignOn z‖ ≤ Real.sqrt (I.card : ℝ) := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsum : ∑ i : I, ⟪groupSignOn z i, groupSignOn z i⟫ = (I.card : ℝ) := by
    calc
      ∑ i : I, ⟪groupSignOn z i, groupSignOn z i⟫
          = ∑ i : I, ‖groupSignOn z i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _
      _ = ∑ _i : I, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_groupSignOn_apply (hz i), one_pow]
      _ = (I.card : ℝ) := by simp
  exact hsum.le

private lemma norm_linearizedGroupOp_ge_of_coercive
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    {α : ℝ} (hα : 0 < α) (hcoerc : ∀ v : GroupSubspace n I, α * ‖v‖ ≤ ‖groupOpRestrict Γ I v‖)
    (z : GroupSubspace n I) {lam : ℝ} (hlam : 0 ≤ lam) (v : GroupSubspace n I) :
    α ^ 2 * ‖v‖ ≤ ‖linearizedGroupOp Γ I z lam v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpen_nonneg : 0 ≤ ∑ i : I, ⟪v i, lam • ((‖z i‖)⁻¹ • groupOrthProjPerp z v i)⟫ := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      exact mul_nonneg hlam
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inner_self_groupOrthProjPerp_nonneg z v i))
    have hgram : ⟪v, gramRestrict Γ I v⟫ = ‖groupOpRestrict Γ I v‖ ^ 2 := by
      rw [gramRestrict_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hinner : ⟪v, linearizedGroupOp Γ I z lam v⟫ =
        ⟪v, gramRestrict Γ I v⟫ +
          ∑ i : I, ⟪v i, lam • ((‖z i‖)⁻¹ • groupOrthProjPerp z v i)⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [linearizedGroupOp_apply, inner_add_right]
    have hcs : ⟪v, linearizedGroupOp Γ I z lam v⟫ ≤ ‖v‖ * ‖linearizedGroupOp Γ I z lam v‖ :=
      real_inner_le_norm _ _
    have hsq : α ^ 2 * ‖v‖ ^ 2 ≤ ‖groupOpRestrict Γ I v‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg v)) (hcoerc v) 2
      rwa [mul_pow] at h1
    have hmul : α ^ 2 * ‖v‖ * ‖v‖ ≤ ‖linearizedGroupOp Γ I z lam v‖ * ‖v‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hv_pos

/-- Uniform, shift-independent KKT derivative bound whenever `gramRestrict Γ I` is bijective:
there exists `C_N > 0` depending only on `(Γ, I)` such that for EVERY target `zStar` with
block norms bounded below by `m > 0`, the ball of radius `c_N = m / 2` around
`restrictToSupport I zStar` satisfies block nonvanishing, `(N)`, and `‖kktSolFDeriv‖ ≤ C_N`
for all `lam ≥ 0`. -/
theorem exists_uniform_kktBall_bound_of_gram_bijective [Fintype ι]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    (hbij : Function.Bijective (gramRestrict Γ I)) :
    ∃ C_N > 0, ∀ {m : ℝ}, 0 < m →
      ∀ {zStar : GroupSpace n}, (∀ i : I, m ≤ ‖zStar i.1‖) →
        ∀ z : GroupSubspace n I, ‖z - restrictToSupport I zStar‖ ≤ m / 2 →
          (∀ i : I, ‖z i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖) ∧
          (∀ i : I, z i ≠ 0) ∧
          SatisfiesNullspaceCondition Γ I (extendByZero I z) ∧
          ∀ lam : ℝ, 0 ≤ lam → lam ≤ m / 2 →
            ‖kktSolFDeriv Γ I z lam‖ ≤ C_N := by
  have hinj := groupOpRestrict_injective_of_gram_bijective Γ hbij
  obtain ⟨α, hα_pos, hcoerc⟩ := exists_coercivity_of_injective_groupOpRestrict Γ hinj
  set C_N : ℝ :=
    (α ^ 2)⁻¹ * (Real.sqrt (I.card : ℝ) + ‖(groupOpRestrict Γ I).adjoint‖) + 1
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hCN_pos : 0 < C_N := by
    have : 0 ≤ (α ^ 2)⁻¹ * (Real.sqrt (I.card : ℝ) + ‖(groupOpRestrict Γ I).adjoint‖) :=
      mul_nonneg (inv_nonneg.mpr hα2_pos.le) (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    linarith
  refine ⟨C_N, hCN_pos, fun {m} hm {zStar} hzStar z hz_ball ↦ ?_⟩
  have hclose : ∀ i : I, ‖z i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖ := fun i ↦ by
    have hi : ‖z i - zStar i.1‖ ≤ ‖z - restrictToSupport I zStar‖ := by
      simpa [PiLp.sub_apply, restrictToSupport_apply] using
        PiLp.norm_apply_le (z - restrictToSupport I zStar) i
    linarith [hzStar i]
  have hne : ∀ i : I, z i ≠ 0 := fun i ↦ by
    have htri : ‖zStar i.1‖ ≤ ‖z i‖ + ‖z i - zStar i.1‖ := by
      have h1 := norm_add_le (z i) (zStar i.1 - z i)
      rw [add_sub_cancel, norm_sub_rev] at h1
      exact h1
    have hpos : 0 < ‖z i‖ := by linarith [hclose i, hzStar i]
    exact norm_ne_zero_iff.mp hpos.ne'
  have hN : SatisfiesNullspaceCondition Γ I (extendByZero I z) :=
    satisfiesNullspaceCondition_of_gram_bijective Γ hbij (extendByZero I z)
  refine ⟨hclose, hne, hN, fun lam hlam _ ↦ ?_⟩
  have hdw_le : ‖dwOp Γ I z lam‖ ≤ (α ^ 2)⁻¹ * ‖(groupOpRestrict Γ I).adjoint‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dw ↦ ?_
    have hcomp := congrArg (fun T : H →L[ℝ] GroupSubspace n I ↦ T dw)
      (linearizedGroupOp_comp_dwOp Γ hne hN hlam)
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    have hlb := norm_linearizedGroupOp_ge_of_coercive Γ hα_pos hcoerc z hlam (dwOp Γ I z lam dw)
    rw [hcomp] at hlb
    have hub : ‖(groupOpRestrict Γ I).adjoint dw‖ ≤ ‖(groupOpRestrict Γ I).adjoint‖ * ‖dw‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hmul := mul_le_mul_of_nonneg_left (hlb.trans hub) (inv_nonneg.mpr hα2_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα2_pos.ne', one_mul] at hmul
    simpa [mul_assoc] using hmul
  have hdlam_le : ‖dlamVec Γ I z lam‖ ≤ (α ^ 2)⁻¹ * Real.sqrt (I.card : ℝ) := by
    have hmem : groupSignOn z ∈ (groupOpRestrict Γ I).adjoint.range := by
      obtain ⟨w, hw⟩ := hbij.2 (groupSignOn z)
      rw [gramRestrict_apply] at hw
      exact ⟨groupOpRestrict Γ I w, hw⟩
    have heq := linearizedGroupOp_dlamVec Γ hne hN hlam hmem
    have hlb := norm_linearizedGroupOp_ge_of_coercive Γ hα_pos hcoerc z hlam (dlamVec Γ I z lam)
    rw [heq, norm_neg] at hlb
    have hmul := mul_le_mul_of_nonneg_left (hlb.trans (norm_groupSignOn_le_sqrt_card hne))
      (inv_nonneg.mpr hα2_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hα2_pos.ne', one_mul] at hmul
  have htotal : ‖kktSolFDeriv Γ I z lam‖ ≤ ‖dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨dlam, dw⟩ ↦ ?_
    have h1 : |dlam| ≤ ‖(dlam, dw)‖ := by simp [Real.norm_eq_abs]
    have h2 : ‖dw‖ ≤ ‖(dlam, dw)‖ := le_max_right ‖dlam‖ ‖dw‖
    rw [kktSolFDeriv_apply]
    calc
      ‖dlam • dlamVec Γ I z lam + dwOp Γ I z lam dw‖
          ≤ ‖dlam • dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam dw‖ := norm_add_le _ _
      _ ≤ |dlam| * ‖dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam‖ * ‖dw‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(dlam, dw)‖ * ‖dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam‖ * ‖(dlam, dw)‖ := by gcongr
      _ = (‖dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam‖) * ‖(dlam, dw)‖ := by ring
  have hsum : (α ^ 2)⁻¹ * Real.sqrt (I.card : ℝ) + (α ^ 2)⁻¹ * ‖(groupOpRestrict Γ I).adjoint‖ =
      (α ^ 2)⁻¹ * (Real.sqrt (I.card : ℝ) + ‖(groupOpRestrict Γ I).adjoint‖) := by ring
  linarith

end UniformKKTBound

/-! ### Part 2: Operator-Norm Bounds and Certificate Verification for Theorem 3 -/

section TranslationInvariantOperatorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_discretizedBlockOp_adjoint_sq_le {γ : Fin 2 → ℝ → H} (x : ℝ)
    {c0 c1 : ℝ} (h0 : ‖γ 0 x‖ ≤ c0) (h1 : ‖γ 1 x‖ ≤ c1) :
    ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ c0 ^ 2 + c1 ^ 2 := by
  have hbound : ‖(discretizedBlockOp γ x).adjoint‖ ≤ Real.sqrt (c0 ^ 2 + c1 ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun p ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg p))
    rw [mul_pow, Real.sq_sqrt (by positivity), ← dualCertificateFn_def, dualCertificateFn_eq_sum,
      Fin.sum_univ_two]
    have hi0 : ⟪γ 0 x, p⟫ ^ 2 ≤ (c0 * ‖p‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h0 (norm_nonneg p))) 2
    have hi1 : ⟪γ 1 x, p⟫ ^ 2 ≤ (c1 * ‖p‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg p))) 2
    linarith [hi0, hi1, show (c0 * ‖p‖) ^ 2 + (c1 * ‖p‖) ^ 2 = (c0 ^ 2 + c1 ^ 2) * ‖p‖ ^ 2 by ring]
  calc
    ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ (Real.sqrt (c0 ^ 2 + c1 ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = c0 ^ 2 + c1 ^ 2 := Real.sq_sqrt (by positivity)

private lemma norm_discretizedBlockOp_le_of_adjoint {γ : Fin 2 → ℝ → H} (x : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ C) :
    ‖discretizedBlockOp γ x‖ ≤ Real.sqrt C := by
  have hadj : ‖(discretizedBlockOp γ x).adjoint‖ ≤ Real.sqrt C :=
    le_of_sq_le_sq (by rwa [Real.sq_sqrt hC]) (Real.sqrt_nonneg C)
  rwa [LinearIsometryEquiv.norm_map] at hadj

/-- Smoothness and uniform operator-norm bounds `B₀, B₁, B₂` for translation-invariant SR-Lasso
atoms `srAtoms φ τ`. -/
theorem srAtoms_operator_bounds_of_ti {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ3 : ContDiff ℝ 3 φ)
    (hκ4 : ContDiff ℝ 4 κ) (hκ0 : κ 0 = 1) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ M₂ M₃ : ℝ} (hτ : 0 < τ)
    (hM₂ : ∀ x : ℝ, ‖iteratedDeriv 2 φ x‖ ≤ M₂)
    (hM₃ : ∀ x : ℝ, ‖iteratedDeriv 3 φ x‖ ≤ M₃) :
    ContDiff ℝ 2 (normalizedDeriv φ) ∧
      (∀ k : Fin 2, ContDiff ℝ 2 (srAtoms φ τ k)) ∧
      ∃ B₀ > 0, ∃ B₁ > 0, ∃ B₂ > 0,
        (∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).adjoint‖ ^ 2 ≤ B₀) ∧
        (∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).comp
          (discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ≤ B₁) ∧
        (∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).comp
            (discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ +
          ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ^ 2 ≤ B₂) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ3.of_le (by decide)
  have hκ2 : ContDiff ℝ 2 κ := hκ4.of_le (by decide)
  set c₁ : ℝ := Real.sqrt |iteratedDeriv 2 κ 0|
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (abs_pos.mpr (ne_of_lt hκ2neg))
  have hψ_eq : normalizedDeriv φ = fun x ↦ c₁⁻¹ • deriv φ x := by
    funext x
    rw [normalizedDeriv_def, norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x]
  have hderiv_cd : ContDiff ℝ 2 (deriv φ) := by
    simpa [iteratedDeriv_eq_iterate] using hφ3.iterate_deriv' 2 1
  have hψ_cd : ContDiff ℝ 2 (normalizedDeriv φ) := by
    rw [hψ_eq]
    exact contDiff_const.smul hderiv_cd
  have hsr_cd : ∀ k : Fin 2, ContDiff ℝ 2 (srAtoms φ τ k) := by
    intro k
    fin_cases k
    · change ContDiff ℝ 2 (srAtoms φ τ 0)
      rwa [show srAtoms φ τ 0 = φ from funext (srAtoms_zero φ τ)]
    · change ContDiff ℝ 2 (srAtoms φ τ 1)
      rw [show srAtoms φ τ 1 = fun x ↦ τ • normalizedDeriv φ x from funext (srAtoms_one φ τ)]
      exact contDiff_const.smul hψ_cd
  have hsr0_eq : srAtoms φ τ 0 = φ := funext (srAtoms_zero φ τ)
  have hsr1_eq : srAtoms φ τ 1 = (τ * c₁⁻¹) • deriv φ := by
    funext x
    rw [srAtoms_one, hψ_eq, smul_smul]; rfl
  have hsr1_d1 : ∀ x : ℝ, iteratedDeriv 1 (srAtoms φ τ 1) x =
      (τ * c₁⁻¹) • iteratedDeriv 2 φ x := fun x ↦ by
    rw [hsr1_eq, iteratedDeriv_const_smul_field, iteratedDeriv_one, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hsr1_d2 : ∀ x : ℝ, iteratedDeriv 2 (srAtoms φ τ 1) x =
      (τ * c₁⁻¹) • iteratedDeriv 3 φ x := fun x ↦ by
    rw [hsr1_eq, iteratedDeriv_const_smul_field, ← iteratedDeriv_succ']
  set B₀ : ℝ := 1 + τ ^ 2
  set d₁ : ℝ := c₁ ^ 2 + (τ * c₁⁻¹ * M₂) ^ 2 + 1
  set d₂ : ℝ := M₂ ^ 2 + (τ * c₁⁻¹ * M₃) ^ 2 + 1
  set B₁ : ℝ := Real.sqrt B₀ * Real.sqrt d₁
  set B₂ : ℝ := Real.sqrt B₀ * Real.sqrt d₂ + d₁
  have hB₀_pos : 0 < B₀ := by positivity
  have hd₁_pos : 0 < d₁ := by positivity
  have hd₂_pos : 0 < d₂ := by positivity
  have hB₁_pos : 0 < B₁ := mul_pos (Real.sqrt_pos.mpr hB₀_pos) (Real.sqrt_pos.mpr hd₁_pos)
  have hB₂_pos : 0 < B₂ := by positivity
  have h0_bd : ∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).adjoint‖ ^ 2 ≤ B₀ := fun x ↦ by
    have h0 : ‖srAtoms φ τ 0 x‖ ≤ 1 := by
      rw [srAtoms_zero, norm_of_isTranslationInvariantKernel hφ hκ0 x]
    have h1 : ‖srAtoms φ τ 1 x‖ ≤ τ := by
      rw [hsr1_eq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x]
      have hsimp : τ * c₁⁻¹ * c₁ = τ := by field_simp [hc₁_pos.ne']
      exact hsimp.le
    simpa [B₀] using norm_discretizedBlockOp_adjoint_sq_le x h0 h1
  have h1_bd : ∀ x : ℝ, ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ^ 2 ≤ d₁ :=
    fun x ↦ by
      rw [discretizedBlockDerivOp_def]
      have ha0 : ‖iteratedDeriv 1 (srAtoms φ τ 0) x‖ ≤ c₁ := by
        rw [hsr0_eq, iteratedDeriv_one,
          norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x]
      have ha1 : ‖iteratedDeriv 1 (srAtoms φ τ 1) x‖ ≤ τ * c₁⁻¹ * M₂ := by
        rw [hsr1_d1 x, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hM₂ x) (by positivity)
      have hle := norm_discretizedBlockOp_adjoint_sq_le
        (γ := fun k ↦ iteratedDeriv 1 (srAtoms φ τ k)) x ha0 ha1
      linarith
  have h2_bd : ∀ x : ℝ, ‖(discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ ^ 2 ≤ d₂ :=
    fun x ↦ by
      rw [discretizedBlockDerivOp_def]
      have ha0 : ‖iteratedDeriv 2 (srAtoms φ τ 0) x‖ ≤ M₂ := by
        rw [hsr0_eq]; exact hM₂ x
      have ha1 : ‖iteratedDeriv 2 (srAtoms φ τ 1) x‖ ≤ τ * c₁⁻¹ * M₃ := by
        rw [hsr1_d2 x, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hM₃ x) (by positivity)
      have hle := norm_discretizedBlockOp_adjoint_sq_le
        (γ := fun k ↦ iteratedDeriv 2 (srAtoms φ τ k)) x ha0 ha1
      linarith
  refine ⟨hψ_cd, hsr_cd, B₀, hB₀_pos, B₁, hB₁_pos, B₂, hB₂_pos, h0_bd, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hA0 := norm_discretizedBlockOp_le_of_adjoint x hB₀_pos.le (h0_bd x)
    have hA1 : ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ≤ Real.sqrt d₁ :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt hd₁_pos.le]; exact h1_bd x) (Real.sqrt_nonneg _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA0 hA1 (norm_nonneg _)
      (Real.sqrt_nonneg _))
  · have hA0 := norm_discretizedBlockOp_le_of_adjoint x hB₀_pos.le (h0_bd x)
    have hA2 : ‖(discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ ≤ Real.sqrt d₂ :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt hd₂_pos.le]; exact h2_bd x) (Real.sqrt_nonneg _)
    have hcomp := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA0 hA2 (norm_nonneg _) (Real.sqrt_nonneg _))
    linarith [h1_bd x]

end TranslationInvariantOperatorBounds

section Theorem3CertificateAndMain

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Explicit `O(min(1 - τ², μ))` threshold on `δ_min` ensuring that the dual precertificate `f_0`
satisfies the Hessian curvature, cluster-far, and global-far bounds of Theorem 3 (`thm_G`). -/
noncomputable def thmGDeltaThreshold (τ δ μ B : ℝ) : ℝ :=
  min (1 / 4 : ℝ)
    (min ((1 - δ) * (1 - τ ^ 2) /
        (16 * (1 + τ⁻¹) ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B)))
      (μ / (6 * (1 + τ ^ 2) * (2 * B + 1) ^ 2 * (1 + τ⁻¹) ^ 2)))

lemma thmGDeltaThreshold_def (τ δ μ B : ℝ) :
    thmGDeltaThreshold τ δ μ B =
      min (1 / 4 : ℝ)
        (min ((1 - δ) * (1 - τ ^ 2) /
            (16 * (1 + τ⁻¹) ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B)))
          (μ / (6 * (1 + τ ^ 2) * (2 * B + 1) ^ 2 * (1 + τ⁻¹) ^ 2))) := by
  rfl

/-- Positivity of `thmGDeltaThreshold τ δ μ B` on the Theorem 3 parameter domain. -/
theorem thmGDeltaThreshold_pos {τ δ μ B : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hδ1 : δ < 1) (hμ : 0 < μ) (hB : 0 ≤ B) :
    0 < thmGDeltaThreshold τ δ μ B := by
  rw [thmGDeltaThreshold_def]
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  exact lt_min (by norm_num) (lt_min (div_pos (mul_pos h1δ h1τ) (by positivity))
    (div_pos hμ (by positivity)))

omit [Fintype ι] [CompleteSpace H] in
private lemma iteratedDeriv_four_pos_of_ti {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ4 : ContDiff ℝ 4 κ) (hκ0 : κ 0 = 1) (hκ2neg : iteratedDeriv 2 κ 0 < 0) :
    0 < iteratedDeriv 4 κ 0 := by
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by decide)
  have hφ'd : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_eq_iterate] using hφ2.differentiable_iteratedDeriv' 1
  have hκd : Differentiable ℝ κ := hκ4.differentiable (by decide)
  have hκ2c : ContDiff ℝ 2 κ := hκ4.of_le (by decide)
  have hκ'd : Differentiable ℝ (deriv κ) := by
    simpa [iteratedDeriv_eq_iterate] using hκ2c.differentiable_iteratedDeriv' 1
  have hκ2d : Differentiable ℝ (iteratedDeriv 2 κ) :=
    hκ4.differentiable_iteratedDeriv 2 (by decide)
  have hκ3d : Differentiable ℝ (iteratedDeriv 3 κ) :=
    hκ4.differentiable_iteratedDeriv 3 (by decide)
  have h02 : ⟪φ 0, iteratedDeriv 2 φ 0⟫ = iteratedDeriv 2 κ 0 := by
    have h1 : HasDerivAt (fun t ↦ ⟪φ 0, deriv φ t⟫) ⟪φ 0, iteratedDeriv 2 φ 0⟫ 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa [inner_zero_left] using (hasDerivAt_const (0 : ℝ) (φ 0)).inner ℝ (hφ'd 0).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ -deriv κ (0 - t)) (iteratedDeriv 2 κ 0) 0 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 0 - t) (-1 : ℝ) 0 := (hasDerivAt_id 0).const_sub 0
      have hcomp := (hκ'd (0 - 0)).hasDerivAt.comp 0 hsub
      rw [sub_zero, ← iteratedDeriv_one, ← iteratedDeriv_succ] at hcomp
      simpa [Function.comp_def, mul_neg, mul_one] using hcomp.fun_neg
    have heq : (fun t ↦ ⟪φ 0, deriv φ t⟫) = fun t ↦ -deriv κ (0 - t) :=
      funext fun t ↦ inner_deriv_right_of_isTranslationInvariantKernel hφ hφd hκd 0 t
    rw [heq] at h1
    exact h1.unique h2
  have h12 : ∀ x : ℝ, ⟪deriv φ x, iteratedDeriv 2 φ 0⟫ = iteratedDeriv 3 κ x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ ⟪deriv φ x, deriv φ t⟫)
        ⟪deriv φ x, iteratedDeriv 2 φ 0⟫ 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa [inner_zero_left] using
        (hasDerivAt_const (0 : ℝ) (deriv φ x)).inner ℝ (hφ'd 0).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ -iteratedDeriv 2 κ (x - t)) (iteratedDeriv 3 κ x) 0 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1 : ℝ) 0 := (hasDerivAt_id 0).const_sub x
      have hcomp := (hκ2d (x - 0)).hasDerivAt.comp 0 hsub
      rw [sub_zero, ← iteratedDeriv_succ] at hcomp
      simpa [Function.comp_def, mul_neg, mul_one] using hcomp.fun_neg
    have heq : (fun t ↦ ⟪deriv φ x, deriv φ t⟫) = fun t ↦ -iteratedDeriv 2 κ (x - t) :=
      funext fun t ↦ inner_deriv_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2c x t
    rw [heq] at h1
    exact h1.unique h2
  have h22 : ‖iteratedDeriv 2 φ 0‖ ^ 2 = iteratedDeriv 4 κ 0 := by
    have h1 : HasDerivAt (fun x ↦ ⟪deriv φ x, iteratedDeriv 2 φ 0⟫)
        ⟪iteratedDeriv 2 φ 0, iteratedDeriv 2 φ 0⟫ 0 := by
      have hd := (hφ'd 0).hasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (iteratedDeriv 2 φ 0))
      rw [inner_zero_right, zero_add] at hd
      have h2φ : deriv (deriv φ) 0 = iteratedDeriv 2 φ 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [h2φ] at hd
    have h2 : HasDerivAt (iteratedDeriv 3 κ) (iteratedDeriv 4 κ 0) 0 := by
      have hd := (hκ3d 0).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    rw [show (fun x ↦ ⟪deriv φ x, iteratedDeriv 2 φ 0⟫) = iteratedDeriv 3 κ from funext h12] at h1
    rw [← real_inner_self_eq_norm_sq]
    exact h1.unique h2
  have hcs : |iteratedDeriv 2 κ 0| ≤ ‖iteratedDeriv 2 φ 0‖ := by
    rw [← h02]
    calc
      |⟪φ 0, iteratedDeriv 2 φ 0⟫| ≤ ‖φ 0‖ * ‖iteratedDeriv 2 φ 0‖ := abs_real_inner_le_norm _ _
      _ = ‖iteratedDeriv 2 φ 0‖ := by
        rw [norm_of_isTranslationInvariantKernel hφ hκ0 0, one_mul]
  have hsq : iteratedDeriv 2 κ 0 ^ 2 ≤ iteratedDeriv 4 κ 0 := by
    rw [← sq_abs, ← h22]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  exact lt_of_lt_of_le (sq_pos_of_neg hκ2neg) hsq

private lemma iteratedDeriv_two_approxCertFn {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (hκ2 : iteratedDeriv 2 κ 0 < 0) {τ : ℝ} (hτ : τ ≠ 0) (sa sb x : ℝ) :
    iteratedDeriv 2 (approxCertFn κ τ sa sb) x =
      sa ^ 2 * iteratedDeriv 2 (kernelK0 κ τ) x +
        sb ^ 2 * iteratedDeriv 2 (kernelK2 κ τ) x -
        2 * sa * sb * τ⁻¹ * iteratedDeriv 2 (kernelK1 κ τ) x := by
  have hκ2c : ContDiff ℝ 2 κ := hκ.of_le (by decide)
  have hnk1c : ContDiff ℝ 2 (normKernel κ 1) :=
    (contDiff_normKernel_le (m := 4) (j := 1) hκ (by decide)).of_le (by decide)
  have hnk2c : ContDiff ℝ 2 (normKernel κ 2) :=
    contDiff_normKernel_le (m := 4) (j := 2) hκ (by decide)
  have hK0c : ContDiffAt ℝ 2 (kernelK0 κ τ) x := by
    rw [show kernelK0 κ τ = fun y ↦ κ y ^ 2 + τ ^ 2 * normKernel κ 1 y ^ 2 from
      funext (kernelK0_def κ τ)]
    exact ((hκ2c.pow 2).add (contDiff_const.mul (hnk1c.pow 2))).contDiffAt
  have hK1c : ContDiffAt ℝ 2 (kernelK1 κ τ) x := by
    rw [show kernelK1 κ τ = fun y ↦ normKernel κ 1 y * (κ y + τ ^ 2 * normKernel κ 2 y) from
      funext (kernelK1_def κ τ)]
    exact (hnk1c.mul (hκ2c.add (contDiff_const.mul hnk2c))).contDiffAt
  have hK2c : ContDiffAt ℝ 2 (kernelK2 κ τ) x := by
    rw [show kernelK2 κ τ =
        fun y ↦ τ⁻¹ ^ 2 * (normKernel κ 1 y ^ 2 + τ ^ 2 * normKernel κ 2 y ^ 2) from
      funext (kernelK2_def κ τ)]
    exact (contDiff_const.mul ((hnk1c.pow 2).add (contDiff_const.mul (hnk2c.pow 2)))).contDiffAt
  rw [show approxCertFn κ τ sa sb =
      fun y ↦ sa ^ 2 * kernelK0 κ τ y + sb ^ 2 * kernelK2 κ τ y -
        2 * sa * sb * τ⁻¹ * kernelK1 κ τ y from
      funext (approxCertFn_eq_linear_comb hκ2c hκ2 hτ sa sb),
    iteratedDeriv_fun_sub ((contDiffAt_const.mul hK0c).add (contDiffAt_const.mul hK2c))
      (contDiffAt_const.mul hK1c),
    iteratedDeriv_fun_add (contDiffAt_const.mul hK0c) (contDiffAt_const.mul hK2c),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- Unit-sign algebraic bounds for off-grid SR-Lasso target parameters `b = c₁ a t / τ`. -/
theorem srSign_props {c₁ τ a t : ℝ} (hc₁ : 0 < c₁) (hτ : 0 < τ) (ha : a ≠ 0)
    (ht : |t| ≤ τ / c₁) :
    let b := c₁ * a * t / τ
    let n := Real.sqrt (a ^ 2 + b ^ 2)
    let sa := a / n
    let sb := b / n
    sa ≠ 0 ∧ sa ^ 2 + sb ^ 2 = 1 ∧ (1 / 2 : ℝ) ≤ sa ^ 2 ∧
      sb / (τ * sa) = c₁ * t / τ ^ 2 ∧ |sb| ≤ c₁ * |t| / τ := by
  dsimp only
  set b := c₁ * a * t / τ
  set n := Real.sqrt (a ^ 2 + b ^ 2)
  have hsum_pos : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
  have hn_pos : 0 < n := Real.sqrt_pos.mpr hsum_pos
  have hsa_ne : a / n ≠ 0 := div_ne_zero ha hn_pos.ne'
  have hunit : (a / n) ^ 2 + (b / n) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt hsum_pos.le, ← add_div, div_self hsum_pos.ne']
  have hb_abs : |b| ≤ |a| := by
    have hct : c₁ * |t| / τ ≤ 1 := by
      rw [div_le_one hτ]
      exact (le_div_iff₀ hc₁).mp ht |> fun h ↦ by linarith
    have hbeq : |b| = (c₁ * |t| / τ) * |a| := by
      simp only [b]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hc₁, abs_of_pos hτ]
      ring
    rw [hbeq]
    nlinarith [abs_nonneg a]
  have hhalf : (1 / 2 : ℝ) ≤ (a / n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hsum_pos.le, le_div_iff₀ hsum_pos]
    have hsq : b ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs b, ← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
    linarith
  have hratio : (b / n) / (τ * (a / n)) = c₁ * t / τ ^ 2 := by
    simp only [b]
    field_simp [ha, hτ.ne', hn_pos.ne']
  have hsb_le : |b / n| ≤ c₁ * |t| / τ := by
    have ha_le_n : |a| ≤ n := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have hbeq : |b| = (c₁ * |t| / τ) * |a| := by
      simp only [b]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hc₁, abs_of_pos hτ]
      ring
    rw [hbeq]
    exact mul_le_mul_of_nonneg_left ha_le_n (by positivity)
  exact ⟨hsa_ne, hunit, hhalf, hratio, hsb_le⟩

private lemma thmG_grad_tail_le {τ δ B δmin Cs : ℝ}
    (hτ_pos : 0 < τ) (hτ_hi : τ < 1) (hδ_pos : 0 < δ) (hB_nn : 0 ≤ B)
    (hδmin_nn : 0 ≤ δmin) (hδq : δmin ≤ 1 / 4) (hCs_nn : 0 ≤ Cs) (hCs_le : Cs ≤ 1 + τ⁻¹)
    (hδ_hess : δmin ≤ (1 - δ) * (1 - τ ^ 2) /
      (16 * (1 + τ⁻¹) ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B))) :
    (2 * τ ^ 2 * δmin / (1 - 2 * δmin)) * Cs ≤ 1 - τ ^ 2 := by
  set CsMax := 1 + τ⁻¹
  have h1m2 : 0 < 1 - 2 * δmin := by linarith
  have h1 : 2 * τ ^ 2 * δmin / (1 - 2 * δmin) ≤ 4 * τ ^ 2 * δmin := by
    have h0 : 0 ≤ τ ^ 2 * δmin := by positivity
    rw [div_le_iff₀ h1m2]; nlinarith
  have h2 : (2 * τ ^ 2 * δmin / (1 - 2 * δmin)) * Cs ≤ 4 * τ ^ 2 * CsMax * δmin := by
    calc (2 * τ ^ 2 * δmin / (1 - 2 * δmin)) * Cs ≤ (4 * τ ^ 2 * δmin) * CsMax :=
          mul_le_mul h1 hCs_le hCs_nn (by positivity)
      _ = 4 * τ ^ 2 * CsMax * δmin := by ring
  have hCs1 : 1 ≤ CsMax := by dsimp only [CsMax]; linarith [inv_pos.mpr hτ_pos]
  have hprod1 : 1 ≤ (1 + τ ^ 2) * ((1 + 2 * B) * (1 + 3 * B)) :=
    one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg τ])
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hden_ge : 4 * τ ^ 2 * CsMax ≤
      16 * CsMax ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B) := by
    have hτ21 : τ ^ 2 ≤ 1 := by nlinarith
    have h4 : 4 * τ ^ 2 * CsMax ≤ 16 * CsMax ^ 2 := by nlinarith
    nlinarith [sq_nonneg CsMax]
  have hden_pos : 0 < 16 * CsMax ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B) := by positivity
  have hmul := (le_div_iff₀ hden_pos).mp hδ_hess
  have h3 := mul_le_mul_of_nonneg_right hden_ge hδmin_nn
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  nlinarith

private lemma thmG_hess_err_le {τ δ B δmin Cs c₂ : ℝ}
    (hτ_pos : 0 < τ) (hB_nn : 0 ≤ B) (hc₂_nn : 0 ≤ c₂)
    (hδmin_nn : 0 ≤ δmin) (hδq : δmin ≤ 1 / 4) (hCs_nn : 0 ≤ Cs) (hCs_le : Cs ≤ 1 + τ⁻¹)
    (hδ_hess : δmin ≤ (1 - δ) * (1 - τ ^ 2) /
      (16 * (1 + τ⁻¹) ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B))) :
    2 * c₂ * hessianErrConst τ δmin B Cs * δmin ≤ ((1 - δ) / 2) * (1 - τ ^ 2) * c₂ := by
  set CsMax := 1 + τ⁻¹
  have h1m2 : 0 < 1 - 2 * δmin := by linarith
  have hW_le : hessianErrConst τ δmin B Cs ≤
      4 * CsMax ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B) := by
    rw [hessianErrConst_def]
    have h1 : 2 / (1 - 2 * δmin) ≤ 4 := by rw [div_le_iff₀ h1m2]; linarith
    have h2 : δmin / (1 - 2 * δmin) ≤ 1 / 2 := by rw [div_le_iff₀ h1m2]; linarith
    have h3 : (1 + 2 * B) * Cs * (δmin / (1 - 2 * δmin)) + 2 * B * Cs ≤ (1 + 3 * B) * CsMax := by
      have h3a := mul_le_mul (mul_le_mul_of_nonneg_left hCs_le (by positivity : 0 ≤ 1 + 2 * B)) h2
        (div_nonneg hδmin_nn h1m2.le) (by positivity)
      have h3b := mul_le_mul_of_nonneg_left hCs_le (by positivity : 0 ≤ 2 * B)
      nlinarith [show 0 ≤ CsMax by positivity]
    have h4 : (2 / (1 - 2 * δmin)) * Cs * (1 + τ ^ 2) * (1 + 2 * B) ≤
        4 * CsMax * (1 + τ ^ 2) * (1 + 2 * B) := by
      have h4a := mul_le_mul h1 hCs_le hCs_nn (by norm_num)
      nlinarith [show 0 ≤ (1 + τ ^ 2) * (1 + 2 * B) by positivity]
    have hprod := mul_le_mul h4 h3 (by positivity) (by positivity)
    linarith [show 4 * CsMax * (1 + τ ^ 2) * (1 + 2 * B) * ((1 + 3 * B) * CsMax) =
      4 * CsMax ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B) by ring]
  have hden_pos : 0 < 16 * CsMax ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B) := by positivity
  have hmul := (le_div_iff₀ hden_pos).mp hδ_hess
  have hWδ : 2 * hessianErrConst τ δmin B Cs * δmin ≤ ((1 - δ) / 2) * (1 - τ ^ 2) := by
    have h1 : 2 * hessianErrConst τ δmin B Cs * δmin ≤
        2 * (4 * CsMax ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B)) * δmin := by gcongr
    linarith
  have := mul_le_mul_of_nonneg_right hWδ hc₂_nn
  linarith

private lemma thmG_far_err_le {τ μ B δmin Cs : ℝ}
    (hτ_pos : 0 < τ) (hμ_lt : μ < 1) (hB_nn : 0 ≤ B)
    (hδmin_nn : 0 ≤ δmin) (hδq : δmin ≤ 1 / 4) (hCs_nn : 0 ≤ Cs) (hCs_le : Cs ≤ 1 + τ⁻¹)
    (hδ_far : δmin ≤ μ / (6 * (1 + τ ^ 2) * (2 * B + 1) ^ 2 * (1 + τ⁻¹) ^ 2)) :
    (1 + τ ^ 2) * ((2 * B + 1) ^ 2 * ((δmin / (1 - 2 * δmin)) * Cs) ^ 2 +
      2 * B * Cs * (2 * B + 1) * ((δmin / (1 - 2 * δmin)) * Cs)) ≤ μ / 2 ∧
    (1 + τ ^ 2) * ((δmin / (1 - 2 * δmin)) * Cs) ^ 2 ≤ 1 - μ / 2 := by
  set CsMax := 1 + τ⁻¹
  set pδ := (δmin / (1 - 2 * δmin)) * Cs
  have h1m2 : 0 < 1 - 2 * δmin := by linarith
  have hdiv : δmin / (1 - 2 * δmin) ≤ 2 * δmin := by rw [div_le_iff₀ h1m2]; nlinarith
  have hpδ_nn : 0 ≤ pδ := mul_nonneg (div_nonneg hδmin_nn h1m2.le) hCs_nn
  have hpδ_le : pδ ≤ 2 * δmin * CsMax := by
    calc pδ ≤ (2 * δmin) * CsMax := mul_le_mul hdiv hCs_le hCs_nn (by positivity)
      _ = 2 * δmin * CsMax := by ring
  have hpδ_sq : pδ ^ 2 ≤ CsMax ^ 2 * δmin := by
    have h1 := pow_le_pow_left₀ hpδ_nn hpδ_le 2
    have h2 : (2 * δmin * CsMax) ^ 2 = (4 * δmin) * (CsMax ^ 2 * δmin) := by ring
    rw [h2] at h1
    nlinarith [show 0 ≤ CsMax ^ 2 * δmin by positivity]
  have hden_pos : 0 < 6 * (1 + τ ^ 2) * (2 * B + 1) ^ 2 * CsMax ^ 2 := by positivity
  have hmul := (le_div_iff₀ hden_pos).mp hδ_far
  constructor
  · have hinner : (2 * B + 1) ^ 2 * pδ ^ 2 + 2 * B * Cs * (2 * B + 1) * pδ ≤
        3 * (2 * B + 1) ^ 2 * CsMax ^ 2 * δmin := by
      have hterm1 := mul_le_mul_of_nonneg_left hpδ_sq (sq_nonneg (2 * B + 1))
      have ha : 2 * B * Cs * (2 * B + 1) ≤ 2 * B * CsMax * (2 * B + 1) := by
        nlinarith [show 0 ≤ 2 * B * (2 * B + 1) by positivity]
      have hterm2 : 2 * B * Cs * (2 * B + 1) * pδ ≤ 4 * B * (2 * B + 1) * CsMax ^ 2 * δmin := by
        have hb := mul_le_mul ha hpδ_le hpδ_nn (by positivity)
        linarith [show 2 * B * CsMax * (2 * B + 1) * (2 * δmin * CsMax) =
          4 * B * (2 * B + 1) * CsMax ^ 2 * δmin by ring]
      have h4B : 4 * B * (2 * B + 1) ≤ 2 * (2 * B + 1) ^ 2 := by nlinarith
      have hcomb := mul_le_mul_of_nonneg_right h4B (show 0 ≤ CsMax ^ 2 * δmin by positivity)
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 1 + τ ^ 2 by positivity)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hpδ_sq (show 0 ≤ 1 + τ ^ 2 by positivity)
    have h2 : 1 ≤ (2 * B + 1) ^ 2 := by nlinarith
    have h3 : (1 + τ ^ 2) * (CsMax ^ 2 * δmin) ≤
        (1 + τ ^ 2) * (2 * B + 1) ^ 2 * CsMax ^ 2 * δmin := by
      nlinarith [show 0 ≤ (1 + τ ^ 2) * (CsMax ^ 2 * δmin) by positivity]
    linarith

/-- Certificate verification for **Theorem 3** (`thm_G`): under the kernel curvature, separation
decay (`δ_min ≤ thmGDeltaThreshold τ δ μ B`), shift bound, and single-spike `K_0, K_1, K_2`
hypotheses, the restricted Gram operator `Υ_I` is bijective, `(N)` and `(IC)` hold, and the
dual precertificate `f_0` satisfies all quantitative near/far bounds of Theorem 2 (`thm:nondegen`)
with explicit curvature constant `M = ((1 - δ) / 2) (1 - τ²) |κ''(0)|` and margin `μ / 3`. -/
theorem thm_G_certificate {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ3 : ContDiff ℝ 3 φ)
    (hκ4 : ContDiff ℝ 4 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin B M₂ M₃ r δ μ h T : ℝ}
    (hτ_pos : 0 < τ)
    (hτ_lo : iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 ≤ τ ^ 2) (hτ_hi : τ < 1)
    (hB_nonneg : 0 ≤ B) (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    (hM₂ : ∀ x : ℝ, ‖iteratedDeriv 2 φ x‖ ≤ M₂)
    (hM₃ : ∀ x : ℝ, ‖iteratedDeriv 3 φ x‖ ≤ M₃)
    (hr_pos : 0 < r) (hr_le : r ≤ Δmin / 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hμ_pos : 0 < μ) (hμ_lt : μ < 1)
    (hh_pos : 0 < h)
    (hdec : IsKernelDecayBound κ Δmin δmin)
    (hδmin_le : δmin ≤ thmGDeltaThreshold τ δ μ B)
    {I : Finset ι} {xGrid a t : ι → ℝ}
    (ha_ne : ∀ i ∈ I, a i ≠ 0) (ha_zero : ∀ i ∉ I, a i = 0)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hT_nonneg : 0 ≤ T)
    (hT_half : T ≤ τ / Real.sqrt |iteratedDeriv 2 κ 0|)
    (hT_grad : T ≤ (τ ^ 2 * (1 - δ) / 64) * h)
    (ht_le : ∀ i ∈ I, |t i| ≤ T)
    (hK_near : ∀ i ∈ I,
      let b_i := Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ
      let n_i := Real.sqrt (a i ^ 2 + b_i ^ 2)
      let sa_i := a i / n_i
      let sb_i := b_i / n_i
      ∀ x ∈ Set.Icc (-r) r,
        iteratedDeriv 2 (kernelK0 κ τ) x -
            (2 * sb_i / (τ * sa_i)) * iteratedDeriv 2 (kernelK1 κ τ) x ≤
          (1 - δ) * iteratedDeriv 2 (kernelK0 κ τ) 0 ∧
        iteratedDeriv 2 (kernelK2 κ τ) x ≤ (1 - δ) * iteratedDeriv 2 (kernelK2 κ τ) 0)
    (hK_far : ∀ i ∈ I,
      let b_i := Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ
      let n_i := Real.sqrt (a i ^ 2 + b_i ^ 2)
      let sa_i := a i / n_i
      let sb_i := b_i / n_i
      ∀ x : ℝ, r ≤ |x| →
        |kernelK0 κ τ x - (2 * sb_i / (τ * sa_i)) * kernelK1 κ τ x| ≤ 1 - μ ∧
        |kernelK2 κ τ x| ≤ 1 - μ) :
    let b : ι → ℝ := fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ
    let Γ := discretizedGamma (srAtoms φ τ) xGrid
    let zStar := srPack a b
    let p₀ := preCertificate Γ I zStar
    let M := ((1 - δ) / 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0|
    let ε₁ := (4 / τ ^ 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0| * T
    Function.Bijective (gramRestrict Γ I) ∧
      groupSupport zStar = I ∧
      SatisfiesNullspaceCondition Γ I zStar ∧
      SatisfiesIC Γ I zStar ∧
      (∀ i ∈ I, |deriv (dualCertificateFn (srAtoms φ τ) p₀) (xGrid i)| ≤ ε₁) ∧
      (∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
        iteratedDeriv 2 (dualCertificateFn (srAtoms φ τ) p₀) x ≤ -M) ∧
      (∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
        dualCertificateFn (srAtoms φ τ) p₀ x < 1 - μ / 3) ∧
      0 < M ∧ 0 ≤ ε₁ ∧ ε₁ / (M * (1 - 1 / 2 : ℝ)) < h / 2 := by
  dsimp only
  set c₁ : ℝ := Real.sqrt |iteratedDeriv 2 κ 0|
  set b : ι → ℝ := fun i ↦ c₁ * a i * t i / τ
  set Γ := discretizedGamma (srAtoms φ τ) xGrid
  set zStar := srPack a b
  set s := groupSignOn (restrictToSupport I zStar)
  set w := (gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I) s
  set p₀ := preCertificate Γ I zStar
  set M : ℝ := ((1 - δ) / 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0|
  set ε₁ : ℝ := (4 / τ ^ 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0| * T
  have hφ2 : ContDiff ℝ 2 φ := hφ3.of_le (by decide)
  have hκ2c : ContDiff ℝ 2 κ := hκ4.of_le (by decide)
  have hc2_pos : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2neg)
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr hc2_pos
  have hκ4_pos : 0 < iteratedDeriv 4 κ 0 := iteratedDeriv_four_pos_of_ti hφ hφ2 hκ4 hκ0 hκ2neg
  have hΔ_nn : 0 ≤ Δmin := by linarith
  have hδmin_nn : 0 ≤ δmin := ((isKernelDecayBound_iff κ Δmin δmin).mp hdec).1
  have h1τ : 0 < 1 - τ ^ 2 := by nlinarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hδ_quarter : δmin ≤ 1 / 4 := le_trans hδmin_le (min_le_left _ _)
  have hδ_half : δmin < 1 / 2 := by linarith
  have hδ_hess : δmin ≤ (1 - δ) * (1 - τ ^ 2) /
      (16 * (1 + τ⁻¹) ^ 2 * (1 + τ ^ 2) * (1 + 2 * B) * (1 + 3 * B)) :=
    le_trans hδmin_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_far : δmin ≤ μ / (6 * (1 + τ ^ 2) * (2 * B + 1) ^ 2 * (1 + τ⁻¹) ^ 2) :=
    le_trans hδmin_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hbij : Function.Bijective (gramRestrict Γ I) :=
    (gramRestrict_srAtoms_bijective_and_bounds hφ hφ2 hκ2c heven hκ0 hκ2neg hτ_pos hΔ_nn hdec
      hδ_half hsep).1
  have hws : gramRestrict Γ I w = s := by
    have hmem : s ∈ (gramRestrict Γ I).range := by
      obtain ⟨u, hu⟩ := hbij.2 s; exact ⟨u, hu⟩
    exact ContinuousLinearMap.apply_moorePenrose_of_mem_range _ _ hmem
  have hp₀_eq : p₀ = groupOpRestrict Γ I w := preCertificate_def Γ I zStar
  have hSupp : groupSupport zStar = I := by
    ext i
    rw [mem_groupSupport]
    constructor
    · intro hne
      by_contra hi
      apply hne
      ext k
      fin_cases k
      · simp [zStar, ha_zero i hi]
      · simp [zStar, b, ha_zero i hi]
    · intro hi h0
      have ha0 : a i = 0 := by
        simpa [zStar] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      exact ha_ne i hi ha0
  have hN : SatisfiesNullspaceCondition Γ I zStar :=
    satisfiesNullspaceCondition_of_gram_bijective Γ hbij zStar
  have hs_coords : ∀ i : I,
      s i 0 = a i.1 / Real.sqrt (a i.1 ^ 2 + b i.1 ^ 2) ∧
      s i 1 = b i.1 / Real.sqrt (a i.1 ^ 2 + b i.1 ^ 2) := fun i ↦ by
    constructor
    · simp only [s, groupSignOn_apply, restrictToSupport_apply, zStar, norm_srPack_apply,
        PiLp.smul_apply, srPack_apply_zero, smul_eq_mul, inv_mul_eq_div]
    · simp only [s, groupSignOn_apply, restrictToSupport_apply, zStar, norm_srPack_apply,
        PiLp.smul_apply, srPack_apply_one, smul_eq_mul, inv_mul_eq_div]
  have hCs_le : ‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖ ≤ 1 + τ⁻¹ := by
    have h0 : ‖(fun j : I ↦ s j 0)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have hjne : restrictToSupport I zStar j ≠ 0 := by
        rw [restrictToSupport_apply]; exact mem_groupSupport.mp (hSupp.symm ▸ j.2)
      calc
        ‖s j 0‖ ≤ ‖s j‖ := PiLp.norm_apply_le (s j) 0
        _ = 1 := norm_groupSignOn_apply hjne
    have h1 : ‖(fun j : I ↦ s j 1)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have hjne : restrictToSupport I zStar j ≠ 0 := by
        rw [restrictToSupport_apply]; exact mem_groupSupport.mp (hSupp.symm ▸ j.2)
      calc
        ‖s j 1‖ ≤ ‖s j‖ := PiLp.norm_apply_le (s j) 1
        _ = 1 := norm_groupSignOn_apply hjne
    have hinv_nn : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ_pos.le
    nlinarith
  set Cs : ℝ := ‖(fun j : I ↦ s j 0)‖ + τ⁻¹ * ‖(fun j : I ↦ s j 1)‖
  set CsMax : ℝ := 1 + τ⁻¹
  have hCs_nn : 0 ≤ Cs := add_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hτ_pos.le)
    (norm_nonneg _))
  have hM_pos : 0 < M := by positivity
  have hε₁_nn : 0 ≤ ε₁ := by positivity
  have hgrad_ratio : ε₁ / (M * (1 - 1 / 2 : ℝ)) < h / 2 := by
    have hMhalf : 0 < M * (1 - 1 / 2 : ℝ) := by positivity
    rw [div_lt_iff₀ hMhalf]
    have hT_strict : T < (τ ^ 2 * (1 - δ) / 32) * h := by
      have : 0 < (τ ^ 2 * (1 - δ) / 64) * h := by positivity
      linarith
    have hmul : (4 / τ ^ 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0| * T <
        (4 / τ ^ 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0| * ((τ ^ 2 * (1 - δ) / 32) * h) :=
      mul_lt_mul_of_pos_left hT_strict (by positivity)
    have hrhs : (4 / τ ^ 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0| *
        ((τ ^ 2 * (1 - δ) / 32) * h) = h / 2 * (M * (1 - 1 / 2 : ℝ)) := by
      dsimp only [M]; field_simp [hτ_pos.ne']; ring
    linarith
  have htail_le : (2 * τ ^ 2 * δmin / (1 - 2 * δmin)) * Cs ≤ 1 - τ ^ 2 :=
    thmG_grad_tail_le hτ_pos hτ_hi hδ_pos hB_nonneg hδmin_nn hδ_quarter hCs_nn hCs_le hδ_hess
  have herr_hess_le : 2 * |iteratedDeriv 2 κ 0| * hessianErrConst τ δmin B Cs * δmin ≤ M :=
    thmG_hess_err_le hτ_pos hB_nonneg hc2_pos.le hδmin_nn hδ_quarter hCs_nn hCs_le hδ_hess
  obtain ⟨herr_far_near, herr_far_glob⟩ :=
    thmG_far_err_le hτ_pos hμ_lt hB_nonneg hδmin_nn hδ_quarter hCs_nn hCs_le hδ_far
  -- Step 1: Gradient bound at every support grid point `x_i`
  have hf₀_deriv : ∀ i ∈ I, |deriv (dualCertificateFn (srAtoms φ τ) p₀) (xGrid i)| ≤ ε₁ := by
    intro i hi
    rw [hp₀_eq]
    have hbase := abs_deriv_dualCertificateFn_at_grid_le hφ hφ2 hκ4 heven hκ0 hκ2neg
      hτ_pos hΔ_nn hdec hδ_half hsep hws ⟨i, hi⟩
    obtain ⟨_, hunit_i, _, _, hsb_le⟩ :=
      srSign_props hc₁_pos hτ_pos (ha_ne i hi) ((ht_le i hi).trans hT_half)
    have hsa_le : |s ⟨i, hi⟩ 0| ≤ 1 := by
      have hsq : |s ⟨i, hi⟩ 0| ^ 2 ≤ 1 ^ 2 := by
        rw [sq_abs, one_pow, (hs_coords ⟨i, hi⟩).1]
        linarith [hunit_i, sq_nonneg (b i / Real.sqrt (a i ^ 2 + b i ^ 2))]
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
    have hsb_i : |s ⟨i, hi⟩ 1| ≤ c₁ * T / τ := by
      rw [(hs_coords ⟨i, hi⟩).2]
      exact hsb_le.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ht_le i hi) hc₁_pos.le) hτ_pos.le)
    have hinner : |1 - τ ^ 2| * |s ⟨i, hi⟩ 0| + (2 * τ ^ 2 * δmin / (1 - 2 * δmin)) * Cs ≤
        2 * (1 - τ ^ 2) := by
      rw [abs_of_pos h1τ]
      have h1 : (1 - τ ^ 2) * |s ⟨i, hi⟩ 0| ≤ 1 - τ ^ 2 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hsa_le h1τ.le
      linarith
    have hpref : 2 * |s ⟨i, hi⟩ 1| * c₁ / τ ≤ 2 * (c₁ * T / τ) * c₁ / τ := by gcongr
    have hrhs_eq : (2 * (c₁ * T / τ) * c₁ / τ) * (2 * (1 - τ ^ 2)) = ε₁ := by
      have hc1sq : c₁ * c₁ = |iteratedDeriv 2 κ 0| := Real.mul_self_sqrt hc2_pos.le
      dsimp only [ε₁]
      calc (2 * (c₁ * T / τ) * c₁ / τ) * (2 * (1 - τ ^ 2))
            = (4 / τ ^ 2) * (1 - τ ^ 2) * (c₁ * c₁) * T := by field_simp [hτ_pos.ne']; ring
        _ = (4 / τ ^ 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0| * T := by rw [hc1sq]
    have h1m2 : 0 < 1 - 2 * δmin := by linarith
    have hinner_nn : 0 ≤ |1 - τ ^ 2| * |s ⟨i, hi⟩ 0| +
        (2 * τ ^ 2 * δmin / (1 - 2 * δmin)) * Cs := by positivity
    exact hbase.trans ((mul_le_mul hpref hinner hinner_nn (by positivity)).trans_eq hrhs_eq)
  -- Step 2: Hessian bound near every support grid point `x_i`
  have hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn (srAtoms φ τ) p₀) x ≤ -M := by
    intro i hi x hx
    rw [hp₀_eq]
    have hx_dist : ∀ j : I, j ≠ ⟨i, hi⟩ → Δmin / 2 ≤ |x - xGrid j.1| := fun j hj ↦ by
      have h1 := hsep i hi j.1 j.2 (fun h ↦ hj (Subtype.ext h.symm))
      have h2 : |xGrid i - x| ≤ r := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have htri : |xGrid i - xGrid j.1| ≤ |xGrid i - x| + |x - xGrid j.1| := by
        simpa [sub_add_sub_cancel] using abs_add_le (xGrid i - x) (x - xGrid j.1)
      linarith
    have hlem := iteratedDeriv_two_dualCertificateFn_le hφ hφ2 hκ4 heven hκ0 hκ2neg hτ_pos hΔ_nn
      hdec hδ_half hB hsep hws ⟨i, hi⟩ hx_dist
    obtain ⟨hsa_ne, _, hhalf, _, _⟩ :=
      srSign_props hc₁_pos hτ_pos (ha_ne i hi) ((ht_le i hi).trans hT_half)
    have hy_mem : x - xGrid i ∈ Set.Icc (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨hK01, hK2⟩ := hK_near i hi (x - xGrid i) hy_mem
    have hsa_eq := (hs_coords ⟨i, hi⟩).1
    have hsb_eq := (hs_coords ⟨i, hi⟩).2
    have hs0_ne : s ⟨i, hi⟩ 0 ≠ 0 := by rw [hsa_eq]; exact hsa_ne
    have hG_hess : iteratedDeriv 2 (approxCertFn κ τ (s ⟨i, hi⟩ 0) (s ⟨i, hi⟩ 1)) (x - xGrid i) ≤
        (1 - δ) * iteratedDeriv 2 (approxCertFn κ τ (s ⟨i, hi⟩ 0) (s ⟨i, hi⟩ 1)) 0 := by
      rw [iteratedDeriv_two_approxCertFn hκ4 hκ2neg hτ_pos.ne',
        iteratedDeriv_two_approxCertFn hκ4 hκ2neg hτ_pos.ne',
        iteratedDeriv_two_kernelK1_zero heven τ, mul_zero, sub_zero]
      have hfactor : s ⟨i, hi⟩ 0 ^ 2 * iteratedDeriv 2 (kernelK0 κ τ) (x - xGrid i) +
            s ⟨i, hi⟩ 1 ^ 2 * iteratedDeriv 2 (kernelK2 κ τ) (x - xGrid i) -
            2 * s ⟨i, hi⟩ 0 * s ⟨i, hi⟩ 1 * τ⁻¹ *
              iteratedDeriv 2 (kernelK1 κ τ) (x - xGrid i) =
          s ⟨i, hi⟩ 0 ^ 2 * (iteratedDeriv 2 (kernelK0 κ τ) (x - xGrid i) -
            (2 * s ⟨i, hi⟩ 1 / (τ * s ⟨i, hi⟩ 0)) *
              iteratedDeriv 2 (kernelK1 κ τ) (x - xGrid i)) +
          s ⟨i, hi⟩ 1 ^ 2 * iteratedDeriv 2 (kernelK2 κ τ) (x - xGrid i) := by
        field_simp [hs0_ne, hτ_pos.ne']; ring
      rw [hfactor]
      rw [← hsa_eq, ← hsb_eq] at hK01
      have h1 := mul_le_mul_of_nonneg_left hK01 (sq_nonneg (s ⟨i, hi⟩ 0))
      have h2 := mul_le_mul_of_nonneg_left hK2 (sq_nonneg (s ⟨i, hi⟩ 1))
      linarith
    have hG0_le : iteratedDeriv 2 (approxCertFn κ τ (s ⟨i, hi⟩ 0) (s ⟨i, hi⟩ 1)) 0 ≤
        -|iteratedDeriv 2 κ 0| * (1 - τ ^ 2) := by
      rw [iteratedDeriv_two_approxCertFn_zero hκ4 heven hκ0 hκ2neg hτ_pos.ne']
      have hk4_term : 0 ≤ iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2 := by
        have hk2sq : 0 < iteratedDeriv 2 κ 0 ^ 2 := sq_pos_of_neg hκ2neg
        have hτsq : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
        have hmul : iteratedDeriv 2 κ 0 ^ 2 ≤ τ ^ 2 * iteratedDeriv 4 κ 0 :=
          (div_le_iff₀ hκ4_pos).mp hτ_lo
        rw [sub_nonneg, inv_pow, inv_le_iff_one_le_mul₀ hτsq, div_mul_eq_mul_div,
          le_div_iff₀ hk2sq]
        linarith
      have hbrack : (1 / 2 : ℝ) * (1 - τ ^ 2) ≤
          s ⟨i, hi⟩ 0 ^ 2 * (1 - τ ^ 2) +
            s ⟨i, hi⟩ 1 ^ 2 * (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2) := by
        have h1 : (1 / 2 : ℝ) * (1 - τ ^ 2) ≤ s ⟨i, hi⟩ 0 ^ 2 * (1 - τ ^ 2) := by
          rw [hsa_eq]; exact mul_le_mul_of_nonneg_right hhalf h1τ.le
        have h2 : 0 ≤ s ⟨i, hi⟩ 1 ^ 2 *
            (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2) :=
          mul_nonneg (sq_nonneg _) hk4_term
        linarith
      have hscaled := mul_le_mul_of_nonneg_left hbrack (show 0 ≤ -iteratedDeriv 2 κ 0 by linarith)
      rw [abs_of_neg hκ2neg]
      linarith
    have hmain_le : (1 - δ) * iteratedDeriv 2 (approxCertFn κ τ (s ⟨i, hi⟩ 0) (s ⟨i, hi⟩ 1)) 0 ≤
        -2 * M := by
      have h1 := mul_le_mul_of_nonneg_left hG0_le h1δ.le
      dsimp only [M]; linarith
    linarith [hlem, hG_hess, hmain_le, herr_hess_le]
  -- Step 3: Far bound outside `⋃_{i ∈ I} [x_i - r, x_i + r]`
  have hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn (srAtoms φ τ) p₀ x < 1 - μ / 3 := by
    intro x hx_out
    have hfar_le : dualCertificateFn (srAtoms φ τ) p₀ x ≤ 1 - μ / 2 := by
      rw [hp₀_eq]
      by_cases hnear : ∃ i₀ : I, |x - xGrid i₀.1| < Δmin / 2
      · obtain ⟨i₀, hi₀_lt⟩ := hnear
        have hx_others : ∀ j : I, j ≠ i₀ → Δmin / 2 ≤ |x - xGrid j.1| := fun j hj ↦ by
          have h1 := hsep i₀.1 i₀.2 j.1 j.2 (fun h ↦ hj (Subtype.ext h.symm))
          have htri : |xGrid i₀.1 - xGrid j.1| ≤ |xGrid i₀.1 - x| + |x - xGrid j.1| := by
            simpa [sub_add_sub_cancel] using abs_add_le (xGrid i₀.1 - x) (x - xGrid j.1)
          rw [abs_sub_comm (xGrid i₀.1) x] at htri
          linarith
        have hr_dist : r ≤ |x - xGrid i₀.1| := by
          by_contra hlt
          push Not at hlt
          apply hx_out i₀.1 i₀.2
          have habs := abs_le.mp hlt.le
          exact ⟨by linarith, by linarith⟩
        obtain ⟨hsa_ne, hunit_i, _, _, _⟩ :=
          srSign_props hc₁_pos hτ_pos (ha_ne i₀.1 i₀.2) ((ht_le i₀.1 i₀.2).trans hT_half)
        obtain ⟨hK01, hK2⟩ := hK_far i₀.1 i₀.2 (x - xGrid i₀.1) hr_dist
        have hsa_eq := (hs_coords i₀).1
        have hsb_eq := (hs_coords i₀).2
        have hs0_ne : s i₀ 0 ≠ 0 := by rw [hsa_eq]; exact hsa_ne
        have hG_far : |approxCertFn κ τ (s i₀ 0) (s i₀ 1) (x - xGrid i₀.1)| ≤ 1 - μ := by
          rw [approxCertFn_eq_linear_comb hκ2c hκ2neg hτ_pos.ne']
          have hfactor : s i₀ 0 ^ 2 * kernelK0 κ τ (x - xGrid i₀.1) +
                s i₀ 1 ^ 2 * kernelK2 κ τ (x - xGrid i₀.1) -
                2 * s i₀ 0 * s i₀ 1 * τ⁻¹ * kernelK1 κ τ (x - xGrid i₀.1) =
              s i₀ 0 ^ 2 * (kernelK0 κ τ (x - xGrid i₀.1) -
                (2 * s i₀ 1 / (τ * s i₀ 0)) * kernelK1 κ τ (x - xGrid i₀.1)) +
              s i₀ 1 ^ 2 * kernelK2 κ τ (x - xGrid i₀.1) := by
            field_simp [hs0_ne, hτ_pos.ne']; ring
          rw [hfactor]
          rw [← hsa_eq, ← hsb_eq] at hK01
          have htri := abs_add_le
            (s i₀ 0 ^ 2 * (kernelK0 κ τ (x - xGrid i₀.1) -
              (2 * s i₀ 1 / (τ * s i₀ 0)) * kernelK1 κ τ (x - xGrid i₀.1)))
            (s i₀ 1 ^ 2 * kernelK2 κ τ (x - xGrid i₀.1))
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (s i₀ 0)),
            abs_of_nonneg (sq_nonneg (s i₀ 1))] at htri
          have hunit' : s i₀ 0 ^ 2 + s i₀ 1 ^ 2 = 1 := by rw [hsa_eq, hsb_eq]; exact hunit_i
          have h1 := mul_le_mul_of_nonneg_left hK01 (sq_nonneg (s i₀ 0))
          have h2 := mul_le_mul_of_nonneg_left hK2 (sq_nonneg (s i₀ 1))
          have hsum : s i₀ 0 ^ 2 * (1 - μ) + s i₀ 1 ^ 2 * (1 - μ) = 1 - μ := by
            rw [← add_mul, hunit', one_mul]
          linarith
        exact dualCertificateFn_le_far hφ hφ2 hκ4 heven hκ0 hκ2neg hτ_pos hΔ_nn hdec hδ_half hB
          hsep hws i₀ hx_others hG_far herr_far_near
      · push Not at hnear
        have hglob := dualCertificateFn_le_of_forall_dist_ge hφ hφ2 hκ2c heven hκ0 hκ2neg
          hτ_pos hΔ_nn hdec hδ_half hsep hws hnear
        exact hglob.trans herr_far_glob
    linarith
  -- Step 4: `(IC)` via exact interpolation on `I` and `dualCertificateFn_lt_one_off_support`
  have hIC : SatisfiesIC Γ I zStar := by
    rw [satisfiesIC_iff]
    have hon : ∀ i ∈ I, (Γ i).adjoint p₀ = groupSign zStar i := fun i hi ↦ by
      have h1 : gramRestrict Γ I w ⟨i, hi⟩ = s ⟨i, hi⟩ := by rw [hws]
      simpa only [gramRestrict_apply, groupOpRestrict_adjoint_apply, hp₀_eq, s,
        groupSignOn_restrictToSupport, restrictToSupport_apply] using h1
    refine ⟨hon, fun j hj ↦ ?_⟩
    obtain ⟨_, hsr_cd, B₀, hB₀_pos, B₁, hB₁_pos, B₂, hB₂_pos, hB₀, hB₁, hB₂⟩ :=
      srAtoms_operator_bounds_of_ti hφ hφ3 hκ4 hκ0 hκ2neg hτ_pos hM₂ hM₃
    have hp₀_on : ∀ i ∈ I, dualCertificateFn (srAtoms φ τ) p₀ (xGrid i) = 1 := fun i hi ↦ by
      rw [dualCertificateFn_def, ← discretizedGamma_apply (srAtoms φ τ) xGrid i]
      rw [hon i hi, norm_groupSign_apply (mem_groupSupport.mp (hSupp.symm ▸ hi)), one_pow]
    have hR_pos : 0 < discretizedRadius ‖p₀‖ B₀ B₁ B₂ ε₁ M (μ / 3) (1 / 2 : ℝ) h :=
      discretizedRadius_pos (norm_nonneg p₀) hB₀_pos hB₁_pos hB₂_pos hM_pos (by positivity)
        (by norm_num) (by norm_num) hgrad_ratio
    have hlt := dualCertificateFn_lt_one_off_support hsr_cd hB₀_pos hB₁_pos hB₂_pos hB₀ hB₁ hB₂
      hp₀_on hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos (by norm_num) (by norm_num) hε₁_nn
      hgrad_ratio (by simpa [discretizedRadius_def] using hR_pos) j hj
    rw [dualCertificateFn_def, ← discretizedGamma_apply (srAtoms φ τ) xGrid j] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
  exact ⟨hbij, hSupp, hN, hIC, hf₀_deriv, hf₀_hess, hf₀_far, hM_pos, hε₁_nn, hgrad_ratio⟩


end Theorem3CertificateAndMain

end

end Papers.arxiv_2311_09928
