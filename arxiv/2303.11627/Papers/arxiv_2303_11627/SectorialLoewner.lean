module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2303_11627.Defs
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Loewner Monotonicity and Upper Singular-Value Estimates for Sectorial Operators

Formalizes compact positive square roots, Loewner monotonicity of singular values, and Section 3.1
upper singular-value estimates (`\label{eq4a}`, Kato factorization $B = S(I + iK)S$, and
$s_{2m}(B) \le \sqrt{2}\sec\theta\, s_m(\mathfrak{Re}\,B)$) from M. V. Kukushkin,
*Schatten-von Neumann classes with more subtle asymptotics than one of the power type*
(`arXiv:2303.11627v1`).

## Main declarations

- `exists_compact_isPositive_sq_eq`, `singularValue_le_of_norm_apply_le`,
  `singularValue_le_of_isPositive_le`.
- `eq4a_quadratic`, `exists_kato_factorization_of_isSectorialCLM`,
  `singularValue_imaginaryPart_two_mul_le`, `singularValue_two_mul_le_sec_mul_realPart`,
  `singularValue_two_mul_le_sqrt_two_sec`, `singularValue_two_mul_add_one_le_sqrt_two_sec`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1–1487):
- Section 3.1 (lines 251–300): upper singular-value estimates.

## Formalization Notes

- At line 289 of `arXiv:2303.11627v1`, the paper states
  $|\lambda_n(\mathfrak{Im}\,B)| \le \tan\theta\,\lambda_n(\mathfrak{Re}\,B)$ without index
  doubling; `singularValue_imaginaryPart_two_mul_le` proves the sharp shifted-index bound
  $s_{2m}(\mathfrak{Im}\,B) \le \tan\theta\,s_m(\mathfrak{Re}\,B)$ via Kato's factorization
  $B = S(I + iK)S$, which still yields the upper singular-value bounds at line 298.
-/

open scoped InnerProductSpace NNReal ENNReal ComplexStarModule
open Filter Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Inner-product helpers, compact positive square root, and Loewner monotonicity -/

section SquareRootAndLoewner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem re_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private theorem norm_inner_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

private theorem im_inner_self_of_isSelfAdjoint [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (x : H) : (⟪x, T x⟫_ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp <| by
    rw [inner_conj_symm, ← hT.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]

/-- Real part of `⟪x, (T * T) x⟫_ℂ` equals `‖T x‖^2` for self-adjoint `T`. -/
theorem re_inner_sq_of_isSelfAdjoint [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (x : H) : (⟪x, (T * T) x⟫_ℂ).re = ‖T x‖ ^ 2 := by
  have h1 : ⟪x, (T * T) x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
    rw [mul_apply_eq_comp, ← hT.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]
  rw [h1, re_inner_self_eq_norm_sq]

/-- Dense range from trivial orthogonal complement of the range. -/
theorem denseRange_of_range_orthogonal_eq_bot {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} (hbot : T.rangeᗮ = ⊥) : DenseRange T := by
  have htop : T.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]
  intro y
  have hy : y ∈ (T.range.topologicalClosure : Set F) := by rw [htop]; trivial
  rwa [Submodule.topologicalClosure_coe, LinearMap.coe_range] at hy

private theorem isPositive_sqrt [CompleteSpace H] (P : H →L[ℂ] H) : (CFC.sqrt P).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)

private theorem sqrt_mul_sqrt_eq [CompleteSpace H] {P : H →L[ℂ] H} (hP : P.IsPositive) :
    CFC.sqrt P * CFC.sqrt P = P :=
  CFC.sqrt_mul_sqrt_self P (ContinuousLinearMap.nonneg_iff_isPositive.mpr hP)

/-- Singular values of `T* ∘ T` equal squares of singular values of `T`. -/
theorem singularValue_adjoint_comp_self_eq [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) :
    (T.adjoint ∘L T).singularValue n = T.singularValue n ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
    set s : ℝ := Real.sqrt (u : ℝ)
    have hsu : s ^ 2 = (u : ℝ) := Real.sq_sqrt u.coe_nonneg
    have hTs : (T.singularValue n : ℝ) < s := by
      have hsq : (T.singularValue n : ℝ) ^ 2 < s ^ 2 := by rw [hsu]; exact_mod_cast hu
      nlinarith [(T.singularValue n).coe_nonneg, Real.sqrt_nonneg (u : ℝ)]
    set P : H →L[ℂ] H := T.modulus
    have hP_sa : IsSelfAdjoint P := T.isSelfAdjoint_modulus
    have hPid : P = cfc (fun t : ℝ ↦ t) P := (cfc_id' ℝ P hP_sa).symm
    let g : ℝ → ℝ := fun t ↦ Real.sqrt (max (t ^ 2 - s ^ 2) 0)
    have hg : Continuous g :=
      Real.continuous_sqrt.comp (((continuous_pow 2).sub continuous_const).max continuous_const)
    set R : H →L[ℂ] H := cfc g P
    have hR_sa : IsSelfAdjoint R := (cfc_nonneg (a := P) fun _ _ ↦ Real.sqrt_nonneg _).isSelfAdjoint
    have hgsq (t : ℝ) : g t ^ 2 = max (t ^ 2 - s ^ 2) 0 := Real.sq_sqrt (le_max_right _ _)
    have hrsmul (r : ℝ) (A : H →L[ℂ] H) (y : H) : ((r • A) y : H) = (r : ℂ) • (A y) := by
      rw [← smul_one_smul ℂ r A, smul_apply, Complex.real_smul, mul_one]
    have hRR : R ∘L R = cfc (fun t : ℝ ↦ g t ^ 2) P := by
      change R * R = _; rw [← cfc_mul g g P hg.continuousOn hg.continuousOn]
      exact cfc_congr fun t _ ↦ (sq (g t)).symm
    have hPR_norm (y : H) :
        ‖P (R y)‖ ^ 2 = (⟪y, cfc (fun t : ℝ ↦ t ^ 2 * g t ^ 2) P y⟫_ℂ).re := by
      have hPR : (P ∘L R).adjoint ∘L (P ∘L R) = cfc (fun t : ℝ ↦ t ^ 2 * g t ^ 2) P := by
        rw [ContinuousLinearMap.adjoint_comp, T.adjoint_modulus, hR_sa.adjoint_eq]
        change R * P * (P * R) = _
        have h1 : R * P = cfc (fun t : ℝ ↦ g t * t) P := by
          conv_lhs => rw [hPid]
          exact (cfc_mul g (fun t : ℝ ↦ t) P hg.continuousOn continuous_id.continuousOn).symm
        have h2 : P * R = cfc (fun t : ℝ ↦ t * g t) P := by
          conv_lhs => rw [hPid]
          exact (cfc_mul (fun t : ℝ ↦ t) g P continuous_id.continuousOn hg.continuousOn).symm
        rw [h1, h2, ← cfc_mul (fun t : ℝ ↦ g t * t) (fun t : ℝ ↦ t * g t) P
          (hg.mul continuous_id).continuousOn (continuous_id.mul hg).continuousOn]
        exact cfc_congr fun t _ ↦ by ring
      rw [← re_inner_self_eq_norm_sq, ← ContinuousLinearMap.comp_apply P R,
        ← ContinuousLinearMap.adjoint_inner_right (P ∘L R),
        ← ContinuousLinearMap.comp_apply (P ∘L R).adjoint (P ∘L R), hPR]
    have hR_norm (y : H) :
        s ^ 2 * ‖R y‖ ^ 2 = (⟪y, cfc (fun t : ℝ ↦ s ^ 2 * g t ^ 2) P y⟫_ℂ).re := by
      have hsc : cfc (fun t : ℝ ↦ s ^ 2 * g t ^ 2) P = (s ^ 2 : ℝ) • (R ∘L R) := by
        rw [hRR, ← cfc_const_mul (s ^ 2) (fun t : ℝ ↦ g t ^ 2) P (hg.pow 2).continuousOn]
      rw [hsc, hrsmul, inner_smul_right, Complex.re_ofReal_mul]
      congr 1; exact (re_inner_sq_of_isSelfAdjoint hR_sa y).symm
    have hcoerc (y : H) : s * ‖R y‖ ≤ ‖T (R y)‖ := by
      have hle_op : cfc (fun t : ℝ ↦ s ^ 2 * g t ^ 2) P ≤ cfc (fun t : ℝ ↦ t ^ 2 * g t ^ 2) P := by
        refine (cfc_le_iff (fun t : ℝ ↦ s ^ 2 * g t ^ 2) (fun t : ℝ ↦ t ^ 2 * g t ^ 2) P
          (continuous_const.mul (hg.pow 2)).continuousOn
          ((continuous_pow 2).mul (hg.pow 2)).continuousOn hP_sa).mpr fun t _ ↦ ?_
        rw [hgsq]; rcases le_or_gt (t ^ 2) (s ^ 2) with hts | hst
        · rw [max_eq_right (sub_nonpos.mpr hts)]; simp
        · rw [max_eq_left (sub_nonneg.mpr hst.le)]
          exact mul_le_mul_of_nonneg_right hst.le (sub_nonneg.mpr hst.le)
      have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (sub_nonneg.mpr hle_op)).re_inner_nonneg_right y
      rw [sub_apply, inner_sub_right, map_sub, sub_nonneg, RCLike.re_to_complex,
        RCLike.re_to_complex, ← hR_norm y, ← hPR_norm y, T.norm_modulus_apply] at hre
      exact le_of_sq_le_sq (by simpa [mul_pow] using hre) (norm_nonneg _)
    set W : Submodule ℂ H := LinearMap.range (R : H →ₗ[ℂ] H)
    have hW_rank : Module.rank ℂ W ≤ n := by
      by_contra hgt
      exact hTs.not_ge (T.le_singularValue_of_lt_rank (not_le.mp hgt) fun z ⟨y, hy⟩ ↦ hy ▸ hcoerc y)
    have hker (x : H) (hx : x ∈ Wᗮ) : R x = 0 := inner_self_eq_zero.mp <| by
      have horth := (Submodule.mem_orthogonal W x).mp hx (R (R x)) ⟨R x, rfl⟩
      rw [← ContinuousLinearMap.adjoint_inner_right, hR_sa.adjoint_eq, ← inner_conj_symm, horth,
        map_zero]
    refine ((T.adjoint ∘L T).singularValue_le_nnnorm_comp_orthogonal hW_rank).trans ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, ← hsu]
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg s) fun x ↦ ?_
    have hA_sq : ((T.adjoint ∘L T) ∘L (T.adjoint ∘L T)) = cfc (fun t : ℝ ↦ t ^ 4) P := by
      rw [← T.modulus_comp_modulus]; change P * P * (P * P) = _
      have hP2 : P * P = cfc (fun t : ℝ ↦ t * t) P := by
        conv_lhs => rw [hPid]
        exact (cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) P
          continuous_id.continuousOn continuous_id.continuousOn).symm
      rw [hP2, ← cfc_mul (fun t : ℝ ↦ t * t) (fun t : ℝ ↦ t * t) P
        (continuous_id.mul continuous_id).continuousOn
        (continuous_id.mul continuous_id).continuousOn]
      exact cfc_congr fun t _ ↦ by ring
    obtain ⟨M, hM⟩ := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ)
      (p := IsSelfAdjoint) P).isBounded.subset_closedBall 0
    have hle_cfc : cfc (fun t : ℝ ↦ t ^ 4) P ≤
        cfc (fun t : ℝ ↦ s ^ 4 + (M ^ 2 + s ^ 2) * g t ^ 2) P := by
      refine (cfc_le_iff (fun t : ℝ ↦ t ^ 4) (fun t : ℝ ↦ s ^ 4 + (M ^ 2 + s ^ 2) * g t ^ 2) P
        (continuous_pow 4).continuousOn
        (continuous_const.add (continuous_const.mul (hg.pow 2))).continuousOn hP_sa).mpr
        fun t ht ↦ ?_
      have htM : t ^ 2 ≤ M ^ 2 := by
        have hnorm : |t| ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM ht
        nlinarith [abs_nonneg t, sq_abs t]
      rw [hgsq]; rcases le_or_gt (t ^ 2) (s ^ 2) with hts | hst
      · nlinarith [sq_nonneg t, sq_nonneg s, mul_nonneg (add_nonneg (sq_nonneg M) (sq_nonneg s))
          (le_max_right (t ^ 2 - s ^ 2) 0)]
      · rw [max_eq_left (sub_nonneg.mpr hst.le)]; nlinarith [sub_nonneg.mpr hst.le]
    have hdecomp : cfc (fun t : ℝ ↦ s ^ 4 + (M ^ 2 + s ^ 2) * g t ^ 2) P =
        (s ^ 4 : ℝ) • (1 : H →L[ℂ] H) + (M ^ 2 + s ^ 2 : ℝ) • (R ∘L R) := by
      rw [cfc_add (f := fun _ : ℝ ↦ s ^ 4) (g := fun t : ℝ ↦ (M ^ 2 + s ^ 2) * g t ^ 2) (a := P)
          continuous_const.continuousOn (continuous_const.mul (hg.pow 2)).continuousOn,
        cfc_const (s ^ 4) P,
        cfc_const_mul (M ^ 2 + s ^ 2) (fun t : ℝ ↦ g t ^ 2) P (hg.pow 2).continuousOn,
        hRR, Algebra.algebraMap_eq_smul_one]
    have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (sub_nonneg.mpr hle_cfc)).re_inner_nonneg_right (x : H)
    have hone : ((1 : H →L[ℂ] H) (x : H) : H) = (x : H) := rfl
    rw [sub_apply, inner_sub_right, map_sub, sub_nonneg, hdecomp, add_apply, hrsmul, hrsmul,
      inner_add_right, map_add, inner_smul_right, inner_smul_right, RCLike.re_to_complex,
      RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      hone, re_inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply, hker x x.2, map_zero,
      inner_zero_right, Complex.zero_re, mul_zero, add_zero, ← hA_sq] at hre
    change (⟪(x : H), ((T.adjoint ∘L T) * (T.adjoint ∘L T)) (x : H)⟫_ℂ).re ≤
      s ^ 4 * ‖(x : H)‖ ^ 2 at hre
    rw [re_inner_sq_of_isSelfAdjoint T.isPositive_adjoint_comp_self.isSelfAdjoint (x : H)] at hre
    exact le_of_sq_le_sq (by simpa [mul_pow, ← pow_mul] using hre) (by positivity)
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have : Nonempty {V : Submodule ℂ H // Module.rank ℂ V ≤ n} := ⟨⟨⊥, by simp⟩⟩
    rw [ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal] at hr
    obtain ⟨⟨V, hV⟩, hVr⟩ := exists_lt_of_ciInf_lt hr
    have hT : ‖T ∘L Vᗮ.subtypeL‖₊ ^ 2 ≤ r := by
      rw [sq, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm]
      have hnorm : ‖T ∘L Vᗮ.subtypeL‖ ≤ Real.sqrt (r : ℝ) :=
        ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ by
          have hsq : ‖T x‖ ^ 2 ≤ (r : ℝ) * ‖x‖ ^ 2 := calc
            ‖T x‖ ^ 2 = (⟪(x : H), (T.adjoint ∘L T) x⟫_ℂ).re := by
              rw [← re_inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.adjoint_inner_right]
            _ ≤ ‖(x : H)‖ * ‖((T.adjoint ∘L T) ∘L Vᗮ.subtypeL) x‖ :=
              (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
            _ ≤ ‖x‖ * (‖(T.adjoint ∘L T) ∘L Vᗮ.subtypeL‖ * ‖x‖) := by
              change ‖x‖ * _ ≤ _; gcongr; exact ((T.adjoint ∘L T) ∘L Vᗮ.subtypeL).le_opNorm x
            _ ≤ ‖x‖ * ((r : ℝ) * ‖x‖) := by gcongr; exact_mod_cast hVr.le
            _ = (r : ℝ) * ‖x‖ ^ 2 := by ring
          exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt r.coe_nonneg]) (by positivity)
      exact (mul_le_mul hnorm hnorm (norm_nonneg (T ∘L Vᗮ.subtypeL)) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt r.coe_nonneg)
    exact (pow_le_pow_left' (T.singularValue_le_nnnorm_comp_orthogonal hV) 2).trans hT

/-- Singular values of `T ∘ T*` equal squares of singular values of `T`. -/
theorem singularValue_self_comp_adjoint_eq [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) :
    (T ∘L T.adjoint).singularValue n = T.singularValue n ^ 2 := by
  have h := singularValue_adjoint_comp_self_eq T.adjoint n
  rwa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.singularValue_adjoint] at h

/-- Sandwiched singular-value bound `s_{2m}(S U S) ≤ ‖U‖ s_m(P)` when `S ≥ 0` and `S^2 = P`. -/
theorem singularValue_sandwiched_le [CompleteSpace H] {S U P : H →L[ℂ] H}
    (hS_pos : S.IsPositive) (hS_sq : S * S = P) (m : ℕ) :
    ((S ∘L U ∘L S).singularValue (2 * m) : ℝ) ≤ ‖U‖ * (P.singularValue m : ℝ) := by
  have hS_gram : S.adjoint ∘L S = P := by rw [hS_pos.isSelfAdjoint.adjoint_eq]; exact hS_sq
  have hnn : (S ∘L U ∘L S).singularValue (2 * m) ≤ ‖U‖₊ * (S.singularValue m ^ 2) := by
    rw [two_mul]
    calc (S ∘L U ∘L S).singularValue (m + m)
        ≤ S.singularValue m * (U ∘L S).singularValue m :=
          ContinuousLinearMap.singularValue_comp_add_le_mul S (U ∘L S) m m
      _ ≤ S.singularValue m * (‖U‖₊ * S.singularValue m) := by
          gcongr; exact ContinuousLinearMap.singularValue_comp_le_left U S m
      _ = ‖U‖₊ * (S.singularValue m ^ 2) := by ring
  have hS_sv : (S.singularValue m : ℝ) ^ 2 = (P.singularValue m : ℝ) := by
    rw [← hS_gram, singularValue_adjoint_comp_self_eq]; norm_cast
  rw [← hS_sv]; exact_mod_cast hnn

/-- Every compact positive operator on a complex Hilbert space admits a compact positive square
root. -/
theorem exists_compact_isPositive_sq_eq [CompleteSpace H] {P : H →L[ℂ] H}
    (hPc : IsCompactOperator P) (hP : P.IsPositive) :
    ∃ S : H →L[ℂ] H, IsCompactOperator S ∧ S.IsPositive ∧ S * S = P := by
  let S : H →L[ℂ] H := CFC.sqrt P
  have hS_pos : S.IsPositive := isPositive_sqrt P
  have hS_sq : S * S = P := sqrt_mul_sqrt_eq hP
  have hS_gram : S.adjoint ∘L S = P := by rw [hS_pos.isSelfAdjoint.adjoint_eq]; exact hS_sq
  refine ⟨S, ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue ?_, hS_pos, hS_sq⟩
  have hsq : S.singularValue = (⇑NNReal.sqrt ∘ P.singularValue) := funext fun n ↦ by
    change S.singularValue n = NNReal.sqrt (P.singularValue n)
    rw [← hS_gram, singularValue_adjoint_comp_self_eq, sq, NNReal.sqrt_mul_self]
  rw [hsq]
  simpa [NNReal.sqrt_zero] using (NNReal.continuous_sqrt.tendsto 0).comp hPc.tendsto_singularValue

/-- Pointwise norm domination implies singular-value domination for bounded operators on a complete
inner product space. -/
theorem singularValue_le_of_norm_apply_le {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    {A : E →L[ℂ] F} {B : E →L[ℂ] G} (h : ∀ x : E, ‖A x‖ ≤ ‖B x‖) (n : ℕ) :
    A.singularValue n ≤ B.singularValue n := by
  have : Nonempty {V : Submodule ℂ E // Module.rank ℂ V ≤ n} := ⟨⟨⊥, by simp⟩⟩
  rw [A.singularValue_eq_iInf_nnnorm_comp_orthogonal,
    B.singularValue_eq_iInf_nnnorm_comp_orthogonal]
  refine le_ciInf fun V ↦ (ciInf_le (OrderBot.bddBelow _) V).trans <|
    ContinuousLinearMap.opNNNorm_le_bound _ _ fun x ↦ ?_
  calc ‖(A ∘L V.1ᗮ.subtypeL) x‖₊ = ‖A x.1‖₊ := rfl
    _ ≤ ‖B x.1‖₊ := by exact_mod_cast h x.1
    _ ≤ ‖B ∘L V.1ᗮ.subtypeL‖₊ * ‖x‖₊ := (B ∘L V.1ᗮ.subtypeL).le_opNNNorm x

/-- Loewner monotonicity of singular values: if `0 ≤ P ≤ Q` as bounded positive operators on a
complex Hilbert space, then `s_n(P) ≤ s_n(Q)` for every `n`. -/
theorem singularValue_le_of_isPositive_le [CompleteSpace H] {P Q : H →L[ℂ] H}
    (hP : P.IsPositive) (hQ : Q.IsPositive)
    (hPQ : ∀ x : H, (⟪x, P x⟫_ℂ).re ≤ (⟪x, Q x⟫_ℂ).re) (n : ℕ) :
    P.singularValue n ≤ Q.singularValue n := by
  let SP := CFC.sqrt P; let SQ := CFC.sqrt Q
  have hSP_pos : SP.IsPositive := isPositive_sqrt P
  have hSQ_pos : SQ.IsPositive := isPositive_sqrt Q
  have hSP_sq : SP * SP = P := sqrt_mul_sqrt_eq hP
  have hSQ_sq : SQ * SQ = Q := sqrt_mul_sqrt_eq hQ
  have hnorm : ∀ x : H, ‖SP x‖ ≤ ‖SQ x‖ := fun x ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <| by
      rw [← re_inner_sq_of_isSelfAdjoint hSP_pos.isSelfAdjoint,
        ← re_inner_sq_of_isSelfAdjoint hSQ_pos.isSelfAdjoint, hSP_sq, hSQ_sq]
      exact hPQ x
  have hP_gram : SP.adjoint ∘L SP = P := by rw [hSP_pos.isSelfAdjoint.adjoint_eq]; exact hSP_sq
  have hQ_gram : SQ.adjoint ∘L SQ = Q := by rw [hSQ_pos.isSelfAdjoint.adjoint_eq]; exact hSQ_sq
  rw [← hP_gram, ← hQ_gram, singularValue_adjoint_comp_self_eq, singularValue_adjoint_comp_self_eq]
  exact pow_le_pow_left' (singularValue_le_of_norm_apply_le hnorm n) 2

end SquareRootAndLoewner

/-! ### 2. Hermitian component identities and upper singular-value bounds -/

section UpperEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Quadratic-form bound `‖B x‖² ≤ 2 (‖(ℜ B) x‖² + ‖(ℑ B) x‖²)` for every `x ∈ H`. -/
theorem eq4a_quadratic (B : H →L[ℂ] H) (x : H) :
    ‖B x‖ ^ 2 ≤ 2 * (‖(ℜ B : H →L[ℂ] H) x‖ ^ 2 + ‖(ℑ B : H →L[ℂ] H) x‖ ^ 2) := by
  have hid := congrArg (fun A : H →L[ℂ] H ↦ (⟪x, A x⟫_ℂ).re)
    (PaperLib.ContinuousLinearMap.realPart_sq_add_imaginaryPart_sq B)
  have hR : (⟪x, ((ℜ B : H →L[ℂ] H) ^ 2) x⟫_ℂ).re = ‖(ℜ B : H →L[ℂ] H) x‖ ^ 2 := by
    rw [pow_two]; exact re_inner_sq_of_isSelfAdjoint (ℜ B).2 x
  have hI : (⟪x, ((ℑ B : H →L[ℂ] H) ^ 2) x⟫_ℂ).re = ‖(ℑ B : H →L[ℂ] H) x‖ ^ 2 := by
    rw [pow_two]; exact re_inner_sq_of_isSelfAdjoint (ℑ B).2 x
  have hBB1 : (⟪x, (B.adjoint ∘L B) x⟫_ℂ).re = ‖B x‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      re_inner_self_eq_norm_sq]
  have hBB2 : (⟪x, (B ∘L B.adjoint) x⟫_ℂ).re = ‖B.adjoint x‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      re_inner_self_eq_norm_sq]
  have h12 : ((1 / 2 : ℝ) • (B.adjoint ∘L B + B ∘L B.adjoint)) =
      ((2⁻¹ : ℝ) : ℂ) • (B.adjoint ∘L B + B ∘L B.adjoint) :=
    ContinuousLinearMap.ext fun y ↦ by rw [smul_apply, smul_apply, ← Complex.coe_smul, one_div]
  rw [h12] at hid
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul] at hid
  rw [hR, hI, hBB1, hBB2] at hid
  nlinarith [sq_nonneg ‖B.adjoint x‖]

private theorem norm_inner_le_of_abs_re_inner_le {T S : H →L[ℂ] H} {c : ℝ}
    (hT : IsSelfAdjoint T) (hc : 0 ≤ c)
    (hbound : ∀ x : H, |(⟪x, T x⟫_ℂ).re| ≤ c * ‖S x‖ ^ 2) (u v : H) :
    ‖⟪u, T v⟫_ℂ‖ ≤ c * ‖S u‖ * ‖S v‖ := by
  have hsym : ∀ a b : H, ‖⟪a, T b⟫_ℂ‖ ≤ (c / 2) * (‖S a‖ ^ 2 + ‖S b‖ ^ 2) := fun a b ↦ by
    obtain ⟨α, hα_norm, hα_eq⟩ : ∃ α : ℂ, ‖α‖ = 1 ∧ α * ⟪a, T b⟫_ℂ = (‖⟪a, T b⟫_ℂ‖ : ℂ) := by
      by_cases hz : ⟪a, T b⟫_ℂ = 0
      · exact ⟨1, by simp, by simp [hz]⟩
      · refine ⟨(‖⟪a, T b⟫_ℂ‖ : ℂ) / ⟪a, T b⟫_ℂ, ?_, div_mul_cancel₀ _ hz⟩
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
    let w : H := α • b
    have haw : ⟪a, T w⟫_ℂ = (‖⟪a, T b⟫_ℂ‖ : ℂ) := by rw [map_smul, inner_smul_right, hα_eq]
    have hwa : ⟪w, T a⟫_ℂ = (‖⟪a, T b⟫_ℂ‖ : ℂ) := by
      rw [← hT.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
        hT.adjoint_eq, haw, Complex.conj_ofReal]
    have hpol : 4 * ‖⟪a, T b⟫_ℂ‖ = (⟪a + w, T (a + w)⟫_ℂ).re - (⟪a - w, T (a - w)⟫_ℂ).re := by
      have hexp : ⟪a + w, T (a + w)⟫_ℂ - ⟪a - w, T (a - w)⟫_ℂ =
          2 * ⟪a, T w⟫_ℂ + 2 * ⟪w, T a⟫_ℂ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]; ring
      have hre := congrArg Complex.re hexp
      rw [Complex.sub_re, Complex.add_re, haw, hwa] at hre
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero] at hre
      linarith
    have hpara : ‖S (a + w)‖ ^ 2 + ‖S (a - w)‖ ^ 2 = 2 * (‖S a‖ ^ 2 + ‖S b‖ ^ 2) := by
      rw [map_add, map_sub]
      have hp := parallelogram_law_with_norm ℂ (S a) (S w)
      have hSw : ‖S w‖ = ‖S b‖ := by rw [map_smul, norm_smul, hα_norm, one_mul]
      rw [hSw] at hp; linarith
    have h1 := (abs_le.mp (hbound (a + w))).2; have h2 := (abs_le.mp (hbound (a - w))).1
    nlinarith
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖⟪u, T v⟫_ℂ‖ ≤ c * Real.sqrt (‖S u‖ ^ 2 + ε) * Real.sqrt (‖S v‖ ^ 2 + ε) := fun ε hε ↦ by
    set a := ‖S u‖ ^ 2 + ε; set b := ‖S v‖ ^ 2 + ε
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    set t := Real.sqrt (Real.sqrt b / Real.sqrt a)
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ha))
    have ht2 : t ^ 2 = Real.sqrt b / Real.sqrt a :=
      Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h1 := hsym ((t : ℂ) • u) ((t⁻¹ : ℂ) • v)
    have hl : ‖⟪(t : ℂ) • u, T ((t⁻¹ : ℂ) • v)⟫_ℂ‖ = ‖⟪u, T v⟫_ℂ‖ := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one,
        one_mul]
    have hSu : ‖S ((t : ℂ) • u)‖ ^ 2 ≤ Real.sqrt a * Real.sqrt b := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_pow, ht2]
      calc (Real.sqrt b / Real.sqrt a) * ‖S u‖ ^ 2 ≤ (Real.sqrt b / Real.sqrt a) * a := by
            gcongr; linarith
        _ = (Real.sqrt b / Real.sqrt a) * (Real.sqrt a) ^ 2 := by rw [Real.sq_sqrt ha.le]
        _ = Real.sqrt a * Real.sqrt b := by field_simp [(Real.sqrt_pos.mpr ha).ne']
    have hSv : ‖S ((t⁻¹ : ℂ) • v)‖ ^ 2 ≤ Real.sqrt a * Real.sqrt b := by
      rw [map_smul, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_pow, inv_pow, ht2, inv_div]
      calc (Real.sqrt a / Real.sqrt b) * ‖S v‖ ^ 2 ≤ (Real.sqrt a / Real.sqrt b) * b := by
            gcongr; linarith
        _ = (Real.sqrt a / Real.sqrt b) * (Real.sqrt b) ^ 2 := by rw [Real.sq_sqrt hb.le]
        _ = Real.sqrt a * Real.sqrt b := by field_simp [(Real.sqrt_pos.mpr hb).ne']
    rw [hl] at h1; nlinarith
  have htend : Tendsto (fun ε : ℝ ↦ c * Real.sqrt (‖S u‖ ^ 2 + ε) * Real.sqrt (‖S v‖ ^ 2 + ε))
      (𝓝[>] 0) (𝓝 (c * ‖S u‖ * ‖S v‖)) := by
    have hcont : Continuous fun ε : ℝ ↦ c * Real.sqrt (‖S u‖ ^ 2 + ε) * Real.sqrt (‖S v‖ ^ 2 + ε) :=
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).mul
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
    simpa only [add_zero, Real.sqrt_sq (norm_nonneg _)] using
      tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  exact ge_of_tendsto htend (eventually_mem_nhdsWithin.mono fun ε hε' ↦ hε ε hε')

/-- **Kato factorization for bounded sectorial operators**: if `B` is sectorial with semi-angle `θ`
and `S ≥ 0` satisfies `S^2 = Re(B)`, then there exists a bounded self-adjoint operator `K` with
`‖K‖ ≤ tan θ`, `Im(B) = S K S`, and `B = S (I + i K) S`. -/
theorem exists_kato_factorization_of_isSectorialCLM {B : H →L[ℂ] H} {θ : ℝ}
    (hB : IsSectorialCLM B θ) {S : H →L[ℂ] H} (hS_pos : S.IsPositive)
    (hS_sq : S * S = (ℜ B : H →L[ℂ] H)) :
    ∃ K : H →L[ℂ] H, IsSelfAdjoint K ∧ ‖K‖ ≤ Real.tan θ ∧
      B = S ∘L (1 + Complex.I • K) ∘L S ∧ (ℑ B : H →L[ℂ] H) = S ∘L K ∘L S := by
  obtain ⟨hθ0, hθpi, -⟩ := isSectorialCLM_iff.mp hB
  let T : H →L[ℂ] H := (ℑ B : H →L[ℂ] H); have hT_sa : IsSelfAdjoint T := (ℑ B).2
  have htan_nn : 0 ≤ Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0 hθpi.le
  have hbilin : ∀ u v : H, ‖⟪u, T v⟫_ℂ‖ ≤ Real.tan θ * ‖S u‖ * ‖S v‖ :=
    norm_inner_le_of_abs_re_inner_le hT_sa htan_nn fun x ↦ by
      rw [← re_inner_sq_of_isSelfAdjoint hS_pos.isSelfAdjoint, hS_sq,
        ContinuousLinearMap.inner_realPart_apply_self,
        ContinuousLinearMap.inner_imaginaryPart_apply_self, Complex.ofReal_re, Complex.ofReal_re]
      exact hB.abs_im_inner_le x
  have hT_dom : ∃ C : ℝ, ∀ v : H, ‖T v‖ ≤ C * ‖S v‖ := by
    refine ⟨Real.tan θ * ‖S‖, fun v ↦ ?_⟩
    by_cases hv : T v = 0
    · rw [hv, norm_zero]; positivity
    · have hpos : 0 < ‖T v‖ := norm_pos_iff.mpr hv
      have h1 : ‖T v‖ ^ 2 ≤ (Real.tan θ * ‖S‖ * ‖S v‖) * ‖T v‖ := calc
        ‖T v‖ ^ 2 = ‖⟪T v, T v⟫_ℂ‖ := (norm_inner_self_eq_norm_sq (T v)).symm
        _ ≤ Real.tan θ * ‖S (T v)‖ * ‖S v‖ := hbilin (T v) v
        _ ≤ Real.tan θ * (‖S‖ * ‖T v‖) * ‖S v‖ := by gcongr; exact S.le_opNorm (T v)
        _ = (Real.tan θ * ‖S‖ * ‖S v‖) * ‖T v‖ := by ring
      nlinarith
  let A : H →L[ℂ] H := T.factorThru S
  have hAS : A ∘L S = T := ContinuousLinearMap.factorThru_comp hT_dom
  have hA_adj_mem : ∀ v : H, A.adjoint v ∈ S.range.topologicalClosure := fun v ↦ by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    intro z hz
    rw [ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.factorThru_apply_of_mem_orthogonal hz, inner_zero_left]
  have hA_adj_dom : ∀ v : H, ‖A.adjoint v‖ ≤ Real.tan θ * ‖S v‖ := fun v ↦ by
    have hinner_le : ∀ w ∈ S.range.topologicalClosure,
        ‖⟪w, A.adjoint v⟫_ℂ‖ ≤ Real.tan θ * ‖w‖ * ‖S v‖ := fun w hw ↦ by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hw
      refine closure_minimal (s := (S.range : Set H)) ?_
        (isClosed_le ((continuous_id (X := H)).inner (𝕜 := ℂ) continuous_const).norm
          ((continuous_const.mul continuous_norm).mul continuous_const)) hw
      rintro _ ⟨u, rfl⟩
      have h1 : ⟪S u, A.adjoint v⟫_ℂ = ⟪u, T v⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply A S, hAS]
        exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa u v
      change ‖⟪S u, A.adjoint v⟫_ℂ‖ ≤ Real.tan θ * ‖S u‖ * ‖S v‖
      rw [h1]; exact hbilin u v
    by_cases hv : A.adjoint v = 0
    · rw [hv, norm_zero]; positivity
    · have hpos : 0 < ‖A.adjoint v‖ := norm_pos_iff.mpr hv
      have h1 := hinner_le (A.adjoint v) (hA_adj_mem v)
      rw [norm_inner_self_eq_norm_sq] at h1; nlinarith
  let K : H →L[ℂ] H := A.adjoint.factorThru S
  have hK_norm : ‖K‖ ≤ Real.tan θ := ContinuousLinearMap.norm_factorThru_le htan_nn hA_adj_dom
  have hKS : K ∘L S = A.adjoint := ContinuousLinearMap.factorThru_comp ⟨Real.tan θ, hA_adj_dom⟩
  have hK_mem : ∀ x : H, K x ∈ S.range.topologicalClosure := fun x ↦ by
    obtain ⟨u, hu, z, hz, rfl⟩ := S.range.topologicalClosure.exists_add_mem_mem_orthogonal x
    rw [Submodule.orthogonal_closure] at hz
    rw [map_add, ContinuousLinearMap.factorThru_apply_of_mem_orthogonal hz, add_zero]
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu ⊢
    refine closure_minimal (s := (S.range : Set H)) ?_ (isClosed_closure.preimage K.continuous) hu
    rintro _ ⟨v, rfl⟩
    change K (S v) ∈ closure (S.range : Set H)
    rw [← ContinuousLinearMap.comp_apply K S, hKS, ← Submodule.topologicalClosure_coe]
    exact hA_adj_mem v
  have hK_sa : IsSelfAdjoint K := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hsym_cl : ∀ x ∈ S.range.topologicalClosure, ∀ y ∈ S.range.topologicalClosure,
        ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := by
      have hsym_range : ∀ u v : H, ⟪K (S u), S v⟫_ℂ = ⟪S u, K (S v)⟫_ℂ := fun u v ↦ by
        have hT_sym : ⟪u, T v⟫_ℂ = ⟪T u, v⟫_ℂ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT_sa u v).symm
        calc ⟪K (S u), S v⟫_ℂ
            = ⟪A.adjoint u, S v⟫_ℂ := by rw [← ContinuousLinearMap.comp_apply K S, hKS]
          _ = ⟪u, A (S v)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left A (S v) u
          _ = ⟪u, T v⟫_ℂ := by rw [← ContinuousLinearMap.comp_apply A S, hAS]
          _ = ⟪T u, v⟫_ℂ := hT_sym
          _ = ⟪A (S u), v⟫_ℂ := by rw [← hAS, ContinuousLinearMap.comp_apply]
          _ = ⟪S u, A.adjoint v⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right A (S u) v).symm
          _ = ⟪S u, K (S v)⟫_ℂ := by rw [← hKS, ContinuousLinearMap.comp_apply]
      intro x hx y hy
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx hy
      refine closure_minimal (s := (S.range : Set H)) ?_
        (isClosed_eq (K.continuous.inner (𝕜 := ℂ) continuous_const)
          ((continuous_id (X := H)).inner (𝕜 := ℂ) continuous_const)) hx
      rintro _ ⟨u, rfl⟩
      refine closure_minimal (s := (S.range : Set H)) ?_
        (isClosed_eq (continuous_const.inner (𝕜 := ℂ) (continuous_id (X := H)))
          (continuous_const.inner (𝕜 := ℂ) K.continuous)) hy
      rintro _ ⟨v, rfl⟩; exact hsym_range u v
    intro x y
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := S.range.topologicalClosure.exists_add_mem_mem_orthogonal x
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := S.range.topologicalClosure.exists_add_mem_mem_orthogonal y
    have hx₂' : x₂ ∈ S.rangeᗮ := by rwa [← Submodule.orthogonal_closure]
    have hy₂' : y₂ ∈ S.rangeᗮ := by rwa [← Submodule.orthogonal_closure]
    simp only [ContinuousLinearMap.coe_coe]
    rw [map_add, map_add, ContinuousLinearMap.factorThru_apply_of_mem_orthogonal hx₂',
      ContinuousLinearMap.factorThru_apply_of_mem_orthogonal hy₂', add_zero, add_zero,
      inner_add_right, inner_add_left, hsym_cl x₁ hx₁ y₁ hy₁,
      (Submodule.mem_orthogonal _ _).mp hy₂ _ (hK_mem x₁),
      (Submodule.mem_orthogonal' _ _).mp hx₂ _ (hK_mem y₁), add_zero]
  have hSKS : S ∘L K ∘L S = T := by
    have hSK : S ∘L K = A := by
      have h1 := congrArg ContinuousLinearMap.adjoint hKS
      rwa [ContinuousLinearMap.adjoint_comp, hS_pos.isSelfAdjoint.adjoint_eq, hK_sa.adjoint_eq,
        ContinuousLinearMap.adjoint_adjoint] at h1
    rw [← ContinuousLinearMap.comp_assoc, hSK, hAS]
  have hB_eq : B = S ∘L (1 + Complex.I • K) ∘L S := by
    have h1 : S ∘L (1 + Complex.I • K) ∘L S = S * S + Complex.I • (S ∘L K ∘L S) := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, smul_apply,
        mul_apply_eq_comp, map_add, map_smul]
    rw [h1, hS_sq, hSKS, realPart_add_I_smul_imaginaryPart]
  exact ⟨K, hK_sa, hK_norm, hB_eq, hSKS.symm⟩

private theorem norm_one_add_I_smul_le {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) :
    ‖(1 : H →L[ℂ] H) + Complex.I • K‖ ≤ Real.sqrt (1 + ‖K‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), add_apply, one_apply_eq_self, smul_apply,
    norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul, inner_smul_right,
    RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    im_inner_self_of_isSelfAdjoint hK x, sub_zero, mul_zero, add_zero]
  have h1 := K.le_opNorm x
  nlinarith [norm_nonneg (K x), norm_nonneg K, norm_nonneg x]

/-- Sharp shifted-index singular-value bound for the Hermitian imaginary component of a sectorial
operator: `s_{2m}(ℑ B) ≤ tan θ · s_m(ℜ B)`. -/
theorem singularValue_imaginaryPart_two_mul_le {B : H →L[ℂ] H} {θ : ℝ}
    (hB : IsSectorialCLM B θ) (m : ℕ) :
    ((ℑ B : H →L[ℂ] H).singularValue (2 * m) : ℝ) ≤
      Real.tan θ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ) := by
  let S := CFC.sqrt (ℜ B : H →L[ℂ] H)
  have hS_pos : S.IsPositive := isPositive_sqrt (ℜ B : H →L[ℂ] H)
  have hS_sq : S * S = (ℜ B : H →L[ℂ] H) :=
    sqrt_mul_sqrt_eq (isPositive_realPart_of_isSectorialCLM hB)
  obtain ⟨K, -, hK_norm, -, hIm⟩ := exists_kato_factorization_of_isSectorialCLM hB hS_pos hS_sq
  rw [hIm]
  exact (singularValue_sandwiched_le hS_pos hS_sq m).trans
    (mul_le_mul_of_nonneg_right hK_norm (NNReal.coe_nonneg _))

/-- Sharp upper singular-value bound for a sectorial operator:
`s_{2m}(B) ≤ (cos θ)⁻¹ · s_m(ℜ B)`. -/
theorem singularValue_two_mul_le_sec_mul_realPart {B : H →L[ℂ] H} {θ : ℝ}
    (hB : IsSectorialCLM B θ) (m : ℕ) :
    (B.singularValue (2 * m) : ℝ) ≤ (Real.cos θ)⁻¹ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ) := by
  obtain ⟨hθ0, hθpi, -⟩ := isSectorialCLM_iff.mp hB
  let S := CFC.sqrt (ℜ B : H →L[ℂ] H)
  have hS_pos : S.IsPositive := isPositive_sqrt (ℜ B : H →L[ℂ] H)
  have hS_sq : S * S = (ℜ B : H →L[ℂ] H) :=
    sqrt_mul_sqrt_eq (isPositive_realPart_of_isSectorialCLM hB)
  obtain ⟨K, hK_sa, hK_norm, hB_eq, -⟩ :=
    exists_kato_factorization_of_isSectorialCLM hB hS_pos hS_sq
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, Real.pi_pos], hθpi⟩
  have hnorm_U : ‖(1 : H →L[ℂ] H) + Complex.I • K‖ ≤ (Real.cos θ)⁻¹ := by
    have htrig : 1 + Real.tan θ ^ 2 = ((Real.cos θ)⁻¹) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, inv_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
        Real.cos_sq_add_sin_sq, one_div]
    exact (norm_one_add_I_smul_le hK_sa).trans
      ((Real.sqrt_le_sqrt (by rw [← htrig]; gcongr)).trans_eq
        (Real.sqrt_sq (inv_nonneg.mpr hcos_pos.le)))
  calc (B.singularValue (2 * m) : ℝ)
      = ((S ∘L (1 + Complex.I • K) ∘L S).singularValue (2 * m) : ℝ) := by rw [hB_eq]
    _ ≤ ‖(1 : H →L[ℂ] H) + Complex.I • K‖ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ) :=
        singularValue_sandwiched_le hS_pos hS_sq m
    _ ≤ (Real.cos θ)⁻¹ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ) :=
        mul_le_mul_of_nonneg_right hnorm_U (NNReal.coe_nonneg _)

/-- Even-index upper singular-value bound `s_{2m}(B) ≤ √2 (cos θ)⁻¹ s_m(ℜ B)`. -/
theorem singularValue_two_mul_le_sqrt_two_sec {B : H →L[ℂ] H} {θ : ℝ}
    (hB : IsSectorialCLM B θ) (m : ℕ) :
    (B.singularValue (2 * m) : ℝ) ≤
      Real.sqrt 2 * (Real.cos θ)⁻¹ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ) := by
  obtain ⟨hθ0, hθpi, -⟩ := isSectorialCLM_iff.mp hB
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, Real.pi_pos], hθpi⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  calc (B.singularValue (2 * m) : ℝ)
      ≤ 1 * ((Real.cos θ)⁻¹ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ)) := by
        rw [one_mul]; exact singularValue_two_mul_le_sec_mul_realPart hB m
    _ ≤ Real.sqrt 2 * ((Real.cos θ)⁻¹ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.sqrt 2 * (Real.cos θ)⁻¹ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ) := by ring

/-- Odd-index upper singular-value bound `s_{2m+1}(B) ≤ √2 (cos θ)⁻¹ s_m(ℜ B)`. -/
theorem singularValue_two_mul_add_one_le_sqrt_two_sec {B : H →L[ℂ] H} {θ : ℝ}
    (hB : IsSectorialCLM B θ) (m : ℕ) :
    (B.singularValue (2 * m + 1) : ℝ) ≤
      Real.sqrt 2 * (Real.cos θ)⁻¹ * ((ℜ B : H →L[ℂ] H).singularValue m : ℝ) :=
  (NNReal.coe_le_coe.mpr (B.antitone_singularValue (Nat.le_succ (2 * m)))).trans
    (singularValue_two_mul_le_sqrt_two_sec hB m)

end UpperEstimates

end

end Papers.arxiv_2303_11627
