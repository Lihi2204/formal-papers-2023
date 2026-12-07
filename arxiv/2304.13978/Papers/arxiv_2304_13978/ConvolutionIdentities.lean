module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v2),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Papers.arxiv_2304_13978.HahnEisenstein

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Convolution Identities for Divisor-Sum Functions

This module formalizes the divisor-sum convolution identities, level-$2$ modular/elliptic
identities, and numerical verifications from Section 1.2 and Section 3 of Masato Kobayashi,
*Applications of Ramanujan's work on Eisenstein series*
(`main.tex`, `arXiv:2304.13978v2`):

1. **Weight-$8$ Eisenstein convolution ($\sigma_7$ as $\sigma_3 * \sigma_3$, Theorem
   `\label{t9}`)**:
   via $E_8 = E_4^2$ on $\mathrm{SL}(2, \mathbb{Z})$ (since $S_8(\mathrm{SL}(2, \mathbb{Z})) = 0$),
   we obtain $\sigma_7(n) = 120 \sum_{i + j = n} \sigma_3(i)\sigma_3(j)$ with
   $\sigma_3(0) = \frac{1}{240}$ and $\sigma_7(0) = \frac{1}{480}$, plus the boundary-separated
   integer form $\sigma_7(n) = \sigma_3(n) + 120 \sum_{k=1}^{n-1} \sigma_3(k)\sigma_3(n - k)$.
2. **Hahn-Eisenstein convolution ($\widetilde{\sigma}_5$ via $\widehat{\sigma}$ and
   $\widetilde{\sigma}_3$, Theorem `\label{t10}`)**: via $\mathcal{R} = \mathcal{E}\mathcal{Q}$ on
   $\Gamma_0(2)$, we prove
   $\widetilde{\sigma}_5(n) = -48 \sum_{i + j = n} \widehat{\sigma}(i)\widetilde{\sigma}_3(j)$
   with $\widetilde{\sigma}_5(0) = \frac{1}{8}$, $\widehat{\sigma}(0) = \frac{1}{24}$, and
   $\widetilde{\sigma}_3(0) = -\frac{1}{16}$, plus the explicit verification at $n = 4$.
3. **Weight-$1$ linear identity**: the scaled relation
   $-24\sigma(n) = 3 \cdot 8\widetilde{\sigma}(n) - 2 \cdot 24\widehat{\sigma}(n)$ alongside
   `sigmaNorm_one_add_altSigmaNorm_one`.
4. **Two- and three-term $\widehat{\sigma}$ convolutions (Theorem `\label{t11}` and Corollary
   `\label{cor1}`, both modular and elliptic proofs)**: via $Q = 4\mathcal{E}^2 - 3\mathcal{Q}$
   and $R = -8\mathcal{E}^3 + 9\mathcal{R}$ on $\Gamma_0(2)$ we prove the general-$n$ identities
   for $5\sigma_3(n) - \widetilde{\sigma}_3(n)$ and $7\sigma_5(n) + \widetilde{\sigma}_5(n)$ and
   deduce the odd-$n$ formulas (`sigma_three_of_odd`, `sigma_five_of_odd`). Independently, for the
   second proof we derive $Q(q(x)^2)$ and $R(q(x)^2)$ from `ModularForm.E₄_two_mul_ellipticTau`
   and `ModularForm.E₆_two_mul_ellipticTau`, continue $4Q(q^2)+Q(q)=5\mathcal{E}(q)^2$ and
   $8R(q^2)-R(q)=7\mathcal{E}(q)^3$ analytically to $\lVert q \rVert < 1$, and equate power-series
   coefficients for odd $n$ (`sigma_three_of_odd_elliptic`, `sigma_five_of_odd_elliptic`),
   verifying $n = 5$ and $n = 3$.
5. **Four-term $\widehat{\sigma}$ convolution for $\sigma_7(n)$ ($n$ odd, Theorem `\label{t12}`)**:
   combining $5\mathcal{E}^2(q) = 4Q(q^2) + Q(q)$, $E_8 = Q^2$, $Q = 4\mathcal{E}^2 - 3\mathcal{Q}$,
   and $\mathcal{R} = \mathcal{E}\mathcal{Q}$ yields
   $E_8(q) - 16E_8(q^2) = 15\mathcal{E}^4(q) - 30\mathcal{E}(q)\mathcal{R}(q)$, giving the odd-$n$
   convolution formula for $\sigma_7(n)$ and the explicit $n = 3$ verification.

## Main declarations

* `Papers.«arxiv-2304.13978».sigmaNorm_seven_eq_conv_sigmaNorm_three`,
  `Papers.«arxiv-2304.13978».sigma_seven_eq_add_conv_sigma_three`.
* `Papers.«arxiv-2304.13978».altSigmaNorm_five_eq_conv_oddSignSigmaNorm_altSigmaNorm_three`,
  `Papers.«arxiv-2304.13978».altSigma_five_four`,
  `Papers.«arxiv-2304.13978».oddSignSigmaNorm_conv_altSigmaNorm_three_four`.
* `Papers.«arxiv-2304.13978».neg_twentyfour_mul_sigmaNorm_one`,
  `Papers.«arxiv-2304.13978».five_mul_sigmaNorm_three_sub_altSigmaNorm_three`,
  `Papers.«arxiv-2304.13978».seven_mul_sigmaNorm_five_add_altSigmaNorm_five`.
* `Papers.«arxiv-2304.13978».sigma_three_of_odd`, `Papers.«arxiv-2304.13978».sigma_five_of_odd`,
  `Papers.«arxiv-2304.13978».ramanujanQ_sq_ellipticNome`,
  `Papers.«arxiv-2304.13978».ramanujanR_sq_ellipticNome`,
  `Papers.«arxiv-2304.13978».four_mul_ramanujanQ_sq_add_ramanujanQ_elliptic`,
  `Papers.«arxiv-2304.13978».eight_mul_ramanujanR_sq_sub_ramanujanR_elliptic`,
  `Papers.«arxiv-2304.13978».sigma_three_of_odd_elliptic`,
  `Papers.«arxiv-2304.13978».sigma_five_of_odd_elliptic`.
* `Papers.«arxiv-2304.13978».eisensteinSeriesDisk_four_sub_sixteen_sq`,
  `Papers.«arxiv-2304.13978».sigma_seven_of_odd`,
  `Papers.«arxiv-2304.13978».sigma_seven_three_eq_conv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.13978v2`):

* Section 1.2 Theorem (`\label{t9}`, lines 1253–1270):
  `sigmaNorm_seven_eq_conv_sigmaNorm_three`, `sigma_seven_eq_add_conv_sigma_three`.
* Section 3 Theorem (`\label{t10}`, lines 2048–2060) & Example (`n = 4`, lines 2073–2093):
  `altSigmaNorm_five_eq_conv_oddSignSigmaNorm_altSigmaNorm_three`, `altSigma_five_four`,
  `oddSignSigmaNorm_conv_altSigmaNorm_three_four`.
* Section 3 Theorem (`\label{t11}`, lines 2104–2124), Corollary (`\label{cor1}`, lines 2154–2217),
  & Examples (lines 2223–2258):
  `five_mul_sigmaNorm_three_sub_altSigmaNorm_three`,
  `seven_mul_sigmaNorm_five_add_altSigmaNorm_five`, `sigma_three_of_odd`, `sigma_five_of_odd`,
  `ramanujanQ_sq_ellipticNome`, `ramanujanR_sq_ellipticNome`,
  `four_mul_ramanujanQ_sq_add_ramanujanQ_elliptic`,
  `eight_mul_ramanujanR_sq_sub_ramanujanR_elliptic`, `sigma_three_of_odd_elliptic`,
  `sigma_five_of_odd_elliptic`, `sigma_three_five_eq_conv`, `sigma_five_three_eq_conv`.
* Section 3 Theorem (`\label{t12}`, lines 2261–2298) & Example (`n = 3`, lines 2300–2360):
  `eisensteinSeriesDisk_four_eq_ramanujanQ_sq`, `eisensteinSeriesDisk_four_sub_sixteen_sq`,
  `sigma_seven_of_odd`, `sigma_seven_of_odd_tuple`, `sigma_seven_three_eq_conv`.
-/

public section

namespace Papers.arxiv_2304_13978

section ModularFormBridges

open UpperHalfPlane CongruenceSubgroup ModularForm EisensteinSeries
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

private noncomputable def levelOneE8 : ModularForm 𝒮ℒ 8 :=
  ModularForm.E (k := 8) (by decide : 3 ≤ 8)

private lemma qExpansion_restrict_Gamma0_two {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    qExpansion 1 (f.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 2))) = qExpansion 1 f := by
  ext n
  rw [ModularForm.coe_restrict]

private lemma levelOneE8_eq_mcast_E₄_sq :
    levelOneE8 = ModularForm.mcast (by decide : (2 : ℤ) * 4 = 8) (E₄.pow 2) := by
  let f : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by decide : (2 : ℤ) * 4 = 8) (E₄.pow 2)
  have hf0 : (qExpansion 1 f).coeff 0 = 1 := by
    dsimp only [f]
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, E_qExpansion_coeff_zero _ ⟨2, rfl⟩, one_pow]
  have hE80 : (qExpansion 1 levelOneE8).coeff 0 = 1 :=
    E_qExpansion_coeff_zero (k := 8) (by decide) ⟨4, rfl⟩
  let g : ModularForm 𝒮ℒ 8 := levelOneE8 - f
  have hg0 : (qExpansion 1 g).coeff 0 = 0 := by
    dsimp only [g]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub,
      hE80, hf0, sub_self]
  have hgC : ModularForm.toCuspForm g hg0 = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by decide)) _
  have hg_zero : g = 0 := by
    ext τ
    simpa using DFunLike.congr_fun hgC τ
  exact sub_eq_zero.mp hg_zero

private lemma qExpansion_levelOneE8_eq_sq :
    qExpansion 1 levelOneE8 = qExpansion 1 E₄ ^ 2 := by
  rw [levelOneE8_eq_mcast_E₄_sq, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma cuspFunction_levelOneE8 {q : ℂ} (hq : ‖q‖ < 1) :
    UpperHalfPlane.cuspFunction 1 levelOneE8 q = ramanujanQ q ^ 2 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [ramanujanQ_zero, one_pow, UpperHalfPlane.cuspFunction_apply_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)]
    exact (EisensteinSeries.tendsto_E_atImInfty (by decide : 3 ≤ 8) ⟨4, rfl⟩).limUnder_eq
  · set τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    rw [← hqτ, SlashInvariantFormClass.eq_cuspFunction _ τ one_mem_strictPeriods_SL one_ne_zero,
      ramanujanQ_qParam]
    have h := DFunLike.congr_fun levelOneE8_eq_mcast_E₄_sq τ
    rwa [ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply] at h

private lemma qExpansion_hahnRForm_eq :
    qExpansion 1 hahnRForm = qExpansion 1 hahnE2Form * qExpansion 1 hahnQForm := by
  let rhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) 6 :=
    ModularForm.mcast (by decide : (2 : ℤ) + 4 = 6) (hahnE2Form.mul hahnQForm)
  have heq : hahnRForm = rhs := by
    ext τ
    dsimp only [rhs]
    rw [ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply]
    exact hahnRForm_eq_hahnE2Form_mul_hahnQForm τ
  rw [heq]
  dsimp only [rhs]
  rw [ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)]

private lemma qExpansion_E₄_eq_hahn :
    qExpansion 1 E₄ =
      (4 : ℂ) • qExpansion 1 hahnE2Form ^ 2 - (3 : ℂ) • qExpansion 1 hahnQForm := by
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map 2
  let lhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4 :=
    E₄.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 2))
  let rhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4 :=
    (4 : ℂ) • ModularForm.mcast (by decide : (2 : ℤ) * 2 = 4) (hahnE2Form.pow 2) -
      (3 : ℂ) • hahnQForm
  have heq : lhs = rhs := by
    ext τ
    dsimp only [lhs, rhs]
    rw [ModularForm.coe_restrict, sub_apply, smul_apply, smul_apply, ModularForm.coe_mcast,
      ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul, smul_eq_mul]
    exact E₄_eq_four_mul_hahnE2Form_sq_sub_three_mul_hahnQForm τ
  have hq : qExpansion 1 lhs = qExpansion 1 rhs := by rw [heq]
  dsimp only [lhs, rhs] at hq
  rw [qExpansion_restrict_Gamma0_two, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hper,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos hper] at hq
  exact hq

private lemma qExpansion_E₆_eq_hahn :
    qExpansion 1 E₆ =
      (-8 : ℂ) • qExpansion 1 hahnE2Form ^ 3 + (9 : ℂ) • qExpansion 1 hahnRForm := by
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map 2
  let lhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) 6 :=
    E₆.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 2))
  let rhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) 6 :=
    (-8 : ℂ) • ModularForm.mcast (by decide : (3 : ℤ) * 2 = 6) (hahnE2Form.pow 3) +
      (9 : ℂ) • hahnRForm
  have heq : lhs = rhs := by
    ext τ
    dsimp only [lhs, rhs]
    rw [ModularForm.coe_restrict, add_apply, smul_apply, smul_apply, ModularForm.coe_mcast,
      ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul, smul_eq_mul]
    exact E₆_eq_neg_eight_mul_hahnE2Form_cube_add_nine_mul_hahnRForm τ
  have hq : qExpansion 1 lhs = qExpansion 1 rhs := by rw [heq]
  dsimp only [lhs, rhs] at hq
  rw [qExpansion_restrict_Gamma0_two, FunLike.coe_add, ModularForm.qExpansion_add one_pos hper,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos hper] at hq
  exact hq

private lemma five_smul_qExpansion_hahnE2Form_sq :
    (5 : ℂ) • qExpansion 1 hahnE2Form ^ 2 =
      (4 : ℂ) • (qExpansion 1 E₄).expand 2 (by decide) + qExpansion 1 E₄ := by
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map 2
  let lhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4 :=
    (5 : ℂ) • ModularForm.mcast (by decide : (2 : ℤ) * 2 = 4) (hahnE2Form.pow 2)
  let rhs : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4 :=
    (4 : ℂ) • TauCeti.ModularForm.levelRaise 2 (gamma0_map_le_conjAct_scaleGL 2) E₄ +
      E₄.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma0 2))
  have heq : lhs = rhs := by
    ext τ
    dsimp only [lhs, rhs]
    rw [smul_apply, ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul,
      add_apply, smul_apply, TauCeti.ModularForm.levelRaise_apply, ModularForm.coe_restrict,
      smul_eq_mul]
    exact five_mul_hahnE2Form_sq τ
  have hq : qExpansion 1 lhs = qExpansion 1 rhs := by rw [heq]
  dsimp only [lhs, rhs] at hq
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hper, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos hper, FunLike.coe_add,
    ModularForm.qExpansion_add one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper,
    TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL _ E₄,
    qExpansion_restrict_Gamma0_two] at hq
  exact hq

private lemma qExpansion_levelOneE8_sub_sixteen_expand :
    qExpansion 1 levelOneE8 - (16 : ℂ) • (qExpansion 1 levelOneE8).expand 2 (by decide) =
      (15 : ℂ) • qExpansion 1 hahnE2Form ^ 4 -
        (30 : ℂ) • (qExpansion 1 hahnE2Form * qExpansion 1 hahnRForm) := by
  have hE8 : qExpansion 1 levelOneE8 = qExpansion 1 E₄ ^ 2 := qExpansion_levelOneE8_eq_sq
  have hE82 : (qExpansion 1 levelOneE8).expand 2 (by decide) =
      ((qExpansion 1 E₄).expand 2 (by decide)) ^ 2 := by
    rw [hE8, map_pow]
  have h5 := five_smul_qExpansion_hahnE2Form_sq
  have h4 := qExpansion_E₄_eq_hahn
  have hR := qExpansion_hahnRForm_eq
  simp only [PowerSeries.smul_eq_C_mul, map_ofNat] at h5 h4 ⊢
  set e2 := qExpansion 1 hahnE2Form
  set e4 := qExpansion 1 E₄
  set e4₂ := (qExpansion 1 E₄).expand 2 (by decide)
  rw [hE82, hE8, hR]
  linear_combination (4 * e4₂ - e4 + 5 * e2 ^ 2) * h5 + (10 * e2 ^ 2) * h4

private lemma coeff_qExpansion_E₄ (n : ℕ) :
    (qExpansion 1 E₄).coeff n = ((240 * sigmaNorm (1 / 240) 3 n : ℚ) : ℂ) := by
  rw [E_qExpansion_coeff (k := 4) (by decide) ⟨2, rfl⟩ n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, sigmaNorm_of_ne_zero _ _ hn, bernoulli_four_eq]
    push_cast; norm_num

private lemma coeff_qExpansion_E₆ (n : ℕ) :
    (qExpansion 1 E₆).coeff n = ((-504 * sigmaNorm (-1 / 504) 5 n : ℚ) : ℂ) := by
  rw [E_qExpansion_coeff (k := 6) (by decide) ⟨3, rfl⟩ n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp; norm_num
  · rw [ite_eq_right hn, sigmaNorm_of_ne_zero _ _ hn, bernoulli_six_eq]
    push_cast; norm_num

private lemma coeff_qExpansion_levelOneE8 (n : ℕ) :
    (qExpansion 1 levelOneE8).coeff n = ((480 * sigmaNorm (1 / 480) 7 n : ℚ) : ℂ) := by
  rw [levelOneE8, E_qExpansion_coeff (k := 8) (by decide) ⟨4, rfl⟩ n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, sigmaNorm_of_ne_zero _ _ hn, bernoulli_eight_eq]
    push_cast; norm_num

private lemma coeff_qExpansion_hahnE2Form (n : ℕ) :
    (qExpansion 1 hahnE2Form).coeff n = ((24 * oddSignSigmaNorm (1 / 24) 1 n : ℚ) : ℂ) := by
  rw [qExpansion_coeff_hahnE2Form n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, oddSignSigmaNorm_of_ne_zero _ _ hn, oddSignSigma_eq_sigma_sub 1 n]
    split_ifs <;> push_cast <;> ring

private lemma coeff_qExpansion_hahnQForm (n : ℕ) :
    (qExpansion 1 hahnQForm).coeff n = ((-16 * altSigmaNorm (-1 / 16) 3 n : ℚ) : ℂ) := by
  rw [qExpansion_coeff_hahnQForm n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp; norm_num
  · rw [ite_eq_right hn, altSigmaNorm_of_ne_zero _ _ hn, altSigma_eq_sigma_sub 3 n]
    split_ifs <;> push_cast <;> ring

private lemma coeff_qExpansion_hahnRForm (n : ℕ) :
    (qExpansion 1 hahnRForm).coeff n = ((8 * altSigmaNorm (1 / 8) 5 n : ℚ) : ℂ) := by
  rw [qExpansion_coeff_hahnRForm n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, altSigmaNorm_of_ne_zero _ _ hn, altSigma_eq_sigma_sub 5 n]
    split_ifs <;> push_cast <;> ring

end ModularFormBridges

section AntidiagonalHelpers

private lemma sum_antidiagonalTuple_three {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n, f (t 0) (t 1) (t 2) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, f p.1 q.1 q.2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun t ↦ ⟨(t 0, t 1 + t 2), (t 1, t 2)⟩)
    (fun pq ↦ ![pq.1.1, pq.2.1, pq.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at ht
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
    exact ⟨by dsimp; omega, rfl⟩
  · intro pq hpq
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hpq
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
    simp; omega
  · intro t _
    ext i
    fin_cases i <;> rfl
  · intro pq hpq
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hpq
    refine Sigma.ext ?_ (heq_of_eq rfl)
    ext <;> simp [hpq.2]
  · intro _ _
    rfl

private lemma sum_antidiagonalTuple_four {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ t ∈ Finset.Nat.antidiagonalTuple 4 n, f (t 0) (t 1) (t 2) (t 3) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        ∑ r ∈ Finset.antidiagonal q.2, f p.1 q.1 r.1 r.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun t ↦ ⟨⟨(t 0, t 1 + t 2 + t 3), (t 1, t 2 + t 3)⟩, (t 2, t 3)⟩)
    (fun pqr ↦ ![pqr.1.1.1, pqr.1.2.1, pqr.2.1, pqr.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_four] at ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | trivial | omega
  · intro pqr hpqr
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hpqr
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_four]
    simp; omega
  · intro t _
    ext i
    fin_cases i <;> rfl
  · intro pqr hpqr
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hpqr
    refine Sigma.ext ?_ (heq_of_eq rfl)
    refine Sigma.ext (Prod.ext rfl ?_) (heq_of_eq ?_)
    · dsimp; omega
    · exact Prod.ext rfl (by dsimp; omega)
  · intro _ _
    rfl

private lemma sigma_small_vals :
    ArithmeticFunction.sigma 1 1 = 1 ∧ ArithmeticFunction.sigma 1 2 = 3 ∧
      ArithmeticFunction.sigma 1 3 = 4 ∧ ArithmeticFunction.sigma 1 4 = 7 ∧
      ArithmeticFunction.sigma 1 5 = 6 ∧
      ArithmeticFunction.sigma 3 1 = 1 ∧ ArithmeticFunction.sigma 3 2 = 9 ∧
      ArithmeticFunction.sigma 3 3 = 28 ∧ ArithmeticFunction.sigma 3 4 = 73 ∧
      ArithmeticFunction.sigma 3 5 = 126 ∧
      ArithmeticFunction.sigma 5 1 = 1 ∧ ArithmeticFunction.sigma 5 2 = 33 ∧
      ArithmeticFunction.sigma 5 3 = 244 ∧ ArithmeticFunction.sigma 5 4 = 1057 ∧
      ArithmeticFunction.sigma 7 3 = 2188 := by
  simp only [ArithmeticFunction.sigma_apply]; decide

private lemma oddSignSigma_one_small_vals :
    oddSignSigma 1 1 = 1 ∧ oddSignSigma 1 2 = 1 ∧ oddSignSigma 1 3 = 4 ∧
      oddSignSigma 1 4 = 1 ∧ oddSignSigma 1 5 = 6 := by
  simp only [oddSignSigma_eq_sigma_sub 1]
  norm_num [sigma_small_vals]

private lemma altSigma_three_small_vals :
    altSigma 3 1 = 1 ∧ altSigma 3 2 = -7 ∧ altSigma 3 3 = 28 ∧ altSigma 3 4 = -71 := by
  simp only [altSigma_eq_sigma_sub 3]
  norm_num [sigma_small_vals]

private lemma altSigma_five_small_vals :
    altSigma 5 1 = 1 ∧ altSigma 5 2 = -31 ∧ altSigma 5 3 = 244 ∧ altSigma 5 4 = -1055 := by
  simp only [altSigma_eq_sigma_sub 5]
  norm_num [sigma_small_vals]

end AntidiagonalHelpers

/-! ### Weight-$8$ Eisenstein Convolution ($\sigma_7$ as $\sigma_3 * \sigma_3$) -/

/-- For every $n \in \mathbb{N}$,
$\sigma_7(n) = 120 \sum_{i + j = n} \sigma_3(i) \sigma_3(j)$ in $\mathbb{Q}$, with
$\sigma_3(0) = \frac{1}{240}$ and $\sigma_7(0) = \frac{1}{480}$. -/
theorem sigmaNorm_seven_eq_conv_sigmaNorm_three (n : ℕ) :
    sigmaNorm (1 / 480) 7 n =
      120 * ∑ p ∈ Finset.antidiagonal n,
        sigmaNorm (1 / 240) 3 p.1 * sigmaNorm (1 / 240) 3 p.2 := by
  have hcoeff := congrArg (fun F : PowerSeries ℂ ↦ F.coeff n) qExpansion_levelOneE8_eq_sq
  rw [pow_two, PowerSeries.coeff_mul, coeff_qExpansion_levelOneE8] at hcoeff
  simp_rw [coeff_qExpansion_E₄] at hcoeff
  have hq : ((480 * sigmaNorm (1 / 480) 7 n : ℚ) : ℂ) =
      ((∑ p ∈ Finset.antidiagonal n,
        (240 * sigmaNorm (1 / 240) 3 p.1) * (240 * sigmaNorm (1 / 240) 3 p.2) : ℚ) : ℂ) := by
    simpa only [Rat.cast_sum, Rat.cast_mul] using hcoeff
  have hrat := Rat.cast_inj.mp hq
  have hsum : ∑ p ∈ Finset.antidiagonal n,
      (240 * sigmaNorm (1 / 240) 3 p.1) * (240 * sigmaNorm (1 / 240) 3 p.2) =
      480 * (120 * ∑ p ∈ Finset.antidiagonal n,
        sigmaNorm (1 / 240) 3 p.1 * sigmaNorm (1 / 240) 3 p.2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hsum] at hrat
  linarith

/-- Boundary-separated integer convolution identity for $\sigma_7$:
$\sigma_7(n) = \sigma_3(n) + 120 \sum_{k=1}^{n-1} \sigma_3(k)\sigma_3(n - k)$ for all
$n \in \mathbb{N}$. -/
theorem sigma_seven_eq_add_conv_sigma_three (n : ℕ) :
    ArithmeticFunction.sigma 7 n =
      ArithmeticFunction.sigma 3 n +
        120 * ∑ k ∈ Finset.Ico 1 n,
          ArithmeticFunction.sigma 3 k * ArithmeticFunction.sigma 3 (n - k) := by
  rcases n with _ | m
  · simp
  · have hq := sigmaNorm_seven_eq_conv_sigmaNorm_three (m + 1)
    rw [sigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero m),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      Finset.sum_range_succ] at hq
    have h0 : sigmaNorm (1 / 240) 3 0 = 1 / 240 := sigmaNorm_zero _ _
    have hm : sigmaNorm (1 / 240) 3 (m + 1) = (ArithmeticFunction.sigma 3 (m + 1) : ℚ) :=
      sigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero m)
    have hinner : ∑ x ∈ Finset.range m,
        sigmaNorm (1 / 240) 3 (x + 1) * sigmaNorm (1 / 240) 3 (m + 1 - (x + 1)) =
        ∑ k ∈ Finset.Ico 1 (m + 1),
          (ArithmeticFunction.sigma 3 k : ℚ) *
            (ArithmeticFunction.sigma 3 (m + 1 - k) : ℚ) := by
      refine Finset.sum_nbij' (fun x ↦ x + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_range] at hx
        rw [Finset.mem_Ico]
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro x _
        omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        omega
      · intro x hx
        rw [Finset.mem_range] at hx
        rw [sigmaNorm_of_ne_zero _ _ (Nat.succ_ne_zero x),
          sigmaNorm_of_ne_zero _ _ (by omega)]
    simp only [Nat.sub_zero, Nat.sub_self] at hq
    rw [h0, hm, hinner] at hq
    have hq' : (ArithmeticFunction.sigma 7 (m + 1) : ℚ) =
        (ArithmeticFunction.sigma 3 (m + 1) : ℚ) +
          120 * ∑ k ∈ Finset.Ico 1 (m + 1),
            (ArithmeticFunction.sigma 3 k : ℚ) *
              (ArithmeticFunction.sigma 3 (m + 1 - k) : ℚ) := by
      linear_combination hq
    exact_mod_cast hq'

/-! ### Hahn-Eisenstein Convolution ($\widetilde{\sigma}_5$ via $\widehat{\sigma}$ and
$\widetilde{\sigma}_3$) -/

/-- For every $n \in \mathbb{N}$,
$\widetilde{\sigma}_5(n) = -48 \sum_{i + j = n} \widehat{\sigma}(i)\widetilde{\sigma}_3(j)$ in
$\mathbb{Q}$, with $\widetilde{\sigma}_5(0) = \frac{1}{8}$, $\widehat{\sigma}(0) = \frac{1}{24}$,
and $\widetilde{\sigma}_3(0) = -\frac{1}{16}$. -/
theorem altSigmaNorm_five_eq_conv_oddSignSigmaNorm_altSigmaNorm_three (n : ℕ) :
    altSigmaNorm (1 / 8) 5 n =
      -48 * ∑ p ∈ Finset.antidiagonal n,
        oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (-1 / 16) 3 p.2 := by
  have hcoeff := congrArg (fun F : PowerSeries ℂ ↦ F.coeff n) qExpansion_hahnRForm_eq
  rw [PowerSeries.coeff_mul, coeff_qExpansion_hahnRForm] at hcoeff
  simp_rw [coeff_qExpansion_hahnE2Form, coeff_qExpansion_hahnQForm] at hcoeff
  have hq : ((8 * altSigmaNorm (1 / 8) 5 n : ℚ) : ℂ) =
      ((∑ p ∈ Finset.antidiagonal n,
        (24 * oddSignSigmaNorm (1 / 24) 1 p.1) *
          (-16 * altSigmaNorm (-1 / 16) 3 p.2) : ℚ) : ℂ) := by
    simpa only [Rat.cast_sum, Rat.cast_mul] using hcoeff
  have hrat := Rat.cast_inj.mp hq
  have hsum : ∑ p ∈ Finset.antidiagonal n,
      (24 * oddSignSigmaNorm (1 / 24) 1 p.1) * (-16 * altSigmaNorm (-1 / 16) 3 p.2) =
      8 * (-48 * ∑ p ∈ Finset.antidiagonal n,
        oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (-1 / 16) 3 p.2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hsum] at hrat
  linarith

/-- Explicit value $\widetilde{\sigma}_5(4) = 1^5 - 2^5 - 4^5 = -1055$. -/
theorem altSigma_five_four : altSigma 5 4 = -1055 :=
  altSigma_five_small_vals.2.2.2

/-- Numerical verification at $n = 4$: both the $5$-term sum and the antidiagonal convolution sum
for $-48 \sum_{i + j = 4} \widehat{\sigma}(i)\widetilde{\sigma}_3(j)$ evaluate to $-1055$. -/
theorem oddSignSigmaNorm_conv_altSigmaNorm_three_four :
    -48 * (oddSignSigmaNorm (1 / 24) 1 0 * altSigmaNorm (-1 / 16) 3 4 +
        oddSignSigmaNorm (1 / 24) 1 1 * altSigmaNorm (-1 / 16) 3 3 +
        oddSignSigmaNorm (1 / 24) 1 2 * altSigmaNorm (-1 / 16) 3 2 +
        oddSignSigmaNorm (1 / 24) 1 3 * altSigmaNorm (-1 / 16) 3 1 +
        oddSignSigmaNorm (1 / 24) 1 4 * altSigmaNorm (-1 / 16) 3 0) = -1055 ∧
      -48 * ∑ p ∈ Finset.antidiagonal 4,
        oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (-1 / 16) 3 p.2 = -1055 := by
  have hsum : ∑ p ∈ Finset.antidiagonal 4,
      oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (-1 / 16) 3 p.2 =
      oddSignSigmaNorm (1 / 24) 1 0 * altSigmaNorm (-1 / 16) 3 4 +
        oddSignSigmaNorm (1 / 24) 1 1 * altSigmaNorm (-1 / 16) 3 3 +
        oddSignSigmaNorm (1 / 24) 1 2 * altSigmaNorm (-1 / 16) 3 2 +
        oddSignSigmaNorm (1 / 24) 1 3 * altSigmaNorm (-1 / 16) 3 1 +
        oddSignSigmaNorm (1 / 24) 1 4 * altSigmaNorm (-1 / 16) 3 0 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : -48 * (oddSignSigmaNorm (1 / 24) 1 0 * altSigmaNorm (-1 / 16) 3 4 +
      oddSignSigmaNorm (1 / 24) 1 1 * altSigmaNorm (-1 / 16) 3 3 +
      oddSignSigmaNorm (1 / 24) 1 2 * altSigmaNorm (-1 / 16) 3 2 +
      oddSignSigmaNorm (1 / 24) 1 3 * altSigmaNorm (-1 / 16) 3 1 +
      oddSignSigmaNorm (1 / 24) 1 4 * altSigmaNorm (-1 / 16) 3 0) = -1055 := by
    norm_num [oddSignSigma_one_small_vals, altSigma_three_small_vals]
  exact ⟨h1, by rw [hsum, h1]⟩

/-! ### Weight-$1$ Linear Relation -/

/-- Scaled weight-$1$ linear identity
$-24\sigma_1(n) = 3 \cdot 8\widetilde{\sigma}_1(n) - 2 \cdot 24\widehat{\sigma}_1(n)$ in
$\mathbb{Q}$ for every $n \in \mathbb{N}$ (with $\sigma_1(0) = -\frac{1}{24}$,
$\widetilde{\sigma}_1(0) = \frac{1}{8}$, and $\widehat{\sigma}_1(0) = \frac{1}{24}$). -/
theorem neg_twentyfour_mul_sigmaNorm_one (n : ℕ) :
    (-24 : ℚ) * sigmaNorm (-1 / 24) 1 n =
      3 * (8 * altSigmaNorm (1 / 8) 1 n) - 2 * (24 * oddSignSigmaNorm (1 / 24) 1 n) := by
  linear_combination -24 * sigmaNorm_one_add_altSigmaNorm_one n

/-! ### Two- and Three-Term $\widehat{\sigma}$ Convolutions and Odd-$n$ Corollaries -/

/-- For every $n \in \mathbb{N}$,
$5\sigma_3(n) - \widetilde{\sigma}_3(n) =
48 \sum_{i + j = n} \widehat{\sigma}(i)\widehat{\sigma}(j)$ in $\mathbb{Q}$, with
$\sigma_3(0) = \frac{1}{240}$, $\widetilde{\sigma}_3(0) = -\frac{1}{16}$,
and $\widehat{\sigma}(0) = \frac{1}{24}$. -/
theorem five_mul_sigmaNorm_three_sub_altSigmaNorm_three (n : ℕ) :
    5 * sigmaNorm (1 / 240) 3 n - altSigmaNorm (-1 / 16) 3 n =
      48 * ∑ p ∈ Finset.antidiagonal n,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 p.2 := by
  have hcoeff := congrArg (fun F : PowerSeries ℂ ↦ F.coeff n) qExpansion_E₄_eq_hahn
  rw [map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul, pow_two, PowerSeries.coeff_mul,
    smul_eq_mul, smul_eq_mul, coeff_qExpansion_E₄, coeff_qExpansion_hahnQForm] at hcoeff
  simp_rw [coeff_qExpansion_hahnE2Form] at hcoeff
  have hq : ((240 * sigmaNorm (1 / 240) 3 n : ℚ) : ℂ) =
      ((4 * ∑ p ∈ Finset.antidiagonal n,
        (24 * oddSignSigmaNorm (1 / 24) 1 p.1) * (24 * oddSignSigmaNorm (1 / 24) 1 p.2) -
        3 * (-16 * altSigmaNorm (-1 / 16) 3 n) : ℚ) : ℂ) := by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_ofNat] using hcoeff
  have hrat := Rat.cast_inj.mp hq
  have hsum : ∑ p ∈ Finset.antidiagonal n,
      (24 * oddSignSigmaNorm (1 / 24) 1 p.1) * (24 * oddSignSigmaNorm (1 / 24) 1 p.2) =
      576 * ∑ p ∈ Finset.antidiagonal n,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hsum] at hrat
  linarith

/-- For every $n \in \mathbb{N}$,
$7\sigma_5(n) + \widetilde{\sigma}_5(n) =
1536 \sum_{i + j + k = n} \widehat{\sigma}(i)\widehat{\sigma}(j)\widehat{\sigma}(k)$
in $\mathbb{Q}$, with $\sigma_5(0) = -\frac{1}{504}$, $\widetilde{\sigma}_5(0) = \frac{1}{8}$,
and $\widehat{\sigma}(0) = \frac{1}{24}$. -/
theorem seven_mul_sigmaNorm_five_add_altSigmaNorm_five (n : ℕ) :
    7 * sigmaNorm (-1 / 504) 5 n + altSigmaNorm (1 / 8) 5 n =
      1536 * ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
          oddSignSigmaNorm (1 / 24) 1 q.2 := by
  have hcoeff := congrArg (fun F : PowerSeries ℂ ↦ F.coeff n) qExpansion_E₆_eq_hahn
  rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    show (UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form) ^ 3 =
      UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form *
        (UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form *
          UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form) by ring,
    PowerSeries.coeff_mul, smul_eq_mul, smul_eq_mul, coeff_qExpansion_E₆,
    coeff_qExpansion_hahnRForm] at hcoeff
  simp_rw [PowerSeries.coeff_mul, coeff_qExpansion_hahnE2Form] at hcoeff
  have hq : ((-504 * sigmaNorm (-1 / 504) 5 n : ℚ) : ℂ) =
      ((-8 * ∑ p ∈ Finset.antidiagonal n, (24 * oddSignSigmaNorm (1 / 24) 1 p.1) *
          ∑ q ∈ Finset.antidiagonal p.2,
            (24 * oddSignSigmaNorm (1 / 24) 1 q.1) * (24 * oddSignSigmaNorm (1 / 24) 1 q.2) +
        9 * (8 * altSigmaNorm (1 / 8) 5 n) : ℚ) : ℂ) := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_sum,
      Rat.cast_ofNat] using hcoeff
  have hrat := Rat.cast_inj.mp hq
  have hsum : ∑ p ∈ Finset.antidiagonal n, (24 * oddSignSigmaNorm (1 / 24) 1 p.1) *
        ∑ q ∈ Finset.antidiagonal p.2,
          (24 * oddSignSigmaNorm (1 / 24) 1 q.1) * (24 * oddSignSigmaNorm (1 / 24) 1 q.2) =
      13824 * ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
          oddSignSigmaNorm (1 / 24) 1 q.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hsum] at hrat
  linarith

/-- Symmetric $3$-tuple form of `seven_mul_sigmaNorm_five_add_altSigmaNorm_five` over
`Finset.Nat.antidiagonalTuple 3 n`. -/
theorem seven_mul_sigmaNorm_five_add_altSigmaNorm_five_tuple (n : ℕ) :
    7 * sigmaNorm (-1 / 504) 5 n + altSigmaNorm (1 / 8) 5 n =
      1536 * ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n,
        ∏ i : Fin 3, oddSignSigmaNorm (1 / 24) 1 (t i) := by
  rw [seven_mul_sigmaNorm_five_add_altSigmaNorm_five]
  congr 1
  symm
  simpa only [Fin.prod_univ_three, mul_assoc] using
    sum_antidiagonalTuple_three
      (fun a b c ↦ oddSignSigmaNorm (1 / 24) 1 a * oddSignSigmaNorm (1 / 24) 1 b *
        oddSignSigmaNorm (1 / 24) 1 c) n

/-- For odd $n \in \mathbb{N}$,
$\sigma_3(n) = 12 \sum_{i + j = n} \widehat{\sigma}(i)\widehat{\sigma}(j)$ in $\mathbb{Q}$, with
$\widehat{\sigma}(0) = \frac{1}{24}$. -/
theorem sigma_three_of_odd {n : ℕ} (hn : Odd n) :
    (ArithmeticFunction.sigma 3 n : ℚ) =
      12 * ∑ p ∈ Finset.antidiagonal n,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 p.2 := by
  have h := five_mul_sigmaNorm_three_sub_altSigmaNorm_three n
  have hn0 : n ≠ 0 := hn.pos.ne'
  rw [sigmaNorm_of_ne_zero _ _ hn0, altSigmaNorm_of_ne_zero _ _ hn0] at h
  have halt : (altSigma 3 n : ℚ) = (ArithmeticFunction.sigma 3 n : ℚ) := by
    exact_mod_cast altSigma_of_odd 3 hn
  rw [halt] at h
  linarith

/-- For odd $n \in \mathbb{N}$,
$\sigma_5(n) = 192 \sum_{i + j + k = n} \widehat{\sigma}(i)\widehat{\sigma}(j)\widehat{\sigma}(k)$
in $\mathbb{Q}$, with $\widehat{\sigma}(0) = \frac{1}{24}$. -/
theorem sigma_five_of_odd {n : ℕ} (hn : Odd n) :
    (ArithmeticFunction.sigma 5 n : ℚ) =
      192 * ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
          oddSignSigmaNorm (1 / 24) 1 q.2 := by
  have h := seven_mul_sigmaNorm_five_add_altSigmaNorm_five n
  have hn0 : n ≠ 0 := hn.pos.ne'
  rw [sigmaNorm_of_ne_zero _ _ hn0, altSigmaNorm_of_ne_zero _ _ hn0] at h
  have halt : (altSigma 5 n : ℚ) = (ArithmeticFunction.sigma 5 n : ℚ) := by
    exact_mod_cast altSigma_of_odd 5 hn
  rw [halt] at h
  linarith

/-- Symmetric $3$-tuple form of `sigma_five_of_odd` over `Finset.Nat.antidiagonalTuple 3 n`. -/
theorem sigma_five_of_odd_tuple {n : ℕ} (hn : Odd n) :
    (ArithmeticFunction.sigma 5 n : ℚ) =
      192 * ∑ t ∈ Finset.Nat.antidiagonalTuple 3 n,
        ∏ i : Fin 3, oddSignSigmaNorm (1 / 24) 1 (t i) := by
  rw [sigma_five_of_odd hn]
  congr 1
  symm
  simpa only [Fin.prod_univ_three, mul_assoc] using
    sum_antidiagonalTuple_three
      (fun a b c ↦ oddSignSigmaNorm (1 / 24) 1 a * oddSignSigmaNorm (1 / 24) 1 b *
        oddSignSigmaNorm (1 / 24) 1 c) n

/-- Numerical verification at $n = 5$: $\sigma_3(5) = 126$, and both the antidiagonal sum
and its symmetry-grouped expansion evaluate to $126$. -/
theorem sigma_three_five_eq_conv :
    ArithmeticFunction.sigma 3 5 = 126 ∧
      12 * ∑ p ∈ Finset.antidiagonal 5,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 p.2 = 126 ∧
      24 * (oddSignSigmaNorm (1 / 24) 1 0 * oddSignSigmaNorm (1 / 24) 1 5 +
          oddSignSigmaNorm (1 / 24) 1 1 * oddSignSigmaNorm (1 / 24) 1 4 +
          oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 3) = 126 := by
  have hsum : ∑ p ∈ Finset.antidiagonal 5,
      oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 p.2 =
      2 * (oddSignSigmaNorm (1 / 24) 1 0 * oddSignSigmaNorm (1 / 24) 1 5 +
        oddSignSigmaNorm (1 / 24) 1 1 * oddSignSigmaNorm (1 / 24) 1 4 +
        oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 3) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  have hsym : 24 * (oddSignSigmaNorm (1 / 24) 1 0 * oddSignSigmaNorm (1 / 24) 1 5 +
      oddSignSigmaNorm (1 / 24) 1 1 * oddSignSigmaNorm (1 / 24) 1 4 +
      oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 3) = 126 := by
    norm_num [oddSignSigma_one_small_vals]
  refine ⟨sigma_small_vals.2.2.2.2.2.2.2.2.2.1, ?_, hsym⟩
  rw [hsum]
  linear_combination hsym

/-- Numerical verification at $n = 3$: $\sigma_5(3) = 244$, and both the three-term convolution sum
and its symmetry-grouped expansion evaluate to $244$. -/
theorem sigma_five_three_eq_conv :
    ArithmeticFunction.sigma 5 3 = 244 ∧
      192 * ∑ p ∈ Finset.antidiagonal 3, ∑ q ∈ Finset.antidiagonal p.2,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
          oddSignSigmaNorm (1 / 24) 1 q.2 = 244 ∧
      192 * (3 * oddSignSigmaNorm (1 / 24) 1 3 * oddSignSigmaNorm (1 / 24) 1 0 ^ 2 +
          6 * oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 1 *
            oddSignSigmaNorm (1 / 24) 1 0 +
          oddSignSigmaNorm (1 / 24) 1 1 ^ 3) = 244 := by
  have hsum : ∑ p ∈ Finset.antidiagonal 3, ∑ q ∈ Finset.antidiagonal p.2,
      oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
        oddSignSigmaNorm (1 / 24) 1 q.2 =
      3 * oddSignSigmaNorm (1 / 24) 1 3 * oddSignSigmaNorm (1 / 24) 1 0 ^ 2 +
        6 * oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 1 *
          oddSignSigmaNorm (1 / 24) 1 0 +
        oddSignSigmaNorm (1 / 24) 1 1 ^ 3 := by
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  have hsym : 192 * (3 * oddSignSigmaNorm (1 / 24) 1 3 * oddSignSigmaNorm (1 / 24) 1 0 ^ 2 +
      6 * oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 1 *
        oddSignSigmaNorm (1 / 24) 1 0 +
      oddSignSigmaNorm (1 / 24) 1 1 ^ 3) = 244 := by
    norm_num [oddSignSigma_one_small_vals]
  refine ⟨sigma_small_vals.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, hsym⟩
  rw [hsum]
  exact hsym

/-! ### Four-Term $\widehat{\sigma}$ Convolution for $\sigma_7(n)$ ($n$ Odd) -/

/-- For odd $n \in \mathbb{N}$,
$\sigma_7(n) = 12 \bigl(864 \sum_{i + j + k + l = n} \widehat{\sigma}(i)\widehat{\sigma}(j)
\widehat{\sigma}(k)\widehat{\sigma}(l) - \sum_{i + j = n} \widehat{\sigma}(i)
\widetilde{\sigma}_5(j)\bigr)$ in $\mathbb{Q}$, with $\widehat{\sigma}(0) = \frac{1}{24}$ and
$\widetilde{\sigma}_5(0) = \frac{1}{8}$. -/
theorem sigma_seven_of_odd {n : ℕ} (hn : Odd n) :
    (ArithmeticFunction.sigma 7 n : ℚ) =
      12 * (864 * ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
          ∑ r ∈ Finset.antidiagonal q.2,
            oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
              oddSignSigmaNorm (1 / 24) 1 r.1 * oddSignSigmaNorm (1 / 24) 1 r.2 -
        ∑ p ∈ Finset.antidiagonal n,
          oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (1 / 8) 5 p.2) := by
  have hcoeff :=
    congrArg (fun F : PowerSeries ℂ ↦ F.coeff n) qExpansion_levelOneE8_sub_sixteen_expand
  rw [map_sub, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_expand,
    ite_eq_right hn.not_two_dvd_nat, mul_zero, sub_zero, coeff_qExpansion_levelOneE8,
    sigmaNorm_of_ne_zero _ _ hn.pos.ne',
    show (UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form) ^ 4 =
      UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form *
        (UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form *
          (UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form *
            UpperHalfPlane.qExpansion 1 ModularForm.hahnE2Form)) by ring] at hcoeff
  simp_rw [PowerSeries.coeff_mul, coeff_qExpansion_hahnE2Form, coeff_qExpansion_hahnRForm] at hcoeff
  have hq : ((480 * (ArithmeticFunction.sigma 7 n : ℚ) : ℚ) : ℂ) =
      ((15 * ∑ p ∈ Finset.antidiagonal n, (24 * oddSignSigmaNorm (1 / 24) 1 p.1) *
          ∑ q ∈ Finset.antidiagonal p.2, (24 * oddSignSigmaNorm (1 / 24) 1 q.1) *
            ∑ r ∈ Finset.antidiagonal q.2,
              (24 * oddSignSigmaNorm (1 / 24) 1 r.1) * (24 * oddSignSigmaNorm (1 / 24) 1 r.2) -
        30 * ∑ p ∈ Finset.antidiagonal n,
          (24 * oddSignSigmaNorm (1 / 24) 1 p.1) * (8 * altSigmaNorm (1 / 8) 5 p.2) : ℚ) : ℂ) := by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_natCast,
      Rat.cast_ofNat] using hcoeff
  have hrat := Rat.cast_inj.mp hq
  have hsum4 : ∑ p ∈ Finset.antidiagonal n, (24 * oddSignSigmaNorm (1 / 24) 1 p.1) *
        ∑ q ∈ Finset.antidiagonal p.2, (24 * oddSignSigmaNorm (1 / 24) 1 q.1) *
          ∑ r ∈ Finset.antidiagonal q.2,
            (24 * oddSignSigmaNorm (1 / 24) 1 r.1) * (24 * oddSignSigmaNorm (1 / 24) 1 r.2) =
      331776 * ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        ∑ r ∈ Finset.antidiagonal q.2,
          oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
            oddSignSigmaNorm (1 / 24) 1 r.1 * oddSignSigmaNorm (1 / 24) 1 r.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hsum2 : ∑ p ∈ Finset.antidiagonal n,
      (24 * oddSignSigmaNorm (1 / 24) 1 p.1) * (8 * altSigmaNorm (1 / 8) 5 p.2) =
      192 * ∑ p ∈ Finset.antidiagonal n,
        oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (1 / 8) 5 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hsum4, hsum2] at hrat
  linarith

/-- Symmetric $4$-tuple form of `sigma_seven_of_odd` over `Finset.Nat.antidiagonalTuple 4 n`. -/
theorem sigma_seven_of_odd_tuple {n : ℕ} (hn : Odd n) :
    (ArithmeticFunction.sigma 7 n : ℚ) =
      12 * (864 * ∑ t ∈ Finset.Nat.antidiagonalTuple 4 n,
          ∏ i : Fin 4, oddSignSigmaNorm (1 / 24) 1 (t i) -
        ∑ p ∈ Finset.antidiagonal n,
          oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (1 / 8) 5 p.2) := by
  rw [sigma_seven_of_odd hn]
  refine congrArg (fun x ↦ 12 * (864 * x - ∑ p ∈ Finset.antidiagonal n,
    oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (1 / 8) 5 p.2)) ?_
  symm
  simpa only [Fin.prod_univ_four, mul_assoc] using
    sum_antidiagonalTuple_four
      (fun a b c d ↦ oddSignSigmaNorm (1 / 24) 1 a * oddSignSigmaNorm (1 / 24) 1 b *
        oddSignSigmaNorm (1 / 24) 1 c * oddSignSigmaNorm (1 / 24) 1 d) n

/-- Numerical verification at $n = 3$: $\sigma_7(3) = 2188$, the $4$-term convolution sum equals
$\frac{163}{864}$, the $2$-term convolution sum equals $-\frac{58}{3}$, and
$12 \bigl(864 \cdot \frac{163}{864} - (-\frac{58}{3})\bigr) = 2188$. -/
theorem sigma_seven_three_eq_conv :
    ArithmeticFunction.sigma 7 3 = 2188 ∧
      ∑ p ∈ Finset.antidiagonal 3, ∑ q ∈ Finset.antidiagonal p.2,
        ∑ r ∈ Finset.antidiagonal q.2,
          oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
            oddSignSigmaNorm (1 / 24) 1 r.1 * oddSignSigmaNorm (1 / 24) 1 r.2 = 163 / 864 ∧
      (4 * oddSignSigmaNorm (1 / 24) 1 3 * oddSignSigmaNorm (1 / 24) 1 0 ^ 3 +
        12 * oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 1 *
          oddSignSigmaNorm (1 / 24) 1 0 ^ 2 +
        4 * oddSignSigmaNorm (1 / 24) 1 1 ^ 3 * oddSignSigmaNorm (1 / 24) 1 0) = 163 / 864 ∧
      ∑ p ∈ Finset.antidiagonal 3,
        oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (1 / 8) 5 p.2 = -58 / 3 ∧
      (oddSignSigmaNorm (1 / 24) 1 0 * altSigmaNorm (1 / 8) 5 3 +
        oddSignSigmaNorm (1 / 24) 1 1 * altSigmaNorm (1 / 8) 5 2 +
        oddSignSigmaNorm (1 / 24) 1 2 * altSigmaNorm (1 / 8) 5 1 +
        oddSignSigmaNorm (1 / 24) 1 3 * altSigmaNorm (1 / 8) 5 0) = -58 / 3 ∧
      12 * (864 * (163 / 864 : ℚ) - (-58 / 3)) = 2188 := by
  have h4_expand : ∑ p ∈ Finset.antidiagonal 3, ∑ q ∈ Finset.antidiagonal p.2,
      ∑ r ∈ Finset.antidiagonal q.2,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
          oddSignSigmaNorm (1 / 24) 1 r.1 * oddSignSigmaNorm (1 / 24) 1 r.2 =
      4 * oddSignSigmaNorm (1 / 24) 1 3 * oddSignSigmaNorm (1 / 24) 1 0 ^ 3 +
        12 * oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 1 *
          oddSignSigmaNorm (1 / 24) 1 0 ^ 2 +
        4 * oddSignSigmaNorm (1 / 24) 1 1 ^ 3 * oddSignSigmaNorm (1 / 24) 1 0 := by
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  have h4_val : 4 * oddSignSigmaNorm (1 / 24) 1 3 * oddSignSigmaNorm (1 / 24) 1 0 ^ 3 +
      12 * oddSignSigmaNorm (1 / 24) 1 2 * oddSignSigmaNorm (1 / 24) 1 1 *
        oddSignSigmaNorm (1 / 24) 1 0 ^ 2 +
      4 * oddSignSigmaNorm (1 / 24) 1 1 ^ 3 * oddSignSigmaNorm (1 / 24) 1 0 = 163 / 864 := by
    norm_num [oddSignSigma_one_small_vals]
  have h2_expand : ∑ p ∈ Finset.antidiagonal 3,
      oddSignSigmaNorm (1 / 24) 1 p.1 * altSigmaNorm (1 / 8) 5 p.2 =
      oddSignSigmaNorm (1 / 24) 1 0 * altSigmaNorm (1 / 8) 5 3 +
        oddSignSigmaNorm (1 / 24) 1 1 * altSigmaNorm (1 / 8) 5 2 +
        oddSignSigmaNorm (1 / 24) 1 2 * altSigmaNorm (1 / 8) 5 1 +
        oddSignSigmaNorm (1 / 24) 1 3 * altSigmaNorm (1 / 8) 5 0 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h2_val : oddSignSigmaNorm (1 / 24) 1 0 * altSigmaNorm (1 / 8) 5 3 +
      oddSignSigmaNorm (1 / 24) 1 1 * altSigmaNorm (1 / 8) 5 2 +
      oddSignSigmaNorm (1 / 24) 1 2 * altSigmaNorm (1 / 8) 5 1 +
      oddSignSigmaNorm (1 / 24) 1 3 * altSigmaNorm (1 / 8) 5 0 = -58 / 3 := by
    norm_num [oddSignSigma_one_small_vals, altSigma_five_small_vals]
  refine ⟨sigma_small_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_, h4_val, ?_, h2_val, by norm_num⟩
  · rw [h4_expand, h4_val]
  · rw [h2_expand, h2_val]

/-! ### Level-$2$ Elliptic Proof of Corollary `\label{cor1}` and Unit-Disc Identities -/

section EllipticProof

open Filter Metric UpperHalfPlane
open scoped Topology NNReal

private lemma qParam_one_scaleGL_two (τ : ℍ) :
    Function.Periodic.qParam 1 ((TauCeti.scaleGL 2 • τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ 2 := by
  rw [TauCeti.coe_scaleGL_smul]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Elliptic-modulus evaluation $Q(q(x)^2) = z(x)^4 (1 - x + x^2)$ on `ModularForm.ellipticDomain`
(`main.tex` line 2181), proved directly from `ModularForm.E₄_two_mul_ellipticTau`. -/
theorem ramanujanQ_sq_ellipticNome {x : ℂ} (hx : x ∈ ModularForm.ellipticDomain) :
    ramanujanQ (ModularForm.ellipticNome x ^ 2) =
      ModularForm.ellipticScale x ^ 4 * (1 - x + x ^ 2) := by
  rw [← ModularForm.qParam_one_ellipticTau hx,
    ← qParam_one_scaleGL_two (ModularForm.ellipticTau hx),
    ramanujanQ_qParam, ModularForm.E₄_two_mul_ellipticTau hx]

/-- Elliptic-modulus evaluation
$R(q(x)^2) = z(x)^6 (1 + x) (1 - x / 2) (1 - 2x)$ on `ModularForm.ellipticDomain` (`main.tex`
line 2182), proved directly from `ModularForm.E₆_two_mul_ellipticTau`. -/
theorem ramanujanR_sq_ellipticNome {x : ℂ} (hx : x ∈ ModularForm.ellipticDomain) :
    ramanujanR (ModularForm.ellipticNome x ^ 2) =
      ModularForm.ellipticScale x ^ 6 * (1 + x) * (1 - x / 2) * (1 - 2 * x) := by
  rw [← ModularForm.qParam_one_ellipticTau hx,
    ← qParam_one_scaleGL_two (ModularForm.ellipticTau hx),
    ramanujanR_qParam, ModularForm.E₆_two_mul_ellipticTau hx]

private lemma four_mul_ramanujanQ_sq_add_ramanujanQ_ellipticNome
    {x : ℂ} (hx : x ∈ ModularForm.ellipticDomain) :
    4 * ramanujanQ (ModularForm.ellipticNome x ^ 2) +
        ramanujanQ (ModularForm.ellipticNome x) =
      5 * hahnE (ModularForm.ellipticNome x) ^ 2 := by
  rw [ramanujanQ_sq_ellipticNome hx, ramanujanQ_ellipticNome hx, hahnE_ellipticNome hx]
  ring

private lemma eight_mul_ramanujanR_sq_sub_ramanujanR_ellipticNome
    {x : ℂ} (hx : x ∈ ModularForm.ellipticDomain) :
    8 * ramanujanR (ModularForm.ellipticNome x ^ 2) -
        ramanujanR (ModularForm.ellipticNome x) =
      7 * hahnE (ModularForm.ellipticNome x) ^ 3 := by
  rw [ramanujanR_sq_ellipticNome hx, ramanujanR_ellipticNome hx, hahnE_ellipticNome hx]
  ring

private lemma exists_ellipticDomain_ellipticNome_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x ∈ ModularForm.ellipticDomain, ModularForm.ellipticNome x = (r : ℂ) := by
  set s : ℝ := -Real.log r / Real.pi
  have hlog : Real.log r < 0 := Real.log_neg hr.1 hr.2
  have hs : 0 < s := div_pos (neg_pos.mpr hlog) Real.pi_pos
  refine ⟨(Real.ellipticLambda s : ℂ),
    ModularForm.ofReal_mem_ellipticDomain (Real.ellipticLambda_mem_Ioo hs), ?_⟩
  rw [ModularForm.ellipticNome_ofReal_ellipticLambda hs]
  have harg : -Real.pi * s = Real.log r := by
    dsimp only [s]
    field_simp [Real.pi_ne_zero]
  rw [harg, Real.exp_log hr.1]

private lemma eqOn_ball_one_of_eqOn_Ioo {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hfg : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 → f (r : ℂ) = g (r : ℂ)) :
    ∀ {q : ℂ}, ‖q‖ < 1 → f q = g q := by
  have hfreq : ∃ᶠ z in nhdsWithin (1 / 2 : ℂ) ({(1 / 2 : ℂ)}ᶜ), (f - g) z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨r, hr0, hrV⟩ := Metric.mem_nhds_iff.mp hV
    set δ : ℝ := min (r / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (half_pos hr0) (by norm_num)
    have hδ_le1 : δ ≤ r / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    have ht_mem : 1 / 2 + δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hne : ((1 / 2 + δ : ℝ) : ℂ) ≠ (1 / 2 : ℂ) := by
      intro heq
      have hre := congrArg Complex.re heq
      norm_num at hre
      linarith
    have hball : ((1 / 2 + δ : ℝ) : ℂ) ∈ Metric.ball (1 / 2 : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      linarith
    refine ⟨((1 / 2 + δ : ℝ) : ℂ), hVU ⟨hrV hball, hne⟩, ?_⟩
    rw [Pi.sub_apply, hfg _ ht_mem, sub_self]
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  have hzero := (hf.sub hg).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hhalf hfreq
  intro q hq
  exact sub_eq_zero.mp (hzero (mem_ball_zero_iff.mpr hq))

/-- Elliptic-continuation proof of $4 Q(q^2) + Q(q) = 5 \mathcal{E}(q)^2$ on $\lVert q \rVert < 1$
(`main.tex` lines 2185–2191), via `ramanujanQ_sq_ellipticNome` and analytic continuation from
`ModularForm.ellipticNome '' ModularForm.ellipticDomain`. -/
theorem four_mul_ramanujanQ_sq_add_ramanujanQ_elliptic {q : ℂ} (hq : ‖q‖ < 1) :
    4 * ramanujanQ (q ^ 2) + ramanujanQ q = 5 * hahnE q ^ 2 := by
  have hf_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ 4 * ramanujanQ (w ^ 2) + ramanujanQ w)
      (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw2 : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) two_ne_zero
    have hsq : AnalyticAt ℂ (fun u : ℂ ↦ u ^ 2) w :=
      (analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := w)).pow 2
    have hcomp : AnalyticAt ℂ (fun u : ℂ ↦ ramanujanQ (u ^ 2)) w :=
      (analyticOnNhd_ramanujanQ (w ^ 2) hw2).comp (f := fun u : ℂ ↦ u ^ 2) hsq
    exact (analyticAt_const.mul hcomp).add (analyticOnNhd_ramanujanQ w hw)
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ 5 * hahnE w ^ 2) (Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦ analyticAt_const.mul ((analyticOnNhd_hahnE w hw).pow 2)
  refine eqOn_ball_one_of_eqOn_Ioo hf_an hg_an (fun r hr ↦ ?_) hq
  obtain ⟨x, hx, hrx⟩ := exists_ellipticDomain_ellipticNome_eq hr
  rw [← hrx]
  exact four_mul_ramanujanQ_sq_add_ramanujanQ_ellipticNome hx

/-- Elliptic-continuation proof of $8 R(q^2) - R(q) = 7 \mathcal{E}(q)^3$ on $\lVert q \rVert < 1$
(`main.tex` lines 2203–2205), via `ramanujanR_sq_ellipticNome` and analytic continuation from
`ModularForm.ellipticNome '' ModularForm.ellipticDomain`. -/
theorem eight_mul_ramanujanR_sq_sub_ramanujanR_elliptic {q : ℂ} (hq : ‖q‖ < 1) :
    8 * ramanujanR (q ^ 2) - ramanujanR q = 7 * hahnE q ^ 3 := by
  have hf_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ 8 * ramanujanR (w ^ 2) - ramanujanR w)
      (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw2 : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) two_ne_zero
    have hsq : AnalyticAt ℂ (fun u : ℂ ↦ u ^ 2) w :=
      (analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := w)).pow 2
    have hcomp : AnalyticAt ℂ (fun u : ℂ ↦ ramanujanR (u ^ 2)) w :=
      (analyticOnNhd_ramanujanR (w ^ 2) hw2).comp (f := fun u : ℂ ↦ u ^ 2) hsq
    exact (analyticAt_const.mul hcomp).sub (analyticOnNhd_ramanujanR w hw)
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ 7 * hahnE w ^ 3) (Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦ analyticAt_const.mul ((analyticOnNhd_hahnE w hw).pow 3)
  refine eqOn_ball_one_of_eqOn_Ioo hf_an hg_an (fun r hr ↦ ?_) hq
  obtain ⟨x, hx, hrx⟩ := exists_ellipticDomain_ellipticNome_eq hr
  rw [← hrx]
  exact eight_mul_ramanujanR_sq_sub_ramanujanR_ellipticNome hx

private lemma hasSum_even_pow {c : ℕ → ℂ} {q S : ℂ}
    (h : HasSum (fun m : ℕ ↦ c m * (q ^ 2) ^ m) S) :
    HasSum (fun n : ℕ ↦ (if 2 ∣ n then c (n / 2) else 0) * q ^ n) S := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b (hab : 2 * a = 2 * b) ↦ by omega
  let g : ℕ → ℂ := fun n ↦ (if 2 ∣ n then c (n / 2) else 0) * q ^ n
  have hcomp : (fun m : ℕ ↦ g (2 * m)) = fun m : ℕ ↦ c m * (q ^ 2) ^ m := by
    ext m; simp [g, pow_mul]
  rw [← hcomp] at h
  exact (hinj.hasSum_iff fun n hn ↦ by
    have h2 : ¬ 2 ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [h2]).mp h

private lemma hasSum_cauchy_mul_pow {a b : ℕ → ℂ} {F G q : ℂ}
    (haN : Summable fun n : ℕ ↦ ‖a n * q ^ n‖)
    (hbN : Summable fun n : ℕ ↦ ‖b n * q ^ n‖)
    (ha : HasSum (fun n : ℕ ↦ a n * q ^ n) F)
    (hb : HasSum (fun n : ℕ ↦ b n * q ^ n) G) :
    HasSum (fun n : ℕ ↦ (∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) * q ^ n) (F * G) ∧
      Summable fun n : ℕ ↦ ‖(∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) * q ^ n‖ := by
  have hterm : ∀ n : ℕ, (∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) * q ^ n =
      ∑ p ∈ Finset.antidiagonal n, (a p.1 * q ^ p.1) * (b p.2 * q ^ p.2) := fun n ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hp
    rw [← hadd, pow_add]
    ring
  have hsN := summable_norm_sum_mul_antidiagonal_of_summable_norm haN hbN
  have hs : Summable fun n : ℕ ↦
      ∑ p ∈ Finset.antidiagonal n, (a p.1 * q ^ p.1) * (b p.2 * q ^ p.2) := hsN.of_norm
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm haN hbN
  rw [ha.tsum_eq, hb.tsum_eq] at hprod
  refine ⟨?_, hsN.congr fun n ↦ by rw [hterm n]⟩
  rw [hprod]
  exact hs.hasSum.congr_fun hterm

private lemma summable_norm_hahnE_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(24 * (oddSignSigmaNorm (1 / 24) 1 n : ℂ)) * q ^ n‖ := by
  have hdom : Summable fun n : ℕ ↦ 24 * ((n : ℝ) ^ 2 * ‖q‖ ^ n + ‖q‖ ^ n) := by
    have hs2 : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖q‖ ^ n :=
      (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hq).congr fun n ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
    exact (hs2.add (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left 24
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [oddSignSigmaNorm_of_ne_zero _ _ hn]
    have hbound : ‖(24 : ℂ) * ((oddSignSigma 1 n : ℚ) : ℂ)‖ ≤ 24 * (n : ℝ) ^ 2 := by
      rw [norm_mul, show (24 : ℂ) = ((24 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), Rat.cast_intCast, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hsig : |(oddSignSigma 1 n : ℝ)| ≤ (ArithmeticFunction.sigma 1 n : ℝ) := by
        rw [abs_le]
        have hpos : (0 : ℝ) ≤ (oddSignSigma 1 n : ℝ) := by
          exact_mod_cast oddSignSigma_one_nonneg n
        refine ⟨by linarith
            [show (0 : ℝ) ≤ ArithmeticFunction.sigma 1 n from Nat.cast_nonneg _], ?_⟩
        rw [oddSignSigma_eq_sigma_sub 1 n]
        split_ifs
        · push_cast
          linarith [show (0 : ℝ) ≤ ArithmeticFunction.sigma 1 (n / 2) from Nat.cast_nonneg _]
        · push_cast; linarith
      exact hsig.trans (mod_cast ArithmeticFunction.sigma_le_pow_succ 1 n)
    have hpow_le : ‖(24 : ℂ) * ((oddSignSigma 1 n : ℚ) : ℂ)‖ ≤ 24 * ((n : ℝ) ^ 2 + 1) :=
      hbound.trans (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (norm_nonneg q) n)
    simpa only [mul_add, add_mul, one_mul, mul_assoc] using hmul

private lemma eq_of_hasSum_pow_ball {a b : ℕ → ℂ} {f g : ℂ → ℂ}
    (ha : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ a n * q ^ n) (f q))
    (hb : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ b n * q ^ n) (g q))
    (hfg : ∀ {q : ℂ}, ‖q‖ < 1 → f q = g q) (n : ℕ) : a n = b n := by
  have hasFPS : ∀ {c : ℕ → ℂ} {h : ℂ → ℂ},
      (∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ c k * q ^ k) (h q)) →
      HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    intro c h hc
    refine ⟨(1 / 2 : ℝ≥0), ⟨?_, by norm_num, ?_⟩⟩
    · refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
      have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by simp; norm_num
      have ht := (hc hhalf).summable.tendsto_atTop_zero.norm
      simp only [norm_zero] at ht
      refine ht.congr fun k ↦ ?_
      simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    · intro y hy
      rw [Metric.mem_eball, edist_lt_coe] at hy
      have hy1 : ‖y‖ < 1 := by
        have hdist : dist y 0 < (1 / 2 : ℝ) := by exact_mod_cast hy
        rw [dist_zero_right] at hdist
        linarith
      rw [zero_add]
      refine (hc hy1).congr_fun fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have h1 := hasFPS ha
  have h2 := hasFPS hb
  have hev : f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with q hq
    exact hfg (mem_ball_zero_iff.mp hq)
  have hser : FormalMultilinearSeries.ofScalars ℂ a = FormalMultilinearSeries.ofScalars ℂ b :=
    h1.eq_formalMultilinearSeries_of_eventually h2 hev
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hser) n

/-- Second (elliptic) proof of Corollary `\label{cor1}` for $\sigma_3(n)$ (`main.tex`
lines 2178–2201): for odd $n \in \mathbb{N}$,
$\sigma_3(n) = 12 \sum_{i + j = n} \widehat{\sigma}(i)\widehat{\sigma}(j)$ in $\mathbb{Q}$,
obtained from `four_mul_ramanujanQ_sq_add_ramanujanQ_elliptic` by equating power-series coefficients
on $\lVert q \rVert < 1$. -/
theorem sigma_three_of_odd_elliptic {n : ℕ} (hn : Odd n) :
    (ArithmeticFunction.sigma 3 n : ℚ) =
      12 * ∑ p ∈ Finset.antidiagonal n,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 p.2 := by
  let a : ℕ → ℂ := fun m ↦
    4 * (if 2 ∣ m then (if m / 2 = 0 then (1 : ℂ) else 240 * ArithmeticFunction.sigma 3 (m / 2))
      else 0) + (if m = 0 then (1 : ℂ) else 240 * ArithmeticFunction.sigma 3 m)
  let cE : ℕ → ℂ := fun m ↦ 24 * (oddSignSigmaNorm (1 / 24) 1 m : ℂ)
  let b : ℕ → ℂ := fun m ↦ 5 * ∑ p ∈ Finset.antidiagonal m, cE p.1 * cE p.2
  have ha : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun m : ℕ ↦ a m * q ^ m) (4 * ramanujanQ (q ^ 2) + ramanujanQ q) := fun {q} hq ↦ by
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hs1 := hasSum_ramanujanQ hq
    have hs2 := hasSum_even_pow (hasSum_ramanujanQ hq2)
    exact ((hs2.mul_left 4).add hs1).congr_fun fun m ↦ by dsimp only [a]; ring
  have hb : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun m : ℕ ↦ b m * q ^ m) (5 * hahnE q ^ 2) := fun {q} hq ↦ by
    have hs := hasSum_hahnE hq
    have hnE := summable_norm_hahnE_pow hq
    have hsq := (hasSum_cauchy_mul_pow hnE hnE hs hs).1
    rw [← pow_two] at hsq
    exact (hsq.mul_left 5).congr_fun fun m ↦ by dsimp only [b]; ring
  have hcoeff := eq_of_hasSum_pow_ball ha hb
    (fun hq ↦ four_mul_ramanujanQ_sq_add_ramanujanQ_elliptic hq) n
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hlhs : a n = ((240 * (ArithmeticFunction.sigma 3 n : ℚ) : ℚ) : ℂ) := by
    dsimp only [a]
    rw [ite_eq_right hn.not_two_dvd_nat, ite_eq_right hn0]
    push_cast; ring
  have hrhs : b n = ((5 * (576 * ∑ p ∈ Finset.antidiagonal n,
      oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 p.2) : ℚ) : ℂ) := by
    dsimp only [b, cE]
    have hsum : ∑ p ∈ Finset.antidiagonal n,
        (24 * (oddSignSigmaNorm (1 / 24) 1 p.1 : ℂ)) *
          (24 * (oddSignSigmaNorm (1 / 24) 1 p.2 : ℂ)) =
        ((576 * ∑ p ∈ Finset.antidiagonal n,
          oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 p.2 : ℚ) : ℂ) := by
      push_cast [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hsum]
    push_cast; ring
  rw [hlhs, hrhs] at hcoeff
  have hrat := Rat.cast_inj.mp hcoeff
  linarith

/-- Second (elliptic) proof of Corollary `\label{cor1}` for $\sigma_5(n)$ (`main.tex`
lines 2201–2216): for odd $n \in \mathbb{N}$,
$\sigma_5(n) = 192 \sum_{i + j + k = n} \widehat{\sigma}(i)\widehat{\sigma}(j)\widehat{\sigma}(k)$
in $\mathbb{Q}$, obtained from `eight_mul_ramanujanR_sq_sub_ramanujanR_elliptic` by equating
power-series coefficients on $\lVert q \rVert < 1$. -/
theorem sigma_five_of_odd_elliptic {n : ℕ} (hn : Odd n) :
    (ArithmeticFunction.sigma 5 n : ℚ) =
      192 * ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2,
        oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 q.1 *
          oddSignSigmaNorm (1 / 24) 1 q.2 := by
  let a : ℕ → ℂ := fun m ↦
    8 * (if 2 ∣ m then (if m / 2 = 0 then (1 : ℂ) else -504 * ArithmeticFunction.sigma 5 (m / 2))
      else 0) - (if m = 0 then (1 : ℂ) else -504 * ArithmeticFunction.sigma 5 m)
  let cE : ℕ → ℂ := fun m ↦ 24 * (oddSignSigmaNorm (1 / 24) 1 m : ℂ)
  let cE2 : ℕ → ℂ := fun m ↦ ∑ p ∈ Finset.antidiagonal m, cE p.1 * cE p.2
  let b : ℕ → ℂ := fun m ↦ 7 * ∑ p ∈ Finset.antidiagonal m, cE p.1 * cE2 p.2
  have ha : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun m : ℕ ↦ a m * q ^ m) (8 * ramanujanR (q ^ 2) - ramanujanR q) := fun {q} hq ↦ by
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hs1 := hasSum_ramanujanR hq
    have hs2 := hasSum_even_pow (hasSum_ramanujanR hq2)
    exact ((hs2.mul_left 8).sub hs1).congr_fun fun m ↦ by dsimp only [a]; ring
  have hb : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun m : ℕ ↦ b m * q ^ m) (7 * hahnE q ^ 3) := fun {q} hq ↦ by
    have hs := hasSum_hahnE hq
    have hnE := summable_norm_hahnE_pow hq
    obtain ⟨hsq, hnsq⟩ := hasSum_cauchy_mul_pow hnE hnE hs hs
    have hcube := (hasSum_cauchy_mul_pow hnE hnsq hs hsq).1
    rw [show hahnE q * (hahnE q * hahnE q) = hahnE q ^ 3 by ring] at hcube
    exact (hcube.mul_left 7).congr_fun fun m ↦ by dsimp only [b, cE2]; ring
  have hcoeff := eq_of_hasSum_pow_ball ha hb
    (fun hq ↦ eight_mul_ramanujanR_sq_sub_ramanujanR_elliptic hq) n
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hlhs : a n = ((504 * (ArithmeticFunction.sigma 5 n : ℚ) : ℚ) : ℂ) := by
    dsimp only [a]
    rw [ite_eq_right hn.not_two_dvd_nat, ite_eq_right hn0]
    push_cast; ring
  have hrhs : b n = ((7 * (13824 * ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
      oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 r.1 *
        oddSignSigmaNorm (1 / 24) 1 r.2) : ℚ) : ℂ) := by
    dsimp only [b, cE2, cE]
    have hsum : ∑ p ∈ Finset.antidiagonal n,
        (24 * (oddSignSigmaNorm (1 / 24) 1 p.1 : ℂ)) *
          ∑ r ∈ Finset.antidiagonal p.2,
            (24 * (oddSignSigmaNorm (1 / 24) 1 r.1 : ℂ)) *
              (24 * (oddSignSigmaNorm (1 / 24) 1 r.2 : ℂ)) =
        ((13824 * ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
          oddSignSigmaNorm (1 / 24) 1 p.1 * oddSignSigmaNorm (1 / 24) 1 r.1 *
            oddSignSigmaNorm (1 / 24) 1 r.2 : ℚ) : ℂ) := by
      push_cast [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hsum]
    push_cast; ring
  rw [hlhs, hrhs] at hcoeff
  have hrat := Rat.cast_inj.mp hcoeff
  linarith

end EllipticProof

/-! ### Weight-$8$ Unit-Disc Identities Used in Section 3 -/

/-- Weight-$8$ identity $E_8(q) = Q(q)^2$ on $\lVert q \rVert < 1$ (`main.tex` lines 1252 and
2283). -/
theorem eisensteinSeriesDisk_four_eq_ramanujanQ_sq {q : ℂ} (hq : ‖q‖ < 1) :
    eisensteinSeriesDisk 4 q = ramanujanQ q ^ 2 := by
  rw [eisensteinSeriesDisk_eq_cuspFunction (k := 4) (by decide) hq]
  exact cuspFunction_levelOneE8 hq

/-- Unit-disc identity $E_8(q) - 16 E_8(q^2) = 15\mathcal{E}(q)^4 - 30\mathcal{E}(q)\mathcal{R}(q)$
on $\lVert q \rVert < 1$ (`main.tex` lines 2294–2295). -/
theorem eisensteinSeriesDisk_four_sub_sixteen_sq {q : ℂ} (hq : ‖q‖ < 1) :
    eisensteinSeriesDisk 4 q - 16 * eisensteinSeriesDisk 4 (q ^ 2) =
      15 * hahnE q ^ 4 - 30 * hahnE q * hahnR q := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [eisensteinSeriesDisk_four_eq_ramanujanQ_sq hq,
    eisensteinSeriesDisk_four_eq_ramanujanQ_sq hq2,
    ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq,
    hahnR_eq_hahnE_mul_hahnQ hq]
  have hQ2 := four_mul_ramanujanQ_sq_add_ramanujanQ_elliptic hq
  rw [ramanujanQ_eq_four_mul_hahnE_sq_sub_three_mul_hahnQ hq] at hQ2
  have hQ2' : 4 * ramanujanQ (q ^ 2) = hahnE q ^ 2 + 3 * hahnQ q := by
    linear_combination hQ2
  linear_combination -(4 * ramanujanQ (q ^ 2) + (hahnE q ^ 2 + 3 * hahnQ q)) * hQ2'

end Papers.arxiv_2304_13978
