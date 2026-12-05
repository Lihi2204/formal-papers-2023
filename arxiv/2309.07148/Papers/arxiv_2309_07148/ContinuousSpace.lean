module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.ContinuousOperators
public import Papers.arxiv_2309_07148.StieltjesIntegral

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Cartwright–McMullen and Stieltjes Uniqueness Theorems on $C([a, b])$

Formalizes the Section 1 remark of Daniel Cao Labora, *"An extension of the Cartwright-McMullen
theorem in fractional calculus for the smooth Stieltjes case"*, `arXiv:2309.07148v1` (l. 90:
*"all the deductions are obviously still valid if we replace $L^p[a, b]$ by
$\mathcal{C}([a, b])$"*):

1. **Cartwright–McMullen theorem on $C([a, b])$** (`cartwright_mcmullen_unique_cont`,
   `existsUnique_cartwright_mcmullen_cont`): proved for all $a, b \in \mathbb{R}$, handling $b < a$
   via `Subsingleton`, $a = b$ via 1-dimensional scalar semigroup elimination
   $c(1) = 0 \implies c(\alpha) = 0$, and $a < b$ via polynomial sup-norm density, `contToL1`
   injection, and $m$-th root uniqueness (`TitchmarshRoots`).
2. **Pullback isometry & Stieltjes operator on $C([a, b])$**:
   `stieltjesPullbackContCLE` ($R_h f = f \circ h$), `stieltjesRiemannLiouvilleContCLM`
   ($I_{h, a^+}^\alpha$), pointwise Stieltjes formula, conjugation
   $I_{h, a^+}^\alpha = R_h \circ I_{h(a)^+}^\alpha \circ R_h^{-1}$, Index Law, and operator-norm
   continuity on $(0, \infty)$.
3. **Smooth Stieltjes Cartwright–McMullen theorem on $C([a, b])$**:
   `stieltjes_cartwright_mcmullen_unique_cont` and
   `existsUnique_stieltjes_cartwright_mcmullen_cont`.

## Main declarations

* `Papers.«arxiv-2309.07148».cartwright_mcmullen_unique_cont`,
  `Papers.«arxiv-2309.07148».existsUnique_cartwright_mcmullen_cont`
* `Papers.«arxiv-2309.07148».stieltjesPullbackContCLE`,
  `Papers.«arxiv-2309.07148».stieltjesPullbackContCLE_apply`,
  `Papers.«arxiv-2309.07148».stieltjesPullbackContCLE_symm_apply`,
  `Papers.«arxiv-2309.07148».norm_stieltjesPullbackContCLE_apply`
* `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleContCLM`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleContCLM_apply`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleContCLM_eq_conj`,
  `Papers.«arxiv-2309.07148».stieltjesRiemannLiouvilleContCLM_add`,
  `Papers.«arxiv-2309.07148».continuous_stieltjesRiemannLiouvilleContCLM`,
  `Papers.«arxiv-2309.07148».continuousOn_stieltjesRiemannLiouvilleContCLM`,
  `Papers.«arxiv-2309.07148».injective_stieltjesRiemannLiouvilleContCLM`
* `Papers.«arxiv-2309.07148».stieltjes_cartwright_mcmullen_unique_cont`,
  `Papers.«arxiv-2309.07148».existsUnique_stieltjes_cartwright_mcmullen_cont`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`):
  $\mathcal{C}([a, b])$ analogue (l. 90) of Theorem 2.1 (`\label{TheoO}`) and Theorem 3.1
  (`\label{Theo}`).
-/

public section

namespace Papers.arxiv_2309_07148

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology

/-! ### Cartwright–McMullen Theorem on $C([a, b])$ -/

section CartwrightMcMullenCont

private lemma polynomial_eq_sum_X_sub_cont (a : ℝ) (P : ℝ[X]) :
    ∃ Q : ℝ[X], P = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k • (X - C a) ^ k := by
  let Q := P.comp (X + C a)
  refine ⟨Q, ?_⟩
  have hcomp : Q.comp (X - C a) = P := by
    dsimp only [Q]; rw [Polynomial.comp_assoc]; simp
  conv_lhs => rw [← hcomp]
  nth_rw 1 [Q.as_sum_range' (Q.natDegree + 1) (Nat.lt_succ_self Q.natDegree)]
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmon : (monomial k (Q.coeff k)).comp (X - C a) = C (Q.coeff k) * (X - C a) ^ k := by
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp]
  rw [hmon, Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma commute_convContCLM_of_commute_rl_one {a b : ℝ} (hab : a < b)
    (T : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ))
    (hT : T.comp (riemannLiouvilleContCLM a b 1) = (riemannLiouvilleContCLM a b 1).comp T)
    (g : C(Icc a b, ℝ)) :
    T.comp (convContCLM a b g) = (convContCLM a b g).comp T := by
  have hcomm_pow (n : ℕ) :
      T.comp ((riemannLiouvilleContCLM a b 1) ^ n) =
        ((riemannLiouvilleContCLM a b 1) ^ n).comp T := by
    induction n with
    | zero => simp [pow_zero, ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, hT,
        ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc]
  have hpoly (P : ℝ[X]) :
      T.comp (convContCLM a b (polyToCont a b P)) =
        (convContCLM a b (polyToCont a b P)).comp T := by
    obtain ⟨Q, hQ⟩ := polynomial_eq_sum_X_sub_cont a P
    have hsum_P : polyToCont a b P =
        ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k • polyToCont a b ((X - C a) ^ k) := by
      ext ⟨t, ht⟩
      simp only [polyToCont_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      conv_lhs => rw [hQ]
      change (Polynomial.evalRingHom t) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Algebra.smul_def, Polynomial.algebraMap_eq]
      simp
    rw [hsum_P, map_sum]
    simp only [map_smul]
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (Q.coeff k • ·) ?_
    change (T.comp (convContCLM a b (polyToCont a b ((X - C a) ^ k)))) f =
      ((convContCLM a b (polyToCont a b ((X - C a) ^ k))).comp T) f
    rw [convContCLM_polyToCont_X_sub_pow hab k, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, hcomm_pow (k + 1)]
  by_contra hne
  let D := T.comp (convContCLM a b g) - (convContCLM a b g).comp T
  have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let M : ℝ := (2 * (‖T‖ + 1) * (b - a)) + 1
  have hM : 0 < M := by positivity
  obtain ⟨P, hP⟩ := exists_polyToCont_norm_sub_lt hab.le g (div_pos hD_pos hM)
  have hdiff : D = T.comp (convContCLM a b (g - polyToCont a b P)) -
      (convContCLM a b (g - polyToCont a b P)).comp T := by
    simp only [D, map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    rw [hpoly P]; abel
  have h1 : ‖T.comp (convContCLM a b (g - polyToCont a b P))‖ ≤
      ‖T‖ * ((b - a) * ‖g - polyToCont a b P‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_convContCLM_apply_le hab.le _) (norm_nonneg T))
  have h2 : ‖(convContCLM a b (g - polyToCont a b P)).comp T‖ ≤
      (b - a) * ‖g - polyToCont a b P‖ * ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_convContCLM_apply_le hab.le _) (norm_nonneg T))
  have hbound : ‖D‖ ≤ M * ‖g - polyToCont a b P‖ := by
    rw [hdiff]
    calc ‖T.comp (convContCLM a b (g - polyToCont a b P)) -
            (convContCLM a b (g - polyToCont a b P)).comp T‖
        ≤ ‖T‖ * ((b - a) * ‖g - polyToCont a b P‖) +
            (b - a) * ‖g - polyToCont a b P‖ * ‖T‖ := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ ≤ M * ‖g - polyToCont a b P‖ := by
          dsimp only [M]
          nlinarith [norm_nonneg (g - polyToCont a b P), sub_pos.mpr hab]
  have hlt : ‖D‖ < ‖D‖ :=
    hbound.trans_lt ((mul_lt_mul_of_pos_left hP hM).trans_eq (mul_div_cancel₀ _ hM.ne'))
  exact lt_irrefl _ hlt

private lemma riemannLiouvilleKernelL1_not_ae_eq_zero_cont {a b α : ℝ} (hα : 0 < α)
    (δ : ℝ) (hδ : δ ∈ Ioc 0 (b - a)) :
    ¬ ((riemannLiouvilleKernelL1 a b hα : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0) := by
  intro hzero
  have hsub : Ioo a (a + δ) ⊆ Icc a b := fun t ht ↦ ⟨ht.1.le, ht.2.le.trans (by linarith [hδ.2])⟩
  have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo a (a + δ)), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (coeFn_riemannLiouvilleKernelL1 a b hα),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hzero,
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht1 ht2 ht
    have hpos : 0 < riemannLiouvilleKernel a α t := by
      rw [riemannLiouvilleKernel_apply]
      exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _) (Real.Gamma_pos_of_pos hα)
    exact hpos.ne' (ht1.symm.trans ht2)
  rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, add_sub_cancel_left] at hfalse
  exact (ENNReal.ofReal_pos.mpr hδ.1).ne' hfalse

private lemma J_pow_eq_cont {a b : ℝ} (J : ℝ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ))
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : (J α) ^ n = J ((n : ℝ) * α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih (Nat.succ_pos k), hadd hα (by positivity)]
    congr 1; push_cast; ring

private lemma riemannLiouvilleContCLM_pow_eq (a b : ℝ) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (riemannLiouvilleContCLM a b α) ^ n = riemannLiouvilleContCLM a b ((n : ℝ) * α) :=
  J_pow_eq_cont (riemannLiouvilleContCLM a b)
    (fun h1 h2 ↦ (riemannLiouvilleContCLM_add a b h1 h2).symm) hα hn

private lemma unit_fraction_pm_cont {a b : ℝ} (hab : a < b)
    (J : ℝ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ))
    (h1 : J 1 = riemannLiouvilleContCLM a b 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    {m : ℕ} (hm : 1 ≤ m) :
    J (1 / (m : ℝ)) = riemannLiouvilleContCLM a b (1 / (m : ℝ)) ∨
      J (1 / (m : ℝ)) = -riemannLiouvilleContCLM a b (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
  have hcomm : (J (1 / (m : ℝ))).comp (riemannLiouvilleContCLM a b 1) =
      (riemannLiouvilleContCLM a b 1).comp (J (1 / (m : ℝ))) := by
    rw [← h1, hadd hm_pos zero_lt_one, hadd zero_lt_one hm_pos, add_comm]
  let u : C(Icc a b, ℝ) := J (1 / (m : ℝ)) 1
  let v : C(Icc a b, ℝ) :=
    ⟨fun t ↦ (t.1 - a) ^ (1 / (m : ℝ)) / Real.Gamma (1 + 1 / (m : ℝ)),
      (((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
        Or.inr hm_pos.le).div_const _).domRestrict⟩
  have hCu : convContCLM a b u = (riemannLiouvilleContCLM a b 1).comp (J (1 / (m : ℝ))) := by
    ext1 f
    rw [← hcomm, ContinuousLinearMap.comp_apply, ← convContCLM_const_one hab f]
    have hc := commute_convContCLM_of_commute_rl_one hab (J (1 / (m : ℝ))) hcomm f
    have hc_at : (J (1 / (m : ℝ))) (convContCLM a b f 1) =
        convContCLM a b f (J (1 / (m : ℝ)) 1) := congrArg (· 1) hc
    rw [hc_at, convContCLM_comm hab f u]
  have hv_L1 : contToL1 hab.le v = riemannLiouvilleKernelL1 a b hm1_pos := by
    refine Lp.ext ?_
    filter_upwards [coeFn_contToL1 hab.le v, coeFn_riemannLiouvilleKernelL1 a b hm1_pos,
      ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht
    rw [ht1, contClamp_apply hab.le v ht, ht2, riemannLiouvilleKernel_apply,
      show 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) by ring]; rfl
  have hCv : convContCLM a b v =
      (riemannLiouvilleContCLM a b 1).comp (riemannLiouvilleContCLM a b (1 / (m : ℝ))) := by
    ext1 f; apply contToL1_injective hab
    rw [contToL1_convContCLM hab.le, hv_L1,
      intervalConvCLM_riemannLiouvilleKernelL1 1 a b hm1_pos,
      ContinuousLinearMap.comp_apply, contToL1_riemannLiouvilleContCLM hab.le zero_lt_one,
      contToL1_riemannLiouvilleContCLM hab.le hm_pos,
      ← ContinuousLinearMap.comp_apply, ← riemannLiouvilleLpCLM_add 1 a b zero_lt_one hm_pos]
  have h_pow_comm {A B : C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ)} (hAB : A.comp B = B.comp A) (n : ℕ) :
      (A.comp B) ^ n = (A ^ n).comp (B ^ n) := by
    have hcomm_pow : ∀ r : ℕ, B.comp (A ^ r) = (A ^ r).comp B := fun r ↦ by
      induction r with
      | zero => simp [pow_zero, ContinuousLinearMap.one_def]
      | succ r ihr =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ← hAB,
          ContinuousLinearMap.comp_assoc, ihr, ← ContinuousLinearMap.comp_assoc]
    induction n with
    | zero => simp [pow_zero, ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ih]
      calc (A.comp B).comp ((A ^ n).comp (B ^ n))
          = A.comp ((B.comp (A ^ n)).comp (B ^ n)) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = A.comp (((A ^ n).comp B).comp (B ^ n)) := by rw [hcomm_pow n]
        _ = (A.comp (A ^ n)).comp (B.comp (B ^ n)) := by
            simp only [ContinuousLinearMap.comp_assoc]
  have hI1_comm : (riemannLiouvilleContCLM a b 1).comp (riemannLiouvilleContCLM a b (1 / (m : ℝ))) =
      (riemannLiouvilleContCLM a b (1 / (m : ℝ))).comp (riemannLiouvilleContCLM a b 1) := by
    rw [← riemannLiouvilleContCLM_add a b zero_lt_one hm_pos,
      ← riemannLiouvilleContCLM_add a b hm_pos zero_lt_one, add_comm]
  have h_op_pow : (convContCLM a b u) ^ m = (convContCLM a b v) ^ m := by
    rw [hCu, hCv, h_pow_comm hcomm.symm m, h_pow_comm hI1_comm m, J_pow_eq_cont J hadd hm_pos hm,
      riemannLiouvilleContCLM_pow_eq a b hm_pos hm,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), h1]
  have hpow_l1 (w : C(Icc a b, ℝ)) (n : ℕ) (f : C(Icc a b, ℝ)) :
      contToL1 hab.le (((convContCLM a b w) ^ n) f) =
        ((intervalConvCLM 1 a b (contToL1 hab.le w)) ^ n) (contToL1 hab.le f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        contToL1_convContCLM hab.le, ih]
  have hk1 : contToL1 hab.le 1 = riemannLiouvilleKernelL1 a b zero_lt_one := by
    refine Lp.ext ?_
    filter_upwards [coeFn_contToL1 hab.le 1, coeFn_riemannLiouvilleKernelL1 a b zero_lt_one,
      ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht
    rw [ht1, contClamp_apply hab.le _ ht, ht2, riemannLiouvilleKernel_apply]; simp
  have h_pow_1 : intervalConvCLM 1 a b (intervalConvPow a b (contToL1 hab.le u) m)
        (riemannLiouvilleKernelL1 a b zero_lt_one) =
      intervalConvCLM 1 a b (intervalConvPow a b (contToL1 hab.le v) m)
        (riemannLiouvilleKernelL1 a b zero_lt_one) := by
    rw [← intervalConvCLM_comp_pow 1 a b _ hm, ← intervalConvCLM_comp_pow 1 a b _ hm,
      ← hk1, ← hpow_l1 u m 1, ← hpow_l1 v m 1, h_op_pow]
  rw [intervalConvCLM_one_comm, intervalConvCLM_one_comm _ (riemannLiouvilleKernelL1 _ _ _),
    intervalConvCLM_riemannLiouvilleKernelL1 1 a b zero_lt_one] at h_pow_1
  have hp_L1 : intervalConvPow a b (contToL1 hab.le u) m =
      intervalConvPow a b (contToL1 hab.le v) m :=
    injective_riemannLiouvilleLpCLM 1 a b zero_lt_one h_pow_1
  have h_not : ∀ δ ∈ Ioc 0 (b - a),
      ¬ ((contToL1 hab.le v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0) := by
    rw [hv_L1]; exact riemannLiouvilleKernelL1_not_ae_eq_zero_cont hm1_pos
  have huv_l1 := eq_or_eq_neg_of_intervalConvPow_eq hab hm h_not hp_L1
  have hneg_l1 : -contToL1 hab.le v = contToL1 hab.le (-v) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_neg (contToL1 hab.le v), coeFn_contToL1 hab.le v,
      coeFn_contToL1 hab.le (-v), ae_restrict_mem measurableSet_Icc] with t ht1 ht2 ht3 ht
    rw [ht1, Pi.neg_apply, ht2, ht3, contClamp_apply hab.le v ht, contClamp_apply hab.le (-v) ht]
    rfl
  rcases huv_l1 with heq | hneg
  · left
    have huv : u = v := contToL1_injective hab heq
    have hcomp : (riemannLiouvilleContCLM a b 1).comp (J (1 / (m : ℝ))) =
        (riemannLiouvilleContCLM a b 1).comp (riemannLiouvilleContCLM a b (1 / (m : ℝ))) := by
      rw [← hCu, huv, ← hCv]
    ext1 f
    exact injective_riemannLiouvilleContCLM hab zero_lt_one (congrArg (· f) hcomp)
  · right
    have huv : u = -v := contToL1_injective hab (hneg.trans hneg_l1)
    have hcomp : (riemannLiouvilleContCLM a b 1).comp (J (1 / (m : ℝ))) =
        (riemannLiouvilleContCLM a b 1).comp (-riemannLiouvilleContCLM a b (1 / (m : ℝ))) := by
      rw [← hCu, huv, map_neg, hCv, ContinuousLinearMap.comp_neg]
    ext1 f
    exact injective_riemannLiouvilleContCLM hab zero_lt_one (congrArg (· f) hcomp)

private lemma rat_pos_eq_cont {a b : ℝ} (hab : a < b)
    (J : ℝ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ))
    (h1 : J 1 = riemannLiouvilleContCLM a b 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    {q : ℚ} (hq : 0 < q) : J q = riemannLiouvilleContCLM a b q := by
  let num : ℕ := q.num.natAbs
  let den : ℕ := q.den
  have hnum : 1 ≤ num := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hden : 1 ≤ den := q.pos
  have hq_eq : (q : ℝ) = ((num : ℝ) / (den : ℝ)) := by
    have hnum_z : (num : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
    have hnum_eq : (num : ℝ) = (q.num : ℝ) := by exact_mod_cast hnum_z
    rw [hnum_eq, ← Rat.cast_def]
  have hhalf : (q : ℝ) / 2 = (num : ℝ) * (1 / ((2 * den : ℕ) : ℝ)) := by
    rw [hq_eq]; push_cast; ring
  have h2den : 1 ≤ 2 * den := by omega
  have hunit_pos : (0 : ℝ) < 1 / ((2 * den : ℕ) : ℝ) := by positivity
  have hpm := unit_fraction_pm_cont hab J h1 hadd h2den
  have h_half_pm : J ((q : ℝ) / 2) = riemannLiouvilleContCLM a b ((q : ℝ) / 2) ∨
      J ((q : ℝ) / 2) = -riemannLiouvilleContCLM a b ((q : ℝ) / 2) := by
    rw [hhalf, ← J_pow_eq_cont J hadd hunit_pos hnum,
      ← riemannLiouvilleContCLM_pow_eq a b hunit_pos hnum]
    rcases hpm with hpos | hneg
    · exact Or.inl (by rw [hpos])
    · rw [hneg, neg_pow]
      rcases neg_one_pow_eq_or (C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ)) num with hone | hmone
      · exact Or.inl (by rw [hone, one_mul])
      · exact Or.inr (by rw [hmone, neg_one_mul])
  have hq2 : (0 : ℝ) < (q : ℝ) / 2 := half_pos (Rat.cast_pos.mpr hq)
  rw [← add_halves (q : ℝ), ← hadd hq2 hq2, riemannLiouvilleContCLM_add a b hq2 hq2]
  rcases h_half_pm with hpos | hneg
  · rw [hpos]
  · rw [hneg]; ext1 f; simp

private lemma cartwright_mcmullen_unique_cont_eq {a b : ℝ} (hab : a = b)
    (J : ℝ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ))
    (h1 : J 1 = riemannLiouvilleContCLM a b 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    (hcont : ContinuousOn J (Ioi 0)) {α : ℝ} (hα : 0 < α) :
    J α = riemannLiouvilleContCLM a b α := by
  subst hab
  have ha : a ∈ Icc a a := ⟨le_rfl, le_rfl⟩
  have h_eq (f : C(Icc a a, ℝ)) : f = (f ⟨a, ha⟩) • (1 : C(Icc a a, ℝ)) := by
    ext ⟨t, ht⟩; simp [le_antisymm ht.2 ht.1]
  have h_op (T : C(Icc a a, ℝ) →L[ℝ] C(Icc a a, ℝ)) (f : C(Icc a a, ℝ)) :
      T f = (f ⟨a, ha⟩) • T 1 := by
    conv_lhs => rw [h_eq f]
    exact map_smul T _ 1
  let s : ℝ → ℝ := fun γ ↦ (J γ 1) ⟨a, ha⟩
  have hs1 : s 1 = 0 := by
    dsimp [s]
    rw [h1, riemannLiouvilleContCLM_apply le_rfl zero_lt_one, riemannLiouvilleIntegral_same]
  have hs_add : ∀ {γ δ : ℝ}, 0 < γ → 0 < δ → s (γ + δ) = s γ * s δ := fun {γ δ} hγ hδ ↦ by
    dsimp [s]; rw [← hadd hγ hδ, ContinuousLinearMap.comp_apply, h_op (J γ) (J δ 1),
      ContinuousMap.smul_apply, smul_eq_mul, mul_comm]
  have hs_pow {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) : s γ ^ n = s ((n : ℝ) * γ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction k with
    | zero => simp [pow_one]
    | succ k ih =>
      rw [pow_succ', ih (Nat.succ_pos k), ← hs_add hγ (by positivity)]
      congr 1; push_cast; ring
  have hs_rat {q : ℚ} (hq : 0 < q) : s q = 0 := by
    let num : ℕ := q.num.natAbs
    let den : ℕ := q.den
    have hnum : 1 ≤ num := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
    have hden : 1 ≤ den := q.pos
    have hq_eq : (q : ℝ) = (num : ℝ) * (1 / (den : ℝ)) := by
      have hnum_z : (num : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
      have hnum_eq : (num : ℝ) = (q.num : ℝ) := by exact_mod_cast hnum_z
      rw [hnum_eq, ← mul_div_assoc, mul_one, ← Rat.cast_def]
    have hunit_zero : s (1 / (den : ℝ)) ^ den = 0 := by
      rw [hs_pow (by positivity) hden, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), hs1]
    have hunit : s (1 / (den : ℝ)) = 0 := (pow_eq_zero_iff (by omega)).mp hunit_zero
    rw [hq_eq, ← hs_pow (by positivity) hnum, hunit, zero_pow (by omega)]
  have hs_cont : ContinuousOn s (Ioi 0) :=
    ((ContinuousMap.evalCLM ℝ (⟨a, ha⟩ : Icc a a)).continuous.comp
      (ContinuousLinearMap.apply ℝ C(Icc a a, ℝ) 1).continuous).continuousOn.comp
        hcont (mapsTo_univ _ _)
  choose q hq using fun n : ℕ ↦
    exists_rat_btwn (show max (α / 2) (α - 1 / ((n : ℝ) + 1)) < α from
      max_lt (half_lt_self hα) (sub_lt_self α (by positivity)))
  have hq_pos : ∀ n : ℕ, 0 < (q n : ℝ) := fun n ↦
    lt_trans (lt_of_lt_of_le (half_pos hα) (le_max_left _ _)) (hq n).1
  have hq_tendsto : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 α) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (lt_of_le_of_lt (le_max_right _ _) (hq n).1).le) (fun n ↦ (hq n).2.le)
    have h0 : Tendsto (fun n : ℕ ↦ α - 1 / ((n : ℝ) + 1)) atTop (𝓝 (α - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h0
  have hq_within : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Ioi 0] α) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tendsto
      (.of_forall fun n ↦ hq_pos n)
  have hsα : s α = 0 := by
    have hT : Tendsto (fun n : ℕ ↦ s (q n)) atTop (𝓝 (s α)) :=
      (hs_cont α hα).tendsto.comp hq_within
    have heq : (fun n : ℕ ↦ s (q n)) = fun _ ↦ 0 :=
      funext fun n ↦ hs_rat (Rat.cast_pos.mp (hq_pos n))
    exact tendsto_nhds_unique (heq ▸ hT) tendsto_const_nhds
  ext1 f; ext ⟨t, ht⟩
  have hJ1_zero : J α 1 = 0 := by
    rw [h_eq (J α 1), show (J α 1) ⟨a, ha⟩ = s α from rfl, hsα, zero_smul]
  have hta : t = a := le_antisymm ht.2 ht.1
  rw [h_op (J α) f, hJ1_zero, smul_zero, riemannLiouvilleContCLM_apply le_rfl hα]
  dsimp only [ContinuousMap.zero_apply]
  rw [hta, riemannLiouvilleIntegral_same]

/-- **Cartwright–McMullen Theorem ($C([a, b])$ version)**:
for all $a, b \in \mathbb{R}$, any family $J : \mathbb{R} \to \mathcal{B}(C([a, b]))$ satisfying
$J(1) = I_{a^+}^1$, the Index Law $J(\alpha) \circ J(\beta) = J(\alpha + \beta)$ for
$\alpha, \beta > 0$, and operator-norm continuity on $(0, \infty)$ satisfies
$J(\alpha) = I_{a^+}^\alpha$ for every $\alpha > 0$. -/
theorem cartwright_mcmullen_unique_cont (a b : ℝ)
    (J : ℝ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ))
    (h1 : J 1 = riemannLiouvilleContCLM a b 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    (hcont : ContinuousOn J (Ioi 0)) :
    ∀ {α : ℝ}, 0 < α → J α = riemannLiouvilleContCLM a b α := by
  intro α hα
  rcases lt_trichotomy a b with hab | rfl | hba
  · choose q hq using fun n : ℕ ↦
      exists_rat_btwn (show max (α / 2) (α - 1 / ((n : ℝ) + 1)) < α from
        max_lt (half_lt_self hα) (sub_lt_self α (by positivity)))
    have hq_pos : ∀ n : ℕ, 0 < (q n : ℝ) := fun n ↦
      lt_trans (lt_of_lt_of_le (half_pos hα) (le_max_left _ _)) (hq n).1
    have hq_tendsto : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 α) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ (lt_of_le_of_lt (le_max_right _ _) (hq n).1).le) (fun n ↦ (hq n).2.le)
      have h0 : Tendsto (fun n : ℕ ↦ α - 1 / ((n : ℝ) + 1)) atTop (𝓝 (α - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0
    have hq_within : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Ioi 0] α) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tendsto
        (.of_forall fun n ↦ hq_pos n)
    have hTJ : Tendsto (fun n : ℕ ↦ J (q n)) atTop (𝓝 (J α)) :=
      (hcont α hα).tendsto.comp hq_within
    have hTI : Tendsto (fun n : ℕ ↦ riemannLiouvilleContCLM a b (q n)) atTop
        (𝓝 (riemannLiouvilleContCLM a b α)) :=
      ((continuousOn_riemannLiouvilleContCLM a b α hα).tendsto).comp hq_within
    have heq : (fun n : ℕ ↦ J (q n)) = fun n : ℕ ↦ riemannLiouvilleContCLM a b (q n) :=
      funext fun n ↦ rat_pos_eq_cont hab J h1 hadd (Rat.cast_pos.mp (hq_pos n))
    exact tendsto_nhds_unique (heq ▸ hTJ) hTI
  · exact cartwright_mcmullen_unique_cont_eq rfl J h1 hadd hcont hα
  · ext1 f; ext ⟨t, ht⟩
    exact absurd (ht.1.trans ht.2) hba.not_ge

/-- Existence-and-uniqueness formulation of the Cartwright–McMullen theorem on $C([a, b])$ over
$\mathbb{R}^+ = (0, \infty)$. -/
theorem existsUnique_cartwright_mcmullen_cont (a b : ℝ) :
    ∃! J : Ioi (0 : ℝ) → (C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ)),
      J ⟨1, zero_lt_one⟩ = riemannLiouvilleContCLM a b 1 ∧
        (∀ α β : Ioi (0 : ℝ), (J α).comp (J β) = J ⟨α.1 + β.1, add_pos α.2 β.2⟩) ∧
        Continuous J := by
  refine ⟨fun α ↦ riemannLiouvilleContCLM a b α.1,
    ⟨rfl, fun α β ↦ (riemannLiouvilleContCLM_add a b α.2 β.2).symm,
      continuous_riemannLiouvilleContCLM a b⟩, fun J ⟨hJ1, hJadd, hJcont⟩ ↦ ?_⟩
  classical
  let J_ext : ℝ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
    fun α ↦ if h : 0 < α then J ⟨α, h⟩ else 0
  have h1' : J_ext 1 = riemannLiouvilleContCLM a b 1 := by
    dsimp [J_ext]; split_ifs with h
    · exact hJ1
    · exact False.elim (h zero_lt_one)
  have hadd' : ∀ {α β : ℝ}, 0 < α → 0 < β → (J_ext α).comp (J_ext β) = J_ext (α + β) :=
    fun {α β} hα hβ ↦ by
      dsimp [J_ext]; split_ifs <;> first | exact hJadd ⟨α, hα⟩ ⟨β, hβ⟩ | linarith
  have hcont' : ContinuousOn J_ext (Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr <| by
      have hdom : (Ioi (0 : ℝ)).domRestrict J_ext = J := funext fun x ↦ by
        dsimp [Set.domRestrict, J_ext]
        split_ifs with h
        · rfl
        · exact False.elim (h x.2)
      rw [hdom]
      exact hJcont
  ext1 ⟨α, hα⟩
  have hres := cartwright_mcmullen_unique_cont a b J_ext h1' (fun {α β} ↦ hadd') hcont' hα
  dsimp [J_ext] at hres
  split_ifs at hres with h
  · exact hres
  · exact False.elim (h hα)

end CartwrightMcMullenCont

/-! ### Stieltjes Pullback Isometry and Stieltjes Cartwright–McMullen on $C([a, b])$ -/

section ContinuousStieltjes

/-- Pullback continuous linear equivalence $R_h : C([h(a), h(b)]) \simeq_L C([a, b])$ given by
$R_h(f)(t) = f(h(t))$ for $h \in C^1([a, b])$ with $h' > 0$ on $[a, b]$ ($a < b$). -/
noncomputable def stieltjesPullbackContCLE {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    C(Icc (h a) (h b), ℝ) ≃L[ℝ] C(Icc a b, ℝ) :=
  let toCLM : C(Icc (h a) (h b), ℝ) →L[ℝ] C(Icc a b, ℝ) :=
    LinearMap.mkContinuous
      { toFun f :=
          ⟨fun t ↦ f ⟨h t.1, image_Icc_of_contDiffOn_derivWithin_pos hab hh hh' ▸ ⟨t.1, t.2, rfl⟩⟩,
            f.continuous.comp (Continuous.subtype_mk hh.continuousOn.domRestrict _)⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      1 fun f ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun _ ↦ f.norm_coe_le_norm _
  let invCLM : C(Icc a b, ℝ) →L[ℝ] C(Icc (h a) (h b), ℝ) :=
    LinearMap.mkContinuous
      { toFun g :=
          ⟨fun u ↦ g ⟨smoothStieltjesInv h a b u.1, mapsTo_smoothStieltjesInv hab hh hh' u.2⟩,
            g.continuous.comp (Continuous.subtype_mk
              ((continuous_smoothStieltjesInv hab hh hh').continuousOn.domRestrict) _)⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      1 fun g ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun _ ↦ g.norm_coe_le_norm _
  { toLinearMap := toCLM.toLinearMap, invFun := invCLM
    left_inv := fun f ↦ by ext ⟨u, hu⟩; simp [toCLM, invCLM, apply_smoothStieltjesInv hab hh hh' hu]
    right_inv := fun g ↦ by
      ext ⟨t, ht⟩; simp [toCLM, invCLM, smoothStieltjesInv_apply_self hab hh hh' ht]
    continuous_toFun := toCLM.continuous, continuous_invFun := invCLM.continuous }

/-- Pointwise evaluation of `stieltjesPullbackContCLE` on $[a, b]$. -/
theorem stieltjesPullbackContCLE_apply {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (f : C(Icc (h a) (h b), ℝ)) (t : Icc a b) :
    stieltjesPullbackContCLE hab hh hh' f t =
      f ⟨h t.1, image_Icc_of_contDiffOn_derivWithin_pos hab hh hh' ▸ ⟨t.1, t.2, rfl⟩⟩ := by
  rw [stieltjesPullbackContCLE]; rfl

/-- Pointwise evaluation of `(stieltjesPullbackContCLE hab hh hh').symm` on $[h(a), h(b)]$. -/
theorem stieltjesPullbackContCLE_symm_apply {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (g : C(Icc a b, ℝ)) (u : Icc (h a) (h b)) :
    (stieltjesPullbackContCLE hab hh hh').symm g u =
      g ⟨smoothStieltjesInv h a b u.1, mapsTo_smoothStieltjesInv hab hh hh' u.2⟩ := by
  rw [stieltjesPullbackContCLE]; rfl

/-- `stieltjesPullbackContCLE` is an exact sup-norm isometry: $\|R_h f\|_\infty = \|f\|_\infty$. -/
theorem norm_stieltjesPullbackContCLE_apply {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (f : C(Icc (h a) (h b), ℝ)) :
    ‖stieltjesPullbackContCLE hab hh hh' f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t ↦
      (stieltjesPullbackContCLE_apply hab hh hh' f t).symm ▸ f.norm_coe_le_norm _
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ⟨u, hu⟩ ↦ ?_
    have hinv := mapsTo_smoothStieltjesInv hab hh hh' hu
    have hval := stieltjesPullbackContCLE_apply hab hh hh' f ⟨smoothStieltjesInv h a b u, hinv⟩
    simp only [apply_smoothStieltjesInv hab hh hh' hu] at hval
    rw [← hval]
    exact (stieltjesPullbackContCLE hab hh hh' f).norm_coe_le_norm _

/-- Smooth Stieltjes Riemann–Liouville fractional integral operator
$I_{h, a^+}^\alpha \in \mathcal{B}(C([a, b]))$ ($a < b$, $h \in C^1([a, b])$, $h' > 0$). -/
noncomputable def stieltjesRiemannLiouvilleContCLM {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) (α : ℝ) :
    C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) := by
  classical
  exact if _ : 0 < α then
    let R := stieltjesPullbackContCLE hab hh hh'
    R.toContinuousLinearMap.comp
      ((riemannLiouvilleContCLM (h a) (h b) α).comp R.symm.toContinuousLinearMap)
  else 0

/-- Conjugation formula $I_{h, a^+}^\alpha = R_h \circ I_{h(a)^+}^\alpha \circ R_h^{-1}$ on
$\mathcal{B}(C([a, b]))$ for $\alpha > 0$. -/
theorem stieltjesRiemannLiouvilleContCLM_eq_conj {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    {α : ℝ} (hα : 0 < α) :
    stieltjesRiemannLiouvilleContCLM hab hh hh' α =
      (stieltjesPullbackContCLE hab hh hh').toContinuousLinearMap.comp
        ((riemannLiouvilleContCLM (h a) (h b) α).comp
          (stieltjesPullbackContCLE hab hh hh').symm.toContinuousLinearMap) := by
  classical simp only [stieltjesRiemannLiouvilleContCLM, hα, ↓reduceDIte]

/-- Pointwise integral representation of `stieltjesRiemannLiouvilleContCLM` on $[a, b]$ for
$\alpha > 0$. -/
theorem stieltjesRiemannLiouvilleContCLM_apply {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    {α : ℝ} (hα : 0 < α) (f : C(Icc a b, ℝ)) (t : Icc a b) :
    stieltjesRiemannLiouvilleContCLM hab hh hh' α f t =
      stieltjesRiemannLiouvilleIntegral h α a b (contClamp hab.le f) t.1 := by
  rw [stieltjesRiemannLiouvilleContCLM_eq_conj hab hh hh' hα, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    stieltjesPullbackContCLE_apply hab hh hh']
  have hab' := (lt_of_contDiffOn_derivWithin_pos hab hh hh').le
  rw [riemannLiouvilleContCLM_apply hab' hα,
    stieltjesRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp hab hh hh' α _ t.2]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs_Icc : s ∈ Icc (h a) (h b) := by
    have hht : h t.1 ∈ Icc (h a) (h b) :=
      image_Icc_of_contDiffOn_derivWithin_pos hab hh hh' ▸ ⟨t.1, t.2, rfl⟩
    exact ⟨hs.1.le, hs.2.le.trans hht.2⟩
  rw [contClamp_apply hab' _ hs_Icc, ContinuousLinearEquiv.coe_coe,
    stieltjesPullbackContCLE_symm_apply hab hh hh', Function.comp_apply,
    contClamp_apply hab.le f (mapsTo_smoothStieltjesInv hab hh hh' hs_Icc)]

/-- At order $\alpha = 1$, `stieltjesRiemannLiouvilleContCLM` evaluates to the smooth Stieltjes
integral $\int_a^t f(s) h'(s)\,\mathrm{d}s$ and coincides with the canonical Lebesgue–Stieltjes
integral $\int_{(a, t]} f(s)\,\mathrm{d}H(s)$ for any `H : StieltjesFunction ℝ` agreeing with $h$
on $[a, b]$. -/
theorem stieltjesRiemannLiouvilleContCLM_one_apply {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (H : StieltjesFunction ℝ) (hH : EqOn H h (Icc a b)) (f : C(Icc a b, ℝ)) (t : Icc a b) :
    stieltjesRiemannLiouvilleContCLM hab hh hh' 1 f t =
        (∫ s in a..t.1, contClamp hab.le f s * derivWithin h (Icc a b) s) ∧
      stieltjesRiemannLiouvilleContCLM hab hh hh' 1 f t =
        ∫ s in Ioc a t.1, contClamp hab.le f s ∂H.measure := by
  rw [stieltjesRiemannLiouvilleContCLM_apply hab hh hh' zero_lt_one]
  exact ⟨stieltjesRiemannLiouvilleIntegral_one h a b _ t.2.1,
    stieltjesRiemannLiouvilleIntegral_one_eq_stieltjesMeasure hab hh hh' H hH _ t.2⟩

/-- Stieltjes semigroup Index Law on $C([a, b])$. -/
theorem stieltjesRiemannLiouvilleContCLM_add {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    stieltjesRiemannLiouvilleContCLM hab hh hh' (α + β) =
      (stieltjesRiemannLiouvilleContCLM hab hh hh' α).comp
        (stieltjesRiemannLiouvilleContCLM hab hh hh' β) := by
  rw [stieltjesRiemannLiouvilleContCLM_eq_conj hab hh hh' (add_pos hα hβ),
    stieltjesRiemannLiouvilleContCLM_eq_conj hab hh hh' hα,
    stieltjesRiemannLiouvilleContCLM_eq_conj hab hh hh' hβ,
    riemannLiouvilleContCLM_add (h a) (h b) hα hβ]
  ext1 f; simp

/-- Operator-norm continuity of $\alpha \mapsto I_{h, a^+}^\alpha$ on $(0, \infty)$ into
$\mathcal{B}(C([a, b]))$. -/
theorem continuous_stieltjesRiemannLiouvilleContCLM {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    Continuous (fun α : Ioi (0 : ℝ) ↦ stieltjesRiemannLiouvilleContCLM hab hh hh' α.1) := by
  let R := stieltjesPullbackContCLE hab hh hh'
  have heq : (fun α : Ioi (0 : ℝ) ↦ stieltjesRiemannLiouvilleContCLM hab hh hh' α.1) =
      fun α : Ioi (0 : ℝ) ↦ compProdLeft R.toContinuousLinearMap
        (compProdRight R.symm.toContinuousLinearMap (riemannLiouvilleContCLM (h a) (h b) α.1)) :=
    funext fun α ↦ by
      rw [compProdLeft_apply, compProdRight_apply]
      exact stieltjesRiemannLiouvilleContCLM_eq_conj hab hh hh' α.2
  rw [heq]
  exact ((continuous_compProdLeft R.toContinuousLinearMap).comp
    (continuous_compProdRight R.symm.toContinuousLinearMap)).comp
      (continuous_riemannLiouvilleContCLM (h a) (h b))

/-- Continuity of `stieltjesRiemannLiouvilleContCLM hab hh hh'` on $(0, \infty)$ in operator
norm. -/
theorem continuousOn_stieltjesRiemannLiouvilleContCLM {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    ContinuousOn (stieltjesRiemannLiouvilleContCLM hab hh hh') (Ioi 0) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_stieltjesRiemannLiouvilleContCLM hab hh hh')

/-- Injectivity of $I_{h, a^+}^\alpha$ on $C([a, b])$ for $\alpha > 0$. -/
theorem injective_stieltjesRiemannLiouvilleContCLM {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    {α : ℝ} (hα : 0 < α) :
    Function.Injective (stieltjesRiemannLiouvilleContCLM hab hh hh' α) := by
  rw [stieltjesRiemannLiouvilleContCLM_eq_conj hab hh hh' hα]
  let R := stieltjesPullbackContCLE hab hh hh'
  exact R.injective.comp
    ((injective_riemannLiouvilleContCLM (lt_of_contDiffOn_derivWithin_pos hab hh hh') hα).comp
      R.symm.injective)

/-- **Smooth Stieltjes Cartwright–McMullen Theorem ($C([a, b])$ version)**: if
$J : \mathbb{R} \to \mathcal{B}(C([a, b]))$ satisfies $J(1) = I_{h, a^+}^1$, the Index Law
$J(\alpha) \circ J(\beta) = J(\alpha + \beta)$ for $\alpha, \beta > 0$, and operator-norm
continuity on $(0, \infty)$, then $J(\alpha) = I_{h, a^+}^\alpha$ for every $\alpha > 0$. -/
theorem stieltjes_cartwright_mcmullen_unique_cont {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (J : ℝ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ))
    (h1 : J 1 = stieltjesRiemannLiouvilleContCLM hab hh hh' 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    (hcont : ContinuousOn J (Ioi 0)) :
    ∀ {α : ℝ}, 0 < α → J α = stieltjesRiemannLiouvilleContCLM hab hh hh' α := by
  let R := stieltjesPullbackContCLE hab hh hh'
  let K : ℝ → C(Icc (h a) (h b), ℝ) →L[ℝ] C(Icc (h a) (h b), ℝ) :=
    fun α ↦ R.symm.toContinuousLinearMap.comp ((J α).comp R.toContinuousLinearMap)
  have hK1 : K 1 = riemannLiouvilleContCLM (h a) (h b) 1 := by
    dsimp only [K]
    rw [h1, stieltjesRiemannLiouvilleContCLM_eq_conj hab hh hh' zero_lt_one]
    ext1 f; simp [R]
  have hKadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (K α).comp (K β) = K (α + β) := by
    intro α β hα hβ
    dsimp only [K]
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [R.apply_symm_apply, ← ContinuousLinearMap.comp_apply, hadd hα hβ]
  have hKcont : ContinuousOn K (Ioi 0) := by
    have hEq : K = fun α ↦ compProdLeft R.symm.toContinuousLinearMap
        (compProdRight R.toContinuousLinearMap (J α)) := by
      ext1 α; dsimp only [K]; simp
    rw [hEq]
    exact ((continuous_compProdLeft R.symm.toContinuousLinearMap).comp
      (continuous_compProdRight R.toContinuousLinearMap)).continuousOn.comp hcont
        (mapsTo_univ _ _)
  intro α hα
  have hK_eq := cartwright_mcmullen_unique_cont (h a) (h b) K hK1 (fun {α β} ↦ hKadd) hKcont hα
  rw [stieltjesRiemannLiouvilleContCLM_eq_conj hab hh hh' hα, ← hK_eq]
  dsimp only [K]; ext1 f; simp [R]

/-- Existence-and-uniqueness formulation of the smooth Stieltjes Cartwright–McMullen theorem on
$C([a, b])$ over $\mathbb{R}^+ = (0, \infty)$. -/
theorem existsUnique_stieltjes_cartwright_mcmullen_cont {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    ∃! J : Ioi (0 : ℝ) → (C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ)),
      J ⟨1, zero_lt_one⟩ = stieltjesRiemannLiouvilleContCLM hab hh hh' 1 ∧
        (∀ α β : Ioi (0 : ℝ), (J α).comp (J β) = J ⟨α.1 + β.1, add_pos α.2 β.2⟩) ∧
        Continuous J := by
  refine ⟨fun α ↦ stieltjesRiemannLiouvilleContCLM hab hh hh' α.1,
    ⟨rfl, fun α β ↦ (stieltjesRiemannLiouvilleContCLM_add hab hh hh' α.2 β.2).symm,
      continuous_stieltjesRiemannLiouvilleContCLM hab hh hh'⟩, fun J ⟨hJ1, hJadd, hJcont⟩ ↦ ?_⟩
  classical
  let J_ext : ℝ → C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
    fun α ↦ if h : 0 < α then J ⟨α, h⟩ else 0
  have h1' : J_ext 1 = stieltjesRiemannLiouvilleContCLM hab hh hh' 1 := by
    dsimp [J_ext]; split_ifs with h
    · exact hJ1
    · exact False.elim (h zero_lt_one)
  have hadd' : ∀ {α β : ℝ}, 0 < α → 0 < β → (J_ext α).comp (J_ext β) = J_ext (α + β) :=
    fun {α β} hα hβ ↦ by
      dsimp [J_ext]; split_ifs <;> first | exact hJadd ⟨α, hα⟩ ⟨β, hβ⟩ | linarith
  have hcont' : ContinuousOn J_ext (Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr <| by
      have hdom : (Ioi (0 : ℝ)).domRestrict J_ext = J := funext fun x ↦ by
        dsimp [Set.domRestrict, J_ext]
        split_ifs with h
        · rfl
        · exact False.elim (h x.2)
      rw [hdom]
      exact hJcont
  ext1 ⟨α, hα⟩
  have hres := stieltjes_cartwright_mcmullen_unique_cont hab hh hh' J_ext h1'
    (fun {α β} ↦ hadd') hcont' hα
  dsimp [J_ext] at hres
  split_ifs at hres with h
  · exact hres
  · exact False.elim (h hα)

/-- Joint non-vacuity witness for the continuous smooth Stieltjes Cartwright–McMullen theorem on
$C([0, 1])$ with $h = \exp$: the family $I_{\exp, 0^+}^\alpha$ jointly satisfies all three
hypotheses and maps $1 \in C([0, 1])$ at $t = 1$ to $\mathrm{e} - 1 > 0$. -/
theorem exists_witness_stieltjes_cartwright_mcmullen_cont_exp :
    ∃ (hh : ContDiffOn ℝ 1 Real.exp (Icc (0 : ℝ) 1))
      (hh' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin Real.exp (Icc 0 1) t),
      let J := stieltjesRiemannLiouvilleContCLM (zero_lt_one' ℝ) hh hh'
      J 1 = stieltjesRiemannLiouvilleContCLM (zero_lt_one' ℝ) hh hh' 1 ∧
        (∀ α β : ℝ, 0 < α → 0 < β → (J α).comp (J β) = J (α + β)) ∧
        ContinuousOn J (Ioi 0) ∧
        J 1 1 ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = Real.exp 1 - 1 := by
  obtain ⟨hh, hh', hval⟩ := stieltjesRiemannLiouvilleIntegral_exp_one_const 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨hh, hh', rfl,
    fun α β hα hβ ↦ (stieltjesRiemannLiouvilleContCLM_add (zero_lt_one' ℝ) hh hh' hα hβ).symm,
    continuousOn_stieltjesRiemannLiouvilleContCLM (zero_lt_one' ℝ) hh hh', ?_⟩
  rw [stieltjesRiemannLiouvilleContCLM_apply (zero_lt_one' ℝ) hh hh' zero_lt_one 1
    ⟨1, ⟨zero_le_one, le_rfl⟩⟩]
  have hcongr : stieltjesRiemannLiouvilleIntegral Real.exp 1 0 1
      (contClamp (zero_le_one' ℝ) (1 : C(Icc (0 : ℝ) 1, ℝ))) 1 =
      stieltjesRiemannLiouvilleIntegral Real.exp 1 0 1 (fun _ ↦ 1) 1 :=
    stieltjesRiemannLiouvilleIntegral_congr_ae
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        contClamp_apply (zero_le_one' ℝ) 1 hs) ⟨zero_le_one, le_rfl⟩
  rw [hcongr, hval, one_mul]

end ContinuousStieltjes

end Papers.arxiv_2309_07148
