module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Afraz, Ramatollah Lashkaripour,
   Mojtaba Bakherad, "Further norm and numerical radius inequalities for sum of Hilbert space
   operators", arXiv:2301.10029, https://arxiv.org/abs/2301.10029. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10029.NormInequalities

/-!
# Numerical Radius Inequalities for Hilbert-Space Operators

Formalization of Section 3 of Afraz, Lashkaripour, and Bakherad (`arXiv:2301.10029`): lower bounds
on the numerical radius of operator differences `w(S - T)` (with normal and positive operator-norm
specializations), functional-calculus upper bounds on `w(S)`, and a Cartesian-part upper bound
involving `‖ℜ S‖`, `‖ℑ S‖`, and `‖|ℜ S|^(1/2) ∘L |ℑ S|^(1/2)‖`.

## Main declarations

* `Papers.«arxiv-2301.10029».numericalRadius_sub_ge_max_numericalRadius_sub_max_norm_rpow`:
  lower bound on `(S - T).numericalRadius` via `2 × 2` diagonal block dilations and the general
  sum norm inequality.
* `Papers.«arxiv-2301.10029».norm_sub_ge_max_norm_sub_rpow_of_isStarNormal`,
  `Papers.«arxiv-2301.10029».norm_sub_ge_max_norm_sub_sqrt_of_nonneg`: normal and positive
  operator-difference lower bounds.
* `Papers.«arxiv-2301.10029».numericalRadius_le_half_norm_add_quarter_max`,
  `Papers.«arxiv-2301.10029».numericalRadius_le_half_norm_add_quarter_norm`: functional-calculus
  upper bounds on `S.numericalRadius`.
* `Papers.«arxiv-2301.10029».numericalRadius_le_max_realPart_imaginaryPart_add_half_rpow`:
  Cartesian upper bound
  `S.numericalRadius ≤ max ‖ℜ S‖ ‖ℑ S‖ + (1 / 2) * ‖|ℜ S|^(1/2) ∘L |ℑ S|^(1/2)‖`.
* `Papers.«arxiv-2301.10029».exists_numericalRadius_finTwo_witnesses`: concrete non-vacuity and
  saturation witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

* Section 3 of `arXiv:2301.10029`:
  - Theorem 3.1 (first `\label{the3}`):
    `numericalRadius_sub_ge_max_numericalRadius_sub_max_norm_rpow`.
  - Remark 3.2: `norm_sub_ge_max_norm_sub_rpow_of_isStarNormal`,
    `norm_sub_ge_max_norm_sub_sqrt_of_nonneg`.
  - Theorem 3.3 (second `\label{the3}`): `numericalRadius_le_half_norm_add_quarter_max`,
    `numericalRadius_le_half_norm_add_quarter_norm`.
  - Theorem 3.4 (third `\label{the3}`):
    `numericalRadius_le_max_realPart_imaginaryPart_add_half_rpow`.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2301_10029

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma numericalRadius_two_smul_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →L[ℂ] E) :
    ((2 : ℝ) • A).numericalRadius = 2 * A.numericalRadius := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff
      (mul_nonneg zero_le_two A.numericalRadius_nonneg)]
    intro x hx
    rw [smul_apply, ← Complex.coe_smul, inner_smul_right, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left
      (by simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x) zero_le_two
  · rw [show 2 * A.numericalRadius ≤ ((2 : ℝ) • A).numericalRadius ↔
        A.numericalRadius ≤ (1 / 2 : ℝ) * ((2 : ℝ) • A).numericalRadius by
      constructor <;> intro h <;> linarith]
    rw [ContinuousLinearMap.numericalRadius_le_iff
      (mul_nonneg (by norm_num) ((2 • A).numericalRadius_nonneg))]
    intro x hx
    have h1 := ((2 : ℝ) • A).norm_inner_apply_self_le_numericalRadius x
    rw [smul_apply, ← Complex.coe_smul, inner_smul_right, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg zero_le_two, hx, one_pow, mul_one] at h1
    linarith

private lemma numericalRadius_neg_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →L[ℂ] E) :
    (-A).numericalRadius = A.numericalRadius := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff A.numericalRadius_nonneg]
    intro x hx
    rw [neg_apply, inner_neg_right, norm_neg]
    simpa [hx] using A.norm_inner_apply_self_le_numericalRadius x
  · rw [ContinuousLinearMap.numericalRadius_le_iff (-A).numericalRadius_nonneg]
    intro x hx
    have h1 := (-A).norm_inner_apply_self_le_numericalRadius x
    rw [neg_apply, inner_neg_right, norm_neg, hx, one_pow, mul_one] at h1
    exact h1

private lemma modulus_smul_unit {S : H →L[ℂ] H} {c : ℂ} (hc : ‖c‖ = 1) :
    (c • S).modulus = S.modulus := by
  refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨S.isPositive_modulus, ?_⟩).symm
  rw [ContinuousLinearMap.modulus_comp_modulus]
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    smul_apply, LinearIsometryEquiv.map_smulₛₗ,
    smul_apply, map_smul, smul_smul, hcc, one_smul]

private lemma modulus_adjoint_smul_unit {S : H →L[ℂ] H} {c : ℂ} (hc : ‖c‖ = 1) :
    ((c • S)†).modulus = (S†).modulus := by
  refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨(S†).isPositive_modulus, ?_⟩).symm
  rw [ContinuousLinearMap.modulus_comp_modulus, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_adjoint]
  have hcc : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.map_smulₛₗ, smul_apply,
    smul_apply, map_smul, smul_smul, hcc, one_smul]

private lemma norm_inner_le_re_inner_modulus_of_isSelfAdjoint {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (x : H) :
    ‖⟪x, A x⟫_ℂ‖ ≤ RCLike.re ⟪x, A.modulus x⟫_ℂ := by
  have hk := ContinuousLinearMap.norm_inner_le_norm_rpow_modulus_mul A
    (t := (1 / 2 : ℝ)) (by norm_num) x x
  rw [hA.adjoint_eq,
    show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
    ← sq, ContinuousLinearMap.norm_rpow_apply_sq A.modulus_nonneg (by norm_num) x,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, CFC.rpow_one A.modulus A.modulus_nonneg,
    ← RCLike.conj_re, inner_conj_symm] at hk
  rwa [norm_inner_symm] at hk

private lemma sqrt_sq_add_sq_le_add_half_of_bounds {u v m c : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hum : u ≤ m) (hvm : v ≤ m)
    (hc0 : 0 ≤ c) (hcm : c ≤ m) (hsum : u + v ≤ m + c) :
    √(u ^ 2 + v ^ 2) ≤ m + (1 / 2 : ℝ) * c := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (hu0.trans hum) (mul_nonneg (by norm_num) hc0), ?_⟩
  rcases le_or_gt (u + v) m with hle | hgt
  · have hprod : 0 ≤ u * v := mul_nonneg hu0 hv0
    have h1 : u ^ 2 + v ^ 2 ≤ m ^ 2 := by nlinarith
    nlinarith
  · have hrect : 0 ≤ (m - u) * (m - v) := mul_nonneg (sub_nonneg.mpr hum) (sub_nonneg.mpr hvm)
    have hquad : u ^ 2 + v ^ 2 ≤ m ^ 2 + (u + v - m) ^ 2 := by
      have hid : m ^ 2 + (u + v - m) ^ 2 - (u ^ 2 + v ^ 2) = 2 * ((m - u) * (m - v)) := by ring
      linarith
    have hdiff_le : (u + v - m) ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hmc : c ^ 2 ≤ m * c := by nlinarith
    have hrhs : m ^ 2 + c ^ 2 ≤ (m + (1 / 2 : ℝ) * c) ^ 2 := by
      nlinarith [sq_nonneg c]
    linarith

end Helpers

section NumericalRadiusInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lower bound on `(S - T).numericalRadius` for arbitrary bounded operators `S, T : H →L[ℂ] H`
and `r, s ∈ [0, 1]`. -/
theorem numericalRadius_sub_ge_max_numericalRadius_sub_max_norm_rpow (S T : H →L[ℂ] H)
    {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    max (2 * S.numericalRadius) (2 * T.numericalRadius) - max ‖S‖ ‖T‖ -
      max
        (‖((S†).modulus ^ r) ∘L ((T†).modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
          ‖((S†).modulus ^ (1 - r)) ∘L ((T†).modulus ^ s)‖ ^ (1 / 2 : ℝ))
        (‖(S.modulus ^ r) ∘L (T.modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
          ‖(S.modulus ^ (1 - r)) ∘L (T.modulus ^ s)‖ ^ (1 / 2 : ℝ)) ≤
      (S - T).numericalRadius := by
  have hsplit : (2 : ℝ) • ContinuousLinearMap.blockOp S 0 0 T =
      ContinuousLinearMap.blockOp (S + T) 0 0 (T + S) +
        ContinuousLinearMap.blockOp (S - T) 0 0 (T - S) := by
    rw [← Complex.coe_smul, ← ContinuousLinearMap.blockOp_smul,
      ← ContinuousLinearMap.blockOp_add]
    congr 1
    · rw [show ((2 : ℝ) : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    · simp
    · simp
    · rw [show ((2 : ℝ) : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  have hdiag : ((2 : ℝ) • ContinuousLinearMap.blockOp S 0 0 T).numericalRadius =
      max (2 * S.numericalRadius) (2 * T.numericalRadius) := by
    rw [numericalRadius_two_smul_real, numericalRadius_blockOp_diag,
      mul_max_of_nonneg _ _ zero_le_two]
  have hadd : (ContinuousLinearMap.blockOp (S + T) 0 0 (T + S)).numericalRadius =
      (S + T).numericalRadius := by
    rw [numericalRadius_blockOp_diag, add_comm T S, max_self]
  have hsub : (ContinuousLinearMap.blockOp (S - T) 0 0 (T - S)).numericalRadius =
      (S - T).numericalRadius := by
    rw [numericalRadius_blockOp_diag, show T - S = -(S - T) by abel, numericalRadius_neg_eq,
      max_self]
  have htri : max (2 * S.numericalRadius) (2 * T.numericalRadius) ≤
      (S + T).numericalRadius + (S - T).numericalRadius := by
    rw [← hdiag, hsplit, ← hadd, ← hsub]
    exact ContinuousLinearMap.numericalRadius_add_le _ _
  have hnorm_sum : (S + T).numericalRadius ≤ ‖S + T‖ := (S + T).numericalRadius_le_opNorm
  have hupper := norm_add_le_max_norm_rpow S T hr hs
  linarith

/-- Normal-operator specialization of
`numericalRadius_sub_ge_max_numericalRadius_sub_max_norm_rpow`: for normal `S, T : H →L[ℂ] H`
and `r, s ∈ [0, 1]`,
`max ‖S‖ ‖T‖ - ‖|S|^r ∘L |T|^(1-s)‖^(1/2) * ‖|S|^(1-r) ∘L |T|^s‖^(1/2) ≤ ‖S - T‖`. -/
theorem norm_sub_ge_max_norm_sub_rpow_of_isStarNormal (S T : H →L[ℂ] H)
    [IsStarNormal S] [IsStarNormal T] {r s : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    max ‖S‖ ‖T‖ -
      ‖(S.modulus ^ r) ∘L (T.modulus ^ (1 - s))‖ ^ (1 / 2 : ℝ) *
        ‖(S.modulus ^ (1 - r)) ∘L (T.modulus ^ s)‖ ^ (1 / 2 : ℝ) ≤
      ‖S - T‖ := by
  have h1 := numericalRadius_sub_ge_max_numericalRadius_sub_max_norm_rpow S T hr hs
  rw [isStarNormal_numericalRadius_eq_opNorm S, isStarNormal_numericalRadius_eq_opNorm T,
    IsStarNormal.modulus_adjoint_eq, IsStarNormal.modulus_adjoint_eq, max_self,
    ← mul_max_of_nonneg _ _ zero_le_two] at h1
  have h2 : (S - T).numericalRadius ≤ ‖S - T‖ := (S - T).numericalRadius_le_opNorm
  linarith

/-- Positive-operator specialization of `norm_sub_ge_max_norm_sub_rpow_of_isStarNormal` at
`r = s = 1 / 2`: for `0 ≤ S` and `0 ≤ T`, `max ‖S‖ ‖T‖ - ‖S^(1/2) ∘L T^(1/2)‖ ≤ ‖S - T‖`. -/
theorem norm_sub_ge_max_norm_sub_sqrt_of_nonneg {S T : H →L[ℂ] H} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    max ‖S‖ ‖T‖ - ‖(S ^ (1 / 2 : ℝ)) ∘L (T ^ (1 / 2 : ℝ))‖ ≤ ‖S - T‖ := by
  have h := @norm_sub_ge_max_norm_sub_rpow_of_isStarNormal _ _ _ _ S T
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).isSelfAdjoint.isStarNormal
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint.isStarNormal
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
  norm_num only at h
  rw [(ContinuousLinearMap.nonneg_iff_isPositive.mp hS).modulus_eq,
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).modulus_eq,
    ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (norm_nonneg _)] at h
  exact h

/-- Functional-calculus upper bound on `S.numericalRadius` for an arbitrary operator `S : H →L[ℂ] H`
and continuous functions `f₁, f₂, g₁, g₂` on `[0, ∞)` satisfying `f₁(x) f₂(x) = x` and
`g₁(x) g₂(x) = x`. -/
theorem numericalRadius_le_half_norm_add_quarter_max (S : H →L[ℂ] H) {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0))
    (hf : ∀ x ≥ 0, f₁ x * f₂ x = x) (hg : ∀ x ≥ 0, g₁ x * g₂ x = x) :
    S.numericalRadius ≤ (1 / 2 : ℝ) * ‖S‖ + (1 / 4 : ℝ) *
      max
        ‖cfc f₁ (S†).modulus ∘L cfc g₁ S.modulus +
          cfc f₂ (S†).modulus ∘L cfc g₂ S.modulus‖
        ‖cfc f₁ S.modulus ∘L cfc g₁ (S†).modulus +
          cfc f₂ S.modulus ∘L cfc g₂ (S†).modulus‖ := by
  rw [ContinuousLinearMap.numericalRadius_eq_sSup_norm_realPart]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨c, hc, rfl⟩
  have hre_norm : ‖(ℜ (c • S) : H →L[ℂ] H)‖ = (1 / 2 : ℝ) * ‖c • S + (c • S)†‖ := by
    rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, norm_smul, norm_inv]
    norm_num
  have hsum := norm_add_le_of_pos (c • S) ((c • S)†) hf₁ hf₂ hg₁ hg₂ hf hg zero_lt_one
  have hnorm_cS : ‖c • S‖ = ‖S‖ := by rw [norm_smul, hc, one_mul]
  have hnorm_adj : ‖(c • S)†‖ = ‖S‖ := by rw [LinearIsometryEquiv.norm_map, hnorm_cS]
  have hmod1 : (c • S).modulus = S.modulus := modulus_smul_unit hc
  have hmod2 : ((c • S)†).modulus = (S†).modulus := modulus_adjoint_smul_unit hc
  have hmod3 : (((c • S)†)†).modulus = S.modulus := by
    rw [ContinuousLinearMap.adjoint_adjoint, hmod1]
  simp only [hnorm_cS, hnorm_adj, sub_self, zero_pow two_ne_zero, zero_add, inv_one, one_smul,
    hmod1, hmod2, hmod3] at hsum
  set A : ℝ := ‖cfc f₁ (S†).modulus ∘L cfc g₁ S.modulus + cfc f₂ (S†).modulus ∘L cfc g₂ S.modulus‖
  set B : ℝ := ‖cfc f₁ S.modulus ∘L cfc g₁ (S†).modulus + cfc f₂ S.modulus ∘L cfc g₂ (S†).modulus‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  change ‖c • S + (c • S)†‖ ≤
    (1 / 2 : ℝ) * (‖S‖ + ‖S‖) + (1 / 2 : ℝ) * √(max (A ^ 2) (B ^ 2)) at hsum
  have hsqrt_max : √(max (A ^ 2) (B ^ 2)) = max A B := by
    rcases le_total A B with hAB | hBA
    · rw [max_eq_right hAB, max_eq_right (pow_le_pow_left₀ hA0 hAB 2), Real.sqrt_sq hB0]
    · rw [max_eq_left hBA, max_eq_left (pow_le_pow_left₀ hB0 hBA 2), Real.sqrt_sq hA0]
  rw [hsqrt_max] at hsum
  rw [hre_norm]
  linarith

/-- Symmetric `g₁ = f₂, g₂ = f₁` specialization of
`numericalRadius_le_half_norm_add_quarter_max`. -/
theorem numericalRadius_le_half_norm_add_quarter_norm (S : H →L[ℂ] H) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Ici 0)) (hf₂ : ContinuousOn f₂ (Set.Ici 0))
    (hf : ∀ x ≥ 0, f₁ x * f₂ x = x) :
    S.numericalRadius ≤ (1 / 2 : ℝ) * ‖S‖ + (1 / 4 : ℝ) *
      ‖cfc f₁ (S†).modulus ∘L cfc f₂ S.modulus + cfc f₂ (S†).modulus ∘L cfc f₁ S.modulus‖ := by
  have h := numericalRadius_le_half_norm_add_quarter_max S hf₁ hf₂ hf₂ hf₁ hf
    (fun x hx ↦ by rw [mul_comm]; exact hf x hx)
  set P : H →L[ℂ] H :=
    cfc f₁ (S†).modulus ∘L cfc f₂ S.modulus + cfc f₂ (S†).modulus ∘L cfc f₁ S.modulus
  set Q : H →L[ℂ] H :=
    cfc f₁ S.modulus ∘L cfc f₂ (S†).modulus + cfc f₂ S.modulus ∘L cfc f₁ (S†).modulus
  have hPQ : Q = P† := by
    simp only [P, Q, map_add, ContinuousLinearMap.adjoint_comp,
      (cfc_predicate f₁ (S†).modulus).adjoint_eq, (cfc_predicate f₁ S.modulus).adjoint_eq,
      (cfc_predicate f₂ (S†).modulus).adjoint_eq, (cfc_predicate f₂ S.modulus).adjoint_eq]
    rw [add_comm]
  have hnorm_eq : ‖Q‖ = ‖P‖ := by rw [hPQ, LinearIsometryEquiv.norm_map]
  rwa [hnorm_eq, max_self] at h

/-- Cartesian numerical radius upper bound: for every bounded operator `S : H →L[ℂ] H`,
`S.numericalRadius ≤ max ‖ℜ S‖ ‖ℑ S‖ + (1 / 2) * ‖|ℜ S|^(1/2) ∘L |ℑ S|^(1/2)‖`. -/
theorem numericalRadius_le_max_realPart_imaginaryPart_add_half_rpow (S : H →L[ℂ] H) :
    S.numericalRadius ≤
      max ‖(ℜ S : H →L[ℂ] H)‖ ‖(ℑ S : H →L[ℂ] H)‖ +
        (1 / 2 : ℝ) * ‖((ℜ S : H →L[ℂ] H).modulus ^ (1 / 2 : ℝ)) ∘L
          ((ℑ S : H →L[ℂ] H).modulus ^ (1 / 2 : ℝ))‖ := by
  set A : H →L[ℂ] H := (ℜ S : H →L[ℂ] H)
  set B : H →L[ℂ] H := (ℑ S : H →L[ℂ] H)
  set m : ℝ := max ‖A‖ ‖B‖
  set c : ℝ := ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L (B.modulus ^ (1 / 2 : ℝ))‖
  have hAsa : IsSelfAdjoint A := (ℜ S).2
  have hBsa : IsSelfAdjoint B := (ℑ S).2
  have hkit := ContinuousLinearMap.norm_add_le_half_add_sqrt_of_nonneg
    A.modulus_nonneg B.modulus_nonneg
  have hsqrtA : CFC.sqrt A.modulus = A.modulus ^ (1 / 2 : ℝ) := CFC.sqrt_eq_rpow
  have hsqrtB : CFC.sqrt B.modulus = B.modulus ^ (1 / 2 : ℝ) := CFC.sqrt_eq_rpow
  rw [hsqrtA, hsqrtB, A.norm_modulus, B.norm_modulus] at hkit
  have hAB_le : ‖A.modulus + B.modulus‖ ≤ m + c := by
    have hsqrt_le : √((‖A‖ - ‖B‖) ^ 2 + 4 * c ^ 2) ≤ |‖A‖ - ‖B‖| + 2 * c := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [add_sq, sq_abs]
      nlinarith [abs_nonneg (‖A‖ - ‖B‖),
        norm_nonneg ((A.modulus ^ (1 / 2 : ℝ)) ∘L (B.modulus ^ (1 / 2 : ℝ)))]
    have hmax_id : (1 / 2 : ℝ) * (‖A‖ + ‖B‖ + |‖A‖ - ‖B‖|) = m := by
      rcases le_total ‖A‖ ‖B‖ with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), show m = ‖B‖ from max_eq_right h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), show m = ‖A‖ from max_eq_left h]; ring
    linarith
  have hc_le : c ≤ m := by
    have h1 : c ≤ ‖A.modulus ^ (1 / 2 : ℝ)‖ * ‖B.modulus ^ (1 / 2 : ℝ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h2 : ‖A.modulus ^ (1 / 2 : ℝ)‖ ≤ ‖A‖ ^ (1 / 2 : ℝ) := by
      simpa [A.norm_modulus] using
        ContinuousLinearMap.norm_rpow_le A.modulus_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h3 : ‖B.modulus ^ (1 / 2 : ℝ)‖ ≤ ‖B‖ ^ (1 / 2 : ℝ) := by
      simpa [B.norm_modulus] using
        ContinuousLinearMap.norm_rpow_le B.modulus_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h4 : ‖A‖ ^ (1 / 2 : ℝ) ≤ m ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg A) (le_max_left _ _) (by norm_num)
    have h5 : ‖B‖ ^ (1 / 2 : ℝ) ≤ m ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg B) (le_max_right _ _) (by norm_num)
    calc c
        ≤ ‖A.modulus ^ (1 / 2 : ℝ)‖ * ‖B.modulus ^ (1 / 2 : ℝ)‖ := h1
      _ ≤ m ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) :=
          mul_le_mul (h2.trans h4) (h3.trans h5) (norm_nonneg _) (by positivity)
      _ = m := by
          rcases eq_or_lt_of_le (le_max_of_le_left (norm_nonneg A) : 0 ≤ max ‖A‖ ‖B‖) with
            hm0 | hm_pos
          · change max ‖A‖ ‖B‖ ^ (1 / 2 : ℝ) * max ‖A‖ ‖B‖ ^ (1 / 2 : ℝ) = max ‖A‖ ‖B‖
            rw [← hm0]; norm_num
          · change max ‖A‖ ‖B‖ ^ (1 / 2 : ℝ) * max ‖A‖ ‖B‖ ^ (1 / 2 : ℝ) = max ‖A‖ ‖B‖
            rw [← Real.rpow_add hm_pos]; norm_num
  rw [ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
  intro x hx
  have hS_decomp : S = A + Complex.I • B := (realPart_add_I_smul_imaginaryPart S).symm
  have hA_conj : (starRingEnd ℂ) ⟪x, A x⟫_ℂ = ⟪x, A x⟫_ℂ := by
    rw [inner_conj_symm]
    conv_rhs => rw [← hAsa.adjoint_eq, ContinuousLinearMap.adjoint_inner_right]
  have hB_conj : (starRingEnd ℂ) ⟪x, B x⟫_ℂ = ⟪x, B x⟫_ℂ := by
    rw [inner_conj_symm]
    conv_rhs => rw [← hBsa.adjoint_eq, ContinuousLinearMap.adjoint_inner_right]
  have hA_real : ⟪x, A x⟫_ℂ = ((RCLike.re ⟪x, A x⟫_ℂ : ℝ) : ℂ) :=
    (RCLike.conj_eq_iff_re.mp hA_conj).symm
  have hB_real : ⟪x, B x⟫_ℂ = ((RCLike.re ⟪x, B x⟫_ℂ : ℝ) : ℂ) :=
    (RCLike.conj_eq_iff_re.mp hB_conj).symm
  have hinner_eq : ⟪x, S x⟫_ℂ =
      ((RCLike.re ⟪x, A x⟫_ℂ : ℝ) : ℂ) + ((RCLike.re ⟪x, B x⟫_ℂ : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [hS_decomp, add_apply, smul_apply, inner_add_right, inner_smul_right,
      hA_real, hB_real]
    ring
  have hnorm_sq : ‖⟪x, S x⟫_ℂ‖ =
      √(‖⟪x, A x⟫_ℂ‖ ^ 2 + ‖⟪x, B x⟫_ℂ‖ ^ 2) := by
    have hnormA : ‖⟪x, A x⟫_ℂ‖ = |RCLike.re ⟪x, A x⟫_ℂ| := by
      conv_lhs => rw [hA_real]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hnormB : ‖⟪x, B x⟫_ℂ‖ = |RCLike.re ⟪x, B x⟫_ℂ| := by
      conv_lhs => rw [hB_real]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnormA, hnormB, sq_abs, sq_abs]
    have hns : ‖⟪x, S x⟫_ℂ‖ ^ 2 =
        (RCLike.re ⟪x, A x⟫_ℂ) ^ 2 + (RCLike.re ⟪x, B x⟫_ℂ) ^ 2 := by
      rw [hinner_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; ring
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hns.symm).symm
  have hu_le : ‖⟪x, A x⟫_ℂ‖ ≤ ‖A‖ := by
    simpa [hx] using (norm_inner_le_norm x (A x)).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x))
  have hv_le : ‖⟪x, B x⟫_ℂ‖ ≤ ‖B‖ := by
    simpa [hx] using (norm_inner_le_norm x (B x)).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm x) (norm_nonneg x))
  have hsum_le : ‖⟪x, A x⟫_ℂ‖ + ‖⟪x, B x⟫_ℂ‖ ≤ m + c := by
    have h1 := norm_inner_le_re_inner_modulus_of_isSelfAdjoint hAsa x
    have h2 := norm_inner_le_re_inner_modulus_of_isSelfAdjoint hBsa x
    have hmod_le : RCLike.re ⟪x, (A.modulus + B.modulus) x⟫_ℂ ≤ ‖A.modulus + B.modulus‖ := by
      refine (RCLike.re_le_norm _).trans ?_
      simpa [hx] using (norm_inner_le_norm x _).trans
        (mul_le_mul_of_nonneg_left ((A.modulus + B.modulus).le_opNorm x) (norm_nonneg x))
    rw [add_apply, inner_add_right, map_add] at hmod_le
    linarith
  rw [hnorm_sq]
  exact sqrt_sq_add_sq_le_add_half_of_bounds (norm_nonneg _) (norm_nonneg _)
    (hu_le.trans (le_max_left _ _)) (hv_le.trans (le_max_right _ _)) (norm_nonneg _) hc_le hsum_le

end NumericalRadiusInequalities

section Witnesses

/-- Non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` for Section 3:
1. Orthogonal rank-one projections `P₀, P₁` saturate `norm_sub_ge_max_norm_sub_sqrt_of_nonneg`
   (`max 1 1 - 0 = 1 = ‖P₀ - P₁‖`).
2. `S = 1` and `T = 0` saturate `numericalRadius_sub_ge_max_numericalRadius_sub_max_norm_rpow`
   (`max 2 0 - max 1 0 - 0 = 1 = (1 - 0).numericalRadius`).
3. The identity `1` saturates both `numericalRadius_le_half_norm_add_quarter_norm`
   (for `f₁(x) = f₂(x) = √x`) and `numericalRadius_le_max_realPart_imaginaryPart_add_half_rpow`
   (`1 = max 1 0 + 0`). -/
theorem exists_numericalRadius_finTwo_witnesses :
    (∃ P₀ P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ P₀ ∧ 0 ≤ P₁ ∧ P₀ ≠ 0 ∧ P₁ ≠ 0 ∧
      max ‖P₀‖ ‖P₁‖ - ‖(P₀ ^ (1 / 2 : ℝ)) ∘L (P₁ ^ (1 / 2 : ℝ))‖ = ‖P₀ - P₁‖) ∧
    (∃ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      S ≠ 0 ∧
      max (2 * S.numericalRadius) (2 * T.numericalRadius) - max ‖S‖ ‖T‖ -
        max
          (‖((S†).modulus ^ (1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 - 1 / 2 : ℝ))‖ ^ (1 / 2 : ℝ) *
            ‖((S†).modulus ^ (1 - 1 / 2 : ℝ)) ∘L ((T†).modulus ^ (1 / 2 : ℝ))‖ ^ (1 / 2 : ℝ))
          (‖(S.modulus ^ (1 / 2 : ℝ)) ∘L (T.modulus ^ (1 - 1 / 2 : ℝ))‖ ^ (1 / 2 : ℝ) *
            ‖(S.modulus ^ (1 - 1 / 2 : ℝ)) ∘L (T.modulus ^ (1 / 2 : ℝ))‖ ^ (1 / 2 : ℝ)) =
        (S - T).numericalRadius) ∧
    ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).numericalRadius =
      (1 / 2 : ℝ) * ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ +
        (1 / 4 : ℝ) *
          ‖cfc Real.sqrt
                ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))†.modulus) ∘L
              cfc Real.sqrt
                ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus) +
            cfc Real.sqrt
                ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))†.modulus) ∘L
              cfc Real.sqrt
                ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus)‖ ∧
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).numericalRadius =
      max ‖(ℜ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖
          ‖(ℑ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ +
        (1 / 2 : ℝ) *
          ‖((ℜ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus ^ (1 / 2 : ℝ)) ∘L
            ((ℑ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
                EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus ^
              (1 / 2 : ℝ))‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ e₀ e₀
    let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ e₁ e₁
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
    have he0 : ‖e₀‖ = 1 := horth.1 0
    have he1 : ‖e₁‖ = 1 := horth.1 1
    have he01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
    have hP₀_pos : 0 ≤ P₀ :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
    have hP₁_pos : 0 ≤ P₁ :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₁)
    have hP₀_sa : IsSelfAdjoint P₀ :=
      (InnerProductSpace.isPositive_rankOne_self e₀).isSelfAdjoint
    have hP₁_sa : IsSelfAdjoint P₁ :=
      (InnerProductSpace.isPositive_rankOne_self e₁).isSelfAdjoint
    have hP₀_sq : P₀ ∘L P₀ = P₀ := by
      ext x
      simp [P₀, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he0]
    have hP₁_sq : P₁ ∘L P₁ = P₁ := by
      ext x
      simp [P₁, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he1]
    have hP₀P₁ : P₀ ∘L P₁ = 0 := by
      ext x
      simp [P₀, P₁, InnerProductSpace.rankOne_apply, he01]
    have hP₀_rpow : P₀ ^ (1 / 2 : ℝ) = P₀ := by
      rw [← CFC.sqrt_eq_rpow]
      exact CFC.sqrt_unique (by rw [ContinuousLinearMap.mul_def, hP₀_sq]) hP₀_pos
    have hP₁_rpow : P₁ ^ (1 / 2 : ℝ) = P₁ := by
      rw [← CFC.sqrt_eq_rpow]
      exact CFC.sqrt_unique (by rw [ContinuousLinearMap.mul_def, hP₁_sq]) hP₁_pos
    have hP₀_norm : ‖P₀‖ = 1 := by rw [InnerProductSpace.norm_rankOne, he0, mul_one]
    have hP₁_norm : ‖P₁‖ = 1 := by rw [InnerProductSpace.norm_rankOne, he1, mul_one]
    have hP₀_ne : P₀ ≠ 0 := fun h ↦ by
      have := congrArg norm h; rw [hP₀_norm, norm_zero] at this; norm_num at this
    have hP₁_ne : P₁ ≠ 0 := fun h ↦ by
      have := congrArg norm h; rw [hP₁_norm, norm_zero] at this; norm_num at this
    have hsum_one : P₀ + P₁ = 1 := by
      ext x i
      fin_cases i
      · change (⟪e₀, x⟫_ℂ • e₀ + ⟪e₁, x⟫_ℂ • e₁).ofLp 0 = x.ofLp 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [e₀, e₁]
      · change (⟪e₀, x⟫_ℂ • e₀ + ⟪e₁, x⟫_ℂ • e₁).ofLp 1 = x.ofLp 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [e₀, e₁]
    have hdiff_norm : ‖P₀ - P₁‖ = 1 := by
      refine le_antisymm ?_ ?_
      · exact (ContinuousLinearMap.norm_sub_le_norm_add_of_nonneg hP₀_pos hP₁_pos).trans_eq
          (by rw [hsum_one, norm_one])
      · have hge := norm_sub_ge_max_norm_sub_sqrt_of_nonneg hP₀_pos hP₁_pos
        rwa [hP₀_rpow, hP₁_rpow, hP₀P₁, norm_zero, sub_zero, hP₀_norm, hP₁_norm, max_self] at hge
    exact ⟨P₀, P₁, hP₀_pos, hP₁_pos, hP₀_ne, hP₁_ne, by
      rw [hP₀_rpow, hP₁_rpow, hP₀P₁, norm_zero, sub_zero, hP₀_norm, hP₁_norm, max_self,
        hdiff_norm]⟩
  · refine ⟨1, 0, one_ne_zero, ?_⟩
    have h0_mod : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus = 0 :=
      ContinuousLinearMap.isPositive_zero.modulus_eq
    have h0_rpow : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ (1 / 2 : ℝ) =
        0 := by
      refine norm_eq_zero.mp ?_
      rw [ContinuousLinearMap.norm_rpow_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 2), norm_zero,
        Real.zero_rpow (by norm_num)]
    norm_num only [ContinuousLinearMap.adjoint_one, map_zero,
      ContinuousLinearMap.modulus_one, h0_mod, h0_rpow, ContinuousLinearMap.comp_zero,
      norm_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero, max_self,
      sub_zero, ContinuousLinearMap.numericalRadius_one,
      ContinuousLinearMap.numericalRadius_zero, norm_one]
    norm_num
  · have h1_cfc : cfc Real.sqrt
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
      calc cfc Real.sqrt (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          = cfc (fun _ : ℝ ↦ (1 : ℝ))
              (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
            cfc_congr fun r hr ↦ by
              have hr1 : r = 1 := by
                by_contra h
                apply hr
                rw [resolventSet, Set.mem_ofPred_eq, ← map_one (algebraMap ℝ _), ← map_sub]
                exact (sub_ne_zero.mpr h).isUnit.map _
              rw [hr1, Real.sqrt_one]
        _ = 1 := cfc_one ℝ _
    rw [ContinuousLinearMap.adjoint_one, ContinuousLinearMap.modulus_one, h1_cfc,
      ← ContinuousLinearMap.mul_def, one_mul, ← two_smul ℝ, norm_smul,
      Real.norm_of_nonneg zero_le_two, norm_one, ContinuousLinearMap.numericalRadius_one]
    norm_num
  · have hre1 : (ℜ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
      rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_one,
        smul_add, ← add_smul]
      norm_num
    have him1 : (ℑ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 := by
      simp [imaginaryPart_apply_coe]
    have h0_mod : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus = 0 :=
      ContinuousLinearMap.isPositive_zero.modulus_eq
    have h0_rpow : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ (1 / 2 : ℝ) =
        0 := by
      refine norm_eq_zero.mp ?_
      rw [ContinuousLinearMap.norm_rpow_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 2), norm_zero,
        Real.zero_rpow (by norm_num)]
    rw [hre1, him1, norm_one, norm_zero, max_eq_left zero_le_one, h0_mod, h0_rpow,
      ContinuousLinearMap.comp_zero, norm_zero, mul_zero, add_zero,
      ContinuousLinearMap.numericalRadius_one]

end Witnesses

end Papers.arxiv_2301_10029
