module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh and Hamid Reza Moradi,
   "Numerical radius bounds via the Euclidean operator radius and norm", arXiv:2310.03966 (v1),
   https://arxiv.org/abs/2310.03966. Original paper copyright (c) 2023 Mohammad Sababheh and Hamid
   Reza Moradi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.EuclideanOperatorRadius.Defs
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import TauCeti.Analysis.InnerProductSpace.Modulus
import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
import PaperLib.Analysis.InnerProductSpace.KatoInequality
import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import Papers.arxiv_2310_03966.GeneralizedCauchySchwarz

/-!
# Upper Bounds for the Binary Euclidean Operator Norm and Incomparability Witnesses

Formalization in Lean under standard Lean axioms of Section 2.3 ("Upper bounds for
`‖(·, ·)‖_e`") of Mohammad Sababheh and Hamid Reza Moradi, *Numerical radius bounds via the
Euclidean operator radius and norm* (`arXiv:2310.03966v1`).

In the source paper, the inner product $\langle u, v \rangle_{\mathrm{paper}}$ is linear in the
first argument and conjugate-linear in the second argument, whereas Mathlib's `⟪u, v⟫_ℂ` is
conjugate-linear in the first argument and linear in the second argument
($\langle u, v \rangle_{\mathrm{paper}} = \langle v, u \rangle_{\mathbb{C}}$). Consequently,
$\langle A x, y \rangle_{\mathrm{paper}}$ translates to `⟪y, A x⟫_ℂ`, while norms of inner
products satisfy `‖⟪y, A x⟫_ℂ‖ = ‖⟪A x, y⟫_ℂ‖`.

## Main declarations

- `Papers.arxiv_2310_03966.norm_inner_unit_pair_sq_add_le_sqrt_norm_opNorm_modulus_sq`,
  `Papers.arxiv_2310_03966.euclideanOpNormPair_sq_le_sqrt_norm_opNorm_modulus_sq`:
  unit-vector bilinear step and squared Euclidean operator norm bound
  `‖(A, B)‖_e ^ 2 ≤ √(‖‖A‖ ^ 2 • |A| ^ 2 + ‖B‖ ^ 2 • |B| ^ 2‖ +
    (1 / 2) * ‖|A| + |B|‖ * ‖|A†| + |B†|‖ * w(A† B))`.
- `Papers.arxiv_2310_03966.norm_inner_unit_pair_sq_add_le_sqrt_cartesian_modulus`,
  `Papers.arxiv_2310_03966.euclideanOpNormPair_sq_le_sqrt_cartesian_modulus`:
  unit-vector bilinear Cartesian-modulus bound and squared Euclidean operator norm bound
  `‖(A, B)‖_e ^ 2 ≤ √(w(|A| ^ 2 + i |B| ^ 2) * w(|A†| ^ 2 + i |B†| ^ 2) +
    w(|A| + i |B|) * w(|A†| + i |B†|) * w(B A†))`.
- `Papers.arxiv_2310_03966.exists_thm26_rhs_lt_thm25_rhs_finTwo`,
  `Papers.arxiv_2310_03966.exists_thm25_rhs_lt_thm26_rhs_finTwo`:
  two-sided strict incomparability witnesses on `EuclideanSpace ℂ (Fin 2)` showing that neither
  Euclidean operator norm upper bound uniformly dominates the other.

## Source correspondence

`main.tex` (`arXiv:2310.03966v1`, Section 2.3, lines 507–610):
- Theorem 2.5 (`\label{thm_main_opere}`, lines 509–539) →
  `Papers.arxiv_2310_03966.norm_inner_unit_pair_sq_add_le_sqrt_norm_opNorm_modulus_sq`,
  `Papers.arxiv_2310_03966.euclideanOpNormPair_sq_le_sqrt_norm_opNorm_modulus_sq`.
- Theorem 2.6 (`\label{thm_main_operee}`, eq. `\eqref{14}`, lines 543–575) →
  `Papers.arxiv_2310_03966.norm_inner_unit_pair_sq_add_le_sqrt_cartesian_modulus`,
  `Papers.arxiv_2310_03966.euclideanOpNormPair_sq_le_sqrt_cartesian_modulus`.
- Remark 2.8 (lines 577–609) →
  `Papers.arxiv_2310_03966.exists_thm26_rhs_lt_thm25_rhs_finTwo`,
  `Papers.arxiv_2310_03966.exists_thm25_rhs_lt_thm26_rhs_finTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_03966

open InnerProductSpace ContinuousLinearMap PaperLib.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

/-! ### Operator-Norm and Cartesian-Modulus Upper Bounds for `euclideanOpNormPair` -/

section EuclideanOpNormBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma re_inner_modulus_sq_eq_norm_sq (T : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪x, (T.modulus ^ 2) x⟫_ℂ = ‖T x‖ ^ 2 := by
  rw [sq, mul_def, modulus_comp_modulus, comp_apply, adjoint_inner_right,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma norm_inner_le_sqrt_re_inner_modulus_mul (T : H →L[ℂ] H) (x y : H) :
    ‖⟪y, T x⟫_ℂ‖ ≤
      √(RCLike.re ⟪x, T.modulus x⟫_ℂ) * √(RCLike.re ⟪y, (T†).modulus y⟫_ℂ) := by
  have hsq := T.norm_inner_sq_le_re_inner_rpow_modulus_mul (t := (1 / 2 : ℝ)) (by norm_num) x y
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num,
    CFC.rpow_one T.modulus T.modulus_nonneg, CFC.rpow_one (T†).modulus (T†).modulus_nonneg,
    norm_inner_symm, ← adjoint_inner_right, T.adjoint_modulus,
    ← adjoint_inner_right, (T†).adjoint_modulus] at hsq
  rw [← Real.sqrt_mul (T.isPositive_modulus.re_inner_nonneg_right x)]
  exact Real.le_sqrt_of_sq_le hsq

private lemma opNorm_le_opNorm_of_nonneg_of_le {P Q : H →L[ℂ] H} (hP : 0 ≤ P) (hPQ : P ≤ Q) :
    ‖P‖ ≤ ‖Q‖ := by
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hQ_le : Q ≤ ‖Q‖ • (1 : H →L[ℂ] H) :=
    (opNorm_le_iff_le_smul_one_of_nonneg hQ (norm_nonneg Q)).mp le_rfl
  exact (opNorm_le_iff_le_smul_one_of_nonneg hP (norm_nonneg Q)).mpr (hPQ.trans hQ_le)

private lemma norm_realPart_smul_le_mul_numericalRadius (c : ℂ) (Z : H →L[ℂ] H) :
    ‖(ℜ (c • Z) : H →L[ℂ] H)‖ ≤ ‖c‖ * Z.numericalRadius := by
  calc ‖(ℜ (c • Z) : H →L[ℂ] H)‖
      = ‖cartesianSlice (c • Z) 0‖ := by rw [cartesianSlice_zero_angle]
    _ ≤ (c • Z).numericalRadius := norm_cartesianSlice_le_numericalRadius (c • Z) 0
    _ = ‖c‖ * Z.numericalRadius := numericalRadius_smul c Z

omit [CompleteSpace H] in
private lemma re_inner_le_opNorm_of_norm_eq_one (S : H →L[ℂ] H) {z : H} (hz : ‖z‖ = 1) :
    RCLike.re ⟪z, S z⟫_ℂ ≤ ‖S‖ := by
  refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm z (S z)).trans ?_
  simpa [hz] using mul_le_mul_of_nonneg_left (S.le_opNorm z) (norm_nonneg z)

omit [CompleteSpace H] in
private lemma norm_inner_le_opNorm_of_norm_eq_one (S : H →L[ℂ] H) {x y : H}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖⟪y, S x⟫_ℂ‖ ≤ ‖S‖ := by
  refine (norm_inner_le_norm y (S x)).trans ?_
  rw [hy, one_mul]
  exact (S.le_opNorm x).trans_eq (by rw [hx, mul_one])

private lemma sqrt_sq_add_sq_re_inner_eq_norm_add_I_smul {P Q : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (z : H) :
    √(RCLike.re ⟪z, P z⟫_ℂ ^ 2 + RCLike.re ⟪z, Q z⟫_ℂ ^ 2) =
      ‖⟪z, (P + Complex.I • Q) z⟫_ℂ‖ := by
  have hPz : ⟪z, P z⟫_ℂ = ((RCLike.re ⟪z, P z⟫_ℂ : ℝ) : ℂ) :=
    (RCLike.conj_eq_iff_re.mp (by
      rw [inner_conj_symm, ← adjoint_inner_right, hP.adjoint_eq])).symm
  have hQz : ⟪z, Q z⟫_ℂ = ((RCLike.re ⟪z, Q z⟫_ℂ : ℝ) : ℂ) :=
    (RCLike.conj_eq_iff_re.mp (by
      rw [inner_conj_symm, ← adjoint_inner_right, hQ.adjoint_eq])).symm
  conv_rhs =>
    rw [add_apply, smul_apply, inner_add_right, inner_smul_right, hPz, hQz,
      mul_comm Complex.I, Complex.norm_add_mul_I]

private lemma mul_add_mul_le_numericalRadius_add_I_smul_mul {P₁ Q₁ P₂ Q₂ : H →L[ℂ] H}
    (hP₁ : IsSelfAdjoint P₁) (hQ₁ : IsSelfAdjoint Q₁)
    (hP₂ : IsSelfAdjoint P₂) (hQ₂ : IsSelfAdjoint Q₂)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    RCLike.re ⟪x, P₁ x⟫_ℂ * RCLike.re ⟪y, P₂ y⟫_ℂ +
        RCLike.re ⟪x, Q₁ x⟫_ℂ * RCLike.re ⟪y, Q₂ y⟫_ℂ ≤
      (P₁ + Complex.I • Q₁).numericalRadius * (P₂ + Complex.I • Q₂).numericalRadius := by
  set p₁ : ℝ := RCLike.re ⟪x, P₁ x⟫_ℂ
  set q₁ : ℝ := RCLike.re ⟪x, Q₁ x⟫_ℂ
  set p₂ : ℝ := RCLike.re ⟪y, P₂ y⟫_ℂ
  set q₂ : ℝ := RCLike.re ⟪y, Q₂ y⟫_ℂ
  have hcs : p₁ * p₂ + q₁ * q₂ ≤ √(p₁ ^ 2 + q₁ ^ 2) * √(p₂ ^ 2 + q₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (p₁ * q₂ - q₁ * p₂)]
  have hx_le : ‖⟪x, (P₁ + Complex.I • Q₁) x⟫_ℂ‖ ≤ (P₁ + Complex.I • Q₁).numericalRadius := by
    simpa [hx] using (P₁ + Complex.I • Q₁).norm_inner_apply_self_le_numericalRadius x
  have hy_le : ‖⟪y, (P₂ + Complex.I • Q₂) y⟫_ℂ‖ ≤ (P₂ + Complex.I • Q₂).numericalRadius := by
    simpa [hy] using (P₂ + Complex.I • Q₂).norm_inner_apply_self_le_numericalRadius y
  rw [sqrt_sq_add_sq_re_inner_eq_norm_add_I_smul hP₁ hQ₁ x,
    sqrt_sq_add_sq_re_inner_eq_norm_add_I_smul hP₂ hQ₂ y] at hcs
  exact hcs.trans (mul_le_mul hx_le hy_le (norm_nonneg _)
    (P₁ + Complex.I • Q₁).numericalRadius_nonneg)

/-- For bounded linear operators `A, B : H →L[ℂ] H` on a complete complex Hilbert space and unit
vectors `x, y : H` (`‖x‖ = 1`, `‖y‖ = 1`),
`‖⟪y, A x⟫_ℂ‖ ^ 2 + ‖⟪y, B x⟫_ℂ‖ ^ 2 ≤ √(‖(‖A‖ ^ 2) • A.modulus ^ 2 + (‖B‖ ^ 2) • B.modulus ^ 2‖ +
  (1 / 2) * ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ *
    (A† ∘L B).numericalRadius)`. -/
theorem norm_inner_unit_pair_sq_add_le_sqrt_norm_opNorm_modulus_sq (A B : H →L[ℂ] H)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪y, A x⟫_ℂ‖ ^ 2 + ‖⟪y, B x⟫_ℂ‖ ^ 2 ≤
      √(‖(‖A‖ ^ 2) • A.modulus ^ 2 + (‖B‖ ^ 2) • B.modulus ^ 2‖ +
        (1 / 2) * ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ *
          (A† ∘L B).numericalRadius) := by
  set α : ℂ := ⟪y, A x⟫_ℂ
  set β : ℂ := ⟪y, B x⟫_ℂ
  set X : H →L[ℂ] H := α • A† + β • B†
  have hstep₁ : ‖α‖ ^ 2 + ‖β‖ ^ 2 ≤ ‖X y‖ := by
    have h26 := norm_inner_sq_add_le_norm_mul_norm_smul_add (𝕜 := ℂ) x ((A†) y) ((B†) y)
    have hA_in : ⟪(A†) y, x⟫_ℂ = α := by rw [adjoint_inner_left]
    have hB_in : ⟪(B†) y, x⟫_ℂ = β := by rw [adjoint_inner_left]
    rw [norm_inner_symm x ((A†) y), norm_inner_symm x ((B†) y), hA_in, hB_in, hx, one_mul] at h26
    simpa only [X, add_apply, smul_apply] using h26
  have hstep₂ : ‖X y‖ ≤ ‖X‖ := (X.le_opNorm y).trans_eq (by rw [hy, mul_one])
  have hXX : X ∘L X† =
      ((‖α‖ ^ 2) • A.modulus ^ 2 + (‖β‖ ^ 2) • B.modulus ^ 2) +
        (2 : ℝ) • (ℜ ((α * conj β) • (A† ∘L B)) : H →L[ℂ] H) := by
    have hXadj : X† = conj α • A + conj β • B := by
      simp only [X, ← star_eq_adjoint, star_add, star_smul, star_star, Complex.star_def]
    have hAmod : A.modulus ^ 2 = A† ∘L A := by rw [sq, mul_def, modulus_comp_modulus]
    have hBmod : B.modulus ^ 2 = B† ∘L B := by rw [sq, mul_def, modulus_comp_modulus]
    have hWadj : (((α * conj β) • (A† ∘L B))†) = (β * conj α) • (B† ∘L A) := by
      rw [← mul_def, ← star_eq_adjoint, star_smul, star_mul, ← Complex.star_def, star_star,
        Complex.star_def, star_mul, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, mul_def]
    have hre : (2 : ℝ) • (ℜ ((α * conj β) • (A† ∘L B)) : H →L[ℂ] H) =
        (α * conj β) • (A† ∘L B) + (β * conj α) • (B† ∘L A) := by
      rw [realPart_apply_coe, star_eq_adjoint, hWadj, smul_smul]
      norm_num
    have hαα : ((‖α‖ ^ 2 : ℝ) : ℂ) = conj α * α := by
      rw [Complex.ofReal_pow]; exact (RCLike.conj_mul α).symm
    have hββ : ((‖β‖ ^ 2 : ℝ) : ℂ) = conj β * β := by
      rw [Complex.ofReal_pow]; exact (RCLike.conj_mul β).symm
    rw [hre]
    simp only [X, hXadj, hAmod, hBmod, ← mul_def, add_mul, mul_add, smul_add, smul_mul_assoc,
      mul_smul_comm, ← Complex.coe_smul, hαα, hββ, smul_smul, mul_comm (conj α),
      mul_comm (conj β)]
    abel
  have hX_sq : ‖X‖ ^ 2 ≤
      ‖(‖α‖ ^ 2) • A.modulus ^ 2 + (‖β‖ ^ 2) • B.modulus ^ 2‖ +
        2 * ‖α‖ * ‖β‖ * (A† ∘L B).numericalRadius := by
    have hcstar : ‖X‖ ^ 2 = ‖X ∘L X†‖ := by
      rw [sq, ← CStarRing.norm_self_mul_star, mul_def, star_eq_adjoint]
    rw [hcstar, hXX]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_ofNat]
    have hre_le := norm_realPart_smul_le_mul_numericalRadius (α * conj β) (A† ∘L B)
    rw [norm_mul, RCLike.norm_conj] at hre_le
    linarith
  have hloew : ‖(‖α‖ ^ 2) • A.modulus ^ 2 + (‖β‖ ^ 2) • B.modulus ^ 2‖ ≤
      ‖(‖A‖ ^ 2) • A.modulus ^ 2 + (‖B‖ ^ 2) • B.modulus ^ 2‖ := by
    have hα_le : ‖α‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg α) (norm_inner_le_opNorm_of_norm_eq_one A hx hy) 2
    have hβ_le : ‖β‖ ^ 2 ≤ ‖B‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg β) (norm_inner_le_opNorm_of_norm_eq_one B hx hy) 2
    have hA2_nn : 0 ≤ A.modulus ^ 2 := by
      rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint]
      exact star_mul_self_nonneg A
    have hB2_nn : 0 ≤ B.modulus ^ 2 := by
      rw [sq, mul_def, modulus_comp_modulus, ← mul_def, ← star_eq_adjoint]
      exact star_mul_self_nonneg B
    have hP_nn : 0 ≤ (‖α‖ ^ 2) • A.modulus ^ 2 + (‖β‖ ^ 2) • B.modulus ^ 2 :=
      add_nonneg (smul_nonneg (sq_nonneg _) hA2_nn) (smul_nonneg (sq_nonneg _) hB2_nn)
    have hPQ : (‖α‖ ^ 2) • A.modulus ^ 2 + (‖β‖ ^ 2) • B.modulus ^ 2 ≤
        (‖A‖ ^ 2) • A.modulus ^ 2 + (‖B‖ ^ 2) • B.modulus ^ 2 :=
      add_le_add (smul_le_smul_of_nonneg_right hα_le hA2_nn)
        (smul_le_smul_of_nonneg_right hβ_le hB2_nn)
    exact opNorm_le_opNorm_of_nonneg_of_le hP_nn hPQ
  have hcross : 2 * ‖α‖ * ‖β‖ * (A† ∘L B).numericalRadius ≤
      (1 / 2) * ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ *
        (A† ∘L B).numericalRadius := by
    set a₁ : ℝ := RCLike.re ⟪x, A.modulus x⟫_ℂ
    set a₂ : ℝ := RCLike.re ⟪y, (A†).modulus y⟫_ℂ
    set b₁ : ℝ := RCLike.re ⟪x, B.modulus x⟫_ℂ
    set b₂ : ℝ := RCLike.re ⟪y, (B†).modulus y⟫_ℂ
    have ha₁ : 0 ≤ a₁ := A.isPositive_modulus.re_inner_nonneg_right x
    have ha₂ : 0 ≤ a₂ := (A†).isPositive_modulus.re_inner_nonneg_right y
    have hb₁ : 0 ≤ b₁ := B.isPositive_modulus.re_inner_nonneg_right x
    have hb₂ : 0 ≤ b₂ := (B†).isPositive_modulus.re_inner_nonneg_right y
    have hmsA : ‖α‖ ≤ √a₁ * √a₂ := norm_inner_le_sqrt_re_inner_modulus_mul A x y
    have hmsB : ‖β‖ ≤ √b₁ * √b₂ := norm_inner_le_sqrt_re_inner_modulus_mul B x y
    have hmul : ‖α‖ * ‖β‖ ≤ (√a₁ * √b₁) * (√a₂ * √b₂) := by
      calc ‖α‖ * ‖β‖
          ≤ (√a₁ * √a₂) * (√b₁ * √b₂) :=
            mul_le_mul hmsA hmsB (norm_nonneg _) (by positivity)
        _ = (√a₁ * √b₁) * (√a₂ * √b₂) := by ring
    have ham₁ : 2 * (√a₁ * √b₁) ≤ a₁ + b₁ := by
      have hsq := sq_nonneg (√a₁ - √b₁)
      nlinarith [Real.sq_sqrt ha₁, Real.sq_sqrt hb₁]
    have ham₂ : 2 * (√a₂ * √b₂) ≤ a₂ + b₂ := by
      have hsq := sq_nonneg (√a₂ - √b₂)
      nlinarith [Real.sq_sqrt ha₂, Real.sq_sqrt hb₂]
    have ham_prod : 4 * ((√a₁ * √b₁) * (√a₂ * √b₂)) ≤ (a₁ + b₁) * (a₂ + b₂) := by
      calc 4 * ((√a₁ * √b₁) * (√a₂ * √b₂))
          = (2 * (√a₁ * √b₁)) * (2 * (√a₂ * √b₂)) := by ring
        _ ≤ (a₁ + b₁) * (a₂ + b₂) :=
            mul_le_mul ham₁ ham₂ (by positivity) (by positivity)
    have hsum₁ : a₁ + b₁ ≤ ‖A.modulus + B.modulus‖ := by
      have heq : a₁ + b₁ = RCLike.re ⟪x, (A.modulus + B.modulus) x⟫_ℂ := by
        simp only [a₁, b₁, add_apply, inner_add_right, map_add]
      rw [heq]
      exact re_inner_le_opNorm_of_norm_eq_one (A.modulus + B.modulus) hx
    have hsum₂ : a₂ + b₂ ≤ ‖(A†).modulus + (B†).modulus‖ := by
      have heq : a₂ + b₂ = RCLike.re ⟪y, ((A†).modulus + (B†).modulus) y⟫_ℂ := by
        simp only [a₂, b₂, add_apply, inner_add_right, map_add]
      rw [heq]
      exact re_inner_le_opNorm_of_norm_eq_one ((A†).modulus + (B†).modulus) hy
    have hprod_le : (a₁ + b₁) * (a₂ + b₂) ≤
        ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ :=
      mul_le_mul hsum₁ hsum₂ (by positivity) (norm_nonneg _)
    have h2αβ : 2 * ‖α‖ * ‖β‖ ≤
        (1 / 2) * ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ := by
      linarith
    exact mul_le_mul_of_nonneg_right h2αβ (A† ∘L B).numericalRadius_nonneg
  exact (hstep₁.trans hstep₂).trans (Real.le_sqrt_of_sq_le (by linarith))

/-- **Squared Euclidean operator norm upper bound via operator norms of moduli**: for bounded
linear operators `A, B : H →L[ℂ] H` on a complete complex Hilbert space,
`euclideanOpNormPair A B ^ 2 ≤ √(‖(‖A‖ ^ 2) • A.modulus ^ 2 + (‖B‖ ^ 2) • B.modulus ^ 2‖ +
  (1 / 2) * ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ *
    (A† ∘L B).numericalRadius)`. -/
theorem euclideanOpNormPair_sq_le_sqrt_norm_opNorm_modulus_sq (A B : H →L[ℂ] H) :
    euclideanOpNormPair A B ^ 2 ≤
      √(‖(‖A‖ ^ 2) • A.modulus ^ 2 + (‖B‖ ^ 2) • B.modulus ^ 2‖ +
        (1 / 2) * ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ *
          (A† ∘L B).numericalRadius) := by
  rw [euclideanOpNormPair_sq_le_iff (Real.sqrt_nonneg _)]
  intro x y hx hy
  exact norm_inner_unit_pair_sq_add_le_sqrt_norm_opNorm_modulus_sq A B hx hy

/-- **Unit-vector Cartesian-modulus bilinear inequality**: for bounded linear operators
`A, B : H →L[ℂ] H` on a complete complex Hilbert space and unit vectors `x, y : H` (`‖x‖ = 1`,
`‖y‖ = 1`), `‖⟪y, A x⟫_ℂ‖ ^ 2 + ‖⟪y, B x⟫_ℂ‖ ^ 2` is bounded above by
`√((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
  ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
  (A.modulus + Complex.I • B.modulus).numericalRadius *
  ((A†).modulus + Complex.I • (B†).modulus).numericalRadius * (B ∘L A†).numericalRadius)`. -/
theorem norm_inner_unit_pair_sq_add_le_sqrt_cartesian_modulus (A B : H →L[ℂ] H)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪y, A x⟫_ℂ‖ ^ 2 + ‖⟪y, B x⟫_ℂ‖ ^ 2 ≤
      √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
          ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
        (A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius *
          (B ∘L A†).numericalRadius) := by
  have h5 := norm_inner_sq_add_le (𝕜 := ℂ) x ((A†) y) ((B†) y)
  have hA_in : ‖⟪x, (A†) y⟫_ℂ‖ = ‖⟪y, A x⟫_ℂ‖ := by
    rw [norm_inner_symm, adjoint_inner_left]
  have hB_in : ‖⟪x, (B†) y⟫_ℂ‖ = ‖⟪y, B x⟫_ℂ‖ := by
    rw [norm_inner_symm, adjoint_inner_left]
  have hBA_in : ‖⟪(A†) y, (B†) y⟫_ℂ‖ = ‖⟪y, (B ∘L A†) y⟫_ℂ‖ := by
    rw [norm_inner_symm, adjoint_inner_left, comp_apply]
  rw [hA_in, hB_in, hBA_in, hx, one_mul] at h5
  refine h5.trans (Real.sqrt_le_sqrt ?_)
  have hAx_sq : ‖⟪y, A x⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, (A.modulus ^ 2) x⟫_ℂ := by
    rw [re_inner_modulus_sq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa [hy] using norm_inner_le_norm y (A x)
  have hBx_sq : ‖⟪y, B x⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, (B.modulus ^ 2) x⟫_ℂ := by
    rw [re_inner_modulus_sq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa [hy] using norm_inner_le_norm y (B x)
  have hAy_sq : ‖(A†) y‖ ^ 2 = RCLike.re ⟪y, ((A†).modulus ^ 2) y⟫_ℂ :=
    (re_inner_modulus_sq_eq_norm_sq (A†) y).symm
  have hBy_sq : ‖(B†) y‖ ^ 2 = RCLike.re ⟪y, ((B†).modulus ^ 2) y⟫_ℂ :=
    (re_inner_modulus_sq_eq_norm_sq (B†) y).symm
  have hterm₁ :
      ‖⟪y, A x⟫_ℂ‖ ^ 2 * ‖(A†) y‖ ^ 2 + ‖⟪y, B x⟫_ℂ‖ ^ 2 * ‖(B†) y‖ ^ 2 ≤
        (A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
          ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius := by
    calc ‖⟪y, A x⟫_ℂ‖ ^ 2 * ‖(A†) y‖ ^ 2 + ‖⟪y, B x⟫_ℂ‖ ^ 2 * ‖(B†) y‖ ^ 2
        ≤ RCLike.re ⟪x, (A.modulus ^ 2) x⟫_ℂ * RCLike.re ⟪y, ((A†).modulus ^ 2) y⟫_ℂ +
            RCLike.re ⟪x, (B.modulus ^ 2) x⟫_ℂ * RCLike.re ⟪y, ((B†).modulus ^ 2) y⟫_ℂ := by
          rw [← hAy_sq, ← hBy_sq]
          exact add_le_add (mul_le_mul_of_nonneg_right hAx_sq (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hBx_sq (sq_nonneg _))
      _ ≤ (A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
            ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius :=
          mul_add_mul_le_numericalRadius_add_I_smul_mul
            (A.isSelfAdjoint_modulus.pow 2) (B.isSelfAdjoint_modulus.pow 2)
            ((A†).isSelfAdjoint_modulus.pow 2) ((B†).isSelfAdjoint_modulus.pow 2) hx hy
  have hterm₂ :
      2 * ‖⟪y, A x⟫_ℂ‖ * ‖⟪y, B x⟫_ℂ‖ * ‖⟪y, (B ∘L A†) y⟫_ℂ‖ ≤
        (A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius *
          (B ∘L A†).numericalRadius := by
    set a₁ : ℝ := RCLike.re ⟪x, A.modulus x⟫_ℂ
    set a₂ : ℝ := RCLike.re ⟪y, (A†).modulus y⟫_ℂ
    set b₁ : ℝ := RCLike.re ⟪x, B.modulus x⟫_ℂ
    set b₂ : ℝ := RCLike.re ⟪y, (B†).modulus y⟫_ℂ
    have ha₁ : 0 ≤ a₁ := A.isPositive_modulus.re_inner_nonneg_right x
    have ha₂ : 0 ≤ a₂ := (A†).isPositive_modulus.re_inner_nonneg_right y
    have hb₁ : 0 ≤ b₁ := B.isPositive_modulus.re_inner_nonneg_right x
    have hb₂ : 0 ≤ b₂ := (B†).isPositive_modulus.re_inner_nonneg_right y
    have hmsA : ‖⟪y, A x⟫_ℂ‖ ≤ √a₁ * √a₂ := norm_inner_le_sqrt_re_inner_modulus_mul A x y
    have hmsB : ‖⟪y, B x⟫_ℂ‖ ≤ √b₁ * √b₂ := norm_inner_le_sqrt_re_inner_modulus_mul B x y
    have ham : 2 * ‖⟪y, A x⟫_ℂ‖ * ‖⟪y, B x⟫_ℂ‖ ≤ a₁ * a₂ + b₁ * b₂ := by
      have hmul : ‖⟪y, A x⟫_ℂ‖ * ‖⟪y, B x⟫_ℂ‖ ≤ (√a₁ * √a₂) * (√b₁ * √b₂) :=
        mul_le_mul hmsA hmsB (norm_nonneg _) (by positivity)
      have hsq := sq_nonneg (√a₁ * √a₂ - √b₁ * √b₂)
      have ha_sq : (√a₁ * √a₂) ^ 2 = a₁ * a₂ := by
        rw [mul_pow, Real.sq_sqrt ha₁, Real.sq_sqrt ha₂]
      have hb_sq : (√b₁ * √b₂) ^ 2 = b₁ * b₂ := by
        rw [mul_pow, Real.sq_sqrt hb₁, Real.sq_sqrt hb₂]
      linarith
    have hcs := mul_add_mul_le_numericalRadius_add_I_smul_mul
      A.isSelfAdjoint_modulus B.isSelfAdjoint_modulus
      (A†).isSelfAdjoint_modulus (B†).isSelfAdjoint_modulus hx hy
    have hBA_le : ‖⟪y, (B ∘L A†) y⟫_ℂ‖ ≤ (B ∘L A†).numericalRadius := by
      simpa [hy] using (B ∘L A†).norm_inner_apply_self_le_numericalRadius y
    exact mul_le_mul (ham.trans hcs) hBA_le (norm_nonneg _)
      (mul_nonneg (A.modulus + Complex.I • B.modulus).numericalRadius_nonneg
        ((A†).modulus + Complex.I • (B†).modulus).numericalRadius_nonneg)
  linarith

/-- **Squared Euclidean operator norm upper bound via Cartesian combinations of moduli**: for
bounded linear operators `A, B : H →L[ℂ] H` on a complete complex Hilbert space,
`euclideanOpNormPair A B ^ 2 ≤ √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
  ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
  (A.modulus + Complex.I • B.modulus).numericalRadius *
  ((A†).modulus + Complex.I • (B†).modulus).numericalRadius * (B ∘L A†).numericalRadius)`. -/
theorem euclideanOpNormPair_sq_le_sqrt_cartesian_modulus (A B : H →L[ℂ] H) :
    euclideanOpNormPair A B ^ 2 ≤
      √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
          ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
        (A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius *
          (B ∘L A†).numericalRadius) := by
  rw [euclideanOpNormPair_sq_le_iff (Real.sqrt_nonneg _)]
  intro x y hx hy
  exact norm_inner_unit_pair_sq_add_le_sqrt_cartesian_modulus A B hx hy

end EuclideanOpNormBounds

/-! ### Two-Sided Incomparability Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section FinTwoIncomparability

private noncomputable abbrev e₀FinTwo : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable abbrev e₁FinTwo : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

private noncomputable def proj₀FinTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ e₀FinTwo e₀FinTwo

private noncomputable def proj₁FinTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ e₁FinTwo e₁FinTwo

private lemma inner_e₀FinTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪e₀FinTwo, x⟫_ℂ = x.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [e₀FinTwo]

private lemma inner_e₁FinTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪e₁FinTwo, x⟫_ℂ = x.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [e₁FinTwo]

private lemma inner_e₀_e₀ : ⟪e₀FinTwo, e₀FinTwo⟫_ℂ = 1 := by rw [inner_e₀FinTwo]; simp [e₀FinTwo]
private lemma inner_e₁_e₁ : ⟪e₁FinTwo, e₁FinTwo⟫_ℂ = 1 := by rw [inner_e₁FinTwo]; simp [e₁FinTwo]
private lemma inner_e₀_e₁ : ⟪e₀FinTwo, e₁FinTwo⟫_ℂ = 0 := by rw [inner_e₀FinTwo]; simp [e₁FinTwo]
private lemma inner_e₁_e₀ : ⟪e₁FinTwo, e₀FinTwo⟫_ℂ = 0 := by rw [inner_e₁FinTwo]; simp [e₀FinTwo]

private lemma norm_e₀FinTwo : ‖e₀FinTwo‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0

private lemma norm_e₁FinTwo : ‖e₁FinTwo‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1

private lemma rankOne_comp_rankOne (u v w z : EuclideanSpace ℂ (Fin 2)) :
    (InnerProductSpace.rankOne ℂ u v) ∘L (InnerProductSpace.rankOne ℂ w z) =
      ⟪v, w⟫_ℂ • InnerProductSpace.rankOne ℂ u z := by
  ext x
  simp only [comp_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
    smul_smul, mul_comm]

private lemma diag_finTwo_apply (c₀ c₁ : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    ((c₀ • proj₀FinTwo + c₁ • proj₁FinTwo) x).ofLp 0 = c₀ * x.ofLp 0 ∧
      ((c₀ • proj₀FinTwo + c₁ • proj₁FinTwo) x).ofLp 1 = c₁ * x.ofLp 1 := by
  constructor <;>
    simp [proj₀FinTwo, proj₁FinTwo, InnerProductSpace.rankOne_apply, inner_e₀FinTwo,
      inner_e₁FinTwo, e₀FinTwo, e₁FinTwo, mul_comm]

private lemma norm_sq_finTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]

private lemma norm_diag_finTwo (c₀ c₁ : ℂ) :
    ‖c₀ • proj₀FinTwo + c₁ • proj₁FinTwo‖ = max ‖c₀‖ ‖c₁‖ := by
  set D := c₀ • proj₀FinTwo + c₁ • proj₁FinTwo
  refine le_antisymm (D.opNorm_le_bound (by positivity) fun x ↦ ?_) (max_le ?_ ?_)
  · have hcoord := diag_finTwo_apply c₀ c₁ x
    have hD_sq : ‖D x‖ ^ 2 ≤ (max ‖c₀‖ ‖c₁‖ * ‖x‖) ^ 2 := by
      rw [norm_sq_finTwo (D x), hcoord.1, hcoord.2, norm_mul, norm_mul, mul_pow, mul_pow,
        mul_pow, norm_sq_finTwo x]
      have hc₀ : ‖c₀‖ ^ 2 ≤ max ‖c₀‖ ‖c₁‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
      have hc₁ : ‖c₁‖ ^ 2 ≤ max ‖c₀‖ ‖c₁‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
      nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
    exact (Real.le_sqrt_of_sq_le hD_sq).trans_eq (Real.sqrt_sq (by positivity))
  · have h := D.le_opNorm e₀FinTwo
    have hDe₀ : D e₀FinTwo = c₀ • e₀FinTwo := by
      simp only [D, add_apply, smul_apply, proj₀FinTwo, proj₁FinTwo,
        InnerProductSpace.rankOne_apply, inner_e₀_e₀, inner_e₁_e₀, one_smul, zero_smul,
        smul_zero, add_zero]
    rwa [hDe₀, norm_smul, norm_e₀FinTwo, mul_one, mul_one] at h
  · have h := D.le_opNorm e₁FinTwo
    have hDe₁ : D e₁FinTwo = c₁ • e₁FinTwo := by
      simp only [D, add_apply, smul_apply, proj₀FinTwo, proj₁FinTwo,
        InnerProductSpace.rankOne_apply, inner_e₀_e₁, inner_e₁_e₁, one_smul, zero_smul,
        smul_zero, zero_add]
    rwa [hDe₁, norm_smul, norm_e₁FinTwo, mul_one, mul_one] at h

private lemma numericalRadius_diag_finTwo (c₀ c₁ : ℂ) :
    (c₀ • proj₀FinTwo + c₁ • proj₁FinTwo).numericalRadius = max ‖c₀‖ ‖c₁‖ := by
  set D := c₀ • proj₀FinTwo + c₁ • proj₁FinTwo
  have hinner : ∀ x : EuclideanSpace ℂ (Fin 2),
      ⟪x, D x⟫_ℂ = c₀ * ((‖x.ofLp 0‖ ^ 2 : ℝ) : ℂ) + c₁ * ((‖x.ofLp 1‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    simp only [D, add_apply, smul_apply, proj₀FinTwo, proj₁FinTwo,
      InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
      ← inner_conj_symm x e₀FinTwo, ← inner_conj_symm x e₁FinTwo, inner_e₀FinTwo, inner_e₁FinTwo]
    rw [mul_comm (x.ofLp 0), RCLike.conj_mul, mul_comm (x.ofLp 1), RCLike.conj_mul,
      Complex.ofReal_pow, Complex.ofReal_pow]
    rfl
  refine le_antisymm ((D.numericalRadius_le_iff (by positivity)).mpr fun x hx ↦ ?_) (max_le ?_ ?_)
  · rw [hinner x]
    have hx_sq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = 1 := by
      rw [← norm_sq_finTwo x, hx, one_pow]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have h₀ := mul_le_mul_of_nonneg_right (le_max_left ‖c₀‖ ‖c₁‖) (sq_nonneg ‖x.ofLp 0‖)
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right ‖c₀‖ ‖c₁‖) (sq_nonneg ‖x.ofLp 1‖)
    have hsum : max ‖c₀‖ ‖c₁‖ * ‖x.ofLp 0‖ ^ 2 + max ‖c₀‖ ‖c₁‖ * ‖x.ofLp 1‖ ^ 2 =
        max ‖c₀‖ ‖c₁‖ := by linear_combination max ‖c₀‖ ‖c₁‖ * hx_sq
    linarith
  · have h := D.norm_inner_apply_self_le_numericalRadius e₀FinTwo
    rw [hinner e₀FinTwo, norm_e₀FinTwo, one_pow, mul_one] at h
    simpa [e₀FinTwo] using h
  · have h := D.norm_inner_apply_self_le_numericalRadius e₁FinTwo
    rw [hinner e₁FinTwo, norm_e₁FinTwo, one_pow, mul_one] at h
    simpa [e₁FinTwo] using h

private lemma proj_and_shift_props :
    proj₀FinTwo† = proj₀FinTwo ∧ proj₀FinTwo.modulus = proj₀FinTwo ∧
      proj₀FinTwo ^ 2 = proj₀FinTwo ∧ ‖proj₀FinTwo‖ = 1 ∧
      proj₁FinTwo† = proj₁FinTwo ∧ proj₁FinTwo ^ 2 = proj₁FinTwo ∧ ‖proj₁FinTwo‖ = 1 ∧
      jordanShiftFinTwo.modulus = proj₁FinTwo ∧ (jordanShiftFinTwo†).modulus = proj₀FinTwo := by
  have hP₀_sq : proj₀FinTwo ^ 2 = proj₀FinTwo := by
    rw [sq, mul_def, proj₀FinTwo, rankOne_comp_rankOne, inner_e₀_e₀, one_smul]
  have hP₁_sq : proj₁FinTwo ^ 2 = proj₁FinTwo := by
    rw [sq, mul_def, proj₁FinTwo, rankOne_comp_rankOne, inner_e₁_e₁, one_smul]
  have hJadj : jordanShiftFinTwo† = InnerProductSpace.rankOne ℂ e₁FinTwo e₀FinTwo := by
    rw [jordanShiftFinTwo_def, InnerProductSpace.adjoint_rankOne]
  refine ⟨by rw [proj₀FinTwo, InnerProductSpace.adjoint_rankOne],
    (InnerProductSpace.isPositive_rankOne_self e₀FinTwo).modulus_eq, hP₀_sq,
    by rw [proj₀FinTwo, InnerProductSpace.norm_rankOne, norm_e₀FinTwo, mul_one],
    by rw [proj₁FinTwo, InnerProductSpace.adjoint_rankOne], hP₁_sq,
    by rw [proj₁FinTwo, InnerProductSpace.norm_rankOne, norm_e₁FinTwo, mul_one],
    (eq_modulus_iff.mpr ⟨InnerProductSpace.isPositive_rankOne_self e₁FinTwo, ?_⟩).symm,
    (eq_modulus_iff.mpr ⟨InnerProductSpace.isPositive_rankOne_self e₀FinTwo, ?_⟩).symm⟩
  · rw [← proj₁FinTwo, ← mul_def, ← sq, hP₁_sq, hJadj, jordanShiftFinTwo_def,
      rankOne_comp_rankOne, inner_e₀_e₀, one_smul, proj₁FinTwo]
  · rw [← proj₀FinTwo, ← mul_def, ← sq, hP₀_sq, adjoint_adjoint, hJadj, jordanShiftFinTwo_def,
      rankOne_comp_rankOne, inner_e₁_e₁, one_smul, proj₀FinTwo]

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for which the Cartesian-modulus upper bound on
`euclideanOpNormPair A B ^ 2` is strictly smaller than the operator-norm-of-moduli upper bound
(`√√2 < √(3 / 2)`). -/
theorem exists_thm26_rhs_lt_thm25_rhs_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ 0 ∧ B ≠ 0 ∧
      √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
          ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
        (A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius *
          (B ∘L A†).numericalRadius) <
      √(‖(‖A‖ ^ 2) • A.modulus ^ 2 + (‖B‖ ^ 2) • B.modulus ^ 2‖ +
        (1 / 2) * ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ *
          (A† ∘L B).numericalRadius) := by
  obtain ⟨hP₀_adj, hP₀_mod, hP₀_sq, hP₀_norm, _, hP₁_sq, _, hJ_mod, hJa_mod⟩ :=
    proj_and_shift_props
  have hP₀_ne : proj₀FinTwo ≠ 0 := fun h ↦ by rw [h, norm_zero] at hP₀_norm; norm_num at hP₀_norm
  have hBA : jordanShiftFinTwo ∘L proj₀FinTwo = 0 := by
    rw [jordanShiftFinTwo_def, proj₀FinTwo, rankOne_comp_rankOne, inner_e₁_e₀, zero_smul]
  have hAB : proj₀FinTwo ∘L jordanShiftFinTwo = jordanShiftFinTwo := by
    rw [proj₀FinTwo, jordanShiftFinTwo_def, rankOne_comp_rankOne, inner_e₀_e₀, one_smul]
  refine ⟨proj₀FinTwo, jordanShiftFinTwo, hP₀_ne, jordanShiftFinTwo_ne_zero, ?_⟩
  rw [hP₀_adj, hP₀_mod, hJ_mod, hJa_mod, hP₀_sq, hP₁_sq, hP₀_norm, norm_jordanShiftFinTwo,
    hBA, hAB, numericalRadius_zero, numericalRadius_jordanShiftFinTwo, one_pow, one_smul,
    one_smul, mul_zero, add_zero]
  have hw₁ : (proj₀FinTwo + Complex.I • proj₁FinTwo).numericalRadius = 1 := by
    have h := numericalRadius_diag_finTwo 1 Complex.I
    rwa [one_smul, norm_one, Complex.norm_I, max_self] at h
  have hw₂ : (proj₀FinTwo + Complex.I • proj₀FinTwo).numericalRadius = √2 := by
    have heq : proj₀FinTwo + Complex.I • proj₀FinTwo =
        (1 + Complex.I) • proj₀FinTwo + (0 : ℂ) • proj₁FinTwo := by
      rw [add_smul, one_smul, zero_smul, add_zero]
    have hn1I : ‖(1 : ℂ) + Complex.I‖ = √2 := by
      have h := Complex.norm_add_mul_I 1 1
      rwa [Complex.ofReal_one, one_mul, show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num] at h
    rw [heq, numericalRadius_diag_finTwo, hn1I, norm_zero, max_eq_left (Real.sqrt_nonneg 2)]
  have hn₁ : ‖proj₀FinTwo + proj₁FinTwo‖ = 1 := by
    have h := norm_diag_finTwo 1 1
    rwa [one_smul, one_smul, norm_one, max_self] at h
  have hn₂ : ‖proj₀FinTwo + proj₀FinTwo‖ = 2 := by
    have heq : proj₀FinTwo + proj₀FinTwo = (2 : ℂ) • proj₀FinTwo + (0 : ℂ) • proj₁FinTwo := by
      rw [two_smul, zero_smul, add_zero]
    rw [heq, norm_diag_finTwo, norm_zero]; norm_num
  rw [hw₁, hw₂, hn₁, hn₂, one_mul]
  refine Real.sqrt_lt_sqrt (Real.sqrt_nonneg 2) ?_
  have hlt : √2 < (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = √((3 / 2 : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for which the operator-norm-of-moduli upper
bound on `euclideanOpNormPair A B ^ 2` is strictly smaller than the Cartesian-modulus upper bound
(`√(17 / 16) < √(√17 / 4 + √5 / 8)`). -/
theorem exists_thm25_rhs_lt_thm26_rhs_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ 0 ∧ B ≠ 0 ∧
      √(‖(‖A‖ ^ 2) • A.modulus ^ 2 + (‖B‖ ^ 2) • B.modulus ^ 2‖ +
        (1 / 2) * ‖A.modulus + B.modulus‖ * ‖(A†).modulus + (B†).modulus‖ *
          (A† ∘L B).numericalRadius) <
      √((A.modulus ^ 2 + Complex.I • B.modulus ^ 2).numericalRadius *
          ((A†).modulus ^ 2 + Complex.I • (B†).modulus ^ 2).numericalRadius +
        (A.modulus + Complex.I • B.modulus).numericalRadius *
          ((A†).modulus + Complex.I • (B†).modulus).numericalRadius *
          (B ∘L A†).numericalRadius) := by
  obtain ⟨_, _, hP₀_sq, _, _, hP₁_sq, hP₁_norm, hJ_mod, hJa_mod⟩ := proj_and_shift_props
  set A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℝ) • proj₁FinTwo
  have hA_c : A = (1 / 2 : ℂ) • proj₁FinTwo := by
    dsimp only [A]; rw [← Complex.coe_smul]; norm_num
  have hA_pos : A.IsPositive := by
    dsimp only [A]; rw [← Complex.coe_smul]
    exact (InnerProductSpace.isPositive_rankOne_self e₁FinTwo).smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hA_adj : A† = A := hA_pos.isSelfAdjoint.adjoint_eq
  have hA_mod : A.modulus = A := hA_pos.modulus_eq
  have hA_norm : ‖A‖ = 1 / 2 := by rw [norm_smul, hP₁_norm, mul_one]; norm_num
  have hA_ne : A ≠ 0 := fun h ↦ by rw [h, norm_zero] at hA_norm; norm_num at hA_norm
  have hA_sq : A ^ 2 = (1 / 4 : ℂ) • proj₁FinTwo := by
    rw [hA_c, smul_pow, hP₁_sq]; norm_num
  have hAB : A ∘L jordanShiftFinTwo = 0 := by
    rw [hA_c, smul_comp, proj₁FinTwo, jordanShiftFinTwo_def, rankOne_comp_rankOne, inner_e₁_e₀,
      zero_smul, smul_zero]
  have hBA : jordanShiftFinTwo ∘L A = (1 / 2 : ℂ) • jordanShiftFinTwo := by
    rw [hA_c, comp_smul, jordanShiftFinTwo_def, proj₁FinTwo, rankOne_comp_rankOne, inner_e₁_e₁,
      one_smul]
  refine ⟨A, jordanShiftFinTwo, hA_ne, jordanShiftFinTwo_ne_zero, ?_⟩
  rw [hA_adj, hA_mod, hJ_mod, hJa_mod, hA_sq, hP₀_sq, hP₁_sq, hA_norm, norm_jordanShiftFinTwo,
    hAB, hBA, numericalRadius_zero, numericalRadius_smul, numericalRadius_jordanShiftFinTwo,
    mul_zero, add_zero, one_pow, one_smul]
  have hn_lhs : ‖((1 / 2 : ℝ) ^ 2) • ((1 / 4 : ℂ) • proj₁FinTwo) + proj₁FinTwo‖ = 17 / 16 := by
    have heq : ((1 / 2 : ℝ) ^ 2) • ((1 / 4 : ℂ) • proj₁FinTwo) + proj₁FinTwo =
        (0 : ℂ) • proj₀FinTwo + (17 / 16 : ℂ) • proj₁FinTwo := by
      ext x i
      simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, ← Complex.coe_smul,
        smul_eq_mul, zero_mul, zero_add]
      push_cast; ring
    rw [heq, norm_diag_finTwo, norm_zero]; norm_num
  have hw₁ : ((1 / 4 : ℂ) • proj₁FinTwo + Complex.I • proj₁FinTwo).numericalRadius =
      √(17 / 16) := by
    have heq : (1 / 4 : ℂ) • proj₁FinTwo + Complex.I • proj₁FinTwo =
        (0 : ℂ) • proj₀FinTwo + ((1 / 4 : ℂ) + Complex.I) • proj₁FinTwo := by
      rw [add_smul, zero_smul, zero_add]
    have hn : ‖(1 / 4 : ℂ) + Complex.I‖ = √(17 / 16) := by
      have h := Complex.norm_add_mul_I (1 / 4) 1
      rwa [Complex.ofReal_one, one_mul, show (1 / 4 : ℝ) ^ 2 + 1 ^ 2 = 17 / 16 by norm_num,
        show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by push_cast; rfl] at h
    rw [heq, numericalRadius_diag_finTwo, norm_zero, hn, max_eq_right (Real.sqrt_nonneg _)]
  have hw₂ : ((1 / 4 : ℂ) • proj₁FinTwo + Complex.I • proj₀FinTwo).numericalRadius = 1 := by
    rw [add_comm, numericalRadius_diag_finTwo, Complex.norm_I]; norm_num
  have hw₃ : (A + Complex.I • proj₁FinTwo).numericalRadius = √(5 / 4) := by
    have heq : A + Complex.I • proj₁FinTwo =
        (0 : ℂ) • proj₀FinTwo + ((1 / 2 : ℂ) + Complex.I) • proj₁FinTwo := by
      rw [hA_c, add_smul, zero_smul, zero_add]
    have hn : ‖(1 / 2 : ℂ) + Complex.I‖ = √(5 / 4) := by
      have h := Complex.norm_add_mul_I (1 / 2) 1
      rwa [Complex.ofReal_one, one_mul, show (1 / 2 : ℝ) ^ 2 + 1 ^ 2 = 5 / 4 by norm_num,
        show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] at h
    rw [heq, numericalRadius_diag_finTwo, norm_zero, hn, max_eq_right (Real.sqrt_nonneg _)]
  have hw₄ : (A + Complex.I • proj₀FinTwo).numericalRadius = 1 := by
    rw [hA_c, add_comm, numericalRadius_diag_finTwo, Complex.norm_I]; norm_num
  rw [hn_lhs, hw₁, hw₂, hw₃, hw₄]
  have h17 : (1 : ℝ) < √(17 / 16) := by
    rw [show (1 : ℝ) = √1 by norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have h5 : (1 : ℝ) < √(5 / 4) := by
    rw [show (1 : ℝ) = √1 by norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hn_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hn_half]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

end FinTwoIncomparability

end Papers.arxiv_2310_03966
