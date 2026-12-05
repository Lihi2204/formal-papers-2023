module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10387.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import PaperLib.AlgebraicGeometry.EllipticCurve.QuadraticTwistTrace
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre

/-!
# Legendre Elliptic Curves, Quadratic Twists, and Cross-Ratio Orbit

This module develops the elliptic-curve geometry underlying the finite-field AGM over fields `F`
with `-1` not a square (and in particular finite fields with `|F| ≡ 3 (mod 4)` and
characteristic `> 3`):

1. **Pair curves and Legendre symmetries**: the curve $E_{a,b} : y^2 = x(x - a^2)(x - b^2)$ is
   `F`-isomorphic to the Legendre curve $E_\lambda$ with $\lambda = b^2 / a^2$, and
   $E_\lambda \cong_F E_{1/\lambda}$ whenever $\lambda \in F^{\times 2} \setminus \{1\}$, while
   $E_{1-\lambda}$ is the nontrivial quadratic twist of $E_\lambda$.
2. **`j`-invariant orbit and exceptional values**: characterization of the six-element cross-ratio
   orbit for $j(E_\lambda)$, non-occurrence of $j = 0$ among square parameters, and exact
   characterization of $j = 1728$ ($\lambda \in \{2, 2^{-1}\}$, occurring iff $|F| \equiv 7
   \pmod 8$ and having Frobenius trace $0$).

## Main declarations

* `Papers.arxiv_2302_10387.pairCurve`: the pair curve $E_{a,b} : y^2 = x(x - a^2)(x - b^2)$.
* `Papers.arxiv_2302_10387.legendreCurve_inv_iso`,
  `Papers.arxiv_2302_10387.legendreCurve_inv_j`: $E_\lambda \cong_F E_{\lambda^{-1}}$ and
  $j(E_{\lambda^{-1}}) = j(E_\lambda)$ for square parameters $\lambda$.
* `Papers.arxiv_2302_10387.legendreCurve_one_sub_frobeniusTrace`:
  $a_q(E_{1-\lambda}) = -a_q(E_\lambda)$.
* `Papers.arxiv_2302_10387.legendreCurve_j_eq_iff`: six-element cross-ratio orbit of
  $j(E_\lambda)$.
* `Papers.arxiv_2302_10387.legendreCurve_j_ne_zero_of_squareParam` and
  `Papers.arxiv_2302_10387.legendreCurve_j_eq_1728_iff_of_squareParam`: exceptional $j$-values.

## Source correspondence

* Section 1 and Section 3 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` Section 3, Lemma 3.7
  `lem: lambdas`).

## Formalization Notes

See `README.md#formalization-notes` for Lemma 3.7 (`lem: lambdas`) at $t = 0, j \neq 1728$.
-/

public section

namespace Papers.arxiv_2302_10387

open Polynomial TauCeti TauCeti.BurnsideMass WeierstrassCurve

private theorem four_ne_zero_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (4 : F) ≠ 0 := by
  intro h4
  exact h2 (eq_zero_of_pow_eq_zero (show (2 : F) ^ 2 = 0 by linear_combination h4))

/-! ### Part 1: Pair curve `E_{a, b}` and Variable Changes on Legendre Curves -/

/-- The elliptic curve $E_{a, b} : y^2 = x(x - a^2)(x - b^2)$ attached to an admissible pair
`(a, b)`, realized as `TauCeti.freyCurve (v.a ^ 2) (-v.b ^ 2)`. -/
def pairCurve {F : Type*} [Field F] (v : AdmissiblePair F) : WeierstrassCurve F :=
  TauCeti.freyCurve (v.a ^ 2) (-v.b ^ 2)

theorem pairCurve_def {F : Type*} [Field F] (v : AdmissiblePair F) :
    pairCurve v = TauCeti.freyCurve (v.a ^ 2) (-v.b ^ 2) := by rfl

theorem isElliptic_pairCurve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    (pairCurve v).IsElliptic := by
  rw [pairCurve_def, TauCeti.isElliptic_freyCurve_iff_ne_zero h2]
  refine ⟨pow_ne_zero 2 v.ha, neg_ne_zero.mpr (pow_ne_zero 2 v.hb), ?_⟩
  intro hsum
  have hsq : v.a ^ 2 = v.b ^ 2 := by linear_combination hsum
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact v.hne h
  · exact v.hne_neg h

/-- Explicit variable change carrying `pairCurve v` to `legendreCurve v.legendreParam`. -/
theorem pairCurve_variableChange_legendreCurve {F : Type*} [Field F] (v : AdmissiblePair F) :
    (⟨Units.mk0 v.a v.ha, 0, 0, 0⟩ : VariableChange F) • pairCurve v =
      legendreCurve v.legendreParam := by
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, pairCurve_def, legendreCurve_a₁, legendreCurve_a₂, legendreCurve_a₃,
    legendreCurve_a₄, legendreCurve_a₆, TauCeti.freyCurve_a₁, TauCeti.freyCurve_a₂,
    TauCeti.freyCurve_a₃, TauCeti.freyCurve_a₄, TauCeti.freyCurve_a₆,
    AdmissiblePair.legendreParam_def, Units.val_inv_eq_inv_val, Units.val_mk0]
  · ring
  · field_simp [v.ha]; ring
  · ring
  · field_simp [v.ha]; ring
  · ring

theorem pairCurve_frobeniusTrace {F : Type*} [Field F] [Finite F] (v : AdmissiblePair F) :
    (pairCurve v).frobeniusTrace = (legendreCurve v.legendreParam).frobeniusTrace := by
  rw [← pairCurve_variableChange_legendreCurve v, variableChange_frobeniusTrace]

theorem pairCurve_j {F : Type*} [Field F] (v : AdmissiblePair F)
    [(pairCurve v).IsElliptic] [(legendreCurve v.legendreParam).IsElliptic] :
    (pairCurve v).j = (legendreCurve v.legendreParam).j := by
  have hC := pairCurve_variableChange_legendreCurve v
  have hj := variableChange_j (pairCurve v) (⟨Units.mk0 v.a v.ha, 0, 0, 0⟩ : VariableChange F)
  simpa [hC] using hj.symm

theorem pairCurve_isoClass {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    Quotient.mk (isoSetoid F) ⟨pairCurve v, isElliptic_pairCurve h2 v⟩ = pairIsoClass h2 v := by
  rw [pairIsoClass_def, legendreIsoClass_def]
  exact Quotient.sound ⟨⟨Units.mk0 v.a v.ha, 0, 0, 0⟩, pairCurve_variableChange_legendreCurve v⟩

/-- For `lam = c ^ 2` with `c ≠ 0`, scaling by `u = c` carries `E_λ` to `E_{λ⁻¹}`. -/
theorem legendreCurve_inv_variableChange {F : Type*} [Field F] {lam c : F}
    (hc : c ≠ 0) (hlam : lam = c ^ 2) :
    (⟨Units.mk0 c hc, 0, 0, 0⟩ : VariableChange F) • legendreCurve lam = legendreCurve lam⁻¹ := by
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, legendreCurve_a₁, legendreCurve_a₂, legendreCurve_a₃, legendreCurve_a₄,
    legendreCurve_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, hlam]
  · ring
  · field_simp [hc]; ring
  · ring
  · field_simp [hc]; ring
  · ring

theorem legendreCurve_inv_iso {F : Type*} [Field F] {lam : F} (hlam : lam ∈ squareParams F) :
    ∃ C : VariableChange F, C • legendreCurve lam = legendreCurve lam⁻¹ := by
  rcases (mem_squareParams.mp hlam) with ⟨⟨c, hc_eq⟩, h0, _⟩
  have hc : c ≠ 0 := by
    intro hzero; apply h0; rw [hc_eq, hzero, mul_zero]
  exact ⟨⟨Units.mk0 c hc, 0, 0, 0⟩, legendreCurve_inv_variableChange hc (by rw [hc_eq, sq])⟩

theorem inv_mem_squareParams {F : Type*} [Field F] {lam : F} (hlam : lam ∈ squareParams F) :
    lam⁻¹ ∈ squareParams F := by
  rcases mem_squareParams.mp hlam with ⟨⟨c, hc⟩, h0, h1⟩
  exact mem_squareParams.mpr
    ⟨⟨c⁻¹, by rw [hc, mul_inv]⟩, inv_ne_zero h0, fun h ↦ h1 (inv_eq_one.mp h)⟩

theorem legendreCurve_inv_j {F : Type*} [Field F] {lam : F}
    (hlam : lam ∈ squareParams F)
    [(legendreCurve lam).IsElliptic] [(legendreCurve lam⁻¹).IsElliptic] :
    (legendreCurve lam⁻¹).j = (legendreCurve lam).j := by
  obtain ⟨C, hC⟩ := legendreCurve_inv_iso hlam
  have hq2 :
      Quotient.mk (isoSetoid F) ⟨legendreCurve lam, inferInstance⟩ =
        Quotient.mk (isoSetoid F) ⟨legendreCurve lam⁻¹, inferInstance⟩ :=
    Quotient.sound ⟨C, hC⟩
  have := congrArg IsoClass.j hq2
  simpa only [IsoClass.j_mk] using this.symm

theorem legendreCurve_inv_frobeniusTrace {F : Type*} [Field F] [Finite F] {lam : F}
    (hlam : lam ∈ squareParams F) :
    (legendreCurve lam⁻¹).frobeniusTrace = (legendreCurve lam).frobeniusTrace := by
  obtain ⟨C, hC⟩ := legendreCurve_inv_iso hlam
  rw [← hC, variableChange_frobeniusTrace]

theorem legendreIsoClass_inv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {lam : F}
    (hlam : lam ∈ squareParams F) :
    legendreIsoClass h2 (mem_squareParams.mp (inv_mem_squareParams hlam)).2.1
        (mem_squareParams.mp (inv_mem_squareParams hlam)).2.2 =
      legendreIsoClass h2 (mem_squareParams.mp hlam).2.1 (mem_squareParams.mp hlam).2.2 := by
  rw [legendreIsoClass_def, legendreIsoClass_def]
  symm
  exact Quotient.sound (legendreCurve_inv_iso hlam)

@[simp]
theorem pairIsoClass_swap {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    pairIsoClass h2 v.swap = pairIsoClass h2 v := by
  have hmem : v.legendreParam ∈ squareParams F :=
    mem_squareParams.mpr
      ⟨v.legendreParam_isSquare, v.legendreParam_ne_zero, v.legendreParam_ne_one⟩
  have h := legendreIsoClass_inv h2 hmem
  rw [pairIsoClass_def, pairIsoClass_def]
  simpa only [AdmissiblePair.legendreParam_swap] using h

/-- For any `lam` in a field with `2 ≠ 0`, `E_{1 - lam}` is `F`-isomorphic to the explicit
quadratic twist `(legendreCurve lam).quadraticTwistOf 0 (1 / 4)`. -/
theorem legendreCurve_one_sub_variableChange_quadraticTwistOf {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (lam : F) :
    (⟨1, -1, 0, 0⟩ : VariableChange F) • (legendreCurve lam).quadraticTwistOf 0 (1 / 4 : F) =
      legendreCurve (1 - lam) := by
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_two_ne_zero h2
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
    a₄_quadraticTwistOf, a₆_quadraticTwistOf, legendreCurve_a₁, legendreCurve_a₂,
    legendreCurve_a₃, legendreCurve_a₄, legendreCurve_a₆, inv_one, Units.val_one]
  · ring
  · field_simp [h4]; ring
  · ring
  · field_simp [h4]; ring
  · field_simp [h4]; ring

/-- When `-1` is not a square in `F`, the quadratic polynomial `X^2 + 1/4` has no root in `F`. -/
private theorem not_exists_isRoot_quad_quarter {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) :
    ¬ ∃ r : F, (X ^ 2 - C (0 : F) * X + C (1 / 4 : F)).IsRoot r := by
  rintro ⟨r, hr⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_two_ne_zero h2
  simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, zero_mul,
    sub_zero] at hr
  apply hnsq
  refine ⟨2 * r, ?_⟩
  have hr4 : 4 * r ^ 2 + 1 = 0 := by
    have hmul : 4 * (r ^ 2 + 1 / 4) = 0 := by rw [hr, mul_zero]
    have h4inv : (4 : F) * (1 / 4 : F) = 1 := by field_simp [h4]
    linear_combination hmul - h4inv
  linear_combination -hr4

private theorem exists_quadraticTwist_eq_one_sub.{u} {F : Type u} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) (lam : F) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Algebra.IsQuadraticExtension F L)
      (_ : Algebra.IsSeparable F L) (C : VariableChange F),
      C • (legendreCurve lam).quadraticTwist L = legendreCurve (1 - lam) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_two_ne_zero h2
  have hD : (0 : F) ^ 2 - 4 * (1 / 4 : F) ≠ 0 := by
    have : (0 : F) ^ 2 - 4 * (1 / 4 : F) = -1 := by field_simp [h4]; ring
    rw [this]; exact neg_ne_zero.mpr one_ne_zero
  have hroot : ∀ r : F, ¬ (X ^ 2 + C (1 / 4 : F)).IsRoot r := by
    intro r hr
    apply not_exists_isRoot_quad_quarter hnsq
    exact ⟨r, by simpa only [map_zero, zero_mul, sub_zero] using hr⟩
  set f : F[X] := X ^ 2 + C (1 / 4 : F)
  have hf_eq : f = X ^ 2 + C (0 : F) * X + C (1 / 4 : F) := by simp [f]
  have hf_monic : f.Monic := by rw [hf_eq]; monicity!
  have hf_deg : f.natDegree = 2 := by rw [hf_eq]; compute_degree!
  have hirr : Irreducible f :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hf_deg]; decide) hroot
  have : Fact (Irreducible f) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hf_monic.ne_zero
  have hmin : minpoly F (AdjoinRoot.root f) = f :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hf_monic
  have : Algebra.IsQuadraticExtension F (AdjoinRoot f) :=
    { finrank_eq_two' := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_deg] }
  have hθ : AdjoinRoot.root f ∉ Set.range (algebraMap F (AdjoinRoot f)) := by
    rintro ⟨c, hc⟩
    refine hroot c ((map_eq_zero_iff _ (algebraMap F (AdjoinRoot f)).injective).mp ?_)
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hc, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hsep : IsSeparable F (AdjoinRoot.root f) := by
    have hdisc : IsUnit (discrim (1 : F) 0 (1 / 4)) :=
      isUnit_iff_ne_zero.mpr (by rw [discrim, mul_one]; exact hD)
    rw [IsSeparable, hmin, hf_eq]
    simpa using separable_quadratic_of_isUnit_discrim hdisc
  have : Algebra.IsSeparable F (AdjoinRoot f) := by
    have :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F (AdjoinRoot f)).mpr hsep
    rw [IntermediateField.adjoin_root_eq_top] at this
    exact .of_algHom F _ IntermediateField.topEquiv.symm.toAlgHom
  have hθeq : AdjoinRoot.root f ^ 2 + algebraMap F (AdjoinRoot f) 0 * AdjoinRoot.root f +
      algebraMap F (AdjoinRoot f) (1 / 4 : F) = 0 := by
    have h := AdjoinRoot.mk_self (f := f)
    rw [← AdjoinRoot.aeval_eq] at h
    simpa only [f, map_zero, zero_mul, add_zero, map_add, map_pow, aeval_X, aeval_C] using h
  obtain ⟨C₁, hC₁⟩ := (legendreCurve lam).exists_smul_quadraticTwist_eq hθ
  rw [_root_.Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero hθ hθeq,
    neg_zero,
    _root_.Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hθ hθeq] at hC₁
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance,
    (⟨1, -1, 0, 0⟩ : VariableChange F) * C₁, ?_⟩
  rw [mul_smul, hC₁, legendreCurve_one_sub_variableChange_quadraticTwistOf h2 lam]

/-- When `-1` is not a square in a finite field `F`, `a_q(E_{1 - lam}) = -a_q(E_lam)`. -/
theorem legendreCurve_one_sub_frobeniusTrace {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (legendreCurve (1 - lam)).frobeniusTrace = -(legendreCurve lam).frobeniusTrace := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_two_ne_zero h2
  have hD : (0 : F) ^ 2 - 4 * (1 / 4 : F) ≠ 0 := by
    have : (0 : F) ^ 2 - 4 * (1 / 4 : F) = -1 := by field_simp [h4]; ring
    rw [this]; exact neg_ne_zero.mpr one_ne_zero
  rw [← legendreCurve_one_sub_variableChange_quadraticTwistOf h2 lam,
    variableChange_frobeniusTrace]
  exact (legendreCurve lam).frobeniusTrace_quadraticTwistOf_of_not_exists_isRoot hD
    (not_exists_isRoot_quad_quarter hnsq)

/-- When `-1` is not a square and `j(E_lam) ∉ {0, 1728}`, `E_{1 - lam}` is not `F`-isomorphic to
`E_lam`. -/
theorem legendreCurve_one_sub_not_iso {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hj0 : let _ := isElliptic_legendreCurve (two_ne_zero_of_not_isSquare_neg_one hnsq) h0 h1
      (legendreCurve lam).j ≠ 0)
    (hj1728 : let _ := isElliptic_legendreCurve (two_ne_zero_of_not_isSquare_neg_one hnsq) h0 h1
      (legendreCurve lam).j ≠ 1728) :
    ¬ ∃ C : VariableChange F, C • legendreCurve (1 - lam) = legendreCurve lam := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  obtain ⟨L, _, _, _, _, C₀, hC₀⟩ := exists_quadraticTwist_eq_one_sub hnsq lam
  rintro ⟨C, hC⟩
  apply (legendreCurve lam).not_exists_smul_quadraticTwist_eq L hj0 hj1728
  exact ⟨C * C₀, by rw [mul_smul, hC₀, hC]⟩

/-- For any `lam ≠ 0`, `(lam - 1) / lam = 1 - lam⁻¹`. -/
theorem sub_one_div_eq_one_sub_inv {F : Type*} [Field F] {lam : F} (h0 : lam ≠ 0) :
    (lam - 1) / lam = 1 - lam⁻¹ := by
  field_simp [h0]

/-- When `1 - lam` is a nonzero square, `E_{1 - lam} ≅_F E_{(1 - lam)⁻¹}`. -/
theorem legendreCurve_one_sub_inv_iso {F : Type*} [Field F] {lam : F}
    (h1lam : 1 - lam ∈ squareParams F) :
    ∃ C : VariableChange F, C • legendreCurve (1 - lam) = legendreCurve (1 - lam)⁻¹ :=
  legendreCurve_inv_iso h1lam

/-- When `lam` and `(lam - 1) / lam` are square parameters, `E_{(lam - 1) / lam}` is
`F`-isomorphic to `E_{lam / (lam - 1)}` and to `E_{1 - lam⁻¹}`. -/
theorem legendreCurve_sub_one_div_iso_div_sub_one {F : Type*} [Field F] {lam : F}
    (h0 : lam ≠ 0) (h1 : lam ≠ 1) (hsq : IsSquare ((lam - 1) / lam)) :
    ∃ C : VariableChange F, C • legendreCurve ((lam - 1) / lam) =
      legendreCurve (lam / (lam - 1)) := by
  have hmem : (lam - 1) / lam ∈ squareParams F :=
    mem_squareParams.mpr ⟨hsq, div_ne_zero (sub_ne_zero.mpr h1) h0, fun h ↦ by
      have : lam - 1 = lam := (div_eq_one_iff_eq h0).mp h
      exact one_ne_zero (by linear_combination -this)⟩
  obtain ⟨C, hC⟩ := legendreCurve_inv_iso hmem
  rw [inv_div] at hC
  exact ⟨C, hC⟩

/-! ### Part 2: `j`-Invariant Orbit and Exceptional Values `j = 0, 1728` -/

/-- Six-element cross-ratio characterization of equal `j`-invariants for Legendre curves. -/
theorem legendreCurve_j_eq_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {lam₁ lam₂ : F} (h₁0 : lam₁ ≠ 0) (h₁1 : lam₁ ≠ 1) (h₂0 : lam₂ ≠ 0) (h₂1 : lam₂ ≠ 1)
    [(legendreCurve lam₁).IsElliptic] [(legendreCurve lam₂).IsElliptic] :
    (legendreCurve lam₁).j = (legendreCurve lam₂).j ↔
      lam₂ ∈ ({lam₁, lam₁⁻¹, 1 - lam₁, (1 - lam₁)⁻¹, lam₁ / (lam₁ - 1),
        (lam₁ - 1) / lam₁} : Set F) := by
  have hd₁ : lam₁ ^ 2 * (lam₁ - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h₁0) (pow_ne_zero 2 (sub_ne_zero.mpr h₁1))
  have hd₂ : lam₂ ^ 2 * (lam₂ - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h₂0) (pow_ne_zero 2 (sub_ne_zero.mpr h₂1))
  have h256 : (256 : F) ≠ 0 := by
    have : (256 : F) = (2 : F) ^ 8 := by norm_num
    rw [this]; exact pow_ne_zero 8 h2
  have h1sub : 1 - lam₁ ≠ 0 := sub_ne_zero.mpr h₁1.symm
  have hsub1 : lam₁ - 1 ≠ 0 := sub_ne_zero.mpr h₁1
  have hpoly :
      (lam₁ ^ 2 - lam₁ + 1) ^ 3 * (lam₂ ^ 2 * (lam₂ - 1) ^ 2) -
        (lam₂ ^ 2 - lam₂ + 1) ^ 3 * (lam₁ ^ 2 * (lam₁ - 1) ^ 2) =
      (lam₂ - lam₁) * (lam₁ * lam₂ - 1) * (lam₂ - (1 - lam₁)) *
        ((1 - lam₁) * lam₂ - 1) * ((lam₁ - 1) * lam₂ - lam₁) *
        (lam₁ * lam₂ - (lam₁ - 1)) := by
    ring
  rw [legendreCurve_j, legendreCurve_j]
  constructor
  · intro hj
    have hcross :
        256 * (lam₁ ^ 2 - lam₁ + 1) ^ 3 * (lam₂ ^ 2 * (lam₂ - 1) ^ 2) =
          256 * (lam₂ ^ 2 - lam₂ + 1) ^ 3 * (lam₁ ^ 2 * (lam₁ - 1) ^ 2) := by
      have := (div_eq_div_iff hd₁ hd₂).mp hj
      linear_combination this
    have hdiff0 :
        (lam₁ ^ 2 - lam₁ + 1) ^ 3 * (lam₂ ^ 2 * (lam₂ - 1) ^ 2) -
          (lam₂ ^ 2 - lam₂ + 1) ^ 3 * (lam₁ ^ 2 * (lam₁ - 1) ^ 2) = 0 := by
      apply mul_left_cancel₀ h256
      linear_combination hcross
    rw [hpoly] at hdiff0
    simp only [mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hdiff0 ⊢
    rcases hdiff0 with (((((h | h) | h) | h) | h) | h)
    · left; exact sub_eq_zero.mp h
    · right; left
      apply mul_left_cancel₀ h₁0
      rw [mul_inv_cancel₀ h₁0]; linear_combination h
    · right; right; left; exact sub_eq_zero.mp h
    · right; right; right; left
      apply mul_left_cancel₀ h1sub
      rw [mul_inv_cancel₀ h1sub]; linear_combination h
    · right; right; right; right; left
      apply mul_left_cancel₀ hsub1
      rw [mul_div_cancel₀ _ hsub1]; linear_combination h
    · right; right; right; right; right
      apply mul_left_cancel₀ h₁0
      rw [mul_div_cancel₀ _ h₁0]; linear_combination h
  · intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [div_eq_div_iff hd₁ hd₂]
    suffices h0 :
        (lam₁ ^ 2 - lam₁ + 1) ^ 3 * (lam₂ ^ 2 * (lam₂ - 1) ^ 2) -
          (lam₂ ^ 2 - lam₂ + 1) ^ 3 * (lam₁ ^ 2 * (lam₁ - 1) ^ 2) = 0 by
      linear_combination 256 * h0
    rw [hpoly]
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · have : lam₁ * lam₁⁻¹ - 1 = 0 := by rw [mul_inv_cancel₀ h₁0, sub_self]
      simp [this]
    · simp
    · have : (1 - lam₁) * (1 - lam₁)⁻¹ - 1 = 0 := by rw [mul_inv_cancel₀ h1sub, sub_self]
      simp [this]
    · have : (lam₁ - 1) * (lam₁ / (lam₁ - 1)) - lam₁ = 0 := by
        rw [mul_div_cancel₀ _ hsub1, sub_self]
      simp [this]
    · have : lam₁ * ((lam₁ - 1) / lam₁) - (lam₁ - 1) = 0 := by
        rw [mul_div_cancel₀ _ h₁0, sub_self]
      simp [this]

/-- When `-1` is not a square in `F`, no square Legendre parameter `lam ∈ squareParams F` yields
`j(E_lam) = 0`. -/
theorem legendreCurve_j_ne_zero_of_squareParam {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F)
    [(legendreCurve lam).IsElliptic] :
    (legendreCurve lam).j ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  rcases mem_squareParams.mp hlam with ⟨⟨c, hc⟩, h0, h1⟩
  intro hj0
  rw [legendreCurve_j] at hj0
  have hd : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1))
  have hnum : 256 * (lam ^ 2 - lam + 1) ^ 3 = 0 := (div_eq_zero_iff.mp hj0).resolve_right hd
  have h256 : (256 : F) ≠ 0 := by
    have : (256 : F) = (2 : F) ^ 8 := by norm_num
    rw [this]; exact pow_ne_zero 8 h2
  have hquad : lam ^ 2 - lam + 1 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hnum).resolve_left h256)
  have hcube : lam ^ 3 = -1 := by linear_combination (lam + 1) * hquad
  apply hnsq
  refine ⟨c ^ 3, ?_⟩
  rw [← hcube, hc]
  ring

/-- In characteristic `≠ 2, 3`, `j(E_lam) = 1728` if and only if `lam ∈ {-1, 2, 2⁻¹}`. -/
theorem legendreCurve_j_eq_1728_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    [(legendreCurve lam).IsElliptic] :
    (legendreCurve lam).j = 1728 ↔ lam = -1 ∨ lam = 2 ∨ lam = 2⁻¹ := by
  have hd : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1))
  have h64 : (64 : F) ≠ 0 := by
    have : (64 : F) = (2 : F) ^ 6 := by norm_num
    rw [this]; exact pow_ne_zero 6 h2
  have _ := h3
  have hid :
      256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2) =
        64 * ((lam + 1) * (lam - 2) * (2 * lam - 1)) ^ 2 := by
    ring
  rw [legendreCurve_j, div_eq_iff hd]
  constructor
  · intro hj
    have hdiff : 256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2) = 0 := by
      linear_combination hj
    rw [hid] at hdiff
    have hprod : (lam + 1) * (lam - 2) * (2 * lam - 1) = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hdiff).resolve_left h64)
    simp only [mul_eq_zero] at hprod
    rcases hprod with (h | h) | h
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right
      apply mul_left_cancel₀ h2
      rw [mul_inv_cancel₀ h2]; linear_combination h
  · intro h
    suffices hdiff : 256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2) = 0 by
      linear_combination hdiff
    rw [hid]
    rcases h with rfl | rfl | rfl
    · ring
    · ring
    · have : (2 : F) * (2 : F)⁻¹ - 1 = 0 := by rw [mul_inv_cancel₀ h2, sub_self]
      rw [this]; ring

/-- When `-1` is not a square and `3 ≠ 0`, a square parameter `lam ∈ squareParams F` satisfies
`j(E_lam) = 1728` if and only if `lam = 2 ∨ lam = 2⁻¹`. -/
theorem legendreCurve_j_eq_1728_iff_of_squareParam {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0) {lam : F} (hlam : lam ∈ squareParams F)
    [(legendreCurve lam).IsElliptic] :
    (legendreCurve lam).j = 1728 ↔ lam = 2 ∨ lam = 2⁻¹ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  rcases mem_squareParams.mp hlam with ⟨hsq, h0, h1⟩
  rw [legendreCurve_j_eq_1728_iff h2 h3 h0 h1]
  constructor
  · rintro (rfl | h)
    · exact (hnsq hsq).elim
    · exact h
  · intro h; exact Or.inr h

/-- When `2 ≠ 0`, `E_2` is `F`-isomorphic to `E_{-1}`, so when `-1` is not a square over a finite
field, `a_q(E_2) = 0` and `a_q(E_{2⁻¹}) = 0`. -/
theorem legendreCurve_two_frobeniusTrace {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) :
    (legendreCurve (2 : F)).frobeniusTrace = 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have hneg1_ne_0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hneg1_ne_1 : (-1 : F) ≠ 1 := by
    intro h; exact h2 (by linear_combination -h)
  have hiso : (⟨1, 1, 0, 0⟩ : VariableChange F) • legendreCurve (2 : F) =
      legendreCurve (-1 : F) := by
    ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, legendreCurve_a₁, legendreCurve_a₂, legendreCurve_a₃, legendreCurve_a₄,
      legendreCurve_a₆, inv_one, Units.val_one] <;> ring
  have htr_eq : (legendreCurve (2 : F)).frobeniusTrace =
      (legendreCurve (-1 : F)).frobeniusTrace := by
    rw [← hiso, variableChange_frobeniusTrace]
  have htr_neg : (legendreCurve (2 : F)).frobeniusTrace =
      -(legendreCurve (-1 : F)).frobeniusTrace := by
    have h := legendreCurve_one_sub_frobeniusTrace hnsq hneg1_ne_0 hneg1_ne_1
    have h1sub : (1 : F) - (-1 : F) = 2 := by ring
    rwa [h1sub] at h
  omega

theorem legendreCurve_inv_two_frobeniusTrace {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (hsq2 : IsSquare (2 : F)) :
    (legendreCurve (2⁻¹ : F)).frobeniusTrace = 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have h2_ne_1 : (2 : F) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
  have hmem : (2 : F) ∈ squareParams F := mem_squareParams.mpr ⟨hsq2, h2, h2_ne_1⟩
  rw [legendreCurve_inv_frobeniusTrace hmem, legendreCurve_two_frobeniusTrace hnsq]

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)`, `2` is a square in `F` iff `|F| ≡ 7 (mod 8)`. -/
theorem isSquare_two_iff_card_mod_eight {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) :
    IsSquare (2 : F) ↔ Nat.card F % 8 = 7 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hq ⊢
  rw [FiniteField.isSquare_two_iff]
  omega

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)` and `3 ≠ 0`, any `lam ∈ squareParams F` with
`j(E_lam) = 1728` implies `|F| ≡ 7 (mod 8)` and `a_q(E_lam) = 0`. -/
theorem card_mod_eight_and_trace_zero_of_j_eq_1728 {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) (h3 : (3 : F) ≠ 0) {lam : F} (hlam : lam ∈ squareParams F)
    [(legendreCurve lam).IsElliptic] (hj : (legendreCurve lam).j = 1728) :
    Nat.card F % 8 = 7 ∧ (legendreCurve lam).frobeniusTrace = 0 := by
  have hnsq : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_card_mod_four hq
  rcases (legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hlam).mp hj with rfl | rfl
  · have hsq2 : IsSquare (2 : F) := (mem_squareParams.mp hlam).1
    exact ⟨(isSquare_two_iff_card_mod_eight hq).mp hsq2, legendreCurve_two_frobeniusTrace hnsq⟩
  · have hsq2 : IsSquare (2 : F) := by
      have hinv := (mem_squareParams.mp (inv_mem_squareParams hlam)).1
      simpa using hinv
    exact ⟨(isSquare_two_iff_card_mod_eight hq).mp hsq2,
      legendreCurve_inv_two_frobeniusTrace hnsq hsq2⟩

/-- Conversely, when `|F| ≡ 7 (mod 8)` and `3 ≠ 0`, both `2` and `2⁻¹` lie in `squareParams F`
and have `j = 1728` and Frobenius trace `0`. -/
theorem two_and_inv_two_mem_squareParams_of_mod_eight {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) (h3 : (3 : F) ≠ 0) :
    let hq4 : Nat.card F % 4 = 3 := by omega
    let h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four hq4
    ∃ (h2mem : (2 : F) ∈ squareParams F) (hinvmem : (2⁻¹ : F) ∈ squareParams F),
      (let _ := isElliptic_legendreCurve h2 (mem_squareParams.mp h2mem).2.1
        (mem_squareParams.mp h2mem).2.2
       (legendreCurve (2 : F)).j = 1728 ∧ (legendreCurve (2 : F)).frobeniusTrace = 0) ∧
      (let _ := isElliptic_legendreCurve h2 (mem_squareParams.mp hinvmem).2.1
        (mem_squareParams.mp hinvmem).2.2
       (legendreCurve (2⁻¹ : F)).j = 1728 ∧ (legendreCurve (2⁻¹ : F)).frobeniusTrace = 0) := by
  have hq4 : Nat.card F % 4 = 3 := by omega
  have hnsq : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_card_mod_four hq4
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four hq4
  have h2_ne_1 : (2 : F) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
  have hsq2 : IsSquare (2 : F) := (isSquare_two_iff_card_mod_eight hq4).mpr hq8
  have h2mem : (2 : F) ∈ squareParams F := mem_squareParams.mpr ⟨hsq2, h2, h2_ne_1⟩
  have hinvmem : (2⁻¹ : F) ∈ squareParams F := inv_mem_squareParams h2mem
  have _ : (legendreCurve (2 : F)).IsElliptic :=
    isElliptic_legendreCurve h2 h2 (fun h ↦ one_ne_zero (by linear_combination h))
  have _ : (legendreCurve (2⁻¹ : F)).IsElliptic :=
    isElliptic_legendreCurve h2 (mem_squareParams.mp hinvmem).2.1
      (mem_squareParams.mp hinvmem).2.2
  refine ⟨h2mem, hinvmem, ⟨?_, legendreCurve_two_frobeniusTrace hnsq⟩,
    ⟨?_, legendreCurve_inv_two_frobeniusTrace hnsq hsq2⟩⟩
  · exact (legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 h2mem).mpr (Or.inl rfl)
  · exact (legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hinvmem).mpr (Or.inr rfl)

end Papers.arxiv_2302_10387
