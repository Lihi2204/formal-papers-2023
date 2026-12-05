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

public import PaperLib.NumberTheory.ClassFieldHecke.SchoofCount
public import Papers.arxiv_2302_10387.Defs
public import Papers.arxiv_2302_10387.LegendreCurves
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre

/-!
# 2-Descent Characterization of Square Legendre Curves

This module proves that over a finite field `F` of cardinality `q ≡ 3 (mod 4)`, an elliptic curve
`E / F` is `F`-isomorphic to a Legendre curve `E_λ` with `λ ∈ Fˣ² \ {1}` if and only if `E` has
full rational `2`-torsion `E(F)[2] ≃+ ZMod 2 × ZMod 2` and `8 ∣ |E(F)|` (equivalently
`a_q(E) ≡ q + 1 (mod 8)`).

## Main declarations

* `Papers.arxiv_2302_10387.hasFullNTorsion_two_of_legendreCurve`: every Legendre curve `E_λ`
  has full rational `2`-torsion away from characteristic `2`.
* `Papers.arxiv_2302_10387.exists_point_order_four_of_squareParam`: for `λ ∈ Fˣ² \ {1}` and
  `-1` non-square, `E_λ(F)` contains an explicit point of exact order `4`.
* `Papers.arxiv_2302_10387.eight_dvd_pointCount_of_squareParam`: `8 ∣ |E_λ(F)|` for all
  `λ ∈ Fˣ² \ {1}`.
* `Papers.arxiv_2302_10387.mem_agmIsoClasses_iff`: 2-descent equivalence between
  `agmIsoClasses F h2 t` and `{c : IsoClass F | c.frobeniusTrace = t ∧ hasFullNTorsion 2 c ∧
  (8 : ℤ) ∣ q + 1 - t}`.

## Source correspondence

* Section 3 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 398, 413), citing 2-descent and
  Lemma 2 of `[jelly1]`.
-/

public section

namespace Papers.arxiv_2302_10387

open Polynomial TauCeti TauCeti.BurnsideMass TauCeti.SchoofCount WeierstrassCurve

private theorem legendreCurve_equation_iff {F : Type*} [Field F] (lam x y : F) :
    (legendreCurve lam).toAffine.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - lam) := by
  rw [Affine.equation_iff]
  change y ^ 2 + (legendreCurve lam).a₁ * x * y + (legendreCurve lam).a₃ * y =
      x ^ 3 + (legendreCurve lam).a₂ * x ^ 2 + (legendreCurve lam).a₄ * x +
        (legendreCurve lam).a₆ ↔ _
  simp only [legendreCurve_a₁, legendreCurve_a₂, legendreCurve_a₃, legendreCurve_a₄,
    legendreCurve_a₆]
  constructor <;> intro h <;> linear_combination h

private theorem legendreCurve_nonsingular_iff {F : Type*} [Field F] {lam : F}
    [(legendreCurve lam).IsElliptic] (x y : F) :
    (legendreCurve lam).toAffine.Nonsingular x y ↔ y ^ 2 = x * (x - 1) * (x - lam) :=
  (Affine.equation_iff_nonsingular).symm.trans (legendreCurve_equation_iff lam x y)

private theorem two_nsmul_eq_zero_of_y_zero {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {x : F}
    (h : W.toAffine.Nonsingular x 0) :
    (2 : ℕ) • (Affine.Point.some x 0 h) = 0 := by
  rw [two_nsmul]
  refine Affine.Point.add_self_of_Y_eq ?_
  simp only [Affine.negY, ha₁, ha₃, neg_zero, zero_mul, sub_zero]

private theorem two_nsmul_some_eq_some_iff {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {W : WeierstrassCurve F}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {x y x₀ : F}
    (h : W.toAffine.Nonsingular x y) (h₀ : W.toAffine.Nonsingular x₀ 0) :
    (2 : ℕ) • (Affine.Point.some x y h) = Affine.Point.some x₀ 0 h₀ ↔
      y ≠ 0 ∧ 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∧
        (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
          (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) = x₀ := by
  have hy_neg : y ≠ W.toAffine.negY x y ↔ y ≠ 0 := by
    simp only [Affine.negY, ha₁, ha₃, zero_mul, sub_zero, ne_eq]
    constructor
    · intro hne hy0; apply hne; rw [hy0, neg_zero]
    · intro hy0 heq; apply hy0
      have h2y : 2 * y = 0 := by linear_combination heq
      exact (mul_eq_zero.mp h2y).resolve_left h2
  have hneg_zero : -(Affine.Point.some x₀ 0 h₀) = Affine.Point.some x₀ 0 h₀ := by
    rw [Affine.Point.neg_some]
    congr 1
    simp [Affine.negY, ha₁, ha₃]
  constructor
  · intro heq
    have hy0 : y ≠ 0 := by
      intro hy
      subst hy
      rw [two_nsmul_eq_zero_of_y_zero ha₁ ha₃ h] at heq
      exact Affine.Point.some_ne_zero h₀ heq.symm
    have hy_ne := hy_neg.mpr hy0
    have hden : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := by
      simp only [Affine.den_duplication_eq h.1, ha₁, ha₃, zero_mul, add_zero]
      exact pow_ne_zero 2 (mul_ne_zero h2 hy0)
    have hxrep := Affine.Point.xRep_add_self_of_Y_ne h hy_ne
    rw [← two_nsmul, heq, Affine.Point.xRep_some h₀] at hxrep
    have hx0 := congrFun hxrep 0
    exact ⟨hy0, hden, hx0.symm⟩
  · rintro ⟨hy0, hden, hx⟩
    have hy_ne := hy_neg.mpr hy0
    have hxrep :
        ((2 : ℕ) • Affine.Point.some x y h).xRep = (Affine.Point.some x₀ 0 h₀).xRep := by
      rw [two_nsmul, Affine.Point.xRep_add_self_of_Y_ne h hy_ne, Affine.Point.xRep_some h₀, hx]
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with h1 | h2'
    · exact h1
    · rwa [hneg_zero] at h2'

/-- Over any field `F` with `2 ≠ 0` and `lam ≠ 0, 1`, `E_lam` has full rational `2`-torsion. -/
theorem hasFullNTorsion_two_of_legendreCurve {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    hasFullNTorsion 2 (legendreIsoClass h2 h0 h1) := by
  classical
  rw [legendreIsoClass_def, hasFullNTorsion_mk_iff]
  let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  have hP0 : (legendreCurve lam).toAffine.Nonsingular 0 0 :=
    (legendreCurve_nonsingular_iff 0 0).mpr (by ring)
  have hP1 : (legendreCurve lam).toAffine.Nonsingular 1 0 :=
    (legendreCurve_nonsingular_iff 1 0).mpr (by ring)
  have hPl : (legendreCurve lam).toAffine.Nonsingular lam 0 :=
    (legendreCurve_nonsingular_iff lam 0).mpr (by ring)
  set P₀ : (legendreCurve lam).toAffine.Point := .some 0 0 hP0
  set P₁ : (legendreCurve lam).toAffine.Point := .some 1 0 hP1
  set Pₗ : (legendreCurve lam).toAffine.Point := .some lam 0 hPl
  have h2P₀ : (2 : ℤ) • P₀ = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]
    exact two_nsmul_eq_zero_of_y_zero (legendreCurve_a₁ lam) (legendreCurve_a₃ lam) hP0
  have h2P₁ : (2 : ℤ) • P₁ = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]
    exact two_nsmul_eq_zero_of_y_zero (legendreCurve_a₁ lam) (legendreCurve_a₃ lam) hP1
  have hP₀_ne_0 : P₀ ≠ 0 := Affine.Point.some_ne_zero hP0
  have hP₁_ne_0 : P₁ ≠ 0 := Affine.Point.some_ne_zero hP1
  have hP₀_ne_P₁ : P₀ ≠ P₁ := fun h ↦ by
    have := congrArg Affine.Point.xRep h
    rw [Affine.Point.xRep_some, Affine.Point.xRep_some] at this
    exact one_ne_zero (congrFun this 0).symm
  have hP₀_neg : -P₀ = P₀ := by
    rw [Affine.Point.neg_some]; congr 1
    simp [Affine.negY, legendreCurve_a₁, legendreCurve_a₃]
  have hP₁_neg : -P₁ = P₁ := by
    rw [Affine.Point.neg_some]; congr 1
    simp [Affine.negY, legendreCurve_a₁, legendreCurve_a₃]
  have hP₀_add : P₀ + P₀ = 0 := by
    conv_lhs => rhs; rw [← hP₀_neg]
    exact add_neg_cancel P₀
  have hP₁_add : P₁ + P₁ = 0 := by
    conv_lhs => rhs; rw [← hP₁_neg]
    exact add_neg_cancel P₁
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let φ :
      (ZMod 2 × ZMod 2) →+ AddSubgroup.torsionBy (legendreCurve lam).toAffine.Point (2 : ℤ) :=
    { toFun := fun p ↦
        ⟨(if p.1 = 0 then 0 else P₀) + (if p.2 = 0 then 0 else P₁), by
          change (2 : ℤ) • ((if p.1 = 0 then 0 else P₀) + (if p.2 = 0 then 0 else P₁)) = 0
          rw [smul_add]
          split_ifs <;> simp [h2P₀, h2P₁]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ Subtype.ext <| by
        have hadd0 : ∀ a b : ZMod 2,
            (if a + b = 0 then (0 : (legendreCurve lam).toAffine.Point) else P₀) =
              (if a = 0 then 0 else P₀) + (if b = 0 then 0 else P₀) := by
          intro a b
          rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
          · simp
          · simp [h1ne0]
          · simp [h1ne0]
          · simp [h11, h1ne0, hP₀_add]
        have hadd1 : ∀ a b : ZMod 2,
            (if a + b = 0 then (0 : (legendreCurve lam).toAffine.Point) else P₁) =
              (if a = 0 then 0 else P₁) + (if b = 0 then 0 else P₁) := by
          intro a b
          rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
          · simp
          · simp [h1ne0]
          · simp [h1ne0]
          · simp [h11, h1ne0, hP₁_add]
        change (if i₁ + i₂ = 0 then 0 else P₀) + (if j₁ + j₂ = 0 then 0 else P₁) =
          ((if i₁ = 0 then 0 else P₀) + (if j₁ = 0 then 0 else P₁)) +
            ((if i₂ = 0 then 0 else P₀) + (if j₂ = 0 then 0 else P₁))
        rw [hadd0, hadd1]; abel }
  have hsum_ne_0 : P₀ + P₁ ≠ 0 := fun h' ↦ by
    have : P₀ = -P₁ := eq_neg_of_add_eq_zero_left h'
    rw [hP₁_neg] at this
    exact hP₀_ne_P₁ this
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨i, j⟩ h
    have hv : (if i = 0 then 0 else P₀) + (if j = 0 then 0 else P₁) = 0 := congrArg Subtype.val h
    rcases hz2 i with rfl | rfl <;> rcases hz2 j with rfl | rfl
    · rfl
    · exfalso; simp only [ite_true, h1ne0, ite_false, zero_add] at hv; exact hP₁_ne_0 hv
    · exfalso; simp only [h1ne0, ite_false, ite_true, add_zero] at hv; exact hP₀_ne_0 hv
    · exfalso; simp only [h1ne0, ite_false] at hv; exact hsum_ne_0 hv
  have h2roots :
      ∀ P : (legendreCurve lam).toAffine.Point, (2 : ℤ) • P = 0 →
        P = 0 ∨ P = P₀ ∨ P = P₁ ∨ P = Pₗ := by
    intro P hP
    rcases P with _ | ⟨x, y, hxy⟩
    · exact Or.inl rfl
    · right
      have h2nat : (2 : ℕ) • Affine.Point.some x y hxy = 0 := by
        rwa [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul] at hP
      have hy0 : y = 0 := by
        rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some,
          Affine.Point.some.injEq] at h2nat
        have hy_neg : y = (legendreCurve lam).toAffine.negY x y := h2nat.2
        simp only [Affine.negY, legendreCurve_a₁, legendreCurve_a₃, zero_mul, sub_zero] at hy_neg
        have h2y : 2 * y = 0 := by linear_combination hy_neg
        exact (mul_eq_zero.mp h2y).resolve_left h2
      subst hy0
      have hrt : x * (x - 1) * (x - lam) = 0 :=
        ((legendreCurve_nonsingular_iff x 0).mp hxy).symm.trans (by ring)
      simp only [mul_eq_zero] at hrt
      rcases hrt with (rfl | h) | h
      · exact Or.inl rfl
      · have hx : x = 1 := sub_eq_zero.mp h; subst hx; exact Or.inr (Or.inl rfl)
      · have hx : x = lam := sub_eq_zero.mp h; subst hx; exact Or.inr (Or.inr rfl)
  have hPₗ_eq : P₀ + P₁ = Pₗ := by
    have h2sum : (2 : ℤ) • (P₀ + P₁) = 0 := by rw [smul_add, h2P₀, h2P₁, add_zero]
    rcases h2roots (P₀ + P₁) h2sum with h | h | h | h
    · exact (hsum_ne_0 h).elim
    · exfalso
      have h' : P₀ + P₁ = P₀ + 0 := by simp at h
      exact hP₁_ne_0 (add_left_cancel h')
    · exfalso
      have h' : P₀ + P₁ = 0 + P₁ := by simp at h
      exact hP₀_ne_0 (add_right_cancel h')
    · exact h
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨P, hP⟩
    have h2P : (2 : ℤ) • P = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hP
    rcases h2roots P h2P with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), Subtype.ext (by simp [φ])⟩
    · exact ⟨(1, 0), Subtype.ext (by simp [φ, h1ne0])⟩
    · exact ⟨(0, 1), Subtype.ext (by simp [φ, h1ne0])⟩
    · exact ⟨(1, 1), Subtype.ext (by simp [φ, h1ne0, hPₗ_eq])⟩
  exact ⟨(AddEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩

private theorem four_ne_zero_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (4 : F) ≠ 0 := by
  intro h4
  exact h2 (eq_zero_of_pow_eq_zero (show (2 : F) ^ 2 = 0 by linear_combination h4))

/-- Explicit point of order `4` on `E_lam` over a finite field with `-1` non-square and
`lam ∈ squareParams F`. -/
theorem exists_point_order_four_of_squareParam {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F) :
    let h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
    let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2
      (mem_squareParams.mp hlam).2.1 (mem_squareParams.mp hlam).2.2
    ∃ Q : (legendreCurve lam).toAffine.Point, (2 : ℕ) • Q ≠ 0 ∧ (4 : ℕ) • Q = 0 := by
  classical
  have h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
  rcases mem_squareParams.mp hlam with ⟨⟨c, hc⟩, h0, h1⟩
  let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  have hc0 : c ≠ 0 := fun h ↦ h0 (by rw [hc, h, mul_zero])
  have hlam_sq : lam = c ^ 2 := by rw [hc, sq]
  have h1sub_ne : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  by_cases h1lam : IsSquare (1 - lam)
  · rcases h1lam with ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h ↦ h1sub_ne (by rw [hw, h, mul_zero])
    have hw_sq : 1 - lam = w ^ 2 := by rw [hw, sq]
    set x₀ : F := 1 + w
    set y₀ : F := w * (1 + w)
    have hQ : (legendreCurve lam).toAffine.Nonsingular x₀ y₀ := by
      rw [legendreCurve_nonsingular_iff]
      have : x₀ - lam = w * (1 + w) := by dsimp only [x₀]; linear_combination hw_sq
      calc y₀ ^ 2 = (w * (1 + w)) ^ 2 := rfl
      _ = (1 + w) * ((1 + w) - 1) * (w * (1 + w)) := by ring
      _ = x₀ * (x₀ - 1) * (x₀ - lam) := by rw [this]
    have hP1 : (legendreCurve lam).toAffine.Nonsingular 1 0 :=
      (legendreCurve_nonsingular_iff 1 0).mpr (by ring)
    have h1w : 1 + w ≠ 0 := by
      intro h
      have hw_neg : w = -1 := by linear_combination h
      rw [hw_neg, neg_sq, one_pow] at hw_sq
      exact h0 (by linear_combination -hw_sq)
    have h2Q : (2 : ℕ) • Affine.Point.some x₀ y₀ hQ = Affine.Point.some 1 0 hP1 := by
      refine (two_nsmul_some_eq_some_iff h2 (legendreCurve_a₁ lam) (legendreCurve_a₃ lam) hQ
        hP1).mpr ⟨mul_ne_zero hw0 h1w, ?_, ?_⟩
      · have hb₂ : (legendreCurve lam).b₂ = 4 * (-(lam + 1)) := by
          simp only [WeierstrassCurve.b₂, legendreCurve_a₁, legendreCurve_a₂]; ring
        have hb₄ : (legendreCurve lam).b₄ = 2 * lam := by
          simp only [WeierstrassCurve.b₄, legendreCurve_a₁, legendreCurve_a₃, legendreCurve_a₄]
          ring
        have hb₆ : (legendreCurve lam).b₆ = 0 := by
          simp only [WeierstrassCurve.b₆, legendreCurve_a₃, legendreCurve_a₆]; ring
        rw [hb₂, hb₄, hb₆]
        have hlam_eq : lam = 1 - w ^ 2 := by linear_combination -hw_sq
        have hden2 :
            4 * x₀ ^ 3 + 4 * (-(lam + 1)) * x₀ ^ 2 + 2 * (2 * lam) * x₀ + 0 =
              4 * (w * (1 + w)) ^ 2 := by
          dsimp only [x₀]; rw [hlam_eq]; ring
        rw [hden2]
        exact mul_ne_zero (four_ne_zero_of_two_ne_zero h2) (pow_ne_zero 2 (mul_ne_zero hw0 h1w))
      · have hb₂ : (legendreCurve lam).b₂ = 4 * (-(lam + 1)) := by
          simp only [WeierstrassCurve.b₂, legendreCurve_a₁, legendreCurve_a₂]; ring
        have hb₄ : (legendreCurve lam).b₄ = 2 * lam := by
          simp only [WeierstrassCurve.b₄, legendreCurve_a₁, legendreCurve_a₃, legendreCurve_a₄]
          ring
        have hb₆ : (legendreCurve lam).b₆ = 0 := by
          simp only [WeierstrassCurve.b₆, legendreCurve_a₃, legendreCurve_a₆]; ring
        have hb₈ : (legendreCurve lam).b₈ = -(lam ^ 2) := by
          simp only [WeierstrassCurve.b₈, legendreCurve_a₁, legendreCurve_a₂, legendreCurve_a₃,
            legendreCurve_a₄, legendreCurve_a₆]; ring
        rw [hb₂, hb₄, hb₆, hb₈]
        have hlam_eq : lam = 1 - w ^ 2 := by linear_combination -hw_sq
        have hden :
            4 * x₀ ^ 3 + 4 * (-(lam + 1)) * x₀ ^ 2 + 2 * (2 * lam) * x₀ + 0 ≠ 0 := by
          have hden2 :
              4 * x₀ ^ 3 + 4 * (-(lam + 1)) * x₀ ^ 2 + 2 * (2 * lam) * x₀ + 0 =
                4 * (w * (1 + w)) ^ 2 := by
            dsimp only [x₀]; rw [hlam_eq]; ring
          rw [hden2]
          exact mul_ne_zero (four_ne_zero_of_two_ne_zero h2) (pow_ne_zero 2 (mul_ne_zero hw0 h1w))
        rw [div_eq_iff hden]
        dsimp only [x₀]
        rw [hlam_eq]; ring
    refine ⟨Affine.Point.some x₀ y₀ hQ, ?_, ?_⟩
    · rw [h2Q]; exact Affine.Point.some_ne_zero hP1
    · rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, h2Q]
      exact two_nsmul_eq_zero_of_y_zero (legendreCurve_a₁ lam) (legendreCurve_a₃ lam) hP1
  · have hlam1_sq : IsSquare (lam - 1) := by
      rw [show lam - 1 = -(1 - lam) by ring]
      exact (isSquare_neg_iff_not_isSquare hnsq h1sub_ne).mpr h1lam
    rcases hlam1_sq with ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h ↦ h1sub_ne (by
      have : lam - 1 = 0 := by rw [hw, h, mul_zero]
      linear_combination -this)
    have hw_sq : lam - 1 = w ^ 2 := by rw [hw, sq]
    set x₀ : F := lam + c * w
    set y₀ : F := c * w * (c + w)
    have hQ : (legendreCurve lam).toAffine.Nonsingular x₀ y₀ := by
      rw [legendreCurve_nonsingular_iff]
      have hx_eq : x₀ = c * (c + w) := by dsimp only [x₀]; linear_combination hlam_sq
      have hx1_eq : x₀ - 1 = w * (c + w) := by dsimp only [x₀]; linear_combination hw_sq
      have hxlam_eq : x₀ - lam = c * w := by dsimp only [x₀]; ring
      rw [hx1_eq, hxlam_eq, hx_eq]
      dsimp only [y₀]; ring
    have hPlam : (legendreCurve lam).toAffine.Nonsingular lam 0 :=
      (legendreCurve_nonsingular_iff lam 0).mpr (by ring)
    have hcw : c + w ≠ 0 := by
      intro h
      have hw_neg : w = -c := by linear_combination h
      rw [hw_neg, neg_sq, ← hlam_sq] at hw_sq
      exact one_ne_zero (by linear_combination -hw_sq)
    have hcw2 : (c * w) ^ 2 = lam * (lam - 1) := by rw [mul_pow, ← hlam_sq, ← hw_sq]
    have hx₀_sq : x₀ ^ 2 - lam = 2 * lam * (x₀ - 1) := by
      dsimp only [x₀]; linear_combination hcw2
    have hx₀_mul : x₀ * (x₀ - lam) = lam * (x₀ - 1) := by
      dsimp only [x₀]; linear_combination hcw2
    have hden2 :
        4 * x₀ ^ 3 + 4 * (-(lam + 1)) * x₀ ^ 2 + 2 * (2 * lam) * x₀ + 0 =
          4 * y₀ ^ 2 := by
      have hy2 := (legendreCurve_nonsingular_iff x₀ y₀).mp hQ
      linear_combination -4 * hy2
    have h2Q : (2 : ℕ) • Affine.Point.some x₀ y₀ hQ = Affine.Point.some lam 0 hPlam := by
      refine (two_nsmul_some_eq_some_iff h2 (legendreCurve_a₁ lam) (legendreCurve_a₃ lam) hQ
        hPlam).mpr ⟨mul_ne_zero (mul_ne_zero hc0 hw0) hcw, ?_, ?_⟩
      · have hb₂ : (legendreCurve lam).b₂ = 4 * (-(lam + 1)) := by
          simp only [WeierstrassCurve.b₂, legendreCurve_a₁, legendreCurve_a₂]; ring
        have hb₄ : (legendreCurve lam).b₄ = 2 * lam := by
          simp only [WeierstrassCurve.b₄, legendreCurve_a₁, legendreCurve_a₃, legendreCurve_a₄]
          ring
        have hb₆ : (legendreCurve lam).b₆ = 0 := by
          simp only [WeierstrassCurve.b₆, legendreCurve_a₃, legendreCurve_a₆]; ring
        rw [hb₂, hb₄, hb₆, hden2]
        exact mul_ne_zero (four_ne_zero_of_two_ne_zero h2)
          (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hc0 hw0) hcw))
      · have hb₂ : (legendreCurve lam).b₂ = 4 * (-(lam + 1)) := by
          simp only [WeierstrassCurve.b₂, legendreCurve_a₁, legendreCurve_a₂]; ring
        have hb₄ : (legendreCurve lam).b₄ = 2 * lam := by
          simp only [WeierstrassCurve.b₄, legendreCurve_a₁, legendreCurve_a₃, legendreCurve_a₄]
          ring
        have hb₆ : (legendreCurve lam).b₆ = 0 := by
          simp only [WeierstrassCurve.b₆, legendreCurve_a₃, legendreCurve_a₆]; ring
        have hb₈ : (legendreCurve lam).b₈ = -(lam ^ 2) := by
          simp only [WeierstrassCurve.b₈, legendreCurve_a₁, legendreCurve_a₂, legendreCurve_a₃,
            legendreCurve_a₄, legendreCurve_a₆]; ring
        rw [hb₂, hb₄, hb₆, hb₈]
        have hden :
            4 * x₀ ^ 3 + 4 * (-(lam + 1)) * x₀ ^ 2 + 2 * (2 * lam) * x₀ + 0 ≠ 0 := by
          rw [hden2]
          exact mul_ne_zero (four_ne_zero_of_two_ne_zero h2)
            (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hc0 hw0) hcw))
        rw [div_eq_iff hden]
        calc x₀ ^ 4 - 2 * lam * x₀ ^ 2 - 2 * 0 * x₀ - -(lam ^ 2)
            = (x₀ ^ 2 - lam) ^ 2 := by ring
          _ = (2 * lam * (x₀ - 1)) ^ 2 := by rw [hx₀_sq]
          _ = lam * (4 * (x₀ - 1) * (lam * (x₀ - 1))) := by ring
          _ = lam * (4 * (x₀ - 1) * (x₀ * (x₀ - lam))) := by rw [hx₀_mul]
          _ = lam * (4 * x₀ ^ 3 + 4 * (-(lam + 1)) * x₀ ^ 2 + 2 * (2 * lam) * x₀ + 0) := by ring
    refine ⟨Affine.Point.some x₀ y₀ hQ, ?_, ?_⟩
    · rw [h2Q]; exact Affine.Point.some_ne_zero hPlam
    · rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, h2Q]
      exact two_nsmul_eq_zero_of_y_zero (legendreCurve_a₁ lam) (legendreCurve_a₃ lam) hPlam

private theorem eight_dvd_card_point_of_torsion {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) {Q R T : W.toAffine.Point}
    (h2Q : (2 : ℕ) • Q = T) (h2T : (2 : ℕ) • T = 0) (hT0 : T ≠ 0)
    (h2R : (2 : ℕ) • R = 0) (hR0 : R ≠ 0) (hRT : R ≠ T) :
    8 ∣ Nat.card W.toAffine.Point := by
  have h4Q : (4 : ℕ) • Q = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, h2Q, h2T]
  let f : (ZMod 4 × ZMod 2) →+ W.toAffine.Point :=
    { toFun := fun p ↦ p.1.val • Q + p.2.val • R
      map_zero' := by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        have hmod4 : ∀ n : ℕ, (n % 4) • Q = n • Q := fun n ↦ by
          conv_rhs => rw [← Nat.div_add_mod n 4, add_nsmul, mul_comm 4, mul_nsmul', h4Q,
            smul_zero, zero_add]
        have hmod2 : ∀ n : ℕ, (n % 2) • R = n • R := fun n ↦ by
          conv_rhs => rw [← Nat.div_add_mod n 2, add_nsmul, mul_comm 2, mul_nsmul', h2R,
            smul_zero, zero_add]
        simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add, hmod4, hmod2, add_nsmul]
        abel }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hQ0 : Q ≠ 0 := fun h ↦ hT0 (by rw [← h2Q, h, smul_zero])
    have hQR : Q ≠ R := fun h ↦ hT0 (by rw [← h2Q, h, h2R])
    have h3Q0 : (3 : ℕ) • Q ≠ 0 := fun h ↦ hQ0 (by
      have : (3 : ℕ) • Q + Q = 0 := by rwa [← succ_nsmul]
      rw [h, zero_add] at this; exact this)
    have h3QR : (3 : ℕ) • Q ≠ R := fun h ↦ by
      have h6 : (2 : ℕ) • ((3 : ℕ) • Q) = T := by
        rw [← mul_nsmul, show 2 * 3 = 4 + 2 by norm_num, add_nsmul, h4Q, zero_add, h2Q]
      rw [h, h2R] at h6; exact hT0 h6.symm
    have hRneg : -R = R := (eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])).symm
    have hTneg : -T = T := (eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])).symm
    change a.val • Q + b.val • R = 0 at hab
    have hz4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hv04 : (0 : ZMod 4).val = 0 := rfl
    have hv14 : (1 : ZMod 4).val = 1 := rfl
    have hv24 : (2 : ZMod 4).val = 2 := rfl
    have hv34 : (3 : ZMod 4).val = 3 := rfl
    have hv02 : (0 : ZMod 2).val = 0 := rfl
    have hv12 : (1 : ZMod 2).val = 1 := rfl
    rcases hz4 a with rfl | rfl | rfl | rfl <;> rcases hz2 b with rfl | rfl
    · rfl
    · exfalso; rw [hv04, hv12, zero_smul, one_smul, zero_add] at hab; exact hR0 hab
    · exfalso; rw [hv14, hv02, one_smul, zero_smul, add_zero] at hab; exact hQ0 hab
    · exfalso; rw [hv14, hv12, one_smul, one_smul] at hab
      exact hQR (by rw [eq_neg_of_add_eq_zero_left hab, hRneg])
    · exfalso; rw [hv24, hv02, zero_smul, add_zero, h2Q] at hab; exact hT0 hab
    · exfalso; rw [hv24, hv12, one_smul, h2Q] at hab
      exact hRT (by rw [eq_neg_of_add_eq_zero_right hab, hTneg])
    · exfalso; rw [hv34, hv02, zero_smul, add_zero] at hab; exact h3Q0 hab
    · exfalso; rw [hv34, hv12, one_smul] at hab
      exact h3QR (by rw [eq_neg_of_add_eq_zero_left hab, hRneg])
  have hcard_range : Nat.card f.range = 8 := by
    have heq : Nat.card (Set.range f) = Nat.card (ZMod 4 × ZMod 2) :=
      Nat.card_congr (Equiv.ofInjective f hfinj).symm
    change Nat.card (Set.range f) = 8
    rw [heq, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hdvd := Subgroup.card_subgroup_dvd_card f.range.toSubgroup
  exact hcard_range ▸ hdvd

/-- For any `lam ∈ squareParams F` over a finite field `F` with `-1` non-square,
`8 ∣ Nat.card (legendreCurve lam).toAffine.Point`. -/
theorem eight_dvd_pointCount_of_squareParam {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F) :
    let h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
    let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2
      (mem_squareParams.mp hlam).2.1 (mem_squareParams.mp hlam).2.2
    8 ∣ Nat.card (legendreCurve lam).toAffine.Point := by
  classical
  have h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
  rcases mem_squareParams.mp hlam with ⟨hsq, h0, h1⟩
  let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  obtain ⟨Q, h2Q, h4Q⟩ := exists_point_order_four_of_squareParam hnsq hlam
  have hP0 : (legendreCurve lam).toAffine.Nonsingular 0 0 :=
    (legendreCurve_nonsingular_iff 0 0).mpr (by ring)
  have hP1 : (legendreCurve lam).toAffine.Nonsingular 1 0 :=
    (legendreCurve_nonsingular_iff 1 0).mpr (by ring)
  set P₀ : (legendreCurve lam).toAffine.Point := .some 0 0 hP0
  set P₁ : (legendreCurve lam).toAffine.Point := .some 1 0 hP1
  have h2P₀ : (2 : ℕ) • P₀ = 0 :=
    two_nsmul_eq_zero_of_y_zero (legendreCurve_a₁ lam) (legendreCurve_a₃ lam) hP0
  have h2P₁ : (2 : ℕ) • P₁ = 0 :=
    two_nsmul_eq_zero_of_y_zero (legendreCurve_a₁ lam) (legendreCurve_a₃ lam) hP1
  have hP₀_ne_P₁ : P₀ ≠ P₁ := fun h ↦ by
    have := congrArg Affine.Point.xRep h
    rw [Affine.Point.xRep_some, Affine.Point.xRep_some] at this
    exact one_ne_zero (congrFun this 0).symm
  set T := (2 : ℕ) • Q
  set R := if P₀ = T then P₁ else P₀
  have h2T : (2 : ℕ) • T = 0 := by
    dsimp only [T]
    rw [← mul_nsmul, show 2 * 2 = 4 by norm_num, h4Q]
  have h2R : (2 : ℕ) • R = 0 := by
    dsimp only [R]; split_ifs <;> assumption
  have hR0 : R ≠ 0 := by
    dsimp only [R]; split_ifs
    · exact Affine.Point.some_ne_zero hP1
    · exact Affine.Point.some_ne_zero hP0
  have hRT : R ≠ T := by
    dsimp only [R]
    by_cases h : P₀ = T
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      rw [← h]; exact hP₀_ne_P₁.symm
    · rw [ite_eq_right_iff.mpr (fun he ↦ (h he).elim)]
      exact h
  exact eight_dvd_card_point_of_torsion (legendreCurve lam) rfl h2T h2Q h2R hR0 hRT

private theorem exists_order_four_point_of_hasFullTwoTorsion_of_eight_dvd {F : Type*}
    [Field F] [Finite F] [DecidableEq F] (W : WeierstrassCurve F)
    (htor : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) ≃+ (ZMod 2 × ZMod 2)))
    (hdvd8 : 8 ∣ Nat.card W.toAffine.Point) :
    ∃ Q : W.toAffine.Point, (2 : ℕ) • Q ≠ 0 ∧ (4 : ℕ) • Q = 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Finite (Multiplicative W.toAffine.Point) :=
    Finite.of_equiv _ Multiplicative.ofAdd
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (Multiplicative W.toAffine.Point)))
  have hcard_mult : Nat.card (Multiplicative W.toAffine.Point) = Nat.card W.toAffine.Point :=
    Nat.card_congr Multiplicative.toAdd
  have hcardP :
      Nat.card P = 2 ^ Nat.factorization (Nat.card (Multiplicative W.toAffine.Point)) 2 :=
    Sylow.card_eq_multiplicity P
  have hpos_card : Nat.card (Multiplicative W.toAffine.Point) ≠ 0 := Nat.card_pos.ne'
  have hpow3 : 2 ^ 3 ∣ Nat.card (Multiplicative W.toAffine.Point) := by
    rw [hcard_mult]; exact hdvd8
  have hle3 : 3 ≤ Nat.factorization (Nat.card (Multiplicative W.toAffine.Point)) 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos_card).mp hpow3
  have hge8 : 8 ≤ Nat.card P := by
    rw [hcardP]
    calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ Nat.factorization (Nat.card (Multiplicative W.toAffine.Point)) 2 :=
      Nat.pow_le_pow_right (by decide) hle3
  obtain ⟨e_tor⟩ := htor
  have hcard_tor : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) = 4 := by
    rw [Nat.card_congr e_tor.toEquiv, Nat.card_prod, Nat.card_zmod]
  have hex_x : ∃ x : P, (x : Multiplicative W.toAffine.Point) ^ 2 ≠ 1 := by
    by_contra! hall
    let f : P → AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) := fun x ↦
      ⟨Multiplicative.toAdd (x : Multiplicative W.toAffine.Point), by
        change (2 : ℤ) • Multiplicative.toAdd (x : Multiplicative W.toAffine.Point) = 0
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]
        exact congrArg Multiplicative.toAdd (hall x)⟩
    have hfinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Multiplicative.toAdd.injective (congrArg (fun p ↦ p.1) hxy))
    have _ : Finite (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) :=
      Finite.of_equiv _ e_tor.toEquiv.symm
    have hle4 : Nat.card P ≤ 4 := (Nat.card_le_card_of_injective f hfinj).trans_eq hcard_tor
    exact absurd (hge8.trans hle4) (by norm_num)
  obtain ⟨x, hx⟩ := hex_x
  set q₀ : W.toAffine.Point := Multiplicative.toAdd (x : Multiplicative W.toAffine.Point)
  have hex_k : ∃ k : ℕ, (2 ^ k : ℕ) • q₀ = 0 := by
    obtain ⟨k, hk⟩ := P.isPGroup x
    refine ⟨k, ?_⟩
    have hpow : (x : Multiplicative W.toAffine.Point) ^ (2 ^ k) = 1 := by
      exact_mod_cast congrArg Subtype.val hk
    exact congrArg Multiplicative.toAdd hpow
  let k := Nat.find hex_k
  have hk_spec : (2 ^ k : ℕ) • q₀ = 0 := Nat.find_spec hex_k
  have h2q₀ : (2 : ℕ) • q₀ ≠ 0 := fun h ↦ hx (Multiplicative.toAdd.injective (by
    simpa [q₀] using h))
  have hq₀0 : q₀ ≠ 0 := fun h ↦ h2q₀ (by rw [h, smul_zero])
  have hk_ge2 : 2 ≤ k := by
    by_contra! hlt
    interval_cases k
    · rw [pow_zero, one_smul] at hk_spec; exact hq₀0 hk_spec
    · rw [pow_one] at hk_spec; exact h2q₀ hk_spec
  set Q := (2 ^ (k - 2) : ℕ) • q₀
  refine ⟨Q, ?_, ?_⟩
  · have hlt : k - 1 < k := by omega
    have hmin := Nat.find_min hex_k hlt
    dsimp only [Q]
    rw [← mul_nsmul, mul_comm _ 2, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
    exact hmin
  · dsimp only [Q]
    rw [← mul_nsmul, mul_comm _ 4, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add,
      show 2 + (k - 2) = k by omega]
    exact hk_spec

private theorem exists_legendreCurve_of_hasFullTwoTorsion_of_eight_dvd {F : Type*}
    [Field F] [Finite F] [DecidableEq F] (hnsq : ¬ IsSquare (-1 : F))
    (W : WeierstrassCurve F) [W.IsElliptic]
    (htor : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) ≃+ (ZMod 2 × ZMod 2)))
    (hdvd8 : 8 ∣ Nat.card W.toAffine.Point) :
    ∃ (lam : F) (_ : lam ∈ squareParams F) (C : VariableChange F),
      C • W = legendreCurve lam := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  obtain ⟨Q, h2Q, h4Q⟩ := exists_order_four_point_of_hasFullTwoTorsion_of_eight_dvd W htor hdvd8
  let C₀ : VariableChange F := ⟨1, 0, -W.a₁ / 2, -W.a₃ / 2⟩
  set W₁ : WeierstrassCurve F := C₀ • W
  have hW₁_a₁ : W₁.a₁ = 0 := by
    simp only [W₁, C₀, variableChange_a₁, Units.val_one, inv_one, one_mul]
    field_simp [h2]; ring
  have hW₁_a₃ : W₁.a₃ = 0 := by
    simp only [W₁, C₀, variableChange_a₃, Units.val_one, inv_one, one_pow, one_mul, zero_mul,
      add_zero]
    field_simp [h2]; ring
  let eW := (Affine.Point.addEquivVariableChange W C₀).symm
  set Q₁ : W₁.toAffine.Point := eW Q
  set T₁ : W₁.toAffine.Point := (2 : ℕ) • Q₁
  have h2Q₁ : (2 : ℕ) • Q₁ = T₁ := rfl
  have hT₁_ne0 : T₁ ≠ 0 := by
    dsimp only [T₁, Q₁]; rw [← map_nsmul]; exact fun h ↦ h2Q (eW.map_eq_zero_iff.mp h)
  have h4Q₁ : (4 : ℕ) • Q₁ = 0 := by dsimp only [Q₁]; rw [← map_nsmul, h4Q, map_zero]
  have h2T₁ : (2 : ℤ) • T₁ = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]
    dsimp only [T₁]; rw [← mul_nsmul, show 2 * 2 = 4 by norm_num, h4Q₁]
  obtain ⟨e_tor⟩ := htor
  let e₁_tor :
      (ZMod 2 × ZMod 2) ≃+ AddSubgroup.torsionBy W₁.toAffine.Point (2 : ℤ) :=
    e_tor.symm.trans
      { toFun := fun P ↦ ⟨eW P.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
        invFun := fun P ↦ ⟨eW.symm P.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩
        left_inv := fun P ↦ Subtype.ext (eW.symm_apply_apply P.1)
        right_inv := fun P ↦ Subtype.ext (eW.apply_symm_apply P.1)
        map_add' := fun P₁ P₂ ↦ Subtype.ext (map_add eW P₁.1 P₂.1) }
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let x_T₁ := e₁_tor.symm ⟨T₁, AddSubgroup.torsionBy.nsmul_iff.mpr h2T₁⟩
  have hx_T₁_ne0 : x_T₁ ≠ (0, 0) := fun h ↦ hT₁_ne0 <| by
    have := congrArg (fun p ↦ (e₁_tor p).1) h
    simp only [x_T₁, AddEquiv.apply_symm_apply] at this
    change T₁ = (e₁_tor (0 : ZMod 2 × ZMod 2)).1 at this
    rwa [map_zero] at this
  have hpick : ∃ T₂ T₃ : W₁.toAffine.Point,
      (2 : ℤ) • T₂ = 0 ∧ (2 : ℤ) • T₃ = 0 ∧ T₂ ≠ 0 ∧ T₃ ≠ 0 ∧
        T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃ := by
    have hpt : ∀ a b : ZMod 2, (a, b) ≠ (0, 0) → (e₁_tor (a, b)).1 ≠ 0 := fun a b hne h0 ↦
      hne (e₁_tor.injective (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero e₁_tor).symm))))
    have hne : ∀ u v : ZMod 2 × ZMod 2, u ≠ v → (e₁_tor u).1 ≠ (e₁_tor v).1 := fun u v huv h ↦
      huv (e₁_tor.injective (Subtype.ext h))
    have htor_eq : ∀ u : ZMod 2 × ZMod 2, (2 : ℤ) • (e₁_tor u).1 = 0 := fun u ↦
      AddSubgroup.torsionBy.nsmul_iff.mp (e₁_tor u).2
    have hT₁_eq : T₁ = (e₁_tor x_T₁).1 := by
      simp [x_T₁]
    rcases hz2 x_T₁.1 with ha | ha <;> rcases hz2 x_T₁.2 with hb | hb
    · exact (hx_T₁_ne0 (Prod.ext ha hb)).elim
    · have hx : x_T₁ = (0, 1) := Prod.ext ha hb
      refine ⟨(e₁_tor (1, 0)).1, (e₁_tor (1, 1)).1, htor_eq _, htor_eq _,
        hpt 1 0 (by decide), hpt 1 1 (by decide), ?_, ?_, hne (1, 0) (1, 1) (by decide)⟩
      · rw [hT₁_eq, hx]; exact hne _ _ (by decide)
      · rw [hT₁_eq, hx]; exact hne _ _ (by decide)
    · have hx : x_T₁ = (1, 0) := Prod.ext ha hb
      refine ⟨(e₁_tor (0, 1)).1, (e₁_tor (1, 1)).1, htor_eq _, htor_eq _,
        hpt 0 1 (by decide), hpt 1 1 (by decide), ?_, ?_, hne (0, 1) (1, 1) (by decide)⟩
      · rw [hT₁_eq, hx]; exact hne _ _ (by decide)
      · rw [hT₁_eq, hx]; exact hne _ _ (by decide)
    · have hx : x_T₁ = (1, 1) := Prod.ext ha hb
      refine ⟨(e₁_tor (1, 0)).1, (e₁_tor (0, 1)).1, htor_eq _, htor_eq _,
        hpt 1 0 (by decide), hpt 0 1 (by decide), ?_, ?_, hne (1, 0) (0, 1) (by decide)⟩
      · rw [hT₁_eq, hx]; exact hne _ _ (by decide)
      · rw [hT₁_eq, hx]; exact hne _ _ (by decide)
  obtain ⟨T₂, T₃, h2T₂, h2T₃, hT₂_ne0, hT₃_ne0, h12_T, h13_T, h23_T⟩ := hpick
  have hy_eq_zero : ∀ {x y : F} {hns : W₁.toAffine.Nonsingular x y},
      (2 : ℤ) • Affine.Point.some x y hns = 0 → y = 0 := by
    intro x y hns h2P
    have h2nat : (2 : ℕ) • Affine.Point.some x y hns = 0 := by
      rwa [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul] at h2P
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some,
      Affine.Point.some.injEq] at h2nat
    have hy_neg : y = W₁.toAffine.negY x y := h2nat.2
    simp only [Affine.negY, hW₁_a₁, hW₁_a₃, zero_mul, sub_zero] at hy_neg
    exact (mul_eq_zero.mp (show 2 * y = 0 by linear_combination hy_neg)).resolve_left h2
  rcases hT₁_eq : T₁ with _ | ⟨e₁, y₁, hns₁⟩
  · exact (hT₁_ne0 hT₁_eq).elim
  rcases hT₂_eq : T₂ with _ | ⟨e₂, y₂, hns₂⟩
  · exact (hT₂_ne0 hT₂_eq).elim
  rcases hT₃_eq : T₃ with _ | ⟨e₃, y₃, hns₃⟩
  · exact (hT₃_ne0 hT₃_eq).elim
  have hy₁ : y₁ = 0 := hy_eq_zero (hT₁_eq ▸ h2T₁)
  have hy₂ : y₂ = 0 := hy_eq_zero (hT₂_eq ▸ h2T₂)
  have hy₃ : y₃ = 0 := hy_eq_zero (hT₃_eq ▸ h2T₃)
  subst hy₁; subst hy₂; subst hy₃
  have h12 : e₁ ≠ e₂ := fun h ↦ h12_T (hT₁_eq.trans <|
    (by subst h; rfl : Affine.Point.some e₁ 0 hns₁ = Affine.Point.some e₂ 0 hns₂) |>.trans
      hT₂_eq.symm)
  have h13 : e₁ ≠ e₃ := fun h ↦ h13_T (hT₁_eq.trans <|
    (by subst h; rfl : Affine.Point.some e₁ 0 hns₁ = Affine.Point.some e₃ 0 hns₃) |>.trans
      hT₃_eq.symm)
  have h23 : e₂ ≠ e₃ := fun h ↦ h23_T (hT₂_eq.trans <|
    (by subst h; rfl : Affine.Point.some e₂ 0 hns₂ = Affine.Point.some e₃ 0 hns₃) |>.trans
      hT₃_eq.symm)
  have hroot : ∀ {e : F}, W₁.toAffine.Nonsingular e 0 →
      e ^ 3 + W₁.a₂ * e ^ 2 + W₁.a₄ * e + W₁.a₆ = 0 := by
    intro e hns
    have heq := (Affine.equation_iff ..).mp hns.1
    rw [hW₁_a₁, hW₁_a₃] at heq
    linear_combination -heq
  have hr₁ := hroot hns₁
  have hr₂ := hroot hns₂
  have hr₃ := hroot hns₃
  set f : F[X] := X ^ 3 + C W₁.a₂ * X ^ 2 + C W₁.a₄ * X + C W₁.a₆
  set g : F[X] := (X - C e₁) * (X - C e₂) * (X - C e₃)
  set r : F[X] :=
    C (W₁.a₂ + e₁ + e₂ + e₃) * X ^ 2 +
      C (W₁.a₄ - (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) * X +
      C (W₁.a₆ + e₁ * e₂ * e₃)
  have hfg : f - g = r := by
    dsimp only [f, g, r]
    simp only [map_add, map_sub, map_mul]
    ring
  have hr_deg : r.natDegree ≤ 2 := by
    dsimp only [r]
    compute_degree!
  have hr_eval : r.eval e₁ = 0 ∧ r.eval e₂ = 0 ∧ r.eval e₃ = 0 := by
    have hev : ∀ e : F, e ^ 3 + W₁.a₂ * e ^ 2 + W₁.a₄ * e + W₁.a₆ = 0 →
        (e - e₁) * (e - e₂) * (e - e₃) = 0 → r.eval e = 0 := by
      intro e hfe hge
      rw [← hfg, eval_sub]
      have hf' : f.eval e = 0 := by
        dsimp only [f]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]; exact hfe
      have hg' : g.eval e = 0 := by
        dsimp only [g]; simp only [eval_mul, eval_sub, eval_X, eval_C]; exact hge
      rw [hf', hg', sub_zero]
    exact ⟨hev e₁ hr₁ (by ring), hev e₂ hr₂ (by ring), hev e₃ hr₃ (by ring)⟩
  have hr0 : r = 0 := by
    by_contra hne0
    have hsub : ({e₁, e₂, e₃} : Finset F) ⊆ r.roots.toFinset := by
      intro e he
      rw [Multiset.mem_toFinset, mem_roots hne0, IsRoot.def]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hr_eval.1
      · exact hr_eval.2.1
      · exact hr_eval.2.2
    have hcard3 : ({e₁, e₂, e₃} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    have hle := Finset.card_le_card hsub
    have hroots := (Multiset.toFinset_card_le r.roots).trans (Polynomial.card_roots' r)
    omega
  have ha₂_eq : W₁.a₂ = -(e₁ + e₂ + e₃) := by
    have h := congrArg (fun p : F[X] ↦ p.coeff 2) hr0
    dsimp only [r] at h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
    norm_num at h
    linear_combination h
  have ha₄_eq : W₁.a₄ = e₁ * e₂ + e₂ * e₃ + e₃ * e₁ := by
    have h := congrArg (fun p : F[X] ↦ p.coeff 1) hr0
    dsimp only [r] at h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
    norm_num at h
    linear_combination h
  have ha₆_eq : W₁.a₆ = -(e₁ * e₂ * e₃) := by
    have h := congrArg (fun p : F[X] ↦ p.coeff 0) hr0
    dsimp only [r] at h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
    norm_num at h
    linear_combination h
  have htwoTor :
      W₁.twoTorsionPolynomial.toPoly = C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃) := by
    have hfg_eq : f = g := sub_eq_zero.mp (hfg.trans hr0)
    have h4f : W₁.twoTorsionPolynomial.toPoly = C 4 * f := by
      rw [twoTorsionPolynomial, Cubic.toPoly]
      have hb₂ : W₁.b₂ = 4 * W₁.a₂ := by simp [WeierstrassCurve.b₂, hW₁_a₁]
      have hb₄ : W₁.b₄ = 2 * W₁.a₄ := by simp [WeierstrassCurve.b₄, hW₁_a₁, hW₁_a₃]
      have hb₆ : W₁.b₆ = 4 * W₁.a₆ := by simp [WeierstrassCurve.b₆, hW₁_a₃]
      rw [hb₂, hb₄, hb₆]
      dsimp only [f]
      simp only [map_ofNat, map_mul]
      ring
    rw [h4f, hfg_eq]
    dsimp only [g]
    ring
  let α : F := e₂ - e₁
  let β : F := e₃ - e₁
  let C₁ : VariableChange F := ⟨1, e₁, 0, 0⟩
  set W₂ : WeierstrassCurve F := C₁ • W₁
  have hW₂_a₁ : W₂.a₁ = 0 := by simp [W₂, C₁, variableChange_a₁, hW₁_a₁]
  have hW₂_a₃ : W₂.a₃ = 0 := by simp [W₂, C₁, variableChange_a₃, hW₁_a₁, hW₁_a₃]
  have hW₂_a₂ : W₂.a₂ = -(α + β) := by
    simp only [W₂, C₁, variableChange_a₂, Units.val_one, inv_one, one_pow, one_mul, hW₁_a₁,
      zero_mul, sub_zero, ha₂_eq]
    dsimp only [α, β]; ring
  have hW₂_a₄ : W₂.a₄ = α * β := by
    simp only [W₂, C₁, variableChange_a₄, Units.val_one, inv_one, one_pow, one_mul, hW₁_a₁,
      hW₁_a₃, zero_mul, ha₂_eq, ha₄_eq]
    dsimp only [α, β]; ring
  have hW₂_a₆ : W₂.a₆ = 0 := by
    simp only [W₂, C₁, variableChange_a₆, Units.val_one, inv_one, one_pow, one_mul, hW₁_a₁,
      hW₁_a₃, zero_mul, sub_zero, ha₂_eq, ha₄_eq, ha₆_eq]
    ring
  have hnsT₂ : W₂.toAffine.Nonsingular 0 0 := by
    refine (Affine.equation_iff_nonsingular).mp ?_
    rw [Affine.equation_iff]
    simp [hW₂_a₁, hW₂_a₃, hW₂_a₆]
  let eW₁ := (Affine.Point.addEquivVariableChange W₁ C₁).symm
  have heW₁_T₁ : eW₁ T₁ = Affine.Point.some 0 0 hnsT₂ := by
    dsimp only [eW₁]
    rw [AddEquiv.symm_apply_eq]
    simp only [Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
      C₁, Units.val_one, one_pow, zero_add, mul_zero, add_zero]
    rw [hT₁_eq]
  set Q₂ : W₂.toAffine.Point := eW₁ Q₁
  have h2Q₂ : (2 : ℕ) • Q₂ = Affine.Point.some 0 0 hnsT₂ := by
    dsimp only [Q₂]; rw [← map_nsmul, h2Q₁, heW₁_T₁]
  rcases hQ₂_eq : Q₂ with _ | ⟨x₀, y₀, hnsQ₂⟩
  · rw [hQ₂_eq, show Affine.Point.zero = (0 : W₂.toAffine.Point) from rfl, smul_zero] at h2Q₂
    exact (Affine.Point.some_ne_zero hnsT₂ h2Q₂.symm).elim
  rw [hQ₂_eq] at h2Q₂
  have h2Q₂_spec :=
    (two_nsmul_some_eq_some_iff h2 hW₂_a₁ hW₂_a₃ hnsQ₂ hnsT₂).mp h2Q₂
  rcases h2Q₂_spec with ⟨hy₀_ne0, hden_ne0, hx_zero⟩
  have hb₄_W₂ : W₂.b₄ = 2 * (α * β) := by
    simp only [WeierstrassCurve.b₄, hW₂_a₁, hW₂_a₃, hW₂_a₄]; ring
  have hb₆_W₂ : W₂.b₆ = 0 := by
    simp only [WeierstrassCurve.b₆, hW₂_a₃, hW₂_a₆]; ring
  have hb₈_W₂ : W₂.b₈ = -((α * β) ^ 2) := by
    simp only [WeierstrassCurve.b₈, hW₂_a₁, hW₂_a₂, hW₂_a₃, hW₂_a₄, hW₂_a₆]; ring
  have hnum_zero : x₀ ^ 4 - W₂.b₄ * x₀ ^ 2 - 2 * W₂.b₆ * x₀ - W₂.b₈ = 0 := by
    exact (div_eq_zero_iff.mp hx_zero).resolve_right hden_ne0
  rw [hb₄_W₂, hb₆_W₂, hb₈_W₂] at hnum_zero
  have hx₀_sq_eq : x₀ ^ 2 = α * β := by
    have : (x₀ ^ 2 - α * β) ^ 2 = 0 := by linear_combination hnum_zero
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hy₀_sq_eq : y₀ ^ 2 = x₀ * (x₀ - α) * (x₀ - β) := by
    have heq := (Affine.equation_iff ..).mp hnsQ₂.1
    rw [hW₂_a₁, hW₂_a₂, hW₂_a₃, hW₂_a₄, hW₂_a₆] at heq
    linear_combination heq
  have hsq_neg_alpha : IsSquare (e₁ - e₂) := by
    refine ⟨x₀ * (x₀ - α) / y₀, ?_⟩
    have hkey : (x₀ * (x₀ - α)) ^ 2 = (-α) * y₀ ^ 2 := by
      rw [hy₀_sq_eq]
      have hsub : (x₀ * (x₀ - α)) ^ 2 - (-α) * (x₀ * (x₀ - α) * (x₀ - β)) =
          x₀ * (x₀ - α) * (x₀ ^ 2 - α * β) := by ring
      rw [hx₀_sq_eq, sub_self, mul_zero, sub_eq_zero] at hsub
      exact hsub
    rw [show e₁ - e₂ = -α by dsimp only [α]; ring, ← sq, div_pow,
      eq_div_iff (pow_ne_zero 2 hy₀_ne0)]
    exact hkey.symm
  have hsq_neg_beta : IsSquare (e₁ - e₃) := by
    refine ⟨x₀ * (x₀ - β) / y₀, ?_⟩
    have hkey : (x₀ * (x₀ - β)) ^ 2 = (-β) * y₀ ^ 2 := by
      rw [hy₀_sq_eq]
      have hsub : (x₀ * (x₀ - β)) ^ 2 - (-β) * (x₀ * (x₀ - α) * (x₀ - β)) =
          x₀ * (x₀ - β) * (x₀ ^ 2 - α * β) := by ring
      rw [hx₀_sq_eq, sub_self, mul_zero, sub_eq_zero] at hsub
      exact hsub
    rw [show e₁ - e₃ = -β by dsimp only [β]; ring, ← sq, div_pow,
      eq_div_iff (pow_ne_zero 2 hy₀_ne0)]
    exact hkey.symm
  by_cases h23sq : IsSquare (e₂ - e₃)
  · rcases h23sq with ⟨u, hu⟩
    have htwoTor' :
        W₁.twoTorsionPolynomial.toPoly = C 4 * (X - C e₃) * (X - C e₂) * (X - C e₁) := by
      rw [htwoTor]; ring
    obtain ⟨C₂, hC₂⟩ := WeierstrassCurve.exists_variableChange_smul_eq_freyCurve_one h2 htwoTor'
      h23 (by rw [hu, sq])
    set lam : F := (e₁ - e₃) / (e₂ - e₃)
    have hfrey : freyCurve 1 ((e₃ - e₁) / (e₂ - e₃)) = legendreCurve lam := by
      rw [legendreCurve_def]; congr 1; dsimp only [lam]; ring
    have hlam_sq : IsSquare lam := by
      rcases hsq_neg_beta with ⟨r, hr⟩
      refine ⟨r / u, ?_⟩
      dsimp only [lam]
      have hu0 : u ≠ 0 := fun h ↦ sub_ne_zero.mpr h23 (by rw [hu, h, mul_zero])
      calc (e₁ - e₃) / (e₂ - e₃) = (r * r) / (u * u) := by rw [hr, hu]
      _ = (r / u) * (r / u) := by field_simp [hu0]
    have hlam0 : lam ≠ 0 := div_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr h23)
    have hlam1 : lam ≠ 1 := fun h ↦ h12 ((div_eq_one_iff_eq (sub_ne_zero.mpr h23)).mp h |>
      fun heq ↦ by linear_combination heq)
    refine ⟨lam, mem_squareParams.mpr ⟨hlam_sq, hlam0, hlam1⟩, C₂ * C₀, ?_⟩
    rw [mul_smul, hC₂, hfrey]
  · have h32sq : IsSquare (e₃ - e₂) := by
      rw [show e₃ - e₂ = -(e₂ - e₃) by ring]
      exact (isSquare_neg_iff_not_isSquare hnsq (sub_ne_zero.mpr h23)).mpr h23sq
    rcases h32sq with ⟨u, hu⟩
    have htwoTor' :
        W₁.twoTorsionPolynomial.toPoly = C 4 * (X - C e₂) * (X - C e₃) * (X - C e₁) := by
      rw [htwoTor]; ring
    obtain ⟨C₂, hC₂⟩ := WeierstrassCurve.exists_variableChange_smul_eq_freyCurve_one h2 htwoTor'
      h23.symm (by rw [hu, sq])
    set lam : F := (e₁ - e₂) / (e₃ - e₂)
    have hfrey : freyCurve 1 ((e₂ - e₁) / (e₃ - e₂)) = legendreCurve lam := by
      rw [legendreCurve_def]; congr 1; dsimp only [lam]; ring
    have hlam_sq : IsSquare lam := by
      rcases hsq_neg_alpha with ⟨r, hr⟩
      refine ⟨r / u, ?_⟩
      dsimp only [lam]
      have hu0 : u ≠ 0 := fun h ↦ sub_ne_zero.mpr h23.symm (by rw [hu, h, mul_zero])
      calc (e₁ - e₂) / (e₃ - e₂) = (r * r) / (u * u) := by rw [hr, hu]
      _ = (r / u) * (r / u) := by field_simp [hu0]
    have hlam0 : lam ≠ 0 := div_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23.symm)
    have hlam1 : lam ≠ 1 := fun h ↦ h13 ((div_eq_one_iff_eq (sub_ne_zero.mpr h23.symm)).mp h |>
      fun heq ↦ by linear_combination heq)
    refine ⟨lam, mem_squareParams.mpr ⟨hlam_sq, hlam0, hlam1⟩, C₂ * C₀, ?_⟩
    rw [mul_smul, hC₂, hfrey]

/-- **2-descent characterization**: over a finite field `F` with `|F| ≡ 3 (mod 4)`, an elliptic
curve isomorphism class lies in `agmIsoClasses F h2 t` if and only if it has trace `t`, full
rational `2`-torsion, and `8 ∣ |F| + 1 - t`. -/
theorem mem_agmIsoClasses_iff {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) (t : ℤ) (c : IsoClass F) :
    let h2 := two_ne_zero_of_card_mod_four hq
    c ∈ agmIsoClasses F h2 t ↔
      c.frobeniusTrace = t ∧ hasFullNTorsion 2 c ∧ (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t := by
  classical
  intro h2
  have hnsq := not_isSquare_neg_one_of_card_mod_four hq
  rw [mem_agmIsoClasses]
  constructor
  · rintro ⟨ht, lam, hsq, h0, h1, rfl⟩
    refine ⟨ht, hasFullNTorsion_two_of_legendreCurve h2 h0 h1, ?_⟩
    have hlam : lam ∈ squareParams F := mem_squareParams.mpr ⟨hsq, h0, h1⟩
    obtain ⟨m, hm⟩ := eight_dvd_pointCount_of_squareParam hnsq hlam
    let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
    have htr := (legendreCurve lam).frobeniusTrace_eq_card_point
    rw [legendreIsoClass_frobeniusTrace] at ht
    refine ⟨m, ?_⟩
    have hmZ : (Nat.card (legendreCurve lam).toAffine.Point : ℤ) = 8 * (m : ℤ) := by
      exact_mod_cast hm
    linarith
  · rintro ⟨ht, htor, ⟨m, hm⟩⟩
    obtain ⟨⟨W, hW⟩, rfl⟩ := Quotient.exists_rep c
    rw [IsoClass.frobeniusTrace_mk] at ht
    rw [hasFullNTorsion_mk_iff] at htor
    have hdvd8 : 8 ∣ Nat.card W.toAffine.Point := by
      have htr := W.frobeniusTrace_eq_card_point
      have hnonneg : (0 : ℤ) ≤ 8 * (m : ℤ) := by
        have : (0 : ℤ) ≤ (Nat.card W.toAffine.Point : ℤ) := Nat.cast_nonneg _
        linarith
      have hm_nonneg : 0 ≤ m := by linarith
      refine ⟨m.toNat, ?_⟩
      have hZ : (Nat.card W.toAffine.Point : ℤ) = (8 * m.toNat : ℕ) := by
        push_cast
        have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
        linarith
      exact_mod_cast hZ
    obtain ⟨lam, hlam, C, hC⟩ :=
      exists_legendreCurve_of_hasFullTwoTorsion_of_eight_dvd hnsq W htor hdvd8
    have h0 := (mem_squareParams.mp hlam).2.1
    have h1 := (mem_squareParams.mp hlam).2.2
    refine ⟨by rw [IsoClass.frobeniusTrace_mk]; exact ht, lam, (mem_squareParams.mp hlam).1,
      h0, h1, ?_⟩
    rw [legendreIsoClass_def]
    exact Quotient.sound ⟨C⁻¹, by dsimp only; rw [← hC, inv_smul_smul]⟩

end Papers.arxiv_2302_10387
