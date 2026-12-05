module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08493.PrimeReciprocity

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Papers.arxiv_2306_08493.GaussSums

/-!
# Twisted Second Moments and Primitive Even Character Orthogonality over $\mathbb{F}_q[T]$

Foundational definitions, coprimality and common-divisor reductions, congruence-inverse
conjugation symmetry, and primitive even Dirichlet character orthogonality under standard Lean
axioms for the single-twist and two-twist central second moments of primitive Dirichlet
$L$-functions modulo a polynomial $R \in \mathbb{F}_q[T]$. Slice decompositions and sharp
repaired asymptotic formulas for the single-twist and two-twist moments are established in
`Papers.arxiv_2306_08493.TwistedMomentDecomposition` and
`Papers.arxiv_2306_08493.TwistedMomentAsymptotics`.

## Main declarations

* `Papers.arxiv_2306_08493.twistedSecondMomentOne`,
  `Papers.arxiv_2306_08493.twistedSecondMomentOne_def`,
  `Papers.arxiv_2306_08493.twistedSecondMomentTwo`,
  `Papers.arxiv_2306_08493.twistedSecondMomentTwo_def`,
  `Papers.arxiv_2306_08493.twistedSecondMomentOne_eq_two`,
  `Papers.arxiv_2306_08493.twistedSecondMomentOne_eq_inv_mul_primeTwistedMoment`,
  `Papers.arxiv_2306_08493.twistedSecondMomentOne_eq_zero_of_not_isCoprime`,
  `Papers.arxiv_2306_08493.twistedSecondMomentTwo_eq_zero_of_not_isCoprime`: normalized
  primitive single-twist and two-twist central second moments modulo $R$, specialization $K = 1$,
  relation to `primeTwistedMoment`, and vanishing when not coprime to $R$.
* `Papers.arxiv_2306_08493.evalChar_mul_star_self_of_isCoprime`,
  `Papers.arxiv_2306_08493.twistedSecondMomentTwo_mul_left_cancel`,
  `Papers.arxiv_2306_08493.twistedSecondMomentOne_eq_star_of_dvd_mul_sub_one`: unit-norm
  evaluation on coprime polynomials, cancellation of common factors coprime to $R$ in
  `twistedSecondMomentTwo`, and conjugation symmetry of `twistedSecondMomentOne` under modular
  inversion $J H \equiv 1 \pmod{R}$.
* `Papers.arxiv_2306_08493.monicGcd`, `Papers.arxiv_2306_08493.monicGcd_def`,
  `Papers.arxiv_2306_08493.monicGcd_spec`,
  `Papers.arxiv_2306_08493.monicGcd_eq_one_of_isCoprime`: normalized monic greatest common
  divisor and coprime monic quotient factorization.
* `Papers.arxiv_2306_08493.primitiveEvenChars`,
  `Papers.arxiv_2306_08493.primitiveEvenChars_def`,
  `Papers.arxiv_2306_08493.mem_primitiveEvenChars_iff`,
  `Papers.arxiv_2306_08493.mem_primitiveEvenChars`,
  `Papers.arxiv_2306_08493.isEvenChar_changeModulus_iff`,
  `Papers.arxiv_2306_08493.sum_primitiveEvenChars_evalChar_mul_conj`: primitive even Dirichlet
  characters modulo $R$, invariance of evenness under modulus change, and Möbius-totient
  orthogonality over $\mathbb{F}_q^\times$-orbits.

## Source correspondence

* `main.tex`, Sections 1, 2, 4, and 5:
  * Theorem 1.6 `\thlabel{onetwist}`, eq. (1.4) `\label{eqnmonic1twist}` (lines 152–158) and
    Section 4 (lines 438–490): `twistedSecondMomentOne`,
    `twistedSecondMomentOne_eq_inv_mul_primeTwistedMoment`,
    `twistedSecondMomentOne_eq_zero_of_not_isCoprime`,
    `twistedSecondMomentOne_eq_star_of_dvd_mul_sub_one`.
  * Theorem 1.7 `\thlabel{twotwist}`, eq. (1.5) `\label{eqnmonic2twist}` (lines 162–167) and
    Section 5 (lines 492–548): `twistedSecondMomentTwo`, `twistedSecondMomentOne_eq_two`,
    `twistedSecondMomentTwo_eq_zero_of_not_isCoprime`, `twistedSecondMomentTwo_mul_left_cancel`,
    `monicGcd`, `monicGcd_spec`.
  * Even-character refinement of Lemma 2.9 `\thlabel{Rmonicorthogrel}` (lines 280–289) for the
    parity-resolved central functional equation in Sections 4 and 5: `primitiveEvenChars`,
    `isEvenChar_changeModulus_iff`, `sum_primitiveEvenChars_evalChar_mul_conj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Twisted Second Moment Definitions, Coprimality, and Common-Divisor Reduction -/

section DefinitionsAndGCD

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Normalized single-twist central second moment of primitive Dirichlet $L$-functions modulo
`R : Fq[X]`:
`(polyPrimitiveTotient R : ℂ)⁻¹ * ∑ χ ∈ primitiveChars R, (‖dirichletL χ (1 / 2)‖ ^ 2 : ℂ) *
evalChar χ H`. -/
noncomputable def twistedSecondMomentOne (R H : Fq[X]) : ℂ :=
  ((polyPrimitiveTotient R : ℂ))⁻¹ *
    ∑ χ ∈ primitiveChars R, (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H

/-- Definitional unfolding of `twistedSecondMomentOne`. -/
theorem twistedSecondMomentOne_def (R H : Fq[X]) :
    twistedSecondMomentOne R H =
      ((polyPrimitiveTotient R : ℂ))⁻¹ *
        ∑ χ ∈ primitiveChars R, (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H := by rfl

/-- Normalized two-twist central second moment of primitive Dirichlet $L$-functions modulo
`R : Fq[X]`:
`(polyPrimitiveTotient R : ℂ)⁻¹ * ∑ χ ∈ primitiveChars R, (‖dirichletL χ (1 / 2)‖ ^ 2 : ℂ) *
evalChar χ H * star (evalChar χ K)`. -/
noncomputable def twistedSecondMomentTwo (R H K : Fq[X]) : ℂ :=
  ((polyPrimitiveTotient R : ℂ))⁻¹ *
    ∑ χ ∈ primitiveChars R,
      (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K)

/-- Definitional unfolding of `twistedSecondMomentTwo`. -/
theorem twistedSecondMomentTwo_def (R H K : Fq[X]) :
    twistedSecondMomentTwo R H K =
      ((polyPrimitiveTotient R : ℂ))⁻¹ *
        ∑ χ ∈ primitiveChars R,
          (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K) := by rfl

/-- The single-twist second moment equals the two-twist second moment at `K = 1`. -/
theorem twistedSecondMomentOne_eq_two (R H : Fq[X]) :
    twistedSecondMomentOne R H = twistedSecondMomentTwo R H 1 := by
  rw [twistedSecondMomentOne_def, twistedSecondMomentTwo_def]
  congr 1
  exact Finset.sum_congr rfl fun χ _ ↦ by rw [evalChar_one_right, star_one, mul_one]

/-- Connection between `twistedSecondMomentOne` and the unnormalized sum `primeTwistedMoment`. -/
theorem twistedSecondMomentOne_eq_inv_mul_primeTwistedMoment (R H : Fq[X]) :
    twistedSecondMomentOne R H = ((polyPrimitiveTotient R : ℂ))⁻¹ * primeTwistedMoment R H := by
  rw [twistedSecondMomentOne_def, primeTwistedMoment_def]

/-- When `R` and `H` are not coprime, `twistedSecondMomentOne R H = 0`. -/
theorem twistedSecondMomentOne_eq_zero_of_not_isCoprime {R H : Fq[X]} (h : ¬ IsCoprime R H) :
    twistedSecondMomentOne R H = 0 := by
  rw [twistedSecondMomentOne_def, Finset.sum_eq_zero, mul_zero]
  intro χ _
  rw [(evalChar_eq_zero_iff χ H).mpr h, mul_zero]

/-- When `R` and `H * K` are not coprime, `twistedSecondMomentTwo R H K = 0`. -/
theorem twistedSecondMomentTwo_eq_zero_of_not_isCoprime {R H K : Fq[X]}
    (h : ¬ IsCoprime R (H * K)) : twistedSecondMomentTwo R H K = 0 := by
  rw [twistedSecondMomentTwo_def, Finset.sum_eq_zero, mul_zero]
  intro χ _
  rw [IsCoprime.mul_right_iff] at h
  rcases not_and_or.mp h with hH | hK
  · rw [(evalChar_eq_zero_iff χ H).mpr hH, mul_zero, zero_mul]
  · rw [(evalChar_eq_zero_iff χ K).mpr hK, star_zero, mul_zero]

/-- For `R ≠ 0`, any character `χ` modulo `R`, and `G` coprime to `R`,
`evalChar χ G * star (evalChar χ G) = 1`. -/
theorem evalChar_mul_star_self_of_isCoprime {R G : Fq[X]} (hR : R ≠ 0) (χ : DirichletCharMod R)
    (hG : IsCoprime R G) : evalChar χ G * star (evalChar χ G) = 1 := by
  have _ : Finite (Fq[X] ⧸ Ideal.span {R}) := finite_quotient_of_ne_zero hR
  let u := ((isUnit_mk_iff_isCoprime R G).mpr hG).unit
  have hu : (u : Fq[X] ⧸ Ideal.span {R}) = Ideal.Quotient.mk (Ideal.span {R}) G :=
    IsUnit.unit_spec _
  rw [evalChar_def, ← hu, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    MulChar.norm_apply_unit χ u]
  norm_num

/-- Cancelling a common factor `G` coprime to `R` from both twists in `twistedSecondMomentTwo`. -/
theorem twistedSecondMomentTwo_mul_left_cancel {R G H₀ K₀ : Fq[X]} (hG : IsCoprime R G) :
    twistedSecondMomentTwo R (G * H₀) (G * K₀) = twistedSecondMomentTwo R H₀ K₀ := by
  by_cases hR : R = 0
  · subst hR
    have hemp : primitiveChars (0 : Fq[X]) = ∅ := by ext χ; simp
    simp [twistedSecondMomentTwo_def, hemp]
  · rw [twistedSecondMomentTwo_def, twistedSecondMomentTwo_def]
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [evalChar_mul, evalChar_mul, star_mul']
    calc (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * (evalChar χ G * evalChar χ H₀) *
          (star (evalChar χ G) * star (evalChar χ K₀))
      _ = (evalChar χ G * star (evalChar χ G)) *
            ((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H₀ * star (evalChar χ K₀)) := by ring
      _ = (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H₀ * star (evalChar χ K₀) := by
            rw [evalChar_mul_star_self_of_isCoprime hR χ hG, one_mul]

/-- Congruence-inverse conjugation symmetry for `twistedSecondMomentOne`: when `R ≠ 0` and
`R ∣ J * H - 1`, `twistedSecondMomentOne R H` equals `star (twistedSecondMomentOne R J)`. -/
theorem twistedSecondMomentOne_eq_star_of_dvd_mul_sub_one {R H J : Fq[X]} (hR : R ≠ 0)
    (hdvd : R ∣ J * H - 1) :
    twistedSecondMomentOne R H = star (twistedSecondMomentOne R J) := by
  obtain ⟨k, hk⟩ := hdvd
  have hcopJ : IsCoprime R J := ⟨-k, H, by linear_combination hk⟩
  rw [twistedSecondMomentOne_def, twistedSecondMomentOne_def, star_mul', star_inv₀, star_natCast,
    star_sum]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hmul1 : evalChar χ J * evalChar χ H = 1 := by
    rw [← evalChar_mul, evalChar_congr_of_dvd_sub χ ⟨k, hk⟩, evalChar_one_right]
  have hmul2 : evalChar χ J * star (evalChar χ J) = 1 :=
    evalChar_mul_star_self_of_isCoprime hR χ hcopJ
  have hev : evalChar χ H = star (evalChar χ J) := by
    calc evalChar χ H
      _ = (evalChar χ J * star (evalChar χ J)) * evalChar χ H := by rw [hmul2, one_mul]
      _ = star (evalChar χ J) * (evalChar χ J * evalChar χ H) := by ring
      _ = star (evalChar χ J) := by rw [hmul1, mul_one]
  rw [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, ← RCLike.star_def, hev]

omit [Finite Fq] in
/-- Normalized monic greatest common divisor of `H, K : Fq[X]` (`0` when `H = K = 0`). -/
noncomputable def monicGcd (H K : Fq[X]) : Fq[X] := by
  classical
  exact if EuclideanDomain.gcd H K = 0 then 0
    else C (EuclideanDomain.gcd H K).leadingCoeff⁻¹ * EuclideanDomain.gcd H K

omit [Finite Fq] in
private theorem gcd_associated_of_decidableEq (H K : Fq[X]) (d₁ d₂ : DecidableEq Fq[X]) :
    Associated (@EuclideanDomain.gcd Fq[X] _ d₁ H K) (@EuclideanDomain.gcd Fq[X] _ d₂ H K) :=
  associated_of_dvd_dvd
    (@EuclideanDomain.dvd_gcd Fq[X] _ d₂ _ _ _
      (@EuclideanDomain.gcd_dvd_left Fq[X] _ d₁ H K)
      (@EuclideanDomain.gcd_dvd_right Fq[X] _ d₁ H K))
    (@EuclideanDomain.dvd_gcd Fq[X] _ d₁ _ _ _
      (@EuclideanDomain.gcd_dvd_left Fq[X] _ d₂ H K)
      (@EuclideanDomain.gcd_dvd_right Fq[X] _ d₂ H K))

omit [Finite Fq] in
private theorem gcd_eq_zero_of_decidableEq (H K : Fq[X]) (d : DecidableEq Fq[X]) :
    @EuclideanDomain.gcd Fq[X] _ d H K = 0 ↔ H = 0 ∧ K = 0 :=
  @EuclideanDomain.gcd_eq_zero_iff Fq[X] _ d H K

omit [Finite Fq] in
/-- Unfolding of `monicGcd` under any `DecidableEq Fq[X]` instance. -/
theorem monicGcd_def (H K : Fq[X]) [DecidableEq Fq[X]] :
    monicGcd H K = if EuclideanDomain.gcd H K = 0 then 0
      else C (EuclideanDomain.gcd H K).leadingCoeff⁻¹ * EuclideanDomain.gcd H K := by
  unfold monicGcd
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ ((gcd_eq_zero_of_decidableEq H K _).mpr
      ((gcd_eq_zero_of_decidableEq H K _).mp h₁))).elim
  · exact (h₁ ((gcd_eq_zero_of_decidableEq H K _).mpr
      ((gcd_eq_zero_of_decidableEq H K _).mp h₂))).elim
  · obtain ⟨hm₁, has₁⟩ := monicAssociate_spec h₁
    obtain ⟨hm₂, has₂⟩ := monicAssociate_spec h₂
    exact Polynomial.eq_of_monic_of_associated hm₁ hm₂
      (has₁.symm.trans ((gcd_associated_of_decidableEq H K _ _).trans has₂))

omit [Finite Fq] in
/-- Specification of `monicGcd H K` for monic `H, K : Fq[X]`: `G = monicGcd H K` is monic, divides
both `H` and `K`, and the quotients `H /ₘ G` and `K /ₘ G` are monic and coprime. -/
theorem monicGcd_spec {H K : Fq[X]} (hH : H.Monic) (hK : K.Monic) :
    (monicGcd H K).Monic ∧ monicGcd H K ∣ H ∧ monicGcd H K ∣ K ∧
      (H /ₘ monicGcd H K).Monic ∧ (K /ₘ monicGcd H K).Monic ∧
      monicGcd H K * (H /ₘ monicGcd H K) = H ∧
      monicGcd H K * (K /ₘ monicGcd H K) = K ∧
      IsCoprime (H /ₘ monicGcd H K) (K /ₘ monicGcd H K) := by
  classical
  let g₀ := EuclideanDomain.gcd H K
  let c := g₀.leadingCoeff
  let G := monicGcd H K
  let H₀ := H /ₘ G
  let K₀ := K /ₘ G
  have hg₀ : g₀ ≠ 0 := fun h0 ↦ hH.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hG_eq : G = C c⁻¹ * g₀ := by
    dsimp only [G, c, g₀]; rw [monicGcd_def, ite_eq_right hg₀]
  obtain ⟨hGm, hassoc⟩ := monicAssociate_spec hg₀
  change (C c⁻¹ * g₀).Monic at hGm
  change Associated g₀ (C c⁻¹ * g₀) at hassoc
  rw [← hG_eq] at hGm hassoc
  have hGH : G ∣ H := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left H K)
  have hGK : G ∣ K := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right H K)
  have hmulH : G * H₀ = H := by
    dsimp only [H₀]
    have hm := Polynomial.modByMonic_add_div H G
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGH, zero_add] at hm
  have hmulK : G * K₀ = K := by
    dsimp only [K₀]
    have hm := Polynomial.modByMonic_add_div K G
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGK, zero_add] at hm
  have hH₀m : H₀.Monic := monic_of_mul_monic_left hGm (hmulH.symm ▸ hH)
  have hK₀m : K₀.Monic := monic_of_mul_monic_left hGm (hmulK.symm ▸ hK)
  refine ⟨hGm, hGH, hGK, hH₀m, hK₀m, hmulH, hmulK, ?_⟩
  have hlc : c ≠ 0 := leadingCoeff_ne_zero.mpr hg₀
  have hg₀_G : g₀ = G * C c := by
    rw [hG_eq, mul_comm _ (C c), ← mul_assoc, ← C.map_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
  have hab : g₀ = H * EuclideanDomain.gcdA H K + K * EuclideanDomain.gcdB H K :=
    EuclideanDomain.gcd_eq_gcd_ab H K
  have hcancel : C c = H₀ * EuclideanDomain.gcdA H K + K₀ * EuclideanDomain.gcdB H K := by
    refine mul_left_cancel₀ hGm.ne_zero ?_
    calc G * C c = g₀ := hg₀_G.symm
      _ = H * EuclideanDomain.gcdA H K + K * EuclideanDomain.gcdB H K := hab
      _ = (G * H₀) * EuclideanDomain.gcdA H K + (G * K₀) * EuclideanDomain.gcdB H K := by
            rw [hmulH, hmulK]
      _ = G * (H₀ * EuclideanDomain.gcdA H K + K₀ * EuclideanDomain.gcdB H K) := by ring
  refine ⟨C c⁻¹ * EuclideanDomain.gcdA H K, C c⁻¹ * EuclideanDomain.gcdB H K, ?_⟩
  calc C c⁻¹ * EuclideanDomain.gcdA H K * H₀ + C c⁻¹ * EuclideanDomain.gcdB H K * K₀
    _ = C c⁻¹ * (H₀ * EuclideanDomain.gcdA H K + K₀ * EuclideanDomain.gcdB H K) := by ring
    _ = C c⁻¹ * C c := by rw [← hcancel]
    _ = 1 := by rw [← C.map_mul, inv_mul_cancel₀ hlc, C_1]

omit [Finite Fq] in
/-- For coprime monic polynomials `H` and `K`, `monicGcd H K = 1`. -/
theorem monicGcd_eq_one_of_isCoprime {H K : Fq[X]} (hH : H.Monic) (hK : K.Monic)
    (hcop : IsCoprime H K) : monicGcd H K = 1 := by
  obtain ⟨hGm, hGH, hGK, _⟩ := monicGcd_spec hH hK
  exact monic_eq_one_of_isUnit hGm (isCoprime_self.mp (isCoprime_of_dvd_of_dvd hcop hGH hGK))

end DefinitionsAndGCD

/-! ### 2. Primitive Even Characters and Unit-Orbit Orthogonality -/

section PrimitiveEvenOrthogonality

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Finite set of primitive even Dirichlet characters modulo `R : Fq[X]` (`∅` at `R = 0`). -/
noncomputable def primitiveEvenChars (R : Fq[X]) : Finset (DirichletCharMod R) := by
  classical exact (primitiveChars R).filter IsEvenChar

/-- Definitional unfolding of `primitiveEvenChars`. -/
theorem primitiveEvenChars_def (R : Fq[X])
    [DecidablePred (IsEvenChar : DirichletCharMod R → Prop)] :
    primitiveEvenChars R = (primitiveChars R).filter IsEvenChar := by
  ext χ; simp [primitiveEvenChars]

/-- Membership characterization for `primitiveEvenChars R`. -/
@[simp, grind =]
theorem mem_primitiveEvenChars_iff {R : Fq[X]} {χ : DirichletCharMod R} :
    χ ∈ primitiveEvenChars R ↔ R ≠ 0 ∧ IsPrimitiveChar χ ∧ IsEvenChar χ := by
  classical rw [primitiveEvenChars_def, Finset.mem_filter, mem_primitiveChars_iff, and_assoc]

/-- Membership in `primitiveEvenChars R` when `R ≠ 0`. -/
theorem mem_primitiveEvenChars {R : Fq[X]} (hR : R ≠ 0) {χ : DirichletCharMod R} :
    χ ∈ primitiveEvenChars R ↔ IsPrimitiveChar χ ∧ IsEvenChar χ := by
  rw [mem_primitiveEvenChars_iff, and_iff_right hR]

omit [Finite Fq] in
/-- Evenness of a Dirichlet character is invariant under `changeModulus`. -/
theorem isEvenChar_changeModulus_iff {F R : Fq[X]} (hFR : F ∣ R) (ψ : DirichletCharMod F) :
    IsEvenChar (changeModulus hFR ψ) ↔ IsEvenChar ψ := by
  simp only [isEvenChar_def]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have hcop : IsCoprime R (C c) :=
      ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← C.map_mul, inv_mul_cancel₀ hc, C_1]⟩
    rw [← evalChar_changeModulus_of_isCoprime hFR ψ hcop]
    exact h c hc
  · have hcop : IsCoprime R (C c) :=
      ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← C.map_mul, inv_mul_cancel₀ hc, C_1]⟩
    rw [evalChar_changeModulus_of_isCoprime hFR ψ hcop]
    exact h c hc

omit [Finite Fq] in
private theorem divByMonic_mul_self_of_dvd {R E : Fq[X]} (hEm : E.Monic) (hdvd : E ∣ R) :
    E * (R /ₘ E) = R := by
  have hm := Polynomial.modByMonic_add_div R E
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hEm).mpr hdvd, zero_add] at hm

private theorem sum_allEvenChars_evalChar_mul_conj {D X₀ Y₀ : Fq[X]} (hDm : D.Monic)
    (hX : IsCoprime D X₀) (hY : IsCoprime D Y₀)
    [DecidablePred (IsEvenChar : DirichletCharMod D → Prop)]
    [DecidablePred (fun c : Fqˣ ↦ D ∣ X₀ - C (c : Fq) * Y₀)] :
    ∑ χ ∈ (allChars D).filter IsEvenChar, evalChar χ X₀ * star (evalChar χ Y₀) =
      (((Nat.card Fq : ℂ) - 1))⁻¹ * (Polynomial.polyTotient D : ℂ) *
        ∑ c ∈ fqUnitsFinset Fq, if D ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0 := by
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  have hq1_ne : (Nat.card Fq : ℂ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast hq2
    have hre : ((Nat.card Fq : ℂ) - 1).re ≠ 0 := by simp; linarith
    exact fun h0 ↦ hre (by rw [h0, Complex.zero_re])
  by_cases hD1 : D = 1
  · subst hD1
    have hsub : Subsingleton (Fq[X] ⧸ Ideal.span {(1 : Fq[X])}) :=
      Ideal.span_singleton_one (α := Fq[X]) ▸ Submodule.Quotient.subsingleton_iff.mpr rfl
    have hall1 : (allChars (1 : Fq[X])).filter IsEvenChar = {1} := by
      ext χ
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
      · ext x
        have hx1 : x = 1 := Units.ext (Subsingleton.elim _ _)
        rw [hx1, Units.val_one, MulChar.map_one, MulChar.map_one]
      · subst h
        refine ⟨mem_allChars one_ne_zero 1, fun c hc ↦ ?_⟩
        classical
        rw [evalChar_one_char, ite_eq_left isCoprime_one_left]
    rw [hall1, Finset.sum_singleton, Polynomial.polyTotient_one, Nat.cast_one, mul_one]
    have hev1 : evalChar (1 : DirichletCharMod (1 : Fq[X])) X₀ = 1 := by
      classical rw [evalChar_one_char, ite_eq_left isCoprime_one_left]
    have hev2 : evalChar (1 : DirichletCharMod (1 : Fq[X])) Y₀ = 1 := by
      classical rw [evalChar_one_char, ite_eq_left isCoprime_one_left]
    have hdvd1 : ∀ c ∈ fqUnitsFinset Fq,
        (if (1 : Fq[X]) ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0) = 1 :=
      fun _ _ ↦ ite_eq_left (one_dvd _)
    rw [hev1, hev2, star_one, mul_one, Finset.sum_congr rfl hdvd1, Finset.sum_const,
      card_fqUnitsFinset, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ Nat.card Fq),
      Nat.cast_one, inv_mul_cancel₀ hq1_ne]
  · have hd : 1 ≤ D.natDegree := by
      by_contra hlt
      have hd0 : D.natDegree = 0 := by omega
      have hc := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hc] at hDm hD1; rw [Monic.def, leadingCoeff_C] at hDm; rw [hDm, C_1] at hD1
      exact hD1 rfl
    have _ : Finite (Fq[X] ⧸ Ideal.span {D}) := finite_quotient_of_ne_zero hDm.ne_zero
    have _ : NeZero (Monoid.exponent (Fq[X] ⧸ Ideal.span {D})ˣ) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Fq[X] ⧸ Ideal.span {D})ˣ) :=
      MulChar.hasEnoughRootsOfUnity_complex _
    let ιC : Fqˣ →* (Fq[X] ⧸ Ideal.span {D})ˣ :=
      Units.map ((Ideal.Quotient.mk (Ideal.span {D})).comp C).toMonoidHom
    have hιC_inj : Function.Injective ιC := fun u₁ u₂ heq ↦ by
      have hval := congrArg Units.val heq
      change Ideal.Quotient.mk (Ideal.span {D}) (C u₁.val) =
        Ideal.Quotient.mk (Ideal.span {D}) (C u₂.val) at hval
      rw [Ideal.Quotient.eq, ← C_sub, Ideal.mem_span_singleton] at hval
      apply Units.ext; by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hval (C_ne_zero.mpr (sub_ne_zero.mpr hne))
      rw [natDegree_C] at hle; omega
    have heven_eq : (allChars D).filter IsEvenChar = MulChar.annihilatorFinset ℂ ιC.range := by
      ext χ
      rw [Finset.mem_filter, and_iff_right (mem_allChars hDm.ne_zero χ),
        MulChar.mem_annihilatorFinset]
      refine ⟨fun hev u ⟨c, hc⟩ ↦ ?_,
        fun hann c hc0 ↦ hann (ιC (Units.mk0 c hc0)) ⟨Units.mk0 c hc0, rfl⟩⟩
      rw [← hc]; exact hev c.val c.ne_zero
    have hidx_eq : ((Nat.card Fq - 1) * ιC.range.index : ℕ) = Polynomial.polyTotient D := by
      have heq1 : Nat.card ιC.range = Nat.card Fqˣ :=
        (Nat.card_congr (Equiv.ofInjective ιC hιC_inj)).symm
      have hcard_range : Nat.card ιC.range = Nat.card Fq - 1 := by
        rw [heq1, ← card_fqUnitsFinset]
        let _ : Fintype Fqˣ := Fintype.ofFinite Fqˣ
        rw [fqUnitsFinset_def, Set.Finite.toFinset_univ, Finset.card_univ, Nat.card_eq_fintype_card]
      rw [← hcard_range, Subgroup.card_mul_index, Polynomial.polyTotient_of_ne_zero hDm.ne_zero]
    have hidx_cast : (ιC.range.index : ℂ) =
        (((Nat.card Fq : ℂ) - 1))⁻¹ * (Polynomial.polyTotient D : ℂ) := by
      have h1 : (((Nat.card Fq : ℂ) - 1) * (ιC.range.index : ℂ)) = (Polynomial.polyTotient D : ℂ) :=
        by rw [← hidx_eq, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Nat.card Fq), Nat.cast_one]
      rw [← h1, inv_mul_cancel_left₀ hq1_ne]
    let uX := ((isUnit_mk_iff_isCoprime D X₀).mpr hX).unit
    let uY := ((isUnit_mk_iff_isCoprime D Y₀).mpr hY).unit
    have huX : (uX : Fq[X] ⧸ Ideal.span {D}) = Ideal.Quotient.mk (Ideal.span {D}) X₀ :=
      IsUnit.unit_spec _
    have huY : (uY : Fq[X] ⧸ Ideal.span {D}) = Ideal.Quotient.mk (Ideal.span {D}) Y₀ :=
      IsUnit.unit_spec _
    have hterm : ∀ χ : DirichletCharMod D,
        evalChar χ X₀ * star (evalChar χ Y₀) = χ ((uX * uY⁻¹ : (Fq[X] ⧸ Ideal.span {D})ˣ) : _) :=
      fun χ ↦ by
        rw [evalChar_def, evalChar_def, ← huX, ← huY, MulChar.star_apply_complex,
          MulChar.inv_apply_unit, ← map_mul, Units.val_mul]
    simp_rw [hterm]
    let _ : Decidable (uX * uY⁻¹ ∈ ιC.range) := Classical.propDecidable _
    rw [heven_eq, MulChar.sum_annihilatorFinset_unit, hidx_cast]
    have hmem_iff : uX * uY⁻¹ ∈ ιC.range ↔ ∃ c : Fqˣ, D ∣ X₀ - C (c : Fq) * Y₀ := by
      rw [MonoidHom.mem_range]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hdvd⟩ ↦ ⟨c, ?_⟩⟩
      · have h1 : uX = ιC c * uY := by rw [hc, mul_assoc, inv_mul_cancel, mul_one]
        have hval := congrArg Units.val h1
        rw [Units.val_mul, huX, huY] at hval
        change Ideal.Quotient.mk _ X₀ = Ideal.Quotient.mk _ (C (c : Fq)) * Ideal.Quotient.mk _ Y₀
          at hval
        rwa [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hval
      · apply Units.ext
        have h1 : uX = ιC c * uY := by
          apply Units.ext; rw [Units.val_mul, huX, huY]
          change Ideal.Quotient.mk _ X₀ = Ideal.Quotient.mk _ (C (c : Fq)) * Ideal.Quotient.mk _ Y₀
          rwa [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        rw [h1, mul_assoc, mul_inv_cancel, mul_one]
    have huniq : ∀ c₁ c₂ : Fqˣ,
        D ∣ X₀ - C (c₁ : Fq) * Y₀ → D ∣ X₀ - C (c₂ : Fq) * Y₀ → c₁ = c₂ := by
      intro c₁ c₂ h₁ h₂
      have hsub : D ∣ C ((c₂ : Fq) - (c₁ : Fq)) * Y₀ := by
        have hdvd := dvd_sub h₁ h₂
        have heq : (X₀ - C (c₁ : Fq) * Y₀) - (X₀ - C (c₂ : Fq) * Y₀) =
            C ((c₂ : Fq) - (c₁ : Fq)) * Y₀ := by rw [C_sub]; ring
        rwa [heq] at hdvd
      have hC : D ∣ C ((c₂ : Fq) - (c₁ : Fq)) := hY.dvd_of_dvd_mul_right hsub
      apply Units.ext; by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hC
        (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne)))
      rw [natDegree_C] at hle; omega
    by_cases hmem : uX * uY⁻¹ ∈ ιC.range
    · obtain ⟨c₀, hc₀⟩ := hmem_iff.mp hmem
      rw [ite_eq_left hmem]
      have hsum1 :
          (∑ c ∈ fqUnitsFinset Fq, if D ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single c₀
          (fun c _ hc ↦ ite_eq_right (fun hdvd ↦ hc (huniq c c₀ hdvd hc₀)))
          (fun hnot ↦ (hnot (mem_fqUnitsFinset c₀)).elim), ite_eq_left hc₀]
      rw [hsum1, mul_one]
    · rw [ite_eq_right hmem]
      have hsum0 :
          (∑ c ∈ fqUnitsFinset Fq, if D ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hdvd ↦ hmem (hmem_iff.mpr ⟨c, hdvd⟩)
      rw [hsum0, mul_zero]

/-- **Primitive even character orthogonality**: for monic `R : Fq[X]` and polynomials `X₀, Y₀`
coprime to `R`, summing `evalChar χ X₀ * star (evalChar χ Y₀)` over `χ ∈ primitiveEvenChars R`
yields `((Nat.card Fq : ℂ) - 1)⁻¹ * ∑ c ∈ fqUnitsFinset Fq, ∑ F ∈ (monicDivisors R).filter
(· ∣ X₀ - C c * Y₀), μ(R /ₘ F) * φ(F)`. -/
theorem sum_primitiveEvenChars_evalChar_mul_conj {R X₀ Y₀ : Fq[X]} (hR : R.Monic)
    (hX : IsCoprime R X₀) (hY : IsCoprime R Y₀)
    [∀ c : Fqˣ, DecidablePred (fun F : Fq[X] ↦ F ∣ X₀ - C (c : Fq) * Y₀)] :
    ∑ χ ∈ primitiveEvenChars R, evalChar χ X₀ * star (evalChar χ Y₀) =
      (((Nat.card Fq : ℂ) - 1))⁻¹ *
        ∑ c ∈ fqUnitsFinset Fq,
          ∑ F ∈ (Polynomial.monicDivisors R).filter (fun F ↦ F ∣ X₀ - C (c : Fq) * Y₀),
            (polyMoebius (R /ₘ F) : ℂ) * (Polynomial.polyTotient F : ℂ) := by
  classical
  let H : Fq[X] → ℂ := fun F ↦ ∑ ψ ∈ primitiveEvenChars F, evalChar ψ X₀ * star (evalChar ψ Y₀)
  let G : Fq[X] → ℂ := fun D ↦ (((Nat.card Fq : ℂ) - 1))⁻¹ * (Polynomial.polyTotient D : ℂ) *
    ∑ c ∈ fqUnitsFinset Fq, if D ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0
  have hpart : ∀ D : Fq[X], D.Monic → D ∣ R → G D = ∑ F ∈ Polynomial.monicDivisors D, H F :=
    fun D hDm hDR ↦ by
      have hXD : IsCoprime D X₀ := isCoprime_of_dvd_of_dvd hX hDR dvd_rfl
      have hYD : IsCoprime D Y₀ := isCoprime_of_dvd_of_dvd hY hDR dvd_rfl
      dsimp only [G]
      rw [← sum_allEvenChars_evalChar_mul_conj hDm hXD hYD]
      have hmaps : ∀ χ ∈ (allChars D).filter IsEvenChar,
          conductorPoly χ ∈ Polynomial.monicDivisors D := fun χ _ ↦ by
        obtain ⟨hCm, hCD, _⟩ := conductorPoly_spec hDm χ
        exact (mem_monicDivisors_of_ne_zero hDm.ne_zero).mpr ⟨hCm, hCD⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      conv_lhs => rw [← Finset.sum_attach (Polynomial.monicDivisors D)]
      conv_rhs => rw [← Finset.sum_attach (Polynomial.monicDivisors D)]
      refine Finset.sum_congr rfl fun ⟨F, hF⟩ _ ↦ ?_
      obtain ⟨hFm, hFD⟩ := (mem_monicDivisors_of_ne_zero hDm.ne_zero).mp hF
      symm
      refine Finset.sum_bij (fun ψ _ ↦ changeModulus hFD ψ) ?_ ?_ ?_ ?_
      · intro ψ hψ
        obtain ⟨hprim, hev⟩ := (mem_primitiveEvenChars hFm.ne_zero).mp hψ
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨mem_allChars hDm.ne_zero _, (isEvenChar_changeModulus_iff hFD ψ).mpr hev⟩,
          (conductorPoly_changeModulus hFm hDm hFD ψ).trans hprim⟩
      · exact fun _ _ _ _ heq ↦ changeModulus_injective hDm.ne_zero hFD heq
      · intro χ hχ
        obtain ⟨⟨_, hev⟩, hcond⟩ := (Finset.mem_filter.mp hχ).imp_left Finset.mem_filter.mp
        obtain ⟨_, ψ, rfl⟩ :=
          (isInducedModulus_iff_conductorPoly_dvd hDm hFD χ).mpr (hcond ▸ dvd_rfl)
        refine ⟨ψ, (mem_primitiveEvenChars hFm.ne_zero).mpr ⟨?_, ?_⟩, rfl⟩
        · rw [isPrimitiveChar_def, ← conductorPoly_changeModulus hFm hDm hFD ψ]; exact hcond
        · exact (isEvenChar_changeModulus_iff hFD ψ).mp hev
      · intro ψ _
        rw [evalChar_changeModulus_of_isCoprime hFD ψ hXD,
          evalChar_changeModulus_of_isCoprime hFD ψ hYD]
  have hdiv_spec : ∀ E ∈ Polynomial.monicDivisors R,
      (R /ₘ E).Monic ∧ R = E * (R /ₘ E) ∧ (R /ₘ E) ∣ R := fun E hE ↦ by
    obtain ⟨hEm, hdvd⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hE
    have hRE := (divByMonic_mul_self_of_dvd hEm hdvd).symm
    exact ⟨monic_of_mul_monic_left hEm (hRE ▸ hR), hRE, ⟨E, hRE.trans (mul_comm _ _)⟩⟩
  have hmoeb_inv : H R = ∑ F ∈ Polynomial.monicDivisors R, (polyMoebius (R /ₘ F) : ℂ) * G F := by
    have hexp : ∑ E ∈ Polynomial.monicDivisors R, (polyMoebius E : ℂ) * G (R /ₘ E) =
        ∑ F ∈ Polynomial.monicDivisors R,
          H F * ∑ E ∈ Polynomial.monicDivisors (R /ₘ F), (polyMoebius E : ℂ) := by
      have h1 : ∑ E ∈ Polynomial.monicDivisors R, (polyMoebius E : ℂ) * G (R /ₘ E) =
          ∑ E ∈ Polynomial.monicDivisors R,
            ∑ F ∈ Polynomial.monicDivisors (R /ₘ E), (polyMoebius E : ℂ) * H F :=
        Finset.sum_congr rfl fun E hE ↦ by
          obtain ⟨hQm, _, hQR⟩ := hdiv_spec E hE
          rw [hpart (R /ₘ E) hQm hQR, Finset.mul_sum]
      rw [h1, Finset.sum_sigma']
      conv_rhs => rw [Finset.sum_congr rfl fun F _ ↦ Finset.mul_sum _ _ _, Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
        (fun p _ ↦ mul_comm (polyMoebius p.1 : ℂ) _)
      · rintro ⟨E, F⟩ hp; simp only [Finset.mem_sigma] at hp ⊢
        obtain ⟨hEm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hp.1
        obtain ⟨hQm, hRE, _⟩ := hdiv_spec E hp.1
        obtain ⟨hFm, d, hd⟩ := (mem_monicDivisors_of_ne_zero hQm.ne_zero).mp hp.2
        have hFR : F ∈ Polynomial.monicDivisors R :=
          (mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hFm, ⟨E * d, by rw [hRE, hd]; ring⟩⟩
        obtain ⟨hQ'm, hRF, _⟩ := hdiv_spec F hFR
        have hEd : R /ₘ F = E * d := mul_left_cancel₀ hFm.ne_zero (by rw [← hRF, hRE, hd]; ring)
        exact ⟨hFR, (mem_monicDivisors_of_ne_zero hQ'm.ne_zero).mpr ⟨hEm, ⟨d, hEd⟩⟩⟩
      · rintro ⟨E₁, F₁⟩ _ ⟨E₂, F₂⟩ _ h; injection h with hF hE; subst hF hE; rfl
      · rintro ⟨F, E⟩ hp; simp only [Finset.mem_sigma] at hp
        obtain ⟨hFm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hp.1
        obtain ⟨hQ'm, hRF, _⟩ := hdiv_spec F hp.1
        obtain ⟨hEm, d, hd⟩ := (mem_monicDivisors_of_ne_zero hQ'm.ne_zero).mp hp.2
        have hER : E ∈ Polynomial.monicDivisors R :=
          (mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hEm, ⟨F * d, by rw [hRF, hd]; ring⟩⟩
        obtain ⟨hQm, hRE, _⟩ := hdiv_spec E hER
        have hFd : R /ₘ E = F * d := mul_left_cancel₀ hEm.ne_zero (by rw [← hRE, hRF, hd]; ring)
        exact ⟨⟨E, F⟩, Finset.mem_sigma.mpr
          ⟨hER, (mem_monicDivisors_of_ne_zero hQm.ne_zero).mpr ⟨hFm, ⟨d, hFd⟩⟩⟩, rfl⟩
    have hsingle : ∀ F ∈ Polynomial.monicDivisors R,
        H F * ∑ E ∈ Polynomial.monicDivisors (R /ₘ F), (polyMoebius E : ℂ) =
          if F = R then H R else 0 := fun F hF ↦ by
      obtain ⟨hFm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hF
      obtain ⟨hQ'm, hRF, _⟩ := hdiv_spec F hF
      have hmoeb := congrArg (Int.cast : ℤ → ℂ) (sum_monicDivisors_polyMoebius hQ'm)
      push_cast at hmoeb; rw [hmoeb]
      have heq_iff : (R /ₘ F = 1) ↔ F = R :=
        ⟨fun h1 ↦ by rw [hRF, h1, mul_one],
          fun hFR_eq ↦ by subst hFR_eq; exact mul_left_cancel₀ hFm.ne_zero (by rw [← hRF, mul_one])⟩
      by_cases h1 : R /ₘ F = 1
      · rw [ite_eq_left h1, ite_eq_left (heq_iff.mp h1), heq_iff.mp h1, mul_one]
      · rw [ite_eq_right h1, ite_eq_right (mt heq_iff.mpr h1), mul_zero]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq',
      ite_eq_left ((mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hR, dvd_rfl⟩)] at hexp
    rw [← hexp]
    have hdiv_inv : ∀ E ∈ Polynomial.monicDivisors R,
        (R /ₘ E) ∈ Polynomial.monicDivisors R ∧ R /ₘ (R /ₘ E) = E := fun E hE ↦ by
      obtain ⟨hEm, _⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hE
      obtain ⟨hqm, hRE, hQdvd⟩ := hdiv_spec E hE
      have hER : (R /ₘ E) ∈ Polynomial.monicDivisors R :=
        (mem_monicDivisors_of_ne_zero hR.ne_zero).mpr ⟨hqm, hQdvd⟩
      refine ⟨hER, mul_left_cancel₀ hqm.ne_zero ?_⟩
      exact (divByMonic_mul_self_of_dvd hqm hQdvd).trans (hRE.trans (mul_comm _ _))
    exact Finset.sum_bij (fun E _ ↦ R /ₘ E) (fun E hE ↦ (hdiv_inv E hE).1)
      (fun E₁ hE₁ E₂ hE₂ heq ↦ by rw [← (hdiv_inv E₁ hE₁).2, heq, (hdiv_inv E₂ hE₂).2])
      (fun F hF ↦ ⟨R /ₘ F, (hdiv_inv F hF).1, (hdiv_inv F hF).2⟩)
      (fun E hE ↦ by rw [(hdiv_inv E hE).2])
  change H R = _
  rw [hmoeb_inv]
  have hterm : ∀ F ∈ Polynomial.monicDivisors R,
      (polyMoebius (R /ₘ F) : ℂ) * G F =
        (((Nat.card Fq : ℂ) - 1))⁻¹ *
          ∑ c ∈ fqUnitsFinset Fq,
            if F ∣ X₀ - C (c : Fq) * Y₀ then
              (polyMoebius (R /ₘ F) : ℂ) * (Polynomial.polyTotient F : ℂ)
            else 0 := fun F _ ↦ by
    dsimp only [G]
    calc (polyMoebius (R /ₘ F) : ℂ) *
          ((((Nat.card Fq : ℂ) - 1))⁻¹ * (Polynomial.polyTotient F : ℂ) *
            ∑ c ∈ fqUnitsFinset Fq, if F ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0)
      _ = (((Nat.card Fq : ℂ) - 1))⁻¹ *
            ((polyMoebius (R /ₘ F) : ℂ) * (Polynomial.polyTotient F : ℂ) *
              ∑ c ∈ fqUnitsFinset Fq, if F ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0) := by ring
      _ = _ := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_filter]

end PrimitiveEvenOrthogonality

end Papers.arxiv_2306_08493
