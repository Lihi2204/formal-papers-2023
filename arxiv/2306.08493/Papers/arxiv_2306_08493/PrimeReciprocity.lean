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

public import Papers.arxiv_2306_08493.Characters

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Prime-Modulus Moments and Master Congruence Reciprocity over $\mathbb{F}_q[T]$

Foundational definitions, parity-orthogonality moment reductions, and the master polynomial
congruence reciprocity identity under standard Lean axioms for prime-modulus twisted second
moments of polynomial Dirichlet $L$-functions at $s = 1/2$ over $\mathbb{F}_q[T]$. Djanković's
single-twist prime reciprocity law and the Djanković–Đokić–Lelas odd and even triple reciprocity
laws are derived from these identities in `Papers.arxiv_2306_08493.PrimeReciprocityLaws`.

## Main declarations

* `Papers.arxiv_2306_08493.primeTwistedMoment`,
  `Papers.arxiv_2306_08493.primeTwistedMoment_def`: single-twist second moment
  $\mathcal{S}(P, H) = \sideset{}{^*}\sum_{\chi \pmod P} |L(1/2, \chi)|^2 \chi(H)$.
* `Papers.arxiv_2306_08493.primeEvenTwistedMoment`,
  `Papers.arxiv_2306_08493.primeEvenTwistedMoment_def`: normalized even two-twist second moment
  $\mathcal{S}^+(Q; H, K)$.
* `Papers.arxiv_2306_08493.primeOddTwistedMoment`,
  `Papers.arxiv_2306_08493.primeOddTwistedMoment_def`: normalized odd two-twist second moment
  $\mathcal{S}^-(Q; H, K)$.
* `Papers.arxiv_2306_08493.congruenceMoment`, `Papers.arxiv_2306_08493.congruenceMoment_def`,
  `Papers.arxiv_2306_08493.primeTwistedMoment_eq_congruenceMoment`,
  `Papers.arxiv_2306_08493.primeEvenTwistedMoment_eq_congruenceMoment`,
  `Papers.arxiv_2306_08493.primeOddTwistedMoment_eq_congruenceMoment`: norm-weighted polynomial
  congruence moments and character-orthogonality expansions of $\mathcal{S}(Q, H)$ and
  $\mathcal{S}^\pm(Q; H, K)$.
* `Papers.arxiv_2306_08493.master_congruence_reciprocity`: exact polynomial-division reciprocity
  identity relating `congruenceMoment Q H K c`, `congruenceMoment H K Q (-c⁻¹)`, and
  `congruenceMoment K H Q (-c)` when $\deg(H) + \deg(K) \le \deg(Q)$.

## Source correspondence

* `main.tex`, Section 1 (lines 119–148):
  * Single-twist prime moment $\mathcal{S}(P, H)$ (line 121): `primeTwistedMoment`.
  * Normalized two-twist prime moments $\mathcal{S}^\pm(Q; H, K)$, eq. (1.3)
    `\label{secondmonenttwotwist}` (lines 131–134): `primeEvenTwistedMoment`,
    `primeOddTwistedMoment`.
  * Congruence-sum expansion and division reciprocity underlying Theorem 1.4 and Theorem 1.5
    (`\label{Ch9primetwotwist}`, completed in `PrimeReciprocityLaws`):
    `primeTwistedMoment_eq_congruenceMoment`, `primeEvenTwistedMoment_eq_congruenceMoment`,
    `primeOddTwistedMoment_eq_congruenceMoment`, `master_congruence_reciprocity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Prime-Modulus Twisted Second Moment Definitions -/

section Definitions

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Single-twist central second moment $\mathcal{S}(P, H)$ of primitive Dirichlet $L$-functions
modulo `P : Fq[X]`:
`∑ χ ∈ primitiveChars P, (‖dirichletL χ (1 / 2)‖ ^ 2 : ℂ) * evalChar χ H`. -/
noncomputable def primeTwistedMoment (P H : Fq[X]) : ℂ :=
  ∑ χ ∈ primitiveChars P, (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H

/-- Definitional unfolding of `primeTwistedMoment`. -/
theorem primeTwistedMoment_def (P H : Fq[X]) :
    primeTwistedMoment P H =
      ∑ χ ∈ primitiveChars P, (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H := rfl

/-- Normalized even two-twist central second moment $\mathcal{S}^+(Q; H, K)$ modulo `Q : Fq[X]`:
`(|Q|^(1/2) / φ^+(Q)) * ∑ χ ∈ (evenChars Q).erase 1, ‖L(1/2, χ)‖^2 * χ(H) * star (χ(K))`. -/
noncomputable def primeEvenTwistedMoment (Q H K : Fq[X]) : ℂ := by
  classical
  exact (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (evenCharCount Q : ℝ) : ℝ) : ℂ) *
    ∑ χ ∈ (evenChars Q).erase 1,
      (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K)

/-- Definitional unfolding of `primeEvenTwistedMoment`. -/
theorem primeEvenTwistedMoment_def (Q H K : Fq[X]) [DecidableEq (DirichletCharMod Q)] :
    primeEvenTwistedMoment Q H K =
      (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (evenCharCount Q : ℝ) : ℝ) : ℂ) *
        ∑ χ ∈ (evenChars Q).erase 1,
          (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K) := by
  unfold primeEvenTwistedMoment
  congr 2
  ext χ
  simp

/-- Normalized odd two-twist central second moment $\mathcal{S}^-(Q; H, K)$ modulo `Q : Fq[X]`:
`(|Q|^(1/2) / φ^-(Q)) * ∑ χ ∈ oddChars Q, ‖L(1/2, χ)‖^2 * χ(H) * star (χ(K))`. -/
noncomputable def primeOddTwistedMoment (Q H K : Fq[X]) : ℂ :=
  (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (oddCharCount Q : ℝ) : ℝ) : ℂ) *
    ∑ χ ∈ oddChars Q,
      (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K)

/-- Definitional unfolding of `primeOddTwistedMoment`. -/
theorem primeOddTwistedMoment_def (Q H K : Fq[X]) :
    primeOddTwistedMoment Q H K =
      (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (oddCharCount Q : ℝ) : ℝ) : ℂ) *
        ∑ χ ∈ oddChars Q,
          (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K) := rfl

end Definitions

/-! ### 2. Real Norm Powers, Parity Orthogonality, and Reduction to Congruence Sums -/

section MomentExpansion

private noncomputable def qHalf (Fq : Type*) : ℝ :=
  (Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2)

/-- Real value $(1 - q^{1/2})^{-1}$ of $\zeta_{\mathbb{A}}(1/2)$ at the central point $s = 1/2$. -/
noncomputable def zetaHalf (Fq : Type*) : ℝ :=
  (1 - (Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹

/-- Definitional unfolding of `zetaHalf`. -/
theorem zetaHalf_def (Fq : Type*) :
    zetaHalf Fq = (1 - (Nat.card Fq : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := rfl

private theorem one_lt_qHalf {Fq : Type*} [Field Fq] [Finite Fq] : 1 < qHalf Fq := by
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Nat.card Fq)) (by positivity)

private theorem qHalf_pos {Fq : Type*} [Field Fq] [Finite Fq] : 0 < qHalf Fq :=
  zero_lt_one.trans one_lt_qHalf

private theorem qHalf_ne_zero {Fq : Type*} [Field Fq] [Finite Fq] : qHalf Fq ≠ 0 := qHalf_pos.ne'

private theorem qHalf_sq (Fq : Type*) : qHalf Fq ^ 2 = (Nat.card Fq : ℝ) := by
  dsimp only [qHalf]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

/-- Coercion of `zetaHalf Fq` to `ℂ` agrees with `zetaPoly Fq (1 / 2)`. -/
theorem ofReal_zetaHalf (Fq : Type*) :
    ((zetaHalf Fq : ℝ) : ℂ) = zetaPoly Fq (1 / 2 : ℂ) := by
  rw [zetaHalf_def, zetaPoly_def]
  have hsub : (1 : ℂ) - (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast; rfl

private theorem polyNorm_rpow_half_of_ne_zero {Fq : Type*} [Field Fq] {f : Fq[X]} (hf : f ≠ 0) :
    (Polynomial.polyNorm f : ℝ) ^ ((1 : ℝ) / 2) = qHalf Fq ^ f.natDegree := by
  rw [Polynomial.polyNorm_of_ne_zero hf, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm, Real.rpow_mul (Nat.cast_nonneg _),
    Real.rpow_natCast, qHalf]

private theorem polyNorm_rpow_half_of_monic {Fq : Type*} [Field Fq] {f : Fq[X]} (hf : f.Monic) :
    (Polynomial.polyNorm f : ℝ) ^ ((1 : ℝ) / 2) = qHalf Fq ^ f.natDegree :=
  polyNorm_rpow_half_of_ne_zero hf.ne_zero

private theorem ofReal_polyNorm_rpow_half {Fq : Type*} [Field Fq] (f : Fq[X]) :
    (((Polynomial.polyNorm f : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
      (Polynomial.polyNorm f : ℂ) ^ (1 / 2 : ℂ) := by
  have hhalf : (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hhalf, ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _)]

private theorem isUnit_quotient_mk_of_isCoprime {Fq : Type*} [Field Fq] {R f : Fq[X]}
    (hcop : IsCoprime R f) : IsUnit (Ideal.Quotient.mk (Ideal.span {R}) f) := by
  obtain ⟨a, b, hab⟩ := hcop
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {R}) b, ?_⟩
  have hz : Ideal.Quotient.mk (Ideal.span {R}) (a * R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, mul_comm _ _⟩)
  rw [← map_mul, mul_comm, ← zero_add (Ideal.Quotient.mk _ (b * f)), ← hz, ← map_add, hab, map_one]

private theorem isEvenChar_one {Fq : Type*} [Field Fq] (R : Fq[X]) :
    IsEvenChar (1 : DirichletCharMod R) := by
  intro c hc; classical
  have hcop : IsCoprime R (C c) :=
    ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← C.map_mul, inv_mul_cancel₀ hc, C_1]⟩
  rw [evalChar_one_char, ite_eq_left hcop]

/-- Finite set of all nonzero elements `Fqˣ` of a finite field `Fq`. -/
noncomputable def fqUnitsFinset (Fq : Type*) [Field Fq] [Finite Fq] : Finset Fqˣ :=
  (Set.univ : Set Fqˣ).toFinite.toFinset

/-- Definitional unfolding of `fqUnitsFinset`. -/
theorem fqUnitsFinset_def (Fq : Type*) [Field Fq] [Finite Fq] :
    fqUnitsFinset Fq = (Set.univ : Set Fqˣ).toFinite.toFinset := rfl

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Every unit `c : Fqˣ` belongs to `fqUnitsFinset Fq`. -/
@[simp] theorem mem_fqUnitsFinset (c : Fqˣ) : c ∈ fqUnitsFinset Fq := by
  simp [fqUnitsFinset]

/-- Cardinality of `fqUnitsFinset Fq` equals `Nat.card Fq - 1`. -/
theorem card_fqUnitsFinset : (fqUnitsFinset Fq).card = Nat.card Fq - 1 := by
  classical
  let _ : Fintype Fqˣ := Fintype.ofFinite Fqˣ
  have heq : fqUnitsFinset Fq = Finset.univ := by simp [fqUnitsFinset]
  rw [heq, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hsum : Nat.card {x : Fq // x = 0} + Nat.card {x : Fq // ¬ x = 0} = Nat.card Fq := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (· = (0 : Fq)))]
  have hzero : Nat.card {x : Fq // x = 0} = 1 := Nat.card_unique
  have hunits : Nat.card Fqˣ = Nat.card {x : Fq // ¬ x = 0} := Nat.card_congr unitsEquivNeZero
  omega

private theorem sum_monicPolysLt_inv_rpow_half (d : ℕ) :
    ∑ A ∈ monicPolysLt Fq d, ((Polynomial.polyNorm A : ℝ) ^ ((1 : ℝ) / 2))⁻¹ =
      -zetaHalf Fq * (qHalf Fq ^ d - 1) := by
  classical
  rw [monicPolysLt_def, Finset.sum_biUnion fun _ _ _ _ hij ↦ disjoint_monicPolysOfNatDegree hij]
  have hslice (k : ℕ) :
      ∑ A ∈ Polynomial.monicPolysOfNatDegree Fq k,
          ((Polynomial.polyNorm A : ℝ) ^ ((1 : ℝ) / 2))⁻¹ = qHalf Fq ^ k := by
    have hcongr : ∀ A ∈ Polynomial.monicPolysOfNatDegree Fq k,
        ((Polynomial.polyNorm A : ℝ) ^ ((1 : ℝ) / 2))⁻¹ = (qHalf Fq ^ k)⁻¹ := fun A hA ↦ by
      obtain ⟨hAm, hdeg⟩ := (mem_monicPolysOfNatDegree k).mp hA
      rw [polyNorm_rpow_half_of_monic hAm, hdeg]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow, ← qHalf_sq Fq, ← pow_mul, mul_comm 2 k, pow_mul, sq, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero k qHalf_ne_zero), mul_one]
  simp_rw [hslice]
  have hne : qHalf Fq - 1 ≠ 0 := sub_ne_zero.mpr one_lt_qHalf.ne'
  have hne' : 1 - qHalf Fq ≠ 0 := sub_ne_zero.mpr one_lt_qHalf.ne
  rw [geom_sum_eq one_lt_qHalf.ne']
  change _ = -(1 - qHalf Fq)⁻¹ * (qHalf Fq ^ d - 1)
  field_simp [hne, hne']; ring

/-- Norm-weighted sum over pairs `(A, B)` of monic polynomials of degrees below `deg(Q)` satisfying
the congruence `Q ∣ A * H - c • (B * K)` for `c : Fqˣ`. -/
noncomputable def congruenceMoment (Q H K : Fq[X]) (c : Fqˣ) : ℝ := by
  classical
  exact (Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) *
    ∑ p ∈ (monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree).filter
        (fun p ↦ Q ∣ p.1 * H - C (c : Fq) * (p.2 * K)),
      ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹

/-- Definitional unfolding of `congruenceMoment`. -/
theorem congruenceMoment_def (Q H K : Fq[X]) (c : Fqˣ)
    [DecidablePred (fun p : Fq[X] × Fq[X] ↦ Q ∣ p.1 * H - C (c : Fq) * (p.2 * K))] :
    congruenceMoment Q H K c =
      (Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) *
        ∑ p ∈ (monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree).filter
            (fun p ↦ Q ∣ p.1 * H - C (c : Fq) * (p.2 * K)),
          ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
  unfold congruenceMoment; congr 2; ext p; simp

private theorem one_mem_evenChars {R : Fq[X]} (hR : R ≠ 0) :
    (1 : DirichletCharMod R) ∈ evenChars R := by
  classical
  change (1 : DirichletCharMod R) ∈ (allChars R).filter IsEvenChar
  exact Finset.mem_filter.mpr ⟨mem_allChars hR 1, isEvenChar_one R⟩

private theorem one_notMem_oddChars (R : Fq[X]) :
    (1 : DirichletCharMod R) ∉ oddChars R := by
  classical
  change (1 : DirichletCharMod R) ∉ (allChars R).filter IsOddChar
  rw [Finset.mem_filter]; exact fun ⟨_, hodd⟩ ↦ hodd (isEvenChar_one R)

private theorem primitiveChars_eq_erase_one_of_irreducible {P : Fq[X]} (hPm : P.Monic)
    (hPi : Irreducible P) [DecidableEq (DirichletCharMod P)] :
    primitiveChars P = (allChars P).erase 1 := by
  ext χ
  rw [mem_primitiveChars hPm.ne_zero, Finset.mem_erase, and_iff_left (mem_allChars hPm.ne_zero χ)]
  refine ⟨fun hprim h1 ↦ ?_, isPrimitiveChar_of_irreducible hPm hPi⟩
  subst h1
  exact not_isPrimitiveChar_one_of_ne_one hPm (fun hP1 ↦ hPi.not_isUnit (hP1 ▸ isUnit_one)) hprim

private theorem sum_evenChars_evalChar_mul_conj {Q X₀ Y₀ : Fq[X]} (hd : 1 ≤ Q.natDegree)
    (hX : IsCoprime Q X₀) (hY : IsCoprime Q Y₀)
    [DecidablePred (fun c : Fqˣ ↦ Q ∣ X₀ - C (c : Fq) * Y₀)] :
    ∑ χ ∈ evenChars Q, evalChar χ X₀ * star (evalChar χ Y₀) =
      (evenCharCount Q : ℂ) *
        ∑ c ∈ fqUnitsFinset Fq, (if Q ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0) := by
  have hQ0 : Q ≠ 0 := by intro h; simp [h] at hd
  have _ : Finite (Fq[X] ⧸ Ideal.span {Q}) :=
    Nat.finite_of_card_ne_zero ((Polynomial.natCard_quotient_span_eq_polyNorm hQ0).trans_ne
      (Polynomial.polyNorm_pos_iff.mpr hQ0).ne')
  have _ : NeZero (Monoid.exponent (Fq[X] ⧸ Ideal.span {Q})ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Fq[X] ⧸ Ideal.span {Q})ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  let ιC : Fqˣ →* (Fq[X] ⧸ Ideal.span {Q})ˣ :=
    Units.map ((Ideal.Quotient.mk (Ideal.span {Q})).comp C).toMonoidHom
  have heven_eq : evenChars Q = MulChar.annihilatorFinset ℂ ιC.range := by
    classical
    ext χ
    change χ ∈ (allChars Q).filter IsEvenChar ↔ χ ∈ MulChar.annihilatorFinset ℂ ιC.range
    rw [Finset.mem_filter, and_iff_right (mem_allChars hQ0 χ), MulChar.mem_annihilatorFinset]
    refine ⟨fun hev u ⟨c, hc⟩ ↦ ?_,
      fun hann c hc0 ↦ hann (ιC (Units.mk0 c hc0)) ⟨Units.mk0 c hc0, rfl⟩⟩
    rw [← hc]; exact hev c.val c.ne_zero
  have hcard_idx : ιC.range.index = evenCharCount Q := by
    rw [← MulChar.card_annihilatorFinset (R := ℂ) ιC.range, ← heven_eq]; rfl
  let uX := (isUnit_quotient_mk_of_isCoprime hX).unit
  let uY := (isUnit_quotient_mk_of_isCoprime hY).unit
  have huX : (uX : Fq[X] ⧸ Ideal.span {Q}) = Ideal.Quotient.mk (Ideal.span {Q}) X₀ :=
    IsUnit.unit_spec _
  have huY : (uY : Fq[X] ⧸ Ideal.span {Q}) = Ideal.Quotient.mk (Ideal.span {Q}) Y₀ :=
    IsUnit.unit_spec _
  have hterm : ∀ χ : DirichletCharMod Q,
      evalChar χ X₀ * star (evalChar χ Y₀) = χ ((uX * uY⁻¹ : (Fq[X] ⧸ Ideal.span {Q})ˣ) : _) :=
    fun χ ↦ by
      rw [evalChar_def, evalChar_def, ← huX, ← huY, MulChar.star_apply_complex,
        MulChar.inv_apply_unit, ← map_mul, Units.val_mul]
  simp_rw [hterm]
  let _ : Decidable (uX * uY⁻¹ ∈ ιC.range) := Classical.propDecidable _
  rw [heven_eq, MulChar.sum_annihilatorFinset_unit, hcard_idx]
  have hmem_iff : uX * uY⁻¹ ∈ ιC.range ↔ ∃ c : Fqˣ, Q ∣ X₀ - C (c : Fq) * Y₀ := by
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
        apply Units.ext
        rw [Units.val_mul, huX, huY]
        change Ideal.Quotient.mk _ X₀ = Ideal.Quotient.mk _ (C (c : Fq)) * Ideal.Quotient.mk _ Y₀
        rwa [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      rw [h1, mul_assoc, mul_inv_cancel, mul_one]
  have huniq : ∀ c₁ c₂ : Fqˣ,
      Q ∣ X₀ - C (c₁ : Fq) * Y₀ → Q ∣ X₀ - C (c₂ : Fq) * Y₀ → c₁ = c₂ := by
    intro c₁ c₂ h₁ h₂
    have hsub : Q ∣ C ((c₂ : Fq) - (c₁ : Fq)) * Y₀ := by
      have hdvd := dvd_sub h₁ h₂
      have heq : (X₀ - C (c₁ : Fq) * Y₀) - (X₀ - C (c₂ : Fq) * Y₀) =
          C ((c₂ : Fq) - (c₁ : Fq)) * Y₀ := by rw [C_sub]; ring
      rwa [heq] at hdvd
    have hC : Q ∣ C ((c₂ : Fq) - (c₁ : Fq)) := hY.dvd_of_dvd_mul_right hsub
    apply Units.ext
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hC (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    rw [natDegree_C] at hle
    omega
  by_cases hmem : uX * uY⁻¹ ∈ ιC.range
  · obtain ⟨c₀, hc₀⟩ := hmem_iff.mp hmem
    rw [ite_eq_left hmem]
    have hsum1 :
        (∑ c ∈ fqUnitsFinset Fq, if Q ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0) = 1 := by
      classical
      rw [Finset.sum_eq_single c₀
        (fun c _ hc ↦ ite_eq_right (fun hd ↦ hc (huniq c c₀ hd hc₀)))
        (fun hnot ↦ (hnot (mem_fqUnitsFinset c₀)).elim), ite_eq_left hc₀]
    rw [hsum1, mul_one]
  · rw [ite_eq_right hmem]
    have hsum0 :
        (∑ c ∈ fqUnitsFinset Fq, if Q ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hd ↦ hmem (hmem_iff.mpr ⟨c, hd⟩)
    rw [hsum0, mul_zero]

private theorem sum_oddChars_evalChar_mul_conj {Q X₀ Y₀ : Fq[X]} (hd : 1 ≤ Q.natDegree)
    (hX : IsCoprime Q X₀) (hY : IsCoprime Q Y₀) [Decidable (Q ∣ X₀ - Y₀)]
    [DecidablePred (fun c : Fqˣ ↦ Q ∣ X₀ - C (c : Fq) * Y₀)] :
    ∑ χ ∈ oddChars Q, evalChar χ X₀ * star (evalChar χ Y₀) =
      (if Q ∣ X₀ - Y₀ then (Polynomial.polyTotient Q : ℂ) else 0) -
        (evenCharCount Q : ℂ) *
          ∑ c ∈ fqUnitsFinset Fq, (if Q ∣ X₀ - C (c : Fq) * Y₀ then (1 : ℂ) else 0) := by
  have hQ0 : Q ≠ 0 := by intro h; simp [h] at hd
  have hsum_ev := sum_evenChars_evalChar_mul_conj hd hX hY
  classical
  have hunion : evenChars Q ∪ oddChars Q = allChars Q := by
    ext χ
    change χ ∈ (allChars Q).filter IsEvenChar ∪ (allChars Q).filter IsOddChar ↔ χ ∈ allChars Q
    simp only [Finset.mem_union, Finset.mem_filter, isOddChar_def]
    tauto
  have hdisj : Disjoint (evenChars Q) (oddChars Q) := by
    rw [Finset.disjoint_left]
    intro χ hev hodd
    change χ ∈ (allChars Q).filter IsEvenChar at hev
    change χ ∈ (allChars Q).filter IsOddChar at hodd
    exact (Finset.mem_filter.mp hodd).2 (Finset.mem_filter.mp hev).2
  have htot := Finset.sum_union hdisj (f := fun χ ↦ evalChar χ X₀ * star (evalChar χ Y₀))
  rw [hunion, sum_allChars_evalChar_mul_conj hQ0 X₀ Y₀, hsum_ev] at htot
  have hcopXY : IsCoprime Q (X₀ * Y₀) := hX.mul_right hY
  have hite : (if IsCoprime Q (X₀ * Y₀) ∧ Q ∣ X₀ - Y₀ then (Polynomial.polyTotient Q : ℂ) else 0) =
      if Q ∣ X₀ - Y₀ then (Polynomial.polyTotient Q : ℂ) else 0 := by
    by_cases hdvd : Q ∣ X₀ - Y₀
    · rw [ite_eq_left ⟨hcopXY, hdvd⟩, ite_eq_left hdvd]
    · rw [ite_eq_right (fun h ↦ hdvd h.2), ite_eq_right hdvd]
  rw [hite] at htot
  linear_combination -htot

private theorem expand_normSq_dirichletL_half {Q H K : Fq[X]} {χ : DirichletCharMod Q}
    (hχ : χ ≠ 1) :
    (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K) =
      ∑ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
        ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
          (evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K))) := by
  have hnorm : (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) =
      dirichletL χ (1 / 2 : ℂ) * star (dirichletL χ (1 / 2 : ℂ)) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hnorm, dirichletL_eq_sum_monicPolysLt hχ, star_sum, Finset.sum_product,
    Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [← ofReal_polyNorm_rpow_half A, ← ofReal_polyNorm_rpow_half B,
    div_eq_mul_inv (evalChar χ A), div_eq_mul_inv (evalChar χ B),
    star_mul', ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.star_def,
    Complex.conj_ofReal, ← RCLike.star_def, evalChar_mul, evalChar_mul, star_mul']
  have hw :
      ((((Polynomial.polyNorm A : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
        ((((Polynomial.polyNorm B : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) =
      ((((Polynomial.polyNorm (A * B) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv,
      ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul,
      ← Polynomial.polyNorm_mul]
  linear_combination hw * (evalChar χ A * evalChar χ H * star (evalChar χ B) * star (evalChar χ K))

private theorem sum_subset_dirichletL_sq {Q H K : Fq[X]} (S : Finset (DirichletCharMod Q))
    (hS : ∀ χ ∈ S, χ ≠ 1) :
    ∑ χ ∈ S, (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K) =
      ∑ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
        ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
          ∑ χ ∈ S, evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K)) := by
  have hcongr : ∀ χ ∈ S,
      (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ K) =
        ∑ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
          ((((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
            (evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K))) :=
    fun χ hχ ↦ expand_normSq_dirichletL_half (hS χ hχ)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private theorem sum_product_monicPolysLt_inv_rpow_half (d : ℕ) :
    ∑ p ∈ monicPolysLt Fq d ×ˢ monicPolysLt Fq d,
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ =
      zetaHalf Fq ^ 2 * (qHalf Fq ^ d - 1) ^ 2 := by
  rw [Finset.sum_product]
  have hrow : ∀ A ∈ monicPolysLt Fq d,
      ∑ B ∈ monicPolysLt Fq d, ((Polynomial.polyNorm (A * B) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ =
        ((Polynomial.polyNorm A : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
          ∑ B ∈ monicPolysLt Fq d, ((Polynomial.polyNorm B : ℝ) ^ ((1 : ℝ) / 2))⁻¹ :=
    fun A _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [Polynomial.polyNorm_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_inv]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, sum_monicPolysLt_inv_rpow_half, ← sq]
  ring

private theorem isCoprime_of_irreducible_of_mem_monicPolysLt {Q A : Fq[X]} (hQi : Irreducible Q)
    (hA : A ∈ monicPolysLt Fq Q.natDegree) : IsCoprime Q A := by
  obtain ⟨hAm, hdeg⟩ := mem_monicPolysLt.mp hA
  refine (Irreducible.coprime_iff_not_dvd hQi).mpr fun hdvd ↦ ?_
  have := Polynomial.natDegree_le_of_dvd hdvd hAm.ne_zero; omega

/-- Character-orthogonality reduction of the single-twist prime moment `primeTwistedMoment Q H` to
`congruenceMoment Q H 1 1` for monic irreducible `Q` coprime to `H`. -/
theorem primeTwistedMoment_eq_congruenceMoment {Q H : Fq[X]} (hQm : Q.Monic)
    (hQi : Irreducible Q) (hcop : IsCoprime Q H) :
    (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient Q : ℝ) : ℝ) : ℂ) *
        primeTwistedMoment Q H =
      ((congruenceMoment Q H 1 1 -
        ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient Q : ℝ)) *
          zetaHalf Fq ^ 2 * ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2 : ℝ) : ℂ) := by
  classical
  have hprim : primitiveChars Q = (allChars Q).erase 1 :=
    primitiveChars_eq_erase_one_of_irreducible hQm hQi
  have hS : primeTwistedMoment Q H = ∑ χ ∈ (allChars Q).erase 1,
      (‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℂ) * evalChar χ H * star (evalChar χ 1) := by
    rw [primeTwistedMoment_def, hprim]
    exact Finset.sum_congr rfl fun χ _ ↦ by rw [evalChar_one_right, star_one, mul_one]
  rw [hS, sum_subset_dirichletL_sq _ (fun _ hχ ↦ (Finset.mem_erase.mp hχ).1)]
  have hinner : ∀ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
      ∑ χ ∈ (allChars Q).erase 1, evalChar χ (p.1 * H) * star (evalChar χ (p.2 * 1)) =
        (((if Q ∣ p.1 * H - C ((1 : Fqˣ) : Fq) * (p.2 * 1) then
          (Polynomial.polyTotient Q : ℝ) else 0) - 1 : ℝ) : ℂ) := by
    intro p hp; obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    have hcopA := (isCoprime_of_irreducible_of_mem_monicPolysLt hQi hA).mul_right hcop
    have hcopB := isCoprime_of_irreducible_of_mem_monicPolysLt hQi hB
    simp only [mul_one, Units.val_one, C_1, one_mul]
    rw [Finset.sum_erase_eq_sub (mem_allChars hQm.ne_zero 1),
      sum_allChars_evalChar_mul_conj hQm.ne_zero (p.1 * H) p.2, evalChar_one_char,
      ite_eq_left hcopA, evalChar_one_char, ite_eq_left hcopB, star_one, mul_one]
    by_cases hdvd : Q ∣ p.1 * H - p.2
    · rw [ite_eq_left ⟨hcopA.mul_right hcopB, hdvd⟩, ite_eq_left hdvd]; push_cast; rfl
    · rw [ite_eq_right (fun h ↦ hdvd h.2), ite_eq_right hdvd]; push_cast; rfl
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [hinner p hp]]
  simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]; congr 1
  have hsplit :
      ∑ x ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
        ((Polynomial.polyNorm (x.1 * x.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
          ((if Q ∣ x.1 * H - C ((1 : Fqˣ) : Fq) * (x.2 * 1) then
            (Polynomial.polyTotient Q : ℝ) else 0) - 1) =
      (Polynomial.polyTotient Q : ℝ) *
        (∑ p ∈ (monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree).filter
            (fun p ↦ Q ∣ p.1 * H - C ((1 : Fqˣ) : Fq) * (p.2 * 1)),
          ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹) -
      ∑ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hsplit, sum_product_monicPolysLt_inv_rpow_half Q.natDegree,
    ← polyNorm_rpow_half_of_monic hQm]
  have htot_pos : (Polynomial.polyTotient Q : ℝ) ≠ 0 := by
    rw [Polynomial.polyTotient_irreducible hQi]
    have := Polynomial.two_le_polyNorm_of_natDegree_pos hQi.natDegree_pos
    exact Nat.cast_ne_zero.mpr (by omega)
  unfold congruenceMoment; field_simp [htot_pos]

/-- Even-character orthogonality reduction of `primeEvenTwistedMoment Q H K` to the unit sum of
`congruenceMoment Q H K c` for monic irreducible `Q` coprime to `H` and `K`. -/
theorem primeEvenTwistedMoment_eq_congruenceMoment {Q H K : Fq[X]} (hQm : Q.Monic)
    (hQi : Irreducible Q) (hcopH : IsCoprime Q H) (hcopK : IsCoprime Q K) :
    primeEvenTwistedMoment Q H K =
      (((∑ c ∈ fqUnitsFinset Fq, congruenceMoment Q H K c) -
        ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (evenCharCount Q : ℝ)) *
          zetaHalf Fq ^ 2 * ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2 : ℝ) : ℂ) := by
  classical
  rw [primeEvenTwistedMoment_def,
    sum_subset_dirichletL_sq _ (fun _ hχ ↦ (Finset.mem_erase.mp hχ).1)]
  have hinner : ∀ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
      ∑ χ ∈ (evenChars Q).erase 1, evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K)) =
        (((evenCharCount Q : ℝ) *
          (∑ c ∈ fqUnitsFinset Fq, if Q ∣ p.1 * H - C (c : Fq) * (p.2 * K) then (1 : ℝ) else 0) -
          1 : ℝ) : ℂ) := by
    rintro ⟨A, B⟩ hp; obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    have hcopA := (isCoprime_of_irreducible_of_mem_monicPolysLt hQi hA).mul_right hcopH
    have hcopB := (isCoprime_of_irreducible_of_mem_monicPolysLt hQi hB).mul_right hcopK
    rw [Finset.sum_erase_eq_sub (one_mem_evenChars hQm.ne_zero),
      sum_evenChars_evalChar_mul_conj hQi.natDegree_pos hcopA hcopB,
      evalChar_one_char, ite_eq_left hcopA, evalChar_one_char, ite_eq_left hcopB, star_one, mul_one]
    push_cast; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [hinner p hp]]
  simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]; congr 1
  have hsplit :
      ∑ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
          ((evenCharCount Q : ℝ) *
            (∑ c ∈ fqUnitsFinset Fq, if Q ∣ p.1 * H - C (c : Fq) * (p.2 * K) then (1 : ℝ) else 0) -
            1) =
      (evenCharCount Q : ℝ) *
        (∑ c ∈ fqUnitsFinset Fq,
          ∑ p ∈ (monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree).filter
              (fun p ↦ Q ∣ p.1 * H - C (c : Fq) * (p.2 * K)),
            ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹) -
      ∑ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm (s := fqUnitsFinset Fq), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsum_ite :
        ∑ c ∈ fqUnitsFinset Fq,
          (if Q ∣ p.1 * H - C (c : Fq) * (p.2 * K) then
            ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ else 0) =
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
          ∑ c ∈ fqUnitsFinset Fq,
            if Q ∣ p.1 * H - C (c : Fq) * (p.2 * K) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hsum_ite]; ring
  rw [hsplit, sum_product_monicPolysLt_inv_rpow_half Q.natDegree,
    ← polyNorm_rpow_half_of_monic hQm]
  have hev_ne : (evenCharCount Q : ℝ) ≠ 0 := by
    have hm := mul_evenCharCount_eq_polyTotient hQi.natDegree_pos
    rw [Polynomial.polyTotient_irreducible hQi] at hm
    have := Polynomial.two_le_polyNorm_of_natDegree_pos hQi.natDegree_pos
    have hpos : 0 < evenCharCount Q := by
      by_contra h0; push Not at h0
      have : evenCharCount Q = 0 := by omega
      rw [this, mul_zero] at hm; omega
    exact Nat.cast_ne_zero.mpr hpos.ne'
  unfold congruenceMoment; rw [← Finset.mul_sum]; field_simp [hev_ne]

/-- Odd-character orthogonality reduction of `primeOddTwistedMoment Q H K` to `congruenceMoment`
for irreducible `Q` coprime to `H` and `K` when `2 < Nat.card Fq`. -/
theorem primeOddTwistedMoment_eq_congruenceMoment {Q H K : Fq[X]}
    (hQi : Irreducible Q) (hcopH : IsCoprime Q H) (hcopK : IsCoprime Q K)
    (hq3 : 2 < Nat.card Fq) :
    primeOddTwistedMoment Q H K =
      (((((Nat.card Fq : ℝ) - 1) * congruenceMoment Q H K 1 -
        ∑ c ∈ fqUnitsFinset Fq, congruenceMoment Q H K c) /
          ((Nat.card Fq : ℝ) - 2) : ℝ) : ℂ) := by
  classical
  rw [primeOddTwistedMoment_def,
    sum_subset_dirichletL_sq _ (fun _ hχ h1 ↦ one_notMem_oddChars Q (h1 ▸ hχ))]
  have hinner : ∀ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
      ∑ χ ∈ oddChars Q, evalChar χ (p.1 * H) * star (evalChar χ (p.2 * K)) =
        (((if Q ∣ p.1 * H - C ((1 : Fqˣ) : Fq) * (p.2 * K) then
          (Polynomial.polyTotient Q : ℝ) else 0) -
        (evenCharCount Q : ℝ) *
          ∑ c ∈ fqUnitsFinset Fq,
            if Q ∣ p.1 * H - C (c : Fq) * (p.2 * K) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rintro ⟨A, B⟩ hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    have hcopA : IsCoprime Q (A * H) :=
      (isCoprime_of_irreducible_of_mem_monicPolysLt hQi hA).mul_right hcopH
    have hcopB : IsCoprime Q (B * K) :=
      (isCoprime_of_irreducible_of_mem_monicPolysLt hQi hB).mul_right hcopK
    have hodd_c := sum_oddChars_evalChar_mul_conj hQi.natDegree_pos hcopA hcopB
    simp only [Units.val_one, C_1, one_mul] at hodd_c ⊢
    rw [hodd_c]
    push_cast
    congr 1
    · split_ifs <;> simp
    · congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [hinner p hp]]
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]
  congr 1
  have hsplit :
      ∑ p ∈ monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree,
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
          ((if Q ∣ p.1 * H - C ((1 : Fqˣ) : Fq) * (p.2 * K) then
            (Polynomial.polyTotient Q : ℝ) else 0) -
          (evenCharCount Q : ℝ) *
            ∑ c ∈ fqUnitsFinset Fq,
              if Q ∣ p.1 * H - C (c : Fq) * (p.2 * K) then (1 : ℝ) else 0) =
      (Polynomial.polyTotient Q : ℝ) *
        (∑ p ∈ (monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree).filter
            (fun p ↦ Q ∣ p.1 * H - C ((1 : Fqˣ) : Fq) * (p.2 * K)),
          ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹) -
      (evenCharCount Q : ℝ) *
        ∑ c ∈ fqUnitsFinset Fq,
          ∑ p ∈ (monicPolysLt Fq Q.natDegree ×ˢ monicPolysLt Fq Q.natDegree).filter
              (fun p ↦ Q ∣ p.1 * H - C (c : Fq) * (p.2 * K)),
            ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm (s := fqUnitsFinset Fq), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 :
        (Polynomial.polyTotient Q : ℝ) *
          (if Q ∣ p.1 * H - C ((1 : Fqˣ) : Fq) * (p.2 * K) then
            ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ else 0) =
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
          if Q ∣ p.1 * H - C ((1 : Fqˣ) : Fq) * (p.2 * K) then
            (Polynomial.polyTotient Q : ℝ) else 0 := by
      split_ifs <;> ring
    have hsum_ite :
        ∑ c ∈ fqUnitsFinset Fq,
          (if Q ∣ p.1 * H - C (c : Fq) * (p.2 * K) then
            ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ else 0) =
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ *
          ∑ c ∈ fqUnitsFinset Fq,
            if Q ∣ p.1 * H - C (c : Fq) * (p.2 * K) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [h1, hsum_ite]
    ring
  rw [hsplit]
  have hm_tot := mul_evenCharCount_eq_polyTotient hQi.natDegree_pos
  have hsum_eo := evenCharCount_add_oddCharCount Q
  have hodd_eq : oddCharCount Q = (Nat.card Fq - 2) * evenCharCount Q := by
    have hstep : (Nat.card Fq - 1) * evenCharCount Q =
        evenCharCount Q + (Nat.card Fq - 2) * evenCharCount Q := by
      have h12 : Nat.card Fq - 1 = 1 + (Nat.card Fq - 2) := by omega
      rw [h12, add_mul, one_mul]
    omega
  have hev_pos : 0 < evenCharCount Q := by
    rw [Polynomial.polyTotient_irreducible hQi] at hm_tot
    have := Polynomial.two_le_polyNorm_of_natDegree_pos hQi.natDegree_pos
    by_contra h0; push Not at h0
    have : evenCharCount Q = 0 := by omega
    rw [this, mul_zero] at hm_tot; omega
  have hev_ne : (evenCharCount Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hev_pos.ne'
  have hq2_ne : (Nat.card Fq : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast hq3
    linarith
  have htot_real :
      (Polynomial.polyTotient Q : ℝ) = ((Nat.card Fq : ℝ) - 1) * (evenCharCount Q : ℝ) := by
    rw [← hm_tot, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Nat.card Fq), Nat.cast_one]
  have hodd_real :
      (oddCharCount Q : ℝ) = ((Nat.card Fq : ℝ) - 2) * (evenCharCount Q : ℝ) := by
    rw [hodd_eq, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ Nat.card Fq), Nat.cast_ofNat]
  unfold congruenceMoment
  rw [← Finset.mul_sum, htot_real, hodd_real]
  field_simp [hev_ne, hq2_ne]

end MomentExpansion

/-! ### 3. Master Polynomial Congruence Reciprocity Identity -/

section MasterReciprocity

private theorem divByMonic_mul_self_of_dvd {Fq : Type*} [Field Fq] {R E : Fq[X]} (hEm : E.Monic)
    (hdvd : E ∣ R) : E * (R /ₘ E) = R := by
  have hm := Polynomial.modByMonic_add_div R E
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hEm).mpr hdvd, zero_add] at hm

private noncomputable def degLtFinset (Fq : Type*) [Field Fq] [Finite Fq] (k : ℕ) : Finset Fq[X] :=
  let _ : Fintype Fq := Fintype.ofFinite Fq
  (Finset.univ : Finset (Fin k → Fq)).map
    ⟨fun v ↦ ((Polynomial.degreeLTEquiv Fq k).symm v).1, fun _ _ heq ↦
      (Polynomial.degreeLTEquiv Fq k).symm.injective (Subtype.ext heq)⟩

variable {Fq : Type*} [Field Fq] [Finite Fq]

private theorem card_degLtFinset (k : ℕ) : (degLtFinset Fq k).card = Nat.card Fq ^ k := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  change ((Finset.univ : Finset (Fin k → Fq)).map _).card = Nat.card Fq ^ k
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.card_eq_fintype_card]

private theorem mem_degLtFinset {k : ℕ} {g : Fq[X]} :
    g ∈ degLtFinset Fq k ↔ g.degree < (k : WithBot ℕ) := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  change g ∈ (Finset.univ : Finset (Fin k → Fq)).map _ ↔ g.degree < (k : WithBot ℕ)
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ Polynomial.mem_degreeLT.mp
    ((Polynomial.degreeLTEquiv Fq k).symm v).2, fun hg ↦ ?_⟩
  exact ⟨Polynomial.degreeLTEquiv Fq k ⟨g, Polynomial.mem_degreeLT.mpr hg⟩,
    congrArg Subtype.val ((Polynomial.degreeLTEquiv Fq k).symm_apply_apply _)⟩

private noncomputable def congrPairCount (Q H K : Fq[X]) (c : Fqˣ) (a b : ℕ) : ℕ := by
  classical
  exact ((Polynomial.monicPolysOfNatDegree Fq a ×ˢ Polynomial.monicPolysOfNatDegree Fq b).filter
    (fun p ↦ Q ∣ p.1 * H - C (c : Fq) * (p.2 * K))).card

private theorem congruenceMoment_eq_sum_congrPairCount {Q : Fq[X]} (hQm : Q.Monic) (H K : Fq[X])
    (c : Fqˣ) :
    congruenceMoment Q H K c =
      qHalf Fq ^ Q.natDegree *
        ∑ p ∈ Finset.range Q.natDegree ×ˢ Finset.range Q.natDegree,
          (congrPairCount Q H K c p.1 p.2 : ℝ) * (qHalf Fq ^ (p.1 + p.2))⁻¹ := by
  classical
  unfold congruenceMoment congrPairCount
  rw [polyNorm_rpow_half_of_monic hQm]; congr 1
  rw [Finset.sum_filter, Finset.sum_product, monicPolysLt_def,
    Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_monicPolysOfNatDegree hne]
  simp_rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_monicPolysOfNatDegree hne]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only
  have hprod :
      (∑ x ∈ Polynomial.monicPolysOfNatDegree Fq a,
        ∑ y ∈ Polynomial.monicPolysOfNatDegree Fq b,
          if Q ∣ x * H - C (c : Fq) * (y * K) then
            ((Polynomial.polyNorm (x * y) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ else 0) =
      ∑ p ∈ (Polynomial.monicPolysOfNatDegree Fq a ×ˢ Polynomial.monicPolysOfNatDegree Fq b).filter
          (fun p ↦ Q ∣ p.1 * H - C (c : Fq) * (p.2 * K)),
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hprod]
  have hconst : ∀ p ∈
      (Polynomial.monicPolysOfNatDegree Fq a ×ˢ Polynomial.monicPolysOfNatDegree Fq b).filter
        (fun p ↦ Q ∣ p.1 * H - C (c : Fq) * (p.2 * K)),
      ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ = (qHalf Fq ^ (a + b))⁻¹ := by
    rintro ⟨A, B⟩ hp
    obtain ⟨hAB, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    obtain ⟨hAm, hda⟩ := (mem_monicPolysOfNatDegree a).mp hA
    obtain ⟨hBm, hdb⟩ := (mem_monicPolysOfNatDegree b).mp hB
    rw [polyNorm_rpow_half_of_monic (hAm.mul hBm), hAm.natDegree_mul hBm, hda, hdb]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

private theorem congrPairCount_swap (Q H K : Fq[X]) (c : Fqˣ) (a b : ℕ) :
    congrPairCount Q H K c a b = congrPairCount Q K H c⁻¹ b a := by
  classical
  unfold congrPairCount
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) ?_
  · rintro ⟨A, B⟩ hp
    obtain ⟨hAB, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB, hA⟩, ?_⟩
    have heq : B * K - C ((c⁻¹ : Fqˣ) : Fq) * (A * H) =
        C (-((c⁻¹ : Fqˣ) : Fq)) * (A * H - C (c : Fq) * (B * K)) := by
      have hcinv : ((c⁻¹ : Fqˣ) : Fq) * (c : Fq) = 1 := Units.inv_mul c
      rw [C_neg]; calc B * K - C ((c⁻¹ : Fqˣ) : Fq) * (A * H)
        _ = C (((c⁻¹ : Fqˣ) : Fq) * (c : Fq)) * (B * K) - C ((c⁻¹ : Fqˣ) : Fq) * (A * H) := by
            rw [hcinv, C_1, one_mul]
        _ = _ := by rw [C_mul]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hdvd _
  · rintro ⟨B, A⟩ hp
    obtain ⟨hBA, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hB, hA⟩ := Finset.mem_product.mp hBA
    refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, ?_⟩, rfl⟩
    have heq : A * H - C (c : Fq) * (B * K) =
        C (-(c : Fq)) * (B * K - C ((c⁻¹ : Fqˣ) : Fq) * (A * H)) := by
      have hcinv : (c : Fq) * ((c⁻¹ : Fqˣ) : Fq) = 1 := Units.mul_inv c
      rw [C_neg]; calc A * H - C (c : Fq) * (B * K)
        _ = C ((c : Fq) * ((c⁻¹ : Fqˣ) : Fq)) * (A * H) - C (c : Fq) * (B * K) := by
            rw [hcinv, C_1, one_mul]
        _ = _ := by rw [C_mul]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hdvd _

private theorem congrPairCount_low {Q H K : Fq[X]} (hQm : Q.Monic) (hHm : H.Monic) (hKm : K.Monic)
    (hHK : IsCoprime H K) (c : Fqˣ) {a b : ℕ} (ha : a + H.natDegree < Q.natDegree)
    (hb : b + K.natDegree < Q.natDegree) [Decidable (c = 1)] :
    congrPairCount Q H K c a b =
      if c = 1 ∧ K.natDegree ≤ a ∧ a + H.natDegree = b + K.natDegree then
        Nat.card Fq ^ (a - K.natDegree)
      else 0 := by
  classical
  unfold congrPairCount
  have hdvd_eq_zero : ∀ {A B : Fq[X]}, A ∈ Polynomial.monicPolysOfNatDegree Fq a →
      B ∈ Polynomial.monicPolysOfNatDegree Fq b →
      (Q ∣ A * H - C (c : Fq) * (B * K) ↔ A * H = C (c : Fq) * (B * K)) := by
    intro A B hA hB
    obtain ⟨hAm, hda⟩ := (mem_monicPolysOfNatDegree a).mp hA
    obtain ⟨hBm, hdb⟩ := (mem_monicPolysOfNatDegree b).mp hB
    refine ⟨fun hdvd ↦ ?_, fun heq ↦ by rw [heq, sub_self]; exact dvd_zero Q⟩
    by_contra hne
    have hlt1 : (A * H).degree < Q.degree := by
      rw [Polynomial.degree_eq_natDegree (hAm.mul hHm).ne_zero,
        Polynomial.degree_eq_natDegree hQm.ne_zero, hAm.natDegree_mul hHm, hda, Nat.cast_lt]
      exact ha
    have hlt2 : (C (c : Fq) * (B * K)).degree < Q.degree := by
      have hcB0 : C (c : Fq) * (B * K) ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr c.ne_zero) (hBm.mul hKm).ne_zero
      rw [Polynomial.degree_eq_natDegree hcB0, Polynomial.degree_eq_natDegree hQm.ne_zero,
        Polynomial.natDegree_C_mul c.ne_zero, hBm.natDegree_mul hKm, hdb, Nat.cast_lt]
      exact hb
    have hlt : (A * H - C (c : Fq) * (B * K)).degree < Q.degree :=
      (Polynomial.degree_sub_le _ _).trans_lt (max_lt hlt1 hlt2)
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd (sub_ne_zero.mpr hne)) hlt
  by_cases hcond : c = 1 ∧ K.natDegree ≤ a ∧ a + H.natDegree = b + K.natDegree
  · obtain ⟨rfl, hKa, hab_deg⟩ := hcond
    rw [ite_eq_left ⟨rfl, hKa, hab_deg⟩, ← card_monicPolysOfNatDegree (F := Fq) (a - K.natDegree)]
    symm
    refine Finset.card_bij (fun L _ ↦ (L * K, L * H)) ?_
      (fun L₁ _ L₂ _ h ↦ mul_right_cancel₀ hKm.ne_zero (Prod.mk.inj h).1) ?_
    · intro L hL
      obtain ⟨hLm, hdL⟩ := (mem_monicPolysOfNatDegree (a - K.natDegree)).mp hL
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (mem_monicPolysOfNatDegree a).mpr ⟨hLm.mul hKm,
          by rw [hLm.natDegree_mul hKm, hdL]; omega⟩
      · exact (mem_monicPolysOfNatDegree b).mpr ⟨hLm.mul hHm,
          by rw [hLm.natDegree_mul hHm, hdL]; omega⟩
      · rw [Units.val_one, C_1, one_mul, show L * K * H - L * H * K = 0 by ring]
        exact dvd_zero Q
    · rintro ⟨A, B⟩ hp
      obtain ⟨hAB, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      dsimp only at hA hB hdvd
      obtain ⟨hAm, hda⟩ := (mem_monicPolysOfNatDegree a).mp hA
      have heq := (hdvd_eq_zero hA hB).mp hdvd
      rw [Units.val_one, C_1, one_mul] at heq
      have hKA : K ∣ A := hHK.symm.dvd_of_dvd_mul_right ⟨B, by rw [heq, mul_comm]⟩
      obtain ⟨L, hAL⟩ := hKA
      have hLm : L.Monic := monic_of_mul_monic_left hKm (hAL.symm ▸ hAm)
      have hLK : A = L * K := hAL.trans (mul_comm _ _)
      have hLH : B = L * H := mul_right_cancel₀ hKm.ne_zero (by rw [← heq, hLK]; ring)
      have hdL : L.natDegree = a - K.natDegree := by
        have := hLm.natDegree_mul hKm; rw [← hLK, hda] at this; omega
      exact ⟨L, (mem_monicPolysOfNatDegree _).mpr ⟨hLm, hdL⟩, Prod.ext hLK.symm hLH.symm⟩
  · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨A, B⟩ hAB hdvd
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    dsimp only at hA hB hdvd
    obtain ⟨hAm, hda⟩ := (mem_monicPolysOfNatDegree a).mp hA
    obtain ⟨hBm, hdb⟩ := (mem_monicPolysOfNatDegree b).mp hB
    have heq := (hdvd_eq_zero hA hB).mp hdvd
    have hc1 : c = 1 := by
      apply Units.ext
      have hlc := congrArg leadingCoeff heq
      rwa [(hAm.mul hHm).leadingCoeff, leadingCoeff_mul, leadingCoeff_C,
        (hBm.mul hKm).leadingCoeff, mul_one, eq_comm] at hlc
    have hab_deg : a + H.natDegree = b + K.natDegree := by
      have hd := congrArg natDegree heq
      rwa [hAm.natDegree_mul hHm, Polynomial.natDegree_C_mul c.ne_zero, hBm.natDegree_mul hKm,
        hda, hdb] at hd
    have hKa : K.natDegree ≤ a := by
      rw [hc1, Units.val_one, C_1, one_mul] at heq
      have hKA : K ∣ A := hHK.symm.dvd_of_dvd_mul_right ⟨B, by rw [heq, mul_comm]⟩
      rw [← hda]; exact Polynomial.natDegree_le_of_dvd hKA hAm.ne_zero
    exact hcond ⟨hc1, hKa, hab_deg⟩

private theorem congrPairCount_reciprocity_left {Q H K : Fq[X]} (hQm : Q.Monic) (hHm : H.Monic)
    (hKm : K.Monic) (c : Fqˣ) {a b : ℕ} (ha1 : Q.natDegree ≤ a + H.natDegree)
    (hba : b + K.natDegree < a + H.natDegree) :
    congrPairCount Q H K c a b =
      congrPairCount H K Q (-c⁻¹) b (a + H.natDegree - Q.natDegree) := by
  classical
  unfold congrPairCount
  let m := a + H.natDegree - Q.natDegree
  refine Finset.card_bij (fun p _ ↦ (p.2, (p.1 * H - C (c : Fq) * (p.2 * K)) /ₘ Q)) ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    obtain ⟨hAB, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    dsimp only at hA hB hdvd ⊢
    obtain ⟨hAm, hda⟩ := (mem_monicPolysOfNatDegree a).mp hA
    obtain ⟨hBm, hdb⟩ := (mem_monicPolysOfNatDegree b).mp hB
    let D := A * H - C (c : Fq) * (B * K)
    have hdeg_lt : (- (C (c : Fq) * (B * K))).degree < (A * H).degree := by
      rw [degree_neg]
      have hcB0 : C (c : Fq) * (B * K) ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr c.ne_zero) (hBm.mul hKm).ne_zero
      rw [Polynomial.degree_eq_natDegree hcB0,
        Polynomial.degree_eq_natDegree (hAm.mul hHm).ne_zero,
        Polynomial.natDegree_C_mul c.ne_zero, hBm.natDegree_mul hKm, hAm.natDegree_mul hHm,
        hdb, hda, Nat.cast_lt]
      exact hba
    have hDm : D.Monic := by
      dsimp only [D]; rw [sub_eq_add_neg]; exact (hAm.mul hHm).add_of_left hdeg_lt
    have hDdeg : D.natDegree = a + H.natDegree := by
      dsimp only [D]; rw [sub_eq_add_neg,
        Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt),
        hAm.natDegree_mul hHm, hda]
    have hQM : Q * (D /ₘ Q) = D := divByMonic_mul_self_of_dvd hQm hdvd
    have hMm : (D /ₘ Q).Monic := monic_of_mul_monic_left hQm (by rw [hQM]; exact hDm)
    have hMdeg : (D /ₘ Q).natDegree = m := by
      have := hQm.natDegree_mul hMm; rw [hQM, hDdeg] at this; dsimp only [m]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hB, (mem_monicPolysOfNatDegree m).mpr ⟨hMm, hMdeg⟩⟩, ?_⟩
    have hrel :
        B * K - C ((-c⁻¹ : Fqˣ) : Fq) * ((D /ₘ Q) * Q) = H * (C ((c⁻¹ : Fqˣ) : Fq) * A) := by
      have hcinv : ((c⁻¹ : Fqˣ) : Fq) * (c : Fq) = 1 := Units.inv_mul c
      have hMQ : (D /ₘ Q) * Q = A * H - C (c : Fq) * (B * K) := by rw [mul_comm, hQM]
      rw [Units.val_neg, C_neg, hMQ]
      calc B * K - -C ((c⁻¹ : Fqˣ) : Fq) * (A * H - C (c : Fq) * (B * K))
        _ = (1 - C ((c⁻¹ : Fqˣ) : Fq) * C (c : Fq)) * (B * K) +
            H * (C ((c⁻¹ : Fqˣ) : Fq) * A) := by ring
        _ = _ := by rw [← C_mul, hcinv, C_1, sub_self, zero_mul, zero_add]
    exact ⟨C ((c⁻¹ : Fqˣ) : Fq) * A, hrel⟩
  · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
    obtain ⟨rfl, hMeq⟩ := Prod.mk.inj heq
    have hdvd₁ := (Finset.mem_filter.mp hp₁).2
    have hdvd₂ := (Finset.mem_filter.mp hp₂).2
    dsimp only at hMeq hdvd₁ hdvd₂
    have hD₁ := divByMonic_mul_self_of_dvd hQm hdvd₁
    have hD₂ := divByMonic_mul_self_of_dvd hQm hdvd₂
    rw [hMeq] at hD₁
    have hAH : A₁ * H = A₂ * H := by linear_combination -hD₁ + hD₂
    exact Prod.ext (mul_right_cancel₀ hHm.ne_zero hAH) rfl
  · rintro ⟨B, M⟩ hp
    obtain ⟨hBM, hdvdH⟩ := Finset.mem_filter.mp hp
    obtain ⟨hB, hM⟩ := Finset.mem_product.mp hBM
    dsimp only at hB hM hdvdH ⊢
    obtain ⟨hBm, hdb⟩ := (mem_monicPolysOfNatDegree b).mp hB
    obtain ⟨hMm, hdM⟩ := (mem_monicPolysOfNatDegree m).mp hM
    let P := C (c : Fq) * (B * K) + M * Q
    have hHP : H ∣ P := by
      have heqP : P = C (c : Fq) * (B * K - C ((-c⁻¹ : Fqˣ) : Fq) * (M * Q)) := by
        have hcinv : (c : Fq) * ((c⁻¹ : Fqˣ) : Fq) = 1 := Units.mul_inv c
        dsimp only [P]; rw [Units.val_neg, C_neg]
        calc C (c : Fq) * (B * K) + M * Q
          _ = C (c : Fq) * (B * K) + C ((c : Fq) * ((c⁻¹ : Fqˣ) : Fq)) * (M * Q) := by
              rw [hcinv, C_1, one_mul]
          _ = _ := by rw [C_mul]; ring
      rw [heqP]; exact dvd_mul_of_dvd_right hdvdH _
    have hdeg_lt : (C (c : Fq) * (B * K)).degree < (M * Q).degree := by
      have hcB0 : C (c : Fq) * (B * K) ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr c.ne_zero) (hBm.mul hKm).ne_zero
      rw [Polynomial.degree_eq_natDegree hcB0,
        Polynomial.degree_eq_natDegree (hMm.mul hQm).ne_zero,
        Polynomial.natDegree_C_mul c.ne_zero, hBm.natDegree_mul hKm, hMm.natDegree_mul hQm,
        hdb, hdM, Nat.cast_lt]
      dsimp only [m]; omega
    have hPm : P.Monic := by
      dsimp only [P]; rw [add_comm]; exact (hMm.mul hQm).add_of_left hdeg_lt
    have hPdeg : P.natDegree = a + H.natDegree := by
      dsimp only [P]; rw [add_comm,
        Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt),
        hMm.natDegree_mul hQm, hdM]
      dsimp only [m]; omega
    have hHA : H * (P /ₘ H) = P := divByMonic_mul_self_of_dvd hHm hHP
    have hAm : (P /ₘ H).Monic := monic_of_mul_monic_left hHm (by rw [hHA]; exact hPm)
    have hAdeg : (P /ₘ H).natDegree = a := by
      have := hHm.natDegree_mul hAm; rw [hHA, hPdeg] at this; omega
    have hdiff : (P /ₘ H) * H - C (c : Fq) * (B * K) = Q * M := by
      dsimp only [P] at hHA; linear_combination hHA
    refine ⟨(P /ₘ H, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mem_monicPolysOfNatDegree a).mpr ⟨hAm, hAdeg⟩, hB⟩, ⟨M, hdiff⟩⟩, ?_⟩
    ext1; · rfl
    change ((P /ₘ H) * H - C (c : Fq) * (B * K)) /ₘ Q = M
    rw [hdiff]
    have hQM := divByMonic_mul_self_of_dvd hQm ⟨M, rfl⟩
    exact mul_left_cancel₀ hQm.ne_zero hQM

private theorem card_monicPolysOfNatDegree_mod_eq {M : Fq[X]} (hMm : M.Monic) {b : ℕ}
    (hb : M.natDegree ≤ b) (r : Fq[X])
    [DecidablePred (fun B : Fq[X] ↦ M ∣ B - r)] :
    ((Polynomial.monicPolysOfNatDegree Fq b).filter (fun B ↦ M ∣ B - r)).card =
      Nat.card Fq ^ (b - M.natDegree) := by
  classical
  let k := b - M.natDegree
  let r₀ := r %ₘ M
  let b₀ : Fq[X] := X ^ b + (r₀ - (X ^ b) %ₘ M)
  have hb₀_deg : (r₀ - (X ^ b) %ₘ M).degree < (b : WithBot ℕ) := by
    have h1 := Polynomial.degree_sub_le r₀ ((X ^ b) %ₘ M)
    have h2 := max_lt (Polynomial.degree_modByMonic_lt r hMm)
      (Polynomial.degree_modByMonic_lt (X ^ b) hMm)
    have h3 : M.degree ≤ (b : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hMm.ne_zero, Nat.cast_le]; exact hb
    exact h1.trans_lt (h2.trans_le h3)
  have hb₀_mod : M ∣ b₀ - r := by
    have hmr := Polynomial.modByMonic_add_div r M
    have hmX := Polynomial.modByMonic_add_div (X ^ b) M
    exact ⟨(X ^ b) /ₘ M - r /ₘ M, by dsimp only [b₀, r₀]; linear_combination hmr - hmX⟩
  rw [← card_degLtFinset (Fq := Fq) k]
  symm
  refine Finset.card_bij (fun h _ ↦ b₀ + h * M) ?_
    (fun _ _ _ _ heq ↦ mul_right_cancel₀ hMm.ne_zero (add_left_cancel heq)) ?_
  · intro h hh
    have hh_deg := mem_degLtFinset.mp hh
    have hrest_deg : ((r₀ - (X ^ b) %ₘ M) + h * M).degree < (X ^ b : Fq[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt hb₀_deg ?_)
      by_cases hh0 : h = 0
      · simp [hh0]
      · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hh0,
          Polynomial.degree_eq_natDegree hMm.ne_zero, ← Nat.cast_add, Nat.cast_lt]
        rw [Polynomial.degree_eq_natDegree hh0, Nat.cast_lt] at hh_deg
        dsimp only [k] at hh_deg; omega
    have heq_b : b₀ + h * M = X ^ b + ((r₀ - (X ^ b) %ₘ M) + h * M) := by dsimp [b₀]; ring
    rw [Finset.mem_filter, mem_monicPolysOfNatDegree]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [heq_b]; exact (monic_X_pow b).add_of_left hrest_deg
    · rw [heq_b, Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt hrest_deg), natDegree_X_pow]
    · obtain ⟨q₀, hq₀⟩ := hb₀_mod
      exact ⟨q₀ + h, by linear_combination hq₀⟩
  · intro B hB
    obtain ⟨hB_deg, hBM⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBm, hB_nat⟩ := (mem_monicPolysOfNatDegree b).mp hB_deg
    obtain ⟨q₁, hq₁⟩ := dvd_sub hBM hb₀_mod
    have hBh' : B = b₀ + M * q₁ := by linear_combination hq₁
    refine ⟨q₁, mem_degLtFinset.mpr ?_, by rw [mul_comm M q₁] at hBh'; exact hBh'.symm⟩
    by_cases hq0 : q₁ = 0
    · simp [hq0]
    · have hdiff_deg : (B - X ^ b).degree < (b : WithBot ℕ) :=
        (Polynomial.degree_sub_lt_left
          (by rw [Polynomial.degree_eq_natDegree hBm.ne_zero, Polynomial.degree_X_pow, hB_nat])
          hBm.ne_zero (hBm.leadingCoeff.trans (monic_X_pow b).leadingCoeff.symm)).trans_eq
          (by rw [Polynomial.degree_eq_natDegree hBm.ne_zero, hB_nat])
      have hqM_eq : q₁ * M = (B - X ^ b) - (r₀ - (X ^ b) %ₘ M) := by
        dsimp only [b₀] at hBh'; linear_combination -hBh'
      have hqM_deg : (q₁ * M).degree < (b : WithBot ℕ) :=
        hqM_eq ▸ (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdiff_deg hb₀_deg)
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hq0,
        Polynomial.degree_eq_natDegree hMm.ne_zero, ← Nat.cast_add, Nat.cast_lt] at hqM_deg
      rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]
      dsimp only [k]; omega

private theorem congrPairCount_high_left {Q H K : Fq[X]} (hQm : Q.Monic) (hHm : H.Monic)
    (hKm : K.Monic) (hHK : IsCoprime H K) (c : Fqˣ) {a b : ℕ}
    (ha1 : Q.natDegree ≤ a + H.natDegree) (hb1 : H.natDegree ≤ b)
    (hba : b + K.natDegree ≤ a + H.natDegree) :
    congrPairCount Q H K c a b = Nat.card Fq ^ (a + b - Q.natDegree) := by
  classical
  unfold congrPairCount
  let n := a + H.natDegree
  let m₀ := n - Q.natDegree
  let α : Fq := if b + K.natDegree = n then 1 - (c : Fq) else 1
  let fOf : Fq[X] → Fq[X] := fun g ↦ C α * X ^ m₀ + g
  let S : Finset (Fq[X] × Fq[X]) :=
    (degLtFinset Fq m₀ ×ˢ Polynomial.monicPolysOfNatDegree Fq b).filter
      (fun p ↦ H ∣ C (c : Fq) * (p.2 * K) + fOf p.1 * Q)
  have hS_card : S.card = Nat.card Fq ^ (a + b - Q.natDegree) := by
    obtain ⟨u, v, huv⟩ := hHK
    have hcard_prod : S.card =
        ∑ g ∈ degLtFinset Fq m₀, ((Polynomial.monicPolysOfNatDegree Fq b).filter
          (fun B ↦ H ∣ C (c : Fq) * (B * K) + fOf g * Q)).card := by
      dsimp only [S]
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    have hfiber : ∀ g ∈ degLtFinset Fq m₀,
        ((Polynomial.monicPolysOfNatDegree Fq b).filter
          (fun B ↦ H ∣ C (c : Fq) * (B * K) + fOf g * Q)).card =
        Nat.card Fq ^ (b - H.natDegree) := fun g _ ↦ by
      let r := -(C ((c⁻¹ : Fqˣ) : Fq) * v * (fOf g * Q))
      have hiff : ∀ B : Fq[X],
          (H ∣ C (c : Fq) * (B * K) + fOf g * Q) ↔ H ∣ B - r := fun B ↦ by
        have hcinv : ((c⁻¹ : Fqˣ) : Fq) * (c : Fq) = 1 := Units.inv_mul c
        have hcmul : (c : Fq) * ((c⁻¹ : Fqˣ) : Fq) = 1 := Units.mul_inv c
        have h1 : C ((c⁻¹ : Fqˣ) : Fq) * C (c : Fq) = 1 := by rw [← C_mul, hcinv, C_1]
        have h2 : C (c : Fq) * C ((c⁻¹ : Fqˣ) : Fq) = 1 := by rw [← C_mul, hcmul, C_1]
        refine ⟨fun ⟨q, hq⟩ ↦ ⟨u * B + C ((c⁻¹ : Fqˣ) : Fq) * v * q, ?_⟩,
          fun ⟨q, hq⟩ ↦ ⟨C (c : Fq) * K * q + u * (fOf g * Q), ?_⟩⟩
        · dsimp only [r]
          calc B - -(C ((c⁻¹ : Fqˣ) : Fq) * v * (fOf g * Q))
            _ = (u * H + v * K) * B + C ((c⁻¹ : Fqˣ) : Fq) * v * (fOf g * Q) := by
                rw [huv]; ring
            _ = H * (u * B) + v * ((C ((c⁻¹ : Fqˣ) : Fq) * C (c : Fq)) * (B * K)) +
                C ((c⁻¹ : Fqˣ) : Fq) * v * (fOf g * Q) := by rw [h1]; ring
            _ = H * (u * B) + C ((c⁻¹ : Fqˣ) : Fq) * v *
                (C (c : Fq) * (B * K) + fOf g * Q) := by ring
            _ = H * (u * B + C ((c⁻¹ : Fqˣ) : Fq) * v * q) := by rw [hq]; ring
        · dsimp only [r] at hq
          have hvK : v * K * (fOf g * Q) =
              C (c : Fq) * K * (C ((c⁻¹ : Fqˣ) : Fq) * v * (fOf g * Q)) := by
            calc v * K * (fOf g * Q)
              _ = (C (c : Fq) * C ((c⁻¹ : Fqˣ) : Fq)) * (v * K * (fOf g * Q)) := by
                  rw [h2, one_mul]
              _ = _ := by ring
          have huH : (u * H + v * K) * (fOf g * Q) = fOf g * Q := by rw [huv, one_mul]
          linear_combination C (c : Fq) * K * hq - huH + hvK
      rw [Finset.filter_congr (fun B _ ↦ hiff B), card_monicPolysOfNatDegree_mod_eq hHm hb1 r]
    rw [hcard_prod, Finset.sum_congr rfl hfiber, Finset.sum_const, card_degLtFinset, smul_eq_mul,
      ← pow_add, show m₀ + (b - H.natDegree) = a + b - Q.natDegree by dsimp only [m₀, n]; omega]
  rw [← hS_card]
  symm
  refine Finset.card_bij (fun p _ ↦ ((C (c : Fq) * (p.2 * K) + fOf p.1 * Q) /ₘ H, p.2)) ?_ ?_ ?_
  · rintro ⟨g, B⟩ hp
    obtain ⟨hgB, hdvdH⟩ := Finset.mem_filter.mp hp
    obtain ⟨hg, hB⟩ := Finset.mem_product.mp hgB
    dsimp only at hg hB hdvdH ⊢
    have hg_deg := mem_degLtFinset.mp hg
    obtain ⟨hBm, hdb⟩ := (mem_monicPolysOfNatDegree b).mp hB
    let P := C (c : Fq) * (B * K) + fOf g * Q
    have hgQ_lt : (g * Q).degree < (n : WithBot ℕ) := by
      by_cases hg0 : g = 0
      · simp [hg0]
      · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hg0,
          Polynomial.degree_eq_natDegree hQm.ne_zero, ← Nat.cast_add, Nat.cast_lt]
        rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt] at hg_deg
        dsimp only [m₀, n] at hg_deg ⊢; omega
    have hfQ_eq : fOf g * Q = C α * (X ^ m₀ * Q) + g * Q := by dsimp only [fOf]; ring
    have hXQ_mon : (X ^ m₀ * Q).Monic := (monic_X_pow m₀).mul hQm
    have hXQ_deg : (X ^ m₀ * Q).natDegree = n := by
      rw [(monic_X_pow m₀).natDegree_mul hQm, natDegree_X_pow]; dsimp only [m₀, n]; omega
    have hXQ_c : (X ^ m₀ * Q).coeff n = 1 := by rw [← hXQ_deg]; exact hXQ_mon.leadingCoeff
    have hBK_mon : (B * K).Monic := hBm.mul hKm
    have hBK_deg : (B * K).natDegree = b + K.natDegree := by rw [hBm.natDegree_mul hKm, hdb]
    have hP_le : P.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [P]
      rw [hfQ_eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hBK_deg]; dsimp only [n] at hk; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hXQ_deg]; exact hk),
        Polynomial.coeff_eq_zero_of_degree_lt
          (hgQ_lt.trans (WithBot.coe_lt_coe.mpr hk))]
      ring
    have hP_coeff : P.coeff n = 1 := by
      dsimp only [P]
      rw [hfQ_eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, hXQ_c,
        Polynomial.coeff_eq_zero_of_degree_lt hgQ_lt, mul_one, add_zero]
      by_cases hbn : b + K.natDegree = n
      · have hBK_c : (B * K).coeff n = 1 := by
          rw [← hbn, ← hBK_deg]; exact hBK_mon.leadingCoeff
        rw [hBK_c]; dsimp only [α]; rw [ite_eq_left hbn]; ring
      · have hBK_c : (B * K).coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hBK_deg]; dsimp only [n] at hbn ⊢; omega)
        rw [hBK_c]; dsimp only [α]; rw [ite_eq_right hbn]; ring
    have hP_deg : P.natDegree = n :=
      le_antisymm hP_le (Polynomial.le_natDegree_of_ne_zero (hP_coeff ▸ one_ne_zero))
    have hPm : P.Monic := by rw [Monic.def, leadingCoeff, hP_deg, hP_coeff]
    have hHA : H * (P /ₘ H) = P := divByMonic_mul_self_of_dvd hHm hdvdH
    have hAm : (P /ₘ H).Monic := monic_of_mul_monic_left hHm (by rw [hHA]; exact hPm)
    have hAdeg : (P /ₘ H).natDegree = a := by
      have := hHm.natDegree_mul hAm; rw [hHA, hP_deg] at this; dsimp only [n] at this; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mem_monicPolysOfNatDegree a).mpr ⟨hAm, hAdeg⟩, hB⟩, ⟨fOf g, ?_⟩⟩
    dsimp only [P] at hHA; linear_combination hHA
  · rintro ⟨g₁, B₁⟩ hp₁ ⟨g₂, B₂⟩ hp₂ heq
    obtain ⟨hAeq, rfl⟩ := Prod.mk.inj heq
    have hd₁ := (Finset.mem_filter.mp hp₁).2
    have hd₂ := (Finset.mem_filter.mp hp₂).2
    dsimp only at hAeq hd₁ hd₂
    have hH₁ := divByMonic_mul_self_of_dvd hHm hd₁
    have hH₂ := divByMonic_mul_self_of_dvd hHm hd₂
    rw [hAeq] at hH₁
    have hfQ : fOf g₁ * Q = fOf g₂ * Q := by linear_combination -hH₁ + hH₂
    have hf : fOf g₁ = fOf g₂ := mul_right_cancel₀ hQm.ne_zero hfQ
    exact Prod.ext (add_left_cancel hf) rfl
  · rintro ⟨A, B⟩ hp
    obtain ⟨hAB, f, hf_eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    dsimp only at hA hB hf_eq ⊢
    obtain ⟨hAm, hda⟩ := (mem_monicPolysOfNatDegree a).mp hA
    obtain ⟨hBm, hdb⟩ := (mem_monicPolysOfNatDegree b).mp hB
    have hAH_eq : A * H = C (c : Fq) * (B * K) + f * Q := by linear_combination hf_eq
    have hf_deg_le : f.degree ≤ (m₀ : WithBot ℕ) := by
      by_contra hgt; push Not at hgt
      have hf0 : f ≠ 0 := by rintro rfl; simp at hgt
      rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hgt
      have hdiff_le : (f * Q).natDegree ≤ n := by
        have hfq_eq : f * Q = A * H - C (c : Fq) * (B * K) := by linear_combination -hf_eq
        rw [hfq_eq]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [hAm.natDegree_mul hHm, hda]
        · by_cases hc0 : C (c : Fq) * (B * K) = 0
          · simp [hc0]
          · rw [Polynomial.natDegree_C_mul c.ne_zero, hBm.natDegree_mul hKm, hdb]; exact hba
      rw [Polynomial.natDegree_mul hf0 hQm.ne_zero] at hdiff_le
      dsimp only [m₀, n] at hgt hdiff_le; omega
    let g := f - C (f.coeff m₀) * X ^ m₀
    have hg_deg : g.degree < (m₀ : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      dsimp only [g]
      rw [coeff_sub, coeff_C_mul, coeff_X_pow]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · simp
      · rw [ite_eq_right hgt.ne', mul_zero, sub_zero]
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (hf_deg_le.trans_lt (WithBot.coe_lt_coe.mpr hgt))
    have hgQ_lt : (g * Q).degree < (n : WithBot ℕ) := by
      by_cases hg0 : g = 0
      · simp [hg0]
      · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hg0,
          Polynomial.degree_eq_natDegree hQm.ne_zero, ← Nat.cast_add, Nat.cast_lt]
        rw [Polynomial.degree_eq_natDegree hg0, Nat.cast_lt] at hg_deg
        dsimp only [m₀, n] at hg_deg ⊢; omega
    have hf_split : f * Q = C (f.coeff m₀) * (X ^ m₀ * Q) + g * Q := by dsimp only [g]; ring
    have hXQ_mon : (X ^ m₀ * Q).Monic := (monic_X_pow m₀).mul hQm
    have hXQ_deg : (X ^ m₀ * Q).natDegree = n := by
      rw [(monic_X_pow m₀).natDegree_mul hQm, natDegree_X_pow]; dsimp only [m₀, n]; omega
    have hXQ_c : (X ^ m₀ * Q).coeff n = 1 := by rw [← hXQ_deg]; exact hXQ_mon.leadingCoeff
    have hAH_c : (A * H).coeff n = 1 := by
      have hdAH : (A * H).natDegree = n := by rw [hAm.natDegree_mul hHm, hda]
      rw [← hdAH]; exact (hAm.mul hHm).leadingCoeff
    have hf_coeff : f.coeff m₀ = α := by
      have hc_eq := congrArg (fun p : Fq[X] ↦ p.coeff n) hAH_eq
      rw [hAH_c, hf_split, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, hXQ_c,
        Polynomial.coeff_eq_zero_of_degree_lt hgQ_lt, mul_one, add_zero] at hc_eq
      have hBK_mon : (B * K).Monic := hBm.mul hKm
      have hBK_deg : (B * K).natDegree = b + K.natDegree := by rw [hBm.natDegree_mul hKm, hdb]
      by_cases hbn : b + K.natDegree = n
      · have hBK_c : (B * K).coeff n = 1 := by rw [← hbn, ← hBK_deg]; exact hBK_mon.leadingCoeff
        rw [hBK_c, mul_one] at hc_eq
        dsimp only [α]; rw [ite_eq_left hbn]; linear_combination -hc_eq
      · have hBK_c : (B * K).coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hBK_deg]; dsimp only [n] at hbn ⊢; omega)
        rw [hBK_c, mul_zero, zero_add] at hc_eq
        dsimp only [α]; rw [ite_eq_right hbn]; exact hc_eq.symm
    have hf_fOf : fOf g = f := by dsimp only [fOf, g]; rw [hf_coeff]; ring
    refine ⟨(g, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_degLtFinset.mpr hg_deg, hB⟩, ⟨A, by rw [hf_fOf, ← hAH_eq]; ring⟩⟩, ?_⟩
    ext1; · change ((C (c : Fq) * (B * K) + fOf g * Q) /ₘ H) = A
            rw [hf_fOf, ← hAH_eq]
            have hHA := divByMonic_mul_self_of_dvd hHm ⟨A, mul_comm A H⟩
            exact mul_left_cancel₀ hHm.ne_zero (hHA.trans (mul_comm A H))
    · rfl

private theorem sum_Ico_pow_qHalf {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, qHalf Fq ^ k = -zetaHalf Fq * (qHalf Fq ^ n - qHalf Fq ^ m) := by
  have hbij : ∑ k ∈ Finset.Ico m n, qHalf Fq ^ k =
      qHalf Fq ^ m * ∑ j ∈ Finset.range (n - m), qHalf Fq ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
    · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_Ico.mp hk₁).1; have h2 := (Finset.mem_Ico.mp hk₂).1; omega
    · intro j hj; have hj' := Finset.mem_range.mp hj
      exact ⟨j + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; have h1 := (Finset.mem_Ico.mp hk).1
      rw [← pow_add, show m + (k - m) = k by omega]
  have hne : qHalf Fq - 1 ≠ 0 := sub_ne_zero.mpr one_lt_qHalf.ne'
  have hne' : 1 - qHalf Fq ≠ 0 := sub_ne_zero.mpr one_lt_qHalf.ne
  have hpow : qHalf Fq ^ m * qHalf Fq ^ (n - m) = qHalf Fq ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hbij, geom_sum_eq one_lt_qHalf.ne', div_eq_mul_inv, ← mul_assoc, mul_sub, hpow, mul_one]
  change _ = -(1 - qHalf Fq)⁻¹ * (qHalf Fq ^ n - qHalf Fq ^ m)
  field_simp [hne, hne']; ring

/-- Master polynomial congruence reciprocity identity: for monic `Q, H, K : Fq[X]` with `H` and
`K` coprime and `H.natDegree + K.natDegree ≤ Q.natDegree`, relates `congruenceMoment Q H K c` to
`congruenceMoment H K Q (-c⁻¹)` and `congruenceMoment K H Q (-c)`. -/
theorem master_congruence_reciprocity {Q H K : Fq[X]} (hQm : Q.Monic) (hHm : H.Monic)
    (hKm : K.Monic) (hHK : IsCoprime H K) (hd : H.natDegree + K.natDegree ≤ Q.natDegree)
    (c : Fqˣ) [Decidable (c = 1)] :
    congruenceMoment Q H K c - congruenceMoment H K Q (-c⁻¹) - congruenceMoment K H Q (-c) =
      (if c = 1 then
        ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
            (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2)) *
          ((Q.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))
      else 0) -
      zetaHalf Fq ^ 2 *
        ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
          (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2)) +
      zetaHalf Fq ^ 2 *
        ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) -
          (Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) -
          (Polynomial.polyNorm K : ℝ) ^ ((1 : ℝ) / 2) + 2) := by
  classical
  let dQ := Q.natDegree; let dH := H.natDegree; let dK := K.natDegree
  let x := qHalf Fq
  let w : ℕ × ℕ → ℝ := fun p ↦ (congrPairCount Q H K c p.1 p.2 : ℝ) * (x ^ (p.1 + p.2))⁻¹
  let S_all : Finset (ℕ × ℕ) := Finset.range dQ ×ˢ Finset.range dQ
  let R₁ : Finset (ℕ × ℕ) := S_all.filter (fun p ↦ p.1 + dH < dQ ∧ p.2 + dK < dQ)
  let R₂ : Finset (ℕ × ℕ) := Finset.Ico (dQ - dH) dQ ×ˢ Finset.range dH
  let R₃ : Finset (ℕ × ℕ) := Finset.range dK ×ˢ Finset.Ico (dQ - dK) dQ
  let Rect₁ : Finset (ℕ × ℕ) := Finset.Ico dK dQ ×ˢ Finset.Ico dH dQ
  let Rect₂ : Finset (ℕ × ℕ) := Finset.Ico dK (dQ - dH) ×ˢ Finset.Ico dH (dQ - dK)
  let R₄ : Finset (ℕ × ℕ) := Rect₁ \ Rect₂
  have hpart : S_all = ((R₁ ∪ R₂) ∪ R₃) ∪ R₄ := by
    ext ⟨a, b⟩
    simp only [S_all, R₁, R₂, R₃, R₄, Rect₁, Rect₂, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Finset.mem_Ico, Finset.mem_sdiff]; omega
  have hd12 : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩; simp [R₁, R₂, S_all]; omega
  have hd12_3 : Disjoint (R₁ ∪ R₂) R₃ := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩; simp [R₁, R₂, R₃, S_all]; omega
  have hd123_4 : Disjoint ((R₁ ∪ R₂) ∪ R₃) R₄ := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩; simp [R₁, R₂, R₃, R₄, Rect₁, Rect₂, S_all]; omega
  have hQ_sum : congruenceMoment Q H K c =
      x ^ dQ * ∑ p ∈ R₁, w p + x ^ dQ * ∑ p ∈ R₂, w p +
      x ^ dQ * ∑ p ∈ R₃, w p + x ^ dQ * ∑ p ∈ R₄, w p := by
    rw [congruenceMoment_eq_sum_congrPairCount hQm]
    change x ^ dQ * ∑ p ∈ S_all, w p = _
    rw [hpart, Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12]; ring
  have hsum_R₁ : x ^ dQ * ∑ p ∈ R₁, w p =
      if c = 1 then (x ^ dQ / x ^ (dH + dK)) * ((dQ : ℝ) - (dH : ℝ) - (dK : ℝ)) else 0 := by
    have hcongr₁ : ∀ p ∈ R₁, w p =
        if c = 1 ∧ dK ≤ p.1 ∧ p.1 + dH = p.2 + dK then
          (Nat.card Fq ^ (p.1 - dK) : ℝ) * (x ^ (p.1 + p.2))⁻¹
        else 0 := by
      rintro ⟨a, b⟩ hp; obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp hp
      dsimp only [w, dQ, dH, dK] at ha hb ⊢
      rw [congrPairCount_low hQm hHm hKm hHK c ha hb]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr₁]
    by_cases hc1 : c = 1
    · rw [ite_eq_left hc1]
      have hsimp_c : ∀ p ∈ R₁,
          (if c = 1 ∧ dK ≤ p.1 ∧ p.1 + dH = p.2 + dK then
            (Nat.card Fq ^ (p.1 - dK) : ℝ) * (x ^ (p.1 + p.2))⁻¹ else 0) =
          if dK ≤ p.1 ∧ p.1 + dH = p.2 + dK then
            (Nat.card Fq ^ (p.1 - dK) : ℝ) * (x ^ (p.1 + p.2))⁻¹ else 0 :=
        fun p _ ↦ by
          by_cases h : dK ≤ p.1 ∧ p.1 + dH = p.2 + dK
          · rw [ite_eq_left ⟨hc1, h.1, h.2⟩, ite_eq_left h]
          · rw [ite_eq_right (fun h' ↦ h ⟨h'.2.1, h'.2.2⟩), ite_eq_right h]
      rw [Finset.sum_congr rfl hsimp_c, ← Finset.sum_filter]
      have hbij₁ : ∑ p ∈ R₁.filter (fun p ↦ dK ≤ p.1 ∧ p.1 + dH = p.2 + dK),
            (Nat.card Fq ^ (p.1 - dK) : ℝ) * (x ^ (p.1 + p.2))⁻¹ =
          ∑ ℓ ∈ Finset.range (dQ - dH - dK), (x ^ (dH + dK))⁻¹ := by
        symm
        refine Finset.sum_bij (fun ℓ _ ↦ (ℓ + dK, ℓ + dH)) ?_
          (fun _ _ _ _ h ↦ Nat.add_right_cancel (Prod.mk.inj h).1) ?_ ?_
        · intro ℓ hℓ; have hℓ' := Finset.mem_range.mp hℓ
          simp only [R₁, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · rintro ⟨a, b⟩ hp
          simp only [R₁, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact ⟨a - dK, Finset.mem_range.mpr (by omega), Prod.ext (by omega) (by omega)⟩
        · intro ℓ _; have hx0 : x ≠ 0 := qHalf_ne_zero; dsimp only
          rw [Nat.add_sub_cancel, ← qHalf_sq Fq]
          change (x ^ (dH + dK))⁻¹ = ((x ^ 2) ^ ℓ) * (x ^ ((ℓ + dK) + (ℓ + dH)))⁻¹
          have hexp : (ℓ + dK) + (ℓ + dH) = 2 * ℓ + (dH + dK) := by omega
          rw [hexp, pow_add x (2 * ℓ) (dH + dK), ← pow_mul, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero (2 * ℓ) hx0), one_mul]
      rw [hbij₁, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega : dK ≤ dQ - dH), Nat.cast_sub (by omega : dH ≤ dQ)]
      dsimp only [dQ, dH, dK]; ring
    · rw [ite_eq_right hc1]
      have hz : ∑ p ∈ R₁, (if c = 1 ∧ dK ≤ p.1 ∧ p.1 + dH = p.2 + dK then
          (Nat.card Fq ^ (p.1 - dK) : ℝ) * (x ^ (p.1 + p.2))⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hc1 h.1
      rw [hz, mul_zero]
  have hsum_R₂ : x ^ dQ * ∑ p ∈ R₂, w p = congruenceMoment H K Q (-c⁻¹) := by
    rw [congruenceMoment_eq_sum_congrPairCount hHm, Finset.mul_sum, Finset.mul_sum]; symm
    refine Finset.sum_bij (fun p _ ↦ (p.2 + (dQ - dH), p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨b, m⟩ hp; obtain ⟨hb, hm⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at hb hm
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Finset.mem_range.mpr hb⟩
    · rintro ⟨b₁, m₁⟩ _ ⟨b₂, m₂⟩ _ h; obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      exact Prod.ext rfl (Nat.add_right_cancel h1)
    · rintro ⟨a, b⟩ hp; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
      exact ⟨(b, a - (dQ - dH)), Finset.mem_product.mpr
        ⟨hb, Finset.mem_range.mpr (by omega)⟩, Prod.ext (by omega) rfl⟩
    · rintro ⟨b, m⟩ hp; obtain ⟨hb, hm⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at hb hm
      change qHalf Fq ^ dH * ((congrPairCount H K Q (-c⁻¹) b m : ℝ) * (qHalf Fq ^ (b + m))⁻¹) =
        qHalf Fq ^ dQ * ((congrPairCount Q H K c (m + (dQ - dH)) b : ℝ) *
          (qHalf Fq ^ (m + (dQ - dH) + b))⁻¹)
      have hcnt := congrPairCount_reciprocity_left hQm hHm hKm c
        (a := m + (dQ - dH)) (b := b) (by omega) (by omega)
      have hm_eq : m + (dQ - dH) + H.natDegree - Q.natDegree = m := by dsimp [dQ, dH]; omega
      rw [hm_eq] at hcnt; rw [hcnt]
      have hdQ_split : qHalf Fq ^ dQ = qHalf Fq ^ dH * qHalf Fq ^ (dQ - dH) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : dH ≤ dQ)]
      have hexp : m + (dQ - dH) + b = (b + m) + (dQ - dH) := by omega
      rw [hdQ_split, hexp, pow_add (qHalf Fq) (b + m) (dQ - dH), mul_inv]
      have hne_sub : qHalf Fq ^ (dQ - dH) ≠ 0 := pow_ne_zero _ qHalf_ne_zero
      calc qHalf Fq ^ dH * ((congrPairCount H K Q (-c⁻¹) b m : ℝ) * (qHalf Fq ^ (b + m))⁻¹)
        _ = qHalf Fq ^ dH * (qHalf Fq ^ (dQ - dH) * (qHalf Fq ^ (dQ - dH))⁻¹) *
            (congrPairCount H K Q (-c⁻¹) b m : ℝ) * (qHalf Fq ^ (b + m))⁻¹ := by
              rw [mul_inv_cancel₀ hne_sub, mul_one]; ring
        _ = _ := by ring
  have hsum_R₃ : x ^ dQ * ∑ p ∈ R₃, w p = congruenceMoment K H Q (-c) := by
    rw [congruenceMoment_eq_sum_congrPairCount hKm, Finset.mul_sum, Finset.mul_sum]; symm
    refine Finset.sum_bij (fun p _ ↦ (p.1, p.2 + (dQ - dK))) ?_ ?_ ?_ ?_
    · rintro ⟨a, m⟩ hp; obtain ⟨ha, hm⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at ha hm
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    · rintro ⟨a₁, m₁⟩ _ ⟨a₂, m₂⟩ _ h; obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact Prod.ext rfl (Nat.add_right_cancel h2)
    · rintro ⟨a, b⟩ hp; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb
      exact ⟨(a, b - (dQ - dK)), Finset.mem_product.mpr
        ⟨ha, Finset.mem_range.mpr (by omega)⟩, Prod.ext rfl (by omega)⟩
    · rintro ⟨a, m⟩ hp; obtain ⟨ha, hm⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at ha hm
      change qHalf Fq ^ dK * ((congrPairCount K H Q (-c) a m : ℝ) * (qHalf Fq ^ (a + m))⁻¹) =
        qHalf Fq ^ dQ * ((congrPairCount Q H K c a (m + (dQ - dK)) : ℝ) *
          (qHalf Fq ^ (a + (m + (dQ - dK))))⁻¹)
      have hcnt : congrPairCount Q H K c a (m + (dQ - dK)) = congrPairCount K H Q (-c) a m := by
        rw [congrPairCount_swap, congrPairCount_reciprocity_left hQm hKm hHm c⁻¹
          (a := m + (dQ - dK)) (b := a) (by omega) (by omega), inv_inv]
        congr 1; dsimp [dQ, dK]; omega
      rw [hcnt]
      have hdQ_split : qHalf Fq ^ dQ = qHalf Fq ^ dK * qHalf Fq ^ (dQ - dK) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : dK ≤ dQ)]
      have hexp : a + (m + (dQ - dK)) = (a + m) + (dQ - dK) := by omega
      rw [hdQ_split, hexp, pow_add (qHalf Fq) (a + m) (dQ - dK), mul_inv]
      have hne_sub : qHalf Fq ^ (dQ - dK) ≠ 0 := pow_ne_zero _ qHalf_ne_zero
      calc qHalf Fq ^ dK * ((congrPairCount K H Q (-c) a m : ℝ) * (qHalf Fq ^ (a + m))⁻¹)
        _ = qHalf Fq ^ dK * (qHalf Fq ^ (dQ - dK) * (qHalf Fq ^ (dQ - dK))⁻¹) *
            (congrPairCount K H Q (-c) a m : ℝ) * (qHalf Fq ^ (a + m))⁻¹ := by
              rw [mul_inv_cancel₀ hne_sub, mul_one]; ring
        _ = _ := by ring
  have hsum_R₄ : x ^ dQ * ∑ p ∈ R₄, w p =
      -zetaHalf Fq ^ 2 * (x ^ dQ / x ^ (dH + dK)) +
      zetaHalf Fq ^ 2 * (x ^ dQ - x ^ dH - x ^ dK + 2) := by
    rw [Finset.mul_sum]
    have hterm₄ : ∀ p ∈ R₄, x ^ dQ * w p = (x ^ dQ)⁻¹ * (x ^ p.1 * x ^ p.2) := by
      rintro ⟨a, b⟩ hp; have hp' := hp
      simp only [R₄, Rect₁, Rect₂, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Ico] at hp'
      have hcnt : congrPairCount Q H K c a b = Nat.card Fq ^ (a + b - dQ) := by
        rcases le_or_gt (b + dK) (a + dH) with hle | hgt
        · exact congrPairCount_high_left hQm hHm hKm hHK c (by omega) (by omega) hle
        · rw [congrPairCount_swap,
            congrPairCount_high_left hQm hKm hHm hHK.symm c⁻¹ (by omega) (by omega) (by omega),
            Nat.add_comm b a]
      have hab_ge : dQ ≤ a + b := by omega
      dsimp only [w]; rw [hcnt, Nat.cast_pow, ← qHalf_sq Fq]
      change x ^ dQ * (((x ^ 2) ^ (a + b - dQ)) * (x ^ (a + b))⁻¹) = (x ^ dQ)⁻¹ * (x ^ a * x ^ b)
      have hexp : a + b = (a + b - dQ) + dQ := by omega
      have hx_dQ : x ^ dQ ≠ 0 := pow_ne_zero dQ qHalf_ne_zero
      have hx_sub : x ^ (a + b - dQ) ≠ 0 := pow_ne_zero _ qHalf_ne_zero
      rw [← pow_add x a b]; conv_lhs => arg 2; arg 2; rw [hexp]
      rw [pow_add, ← pow_mul, mul_comm 2 _, pow_mul, sq]
      conv_rhs => arg 2; rw [hexp, pow_add]
      field_simp [hx_dQ, hx_sub]
    have hsub : Rect₂ ⊆ Rect₁ := by
      rintro ⟨a, b⟩; simp only [Rect₁, Rect₂, Finset.mem_product, Finset.mem_Ico]; omega
    rw [Finset.sum_congr rfl hterm₄, Finset.sum_sdiff_eq_sub hsub]
    have hrect : ∀ (a₁ a₂ b₁ b₂ : ℕ), a₁ ≤ a₂ → b₁ ≤ b₂ →
        ∑ p ∈ Finset.Ico a₁ a₂ ×ˢ Finset.Ico b₁ b₂, (x ^ dQ)⁻¹ * (x ^ p.1 * x ^ p.2) =
          (x ^ dQ)⁻¹ * zetaHalf Fq ^ 2 * (x ^ a₂ - x ^ a₁) * (x ^ b₂ - x ^ b₁) := by
      intro a₁ a₂ b₁ b₂ ha hb
      rw [← Finset.mul_sum, Finset.sum_product]
      have hrow : ∀ i ∈ Finset.Ico a₁ a₂,
          ∑ j ∈ Finset.Ico b₁ b₂, x ^ i * x ^ j = x ^ i * ∑ j ∈ Finset.Ico b₁ b₂, x ^ j :=
        fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, sum_Ico_pow_qHalf ha, sum_Ico_pow_qHalf hb]
      dsimp only [x]; ring
    rw [hrect dK dQ dH dQ (by omega) (by omega),
      hrect dK (dQ - dH) dH (dQ - dK) (by omega) (by omega)]
    have hx_dQ : x ^ dQ ≠ 0 := pow_ne_zero dQ qHalf_ne_zero
    have hx_HK : x ^ (dH + dK) ≠ 0 := pow_ne_zero (dH + dK) qHalf_ne_zero
    have h_dH : x ^ (dQ - dH) * x ^ dH = x ^ dQ := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : dH ≤ dQ)]
    have h_dK : x ^ (dQ - dK) * x ^ dK = x ^ dQ := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : dK ≤ dQ)]
    have h_HK : x ^ dH * x ^ dK = x ^ (dH + dK) := (pow_add x dH dK).symm
    field_simp [hx_dQ, hx_HK]
    calc zetaHalf Fq ^ 2 *
          ((x ^ dQ - x ^ dK) * (x ^ dQ - x ^ dH) -
            (x ^ (dQ - dH) - x ^ dK) * (x ^ (dQ - dK) - x ^ dH)) * x ^ (dH + dK)
      _ = ((x ^ dQ - x ^ dK) * (x ^ dQ - x ^ dH) * x ^ (dH + dK) -
            ((x ^ (dQ - dH) * x ^ dH) - x ^ dK * x ^ dH) *
            ((x ^ (dQ - dK) * x ^ dK) - x ^ dH * x ^ dK)) * zetaHalf Fq ^ 2 := by
              rw [← h_HK]; ring
      _ = (-(x ^ dQ) ^ 2 +
            x ^ dQ * x ^ (dH + dK) * (x ^ dQ - x ^ dH - x ^ dK + 2)) * zetaHalf Fq ^ 2 := by
              rw [h_dH, h_dK, h_HK]; ring
      _ = _ := by ring
  rw [hQ_sum, hsum_R₁, hsum_R₂, hsum_R₃, hsum_R₄]
  rw [polyNorm_rpow_half_of_monic hQm, polyNorm_rpow_half_of_monic hHm,
    polyNorm_rpow_half_of_monic hKm, polyNorm_rpow_half_of_monic (hHm.mul hKm),
    hHm.natDegree_mul hKm]
  dsimp only [x, dQ, dH, dK]; ring

end MasterReciprocity

end Papers.arxiv_2306_08493
