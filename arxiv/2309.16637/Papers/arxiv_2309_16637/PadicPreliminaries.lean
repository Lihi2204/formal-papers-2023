module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Boultinghouse, Emily Hammett, Stephen
   Hu, Olena Kozhushkina, Rachel Snyder, Justin Trulen, "The $p$-Adic Valuation Trees for
   Quadratic Polynomials for Odd Primes", arXiv:2309.16637 (v1),
   https://arxiv.org/abs/2309.16637. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.UltrametricRoot
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

import PaperLib.NumberTheory.Padics.ValuationTree
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-Adic and Quadratic-Residue Preliminaries for Quadratic Valuation Trees

Formalizes the Section 2 $p$-adic and quadratic-residue preliminaries from
`arXiv:2309.16637v1`, proved under standard Lean axioms.

## Main declarations

- `hensels_lemma_padicInt`, `hensels_lemma_int_poly`: Hensel lifting in $\mathbb{Z}_p$ with
  explicit congruence modulus $p^{n - \phi}$ and uniqueness.
- `IsQuadResMod`, `isQuadResMod_def`, `isQuadResMod_iff`, `isQuadResMod_iff_isSquare_zmod`,
  `isQuadResMod_of_modEq`: quadratic residues modulo $p$.
- `even_valuation_of_sq`, `even_enatVal_of_sq`, `mem_padicInt_of_sq_eq`,
  `isSquare_padicInt_iff_padic`: square roots in $\mathbb{Q}_p$ and $\mathbb{Z}_p$.
- `legendreSym_eq_one_iff_isQuadResMod`, `legendreSym_eq_neg_one_iff_not_isQuadResMod`,
  `legendreSym_eq_zero_iff_dvd`, `legendreSym_euler_criterion`, `lemma_2_8_legendreSym`:
  Legendre symbol characterizations and Euler's criterion for odd primes.
- `isSquare_intCast_padicInt_iff`, `isSquare_intCast_padicInt_iff_div`: criterion for a nonzero
  rational integer to admit a square root in $\mathbb{Z}_p$.
- `eval_pow_mul_add_modEq`: polynomial evaluation modulo $p^i$.
- `unit_two_mul_intCast`, `quadPoly_roots_padicInt_of_discrim_eq_zero`,
  `quadPoly_roots_padicInt_of_isSquare_discrim`,
  `quadPoly_no_root_padicInt_of_not_isSquare_discrim`: root-count bridge in $\mathbb{Z}_p$ for
  quadratic polynomials with $p \nmid 2a$.

## Source correspondence

- `main.tex` (Section 2):
  - `\label{lemma:Hensel}` (Lemma 2.1): `hensels_lemma_padicInt`, `hensels_lemma_int_poly`.
  - `\label{theorem:sqrtquadres}` (Proposition 2.4): `isSquare_intCast_padicInt_iff`,
    `isSquare_intCast_padicInt_iff_div`.
  - Definition 2.5 (quadratic residue modulo $p$): `IsQuadResMod`, `isQuadResMod_def`,
    `isQuadResMod_iff`, `isQuadResMod_iff_isSquare_zmod`, `isQuadResMod_of_modEq`.
  - `\label{lemma:evenvalsqrt}` (Lemma 2.6): `even_valuation_of_sq`, `even_enatVal_of_sq`.
  - `\label{lemma:sqrtZp}` (Lemma 2.7): `mem_padicInt_of_sq_eq`, `isSquare_padicInt_iff_padic`.
  - Section 2 Legendre symbol formula, Euler's criterion, and Lemma 2.8:
    `legendreSym_eq_one_iff_isQuadResMod`, `legendreSym_eq_neg_one_iff_not_isQuadResMod`,
    `legendreSym_eq_zero_iff_dvd`, `legendreSym_euler_criterion`, `lemma_2_8_legendreSym`.
  - `\label{proposition:fmodp}` (Proposition 2.9): `eval_pow_mul_add_modEq`.
  - Root-count bridge for Section 4: `unit_two_mul_intCast`,
    `quadPoly_roots_padicInt_of_discrim_eq_zero`, `quadPoly_roots_padicInt_of_isSquare_discrim`,
    `quadPoly_no_root_padicInt_of_not_isSquare_discrim`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2309_16637

/-! ### Hensel's lemma with congruence modulus -/

/-- **Hensel's lemma in $\mathbb{Z}_p$**: if $p^n \mid f(x_0)$ and $\phi = v_p(f'(x_0))$
satisfies $2\phi < n$, there is a unique root $\xi \in \mathbb{Z}_p$ of $f$ with
$p^{n - \phi} \mid \xi - x_0$ and $v_p(f'(\xi)) = \phi$. -/
theorem hensels_lemma_padicInt {p : ℕ} [hp : Fact p.Prime] (f : ℤ_[p][X]) (x₀ : ℤ_[p])
    (n ϕ : ℕ) (hdiv : (p : ℤ_[p]) ^ n ∣ f.eval x₀)
    (hderiv : PadicInt.enatVal (f.derivative.eval x₀) = (ϕ : ℕ∞)) (hϕ : 2 * ϕ < n) :
    ∃! ξ : ℤ_[p], f.eval ξ = 0 ∧ (p : ℤ_[p]) ^ (n - ϕ) ∣ ξ - x₀ ∧
      PadicInt.enatVal (f.derivative.eval ξ) = (ϕ : ℕ∞) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hd_ne : f.derivative.eval x₀ ≠ 0 :=
    (PadicInt.enatVal_ne_top_iff _).mp (by simp [hderiv])
  have hd_norm : ‖f.derivative.eval x₀‖ = (p : ℝ) ^ (-(ϕ : ℤ)) := by
    rw [PadicInt.norm_eq_zpow_neg_enatVal hd_ne, hderiv, ENat.toNat_natCast]
  have hfx_norm : ‖f.eval x₀‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
    (PadicInt.le_enatVal_iff_norm_le _ n).mp ((PadicInt.le_enatVal_iff_pow_dvd _ n).mpr hdiv)
  have h_id : ∀ (g : ℤ_[p][X]) (z : ℤ_[p]), g.aeval z = g.eval z := fun g z ↦ by
    simp [Polynomial.aeval_def]
  have hnorm_lt : ‖f.aeval x₀‖ < ‖f.derivative.aeval x₀‖ ^ 2 := by
    rw [h_id, h_id, hd_norm, ← zpow_natCast ((p : ℝ) ^ (-(ϕ : ℤ))) 2, ← zpow_mul]
    refine hfx_norm.trans_lt (zpow_lt_zpow_right₀ hp1 ?_)
    omega
  obtain ⟨ξ, hξ_eval, hξ_dist, hξ_deriv, hξ_uniq⟩ := _root_.hensels_lemma hnorm_lt
  simp only [h_id] at hξ_eval hξ_dist hξ_deriv hξ_uniq
  have hξ_dne : f.derivative.eval ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, hd_norm] at hξ_deriv
    exact (zpow_pos hp0 _).ne' hξ_deriv.symm
  have hξ_dval : PadicInt.enatVal (f.derivative.eval ξ) = (ϕ : ℕ∞) := by
    rw [PadicInt.enatVal_of_ne_zero hξ_dne]
    have hnorm_eq : (p : ℝ) ^ (-((f.derivative.eval ξ).valuation : ℤ)) = (p : ℝ) ^ (-(ϕ : ℤ)) := by
      rw [← PadicInt.norm_eq_zpow_neg_valuation hξ_dne, hξ_deriv, hd_norm]
    have hval_eq := (zpow_right_inj₀ hp0 hp1.ne').mp hnorm_eq
    exact congrArg Nat.cast (by omega)
  have hξ_dvd : (p : ℤ_[p]) ^ (n - ϕ) ∣ ξ - x₀ := by
    by_cases h0 : ξ - x₀ = 0
    · rw [h0]; exact dvd_zero _
    obtain ⟨q, hq⟩ := f.binomExpansion x₀ (ξ - x₀)
    rw [add_sub_cancel, hξ_eval] at hq
    have hq_lt : ‖q * (ξ - x₀) ^ 2‖ < ‖f.derivative.eval x₀ * (ξ - x₀)‖ := by
      rw [norm_mul, norm_pow, norm_mul, sq]
      have hpos : 0 < ‖ξ - x₀‖ := norm_pos_iff.mpr h0
      calc
        ‖q‖ * (‖ξ - x₀‖ * ‖ξ - x₀‖) ≤ 1 * (‖ξ - x₀‖ * ‖ξ - x₀‖) :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one q) (by positivity)
        _ = ‖ξ - x₀‖ * ‖ξ - x₀‖ := one_mul _
        _ < ‖f.derivative.eval x₀‖ * ‖ξ - x₀‖ := mul_lt_mul_of_pos_right hξ_dist hpos
    have hfx_eq : f.eval x₀ = -(f.derivative.eval x₀ * (ξ - x₀) + q * (ξ - x₀) ^ 2) := by
      linear_combination -hq
    have hnorm_eq : ‖f.eval x₀‖ = (p : ℝ) ^ (-(ϕ : ℤ)) * ‖ξ - x₀‖ := by
      rw [hfx_eq, norm_neg, PadicInt.norm_add_eq_max_of_ne hq_lt.ne', max_eq_left hq_lt.le,
        norm_mul, hd_norm]
    have hle_prod : (p : ℝ) ^ (-(ϕ : ℤ)) * ‖ξ - x₀‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
      hnorm_eq.symm.trans_le hfx_norm
    have hle_pow : ‖ξ - x₀‖ ≤ (p : ℝ) ^ (-((n - ϕ : ℕ) : ℤ)) := by
      have hpϕ : 0 < (p : ℝ) ^ (-(ϕ : ℤ)) := zpow_pos hp0 _
      calc
        ‖ξ - x₀‖ ≤ (p : ℝ) ^ (-(n : ℤ)) / (p : ℝ) ^ (-(ϕ : ℤ)) := (le_div_iff₀' hpϕ).mpr hle_prod
        _ = (p : ℝ) ^ (-((n - ϕ : ℕ) : ℤ)) := by
          rw [← zpow_sub₀ hp0.ne']
          congr 1
          omega
    exact (PadicInt.le_enatVal_iff_pow_dvd _ _).mp
      ((PadicInt.le_enatVal_iff_norm_le _ _).mpr hle_pow)
  refine ⟨ξ, ⟨hξ_eval, hξ_dvd, hξ_dval⟩, ?_⟩
  rintro ξ' ⟨hξ'_eval, hξ'_dvd, -⟩
  have hξ'_le : ‖ξ' - x₀‖ ≤ (p : ℝ) ^ (-((n - ϕ : ℕ) : ℤ)) :=
    (PadicInt.le_enatVal_iff_norm_le _ _).mp ((PadicInt.le_enatVal_iff_pow_dvd _ _).mpr hξ'_dvd)
  have hξ'_lt : ‖ξ' - x₀‖ < ‖f.derivative.eval x₀‖ := by
    rw [hd_norm]
    refine hξ'_le.trans_lt (zpow_lt_zpow_right₀ hp1 ?_)
    omega
  exact hξ_uniq ξ' hξ'_eval hξ'_lt

/-- Specialization of Hensel's lemma to integer polynomials evaluated in $\mathbb{Z}_p$. -/
theorem hensels_lemma_int_poly {p : ℕ} [Fact p.Prime] (Q : ℤ[X]) (x₀ : ℤ) (n ϕ : ℕ)
    (hdiv : (p : ℤ) ^ n ∣ Q.eval x₀) (hderiv_ne : Q.derivative.eval x₀ ≠ 0)
    (hderiv_val : padicValInt p (Q.derivative.eval x₀) = ϕ) (hϕ : 2 * ϕ < n) :
    ∃! ξ : ℤ_[p], Polynomial.aeval ξ Q = 0 ∧ (p : ℤ_[p]) ^ (n - ϕ) ∣ ξ - (x₀ : ℤ_[p]) ∧
      PadicInt.enatVal (Polynomial.aeval ξ Q.derivative) = (ϕ : ℕ∞) := by
  let f : ℤ_[p][X] := Q.map (algebraMap ℤ ℤ_[p])
  have heval : ∀ z : ℤ_[p], f.eval z = Polynomial.aeval z Q := fun z ↦ by
    simp [f, Polynomial.aeval_def, Polynomial.eval_map]
  have hdeval : ∀ z : ℤ_[p], f.derivative.eval z = Polynomial.aeval z Q.derivative := fun z ↦ by
    simp [f, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval_map]
  have hx₀ : f.eval (x₀ : ℤ_[p]) = ((Q.eval x₀ : ℤ) : ℤ_[p]) := by
    rw [heval, Polynomial.aeval_def, algebraMap_int_eq]
    exact (Polynomial.hom_eval₂ Q (RingHom.id ℤ) (Int.castRingHom ℤ_[p]) x₀).symm
  have hdx₀ : f.derivative.eval (x₀ : ℤ_[p]) = ((Q.derivative.eval x₀ : ℤ) : ℤ_[p]) := by
    rw [hdeval, Polynomial.aeval_def, algebraMap_int_eq]
    exact (Polynomial.hom_eval₂ Q.derivative (RingHom.id ℤ) (Int.castRingHom ℤ_[p]) x₀).symm
  have hdiv' : (p : ℤ_[p]) ^ n ∣ f.eval (x₀ : ℤ_[p]) := by
    rw [hx₀, PadicInt.pow_p_dvd_int_iff]
    exact_mod_cast hdiv
  have hderiv' : PadicInt.enatVal (f.derivative.eval (x₀ : ℤ_[p])) = (ϕ : ℕ∞) := by
    rw [hdx₀, PadicInt.enatVal_intCast_eq_padicValInt hderiv_ne, hderiv_val]
  simpa only [heval, hdeval] using
    hensels_lemma_padicInt f (x₀ : ℤ_[p]) n ϕ hdiv' hderiv' hϕ

/-! ### Quadratic residues modulo $p$ -/

/-- An integer $r$ is a quadratic residue modulo $p$ if $x^2 \equiv r \pmod{p}$ for some
$x \in \mathbb{Z}$. -/
def IsQuadResMod (p : ℕ) (r : ℤ) : Prop :=
  ∃ x : ℤ, x ^ 2 ≡ r [ZMOD (p : ℤ)]

/-- Definitional equation for `IsQuadResMod`. -/
theorem isQuadResMod_def (p : ℕ) (r : ℤ) :
    IsQuadResMod p r = (∃ x : ℤ, x ^ 2 ≡ r [ZMOD (p : ℤ)]) := by rw [IsQuadResMod]

/-- Unfolding characterization of `IsQuadResMod`. -/
@[simp, grind =]
theorem isQuadResMod_iff {p : ℕ} {r : ℤ} :
    IsQuadResMod p r ↔ ∃ x : ℤ, x ^ 2 ≡ r [ZMOD (p : ℤ)] := by rw [IsQuadResMod]

/-- An integer is a quadratic residue modulo $p$ iff its reduction in $\mathbb{Z}/p\mathbb{Z}$ is a
square. -/
theorem isQuadResMod_iff_isSquare_zmod {p : ℕ} (r : ℤ) :
    IsQuadResMod p r ↔ IsSquare (r : ZMod p) := by
  rw [isQuadResMod_iff, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod p), ?_⟩
    have hEq := (ZMod.intCast_eq_intCast_iff (x ^ 2) r p).mpr hx
    push_cast at hEq
    exact hEq.symm
  · rintro ⟨y, hy⟩
    have hsurj : ∃ x : ℤ, (x : ZMod p) = y := by
      cases p with
      | zero => exact ⟨y, rfl⟩
      | succ n => exact ⟨(y.val : ℤ), by simp⟩
    obtain ⟨x, rfl⟩ := hsurj
    refine ⟨x, (ZMod.intCast_eq_intCast_iff (x ^ 2) r p).mp ?_⟩
    push_cast
    exact hy.symm

/-- `IsQuadResMod p` is invariant under congruence modulo $p$. -/
theorem isQuadResMod_of_modEq {p : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ)]) :
    IsQuadResMod p a ↔ IsQuadResMod p b := by
  simp only [isQuadResMod_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.trans h⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.trans h.symm⟩⟩

/-! ### Squares in $\mathbb{Q}_p$ and $\mathbb{Z}_p$ -/

/-- If $a \in \mathbb{Q}_p$ is a square, then its $p$-adic valuation is even. -/
theorem even_valuation_of_sq {p : ℕ} [Fact p.Prime] {a x : ℚ_[p]} (h : x ^ 2 = a) :
    ∃ k : ℤ, a.valuation = 2 * k := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow two_ne_zero] at h; subst h; exact ⟨0, by simp⟩
  refine ⟨x.valuation, ?_⟩
  rw [← h, sq, Padic.valuation_mul hx hx, two_mul]

/-- If a nonzero $a \in \mathbb{Z}_p$ is a square in $\mathbb{Z}_p$, its $p$-adic valuation is
even. -/
theorem even_enatVal_of_sq {p : ℕ} [Fact p.Prime] {a x : ℤ_[p]} (ha : a ≠ 0) (h : x ^ 2 = a) :
    Even (PadicInt.enatVal a).toNat := by
  rw [PadicInt.enatVal_toNat_of_ne_zero ha, ← h, PadicInt.valuation_pow]
  exact even_two_mul x.valuation

/-- Any square root in $\mathbb{Q}_p$ of an element of $\mathbb{Z}_p$ lies in $\mathbb{Z}_p$. -/
theorem mem_padicInt_of_sq_eq {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) {x : ℚ_[p]}
    (h : x ^ 2 = (a : ℚ_[p])) : ∃ y : ℤ_[p], (y : ℚ_[p]) = x := by
  have hxsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, h, PadicInt.norm_coe]
    exact PadicInt.norm_le_one a
  have hx : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  exact ⟨Padic.lift x hx, PadicInt.coe_lift hx⟩

/-- An element of $\mathbb{Z}_p$ is a square in $\mathbb{Z}_p$ iff it is a square in
$\mathbb{Q}_p$. -/
theorem isSquare_padicInt_iff_padic {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    IsSquare a ↔ IsSquare (a : ℚ_[p]) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y : ℚ_[p]), by push_cast; rfl⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := mem_padicInt_of_sq_eq a (show x ^ 2 = (a : ℚ_[p]) by rw [sq, ← hx])
    refine ⟨y, PadicInt.ext ?_⟩
    rw [PadicInt.coe_mul, hy, ← hx]

/-! ### Legendre symbol and Euler's criterion -/

/-- The Legendre symbol $\left(\frac{a}{p}\right)$ equals $0$ iff $p \mid a$. -/
theorem legendreSym_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ↔ (p : ℤ) ∣ a := by
  rw [legendreSym.eq_zero_iff p a, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Euler's criterion**: for an odd prime $p$ and integer $a$,
$\left(\frac{a}{p}\right) \equiv a^{(p-1)/2} \pmod{p}$ and
$\left(\frac{a}{p}\right) \in \{-1, 0, 1\}$. -/
theorem legendreSym_euler_criterion {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) ∧
      legendreSym p a ∈ ({-1, 0, 1} : Set ℤ) := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hdiv : (p - 1) / 2 = p / 2 := by omega
  refine ⟨hdiv ▸ legendreSym.eq_pow p a, ?_⟩
  by_cases ha : (a : ZMod p) = 0
  · have hz : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha
    simp [hz]
  · rcases legendreSym.eq_one_or_neg_one p ha with h1 | h1 <;> simp [h1]

/-- For an odd prime $p$ and $p \nmid a$, the Legendre symbol equals $1$ iff $a$ is a quadratic
residue modulo $p$. -/
theorem legendreSym_eq_one_iff_isQuadResMod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) : legendreSym p a = 1 ↔ IsQuadResMod p a := by
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have heul := (legendreSym_euler_criterion hp a).1
  have hmem := (legendreSym_euler_criterion hp a).2
  have hz0 : legendreSym p a ≠ 0 := by rwa [ne_eq, legendreSym_eq_zero_iff_dvd]
  have hdiv : (p - 1) / 2 = p / 2 := by omega
  have hne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
    intro heq
    have h2 : ((2 : ℤ) : ZMod p) = 0 := by
      rw [show ((2 : ℤ) : ZMod p) = 1 + 1 by norm_num]
      nth_rw 1 [heq]
      exact neg_add_cancel 1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h2
    omega
  rw [isQuadResMod_iff_isSquare_zmod, ZMod.euler_criterion p ha0, ← hdiv, ← heul]
  rcases hmem with hneg | hz | hpos
  · exact ⟨fun h1 ↦ absurd (hneg.symm.trans h1) (by decide), fun hzmod ↦ by
      rw [hneg, Int.cast_neg, Int.cast_one] at hzmod
      exact absurd hzmod.symm hne⟩
  · exact absurd hz hz0
  · exact ⟨fun h1 ↦ by rw [h1]; simp, fun _ ↦ hpos⟩

/-- For an odd prime $p$, the Legendre symbol equals $-1$ iff $a$ is not a quadratic residue modulo
$p$. -/
theorem legendreSym_eq_neg_one_iff_not_isQuadResMod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a : ℤ) : legendreSym p a = -1 ↔ ¬ IsQuadResMod p a := by
  by_cases ha : (p : ℤ) ∣ a
  · have hzero : legendreSym p a = 0 := (legendreSym_eq_zero_iff_dvd a).mpr ha
    have hres : IsQuadResMod p a := isQuadResMod_iff.mpr
      ⟨0, by simpa using (Int.modEq_zero_iff_dvd.mpr ha).symm⟩
    rw [hzero]
    exact iff_of_false (by decide) (not_not.mpr hres)
  · have hmem := (legendreSym_euler_criterion hp a).2
    have hz0 : legendreSym p a ≠ 0 := by rwa [ne_eq, legendreSym_eq_zero_iff_dvd]
    rw [← legendreSym_eq_one_iff_isQuadResMod hp ha]
    rcases hmem with hneg | hz | hpos
    · rw [hneg]; decide
    · exact absurd hz hz0
    · rw [hpos]; decide

/-- Congruence invariance and multiplicativity of the Legendre symbol. -/
theorem lemma_2_8_legendreSym {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    (a ≡ b [ZMOD (p : ℤ)] → legendreSym p a = legendreSym p b) ∧
      legendreSym p a * legendreSym p b = legendreSym p (a * b) := by
  refine ⟨fun h ↦ ?_, (legendreSym.mul p a b).symm⟩
  have hz : (a : ZMod p) = (b : ZMod p) := (ZMod.intCast_eq_intCast_iff a b p).mpr h
  simp only [legendreSym, hz]

/-! ### Square roots of rational integers in $\mathbb{Z}_p$ -/

/-- A nonzero integer $a = p^{v_p(a)} d$ has a square root in $\mathbb{Z}_p$ (for odd $p$) iff
$v_p(a)$ is even and $d$ is a quadratic residue modulo $p$. -/
theorem isSquare_intCast_padicInt_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ} (ha : a ≠ 0)
    {d : ℤ} (hd : a = (p : ℤ) ^ padicValInt p a * d) :
    (∃ x : ℤ_[p], x ^ 2 = (a : ℤ_[p])) ↔ Even (padicValInt p a) ∧ IsQuadResMod p d := by
  have hsq_iff : (∃ x : ℤ_[p], x ^ 2 = (a : ℤ_[p])) ↔ IsSquare (a : ℚ_[p]) := by
    rw [← PadicInt.coe_intCast a, ← isSquare_padicInt_iff_padic (a : ℤ_[p]),
      isSquare_iff_exists_sq]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩
  have hd_ndvd : ¬ ((p : ℤ) ∣ d) := by
    intro hdvd
    have hsucc : (p : ℤ) ^ (padicValInt p a + 1) ∣ a := by
      rcases hdvd with ⟨k, hdk⟩
      refine ⟨k, ?_⟩
      calc
        a = (p : ℤ) ^ padicValInt p a * d := hd
        _ = (p : ℤ) ^ padicValInt p a * ((p : ℤ) * k) := by rw [hdk]
        _ = (p : ℤ) ^ (padicValInt p a + 1) * k := by rw [pow_succ']; ring
    rcases (padicValInt_dvd_iff (p := p) (padicValInt p a + 1) a).mp hsucc with h0 | hle
    · exact ha h0
    · omega
  have ha_q : (a : ℚ_[p]) = (p : ℚ_[p]) ^ padicValInt p a * (d : ℚ_[p]) := by
    exact_mod_cast hd
  have hp_q_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [hsq_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : x ^ 2 = (a : ℚ_[p]) := by rw [sq, ← hx]
    obtain ⟨k, hk⟩ := even_valuation_of_sq hx'
    have hva : ((padicValInt p a : ℕ) : ℤ) = 2 * k := by
      rwa [← Padic.valuation_intCast (p := p) a]
    have heven : Even (padicValInt p a) := by
      refine ⟨k.toNat, ?_⟩
      omega
    rcases heven with ⟨m, hm⟩
    have hdm_sq : (x / (p : ℚ_[p]) ^ m) ^ 2 = (d : ℚ_[p]) := by
      have hpow : (p : ℚ_[p]) ^ padicValInt p a = ((p : ℚ_[p]) ^ m) ^ 2 := by
        rw [hm, ← two_mul, pow_mul']
      rw [div_pow, sq, ← hx, ha_q, hpow,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 (pow_ne_zero m hp_q_ne))]
    have hd_sq : IsSquare (d : ℚ_[p]) := ⟨x / (p : ℚ_[p]) ^ m, by rw [← sq, hdm_sq]⟩
    have hd_leg : legendreSym p d = 1 :=
      (TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hp hd_ndvd).mp hd_sq
    exact ⟨⟨m, hm⟩, (legendreSym_eq_one_iff_isQuadResMod hp hd_ndvd).mp hd_leg⟩
  · rintro ⟨⟨m, hm⟩, hres⟩
    have hd_leg : legendreSym p d = 1 :=
      (legendreSym_eq_one_iff_isQuadResMod hp hd_ndvd).mpr hres
    obtain ⟨w, hw⟩ := (TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hp hd_ndvd).mpr hd_leg
    refine ⟨(p : ℚ_[p]) ^ m * w, ?_⟩
    rw [ha_q, hm, ← two_mul, pow_mul', sq, hw]
    ring

/-- Division form of the criterion for a nonzero integer to be a square in $\mathbb{Z}_p$. -/
theorem isSquare_intCast_padicInt_iff_div {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : a ≠ 0) :
    (∃ x : ℤ_[p], x ^ 2 = (a : ℤ_[p])) ↔
      Even (padicValInt p a) ∧ IsQuadResMod p (a / (p : ℤ) ^ padicValInt p a) :=
  isSquare_intCast_padicInt_iff hp ha (Int.mul_ediv_cancel' (padicValInt_dvd a)).symm

/-! ### Polynomial congruences modulo $p^i$ -/

/-- Evaluating an integer polynomial modulo $p^i$ ($i \ge 1$) depends only on the residue of the
argument modulo $p^i$. -/
theorem eval_pow_mul_add_modEq (f : ℤ[X]) (p : ℕ) (q r : ℤ) {i : ℕ} (hi : 1 ≤ i) :
    f.eval ((p : ℤ) ^ i * q + r) ≡ f.eval r [ZMOD (p : ℤ) ^ i] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact f.eval_modEq_of_modEq (Int.modEq_iff_dvd.mpr ⟨-q, by ring⟩)

/-! ### Quadratic root-count bridge in $\mathbb{Z}_p$ -/

/-- For an odd prime $p$ and $p \nmid a$, $2a$ is a unit in $\mathbb{Z}_p$. -/
theorem unit_two_mul_intCast {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) : IsUnit ((2 : ℤ_[p]) * (a : ℤ_[p])) :=
  (PadicInt.isUnit_two hp).mul (PadicInt.isUnit_intCast_iff.mpr ha)

private lemma quadPoly_eq_zero_iff_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b c : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (α : ℤ_[p]) :
    (a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p]) = 0 ↔
      ((2 : ℤ_[p]) * (a : ℤ_[p]) * α + (b : ℤ_[p])) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℤ_[p]) := by
  have h2a : IsUnit ((2 : ℤ_[p]) * (a : ℤ_[p])) := unit_two_mul_intCast hp ha
  have h4a : (4 : ℤ_[p]) * (a : ℤ_[p]) ≠ 0 := by
    have hu : IsUnit ((2 : ℤ_[p]) * ((2 : ℤ_[p]) * (a : ℤ_[p]))) :=
      (PadicInt.isUnit_two hp).mul h2a
    have h4eq : (4 : ℤ_[p]) * (a : ℤ_[p]) = (2 : ℤ_[p]) * ((2 : ℤ_[p]) * (a : ℤ_[p])) := by ring
    rw [h4eq]
    exact hu.ne_zero
  have hid :
      (4 : ℤ_[p]) * (a : ℤ_[p]) * ((a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p])) =
        ((2 : ℤ_[p]) * (a : ℤ_[p]) * α + (b : ℤ_[p])) ^ 2 -
          ((b ^ 2 - 4 * a * c : ℤ) : ℤ_[p]) := by
    push_cast
    ring
  rw [← mul_eq_zero_iff_left h4a, hid, sub_eq_zero]

/-- A quadratic polynomial over $\mathbb{Z}$ with $p \nmid a$ ($p$ odd) and zero discriminant has a
unique root in $\mathbb{Z}_p$. -/
theorem quadPoly_roots_padicInt_of_discrim_eq_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b c : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) (hD : b ^ 2 - 4 * a * c = 0) :
    ∃! α : ℤ_[p], (a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p]) = 0 := by
  let u : ℤ_[p]ˣ := (unit_two_mul_intCast hp ha).unit
  refine ⟨↑u⁻¹ * (-(b : ℤ_[p])), ?_, ?_⟩
  · dsimp only
    rw [quadPoly_eq_zero_iff_sq hp ha, hD, Int.cast_zero]
    have hu : (2 : ℤ_[p]) * (a : ℤ_[p]) = (u : ℤ_[p]) := (IsUnit.unit_spec _).symm
    rw [hu, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel, sq, mul_zero]
  · intro α hα
    rw [quadPoly_eq_zero_iff_sq hp ha, hD, Int.cast_zero, sq_eq_zero_iff] at hα
    have hu : (2 : ℤ_[p]) * (a : ℤ_[p]) = (u : ℤ_[p]) := (IsUnit.unit_spec _).symm
    rw [hu] at hα
    have hmul : (u : ℤ_[p]) * α = -(b : ℤ_[p]) := eq_neg_of_add_eq_zero_left hα
    rw [← one_mul α, ← Units.inv_mul u, mul_assoc, hmul]

/-- A quadratic polynomial over $\mathbb{Z}$ with $p \nmid a$ ($p$ odd) whose nonzero discriminant
is a square in $\mathbb{Z}_p$ has exactly two distinct roots in $\mathbb{Z}_p$. -/
theorem quadPoly_roots_padicInt_of_isSquare_discrim {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b c : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) (hD : b ^ 2 - 4 * a * c ≠ 0) {δ : ℤ_[p]}
    (hδ : δ ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℤ_[p])) :
    ∃ α₁ α₂ : ℤ_[p], α₁ ≠ α₂ ∧
      ((a : ℤ_[p]) * α₁ ^ 2 + (b : ℤ_[p]) * α₁ + (c : ℤ_[p]) = 0) ∧
      ((a : ℤ_[p]) * α₂ ^ 2 + (b : ℤ_[p]) * α₂ + (c : ℤ_[p]) = 0) ∧
      ∀ α : ℤ_[p], (a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p]) = 0 →
        α = α₁ ∨ α = α₂ := by
  let u : ℤ_[p]ˣ := (unit_two_mul_intCast hp ha).unit
  have hu : (2 : ℤ_[p]) * (a : ℤ_[p]) = (u : ℤ_[p]) := (IsUnit.unit_spec _).symm
  have hδ0 : δ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hδ
    exact hD (Int.cast_injective (α := ℤ_[p]) (by simpa using hδ.symm))
  have h2ne : (2 : ℤ_[p]) ≠ 0 := (PadicInt.isUnit_two hp).ne_zero
  let α₁ : ℤ_[p] := ↑u⁻¹ * (-(b : ℤ_[p]) + δ)
  let α₂ : ℤ_[p] := ↑u⁻¹ * (-(b : ℤ_[p]) - δ)
  refine ⟨α₁, α₂, ?_, ?_, ?_, ?_⟩
  · intro heq
    have heq' := congrArg (fun z ↦ (u : ℤ_[p]) * z) heq
    dsimp only [α₁, α₂] at heq'
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, one_mul] at heq'
    have hδeq : δ = -δ := by linear_combination heq'
    have h2δ : (2 : ℤ_[p]) * δ = 0 := by linear_combination hδeq
    rcases mul_eq_zero.mp h2δ with h2 | h0
    · exact h2ne h2
    · exact hδ0 h0
  · rw [quadPoly_eq_zero_iff_sq hp ha, hu]
    dsimp only [α₁]
    rw [← mul_assoc, Units.mul_inv, one_mul, show -(b : ℤ_[p]) + δ + (b : ℤ_[p]) = δ by ring, hδ]
  · rw [quadPoly_eq_zero_iff_sq hp ha, hu]
    dsimp only [α₂]
    rw [← mul_assoc, Units.mul_inv, one_mul,
      show -(b : ℤ_[p]) - δ + (b : ℤ_[p]) = -δ by ring, neg_sq, hδ]
  · intro α hα
    rw [quadPoly_eq_zero_iff_sq hp ha, hu, ← hδ, sq_eq_sq_iff_eq_or_eq_neg] at hα
    rcases hα with hpos | hneg
    · left
      have hmul : (u : ℤ_[p]) * α = -(b : ℤ_[p]) + δ := by linear_combination hpos
      rw [← one_mul α, ← Units.inv_mul u, mul_assoc, hmul]
    · right
      have hmul : (u : ℤ_[p]) * α = -(b : ℤ_[p]) - δ := by linear_combination hneg
      rw [← one_mul α, ← Units.inv_mul u, mul_assoc, hmul]

/-- A quadratic polynomial over $\mathbb{Z}$ with $p \nmid a$ ($p$ odd) whose discriminant is not a
square in $\mathbb{Z}_p$ has no roots in $\mathbb{Z}_p$. -/
theorem quadPoly_no_root_padicInt_of_not_isSquare_discrim {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b c : ℤ} (ha : ¬ ((p : ℤ) ∣ a))
    (hnotSq : ¬ IsSquare (((b ^ 2 - 4 * a * c : ℤ) : ℤ_[p]))) :
    ∀ α : ℤ_[p], (a : ℤ_[p]) * α ^ 2 + (b : ℤ_[p]) * α + (c : ℤ_[p]) ≠ 0 := by
  intro α hα
  rw [quadPoly_eq_zero_iff_sq hp ha] at hα
  exact hnotSq ⟨(2 : ℤ_[p]) * (a : ℤ_[p]) * α + (b : ℤ_[p]), by rw [← sq, hα]⟩

end Papers.arxiv_2309_16637
