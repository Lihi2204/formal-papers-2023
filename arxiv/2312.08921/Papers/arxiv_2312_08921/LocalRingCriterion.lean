module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amr Ali Abdulkader Al-Maktry, "A simple
   polynomial for a transposition over finite fields", arXiv:2312.08921 (v1),
   https://arxiv.org/abs/2312.08921. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Artinian.Ring

/-!
# Permutation Polynomials over Finite Commutative Local Rings

This module formalizes the Nöbauer–Nechaev permutation polynomial criterion and the perturbative
construction of permutation polynomials over finite commutative local rings from
Amr Ali Abdulkader Al-Maktry's paper *"A simple polynomial for a transposition over finite fields"*
(`arXiv:2312.08921v1`, `Carlpol.tex`).

## Main declarations

- `Papers.arxiv_2312_08921.eval_add_eq_add_mul_derivative_add_sq` and
  `Papers.arxiv_2312_08921.eval_sub_eval_mem_ideal`: first-order polynomial Taylor expansion
  and ideal congruence over commutative rings.
- `Papers.arxiv_2312_08921.exists_ne_zero_mem_maximalIdeal_mul_eq_zero`: existence of a nonzero
  socle element in a finite commutative local ring whose maximal ideal is nonzero.
- `Papers.arxiv_2312_08921.isPermutation_iff_residue_isPermutation_and_derivative_ne_zero`,
  `Papers.arxiv_2312_08921.isPermutation_iff_residue_isPermutation_and_derivative_notMem`,
  `Papers.arxiv_2312_08921.isPermutation_X_pow_three_zmod_three`,
  `Papers.arxiv_2312_08921.derivative_X_pow_three_zmod_three`, and
  `Papers.arxiv_2312_08921.exists_localRing_isPermutation_and_derivative_residue_eq_zero`:
  the Nöbauer–Nechaev criterion characterizing permutation polynomials over a finite commutative
  local ring with nonzero maximal ideal, together with a sharpness witness over `ZMod 3`.
- `Papers.arxiv_2312_08921.residueField_prime_and_card_pow`,
  `Papers.arxiv_2312_08921.natCast_ringChar_mem_maximalIdeal`,
  `Papers.arxiv_2312_08921.pow_residueCard_sub_self_mem_maximalIdeal`, and
  `Papers.arxiv_2312_08921.isPermutation_perturbation_construct`: arithmetic properties of the
  residue field and the perturbative construction of permutation polynomials over finite
  commutative local rings.

## Source correspondence

- `Carlpol.tex` (lines 92–125):
  - `\label{percert}` (Lemma 1):
    `isPermutation_iff_residue_isPermutation_and_derivative_ne_zero`,
    `isPermutation_iff_residue_isPermutation_and_derivative_notMem`.
  - `\label{perconst}` (Proposition 2, Eq. (7)): `residueField_prime_and_card_pow`,
    `natCast_ringChar_mem_maximalIdeal`, `pow_residueCard_sub_self_mem_maximalIdeal`,
    `isPermutation_perturbation_construct`.
-/

@[expose] public section

namespace Papers.arxiv_2312_08921

open Polynomial

section TaylorAndCongruence

variable {R : Type*} [CommRing R]

/-- First-order Taylor expansion of a univariate polynomial over a commutative ring: for any
$f \in R[X]$ and $x, d \in R$, there exists $u \in R$ with
$f(x + d) = f(x) + f'(x) d + u d^2$. -/
theorem eval_add_eq_add_mul_derivative_add_sq (f : R[X]) (x d : R) :
    ∃ u : R, f.eval (x + d) = f.eval x + f.derivative.eval x * d + u * d ^ 2 := by
  obtain ⟨u, hu⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add x d
  exact ⟨u, by rw [← hu]; ring⟩

/-- Polynomial evaluation preserves ideal congruences: if $x - y \in I$, then
$f(x) - f(y) \in I$. -/
theorem eval_sub_eval_mem_ideal {I : Ideal R} (f : R[X]) {x y : R} (hxy : x - y ∈ I) :
    f.eval x - f.eval y ∈ I := by
  obtain ⟨u, hu⟩ := eval_add_eq_add_mul_derivative_add_sq f y (x - y)
  have hdiff : f.eval x - f.eval y = (f.derivative.eval y + u * (x - y)) * (x - y) := by
    have hx : y + (x - y) = x := add_sub_cancel y x
    rw [hx] at hu
    linear_combination hu
  rw [hdiff]
  exact I.mul_mem_left _ hxy

end TaylorAndCongruence

section LocalRingCriterion

/-- A finite commutative local ring with nonzero maximal ideal $M \neq (0)$ contains a nonzero
element $d \in M$ annihilating $M$, i.e. $d m = 0$ for all $m \in M$. -/
theorem exists_ne_zero_mem_maximalIdeal_mul_eq_zero {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] (hM : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ∃ d : R, d ≠ 0 ∧ d ∈ IsLocalRing.maximalIdeal R ∧
      ∀ m ∈ IsLocalRing.maximalIdeal R, d * m = 0 := by
  classical
  have : IsArtinianRing R := isArtinian_of_finite
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal R) := by
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal R]
    exact IsArtinianRing.isNilpotent_jacobson R
  obtain ⟨k, hk⟩ := hnil
  have hex : ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n = ⊥ := ⟨k, hk⟩
  let n₀ : ℕ := Nat.find hex
  have hn₀_spec : IsLocalRing.maximalIdeal R ^ n₀ = ⊥ := Nat.find_spec hex
  have hn₀_ne_zero : n₀ ≠ 0 := by
    intro h0
    rw [h0, Submodule.pow_zero, Ideal.one_eq_top] at hn₀_spec
    exact top_ne_bot hn₀_spec
  have hn₀_ne_one : n₀ ≠ 1 := by
    intro h1
    rw [h1, Submodule.pow_one] at hn₀_spec
    exact hM hn₀_spec
  have hn₀_ge_two : 2 ≤ n₀ := by omega
  have hlt : n₀ - 1 < n₀ := Nat.sub_lt (by omega) zero_lt_one
  have hprev : IsLocalRing.maximalIdeal R ^ (n₀ - 1) ≠ ⊥ := Nat.find_min hex hlt
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hprev
  refine ⟨d, hd_ne, ?_, fun m hm ↦ ?_⟩
  · exact Ideal.pow_le_self (by omega) hd_mem
  · have hsucc : n₀ - 1 + 1 = n₀ := Nat.sub_add_cancel (by omega)
    have hmul : d * m ∈ IsLocalRing.maximalIdeal R ^ (n₀ - 1) * IsLocalRing.maximalIdeal R :=
      Ideal.mul_mem_mul hd_mem hm
    rw [← Submodule.pow_succ, hsucc, hn₀_spec] at hmul
    exact hmul

/-- Over a finite commutative local ring, a permutation polynomial projects to a permutation
polynomial on the residue field. -/
private lemma isPermutation_map_residue {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {f : R[X]} (hf : f.IsPermutation) :
    (f.map (IsLocalRing.residue R)).IsPermutation := by
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  rw [Polynomial.isPermutation_iff_surjective]
  intro y
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, ha⟩ := hf.2 b
  refine ⟨IsLocalRing.residue R a, ?_⟩
  dsimp only at ha ⊢
  rw [eval_map, eval₂_hom, ha]

/-- **Nöbauer–Nechaev criterion**: if $R$ is a finite commutative local ring with nonzero maximal
ideal $M \neq (0)$, then $f \in R[X]$ is a permutation polynomial on $R$ if and only if its
reduction modulo $M$ is a permutation polynomial on the residue field $R / M$ and the residue of
$f'(r)$ in $R / M$ is nonzero for every $r \in R$. -/
theorem isPermutation_iff_residue_isPermutation_and_derivative_ne_zero {R : Type*}
    [CommRing R] [IsLocalRing R] [Finite R] (hM : IsLocalRing.maximalIdeal R ≠ ⊥) (f : R[X]) :
    f.IsPermutation ↔
      (f.map (IsLocalRing.residue R)).IsPermutation ∧
        ∀ r : R, IsLocalRing.residue R (f.derivative.eval r) ≠ 0 := by
  constructor
  · intro hf
    refine ⟨isPermutation_map_residue hf, fun r hr ↦ ?_⟩
    rw [IsLocalRing.residue_eq_zero_iff] at hr
    obtain ⟨d, hd_ne, hd_mem, hd_ann⟩ := exists_ne_zero_mem_maximalIdeal_mul_eq_zero hM
    obtain ⟨u, hu⟩ := eval_add_eq_add_mul_derivative_add_sq f r d
    have hmul₁ : f.derivative.eval r * d = 0 := by
      rw [mul_comm]
      exact hd_ann _ hr
    have hmul₂ : u * d ^ 2 = 0 := by
      calc u * d ^ 2 = u * (d * d) := by rw [sq]
        _ = u * 0 := by rw [hd_ann d hd_mem]
        _ = 0 := mul_zero u
    rw [hmul₁, hmul₂, add_zero, add_zero] at hu
    have h_inj : r + d = r := hf.1 hu
    exact hd_ne (add_left_cancel (by rw [h_inj, add_zero]))
  · rintro ⟨hres, hderiv⟩
    rw [Polynomial.isPermutation_iff_injective]
    intro x y hxy
    dsimp only at hxy
    have hres_eq : (f.map (IsLocalRing.residue R)).eval (IsLocalRing.residue R x) =
        (f.map (IsLocalRing.residue R)).eval (IsLocalRing.residue R y) := by
      rw [eval_map, eval₂_hom, eval_map, eval₂_hom, hxy]
    have hres_xy : IsLocalRing.residue R x = IsLocalRing.residue R y := hres.1 hres_eq
    have hd_mem : x - y ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres_xy, sub_self]
    obtain ⟨u, hu⟩ := eval_add_eq_add_mul_derivative_add_sq f y (x - y)
    rw [add_sub_cancel, hxy] at hu
    have hfactor : (x - y) * (f.derivative.eval y + u * (x - y)) = 0 := by
      linear_combination -hu
    have hunit : IsUnit (f.derivative.eval y + u * (x - y)) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_mul,
        (IsLocalRing.residue_eq_zero_iff _).mpr hd_mem, mul_zero, add_zero]
      exact hderiv y
    have hsub : x - y = 0 := hunit.mul_left_eq_zero.mp hfactor
    exact sub_eq_zero.mp hsub

/-- Ideal-membership form of the Nöbauer–Nechaev criterion: over a finite commutative local ring
with nonzero maximal ideal $M \neq (0)$, $f \in R[X]$ is a permutation polynomial on $R$ if and
only if its reduction modulo $M$ is a permutation polynomial on $R / M$ and $f'(r) \notin M$ for
every $r \in R$. -/
theorem isPermutation_iff_residue_isPermutation_and_derivative_notMem {R : Type*}
    [CommRing R] [IsLocalRing R] [Finite R] (hM : IsLocalRing.maximalIdeal R ≠ ⊥) (f : R[X]) :
    f.IsPermutation ↔
      (f.map (IsLocalRing.residue R)).IsPermutation ∧
        ∀ r : R, f.derivative.eval r ∉ IsLocalRing.maximalIdeal R := by
  simp_rw [← IsLocalRing.residue_eq_zero_iff]
  exact isPermutation_iff_residue_isPermutation_and_derivative_ne_zero hM f

/-- Over `ZMod 3`, the polynomial $X^3$ is a permutation polynomial. -/
theorem isPermutation_X_pow_three_zmod_three : (X ^ 3 : (ZMod 3)[X]).IsPermutation := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Polynomial.isPermutation_iff_injective]
  intro x y hxy
  dsimp only at hxy
  have hx : (X ^ 3 : (ZMod 3)[X]).eval x = x := by simp
  have hy : (X ^ 3 : (ZMod 3)[X]).eval y = y := by simp
  exact hx.symm.trans (hxy.trans hy)

/-- Over `ZMod 3`, the formal derivative of $X^3$ is identically zero. -/
theorem derivative_X_pow_three_zmod_three : (X ^ 3 : (ZMod 3)[X]).derivative = 0 := by
  rw [derivative_X_pow, show ((3 : ℕ) : ZMod 3) = 0 from ZMod.natCast_self 3, C_0, zero_mul]

/-- Sharpness witness for the nonzero maximal ideal hypothesis in the Nöbauer–Nechaev criterion:
there exists a finite commutative local ring (namely the field `ZMod 3`) and a permutation
polynomial $f$ over it whose derivative vanishes everywhere in the residue field. -/
theorem exists_localRing_isPermutation_and_derivative_residue_eq_zero :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Finite R) (f : R[X]),
      f.IsPermutation ∧ ∀ r : R, IsLocalRing.residue R (f.derivative.eval r) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨ZMod 3, inferInstance, inferInstance, inferInstance, X ^ 3,
    isPermutation_X_pow_three_zmod_three, fun r ↦ ?_⟩
  rw [derivative_X_pow_three_zmod_three, eval_zero, map_zero]

end LocalRingCriterion

section PerturbationConstruction

/-- The residue field of a finite commutative local ring has prime characteristic $p$ and
cardinality $q = p^n$ for some $n > 0$. -/
theorem residueField_prime_and_card_pow (R : Type*) [CommRing R] [IsLocalRing R] [Finite R] :
    (ringChar (IsLocalRing.ResidueField R)).Prime ∧
      ∃ n : ℕ, 0 < n ∧
        Nat.card (IsLocalRing.ResidueField R) = ringChar (IsLocalRing.ResidueField R) ^ n := by
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  obtain ⟨n, hp, hcard⟩ :=
    FiniteField.card (IsLocalRing.ResidueField R) (ringChar (IsLocalRing.ResidueField R))
  refine ⟨hp, n, n.pos, ?_⟩
  rw [Nat.card_eq_fintype_card, hcard]

/-- The characteristic $p$ of the residue field of a commutative local ring $R$ lies in the
maximal ideal of $R$. -/
theorem natCast_ringChar_mem_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    (ringChar (IsLocalRing.ResidueField R) : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.Nat.cast_ringChar]

/-- In a finite commutative local ring $R$ whose residue field has cardinality $q$, every element
$r \in R$ satisfies $r^q - r \in M$. -/
theorem pow_residueCard_sub_self_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite R] (r : R) :
    r ^ Nat.card (IsLocalRing.ResidueField R) - r ∈ IsLocalRing.maximalIdeal R := by
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]

/-- **Perturbative construction of permutation polynomials over finite local rings**:
let $R$ be a finite commutative local ring with residue field of cardinality $q$ and
characteristic $p$. If $f, g, l \in R[X]$ are such that $f$ induces a permutation of $R / M$ and
$g(r) \notin M$ for all $r \in R$, then
$$h(X) = f(X) + (f'(X) + g(X))(X^q - X) + p \cdot l(X)$$
is a permutation polynomial on $R$ inducing the same map on $R / M$ as $f$. -/
theorem isPermutation_perturbation_construct {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {f g l : R[X]} (hf : (f.map (IsLocalRing.residue R)).IsPermutation)
    (hg : ∀ r : R, IsLocalRing.residue R (g.eval r) ≠ 0) :
    let q := Nat.card (IsLocalRing.ResidueField R)
    let p := ringChar (IsLocalRing.ResidueField R)
    let h := f + (f.derivative + g) * (X ^ q - X) + C (p : R) * l
    h.IsPermutation ∧
      ∀ x : IsLocalRing.ResidueField R,
        (h.map (IsLocalRing.residue R)).eval x = (f.map (IsLocalRing.residue R)).eval x := by
  dsimp only
  set q := Nat.card (IsLocalRing.ResidueField R)
  set p := ringChar (IsLocalRing.ResidueField R)
  set h := f + (f.derivative + g) * (X ^ q - X) + C (p : R) * l
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hp_res : IsLocalRing.residue R (p : R) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr (natCast_ringChar_mem_maximalIdeal R)
  have heval_eq : ∀ x : IsLocalRing.ResidueField R,
      (h.map (IsLocalRing.residue R)).eval x = (f.map (IsLocalRing.residue R)).eval x := by
    intro x
    have hxq : x ^ q = x := by
      simpa [q, Nat.card_eq_fintype_card] using FiniteField.pow_card x
    simp only [h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, hp_res, C_0, zero_mul, add_zero, eval_add, eval_mul,
      eval_sub, eval_pow, eval_X, hxq, sub_self, mul_zero]
  have hres_perm : (h.map (IsLocalRing.residue R)).IsPermutation := by
    rw [Polynomial.isPermutation_iff] at hf ⊢
    simpa only [heval_eq] using hf
  refine ⟨?_, heval_eq⟩
  by_cases hM : IsLocalRing.maximalIdeal R = ⊥
  · have hbij : Function.Bijective (IsLocalRing.residue R) := by
      refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, IsLocalRing.residue_surjective⟩
      rw [IsLocalRing.ker_residue, hM]
    exact (Polynomial.isPermutation_map_iff_of_ringEquiv (RingEquiv.ofBijective _ hbij)).mp
      hres_perm
  · rw [isPermutation_iff_residue_isPermutation_and_derivative_ne_zero hM h]
    refine ⟨hres_perm, fun r ↦ ?_⟩
    have hq_res : IsLocalRing.residue R (q : R) = 0 := by
      rw [map_natCast]
      simp [q, Nat.card_eq_fintype_card]
    have hrq_res : IsLocalRing.residue R (r ^ q - r) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (pow_residueCard_sub_self_mem_maximalIdeal r)
    have hderiv : h.derivative = f.derivative +
        ((f.derivative + g).derivative * (X ^ q - X) +
          (f.derivative + g) * (C (q : R) * X ^ (q - 1) - 1)) +
        C (p : R) * l.derivative := by
      simp only [h, derivative_add, derivative_mul, derivative_sub, derivative_X_pow,
        derivative_X, derivative_C, zero_mul, zero_add]
    have hderiv_res : IsLocalRing.residue R (h.derivative.eval r) =
        -(IsLocalRing.residue R (g.eval r)) := by
      rw [hderiv]
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one, map_add,
        map_mul, map_sub, map_one, hp_res, hq_res, zero_mul, add_zero, zero_sub, mul_neg_one]
      rw [← map_sub, hrq_res, mul_zero, zero_add]
      ring
    rw [hderiv_res]
    exact neg_ne_zero.mpr (hg r)

end PerturbationConstruction

end Papers.arxiv_2312_08921
