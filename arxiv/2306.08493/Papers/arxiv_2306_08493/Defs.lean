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

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Monic Polynomial Strata, Möbius Divisor Sums, and the Zeta Function over $\mathbb{F}_q[T]$

Foundational definitions and identities under standard Lean axioms for monic polynomial degree
strata, polynomial prime divisor counts and Möbius functions, Euler-product and logarithmic-
derivative identities for Möbius divisor sums, and the polynomial ring zeta function
$\zeta_{\mathbb{A}}(s)$ over a finite field $\mathbb{F}_q$.

## Main declarations

* `Papers.arxiv_2306_08493.monicPolysLe`, `Papers.arxiv_2306_08493.monicPolysLt`,
  `Papers.arxiv_2306_08493.sum_monicPolysLe_inv_polyNorm`: monic polynomial degree strata
  $\mathbb{A}^+_{\le n}$ and $\mathbb{A}^+_{< n}$ and harmonic norm-sum identity.
* `Papers.arxiv_2306_08493.monicIrredDivisors`, `Papers.arxiv_2306_08493.polyOmega`,
  `Papers.arxiv_2306_08493.polyMoebius`,
  `Papers.arxiv_2306_08493.sum_monicDivisors_polyMoebius`,
  `Papers.arxiv_2306_08493.sum_monicDivisors_abs_polyMoebius`: monic prime divisors, distinct
  prime divisor count $\omega(f)$, polynomial Möbius function $\mu(f)$, Möbius inversion, and
  $\sum_{E \mid R} |\mu(E)| = 2^{\omega(R)}$.
* `Papers.arxiv_2306_08493.sum_monicDivisors_polyMoebius_div_cpow`,
  `Papers.arxiv_2306_08493.sum_monicDivisors_polyMoebius_div_polyNorm`,
  `Papers.arxiv_2306_08493.sum_monicDivisors_polyMoebius_mul_natDegree_div_cpow`,
  `Papers.arxiv_2306_08493.sum_monicDivisors_polyMoebius_mul_natDegree_div_polyNorm`: Euler
  product and logarithmic-derivative identities for weighted Möbius divisor sums.
* `Papers.arxiv_2306_08493.zetaPoly`, `Papers.arxiv_2306_08493.summable_zetaPoly_term`,
  `Papers.arxiv_2306_08493.tsum_zetaPoly_term`,
  `Papers.arxiv_2306_08493.tendsto_eulerProduct_zetaPoly`: rational polynomial zeta function
  $\zeta_{\mathbb{A}}(s) = (1 - q^{1 - s})^{-1}$, Dirichlet series convergence for $\Re(s) > 1$,
  and degree-truncated Euler product convergence.

## Source correspondence

* `main.tex`, Section 2:
  * Eq. (2.1) & rational formula (lines 192–199): `zetaPoly`, `summable_zetaPoly_term`,
    `tsum_zetaPoly_term`, `tendsto_eulerProduct_zetaPoly`.
  * Eqs. (2.3) `\label{Mobiussum}` & (2.4) `\label{Mobiusdiffsum}` (lines 232–238):
    `sum_monicDivisors_polyMoebius_div_cpow`, `sum_monicDivisors_polyMoebius_div_polyNorm`,
    `sum_monicDivisors_polyMoebius_mul_natDegree_div_cpow`,
    `sum_monicDivisors_polyMoebius_mul_natDegree_div_polyNorm`.
  * Lemma 2.6 `\thlabel{2omega(R)result}`, eq. (2.5) (lines 255–259):
    `sum_monicDivisors_abs_polyMoebius`, `sum_monicDivisors_abs_polyMoebius_nat`,
    `sum_monicDivisors_abs_polyMoebius_real`.

## Formalization Notes

None in the definitions and identities formalized in this module (in equation (2.4), the
denominator $|P|^s - 1$ vanishes at purely imaginary shifts
$s = 2\pi i k / \log |P|$, so the complex identity is stated under the sharp non-vanishing
hypothesis $\forall P \mid R,\ |P|^s \neq 1$ and under $\Re(s) \neq 0$, matching the paper's real
specialization at $s = 1$).
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Monic Polynomial Strata and Arithmetic Functions -/

section MonicStrata

variable (Fq : Type*) [Field Fq] [Finite Fq]

/-- Finite set $\mathbb{A}^+_{\le n}$ of monic polynomials in `Fq[X]` of degree at most `n`. -/
noncomputable def monicPolysLe (n : ℕ) : Finset Fq[X] := by
  classical exact (Finset.range (n + 1)).biUnion (Polynomial.monicPolysOfNatDegree Fq)

/-- Definitional unfolding of `monicPolysLe`. -/
theorem monicPolysLe_def [DecidableEq Fq[X]] (n : ℕ) :
    monicPolysLe Fq n = (Finset.range (n + 1)).biUnion (Polynomial.monicPolysOfNatDegree Fq) := by
  ext f; simp [monicPolysLe]

/-- Finite set $\mathbb{A}^+_{< n}$ of monic polynomials in `Fq[X]` of degree below `n`. -/
noncomputable def monicPolysLt (n : ℕ) : Finset Fq[X] := by
  classical exact (Finset.range n).biUnion (Polynomial.monicPolysOfNatDegree Fq)

/-- Definitional unfolding of `monicPolysLt`. -/
theorem monicPolysLt_def [DecidableEq Fq[X]] (n : ℕ) :
    monicPolysLt Fq n = (Finset.range n).biUnion (Polynomial.monicPolysOfNatDegree Fq) := by
  ext f; simp [monicPolysLt]

variable {Fq}

@[simp, grind =]
theorem mem_monicPolysLe {n : ℕ} {f : Fq[X]} :
    f ∈ monicPolysLe Fq n ↔ f.Monic ∧ f.natDegree ≤ n := by
  classical
  simp only [monicPolysLe_def, Finset.mem_biUnion, Finset.mem_range, mem_monicPolysOfNatDegree]
  exact ⟨fun ⟨_, _, hm, hdeg⟩ ↦ ⟨hm, by omega⟩, fun ⟨hm, hle⟩ ↦ ⟨f.natDegree, by omega, hm, rfl⟩⟩

@[simp, grind =]
theorem mem_monicPolysLt {n : ℕ} {f : Fq[X]} :
    f ∈ monicPolysLt Fq n ↔ f.Monic ∧ f.natDegree < n := by
  classical
  simp only [monicPolysLt_def, Finset.mem_biUnion, Finset.mem_range, mem_monicPolysOfNatDegree]
  exact ⟨fun ⟨_, _, hm, hdeg⟩ ↦ ⟨hm, by omega⟩, fun ⟨hm, hlt⟩ ↦ ⟨f.natDegree, hlt, hm, rfl⟩⟩

@[simp, grind =]
theorem monicPolysLt_zero : monicPolysLt Fq 0 = ∅ := by ext f; simp

@[simp, grind =]
theorem monicPolysLe_zero : monicPolysLe Fq 0 = {1} := by
  ext f; rw [mem_monicPolysLe, Finset.mem_singleton, Nat.le_zero]
  refine ⟨fun ⟨hm, hd⟩ ↦ ?_, fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hm ⊢
  rw [Monic.def, leadingCoeff_C] at hm; rw [hm, C_1]

theorem monicPolysLt_succ (n : ℕ) : monicPolysLt Fq (n + 1) = monicPolysLe Fq n := by ext f; simp

/-- Pairwise disjointness of `Polynomial.monicPolysOfNatDegree Fq i` across distinct degrees. -/
theorem disjoint_monicPolysOfNatDegree {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Polynomial.monicPolysOfNatDegree Fq i) (Polynomial.monicPolysOfNatDegree Fq j) :=
  Finset.disjoint_left.mpr fun _ hi hj ↦
    hij (((mem_monicPolysOfNatDegree i).mp hi).2.symm.trans ((mem_monicPolysOfNatDegree j).mp hj).2)

/-- Summing $|L|^{-1}$ over all monic polynomials $L$ of degree at most $y$ yields $y + 1$. -/
theorem sum_monicPolysLe_inv_polyNorm (y : ℕ) :
    ∑ L ∈ monicPolysLe Fq y, (Polynomial.polyNorm L : ℝ)⁻¹ = (y : ℝ) + 1 := by
  classical
  rw [monicPolysLe_def, Finset.sum_biUnion fun _ _ _ _ hij ↦ disjoint_monicPolysOfNatDegree hij]
  have hslice (k : ℕ) :
      ∑ L ∈ Polynomial.monicPolysOfNatDegree Fq k, (Polynomial.polyNorm L : ℝ)⁻¹ = 1 := by
    have hcongr : ∀ L ∈ Polynomial.monicPolysOfNatDegree Fq k,
        (Polynomial.polyNorm L : ℝ)⁻¹ = ((Nat.card Fq : ℝ) ^ k)⁻¹ := fun L hL ↦ by
      obtain ⟨hLm, hdeg⟩ := (mem_monicPolysOfNatDegree k).mp hL
      rw [hLm.polyNorm, hdeg, Nat.cast_pow]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  simp_rw [hslice, Finset.sum_const, Finset.card_range, nsmul_one, Nat.cast_add, Nat.cast_one]

end MonicStrata

section IrredDivisorsAndMoebiusField

variable {Fq : Type*} [Field Fq]

theorem monicAssociate_spec {f : Fq[X]} (hf : f ≠ 0) :
    (C f.leadingCoeff⁻¹ * f).Monic ∧ Associated f (C f.leadingCoeff⁻¹ * f) := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  refine ⟨?_, (associated_unit_mul_left f _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map C)).symm⟩
  rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]

theorem isCoprime_of_dvd_of_dvd {f g a b : Fq[X]} (hfg : IsCoprime f g)
    (ha : a ∣ f) (hb : b ∣ g) : IsCoprime a b := by
  obtain ⟨u, v, huv⟩ := hfg; obtain ⟨f', rfl⟩ := ha; obtain ⟨g', rfl⟩ := hb
  exact ⟨u * f', v * g', by linear_combination huv⟩

theorem monic_of_mul_monic_left {a b : Fq[X]} (ha : a.Monic) (hab : (a * b).Monic) :
    b.Monic := by
  rw [Monic.def] at ha hab ⊢
  have hlc := leadingCoeff_mul a b; rwa [hab, ha, one_mul, eq_comm] at hlc

theorem monic_eq_one_of_isUnit {u : Fq[X]} (hu_m : u.Monic) (hu : IsUnit u) : u = 1 := by
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
  rw [hc] at hu_m ⊢; rw [Monic.def, leadingCoeff_C] at hu_m; rw [hu_m, C_1]

private theorem associated_pow {a b : Fq[X]} (h : Associated a b) (k : ℕ) :
    Associated (a ^ k) (b ^ k) := by
  obtain ⟨u, rfl⟩ := h; exact ⟨u ^ k, by rw [Units.val_pow_eq_pow_val, ← mul_pow]⟩

/-- Finite set of monic irreducible divisors of `f : Fq[X]` (`∅` at `f = 0`). -/
noncomputable def monicIrredDivisors (f : Fq[X]) : Finset Fq[X] := by
  classical exact (Polynomial.monicDivisors f).filter Irreducible

/-- Definitional unfolding of `monicIrredDivisors`. -/
theorem monicIrredDivisors_def (f : Fq[X]) [DecidablePred (Irreducible : Fq[X] → Prop)] :
    monicIrredDivisors f = (Polynomial.monicDivisors f).filter Irreducible := by
  ext P; simp [monicIrredDivisors]

@[simp, grind =]
theorem monicIrredDivisors_zero : monicIrredDivisors (0 : Fq[X]) = ∅ := by
  classical simp [monicIrredDivisors_def]

@[simp, grind =]
theorem mem_monicIrredDivisors_iff {f P : Fq[X]} :
    P ∈ monicIrredDivisors f ↔ f ≠ 0 ∧ P.Monic ∧ Irreducible P ∧ P ∣ f := by
  classical rw [monicIrredDivisors_def, Finset.mem_filter, mem_monicDivisors_iff]; tauto

theorem mem_monicIrredDivisors {f P : Fq[X]} (hf : f ≠ 0) :
    P ∈ monicIrredDivisors f ↔ P.Monic ∧ Irreducible P ∧ P ∣ f := by
  rw [mem_monicIrredDivisors_iff, and_iff_right hf]

@[simp, grind =]
theorem monicIrredDivisors_one : monicIrredDivisors (1 : Fq[X]) = ∅ := by
  ext P; simp only [mem_monicIrredDivisors one_ne_zero, Finset.notMem_empty, iff_false]
  exact fun ⟨_, hPi, hdvd⟩ ↦ hPi.not_isUnit (isUnit_of_dvd_one hdvd)

theorem monicIrredDivisors_associated {f g : Fq[X]} (h : Associated f g) :
    monicIrredDivisors f = monicIrredDivisors g := by
  ext P; simp only [mem_monicIrredDivisors_iff, h.dvd_iff_dvd_right]
  exact and_congr_left fun _ ↦ not_congr h.eq_zero_iff

theorem monicIrredDivisors_of_isUnit {u : Fq[X]} (hu : IsUnit u) : monicIrredDivisors u = ∅ :=
  (monicIrredDivisors_associated (associated_one_iff_isUnit.mpr hu)).trans monicIrredDivisors_one

theorem monicIrredDivisors_C_mul {c : Fq} (hc : c ≠ 0) (f : Fq[X]) :
    monicIrredDivisors (C c * f) = monicIrredDivisors f :=
  monicIrredDivisors_associated (associated_unit_mul_left f _ ((IsUnit.mk0 c hc).map C))

theorem disjoint_monicIrredDivisors_of_isCoprime {f g : Fq[X]} (hfg : IsCoprime f g) :
    Disjoint (monicIrredDivisors f) (monicIrredDivisors g) :=
  Finset.disjoint_left.mpr fun _ hPf hPg ↦ by
    obtain ⟨_, _, hPi, hdvdf⟩ := mem_monicIrredDivisors_iff.mp hPf
    obtain ⟨_, _, _, hdvdg⟩ := mem_monicIrredDivisors_iff.mp hPg
    exact hPi.not_isUnit (isCoprime_self.mp (isCoprime_of_dvd_of_dvd hfg hdvdf hdvdg))

theorem monicIrredDivisors_mul [DecidableEq Fq[X]] {f g : Fq[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    monicIrredDivisors (f * g) = monicIrredDivisors f ∪ monicIrredDivisors g := by
  ext P; simp only [mem_monicIrredDivisors (mul_ne_zero hf hg), Finset.mem_union,
    mem_monicIrredDivisors hf, mem_monicIrredDivisors hg]
  refine ⟨fun ⟨hPm, hPi, hdvd⟩ ↦ (hPi.prime.dvd_or_dvd hdvd).elim
    (fun h1 ↦ Or.inl ⟨hPm, hPi, h1⟩) (fun h2 ↦ Or.inr ⟨hPm, hPi, h2⟩), ?_⟩
  rintro (⟨hPm, hPi, h1⟩ | ⟨hPm, hPi, h2⟩)
  · exact ⟨hPm, hPi, dvd_mul_of_dvd_left h1 g⟩
  · exact ⟨hPm, hPi, dvd_mul_of_dvd_right h2 f⟩

theorem monicIrredDivisors_monic_irreducible_pow {P : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P)
    {k : ℕ} (hk : 1 ≤ k) : monicIrredDivisors (P ^ k) = {P} := by
  ext Q; rw [mem_monicIrredDivisors (pow_ne_zero k hPm.ne_zero), Finset.mem_singleton]
  refine ⟨fun ⟨hQm, hQi, hdvd⟩ ↦ Polynomial.eq_of_monic_of_associated hQm hPm
    (hQi.associated_of_dvd hPi (hQi.prime.dvd_of_dvd_pow hdvd)), ?_⟩
  rintro rfl; exact ⟨hPm, hPi, dvd_pow_self Q (by omega)⟩

/-- Number $\omega(f)$ of distinct monic irreducible factors of `f : Fq[X]` (`0` at `f = 0`). -/
noncomputable def polyOmega (f : Fq[X]) : ℕ := (monicIrredDivisors f).card

/-- Definitional unfolding of `polyOmega`. -/
theorem polyOmega_def (f : Fq[X]) : polyOmega f = (monicIrredDivisors f).card := rfl

@[simp, grind =] theorem polyOmega_zero : polyOmega (0 : Fq[X]) = 0 := by simp [polyOmega_def]
@[simp, grind =] theorem polyOmega_one : polyOmega (1 : Fq[X]) = 0 := by simp [polyOmega_def]

theorem polyOmega_associated {f g : Fq[X]} (h : Associated f g) : polyOmega f = polyOmega g := by
  rw [polyOmega_def, polyOmega_def, monicIrredDivisors_associated h]

theorem polyOmega_of_isUnit {u : Fq[X]} (hu : IsUnit u) : polyOmega u = 0 := by
  rw [polyOmega_def, monicIrredDivisors_of_isUnit hu, Finset.card_empty]

theorem polyOmega_C_mul {c : Fq} (hc : c ≠ 0) (f : Fq[X]) :
    polyOmega (C c * f) = polyOmega f := by
  rw [polyOmega_def, polyOmega_def, monicIrredDivisors_C_mul hc]

theorem polyOmega_mul_of_isCoprime {f g : Fq[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : IsCoprime f g) :
    polyOmega (f * g) = polyOmega f + polyOmega g := by
  classical
  rw [polyOmega_def, polyOmega_def, polyOmega_def, monicIrredDivisors_mul hf hg,
    Finset.card_union_of_disjoint (disjoint_monicIrredDivisors_of_isCoprime hfg)]

theorem polyOmega_prime_pow {P : Fq[X]} (hP : Irreducible P) {k : ℕ} (hk : 1 ≤ k) :
    polyOmega (P ^ k) = 1 := by
  obtain ⟨hP₀m, hassoc⟩ := monicAssociate_spec hP.ne_zero
  rw [polyOmega_associated (associated_pow hassoc k), polyOmega_def,
    monicIrredDivisors_monic_irreducible_pow hP₀m (hassoc.irreducible_iff.mp hP) hk,
    Finset.card_singleton]

theorem polyOmega_of_irreducible {P : Fq[X]} (hP : Irreducible P) : polyOmega P = 1 := by
  simpa using polyOmega_prime_pow hP le_rfl

/-- Polynomial Möbius function $\mu(f)$: `(-1) ^ polyOmega f` when `f` is nonzero and squarefree,
and `0` otherwise. -/
noncomputable def polyMoebius (f : Fq[X]) : ℤ := by
  classical exact if f ≠ 0 ∧ Squarefree f then (-1 : ℤ) ^ polyOmega f else 0

/-- Definitional unfolding of `polyMoebius`. -/
theorem polyMoebius_def (f : Fq[X]) [Decidable (f ≠ 0 ∧ Squarefree f)] :
    polyMoebius f = if f ≠ 0 ∧ Squarefree f then (-1 : ℤ) ^ polyOmega f else 0 := by
  unfold polyMoebius; split_ifs <;> rfl

@[simp, grind =] theorem polyMoebius_zero : polyMoebius (0 : Fq[X]) = 0 := by
  classical simp [polyMoebius_def]
@[simp, grind =] theorem polyMoebius_one : polyMoebius (1 : Fq[X]) = 1 := by
  classical simp [polyMoebius_def]

theorem polyMoebius_associated {f g : Fq[X]} (h : Associated f g) :
    polyMoebius f = polyMoebius g := by
  classical
  have hiff : (f ≠ 0 ∧ Squarefree f) ↔ (g ≠ 0 ∧ Squarefree g) :=
    and_congr (not_congr h.eq_zero_iff) h.squarefree_iff
  rw [polyMoebius_def, polyMoebius_def, polyOmega_associated h]
  by_cases hf : f ≠ 0 ∧ Squarefree f
  · rw [ite_eq_left hf, ite_eq_left (hiff.mp hf)]
  · rw [ite_eq_right hf, ite_eq_right (mt hiff.mpr hf)]

theorem polyMoebius_of_isUnit {u : Fq[X]} (hu : IsUnit u) : polyMoebius u = 1 :=
  (polyMoebius_associated (associated_one_iff_isUnit.mpr hu)).trans polyMoebius_one

theorem polyMoebius_C_mul {c : Fq} (hc : c ≠ 0) (f : Fq[X]) :
    polyMoebius (C c * f) = polyMoebius f :=
  polyMoebius_associated (associated_unit_mul_left f _ ((IsUnit.mk0 c hc).map C))

/-- Multiplicativity of `polyMoebius` on coprime polynomials. -/
theorem polyMoebius_mul_of_isCoprime {f g : Fq[X]} (hfg : IsCoprime f g) :
    polyMoebius (f * g) = polyMoebius f * polyMoebius g := by
  classical
  by_cases hf0 : f = 0; · simp [hf0]
  by_cases hg0 : g = 0; · simp [hg0]
  have hrel : IsRelPrime f g := isRelPrime_iff_isCoprime.mpr hfg
  by_cases hsf : Squarefree f
  · by_cases hsg : Squarefree g
    · rw [polyMoebius_def, polyMoebius_def, polyMoebius_def,
        ite_eq_left ⟨mul_ne_zero hf0 hg0, squarefree_mul_iff.mpr ⟨hrel, hsf, hsg⟩⟩,
        ite_eq_left ⟨hf0, hsf⟩, ite_eq_left ⟨hg0, hsg⟩,
        polyOmega_mul_of_isCoprime hf0 hg0 hfg, pow_add]
    · rw [polyMoebius_def (f * g), ite_eq_right (fun h ↦ hsg (squarefree_mul_iff.mp h.2).2.2),
        polyMoebius_def g, ite_eq_right (fun h ↦ hsg h.2), mul_zero]
  · rw [polyMoebius_def (f * g), ite_eq_right (fun h ↦ hsf (squarefree_mul_iff.mp h.2).2.1),
      polyMoebius_def f, ite_eq_right (fun h ↦ hsf h.2), zero_mul]

theorem polyMoebius_of_irreducible {P : Fq[X]} (hP : Irreducible P) : polyMoebius P = -1 := by
  classical
  rw [polyMoebius_def, ite_eq_left ⟨hP.ne_zero, hP.squarefree⟩, polyOmega_of_irreducible hP,
    pow_one]

theorem polyMoebius_pow_of_irreducible {P : Fq[X]} (hP : Irreducible P) (k : ℕ) :
    polyMoebius (P ^ k) = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  rcases k with _ | _ | m
  · simp
  · simpa using polyMoebius_of_irreducible hP
  · classical
    rw [polyMoebius_def, ite_eq_right fun h ↦ hP.not_isUnit (h.2 P ⟨P ^ m, by ring⟩)]; simp

private theorem val_prod_eq_prod (S : Finset Fq[X]) : S.val.prod = ∏ P ∈ S, P := by
  classical
  induction S using Finset.induction with
  | empty => rfl
  | insert a T haT ih =>
    rw [Finset.prod_insert haT, Finset.insert_val_of_notMem haT, Multiset.prod_cons, ih]

private theorem prod_powerset_monicIrredDivisors_injOn {R : Fq[X]} :
    Set.InjOn (fun S : Finset Fq[X] ↦ ∏ P ∈ S, P) ↑(monicIrredDivisors R).powerset := by
  classical
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  have hm₁ : ∀ P ∈ S₁.val, P.Monic := fun P hP ↦ (mem_monicIrredDivisors_iff.mp (hS₁ hP)).2.1
  have hi₁ : ∀ P ∈ S₁.val, Irreducible P :=
    fun P hP ↦ (mem_monicIrredDivisors_iff.mp (hS₁ hP)).2.2.1
  have hm₂ : ∀ P ∈ S₂.val, P.Monic := fun P hP ↦ (mem_monicIrredDivisors_iff.mp (hS₂ hP)).2.1
  have hi₂ : ∀ P ∈ S₂.val, Irreducible P :=
    fun P hP ↦ (mem_monicIrredDivisors_iff.mp (hS₂ hP)).2.2.1
  have hnf₁ := (Polynomial.monic_squarefree_normalizedFactors_prod hm₁ hi₁ S₁.nodup).2.2
  have hnf₂ := (Polynomial.monic_squarefree_normalizedFactors_prod hm₂ hi₂ S₂.nodup).2.2
  have hval : S₁.val.prod = S₂.val.prod := by rw [val_prod_eq_prod, val_prod_eq_prod]; exact heq
  exact Finset.val_inj.mp (hnf₁.symm.trans (hval ▸ hnf₂))

private theorem image_prod_powerset_monicIrredDivisors [DecidableEq Fq[X]]
    [DecidablePred (Squarefree : Fq[X] → Prop)] {R : Fq[X]} (hR : R ≠ 0) :
    (monicIrredDivisors R).powerset.image (fun S ↦ ∏ P ∈ S, P) =
      (Polynomial.monicDivisors R).filter Squarefree := by
  classical
  ext E; rw [Finset.mem_image, Finset.mem_filter, mem_monicDivisors_of_ne_zero hR]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    have hSR := Finset.mem_powerset.mp hS
    have hm : ∀ P ∈ S.val, P.Monic := fun P hP ↦ (mem_monicIrredDivisors hR |>.mp (hSR hP)).1
    have hi : ∀ P ∈ S.val, Irreducible P :=
      fun P hP ↦ (mem_monicIrredDivisors hR |>.mp (hSR hP)).2.1
    have hms := Polynomial.monic_squarefree_normalizedFactors_prod hm hi S.nodup
    have hdvd : ∀ U : Finset Fq[X], U ⊆ monicIrredDivisors R → (∏ P ∈ U, P) ∣ R := by
      intro U; induction U using Finset.induction with
      | empty => intro _; simp
      | insert P T hPT ih =>
        intro hUT
        have hPR := hUT (Finset.mem_insert_self P T)
        have hTR : T ⊆ monicIrredDivisors R := fun Q hQ ↦ hUT (Finset.mem_insert_of_mem hQ)
        rw [Finset.prod_insert hPT]
        have hcop : IsCoprime P (∏ Q ∈ T, Q) := IsCoprime.prod_right fun Q hQ ↦ by
          obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredDivisors hR).mp hPR
          obtain ⟨hQm, hQi, _⟩ := (mem_monicIrredDivisors hR).mp (hTR hQ)
          refine (Irreducible.coprime_iff_not_dvd hPi).mpr fun hdvd ↦ hPT ?_
          exact Polynomial.eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hdvd) ▸ hQ
        exact hcop.mul_dvd ((mem_monicIrredDivisors hR).mp hPR).2.2 (ih hTR)
    exact ⟨⟨val_prod_eq_prod S ▸ hms.1, hdvd S hSR⟩, val_prod_eq_prod S ▸ hms.2.1⟩
  · rintro ⟨⟨hEm, hdvd⟩, hEsq⟩
    refine ⟨monicIrredDivisors E, Finset.mem_powerset.mpr fun P hP ↦ ?_, ?_⟩
    · obtain ⟨hPm, hPi, hPE⟩ := (mem_monicIrredDivisors hEm.ne_zero).mp hP
      exact (mem_monicIrredDivisors hR).mpr ⟨hPm, hPi, hPE.trans hdvd⟩
    · have _ : Finite E.Factors := Factors.finite hEm.ne_zero
      let _ : Fintype E.Factors := Fintype.ofFinite E.Factors
      have hprod_eq : ∏ P ∈ monicIrredDivisors E, P = ∏ p : E.Factors, (p : Fq[X]) := by
        symm
        refine Finset.prod_bij (fun (p : E.Factors) _ ↦ (p : Fq[X])) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · exact fun p _ ↦ (mem_monicIrredDivisors hEm.ne_zero).mpr ⟨p.monic, p.irreducible, p.dvd⟩
        · exact fun _ _ _ _ h ↦ Subtype.ext h
        · intro P hP; obtain ⟨hPm, hPi, hPE⟩ := (mem_monicIrredDivisors hEm.ne_zero).mp hP
          exact ⟨⟨P, hPi, hPm, hPE⟩, Finset.mem_univ _, rfl⟩
      rw [hprod_eq]
      exact Polynomial.eq_of_monic_of_associated
        (monic_prod_of_monic _ _ fun p _ ↦ p.monic) hEm (Factors.associated_prod hEsq)

private theorem polyMoebius_prod_of_subset_monicIrredDivisors {R : Fq[X]}
    {S : Finset Fq[X]} (hS : S ⊆ monicIrredDivisors R) :
    polyMoebius (∏ P ∈ S, P) = (-1 : ℤ) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert P T hPT ih =>
    have hPR := hS (Finset.mem_insert_self P T)
    have hTR : T ⊆ monicIrredDivisors R := fun Q hQ ↦ hS (Finset.mem_insert_of_mem hQ)
    obtain ⟨hR0, hPm, hPi, _⟩ := mem_monicIrredDivisors_iff.mp hPR
    have hcop : IsCoprime P (∏ Q ∈ T, Q) := IsCoprime.prod_right fun Q hQ ↦ by
      obtain ⟨hQm, hQi, _⟩ := (mem_monicIrredDivisors hR0).mp (hTR hQ)
      refine (Irreducible.coprime_iff_not_dvd hPi).mpr fun hdvd ↦ hPT ?_
      exact Polynomial.eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hdvd) ▸ hQ
    rw [Finset.prod_insert hPT, polyMoebius_mul_of_isCoprime hcop, polyMoebius_of_irreducible hPi,
      ih hTR, Finset.card_insert_of_notMem hPT, pow_succ']

/-- **Möbius divisor-sum identity**: for monic `R : Fq[X]`,
`∑ E ∈ Polynomial.monicDivisors R, polyMoebius E = if R = 1 then 1 else 0`. -/
theorem sum_monicDivisors_polyMoebius {R : Fq[X]} (hR : R.Monic) [Decidable (R = 1)] :
    ∑ E ∈ Polynomial.monicDivisors R, polyMoebius E = if R = 1 then 1 else 0 := by
  classical
  have hfilt : ∑ E ∈ Polynomial.monicDivisors R, polyMoebius E =
      ∑ E ∈ (Polynomial.monicDivisors R).filter Squarefree, polyMoebius E := by
    rw [Finset.sum_filter_of_ne]; intro E _ hne; rw [polyMoebius_def] at hne
    by_contra hnsq; exact hne (ite_eq_right fun h ↦ hnsq h.2)
  rw [hfilt, ← image_prod_powerset_monicIrredDivisors hR.ne_zero,
    Finset.sum_image prod_powerset_monicIrredDivisors_injOn]
  have hcongr : ∀ S ∈ (monicIrredDivisors R).powerset,
      polyMoebius (∏ P ∈ S, P) = ∏ P ∈ S, (-1 : ℤ) := fun S hS ↦ by
    rw [Finset.prod_const,
      polyMoebius_prod_of_subset_monicIrredDivisors (Finset.mem_powerset.mp hS)]
  rw [Finset.sum_congr rfl hcongr, ← Finset.prod_add_one]
  simp only [neg_add_cancel, Finset.prod_const]
  by_cases hR1 : R = 1
  · subst hR1; simp
  · obtain ⟨P, hPm, hPi, hdvd⟩ :=
      R.exists_monic_irreducible_factor fun hu ↦ hR1 (monic_eq_one_of_isUnit hR hu)
    rw [ite_eq_right hR1, zero_pow (Finset.card_ne_zero.mpr
      ⟨P, (mem_monicIrredDivisors hR.ne_zero).mpr ⟨hPm, hPi, hdvd⟩⟩)]

/-- Sum of `|polyMoebius E|` over monic divisors `E` of monic `R` equals `2 ^ polyOmega R`. -/
theorem sum_monicDivisors_abs_polyMoebius {R : Fq[X]} (hR : R.Monic) :
    ∑ E ∈ Polynomial.monicDivisors R, |polyMoebius E| = (2 : ℤ) ^ polyOmega R := by
  classical
  have hfilt : ∑ E ∈ Polynomial.monicDivisors R, |polyMoebius E| =
      ∑ E ∈ (Polynomial.monicDivisors R).filter Squarefree, |polyMoebius E| := by
    rw [Finset.sum_filter_of_ne]; intro E _ hne; rw [abs_ne_zero, polyMoebius_def] at hne
    by_contra hnsq; exact hne (ite_eq_right fun h ↦ hnsq h.2)
  rw [hfilt, ← image_prod_powerset_monicIrredDivisors hR.ne_zero,
    Finset.sum_image prod_powerset_monicIrredDivisors_injOn]
  have hcongr : ∀ S ∈ (monicIrredDivisors R).powerset, |polyMoebius (∏ P ∈ S, P)| = 1 :=
    fun S hS ↦ by
      rw [polyMoebius_prod_of_subset_monicIrredDivisors (Finset.mem_powerset.mp hS), abs_pow,
        abs_neg, abs_one, one_pow]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powerset, nsmul_one,
    Nat.cast_pow, Nat.cast_ofNat, polyOmega_def]

/-- Natural-number form of `sum_monicDivisors_abs_polyMoebius`. -/
theorem sum_monicDivisors_abs_polyMoebius_nat {R : Fq[X]} (hR : R.Monic) :
    ∑ E ∈ Polynomial.monicDivisors R, (polyMoebius E).natAbs = 2 ^ polyOmega R := by
  have hcast : ∑ E ∈ Polynomial.monicDivisors R, ((polyMoebius E).natAbs : ℤ) =
      ((2 ^ polyOmega R : ℕ) : ℤ) := by
    simpa [Int.natCast_natAbs] using sum_monicDivisors_abs_polyMoebius hR
  exact_mod_cast hcast

/-- Real-valued form of `sum_monicDivisors_abs_polyMoebius`. -/
theorem sum_monicDivisors_abs_polyMoebius_real {R : Fq[X]} (hR : R.Monic) :
    ∑ E ∈ Polynomial.monicDivisors R, |(polyMoebius E : ℝ)| = (2 : ℝ) ^ polyOmega R := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_monicDivisors_abs_polyMoebius hR)
  push_cast at h; simpa only [Int.cast_abs] using h

private theorem sum_powerset_sum_mul_prod {α A : Type*} [DecidableEq α] [CommRing A]
    (I : Finset α) (d u : α → A) :
    ∑ S ∈ I.powerset, ∑ P ∈ S, d P * ∏ Q ∈ S, u Q =
      ∑ P ∈ I, d P * u P * ∏ Q ∈ I.erase P, (u Q + 1) := by
  induction I using Finset.induction with
  | empty => simp
  | insert a J haJ ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · simp_rw [Finset.sum_insert haJ]
      have hterm : ∀ T ∈ J.powerset,
          ∑ P ∈ insert a T, d P * ∏ Q ∈ insert a T, u Q =
            d a * u a * (∏ Q ∈ T, u Q) + u a * ∑ P ∈ T, d P * ∏ Q ∈ T, u Q := fun T hT ↦ by
        have haT : a ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) haJ
        rw [Finset.sum_insert haT, Finset.prod_insert haT]
        have hinner : ∑ x ∈ T, d x * (u a * ∏ Q ∈ T, u Q) =
            u a * ∑ x ∈ T, d x * ∏ Q ∈ T, u Q := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hinner]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.prod_add_one, ih, Finset.erase_insert haJ]
      have hrhs : ∑ x ∈ J, d x * u x * ∏ Q ∈ (insert a J).erase x, (u Q + 1) =
          (u a + 1) * ∑ x ∈ J, d x * u x * ∏ Q ∈ J.erase x, (u Q + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ haJ (h ▸ hx)
        rw [Finset.erase_insert_of_ne hxa.symm,
          Finset.prod_insert fun h ↦ haJ (Finset.mem_of_mem_erase h)]
        ring
      rw [hrhs]; ring
    · exact Finset.insert_erase_invOn.2.injOn.mono fun T hT ↦
        Finset.notMem_mono (Finset.mem_powerset.mp hT) haJ
    · rw [Finset.disjoint_left]; rintro S hS himg
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp himg
      exact haJ (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

/-- Complex Euler product formula for Möbius divisor sums: for monic `R : Fq[X]` and all `s : ℂ`,
`∑ E ∈ monicDivisors R, μ(E) / |E|^s = ∏ P ∈ monicIrredDivisors R, (1 - 1 / |P|^s)`. -/
theorem sum_monicDivisors_polyMoebius_div_cpow {R : Fq[X]} (hR : R.Monic) (s : ℂ) :
    ∑ E ∈ Polynomial.monicDivisors R, (polyMoebius E : ℂ) / (Polynomial.polyNorm E : ℂ) ^ s =
      ∏ P ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm P : ℂ) ^ s) := by
  classical
  have hfilt :
      ∑ E ∈ Polynomial.monicDivisors R, (polyMoebius E : ℂ) / (Polynomial.polyNorm E : ℂ) ^ s =
      ∑ E ∈ (Polynomial.monicDivisors R).filter Squarefree,
        (polyMoebius E : ℂ) / (Polynomial.polyNorm E : ℂ) ^ s := by
    rw [Finset.sum_filter_of_ne]; intro E _ hne; by_contra hnsq; apply hne
    rw [polyMoebius_def, ite_eq_right (fun h ↦ hnsq h.2), Int.cast_zero, zero_div]
  rw [hfilt, ← image_prod_powerset_monicIrredDivisors hR.ne_zero,
    Finset.sum_image prod_powerset_monicIrredDivisors_injOn]
  have hcongr : ∀ S ∈ (monicIrredDivisors R).powerset,
      (polyMoebius (∏ P ∈ S, P) : ℂ) / (Polynomial.polyNorm (∏ P ∈ S, P) : ℂ) ^ s =
        ∏ P ∈ S, (-(1 / (Polynomial.polyNorm P : ℂ) ^ s)) := fun S hS ↦ by
    rw [polyMoebius_prod_of_subset_monicIrredDivisors (Finset.mem_powerset.mp hS), Int.cast_pow,
      Int.cast_neg, Int.cast_one, Finset.prod_neg]
    have hnorm : ∀ T : Finset Fq[X],
        ((Polynomial.polyNorm (∏ P ∈ T, P) : ℂ) ^ s) =
          ∏ P ∈ T, (Polynomial.polyNorm P : ℂ) ^ s := fun T ↦ by
      induction T using Finset.induction with
      | empty => simp
      | insert Q U hQU ih =>
        rw [Finset.prod_insert hQU, Finset.prod_insert hQU, Polynomial.polyNorm_mul,
          Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]
    rw [hnorm, Finset.prod_div_distrib, Finset.prod_const_one, div_eq_mul_inv, div_eq_mul_inv,
      one_mul]
  rw [Finset.sum_congr rfl hcongr]
  have hprod : ∏ P ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm P : ℂ) ^ s) =
      ∏ P ∈ monicIrredDivisors R, (-(1 / (Polynomial.polyNorm P : ℂ) ^ s) + 1) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hprod, Finset.prod_add_one]

end IrredDivisorsAndMoebiusField

section IrredDivisorsAndMoebiusFinite

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Euler product formula for $\phi(R) / |R|$ over a finite field: for monic `R : Fq[X]`,
`(polyTotient R : ℝ) / (polyNorm R : ℝ) = ∏ P ∈ monicIrredDivisors R, (1 - 1 / polyNorm P)`. -/
theorem polyTotient_div_polyNorm_eq_prod {R : Fq[X]} (hR : R.Monic) :
    (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) =
      ∏ P ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm P : ℝ)) := by
  classical
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P := fun q : Fq[X] ↦ q ≠ 0 →
      (Polynomial.polyTotient q : ℝ) / (Polynomial.polyNorm q : ℝ) =
        ∏ P ∈ monicIrredDivisors q, (1 - 1 / (Polynomial.polyNorm P : ℝ))) R
    (fun h0 ↦ (h0 rfl).elim) ?_ ?_ ?_ hR.ne_zero
  · intro u hu _
    have hassoc : Associated u 1 := associated_one_iff_isUnit.mpr hu
    rw [Polynomial.polyTotient_associated hassoc, Polynomial.polyNorm_associated hassoc,
      monicIrredDivisors_of_isUnit hu]; simp
  · intro P k hPp _
    rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
    have hPi : Irreducible P := hPp.irreducible
    obtain ⟨hP₀m, hassoc⟩ := monicAssociate_spec hPi.ne_zero
    rw [monicIrredDivisors_associated (associated_pow hassoc k),
      monicIrredDivisors_monic_irreducible_pow hP₀m (hassoc.irreducible_iff.mp hPi) hk,
      Finset.prod_singleton, ← Polynomial.polyNorm_associated hassoc,
      Polynomial.polyTotient_prime_pow hPi hk, Polynomial.polyNorm_pow]
    have hP1 : 1 ≤ Polynomial.polyNorm P := Polynomial.one_le_polyNorm hPi.ne_zero
    rw [Nat.cast_sub (Nat.pow_le_pow_right hP1 (Nat.sub_le k 1)), Nat.cast_pow, Nat.cast_pow]
    have hP0 : (Polynomial.polyNorm P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hPk : (Polynomial.polyNorm P : ℝ) ^ k =
        (Polynomial.polyNorm P : ℝ) ^ (k - 1) * (Polynomial.polyNorm P : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hPk]; field_simp [hP0, pow_ne_zero (k - 1) hP0]
  · intro a b hrel ha hb hab0
    have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
    have ha0 := left_ne_zero_of_mul hab0; have hb0 := right_ne_zero_of_mul hab0
    rw [Polynomial.polyTotient_mul_of_isCoprime hcop, Polynomial.polyNorm_mul,
      monicIrredDivisors_mul ha0 hb0,
      Finset.prod_union (disjoint_monicIrredDivisors_of_isCoprime hcop),
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ha ha0, hb hb0]

/-- Real $s = 1$ specialization of `sum_monicDivisors_polyMoebius_div_cpow`: for monic `R : Fq[X]`,
`∑ E ∈ monicDivisors R, μ(E) / |E| = φ(R) / |R|`. -/
theorem sum_monicDivisors_polyMoebius_div_polyNorm {R : Fq[X]} (hR : R.Monic) :
    ∑ E ∈ Polynomial.monicDivisors R, (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) =
      (Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ) := by
  have h1 := sum_monicDivisors_polyMoebius_div_cpow hR 1
  simp only [Complex.cpow_one] at h1
  have hcast :
      ((∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℝ) / (Polynomial.polyNorm E : ℝ) : ℝ) : ℂ) =
      ((∏ P ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm P : ℝ)) : ℝ) : ℂ) := by
    push_cast; exact h1
  rw [Complex.ofReal_inj.mp hcast, polyTotient_div_polyNorm_eq_prod hR]

/-- Complex logarithmic-derivative identity for Möbius divisor sums: for monic `R : Fq[X]` and
`s : ℂ` such that `(polyNorm P : ℂ) ^ s ≠ 1` for every `P ∈ monicIrredDivisors R`,
`∑ E ∈ monicDivisors R, μ(E) * deg(E) / |E|^s` equals
`-(∏ P ∈ monicIrredDivisors R, (1 - 1 / |P|^s)) *`
`∑ P ∈ monicIrredDivisors R, deg(P) / (|P|^s - 1)`. -/
theorem sum_monicDivisors_polyMoebius_mul_natDegree_div_cpow {R : Fq[X]} (hR : R.Monic) {s : ℂ}
    (hs : ∀ P ∈ monicIrredDivisors R, (Polynomial.polyNorm P : ℂ) ^ s ≠ 1) :
    ∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℂ) * (E.natDegree : ℂ) / (Polynomial.polyNorm E : ℂ) ^ s =
      -(∏ P ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm P : ℂ) ^ s)) *
        ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℂ) / ((Polynomial.polyNorm P : ℂ) ^ s - 1) := by
  classical
  have hfilt :
      ∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℂ) * (E.natDegree : ℂ) / (Polynomial.polyNorm E : ℂ) ^ s =
      ∑ E ∈ (Polynomial.monicDivisors R).filter Squarefree,
        (polyMoebius E : ℂ) * (E.natDegree : ℂ) / (Polynomial.polyNorm E : ℂ) ^ s := by
    rw [Finset.sum_filter_of_ne]; intro E _ hne; by_contra hnsq; apply hne
    rw [polyMoebius_def, ite_eq_right (fun h ↦ hnsq h.2), Int.cast_zero, zero_mul, zero_div]
  rw [hfilt, ← image_prod_powerset_monicIrredDivisors hR.ne_zero,
    Finset.sum_image prod_powerset_monicIrredDivisors_injOn]
  let u : Fq[X] → ℂ := fun P ↦ -(1 / (Polynomial.polyNorm P : ℂ) ^ s)
  have hnorm_prod : ∀ T : Finset Fq[X],
      ((Polynomial.polyNorm (∏ P ∈ T, P) : ℂ) ^ s) =
        ∏ P ∈ T, (Polynomial.polyNorm P : ℂ) ^ s := fun T ↦ by
    induction T using Finset.induction with
    | empty => simp
    | insert Q U hQU ih =>
      rw [Finset.prod_insert hQU, Finset.prod_insert hQU, Polynomial.polyNorm_mul,
        Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]
  have hcongr : ∀ S ∈ (monicIrredDivisors R).powerset,
      (polyMoebius (∏ P ∈ S, P) : ℂ) * ((∏ P ∈ S, P).natDegree : ℂ) /
          (Polynomial.polyNorm (∏ P ∈ S, P) : ℂ) ^ s =
        ∑ P ∈ S, (P.natDegree : ℂ) * ∏ Q ∈ S, u Q := fun S hS ↦ by
    have hSR := Finset.mem_powerset.mp hS
    have hm : ∀ P ∈ S, P.Monic := fun P hP ↦ (mem_monicIrredDivisors hR.ne_zero |>.mp (hSR hP)).1
    have hdeg_prod : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S (fun P ↦ P) hm
    rw [hdeg_prod, Nat.cast_sum, polyMoebius_prod_of_subset_monicIrredDivisors hSR, Int.cast_pow,
      Int.cast_neg, Int.cast_one, hnorm_prod]
    have hu_prod : ∏ Q ∈ S, u Q = (-1 : ℂ) ^ S.card / ∏ Q ∈ S, (Polynomial.polyNorm Q : ℂ) ^ s := by
      dsimp only [u]
      rw [Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one, div_eq_mul_inv,
        div_eq_mul_inv, one_mul]
    rw [← Finset.sum_mul, hu_prod]; ring
  rw [Finset.sum_congr rfl hcongr,
    sum_powerset_sum_mul_prod (monicIrredDivisors R) (fun P ↦ (P.natDegree : ℂ)) u,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPs_pos : 0 < Polynomial.polyNorm P :=
    Polynomial.polyNorm_pos_iff.mpr ((mem_monicIrredDivisors hR.ne_zero).mp hP).1.ne_zero
  have hPs_ne0 : (Polynomial.polyNorm P : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hPs_pos.ne'))
  have hfactor : ∏ Q ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm Q : ℂ) ^ s) =
      (u P + 1) * ∏ Q ∈ (monicIrredDivisors R).erase P, (u Q + 1) := by
    rw [Finset.prod_congr rfl fun Q _ ↦ (by dsimp [u]; ring :
      1 - 1 / (Polynomial.polyNorm Q : ℂ) ^ s = u Q + 1), ← Finset.mul_prod_erase _ _ hP]
  rw [hfactor]; dsimp only [u]; field_simp [hPs_ne0, sub_ne_zero.mpr (hs P hP)]; ring

/-- Specialization of `sum_monicDivisors_polyMoebius_mul_natDegree_div_cpow` when `s.re ≠ 0`. -/
theorem sum_monicDivisors_polyMoebius_mul_natDegree_div_cpow_of_re_ne_zero {R : Fq[X]}
    (hR : R.Monic) {s : ℂ} (hs : s.re ≠ 0) :
    ∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℂ) * (E.natDegree : ℂ) / (Polynomial.polyNorm E : ℂ) ^ s =
      -(∏ P ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm P : ℂ) ^ s)) *
        ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℂ) / ((Polynomial.polyNorm P : ℂ) ^ s - 1) := by
  refine sum_monicDivisors_polyMoebius_mul_natDegree_div_cpow hR fun P hP heq ↦ ?_
  have hPi := ((mem_monicIrredDivisors hR.ne_zero).mp hP).2.1
  have hN2 := Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
  have hnorm : ‖(Polynomial.polyNorm P : ℂ) ^ s‖ = (Polynomial.polyNorm P : ℝ) ^ s.re := by
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (by omega))]
  rw [heq, norm_one] at hnorm
  have hgt1 : (1 : ℝ) < (Polynomial.polyNorm P : ℝ) := by exact_mod_cast (by omega : 1 < _)
  rcases lt_trichotomy s.re 0 with hlt | hzero | hgt
  · linarith [Real.rpow_lt_one_of_one_lt_of_neg hgt1 hlt]
  · exact hs hzero
  · linarith [Real.one_lt_rpow hgt1 hgt]

/-- Real $s = 1$ specialization of `sum_monicDivisors_polyMoebius_mul_natDegree_div_cpow`:
`∑ E ∈ monicDivisors R, μ(E) * deg(E) / |E|` equals
`-(φ(R) / |R|) * ∑ P ∈ monicIrredDivisors R, deg(P) / (|P| - 1)`. -/
theorem sum_monicDivisors_polyMoebius_mul_natDegree_div_polyNorm {R : Fq[X]} (hR : R.Monic) :
    ∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℝ) * (E.natDegree : ℝ) / (Polynomial.polyNorm E : ℝ) =
      -((Polynomial.polyTotient R : ℝ) / (Polynomial.polyNorm R : ℝ)) *
        ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) := by
  have h1 := sum_monicDivisors_polyMoebius_mul_natDegree_div_cpow_of_re_ne_zero hR
    (s := 1) (by simp)
  simp only [Complex.cpow_one] at h1
  have hcast :
      ((∑ E ∈ Polynomial.monicDivisors R,
        (polyMoebius E : ℝ) * (E.natDegree : ℝ) / (Polynomial.polyNorm E : ℝ) : ℝ) : ℂ) =
      ((-(∏ P ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm P : ℝ))) *
        ∑ P ∈ monicIrredDivisors R,
          (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) : ℝ) : ℂ) := by
    push_cast; exact h1
  rw [Complex.ofReal_inj.mp hcast, ← polyTotient_div_polyNorm_eq_prod hR]

end IrredDivisorsAndMoebiusFinite

/-! ### 2. Polynomial Ring Zeta Function `zetaPoly` -/

section ZetaPolyDef

/-- Rational formula for the zeta function of `Fq[X]`:
`zetaPoly Fq s = (1 - (Nat.card Fq : ℂ) ^ (1 - s))⁻¹`. -/
noncomputable def zetaPoly (Fq : Type*) (s : ℂ) : ℂ :=
  (1 - (Nat.card Fq : ℂ) ^ (1 - s))⁻¹

/-- Definitional unfolding of `zetaPoly`. -/
theorem zetaPoly_def (Fq : Type*) (s : ℂ) :
    zetaPoly Fq s = (1 - (Nat.card Fq : ℂ) ^ (1 - s))⁻¹ := rfl

end ZetaPolyDef

section ZetaPoly

variable (Fq : Type*) [Field Fq] [Finite Fq]

/-- Canonical equivalence partitioning monic polynomials in `Fq[X]` by degree. -/
noncomputable def monicSigmaEquiv :
    (Σ n : ℕ, Polynomial.monicPolysOfNatDegree Fq n) ≃ {f : Fq[X] // f.Monic} where
  toFun p := ⟨p.2.1, ((mem_monicPolysOfNatDegree p.1).mp p.2.2).1⟩
  invFun f := ⟨f.1.natDegree, ⟨f.1, (mem_monicPolysOfNatDegree f.1.natDegree).mpr ⟨f.2, rfl⟩⟩⟩
  left_inv p := by
    obtain ⟨n, ⟨_, hf⟩⟩ := p
    obtain ⟨_, rfl⟩ := (mem_monicPolysOfNatDegree n).mp hf
    rfl
  right_inv _ := rfl

omit [Finite Fq] in
private theorem polyNorm_cpow_eq_pow (f : Fq[X]) (hf : f ≠ 0) (s : ℂ) :
    (Polynomial.polyNorm f : ℂ) ^ s = ((Nat.card Fq : ℂ) ^ (-s))⁻¹ ^ f.natDegree := by
  rw [Polynomial.polyNorm_of_ne_zero hf, Complex.cpow_neg, inv_inv]
  induction f.natDegree with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]

private theorem norm_natCard_mul_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re) :
    ‖(Nat.card Fq : ℂ) * (Nat.card Fq : ℂ) ^ (-s)‖ < 1 := by
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  have hq0 : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (Nat.card Fq : ℂ) * (Nat.card Fq : ℂ) ^ (-s) = (Nat.card Fq : ℂ) ^ (1 - s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0, Complex.cpow_one]
  rw [heq, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (by omega)),
    Complex.sub_re, Complex.one_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < _)) (by linarith)

/-- Absolute summability of `(1 : ℂ) / (polyNorm f.1 : ℂ) ^ s` over monic polynomials for
`1 < s.re`. -/
theorem summable_norm_zetaPoly_term {s : ℂ} (hs : 1 < s.re) :
    Summable (fun f : {f : Fq[X] // f.Monic} ↦ ‖(1 : ℂ) / (Polynomial.polyNorm f.1 : ℂ) ^ s‖) := by
  rw [← (monicSigmaEquiv Fq).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  let r : ℝ := (Nat.card Fq : ℝ) * (Nat.card Fq : ℝ) ^ (-s.re)
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  have hr_eq : ∀ n : ℕ,
      (∑' c : Polynomial.monicPolysOfNatDegree Fq n,
        ‖(1 : ℂ) / (Polynomial.polyNorm ((monicSigmaEquiv Fq) ⟨n, c⟩).1 : ℂ) ^ s‖) = r ^ n := by
    intro n
    change (∑' c : Polynomial.monicPolysOfNatDegree Fq n,
      ‖(1 : ℂ) / (Polynomial.polyNorm c.1 : ℂ) ^ s‖) = r ^ n
    rw [tsum_fintype,
      Finset.sum_coe_sort (Polynomial.monicPolysOfNatDegree Fq n)
        (fun g ↦ ‖(1 : ℂ) / (Polynomial.polyNorm g : ℂ) ^ s‖)]
    have hcongr : ∀ g ∈ Polynomial.monicPolysOfNatDegree Fq n,
        ‖(1 : ℂ) / (Polynomial.polyNorm g : ℂ) ^ s‖ = ((Nat.card Fq : ℝ) ^ (-s.re)) ^ n :=
      fun g hg ↦ by
        obtain ⟨hgm, hdeg⟩ := (mem_monicPolysOfNatDegree n).mp hg
        rw [one_div, norm_inv, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos
            (Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hgm.ne_zero)),
          hgm.polyNorm, hdeg, Nat.cast_pow, Real.rpow_neg (Nat.cast_nonneg _), inv_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow, ← mul_pow]
  simp_rw [hr_eq]
  refine summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  have hr1 : r = (Nat.card Fq : ℝ) ^ (1 - s.re) := by
    dsimp only [r]; rw [sub_eq_add_neg, Real.rpow_add (Nat.cast_pos.mpr (by omega)), Real.rpow_one]
  rw [hr1]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < _)) (by linarith)

/-- Summability of the polynomial zeta Dirichlet series for `1 < s.re`. -/
theorem summable_zetaPoly_term {s : ℂ} (hs : 1 < s.re) :
    Summable (fun f : {f : Fq[X] // f.Monic} ↦ (1 : ℂ) / (Polynomial.polyNorm f.1 : ℂ) ^ s) :=
  (summable_norm_zetaPoly_term Fq hs).of_norm

/-- Dirichlet series evaluation of `zetaPoly Fq s` for `1 < s.re`. -/
theorem tsum_zetaPoly_term {s : ℂ} (hs : 1 < s.re) :
    (∑' f : {f : Fq[X] // f.Monic}, (1 : ℂ) / (Polynomial.polyNorm f.1 : ℂ) ^ s) =
      zetaPoly Fq s := by
  have hsum := summable_zetaPoly_term Fq hs
  rw [← (monicSigmaEquiv Fq).tsum_eq]
  have hsum_sig : Summable
      (fun p : Σ n : ℕ, Polynomial.monicPolysOfNatDegree Fq n ↦
        (1 : ℂ) / (Polynomial.polyNorm ((monicSigmaEquiv Fq) p).1 : ℂ) ^ s) :=
    (monicSigmaEquiv Fq).summable_iff.mpr hsum
  rw [hsum_sig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  let ξ : ℂ := (Nat.card Fq : ℂ) * (Nat.card Fq : ℂ) ^ (-s)
  have hslice (n : ℕ) :
      (∑' f : Polynomial.monicPolysOfNatDegree Fq n,
        (1 : ℂ) / (Polynomial.polyNorm ((monicSigmaEquiv Fq) ⟨n, f⟩).1 : ℂ) ^ s) = ξ ^ n := by
    change (∑' f : Polynomial.monicPolysOfNatDegree Fq n,
      (1 : ℂ) / (Polynomial.polyNorm f.1 : ℂ) ^ s) = ξ ^ n
    rw [tsum_fintype,
      Finset.sum_coe_sort (Polynomial.monicPolysOfNatDegree Fq n)
        (fun g ↦ (1 : ℂ) / (Polynomial.polyNorm g : ℂ) ^ s)]
    have hcongr : ∀ g ∈ Polynomial.monicPolysOfNatDegree Fq n,
        (1 : ℂ) / (Polynomial.polyNorm g : ℂ) ^ s = ((Nat.card Fq : ℂ) ^ (-s)) ^ n := fun g hg ↦ by
      obtain ⟨hgm, hdeg⟩ := (mem_monicPolysOfNatDegree n).mp hg
      rw [polyNorm_cpow_eq_pow Fq g hgm.ne_zero s, hdeg, one_div, inv_pow, inv_inv]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul,
      Nat.cast_pow, ← mul_pow]
  simp_rw [hslice]
  have hξ_norm : ‖ξ‖ < 1 := norm_natCard_mul_cpow_neg_lt_one Fq hs
  have hq0 : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hξ_eq : ξ = (Nat.card Fq : ℂ) ^ (1 - s) := by
    dsimp only [ξ]; rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0, Complex.cpow_one]
  rw [tsum_geometric_of_norm_lt_one hξ_norm, hξ_eq, zetaPoly_def]

private def factoredMonics (S : Finset Fq[X]) : Set {g : Fq[X] // g.Monic} :=
  {g | monicIrredDivisors g.1 ⊆ S}

omit [Finite Fq] in
private theorem factoredMonics_empty : factoredMonics Fq ∅ = {⟨1, monic_one⟩} := by
  ext ⟨g, hgm⟩
  simp only [factoredMonics, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
  refine ⟨fun hg_emp ↦ ?_, fun h ↦ h ▸ by simp⟩
  by_contra hg1
  obtain ⟨P, hPm, hPi, hdvd⟩ :=
    g.exists_monic_irreducible_factor fun hu ↦ hg1 (monic_eq_one_of_isUnit hgm hu)
  exact Finset.notMem_empty P (hg_emp ((mem_monicIrredDivisors hgm.ne_zero).mpr ⟨hPm, hPi, hdvd⟩))

omit [Finite Fq] in
private noncomputable def factoredMonicsInsertEquiv [DecidableEq Fq[X]]
    {P : Fq[X]} {U : Finset Fq[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPU : P ∉ U) :
    ℕ × factoredMonics Fq U ≃ factoredMonics Fq (insert P U) := by
  refine Equiv.ofBijective
    (fun ⟨k, ⟨⟨f, hfm⟩, hfU⟩⟩ ↦ ⟨⟨P ^ k * f, (hPm.pow k).mul hfm⟩, fun Q hQ ↦ by
      rw [monicIrredDivisors_mul (pow_ne_zero k hPm.ne_zero) hfm.ne_zero, Finset.mem_union] at hQ
      rcases hQ with hQP | hQf
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hQP
        · rw [monicIrredDivisors_monic_irreducible_pow hPm hPi hk, Finset.mem_singleton] at hQP
          exact Finset.mem_insert.mpr (Or.inl hQP)
      · exact Finset.mem_insert_of_mem (hfU hQf)⟩)
    ⟨?_, ?_⟩
  · rintro ⟨k₁, ⟨⟨f₁, hfm₁⟩, hf₁⟩⟩ ⟨k₂, ⟨⟨f₂, hfm₂⟩, hf₂⟩⟩ heq
    have hmul : P ^ k₁ * f₁ = P ^ k₂ * f₂ :=
      congrArg (fun z : factoredMonics Fq (insert P U) ↦ z.1.1) heq
    have hndvd : ∀ {g : Fq[X]}, g.Monic → monicIrredDivisors g ⊆ U → ¬ P ∣ g :=
      fun hgm hgU hdvd ↦ hPU (hgU ((mem_monicIrredDivisors hgm.ne_zero).mpr ⟨hPm, hPi, hdvd⟩))
    have hk_eq : k₁ = k₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have heq1 : P ^ k₁ * f₁ = P ^ k₁ * (P * (P ^ d * f₂)) := hmul.trans (by ring)
        exact hndvd hfm₁ hf₁ ⟨P ^ d * f₂, mul_left_cancel₀ (pow_ne_zero k₁ hPm.ne_zero) heq1⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        have heq2 : P ^ k₂ * f₂ = P ^ k₂ * (P * (P ^ d * f₁)) := hmul.symm.trans (by ring)
        exact hndvd hfm₂ hf₂ ⟨P ^ d * f₁, mul_left_cancel₀ (pow_ne_zero k₂ hPm.ne_zero) heq2⟩
    subst hk_eq; ext1; · rfl
    ext1; ext1; exact mul_left_cancel₀ (pow_ne_zero k₁ hPm.ne_zero) hmul
  · rintro ⟨⟨g, hgm⟩, hgTU⟩
    have hex : ∀ m : ℕ, ∀ h : Fq[X], h.Monic → h.natDegree = m →
        monicIrredDivisors h ⊆ insert P U →
        ∃ (k : ℕ) (f : Fq[X]) (hfm : f.Monic), monicIrredDivisors f ⊆ U ∧ h = P ^ k * f := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro h hhm hdeg hhTU
        by_cases hdvd : P ∣ h
        · obtain ⟨h', rfl⟩ := hdvd
          have hh'm : h'.Monic := monic_of_mul_monic_left hPm hhm
          have hm_lt : h'.natDegree < m := by
            rw [← hdeg, hPm.natDegree_mul hh'm]; have := hPi.natDegree_pos; omega
          have hh'TU : monicIrredDivisors h' ⊆ insert P U := fun Q hQ ↦ by
            obtain ⟨hQm, hQi, hQh'⟩ := (mem_monicIrredDivisors hh'm.ne_zero).mp hQ
            exact hhTU ((mem_monicIrredDivisors hhm.ne_zero).mpr
              ⟨hQm, hQi, dvd_mul_of_dvd_right hQh' P⟩)
          obtain ⟨k, f, hfm, hfU, rfl⟩ := ihm h'.natDegree hm_lt h' hh'm rfl hh'TU
          exact ⟨k + 1, f, hfm, hfU, by rw [pow_succ']; ring⟩
        · refine ⟨0, h, hhm, fun Q hQ ↦ ?_, by simp⟩
          rcases Finset.mem_insert.mp (hhTU hQ) with rfl | hQU
          · exact (hdvd ((mem_monicIrredDivisors hhm.ne_zero).mp hQ).2.2).elim
          · exact hQU
    obtain ⟨k, f, hfm, hfU, rfl⟩ := hex g.natDegree g hgm rfl hgTU
    exact ⟨⟨k, ⟨⟨f, hfm⟩, hfU⟩⟩, rfl⟩

private theorem prod_primes_geometric_eq_tsum_factored {s : ℂ} (hs : 1 < s.re) (S : Finset Fq[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (∏ P ∈ S, (1 - (1 : ℂ) / (Polynomial.polyNorm P : ℂ) ^ s)⁻¹) =
      ∑' f : factoredMonics Fq S, (1 : ℂ) / (Polynomial.polyNorm f.1.1 : ℂ) ^ s := by
  classical
  let w : Fq[X] → ℂ := fun g ↦ (1 : ℂ) / (Polynomial.polyNorm g : ℂ) ^ s
  have hw_mul : ∀ a b : Fq[X], w (a * b) = w a * w b := fun a b ↦ by
    dsimp only [w]
    rw [Polynomial.polyNorm_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
      one_div_mul_one_div]
  have hw_pow : ∀ (P : Fq[X]) (k : ℕ), w (P ^ k) = w P ^ k := fun P k ↦ by
    induction k with
    | zero => dsimp only [w]; simp
    | succ m ih => rw [pow_succ, hw_mul, ih, pow_succ]
  have hw_norm_lt : ∀ P : Fq[X], Irreducible P → ‖w P‖ < 1 := fun P hPi ↦ by
    have hN2 := Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
    dsimp only [w]
    rw [one_div, norm_inv, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (by omega)),
      ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < _)) (by linarith)
  have hsum_all := summable_norm_zetaPoly_term Fq hs
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, factoredMonics_empty,
      tsum_singleton (⟨1, monic_one⟩ : {g : Fq[X] // g.Monic})
        (fun g : {g : Fq[X] // g.Monic} ↦ (1 : ℂ) / (Polynomial.polyNorm g.1 : ℂ) ^ s)]; simp
  | insert P U hPU ih =>
    obtain ⟨hPm, hPi⟩ := hS P (Finset.mem_insert_self P U)
    let e := factoredMonicsInsertEquiv Fq hPm hPi hPU
    have hsumU : Summable (fun f : factoredMonics Fq U ↦ w f.1.1) := (hsum_all.subtype _).of_norm
    have hP_sum := summable_geometric_of_norm_lt_one (hw_norm_lt P hPi)
    have hprod_sum : Summable (fun p : ℕ × factoredMonics Fq U ↦ w P ^ p.1 * w p.2.1.1) := by
      have hcomp_eq : (fun p : ℕ × factoredMonics Fq U ↦ w P ^ p.1 * w p.2.1.1) =
          (fun f : factoredMonics Fq (insert P U) ↦ w f.1.1) ∘ e := by
        ext ⟨k, ⟨⟨f, _⟩, _⟩⟩; change w P ^ k * w f = w (P ^ k * f); rw [hw_mul, hw_pow]
      rw [hcomp_eq, e.summable_iff]; exact (hsum_all.subtype _).of_norm
    rw [Finset.prod_insert hPU, ih fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)]
    change (1 - w P)⁻¹ * (∑' f : factoredMonics Fq U, w f.1.1) =
      ∑' f : factoredMonics Fq (insert P U), w f.1.1
    rw [← tsum_geometric_of_norm_lt_one (hw_norm_lt P hPi),
      hP_sum.tsum_mul_tsum hsumU hprod_sum, ← e.tsum_eq]
    refine tsum_congr fun ⟨k, ⟨⟨f, _⟩, _⟩⟩ ↦ ?_
    change w P ^ k * w f = w (P ^ k * f); rw [hw_mul, hw_pow]

/-- **Degree-truncated Euler product for `zetaPoly`**: for `1 < s.re`, the finite Euler product over
monic irreducible polynomials of degree `1 ≤ d ≤ M` converges to `zetaPoly Fq s` as `M → ∞`. -/
theorem tendsto_eulerProduct_zetaPoly {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∏ d ∈ Finset.Icc 1 M, ∏ P ∈ Polynomial.monicIrreduciblesFinset Fq d,
        (1 - (1 : ℂ) / (Polynomial.polyNorm P : ℂ) ^ s)⁻¹)
      Filter.atTop (nhds (zetaPoly Fq s)) := by
  classical
  let w : {g : Fq[X] // g.Monic} → ℂ := fun g ↦ (1 : ℂ) / (Polynomial.polyNorm g.1 : ℂ) ^ s
  have hsum : Summable w := (summable_norm_zetaPoly_term Fq hs).of_norm
  rw [← tsum_zetaPoly_term Fq hs, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := hsum.tsum_vanishing (Metric.ball_mem_nhds 0 hε)
  refine ⟨K.sup (fun f ↦ f.1.natDegree), fun M hM ↦ ?_⟩
  let S_M : Finset Fq[X] := (Finset.Icc 1 M).biUnion (Polynomial.monicIrreduciblesFinset Fq)
  have hprod_biUnion :
      (∏ d ∈ Finset.Icc 1 M, ∏ P ∈ Polynomial.monicIrreduciblesFinset Fq d,
        (1 - (1 : ℂ) / (Polynomial.polyNorm P : ℂ) ^ s)⁻¹) =
      ∏ P ∈ S_M, (1 - (1 : ℂ) / (Polynomial.polyNorm P : ℂ) ^ s)⁻¹ :=
    (Finset.prod_biUnion fun _ _ _ _ hne ↦ Polynomial.disjoint_monicIrreduciblesFinset hne).symm
  have hS_M : ∀ P ∈ S_M, P.Monic ∧ Irreducible P := fun P hP ↦ by
    obtain ⟨_, _, hd⟩ := Finset.mem_biUnion.mp hP
    exact ⟨(Polynomial.mem_monicIrreduciblesFinset.mp hd).1,
      (Polynomial.mem_monicIrreduciblesFinset.mp hd).2.1⟩
  rw [hprod_biUnion, prod_primes_geometric_eq_tsum_factored Fq hs S_M hS_M]
  let A_M : Set {g : Fq[X] // g.Monic} := factoredMonics Fq S_M
  have hdisj : Disjoint A_Mᶜ (K : Set {g : Fq[X] // g.Monic}) :=
    Set.disjoint_left.mpr fun g hg_compl hgK ↦ hg_compl fun P hP ↦ by
      have hdeg_g : g.1.natDegree ≤ M :=
        (Finset.le_sup (f := fun f : {g : Fq[X] // g.Monic} ↦ f.1.natDegree) hgK).trans hM
      obtain ⟨hPm, hPi, hdvd⟩ := (mem_monicIrredDivisors g.2.ne_zero).mp hP
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr
        ⟨hPi.natDegree_pos, (Polynomial.natDegree_le_of_dvd hdvd g.2.ne_zero).trans hdeg_g⟩,
        Polynomial.mem_monicIrreduciblesFinset.mpr ⟨hPm, hPi, rfl⟩⟩
  change dist (∑' f : A_M, w f.1) (∑' f, w f) < ε
  rw [dist_eq_norm, norm_sub_rev, ← hsum.tsum_subtype_add_tsum_subtype_compl A_M,
    add_sub_cancel_left]
  simpa only [Metric.mem_ball, dist_zero_right] using hK A_Mᶜ hdisj

end ZetaPoly

end Papers.arxiv_2306_08493
