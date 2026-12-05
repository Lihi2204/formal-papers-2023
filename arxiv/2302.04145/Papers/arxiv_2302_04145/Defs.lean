module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, Azizul
   Hoque, "Diophantine $D(n)$-quadruples in $\mathbb{Z}[\sqrt{4k + 2}]$", arXiv:2302.04145,
   https://arxiv.org/abs/2302.04145. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.QuadraticQuadruple
public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic

import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic
import PaperLib.NumberTheory.Zsqrtd.GeneralizedPell
import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Background Theorems, and Preliminaries for `arXiv:2302.04145`

This module sets up the standing notation, residue-class partition $\mathcal{S} \cup \mathcal{T}$
of $\mathbb{Z}[\sqrt{d}]$, background results, counterexamples to the Franušić--Jadrijević
conjecture, preliminary lemmas, and shared Euler-factor construction helpers for Chakraborty,
Gupta, and Hoque, *Diophantine $D(n)$-quadruples in $\mathbb{Z}[\sqrt{4k + 2}]$*
(`arXiv:2302.04145`).

## Main declarations

- `Papers.arxiv_2302_04145.PellNegOneSolvable`, `Papers.arxiv_2302_04145.PellSixSolvable`:
  solvability predicates for $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ in $\mathbb{Z}$.
- `Papers.arxiv_2302_04145.obstructedSet`, `Papers.arxiv_2302_04145.candidateSet`:
  the nine obstructed residue classes $\mathcal{S}$ and seven candidate residue classes
  $\mathcal{T}$ modulo $(4, 4)$ partitioning $\mathbb{Z}[\sqrt{d}]$, together with Franušić's
  nonexistence theorem on $\mathcal{S}$.
- `Papers.arxiv_2302_04145.theoremA`: the five-class existence theorem of Chakraborty, Gupta,
  and Hoque (2023, Theorem 1.1).
- `Papers.arxiv_2302_04145.not_isDiffOfSquares_26_6_ten`,
  `Papers.arxiv_2302_04145.infinite_quadruple_26_6_ten`,
  `Papers.arxiv_2302_04145.exists_quadruple_26_6_ten`,
  `Papers.arxiv_2302_04145.not_hasFranusicJadrijevicProperty_ten`,
  `Papers.arxiv_2302_04145.not_isDiffOfSquares_18_2_58`,
  `Papers.arxiv_2302_04145.infinite_quadruple_18_2_58`,
  `Papers.arxiv_2302_04145.exists_quadruple_18_2_58`,
  `Papers.arxiv_2302_04145.not_hasFranusicJadrijevicProperty_58`:
  explicit counterexamples $26 + 6\sqrt{10} \in \mathbb{Z}[\sqrt{10}]$ and
  $18 + 2\sqrt{58} \in \mathbb{Z}[\sqrt{58}]$ to the Franušić--Jadrijević conjecture.
- `Papers.arxiv_2302_04145.lemma2_0_mul_quadruple`,
  `Papers.arxiv_2302_04145.lemma2_0_mul_quadruple_of_squarefree_ne_one`,
  `Papers.arxiv_2302_04145.lemma2_0_d_one_counterexample`,
  `Papers.arxiv_2302_04145.lemma2_1_euler_quadruple`,
  `Papers.arxiv_2302_04145.lemma2_2_norm_classes`,
  `Papers.arxiv_2302_04145.lemma2_3_finite_quad_hyperbola`:
  the four preliminary lemmas of Section 2, together with the squarefree corollary and $d = 1$
  counterexample for the scaling lemma.
- `Papers.arxiv_2302_04145.infinite_quadruple_one`,
  `Papers.arxiv_2302_04145.infinite_quadruple_four_of_not_isSquare`,
  `Papers.arxiv_2302_04145.infinite_quadruple_thirtySix_of_not_isSquare`,
  `Papers.arxiv_2302_04145.exists_r_b_of_dvd_norm`,
  `Papers.arxiv_2302_04145.infinite_isRingDiophantineTuple_four_of_factor_family`:
  shared helpers for the case analyses in Sections 3--5.

## Source correspondence

* `main.tex` (`arXiv:2302.04145`):
  * `\label{Con1.1}` (L72--74): `Ring.HasFranusicJadrijevicProperty`.
  * L92--97: `obstructedSet`, `candidateSet`, `mem_obstructedSet_or_mem_candidateSet`,
    `obstructedSet_disjoint_candidateSet`, `not_exists_quadruple_of_mem_obstructedSet`.
  * `\label{thmA}` (L102--104): `theoremA`.
  * L105: `not_isDiffOfSquares_26_6_ten`, `infinite_quadruple_26_6_ten`,
    `exists_quadruple_26_6_ten`, `not_hasFranusicJadrijevicProperty_ten`,
    `not_isDiffOfSquares_18_2_58`, `infinite_quadruple_18_2_58`,
    `exists_quadruple_18_2_58`, `not_hasFranusicJadrijevicProperty_58`.
  * `\label{eqi1}`, `\label{eqi2}` (L109--115): `PellNegOneSolvable`, `PellSixSolvable`.
  * `\label{lemp}` (L134--136): `lemma2_0_mul_quadruple`.
  * `\label{lem2.1}` (L139--143): `lemma2_1_euler_quadruple`.
  * `\label{lem3.1}` (L146--156): `lemma2_2_norm_classes`.
  * `\label{lemm1}`, `\label{eQ7}` (L159--168): `lemma2_3_finite_quad_hyperbola`.

## Formalization notes

* Line 135 states "with a square-free integer $d$" without explicitly excluding
  $d = 1$ (which is excluded by the standing assumption $d \equiv 2 \pmod{4}$ at line 91); at
  $d = 1$, `ℤ√1` has zero divisors such as $\langle 1, -1 \rangle \cdot \langle 1, 1 \rangle = 0$.
  `lemma2_0_mul_quadruple` states the exact integral-domain hypothesis `¬ IsSquare d`, which holds
  for every squarefree $d \ne 1$ and every $d \equiv 2 \pmod{4}$;
  `lemma2_0_mul_quadruple_of_squarefree_ne_one` provides the `Squarefree d` (`d ≠ 1`) corollary
  and `lemma2_0_d_one_counterexample` verifies the `d = 1` collapse.
-/

public section

namespace Finset
export PaperLib.Finset (IsRingDiophantineTuple)
end Finset

namespace Papers.arxiv_2302_04145

open PaperLib

/-! ### Solvability predicates and Pell witnesses for $d = 10$ and $d = 58$ -/

/-- Integer solvability of the negative Pell equation $x^2 - d y^2 = -1$. -/
@[expose] def PellNegOneSolvable (d : ℤ) : Prop :=
  ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1

/-- Definitional equality for `PellNegOneSolvable`. -/
theorem pellNegOneSolvable_def (d : ℤ) :
    PellNegOneSolvable d = (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) :=
  rfl

/-- Unfolding characterization of `PellNegOneSolvable`. -/
@[simp]
theorem pellNegOneSolvable_iff {d : ℤ} :
    PellNegOneSolvable d ↔ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 :=
  Iff.rfl

/-- Integer solvability of the generalized Pell equation $x^2 - d y^2 = 6$. -/
@[expose] def PellSixSolvable (d : ℤ) : Prop :=
  ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6

/-- Definitional equality for `PellSixSolvable`. -/
theorem pellSixSolvable_def (d : ℤ) :
    PellSixSolvable d = (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6) :=
  rfl

/-- Unfolding characterization of `PellSixSolvable`. -/
@[simp]
theorem pellSixSolvable_iff {d : ℤ} :
    PellSixSolvable d ↔ ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 6 :=
  Iff.rfl

/-- $(3, 1)$ solves $x^2 - 10 y^2 = -1$. -/
theorem pellNegOneSolvable_ten : PellNegOneSolvable 10 :=
  ⟨3, 1, by decide⟩

/-- $(4, 1)$ solves $x^2 - 10 y^2 = 6$. -/
theorem pellSixSolvable_ten : PellSixSolvable 10 :=
  ⟨4, 1, by decide⟩

/-- $(99, 13)$ solves $x^2 - 58 y^2 = -1$. -/
theorem pellNegOneSolvable_58 : PellNegOneSolvable 58 :=
  ⟨99, 13, by decide⟩

/-- $(8, 1)$ solves $x^2 - 58 y^2 = 6$. -/
theorem pellSixSolvable_58 : PellSixSolvable 58 :=
  ⟨8, 1, by decide⟩

/-! ### The obstructed set $\mathcal{S}$ and candidate set $\mathcal{T}$ -/

/-- The nine residue classes modulo $(4, 4)$ in $\mathbb{Z}[\sqrt{d}]$ where Franušić's modular
obstruction forbids $D(n)$-quadruples whenever $d \equiv 2 \pmod{4}$. -/
@[expose] def obstructedSet (d : ℤ) : Set (ℤ√d) :=
  {n : ℤ√d | ∃ m k : ℤ,
    n = ⟨4 * m, 4 * k + 1⟩ ∨ n = ⟨4 * m, 4 * k + 2⟩ ∨ n = ⟨4 * m, 4 * k + 3⟩ ∨
    n = ⟨4 * m + 1, 4 * k + 1⟩ ∨ n = ⟨4 * m + 1, 4 * k + 3⟩ ∨
    n = ⟨4 * m + 2, 4 * k + 1⟩ ∨ n = ⟨4 * m + 2, 4 * k + 3⟩ ∨
    n = ⟨4 * m + 3, 4 * k + 1⟩ ∨ n = ⟨4 * m + 3, 4 * k + 3⟩}

/-- Definitional equality for `obstructedSet`. -/
theorem obstructedSet_def (d : ℤ) :
    obstructedSet d = {n : ℤ√d | ∃ m k : ℤ,
      n = ⟨4 * m, 4 * k + 1⟩ ∨ n = ⟨4 * m, 4 * k + 2⟩ ∨ n = ⟨4 * m, 4 * k + 3⟩ ∨
      n = ⟨4 * m + 1, 4 * k + 1⟩ ∨ n = ⟨4 * m + 1, 4 * k + 3⟩ ∨
      n = ⟨4 * m + 2, 4 * k + 1⟩ ∨ n = ⟨4 * m + 2, 4 * k + 3⟩ ∨
      n = ⟨4 * m + 3, 4 * k + 1⟩ ∨ n = ⟨4 * m + 3, 4 * k + 3⟩} :=
  rfl

/-- Membership characterization of `obstructedSet`. -/
@[simp]
theorem mem_obstructedSet_iff {d : ℤ} {n : ℤ√d} :
    n ∈ obstructedSet d ↔ ∃ m k : ℤ,
      n = ⟨4 * m, 4 * k + 1⟩ ∨ n = ⟨4 * m, 4 * k + 2⟩ ∨ n = ⟨4 * m, 4 * k + 3⟩ ∨
      n = ⟨4 * m + 1, 4 * k + 1⟩ ∨ n = ⟨4 * m + 1, 4 * k + 3⟩ ∨
      n = ⟨4 * m + 2, 4 * k + 1⟩ ∨ n = ⟨4 * m + 2, 4 * k + 3⟩ ∨
      n = ⟨4 * m + 3, 4 * k + 1⟩ ∨ n = ⟨4 * m + 3, 4 * k + 3⟩ :=
  Iff.rfl

private lemma zsqrtd_eq_four_div_add {d : ℤ} (n : ℤ√d) {r₁ r₂ : ℤ}
    (hr : n.re % 4 = r₁) (hi : n.im % 4 = r₂) :
    n = ⟨4 * (n.re / 4) + r₁, 4 * (n.im / 4) + r₂⟩ := by
  ext <;> dsimp <;> omega

/-- Congruence characterization of `obstructedSet`: $n \in \mathcal{S}$ iff either $n_{\mathrm{im}}$
is odd or $(n_{\mathrm{re}}, n_{\mathrm{im}}) \equiv (0, 2) \pmod{(4, 4)}$. -/
theorem mem_obstructedSet_iff_im_odd_or_mod_four_zero_two {d : ℤ} {n : ℤ√d} :
    n ∈ obstructedSet d ↔ n.im % 2 = 1 ∨ (n.re % 4 = 0 ∧ n.im % 4 = 2) := by
  rw [mem_obstructedSet_iff]
  constructor
  · rintro ⟨m, k, h | h | h | h | h | h | h | h | h⟩ <;> subst h <;> simp <;> omega
  · intro h
    refine ⟨n.re / 4, n.im / 4, ?_⟩
    have hre4 : n.re % 4 = 0 ∨ n.re % 4 = 1 ∨ n.re % 4 = 2 ∨ n.re % 4 = 3 := by omega
    have him4 : n.im % 4 = 0 ∨ n.im % 4 = 1 ∨ n.im % 4 = 2 ∨ n.im % 4 = 3 := by omega
    rcases hre4 with hr | hr | hr | hr <;> rcases him4 with hi | hi | hi | hi
    all_goals first
      | omega
      | (have h1 := zsqrtd_eq_four_div_add n hr hi; norm_num at h1; tauto)

/-- The seven remaining residue classes modulo $(4, 4)$ in $\mathbb{Z}[\sqrt{d}]$ not ruled out by
Franušić's modular obstruction. -/
@[expose] def candidateSet (d : ℤ) : Set (ℤ√d) :=
  {n : ℤ√d | ∃ m k : ℤ,
    n = ⟨4 * m, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k + 2⟩ ∨
    n = ⟨4 * m + 2, 4 * k⟩ ∨ n = ⟨4 * m + 2, 4 * k + 2⟩ ∨
    n = ⟨4 * m + 3, 4 * k⟩ ∨ n = ⟨4 * m + 3, 4 * k + 2⟩}

/-- Definitional equality for `candidateSet`. -/
theorem candidateSet_def (d : ℤ) :
    candidateSet d = {n : ℤ√d | ∃ m k : ℤ,
      n = ⟨4 * m, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 2, 4 * k⟩ ∨ n = ⟨4 * m + 2, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 3, 4 * k⟩ ∨ n = ⟨4 * m + 3, 4 * k + 2⟩} :=
  rfl

/-- Membership characterization of `candidateSet`. -/
@[simp]
theorem mem_candidateSet_iff {d : ℤ} {n : ℤ√d} :
    n ∈ candidateSet d ↔ ∃ m k : ℤ,
      n = ⟨4 * m, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 2, 4 * k⟩ ∨ n = ⟨4 * m + 2, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 3, 4 * k⟩ ∨ n = ⟨4 * m + 3, 4 * k + 2⟩ :=
  Iff.rfl

/-- Congruence characterization of `candidateSet`: $n \in \mathcal{T}$ iff $n_{\mathrm{im}}$ is
even and $(n_{\mathrm{re}}, n_{\mathrm{im}}) \not\equiv (0, 2) \pmod{(4, 4)}$. -/
theorem mem_candidateSet_iff_mod_four {d : ℤ} {n : ℤ√d} :
    n ∈ candidateSet d ↔ n.im % 2 = 0 ∧ ¬ (n.re % 4 = 0 ∧ n.im % 4 = 2) := by
  rw [mem_candidateSet_iff]
  constructor
  · rintro ⟨m, k, h | h | h | h | h | h | h⟩ <;> subst h <;> simp <;> omega
  · intro h
    refine ⟨n.re / 4, n.im / 4, ?_⟩
    have hre4 : n.re % 4 = 0 ∨ n.re % 4 = 1 ∨ n.re % 4 = 2 ∨ n.re % 4 = 3 := by omega
    have him4 : n.im % 4 = 0 ∨ n.im % 4 = 1 ∨ n.im % 4 = 2 ∨ n.im % 4 = 3 := by omega
    rcases hre4 with hr | hr | hr | hr <;> rcases him4 with hi | hi | hi | hi
    all_goals first
      | omega
      | (have h1 := zsqrtd_eq_four_div_add n hr hi; norm_num at h1; tauto)

/-- Every element of $\mathbb{Z}[\sqrt{d}]$ lies in $\mathcal{S} \cup \mathcal{T}$. -/
theorem mem_obstructedSet_or_mem_candidateSet (d : ℤ) (n : ℤ√d) :
    n ∈ obstructedSet d ∨ n ∈ candidateSet d := by
  rw [mem_obstructedSet_iff_im_odd_or_mod_four_zero_two, mem_candidateSet_iff_mod_four]
  omega

/-- The sets $\mathcal{S}$ and $\mathcal{T}$ are disjoint. -/
theorem obstructedSet_disjoint_candidateSet (d : ℤ) :
    Disjoint (obstructedSet d) (candidateSet d) := by
  rw [Set.disjoint_left]
  intro n hS hT
  rw [mem_obstructedSet_iff_im_odd_or_mod_four_zero_two] at hS
  rw [mem_candidateSet_iff_mod_four] at hT
  omega

/-- Franušić's modular obstruction: for $d \equiv 2 \pmod{4}$ and any $n \in \mathcal{S}$, no
$D(n)$-quadruple exists in $\mathbb{Z}[\sqrt{d}]$. -/
theorem not_exists_quadruple_of_mem_obstructedSet {d : ℤ} (hd4 : d % 4 = 2) {n : ℤ√d}
    (hn : n ∈ obstructedSet d) :
    ¬ ∃ S : Finset (ℤ√d), S.IsRingDiophantineTuple n 4 :=
  Zsqrtd.not_exists_isRingDiophantineTuple_four_of_obstruction hd4
    (mem_obstructedSet_iff_im_odd_or_mod_four_zero_two.mp hn)

/-! ### Five-class existence theorem and counterexamples to Conjecture 1.1 -/

/-- Five-class existence theorem: for $d \equiv 2 \pmod{4}$ with $x^2 - d y^2 = -1$ and
$x^2 - d y^2 = 6$ solvable in integers, infinitely many $D(n)$-quadruples exist in
$\mathbb{Z}[\sqrt{d}]$ for all $n$ in the five classes $(4m + 1, 4k)$, $(4m + 1, 4k + 2)$,
$(4m + 3, 4k)$, $(4m + 3, 4k + 2)$, and $(4m + 2, 4k + 2)$. -/
theorem theoremA {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) {n : ℤ√d}
    (hn : ∃ m k : ℤ,
      n = ⟨4 * m + 1, 4 * k⟩ ∨ n = ⟨4 * m + 1, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 3, 4 * k⟩ ∨ n = ⟨4 * m + 3, 4 * k + 2⟩ ∨
      n = ⟨4 * m + 2, 4 * k + 2⟩) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple n 4}.Infinite :=
  Zsqrtd.infinite_isRingDiophantineTuple_four_of_five_classes hd4 hneg1 h6 hn

private lemma zsqrtd_norm_emod_two {d : ℤ} (hd2 : d % 2 = 0) (z : ℤ√d) :
    z.norm % 2 = z.re % 2 := by
  rw [Zsqrtd.norm_def]
  have hd : (d * z.im * z.im) % 2 = 0 := by
    rw [mul_assoc, Int.mul_emod, hd2]; simp
  have hsq : (z.re * z.re) % 2 = (z.re % 2 * (z.re % 2)) % 2 := Int.mul_emod z.re z.re 2
  have hr : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
  rcases hr with hr | hr <;> rw [hr] at hsq <;> omega

private lemma not_isDiffOfSquares_of_norm_four_mul_prime {d : ℤ} (hd2 : d % 2 = 0) {n : ℤ√d}
    {p : ℕ} (hp : ∀ x ≤ p, x ∣ p → x = 1 ∨ x = p) (hp_pos : 0 < p)
    (hnorm_n : n.norm = 4 * (p : ℤ)) (hno2 : ∀ z : ℤ√d, z.norm ≠ 2 ∧ z.norm ≠ -2) :
    ¬ Ring.IsDiffOfSquares n := by
  rintro ⟨α, β, h⟩
  have hfac : α ^ 2 - β ^ 2 = (α + β) * (α - β) := by ring
  rw [hfac] at h
  set u : ℤ√d := α + β
  set v : ℤ√d := α - β
  have hnorm_prod : u.norm * v.norm = 4 * (p : ℤ) := by
    rw [← Zsqrtd.norm_mul, ← h, hnorm_n]
  have huv_re : (u.re - v.re) % 2 = 0 := by
    have : u.re - v.re = 2 * β.re := by simp [u, v]; ring
    omega
  have hu_norm := zsqrtd_norm_emod_two hd2 u
  have hv_norm := zsqrtd_norm_emod_two hd2 v
  have heven : u.norm % 2 = 0 ∧ v.norm % 2 = 0 := by
    rcases (by omega : u.norm % 2 = 0 ∨ u.norm % 2 = 1) with h0 | h1
    · exact ⟨h0, by omega⟩
    · have hv1 : v.norm % 2 = 1 := by omega
      have hmod2 : (u.norm * v.norm) % 2 = 1 := by
        rw [Int.mul_emod, h1, hv1]; decide
      omega
  obtain ⟨a, ha⟩ : ∃ a, u.norm = 2 * a := ⟨u.norm / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, v.norm = 2 * b := ⟨v.norm / 2, by omega⟩
  have hab : a * b = (p : ℤ) := by
    rw [ha, hb] at hnorm_prod
    linarith
  have hab_abs : a.natAbs * b.natAbs = p := by
    have := congrArg Int.natAbs hab
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have ha_le : a.natAbs ≤ p := by
    have hb_pos : 0 < b.natAbs := Nat.pos_of_ne_zero fun hz ↦ by
      rw [hz, mul_zero] at hab_abs
      omega
    exact hab_abs ▸ Nat.le_mul_of_pos_right _ hb_pos
  have ha_cases : a.natAbs = 1 ∨ b.natAbs = 1 := by
    rcases hp a.natAbs ha_le ⟨b.natAbs, hab_abs.symm⟩ with h1 | hp'
    · exact Or.inl h1
    · rw [hp'] at hab_abs
      exact Or.inr (Nat.mul_left_cancel hp_pos (hab_abs.trans (mul_one p).symm))
  rcases ha_cases with ha1 | hb1
  · have : u.norm = 2 ∨ u.norm = -2 := by
      rcases Int.natAbs_eq a with hpos | hneg <;> [left; right] <;>
        [rw [ha, hpos, ha1]; rw [ha, hneg, ha1]] <;> ring
    rcases this with h2 | hm2 <;> [exact (hno2 u).1 h2; exact (hno2 u).2 hm2]
  · have : v.norm = 2 ∨ v.norm = -2 := by
      rcases Int.natAbs_eq b with hpos | hneg <;> [left; right] <;>
        [rw [hb, hpos, hb1]; rw [hb, hneg, hb1]] <;> ring
    rcases this with h2 | hm2 <;> [exact (hno2 v).1 h2; exact (hno2 v).2 hm2]

private lemma norm_ne_pm_two_ten (z : ℤ√10) : z.norm ≠ 2 ∧ z.norm ≠ -2 := by
  rw [Zsqrtd.norm_def]
  have h10 : (10 * z.im * z.im) % 5 = 0 := by rw [mul_assoc, Int.mul_emod]; simp
  have hsq : (z.re * z.re) % 5 = (z.re % 5 * (z.re % 5)) % 5 := Int.mul_emod z.re z.re 5
  have hr : z.re % 5 = 0 ∨ z.re % 5 = 1 ∨ z.re % 5 = 2 ∨ z.re % 5 = 3 ∨ z.re % 5 = 4 := by
    omega
  rcases hr with hr | hr | hr | hr | hr <;> rw [hr] at hsq <;> omega

private lemma norm_ne_pm_two_58 (z : ℤ√58) : z.norm ≠ 2 ∧ z.norm ≠ -2 := by
  rw [Zsqrtd.norm_def]
  have h58 : (58 * z.im * z.im) % 29 = 0 := by
    have : 58 * z.im * z.im = 29 * (2 * z.im * z.im) := by ring
    omega
  have hsq : (z.re * z.re) % 29 = (z.re % 29 * (z.re % 29)) % 29 := Int.mul_emod z.re z.re 29
  set r : ℕ := (z.re % 29).toNat
  have hr_lt : r < 29 := by omega
  have hr_eq : (r : ℤ) = z.re % 29 := Int.toNat_of_nonneg (by omega)
  have hmod_ne : (r * r) % 29 ≠ 2 ∧ (r * r) % 29 ≠ 27 := by
    have : ∀ k : Fin 29, (k.1 * k.1) % 29 ≠ 2 ∧ (k.1 * k.1) % 29 ≠ 27 := by decide
    exact this ⟨r, hr_lt⟩
  have hsq' : (z.re * z.re) % 29 = ((r * r % 29 : ℕ) : ℤ) := by
    rw [hsq, ← hr_eq]
    norm_cast
  omega

/-- $26 + 6\sqrt{10} \in \mathbb{Z}[\sqrt{10}]$ cannot be written as a difference of two squares
in $\mathbb{Z}[\sqrt{10}]$. -/
theorem not_isDiffOfSquares_26_6_ten :
    ¬ Ring.IsDiffOfSquares (⟨26, 6⟩ : ℤ√10) := by
  refine not_isDiffOfSquares_of_norm_four_mul_prime (d := 10) (p := 79) (by decide) ?_
    (by decide) ?_ norm_ne_pm_two_ten
  · decide
  · rw [Zsqrtd.norm_def]; decide

/-- $18 + 2\sqrt{58} \in \mathbb{Z}[\sqrt{58}]$ cannot be written as a difference of two squares
in $\mathbb{Z}[\sqrt{58}]$. -/
theorem not_isDiffOfSquares_18_2_58 :
    ¬ Ring.IsDiffOfSquares (⟨18, 2⟩ : ℤ√58) := by
  refine not_isDiffOfSquares_of_norm_four_mul_prime (d := 58) (p := 23) (by decide) ?_
    (by decide) ?_ norm_ne_pm_two_58
  · decide
  · rw [Zsqrtd.norm_def]; decide

/-- There exist infinitely many $D(26 + 6\sqrt{10})$-quadruples in $\mathbb{Z}[\sqrt{10}]$. -/
theorem infinite_quadruple_26_6_ten :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple ⟨26, 6⟩ 4}.Infinite := by
  refine theoremA (by decide) pellNegOneSolvable_ten pellSixSolvable_ten ⟨6, 1, ?_⟩
  right; right; right; right
  ext <;> norm_num

/-- There exists a $D(26 + 6\sqrt{10})$-quadruple in $\mathbb{Z}[\sqrt{10}]$. -/
theorem exists_quadruple_26_6_ten :
    ∃ S : Finset (ℤ√10), S.IsRingDiophantineTuple ⟨26, 6⟩ 4 :=
  infinite_quadruple_26_6_ten.nonempty

/-- There exist infinitely many $D(18 + 2\sqrt{58})$-quadruples in $\mathbb{Z}[\sqrt{58}]$. -/
theorem infinite_quadruple_18_2_58 :
    {S : Finset (ℤ√58) | S.IsRingDiophantineTuple ⟨18, 2⟩ 4}.Infinite := by
  refine theoremA (by decide) pellNegOneSolvable_58 pellSixSolvable_58 ⟨4, 0, ?_⟩
  right; right; right; right
  ext <;> norm_num

/-- There exists a $D(18 + 2\sqrt{58})$-quadruple in $\mathbb{Z}[\sqrt{58}]$. -/
theorem exists_quadruple_18_2_58 :
    ∃ S : Finset (ℤ√58), S.IsRingDiophantineTuple ⟨18, 2⟩ 4 :=
  infinite_quadruple_18_2_58.nonempty

private lemma not_hasFranusicJadrijevicProperty_of_unit_counterexample {d : ℤ} (hd : 2 ≤ d)
    {n u : ℤ√d} (hn_pos : 1 ≤ n.re ∧ 1 ≤ n.im) (hu_pos : 2 ≤ u.re ∧ 1 ≤ u.im)
    (hu_norm : u.norm = 1) (hS : ∃ S : Finset (ℤ√d), S.IsRingDiophantineTuple n 4)
    (hn_not : ¬ Ring.IsDiffOfSquares n) :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√d) := by
  have hu_unit : u * star u = 1 := by
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one]
      rw [Zsqrtd.norm_def] at hu_norm; linear_combination hu_norm
    · rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_one]; ring
  have hmono : StrictMono (Pell.genPellX d u.re u.im n.re n.im) :=
    Pell.genPellX_strictMono hd (by omega) hu_pos.2 hn_pos.1 hn_pos.2
  refine Ring.not_hasFranusicJadrijevicProperty_of_infinite ?_
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ (u ^ t) ^ 2 * n) ?_ ?_
  · intro t₁ t₂ ht
    have hZ : ∀ t : ℕ, (u ^ t) ^ 2 * n = Pell.genPellZsqrtd d u.re u.im n.re n.im (2 * t) := by
      intro t
      rw [Pell.genPellZsqrtd_def, two_mul, pow_add, ← sq]
    have heq : Pell.genPellZsqrtd d u.re u.im n.re n.im (2 * t₁) =
        Pell.genPellZsqrtd d u.re u.im n.re n.im (2 * t₂) := by
      dsimp only at ht
      rw [← hZ t₁, ← hZ t₂, ht]
    have hx := congrArg Zsqrtd.re heq
    simp only [← Pell.genPellX_def] at hx
    have h2 : 2 * t₁ = 2 * t₂ := hmono.injective hx
    omega
  · intro t
    have hu_pow : (u ^ t) * ((star u) ^ t) = 1 := by
      rw [← mul_pow, hu_unit, one_pow]
    have hid : (star u ^ t) ^ 2 * ((u ^ t) ^ 2 * n) = n := by
      calc (star u ^ t) ^ 2 * ((u ^ t) ^ 2 * n)
        _ = ((u ^ t * star u ^ t) ^ 2) * n := by ring
        _ = (1 : ℤ√d) ^ 2 * n := by rw [hu_pow]
        _ = n := by rw [one_pow, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      rw [h0, mul_zero] at hid
      have : n.re = 0 := congrArg Zsqrtd.re hid.symm
      omega
    · rcases hS with ⟨S, hS⟩
      refine ⟨S.image (u ^ t * ·), hS.image_mul_left_of_isLeftRegular (fun a b hab ↦ by
        have := congrArg (star u ^ t * ·) hab
        dsimp at this
        calc a = 1 * a := (one_mul a).symm
          _ = (star u ^ t * u ^ t) * a := by rw [mul_comm (star u ^ t), hu_pow]
          _ = star u ^ t * (u ^ t * a) := mul_assoc _ _ _
          _ = star u ^ t * (u ^ t * b) := this
          _ = (star u ^ t * u ^ t) * b := (mul_assoc _ _ _).symm
          _ = 1 * b := by rw [mul_comm (star u ^ t), hu_pow]
          _ = b := one_mul b)⟩
    · intro hdiff
      rcases hdiff with ⟨α, β, hαβ⟩
      apply hn_not
      refine ⟨star u ^ t * α, star u ^ t * β, ?_⟩
      calc n = (star u ^ t) ^ 2 * ((u ^ t) ^ 2 * n) := hid.symm
        _ = (star u ^ t) ^ 2 * (α ^ 2 - β ^ 2) := by rw [hαβ]
        _ = (star u ^ t * α) ^ 2 - (star u ^ t * β) ^ 2 := by ring

/-- The Franušić--Jadrijević property fails in $\mathbb{Z}[\sqrt{10}]$. -/
theorem not_hasFranusicJadrijevicProperty_ten :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√10) :=
  not_hasFranusicJadrijevicProperty_of_unit_counterexample (by decide) ⟨by decide, by decide⟩
    (u := (⟨19, 6⟩ : ℤ√10)) ⟨by decide, by decide⟩
    (by rw [Zsqrtd.norm_def]; decide) exists_quadruple_26_6_ten not_isDiffOfSquares_26_6_ten

/-- The Franušić--Jadrijević property fails in $\mathbb{Z}[\sqrt{58}]$. -/
theorem not_hasFranusicJadrijevicProperty_58 :
    ¬ Ring.HasFranusicJadrijevicProperty (ℤ√58) :=
  not_hasFranusicJadrijevicProperty_of_unit_counterexample (d := 58) (by decide)
    ⟨by decide, by decide⟩ (u := (⟨19603, 2574⟩ : ℤ√58)) ⟨by decide, by decide⟩
    (by rw [Zsqrtd.norm_def]; decide) exists_quadruple_18_2_58 not_isDiffOfSquares_18_2_58

/-! ### Preliminary lemmas (Section 2) -/

/-- Scaling a $D(n)$-quadruple $\{a_1, a_2, a_3, a_4\}$ in $\mathbb{Z}[\sqrt{d}]$ (where $d$ is
not a square) by any nonzero $w \in \mathbb{Z}[\sqrt{d}]$ yields a $D(w^2 n)$-quadruple. -/
theorem lemma2_0_mul_quadruple {d : ℤ} (hd : ¬ IsSquare d) {a₁ a₂ a₃ a₄ n w : ℤ√d}
    (hS : ({a₁, a₂, a₃, a₄} : Finset (ℤ√d)).IsRingDiophantineTuple n 4) (hw : w ≠ 0) :
    ({w * a₁, w * a₂, w * a₃, w * a₄} : Finset (ℤ√d)).IsRingDiophantineTuple (w ^ 2 * n) 4 := by
  have := Zsqrtd.isDomain_of_not_isSquare hd
  exact hS.quadruple_mul_left hw

/-- Scaling a $D(n)$-quadruple $\{a_1, a_2, a_3, a_4\}$ in $\mathbb{Z}[\sqrt{d}]$ for any
squarefree integer $d \ne 1$ by any nonzero $w \in \mathbb{Z}[\sqrt{d}]$ yields a
$D(w^2 n)$-quadruple. -/
theorem lemma2_0_mul_quadruple_of_squarefree_ne_one {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1)
    {a₁ a₂ a₃ a₄ n w : ℤ√d}
    (hS : ({a₁, a₂, a₃, a₄} : Finset (ℤ√d)).IsRingDiophantineTuple n 4) (hw : w ≠ 0) :
    ({w * a₁, w * a₂, w * a₃, w * a₄} : Finset (ℤ√d)).IsRingDiophantineTuple (w ^ 2 * n) 4 := by
  refine lemma2_0_mul_quadruple ?_ hS hw
  rintro ⟨r, rfl⟩
  rcases Int.isUnit_iff.mp (hsf r dvd_rfl) with rfl | rfl <;> exact hd1 rfl

/-- At $d = 1$, $1$ is squarefree, yet scaling the $D(4)$-quadruple
$\{\langle 1, 1 \rangle, \langle 3, 3 \rangle, \langle 8, 8 \rangle, \langle 120, 120 \rangle\}$
in $\mathbb{Z}[\sqrt{1}]$ by the nonzero zero-divisor $w = \langle 1, -1 \rangle$ collapses all
four entries to $0$ and fails to produce a $D(w^2 \cdot 4)$-quadruple. -/
theorem lemma2_0_d_one_counterexample :
    let a₁ : ℤ√1 := ⟨1, 1⟩
    let a₂ : ℤ√1 := ⟨3, 3⟩
    let a₃ : ℤ√1 := ⟨8, 8⟩
    let a₄ : ℤ√1 := ⟨120, 120⟩
    let n : ℤ√1 := ⟨4, 0⟩
    let w : ℤ√1 := ⟨1, -1⟩
    Squarefree (1 : ℤ) ∧ w ≠ 0 ∧
      ({a₁, a₂, a₃, a₄} : Finset (ℤ√1)).IsRingDiophantineTuple n 4 ∧
      ¬ ({w * a₁, w * a₂, w * a₃, w * a₄} : Finset (ℤ√1)).IsRingDiophantineTuple
        (w ^ 2 * n) 4 := by
  refine ⟨isUnit_one.squarefree, by decide, ?_, ?_⟩
  · rw [Finset.isRingDiophantineTuple_quadruple_iff]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide,
      ⟨⟨3, 1⟩, by decide⟩, ⟨⟨4, 2⟩, by decide⟩, ⟨⟨12, 10⟩, by decide⟩,
      ⟨⟨6, 4⟩, by decide⟩, ⟨⟨20, 18⟩, by decide⟩, ⟨⟨32, 30⟩, by decide⟩⟩
  · rw [Finset.isRingDiophantineTuple_quadruple_iff]
    rintro ⟨h0, -⟩
    exact h0 (by decide)

/-- Euler-type $D(n)$-quadruple construction in $\mathbb{Z}[\sqrt{d}]$: if $a, b, a+b+2r,
a+4b+4r$ are nonzero and pairwise distinct, $a b + n = r^2$, and
$3n = (a + 2r + \alpha)(a + 2r - \alpha)$, then $\{a, b, a+b+2r, a+4b+4r\}$ is a
$D(n)$-quadruple. -/
theorem lemma2_1_euler_quadruple {d : ℤ} {a b r α n : ℤ√d}
    (hr : a * b + n = r ^ 2)
    (h3n : 3 * n = (a + 2 * r + α) * (a + 2 * r - α))
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a + b + 2 * r ≠ 0) (hd : a + 4 * b + 4 * r ≠ 0)
    (hab : a ≠ b) (hac : a ≠ a + b + 2 * r) (had : a ≠ a + 4 * b + 4 * r)
    (hbc : b ≠ a + b + 2 * r) (hbd : b ≠ a + 4 * b + 4 * r)
    (hcd : a + b + 2 * r ≠ a + 4 * b + 4 * r) :
    ({a, b, a + b + 2 * r, a + 4 * b + 4 * r} : Finset (ℤ√d)).IsRingDiophantineTuple n 4 :=
  Finset.isRingDiophantineTuple_eulerQuadruple hr h3n ha hb hc hd hab hac had hbc hbd hcd

/-- Norm-class congruences and infinitude in $\mathbb{Z}[\sqrt{d}]$ for $d \equiv 2 \pmod{4}$
under solvability of $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$. -/
theorem lemma2_2_norm_classes {d : ℤ} (hd4 : d % 4 = 2) (hneg1 : PellNegOneSolvable d)
    (h6 : PellSixSolvable d) :
    (∀ z : ℤ√d, z.norm = 1 →
      ∃ a₁ b₁ : ℤ, z = ⟨6 * a₁ + 1, 6 * b₁⟩ ∨ z = ⟨6 * a₁ - 1, 6 * b₁⟩) ∧
    {z : ℤ√d | z.norm = 1}.Infinite ∧
    (∀ z : ℤ√d, z.norm = -1 →
      ∃ a₁ b₁ : ℤ, (z.re = 6 * a₁ + 3 ∨ z.re = 6 * a₁ - 3) ∧
        (z.im = 6 * b₁ + 1 ∨ z.im = 6 * b₁ - 1)) ∧
    {z : ℤ√d | z.norm = -1}.Infinite ∧
    d % 48 = 10 ∧
    (∀ z : ℤ√d, z.norm = 6 →
      ∃ M N : ℤ, (z.re = 12 * M + 4 ∨ z.re = 12 * M - 4) ∧
        (z.im = 6 * N + 1 ∨ z.im = 6 * N - 1)) ∧
    {z : ℤ√d | z.norm = 6}.Infinite ∧
    (∀ z : ℤ√d, z.norm = -6 →
      ∃ M N : ℤ, (z.re = 12 * M + 2 ∨ z.re = 12 * M - 2) ∧
        (z.im = 6 * N + 1 ∨ z.im = 6 * N - 1)) ∧
    {z : ℤ√d | z.norm = -6}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  refine ⟨fun z hz ↦ ?_, ?_, fun z hz ↦ ?_, ?_, hd48, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨hre, him⟩ := Zsqrtd.norm_eq_one_mod_six hd48 hz
    rcases hre with h1 | h5
    · refine ⟨z.re / 6, z.im / 6, Or.inl ?_⟩
      ext <;> dsimp <;> omega
    · refine ⟨z.re / 6 + 1, z.im / 6, Or.inr ?_⟩
      ext <;> dsimp <;> omega
  · exact (Zsqrtd.infinite_norm_eq_one_mod_six hd4 hneg1 h6).mono (by rintro z ⟨h, _⟩; exact h)
  · obtain ⟨hre, him⟩ := Zsqrtd.norm_eq_neg_one_mod_six hd48 hz
    rcases him with h1 | h5
    · exact ⟨z.re / 6, z.im / 6, Or.inl (by omega), Or.inl (by omega)⟩
    · exact ⟨z.re / 6, z.im / 6 + 1, Or.inl (by omega), Or.inr (by omega)⟩
  · exact (Zsqrtd.infinite_norm_eq_neg_one_mod_six hd4 hneg1 h6).mono
      (by rintro z ⟨h, _⟩; exact h)
  · obtain ⟨hre, him⟩ := Zsqrtd.norm_eq_six_mod hd48 hz
    rcases hre with h4 | h8 <;> rcases him with h1 | h5
    · exact ⟨z.re / 12, z.im / 6, Or.inl (by omega), Or.inl (by omega)⟩
    · exact ⟨z.re / 12, z.im / 6 + 1, Or.inl (by omega), Or.inr (by omega)⟩
    · exact ⟨z.re / 12 + 1, z.im / 6, Or.inr (by omega), Or.inl (by omega)⟩
    · exact ⟨z.re / 12 + 1, z.im / 6 + 1, Or.inr (by omega), Or.inr (by omega)⟩
  · exact (Zsqrtd.infinite_norm_eq_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl)).mono
      (by rintro z ⟨h, _⟩; exact h)
  · obtain ⟨hre, him⟩ := Zsqrtd.norm_eq_neg_six_mod hd48 hz
    rcases hre with h2 | h10 <;> rcases him with h1 | h5
    · exact ⟨z.re / 12, z.im / 6, Or.inl (by omega), Or.inl (by omega)⟩
    · exact ⟨z.re / 12, z.im / 6 + 1, Or.inl (by omega), Or.inr (by omega)⟩
    · exact ⟨z.re / 12 + 1, z.im / 6, Or.inr (by omega), Or.inl (by omega)⟩
    · exact ⟨z.re / 12 + 1, z.im / 6 + 1, Or.inr (by omega), Or.inr (by omega)⟩
  · exact (Zsqrtd.infinite_norm_eq_neg_six_signs hd4 hneg1 h6 (Or.inl rfl) (Or.inl rfl)).mono
      (by rintro z ⟨h, _⟩; exact h)

/-- Finiteness of integer intersections of a diagonal conic $a_1 x^2 + b_1 y^2 + c_1 x + d_1 y +
e_1 = 0$ and a rectangular hyperbola $a_2 x y + b_2 x + c_2 y + d_2 = 0$ whenever
$a_1, a_2, b_1 \ne 0$. -/
theorem lemma2_3_finite_quad_hyperbola {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) :
    {p : ℤ × ℤ | a₁ * p.1 ^ 2 + b₁ * p.2 ^ 2 + c₁ * p.1 + d₁ * p.2 + e₁ = 0 ∧
      a₂ * p.1 * p.2 + b₂ * p.1 + c₂ * p.2 + d₂ = 0}.Finite :=
  Int.finite_quad_hyperbola_solutions_of_ne_zero ha₁ ha₂ hb₁

/-! ### Shared helpers for Sections 3--5 -/

/-- Infinitely many $D(1)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$ for every $d \in \mathbb{Z}$.
-/
theorem infinite_quadruple_one {d : ℤ} :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple (1 : ℤ√d) 4}.Infinite := by
  have hnat : {S : Finset ℕ | S.IsDiophantineTuple (1 : ℤ) 4}.Infinite :=
    Finset.infinite_isDiophantineTuple_quadruple_one
  have hinj_nat : Function.Injective (fun S : Finset ℕ ↦ S.image (Nat.cast : ℕ → ℤ√d)) := by
    intro S₁ S₂ hS
    have hS' : S₁.image (Nat.cast : ℕ → ℤ√d) = S₂.image (Nat.cast : ℕ → ℤ√d) := hS
    ext x
    constructor <;> intro hx
    · have hmem : (x : ℤ√d) ∈ S₂.image (Nat.cast : ℕ → ℤ√d) :=
        hS' ▸ Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have hre : (y : ℤ) = x := by simpa using congrArg Zsqrtd.re hyx
      exact (Int.ofNat.inj hre) ▸ hy
    · have hmem : (x : ℤ√d) ∈ S₁.image (Nat.cast : ℕ → ℤ√d) :=
        hS'.symm ▸ Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have hre : (y : ℤ) = x := by simpa using congrArg Zsqrtd.re hyx
      exact (Int.ofNat.inj hre) ▸ hy
  refine (hnat.image hinj_nat.injOn).mono ?_
  rintro T ⟨S, hS, rfl⟩
  dsimp only
  have hS_int : (S.image (Nat.cast : ℕ → ℤ)).IsRingDiophantineTuple (1 : ℤ) 4 :=
    hS.isDiophantineSet.isRingDiophantineSet_image_natCast |> fun h ↦
      ⟨h, (Finset.card_image_of_injective S Nat.cast_injective).trans hS.card_eq⟩
  have hcast : S.image (Nat.cast : ℕ → ℤ√d) =
      (S.image (Nat.cast : ℕ → ℤ)).image (Int.cast : ℤ → ℤ√d) := by
    ext z
    simp [Finset.mem_image]
  rw [hcast]
  refine ⟨⟨fun z hz ↦ ?_, fun x hx y hy hxy ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    intro h0
    have : a = 0 := by simpa using congrArg Zsqrtd.re h0
    exact hS_int.ne_zero ha this
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ hxy (h ▸ rfl)
    rcases hS_int.isSquare_of_ne ha hb hab with ⟨r, hr⟩
    refine ⟨(r : ℤ√d), ?_⟩
    exact_mod_cast hr
  · refine (Finset.card_image_of_injective _ fun a b hab ↦ ?_).trans hS_int.card_eq
    simpa using congrArg Zsqrtd.re hab

/-- Infinitely many $D(4)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$ whenever $d$ is not a
square. -/
theorem infinite_quadruple_four_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple (4 : ℤ√d) 4}.Infinite := by
  have := Zsqrtd.isDomain_of_not_isSquare hd
  rw [show (4 : ℤ√d) = (2 : ℤ√d) ^ 2 * 1 by norm_num]
  exact Finset.infinite_isRingDiophantineTuple_four_of_mul_sq
    infinite_quadruple_one (w := (2 : ℤ√d)) (by
      intro h0
      have : (2 : ℤ) = 0 := by simpa using congrArg Zsqrtd.re h0
      omega)

/-- Infinitely many $D(36)$-quadruples exist in $\mathbb{Z}[\sqrt{d}]$ whenever $d$ is not a
square. -/
theorem infinite_quadruple_thirtySix_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple (36 : ℤ√d) 4}.Infinite := by
  have := Zsqrtd.isDomain_of_not_isSquare hd
  rw [show (36 : ℤ√d) = (6 : ℤ√d) ^ 2 * 1 by norm_num]
  exact Finset.infinite_isRingDiophantineTuple_four_of_mul_sq
    infinite_quadruple_one (w := (6 : ℤ√d)) (by
      intro h0
      have : (6 : ℤ) = 0 := by simpa using congrArg Zsqrtd.re h0
      omega)

/-- Given $a, c, n \in \mathbb{Z}[\sqrt{d}]$ with $a \cdot \bar{a} = K \ne 0$, $(c - a)$
divisible by $2$ in both coordinates, and $K$ dividing both coordinates of
$(r^2 - n)\bar{a}$ where $r = (c - a)/2$, produce $r, b \in \mathbb{Z}[\sqrt{d}]$ with
$a + 2r = c$ and $a b + n = r^2$. -/
theorem exists_r_b_of_dvd_norm {d K : ℤ} (hK : K ≠ 0) {a c n : ℤ√d} (hnorm : a.norm = K)
    (hre : (c.re - a.re) % 2 = 0) (him : (c.im - a.im) % 2 = 0)
    (hdiv_re :
      (((⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩ : ℤ√d) ^ 2 - n) * star a).re % K = 0)
    (hdiv_im :
      (((⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩ : ℤ√d) ^ 2 - n) * star a).im % K = 0) :
    ∃ r b : ℤ√d, a + 2 * r = c ∧ a * b + n = r ^ 2 := by
  let r : ℤ√d := ⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩
  let num : ℤ√d := (r ^ 2 - n) * star a
  let b : ℤ√d := ⟨num.re / K, num.im / K⟩
  have hcr : a + 2 * r = c := by
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, r]; omega
    · simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, r]; omega
  have hKb : (K : ℤ√d) * b = num := by
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      have hre_id : K * b.re + d * 0 * b.im = K * (num.re / K) := by dsimp [b]; ring
      rw [hre_id]
      exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv_re)
    · rw [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      have him_id : K * b.im + 0 * b.re = K * (num.im / K) := by dsimp [b]; ring
      rw [him_id]
      exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv_im)
  have hmul : a * star a = (K : ℤ√d) := by
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast]
      rw [Zsqrtd.norm_def] at hnorm; linear_combination hnorm
    · rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.im_intCast]; ring
  have hKmul : (K : ℤ√d) * (a * b) = (K : ℤ√d) * (r ^ 2 - n) := by
    calc (K : ℤ√d) * (a * b)
      _ = a * ((K : ℤ√d) * b) := by ring
      _ = a * ((r ^ 2 - n) * star a) := by rw [hKb]
      _ = (a * star a) * (r ^ 2 - n) := by ring
      _ = (K : ℤ√d) * (r ^ 2 - n) := by rw [hmul]
  have hab_eq : a * b = r ^ 2 - n := by
    apply Zsqrtd.ext
    · have hre' := congrArg Zsqrtd.re hKmul
      have hre₁ : ((K : ℤ√d) * (a * b)).re = K * (a * b).re := by
        rw [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
      have hre₂ : ((K : ℤ√d) * (r ^ 2 - n)).re = K * (r ^ 2 - n).re := by
        rw [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
      rw [hre₁, hre₂] at hre'
      exact mul_left_cancel₀ hK hre'
    · have him' := congrArg Zsqrtd.im hKmul
      have him₁ : ((K : ℤ√d) * (a * b)).im = K * (a * b).im := by
        rw [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
      have him₂ : ((K : ℤ√d) * (r ^ 2 - n)).im = K * (r ^ 2 - n).im := by
        rw [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
      rw [him₁, him₂] at him'
      exact mul_left_cancel₀ hK him'
  refine ⟨r, b, hcr, ?_⟩
  rw [hab_eq]
  ring

/-- General Euler-factor infinitude wrapper for factorizations $3 n = \lambda q$: given an infinite
parameter set $U \subseteq \mathbb{Z}[\sqrt{d}]$ where each $u \in U$ admits $v \in
\mathbb{Z}[\sqrt{d}]$ with $u v = \lambda$, $u + v q$ even in both coordinates, and an infinite
family $A$ solving $a + 2 r = (u + v q)/2$ and $a b + n = r^2$, there exist infinitely many
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{d}]$. -/
theorem infinite_isRingDiophantineTuple_four_of_factor_family {d : ℤ} (hd4 : d % 4 = 2)
    {n q lam : ℤ√d} (h3n : 3 * n = lam * q) {U : Set (ℤ√d)} (hU : U.Infinite)
    (hU_spec : ∀ u ∈ U, ∃ v : ℤ√d, u * v = lam ∧
      (u + v * q).re % 2 = 0 ∧ (u + v * q).im % 2 = 0 ∧
      ∃ A : Set (ℤ√d), A.Infinite ∧
        ∀ a ∈ A, ∃ r b : ℤ√d,
          a + 2 * r = ⟨(u + v * q).re / 2, (u + v * q).im / 2⟩ ∧ a * b + n = r ^ 2) :
    {S : Finset (ℤ√d) | S.IsRingDiophantineTuple n 4}.Infinite := by
  have := Zsqrtd.isDomain_of_not_isSquare (Zsqrtd.not_isSquare_of_emod_four_eq_two hd4)
  obtain ⟨u, huU, _, h1, h2⟩ :=
    Finset.exists_eulerFactor_of_infinite (μ := (1 : ℤ√d)) (lam := lam) (q := q) (n := n)
      one_ne_zero hU
  obtain ⟨v, huv, hre, him, A, hA_inf, hA_rel⟩ := hU_spec u huU
  let c : ℤ√d := ⟨(u + v * q).re / 2, (u + v * q).im / 2⟩
  let α : ℤ√d := ⟨(u - v * q).re / 2, (u - v * q).im / 2⟩
  have h2c : 2 * c = 1 * u + v * q := by
    apply Zsqrtd.ext
    · simp only [one_mul, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, c]; omega
    · simp only [one_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, c]; omega
  have h2α : 2 * α = u - v * q := by
    have hre' : (u - v * q).re % 2 = 0 := by
      simp only [Zsqrtd.re_add, Zsqrtd.re_sub] at hre ⊢; omega
    have him' : (u - v * q).im % 2 = 0 := by
      simp only [Zsqrtd.im_add, Zsqrtd.im_sub] at him ⊢; omega
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, α]; omega
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, α]; omega
  have h3n' : 3 * n = (c + α) * (c - α) := by
    have h4 : 4 * (3 * n) = 4 * ((c + α) * (c - α)) := by
      calc 4 * (3 * n)
        _ = 4 * (lam * q) := by rw [h3n]
        _ = 4 * ((u * v) * q) := by rw [huv]
        _ = (1 * u + v * q) ^ 2 - (u - v * q) ^ 2 := by ring
        _ = (2 * c) ^ 2 - (2 * α) ^ 2 := by rw [← h2c, ← h2α]
        _ = 4 * ((c + α) * (c - α)) := by ring
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ√d) ≠ 0) h4
  obtain ⟨hc, hc2⟩ := Finset.ne_zero_and_sq_ne_four_mul_of_eulerFactor huv h2c h1 h2
  exact Finset.infinite_isRingDiophantineTuple_four_of_euler h3n' hc hc2 hA_inf hA_rel

end Papers.arxiv_2302_04145
