/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amol Sasane, "On a Banach algebra of entire
   functions with a weighted Hadamard multiplication", arXiv:2303.05316,
   https://arxiv.org/abs/2303.05316, DOI: https://doi.org/10.1016/j.jmaa.2023.128000. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2303_05316.Basic
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.Ideal.Height

/-!
# Krull Dimension, Chain Conditions, and Coherence of $\mathcal{A}(\mathbf{p})$

This module formalizes Sections 8, 9, and 10 of Amol Sasane,
*On a Banach algebra of entire functions with a weighted Hadamard multiplication*
(`arXiv:2303.05316`, `6Entire_BA.tex`), together with formal
refutations and repairs for Erratum 3 (Proposition 8.2) and the proof-level discrepancy in
Theorem 8.3.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_05316`.

* `EntireHadamardAlgebra.indexOrder`: the index-order $m(f, k) \in \mathbb{N}\infty$,
  with `indexOrder_def`, `indexOrder_eq_top_iff`, `indexOrder_eq_zero_iff`, `le_indexOrder_iff`,
  `natCast_le_indexOrder_iff`, `indexOrder_eq_coe_iff`, `(P1)` (`min_indexOrder_le_add`), and
  `(P2)` (`max_indexOrder_le_mul`).
* `maximal_ideal_disjoint_empty_not_isPrime`,
  `exists_ideal_disjoint_empty_maximal_not_isPrime`,
  `isPrime_of_maximal_disjoint`, `exists_maximal_disjoint_isPrime`: Erratum 3
  refutation over $\mathbb{Z}$ with $M = \emptyset$ and $J = \bot$, and the sharp repaired
  Gillman–Jerison theorem requiring `M.Nonempty` and commutativity.
* `EntireHadamardAlgebra.dyadicFn`,
  `EntireHadamardAlgebra.dyadicBaseIdeal`,
  `EntireHadamardAlgebra.dyadicOrderIdeal`,
  `EntireHadamardAlgebra.dyadicOrderSet`: the dyadic index-order ideals $I_n$ and
  bounded-order sets $M_n$ (using `k : ℕ+` to prevent division-by-zero junk at $k = 0$), with
  strict inclusion monotonicity/antitonicity and `disjoint_dyadicOrderIdeal_dyadicOrderSet`.
* `EntireHadamardAlgebra.exists_mul_notMem_dyadicOrderSet`,
  `EntireHadamardAlgebra.not_disjoint_isPrime_dyadicOrderSet`,
  `EntireHadamardAlgebra.isIdempotentElem_dyadicFn`,
  `EntireHadamardAlgebra.dyadicOrderIdeal_sup_eq_top_of_notMem`: formal refutations of
  the multiplicative-closure and disjoint-sum claims in the source proof of Theorem 8.3.
* `EntireHadamardAlgebra.exists_strictMono_prime_chain`,
  `EntireHadamardAlgebra.exists_strictMono_primeSpectrum`,
  `EntireHadamardAlgebra.ringKrullDim_eq_top`: repaired construction under standard Lean axioms of
  arbitrary finite strictly increasing chains of prime ideals via
  `exists_maximal_disjoint_isPrime`, yielding `ringKrullDim (𝒜 p) = ⊤`.
* `EntireHadamardAlgebra.vanishingTailIdeal`,
  `EntireHadamardAlgebra.vanishingInitIdeal`,
  `EntireHadamardAlgebra.not_isNoetherianRing`,
  `EntireHadamardAlgebra.not_isArtinianRing`: strict ascending and descending ideal
  chains showing $\mathcal{A}(\mathbf{p})$ is neither Noetherian nor Artinian.
* `EntireHadamardAlgebra.not_isDomain`,
  `isCoherentRing_iff_exists_exact_seq`,
  `EntireHadamardAlgebra.annihilatorIndicator`,
  `EntireHadamardAlgebra.exists_annihilator_exact_seq`,
  `EntireHadamardAlgebra.instIsCoherentRing`: failure of `IsDomain`, exact-sequence
  characterization of `TauCeti.IsCoherentRing`, explicit annihilator exact sequence with $\chi$,
  and coherence of $\mathcal{A}(\mathbf{p})$.

## Source correspondence

* `6Entire_BA.tex`:
  - Section 8 (`\section{Krull dimension of $\calA(\bbp)$ is infinite}`, lines 836–1021):
    - Definition of index-order and `(P1)`–`(P2)` (lines 853–865): `indexOrder`,
      `min_indexOrder_le_add`, `max_indexOrder_le_mul`.
    - Proposition 8.2 (`\label{thm_GilmanJerison}`, lines 868–875):
      `maximal_ideal_disjoint_empty_not_isPrime`,
      `exists_ideal_disjoint_empty_maximal_not_isPrime`,
      `isPrime_of_maximal_disjoint`, `exists_maximal_disjoint_isPrime`.
    - Theorem 8.3 (`\label{theorem_Krull}`, lines 877–1021): `dyadicFn`, `dyadicBaseIdeal`,
      `dyadicOrderIdeal`, `dyadicOrderSet`, `exists_strictMono_prime_chain`,
      `exists_strictMono_primeSpectrum`, `ringKrullDim_eq_top`.
  - Section 9 (`\section{$\calA(\bbp)$ is neither Artinian nor Noetherian}`, lines 1025–1048):
    `vanishingTailIdeal`, `not_isNoetherianRing`, `vanishingInitIdeal`, `not_isArtinianRing`.
  - Section 10 (`\section{$\calA(\bbp)$ is a coherent ring}`, lines 1052–1133):
    `not_isDomain`, `isCoherentRing_iff_exists_exact_seq`, `annihilatorIndicator`,
    `exists_annihilator_exact_seq`, `instIsCoherentRing`.

## Formalization Notes

* **Erratum 3 (Proposition 8.2, lines 868–875)**: The literal
  statement omits `M.Nonempty` (and commutativity of $R$). When $M = \emptyset$ and $J = \bot$ over
  $\mathbb{Z}$, $M$ is vacuously multiplicatively closed and disjoint from $J$, and the unique
  maximal ideal disjoint from $M$ is $\top$, which is not prime
  (`maximal_ideal_disjoint_empty_not_isPrime`,
  `exists_ideal_disjoint_empty_maximal_not_isPrime`). Adding `M.Nonempty` and `[CommRing R]`
  yields the sharp theorem `exists_maximal_disjoint_isPrime`.
* **Proof erratum in Theorem 8.3 (lines 927–995)**: The source claims $M_n$ is multiplicatively
  closed by `(P2)` and constructs prime ideals $P_{N+1}$ disjoint from $M_{N+1}$ with
  $(I_N + P_{N+1}) \cap M_N = \emptyset$. In reality `(P2)` gives only a lower bound on
  index-order, $M_n$ is not multiplicatively closed (for $S = \{2^k : k \ge 1\}$, both $e_S$ and
  $1 - e_S$ lie in $M_n$ while $e_S * (1 - e_S) = 0 \notin M_n$), no prime ideal of
  $\mathcal{A}(\mathbf{p})$ is disjoint from $M_n$, and the idempotent $f_n \in I_n$ forces
  $I_n \sqcup P = \top$ for any prime ideal $P$ with $f_n \notin P$. The theorem itself
  (`ringKrullDim (𝒜 p) = ⊤`) remains true and is proved using
  `exists_maximal_disjoint_isPrime` applied to `finiteSupportIdeal` and `superExpFn`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2303_05316

namespace EntireHadamardAlgebra

/-! ### Index-order and properties `(P1)`–`(P2)` -/

section IndexOrder

variable {p : EntireWeight}

/-- The index-order $m(f, k) \in \mathbb{N}\infty$ of an index $k$ for
$f \in \mathcal{A}(\mathbf{p})$, equal to the least $m \in \mathbb{N}$ with
$\widehat{f}(k + m) \neq 0$, or $\top$ if $\widehat{f}(k + m) = 0$ for all $m \in \mathbb{N}$. -/
noncomputable def indexOrder (f : 𝒜 p) (k : ℕ) : ℕ∞ := by
  classical
  exact if h : ∃ m : ℕ, f.coeff (k + m) ≠ 0 then (Nat.find h : ℕ∞) else ⊤

private lemma nat_find_indep {P : ℕ → Prop} (instA instB : DecidablePred P)
    (h : ∃ m : ℕ, P m) : @Nat.find P instA h = @Nat.find P instB h :=
  le_antisymm (@Nat.find_min' P instA h _ (@Nat.find_spec P instB h))
    (@Nat.find_min' P instB h _ (@Nat.find_spec P instA h))

/-- Definitional characterization of `indexOrder f k`. -/
theorem indexOrder_def (f : 𝒜 p) (k : ℕ)
    [inst1 : Decidable (∃ m : ℕ, f.coeff (k + m) ≠ 0)]
    [inst2 : DecidablePred fun m : ℕ ↦ f.coeff (k + m) ≠ 0] :
    indexOrder f k =
      if h : ∃ m : ℕ, f.coeff (k + m) ≠ 0 then (Nat.find h : ℕ∞) else ⊤ := by
  by_cases h : ∃ m : ℕ, f.coeff (k + m) ≠ 0
  · rw [indexOrder]
    split_ifs
    rw [Nat.cast_inj]
    exact nat_find_indep _ inst2 h
  · rw [indexOrder]
    split_ifs
    rfl

/-- `indexOrder f k = ⊤` iff all Taylor coefficients of `f` from index `k` onward vanish. -/
@[simp, grind =]
theorem indexOrder_eq_top_iff (f : 𝒜 p) (k : ℕ) :
    indexOrder f k = ⊤ ↔ ∀ m : ℕ, f.coeff (k + m) = 0 := by
  classical
  rw [indexOrder_def]
  split_ifs with h
  · simp only [ENat.natCast_ne_top, false_iff, not_forall]
    exact h
  · simpa using h

/-- `indexOrder f k = 0` iff the `k`-th Taylor coefficient of `f` is nonzero. -/
@[simp, grind =]
theorem indexOrder_eq_zero_iff (f : 𝒜 p) (k : ℕ) :
    indexOrder f k = 0 ↔ f.coeff k ≠ 0 := by
  classical
  rw [indexOrder_def]
  split_ifs with h
  · rw [Nat.cast_eq_zero, Nat.find_eq_zero]
    simp
  · refine ⟨fun htop ↦ absurd htop (by simp), fun hk ↦ ?_⟩
    exact absurd ⟨0, by simpa using hk⟩ h

/-- Lower-bound characterization of `indexOrder` in `ℕ∞`: `n ≤ indexOrder f k` iff
`f.coeff (k + ℓ) = 0` for all `ℓ : ℕ` with `(ℓ : ℕ∞) < n`. -/
theorem le_indexOrder_iff (f : 𝒜 p) (k : ℕ) (n : ℕ∞) :
    n ≤ indexOrder f k ↔ ∀ ℓ : ℕ, (ℓ : ℕ∞) < n → f.coeff (k + ℓ) = 0 := by
  classical
  rw [indexOrder_def]
  split_ifs with h
  · constructor
    · intro hn ℓ hℓ
      have hlt : ℓ < Nat.find h := Nat.cast_lt.mp (hℓ.trans_le hn)
      exact not_not.mp (Nat.find_min h hlt)
    · intro hzero
      cases n with
      | top =>
        obtain ⟨m, hm⟩ := h
        exact absurd (hzero m (ENat.natCast_lt_top m)) hm
      | coe m =>
        rw [Nat.cast_le]
        refine le_of_not_gt fun hlt ↦ ?_
        exact Nat.find_spec h (hzero _ (Nat.cast_lt.mpr hlt))
  · simp only [le_top, true_iff]
    intro ℓ _
    by_contra hne
    exact h ⟨ℓ, hne⟩

/-- Finite lower-bound characterization of `indexOrder`. -/
theorem natCast_le_indexOrder_iff (f : 𝒜 p) (k n : ℕ) :
    (n : ℕ∞) ≤ indexOrder f k ↔ ∀ ℓ < n, f.coeff (k + ℓ) = 0 := by
  rw [le_indexOrder_iff]
  simp [Nat.cast_lt]

/-- Any offset strictly below `indexOrder f k` has vanishing Taylor coefficient. -/
theorem coeff_eq_zero_of_lt_indexOrder {f : 𝒜 p} {k ℓ : ℕ}
    (hℓ : (ℓ : ℕ∞) < indexOrder f k) : f.coeff (k + ℓ) = 0 :=
  (le_indexOrder_iff f k (indexOrder f k)).mp le_rfl ℓ hℓ

/-- Characterization of `indexOrder f k = (n : ℕ∞)` for finite `n : ℕ`. -/
theorem indexOrder_eq_coe_iff (f : 𝒜 p) (k n : ℕ) :
    indexOrder f k = n ↔ f.coeff (k + n) ≠ 0 ∧ ∀ ℓ < n, f.coeff (k + ℓ) = 0 := by
  constructor
  · intro h
    have hle : (n : ℕ∞) ≤ indexOrder f k := h.ge
    refine ⟨fun hk ↦ ?_, (natCast_le_indexOrder_iff f k n).mp hle⟩
    have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ indexOrder f k := by
      refine (natCast_le_indexOrder_iff f k (n + 1)).mpr fun ℓ hℓ ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | rfl
      · exact (natCast_le_indexOrder_iff f k n).mp hle ℓ hlt
      · exact hk
    rw [h, Nat.cast_le] at hsucc
    omega
  · rintro ⟨hk, hzero⟩
    classical
    rw [indexOrder_def]
    split_ifs with h
    · rw [Nat.cast_inj]
      exact le_antisymm (Nat.find_min' h hk)
        (le_of_not_gt fun hlt ↦ Nat.find_spec h (hzero _ hlt))
    · exact absurd ⟨n, hk⟩ h

/-- Every index has index-order `⊤` for `0 : 𝒜 p`. -/
@[simp]
theorem indexOrder_zero (k : ℕ) : indexOrder (0 : 𝒜 p) k = ⊤ :=
  (indexOrder_eq_top_iff 0 k).mpr fun _ ↦ coeff_zero _

/-- Every index has index-order `0` for `1 : 𝒜 p`. -/
@[simp]
theorem indexOrder_one (k : ℕ) : indexOrder (1 : 𝒜 p) k = 0 :=
  (indexOrder_eq_zero_iff 1 k).mpr (by
    rw [coeff_one]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (p.ne_zero k)))

/-- Property `(P1)`: $\min\{m(f, k), m(g, k)\} \le m(f + g, k)$. -/
theorem min_indexOrder_le_add (f g : 𝒜 p) (k : ℕ) :
    min (indexOrder f k) (indexOrder g k) ≤ indexOrder (f + g) k := by
  rw [le_indexOrder_iff]
  intro ℓ hℓ
  rw [lt_min_iff] at hℓ
  rw [coeff_add, coeff_eq_zero_of_lt_indexOrder hℓ.1, coeff_eq_zero_of_lt_indexOrder hℓ.2,
    add_zero]

/-- Property `(P2)`: $\max\{m(f, k), m(g, k)\} \le m(f \ast g, k)$. -/
theorem max_indexOrder_le_mul (f g : 𝒜 p) (k : ℕ) :
    max (indexOrder f k) (indexOrder g k) ≤ indexOrder (f * g) k := by
  refine max_le ?_ ?_
  · rw [le_indexOrder_iff]
    intro ℓ hℓ
    rw [coeff_mul, coeff_eq_zero_of_lt_indexOrder hℓ, mul_zero, zero_mul]
  · rw [le_indexOrder_iff]
    intro ℓ hℓ
    rw [coeff_mul, coeff_eq_zero_of_lt_indexOrder hℓ, mul_zero]

end IndexOrder

end EntireHadamardAlgebra

/-! ### Erratum 3: Gillman–Jerison prime extension theorem -/

section GillmanJerison

/-- Over $\mathbb{Z}$, with $M = \emptyset$ and $J = \bot$, any maximal ideal containing $J$ and
disjoint from $M$ equals $\top$ and is therefore not prime. -/
theorem maximal_ideal_disjoint_empty_not_isPrime {P : Ideal ℤ}
    (hP : Maximal (fun Q : Ideal ℤ ↦ (⊥ : Ideal ℤ) ≤ Q ∧ Disjoint (Q : Set ℤ) ∅) P) :
    ¬ P.IsPrime := by
  intro hprime
  have htop : (⊤ : Ideal ℤ) ≤ P := hP.le_of_ge ⟨bot_le, Set.disjoint_empty _⟩ le_top
  exact hprime.ne_top (top_le_iff.mp htop)

/-- Over $\mathbb{Z}$, the empty set is multiplicatively closed and disjoint from $\bot$, yet there
exists a maximal ideal disjoint from $\emptyset$ that fails to be prime. -/
theorem exists_ideal_disjoint_empty_maximal_not_isPrime :
    (∀ a ∈ (∅ : Set ℤ), ∀ b ∈ (∅ : Set ℤ), a * b ∈ (∅ : Set ℤ)) ∧
      Disjoint ((⊥ : Ideal ℤ) : Set ℤ) ∅ ∧
      ∃ P : Ideal ℤ,
        Maximal (fun Q : Ideal ℤ ↦ (⊥ : Ideal ℤ) ≤ Q ∧ Disjoint (Q : Set ℤ) ∅) P ∧
          ¬ P.IsPrime := by
  refine ⟨fun _ ha ↦ False.elim ha, Set.disjoint_empty _, ⊤, ?_, ?_⟩
  · exact ⟨⟨bot_le, Set.disjoint_empty _⟩, fun _ _ _ ↦ le_top⟩
  · exact fun h ↦ h.ne_top rfl

/-- In a commutative ring, any ideal maximal among ideals containing $J$ and disjoint from a
nonempty multiplicatively closed set $M$ is necessarily prime. -/
theorem isPrime_of_maximal_disjoint {R : Type*} [CommRing R] {J P : Ideal R} {M : Set R}
    (hM_ne : M.Nonempty) (hM_mul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M)
    (hP : Maximal (fun Q : Ideal R ↦ J ≤ Q ∧ Disjoint (Q : Set R) M) P) : P.IsPrime where
  ne_top' := by
    rintro rfl
    obtain ⟨m, hm⟩ := hM_ne
    exact Set.disjoint_left.mp hP.prop.2 (Submodule.mem_top : m ∈ (⊤ : Ideal R)) hm
  mem_or_mem' {x y} hxy := by
    by_contra! hnot
    have hPx : P < P ⊔ Ideal.span {x} := Submodule.lt_sup_iff_notMem.mpr hnot.1
    have hPy : P < P ⊔ Ideal.span {y} := Submodule.lt_sup_iff_notMem.mpr hnot.2
    have hnx : ¬ Disjoint ((P ⊔ Ideal.span {x} : Ideal R) : Set R) M := fun hdisj ↦
      hPx.not_ge (hP.le_of_ge ⟨hP.prop.1.trans le_sup_left, hdisj⟩ hPx.le)
    have hny : ¬ Disjoint ((P ⊔ Ideal.span {y} : Ideal R) : Set R) M := fun hdisj ↦
      hPy.not_ge (hP.le_of_ge ⟨hP.prop.1.trans le_sup_left, hdisj⟩ hPy.le)
    simp only [Set.not_disjoint_iff, SetLike.mem_coe, Submodule.mem_sup,
      Ideal.mem_span_singleton] at hnx hny
    obtain ⟨m₁, ⟨p₁, hp₁, _, ⟨r₁, rfl⟩, hm₁eq⟩, hm₁⟩ := hnx
    obtain ⟨m₂, ⟨p₂, hp₂, _, ⟨r₂, rfl⟩, hm₂eq⟩, hm₂⟩ := hny
    have hprod : m₁ * m₂ ∈ P := by
      rw [← hm₁eq, ← hm₂eq]
      have hcalc : (p₁ + x * r₁) * (p₂ + y * r₂) =
          p₁ * (p₂ + y * r₂) + (x * r₁) * p₂ + (r₁ * r₂) * (x * y) := by ring
      rw [hcalc]
      exact P.add_mem (P.add_mem (P.mul_mem_right _ hp₁) (P.mul_mem_left _ hp₂))
        (P.mul_mem_left _ hxy)
    exact Set.disjoint_left.mp hP.prop.2 hprod (hM_mul m₁ hm₁ m₂ hm₂)

/-- Sharp repaired Gillman–Jerison theorem: in a commutative ring $R$, if $J$ is an ideal and $M$
is a nonempty multiplicatively closed subset disjoint from $J$, then there exists an ideal $P$
maximal among ideals containing $J$ and disjoint from $M$, and every such $P$ is prime. -/
theorem exists_maximal_disjoint_isPrime {R : Type*} [CommRing R] {J : Ideal R} {M : Set R}
    (hM_ne : M.Nonempty) (hM_mul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M)
    (hJM : Disjoint (J : Set R) M) :
    ∃ P : Ideal R, Maximal (fun Q : Ideal R ↦ J ≤ Q ∧ Disjoint (Q : Set R) M) P ∧ P.IsPrime := by
  obtain ⟨P, hP⟩ := zorn_le₀ {Q : Ideal R | J ≤ Q ∧ Disjoint (Q : Set R) M} fun c hc hchain ↦ by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨J, ⟨le_rfl, hJM⟩, fun _ hz ↦ False.elim hz⟩
    · obtain ⟨Q₀, hQ₀⟩ := hne
      have : Nonempty c := ⟨⟨Q₀, hQ₀⟩⟩
      refine ⟨sSup c, ⟨(hc hQ₀).1.trans (le_sSup hQ₀), ?_⟩, fun Q hQc ↦ le_sSup hQc⟩
      refine Set.disjoint_left.mpr fun x hx hxM ↦ ?_
      have hx' : x ∈ ⨆ Q : c, Q.1 := by rwa [← sSup_eq_iSup']
      obtain ⟨⟨Q, hQc⟩, hxQ⟩ :=
        (Submodule.mem_iSup_of_directed (fun Q : c ↦ Q.1) hchain.directed).mp hx'
      exact Set.disjoint_left.mp (hc hQc).2 hxQ hxM
  exact ⟨P, hP, isPrime_of_maximal_disjoint hM_ne hM_mul hP⟩

end GillmanJerison

namespace EntireHadamardAlgebra

/-! ### Dyadic index-order ideals, bounded-order sets, and Theorem 8.3 proof erratum -/

section DyadicConstruction

variable {p : EntireWeight}

private lemma bddAbove_indicator_inv_weight (p : EntireWeight) (S : Set ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      p.weight m * ‖S.indicator (fun k ↦ (p.weight k : ℂ)⁻¹) m‖) := by
  classical
  refine ⟨1, fun _ ⟨m, hm⟩ ↦ ?_⟩
  rw [← hm]; dsimp only
  rw [Set.indicator_apply]
  split_ifs
  · have hpos : 0 < p.weight m := p.pos m
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
  · simp

/-- Boundedness of weighted coefficients of `dyadicFn p n`. -/
theorem bddAbove_dyadicFn (p : EntireWeight) (n : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      p.weight m * ‖({m : ℕ | ¬ ∃ k : ℕ, ∃ ℓ ≤ k ^ (n + 1), m = 2 ^ k + ℓ}.indicator
        (fun k ↦ (p.weight k : ℂ)⁻¹) m)‖) :=
  bddAbove_indicator_inv_weight p _

/-- The dyadic test function $f_n \in \mathcal{A}(\mathbf{p})$ with $\widehat{f_n}(2^k + \ell) = 0$
for $0 \le \ell \le k^{n+1}$ and $\widehat{f_n}(m) = \mathbf{p}(m)^{-1}$ otherwise. -/
noncomputable def dyadicFn (p : EntireWeight) (n : ℕ) : 𝒜 p :=
  ofSeq
    ({m : ℕ | ¬ ∃ k : ℕ, ∃ ℓ ≤ k ^ (n + 1), m = 2 ^ k + ℓ}.indicator
      fun m ↦ (p.weight m : ℂ)⁻¹)
    (bddAbove_dyadicFn p n)

/-- Definitional expansion of `dyadicFn`. -/
theorem dyadicFn_def (p : EntireWeight) (n : ℕ) :
    dyadicFn p n =
      ofSeq
        ({m : ℕ | ¬ ∃ k : ℕ, ∃ ℓ ≤ k ^ (n + 1), m = 2 ^ k + ℓ}.indicator
          fun m ↦ (p.weight m : ℂ)⁻¹)
        (bddAbove_dyadicFn p n) := rfl

/-- Value of `(dyadicFn p n).coeff m` when `m` lies in one of the vanishing blocks
`[2 ^ k, 2 ^ k + k ^ (n + 1)]`. -/
theorem coeff_dyadicFn_of_mem (p : EntireWeight) {n m : ℕ}
    (hm : ∃ k : ℕ, ∃ ℓ ≤ k ^ (n + 1), m = 2 ^ k + ℓ) :
    (dyadicFn p n).coeff m = 0 := by
  rw [dyadicFn_def, coeff_ofSeq]
  exact Set.indicator_of_notMem (not_not.mpr hm) _

/-- Value of `(dyadicFn p n).coeff m` outside the vanishing blocks. -/
theorem coeff_dyadicFn_of_notMem (p : EntireWeight) {n m : ℕ}
    (hm : ¬ ∃ k : ℕ, ∃ ℓ ≤ k ^ (n + 1), m = 2 ^ k + ℓ) :
    (dyadicFn p n).coeff m = (p.weight m : ℂ)⁻¹ := by
  rw [dyadicFn_def, coeff_ofSeq]
  exact Set.indicator_of_mem hm _

private lemma eventually_pow_add_one_lt_two_pow (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, k ^ d + 1 < 2 ^ k := by
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ d / (2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hlim.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop 2] with k hk h2
  have hk2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : (k : ℝ) ^ d < (1 / 4 : ℝ) * (2 : ℝ) ^ k := (div_lt_iff₀ hk2pos).mp hk
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h2
    exact_mod_cast this
  have hreal : ((k ^ d + 1 : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- Explicit index-order lower bound
`(k ^ (n + 1) + 1 : ℕ∞) ≤ indexOrder (dyadicFn p n) (2 ^ k)`. -/
theorem le_indexOrder_dyadicFn (p : EntireWeight) (n k : ℕ) :
    ((k ^ (n + 1) + 1 : ℕ) : ℕ∞) ≤ indexOrder (dyadicFn p n) (2 ^ k) := by
  rw [natCast_le_indexOrder_iff]
  intro ℓ hℓ
  exact coeff_dyadicFn_of_mem p ⟨k, ℓ, Nat.lt_succ_iff.mp hℓ, rfl⟩

/-- Eventually in `k`, `indexOrder (dyadicFn p n) (2 ^ k)` equals `k ^ (n + 1) + 1`. -/
theorem eventually_indexOrder_dyadicFn (p : EntireWeight) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, indexOrder (dyadicFn p n) (2 ^ k) = ((k ^ (n + 1) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_pow_add_one_lt_two_pow (n + 1))
  let B : ℕ := Finset.sup (Finset.range K₀) (fun j ↦ 2 ^ j + j ^ (n + 1))
  refine eventually_atTop.mpr ⟨max (K₀ + 1) (B + 1), fun k hk ↦ ?_⟩
  have hkK₀ : K₀ ≤ k := by omega
  have hkB : B < k := by omega
  rw [indexOrder_eq_coe_iff]
  refine ⟨?_, fun ℓ hℓ ↦ coeff_dyadicFn_of_mem p ⟨k, ℓ, Nat.lt_succ_iff.mp hℓ, rfl⟩⟩
  have hnot : ¬ ∃ j : ℕ, ∃ ℓ ≤ j ^ (n + 1), 2 ^ k + (k ^ (n + 1) + 1) = 2 ^ j + ℓ := by
    rintro ⟨j, ℓ, hℓ, heq⟩
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · by_cases hjK₀ : j < K₀
      · have hleB : 2 ^ j + j ^ (n + 1) ≤ B :=
          Finset.le_sup (f := fun i ↦ 2 ^ i + i ^ (n + 1)) (Finset.mem_range.mpr hjK₀)
        have hlt2k : B < 2 ^ k := hkB.trans Nat.lt_two_pow_self
        omega
      · have hjge : K₀ ≤ j := Nat.le_of_not_lt hjK₀
        have hjpow : j ^ (n + 1) + 1 < 2 ^ j := hK₀ j hjge
        have h2j_le : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hjk
        have hpow_succ : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
        omega
    · omega
    · have hkpow : k ^ (n + 1) + 1 < 2 ^ k := hK₀ k hkK₀
      have h2k_le : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hjk
      have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      omega
  rw [coeff_dyadicFn_of_notMem p hnot]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (p.ne_zero _))

/-- Every index `2 ^ k` has finite index-order for `dyadicFn p n`. -/
theorem indexOrder_dyadicFn_lt_top (p : EntireWeight) (n k : ℕ) :
    indexOrder (dyadicFn p n) (2 ^ k) < ⊤ := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_indexOrder_dyadicFn p n)
  let k' := max k K
  have hk' : indexOrder (dyadicFn p n) (2 ^ k') = ((k' ^ (n + 1) + 1 : ℕ) : ℕ∞) :=
    hK k' (le_max_right _ _)
  have hne : (dyadicFn p n).coeff (2 ^ k' + (k' ^ (n + 1) + 1)) ≠ 0 :=
    ((indexOrder_eq_coe_iff (dyadicFn p n) (2 ^ k') (k' ^ (n + 1) + 1)).mp hk').1
  have h2le : 2 ^ k ≤ 2 ^ k' := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  let d := (2 ^ k' + (k' ^ (n + 1) + 1)) - 2 ^ k
  have hsum : 2 ^ k + d = 2 ^ k' + (k' ^ (n + 1) + 1) := by omega
  have hle : indexOrder (dyadicFn p n) (2 ^ k) ≤ (d : ℕ∞) := by
    by_contra hgt
    rw [not_le] at hgt
    exact hne (hsum ▸ coeff_eq_zero_of_lt_indexOrder hgt)
  exact hle.trans_lt (ENat.natCast_lt_top d)

/-- The ideal
$I = \{f \in \mathcal{A}(\mathbf{p}) : \exists k_0,\, \forall k > k_0,\, \widehat{f}(2^k) = 0\}$. -/
def dyadicBaseIdeal (p : EntireWeight) : Ideal (𝒜 p) where
  carrier := {f : 𝒜 p | ∃ k₀ : ℕ, ∀ k > k₀, f.coeff (2 ^ k) = 0}
  zero_mem' := ⟨0, fun _ _ ↦ coeff_zero _⟩
  add_mem' {f g} hf hg := by
    obtain ⟨k₁, hk₁⟩ := hf
    obtain ⟨k₂, hk₂⟩ := hg
    refine ⟨max k₁ k₂, fun k hk ↦ ?_⟩
    rw [coeff_add, hk₁ k (lt_of_le_of_lt (le_max_left _ _) hk),
      hk₂ k (lt_of_le_of_lt (le_max_right _ _) hk), add_zero]
  smul_mem' c f hf := by
    obtain ⟨k₀, hk₀⟩ := hf
    refine ⟨k₀, fun k hk ↦ ?_⟩
    change (c * f).coeff (2 ^ k) = 0
    rw [coeff_mul, hk₀ k hk, mul_zero]

/-- Membership characterization for `dyadicBaseIdeal p`. -/
@[simp, grind =]
theorem mem_dyadicBaseIdeal_iff (p : EntireWeight) (f : 𝒜 p) :
    f ∈ dyadicBaseIdeal p ↔ ∃ k₀ : ℕ, ∀ k > k₀, f.coeff (2 ^ k) = 0 := Iff.rfl

/-- The dyadic index-order ideal $I_n = \{f \in I : \lim_{k \to \infty} m(f, 2^k) / k^n = \infty\}$,
formulated without division-by-zero or extended-real junk as eventual domination of `C * k ^ n`. -/
def dyadicOrderIdeal (p : EntireWeight) (n : ℕ) : Ideal (𝒜 p) where
  carrier := {f : 𝒜 p | f ∈ dyadicBaseIdeal p ∧
    ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ((C * k ^ n : ℕ) : ℕ∞) ≤ indexOrder f (2 ^ k)}
  zero_mem' := ⟨zero_mem _, fun C ↦ Eventually.of_forall fun k ↦ by simp⟩
  add_mem' {f g} hf hg := by
    refine ⟨add_mem hf.1 hg.1, fun C ↦ ?_⟩
    filter_upwards [hf.2 C, hg.2 C] with k hfk hgk
    exact (le_min hfk hgk).trans (min_indexOrder_le_add f g (2 ^ k))
  smul_mem' c f hf := by
    refine ⟨Ideal.mul_mem_left _ c hf.1, fun C ↦ ?_⟩
    filter_upwards [hf.2 C] with k hfk
    exact hfk.trans ((le_max_right _ _).trans (max_indexOrder_le_mul c f (2 ^ k)))

/-- Membership characterization for `dyadicOrderIdeal p n`. -/
@[simp, grind =]
theorem mem_dyadicOrderIdeal_iff (p : EntireWeight) (n : ℕ) (f : 𝒜 p) :
    f ∈ dyadicOrderIdeal p n ↔ f ∈ dyadicBaseIdeal p ∧
      ∀ C : ℕ, ∀ᶠ k : ℕ in atTop, ((C * k ^ n : ℕ) : ℕ∞) ≤ indexOrder f (2 ^ k) := Iff.rfl

/-- The dyadic bounded-order set $M_n = \{f \in \mathcal{A}(\mathbf{p}) :
\sup_{k \in \mathbb{N}_+} m(f, 2^k) / k^n < \infty\}$, indexed over `k : ℕ+` so `k ^ n ≥ 1`
without division-by-zero junk at `k = 0`. -/
def dyadicOrderSet (p : EntireWeight) (n : ℕ) : Set (𝒜 p) :=
  {f : 𝒜 p | ∃ C : ℕ, ∀ k : ℕ+, indexOrder f (2 ^ (k : ℕ)) ≤ ((C * (k : ℕ) ^ n : ℕ) : ℕ∞)}

/-- Membership characterization for `dyadicOrderSet p n`. -/
@[simp, grind =]
theorem mem_dyadicOrderSet_iff (p : EntireWeight) (n : ℕ) (f : 𝒜 p) :
    f ∈ dyadicOrderSet p n ↔
      ∃ C : ℕ, ∀ k : ℕ+, indexOrder f (2 ^ (k : ℕ)) ≤ ((C * (k : ℕ) ^ n : ℕ) : ℕ∞) := Iff.rfl

/-- The multiplicative identity `1` belongs to `dyadicOrderSet p n`. -/
theorem one_mem_dyadicOrderSet (p : EntireWeight) (n : ℕ) :
    (1 : 𝒜 p) ∈ dyadicOrderSet p n :=
  ⟨0, fun k ↦ by simp⟩

/-- The function `dyadicFn p n` belongs to `dyadicOrderIdeal p n`. -/
theorem dyadicFn_mem_dyadicOrderIdeal (p : EntireWeight) (n : ℕ) :
    dyadicFn p n ∈ dyadicOrderIdeal p n := by
  refine ⟨⟨0, fun k _ ↦ coeff_dyadicFn_of_mem p ⟨k, 0, Nat.zero_le _, by simp⟩⟩, fun C ↦ ?_⟩
  filter_upwards [eventually_ge_atTop C] with k hk
  refine le_trans ?_ (le_indexOrder_dyadicFn p n k)
  rw [Nat.cast_le]
  calc
    C * k ^ n ≤ k * k ^ n := Nat.mul_le_mul_right _ hk
    _ = k ^ (n + 1) := by rw [pow_succ']
    _ ≤ k ^ (n + 1) + 1 := Nat.le_succ _

/-- The function `dyadicFn p n` does not belong to `dyadicOrderIdeal p (n + 1)`. -/
theorem dyadicFn_notMem_dyadicOrderIdeal_succ (p : EntireWeight) (n : ℕ) :
    dyadicFn p n ∉ dyadicOrderIdeal p (n + 1) := by
  intro hmem
  have h2 := hmem.2 2
  obtain ⟨k, hk1, hk2, hk3⟩ := (h2.and ((eventually_indexOrder_dyadicFn p n).and
    (eventually_ge_atTop 2))).exists
  rw [hk2, Nat.cast_le] at hk1
  have hkpow : 2 ≤ k ^ (n + 1) := hk3.trans (Nat.le_self_pow (Nat.succ_ne_zero n) k)
  omega

/-- Antitonicity `dyadicOrderIdeal p (n + 1) ≤ dyadicOrderIdeal p n`. -/
theorem dyadicOrderIdeal_anti (p : EntireWeight) : Antitone (dyadicOrderIdeal p) := by
  refine antitone_nat_of_succ_le fun n f hf ↦ ⟨hf.1, fun C ↦ ?_⟩
  filter_upwards [hf.2 C, eventually_ge_atTop 1] with k hfk hk1
  refine le_trans ?_ hfk
  rw [Nat.cast_le]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_right hk1 (Nat.le_succ n))

/-- Strict inclusion chain $I_{n+1} \subsetneq I_n$ for `dyadicOrderIdeal`. -/
theorem strictAnti_dyadicOrderIdeal (p : EntireWeight) : StrictAnti (dyadicOrderIdeal p) :=
  strictAnti_nat_of_succ_lt fun n ↦
    lt_of_le_of_ne (dyadicOrderIdeal_anti p (Nat.le_succ n)) fun heq ↦
      dyadicFn_notMem_dyadicOrderIdeal_succ p n (heq ▸ dyadicFn_mem_dyadicOrderIdeal p n)

/-- The function `dyadicFn p n` belongs to `dyadicOrderSet p (n + 1)`. -/
theorem dyadicFn_mem_dyadicOrderSet_succ (p : EntireWeight) (n : ℕ) :
    dyadicFn p n ∈ dyadicOrderSet p (n + 1) := by
  classical
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_indexOrder_dyadicFn p n)
  let topFin : Finset ℕ := Finset.Icc 1 K
  let C₀ : ℕ := topFin.sup fun j ↦
    ENat.lift (indexOrder (dyadicFn p n) (2 ^ j)) (indexOrder_dyadicFn_lt_top p n j)
  refine ⟨max 2 C₀, fun k ↦ ?_⟩
  by_cases hk : K ≤ (k : ℕ)
  · rw [hK (k : ℕ) hk, Nat.cast_le]
    have hkpow : 1 ≤ (k : ℕ) ^ (n + 1) := Nat.one_le_pow _ _ k.pos
    calc
      (k : ℕ) ^ (n + 1) + 1 ≤ 2 * (k : ℕ) ^ (n + 1) := by omega
      _ ≤ max 2 C₀ * (k : ℕ) ^ (n + 1) := Nat.mul_le_mul_right _ (le_max_left _ _)
  · have hmem : (k : ℕ) ∈ topFin := Finset.mem_Icc.mpr ⟨k.pos, by omega⟩
    have hlt : indexOrder (dyadicFn p n) (2 ^ (k : ℕ)) < ⊤ :=
      indexOrder_dyadicFn_lt_top p n k
    have huntop : ENat.lift (indexOrder (dyadicFn p n) (2 ^ (k : ℕ))) hlt ≤ C₀ :=
      Finset.le_sup (f := fun j ↦
        ENat.lift (indexOrder (dyadicFn p n) (2 ^ j)) (indexOrder_dyadicFn_lt_top p n j)) hmem
    rw [← ENat.lift_le_iff (h := hlt)]
    have hkpow : 1 ≤ (k : ℕ) ^ (n + 1) := Nat.one_le_pow _ _ k.pos
    calc
      ENat.lift (indexOrder (dyadicFn p n) (2 ^ (k : ℕ))) hlt ≤ C₀ := huntop
      _ ≤ max 2 C₀ := le_max_right _ _
      _ = max 2 C₀ * 1 := (mul_one _).symm
      _ ≤ max 2 C₀ * (k : ℕ) ^ (n + 1) := Nat.mul_le_mul_left _ hkpow

/-- The function `dyadicFn p n` does not belong to `dyadicOrderSet p n`. -/
theorem dyadicFn_notMem_dyadicOrderSet (p : EntireWeight) (n : ℕ) :
    dyadicFn p n ∉ dyadicOrderSet p n := by
  rintro ⟨C, hC⟩
  let k : ℕ+ := ⟨C + 1, Nat.succ_pos C⟩
  have hk := (le_indexOrder_dyadicFn p n k).trans (hC k)
  rw [Nat.cast_le] at hk
  have hlt : C * (k : ℕ) ^ n < (k : ℕ) ^ (n + 1) + 1 := by
    calc
      C * (k : ℕ) ^ n < (C + 1) * (k : ℕ) ^ n :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (Nat.pow_pos k.pos)
      _ = (k : ℕ) ^ (n + 1) := by rw [pow_succ']; rfl
      _ < (k : ℕ) ^ (n + 1) + 1 := Nat.lt_succ_self _
  omega

/-- Monotonicity `dyadicOrderSet p n ⊆ dyadicOrderSet p (n + 1)`. -/
theorem dyadicOrderSet_mono (p : EntireWeight) : Monotone (dyadicOrderSet p) := by
  refine monotone_nat_of_le_succ fun n f ⟨C, hC⟩ ↦ ⟨C, fun k ↦ (hC k).trans ?_⟩
  rw [Nat.cast_le]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_right k.pos (Nat.le_succ n))

/-- Strict inclusion chain $M_n \subsetneq M_{n+1}$ for `dyadicOrderSet`. -/
theorem strictMono_dyadicOrderSet (p : EntireWeight) : StrictMono (dyadicOrderSet p) :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_of_le_of_ne (dyadicOrderSet_mono p (Nat.le_succ n)) fun heq ↦
      dyadicFn_notMem_dyadicOrderSet p n (heq ▸ dyadicFn_mem_dyadicOrderSet_succ p n)

/-- The ideal $I_n$ and bounded-order set $M_n$ are disjoint. -/
theorem disjoint_dyadicOrderIdeal_dyadicOrderSet (p : EntireWeight) (n : ℕ) :
    Disjoint (dyadicOrderIdeal p n : Set (𝒜 p)) (dyadicOrderSet p n) := by
  refine Set.disjoint_left.mpr fun f hfI ⟨C, hC⟩ ↦ ?_
  obtain ⟨k, hk⟩ := (hfI.2 (C + 1)).and (eventually_ge_atTop 1) |>.exists
  let kp : ℕ+ := ⟨k, hk.2⟩
  have hle : (((C + 1) * k ^ n : ℕ) : ℕ∞) ≤ ((C * k ^ n : ℕ) : ℕ∞) :=
    hk.1.trans (hC kp)
  rw [Nat.cast_le] at hle
  have hkpos : 0 < k ^ n := Nat.pow_pos hk.2
  nlinarith

/-- The intersection $I_n \cap M_{n+1}$ is nonempty (witnessed by `dyadicFn p n`). -/
theorem nonempty_dyadicOrderIdeal_inter_dyadicOrderSet_succ (p : EntireWeight) (n : ℕ) :
    ((dyadicOrderIdeal p n : Set (𝒜 p)) ∩ dyadicOrderSet p (n + 1)).Nonempty :=
  ⟨dyadicFn p n, dyadicFn_mem_dyadicOrderIdeal p n, dyadicFn_mem_dyadicOrderSet_succ p n⟩

private lemma bddAbove_dyadicParity (p : EntireWeight) :
    BddAbove (Set.range fun m : ℕ ↦
      p.weight m * ‖({m : ℕ | ∃ k : ℕ+, m = 2 ^ (k : ℕ)}.indicator
        (fun j ↦ (p.weight j : ℂ)⁻¹) m)‖) :=
  bddAbove_indicator_inv_weight p _

private noncomputable def dyadicParityIdempotent (p : EntireWeight) : 𝒜 p :=
  ofSeq ({m : ℕ | ∃ k : ℕ+, m = 2 ^ (k : ℕ)}.indicator fun m ↦ (p.weight m : ℂ)⁻¹)
    (bddAbove_dyadicParity p)

private lemma coeff_dyadicParityIdempotent_of_mem (p : EntireWeight) (k : ℕ+) :
    (dyadicParityIdempotent p).coeff (2 ^ (k : ℕ)) = (p.weight (2 ^ (k : ℕ)) : ℂ)⁻¹ := by
  rw [dyadicParityIdempotent, coeff_ofSeq]
  exact Set.indicator_of_mem (by simp) _

private lemma coeff_dyadicParityIdempotent_of_notMem (p : EntireWeight) {m : ℕ}
    (hm : ¬ ∃ k : ℕ+, m = 2 ^ (k : ℕ)) :
    (dyadicParityIdempotent p).coeff m = 0 := by
  rw [dyadicParityIdempotent, coeff_ofSeq]
  exact Set.indicator_of_notMem (by simp [hm]) _

private lemma dyadicParityIdempotent_mem_dyadicOrderSet (p : EntireWeight) (n : ℕ) :
    dyadicParityIdempotent p ∈ dyadicOrderSet p n := by
  refine ⟨0, fun k ↦ ?_⟩
  have h0 : indexOrder (dyadicParityIdempotent p) (2 ^ (k : ℕ)) = 0 := by
    rw [indexOrder_eq_zero_iff, coeff_dyadicParityIdempotent_of_mem]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (p.ne_zero _))
  simp [h0]

private lemma one_sub_dyadicParityIdempotent_mem_dyadicOrderSet (p : EntireWeight) (n : ℕ) :
    1 - dyadicParityIdempotent p ∈ dyadicOrderSet p n := by
  refine ⟨1, fun k ↦ ?_⟩
  have h1 : indexOrder (1 - dyadicParityIdempotent p) (2 ^ (k : ℕ)) = 1 := by
    change indexOrder (1 - dyadicParityIdempotent p) (2 ^ (k : ℕ)) = ((1 : ℕ) : ℕ∞)
    rw [indexOrder_eq_coe_iff]
    refine ⟨?_, fun ℓ hℓ ↦ ?_⟩
    · have hnot : ¬ ∃ j : ℕ+, 2 ^ (k : ℕ) + 1 = 2 ^ (j : ℕ) := by
        rintro ⟨j, hj⟩
        obtain ⟨a, ha⟩ := dvd_pow_self 2 k.ne_zero
        obtain ⟨b, hb⟩ := dvd_pow_self 2 j.ne_zero
        omega
      rw [coeff_sub, coeff_one, coeff_dyadicParityIdempotent_of_notMem p hnot, sub_zero]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (p.ne_zero _))
    · have h0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ
      subst h0
      rw [add_zero, coeff_sub, coeff_one, coeff_dyadicParityIdempotent_of_mem, sub_self]
  rw [h1]
  exact_mod_cast (by simpa using Nat.one_le_pow n (k : ℕ) k.pos : 1 ≤ 1 * (k : ℕ) ^ n)

private lemma mul_dyadicParityIdempotent_complement (p : EntireWeight) :
    dyadicParityIdempotent p * (1 - dyadicParityIdempotent p) = 0 := by
  refine ext_coeff fun m ↦ ?_
  rw [coeff_mul, coeff_sub, coeff_one, coeff_zero]
  by_cases hm : ∃ k : ℕ+, m = 2 ^ (k : ℕ)
  · obtain ⟨k, rfl⟩ := hm
    rw [coeff_dyadicParityIdempotent_of_mem, sub_self, mul_zero]
  · rw [coeff_dyadicParityIdempotent_of_notMem p hm, mul_zero, zero_mul]

/-- The set `dyadicOrderSet p n` is not multiplicatively closed: for every $n \in \mathbb{N}$,
there exist $f, g \in M_n$ with $f * g = 0 \notin M_n$. -/
theorem exists_mul_notMem_dyadicOrderSet (p : EntireWeight) (n : ℕ) :
    ∃ f g : 𝒜 p, f ∈ dyadicOrderSet p n ∧ g ∈ dyadicOrderSet p n ∧
      f * g ∉ dyadicOrderSet p n := by
  refine ⟨dyadicParityIdempotent p, 1 - dyadicParityIdempotent p,
    dyadicParityIdempotent_mem_dyadicOrderSet p n,
    one_sub_dyadicParityIdempotent_mem_dyadicOrderSet p n, ?_⟩
  rw [mul_dyadicParityIdempotent_complement p]
  rintro ⟨C, hC⟩
  have h1 := hC 1
  simp only [PNat.val_ofNat, pow_one, indexOrder_zero] at h1
  exact ENat.top_ne_natCast (C * 1 ^ n) (top_le_iff.mp h1).symm

/-- No prime ideal of $\mathcal{A}(\mathbf{p})$ is disjoint from `dyadicOrderSet p n`. -/
theorem not_disjoint_isPrime_dyadicOrderSet (p : EntireWeight) (n : ℕ) {P : Ideal (𝒜 p)}
    (hP : P.IsPrime) : ¬ Disjoint (P : Set (𝒜 p)) (dyadicOrderSet p n) := by
  intro hdisj
  have h0 : dyadicParityIdempotent p * (1 - dyadicParityIdempotent p) ∈ P := by
    rw [mul_dyadicParityIdempotent_complement p]
    exact P.zero_mem
  rcases hP.mem_or_mem h0 with h1 | h2
  · exact Set.disjoint_left.mp hdisj h1 (dyadicParityIdempotent_mem_dyadicOrderSet p n)
  · exact Set.disjoint_left.mp hdisj h2 (one_sub_dyadicParityIdempotent_mem_dyadicOrderSet p n)

/-- Each dyadic test function `dyadicFn p n` is an idempotent in `𝒜 p`. -/
theorem isIdempotentElem_dyadicFn (p : EntireWeight) (n : ℕ) :
    IsIdempotentElem (dyadicFn p n) := by
  refine ext_coeff fun m ↦ ?_
  rw [coeff_mul]
  by_cases hm : ∃ k : ℕ, ∃ ℓ ≤ k ^ (n + 1), m = 2 ^ k + ℓ
  · rw [coeff_dyadicFn_of_mem p hm, mul_zero]
  · have hp : (p.weight m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero m)
    rw [coeff_dyadicFn_of_notMem p hm]
    field_simp [hp]

/-- Because `dyadicFn p n ∈ dyadicOrderIdeal p n` is idempotent, any prime ideal $P$ with
`dyadicFn p n ∉ P` satisfies `dyadicOrderIdeal p n ⊔ P = ⊤`. -/
theorem dyadicOrderIdeal_sup_eq_top_of_notMem (p : EntireWeight) (n : ℕ) {P : Ideal (𝒜 p)}
    (hP : P.IsPrime) (hfn : dyadicFn p n ∉ P) : dyadicOrderIdeal p n ⊔ P = ⊤ := by
  have hprod : dyadicFn p n * (1 - dyadicFn p n) = 0 := by
    rw [mul_sub, mul_one, (isIdempotentElem_dyadicFn p n).eq, sub_self]
  have hmem : dyadicFn p n * (1 - dyadicFn p n) ∈ P := by
    rw [hprod]
    exact P.zero_mem
  have hcomp : 1 - dyadicFn p n ∈ P := (hP.mem_or_mem hmem).resolve_left hfn
  refine (Ideal.eq_top_iff_one _).mpr ?_
  have hsum : dyadicFn p n + (1 - dyadicFn p n) = 1 := by ring
  rw [← hsum]
  exact Submodule.add_mem _ (Ideal.mem_sup_left (dyadicFn_mem_dyadicOrderIdeal p n))
    (Ideal.mem_sup_right hcomp)

end DyadicConstruction

/-! ### Repaired Theorem 8.3: infinite Krull dimension of $\mathcal{A}(\mathbf{p})$ -/

section KrullDimension

variable {p : EntireWeight}

/-- The ideal of elements in $\mathcal{A}(\mathbf{p})$ with finitely supported Taylor series. -/
def finiteSupportIdeal (p : EntireWeight) : Ideal (𝒜 p) where
  carrier := {f : 𝒜 p | ∃ K : ℕ, ∀ k ≥ K, f.coeff k = 0}
  zero_mem' := ⟨0, fun _ _ ↦ coeff_zero _⟩
  add_mem' {f g} hf hg := by
    obtain ⟨K₁, hK₁⟩ := hf
    obtain ⟨K₂, hK₂⟩ := hg
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    rw [coeff_add, hK₁ k ((le_max_left _ _).trans hk),
      hK₂ k ((le_max_right _ _).trans hk), add_zero]
  smul_mem' c f hf := by
    obtain ⟨K, hK⟩ := hf
    refine ⟨K, fun k hk ↦ ?_⟩
    change (c * f).coeff k = 0
    rw [coeff_mul, hK k hk, mul_zero]

/-- Membership characterization for `finiteSupportIdeal p`. -/
@[simp, grind =]
theorem mem_finiteSupportIdeal_iff (p : EntireWeight) (f : 𝒜 p) :
    f ∈ finiteSupportIdeal p ↔ ∃ K : ℕ, ∀ k ≥ K, f.coeff k = 0 := Iff.rfl

/-- Boundedness of the weighted coefficients of `superExpFn p n`. -/
theorem bddAbove_superExp (p : EntireWeight) (n : ℕ) :
    BddAbove (Set.range fun k : ℕ ↦
      p.weight k * ‖(p.weight k : ℂ)⁻¹ * (2⁻¹ : ℂ) ^ (k ^ (n + 1))‖) := by
  refine ⟨1, fun _ ⟨k, hk⟩ ↦ ?_⟩
  rw [← hk]
  dsimp only
  have hpos : 0 < p.weight k := p.pos k
  have hpow : ‖((2⁻¹ : ℂ) ^ (k ^ (n + 1)))‖ ≤ 1 := by
    rw [norm_pow, norm_inv, Complex.norm_ofNat]
    exact pow_le_one₀ (by positivity) (by norm_num)
  calc
    p.weight k * ‖(p.weight k : ℂ)⁻¹ * (2⁻¹ : ℂ) ^ (k ^ (n + 1))‖
        = (p.weight k * (p.weight k)⁻¹) * ‖(2⁻¹ : ℂ) ^ (k ^ (n + 1))‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_assoc]
    _ = ‖(2⁻¹ : ℂ) ^ (k ^ (n + 1))‖ := by rw [mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ 1 := hpow

/-- The super-exponentially decaying test sequence $g_n \in \mathcal{A}(\mathbf{p})$ with
$\widehat{g_n}(k) = \mathbf{p}(k)^{-1} 2^{-k^{n+1}}$. -/
noncomputable def superExpFn (p : EntireWeight) (n : ℕ) : 𝒜 p :=
  ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹ * (2⁻¹ : ℂ) ^ (k ^ (n + 1))) (bddAbove_superExp p n)

/-- Definitional expansion of `superExpFn`. -/
theorem superExpFn_def (p : EntireWeight) (n : ℕ) :
    superExpFn p n =
      ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹ * (2⁻¹ : ℂ) ^ (k ^ (n + 1))) (bddAbove_superExp p n) :=
  rfl

/-- The `k`-th Taylor coefficient of `superExpFn p n`. -/
@[simp, grind =]
theorem coeff_superExpFn (p : EntireWeight) (n k : ℕ) :
    (superExpFn p n).coeff k = (p.weight k : ℂ)⁻¹ * (2⁻¹ : ℂ) ^ (k ^ (n + 1)) :=
  coeff_ofSeq _ (bddAbove_superExp p n) k

private lemma superExpFn_dvd_of_le {m n : ℕ} (hmn : m ≤ n) :
    superExpFn p m ∣ superExpFn p n := by
  refine dvd_iff_exists_bound.mpr ⟨1, zero_lt_one, fun k ↦ ?_⟩
  rw [one_mul, coeff_superExpFn, coeff_superExpFn]
  have hpos : 0 < p.weight k := p.pos k
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    norm_pow, norm_pow, norm_inv, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk0) (Nat.add_le_add_right hmn 1))

private lemma superExpFn_pow_notMem_finiteSupportIdeal (n r : ℕ) :
    (superExpFn p n) ^ r ∉ finiteSupportIdeal p := by
  rw [mem_finiteSupportIdeal_iff]
  rintro ⟨K, hK⟩
  have hcoeff := hK K le_rfl
  rw [coeff_pow, coeff_superExpFn] at hcoeff
  have hp : (p.weight K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero K)
  have hpow : ((p.weight K : ℂ) * ((p.weight K : ℂ)⁻¹ * (2⁻¹ : ℂ) ^ (K ^ (n + 1)))) ^ r ≠ 0 := by
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    exact pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero (by norm_num)))
  exact mul_ne_zero (inv_ne_zero hp) hpow hcoeff

private lemma exists_mul_sub_mem_finiteSupportIdeal {m n : ℕ} (hmn : m < n) (r : ℕ)
    (h : 𝒜 p) :
    ∃ (u z : 𝒜 p), z ∈ finiteSupportIdeal p ∧
      (superExpFn p m) ^ r = u * ((superExpFn p m) ^ r - h * superExpFn p n) + z := by
  classical
  obtain ⟨C, hC, hCbound⟩ := h.exists_bound_coeff
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * C)
  let K : ℕ := max 1 (r + t)
  have htail : ∀ k ≥ K,
      ‖((superExpFn p m) ^ r).coeff k‖ ≤
        2 * ‖((superExpFn p m) ^ r - h * superExpFn p n).coeff k‖ := by
    intro k hk
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    have hkrt : r + t ≤ k := (le_max_right _ _).trans hk
    have hpow_le : k ^ (m + 1) ≤ k ^ n := Nat.pow_le_pow_right hk1 hmn
    have hexp_ge : r * k ^ (m + 1) + t ≤ k ^ (n + 1) := by
      have hkpow1 : 1 ≤ k ^ (m + 1) := Nat.one_le_pow _ _ hk1
      calc
        r * k ^ (m + 1) + t ≤ r * k ^ (m + 1) + t * k ^ (m + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right t hkpow1) _
        _ = (r + t) * k ^ (m + 1) := by ring
        _ ≤ k * k ^ (m + 1) := Nat.mul_le_mul_right _ hkrt
        _ ≤ k * k ^ n := Nat.mul_le_mul_left k hpow_le
        _ = k ^ (n + 1) := (pow_succ' k n).symm
    have hpow_m : ‖((superExpFn p m) ^ r).coeff k‖ =
        (p.weight k)⁻¹ * (2⁻¹ : ℝ) ^ (r * k ^ (m + 1)) := by
      have hp : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
      rw [coeff_pow, coeff_superExpFn, ← mul_assoc, mul_inv_cancel₀ hp, one_mul, ← pow_mul,
        mul_comm (k ^ (m + 1)) r, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (p.nonneg k), norm_pow, norm_inv, Complex.norm_ofNat]
    have hpow_n : ‖(h * superExpFn p n).coeff k‖ ≤
        (1 / 2 : ℝ) * ‖((superExpFn p m) ^ r).coeff k‖ := by
      have hpos : 0 < p.weight k := p.pos k
      have hnorm_n : ‖(superExpFn p n).coeff k‖ = (p.weight k)⁻¹ * (2⁻¹ : ℝ) ^ (k ^ (n + 1)) := by
        rw [coeff_superExpFn, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, norm_pow, norm_inv, Complex.norm_ofNat]
      have hdiv_pow : (2⁻¹ : ℝ) ^ (k ^ (n + 1)) ≤
          (2⁻¹ : ℝ) ^ t * (2⁻¹ : ℝ) ^ (r * k ^ (m + 1)) := by
        rw [← pow_add, add_comm t]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hexp_ge
      have ht_bound : C * (2⁻¹ : ℝ) ^ t ≤ (1 / 2 : ℝ) := by
        have htpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
        have h2t : 2 * C ≤ (2 : ℝ) ^ t := by
          have hlt : (t : ℝ) ≤ (2 : ℝ) ^ t := by
            have : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
            exact_mod_cast this
          linarith
        calc
          C * (2⁻¹ : ℝ) ^ t = C / (2 : ℝ) ^ t := by rw [inv_pow, div_eq_mul_inv]
          _ ≤ (1 / 2 : ℝ) := by rw [div_le_iff₀ htpos]; linarith
      calc
        ‖(h * superExpFn p n).coeff k‖
            = (p.weight k * ‖h.coeff k‖) * ‖(superExpFn p n).coeff k‖ := by
              rw [coeff_mul, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hpos.le, mul_assoc]
        _ ≤ C * ((p.weight k)⁻¹ * (2⁻¹ : ℝ) ^ (k ^ (n + 1))) := by
              rw [← hnorm_n]
              exact mul_le_mul_of_nonneg_right (hCbound k).le (norm_nonneg _)
        _ ≤ C * ((p.weight k)⁻¹ * ((2⁻¹ : ℝ) ^ t * (2⁻¹ : ℝ) ^ (r * k ^ (m + 1)))) := by
              gcongr
        _ = (C * (2⁻¹ : ℝ) ^ t) * ((p.weight k)⁻¹ * (2⁻¹ : ℝ) ^ (r * k ^ (m + 1))) := by ring
        _ ≤ (1 / 2 : ℝ) * ‖((superExpFn p m) ^ r).coeff k‖ := by
              rw [hpow_m]
              exact mul_le_mul_of_nonneg_right ht_bound (by positivity)
    have htri : ‖((superExpFn p m) ^ r).coeff k‖ - ‖(h * superExpFn p n).coeff k‖ ≤
        ‖((superExpFn p m) ^ r - h * superExpFn p n).coeff k‖ := by
      rw [coeff_sub]
      exact norm_sub_norm_le _ _
    linarith
  let zSeq : ℕ → ℂ := fun k ↦ if k < K then ((superExpFn p m) ^ r).coeff k else 0
  have hzbdd : BddAbove (Set.range fun k : ℕ ↦ p.weight k * ‖zSeq k‖) := by
    refine ⟨‖(superExpFn p m) ^ r‖ + 1, fun _ ⟨k, hk⟩ ↦ ?_⟩
    rw [← hk]; dsimp only [zSeq]
    split_ifs
    · exact ((weight_mul_norm_coeff_le_norm _ k).trans_lt (by linarith)).le
    · simp only [norm_zero, mul_zero]; positivity
  let z : 𝒜 p := ofSeq zSeq hzbdd
  have hz : z ∈ finiteSupportIdeal p := ⟨K, fun k hk ↦ by
    rw [coeff_ofSeq zSeq hzbdd k]
    dsimp only [zSeq]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hk)
    · rfl⟩
  have hdvd : ((superExpFn p m) ^ r - h * superExpFn p n) ∣ ((superExpFn p m) ^ r - z) := by
    refine dvd_iff_exists_bound.mpr ⟨2, zero_lt_two, fun k ↦ ?_⟩
    rw [coeff_sub]
    rw [coeff_ofSeq zSeq hzbdd k]
    dsimp only [zSeq]
    split_ifs with hlt
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
    · rw [sub_zero]
      exact htail k (not_lt.mp hlt)
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, z, hz, ?_⟩
  rw [mul_comm, ← hu]
  ring

private lemma disjoint_sup_span_powers {m : ℕ} {Q : Ideal (𝒜 p)} (hQprime : Q.IsPrime)
    (hI0 : finiteSupportIdeal p ≤ Q) (hm1 : superExpFn p (m + 1) ∉ Q) :
    Disjoint ((Q ⊔ Ideal.span {superExpFn p (m + 1)} : Ideal (𝒜 p)) : Set (𝒜 p))
      (Submonoid.powers (superExpFn p m) : Set (𝒜 p)) := by
  refine Set.disjoint_left.mpr fun x hxQ hxM ↦ ?_
  rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxM
  obtain ⟨r, rfl⟩ := hxM
  rw [SetLike.mem_coe, Submodule.mem_sup] at hxQ
  obtain ⟨q, hq, y, hy, hxy⟩ := hxQ
  rw [Ideal.mem_span_singleton] at hy
  obtain ⟨h, rfl⟩ := hy
  have hqeq : (superExpFn p m) ^ r - superExpFn p (m + 1) * h = q := by
    rw [← hxy]
    ring
  obtain ⟨u, z, hz, hrep⟩ :=
    exists_mul_sub_mem_finiteSupportIdeal (p := p) (Nat.lt_succ_self m) r h
  have hpowQ : (superExpFn p m) ^ r ∈ Q := by
    rw [hrep, mul_comm h (superExpFn p (m + 1)), hqeq]
    exact Q.add_mem (Q.mul_mem_left u hq) (hI0 hz)
  have hmQ : superExpFn p m ∈ Q := hQprime.mem_of_pow_mem r hpowQ
  obtain ⟨d, hd⟩ := superExpFn_dvd_of_le (p := p) (Nat.le_succ m)
  exact hm1 (hd ▸ Q.mul_mem_right d hmQ)

private lemma exists_prime_step_chain (p : EntireWeight) (N : ℕ) :
    ∀ k ≤ N, ∃ P : Fin (k + 1) → Ideal (𝒜 p),
      StrictMono P ∧
      (∀ i : Fin (k + 1), (P i).IsPrime) ∧
      finiteSupportIdeal p ≤ P ⟨k, Nat.lt_succ_self k⟩ ∧
      superExpFn p (N - k) ∉ P ⟨k, Nat.lt_succ_self k⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    have hdisj : Disjoint ((finiteSupportIdeal p : Ideal (𝒜 p)) : Set (𝒜 p))
        (Submonoid.powers (superExpFn p N) : Set (𝒜 p)) := by
      refine Set.disjoint_left.mpr fun x hxI hxM ↦ ?_
      rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxM
      obtain ⟨r, rfl⟩ := hxM
      exact superExpFn_pow_notMem_finiteSupportIdeal N r hxI
    obtain ⟨P₀, hP₀max, hP₀prime⟩ := exists_maximal_disjoint_isPrime
      ⟨1, (Submonoid.powers (superExpFn p N)).one_mem⟩
      (fun a ha b hb ↦ (Submonoid.powers (superExpFn p N)).mul_mem ha hb)
      hdisj
    refine ⟨fun _ ↦ P₀, fun i j hij ↦ absurd hij (by omega), fun _ ↦ hP₀prime,
      hP₀max.prop.1, ?_⟩
    rw [Nat.sub_zero]
    exact Set.disjoint_right.mp hP₀max.prop.2 (Submonoid.mem_powers _)
  | succ k ih =>
    intro hkN
    obtain ⟨Pprev, hPstrict, hPprime, hPI0, hPnot⟩ := ih (Nat.le_of_succ_le hkN)
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    rw [hsub] at hPnot
    have hdisj := disjoint_sup_span_powers (hPprime ⟨k, Nat.lt_succ_self k⟩) hPI0 hPnot
    obtain ⟨Pnext, hPnextmax, hPnextprime⟩ := exists_maximal_disjoint_isPrime
      ⟨1, (Submonoid.powers (superExpFn p (N - (k + 1)))).one_mem⟩
      (fun a ha b hb ↦ (Submonoid.powers (superExpFn p (N - (k + 1)))).mul_mem ha hb)
      hdisj
    have hPlt : Pprev ⟨k, Nat.lt_succ_self k⟩ < Pnext := by
      refine lt_of_le_of_ne (le_sup_left.trans hPnextmax.prop.1) fun heq ↦ ?_
      apply hPnot
      rw [heq]
      exact hPnextmax.prop.1 (Ideal.mem_sup_right (Ideal.subset_span rfl))
    refine ⟨Fin.snoc Pprev Pnext, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i' =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hPstrict.monotone (Fin.le_last i')).trans_lt hPlt
      | cast j' =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt_of_ge (Fin.castSucc_lt_last j').le)
        | cast i' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hPstrict (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hPnextprime
      | cast i' => simpa using hPprime i'
    · have hcast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
      rw [hcast, Fin.snoc_last]
      exact hPI0.trans (le_sup_left.trans hPnextmax.prop.1)
    · have hcast : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
      rw [hcast, Fin.snoc_last]
      exact Set.disjoint_right.mp hPnextmax.prop.2 (Submonoid.mem_powers _)

/-- For every `N : ℕ`, there exists a strictly increasing chain of `N + 1` prime ideals in
`𝒜 p`. -/
theorem exists_strictMono_prime_chain (p : EntireWeight) (N : ℕ) :
    ∃ P : Fin (N + 1) → Ideal (𝒜 p), StrictMono P ∧ ∀ i : Fin (N + 1), (P i).IsPrime := by
  obtain ⟨P, hstrict, hprime, -, -⟩ := exists_prime_step_chain p N N le_rfl
  exact ⟨P, hstrict, hprime⟩

/-- For every `N : ℕ`, there exists a strictly increasing chain of `N + 1` points in
`PrimeSpectrum (𝒜 p)`. -/
theorem exists_strictMono_primeSpectrum (p : EntireWeight) (N : ℕ) :
    ∃ P : Fin (N + 1) → PrimeSpectrum (𝒜 p), StrictMono P := by
  obtain ⟨P, hstrict, hprime⟩ := exists_strictMono_prime_chain p N
  refine ⟨fun i ↦ ⟨P i, hprime i⟩, fun i j hij ↦ ?_⟩
  exact hstrict hij

/-- The Krull dimension of $\mathcal{A}(\mathbf{p})$ is infinite. -/
theorem ringKrullDim_eq_top (p : EntireWeight) : ringKrullDim (𝒜 p) = ⊤ := by
  rw [ENat.WithBot.eq_top_iff_forall_ge]
  intro N
  obtain ⟨P, hP⟩ := exists_strictMono_primeSpectrum p N
  exact Order.le_krullDim_iff.mpr ⟨⟨N, P, fun i ↦ hP (Fin.castSucc_lt_succ (i := i))⟩, rfl⟩

end KrullDimension

/-! ### Section 9: $\mathcal{A}(\mathbf{p})$ is neither Noetherian nor Artinian -/

section NoetherianAndArtinian

/-- The ideal $I_n = \{f \in \mathcal{A}(\mathbf{p}) : \forall k \ge n,\, \widehat{f}(k) = 0\}$
of polynomials of degree strictly less than $n$. -/
def vanishingTailIdeal (p : EntireWeight) (n : ℕ) : Ideal (𝒜 p) where
  carrier := {f : 𝒜 p | ∀ k ≥ n, f.coeff k = 0}
  zero_mem' _ _ := coeff_zero _
  add_mem' {f g} hf hg k hk := by rw [coeff_add, hf k hk, hg k hk, add_zero]
  smul_mem' c f hf k hk := by
    change (c * f).coeff k = 0
    rw [coeff_mul, hf k hk, mul_zero]

/-- Membership characterization for `vanishingTailIdeal p n`. -/
@[simp, grind =]
theorem mem_vanishingTailIdeal_iff (p : EntireWeight) (n : ℕ) (f : 𝒜 p) :
    f ∈ vanishingTailIdeal p n ↔ ∀ k ≥ n, f.coeff k = 0 := Iff.rfl

/-- Strict ascending chain `vanishingTailIdeal p 0 < vanishingTailIdeal p 1 < ...`. -/
theorem strictMono_vanishingTailIdeal (p : EntireWeight) : StrictMono (vanishingTailIdeal p) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  refine lt_of_le_of_ne (fun f hf k hk ↦ hf k (by omega)) fun heq ↦ ?_
  have hmem : monomial (p := p) n 1 ∈ vanishingTailIdeal p (n + 1) := fun k hk ↦ by
    rw [coeff_monomial]
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  rw [← heq] at hmem
  have h1 := hmem n le_rfl
  simp only [coeff_monomial, ↓reduceIte, one_ne_zero] at h1

/-- $\mathcal{A}(\mathbf{p})$ is not a Noetherian ring. -/
theorem not_isNoetherianRing (p : EntireWeight) : ¬ IsNoetherianRing (𝒜 p) := by
  intro hnoeth
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth
    ⟨vanishingTailIdeal p, (strictMono_vanishingTailIdeal p).monotone⟩
  have hlt := strictMono_vanishingTailIdeal p (Nat.lt_succ_self n)
  exact hlt.ne (hn (n + 1) (Nat.le_succ n))

/-- The ideal $J_n = \{f \in \mathcal{A}(\mathbf{p}) : \forall k \le n,\, \widehat{f}(k) = 0\}$. -/
def vanishingInitIdeal (p : EntireWeight) (n : ℕ) : Ideal (𝒜 p) where
  carrier := {f : 𝒜 p | ∀ k ≤ n, f.coeff k = 0}
  zero_mem' _ _ := coeff_zero _
  add_mem' {f g} hf hg k hk := by rw [coeff_add, hf k hk, hg k hk, add_zero]
  smul_mem' c f hf k hk := by
    change (c * f).coeff k = 0
    rw [coeff_mul, hf k hk, mul_zero]

/-- Membership characterization for `vanishingInitIdeal p n`. -/
@[simp, grind =]
theorem mem_vanishingInitIdeal_iff (p : EntireWeight) (n : ℕ) (f : 𝒜 p) :
    f ∈ vanishingInitIdeal p n ↔ ∀ k ≤ n, f.coeff k = 0 := Iff.rfl

/-- Strict descending chain `vanishingInitIdeal p 0 > vanishingInitIdeal p 1 > ...`. -/
theorem strictAnti_vanishingInitIdeal (p : EntireWeight) : StrictAnti (vanishingInitIdeal p) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  refine lt_of_le_of_ne (fun f hf k hk ↦ hf k (by omega)) fun heq ↦ ?_
  have hmem : monomial (p := p) (n + 1) 1 ∈ vanishingInitIdeal p n := fun k hk ↦ by
    rw [coeff_monomial]
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  rw [← heq] at hmem
  have h1 := hmem (n + 1) le_rfl
  simp only [coeff_monomial, ↓reduceIte, one_ne_zero] at h1

/-- $\mathcal{A}(\mathbf{p})$ is not an Artinian ring. -/
theorem not_isArtinianRing (p : EntireWeight) : ¬ IsArtinianRing (𝒜 p) := by
  intro hart
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := 𝒜 p) (M := 𝒜 p)
    ⟨fun k ↦ OrderDual.toDual (vanishingInitIdeal p k),
      fun _ _ h ↦ (strictAnti_vanishingInitIdeal p).antitone h⟩
  have hlt := strictAnti_vanishingInitIdeal p (Nat.lt_succ_self n)
  exact hlt.ne' (OrderDual.toDual_inj.mp (hn (n + 1) (Nat.le_succ n)))

end NoetherianAndArtinian

/-! ### Section 10: $\mathcal{A}(\mathbf{p})$ is not a domain, and is coherent -/

section Coherence

/-- $\mathcal{A}(\mathbf{p})$ is not an integral domain (since $z \ast z^2 = 0$). -/
theorem not_isDomain (p : EntireWeight) : ¬ IsDomain (𝒜 p) := by
  intro hdom
  have hm1 : monomial (p := p) 1 1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : 𝒜 p ↦ f.coeff 1) h
    simp at h1
  have hm2 : monomial (p := p) 2 1 ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun f : 𝒜 p ↦ f.coeff 2) h
    simp at h2
  have hmul : monomial (p := p) 1 1 * monomial (p := p) 2 1 = 0 := by
    refine ext_coeff fun n ↦ ?_
    rw [coeff_mul, coeff_monomial, coeff_monomial, coeff_zero]
    by_cases h1 : n = 1
    · simp [h1]
    · simp [h1]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hm1 h1
  · exact hm2 h2

end Coherence

end EntireHadamardAlgebra

/-! ### Exact-sequence characterization of coherent rings -/

section CoherentExactSeq

universe u

/-- A commutative ring `R` is coherent if and only if every finitely generated ideal `I` fits into
a short exact sequence `0 → K → F → I → 0` of `R`-modules with `F` finitely generated free and
`K` finitely generated. -/
theorem isCoherentRing_iff_exists_exact_seq (R : Type u) [CommRing R] :
    TauCeti.IsCoherentRing R ↔
      ∀ ⦃I : Ideal R⦄, I.FG →
        ∃ (K F : Type u) (_ : AddCommGroup K) (_ : Module R K)
          (_ : AddCommGroup F) (_ : Module R F)
          (ι : K →ₗ[R] F) (π : F →ₗ[R] I),
          Module.Free R F ∧ Module.Finite R F ∧ Module.Finite R K ∧
            Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  rw [TauCeti.isCoherentRing_iff_ideal_finitePresentation]
  constructor
  · intro h I hI
    have hfp : Module.FinitePresentation R I := h hI
    obtain ⟨n, K, e, hKfg⟩ := Module.FinitePresentation.exists_fin R I
    refine ⟨K, (Fin n → R), inferInstance, inferInstance, inferInstance, inferInstance,
      K.subtype, e.symm.toLinearMap ∘ₗ K.mkQ, inferInstance, inferInstance,
      Module.Finite.iff_fg.mpr hKfg, K.injective_subtype, ?_,
      e.symm.surjective.comp K.mkQ_surjective⟩
    rw [LinearMap.exact_iff, LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr e.symm.injective,
      Submodule.comap_bot, Submodule.ker_mkQ, Submodule.range_subtype]
  · intro h I hI
    obtain ⟨K, F, _, _, _, _, ι, π, hFfree, hFfin, hKfin, _, hex, hπ⟩ := h hI
    have hker : (LinearMap.ker π).FG := by
      rw [LinearMap.exact_iff.mp hex]
      exact Submodule.fg_range ι
    exact Module.finitePresentation_of_free_of_surjective π hπ hker

end CoherentExactSeq

namespace EntireHadamardAlgebra

section CoherenceProof

variable {p : EntireWeight}

/-- Boundedness of the weighted coefficients of `annihilatorIndicator f`. -/
theorem bddAbove_annihilatorIndicator (f : 𝒜 p) :
    BddAbove (Set.range fun k : ℕ ↦
      p.weight k * ‖({m : ℕ | f.coeff m = 0}.indicator (fun m ↦ (p.weight m : ℂ)⁻¹) k)‖) :=
  bddAbove_indicator_inv_weight p _

/-- The complementary annihilator indicator $\chi$ of $f \in \mathcal{A}(\mathbf{p})$, with
$\widehat{\chi}(k) = \mathbf{p}(k)^{-1}$ when $\widehat{f}(k) = 0$ and $0$ otherwise. -/
noncomputable def annihilatorIndicator (f : 𝒜 p) : 𝒜 p :=
  ofSeq ({k : ℕ | f.coeff k = 0}.indicator fun k ↦ (p.weight k : ℂ)⁻¹)
    (bddAbove_annihilatorIndicator f)

/-- Definitional expansion of `annihilatorIndicator`. -/
theorem annihilatorIndicator_def (f : 𝒜 p) :
    annihilatorIndicator f =
      ofSeq ({k : ℕ | f.coeff k = 0}.indicator fun k ↦ (p.weight k : ℂ)⁻¹)
        (bddAbove_annihilatorIndicator f) := rfl

/-- Coefficient formula for `annihilatorIndicator f` at `k`. -/
@[simp, grind =]
theorem coeff_annihilatorIndicator (f : 𝒜 p) (k : ℕ) [Decidable (f.coeff k = 0)] :
    (annihilatorIndicator f).coeff k = if f.coeff k = 0 then (p.weight k : ℂ)⁻¹ else 0 := by
  rw [annihilatorIndicator_def, coeff_ofSeq, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]

/-- Value of `(annihilatorIndicator f).coeff k` when `f.coeff k = 0`. -/
theorem coeff_annihilatorIndicator_of_eq_zero {f : 𝒜 p} {k : ℕ} (hk : f.coeff k = 0) :
    (annihilatorIndicator f).coeff k = (p.weight k : ℂ)⁻¹ := by
  classical simp [hk]

/-- Value of `(annihilatorIndicator f).coeff k` when `f.coeff k ≠ 0`. -/
theorem coeff_annihilatorIndicator_of_ne_zero {f : 𝒜 p} {k : ℕ} (hk : f.coeff k ≠ 0) :
    (annihilatorIndicator f).coeff k = 0 := by
  classical simp [hk]

/-- Multiplication by `annihilatorIndicator f` annihilates `f`. -/
@[simp]
theorem mul_annihilatorIndicator (f : 𝒜 p) : f * annihilatorIndicator f = 0 := by
  classical
  refine ext_coeff fun k ↦ ?_
  rw [coeff_mul, coeff_zero]
  by_cases hk : f.coeff k = 0
  · rw [hk, mul_zero, zero_mul]
  · rw [coeff_annihilatorIndicator_of_ne_zero hk, mul_zero]

/-- An element `h : 𝒜 p` annihilates `f` iff it is divisible by `annihilatorIndicator f`. -/
theorem mul_eq_zero_iff_annihilatorIndicator_dvd (f h : 𝒜 p) :
    f * h = 0 ↔ annihilatorIndicator f ∣ h := by
  classical
  constructor
  · intro hfh
    obtain ⟨C, hC, hCbound⟩ := h.exists_bound_coeff
    refine dvd_iff_exists_bound.mpr ⟨C, hC, fun k ↦ ?_⟩
    by_cases hk : f.coeff k = 0
    · have hpos : 0 < p.weight k := p.pos k
      have hnorm : ‖(annihilatorIndicator f).coeff k‖ = (p.weight k)⁻¹ := by
        rw [coeff_annihilatorIndicator_of_eq_zero hk, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hpos.le]
      rw [hnorm]
      calc
        ‖h.coeff k‖ = (p.weight k * ‖h.coeff k‖) * (p.weight k)⁻¹ := by
          field_simp [hpos.ne']
        _ ≤ C * (p.weight k)⁻¹ := mul_le_mul_of_nonneg_right (hCbound k).le (inv_nonneg.mpr hpos.le)
    · have hp : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
      have hkprod : (p.weight k : ℂ) * f.coeff k * h.coeff k = 0 := by
        have := congrArg (fun g : 𝒜 p ↦ g.coeff k) hfh
        simpa [coeff_mul] using this
      have hh0 : h.coeff k = 0 := by
        rcases mul_eq_zero.mp hkprod with hpf | hh
        · exact absurd ((mul_eq_zero.mp hpf).resolve_left hp) hk
        · exact hh
      rw [hh0, coeff_annihilatorIndicator_of_ne_zero hk, norm_zero, mul_zero]
  · rintro ⟨g, rfl⟩
    rw [← mul_assoc, mul_annihilatorIndicator, zero_mul]

/-- Constructive exact sequence for finitely generated ideals of `𝒜 p`: every finitely generated
ideal `I` is principal (`I = Ideal.span {f₀}`) and fits into the exact sequence
`0 → Ideal.span {χ} ↪ 𝒜 p →[φ] I → 0` where `χ = annihilatorIndicator f₀` and `φ h = f₀ * h`. -/
theorem exists_annihilator_exact_seq (p : EntireWeight) (I : Ideal (𝒜 p)) (hI : I.FG) :
    ∃ (f₀ χ : 𝒜 p) (φ : 𝒜 p →ₗ[𝒜 p] I),
      I = Ideal.span {f₀} ∧
      (∀ k : ℕ, (f₀.coeff k = 0 → χ.coeff k = (p.weight k : ℂ)⁻¹) ∧
        (f₀.coeff k ≠ 0 → χ.coeff k = 0)) ∧
      (∀ h : 𝒜 p, (φ h : 𝒜 p) = f₀ * h) ∧
      Function.Exact (Ideal.span ({χ} : Set (𝒜 p))).subtype φ ∧
      Function.Surjective φ := by
  have hprinc : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI
  let f₀ : 𝒜 p := Submodule.IsPrincipal.generator I
  have hf₀ : I = Ideal.span {f₀} := (Ideal.span_singleton_generator I).symm
  let χ : 𝒜 p := annihilatorIndicator f₀
  let φ : 𝒜 p →ₗ[𝒜 p] I :=
    { toFun := fun h ↦ ⟨f₀ * h, hf₀ ▸ Ideal.mem_span_singleton.mpr ⟨h, rfl⟩⟩
      map_add' := fun h₁ h₂ ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun r h ↦ Subtype.ext (by simp [smul_eq_mul, mul_left_comm]) }
  refine ⟨f₀, χ, φ, hf₀, fun k ↦
    ⟨coeff_annihilatorIndicator_of_eq_zero, coeff_annihilatorIndicator_of_ne_zero⟩,
    fun _ ↦ rfl, ?_, ?_⟩
  · rw [LinearMap.exact_iff, Submodule.range_subtype]
    ext h
    simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
      Ideal.mem_span_singleton]
    exact mul_eq_zero_iff_annihilatorIndicator_dvd f₀ h
  · rintro ⟨x, hx⟩
    rw [hf₀, Ideal.mem_span_singleton] at hx
    obtain ⟨h, rfl⟩ := hx
    exact ⟨h, rfl⟩

/-- $\mathcal{A}(\mathbf{p})$ is a coherent ring. -/
instance instIsCoherentRing (p : EntireWeight) : TauCeti.IsCoherentRing (𝒜 p) := by
  rw [isCoherentRing_iff_exists_exact_seq (𝒜 p)]
  intro I hI
  obtain ⟨f₀, χ, φ, -, -, -, hex, hsurj⟩ := exists_annihilator_exact_seq p I hI
  have hKfg : (Ideal.span ({χ} : Set (𝒜 p))).FG := Submodule.fg_span (Set.finite_singleton χ)
  exact ⟨Ideal.span ({χ} : Set (𝒜 p)), 𝒜 p, inferInstance, inferInstance, inferInstance,
    inferInstance, (Ideal.span ({χ} : Set (𝒜 p))).subtype, φ, inferInstance, inferInstance,
    Module.Finite.iff_fg.mpr hKfg, (Ideal.span ({χ} : Set (𝒜 p))).injective_subtype, hex, hsurj⟩

end CoherenceProof

end EntireHadamardAlgebra

end Papers.arxiv_2303_05316
