module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia Cătălina Pleşca, Marius Tărnăuceanu,
   "Finite groups with integer harmonic mean of element orders", arXiv:2310.00181,
   https://arxiv.org/abs/2310.00181, DOI: https://doi.org/10.1142/s0219498825500835. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ElementOrderSum.InvOrderSum
public import PaperLib.GroupTheory.Order.CyclicSubgroups
public import Mathlib.Data.Nat.MaxPrimeFac

import PaperLib.GroupTheory.ElementOrderSum.Basic
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Harmonic Mean of Element Orders: Core API, Properties, and Lemma 2.3 Notes

Core definitions and Section 1–2 foundational propositions for Pleşca and Tărnăuceanu,
*Finite groups with integer harmonic mean of element orders* (`arXiv:2310.00181`).

## Main declarations

* `Papers.arxiv_2310_00181.harmonicMean`, `Papers.arxiv_2310_00181.cyclicHarmonicMean`:
  harmonic mean of element orders $h_m(G) = |G| / m(G)$ and its cyclic specialization $h_m(C_n)$.
* `Papers.arxiv_2310_00181.propm_a`–`propm_e`: restated properties of $m(G)$ from Azad,
  Khosravi, and Rashidi (Proposition 2.1).
* `Papers.arxiv_2310_00181.harmonicMean_le_cyclic`,
  `Papers.arxiv_2310_00181.harmonicMean_le_index_mul_subgroup`,
  `Papers.arxiv_2310_00181.harmonicMean_le_card_mul_quotient`,
  `Papers.arxiv_2310_00181.harmonicMean_le_sylow_mul_quotient`,
  `Papers.arxiv_2310_00181.harmonicMean_prod_of_coprime`,
  `Papers.arxiv_2310_00181.harmonicMean_eq_prod_sylow_of_isNilpotent`:
  fundamental inequalities and multiplicativity for $h_m$ (Proposition 2.2).
* `Papers.arxiv_2310_00181.lemma_2_3_counterexample_perm_fin_three`,
  `Papers.arxiv_2310_00181.lemma_2_3_counterexample_cyclic_ten`,
  `Papers.arxiv_2310_00181.lemma_2_3_equality_counterexample_cyclic_six`:
  counterexamples to literal Lemma 2.3.
* `Papers.arxiv_2310_00181.harmonicMean_eq_of_isPGroup`,
  `Papers.arxiv_2310_00181.harmonicMean_ge_of_maxPrimeFac`,
  `Papers.arxiv_2310_00181.harmonicMean_eq_maxPrimeFac_iff`:
  sharp repairs of Lemma 2.3 for $p$-groups and greatest prime factors.
* `Papers.arxiv_2310_00181.harmonicMean_ge_minFac`,
  `Papers.arxiv_2310_00181.harmonicMean_ge_minFac_sharp`: direct unconditional proofs of the
  Remark lower bound $h_m(G) \ge p |G| / ((p - 1)|G| + 1)$ and its sharper form
  $p |G| / (|G| + p - 1)$ for $p = \mathrm{minFac}(|G|)$.

## Source correspondence

* Section 1 (`main.tex:68-73`, equation `(1)`): `harmonicMean`, `cyclicHarmonicMean`.
* Section 2, Proposition 2.1 (`main.tex:89-104`): `propm_a`–`propm_e`.
* Section 2, Proposition 2.2 (`main.tex:108-122`): `harmonicMean_le_cyclic`,
  `harmonicMean_le_index_mul_subgroup`, `harmonicMean_le_card_mul_quotient`,
  `harmonicMean_le_sylow_mul_quotient`, `harmonicMean_prod_of_coprime`,
  `harmonicMean_eq_prod_sylow_of_isNilpotent`.
* Section 2, Lemma 2.3 (equation `(2)`, `main.tex:126-150`):
  refuted as stated (`lemma_2_3_counterexample_perm_fin_three`,
  `lemma_2_3_counterexample_cyclic_ten`, `lemma_2_3_equality_counterexample_cyclic_six`);
  repaired (`harmonicMean_eq_of_isPGroup`, `harmonicMean_ge_of_maxPrimeFac`,
  `harmonicMean_eq_maxPrimeFac_iff`).
* Section 2, Remark (`main.tex:152-155`): `harmonicMean_ge_minFac`, `harmonicMean_ge_minFac_sharp`.
-/

public section

namespace Papers.arxiv_2310_00181

/-! ### 1. Core Definitions and Basic API for `harmonicMean` -/

section Core

/-- The harmonic mean of element orders $h_m(G) = |G| / m(G) \in \mathbb{Q}$ for a finite group
$G$ (taking the totalized value $0$ when $G$ is infinite). -/
@[expose] noncomputable def harmonicMean (G : Type*) [Group G] : ℚ :=
  @dite ℚ (Finite G) (Classical.propDecidable (Finite G))
    (fun _ ↦ (Nat.card G : ℚ) / Monoid.invOrderSum G) (fun _ ↦ 0)

/-- Definitional expansion of `harmonicMean`. -/
lemma harmonicMean_def (G : Type*) [Group G] :
    harmonicMean G =
      @dite ℚ (Finite G) (Classical.propDecidable (Finite G))
        (fun _ ↦ (Nat.card G : ℚ) / Monoid.invOrderSum G) (fun _ ↦ 0) := rfl

/-- On any finite group $G$, `harmonicMean G = (Nat.card G : ℚ) / Monoid.invOrderSum G`. -/
theorem harmonicMean_eq_div (G : Type*) [Group G] [Finite G] :
    harmonicMean G = (Nat.card G : ℚ) / Monoid.invOrderSum G := by
  rw [harmonicMean_def, dite_eq_left ‹Finite G›]

/-- On any infinite group $G$, `harmonicMean G = 0`. -/
@[simp, grind =]
theorem harmonicMean_of_infinite (G : Type*) [Group G] [Infinite G] :
    harmonicMean G = 0 := by
  rw [harmonicMean_def, dite_eq_right (not_finite_iff_infinite.mpr inferInstance)]

/-- Isomorphic groups have the same harmonic mean of element orders. -/
theorem harmonicMean_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    harmonicMean G = harmonicMean H := by
  by_cases hG : Finite G
  · have : Finite H := Finite.of_equiv G e.toEquiv
    rw [harmonicMean_eq_div, harmonicMean_eq_div, Nat.card_congr e.toEquiv,
      Monoid.invOrderSum_congr e]
  · have : Infinite G := not_finite_iff_infinite.mp hG
    have : Infinite H := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

/-- Every finite group has strictly positive harmonic mean of element orders. -/
theorem harmonicMean_pos (G : Type*) [Group G] [Finite G] : 0 < harmonicMean G := by
  rw [harmonicMean_eq_div]
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Monoid.invOrderSum_pos G)

/-- Every finite group satisfies $1 \le h_m(G)$. -/
theorem one_le_harmonicMean (G : Type*) [Group G] [Finite G] : 1 ≤ harmonicMean G := by
  rw [harmonicMean_eq_div, one_le_div (Monoid.invOrderSum_pos G)]
  exact Monoid.invOrderSum_le_card G

/-- Every nontrivial finite group satisfies $1 < h_m(G)$. -/
theorem one_lt_harmonicMean (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    1 < harmonicMean G := by
  rw [harmonicMean_eq_div, one_lt_div (Monoid.invOrderSum_pos G)]
  exact Monoid.invOrderSum_lt_card G

/-- Every nontrivial finite group satisfies $h_m(G) < |G|$. -/
theorem harmonicMean_lt_card (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    harmonicMean G < Nat.card G := by
  rw [harmonicMean_eq_div, div_lt_iff₀ (Monoid.invOrderSum_pos G)]
  exact lt_mul_of_one_lt_right (Nat.cast_pos.mpr Nat.card_pos) (Monoid.one_lt_invOrderSum G)

/-- The trivial subgroup has harmonic mean $1$. -/
@[simp, grind =]
theorem harmonicMean_bot (G : Type*) [Group G] : harmonicMean (⊥ : Subgroup G) = 1 := by
  rw [harmonicMean_eq_div, Subgroup.card_bot, Nat.cast_one, Monoid.invOrderSum_bot, div_one]

/-- Every finite trivial group has harmonic mean $1$. -/
theorem harmonicMean_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    harmonicMean G = 1 := by
  rw [harmonicMean_eq_div, Nat.card_unique, Nat.cast_one,
    ← Monoid.invOrderSum_congr (Subgroup.topEquiv (G := G)),
    show (⊤ : Subgroup G) = ⊥ from Subsingleton.elim ⊤ ⊥, Monoid.invOrderSum_bot, div_one]

/-- The cyclic harmonic mean $h_m(C_n) = h_m(\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z}))$
(equal to $0$ at $n = 0$). -/
@[expose] noncomputable def cyclicHarmonicMean (n : ℕ) : ℚ :=
  harmonicMean (Multiplicative (ZMod n))

/-- Definitional expansion of `cyclicHarmonicMean`. -/
lemma cyclicHarmonicMean_def (n : ℕ) :
    cyclicHarmonicMean n = harmonicMean (Multiplicative (ZMod n)) := rfl

/-- For positive $n$, `cyclicHarmonicMean n = (n : ℚ) / Nat.cyclicInvOrderSum n`. -/
theorem cyclicHarmonicMean_eq_div {n : ℕ} (hn : 0 < n) :
    cyclicHarmonicMean n = (n : ℚ) / Nat.cyclicInvOrderSum n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [cyclicHarmonicMean_def, harmonicMean_eq_div, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.cyclicInvOrderSum_def]

/-- `cyclicHarmonicMean 0 = 0` since $\mathbb{Z}$ is infinite. -/
@[simp, grind =]
theorem cyclicHarmonicMean_zero : cyclicHarmonicMean 0 = 0 :=
  harmonicMean_of_infinite (Multiplicative (ZMod 0))

/-- `cyclicHarmonicMean 1 = 1`. -/
@[simp, grind =]
theorem cyclicHarmonicMean_one : cyclicHarmonicMean 1 = 1 := by
  rw [cyclicHarmonicMean_eq_div one_pos, Nat.cast_one, Nat.cyclicInvOrderSum_one, div_one]

/-- For positive $n$, `0 < cyclicHarmonicMean n`. -/
theorem cyclicHarmonicMean_pos {n : ℕ} (hn : 0 < n) : 0 < cyclicHarmonicMean n :=
  have : NeZero n := ⟨hn.ne'⟩; harmonicMean_pos (Multiplicative (ZMod n))

/-- For any cyclic group $G$, $h_m(G) = h_m(C_{|G|})$. -/
theorem isCyclic_harmonicMean_eq (G : Type*) [Group G] [IsCyclic G] :
    harmonicMean G = cyclicHarmonicMean (Nat.card G) :=
  harmonicMean_congr (zmodCyclicMulEquiv ‹IsCyclic G›).symm

/-- For prime $p$ and $n \in \mathbb{N}$,
$h_m(C_{p^n}) = \frac{p^{n+1}}{n(p - 1) + p}$. -/
theorem cyclicHarmonicMean_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    cyclicHarmonicMean (p ^ n) =
      (p : ℚ) ^ (n + 1) / ((n : ℚ) * ((p : ℚ) - 1) + (p : ℚ)) := by
  rw [cyclicHarmonicMean_eq_div (pow_pos hp.pos n), hp.cyclicInvOrderSum_pow n]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  field_simp [hp0]
  ring

/-- Equivalence between `h_m(G) ∈ ℕ` and `h_m(G) ∈ ℤ` for finite groups. -/
theorem exists_nat_eq_harmonicMean_iff_exists_int (G : Type*) [Group G] [Finite G] :
    (∃ k : ℕ, harmonicMean G = k) ↔ (∃ k : ℤ, harmonicMean G = k) := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨(k : ℤ), by simpa using hk⟩
  · rintro ⟨k, hk⟩
    have hpos : (0 : ℚ) < harmonicMean G := harmonicMean_pos G
    rw [hk] at hpos
    have hk0 : 0 ≤ k := by exact_mod_cast hpos.le
    refine ⟨k.toNat, ?_⟩
    rw [hk]
    exact_mod_cast (Int.toNat_of_nonneg hk0).symm

/-- Equivalence between `h_m(G) ∈ ℕ` and `h_m(G) ∈ ℕ*` for finite groups. -/
theorem exists_nat_eq_harmonicMean_iff_pos (G : Type*) [Group G] [Finite G] :
    (∃ k : ℕ, harmonicMean G = k) ↔ (∃ k : ℕ, 0 < k ∧ harmonicMean G = k) := by
  constructor
  · rintro ⟨k, hk⟩
    have hpos : (0 : ℚ) < harmonicMean G := harmonicMean_pos G
    rw [hk] at hpos
    exact ⟨k, by exact_mod_cast hpos, hk⟩
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩

/-- Concrete evaluation $h_m(C_2) = 4 / 3$. -/
theorem cyclicHarmonicMean_two : cyclicHarmonicMean 2 = 4 / 3 := by
  rw [cyclicHarmonicMean_eq_div (by decide), Nat.cyclicInvOrderSum_two]; norm_num

/-- Concrete evaluation $h_m(C_3) = 9 / 5$. -/
theorem cyclicHarmonicMean_three : cyclicHarmonicMean 3 = 9 / 5 := by
  rw [cyclicHarmonicMean_eq_div (by decide), Nat.cyclicInvOrderSum_three]; norm_num

/-- Concrete evaluation $h_m(C_4) = 2$. -/
theorem cyclicHarmonicMean_four : cyclicHarmonicMean 4 = 2 := by
  simpa using (by
    rw [cyclicHarmonicMean_prime_pow Nat.prime_two 2]; norm_num :
    cyclicHarmonicMean (2 ^ 2) = 2)

/-- Concrete evaluation $h_m(C_6) = 12 / 5$. -/
theorem cyclicHarmonicMean_six : cyclicHarmonicMean 6 = 12 / 5 := by
  rw [cyclicHarmonicMean_eq_div (by decide), Nat.cyclicInvOrderSum_six]; norm_num

/-- Concrete evaluation $h_m(C_{10}) = 100 / 27$. -/
theorem cyclicHarmonicMean_ten : cyclicHarmonicMean 10 = 100 / 27 := by
  have h5 : Nat.cyclicInvOrderSum 5 = 9 / 5 := by
    simpa using (by
      rw [(by decide : Nat.Prime 5).cyclicInvOrderSum_pow 1]; norm_num :
      Nat.cyclicInvOrderSum (5 ^ 1) = 9 / 5)
  have hm10 : Nat.cyclicInvOrderSum 10 = 27 / 10 := by
    rw [show (10 : ℕ) = 2 * 5 from rfl,
      (by decide : Nat.Coprime 2 5).cyclicInvOrderSum_mul,
      Nat.cyclicInvOrderSum_two, h5]
    norm_num
  rw [cyclicHarmonicMean_eq_div (by decide), hm10]; norm_num

/-- Concrete evaluation $h_m(S_3) = 36 / 19$. -/
theorem harmonicMean_perm_fin_three : harmonicMean (Equiv.Perm (Fin 3)) = 36 / 19 := by
  rw [harmonicMean_eq_div, Group.invOrderSum_perm_fin_three, Nat.card_perm, Nat.card_fin]
  norm_num [Nat.factorial]

/-- Concrete evaluation $h_m(C_2 \times C_2) = 8 / 5$. -/
theorem harmonicMean_kleinFour :
    harmonicMean (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 8 / 5 := by
  rw [harmonicMean_eq_div, Group.invOrderSum_kleinFour, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  norm_num

end Core

/-! ### 2. Fundamental Properties of $m(G)$ and $h_m(G)$ (Propositions 2.1 and 2.2) -/

section Propositions

variable {G : Type*} [Group G] [Finite G]

/-- Minimal reciprocal element-order sum among finite groups of a given order: if $|G| = n$,
then $m(C_n) \le m(G)$, with equality if and only if $G \cong C_n$. -/
theorem propm_a {n : ℕ} (hcard : Nat.card G = n) :
    Nat.cyclicInvOrderSum n ≤ Monoid.invOrderSum G ∧
      (Nat.cyclicInvOrderSum n = Monoid.invOrderSum G ↔
        Nonempty (G ≃* Multiplicative (ZMod n))) := by
  subst hcard
  refine ⟨Group.cyclicInvOrderSum_le_invOrderSum,
    Group.cyclicInvOrderSum_eq_invOrderSum_iff.trans ?_⟩
  exact ⟨fun h ↦ ⟨(zmodCyclicMulEquiv h).symm⟩,
    fun ⟨e⟩ ↦ isCyclic_of_surjective e.symm e.symm.surjective⟩

/-- Subgroup monotonicity for reciprocal element-order sums: if $H \le G$, then
$m(H) \le m(G)$, with equality if and only if $H = \top$. -/
theorem propm_b (H : Subgroup G) :
    Monoid.invOrderSum H ≤ Monoid.invOrderSum G ∧
      (Monoid.invOrderSum H = Monoid.invOrderSum G ↔ H = ⊤) := by
  have htop := Monoid.invOrderSum_congr (Subgroup.topEquiv (G := G))
  exact ⟨htop ▸ Monoid.invOrderSum_subgroup_le (le_top : H ≤ ⊤),
    Monoid.invOrderSum_subgroup_eq_self_iff H⟩

/-- Quotient monotonicity for reciprocal element-order sums: if $N \trianglelefteq G$, then
$m(G / N) \le m(G)$, with equality if and only if $N = \bot$. -/
theorem propm_c (N : Subgroup G) [N.Normal] :
    Monoid.invOrderSum (G ⧸ N) ≤ Monoid.invOrderSum G ∧
      (Monoid.invOrderSum (G ⧸ N) = Monoid.invOrderSum G ↔ N = ⊥) :=
  ⟨Group.invOrderSum_quotient_le N, Group.invOrderSum_quotient_eq_iff N⟩

/-- Coset inequality for a normal cyclic Sylow $p$-subgroup $P \le G$: each coset $x P$
satisfies $m(P) / \mathrm{ord}(P x) \le \sum_{a \in P} 1 / \mathrm{ord}(x a)$ with equality if
and only if $x \in C_G(P)$. -/
theorem propm_d_coset {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    [(P : Subgroup G).Normal] [Fintype P] (x : G) :
    Monoid.invOrderSum P / (orderOf (QuotientGroup.mk' (P : Subgroup G) x) : ℚ) ≤
      ∑ a : P, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) ∧
      (∑ a : P, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) =
        Monoid.invOrderSum P / (orderOf (QuotientGroup.mk' (P : Subgroup G) x) : ℚ) ↔
        x ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)) :=
  ⟨Sylow.invOrderSum_coset_le P x, Sylow.invOrderSum_coset_eq_iff_mem_centralizer P x⟩

/-- Sylow–quotient product inequality for a normal cyclic Sylow $p$-subgroup $P \le G$:
$m(P) m(G / P) \le m(G)$, with equality if and only if $P \le Z(G)$. -/
theorem propm_d {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    Monoid.invOrderSum P * Monoid.invOrderSum (G ⧸ (P : Subgroup G)) ≤ Monoid.invOrderSum G ∧
      (Monoid.invOrderSum P * Monoid.invOrderSum (G ⧸ (P : Subgroup G)) = Monoid.invOrderSum G ↔
        (P : Subgroup G) ≤ Subgroup.center G) :=
  ⟨Sylow.invOrderSum_mul_quotient_le P, Sylow.invOrderSum_mul_quotient_eq_iff_le_center P⟩

/-- Direct-product supermultiplicativity of reciprocal element-order sums: for finite groups
$G_1$ and $G_2$, $m(G_1) m(G_2) \le m(G_1 \times G_2)$, with equality if and only if
$\gcd(|G_1|, |G_2|) = 1$. -/
theorem propm_e (G₁ G₂ : Type*) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] :
    Monoid.invOrderSum G₁ * Monoid.invOrderSum G₂ ≤ Monoid.invOrderSum (G₁ × G₂) ∧
      (Monoid.invOrderSum (G₁ × G₂) = Monoid.invOrderSum G₁ * Monoid.invOrderSum G₂ ↔
        (Nat.card G₁).Coprime (Nat.card G₂)) :=
  ⟨Monoid.invOrderSum_mul_le_prod, Monoid.invOrderSum_prod_eq_iff_coprime⟩

/-- Upper bound on the harmonic mean of element orders by the cyclic group of the same order:
if $|G| = n$, then $h_m(G) \le h_m(C_n)$, with equality if and only if $G \cong C_n$. -/
theorem harmonicMean_le_cyclic {n : ℕ} (hcard : Nat.card G = n) :
    harmonicMean G ≤ cyclicHarmonicMean n ∧
      (harmonicMean G = cyclicHarmonicMean n ↔ Nonempty (G ≃* Multiplicative (ZMod n))) := by
  subst hcard
  have hn : 0 < Nat.card G := Nat.card_pos
  have hpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr hn
  have hmG : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  have hmC : 0 < Nat.cyclicInvOrderSum (Nat.card G) := Nat.cyclicInvOrderSum_pos hn
  have hle : Nat.cyclicInvOrderSum (Nat.card G) ≤ Monoid.invOrderSum G :=
    Group.cyclicInvOrderSum_le_invOrderSum
  rw [harmonicMean_eq_div, cyclicHarmonicMean_eq_div hn]
  refine ⟨div_le_div_of_nonneg_left hpos.le hmC hle, ?_⟩
  rw [div_eq_div_iff hmG.ne' hmC.ne', mul_eq_mul_left_iff, or_iff_left hpos.ne', eq_comm]
  exact eq_comm.trans (propm_a (G := G) rfl).2

/-- Self-order cyclic upper bound: $h_m(G) \le h_m(C_{|G|})$, with equality if and only if $G$
is cyclic. -/
theorem harmonicMean_le_cyclic_iff :
    harmonicMean G ≤ cyclicHarmonicMean (Nat.card G) ∧
      (harmonicMean G = cyclicHarmonicMean (Nat.card G) ↔ IsCyclic G) := by
  obtain ⟨hle, heq⟩ := harmonicMean_le_cyclic (G := G) rfl
  refine ⟨hle, heq.trans ?_⟩
  exact ⟨fun ⟨e⟩ ↦ isCyclic_of_surjective e.symm e.symm.surjective,
    fun h ↦ ⟨(zmodCyclicMulEquiv h).symm⟩⟩

/-- Subgroup upper bound on the harmonic mean of element orders: for any subgroup $H \le G$,
$h_m(G) \le [G : H] h_m(H)$, with equality if and only if $H = \top$. -/
theorem harmonicMean_le_index_mul_subgroup (H : Subgroup G) :
    harmonicMean G ≤ (H.index : ℚ) * harmonicMean H ∧
      (harmonicMean G = (H.index : ℚ) * harmonicMean H ↔ H = ⊤) := by
  have hcard : (Nat.card G : ℚ) = (H.index : ℚ) * (Nat.card H : ℚ) := by
    exact_mod_cast H.card_mul_index.symm.trans (mul_comm _ _)
  have hmG : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  have hmH : 0 < Monoid.invOrderSum H := Monoid.invOrderSum_pos H
  have hHpos : (0 : ℚ) < (Nat.card H : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hidx_pos : (0 : ℚ) < (H.index : ℚ) :=
    Nat.cast_pos.mpr (H.index_pos (G := G))
  have hnum_pos : (0 : ℚ) < (H.index : ℚ) * (Nat.card H : ℚ) := mul_pos hidx_pos hHpos
  obtain ⟨hle, heq⟩ := propm_b H
  rw [harmonicMean_eq_div, harmonicMean_eq_div, hcard, ← mul_div_assoc]
  refine ⟨div_le_div_of_nonneg_left hnum_pos.le hmH hle, ?_⟩
  rw [div_eq_div_iff hmG.ne' hmH.ne', mul_eq_mul_left_iff, or_iff_left hnum_pos.ne', eq_comm]
  exact eq_comm.trans heq

/-- Quotient upper bound on the harmonic mean of element orders: for $N \trianglelefteq G$,
$h_m(G) \le |N| h_m(G / N)$, with equality if and only if $N = \bot$. -/
theorem harmonicMean_le_card_mul_quotient (N : Subgroup G) [N.Normal] :
    harmonicMean G ≤ (Nat.card N : ℚ) * harmonicMean (G ⧸ N) ∧
      (harmonicMean G = (Nat.card N : ℚ) * harmonicMean (G ⧸ N) ↔ N = ⊥) := by
  have hcard : (Nat.card G : ℚ) = (Nat.card N : ℚ) * (Nat.card (G ⧸ N) : ℚ) := by
    exact_mod_cast (Subgroup.card_eq_card_quotient_mul_card_subgroup N).trans (mul_comm _ _)
  have hmG : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  have hmQ : 0 < Monoid.invOrderSum (G ⧸ N) := Monoid.invOrderSum_pos (G ⧸ N)
  have hNpos : (0 : ℚ) < (Nat.card N : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hQpos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hnum_pos : (0 : ℚ) < (Nat.card N : ℚ) * (Nat.card (G ⧸ N) : ℚ) := mul_pos hNpos hQpos
  obtain ⟨hle, heq⟩ := propm_c N
  rw [harmonicMean_eq_div, harmonicMean_eq_div, hcard, ← mul_div_assoc]
  refine ⟨div_le_div_of_nonneg_left hnum_pos.le hmQ hle, ?_⟩
  rw [div_eq_div_iff hmG.ne' hmQ.ne', mul_eq_mul_left_iff, or_iff_left hnum_pos.ne', eq_comm]
  exact eq_comm.trans heq

/-- Sylow–quotient upper bound for a normal cyclic Sylow $p$-subgroup $P \le G$:
$h_m(G) \le h_m(P) h_m(G / P)$, with equality if and only if $P \le Z(G)$. -/
theorem harmonicMean_le_sylow_mul_quotient {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P]
    [(P : Subgroup G).Normal] :
    harmonicMean G ≤ harmonicMean P * harmonicMean (G ⧸ (P : Subgroup G)) ∧
      (harmonicMean G = harmonicMean P * harmonicMean (G ⧸ (P : Subgroup G)) ↔
        (P : Subgroup G) ≤ Subgroup.center G) := by
  have hcard : (Nat.card G : ℚ) = (Nat.card P : ℚ) * (Nat.card (G ⧸ (P : Subgroup G)) : ℚ) := by
    exact_mod_cast (Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup G)).trans
      (mul_comm _ _)
  have hmG : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  have hmP : 0 < Monoid.invOrderSum P := Monoid.invOrderSum_pos P
  have hmQ : 0 < Monoid.invOrderSum (G ⧸ (P : Subgroup G)) :=
    Monoid.invOrderSum_pos (G ⧸ (P : Subgroup G))
  have hGpos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨hle, heq⟩ := propm_d P
  rw [harmonicMean_eq_div, harmonicMean_eq_div, harmonicMean_eq_div, div_mul_div_comm, ← hcard]
  refine ⟨div_le_div_of_nonneg_left hGpos.le (mul_pos hmP hmQ) hle, ?_⟩
  rw [div_eq_div_iff hmG.ne' (mul_pos hmP hmQ).ne', mul_eq_mul_left_iff,
    or_iff_left hGpos.ne', eq_comm]
  exact eq_comm.trans heq

/-- Coprime direct-product multiplicativity of the harmonic mean of element orders:
$h_m(G_1 \times G_2) = h_m(G_1) h_m(G_2)$ whenever $\gcd(|G_1|, |G_2|) = 1$. -/
theorem harmonicMean_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    harmonicMean (G₁ × G₂) = harmonicMean G₁ * harmonicMean G₂ := by
  rw [harmonicMean_eq_div, harmonicMean_eq_div, harmonicMean_eq_div, div_mul_div_comm,
    Nat.card_prod, Nat.cast_mul, Monoid.invOrderSum_prod_of_coprime hcop]

/-- Indexed coprime product multiplicativity of $h_m$. -/
theorem harmonicMean_pi_of_pairwise_coprime {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (F i)).Coprime (Nat.card (F j))) :
    harmonicMean (∀ i, F i) = ∏ i, harmonicMean (F i) := by
  rw [harmonicMean_eq_div]
  simp_rw [harmonicMean_eq_div, Finset.prod_div_distrib, Nat.card_pi, Nat.cast_prod,
    Monoid.invOrderSum_pi_of_pairwise_coprime hcop]

/-- Reduction of $h_m(G)$ for a finite nilpotent group $G$ to the product over its Sylow
$p$-subgroups: $h_m(G) = \prod_{p \mid |G|} h_m(P_p)$. -/
theorem harmonicMean_eq_prod_sylow_of_isNilpotent [Group.IsNilpotent G]
    (P : (p : (Nat.card G).primeFactors) → Sylow p.1 G) :
    harmonicMean G = ∏ p : (Nat.card G).primeFactors, harmonicMean (P p : Subgroup G) := by
  rw [← harmonicMean_congr (Group.IsNilpotent.sylowChoiceDirectProductEquiv P)]
  refine harmonicMean_pi_of_pairwise_coprime fun p q hpq ↦ ?_
  have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
  exact IsPGroup.coprime_card_of_ne p.1 q.1 (fun h ↦ hpq (Subtype.ext h)) _ _
    (P p).isPGroup (P q).isPGroup

end Propositions

/-! ### 3. Cyclic-Subgroup Decomposition, Counterexamples, and Sharp Lower Bounds -/

section Lemma23

/-- Cyclic-subgroup-order decomposition of `Monoid.invOrderSum`:
$m(G) = \sum_{d \mid |G|} |C_d(G)| \cdot \frac{\varphi(d)}{d}$. -/
theorem invOrderSum_eq_sum_divisors_cyclicSubgroupsOfOrder (G : Type*) [Group G] [Finite G] :
    Monoid.invOrderSum G =
      ∑ d ∈ (Nat.card G).divisors,
        (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * ((d.totient : ℚ) / (d : ℚ)) := by
  let _ := Fintype.ofFinite G
  rw [Monoid.invOrderSum_eq_sum]
  exact Group.sum_inv_orderOf_eq_sum_divisors_cyclicSubgroupsOfOrder

/-- Exact cyclic-subgroup count of $S_3$: $|C(S_3)| = 5$. -/
theorem natCard_cyclicSubgroups_perm_fin_three :
    Nat.card (Group.cyclicSubgroups (Equiv.Perm (Fin 3))) = 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hord3 : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have hgen : Subgroup.closure
      ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    let S : Subgroup (Equiv.Perm (Fin 3)) :=
      Subgroup.closure {Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2}
    have hs : Equiv.swap (0 : Fin 3) 1 ∈ S := Subgroup.subset_closure (Set.mem_insert _ _)
    have ht : Equiv.swap (1 : Fin 3) 2 ∈ S :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have h02 : Equiv.swap (0 : Fin 3) 2 ∈ S := by
      have h5 : Equiv.swap (0 : Fin 3) 2 =
          Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
      rw [h5]
      exact S.mul_mem (S.mul_mem hs ht) hs
    have hall : ∀ σ : Equiv.Perm (Fin 3),
        σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
          σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    rw [eq_top_iff]
    intro σ _
    rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact S.one_mem
    · exact hs
    · exact ht
    · exact h02
    · exact S.mul_mem hs ht
    · exact S.mul_mem ht hs
  have hd : Equiv.Perm (Fin 3) ≃* DihedralGroup 3 :=
    (TauCeti.dihedralGroupMulEquiv (G := Equiv.Perm (Fin 3))
      (s := Equiv.swap (0 : Fin 3) 1) (t := Equiv.swap (1 : Fin 3) 2)
      (by decide) (by decide) (by decide) (by decide) hord3 hgen).symm
  rw [MulEquiv.natCard_cyclicSubgroups_eq hd, DihedralGroup.natCard_cyclicSubgroups (by decide)]
  decide

/-- Strict failure of the smallest-prime-divisor lower bound on $S_3$: for
$p = \mathrm{minFac}(|S_3|) = 2$ and $|C(S_3)| = 5$, we have
$h_m(S_3) = 36 / 19 < 2 = \frac{p |S_3|}{(p - 1)|C(S_3)| + 1}$. -/
theorem lemma_2_3_counterexample_perm_fin_three :
    let p := (Nat.card (Equiv.Perm (Fin 3))).minFac
    harmonicMean (Equiv.Perm (Fin 3)) <
        ((p : ℚ) * (Nat.card (Equiv.Perm (Fin 3)) : ℚ)) /
          (((p : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups (Equiv.Perm (Fin 3))) : ℚ) + 1) ∧
      ¬ (((p : ℚ) * (Nat.card (Equiv.Perm (Fin 3)) : ℚ)) /
          (((p : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups (Equiv.Perm (Fin 3))) : ℚ) + 1) ≤
        harmonicMean (Equiv.Perm (Fin 3))) := by
  dsimp only
  have hp : (Nat.card (Equiv.Perm (Fin 3))).minFac = 2 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  rw [hp, hcard, natCard_cyclicSubgroups_perm_fin_three, harmonicMean_perm_fin_three]
  constructor <;> norm_num

/-- Strict failure of the smallest-prime-divisor lower bound on $C_{10}$: for
$p = \mathrm{minFac}(10) = 2$ and $|C(C_{10})| = 4$, we have
$h_m(C_{10}) = 100 / 27 < 4 = \frac{p |C_{10}|}{(p - 1)|C(C_{10})| + 1}$. -/
theorem lemma_2_3_counterexample_cyclic_ten :
    let G := Multiplicative (ZMod 10)
    let p := (Nat.card G).minFac
    harmonicMean G <
        ((p : ℚ) * (Nat.card G : ℚ)) /
          (((p : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) ∧
      ¬ (((p : ℚ) * (Nat.card G : ℚ)) /
          (((p : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) ≤
        harmonicMean G) := by
  dsimp only
  have hcard : Nat.card (Multiplicative (ZMod 10)) = 10 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hp : (Nat.card (Multiplicative (ZMod 10))).minFac = 2 := by
    rw [hcard]; decide
  have hC : Nat.card (Group.cyclicSubgroups (Multiplicative (ZMod 10))) = 4 := by
    rw [IsCyclic.natCard_cyclicSubgroups_eq_card_divisors, hcard]; decide
  have hhm : harmonicMean (Multiplicative (ZMod 10)) = 100 / 27 := cyclicHarmonicMean_ten
  rw [hp, hcard, hC, hhm]
  constructor <;> norm_num

/-- Equality in the smallest-prime-divisor quotient for a non-$2$-group: for $G = C_6$ and
$p = \mathrm{minFac}(6) = 2$, $h_m(C_6) = \frac{p |C_6|}{(p - 1)|C(C_6)| + 1} = 12 / 5$
even though $C_6$ is not a $2$-group. -/
theorem lemma_2_3_equality_counterexample_cyclic_six :
    let G := Multiplicative (ZMod 6)
    let p := (Nat.card G).minFac
    harmonicMean G =
        ((p : ℚ) * (Nat.card G : ℚ)) /
          (((p : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) ∧
      ¬ IsPGroup p G := by
  dsimp only
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hp : (Nat.card (Multiplicative (ZMod 6))).minFac = 2 := by
    rw [hcard]; decide
  have hC : Nat.card (Group.cyclicSubgroups (Multiplicative (ZMod 6))) = 4 := by
    rw [IsCyclic.natCard_cyclicSubgroups_eq_card_divisors, hcard]; decide
  have hhm : harmonicMean (Multiplicative (ZMod 6)) = 12 / 5 := cyclicHarmonicMean_six
  refine ⟨?_, fun hP ↦ ?_⟩
  · rw [hp, hcard, hC, hhm]; norm_num
  · have : Fact (Nat.card (Multiplicative (ZMod 6))).minFac.Prime := ⟨by rw [hp]; decide⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    rw [hp, hcard] at hk
    have hk_le : k ≤ 2 := by
      by_contra hgt
      have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    interval_cases k <;> omega

/-- Exact reciprocal element-order sum formula for finite $p$-groups: for any prime $p$ and
any finite $p$-group $G$, $m(G) = \frac{(p - 1)|C(G)| + 1}{p}$. -/
theorem invOrderSum_eq_of_isPGroup {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    Monoid.invOrderSum G =
      (((p : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) / (p : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  have hm_sum := invOrderSum_eq_sum_divisors_cyclicSubgroupsOfOrder G
  rw [hcard, Nat.divisors_prime_pow hp, Finset.sum_map] at hm_sum
  simp only [Function.Embedding.coeFn_mk] at hm_sum
  have hC_sum := Group.natCard_cyclicSubgroups_eq_sum_range_of_card_prime_pow hp hcard
  rw [Finset.sum_range_succ', pow_zero, Group.natCard_cyclicSubgroupsOfOrder_one]
    at hm_sum hC_sum
  simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at hm_sum
  have hterm : ∀ i ∈ Finset.range n,
      (Nat.card (Group.cyclicSubgroupsOfOrder (p ^ (i + 1)) G) : ℚ) *
        (((p ^ (i + 1)).totient : ℚ) / ((p ^ (i + 1) : ℕ) : ℚ)) =
      (Nat.card (Group.cyclicSubgroupsOfOrder (p ^ (i + 1)) G) : ℚ) *
        (((p : ℚ) - 1) / (p : ℚ)) := by
    intro i _
    rw [Nat.totient_prime_pow hp (Nat.succ_pos i), Nat.succ_sub_one, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_pow, pow_succ]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp [hp0]
    ring
  rw [hm_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have htail : ∑ x ∈ Finset.range n,
      (Nat.card (Group.cyclicSubgroupsOfOrder (p ^ (x + 1)) G) : ℚ) =
      (Nat.card (Group.cyclicSubgroups G) : ℚ) - 1 := by
    have : ((Nat.card (Group.cyclicSubgroups G) : ℕ) : ℚ) =
        (∑ x ∈ Finset.range n, Nat.card (Group.cyclicSubgroupsOfOrder (p ^ (x + 1)) G)) + 1 := by
      exact_mod_cast hC_sum
    push_cast at this
    linarith
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [htail]
  field_simp [hp0]
  ring

/-- Exact harmonic mean formula for finite $p$-groups: for any prime $p$ and any finite
$p$-group $G$, $h_m(G) = \frac{p |G|}{(p - 1)|C(G)| + 1}$. -/
theorem harmonicMean_eq_of_isPGroup {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    harmonicMean G =
      ((p : ℚ) * (Nat.card G : ℚ)) /
        (((p : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hCpos : (0 : ℚ) < (Nat.card (Group.cyclicSubgroups G) : ℚ) :=
    Nat.cast_pos.mpr Group.natCard_cyclicSubgroups_pos
  have hden_pos : (0 : ℚ) < (((p : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) := by
    positivity
  rw [harmonicMean_eq_div, invOrderSum_eq_of_isPGroup hp hG]
  field_simp [hp_pos.ne', hden_pos.ne']

private lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    exact (mul_le_of_le_one_right ha0.1
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans ha0.2

private lemma totient_div_le_one_sub_inv_of_dvd {d q : ℕ} (hq : q.Prime) (hd1 : 1 < d)
    (hd_le : ∀ r : ℕ, r.Prime → r ∣ d → r ≤ q) :
    (d.totient : ℚ) / (d : ℚ) ≤ ((q : ℚ) - 1) / (q : ℚ) ∧
      ((d.totient : ℚ) / (d : ℚ) = ((q : ℚ) - 1) / (q : ℚ) ↔
        d.primeFactors = {q}) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hprod_eq : (d.totient : ℚ) / (d : ℚ) =
      ∏ r ∈ d.primeFactors, (1 - (r : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors, mul_div_cancel_left₀ _ hd0]
  have hfac_mem : ∀ r ∈ d.primeFactors,
      0 < 1 - (r : ℚ)⁻¹ ∧ 1 - (r : ℚ)⁻¹ ≤ 1 - (q : ℚ)⁻¹ ∧
        (r ≠ q → 1 - (r : ℚ)⁻¹ < 1) := fun r hr ↦ by
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrdvd : r ∣ d := Nat.dvd_of_mem_primeFactors hr
    have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hrp.two_le
    have hrle : (r : ℚ) ≤ (q : ℚ) := by exact_mod_cast hd_le r hrp hrdvd
    have hinv_le : (q : ℚ)⁻¹ ≤ (r : ℚ)⁻¹ := inv_anti₀ (by positivity) hrle
    have hinv_lt1 : (r : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    refine ⟨by linarith, by linarith, fun _ ↦ by
      have hrpos : (0 : ℚ) < (r : ℚ) := by linarith
      have : (0 : ℚ) < (r : ℚ)⁻¹ := inv_pos.mpr hrpos
      linarith⟩
  have hd_ne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd1
  rw [hprod_eq, show ((q : ℚ) - 1) / (q : ℚ) = 1 - (q : ℚ)⁻¹ by field_simp [hq0]]
  rcases hd_ne with ⟨r₀, hr₀⟩
  have hle_single : ∀ r ∈ d.primeFactors,
      ∏ s ∈ d.primeFactors, (1 - (s : ℚ)⁻¹) ≤ 1 - (r : ℚ)⁻¹ := fun r hr ↦ by
    rw [← Finset.mul_prod_erase d.primeFactors (fun s ↦ 1 - (s : ℚ)⁻¹) hr]
    refine mul_le_of_le_one_right (hfac_mem r hr).1.le ?_
    refine prod_le_one_of_nonneg_le_one _ _ fun s hs ↦ ?_
    have hsm : s ∈ d.primeFactors := Finset.erase_subset _ _ hs
    have hs_pos := (hfac_mem s hsm).1
    have hs2 : (2 : ℚ) ≤ (s : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hsm).two_le
    have hs_inv : (0 : ℚ) < (s : ℚ)⁻¹ := inv_pos.mpr (by linarith)
    exact ⟨hs_pos.le, by linarith⟩
  have hmain_le : ∏ s ∈ d.primeFactors, (1 - (s : ℚ)⁻¹) ≤ 1 - (q : ℚ)⁻¹ :=
    (hle_single r₀ hr₀).trans (hfac_mem r₀ hr₀).2.1
  refine ⟨hmain_le, ?_⟩
  constructor
  · intro heq
    have hq_mem : q ∈ d.primeFactors := by
      by_contra hnq
      have hlt_all : ∀ r ∈ d.primeFactors, 1 - (r : ℚ)⁻¹ < 1 - (q : ℚ)⁻¹ := fun r hr ↦ by
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hne : r ≠ q := fun h ↦ hnq (h ▸ hr)
        have hrlt : (r : ℚ) < (q : ℚ) := by
          exact_mod_cast lt_of_le_of_ne (hd_le r hrp (Nat.dvd_of_mem_primeFactors hr)) hne
        have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hrp.pos
        have hinv_lt : (q : ℚ)⁻¹ < (r : ℚ)⁻¹ := by
          simpa only [one_div] using one_div_lt_one_div_of_lt hr_pos hrlt
        linarith
      exact ((hle_single r₀ hr₀).trans_lt (hlt_all r₀ hr₀)).ne heq
    ext s
    rw [Finset.mem_singleton]
    refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ hq_mem⟩
    by_contra hne
    have hlt_prod : ∏ t ∈ d.primeFactors, (1 - (t : ℚ)⁻¹) < 1 - (q : ℚ)⁻¹ := by
      rw [← Finset.mul_prod_erase d.primeFactors (fun t ↦ 1 - (t : ℚ)⁻¹) hq_mem]
      have hs_erase : s ∈ d.primeFactors.erase q := Finset.mem_erase.mpr ⟨hne, hs⟩
      have hprod_lt1 : ∏ t ∈ d.primeFactors.erase q, (1 - (t : ℚ)⁻¹) < 1 := by
        rw [← Finset.mul_prod_erase (d.primeFactors.erase q) (fun t ↦ 1 - (t : ℚ)⁻¹) hs_erase]
        have hs_lt1 : 1 - (s : ℚ)⁻¹ < 1 := (hfac_mem s hs).2.2 hne
        have hs_pos : 0 < 1 - (s : ℚ)⁻¹ := (hfac_mem s hs).1
        have hrest_le1 : ∏ t ∈ (d.primeFactors.erase q).erase s, (1 - (t : ℚ)⁻¹) ≤ 1 := by
          refine prod_le_one_of_nonneg_le_one _ _ fun t ht ↦ ?_
          have htm : t ∈ d.primeFactors := Finset.erase_subset _ _ (Finset.erase_subset _ _ ht)
          have ht2 : (2 : ℚ) ≤ (t : ℚ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors htm).two_le
          have ht_inv : (0 : ℚ) ≤ (t : ℚ)⁻¹ := (inv_pos.mpr (by linarith)).le
          exact ⟨(hfac_mem t htm).1.le, by linarith⟩
        exact (mul_le_of_le_one_right hs_pos.le hrest_le1).trans_lt hs_lt1
      have hq_pos : 0 < 1 - (q : ℚ)⁻¹ := (hfac_mem q hq_mem).1
      exact mul_lt_of_lt_one_right hq_pos hprod_lt1
    exact hlt_prod.ne heq
  · intro heq
    rw [heq, Finset.prod_singleton]

/-- Greatest-prime-divisor upper bound on the reciprocal element-order sum: for every
nontrivial finite group $G$ with greatest prime divisor $q = \mathrm{maxPrimeFac}(|G|)$,
$m(G) \le \frac{(q - 1)|C(G)| + 1}{q}$, with equality if and only if $G$ is a $q$-group. -/
theorem invOrderSum_le_of_maxPrimeFac (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    let q := (Nat.card G).maxPrimeFac
    Monoid.invOrderSum G ≤
        (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) / (q : ℚ) ∧
      (Monoid.invOrderSum G =
          (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) / (q : ℚ) ↔
        IsPGroup q G) := by
  intro q
  have hcard1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt hcard1
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hm_sum := invOrderSum_eq_sum_divisors_cyclicSubgroupsOfOrder G
  have hC_sum := Group.natCard_cyclicSubgroups_eq_sum_divisors (G := G)
  have h1_mem : 1 ∈ (Nat.card G).divisors := Nat.one_mem_divisors.mpr Nat.card_pos.ne'
  let D := (Nat.card G).divisors.erase 1
  have hm_split : Monoid.invOrderSum G =
      1 + ∑ d ∈ D, (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) *
        ((d.totient : ℚ) / (d : ℚ)) := by
    rw [hm_sum, ← Finset.add_sum_erase (Nat.card G).divisors _ h1_mem]
    simp only [Nat.totient_one, Nat.cast_one, div_one, Group.natCard_cyclicSubgroupsOfOrder_one,
      mul_one]
    dsimp only [D]
  have hC_split : (Nat.card (Group.cyclicSubgroups G) : ℚ) - 1 =
      ∑ d ∈ D, (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) := by
    have hnat : Nat.card (Group.cyclicSubgroups G) =
        1 + ∑ d ∈ D, Nat.card (Group.cyclicSubgroupsOfOrder d G) := by
      rw [hC_sum, ← Finset.add_sum_erase (Nat.card G).divisors _ h1_mem,
        Group.natCard_cyclicSubgroupsOfOrder_one]
    have hqcast : (Nat.card (Group.cyclicSubgroups G) : ℚ) =
        1 + ∑ d ∈ D, (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hrhs_eq : (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) / (q : ℚ) =
      1 + ∑ d ∈ D, (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) *
        (((q : ℚ) - 1) / (q : ℚ)) := by
    have hC' : (Nat.card (Group.cyclicSubgroups G) : ℚ) =
        1 + ∑ d ∈ D, (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) := by linarith
    rw [← Finset.sum_mul, hC']
    field_simp [hq0]
    ring
  have hd_gt1 : ∀ d ∈ D, 1 < d := fun d hd ↦ by
    have hmem := Finset.mem_erase.mp hd
    have hpos := Nat.pos_of_mem_divisors hmem.2
    omega
  have hd_le_q : ∀ d ∈ D, ∀ r : ℕ, r.Prime → r ∣ d → r ≤ q := fun d hd r hr hrd ↦
    Nat.le_maxPrimeFac Nat.card_pos.ne' hr
      (hrd.trans (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2))
  have hterm_le : ∀ d ∈ D,
      (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * ((d.totient : ℚ) / (d : ℚ)) ≤
      (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (((q : ℚ) - 1) / (q : ℚ)) :=
    fun d hd ↦ mul_le_mul_of_nonneg_left
      (totient_div_le_one_sub_inv_of_dvd hq (hd_gt1 d hd) (hd_le_q d hd)).1 (by positivity)
  rw [hm_split, hrhs_eq]
  refine ⟨add_le_add_right (Finset.sum_le_sum hterm_le) 1, ?_⟩
  constructor
  · intro heq
    have hsum_eq : ∑ d ∈ D,
        (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * ((d.totient : ℚ) / (d : ℚ)) =
        ∑ d ∈ D,
          (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (((q : ℚ) - 1) / (q : ℚ)) := by
      linarith
    have hterm_eq : ∀ d ∈ D,
        (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * ((d.totient : ℚ) / (d : ℚ)) =
        (Nat.card (Group.cyclicSubgroupsOfOrder d G) : ℚ) * (((q : ℚ) - 1) / (q : ℚ)) :=
      fun d hd ↦ (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq d hd
    have hG_dvd_q : ∀ x : G, ∃ k : ℕ, orderOf x = q ^ k := fun x ↦ by
      rcases eq_or_ne x 1 with rfl | hx1
      · exact ⟨0, by simp⟩
      · have hord_gt1 : 1 < orderOf x :=
          lt_of_le_of_ne (orderOf_pos x) (Ne.symm (mt orderOf_eq_one_iff.mp hx1))
        have hord_mem : orderOf x ∈ D := Finset.mem_erase.mpr
          ⟨hord_gt1.ne', Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard x, Nat.card_pos.ne'⟩⟩
        have hpos_C : (0 : ℚ) <
            (Nat.card (Group.cyclicSubgroupsOfOrder (orderOf x) G) : ℚ) := by
          have hfinSub : Finite (Subgroup G) :=
            Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
          have : Nonempty (Group.cyclicSubgroupsOfOrder (orderOf x) G) :=
            ⟨⟨Subgroup.zpowers x, Group.mem_cyclicSubgroupsOfOrder_iff.mpr
              ⟨inferInstance, Nat.card_zpowers x⟩⟩⟩
          exact Nat.cast_pos.mpr Nat.card_pos
        have hratio := mul_left_cancel₀ hpos_C.ne' (hterm_eq (orderOf x) hord_mem)
        have hpf := (totient_div_le_one_sub_inv_of_dvd hq hord_gt1
          (hd_le_q (orderOf x) hord_mem)).2.mp hratio
        refine ⟨(orderOf x).factorization q, ?_⟩
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : orderOf x ≠ 0)]
        rw [hpf, Finset.prod_singleton]
    have : Fact q.Prime := ⟨hq⟩
    exact IsPGroup.iff_orderOf.mpr hG_dvd_q
  · intro hPq
    have h1 := invOrderSum_eq_of_isPGroup hq hPq
    rw [hm_split, hrhs_eq] at h1
    exact h1

/-- Greatest-prime-divisor lower bound on the harmonic mean of element orders: for every
nontrivial finite group $G$ with greatest prime divisor $q = \mathrm{maxPrimeFac}(|G|)$,
$h_m(G) \ge \frac{q |G|}{(q - 1)|C(G)| + 1}$. -/
theorem harmonicMean_ge_of_maxPrimeFac (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    let q := (Nat.card G).maxPrimeFac
    ((q : ℚ) * (Nat.card G : ℚ)) /
        (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) ≤
      harmonicMean G := by
  intro q
  have hcard1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt hcard1
  have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq.pos
  have hCpos : (0 : ℚ) < (Nat.card (Group.cyclicSubgroups G) : ℚ) :=
    Nat.cast_pos.mpr Group.natCard_cyclicSubgroups_pos
  have hq1 : (0 : ℚ) ≤ (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
    linarith
  have hden_pos : (0 : ℚ) < (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) := by
    positivity
  have hGpos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hmGpos : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  have hrew : ((q : ℚ) * (Nat.card G : ℚ)) /
        (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) =
      (Nat.card G : ℚ) /
        ((((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) / (q : ℚ)) := by
    field_simp [hqpos.ne', hden_pos.ne']
  rw [harmonicMean_eq_div, hrew]
  exact div_le_div_of_nonneg_left hGpos.le hmGpos (invOrderSum_le_of_maxPrimeFac G).1

/-- Equality characterization for `harmonicMean_ge_of_maxPrimeFac`. -/
theorem harmonicMean_eq_maxPrimeFac_iff (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    let q := (Nat.card G).maxPrimeFac
    harmonicMean G =
        ((q : ℚ) * (Nat.card G : ℚ)) /
          (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) ↔
      IsPGroup q G := by
  intro q
  have hcard1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt hcard1
  have hGpos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hmGpos : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq.pos
  have hCpos : (0 : ℚ) < (Nat.card (Group.cyclicSubgroups G) : ℚ) :=
    Nat.cast_pos.mpr Group.natCard_cyclicSubgroups_pos
  have hq1 : (0 : ℚ) ≤ (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
    linarith
  have hden_pos : (0 : ℚ) < (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) := by
    positivity
  have hiff := (invOrderSum_le_of_maxPrimeFac G).2
  rw [← hiff, harmonicMean_eq_div]
  have hrew : ((q : ℚ) * (Nat.card G : ℚ)) /
        (((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) =
      (Nat.card G : ℚ) /
        ((((q : ℚ) - 1) * (Nat.card (Group.cyclicSubgroups G) : ℚ) + 1) / (q : ℚ)) := by
    field_simp [hqpos.ne', hden_pos.ne']
  rw [hrew, div_eq_div_iff hmGpos.ne' (by positivity), mul_eq_mul_left_iff,
    or_iff_left hGpos.ne', eq_comm]

/-- Direct sharp bound on `m(G)` in terms of $p = \mathrm{minFac}(|G|)$ for any nontrivial finite
group $G$: $m(G) \le 1 + \frac{|G| - 1}{p} = \frac{|G| + p - 1}{p}$. -/
theorem invOrderSum_le_minFac_sharp (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    let p := (Nat.card G).minFac
    Monoid.invOrderSum G ≤ ((Nat.card G : ℚ) + (p : ℚ) - 1) / (p : ℚ) := by
  classical
  intro p
  let _ := Fintype.ofFinite G
  have hcard1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
  have hp : p.Prime := Nat.minFac_prime hcard1.ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hord_ge : ∀ x : G, x ≠ 1 → p ≤ orderOf x := fun x hx1 ↦ by
    have hord1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
    exact Nat.minFac_le_of_dvd (by have := orderOf_pos x; omega) (orderOf_dvd_natCard x)
  rw [Monoid.invOrderSum_eq_sum,
    ← Finset.add_sum_erase Finset.univ (fun x : G ↦ (1 : ℚ) / (orderOf x : ℚ))
      (Finset.mem_univ (1 : G)),
    orderOf_one, Nat.cast_one, div_one]
  have hsum_le : ∑ x ∈ Finset.univ.erase (1 : G), (1 : ℚ) / (orderOf x : ℚ) ≤
      ((Nat.card G : ℚ) - 1) / (p : ℚ) := by
    have hle_each : ∀ x ∈ Finset.univ.erase (1 : G),
        (1 : ℚ) / (orderOf x : ℚ) ≤ (1 : ℚ) / (p : ℚ) := fun x hx ↦
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hp.pos)
        (by exact_mod_cast hord_ge x (Finset.mem_erase.mp hx).1)
    have hcard_erase : ((Finset.univ.erase (1 : G)).card : ℚ) = (Nat.card G : ℚ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.cast_sub (by omega : 1 ≤ Nat.card G), Nat.cast_one]
    calc ∑ x ∈ Finset.univ.erase (1 : G), (1 : ℚ) / (orderOf x : ℚ)
        ≤ ∑ _x ∈ Finset.univ.erase (1 : G), (1 : ℚ) / (p : ℚ) := Finset.sum_le_sum hle_each
      _ = ((Finset.univ.erase (1 : G)).card : ℚ) * ((1 : ℚ) / (p : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Nat.card G : ℚ) - 1) / (p : ℚ) := by rw [hcard_erase, mul_one_div]
  have h1 : 1 + ((Nat.card G : ℚ) - 1) / (p : ℚ) =
      ((Nat.card G : ℚ) + (p : ℚ) - 1) / (p : ℚ) := by
    field_simp [hp0]
    ring
  linarith

/-- Sharper smallest-prime-divisor lower bound on the harmonic mean of element orders:
for every nontrivial finite group $G$ with $p = \mathrm{minFac}(|G|)$,
$h_m(G) \ge \frac{p |G|}{|G| + p - 1}$. -/
theorem harmonicMean_ge_minFac_sharp (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    let p := (Nat.card G).minFac
    ((p : ℚ) * (Nat.card G : ℚ)) / ((Nat.card G : ℚ) + (p : ℚ) - 1) ≤
      harmonicMean G := by
  intro p
  have hcard1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
  have hp : p.Prime := Nat.minFac_prime hcard1.ne'
  have hGpos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hmGpos : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  have hp0 : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hden_pos : (0 : ℚ) < (Nat.card G : ℚ) + (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hrew : ((p : ℚ) * (Nat.card G : ℚ)) / ((Nat.card G : ℚ) + (p : ℚ) - 1) =
      (Nat.card G : ℚ) / (((Nat.card G : ℚ) + (p : ℚ) - 1) / (p : ℚ)) := by
    field_simp [hp0.ne', hden_pos.ne']
  rw [harmonicMean_eq_div, hrew]
  exact div_le_div_of_nonneg_left hGpos.le hmGpos (invOrderSum_le_minFac_sharp G)

/-- Direct proof of `m(G) ≤ ((p - 1)|G| + 1) / p` where $p = \mathrm{minFac}(|G|)$ for any
nontrivial finite group $G$. -/
theorem invOrderSum_le_minFac (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    let p := (Nat.card G).minFac
    Monoid.invOrderSum G ≤ (((p : ℚ) - 1) * (Nat.card G : ℚ) + 1) / (p : ℚ) := by
  intro p
  have hcard1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
  have hp : p.Prime := Nat.minFac_prime hcard1.ne'
  have hp0 : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (0 : ℚ) ≤ (p : ℚ) - 2 := by
    have h2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hG1 : (0 : ℚ) ≤ (Nat.card G : ℚ) - 1 := by
    have h1 : (1 : ℚ) ≤ (Nat.card G : ℚ) := by exact_mod_cast Nat.card_pos (α := G)
    linarith
  refine (invOrderSum_le_minFac_sharp G).trans (div_le_div_of_nonneg_right ?_ hp0.le)
  nlinarith [mul_nonneg hp2 hG1]

/-- Smallest-prime-divisor lower bound on the harmonic mean of element orders: for every
nontrivial finite group $G$ with $p = \mathrm{minFac}(|G|)$,
$h_m(G) \ge \frac{p |G|}{(p - 1)|G| + 1}$. -/
theorem harmonicMean_ge_minFac (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    let p := (Nat.card G).minFac
    ((p : ℚ) * (Nat.card G : ℚ)) / (((p : ℚ) - 1) * (Nat.card G : ℚ) + 1) ≤
      harmonicMean G := by
  intro p
  have hcard1 : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›
  have hp : p.Prime := Nat.minFac_prime hcard1.ne'
  have hGpos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hmGpos : 0 < Monoid.invOrderSum G := Monoid.invOrderSum_pos G
  have hp0 : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hden_pos : (0 : ℚ) < (((p : ℚ) - 1) * (Nat.card G : ℚ) + 1) := by positivity
  have hrew : ((p : ℚ) * (Nat.card G : ℚ)) / (((p : ℚ) - 1) * (Nat.card G : ℚ) + 1) =
      (Nat.card G : ℚ) / ((((p : ℚ) - 1) * (Nat.card G : ℚ) + 1) / (p : ℚ)) := by
    field_simp [hp0.ne', hden_pos.ne']
  rw [harmonicMean_eq_div, hrew]
  exact div_le_div_of_nonneg_left hGpos.le hmGpos (invOrderSum_le_minFac G)

end Lemma23

end Papers.arxiv_2310_00181

end
