module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Demirhan, Jacob Miller, Yixu Qiu,
   Thomas J. Tucker, Zheng Zhu, "Transitive and non-transitive subgroups of permutation groups",
   arXiv:2311.11497 (v1), https://arxiv.org/abs/2311.11497v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.PrimeDegree.Basic
public import PaperLib.GroupTheory.Perm.PrimeDegree.Burnside
public import PaperLib.GroupTheory.Perm.PrimeDegree.Wielandt
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Permutation Groups of Prime Degree

This module formalizes Section 4 of Arda Demirhan, Jacob Miller, Yixu Qiu, Thomas J. Tucker, and
Zheng Zhu, *"Transitive and non-transitive subgroups of permutation groups"*
(`arXiv:2311.11497v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_11497.wielandt_normalizer_quotient` and
  `Papers.arxiv_2311_11497.index_dvd_sub_one_of_normal_isPretransitive`: Wielandt's normalizer
  quotient theorem for transitive subgroups of $\mathrm{Sym}(\mathrm{Fin}\,q)$ of prime degree
  $q$, together with the intermediate quotient index divisibility $[A : N] \mid q - 1$ for
  transitive normal subgroups $N \trianglelefteq A$.
- `Papers.arxiv_2311_11497.burnside_prime_degree`: Burnside's dichotomy for transitive
  subgroups of $\mathrm{Sym}(\mathrm{Fin}\,q)$ of prime degree $q$ (conjugate into
  $\mathrm{AGL}(1, q)$ via a bijection $\mathrm{Fin}\,q \simeq \mathrm{ZMod}\,q$, or
  $2$-transitive with a nonabelian simple normal subgroup).
- `Papers.arxiv_2311_11497.simple_normal_le` and
  `Papers.arxiv_2311_11497.eq_bot_of_normal_of_not_dvd_index`: containment of a transitive
  simple normal subgroup $H \trianglelefteq G \le \mathrm{Sym}(\mathrm{Fin}\,q)$ in every
  nontrivial normal subgroup of $G$, and triviality of normal subgroups whose index is divisible
  by a prime not dividing $[G : H]$.
- `Papers.arxiv_2311_11497.eq_bot_of_normal_of_dvd_index_perm_prime` and
  `Papers.arxiv_2311_11497.eq_bot_of_normal_of_dvd_index_of_lt_prime`: triviality of normal
  subgroups $B \trianglelefteq A$ with $p \mid [A : B]$ both for transitive $A \le
  \mathrm{Sym}(\mathrm{Fin}\,p)$ and for transitive $A \le \mathrm{Sym}(\mathrm{Fin}\,q)$
  when $p < q$ are primes with $p \nmid q - 1$.
- `Papers.arxiv_2311_11497.dvd_index_of_normal_of_dvd_index_of_lt_prime`,
  `Papers.arxiv_2311_11497.dvd_index_witness_perm_fin_five`,
  `Papers.arxiv_2311_11497.not_eq_bot_of_dvd_index_of_dvd_sub_one`, and
  `Papers.arxiv_2311_11497.not_eq_bot_of_dvd_index_composite_degree`: index divisibility
  $q \mid [A : B]$ under the same hypotheses, an explicit witness on $\mathrm{Sym}(\mathrm{Fin}\,5)$
  for $p = 3 < q = 5$, and sharpness witnesses showing necessity of $p \nmid q - 1$ and prime
  degree.

## Source correspondence

- Theorem 4.1: `Papers.arxiv_2311_11497.wielandt_normalizer_quotient` and
  `Papers.arxiv_2311_11497.index_dvd_sub_one_of_normal_isPretransitive`.
- Theorem 4.2: `Papers.arxiv_2311_11497.burnside_prime_degree`.
- Lemma 4.1: `Papers.arxiv_2311_11497.simple_normal_le` and
  `Papers.arxiv_2311_11497.eq_bot_of_normal_of_not_dvd_index`.
- Proposition 4.1:
  `Papers.arxiv_2311_11497.eq_bot_of_normal_of_dvd_index_perm_prime` (literal degree-$p$
  statement) and `Papers.arxiv_2311_11497.eq_bot_of_normal_of_dvd_index_of_lt_prime`
  (intended degree-$q$ statement), together with sharpness witnesses
  `Papers.arxiv_2311_11497.not_eq_bot_of_dvd_index_of_dvd_sub_one` and
  `Papers.arxiv_2311_11497.not_eq_bot_of_dvd_index_composite_degree`.
- Lemma 4.2: `Papers.arxiv_2311_11497.dvd_index_of_normal_of_dvd_index_of_lt_prime`
  and `Papers.arxiv_2311_11497.dvd_index_witness_perm_fin_five`.

## Formalization Notes

1. In `arXiv:2311.11497v1`, Theorem 4.1 includes simplicity of $A$ among its
   hypotheses; simplicity is unnecessary for Wielandt's theorem and is omitted in
   `wielandt_normalizer_quotient`.
2. Theorem 4.2 states $A \le \mathrm{A}_1(q)$ literally; for $A \le
   \mathrm{Sym}(\mathrm{Fin}\,q)$, the affine branch holds up to conjugation along a bijection
   $\mathrm{Fin}\,q \simeq \mathrm{ZMod}\,q$ (see
   `Equiv.Perm.burnside_prime_degree_sharpness_not_literal_subgroup_zmod_five`), and the second
   branch yields a nonabelian simple normal subgroup of $A$.
3. Lemma 4.1 omits the hypothesis that $q$ is prime from its statement while
   invoking $q$-cycle centralizers in its proof (see composite-degree counterexample
   `Equiv.Perm.not_simple_normal_le_composite_degree_twelve`).
4. Proposition 4.1 and Lemma 4.2 write "$A$ is a transitive
   subgroup of $S_p$" in their statements whereas their proofs apply Burnside's and Wielandt's
   theorems to $A \le S_q$ and use $q \mid |A|$; both the literal $S_p$ version of Proposition 4.1
   and the intended $S_q$ versions of Proposition 4.1 and Lemma 4.2 are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2311_11497

/-! ### Wielandt's Normalizer Quotient Theorem -/

/-- For a prime $q$ and a transitive subgroup $A \le \mathrm{Sym}(\mathrm{Fin}\,q)$, the
normalizer quotient $N_{\mathrm{Sym}(\mathrm{Fin}\,q)}(A) / A$ is cyclic and its cardinality
divides $q - 1$. -/
theorem wielandt_normalizer_quotient {q : ℕ} (hq : q.Prime)
    (A : Subgroup (Equiv.Perm (Fin q))) (hA : MulAction.IsPretransitive A (Fin q)) :
    IsCyclic (↥(Subgroup.normalizer A) ⧸ A.subgroupOf (Subgroup.normalizer A)) ∧
      Nat.card (↥(Subgroup.normalizer A) ⧸ A.subgroupOf (Subgroup.normalizer A)) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  exact Equiv.Perm.wielandt_normalizer_quotient (Nat.card_fin q) A hA

/-- For a prime $q$, if $A \le \mathrm{Sym}(\mathrm{Fin}\,q)$ and $N \trianglelefteq A$ acts
transitively on $\mathrm{Fin}\,q$, then $[A : N]$ divides $q - 1$. -/
theorem index_dvd_sub_one_of_normal_isPretransitive {q : ℕ} (hq : q.Prime)
    (A : Subgroup (Equiv.Perm (Fin q))) (N : Subgroup A) [N.Normal]
    (hN : MulAction.IsPretransitive N (Fin q)) :
    N.index ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let N' : Subgroup (Equiv.Perm (Fin q)) := N.map A.subtype
  have hN' : MulAction.IsPretransitive N' (Fin q) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨n, hn⟩ := hN.exists_smul_eq x y
    exact ⟨⟨(n : A), n, n.2, rfl⟩, hn⟩
  have hNA : N' ≤ A := Subgroup.map_subtype_le N
  have hAN' : A ≤ Subgroup.normalizer N' := by
    intro a ha
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨⟨a, ha⟩ * n * ⟨a, ha⟩⁻¹, ‹N.Normal›.conj_mem n hn ⟨a, ha⟩, ?_⟩
      simp [mul_assoc]
    · rintro ⟨n, hn, hgn⟩
      refine ⟨⟨a, ha⟩⁻¹ * n * ⟨a, ha⟩, ‹N.Normal›.conj_mem' n hn ⟨a, ha⟩, ?_⟩
      have hgn' : (n : Equiv.Perm (Fin q)) = a * g * a⁻¹ := hgn
      simp [hgn', mul_assoc]
  have hdvd :=
    (Equiv.Perm.wielandt_intermediate_quotient_dvd (Nat.card_fin q) N' A hN' hNA hAN').2
  have hsub : N'.subgroupOf A = N := by
    ext ⟨x, hx⟩
    simp only [N', Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨a, h, heq⟩ ↦ (Subtype.ext heq : a = ⟨x, hx⟩) ▸ h,
      fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩
  rw [hsub, ← Subgroup.index_eq_card] at hdvd
  exact hdvd

/-! ### Burnside's Prime-Degree Theorem -/

/-- Every transitive subgroup $A \le \mathrm{Sym}(\mathrm{Fin}\,q)$ of prime degree $q$ either
conjugates into `Equiv.Perm.affinePermSubgroup q` along a bijection
$\mathrm{Fin}\,q \simeq \mathrm{ZMod}\,q$, or acts $2$-transitively on $\mathrm{Fin}\,q$ and
contains a nonabelian simple normal subgroup. -/
theorem burnside_prime_degree {q : ℕ} (hq : q.Prime)
    (A : Subgroup (Equiv.Perm (Fin q))) (hA : MulAction.IsPretransitive A (Fin q)) :
    (∃ e : Fin q ≃ ZMod q,
      Subgroup.map e.permCongrHom.toMonoidHom A ≤ Equiv.Perm.affinePermSubgroup q) ∨
    (MulAction.IsMultiplyPretransitive A (Fin q) 2 ∧
      ∃ B : Subgroup A, B.Normal ∧ Group.IsNonabelianSimple B) := by
  have : Fact q.Prime := ⟨hq⟩
  exact Equiv.Perm.burnside_prime_degree_of_card (Nat.card_fin q) A hA

/-! ### Normal Subgroups Containing a Transitive Simple Normal Subgroup -/

/-- If $q$ is prime and $H \trianglelefteq G \le \mathrm{Sym}(\mathrm{Fin}\,q)$ is a simple
normal subgroup acting transitively on $\mathrm{Fin}\,q$, then every nontrivial normal subgroup
$N \trianglelefteq G$ contains $H$. -/
theorem simple_normal_le {q : ℕ} (hq : q.Prime)
    (G : Subgroup (Equiv.Perm (Fin q))) (H : Subgroup G) [H.Normal] [IsSimpleGroup H]
    (hH : MulAction.IsPretransitive H (Fin q)) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    H ≤ N := by
  have : Fact q.Prime := ⟨hq⟩
  exact Equiv.Perm.simple_normal_le_of_normal_ne_bot_of_prime_card (Nat.card_fin q) G H hH N hN

/-- If $q$ is prime, $H \trianglelefteq G \le \mathrm{Sym}(\mathrm{Fin}\,q)$ is a transitive
simple normal subgroup, and $p$ is a prime not dividing $[G : H]$, then any normal subgroup
$N \trianglelefteq G$ with $p \mid [G : N]$ is trivial. -/
theorem eq_bot_of_normal_of_not_dvd_index {q : ℕ} (hq : q.Prime)
    (G : Subgroup (Equiv.Perm (Fin q))) (H : Subgroup G) [H.Normal] [IsSimpleGroup H]
    (hH : MulAction.IsPretransitive H (Fin q)) {p : ℕ} (hp : p.Prime)
    (hpH : ¬ p ∣ H.index) (N : Subgroup G) [N.Normal] (hpN : p ∣ N.index) :
    N = ⊥ := by
  have : Fact q.Prime := ⟨hq⟩
  exact Equiv.Perm.eq_bot_of_normal_of_not_dvd_index_of_prime_card (Nat.card_fin q) G H hH hp
    hpH N hpN

/-! ### Triviality and Index Divisibility for Normal Subgroups of Prime-Degree Groups -/

/-- For a prime $p$, if $A \le \mathrm{Sym}(\mathrm{Fin}\,p)$ acts transitively on
$\mathrm{Fin}\,p$ and $B \trianglelefteq A$ is a normal subgroup with $p \mid [A : B]$, then
$B = \bot$. -/
theorem eq_bot_of_normal_of_dvd_index_perm_prime {p : ℕ} (hp : p.Prime)
    (A : Subgroup (Equiv.Perm (Fin p))) (hA : MulAction.IsPretransitive A (Fin p))
    (B : Subgroup A) [B.Normal] (hpB : p ∣ B.index) :
    B = ⊥ := by
  by_contra hB
  have : Fact p.Prime := ⟨hp⟩
  have hB_trans : MulAction.IsPretransitive B (Fin p) :=
    Equiv.Perm.isPretransitive_of_normal_of_ne_bot_of_prime_card (Nat.card_fin p) A hA B hB
  let B' : Subgroup (Equiv.Perm (Fin p)) := B.map A.subtype
  have hB'_trans : MulAction.IsPretransitive B' (Fin p) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨b, hb⟩ := hB_trans.exists_smul_eq x y
    exact ⟨⟨(b : A), b, b.2, rfl⟩, hb⟩
  have hpB' : p ∣ Nat.card B' := by
    have h := TauCeti.natCard_dvd_natCard_of_isPretransitive (X := Fin p) B'
    rwa [Nat.card_fin] at h
  have hpB_card : p ∣ Nat.card B := by
    have eB : B ≃* B' := Subgroup.equivMapOfInjective B A.subtype A.subtype_injective
    rwa [Nat.card_congr eB.toEquiv]
  have hp2_A : p * p ∣ Nat.card A := by
    rw [← Subgroup.card_mul_index B]
    exact mul_dvd_mul hpB_card hpB
  have hA_fac : Nat.card A ∣ Nat.factorial p := by
    have hperm : Nat.card (Equiv.Perm (Fin p)) = Nat.factorial p := by
      rw [Nat.card_perm, Nat.card_fin]
    exact hperm ▸ Subgroup.card_subgroup_dvd_card A
  have hp2_fac : p * p ∣ p * Nat.factorial (p - 1) := by
    simpa [Nat.mul_factorial_pred hp.ne_zero] using hp2_A.trans hA_fac
  have hp_pred : p ∣ Nat.factorial (p - 1) := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_fac
  have hle_pred : p ≤ p - 1 := (Nat.Prime.dvd_factorial hp).mp hp_pred
  have hp_pos : 0 < p := hp.pos
  omega

/-- For primes $p < q$ with $p \nmid q - 1$, if $A \le \mathrm{Sym}(\mathrm{Fin}\,q)$ acts
transitively on $\mathrm{Fin}\,q$ and $B \trianglelefteq A$ is a normal subgroup with
$p \mid [A : B]$, then $B = \bot$. -/
theorem eq_bot_of_normal_of_dvd_index_of_lt_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpq_ndvd : ¬ p ∣ q - 1) (A : Subgroup (Equiv.Perm (Fin q)))
    (hA : MulAction.IsPretransitive A (Fin q)) (B : Subgroup A) [B.Normal]
    (hpB : p ∣ B.index) :
    B = ⊥ := by
  have : Fact q.Prime := ⟨hq⟩
  rcases burnside_prime_degree hq A hA with ⟨e, he⟩ | ⟨_, N, hN_norm, hN_simple⟩
  · exfalso
    have hpA : p ∣ Nat.card A := by
      rw [← Subgroup.card_mul_index B]
      exact dvd_mul_of_dvd_right hpB _
    have hA_aff : Nat.card A ∣ q * (q - 1) := by
      let A' := Subgroup.map e.permCongrHom.toMonoidHom A
      have eA : A ≃* A' := e.permCongrHom.subgroupMap A
      have h1 : Nat.card A = Nat.card A' := Nat.card_congr eA.toEquiv
      have h2 : Nat.card A' ∣ Nat.card (Equiv.Perm.affinePermSubgroup q) :=
        Subgroup.card_dvd_of_le he
      rw [Equiv.Perm.natCard_affinePermSubgroup q] at h2
      exact h1 ▸ h2
    have hp_mul : p ∣ q * (q - 1) := hpA.trans hA_aff
    rcases hp.dvd_mul.mp hp_mul with hpq_dvd | hp_sub
    · rcases hq.eq_one_or_self_of_dvd p hpq_dvd with hp1 | rfl
      · exact hp.ne_one hp1
      · exact Nat.lt_irrefl p hpq
    · exact hpq_ndvd hp_sub
  · have : IsSimpleGroup N := hN_simple.toIsSimpleGroup
    have hN_ne : N ≠ ⊥ := fun hbot ↦ by
      have hsub : Subsingleton N := hbot ▸ inferInstance
      exact false_of_nontrivial_of_subsingleton N
    have hN_trans : MulAction.IsPretransitive N (Fin q) :=
      Equiv.Perm.isPretransitive_of_normal_of_ne_bot_of_prime_card (Nat.card_fin q) A hA N hN_ne
    have hN_idx : N.index ∣ q - 1 :=
      index_dvd_sub_one_of_normal_isPretransitive hq A N hN_trans
    have hpN : ¬ p ∣ N.index := fun h ↦ hpq_ndvd (h.trans hN_idx)
    exact eq_bot_of_normal_of_not_dvd_index hq A N hN_trans hp hpN B hpB

/-- For primes $p < q$ with $p \nmid q - 1$, if $A \le \mathrm{Sym}(\mathrm{Fin}\,q)$ acts
transitively on $\mathrm{Fin}\,q$ and $B \trianglelefteq A$ is a normal subgroup with
$p \mid [A : B]$, then $q \mid [A : B]$. -/
theorem dvd_index_of_normal_of_dvd_index_of_lt_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpq_ndvd : ¬ p ∣ q - 1) (A : Subgroup (Equiv.Perm (Fin q)))
    (hA : MulAction.IsPretransitive A (Fin q)) (B : Subgroup A) [B.Normal]
    (hpB : p ∣ B.index) :
    q ∣ B.index := by
  have : Nonempty (Fin q) := ⟨⟨0, hq.pos⟩⟩
  have hB : B = ⊥ :=
    eq_bot_of_normal_of_dvd_index_of_lt_prime hp hq hpq hpq_ndvd A hA B hpB
  have hB_card : Nat.card B = 1 := by
    rw [hB]
    exact Nat.card_unique
  have hB_idx : B.index = Nat.card A := by
    have hmul := Subgroup.card_mul_index B
    rw [hB_card, one_mul] at hmul
    exact hmul
  have hqA : q ∣ Nat.card A := by
    have h := TauCeti.natCard_dvd_natCard_of_isPretransitive (X := Fin q) A
    rwa [Nat.card_fin] at h
  exact hB_idx ▸ hqA

/-- Intended-domain witness for prime-degree normal subgroup index divisibility: for
$p = 3 < q = 5$, $A = \mathrm{Sym}(\mathrm{Fin}\,5)$, and $B = \bot \trianglelefteq A$, all
hypotheses hold simultaneously and $5 \mid [A : B]$. -/
theorem dvd_index_witness_perm_fin_five :
    let A : Subgroup (Equiv.Perm (Fin 5)) := ⊤
    let B : Subgroup A := ⊥
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ 3 < 5 ∧ ¬ 3 ∣ 5 - 1 ∧
      MulAction.IsPretransitive A (Fin 5) ∧ B.Normal ∧ 3 ∣ B.index ∧ 5 ∣ B.index := by
  let A : Subgroup (Equiv.Perm (Fin 5)) := ⊤
  let B : Subgroup A := ⊥
  have hA : MulAction.IsPretransitive A (Fin 5) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  have hB_norm : B.Normal := inferInstance
  have hB_card : Nat.card B = 1 := Nat.card_unique
  have hA_card : Nat.card A = 120 := by
    rw [Nat.card_congr (Subgroup.topEquiv : A ≃* Equiv.Perm (Fin 5)).toEquiv,
      Nat.card_perm, Nat.card_fin]
    decide
  have hB_idx : B.index = 120 := by
    have hmul := Subgroup.card_mul_index B
    rw [hB_card, one_mul, hA_card] at hmul
    exact hmul
  have h3B : 3 ∣ B.index := ⟨40, by rw [hB_idx]⟩
  have h5B : 5 ∣ B.index :=
    dvd_index_of_normal_of_dvd_index_of_lt_prime Nat.prime_three Nat.prime_five
      (by decide) (by decide) A hA B h3B
  exact ⟨Nat.prime_three, Nat.prime_five, by decide, by decide, hA, hB_norm, h3B, h5B⟩

/-- Sharpness witness for the non-divisibility hypothesis $p \nmid q - 1$: for primes
$p = 2 < q = 3$ (so $2 \mid 3 - 1$), $A = \mathrm{Sym}(\mathrm{Fin}\,3)$ acts transitively on
$\mathrm{Fin}\,3$ and $B = \mathrm{Alt}(\mathrm{Fin}\,3) \trianglelefteq A$ satisfies
$2 \mid [A : B]$, yet $B \neq \bot$ and $3 \nmid [A : B]$. -/
theorem not_eq_bot_of_dvd_index_of_dvd_sub_one :
    let A : Subgroup (Equiv.Perm (Fin 3)) := ⊤
    let B : Subgroup A := (alternatingGroup (Fin 3)).subgroupOf A
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ 2 < 3 ∧ 2 ∣ 3 - 1 ∧
      MulAction.IsPretransitive A (Fin 3) ∧ B.Normal ∧
      2 ∣ B.index ∧ B ≠ ⊥ ∧ ¬ 3 ∣ B.index := by
  let A : Subgroup (Equiv.Perm (Fin 3)) := ⊤
  let B : Subgroup A := (alternatingGroup (Fin 3)).subgroupOf A
  have hA : MulAction.IsPretransitive A (Fin 3) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  have hB_norm : B.Normal := inferInstance
  have hA_card : Nat.card A = 6 := by
    rw [Nat.card_congr (Subgroup.topEquiv : A ≃* Equiv.Perm (Fin 3)).toEquiv,
      Nat.card_perm, Nat.card_fin]
    decide
  have hB_card : Nat.card B = 3 := by
    have heq : Nat.card B = Nat.card (alternatingGroup (Fin 3)) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (le_top : alternatingGroup (Fin 3) ≤ A)).toEquiv
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 3)
    have hperm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide
    omega
  have hB_idx : B.index = 2 := by
    have hmul := Subgroup.card_mul_index B
    rw [hB_card, hA_card] at hmul
    omega
  have hB_ne : B ≠ ⊥ := by
    intro hbot
    rw [hbot, Nat.card_unique] at hB_card
    omega
  refine ⟨Nat.prime_two, Nat.prime_three, by decide, by decide, hA, hB_norm,
    ⟨1, by rw [hB_idx]⟩, hB_ne, by rw [hB_idx]; decide⟩

/-- Sharpness witness showing necessity of prime degree: for composite $n = 4$ and $p = 2$,
$A = \mathrm{Sym}(\mathrm{Fin}\,4)$ acts transitively on $\mathrm{Fin}\,4$ and
$B = \mathrm{Alt}(\mathrm{Fin}\,4) \trianglelefteq A$ satisfies $2 \mid [A : B]$, yet
$B \neq \bot$. -/
theorem not_eq_bot_of_dvd_index_composite_degree :
    let A : Subgroup (Equiv.Perm (Fin 4)) := ⊤
    let B : Subgroup A := (alternatingGroup (Fin 4)).subgroupOf A
    ¬ Nat.Prime 4 ∧ Nat.Prime 2 ∧ MulAction.IsPretransitive A (Fin 4) ∧
      B.Normal ∧ 2 ∣ B.index ∧ B ≠ ⊥ := by
  let A : Subgroup (Equiv.Perm (Fin 4)) := ⊤
  let B : Subgroup A := (alternatingGroup (Fin 4)).subgroupOf A
  have hA : MulAction.IsPretransitive A (Fin 4) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  have hB_norm : B.Normal := inferInstance
  have hA_card : Nat.card A = 24 := by
    rw [Nat.card_congr (Subgroup.topEquiv : A ≃* Equiv.Perm (Fin 4)).toEquiv,
      Nat.card_perm, Nat.card_fin]
    decide
  have hB_card : Nat.card B = 12 := by
    have heq : Nat.card B = Nat.card (alternatingGroup (Fin 4)) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (le_top : alternatingGroup (Fin 4) ≤ A)).toEquiv
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 4)
    have hperm : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide
    omega
  have hB_idx : B.index = 2 := by
    have hmul := Subgroup.card_mul_index B
    rw [hB_card, hA_card] at hmul
    omega
  have hB_ne : B ≠ ⊥ := by
    intro hbot
    rw [hbot, Nat.card_unique] at hB_card
    omega
  exact ⟨by decide, Nat.prime_two, hA, hB_norm, ⟨1, by rw [hB_idx]⟩, hB_ne⟩

end Papers.arxiv_2311_11497
