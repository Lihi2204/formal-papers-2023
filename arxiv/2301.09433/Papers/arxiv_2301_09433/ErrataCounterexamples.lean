module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randhir Singh, S. C. Patekar, "On the Clean
   Graph of a Ring", arXiv:2301.09433, https://arxiv.org/abs/2301.09433v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09433.PerfectMatching
public import Papers.arxiv_2301_09433.WienerIndex

import Mathlib.Tactic.FinCases

/-!
# Boundary Counterexamples for Statement Discrepancies in `arXiv:2301.09433`

This module formalizes concrete counterexamples on canonical $\mathbb{Z}_n$ carriers witnessing
the exact boundary conditions required for Proposition 3.2(1), Theorem 3.1(1)–(2),
Corollary 3.1(2), Table 1 (row 2), and Theorem 3.2 of Randhir Singh and S. C. Patekar,
*On the Clean Graph of a Ring* (`arXiv:2301.09433`).

## Main declarations

- `Papers.arxiv_2301_09433.counterexample_prop3_2_and_thm3_1_at_two`: at $n = 2$ ($k = 1$),
  $Cl_2(\mathbb{Z}_2)$ is connected with $\mathrm{ediam}(Cl_2(\mathbb{Z}_2)) = 0$ and
  $W(Cl_2(\mathbb{Z}_2)) = 0$ (whereas Proposition 3.2(1) and Theorem 3.1(1) state $\infty$ for
  all $k = 1$).
- `Papers.arxiv_2301_09433.counterexample_thm3_1_at_thirty`: at $n = 30 = 2 \cdot 3 \cdot 5$
  ($k = 3$, $\phi(30) = 8$, $r = 4$), $W(Cl_2(\mathbb{Z}_{30})) = 2588$, differing from the
  uncorrected $k \ge 3$ formula ($2756$) and Table 1 row 2 ($708$).
- `Papers.arxiv_2301_09433.counterexample_table2_at_twelve_twenty_twentyfour_thirtysix`: for
  $n \in \{12, 20, 24, 36\}$, $4 \mid n$ so $r \in \{4, 8\}$ rather than $2$, giving
  $W(Cl_2(\mathbb{Z}_n)) = 114, 492, 500, 1142$ rather than Table 2's $110, 488, 488, 1138$.
- `Papers.arxiv_2301_09433.counterexample_thm3_2_at_three`: at $n = 3$ ($k = 1$),
  $Cl_2(\mathbb{Z}_3)$ has $2$ vertices and $0$ edges, so it has no perfect matching and
  $\mu(Cl_2(\mathbb{Z}_3)) = 0 \neq \phi(3)(2^1 - 1)/2 = 1$.

## Source correspondence

- `main.tex`: Proposition 3.2, Theorem 3.1, Corollary 3.1(2), Table 1, Table 2,
  and Theorem 3.2.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2301_09433

open scoped CleanGraph

/-- **Counterexample for Proposition 3.2(1) and Theorem 3.1(1) at $n = 2$ ($k = 1$)**:
$n = 2$ has $k = 1$ prime divisor, yet $Cl_2(\mathbb{Z}_2)$ is connected with extended diameter
$0 \neq \top$ and Wiener index $0 \neq \top$. -/
theorem counterexample_prop3_2_and_thm3_1_at_two :
    (∀ e : ZMod 2, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
    (2 : ℕ).primeFactors.card = 1 ∧
    (nonzeroCleanGraph (ZMod 2)).Connected ∧
    (nonzeroCleanGraph (ZMod 2)).ediam = 0 ∧
    (nonzeroCleanGraph (ZMod 2)).ediam ≠ ⊤ ∧
    wienerIndex (nonzeroCleanGraph (ZMod 2)) = 0 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 2)) ≠ ⊤ := by
  have hidem : ∀ e : ZMod 2, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e _
    fin_cases e <;> [left; right] <;> rfl
  have hk : (2 : ℕ).primeFactors.card = 1 := by
    rw [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton]
  have hed : (nonzeroCleanGraph (ZMod 2)).ediam = 0 := ediam_nonzeroCleanGraph_zmod_two.1
  have hw : wienerIndex (nonzeroCleanGraph (ZMod 2)) = 0 := wienerIndex_nonzeroCleanGraph_zmod_two
  have _ : Nonempty (NonzeroIdempotent (ZMod 2) × (ZMod 2)ˣ) :=
    ⟨(⟨1, IsIdempotentElem.one, one_ne_zero⟩, 1)⟩
  have hconn : (nonzeroCleanGraph (ZMod 2)).Connected :=
    (SimpleGraph.connected_iff_ediam_ne_top).mpr (by rw [hed]; decide)
  refine ⟨hidem, hk, hconn, hed, ?_, hw, ?_⟩
  · rw [hed]; decide
  · rw [hw]; decide

/-- **Counterexample for Theorem 3.1(2), Corollary 3.1(2), and Table 1 (row 2) at $n = 30$**:
for $n = 30 = 2 \cdot 3 \cdot 5$ ($k = 3$, $\phi(30) = 8$, $r = 4$),
$W(Cl_2(\mathbb{Z}_{30})) = 2588$, whereas the paper's $k \ge 3$ expression evaluates to
$2756$ and Table 1 row 2 evaluates to $708$. -/
theorem counterexample_thm3_1_at_thirty :
    (30 : ℕ).primeFactors.card = 3 ∧
    Nat.totient 30 = 8 ∧
    Fintype.card (SelfInvUnits (ZMod 30)) = 4 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 30)) = 2588 ∧
    (8 ^ 2 * (2 * 2 ^ (2 * 3) - 5 * 2 ^ 3 + 5) - 8 * (2 ^ (2 * 3) - 2 ^ 3 + 3) + 2 ^ 3 * 4) / 2 =
      2756 ∧
    (29 * 8 ^ 2 - 59 * 8 + 32) / 2 = 708 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hpf : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    have hcop23 : Nat.Coprime 2 3 := (Nat.coprime_primes hp2 hp3).mpr (by decide)
    have hcop65 : Nat.Coprime (2 * 3) 5 :=
      Nat.Coprime.mul_left ((Nat.coprime_primes hp2 hp5).mpr (by decide))
        ((Nat.coprime_primes hp3 hp5).mpr (by decide))
    rw [h30, Nat.Coprime.primeFactors_mul hcop65, Nat.Coprime.primeFactors_mul hcop23,
      hp2.primeFactors, hp3.primeFactors, hp5.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hk : (30 : ℕ).primeFactors.card = 3 := by
    rw [hpf, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have htot : Nat.totient 30 = 8 := by decide
  have hr : Fintype.card (SelfInvUnits (ZMod 30)) = 4 := by
    have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    have hfac2 : (30 : ℕ).factorization 2 = 1 := by
      rw [h30, Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Finsupp.add_apply,
        hp2.factorization_self,
        Finsupp.notMem_support_iff.mp (by simp [hp3.primeFactors]),
        Finsupp.notMem_support_iff.mp (by simp [hp5.primeFactors])]
      simp
    have herase : ((30 : ℕ).primeFactors.erase 2).card = 2 := by
      rw [hpf]
      have hset : ({2, 3, 5} : Finset ℕ).erase 2 = {3, 5} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hset, Finset.card_pair (by decide)]
    rw [card_selfInvUnits_zmod 30, hfac2, herase]
    norm_num
  refine ⟨hk, htot, hr, ?_, by norm_num, by norm_num⟩
  rw [wienerIndex_nonzeroCleanGraph_zmod 30 (by omega), hk, htot, hr]
  norm_num

/-- **Counterexample for Table 2 at $n \in \{12, 20, 24, 36\}$**:
Table 2 assigns the $2^1 \parallel n$ ($r = 2$) values $110, 488, 488, 1138$ to
$n = 12, 20, 24, 36$, whereas $4 \mid n$ gives $r \in \{4, 8\}$ and true Wiener indices
$114, 492, 500, 1142$. -/
theorem counterexample_table2_at_twelve_twenty_twentyfour_thirtysix :
    wienerIndex (nonzeroCleanGraph (ZMod 12)) = 114 ∧
    (114 : ℕ∞) ≠ 110 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 20)) = 492 ∧
    (492 : ℕ∞) ≠ 488 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 24)) = 500 ∧
    (500 : ℕ∞) ≠ 488 ∧
    wienerIndex (nonzeroCleanGraph (ZMod 36)) = 1142 ∧
    (1142 : ℕ∞) ≠ 1138 := by
  obtain ⟨_, _, h12, _, _, h20, _, h24, _, h36⟩ := wienerIndex_nonzeroCleanGraph_table2_values
  refine ⟨h12, by decide, h20, by decide, h24, by decide, h36, by decide⟩

/-- **Counterexample for Theorem 3.2 at $n = 3$ ($k = 1$)**:
$n = 3$ is prime ($k = 1$) with $\phi(3) = 2$, yet $Cl_2(\mathbb{Z}_3)$ has no edges, admits no
perfect matching, and has $\mu(Cl_2(\mathbb{Z}_3)) = 0 \neq \phi(3)(2^1 - 1)/2 = 1$. -/
theorem counterexample_thm3_2_at_three :
    Nat.Prime 3 ∧
    (3 : ℕ).primeFactors.card = 1 ∧
    (¬ ∃ M : (nonzeroCleanGraph (ZMod 3)).Subgraph, M.IsPerfectMatching) ∧
    matchingNumber (nonzeroCleanGraph (ZMod 3)) = 0 ∧
    Nat.totient 3 * (2 ^ (3 : ℕ).primeFactors.card - 1) / 2 = 1 := by
  have hp3 : Nat.Prime 3 := by decide
  have hk : (3 : ℕ).primeFactors.card = 1 := by
    rw [hp3.primeFactors, Finset.card_singleton]
  have he1 : ∀ e : NonzeroIdempotent (ZMod 3), e.1 = 1 := by
    rintro ⟨⟨ev, hev⟩, hidem, hne0⟩
    change ev < 3 at hev
    rcases ev with _ | _ | _ | ev
    · exact False.elim (hne0 rfl)
    · rfl
    · have hv := congrArg ZMod.val hidem
      simp only [Nat.reduceAdd, zero_add, Fin.reduceFinMk, Fin.isValue] at hv
      exact absurd hv (by decide)
    · omega
  have hsub_idem : Subsingleton (NonzeroIdempotent (ZMod 3)) :=
    ⟨fun a b ↦ Subtype.ext ((he1 a).trans (he1 b).symm)⟩
  have hno_adj : ∀ x y : NonzeroIdempotent (ZMod 3) × (ZMod 3)ˣ,
      ¬ (nonzeroCleanGraph (ZMod 3)).Adj x y := by
    intro x y hadj
    rcases x with ⟨e, u⟩
    rcases y with ⟨f, v⟩
    have hef : e = f := hsub_idem.elim e f
    subst hef
    rcases hadj with ⟨hne, hrel⟩
    rw [he1 e, mul_one] at hrel
    rcases hrel with h0 | h1
    · revert h0; decide
    · fin_cases u <;> fin_cases v
      · exact hne rfl
      · have hv := congrArg (fun x : (ZMod 3)ˣ ↦ x.1.val) h1; dsimp at hv; revert hv; decide
      · have hv := congrArg (fun x : (ZMod 3)ˣ ↦ x.1.val) h1; dsimp at hv; revert hv; decide
      · exact hne rfl
  have hno_pm : ¬ ∃ M : (nonzeroCleanGraph (ZMod 3)).Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    let x₀ : NonzeroIdempotent (ZMod 3) × (ZMod 3)ˣ :=
      (⟨1, IsIdempotentElem.one, one_ne_zero⟩, 1)
    obtain ⟨w, hw, _⟩ := hM x₀
    exact hno_adj x₀ w (M.adj_sub hw)
  have hmatch0 : matchingNumber (nonzeroCleanGraph (ZMod 3)) = 0 :=
    SimpleGraph.matchingNumber_eq_zero_iff.mpr
      (SimpleGraph.ext (funext fun x ↦ funext fun y ↦
        propext ⟨fun h ↦ False.elim (hno_adj x y h), False.elim⟩))
  refine ⟨hp3, hk, hno_pm, hmatch0, ?_⟩
  rw [hk]
  decide

end Papers.arxiv_2301_09433
