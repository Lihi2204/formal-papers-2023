module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2308_16553.TwoLengthsEven
public import Papers.arxiv_2308_16553.TwoLengthsOddCoprime

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Two-Length Classification, Examples 3.11–3.15, and Prime Seating Conjecture

This module formalizes in Lean with standard axioms the main classification theorem for two-length
perfect matchings, its worked examples, and the odd-prime seating conjecture from Meszka, Pasotti,
and Pellegrini, *The seating couple problem in even case* (`arXiv:2308.16553`):

- The congruence-class decomposition equivalence (`exists_pm_twoLengths_iff_exists_family`)
  reducing $\{x^{n-a}, y^a\}$ on $K_{2n}$ with $d = \gcd(x, y, 2n) \mid n$ to $d$ matchings
  $F_0, \dots, F_{d-1}$ on $K_{2\bar{n}}$ with $\sum_{i=0}^{d-1} a_i = a$.
- Theorem 1.4 (`exists_isPerfectMatching_twoLengths_iff`): complete necessary and
  sufficient conditions for $K_{2n}$ to admit a perfect matching with circular edge-length multiset
  $\{x^{n-a}, y^a\}$ for distinct $1 \le x, y \le n$ and $1 \le a < n$.
- Examples 3.11–3.15 (`twoLengthsExample311` through `twoLengthsExample315` and their
  component families on $K_{2\bar{n}}$).
- Counterexample witnesses and sharp repairs for the compiled proof and example discrepancies (see
  `## Formalization notes` below).
- Conjecture 3 (`EvenPrimeSeatingConjecture`), its unconditional necessity
  direction (`even_filter_even_of_isPerfectMatching_prime`), the two-length case
  (`evenPrimeSeatingConjectureFor_of_card_toFinset_le_two`), and the unconditional $p = 3$ base
  case (`evenPrimeSeatingConjectureFor_three`).

## Main declarations

- `Papers.«arxiv-2308.16553».exists_pm_twoLengths_iff_exists_family`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_twoLengths_iff`
- `Papers.«arxiv-2308.16553».twoLengthsExample311`,
  `Papers.«arxiv-2308.16553».twoLengthsExample311_family`
- `Papers.«arxiv-2308.16553».twoLengthsExample312`,
  `Papers.«arxiv-2308.16553».twoLengthsExample312_family`,
  `Papers.«arxiv-2308.16553».twoLengthsExample312_dx_not_dvd`
- `Papers.«arxiv-2308.16553».twoLengthsExample313`,
  `Papers.«arxiv-2308.16553».twoLengthsExample313_family`
- `Papers.«arxiv-2308.16553».twoLengthsExample314`,
  `Papers.«arxiv-2308.16553».twoLengthsExample314_family`
- `Papers.«arxiv-2308.16553».twoLengthsExample315`,
  `Papers.«arxiv-2308.16553».twoLengthsExample315_family`,
  `Papers.«arxiv-2308.16553».not_exists_pm_K90_five15`
- `Papers.«arxiv-2308.16553».not_exists_pm_K10_five2_one3`,
  `Papers.«arxiv-2308.16553».exists_pm_K30_fifteen7_three8`,
  `Papers.«arxiv-2308.16553».exists_pm_K30_fifteen7_three8_family`
- `Papers.«arxiv-2308.16553».EvenPrimeSeatingConjectureFor`,
  `Papers.«arxiv-2308.16553».EvenPrimeSeatingConjecture`,
  `Papers.«arxiv-2308.16553».even_filter_even_of_isPerfectMatching_prime`,
  `Papers.«arxiv-2308.16553».evenPrimeSeatingConjectureFor_of_card_toFinset_le_two`,
  `Papers.«arxiv-2308.16553».evenPrimeSeatingConjectureFor_three`

## Source correspondence

- Section 1 (`main.tex` lines 180–202, Theorem 1.4) and Section 3 (`main.tex`
  lines 772–845): `exists_pm_twoLengths_iff_exists_family`,
  `exists_isPerfectMatching_twoLengths_iff`.
- Section 3 (`main.tex` lines 848–897, Examples 3.11–3.15):
  `twoLengthsExample311`–`twoLengthsExample315` and their component families.
- Section 5 (`main.tex` lines 1106–1117, Conjecture 3):
  `EvenPrimeSeatingConjectureFor`, `EvenPrimeSeatingConjecture`,
  `even_filter_even_of_isPerfectMatching_prime`,
  `evenPrimeSeatingConjectureFor_of_card_toFinset_le_two`,
  and `evenPrimeSeatingConjectureFor_three`.

## Formalization notes

Four discrepancies in the compiled source text are witnessed and repaired in this module:
- `main.tex` line 792 writes $\sum_{i=0}^{d-1} a_i = n$ in equation (3.1) whereas the total
  multiplicity of $\bar{y}$ is $\sum_{i=0}^{d-1} a_i = a$
  (`exists_pm_twoLengths_iff_exists_family`).
- `main.tex` lines 827 and 838 (Case (3) of Theorem 1.4) assume $e_x, e_y \le \bar{n}/2$
  and construct $L_{q-1} = \{\bar{x}^s, \bar{y}^{\bar{n}-s}\}$, which fails when $e_x = \bar{n}$
  or $e_y = \bar{n}$. For $n = 15, x = 15, y = 3, a = 8$ ($\bar{n} = 5, \bar{x} = 5, \bar{y} = 1,
  e_x = 5, q = 1, r = 3, s = 2$), `not_exists_pm_K10_five2_one3` proves $K_{10}$ has no perfect
  matching with $\{5^2, 1^3\}$, while `exists_pm_K30_fifteen7_three8` and
  `exists_pm_K30_fifteen7_three8_family` construct the repaired matching on $K_{30}$ from
  $\{5, 1^4\}, \{5, 1^4\}, \{5^5\}$ on $K_{10}$.
- `main.tex` line 864 (Example 3.12, $n = 25, x = 10, y = 15, a = 5$) states "$d_x$ does
  divides $n$", whereas $d_x = 10 \nmid 25 = n$ (`twoLengthsExample312_dx_not_dvd`); the example
  belongs to Case (1)(b) ($2a = 10 \ge d_x$).
- `main.tex` line 894 (Example 3.15, $n = 75, d = 5, \bar{n} = 15$) calls $F_0, \dots, F_4$
  matchings of $K_{90}$ rather than $K_{30} = K_{2\bar{n}}$; `not_exists_pm_K90_five15` proves no
  perfect matching of $K_{90}$ has length multiset $\{5^{15}\}$, while
  `twoLengthsExample315_family` realizes the five matchings on $K_{30}$.
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Arithmetic, Multiset, and Decomposition Helpers -/

private theorem filter_replicate_eq {α : Type*} (p : α → Prop) [DecidablePred p]
    (m : ℕ) (x : α) :
    (Multiset.replicate m x).filter p = if p x then Multiset.replicate m x else 0 := by
  induction m with
  | zero => simp
  | succ m ih => by_cases hp : p x <;> simp [Multiset.replicate_succ, hp, ih]

private theorem odd_of_dvd_odd {d x : ℕ} (hd : d ∣ x) (hx : Odd x) : Odd d :=
  Nat.not_even_iff_odd.mp fun hev ↦
    (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hd))

private theorem dvd_half_of_dvd_two_mul_of_odd {d n : ℕ} (hdn : d ∣ 2 * n) (hd : Odd d) : d ∣ n :=
  (Nat.coprime_two_right.mpr hd).dvd_of_dvd_mul_left hdn

private theorem coprime_gcd_left_of_gcd_three {n x y : ℕ}
    (h : Nat.gcd x (Nat.gcd y (2 * n)) = 1) : Nat.Coprime (Nat.gcd x (2 * n)) y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_))
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x (2 * n))
  · exact Nat.gcd_dvd_right _ _
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x (2 * n))

private theorem coprime_gcd_pair_of_gcd_three {n x y : ℕ}
    (h : Nat.gcd x (Nat.gcd y (2 * n)) = 1) :
    Nat.Coprime (Nat.gcd x (2 * n)) (Nat.gcd y (2 * n)) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_one
    ((coprime_gcd_left_of_gcd_three h).gcd_eq_one ▸
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left y (2 * n))))

private theorem even_sum_fin {d : ℕ} {f : Fin d → ℕ} (hf : ∀ i, Even (f i)) :
    Even (∑ i : Fin d, f i) := by
  classical
  have h : ∀ s : Finset (Fin d), Even (∑ i ∈ s, f i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih
  exact h Finset.univ

private theorem exists_odd_of_odd_sum_fin {d : ℕ} {f : Fin d → ℕ} (hsum : Odd (∑ i : Fin d, f i)) :
    ∃ i : Fin d, Odd (f i) := by
  by_contra h
  have hev : ∀ i, Even (f i) := fun i ↦ Nat.not_odd_iff_even.mp fun ho ↦ h ⟨i, ho⟩
  exact (Nat.not_even_iff_odd.mpr hsum) (even_sum_fin hev)

private theorem sum_fin_lt (d q v : ℕ) (hq : q ≤ d) :
    (∑ i : Fin d, if i.val < q then v else 0) = q * v := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter fun i : Fin d ↦ i.val < q).card = q := by
    have hb : (Finset.univ.filter fun i : Fin d ↦ i.val < q).card = (Finset.range q).card :=
      Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rwa [Finset.card_range] at hb
  rw [hcard]

private theorem sum_fin_eq (d q v : ℕ) (hq : q < d) :
    (∑ i : Fin d, if i.val = q then v else 0) = v := by
  have heq : (∑ i : Fin d, if i.val = q then v else 0) =
      ∑ i : Fin d, if i = ⟨q, hq⟩ then v else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.ext_iff]
  rw [heq, Finset.sum_ite_eq']
  simp

private theorem sum_sub_add_sum_eq {d nbar : ℕ} {f : Fin d → ℕ} (hf : ∀ i, f i ≤ nbar) :
    (∑ i : Fin d, (nbar - f i)) + (∑ i : Fin d, f i) = d * nbar := by
  rw [← Finset.sum_add_distrib]
  have ht : ∀ i : Fin d, (nbar - f i) + f i = nbar := fun i ↦ Nat.sub_add_cancel (hf i)
  simp_rw [ht, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem pred_mul_add {q nbar : ℕ} (hq : 1 ≤ q) : (q - 1) * nbar + nbar = q * nbar := by
  cases q with
  | zero => omega
  | succ k => simp [Nat.succ_mul]

private theorem sum_step_two {d p v0 v1 : ℕ} (hp : p < d) :
    (∑ i : Fin d, if i.val < p then v0 else if i.val = p then v1 else 0) = p * v0 + v1 := by
  have hsplit : ∀ i : Fin d, (if i.val < p then v0 else if i.val = p then v1 else 0) =
      (if i.val < p then v0 else 0) + (if i.val = p then v1 else 0) := fun i ↦ by
    split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_lt d p v0 hp.le, sum_fin_eq d p v1 hp]

private theorem sum_step_three {d p p1 v0 v1 v2 : ℕ} (hp1 : p1 = p + 1) (hp : p1 < d) :
    (∑ i : Fin d,
      if i.val < p then v0 else if i.val = p then v1 else if i.val = p1 then v2 else 0) =
      p * v0 + v1 + v2 := by
  subst hp1
  have hsplit : ∀ i : Fin d,
      (if i.val < p then v0 else if i.val = p then v1 else if i.val = p + 1 then v2 else 0) =
        (if i.val < p then v0 else 0) + (if i.val = p then v1 else 0) +
        (if i.val = p + 1 then v2 else 0) := fun i ↦ by
    split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_lt d p v0 (by omega),
    sum_fin_eq d p v1 (by omega), sum_fin_eq d (p + 1) v2 hp]

private theorem bind_replicate_twoLengths {d n a xbar ybar nbar : ℕ}
    (hd : 0 < d) (hxy : xbar ≠ ybar)
    (hx1 : 1 ≤ xbar) (hxn : xbar ≤ nbar) (hy1 : 1 ≤ ybar) (hyn : ybar ≤ nbar) :
    let b : ℕ → ℕ := fun j ↦ if j = xbar then n - a else if j = ybar then a else 0
    (Finset.Icc 1 nbar).val.bind (fun j ↦ Multiset.replicate (b j) (j * d)) =
      Multiset.replicate (n - a) (d * xbar) + Multiset.replicate a (d * ybar) := by
  intro b
  ext z
  rw [Multiset.count_bind, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  change (∑ j ∈ Finset.Icc 1 nbar, (Multiset.replicate (b j) (j * d)).count z) = _
  simp_rw [Multiset.count_replicate]
  by_cases hzx : d * xbar = z
  · rw [← hzx]
    have hmul_eq : ∀ j, j * d = d * xbar ↔ j = xbar := fun j ↦ by
      rw [Nat.mul_comm d xbar]
      exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hd h, fun h ↦ h ▸ rfl⟩
    simp_rw [hmul_eq]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 nbar) xbar b]
    have hx_mem : xbar ∈ Finset.Icc 1 nbar := Finset.mem_Icc.mpr ⟨hx1, hxn⟩
    have hne : d * ybar ≠ d * xbar := fun h ↦ hxy (Nat.eq_of_mul_eq_mul_left hd h).symm
    simp [b, hx_mem, hne]
  · by_cases hzy : d * ybar = z
    · rw [← hzy]
      have hmul_eq : ∀ j, j * d = d * ybar ↔ j = ybar := fun j ↦ by
        rw [Nat.mul_comm d ybar]
        exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hd h, fun h ↦ h ▸ rfl⟩
      simp_rw [hmul_eq]
      rw [Finset.sum_ite_eq' (Finset.Icc 1 nbar) ybar b]
      have hy_mem : ybar ∈ Finset.Icc 1 nbar := Finset.mem_Icc.mpr ⟨hy1, hyn⟩
      have hne : d * xbar ≠ d * ybar := fun h ↦ hxy (Nat.eq_of_mul_eq_mul_left hd h)
      simp [b, hy_mem, hxy.symm, hne]
    · have hzero : ∀ j ∈ Finset.Icc 1 nbar, (if j * d = z then b j else 0) = 0 := by
        intro j _
        split_ifs with hzd
        · have hjx : j ≠ xbar := fun h ↦ hzx (by rw [← hzd, h, Nat.mul_comm])
          have hjy : j ≠ ybar := fun h ↦ hzy (by rw [← hzd, h, Nat.mul_comm])
          simp [b, hjx, hjy]
        · rfl
      rw [Finset.sum_eq_zero hzero]
      simp [hzx, hzy]

/-- Congruence-class decomposition equivalence (`\eqref{F_i}`): for $d > 0$ dividing $n, x, y$
with $n = d\bar{n}$, $x = d\bar{x}$, $y = d\bar{y}$, $1 \le \bar{x}, \bar{y} \le \bar{n}$,
$\bar{x} \ne \bar{y}$, and $a \le n$, there exists a perfect matching $F$ of $K_{2n}$ with
$\ell(F) = \{x^{n-a}, y^a\}$ if and only if there exist nonnegative integers $a_0, \dots, a_{d-1}
\le \bar{n}$ summing to $a$ and perfect matchings $F_0, \dots, F_{d-1}$ of $K_{2\bar{n}}$ with
$\ell(F_i) = \{\bar{x}^{\bar{n}-a_i}, \bar{y}^{a_i}\}$. -/
theorem exists_pm_twoLengths_iff_exists_family {n d x y a xbar ybar nbar : ℕ}
    (hd : 0 < d) (hn : n = d * nbar) (hx : x = d * xbar) (hy : y = d * ybar)
    (hxy : xbar ≠ ybar) (hx1 : 1 ≤ xbar) (hxn : xbar ≤ nbar)
    (hy1 : 1 ≤ ybar) (hyn : ybar ≤ nbar) (han : a ≤ n) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y) ↔
      ∃ (a_seq : Fin d → ℕ)
        (F_sub : Fin d → (SimpleGraph.completeGraph (Fin (2 * nbar))).Subgraph),
        (∀ i, a_seq i ≤ nbar) ∧ (∑ i : Fin d, a_seq i = a) ∧
        (∀ i, (F_sub i).IsPerfectMatching ∧
          edgeLengths (F_sub i) =
            Multiset.replicate (nbar - a_seq i) xbar + Multiset.replicate (a_seq i) ybar) := by
  have hv_eq : 2 * n = 2 * (nbar * d) := by rw [hn]; ring
  let b : ℕ → ℕ := fun j ↦ if j = xbar then n - a else if j = ybar then a else 0
  have hbind := bind_replicate_twoLengths (n := n) (a := a) hd hxy hx1 hxn hy1 hyn
  dsimp only at hbind
  rw [← hx, ← hy] at hbind
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF_pm, hF_len⟩
    let F' := castSubgraph hv_eq F
    have hF'_pm : F'.IsPerfectMatching := (isPerfectMatching_castSubgraph hv_eq).mpr hF_pm
    have hF'_len : edgeLengths F' =
        (Finset.Icc 1 nbar).val.bind (fun j ↦ Multiset.replicate (b j) (j * d)) := by
      rw [edgeLengths_castSubgraph, hF_len, hbind]
    rcases exists_isPerfectMatching_of_multiplicity_mul hd hF'_pm hF'_len with
      ⟨F_sub, a', hpm, hL', hb_sum⟩
    have ha_zero : ∀ (i : Fin d) (j : ℕ),
        1 ≤ j → j ≤ nbar → j ≠ xbar → j ≠ ybar → a' i j = 0 := by
      intro i j hj1 hjn hjx hjy
      have hsum0 : (∑ k : Fin d, a' k j) = 0 := by
        have := hb_sum j (Finset.mem_Icc.mpr ⟨hj1, hjn⟩)
        simpa [b, hjx, hjy] using this.symm
      exact (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
    have hlen_pair : ∀ i : Fin d,
        edgeLengths (F_sub i) =
          Multiset.replicate (a' i xbar) xbar + Multiset.replicate (a' i ybar) ybar := by
      intro i
      rw [hL' i]
      ext z
      rw [count_multiplicityList, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate]
      by_cases hzx : xbar = z
      · rw [← hzx]; simp [hx1, hxn, hxy.symm]
      · by_cases hzy : ybar = z
        · rw [← hzy]; simp [hy1, hyn, hxy]
        · simp only [hzx, hzy, ↓reduceIte, add_zero]
          split_ifs with hz
          · exact ha_zero i z hz.1 hz.2 (Ne.symm hzx) (Ne.symm hzy)
          · rfl
    have hcard_pair : ∀ i : Fin d, a' i xbar + a' i ybar = nbar := fun i ↦ by
      have hcard := card_edgeLengths_of_isPerfectMatching (hpm i)
      rw [hlen_pair i, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hcard
      exact hcard
    refine ⟨fun i ↦ a' i ybar, F_sub, fun i ↦ by dsimp; have := hcard_pair i; omega, ?_,
        fun i ↦ ?_⟩
    · exact (hb_sum ybar (Finset.mem_Icc.mpr ⟨hy1, hyn⟩)).symm.trans (by simp [b, hxy.symm])
    · refine ⟨hpm i, ?_⟩
      rw [hlen_pair i, show a' i xbar = nbar - a' i ybar by have := hcard_pair i; omega]
  · rintro ⟨a_seq, F_sub, ha_le, ha_sum, hsub⟩
    let a' : Fin d → ℕ → ℕ := fun i j ↦
      if j = xbar then nbar - a_seq i else if j = ybar then a_seq i else 0
    have hL' : ∀ i : Fin d, edgeLengths (F_sub i) = multiplicityList nbar (a' i) := by
      intro i
      rw [(hsub i).2]
      ext z
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate,
        count_multiplicityList]
      by_cases hzx : xbar = z
      · rw [← hzx]; simp [a', hx1, hxn, hxy.symm]
      · by_cases hzy : ybar = z
        · rw [← hzy]; simp [a', hy1, hyn, hxy, hxy.symm]
        · simp [a', hzx, hzy, Ne.symm hzx, Ne.symm hzy]
    rcases exists_isPerfectMatching_multiplicity_mul hd a' F_sub (fun i ↦ (hsub i).1) hL' with
      ⟨G, hG_pm, hG_len⟩
    have hsum_eq : ∀ j ∈ Finset.Icc 1 nbar, (∑ i : Fin d, a' i j) = b j := by
      intro j _
      by_cases hjx : j = xbar
      · rw [hjx]
        have hx_sum : (∑ i : Fin d, (nbar - a_seq i)) + (∑ i : Fin d, a_seq i) = n := by
          rw [sum_sub_add_sum_eq ha_le, ← hn]
        have hx_val : (∑ i : Fin d, a' i xbar) = ∑ i : Fin d, (nbar - a_seq i) := by simp [a']
        simp only [b, ↓reduceIte]
        omega
      · by_cases hjy : j = ybar
        · rw [hjy]
          have hy_val : (∑ i : Fin d, a' i ybar) = ∑ i : Fin d, a_seq i := by
            simp [a', hxy.symm]
          simpa [b, hxy.symm] using hy_val.trans ha_sum
        · simp [a', b, hjx, hjy]
    refine ⟨castSubgraph hv_eq.symm G, (isPerfectMatching_castSubgraph hv_eq.symm).mpr hG_pm, ?_⟩
    rw [edgeLengths_castSubgraph, hG_len, ← hbind]
    refine Multiset.bind_congr fun j hj ↦ ?_
    rw [hsum_eq j (Finset.mem_val.mp hj)]

/-! ### 2. Single-Component Reduction and Theorem 1.4 -/

private theorem single_twoLengths_even_iff {m x y c : ℕ}
    (hx_even : Even x) (hy_odd : Odd y) (hxy : x ≠ y)
    (hx1 : 1 ≤ x) (hxm : x ≤ m) (hy1 : 1 ≤ y) (hym : y ≤ m) (hcm : c ≤ m)
    (hcop : Nat.gcd x (Nat.gcd y (2 * m)) = 1) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (m - c) x + Multiset.replicate c y) ↔
      Even (m - c) ∧ (Nat.gcd x (2 * m) ∣ m ∨ Nat.gcd x (2 * m) ≤ 2 * c) := by
  let ex := Nat.gcd x (2 * m)
  have hex_even : Even ex :=
    even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp hx_even) ⟨m, rfl⟩)
  have hex_le_x : ex ≤ x := Nat.gcd_le_left (2 * m) (by omega)
  have hex_ge2 : 2 ≤ ex := by
    have hp := Nat.gcd_pos_of_pos_left (2 * m) (by omega : 0 < x)
    rcases hex_even with ⟨k, hk⟩; omega
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Nat.sub_zero, Multiset.replicate_zero, add_zero, mul_zero]
    rw [exists_isPerfectMatching_replicate_iff hx1 hxm]
    refine ⟨fun hex_dvd ↦ ⟨even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp hex_even) hex_dvd), Or.inl hex_dvd⟩,
      fun ⟨_, h⟩ ↦ h.elim id fun hle ↦ by omega⟩
  · by_cases hcm_eq : c = m
    · rw [hcm_eq]
      simp only [Nat.sub_self, Multiset.replicate_zero, zero_add]
      rw [exists_isPerfectMatching_replicate_iff hy1 hym]
      have hey_odd : Odd (Nat.gcd y (2 * m)) := odd_of_dvd_odd (Nat.gcd_dvd_left y (2 * m)) hy_odd
      have hey_dvd : Nat.gcd y (2 * m) ∣ m :=
        dvd_half_of_dvd_two_mul_of_odd (Nat.gcd_dvd_right y (2 * m)) hey_odd
      exact ⟨fun _ ↦ ⟨Even.zero, Or.inr (by omega)⟩, fun _ ↦ hey_dvd⟩
    · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
      have hcm_lt : c < m := lt_of_le_of_ne hcm hcm_eq
      have hcop_xy : Nat.Coprime ex y := coprime_gcd_left_of_gcd_three hcop
      rw [exists_isPerfectMatching_twoLengths_even hx_even hxy hx1 hxm hy1 hym hc1 hcm_lt hcop_xy]
      have hbound_iff : m - c ≤ (2 * m - ex) / 2 ↔ ex ≤ 2 * c := by
        rcases hex_even with ⟨k, hk⟩
        have hex_le_2m : ex ≤ 2 * m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right x (2 * m))
        omega
      rw [hbound_iff]
      refine ⟨?_, ?_⟩
      · rintro (⟨h1, h2⟩ | ⟨_, h2, h3⟩)
        · exact ⟨h2, Or.inl h1⟩
        · exact ⟨h2, Or.inr h3⟩
      · rintro ⟨hev, h1 | h2⟩
        · exact Or.inl ⟨h1, hev⟩
        · by_cases h1 : ex ∣ m
          · exact Or.inl ⟨h1, hev⟩
          · exact Or.inr ⟨h1, hev, h2⟩

private theorem single_twoLengths_odd_iff {m x y c : ℕ}
    (hx_odd : Odd x) (hy_odd : Odd y) (hxy : x ≠ y)
    (hx1 : 1 ≤ x) (hxm : x ≤ m) (hy1 : 1 ≤ y) (hym : y ≤ m) (hcm : c ≤ m)
    (hcop : Nat.gcd x (Nat.gcd y (2 * m)) = 1) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (m - c) x + Multiset.replicate c y) ↔
      (Even c ∨ Nat.gcd x (2 * m) ≤ c) ∧ (Even (m - c) ∨ Nat.gcd y (2 * m) ≤ m - c) := by
  have hex_le : Nat.gcd x (2 * m) ≤ m := (Nat.gcd_le_left (2 * m) (by omega)).trans hxm
  have hey_le : Nat.gcd y (2 * m) ≤ m := (Nat.gcd_le_left (2 * m) (by omega)).trans hym
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Nat.sub_zero, Multiset.replicate_zero, add_zero]
    rw [exists_isPerfectMatching_replicate_iff hx1 hxm]
    have hex_dvd : Nat.gcd x (2 * m) ∣ m := dvd_half_of_dvd_two_mul_of_odd
      (Nat.gcd_dvd_right x (2 * m)) (odd_of_dvd_odd (Nat.gcd_dvd_left x (2 * m)) hx_odd)
    exact ⟨fun _ ↦ ⟨Or.inl Even.zero, Or.inr hey_le⟩, fun _ ↦ hex_dvd⟩
  · by_cases hcm_eq : c = m
    · rw [hcm_eq]
      simp only [Nat.sub_self, Multiset.replicate_zero, zero_add]
      rw [exists_isPerfectMatching_replicate_iff hy1 hym]
      have hey_dvd : Nat.gcd y (2 * m) ∣ m := dvd_half_of_dvd_two_mul_of_odd
        (Nat.gcd_dvd_right y (2 * m)) (odd_of_dvd_odd (Nat.gcd_dvd_left y (2 * m)) hy_odd)
      exact ⟨fun _ ↦ ⟨Or.inr hex_le, Or.inl Even.zero⟩, fun _ ↦ hey_dvd⟩
    · exact exists_perfectMatching_two_odd_coprime hx_odd hy_odd hxy hx1 hxm hy1 hym
        (Nat.pos_of_ne_zero hc0) (lt_of_le_of_ne hcm hcm_eq) (coprime_gcd_pair_of_gcd_three hcop)

private theorem mk_twoLengths_family {d nbar xbar ybar a : ℕ} (a_seq : Fin d → ℕ)
    (ha_le : ∀ i, a_seq i ≤ nbar) (ha_sum : (∑ i : Fin d, a_seq i) = a)
    (hex : ∀ i, ∃ F : (SimpleGraph.completeGraph (Fin (2 * nbar))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F =
        Multiset.replicate (nbar - a_seq i) xbar + Multiset.replicate (a_seq i) ybar) :
    ∃ (a_seq' : Fin d → ℕ)
      (F_sub : Fin d → (SimpleGraph.completeGraph (Fin (2 * nbar))).Subgraph),
      (∀ i, a_seq' i ≤ nbar) ∧ (∑ i : Fin d, a_seq' i = a) ∧
      (∀ i, (F_sub i).IsPerfectMatching ∧ edgeLengths (F_sub i) =
        Multiset.replicate (nbar - a_seq' i) xbar + Multiset.replicate (a_seq' i) ybar) := by
  choose F_sub hF_sub using hex
  exact ⟨a_seq, F_sub, ha_le, ha_sum, hF_sub⟩

private theorem twoLengths_even_branch {n d x y a : ℕ}
    (hd : 0 < d) (hdn : d ∣ n) (hd_x : d ∣ x) (hd_y : d ∣ y)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hxy : x ≠ y) (ha1 : 1 ≤ a) (han : a < n)
    (hx_even : Even (x / d)) (hy_odd : Odd (y / d))
    (hdx_def : Nat.gcd x (2 * n) = d * Nat.gcd (x / d) (2 * (n / d)))
    (hcop_bar : Nat.gcd (x / d) (Nat.gcd (y / d) (2 * (n / d))) = 1) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y) ↔
      Even (n - a) ∧ (Nat.gcd x (2 * n) ∣ n ∨
        (¬ Nat.gcd x (2 * n) ∣ n ∧ Nat.gcd x (2 * n) ≤ 2 * a)) := by
  let nbar := n / d; let xbar := x / d; let ybar := y / d
  let ex := Nat.gcd xbar (2 * nbar)
  have hn_eq : n = d * nbar := (Nat.mul_div_cancel' hdn).symm
  have hx_eq : x = d * xbar := (Nat.mul_div_cancel' hd_x).symm
  have hy_eq : y = d * ybar := (Nat.mul_div_cancel' hd_y).symm
  have hxy_bar : xbar ≠ ybar := fun h ↦ hxy (by rw [hx_eq, hy_eq, h])
  have hx1_bar : 1 ≤ xbar := Nat.div_pos (Nat.le_of_dvd (by omega) hd_x) hd
  have hxn_bar : xbar ≤ nbar := Nat.div_le_div_right hxn
  have hy1_bar : 1 ≤ ybar := Nat.div_pos (Nat.le_of_dvd (by omega) hd_y) hd
  have hyn_bar : ybar ≤ nbar := Nat.div_le_div_right hyn
  have hex_even : Even ex :=
    even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp hx_even) ⟨nbar, rfl⟩)
  have hex_ge2 : 2 ≤ ex := by
    have hp := Nat.gcd_pos_of_pos_left (2 * nbar) (by omega : 0 < xbar)
    rcases hex_even with ⟨k, hk⟩; omega
  have hex_le_x : ex ≤ xbar := Nat.gcd_le_left (2 * nbar) (by omega)
  have hdvd_iff : Nat.gcd x (2 * n) ∣ n ↔ ex ∣ nbar := by
    have h := mul_dvd_mul_iff_left hd.ne' (b := ex) (c := nbar)
    rwa [← hdx_def, ← hn_eq] at h
  have hle_iff : Nat.gcd x (2 * n) ≤ 2 * a ↔ d * ex ≤ 2 * a := by rw [hdx_def]
  rw [exists_pm_twoLengths_iff_exists_family hd hn_eq hx_eq hy_eq hxy_bar hx1_bar hxn_bar
    hy1_bar hyn_bar han.le]
  refine ⟨?_, ?_⟩
  · rintro ⟨a_seq, F_sub, ha_le, ha_sum, hsub⟩
    have hcomp : ∀ i : Fin d, Even (nbar - a_seq i) ∧ (ex ∣ nbar ∨ ex ≤ 2 * a_seq i) := fun i ↦
      (single_twoLengths_even_iff hx_even hy_odd hxy_bar hx1_bar hxn_bar hy1_bar hyn_bar
        (ha_le i) hcop_bar).mp ⟨F_sub i, hsub i⟩
    have hev_na : Even (n - a) := by
      have hsum_sub : (∑ i : Fin d, (nbar - a_seq i)) = n - a := by
        have htot := sum_sub_add_sum_eq ha_le
        rw [← hn_eq, ha_sum] at htot; omega
      rw [← hsum_sub]
      exact even_sum_fin fun i ↦ (hcomp i).1
    refine ⟨hev_na, ?_⟩
    by_cases hdx_dvd : Nat.gcd x (2 * n) ∣ n
    · exact Or.inl hdx_dvd
    · right
      refine ⟨hdx_dvd, ?_⟩
      have hex_ndvd : ¬ ex ∣ nbar := fun h ↦ hdx_dvd (hdvd_iff.mpr h)
      have hle_i : ∀ i : Fin d, ex ≤ 2 * a_seq i := fun i ↦ (hcomp i).2.resolve_left hex_ndvd
      have hsum_le : d * ex ≤ 2 * a := by
        calc d * ex = ∑ _ : Fin d, ex := by simp
          _ ≤ ∑ i : Fin d, 2 * a_seq i := Finset.sum_le_sum fun i _ ↦ hle_i i
          _ = 2 * a := by rw [← Finset.mul_sum, ha_sum]
      exact hle_iff.mpr hsum_le
  · rintro ⟨hev_na, hbranch⟩
    rcases hev_na with ⟨m_na, hm_na⟩
    have hna_eq : n - a = 2 * m_na := by omega
    let q := m_na / d; let r := m_na % d
    have hr_lt : r < d := Nat.mod_lt m_na hd
    have hm_na_eq : d * q + r = m_na := Nat.div_add_mod m_na d
    have h2q_lt_nbar : 2 * q < nbar := by
      have h2dq : d * (2 * q) ≤ 2 * m_na := by rw [show d * (2 * q) = 2 * (d * q) by ring]; omega
      have hlt_dn : d * (2 * q) < d * nbar := by rw [← hn_eq]; omega
      exact (Nat.mul_lt_mul_left hd).mp hlt_dn
    have h2q_add_le : 0 < r → 2 * q + 2 ≤ nbar := fun hrp ↦ by
      by_contra hlt
      have hnbar_eq : nbar = 2 * q + 1 := by omega
      rcases hbranch with hdx_dvd | ⟨_, hdx_le⟩
      · have hex_dvd : ex ∣ nbar := hdvd_iff.mp hdx_dvd
        have hev_nbar : Even nbar := even_iff_two_dvd.mpr
          (dvd_trans (even_iff_two_dvd.mp hex_even) hex_dvd)
        rcases hev_nbar with ⟨u, hu⟩; omega
      · have hd_ex : 2 * d ≤ 2 * a := by nlinarith [hle_iff.mp hdx_le]
        have hn_val : n = 2 * (d * q) + d := by rw [hn_eq, hnbar_eq]; ring
        omega
    let a_seq : Fin d → ℕ := fun i ↦ if i.val < r then nbar - (2 * q + 2) else nbar - 2 * q
    have ha_le : ∀ i : Fin d, a_seq i ≤ nbar := fun i ↦ by dsimp [a_seq]; split_ifs <;> omega
    have hsub_val : ∀ i : Fin d, nbar - a_seq i = if i.val < r then 2 * q + 2 else 2 * q := by
      intro i; dsimp [a_seq]
      split_ifs with hi
      · have := h2q_add_le (by omega); omega
      · omega
    have hsum_sub : (∑ i : Fin d, (nbar - a_seq i)) = n - a := by
      have hterm : ∀ i : Fin d, nbar - a_seq i = 2 * q + if i.val < r then 2 else 0 := fun i ↦ by
        rw [hsub_val i]; split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
        sum_fin_lt d r 2 hr_lt.le]
      linarith
    have ha_sum : (∑ i : Fin d, a_seq i) = a := by
      have htot := sum_sub_add_sum_eq ha_le
      rw [← hn_eq, hsum_sub] at htot; omega
    have hev_i : ∀ i : Fin d, Even (nbar - a_seq i) := fun i ↦ by
      rw [hsub_val i]; split_ifs
      · exact ⟨q + 1, by ring⟩
      · exact ⟨q, by ring⟩
    have hcond_i : ∀ i : Fin d, ex ∣ nbar ∨ ex ≤ 2 * a_seq i := by
      rcases hbranch with hdx_dvd | ⟨hdx_ndvd, hdx_le⟩
      · intro _; exact Or.inl (hdvd_iff.mp hdx_dvd)
      · have hex_ndvd : ¬ ex ∣ nbar := fun h ↦ hdx_ndvd (hdvd_iff.mpr h)
        have hdex_le : d * ex ≤ 2 * a := hle_iff.mp hdx_le
        let k := ex / 2
        have hex_eq_2k : ex = 2 * k := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hex_even)).symm
        have hk_dvd_nbar : k ∣ nbar := by
          have h2k : 2 * k ∣ 2 * nbar := hex_eq_2k ▸ Nat.gcd_dvd_right xbar (2 * nbar)
          exact (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp h2k
        rcases hk_dvd_nbar with ⟨m, hm⟩
        have hm_odd : Odd m := by
          by_contra hm_ev
          rcases Nat.not_odd_iff_even.mp hm_ev with ⟨m', rfl⟩
          exact hex_ndvd ⟨m', by rw [hex_eq_2k, hm]; ring⟩
        have hnbar_mod : nbar % 2 = k % 2 := by
          rcases hm_odd with ⟨u, rfl⟩
          rw [hm, show k * (2 * u + 1) = (k * u) * 2 + k by ring, Nat.mul_add_mod']
        intro i
        right
        by_contra hlt
        have hi_lt : a_seq i < k := by omega
        have hi_mod : a_seq i % 2 = k % 2 := by
          rcases hev_i i with ⟨v, hv⟩
          have hnb : nbar = a_seq i + 2 * v := by have := ha_le i; omega
          rw [hnb, show a_seq i + 2 * v = a_seq i + v * 2 by ring,
            Nat.add_mul_mod_self_right] at hnbar_mod
          exact hnbar_mod
        have hi_le : a_seq i + 2 ≤ k := by omega
        have hall_le : ∀ j : Fin d, a_seq j ≤ a_seq i + 2 := fun j ↦ by
          dsimp [a_seq]; split_ifs with hj hi
          · omega
          · have := h2q_add_le (by omega); omega
          · omega
          · omega
        have hsum_upper : a + 2 ≤ d * k := by
          have hs : (∑ j : Fin d, a_seq j) + 2 =
              (a_seq i + 2) + ∑ j ∈ Finset.univ.erase i, a_seq j := by
            rw [← Finset.add_sum_erase Finset.univ a_seq (Finset.mem_univ i)]; ring
          have hs_le : (a_seq i + 2) + ∑ j ∈ Finset.univ.erase i, a_seq j ≤
              k + ∑ _ ∈ Finset.univ.erase i, k :=
            Nat.add_le_add hi_le (Finset.sum_le_sum fun j _ ↦ le_trans (hall_le j) hi_le)
          have hcard_er : (Finset.univ.erase i : Finset (Fin d)).card = d - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
          rw [Finset.sum_const, hcard_er, smul_eq_mul] at hs_le
          have hdk : k + (d - 1) * k = d * k := by rw [← pred_mul_add hd]; ring
          linarith [ha_sum, hs, hs_le, hdk]
        have h2dk : d * ex = 2 * (d * k) := by rw [hex_eq_2k]; ring
        omega
    exact mk_twoLengths_family a_seq ha_le ha_sum fun i ↦
      (single_twoLengths_even_iff hx_even hy_odd hxy_bar hx1_bar hxn_bar hy1_bar hyn_bar
        (ha_le i) hcop_bar).mpr ⟨hev_i i, hcond_i i⟩

private theorem twoLengths_odd_case_ex_eq {d nbar xbar ybar a : ℕ}
    (hnbar : 2 ≤ nbar) (hx_odd : Odd xbar) (hy_odd : Odd ybar)
    (hx1 : 1 ≤ xbar) (hxn : xbar ≤ nbar) (hy1 : 1 ≤ ybar) (hyn : ybar ≤ nbar)
    (hxy : xbar ≠ ybar) (han : a < d * nbar)
    (hcop_bar : Nat.gcd xbar (Nat.gcd ybar (2 * nbar)) = 1)
    (hex_eq : Nat.gcd xbar (2 * nbar) = nbar)
    (hcond_a : Even a ∨ nbar ≤ a) :
    ∃ (a_seq : Fin d → ℕ)
      (F_sub : Fin d → (SimpleGraph.completeGraph (Fin (2 * nbar))).Subgraph),
      (∀ i, a_seq i ≤ nbar) ∧ (∑ i : Fin d, a_seq i = a) ∧
      (∀ i, (F_sub i).IsPerfectMatching ∧
        edgeLengths (F_sub i) =
          Multiset.replicate (nbar - a_seq i) xbar + Multiset.replicate (a_seq i) ybar) := by
  have hex_odd : Odd (Nat.gcd xbar (2 * nbar)) := odd_of_dvd_odd (Nat.gcd_dvd_left _ _) hx_odd
  have hnbar_odd : Odd nbar := hex_eq ▸ hex_odd
  have hnbar_ge3 : 3 ≤ nbar := by rcases hnbar_odd with ⟨u, hu⟩; omega
  have hey_eq_one : Nat.gcd ybar (2 * nbar) = 1 := by
    have hey_dvd_nbar : Nat.gcd ybar (2 * nbar) ∣ nbar := dvd_half_of_dvd_two_mul_of_odd
      (Nat.gcd_dvd_right ybar (2 * nbar)) (odd_of_dvd_odd (Nat.gcd_dvd_left ybar (2 * nbar)) hy_odd)
    have hcop_ey : Nat.Coprime (Nat.gcd xbar (2 * nbar)) (Nat.gcd ybar (2 * nbar)) :=
      coprime_gcd_pair_of_gcd_three hcop_bar
    rw [hex_eq] at hcop_ey
    exact Nat.eq_one_of_dvd_one
      (hcop_ey.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hey_dvd_nbar 1))
  have hbuild_valid : ∀ c : ℕ, c ≤ nbar → (c = 0 ∨ c = nbar ∨ Even c) →
      ∃ F : (SimpleGraph.completeGraph (Fin (2 * nbar))).Subgraph,
        F.IsPerfectMatching ∧
          edgeLengths F = Multiset.replicate (nbar - c) xbar + Multiset.replicate c ybar := by
    intro c hcm hcv
    refine (single_twoLengths_odd_iff hx_odd hy_odd hxy hx1 hxn hy1 hyn hcm hcop_bar).mpr ⟨?_, ?_⟩
    · rcases hcv with rfl | rfl | hev
      · exact Or.inl Even.zero
      · exact Or.inr hex_eq.le
      · exact Or.inl hev
    · by_cases hcm_eq : c = nbar
      · rw [hcm_eq]; exact Or.inl (by simp)
      · exact Or.inr (by rw [hey_eq_one]; omega)
  let q := a / nbar; let r := a % nbar
  have hr_lt : r < nbar := Nat.mod_lt a (by omega)
  have hqr : q * nbar + r = a := by rw [mul_comm]; exact Nat.div_add_mod a nbar
  have hq_lt : q < d := (Nat.div_lt_iff_lt_mul (by omega : 0 < nbar)).mpr han
  by_cases hr_ev : Even r
  · let a_seq : Fin d → ℕ := fun i ↦ if i.val < q then nbar else if i.val = q then r else 0
    have ha_le : ∀ i, a_seq i ≤ nbar := fun i ↦ by dsimp [a_seq]; split_ifs <;> omega
    have ha_sum : (∑ i : Fin d, a_seq i) = a := by
      dsimp only [a_seq]; rw [sum_step_two hq_lt]; exact hqr
    refine mk_twoLengths_family a_seq ha_le ha_sum fun i ↦ hbuild_valid (a_seq i) (ha_le i) ?_
    dsimp [a_seq]; split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hr_ev)
    · exact Or.inl rfl
  · have hr_odd : Odd r := Nat.not_even_iff_odd.mp hr_ev
    have hq_ge1 : 1 ≤ q := by
      by_contra hq0
      have hq_eq0 : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hq0)
      have ha_eq_r : a = r := by simpa [hq_eq0] using hqr.symm
      rcases hcond_a with ha_ev | hn_le
      · exact hr_ev (ha_eq_r ▸ ha_ev)
      · omega
    let a_seq : Fin d → ℕ := fun i ↦
      if i.val < q - 1 then nbar else if i.val = q - 1 then nbar - 1
      else if i.val = q then r + 1 else 0
    have ha_le : ∀ i, a_seq i ≤ nbar := fun i ↦ by dsimp [a_seq]; split_ifs <;> omega
    have ha_sum : (∑ i : Fin d, a_seq i) = a := by
      dsimp only [a_seq]
      rw [sum_step_three (p := q - 1) (p1 := q) (by omega) hq_lt]
      have hmul := pred_mul_add hq_ge1 (nbar := nbar)
      omega
    refine mk_twoLengths_family a_seq ha_le ha_sum fun i ↦ hbuild_valid (a_seq i) (ha_le i) ?_
    dsimp [a_seq]; split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by rcases hnbar_odd with ⟨u, hu⟩; exact ⟨u, by omega⟩))
    · exact Or.inr (Or.inr (by rcases hr_odd with ⟨u, hu⟩; exact ⟨u + 1, by omega⟩))
    · exact Or.inl rfl

private theorem twoLengths_odd_case_lt {d nbar xbar ybar a : ℕ}
    (hd : 1 < d) (hnbar : 2 ≤ nbar) (hx_odd : Odd xbar) (hy_odd : Odd ybar)
    (hx1 : 1 ≤ xbar) (hxn : xbar ≤ nbar) (hy1 : 1 ≤ ybar) (hyn : ybar ≤ nbar)
    (hxy : xbar ≠ ybar) (han : a < d * nbar)
    (hcop_bar : Nat.gcd xbar (Nat.gcd ybar (2 * nbar)) = 1)
    (hex_lt : Nat.gcd xbar (2 * nbar) < nbar) (hey_lt : Nat.gcd ybar (2 * nbar) < nbar)
    (hcond_a : Even a ∨ Nat.gcd xbar (2 * nbar) ≤ a)
    (hcond_na : Even (d * nbar - a) ∨ Nat.gcd ybar (2 * nbar) ≤ d * nbar - a) :
    ∃ (a_seq : Fin d → ℕ)
      (F_sub : Fin d → (SimpleGraph.completeGraph (Fin (2 * nbar))).Subgraph),
      (∀ i, a_seq i ≤ nbar) ∧ (∑ i : Fin d, a_seq i = a) ∧
      (∀ i, (F_sub i).IsPerfectMatching ∧
        edgeLengths (F_sub i) =
          Multiset.replicate (nbar - a_seq i) xbar + Multiset.replicate (a_seq i) ybar) := by
  let ex := Nat.gcd xbar (2 * nbar)
  let ey := Nat.gcd ybar (2 * nbar)
  have hex_odd : Odd ex := odd_of_dvd_odd (Nat.gcd_dvd_left _ _) hx_odd
  have hey_odd : Odd ey := odd_of_dvd_odd (Nat.gcd_dvd_left _ _) hy_odd
  have hex_dvd : ex ∣ nbar := dvd_half_of_dvd_two_mul_of_odd (Nat.gcd_dvd_right _ _) hex_odd
  have hey_dvd : ey ∣ nbar := dvd_half_of_dvd_two_mul_of_odd (Nat.gcd_dvd_right _ _) hey_odd
  have hex_pos : 0 < ex := Nat.gcd_pos_of_pos_left (2 * nbar) (by omega)
  have hey_pos : 0 < ey := Nat.gcd_pos_of_pos_left (2 * nbar) (by omega)
  have hex_half : 2 * ex ≤ nbar := by
    rcases hex_dvd with ⟨kx, hkx⟩
    have hkx_ge2 : 2 ≤ kx := by nlinarith
    nlinarith
  have hey_half : 2 * ey ≤ nbar := by
    rcases hey_dvd with ⟨ky, hky⟩
    have hky_ge2 : 2 ≤ ky := by nlinarith
    nlinarith
  let q := a / nbar; let r := a % nbar
  have hr_lt : r < nbar := Nat.mod_lt a (by omega)
  have hqr : q * nbar + r = a := by rw [mul_comm]; exact Nat.div_add_mod a nbar
  have hq_lt : q < d := (Nat.div_lt_iff_lt_mul (by omega : 0 < nbar)).mpr han
  let s := if Odd r ∧ r < ex then ex - r else 0
  let t := if Odd (nbar - r) ∧ nbar - r < ey then ey - (nbar - r) else 0
  have hsingle : ∀ c, c ≤ nbar → (Even c ∨ ex ≤ c) → (Even (nbar - c) ∨ ey ≤ nbar - c) →
      ∃ F : (SimpleGraph.completeGraph (Fin (2 * nbar))).Subgraph,
        F.IsPerfectMatching ∧
          edgeLengths F = Multiset.replicate (nbar - c) xbar + Multiset.replicate c ybar :=
    fun c hc h1 h2 ↦
      (single_twoLengths_odd_iff hx_odd hy_odd hxy hx1 hxn hy1 hyn hc hcop_bar).mpr ⟨h1, h2⟩
  by_cases hs_pos : 0 < s
  · have hrs : Odd r ∧ r < ex := by
      by_contra h; simp only [s, h, ↓reduceIte] at hs_pos; omega
    have hs_eq : s = ex - r := by simp [s, hrs]
    have hs_ev : Even s := by
      rw [hs_eq]; rcases hex_odd with ⟨u, hu⟩; rcases hrs.1 with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
    have hq_ge1 : 1 ≤ q := by
      by_contra hq0
      have hq_eq0 : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hq0)
      have ha_eq : a = r := by simpa [hq_eq0] using hqr.symm
      rcases hcond_a with ha_ev | hle
      · exact (Nat.not_even_iff_odd.mpr hrs.1) (ha_eq ▸ ha_ev)
      · omega
    let a_seq : Fin d → ℕ := fun i ↦
      if i.val < q - 1 then nbar else if i.val = q - 1 then nbar - s
      else if i.val = q then r + s else 0
    have ha_le : ∀ i, a_seq i ≤ nbar := fun i ↦ by dsimp [a_seq]; split_ifs <;> omega
    have ha_sum : (∑ i : Fin d, a_seq i) = a := by
      dsimp only [a_seq]
      rw [sum_step_three (p := q - 1) (p1 := q) (by omega) hq_lt]
      have hs_le : s ≤ nbar := by omega
      have hmul := pred_mul_add hq_ge1 (nbar := nbar)
      omega
    refine mk_twoLengths_family a_seq ha_le ha_sum fun i ↦ ?_
    dsimp [a_seq]; split_ifs
    · exact hsingle nbar le_rfl (Or.inr (by omega)) (Or.inl (by simp))
    · exact hsingle (nbar - s) (by omega) (Or.inr (by omega))
        (Or.inl (by convert hs_ev using 1; omega))
    · exact hsingle (r + s) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
    · exact hsingle 0 (Nat.zero_le _) (Or.inl Even.zero) (Or.inr (by omega))
  · have hs0 : s = 0 := by omega
    by_cases ht_pos : 0 < t
    · have hnt : Odd (nbar - r) ∧ nbar - r < ey := by
        by_contra h; simp only [t, h, ↓reduceIte] at ht_pos; omega
      have ht_eq : t = ey - (nbar - r) := by simp [t, hnt]
      have ht_ev : Even t := by
        rw [ht_eq]; rcases hey_odd with ⟨u, hu⟩; rcases hnt.1 with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
      have hq_le : q + 1 < d := by
        by_contra hq_big
        have hq_eq : q = d - 1 := by omega
        have hd_eq : d * nbar = q * nbar + nbar := by rw [hq_eq, pred_mul_add (by omega)]
        have hna_eq : d * nbar - a = nbar - r := by omega
        rcases hcond_na with hev | hle
        · exact (Nat.not_even_iff_odd.mpr hnt.1) (hna_eq ▸ hev)
        · omega
      let a_seq : Fin d → ℕ := fun i ↦
        if i.val < q then nbar else if i.val = q then r - t
        else if i.val = q + 1 then t else 0
      have ha_le : ∀ i, a_seq i ≤ nbar := fun i ↦ by dsimp [a_seq]; split_ifs <;> omega
      have ha_sum : (∑ i : Fin d, a_seq i) = a := by
        dsimp only [a_seq]; rw [sum_step_three rfl hq_le]; omega
      refine mk_twoLengths_family a_seq ha_le ha_sum fun i ↦ ?_
      dsimp [a_seq]; split_ifs
      · exact hsingle nbar le_rfl (Or.inr (by omega)) (Or.inl (by simp))
      · exact hsingle (r - t) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      · exact hsingle t (by omega) (Or.inl ht_ev) (Or.inr (by omega))
      · exact hsingle 0 (Nat.zero_le _) (Or.inl Even.zero) (Or.inr (by omega))
    · have ht0 : t = 0 := by omega
      have hr_cond1 : Even r ∨ ex ≤ r := by
        by_contra h; push Not at h
        have hrs : Odd r ∧ r < ex := ⟨h.1, h.2⟩
        have hs_val : s = ex - r := by simp [s, hrs]
        omega
      have hr_cond2 : Even (nbar - r) ∨ ey ≤ nbar - r := by
        by_contra h; push Not at h
        have hnt : Odd (nbar - r) ∧ nbar - r < ey := ⟨h.1, h.2⟩
        have ht_val : t = ey - (nbar - r) := by simp [t, hnt]
        omega
      let a_seq : Fin d → ℕ := fun i ↦ if i.val < q then nbar else if i.val = q then r else 0
      have ha_le : ∀ i, a_seq i ≤ nbar := fun i ↦ by dsimp [a_seq]; split_ifs <;> omega
      have ha_sum : (∑ i : Fin d, a_seq i) = a := by
        dsimp only [a_seq]; rw [sum_step_two hq_lt]; exact hqr
      refine mk_twoLengths_family a_seq ha_le ha_sum fun i ↦ ?_
      dsimp [a_seq]; split_ifs
      · exact hsingle nbar le_rfl (Or.inr (by omega)) (Or.inl (by simp))
      · exact hsingle r hr_lt.le hr_cond1 hr_cond2
      · exact hsingle 0 (Nat.zero_le _) (Or.inl Even.zero) (Or.inr (by omega))

private theorem twoLengths_odd_branch {n d x y a : ℕ}
    (hd : 0 < d) (hdn : d ∣ n) (hd_x : d ∣ x) (hd_y : d ∣ y)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hxy : x ≠ y) (ha1 : 1 ≤ a) (han : a < n)
    (hx_odd : Odd (x / d)) (hy_odd : Odd (y / d))
    (hdx_def : Nat.gcd x (2 * n) = d * Nat.gcd (x / d) (2 * (n / d)))
    (hdy_def : Nat.gcd y (2 * n) = d * Nat.gcd (y / d) (2 * (n / d)))
    (hcop_bar : Nat.gcd (x / d) (Nat.gcd (y / d) (2 * (n / d))) = 1) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y) ↔
      (Even a ∨ Nat.gcd x (2 * n) ≤ d * a) ∧
        (Even (n - a) ∨ Nat.gcd y (2 * n) ≤ d * (n - a)) := by
  let nbar := n / d; let xbar := x / d; let ybar := y / d
  let ex := Nat.gcd xbar (2 * nbar); let ey := Nat.gcd ybar (2 * nbar)
  have hn_eq : n = d * nbar := (Nat.mul_div_cancel' hdn).symm
  have hx_eq : x = d * xbar := (Nat.mul_div_cancel' hd_x).symm
  have hy_eq : y = d * ybar := (Nat.mul_div_cancel' hd_y).symm
  have hxy_bar : xbar ≠ ybar := fun h ↦ hxy (by rw [hx_eq, hy_eq, h])
  have hx1_bar : 1 ≤ xbar := Nat.div_pos (Nat.le_of_dvd (by omega) hd_x) hd
  have hxn_bar : xbar ≤ nbar := Nat.div_le_div_right hxn
  have hy1_bar : 1 ≤ ybar := Nat.div_pos (Nat.le_of_dvd (by omega) hd_y) hd
  have hyn_bar : ybar ≤ nbar := Nat.div_le_div_right hyn
  have hnbar_ge2 : 2 ≤ nbar := by
    by_contra hnbar1
    have h1 : nbar = 1 := by omega
    omega
  have hle_a : Nat.gcd x (2 * n) ≤ d * a ↔ ex ≤ a := by
    rw [hdx_def]; exact Nat.mul_le_mul_left_iff hd
  have hle_na : Nat.gcd y (2 * n) ≤ d * (n - a) ↔ ey ≤ n - a := by
    rw [hdy_def]; exact Nat.mul_le_mul_left_iff hd
  rw [hle_a, hle_na, exists_pm_twoLengths_iff_exists_family hd hn_eq hx_eq hy_eq hxy_bar
    hx1_bar hxn_bar hy1_bar hyn_bar han.le]
  refine ⟨?_, ?_⟩
  · rintro ⟨a_seq, F_sub, ha_le, ha_sum, hsub⟩
    have hcomp : ∀ i : Fin d, (Even (a_seq i) ∨ ex ≤ a_seq i) ∧
        (Even (nbar - a_seq i) ∨ ey ≤ nbar - a_seq i) := fun i ↦
      (single_twoLengths_odd_iff hx_odd hy_odd hxy_bar hx1_bar hxn_bar hy1_bar hyn_bar
        (ha_le i) hcop_bar).mp ⟨F_sub i, hsub i⟩
    refine ⟨?_, ?_⟩
    · by_cases ha_ev : Even a
      · exact Or.inl ha_ev
      · right
        rcases exists_odd_of_odd_sum_fin (ha_sum.symm ▸ Nat.not_even_iff_odd.mp ha_ev) with ⟨i, hi⟩
        have hle_i : ex ≤ a_seq i := (hcomp i).1.resolve_left (Nat.not_even_iff_odd.mpr hi)
        have hisum : a_seq i ≤ ∑ j : Fin d, a_seq j :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
    · by_cases hna_ev : Even (n - a)
      · exact Or.inl hna_ev
      · right
        have hsum_sub : (∑ i : Fin d, (nbar - a_seq i)) = n - a := by
          have htot := sum_sub_add_sum_eq ha_le
          rw [← hn_eq, ha_sum] at htot; omega
        rcases exists_odd_of_odd_sum_fin
            (hsum_sub.symm ▸ Nat.not_even_iff_odd.mp hna_ev) with ⟨i, hi⟩
        have hle_i : ey ≤ nbar - a_seq i := (hcomp i).2.resolve_left (Nat.not_even_iff_odd.mpr hi)
        have hisum : nbar - a_seq i ≤ ∑ j : Fin d, (nbar - a_seq j) :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le (nbar - a_seq j)) (Finset.mem_univ i)
        omega
  · rintro ⟨hcond_a, hcond_na⟩
    by_cases hd1 : d = 1
    · subst hd1
      have ha_le1 : a ≤ nbar := by simpa [nbar] using han.le
      have hxn1 : nbar = n := Nat.div_one n
      have hna_eq1 : nbar - a = n - a := by rw [hxn1]
      have hcond2 : Even (nbar - a) ∨ ey ≤ nbar - a := by rwa [hna_eq1]
      rcases (single_twoLengths_odd_iff hx_odd hy_odd hxy_bar hx1_bar hxn_bar hy1_bar hyn_bar
          ha_le1 hcop_bar).mpr ⟨hcond_a, hcond2⟩ with ⟨F, hF_pm, hF_len⟩
      exact ⟨fun _ ↦ a, fun _ ↦ F, fun _ ↦ ha_le1, by simp, fun _ ↦ ⟨hF_pm, hF_len⟩⟩
    · have hd_gt : 1 < d := lt_of_le_of_ne hd (Ne.symm hd1)
      have hex_le_nbar : ex ≤ nbar := (Nat.gcd_le_left (2 * nbar) (by omega)).trans hxn_bar
      have hey_le_nbar : ey ≤ nbar := (Nat.gcd_le_left (2 * nbar) (by omega)).trans hyn_bar
      by_cases hex_eq : ex = nbar
      · exact twoLengths_odd_case_ex_eq hnbar_ge2 hx_odd hy_odd hx1_bar hxn_bar
          hy1_bar hyn_bar hxy_bar (hn_eq ▸ han) hcop_bar hex_eq (by rwa [← hex_eq])
      · by_cases hey_eq : ey = nbar
        · have hcop_sym : Nat.gcd ybar (Nat.gcd xbar (2 * nbar)) = 1 := by
            rwa [Nat.gcd_left_comm] at hcop_bar
          have ha'_lt : n - a < d * nbar := by omega
          have hna_cond : Even (n - a) ∨ nbar ≤ n - a := by rwa [← hey_eq]
          rcases twoLengths_odd_case_ex_eq hnbar_ge2 hy_odd hx_odd hy1_bar hyn_bar
              hx1_bar hxn_bar hxy_bar.symm ha'_lt hcop_sym hey_eq hna_cond
            with ⟨a_seq', F_sub, ha'_le, ha'_sum, hsub'⟩
          refine ⟨fun i ↦ nbar - a_seq' i, F_sub, fun i ↦ Nat.sub_le _ _, ?_, fun i ↦ ?_⟩
          · have htot := sum_sub_add_sum_eq ha'_le
            rw [← hn_eq, ha'_sum] at htot
            change (∑ i : Fin d, (nbar - a_seq' i)) = a
            have ha_le_n : a ≤ n := han.le
            omega
          · refine ⟨(hsub' i).1, ?_⟩
            rw [(hsub' i).2, show nbar - (nbar - a_seq' i) = a_seq' i by have := ha'_le i; omega,
              add_comm]
        · exact twoLengths_odd_case_lt hd_gt hnbar_ge2 hx_odd hy_odd hx1_bar hxn_bar hy1_bar
            hyn_bar hxy_bar (hn_eq ▸ han) hcop_bar (lt_of_le_of_ne hex_le_nbar hex_eq)
            (lt_of_le_of_ne hey_le_nbar hey_eq) hcond_a (hn_eq ▸ hcond_na)

/-- Theorem 1.5 (`\label{thm:1x}`): Let $1 \le x, y \le n$ be distinct integers and $1 \le a < n$,
and let $d_x = \gcd(x, 2n)$, $d_y = \gcd(y, 2n)$, and $d = \gcd(x, y, 2n)$. There exists a perfect
matching $F$ of $K_{2n}$ with $\ell(F) = \{x^{n-a}, y^a\}$ if and only if $d \mid n$ and one of
Cases (1), (2), or (3) holds. -/
theorem exists_isPerfectMatching_twoLengths_iff {n x y a : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) (hxy : x ≠ y)
    (ha1 : 1 ≤ a) (han : a < n) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y) ↔
      let dx := Nat.gcd x (2 * n)
      let dy := Nat.gcd y (2 * n)
      let d := Nat.gcd x (Nat.gcd y (2 * n))
      d ∣ n ∧
        ((Even (x / d) ∧ Odd (y / d) ∧ Even (n - a) ∧
            (dx ∣ n ∨ (¬ dx ∣ n ∧ dx ≤ 2 * a))) ∨
         (Odd (x / d) ∧ Even (y / d) ∧ Even a ∧
            (dy ∣ n ∨ (¬ dy ∣ n ∧ dy ≤ 2 * (n - a)))) ∨
         (Odd (x / d) ∧ Odd (y / d) ∧
            (Even a ∨ dx ≤ d * a) ∧ (Even (n - a) ∨ dy ≤ d * (n - a)))) := by
  dsimp only
  let dx := Nat.gcd x (2 * n)
  let dy := Nat.gcd y (2 * n)
  let d := Nat.gcd x (Nat.gcd y (2 * n))
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (Nat.gcd y (2 * n)) (by omega)
  have hd_x : d ∣ x := Nat.gcd_dvd_left x (Nat.gcd y (2 * n))
  have hd_y : d ∣ y :=
    dvd_trans (Nat.gcd_dvd_right x (Nat.gcd y (2 * n))) (Nat.gcd_dvd_left y (2 * n))
  have hd_2n : d ∣ 2 * n :=
    dvd_trans (Nat.gcd_dvd_right x (Nat.gcd y (2 * n))) (Nat.gcd_dvd_right y (2 * n))
  by_cases hdn : d ∣ n
  · have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
    have hx_eq : x = d * (x / d) := (Nat.mul_div_cancel' hd_x).symm
    have hy_eq : y = d * (y / d) := (Nat.mul_div_cancel' hd_y).symm
    have h2n_eq : 2 * n = d * (2 * (n / d)) := by
      calc 2 * n = 2 * (d * (n / d)) := by rw [← hn_eq]
        _ = d * (2 * (n / d)) := by ring
    have hdx_def : dx = d * Nat.gcd (x / d) (2 * (n / d)) := by
      dsimp [dx]; conv_lhs => rw [hx_eq, h2n_eq, Nat.gcd_mul_left]
    have hdy_def : dy = d * Nat.gcd (y / d) (2 * (n / d)) := by
      dsimp [dy]; conv_lhs => rw [hy_eq, h2n_eq, Nat.gcd_mul_left]
    have hcop_bar : Nat.gcd (x / d) (Nat.gcd (y / d) (2 * (n / d))) = 1 := by
      have hmul : d * Nat.gcd (x / d) (Nat.gcd (y / d) (2 * (n / d))) = d * 1 := by
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hx_eq, ← hy_eq, ← h2n_eq, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    have hnot_both : ¬ (Even (x / d) ∧ Even (y / d)) := by
      rintro ⟨hx_ev, hy_ev⟩
      have h2_1 : 2 ∣ 1 := hcop_bar ▸
        Nat.dvd_gcd (even_iff_two_dvd.mp hx_ev)
          (Nat.dvd_gcd (even_iff_two_dvd.mp hy_ev) ⟨n / d, rfl⟩)
      omega
    rcases Nat.even_or_odd (x / d) with hx_ev | hx_odd <;>
      rcases Nat.even_or_odd (y / d) with hy_ev | hy_odd
    · exact False.elim (hnot_both ⟨hx_ev, hy_ev⟩)
    · have h1 := twoLengths_even_branch hd_pos hdn hd_x hd_y hx1 hxn hy1 hyn hxy ha1 han
        hx_ev hy_odd hdx_def hcop_bar
      have hx_not_odd : ¬ Odd (x / d) := Nat.not_odd_iff_even.mpr hx_ev
      rw [h1]
      refine ⟨fun h ↦ ⟨hdn, Or.inl ⟨hx_ev, hy_odd, h⟩⟩, ?_⟩
      rintro ⟨_, h1' | h2' | h3'⟩
      · exact h1'.2.2
      · exact False.elim (hx_not_odd h2'.1)
      · exact False.elim (hx_not_odd h3'.1)
    · have hx_not_even : ¬ Even (x / d) := Nat.not_even_iff_odd.mpr hx_odd
      have hy_not_odd : ¬ Odd (y / d) := Nat.not_odd_iff_even.mpr hy_ev
      have hcop_sym : Nat.gcd (y / d) (Nat.gcd (x / d) (2 * (n / d))) = 1 := by
        rwa [Nat.gcd_left_comm] at hcop_bar
      have hsym_iff :
          (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
            F.IsPerfectMatching ∧
              edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y) ↔
            (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
              F.IsPerfectMatching ∧
                edgeLengths F = Multiset.replicate (n - (n - a)) y +
                  Multiset.replicate (n - a) x) := by
        rw [show n - (n - a) = a by omega, add_comm]
      rw [hsym_iff]
      have h2 := twoLengths_even_branch (a := n - a) hd_pos hdn hd_y hd_x hy1 hyn hx1 hxn
        hxy.symm (by omega) (by omega) hy_ev hx_odd (by simpa [dy] using hdy_def) hcop_sym
      rw [h2, show n - (n - a) = a by omega]
      refine ⟨fun h ↦ ⟨hdn, Or.inr (Or.inl ⟨hx_odd, hy_ev, h⟩)⟩, ?_⟩
      rintro ⟨_, h1' | h2' | h3'⟩
      · exact False.elim (hx_not_even h1'.1)
      · exact h2'.2.2
      · exact False.elim (hy_not_odd h3'.2.1)
    · have hx_not_even : ¬ Even (x / d) := Nat.not_even_iff_odd.mpr hx_odd
      have hy_not_even : ¬ Even (y / d) := Nat.not_even_iff_odd.mpr hy_odd
      have h3 := twoLengths_odd_branch hd_pos hdn hd_x hd_y hx1 hxn hy1 hyn hxy ha1 han
        hx_odd hy_odd hdx_def hdy_def hcop_bar
      rw [h3]
      refine ⟨fun h ↦ ⟨hdn, Or.inr (Or.inr ⟨hx_odd, hy_odd, h⟩)⟩, ?_⟩
      rintro ⟨_, h1' | h2' | h3'⟩
      · exact False.elim (hx_not_even h1'.1)
      · exact False.elim (hy_not_even h2'.2.1)
      · exact h3'.2.2
  · refine ⟨fun ⟨F, hpm, hL⟩ ↦ ?_, fun h ↦ False.elim (hdn h.1)⟩
    exfalso
    have hle := card_filter_dvd_le_of_isPerfectMatching hpm hL hd_2n hdn
    rw [Multiset.filter_add, filter_replicate_eq, filter_replicate_eq] at hle
    simp only [hd_x, hd_y, ↓reduceIte, Multiset.card_add, Multiset.card_replicate] at hle
    omega

/-! ### 3. Examples 3.11–3.15 and Errata Witnesses -/

/-- Example 3.11 (component family): on $K_{12}$, there exist five perfect matchings
$F_0, \dots, F_4$ with $\ell(F_0) = \ell(F_1) = \{2^6\}$ and
$\ell(F_2) = \ell(F_3) = \ell(F_4) = \{2^4, 3^2\}$. -/
theorem twoLengthsExample311_family :
    let a_seq : Fin 5 → ℕ := ![0, 0, 2, 2, 2]
    ∃ F_sub : Fin 5 → (SimpleGraph.completeGraph (Fin (2 * 6))).Subgraph,
      ∀ i, (F_sub i).IsPerfectMatching ∧
        edgeLengths (F_sub i) = Multiset.replicate (6 - a_seq i) 2 +
          Multiset.replicate (a_seq i) 3 := by
  intro a_seq
  rcases (exists_isPerfectMatching_replicate_iff (n := 6) (x := 2) (by decide) (by decide)).mpr
    (by decide) with ⟨F0, hpm0, hlen0⟩
  rcases (exists_isPerfectMatching_twoLengths_even (n := 6) (a := 2) (x := 2) (y := 3)
      ⟨1, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).mpr (Or.inl ⟨by decide, ⟨2, rfl⟩⟩) with ⟨F2, hpm2, hlen2⟩
  refine ⟨fun i ↦ if i.val < 2 then F0 else F2, fun i ↦ ?_⟩
  fin_cases i <;> dsimp [a_seq] <;> simp [hpm0, hlen0, hpm2, hlen2]

/-- Example 3.11: $K_{60}$ admits a perfect matching realizing $\{10^{24}, 15^6\}$ ($n = 30$,
$x = 10$, $y = 15$, $a = 6$, Case (1)(a)). -/
theorem twoLengthsExample311 :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * 30))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate 24 10 + Multiset.replicate 6 15 := by
  exact (exists_isPerfectMatching_twoLengths_iff (n := 30) (x := 10) (y := 15) (a := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

/-- Erratum witness for Example 3.12 (`main.tex` line 864): for $n = 25, x = 10, y = 15, a = 5$,
$d_x = \gcd(10, 50) = 10$ does not divide $n = 25$, while $2a = 10 \ge d_x$ holds, placing the
example in Case (1)(b) rather than Case (1)(a). -/
theorem twoLengthsExample312_dx_not_dvd :
    Nat.gcd 10 (2 * 25) = 10 ∧ ¬ (Nat.gcd 10 (2 * 25) ∣ 25) ∧ Nat.gcd 10 (2 * 25) ≤ 2 * 5 := by
  decide

/-- Example 3.12 (component family): on $K_{10}$, there exist five perfect matchings
$F_0, \dots, F_4$ with $\ell(F_i) = \{2^4, 3^1\}$. -/
theorem twoLengthsExample312_family :
    ∃ F_sub : Fin 5 → (SimpleGraph.completeGraph (Fin (2 * 5))).Subgraph,
      ∀ i, (F_sub i).IsPerfectMatching ∧
        edgeLengths (F_sub i) = Multiset.replicate 4 2 + Multiset.replicate 1 3 := by
  rcases (exists_isPerfectMatching_twoLengths_even (n := 5) (a := 1) (x := 2) (y := 3)
      ⟨1, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).mpr (Or.inr ⟨by decide, ⟨2, rfl⟩, by decide⟩) with ⟨F, hpm, hlen⟩
  exact ⟨fun _ ↦ F, fun _ ↦ ⟨hpm, hlen⟩⟩

/-- Example 3.12: $K_{50}$ admits a perfect matching realizing $\{10^{20}, 15^5\}$ ($n = 25$,
$x = 10$, $y = 15$, $a = 5$, Case (1)(b)). -/
theorem twoLengthsExample312 :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * 25))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate 20 10 + Multiset.replicate 5 15 := by
  exact (exists_isPerfectMatching_twoLengths_iff (n := 25) (x := 10) (y := 15) (a := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

/-- Example 3.13 (component family): on $K_{60}$, there exist three matchings $F_0, F_1, F_2$
with $\ell(F_0) = \ell(F_1) = \{3^{30}\}$ and $\ell(F_2) = \{25^5, 3^{25}\}$. -/
theorem twoLengthsExample313_family :
    let a_seq : Fin 3 → ℕ := ![30, 30, 25]
    ∃ F_sub : Fin 3 → (SimpleGraph.completeGraph (Fin (2 * 30))).Subgraph,
      ∀ i, (F_sub i).IsPerfectMatching ∧
        edgeLengths (F_sub i) = Multiset.replicate (30 - a_seq i) 25 +
          Multiset.replicate (a_seq i) 3 := by
  intro a_seq
  rcases (exists_isPerfectMatching_replicate_iff (n := 30) (x := 3) (by decide) (by decide)).mpr
    (by decide) with ⟨F0, hpm0, hlen0⟩
  rcases (exists_perfectMatching_two_odd_coprime (n := 30) (x := 25) (y := 3) (a := 25)
      ⟨12, rfl⟩ ⟨1, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr ⟨Or.inr (by decide), Or.inr (by decide)⟩ with
    ⟨F2, hpm2, hlen2⟩
  refine ⟨fun i ↦ if i.val < 2 then F0 else F2, fun i ↦ ?_⟩
  fin_cases i <;> dsimp [a_seq] <;> simp [hpm0, hlen0, hpm2, hlen2]

/-- Example 3.13: $K_{180}$ admits a perfect matching realizing $\{75^5, 9^{85}\}$ ($n = 90$,
$x = 75$, $y = 9$, $a = 85$, Case (3) with $s = t = 0$). -/
theorem twoLengthsExample313 :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * 90))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate 5 75 + Multiset.replicate 85 9 := by
  exact (exists_isPerfectMatching_twoLengths_iff (n := 90) (x := 75) (y := 9) (a := 85)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

/-- Example 3.14 (component family): on $K_{90}$, there exist two perfect matchings $F_0, F_1$ with
$\ell(F_0) = \{35^2, 21^{43}\}$ and $\ell(F_1) = \{35^{40}, 21^5\}$. -/
theorem twoLengthsExample314_family :
    let a_seq : Fin 2 → ℕ := ![43, 5]
    ∃ F_sub : Fin 2 → (SimpleGraph.completeGraph (Fin (2 * 45))).Subgraph,
      ∀ i, (F_sub i).IsPerfectMatching ∧
        edgeLengths (F_sub i) = Multiset.replicate (45 - a_seq i) 35 +
          Multiset.replicate (a_seq i) 21 := by
  intro a_seq
  rcases (exists_perfectMatching_two_odd_coprime (n := 45) (x := 35) (y := 21) (a := 43)
      ⟨17, rfl⟩ ⟨10, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr ⟨Or.inr (by decide), Or.inl ⟨1, rfl⟩⟩ with
    ⟨F0, hpm0, hlen0⟩
  rcases (exists_perfectMatching_two_odd_coprime (n := 45) (x := 35) (y := 21) (a := 5)
      ⟨17, rfl⟩ ⟨10, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr ⟨Or.inr (by decide), Or.inl ⟨20, rfl⟩⟩ with
    ⟨F1, hpm1, hlen1⟩
  refine ⟨fun i ↦ if i.val = 0 then F0 else F1, fun i ↦ ?_⟩
  fin_cases i <;> dsimp [a_seq] <;> simp [hpm0, hlen0, hpm1, hlen1]

/-- Example 3.14: $K_{180}$ admits a perfect matching realizing $\{70^{42}, 42^{48}\}$ ($n = 90$,
$x = 70$, $y = 42$, $a = 48$, Case (3) with $s = 2 > 0$). -/
theorem twoLengthsExample314 :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * 90))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate 42 70 + Multiset.replicate 48 42 := by
  exact (exists_isPerfectMatching_twoLengths_iff (n := 90) (x := 70) (y := 42) (a := 48)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

/-- Erratum witness for Example 3.15 (`main.tex` line 894): no perfect matching of $K_{90}$
realizes $\{5^{15}\}$ (a perfect matching of $K_{90}$ has $45 \ne 15$ edges); the components
actually lie in $K_{2\bar{n}} = K_{30}$. -/
theorem not_exists_pm_K90_five15 :
    ¬ ∃ F : (SimpleGraph.completeGraph (Fin 90)).Subgraph,
        F.IsPerfectMatching ∧ edgeLengths F = Multiset.replicate 15 5 := by
  rintro ⟨F, hpm, hL⟩
  have hcard := card_edgeLengths_of_isPerfectMatching (n := 45) hpm
  rw [hL, Multiset.card_replicate] at hcard
  omega

/-- Example 3.15 (repaired component family on $K_{30} = K_{2\bar{n}}$): there exist five perfect
matchings $F_0, \dots, F_4$ of $K_{30}$ with $\ell(F_0) = \ell(F_1) = \ell(F_2) = \{5^{15}\}$,
$\ell(F_3) = \{9^5, 5^{10}\}$, and $\ell(F_4) = \{9^{11}, 5^4\}$. -/
theorem twoLengthsExample315_family :
    let a_seq : Fin 5 → ℕ := ![15, 15, 15, 10, 4]
    ∃ F_sub : Fin 5 → (SimpleGraph.completeGraph (Fin (2 * 15))).Subgraph,
      ∀ i, (F_sub i).IsPerfectMatching ∧
        edgeLengths (F_sub i) = Multiset.replicate (15 - a_seq i) 9 +
          Multiset.replicate (a_seq i) 5 := by
  intro a_seq
  rcases (exists_isPerfectMatching_replicate_iff (n := 15) (x := 5) (by decide) (by decide)).mpr
    (by decide) with ⟨F0, hpm0, hlen0⟩
  rcases (exists_perfectMatching_two_odd_coprime (n := 15) (x := 9) (y := 5) (a := 10)
      ⟨4, rfl⟩ ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr ⟨Or.inl ⟨5, rfl⟩, Or.inr (by decide)⟩ with
    ⟨F3, hpm3, hlen3⟩
  rcases (exists_perfectMatching_two_odd_coprime (n := 15) (x := 9) (y := 5) (a := 4)
      ⟨4, rfl⟩ ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr ⟨Or.inl ⟨2, rfl⟩, Or.inr (by decide)⟩ with
    ⟨F4, hpm4, hlen4⟩
  refine ⟨fun i ↦ if i.val < 3 then F0 else if i.val = 3 then F3 else F4, fun i ↦ ?_⟩
  fin_cases i <;> dsimp [a_seq] <;> simp [hpm0, hlen0, hpm3, hlen3, hpm4, hlen4]

/-- Example 3.15: $K_{150}$ admits a perfect matching realizing $\{45^{16}, 25^{59}\}$ ($n = 75$,
$x = 45$, $y = 25$, $a = 59$, Case (3) with $t = 4 > 0$). -/
theorem twoLengthsExample315 :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * 75))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate 16 45 + Multiset.replicate 59 25 := by
  exact (exists_isPerfectMatching_twoLengths_iff (n := 75) (x := 45) (y := 25) (a := 59)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

/-- Erratum witness for Theorem 1.5 proof (`main.tex` lines 827 and 838, $e_x = \bar{n}$): for
$n = 15, x = 15, y = 3, a = 8$ ($\bar{n} = 5, \bar{x} = 5, \bar{y} = 1, e_x = 5, q = 1, r = 3,
s = 2$), line 838's component $L_0 = \{5^2, 1^3\}$ has no perfect matching on $K_{10}$. -/
theorem not_exists_pm_K10_five2_one3 :
    ¬ ∃ F : (SimpleGraph.completeGraph (Fin 10)).Subgraph,
        F.IsPerfectMatching ∧
          edgeLengths F = Multiset.replicate 2 5 + Multiset.replicate 3 1 := by
  intro h
  have hcond := (exists_perfectMatching_two_odd_coprime (n := 5) (x := 5) (y := 1) (a := 3)
    ⟨2, rfl⟩ ⟨0, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).mp h
  rcases hcond.1 with ⟨k, hk⟩ | hle
  · omega
  · revert hle; decide

/-- Repaired component family on $K_{10}$ for $n = 15, x = 15, y = 3, a = 8$ ($e_x = \bar{n} = 5$):
$F_0, F_1$ realize $\{5^1, 1^4\}$ and $F_2$ realizes $\{5^5\}$. -/
theorem exists_pm_K30_fifteen7_three8_family :
    let a_seq : Fin 3 → ℕ := ![4, 4, 0]
    ∃ F_sub : Fin 3 → (SimpleGraph.completeGraph (Fin (2 * 5))).Subgraph,
      ∀ i, (F_sub i).IsPerfectMatching ∧
        edgeLengths (F_sub i) = Multiset.replicate (5 - a_seq i) 5 +
          Multiset.replicate (a_seq i) 1 := by
  intro a_seq
  rcases (exists_perfectMatching_two_odd_coprime (n := 5) (x := 5) (y := 1) (a := 4)
      ⟨2, rfl⟩ ⟨0, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).mpr ⟨Or.inl ⟨2, rfl⟩, Or.inr (by decide)⟩ with
    ⟨F0, hpm0, hlen0⟩
  rcases (exists_isPerfectMatching_replicate_iff (n := 5) (x := 5) (by decide) (by decide)).mpr
    (by decide) with ⟨F2, hpm2, hlen2⟩
  refine ⟨fun i ↦ if i.val < 2 then F0 else F2, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨hpm0, hlen0⟩
  · exact ⟨hpm0, hlen0⟩
  · exact ⟨hpm2, by dsimp [a_seq]; rw [hlen2]; decide⟩

/-- Repaired existence witness on $K_{30}$ for $n = 15, x = 15, y = 3, a = 8$ ($e_x = \bar{n}$):
$K_{30}$ admits a perfect matching realizing $\{15^7, 3^8\}$. -/
theorem exists_pm_K30_fifteen7_three8 :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * 15))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate 7 15 + Multiset.replicate 8 3 := by
  exact (exists_isPerfectMatching_twoLengths_iff (n := 15) (x := 15) (y := 3) (a := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)

/-! ### 4. Conjecture 3 (`\label{conj:3}`) and Unconditional Cases -/

/-- Conjecture 3 (`\label{conj:3}`) specialized to a parameter $p$: every multiset $L$ of $p$
positive integers strictly less than $p$ is the circular edge-length multiset of a perfect matching
of $K_{2p}$ if and only if $L$ contains an even number of even integers. -/
def EvenPrimeSeatingConjectureFor (p : ℕ) : Prop :=
  ∀ L : Multiset ℕ, L.card = p → (∀ x ∈ L, 1 ≤ x ∧ x < p) →
    ((∃ F : (SimpleGraph.completeGraph (Fin (2 * p))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = L) ↔ Even (L.filter Even).card)

/-- Unfolding lemma for `EvenPrimeSeatingConjectureFor`. -/
theorem evenPrimeSeatingConjectureFor_def (p : ℕ) :
    EvenPrimeSeatingConjectureFor p =
      (∀ L : Multiset ℕ, L.card = p → (∀ x ∈ L, 1 ≤ x ∧ x < p) →
        ((∃ F : (SimpleGraph.completeGraph (Fin (2 * p))).Subgraph,
          F.IsPerfectMatching ∧ edgeLengths F = L) ↔ Even (L.filter Even).card)) := by rfl

/-- Equivalence characterization for `EvenPrimeSeatingConjectureFor`. -/
@[simp, grind =]
theorem evenPrimeSeatingConjectureFor_iff (p : ℕ) :
    EvenPrimeSeatingConjectureFor p ↔
      ∀ L : Multiset ℕ, L.card = p → (∀ x ∈ L, 1 ≤ x ∧ x < p) →
        ((∃ F : (SimpleGraph.completeGraph (Fin (2 * p))).Subgraph,
          F.IsPerfectMatching ∧ edgeLengths F = L) ↔ Even (L.filter Even).card) := by rfl

/-- Conjecture 3 (`\label{conj:3}`): for every odd prime $p$ and every multiset $L$ of $p$
positive integers less than $p$, $K_{2p}$ admits a perfect matching with circular edge-length
multiset $L$ if and only if the number of even integers in $L$ is even. -/
def EvenPrimeSeatingConjecture : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → EvenPrimeSeatingConjectureFor p

/-- Unfolding lemma for `EvenPrimeSeatingConjecture`. -/
theorem evenPrimeSeatingConjecture_def :
    EvenPrimeSeatingConjecture =
      (∀ p : ℕ, p.Prime → Odd p → EvenPrimeSeatingConjectureFor p) := by rfl

/-- Expanded equivalence characterization for `EvenPrimeSeatingConjecture`. -/
@[simp, grind =]
theorem evenPrimeSeatingConjecture_iff :
    EvenPrimeSeatingConjecture ↔
      ∀ p : ℕ, p.Prime → Odd p → ∀ L : Multiset ℕ, L.card = p → (∀ x ∈ L, 1 ≤ x ∧ x < p) →
        ((∃ F : (SimpleGraph.completeGraph (Fin (2 * p))).Subgraph,
          F.IsPerfectMatching ∧ edgeLengths F = L) ↔ Even (L.filter Even).card) := by rfl

/-- Unconditional necessity direction of Conjecture 3: if $K_{2p}$ admits a perfect matching with
circular edge-length multiset $L$, then the number of even integers in $L$ is even. -/
theorem even_filter_even_of_isPerfectMatching_prime {p : ℕ} {L : Multiset ℕ}
    (hF : ∃ F : (SimpleGraph.completeGraph (Fin (2 * p))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = L) :
    Even (L.filter Even).card := by
  rcases hF with ⟨F, hpm, hL⟩
  exact even_card_filter_even_of_isPerfectMatching hpm hL

private theorem coprime_prime_of_lt {p x : ℕ} (hp : p.Prime) (hx1 : 1 ≤ x) (hxp : x < p) :
    Nat.Coprime x p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx1 hxp)).symm

private theorem gcd_two_mul_prime_of_lt {p x : ℕ} (hp : p.Prime) (hx1 : 1 ≤ x) (hxp : x < p) :
    Nat.gcd x (2 * p) = if Even x then 2 else 1 := by
  have hcop : Nat.Coprime x p := coprime_prime_of_lt hp hx1 hxp
  rw [Nat.Coprime.gcd_mul_right_cancel_right 2 hcop.symm]
  split_ifs with hx
  · exact Nat.gcd_eq_right (even_iff_two_dvd.mp hx)
  · exact (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hx)).gcd_eq_one

/-- Conjecture 3 holds unconditionally whenever the underlying set of $L$ has size at most $2$
(`main.tex` line 1107). -/
theorem evenPrimeSeatingConjectureFor_of_card_toFinset_le_two {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) {L : Multiset ℕ}
    (hcard : L.card = p) (hbounds : ∀ x ∈ L, 1 ≤ x ∧ x < p)
    (hdistinct : L.toFinset.card ≤ 2) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * p))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = L) ↔ Even (L.filter Even).card := by
  classical
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨k, hk⟩; omega
  have hne : L.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Multiset.toFinset_eq_empty]
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hcard_ge1 : 1 ≤ L.toFinset.card := Finset.card_pos.mpr hne
  have hcases : L.toFinset.card = 1 ∨ L.toFinset.card = 2 := by omega
  rcases hcases with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨x, hx_eq⟩
    have hx_mem : x ∈ L := Multiset.mem_toFinset.mp (hx_eq ▸ Finset.mem_singleton_self x)
    have ⟨hx1, hxp⟩ := hbounds x hx_mem
    have hL_rep : L = Multiset.replicate p x :=
      Multiset.eq_replicate.mpr ⟨hcard, fun z hz ↦ by
        have hz' : z ∈ ({x} : Finset ℕ) := hx_eq ▸ Multiset.mem_toFinset.mpr hz
        exact Finset.mem_singleton.mp hz'⟩
    rw [hL_rep, exists_isPerfectMatching_replicate_iff hx1 hxp.le,
      gcd_two_mul_prime_of_lt hp hx1 hxp, filter_replicate_eq]
    by_cases hx_ev : Even x
    · simp only [hx_ev, ↓reduceIte, Multiset.card_replicate]
      have h2_ndvd : ¬ (2 ∣ p) := fun h ↦ (Nat.not_even_iff_odd.mpr hp_odd) (even_iff_two_dvd.mpr h)
      simp [h2_ndvd, Nat.not_even_iff_odd.mpr hp_odd]
    · simp [hx_ev]
  · rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, hxy_eq⟩
    have hx_mem : x ∈ L := Multiset.mem_toFinset.mp (hxy_eq ▸ Finset.mem_insert_self x {y})
    have hy_mem : y ∈ L :=
      Multiset.mem_toFinset.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have ⟨hx1, hxp⟩ := hbounds x hx_mem
    have ⟨hy1, hyp⟩ := hbounds y hy_mem
    let a := L.count y
    have ha1 : 1 ≤ a := Multiset.count_pos.mpr hy_mem
    have hcx1 : 1 ≤ L.count x := Multiset.count_pos.mpr hx_mem
    have hsum_counts : L.count x + a = p := by
      have hsum_fin : (∑ z ∈ L.toFinset, L.count z) = L.card := Multiset.toFinset_sum_count_eq L
      rw [hxy_eq, Finset.sum_pair hxy, hcard] at hsum_fin
      exact hsum_fin
    have han : a < p := by omega
    have hcx_eq : L.count x = p - a := by omega
    have hL_rep : L = Multiset.replicate (p - a) x + Multiset.replicate a y := by
      ext z
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hzx : x = z
      · rw [← hzx]; simp [hcx_eq, hxy.symm]
      · by_cases hzy : y = z
        · rw [← hzy]; simp [a, hxy]
        · have hz_not : z ∉ L := fun h ↦ by
            have := hxy_eq ▸ Multiset.mem_toFinset.mpr h
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
          simp [Multiset.count_eq_zero.mpr hz_not, hzx, hzy]
    rw [hL_rep, exists_isPerfectMatching_twoLengths_iff hx1 hxp.le hy1 hyp.le hxy ha1 han]
    dsimp only
    have hdx_val := gcd_two_mul_prime_of_lt hp hx1 hxp
    have hdy_val := gcd_two_mul_prime_of_lt hp hy1 hyp
    have hd_val : Nat.gcd x (Nat.gcd y (2 * p)) = if Even x ∧ Even y then 2 else 1 := by
      rw [hdy_val]
      by_cases hx : Even x <;> by_cases hy : Even y
      · simp [hx, hy, Nat.gcd_eq_right (even_iff_two_dvd.mp hx)]
      · simp [hx, hy]
      · simp [hx, hy, (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hx)).gcd_eq_one]
      · simp [hx, hy]
    have h2_ndvd : ¬ (2 ∣ p) := fun h ↦ (Nat.not_even_iff_odd.mpr hp_odd) (even_iff_two_dvd.mpr h)
    rw [Multiset.filter_add, filter_replicate_eq, filter_replicate_eq]
    rcases Nat.even_or_odd x with hx_ev | hx_odd <;>
      rcases Nat.even_or_odd y with hy_ev | hy_odd
    · have hd2 : Nat.gcd x (Nat.gcd y (2 * p)) = 2 := by simp [hd_val, hx_ev, hy_ev]
      rw [hd2]
      simp only [hx_ev, hy_ev, ↓reduceIte, Multiset.card_add, Multiset.card_replicate, h2_ndvd,
        false_and]
      rw [show p - a + a = p by omega]
      exact ⟨False.elim, fun h ↦ (Nat.not_even_iff_odd.mpr hp_odd) h⟩
    · have hd1 : Nat.gcd x (Nat.gcd y (2 * p)) = 1 := by
        simp [hd_val, hx_ev, Nat.not_even_iff_odd.mpr hy_odd]
      have hdx2 : Nat.gcd x (2 * p) = 2 := by simp [hdx_val, hx_ev]
      rw [hd1, hdx2]
      simp [hx_ev, hy_odd, Nat.not_odd_iff_even.mpr hx_ev, Nat.not_even_iff_odd.mpr hy_odd,
        h2_ndvd, show 2 ≤ 2 * a by omega]
    · have hd1 : Nat.gcd x (Nat.gcd y (2 * p)) = 1 := by
        simp [hd_val, Nat.not_even_iff_odd.mpr hx_odd, hy_ev]
      have hdy2 : Nat.gcd y (2 * p) = 2 := by simp [hdy_val, hy_ev]
      rw [hd1, hdy2]
      simp [hx_odd, hy_ev, Nat.not_even_iff_odd.mpr hx_odd, Nat.not_odd_iff_even.mpr hy_ev,
        h2_ndvd, show 2 ≤ 2 * (p - a) by omega]
    · have hd1 : Nat.gcd x (Nat.gcd y (2 * p)) = 1 := by
        simp [hd_val, Nat.not_even_iff_odd.mpr hx_odd]
      have hdx1 : Nat.gcd x (2 * p) = 1 := by
        simp [hdx_val, Nat.not_even_iff_odd.mpr hx_odd]
      have hdy1 : Nat.gcd y (2 * p) = 1 := by
        simp [hdy_val, Nat.not_even_iff_odd.mpr hy_odd]
      rw [hd1, hdx1, hdy1]
      simp [hx_odd, hy_odd, Nat.not_even_iff_odd.mpr hx_odd, Nat.not_even_iff_odd.mpr hy_odd,
        ha1, show 1 ≤ p - a by omega]

/-- Conjecture 3 holds unconditionally for $p = 3$. -/
theorem evenPrimeSeatingConjectureFor_three : EvenPrimeSeatingConjectureFor 3 := by
  intro L hcard hbounds
  have hsub : L.toFinset ⊆ ({1, 2} : Finset ℕ) := fun x hx ↦ by
    have ⟨h1, h3⟩ := hbounds x (Multiset.mem_toFinset.mp hx)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hle : L.toFinset.card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide : ({1, 2} : Finset ℕ).card ≤ 2)
  exact evenPrimeSeatingConjectureFor_of_card_toFinset_le_two
    Nat.prime_three ⟨1, rfl⟩ hcard hbounds hle

end Papers.arxiv_2308_16553
