module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v2),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05355.BoundedBanach

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hirst--Mummert $B_{10}$ Strip Construction and Branch Forcing

This module develops the parallel $B_{10}$ strip-coding functions `b10F0` and `b10F1`, their
injectivity and bounding properties, their $\Sigma^0_0$ graph formulas `b10F0RelF` and `b10F1RelF`,
and the even-witness Banach branch-forcing theorem `b10_even_case` used in the reversal from
`ModelsBoundedCountableBanach` to $\mathsf{WKL}_0$.

## Main declarations

- `IsEvenM`, `isEvenM_iff`, `IsOddGe3M`, `isOddGe3M_iff`, `IsLeastUnder`, `isLeastUnder_iff`,
  `isLeastUnder_unique`, `two_mul_ne_two_mul_add_one`, `even_or_odd_of_isigma0`,
  `two_mul_add_three_eq`, `two_mul_add_three_ne_even`, `two_mul_add_three_ne_one`,
  `odd_cases_of_isigma0`, `isEvenM_ne_one`, `isEvenM_not_isOddGe3M`, `isOddGe3M_ne_one`:
  arithmetic parity and least-witness primitives in `ExpArith` models of $\mathsf{I}\Sigma^0_0$.
- `b10F0`, `b10F1`, `b10F0_le_add_two`, `b10F1_le`, `b10F0_rel_iff`, `b10F1_rel_iff`,
  `b10F0_injective`, `b10F1_injective`: $B_{10}$ strip injections and bounds.
- `b10PredF`, `isSigma0_b10PredF`, `holds_b10PredF_iff`, `b10F0RelF`, `isSigma0_b10F0RelF`,
  `holds_b10F0RelF_iff`, `b10F1RelF`, `isSigma0_b10F1RelF`, `holds_b10F1RelF_iff`:
  $\Sigma^0_0$ graph formulas for the $B_{10}$ construction.
- `b10_even_case`: internal $\mathsf{I}\Sigma^0_0$ branch-forcing lemma for even least witnesses.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v2`, Section 4):
  - `Proposition \ref{B10}` (lines 802–988): `b10F0`, `b10F1`, `b10F0_injective`,
    `b10F1_injective`, `b10_even_case`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05355

section Helpers

private def fv {n : ℕ} (i : ℕ) (h : i < n := by omega) : L2Term n := .var ⟨i, h⟩
private theorem eval_fv {M : Type*} [ExpArith M] {n : ℕ} (i : ℕ) (h : i < n) (v : Fin n → M) :
    (fv i h).eval v = v ⟨i, h⟩ := rfl

private theorem snoc_mk_lt {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {i : ℕ} {h : i < m + 1}
    (hi : i < m) : Fin.snoc (α := fun _ ↦ α) v x ⟨i, h⟩ = v ⟨i, hi⟩ := by
  have heq : (⟨i, h⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl; rw [heq, Fin.snoc_castSucc]

private theorem snoc_mk_last {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {h : m < m + 1} :
    Fin.snoc (α := fun _ ↦ α) v x ⟨m, h⟩ = x := by
  have heq : (⟨m, h⟩ : Fin (m + 1)) = Fin.last m := rfl; rw [heq, Fin.snoc_last]

private def twoT {n : ℕ} : L2Term n := .add .one .one
private def threeT {n : ℕ} : L2Term n := .add twoT .one
private theorem eval_twoT {M : Type*} [ExpArith M] {n : ℕ} (v : Fin n → M) :
    twoT.eval v = 2 := by simp only [twoT, L2Term.eval_add, L2Term.eval_one, one_add_one_eq_two]
private theorem eval_threeT {M : Type*} [ExpArith M] {n : ℕ} (v : Fin n → M) :
    threeT.eval v = 3 := by
  simp only [threeT, L2Term.eval_add, L2Term.eval_one, eval_twoT]
  have h : (2 : M) + 1 = 3 := by norm_num
  exact h

private def mPairBoundT {n : ℕ} (tx ty : L2Term n) : L2Term n :=
  .add (.mul (.add tx ty) (.add (.add tx ty) .one)) (.mul twoT ty)

private theorem mPair_le_mPairBoundT {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {n : ℕ} (tx ty : L2Term n) (v : Fin n → M) :
    ExpArith.mPair (tx.eval v) (ty.eval v) ≤ (mPairBoundT tx ty).eval v := by
  have heq : (mPairBoundT tx ty).eval v = 2 * ExpArith.mPair (tx.eval v) (ty.eval v) := by
    simp only [mPairBoundT, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, eval_twoT]
    exact (ExpArith.mPair_eq_iff hI0).mp rfl
  rw [heq, two_mul]; exact le_self_add

private theorem mPair_graph_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (f : M → M) (x y : M) :
    ExpArith.mPair x y ∈ {p : M | ∃ a : M, p = ExpArith.mPair a (f a)} ↔ f x = y := by
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hI0 ha; rfl,
    fun h ↦ ⟨x, by rw [h]⟩⟩

end Helpers

section B10Setup

/-- Even-number predicate $n = 2 k$ (with $k \le n$) inside an `ExpArith` carrier. -/
def IsEvenM {M : Type*} [ExpArith M] (n : M) : Prop := ∃ k ≤ n, 2 * k = n

/-- Odd-number-at-least-$3$ predicate $n = 2 m + 3$ (with $m \le n$) inside an `ExpArith`
carrier. -/
def IsOddGe3M {M : Type*} [ExpArith M] (n : M) : Prop := ∃ m ≤ n, 2 * m + 3 = n

/-- Least witness below $n - 2$ for a predicate $Q$ in an `ExpArith` carrier. -/
def IsLeastUnder {M : Type*} [ExpArith M] (Q : M → Prop) (n s : M) : Prop :=
  s + 2 ≤ n ∧ Q s ∧ ∀ t < s, ¬ Q t

/-- Equivalence characterization of `IsEvenM`. -/
@[simp, grind =] theorem isEvenM_iff {M : Type*} [ExpArith M] (n : M) :
    IsEvenM n ↔ ∃ k : M, 2 * k = n :=
  ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ by rw [two_mul]; exact le_self_add, hk⟩⟩

/-- Equivalence characterization of `IsOddGe3M`. -/
@[simp, grind =] theorem isOddGe3M_iff {M : Type*} [ExpArith M] (n : M) :
    IsOddGe3M n ↔ ∃ m : M, 2 * m + 3 = n :=
  ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm ▸ le_trans
    (by rw [two_mul]; exact le_self_add) le_self_add, hm⟩⟩

/-- Equivalence characterization of `IsLeastUnder`. -/
@[simp, grind =] theorem isLeastUnder_iff {M : Type*} [ExpArith M] {Q : M → Prop} {n s : M} :
    IsLeastUnder Q n s ↔ s + 2 ≤ n ∧ Q s ∧ ∀ t < s, ¬ Q t := Iff.rfl

/-- Uniqueness of `IsLeastUnder` witnesses. -/
theorem isLeastUnder_unique {M : Type*} [ExpArith M] {Q : M → Prop} {n s₁ s₂ : M}
    (h₁ : IsLeastUnder Q n s₁) (h₂ : IsLeastUnder Q n s₂) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 s₁ hlt)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 s₂ hgt)

/-- In any `ExpArith` carrier, $2 a \ne 2 b + 1$. -/
theorem two_mul_ne_two_mul_add_one {M : Type*} [ExpArith M] (a b : M) : 2 * a ≠ 2 * b + 1 := by
  intro h
  have h12 : (1 : M) < 2 := by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
  have h0 : ExpArith.modM (2 * a) 2 = 0 :=
    (ExpArith.divM_eq_and_modM_eq (q := a) (r := 0) (by simp) ExpArith.two_pos).2
  have h1 : ExpArith.modM (2 * b + 1) 2 = 1 :=
    (ExpArith.divM_eq_and_modM_eq (q := b) (r := 1) rfl h12).2
  rw [h, h1] at h0; exact zero_ne_one h0.symm

/-- In any `ExpArith` model of $\mathsf{I}\Sigma^0_0$, every element is either even or odd. -/
theorem even_or_odd_of_isigma0 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (n : M) :
    IsEvenM n ∨ (∃ k ≤ n, 2 * k + 1 = n) := by
  obtain ⟨q, r, hqr, hr⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := n) ExpArith.two_pos
  rcases ExpArith.eq_zero_or_one_of_lt_two hr with rfl | rfl
  · exact Or.inl ((isEvenM_iff n).mpr ⟨q, by simpa using hqr.symm⟩)
  · exact Or.inr ⟨q, by rw [hqr]; exact le_trans (by rw [two_mul]; exact le_self_add) le_self_add,
      hqr.symm⟩

/-- Rewriting $2 m + 3 = (2 m + 1) + 2$ in an `ExpArith` carrier. -/
theorem two_mul_add_three_eq {M : Type*} [ExpArith M] (m : M) :
    2 * m + 3 = (2 * m + 1) + 2 := by
  have h3 : (3 : M) = 2 + 1 := by norm_num
  rw [h3]; ring

/-- In any `ExpArith` carrier, $2 m + 3 \ne 2 a$. -/
theorem two_mul_add_three_ne_even {M : Type*} [ExpArith M] (m a : M) : 2 * m + 3 ≠ 2 * a := by
  rw [two_mul_add_three_eq, show (2 * m + 1) + 2 = 2 * (m + 1) + 1 by ring]
  exact (two_mul_ne_two_mul_add_one _ _).symm

/-- In any `ExpArith` carrier, $2 m + 3 \ne 1$. -/
theorem two_mul_add_three_ne_one {M : Type*} [ExpArith M] (m : M) : 2 * m + 3 ≠ 1 := fun h ↦ by
  have h1 : (2 * m + 1) + 2 = 1 := by rwa [← two_mul_add_three_eq]
  exact not_lt_of_ge (le_trans le_add_self h1.le)
    (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)

/-- Any odd element of an `ExpArith` carrier is either $1$ or satisfies `IsOddGe3M`. -/
theorem odd_cases_of_isigma0 {M : Type*} [ExpArith M] {n : M} (hodd : ∃ k ≤ n, 2 * k + 1 = n) :
    n = 1 ∨ IsOddGe3M n := by
  obtain ⟨k, _, rfl⟩ := hodd
  rcases eq_or_lt_of_le (zero_le : 0 ≤ k) with rfl | hkpos
  · exact Or.inl (by simp)
  · obtain ⟨m, hm⟩ := exists_add_of_le
      (show (1 : M) ≤ k by simpa using ExpArith.add_one_le_iff.mpr hkpos)
    refine Or.inr ((isOddGe3M_iff _).mpr ⟨m, ?_⟩)
    have h3 : (2 : M) + 1 = 3 := by norm_num
    rw [hm, ← h3]; ring

/-- An element satisfying `IsEvenM` cannot equal $1$. -/
theorem isEvenM_ne_one {M : Type*} [ExpArith M] {n : M} (he : IsEvenM n) (h1 : n = 1) :
    False := by
  obtain ⟨k, hk⟩ := (isEvenM_iff n).mp he
  exact two_mul_ne_two_mul_add_one k 0 (by simpa [h1] using hk)

/-- `IsEvenM` and `IsOddGe3M` are mutually exclusive. -/
theorem isEvenM_not_isOddGe3M {M : Type*} [ExpArith M] {n : M}
    (he : IsEvenM n) (ho : IsOddGe3M n) : False := by
  obtain ⟨k, hk⟩ := (isEvenM_iff n).mp he
  obtain ⟨m, hm⟩ := (isOddGe3M_iff n).mp ho
  exact two_mul_add_three_ne_even m k (hm.trans hk.symm)

/-- An element satisfying `IsOddGe3M` cannot equal $1$. -/
theorem isOddGe3M_ne_one {M : Type*} [ExpArith M] {n : M}
    (ho : IsOddGe3M n) (h1 : n = 1) : False := by
  obtain ⟨m, hm⟩ := (isOddGe3M_iff n).mp ho
  exact two_mul_add_three_ne_one m (hm.trans h1)

private noncomputable def leastW {M : Type*} [ExpArith M] (Q : M → Prop) (n : M) : M := by
  classical exact if h : ∃ s : M, IsLeastUnder Q n s then Classical.choose h else 0

private theorem leastW_spec {M : Type*} [ExpArith M] {Q : M → Prop} {n s : M}
    (hs : IsLeastUnder Q n s) : leastW Q n = s := by
  classical
  have hex : ∃ s' : M, IsLeastUnder Q n s' := ⟨s, hs⟩
  rw [leastW, dite_eq_left hex]
  exact isLeastUnder_unique (Classical.choose_spec hex) hs

private noncomputable def predTwo {M : Type*} [ExpArith M] (n : M) : M := by
  classical exact if h : ∃ z : M, z + 2 = n then Classical.choose h else 0

private theorem predTwo_eq {M : Type*} [ExpArith M] {n z : M} (hz : z + 2 = n) :
    predTwo n = z := by
  classical
  have hex : ∃ z' : M, z' + 2 = n := ⟨z, hz⟩
  rw [predTwo, dite_eq_left hex]
  exact ExpArith.add_right_cancel' ((Classical.choose_spec hex).trans hz.symm)

/-- First $B_{10}$ strip injection $f_0$ induced by a predicate $Q : M \to \mathrm{Prop}$. -/
noncomputable def b10F0 {M : Type*} [ExpArith M] (Q : M → Prop) (n : M) : M := by
  classical exact
  if IsEvenM n then n + 2
  else if n = 1 then 0
  else if ∀ t : M, t + 2 ≤ n → ¬ Q t then predTwo n
  else let s := leastW Q n
    if IsEvenM s then (if s + 3 = n then predTwo n else n)
    else (if s + 2 = n then predTwo n else n)

/-- Second $B_{10}$ strip injection $f_1$ induced by a predicate $Q : M \to \mathrm{Prop}$. -/
noncomputable def b10F1 {M : Type*} [ExpArith M] (Q : M → Prop) (n : M) : M := by
  classical exact
  if IsEvenM n then n
  else if n = 1 then 1
  else if ∀ t : M, t + 2 ≤ n → ¬ Q t then n
  else let s := leastW Q n
    if IsEvenM s then n + 2
    else (if s + 2 = n then n else n + 2)

/-- Every value of `b10F0 Q` satisfies $n \le \mathrm{b10F0}\;Q\;n + 2$. -/
theorem b10F0_le_add_two {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (Q : M → Prop) (n : M) : n ≤ b10F0 Q n + 2 := by
  classical
  rcases even_or_odd_of_isigma0 hI0 n with he | ho
  · dsimp only [b10F0]; rw [ite_eq_left he]; exact le_trans le_self_add le_self_add
  · rcases odd_cases_of_isigma0 ho with rfl | hod
    · have hne : ¬ IsEvenM (1 : M) := fun h ↦ isEvenM_ne_one h rfl
      dsimp only [b10F0]; rw [ite_eq_right hne, ite_eq_left rfl, zero_add]
      rw [← one_add_one_eq_two]; exact le_self_add
    · obtain ⟨m, hm⟩ := (isOddGe3M_iff n).mp hod
      have hne : ¬ IsEvenM n := fun h ↦ isEvenM_not_isOddGe3M h hod
      have hn1 : n ≠ 1 := fun h1 ↦ isOddGe3M_ne_one hod h1
      have hp : predTwo n + 2 = n := by
        rw [predTwo_eq (z := 2 * m + 1) (n := n) (by rw [← hm, two_mul_add_three_eq]),
          ← hm, two_mul_add_three_eq]
      dsimp only [b10F0]; rw [ite_eq_right hne, ite_eq_right hn1]
      by_cases hno : ∀ t : M, t + 2 ≤ n → ¬ Q t
      · rw [ite_eq_left hno]; exact hp.ge
      · rw [ite_eq_right hno]
        by_cases hse : IsEvenM (leastW Q n)
        · rw [ite_eq_left hse]
          by_cases hs3 : leastW Q n + 3 = n
          · rw [ite_eq_left hs3]; exact hp.ge
          · rw [ite_eq_right hs3]; exact le_self_add
        · rw [ite_eq_right hse]
          by_cases hs2 : leastW Q n + 2 = n
          · rw [ite_eq_left hs2]; exact hp.ge
          · rw [ite_eq_right hs2]; exact le_self_add

/-- Every value of `b10F1 Q` satisfies $n \le \mathrm{b10F1}\;Q\;n$. -/
theorem b10F1_le {M : Type*} [ExpArith M] (Q : M → Prop) (n : M) : n ≤ b10F1 Q n := by
  classical
  dsimp only [b10F1]
  by_cases he : IsEvenM n
  · rw [ite_eq_left he]
  · rw [ite_eq_right he]
    by_cases h1 : n = 1
    · rw [ite_eq_left h1]; exact h1.le
    · rw [ite_eq_right h1]
      by_cases hno : ∀ t : M, t + 2 ≤ n → ¬ Q t
      · rw [ite_eq_left hno]
      · rw [ite_eq_right hno]
        by_cases hse : IsEvenM (leastW Q n)
        · rw [ite_eq_left hse]; exact le_self_add
        · rw [ite_eq_right hse]
          by_cases hs2 : leastW Q n + 2 = n
          · rw [ite_eq_left hs2]
          · rw [ite_eq_right hs2]; exact le_self_add

/-- Full relational characterization of `b10F0 Q n = z` under $\mathsf{I}\Sigma^0_0$. -/
theorem b10F0_rel_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {Q : M → Prop}
    (hQ : ∀ n : M, (∃ t : M, t + 2 ≤ n ∧ Q t) → ∃ s : M, IsLeastUnder Q n s) (n z : M) :
    b10F0 Q n = z ↔
      (IsEvenM n ∧ z = n + 2) ∨ (n = 1 ∧ z = 0) ∨
      (IsOddGe3M n ∧ (((∀ t : M, t + 2 ≤ n → ¬ Q t) ∧ z + 2 = n) ∨
        ∃ s : M, IsLeastUnder Q n s ∧
          ((IsEvenM s ∧ ((s + 3 = n ∧ z + 2 = n) ∨ (s + 3 ≠ n ∧ z = n))) ∨
           (¬ IsEvenM s ∧ ((s + 2 = n ∧ z + 2 = n) ∨ (s + 2 ≠ n ∧ z = n)))))) := by
  classical
  rcases even_or_odd_of_isigma0 hI0 n with he | ho
  · constructor
    · intro h; left; refine ⟨he, ?_⟩
      dsimp only [b10F0] at h; rw [ite_eq_left he] at h; exact h.symm
    · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨hod, _⟩)
      · dsimp only [b10F0]; rw [ite_eq_left he]
      · exact (isEvenM_ne_one he h1).elim
      · exact (isEvenM_not_isOddGe3M he hod).elim
  · rcases odd_cases_of_isigma0 ho with rfl | hod
    · have hne : ¬ IsEvenM (1 : M) := fun h ↦ isEvenM_ne_one h rfl
      constructor
      · intro h; right; left; refine ⟨rfl, ?_⟩
        dsimp only [b10F0] at h; rw [ite_eq_right hne, ite_eq_left rfl] at h; exact h.symm
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨hod', _⟩)
        · exact (hne h).elim
        · dsimp only [b10F0]; rw [ite_eq_right hne, ite_eq_left rfl]
        · exact (isOddGe3M_ne_one hod' rfl).elim
    · obtain ⟨m, hm⟩ := (isOddGe3M_iff n).mp hod
      have hp : predTwo n + 2 = n := by
        rw [predTwo_eq (z := 2 * m + 1) (n := n) (by rw [← hm, two_mul_add_three_eq]),
          ← hm, two_mul_add_three_eq]
      have hne : ¬ IsEvenM n := fun h ↦ isEvenM_not_isOddGe3M h hod
      have hn1 : n ≠ 1 := fun h1 ↦ isOddGe3M_ne_one hod h1
      constructor
      · intro hz; right; right; refine ⟨hod, ?_⟩
        dsimp only [b10F0] at hz; rw [ite_eq_right hne, ite_eq_right hn1] at hz
        by_cases hno : ∀ t : M, t + 2 ≤ n → ¬ Q t
        · rw [ite_eq_left hno] at hz; exact Or.inl ⟨hno, hz ▸ hp⟩
        · rw [ite_eq_right hno] at hz
          push Not at hno; obtain ⟨s, hs⟩ := hQ n hno
          rw [leastW_spec hs] at hz
          refine Or.inr ⟨s, hs, ?_⟩
          by_cases hse : IsEvenM s
          · rw [ite_eq_left hse] at hz
            by_cases hs3 : s + 3 = n
            · rw [ite_eq_left hs3] at hz; exact Or.inl ⟨hse, Or.inl ⟨hs3, hz ▸ hp⟩⟩
            · rw [ite_eq_right hs3] at hz; exact Or.inl ⟨hse, Or.inr ⟨hs3, hz.symm⟩⟩
          · rw [ite_eq_right hse] at hz
            by_cases hs2 : s + 2 = n
            · rw [ite_eq_left hs2] at hz; exact Or.inr ⟨hse, Or.inl ⟨hs2, hz ▸ hp⟩⟩
            · rw [ite_eq_right hs2] at hz; exact Or.inr ⟨hse, Or.inr ⟨hs2, hz.symm⟩⟩
      · rintro (⟨h, _⟩ | ⟨h1, _⟩ | ⟨_, hno | ⟨s, hs, hc⟩⟩)
        · exact (hne h).elim
        · exact (hn1 h1).elim
        · dsimp only [b10F0]; rw [ite_eq_right hne, ite_eq_right hn1, ite_eq_left hno.1]
          exact ExpArith.add_right_cancel' (hp.trans hno.2.symm)
        · have hnot : ¬ ∀ t : M, t + 2 ≤ n → ¬ Q t := fun h ↦ h s hs.1 hs.2.1
          dsimp only [b10F0]
          rw [ite_eq_right hne, ite_eq_right hn1, ite_eq_right hnot, leastW_spec hs]
          rcases hc with ⟨hse, ⟨hs3, hz⟩ | ⟨hs3, rfl⟩⟩ | ⟨hso, ⟨hs2, hz⟩ | ⟨hs2, rfl⟩⟩
          · rw [ite_eq_left hse, ite_eq_left hs3]
            exact ExpArith.add_right_cancel' (hp.trans hz.symm)
          · rw [ite_eq_left hse, ite_eq_right hs3]
          · rw [ite_eq_right hso, ite_eq_left hs2]
            exact ExpArith.add_right_cancel' (hp.trans hz.symm)
          · rw [ite_eq_right hso, ite_eq_right hs2]

/-- Full relational characterization of `b10F1 Q n = z` under $\mathsf{I}\Sigma^0_0$. -/
theorem b10F1_rel_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {Q : M → Prop}
    (hQ : ∀ n : M, (∃ t : M, t + 2 ≤ n ∧ Q t) → ∃ s : M, IsLeastUnder Q n s) (n z : M) :
    b10F1 Q n = z ↔
      (IsEvenM n ∧ z = n) ∨ (n = 1 ∧ z = 1) ∨
      (IsOddGe3M n ∧ (((∀ t : M, t + 2 ≤ n → ¬ Q t) ∧ z = n) ∨
        ∃ s : M, IsLeastUnder Q n s ∧
          ((IsEvenM s ∧ z = n + 2) ∨
           (¬ IsEvenM s ∧ ((s + 2 = n ∧ z = n) ∨ (s + 2 ≠ n ∧ z = n + 2)))))) := by
  classical
  rcases even_or_odd_of_isigma0 hI0 n with he | ho
  · constructor
    · intro h; left; refine ⟨he, ?_⟩
      dsimp only [b10F1] at h; rw [ite_eq_left he] at h; exact h.symm
    · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨hod, _⟩)
      · dsimp only [b10F1]; rw [ite_eq_left he]
      · exact (isEvenM_ne_one he h1).elim
      · exact (isEvenM_not_isOddGe3M he hod).elim
  · rcases odd_cases_of_isigma0 ho with rfl | hod
    · have hne : ¬ IsEvenM (1 : M) := fun h ↦ isEvenM_ne_one h rfl
      constructor
      · intro h; right; left; refine ⟨rfl, ?_⟩
        dsimp only [b10F1] at h; rw [ite_eq_right hne, ite_eq_left rfl] at h; exact h.symm
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨hod', _⟩)
        · exact (hne h).elim
        · dsimp only [b10F1]; rw [ite_eq_right hne, ite_eq_left rfl]
        · exact (isOddGe3M_ne_one hod' rfl).elim
    · have hne : ¬ IsEvenM n := fun h ↦ isEvenM_not_isOddGe3M h hod
      have hn1 : n ≠ 1 := fun h1 ↦ isOddGe3M_ne_one hod h1
      constructor
      · intro hz; right; right; refine ⟨hod, ?_⟩
        dsimp only [b10F1] at hz; rw [ite_eq_right hne, ite_eq_right hn1] at hz
        by_cases hno : ∀ t : M, t + 2 ≤ n → ¬ Q t
        · rw [ite_eq_left hno] at hz; exact Or.inl ⟨hno, hz.symm⟩
        · rw [ite_eq_right hno] at hz
          push Not at hno; obtain ⟨s, hs⟩ := hQ n hno
          rw [leastW_spec hs] at hz
          refine Or.inr ⟨s, hs, ?_⟩
          by_cases hse : IsEvenM s
          · rw [ite_eq_left hse] at hz; exact Or.inl ⟨hse, hz.symm⟩
          · rw [ite_eq_right hse] at hz
            by_cases hs2 : s + 2 = n
            · rw [ite_eq_left hs2] at hz; exact Or.inr ⟨hse, Or.inl ⟨hs2, hz.symm⟩⟩
            · rw [ite_eq_right hs2] at hz; exact Or.inr ⟨hse, Or.inr ⟨hs2, hz.symm⟩⟩
      · rintro (⟨h, _⟩ | ⟨h1, _⟩ | ⟨_, hno | ⟨s, hs, hc⟩⟩)
        · exact (hne h).elim
        · exact (hn1 h1).elim
        · dsimp only [b10F1]; rw [ite_eq_right hne, ite_eq_right hn1, ite_eq_left hno.1, hno.2]
        · have hnot : ¬ ∀ t : M, t + 2 ≤ n → ¬ Q t := fun h ↦ h s hs.1 hs.2.1
          dsimp only [b10F1]
          rw [ite_eq_right hne, ite_eq_right hn1, ite_eq_right hnot, leastW_spec hs]
          rcases hc with ⟨hse, rfl⟩ | ⟨hso, ⟨hs2, rfl⟩ | ⟨hs2, rfl⟩⟩
          · rw [ite_eq_left hse]
          · rw [ite_eq_right hso, ite_eq_left hs2]
          · rw [ite_eq_right hso, ite_eq_right hs2]

/-- Injectivity of `b10F0 Q` in any `ExpArith` model of $\mathsf{I}\Sigma^0_0$. -/
theorem b10F0_injective {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {Q : M → Prop}
    (hQ : ∀ n : M, (∃ t : M, t + 2 ≤ n ∧ Q t) → ∃ s : M, IsLeastUnder Q n s) :
    Function.Injective (b10F0 Q) := by
  have hodd_step : ∀ n₀ : M, IsOddGe3M n₀ → b10F0 Q n₀ = n₀ → b10F0 Q (n₀ + 2) = n₀ + 2 := by
    intro n₀ ho hn0
    rcases (b10F0_rel_iff hI0 hQ n₀ n₀).mp hn0 with ⟨he, _⟩ | ⟨h1, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨s, hs, hc⟩⟩
    · exact (isEvenM_not_isOddGe3M he ho).elim
    · exact (isOddGe3M_ne_one ho h1).elim
    · have h02 : n₀ + 0 = n₀ + 2 := by simpa using h2.symm
      exact absurd (ExpArith.add_left_cancel' h02) ExpArith.two_pos.ne
    · obtain ⟨m, hm⟩ := (isOddGe3M_iff n₀).mp ho
      have ho' : IsOddGe3M (n₀ + 2) := (isOddGe3M_iff _).mpr ⟨m + 1, by rw [← hm]; ring⟩
      have hs' : IsLeastUnder Q (n₀ + 2) s := ⟨le_trans hs.1 le_self_add, hs.2⟩
      refine (b10F0_rel_iff hI0 hQ (n₀ + 2) (n₀ + 2)).mpr
        (Or.inr (Or.inr ⟨ho', Or.inr ⟨s, hs', ?_⟩⟩))
      rcases hc with ⟨hse, ⟨_, h2⟩ | ⟨hs3, _⟩⟩ | ⟨hso, ⟨_, h2⟩ | ⟨hs2, _⟩⟩
      · have h02 : n₀ + 0 = n₀ + 2 := by simpa using h2.symm
        exact absurd (ExpArith.add_left_cancel' h02) ExpArith.two_pos.ne
      · refine Or.inl ⟨hse, Or.inr ⟨fun hs3' ↦ ?_, rfl⟩⟩
        obtain ⟨k, rfl⟩ := (isEvenM_iff s).mp hse
        have hk_le : 2 * k ≤ 2 * m + 1 := by
          by_contra hgt
          have h1 : 2 * m + 2 ≤ 2 * k := by
            have h1' := ExpArith.add_one_le_iff.mpr (not_le.mp hgt)
            rwa [add_assoc, one_add_one_eq_two] at h1'
          have hlt : 2 * m + 3 < 2 * k + 2 := by
            rw [two_mul_add_three_eq, show (2 * m + 1) + 2 = (2 * m + 2) + 1 by ring]
            exact add_lt_add_of_le_of_lt h1
              (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)
          exact not_lt_of_ge (hm ▸ hs.1) hlt
        have hk_le2 : 2 * k + 1 ≤ 2 * m + 1 := ExpArith.add_one_le_iff.mpr
          (lt_of_le_of_ne hk_le (two_mul_ne_two_mul_add_one k m))
        have h3lt : 2 * k + 3 < n₀ := lt_of_le_of_ne
          (by rw [← hm, two_mul_add_three_eq, two_mul_add_three_eq]; exact add_le_add hk_le2 le_rfl)
          hs3
        exact not_lt_of_ge le_self_add (hs3'.symm ▸ h3lt)
      · have h02 : n₀ + 0 = n₀ + 2 := by simpa using h2.symm
        exact absurd (ExpArith.add_left_cancel' h02) ExpArith.two_pos.ne
      · exact Or.inr ⟨hso, Or.inr ⟨fun hs2' ↦ ne_of_lt (lt_trans (lt_of_le_of_ne hs.1 hs2)
          (lt_add_of_pos_right n₀ ExpArith.two_pos)) hs2', rfl⟩⟩
  have hodd_prop : ∀ n : M, IsOddGe3M n →
      (b10F0 Q n = n ∨ b10F0 Q n + 2 = n) ∧ ¬ IsEvenM (b10F0 Q n) ∧ b10F0 Q n ≠ 0 := by
    intro n ho
    rcases (b10F0_rel_iff hI0 hQ n (b10F0 Q n)).mp rfl with
      ⟨he, _⟩ | ⟨h1, _⟩ | ⟨_, ⟨_, hz⟩ | ⟨s, _, hc⟩⟩
    · exact (isEvenM_not_isOddGe3M he ho).elim
    · exact (isOddGe3M_ne_one ho h1).elim
    · obtain ⟨m, hm⟩ := (isOddGe3M_iff n).mp ho
      have hz_eq : b10F0 Q n = 2 * m + 1 :=
        ExpArith.add_right_cancel' (hz.trans (by rw [← hm, two_mul_add_three_eq]))
      exact ⟨Or.inr hz, fun he ↦ let ⟨k, hk⟩ := (isEvenM_iff _).mp he
          two_mul_ne_two_mul_add_one k m (hk.trans hz_eq),
        by rw [hz_eq]; exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'⟩
    · obtain ⟨m, hm⟩ := (isOddGe3M_iff n).mp ho
      rcases hc with ⟨_, ⟨_, hz⟩ | ⟨_, heq⟩⟩ | ⟨_, ⟨_, hz⟩ | ⟨_, heq⟩⟩
      · have hz_eq : b10F0 Q n = 2 * m + 1 :=
          ExpArith.add_right_cancel' (hz.trans (by rw [← hm, two_mul_add_three_eq]))
        exact ⟨Or.inr hz, fun he ↦ let ⟨k, hk⟩ := (isEvenM_iff _).mp he
            two_mul_ne_two_mul_add_one k m (hk.trans hz_eq),
          by rw [hz_eq]; exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'⟩
      · refine ⟨Or.inl heq, fun he ↦ isEvenM_not_isOddGe3M he (heq.symm ▸ ho), fun h0 ↦ ?_⟩
        rw [heq] at h0; rw [h0] at hm
        have hpos : (0 : M) < 2 * m + 3 := by
          rw [two_mul_add_three_eq]; exact add_pos_of_nonneg_of_pos zero_le ExpArith.two_pos
        exact hpos.ne' hm
      · have hz_eq : b10F0 Q n = 2 * m + 1 :=
          ExpArith.add_right_cancel' (hz.trans (by rw [← hm, two_mul_add_three_eq]))
        exact ⟨Or.inr hz, fun he ↦ let ⟨k, hk⟩ := (isEvenM_iff _).mp he
            two_mul_ne_two_mul_add_one k m (hk.trans hz_eq),
          by rw [hz_eq]; exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'⟩
      · refine ⟨Or.inl heq, fun he ↦ isEvenM_not_isOddGe3M he (heq.symm ▸ ho), fun h0 ↦ ?_⟩
        rw [heq] at h0; rw [h0] at hm
        have hpos : (0 : M) < 2 * m + 3 := by
          rw [two_mul_add_three_eq]; exact add_pos_of_nonneg_of_pos zero_le ExpArith.two_pos
        exact hpos.ne' hm
  have heven_eq : ∀ n, IsEvenM n → b10F0 Q n = n + 2 := fun n he ↦ by
    rcases (b10F0_rel_iff hI0 hQ n (b10F0 Q n)).mp rfl with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (isEvenM_ne_one he h).elim
    · exact (isEvenM_not_isOddGe3M he h).elim
  have hone_eq : b10F0 Q 1 = 0 := by
    rcases (b10F0_rel_iff hI0 hQ 1 (b10F0 Q 1)).mp rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact (isEvenM_ne_one h rfl).elim
    · exact h
    · exact (isOddGe3M_ne_one h rfl).elim
  intro n₁ n₂ hfn
  rcases even_or_odd_of_isigma0 hI0 n₁ with he1 | ho1' <;>
    rcases even_or_odd_of_isigma0 hI0 n₂ with he2 | ho2'
  · exact ExpArith.add_right_cancel' ((heven_eq n₁ he1).symm.trans (hfn.trans (heven_eq n₂ he2)))
  · rcases odd_cases_of_isigma0 ho2' with rfl | ho2
    · exfalso; rw [heven_eq n₁ he1, hone_eq] at hfn
      exact (add_pos_of_nonneg_of_pos zero_le ExpArith.two_pos).ne' hfn
    · obtain ⟨k₁, hk₁⟩ := (isEvenM_iff n₁).mp he1
      have hze : IsEvenM (b10F0 Q n₁) := (isEvenM_iff _).mpr
        ⟨k₁ + 1, by rw [heven_eq n₁ he1, ← hk₁]; ring⟩
      exact absurd (hfn ▸ hze) (hodd_prop n₂ ho2).2.1
  · rcases odd_cases_of_isigma0 ho1' with rfl | ho1
    · exfalso; rw [hone_eq, heven_eq n₂ he2] at hfn
      exact (add_pos_of_nonneg_of_pos zero_le ExpArith.two_pos).ne hfn
    · obtain ⟨k₂, hk₂⟩ := (isEvenM_iff n₂).mp he2
      have hze : IsEvenM (b10F0 Q n₂) := (isEvenM_iff _).mpr
        ⟨k₂ + 1, by rw [heven_eq n₂ he2, ← hk₂]; ring⟩
      exact absurd (hfn.symm ▸ hze) (hodd_prop n₁ ho1).2.1
  · rcases odd_cases_of_isigma0 ho1' with rfl | ho1 <;>
      rcases odd_cases_of_isigma0 ho2' with rfl | ho2
    · rfl
    · exact absurd (hfn.symm.trans hone_eq) (hodd_prop n₂ ho2).2.2
    · exact absurd (hfn.trans hone_eq) (hodd_prop n₁ ho1).2.2
    · rcases (hodd_prop n₁ ho1).1 with h1 | h1 <;> rcases (hodd_prop n₂ ho2).1 with h2 | h2
      · exact h1.symm.trans (hfn.trans h2)
      · have hn2 : n₂ = n₁ + 2 := by rw [← h2, ← hfn, h1]
        exfalso
        have hs' : b10F0 Q n₂ = n₁ + 2 := hn2 ▸ hodd_step n₁ ho1 h1
        have h12 : n₁ + 2 = n₁ := hs'.symm.trans (hfn.symm.trans h1)
        have h02 : n₁ + 2 = n₁ + 0 := by simp [h12]
        exact ExpArith.two_pos.ne' (ExpArith.add_left_cancel' h02)
      · have hn1 : n₁ = n₂ + 2 := by rw [← h1, hfn, h2]
        exfalso
        have hs' : b10F0 Q n₁ = n₂ + 2 := hn1 ▸ hodd_step n₂ ho2 h2
        have h12 : n₂ + 2 = n₂ := hs'.symm.trans (hfn.trans h2)
        have h02 : n₂ + 2 = n₂ + 0 := by simp [h12]
        exact ExpArith.two_pos.ne' (ExpArith.add_left_cancel' h02)
      · rw [← h1, ← h2, hfn]

/-- Injectivity of `b10F1 Q` in any `ExpArith` model of $\mathsf{I}\Sigma^0_0$. -/
theorem b10F1_injective {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {Q : M → Prop}
    (hQ : ∀ n : M, (∃ t : M, t + 2 ≤ n ∧ Q t) → ∃ s : M, IsLeastUnder Q n s) :
    Function.Injective (b10F1 Q) := by
  have hodd_step : ∀ n₀ : M, IsOddGe3M n₀ → b10F1 Q n₀ = n₀ + 2 →
      b10F1 Q (n₀ + 2) = n₀ + 4 := by
    intro n₀ ho hn0
    rcases (b10F1_rel_iff hI0 hQ n₀ (n₀ + 2)).mp hn0 with
      ⟨he, _⟩ | ⟨h1, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨s, hs, hc⟩⟩
    · exact (isEvenM_not_isOddGe3M he ho).elim
    · exact (isOddGe3M_ne_one ho h1).elim
    · have h02 : n₀ + 0 = n₀ + 2 := by simpa using h2.symm
      exact absurd (ExpArith.add_left_cancel' h02) ExpArith.two_pos.ne
    · obtain ⟨m, hm⟩ := (isOddGe3M_iff n₀).mp ho
      have ho' : IsOddGe3M (n₀ + 2) := (isOddGe3M_iff _).mpr ⟨m + 1, by rw [← hm]; ring⟩
      have hs' : IsLeastUnder Q (n₀ + 2) s := ⟨le_trans hs.1 le_self_add, hs.2⟩
      have h4 : (n₀ + 2) + 2 = n₀ + 4 := by
        have h4' : (2 : M) + 2 = 4 := by norm_num
        rw [add_assoc, h4']
      rw [← h4]
      refine (b10F1_rel_iff hI0 hQ (n₀ + 2) ((n₀ + 2) + 2)).mpr
        (Or.inr (Or.inr ⟨ho', Or.inr ⟨s, hs', ?_⟩⟩))
      rcases hc with ⟨hse, _⟩ | ⟨hso, _⟩
      · exact Or.inl ⟨hse, rfl⟩
      · exact Or.inr ⟨hso, Or.inr ⟨fun hs2 ↦ ne_of_lt (lt_of_le_of_lt hs.1
          (lt_add_of_pos_right n₀ ExpArith.two_pos)) hs2, rfl⟩⟩
  have hodd_prop : ∀ n : M, IsOddGe3M n →
      (b10F1 Q n = n ∨ b10F1 Q n = n + 2) ∧ ¬ IsEvenM (b10F1 Q n) ∧ b10F1 Q n ≠ 1 := by
    intro n ho
    obtain ⟨m, hm⟩ := (isOddGe3M_iff n).mp ho
    have hge3 : ∀ z, (z = n ∨ z = n + 2) → ¬ IsEvenM z ∧ z ≠ 1 := fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact ⟨fun he ↦ isEvenM_not_isOddGe3M he ho, fun h1 ↦ isOddGe3M_ne_one ho h1⟩
      · have ho' : IsOddGe3M (n + 2) := (isOddGe3M_iff _).mpr ⟨m + 1, by rw [← hm]; ring⟩
        exact ⟨fun he ↦ isEvenM_not_isOddGe3M he ho', fun h1 ↦ isOddGe3M_ne_one ho' h1⟩
    have hdisj : b10F1 Q n = n ∨ b10F1 Q n = n + 2 := by
      rcases (b10F1_rel_iff hI0 hQ n (b10F1 Q n)).mp rfl with
        ⟨he, _⟩ | ⟨h1, _⟩ | ⟨_, ⟨_, h⟩ | ⟨_, _, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩⟩
      · exact (isEvenM_not_isOddGe3M he ho).elim
      · exact (isOddGe3M_ne_one ho h1).elim
      all_goals simp [h]
    exact ⟨hdisj, hge3 _ hdisj⟩
  have heven_eq : ∀ n, IsEvenM n → b10F1 Q n = n := fun n he ↦ by
    rcases (b10F1_rel_iff hI0 hQ n (b10F1 Q n)).mp rfl with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (isEvenM_ne_one he h).elim
    · exact (isEvenM_not_isOddGe3M he h).elim
  have hone_eq : b10F1 Q 1 = 1 := by
    rcases (b10F1_rel_iff hI0 hQ 1 (b10F1 Q 1)).mp rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact (isEvenM_ne_one h rfl).elim
    · exact h
    · exact (isOddGe3M_ne_one h rfl).elim
  intro n₁ n₂ hfn
  rcases even_or_odd_of_isigma0 hI0 n₁ with he1 | ho1' <;>
    rcases even_or_odd_of_isigma0 hI0 n₂ with he2 | ho2'
  · rw [← heven_eq n₁ he1, ← heven_eq n₂ he2, hfn]
  · rcases odd_cases_of_isigma0 ho2' with rfl | ho2
    · exact (isEvenM_ne_one he1 ((heven_eq n₁ he1).symm.trans (hfn.trans hone_eq))).elim
    · exact absurd (hfn ▸ (heven_eq n₁ he1).symm ▸ he1) (hodd_prop n₂ ho2).2.1
  · rcases odd_cases_of_isigma0 ho1' with rfl | ho1
    · exact (isEvenM_ne_one he2 ((heven_eq n₂ he2).symm.trans (hfn.symm.trans hone_eq))).elim
    · exact absurd (hfn.symm ▸ (heven_eq n₂ he2).symm ▸ he2) (hodd_prop n₁ ho1).2.1
  · rcases odd_cases_of_isigma0 ho1' with rfl | ho1 <;>
      rcases odd_cases_of_isigma0 ho2' with rfl | ho2
    · rfl
    · exact absurd (hfn.symm.trans hone_eq) (hodd_prop n₂ ho2).2.2
    · exact absurd (hfn.trans hone_eq) (hodd_prop n₁ ho1).2.2
    · rcases (hodd_prop n₁ ho1).1 with h1 | h1 <;> rcases (hodd_prop n₂ ho2).1 with h2 | h2
      · exact h1.symm.trans (hfn.trans h2)
      · have hn1 : n₁ = n₂ + 2 := by rw [← h1, hfn, h2]
        exfalso; have hs := hodd_step n₂ ho2 h2
        rw [← hn1, h1, hn1] at hs
        have h02 : n₂ + 2 = n₂ + 4 := hs
        have h0 : (2 : M) = 4 := ExpArith.add_left_cancel' h02
        have h4 : (2 : M) + 2 = 4 := by norm_num
        have h0' : (2 : M) + 0 = 2 + 2 := calc (2 : M) + 0 = 2 := add_zero 2
          _ = 4 := h0
          _ = 2 + 2 := h4.symm
        exact ExpArith.two_pos.ne (ExpArith.add_left_cancel' h0')
      · have hn2 : n₂ = n₁ + 2 := by rw [← h2, ← hfn, h1]
        exfalso; have hs := hodd_step n₁ ho1 h1
        rw [← hn2, h2, hn2] at hs
        have h02 : n₁ + 2 = n₁ + 4 := hs
        have h0 : (2 : M) = 4 := ExpArith.add_left_cancel' h02
        have h4 : (2 : M) + 2 = 4 := by norm_num
        have h0' : (2 : M) + 0 = 2 + 2 := calc (2 : M) + 0 = 2 := add_zero 2
          _ = 4 := h0
          _ = 2 + 2 := h4.symm
        exact ExpArith.two_pos.ne (ExpArith.add_left_cancel' h0')
      · exact ExpArith.add_right_cancel' (h1.symm.trans (hfn.trans h2))

/-- $\Sigma^0_0$ combined even-odd test predicate for the $B_{10}$ construction. -/
def b10PredF {m k : ℕ} (θ₁ θ₂ : L2Formula (m + 2) k) : L2Formula (m + 2) k :=
  (L2Formula.bdExLe (fv (m + 1)) (.and (.eq (.mul twoT (fv (m + 2))) (fv (m + 1)))
      (θ₁.renameVars (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc)
        (Fin.last m).castSucc.castSucc) (Fin.last (m + 2)))))).or
    (L2Formula.bdExLe (fv (m + 1)) (.and (.eq (.add (.mul twoT (fv (m + 2))) .one) (fv (m + 1)))
      (θ₂.renameVars (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc)
        (Fin.last m).castSucc.castSucc) (Fin.last (m + 2))))))

/-- `b10PredF` is $\Sigma^0_0$ whenever $\theta_1, \theta_2$ are $\Sigma^0_0$. -/
theorem isSigma0_b10PredF {m k : ℕ} {θ₁ θ₂ : L2Formula (m + 2) k}
    (h₁ : θ₁.IsSigma0) (h₂ : θ₂.IsSigma0) : (b10PredF θ₁ θ₂).IsSigma0 :=
  .or (.bdExLe _ (.and (.eq _ _) (h₁.renameVars _)))
    (.bdExLe _ (.and (.eq _ _) (h₂.renameVars _)))

/-- Semantic characterization of `b10PredF`. -/
theorem holds_b10PredF_iff {M : Type*} [ExpArith M] {m k : ℕ}
    (θ₁ θ₂ : L2Formula (m + 2) k) (v : Fin m → M) (S : Fin k → Set M) (x t : M) :
    (b10PredF θ₁ θ₂).Holds (Fin.snoc (Fin.snoc v x) t) S ↔
      (∃ u : M, 2 * u = t ∧ θ₁.Holds (Fin.snoc (Fin.snoc v x) u) S) ∨
      (∃ u : M, 2 * u + 1 = t ∧ θ₂.Holds (Fin.snoc (Fin.snoc v x) u) S) := by
  have hv (u : M) : (Fin.snoc (Fin.snoc (Fin.snoc v x) t) u ∘
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last m).castSucc.castSucc)
        (Fin.last (m + 2))) = Fin.snoc (Fin.snoc v x) u := by
    ext j; cases j using Fin.lastCases with | last => simp | cast j =>
      cases j using Fin.lastCases <;> simp
  simp only [b10PredF, L2Formula.holds_or, L2Formula.holds_bdExLe, L2Formula.holds_and,
    L2Formula.holds_eq, L2Formula.holds_renameVars, L2Term.eval_add, L2Term.eval_mul,
    L2Term.eval_one, eval_twoT, eval_fv, hv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  exact or_congr
    ⟨fun ⟨u, _, hu, h1⟩ ↦ ⟨u, hu, h1⟩,
      fun ⟨u, hu, h1⟩ ↦ ⟨u, hu ▸ by rw [two_mul]; exact le_self_add, hu, h1⟩⟩
    ⟨fun ⟨u, _, hu, h2⟩ ↦ ⟨u, hu, h2⟩,
      fun ⟨u, hu, h2⟩ ↦ ⟨u, hu ▸ le_trans (by rw [two_mul]; exact le_self_add) le_self_add,
        hu, h2⟩⟩

private def predSubst {m k : ℕ} (P : L2Formula (m + 2) k) {d : ℕ} (hd : m ≤ d := by omega)
    (tx tt : L2Term d) : L2Formula d k :=
  P.substVars (Fin.snoc (Fin.snoc (fun i ↦ fv i.1 (Nat.lt_of_lt_of_le i.2 hd)) tx) tt)

private theorem isSigma0_predSubst {m k : ℕ} {P : L2Formula (m + 2) k} (hP : P.IsSigma0)
    {d : ℕ} (hd : m ≤ d) (tx tt : L2Term d) : (predSubst P hd tx tt).IsSigma0 :=
  hP.substVars _

private theorem holds_predSubst_iff {M : Type*} [ExpArith M] {m k : ℕ}
    (P : L2Formula (m + 2) k) {d : ℕ} (hd : m ≤ d) (tx tt : L2Term d)
    (v : Fin m → M) (w : Fin d → M)
    (hw : ∀ i : Fin m, w ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩ = v i)
    (S : Fin k → Set M) :
    (predSubst P hd tx tt).Holds w S ↔
      P.Holds (Fin.snoc (Fin.snoc v (tx.eval w)) (tt.eval w)) S := by
  rw [predSubst, L2Formula.holds_substVars]
  refine P.holds_congr (fun i ↦ ?_) (fun _ ↦ rfl)
  cases i using Fin.lastCases with
  | last => simp
  | cast i => cases i using Fin.lastCases with | last => simp | cast i => simpa [fv] using hw i

private def isEvenF {d k : ℕ} (t : L2Term d) : L2Formula d k :=
  L2Formula.bdExLe t (.eq (.mul twoT (fv d)) t.lift)

private def isOddGe3F {d k : ℕ} (t : L2Term d) : L2Formula d k :=
  L2Formula.bdExLe t (.eq (.add (.mul twoT (fv d)) threeT) t.lift)

private theorem isSigma0_isEvenF {d k : ℕ} (t : L2Term d) : (isEvenF (k := k) t).IsSigma0 :=
  .bdExLe _ (.eq _ _)

private theorem isSigma0_isOddGe3F {d k : ℕ} (t : L2Term d) : (isOddGe3F (k := k) t).IsSigma0 :=
  .bdExLe _ (.eq _ _)

private theorem holds_isEvenF_iff {M : Type*} [ExpArith M] {d k : ℕ} (t : L2Term d)
    (w : Fin d → M) (S : Fin k → Set M) :
    (isEvenF t).Holds w S ↔ IsEvenM (t.eval w) := by
  simp only [isEvenF, L2Formula.holds_bdExLe, L2Formula.holds_eq, L2Term.eval_mul, eval_twoT,
    eval_fv, L2Term.eval_lift, snoc_mk_last, IsEvenM]

private theorem holds_isOddGe3F_iff {M : Type*} [ExpArith M] {d k : ℕ} (t : L2Term d)
    (w : Fin d → M) (S : Fin k → Set M) :
    (isOddGe3F t).Holds w S ↔ IsOddGe3M (t.eval w) := by
  simp only [isOddGe3F, L2Formula.holds_bdExLe, L2Formula.holds_eq, L2Term.eval_add,
    L2Term.eval_mul, eval_twoT, eval_threeT, eval_fv, L2Term.eval_lift, snoc_mk_last, IsOddGe3M]

/-- $\Sigma^0_0$ graph formula for `b10F0` in variables `(v, x, n, z)`. -/
def b10F0RelF {m k : ℕ} (P : L2Formula (m + 2) k) : L2Formula (m + 3) k :=
  let tx : L2Term (m + 3) := fv m; let tn : L2Term (m + 3) := fv (m + 1)
  let tz : L2Term (m + 3) := fv (m + 2)
  let noZero : L2Formula (m + 3) k := L2Formula.bdAllLe tn
    (.imp (L2Formula.le (.add (fv (m + 3)) twoT) tn.lift)
      (.not (predSubst P (by omega) tx.lift (fv (m + 3)))))
  let isLeast : L2Formula (m + 4) k :=
    (L2Formula.le (.add (fv (m + 3)) twoT) tn.lift).and
      ((predSubst P (by omega) tx.lift (fv (m + 3))).and
        (L2Formula.bdAllLt (fv (m + 3)) (.not (predSubst P (by omega) tx.lift.lift (fv (m + 4))))))
  let oddCases : L2Formula (m + 3) k :=
    (L2Formula.and noZero (.eq (.add tz twoT) tn)).or
      (L2Formula.bdExLe tn (L2Formula.and isLeast
        ((L2Formula.and (isEvenF (fv (m + 3)))
            ((L2Formula.and (.eq (.add (fv (m + 3)) threeT) tn.lift)
                (.eq (.add tz.lift twoT) tn.lift)).or
             (.and (.not (.eq (.add (fv (m + 3)) threeT) tn.lift)) (.eq tz.lift tn.lift)))).or
         (.and (.not (isEvenF (fv (m + 3))))
            ((L2Formula.and (.eq (.add (fv (m + 3)) twoT) tn.lift)
                (.eq (.add tz.lift twoT) tn.lift)).or
             (.and (.not (.eq (.add (fv (m + 3)) twoT) tn.lift)) (.eq tz.lift tn.lift)))))))
  (L2Formula.and (isEvenF tn) (.eq tz (.add tn twoT))).or
    ((L2Formula.and (.eq tn .one) (.eq tz .zero)).or (.and (isOddGe3F tn) oddCases))

/-- $\Sigma^0_0$ graph formula for `b10F1` in variables `(v, x, n, z)`. -/
def b10F1RelF {m k : ℕ} (P : L2Formula (m + 2) k) : L2Formula (m + 3) k :=
  let tx : L2Term (m + 3) := fv m; let tn : L2Term (m + 3) := fv (m + 1)
  let tz : L2Term (m + 3) := fv (m + 2)
  let noZero : L2Formula (m + 3) k := L2Formula.bdAllLe tn
    (.imp (L2Formula.le (.add (fv (m + 3)) twoT) tn.lift)
      (.not (predSubst P (by omega) tx.lift (fv (m + 3)))))
  let isLeast : L2Formula (m + 4) k :=
    (L2Formula.le (.add (fv (m + 3)) twoT) tn.lift).and
      ((predSubst P (by omega) tx.lift (fv (m + 3))).and
        (L2Formula.bdAllLt (fv (m + 3)) (.not (predSubst P (by omega) tx.lift.lift (fv (m + 4))))))
  let oddCases : L2Formula (m + 3) k :=
    (L2Formula.and noZero (.eq tz tn)).or
      (L2Formula.bdExLe tn (L2Formula.and isLeast
        ((L2Formula.and (isEvenF (fv (m + 3))) (.eq tz.lift (.add tn.lift twoT))).or
         (.and (.not (isEvenF (fv (m + 3))))
            ((L2Formula.and (.eq (.add (fv (m + 3)) twoT) tn.lift) (.eq tz.lift tn.lift)).or
             (.and (.not (.eq (.add (fv (m + 3)) twoT) tn.lift))
                (.eq tz.lift (.add tn.lift twoT))))))))
  (L2Formula.and (isEvenF tn) (.eq tz tn)).or
    ((L2Formula.and (.eq tn .one) (.eq tz .one)).or (.and (isOddGe3F tn) oddCases))

/-- `b10F0RelF P` is $\Sigma^0_0$ whenever `P` is $\Sigma^0_0$. -/
theorem isSigma0_b10F0RelF {m k : ℕ} {P : L2Formula (m + 2) k} (hP : P.IsSigma0) :
    (b10F0RelF P).IsSigma0 :=
  .or (.and (isSigma0_isEvenF _) (.eq _ _))
    (.or (.and (.eq _ _) (.eq _ _)) (.and (isSigma0_isOddGe3F _)
      (.or (.and (.bdAllLe _ (.imp (.le _ _) (.not (isSigma0_predSubst hP _ _ _)))) (.eq _ _))
        (.bdExLe _ (.and (.and (.le _ _) (.and (isSigma0_predSubst hP _ _ _)
            (.bdAllLt _ (.not (isSigma0_predSubst hP _ _ _)))))
          (.or (.and (isSigma0_isEvenF _) (.or (.and (.eq _ _) (.eq _ _))
              (.and (.not (.eq _ _)) (.eq _ _))))
            (.and (.not (isSigma0_isEvenF _)) (.or (.and (.eq _ _) (.eq _ _))
              (.and (.not (.eq _ _)) (.eq _ _))))))))))

/-- `b10F1RelF P` is $\Sigma^0_0$ whenever `P` is $\Sigma^0_0$. -/
theorem isSigma0_b10F1RelF {m k : ℕ} {P : L2Formula (m + 2) k} (hP : P.IsSigma0) :
    (b10F1RelF P).IsSigma0 :=
  .or (.and (isSigma0_isEvenF _) (.eq _ _))
    (.or (.and (.eq _ _) (.eq _ _)) (.and (isSigma0_isOddGe3F _)
      (.or (.and (.bdAllLe _ (.imp (.le _ _) (.not (isSigma0_predSubst hP _ _ _)))) (.eq _ _))
        (.bdExLe _ (.and (.and (.le _ _) (.and (isSigma0_predSubst hP _ _ _)
            (.bdAllLt _ (.not (isSigma0_predSubst hP _ _ _)))))
          (.or (.and (isSigma0_isEvenF _) (.eq _ _))
            (.and (.not (isSigma0_isEvenF _)) (.or (.and (.eq _ _) (.eq _ _))
              (.and (.not (.eq _ _)) (.eq _ _))))))))))

/-- Semantic characterization of `b10F0RelF P` matching `b10F0`. -/
theorem holds_b10F0RelF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (P : L2Formula (m + 2) k)
    (v : Fin m → M) (S : Fin k → Set M)
    (hQ : ∀ x n : M, (∃ t : M, t + 2 ≤ n ∧ P.Holds (Fin.snoc (Fin.snoc v x) t) S) →
      ∃ s : M, IsLeastUnder (fun t ↦ P.Holds (Fin.snoc (Fin.snoc v x) t) S) n s)
    (x n z : M) :
    (b10F0RelF P).Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) n) z) S ↔
      b10F0 (fun t ↦ P.Holds (Fin.snoc (Fin.snoc v x) t) S) n = z := by
  rw [b10F0_rel_iff hI0 (hQ x) n z]
  have hw4 (t : M) : ∀ i : Fin m, (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v x) n) z) t)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m 4)⟩ = v i := fun i ↦ by
    have hi := i.2
    rw [snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)), snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)),
      snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)), snoc_mk_lt _ _ hi]
  have hw5 (s t : M) : ∀ i : Fin m, (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
        (Fin.snoc (α := fun _ ↦ M) v x) n) z) s) t)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m 5)⟩ = v i := fun i ↦ by
    have hi := i.2
    rw [snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)), snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)),
      snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)), snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)),
      snoc_mk_lt _ _ hi]
  simp only [b10F0RelF, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_eq,
    L2Formula.holds_not, L2Formula.holds_le, L2Formula.holds_bdAllLe, L2Formula.holds_bdExLe,
    L2Formula.holds_bdAllLt, L2Formula.holds_imp, holds_isEvenF_iff, holds_isOddGe3F_iff,
    L2Term.eval_add, L2Term.eval_one, L2Term.eval_zero, L2Term.eval_lift, eval_twoT, eval_threeT,
    eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  simp only [holds_predSubst_iff P (Nat.le_add_right m 4) _ _ v _ (hw4 _) S,
    holds_predSubst_iff P (Nat.le_add_right m 5) _ _ v _ (hw5 _ _) S, eval_fv, L2Term.eval_lift]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun _ ↦ or_congr ?_ ?_))
  · exact and_congr_left fun _ ↦ ⟨fun h t ht ↦ h t (le_trans le_self_add ht) ht,
      fun h t _ ht ↦ h t ht⟩
  · refine exists_congr fun s ↦
      ⟨fun ⟨_, ⟨h1, h2, h3⟩, hc⟩ ↦ ⟨isLeastUnder_iff.mpr ⟨h1, h2, h3⟩, hc⟩,
       fun ⟨hs', hc⟩ ↦ let ⟨h1, h2, h3⟩ := isLeastUnder_iff.mp hs'
        ⟨le_trans le_self_add h1, ⟨h1, h2, h3⟩, hc⟩⟩

/-- Semantic characterization of `b10F1RelF P` matching `b10F1`. -/
theorem holds_b10F1RelF_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (P : L2Formula (m + 2) k)
    (v : Fin m → M) (S : Fin k → Set M)
    (hQ : ∀ x n : M, (∃ t : M, t + 2 ≤ n ∧ P.Holds (Fin.snoc (Fin.snoc v x) t) S) →
      ∃ s : M, IsLeastUnder (fun t ↦ P.Holds (Fin.snoc (Fin.snoc v x) t) S) n s)
    (x n z : M) :
    (b10F1RelF P).Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) n) z) S ↔
      b10F1 (fun t ↦ P.Holds (Fin.snoc (Fin.snoc v x) t) S) n = z := by
  rw [b10F1_rel_iff hI0 (hQ x) n z]
  have hw4 (t : M) : ∀ i : Fin m, (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) v x) n) z) t)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m 4)⟩ = v i := fun i ↦ by
    have hi := i.2
    rw [snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)), snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)),
      snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)), snoc_mk_lt _ _ hi]
  have hw5 (s t : M) : ∀ i : Fin m, (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
        (Fin.snoc (α := fun _ ↦ M) v x) n) z) s) t)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m 5)⟩ = v i := fun i ↦ by
    have hi := i.2
    rw [snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)), snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)),
      snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)), snoc_mk_lt _ _ (Nat.lt_trans hi (by omega)),
      snoc_mk_lt _ _ hi]
  simp only [b10F1RelF, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_eq,
    L2Formula.holds_not, L2Formula.holds_le, L2Formula.holds_bdAllLe, L2Formula.holds_bdExLe,
    L2Formula.holds_bdAllLt, L2Formula.holds_imp, holds_isEvenF_iff, holds_isOddGe3F_iff,
    L2Term.eval_add, L2Term.eval_one, L2Term.eval_lift, eval_twoT, eval_fv]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  simp only [holds_predSubst_iff P (Nat.le_add_right m 4) _ _ v _ (hw4 _) S,
    holds_predSubst_iff P (Nat.le_add_right m 5) _ _ v _ (hw5 _ _) S, eval_fv, L2Term.eval_lift]
  simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun _ ↦ or_congr ?_ ?_))
  · exact and_congr_left fun _ ↦ ⟨fun h t ht ↦ h t (le_trans le_self_add ht) ht,
      fun h t _ ht ↦ h t ht⟩
  · refine exists_congr fun s ↦
      ⟨fun ⟨_, ⟨h1, h2, h3⟩, hc⟩ ↦ ⟨isLeastUnder_iff.mpr ⟨h1, h2, h3⟩, hc⟩,
       fun ⟨hs', hc⟩ ↦ let ⟨h1, h2, h3⟩ := isLeastUnder_iff.mp hs'
        ⟨le_trans le_self_add h1, ⟨h1, h2, h3⟩, hc⟩⟩

/-- Even-witness branch forcing for the $B_{10}$ strip construction: if $2 k$ is the least
witness of $Q$, then any coded Banach bijection $h$ satisfies
$h(\langle x, 1 \rangle) = \langle x, 0 \rangle$. -/
theorem b10_even_case {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {Q : M → Prop}
    (hQ : ∀ n : M, (∃ t : M, t + 2 ≤ n ∧ Q t) → ∃ s : M, IsLeastUnder Q n s)
    {f₀ f₁ h : M → M} {x k : M} (hs : Q (2 * k)) (hmin : ∀ t < 2 * k, ¬ Q t)
    (hf₀ : ∀ p, ExpArith.mUnpair1 p = x →
      f₀ p = ExpArith.mPair x (b10F0 Q (ExpArith.mUnpair2 p)))
    (hf₁_fst : ∀ p, ExpArith.mUnpair1 (f₁ p) = ExpArith.mUnpair1 p)
    (hf₁ : ∀ p, ExpArith.mUnpair1 p = x →
      f₁ p = ExpArith.mPair x (b10F1 Q (ExpArith.mUnpair2 p)))
    (hh_inj : Function.Injective h) (hh_prop : ∀ m n : M, h m = n → f₀ m = n ∨ f₁ n = m)
    {Gh : Set M} (hGh : Gh = {p : M | ∃ a : M, p = ExpArith.mPair a (h a)}) (hGh_mem : Gh ∈ 𝒮) :
    h (ExpArith.mPair x 1) = ExpArith.mPair x 0 := by
  have hlt_2k : ∀ {i n : M}, i ≤ k → n + 2 = 2 * i + 3 → ∀ t : M, t + 2 ≤ n → t < 2 * k := by
    intro i n hik hn t htn
    have ht1 : t + 2 ≤ 2 * k + 1 := by
      have hni : n = 2 * i + 1 := ExpArith.add_right_cancel' (hn.trans (two_mul_add_three_eq i))
      calc t + 2 ≤ n := htn
        _ = 2 * i + 1 := hni
        _ ≤ 2 * k + 1 := add_le_add (mul_le_mul_of_nonneg_left hik zero_le) le_rfl
    by_contra hge
    have h1 : 2 * k + 2 ≤ t + 2 := add_le_add (not_lt.mp hge) le_rfl
    have hlt12 : 2 * k + 1 < 2 * k + 2 := by
      rw [← one_add_one_eq_two]; exact add_lt_add_of_le_of_lt le_rfl (ExpArith.lt_add_one 1)
    exact not_lt_of_ge (le_trans h1 ht1) hlt12
  have hnot_r1 : ∀ b, f₁ b ≠ ExpArith.mPair x (2 * k + 3) := fun b hb ↦ by
    have hbx : ExpArith.mUnpair1 b = x := by
      have h1 := congrArg ExpArith.mUnpair1 hb
      rwa [hf₁_fst b, ExpArith.mUnpair1_mPair hI0] at h1
    rw [hf₁ b hbx] at hb
    obtain ⟨_, hfb⟩ := ExpArith.mPair_injective hI0 hb
    set n := ExpArith.mUnpair2 b
    have h2k3 : IsOddGe3M (2 * k + 3) := (isOddGe3M_iff _).mpr ⟨k, rfl⟩
    rcases even_or_odd_of_isigma0 hI0 n with he | ho
    · have hfn : b10F1 Q n = n := by
        rcases (b10F1_rel_iff hI0 hQ n (b10F1 Q n)).mp rfl with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (isEvenM_ne_one he h).elim
        · exact (isEvenM_not_isOddGe3M he h).elim
      exact isEvenM_not_isOddGe3M he ((hfn.symm.trans hfb) ▸ h2k3)
    · rcases odd_cases_of_isigma0 ho with h1 | hod
      · have hfn : b10F1 Q n = 1 := by
          rcases (b10F1_rel_iff hI0 hQ n (b10F1 Q n)).mp rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact (isEvenM_ne_one h h1).elim
          · exact h
          · exact (isOddGe3M_ne_one h h1).elim
        exact two_mul_add_three_ne_one k (hfb.symm.trans hfn)
      · rcases (b10F1_rel_iff hI0 hQ n (b10F1 Q n)).mp rfl with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨hno, hz⟩ | ⟨s, hs', hc⟩⟩
        · exact (isEvenM_not_isOddGe3M h hod).elim
        · exact (isOddGe3M_ne_one hod h).elim
        · rw [← hz, hfb] at hno
          exact hno (2 * k) (by rw [two_mul_add_three_eq]; exact add_le_add le_self_add le_rfl) hs
        · have hdisj : b10F1 Q n = n ∨ b10F1 Q n = n + 2 := by
            rcases hc with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> simp [h]
          rcases hdisj with heq | heq
          · rw [heq] at hfb
            have hs_eq : s = 2 * k := isLeastUnder_unique hs'
              ⟨by rw [hfb, two_mul_add_three_eq]; exact add_le_add le_self_add le_rfl, hs, hmin⟩
            rcases hc with ⟨_, h⟩ | ⟨hso, ⟨_, _⟩ | ⟨hs2, _⟩⟩
            · have hn2 : n = n + 2 := heq.symm.trans h
              have h02 : n + 0 = n + 2 := by rw [add_zero]; exact hn2
              exact ExpArith.two_pos.ne (ExpArith.add_left_cancel' h02)
            · exact hso (hs_eq ▸ (isEvenM_iff _).mpr ⟨k, rfl⟩)
            · exact hso (hs_eq ▸ (isEvenM_iff _).mpr ⟨k, rfl⟩)
          · rw [heq] at hfb
            exact hmin s (hlt_2k le_rfl hfb s hs'.1) hs'.2.1
  have hbase_step : h (ExpArith.mPair x (2 * k + 3)) = ExpArith.mPair x (2 * k + 1) := by
    have hf0_eq : f₀ (ExpArith.mPair x (2 * k + 3)) = ExpArith.mPair x (2 * k + 1) := by
      rw [hf₀ _ (ExpArith.mUnpair1_mPair hI0 _ _), ExpArith.mUnpair2_mPair hI0]
      congr 1
      refine (b10F0_rel_iff hI0 hQ (2 * k + 3) (2 * k + 1)).mpr (Or.inr (Or.inr
        ⟨(isOddGe3M_iff _).mpr ⟨k, rfl⟩, Or.inr ⟨2 * k,
          ⟨by rw [two_mul_add_three_eq]; exact add_le_add le_self_add le_rfl, hs, hmin⟩,
          Or.inl ⟨(isEvenM_iff _).mpr ⟨k, rfl⟩,
            Or.inl ⟨rfl, (two_mul_add_three_eq k).symm⟩⟩⟩⟩))
    rcases hh_prop (ExpArith.mPair x (2 * k + 3)) (h (ExpArith.mPair x (2 * k + 3))) rfl with
      h0 | h1
    · exact h0.symm.trans hf0_eq
    · exact (hnot_r1 _ h1).elim
  let indF : L2Formula 3 1 := .imp (.le (fv 2) (fv 1))
    (L2Formula.bdExLe (fv 1) (.and (.eq (.add (fv 3) (fv 2)) (fv 1))
      (L2Formula.bdExLe (mPairBoundT (fv 0) (.add (.mul twoT (fv 3)) threeT))
        (.and (ExpArith.mPairEqFormula (fv 0) (.add (.mul twoT (fv 3)) threeT) (fv 4))
          (L2Formula.bdExLe (mPairBoundT (fv 0) (.add (.mul twoT (fv 3)) .one))
            (.and (ExpArith.mPairEqFormula (fv 0) (.add (.mul twoT (fv 3)) .one) (fv 5))
              (ExpArith.mPairMemFormula 0 (fv 4) (fv 5))))))))
  have hindF : indF.IsSigma0 := .imp (.le _ _) (.bdExLe _ (.and (.eq _ _) (.bdExLe _
    (.and (ExpArith.isSigma0_mPairEqFormula _ _ _) (.bdExLe _ (.and
      (ExpArith.isSigma0_mPairEqFormula _ _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _)))))))
  let v0 : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 x) k
  have hev : ∀ d : M, indF.Holds (Fin.snoc v0 d) ![Gh] ↔
      (d ≤ k → ∃ i ≤ k, i + d = k ∧
        h (ExpArith.mPair x (2 * i + 3)) = ExpArith.mPair x (2 * i + 1)) := fun d ↦ by
    simp only [indF, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLe,
      L2Formula.holds_and, L2Formula.holds_eq, ExpArith.holds_mPairEqFormula_iff hI0,
      ExpArith.holds_mPairMemFormula_iff hI0, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one,
      eval_twoT, eval_threeT, eval_fv, v0, Matrix.cons_val_zero, hGh, mPair_graph_iff hI0]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    refine imp_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦
        ⟨fun ⟨_, _, hp1, _, _, hp2, hh⟩ ↦ by rw [← hp1, ← hp2] at hh; exact hh, fun hh ↦ ?_⟩
    have hbd1 : ExpArith.mPair x (2 * i + 3) ≤
        (mPairBoundT (fv 0) (.add (.mul twoT (fv 3)) threeT)).eval
          (Fin.snoc (Fin.snoc v0 d) i) := by
      have hm := mPair_le_mPairBoundT hI0 (fv 0) (.add (.mul twoT (fv 3)) threeT)
        (Fin.snoc (Fin.snoc v0 d) i)
      simp only [L2Term.eval_add, L2Term.eval_mul, eval_fv, eval_twoT, eval_threeT, v0] at hm
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last] at hm
      exact hm
    have hbd2 : ExpArith.mPair x (2 * i + 1) ≤
        (mPairBoundT (fv 0) (.add (.mul twoT (fv 3)) .one)).eval
          (Fin.snoc (Fin.snoc (Fin.snoc v0 d) i) (ExpArith.mPair x (2 * i + 3))) := by
      have hm := mPair_le_mPairBoundT hI0 (fv 0) (.add (.mul twoT (fv 3)) .one)
        (Fin.snoc (Fin.snoc (Fin.snoc v0 d) i) (ExpArith.mPair x (2 * i + 3)))
      simp only [L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, eval_fv, eval_twoT, v0] at hm
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last] at hm
      exact hm
    exact ⟨ExpArith.mPair x (2 * i + 3), hbd1, rfl, ExpArith.mPair x (2 * i + 1), hbd2, rfl, hh⟩
  have hstep : ∀ d : M, indF.Holds (Fin.snoc v0 d) ![Gh] →
      indF.Holds (Fin.snoc v0 (d + 1)) ![Gh] := fun d hd ↦ (hev (d + 1)).mpr fun hd1 ↦ by
    obtain ⟨i, hik, hid, hhi⟩ := (hev d).mp hd (le_trans (le_of_lt (ExpArith.lt_add_one d)) hd1)
    have hipos : 0 < i := by
      by_contra hle; obtain rfl : i = 0 := le_antisymm (not_lt.mp hle) zero_le
      rw [zero_add] at hid; exact not_lt_of_ge (hid ▸ hd1) (ExpArith.lt_add_one d)
    obtain ⟨i', hi'⟩ := exists_add_of_le
      (show (1 : M) ≤ i by simpa using ExpArith.add_one_le_iff.mpr hipos)
    have hi'eq : i = i' + 1 := by rw [hi', add_comm]
    have hi'k : i' ≤ k := le_trans (hi'eq ▸ le_of_lt (ExpArith.lt_add_one i')) hik
    have h2i1 : 2 * i + 1 = 2 * i' + 3 := by rw [hi'eq, two_mul_add_three_eq]; ring
    have hno : ∀ t : M, t + 2 ≤ 2 * i' + 3 → ¬ Q t := fun t ht ↦
      hmin t (hlt_2k hik (by rw [← h2i1, two_mul_add_three_eq]) t ht)
    have hne : h (ExpArith.mPair x (2 * i + 1)) ≠ ExpArith.mPair x (2 * i + 1) := fun heq ↦ by
      have hinj := hh_inj (heq.trans hhi.symm)
      have h2eq := (ExpArith.mPair_injective hI0 hinj).2
      rw [two_mul_add_three_eq] at h2eq
      have h02 : 2 * i + 1 + 0 = 2 * i + 1 + 2 := by simpa using h2eq.symm
      exact ExpArith.two_pos.ne (ExpArith.add_left_cancel' h02)
    have hnot_f1 : f₁ (h (ExpArith.mPair x (2 * i + 1))) ≠ ExpArith.mPair x (2 * i + 1) := by
      intro hf1_eq
      have hx' : ExpArith.mUnpair1 (h (ExpArith.mPair x (2 * i + 1))) = x := by
        have h1 := congrArg ExpArith.mUnpair1 hf1_eq
        rwa [hf₁_fst, ExpArith.mUnpair1_mPair hI0] at h1
      rw [hf₁ _ hx'] at hf1_eq
      obtain ⟨_, hn'⟩ := ExpArith.mPair_injective hI0 hf1_eq
      set n' := ExpArith.mUnpair2 (h (ExpArith.mPair x (2 * i + 1)))
      have heq_f1 : b10F1 Q n' = 2 * i' + 3 := hn'.trans h2i1
      have hfn' : b10F1 Q n' = n' := by
        rcases even_or_odd_of_isigma0 hI0 n' with he | ho
        · rcases (b10F1_rel_iff hI0 hQ n' (b10F1 Q n')).mp rfl with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact (isEvenM_ne_one he h).elim
          · exact (isEvenM_not_isOddGe3M he h).elim
        · rcases odd_cases_of_isigma0 ho with h1 | hod
          · exfalso
            have hfn1 : b10F1 Q n' = 1 := by
              rcases (b10F1_rel_iff hI0 hQ n' (b10F1 Q n')).mp rfl with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
              · exact (isEvenM_ne_one h h1).elim
              · exact h
              · exact (isOddGe3M_ne_one h h1).elim
            exact two_mul_add_three_ne_one i' (heq_f1.symm.trans hfn1)
          · rcases (b10F1_rel_iff hI0 hQ n' (b10F1 Q n')).mp rfl with
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨_, h⟩ | ⟨s, hs', hc⟩⟩
            · exact (isEvenM_not_isOddGe3M h hod).elim
            · exact (isOddGe3M_ne_one hod h).elim
            · exact h
            · exfalso
              have hle_n : n' ≤ 2 * i' + 3 := heq_f1 ▸ b10F1_le Q n'
              exact hno s (le_trans hs'.1 hle_n) hs'.2.1
      have hn'eq : n' = 2 * i + 1 := hfn'.symm.trans hn'
      have hmp : h (ExpArith.mPair x (2 * i + 1)) = ExpArith.mPair x (2 * i + 1) := by
        rw [← ExpArith.mPair_mUnpair hI0 (h (ExpArith.mPair x (2 * i + 1))), hx',
          show ExpArith.mUnpair2 (h (ExpArith.mPair x (2 * i + 1))) = 2 * i + 1 from hn'eq]
      exact hne hmp
    refine ⟨i', hi'k, by rw [← hid, hi'eq]; ring, ?_⟩
    rcases hh_prop (ExpArith.mPair x (2 * i + 1)) (h (ExpArith.mPair x (2 * i + 1))) rfl with
      h0 | h1
    · rw [← h2i1]; rw [← h0, hf₀ _ (ExpArith.mUnpair1_mPair hI0 _ _), ExpArith.mUnpair2_mPair hI0]
      congr 1
      rw [h2i1]
      refine (b10F0_rel_iff hI0 hQ (2 * i' + 3) (2 * i' + 1)).mpr (Or.inr (Or.inr
        ⟨(isOddGe3M_iff _).mpr ⟨i', rfl⟩, Or.inl ⟨hno, (two_mul_add_three_eq i').symm⟩⟩))
    · exact (hnot_f1 h1).elim
  have h3_1 : h (ExpArith.mPair x 3) = ExpArith.mPair x 1 := by
    obtain ⟨i, _, hik, hhi⟩ := (hev k).mp (hI0 indF hindF v0 ![Gh]
      (fun j ↦ by fin_cases j; exact hGh_mem) ((hev 0).mpr fun _ ↦ ⟨k, le_rfl, add_zero k,
        hbase_step⟩) hstep k) le_rfl
    obtain rfl : i = 0 := ExpArith.add_right_cancel' (hik.trans (zero_add k).symm)
    simpa using hhi
  have hne1 : h (ExpArith.mPair x 1) ≠ ExpArith.mPair x 1 := fun heq ↦ by
    have hinj := hh_inj (heq.trans h3_1.symm)
    have h13 : (1 : M) = 3 := (ExpArith.mPair_injective hI0 hinj).2
    exact two_mul_add_three_ne_one 0 (by simpa using h13.symm)
  have hnot_f1_1 : f₁ (h (ExpArith.mPair x 1)) ≠ ExpArith.mPair x 1 := by
    intro hf1_eq
    have hx' : ExpArith.mUnpair1 (h (ExpArith.mPair x 1)) = x := by
      have h1 := congrArg ExpArith.mUnpair1 hf1_eq
      rwa [hf₁_fst, ExpArith.mUnpair1_mPair hI0] at h1
    rw [hf₁ _ hx'] at hf1_eq
    obtain ⟨_, hn'⟩ := ExpArith.mPair_injective hI0 hf1_eq
    set n' := ExpArith.mUnpair2 (h (ExpArith.mPair x 1))
    have hn'1 : n' = 1 := by
      rcases even_or_odd_of_isigma0 hI0 n' with he | ho
      · have hfn' : b10F1 Q n' = n' := by
          rcases (b10F1_rel_iff hI0 hQ n' (b10F1 Q n')).mp rfl with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact (isEvenM_ne_one he h).elim
          · exact (isEvenM_not_isOddGe3M he h).elim
        exact (isEvenM_ne_one he (hfn'.symm.trans hn')).elim
      · rcases odd_cases_of_isigma0 ho with hn1 | hod
        · exact hn1
        · exfalso
          have hdisj : b10F1 Q n' = n' ∨ b10F1 Q n' = n' + 2 := by
            rcases (b10F1_rel_iff hI0 hQ n' (b10F1 Q n')).mp rfl with
              ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, ⟨_, h⟩ | ⟨_, _, ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩⟩
            · exact (isEvenM_not_isOddGe3M h hod).elim
            · exact (isOddGe3M_ne_one hod h).elim
            all_goals simp [h]
          obtain ⟨m, hm⟩ := (isOddGe3M_iff n').mp hod
          rcases hdisj with heq | heq
          · exact two_mul_add_three_ne_one m (hm.trans (heq.symm.trans hn'))
          · rw [heq] at hn'
            have h0 : 2 * (m + 1) + 3 = n' + 2 := by rw [← hm]; ring
            exact two_mul_add_three_ne_one (m + 1) (h0.trans hn')
    exact hne1 (by rw [← ExpArith.mPair_mUnpair hI0 (h (ExpArith.mPair x 1)), hx',
      show ExpArith.mUnpair2 (h (ExpArith.mPair x 1)) = 1 from hn'1])
  rcases hh_prop (ExpArith.mPair x 1) (h (ExpArith.mPair x 1)) rfl with h0 | h1
  · rw [← h0, hf₀ _ (ExpArith.mUnpair1_mPair hI0 _ _), ExpArith.mUnpair2_mPair hI0]
    congr 1
    rcases (b10F0_rel_iff hI0 hQ 1 (b10F0 Q 1)).mp rfl with ⟨h, _⟩ | ⟨_, hz⟩ | ⟨h, _⟩
    · exact (isEvenM_ne_one h rfl).elim
    · exact hz
    · exact (isOddGe3M_ne_one h rfl).elim
  · exact (hnot_f1_1 h1).elim

end B10Setup

end Papers.arxiv_2303_05355
