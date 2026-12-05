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
public import Papers.arxiv_2308_16553.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Skolem Sequences and Odd Uniform-Multiplicity Lists

This module formalizes in Lean with standard axioms the first part of Section 4 of Meszka, Pasotti,
and Pellegrini, *The seating couple problem in even case* (`arXiv:2308.16553`):

- Skolem sequences of order $n$ (`IsSkolemSequence`), their correspondence with perfect matchings
  of $K_{2n}$ realizing $\{1, 2, \dots, n\}$ in both circular and linear edge length, the order-$5$
  example on $K_{10}$, and Skolem's necessary and sufficient condition $n \equiv 0, 1 \pmod 4$.
- Realization of antitone multiplicity lists $L = \{i^{a_i} : i \in [1, t]\}$ satisfying
  $a_{4k+2} = a_{4k+3} = a_{4k+4}$ via concatenation of Skolem matchings, together with the
  explicit $K_{56}$ example for $\{1^5, 2^4, 3^4, 4^4, 5^4, 6^2, 7^2, 8^2, 9\}$.
- Necessary and sufficient condition $t \mid n$ for uniform odd-length lists
  $\{1^t, 3^t, \dots, (2n/t - 1)^t\}$ on $K_{2n}$ ($t \ge 2$), with the $K_{32}$ example.

The remaining Section 4 results (uniform even-length lists, consecutive uniform lists, and
near-uniform odd/even pairs with an antipodal edge) live in
`Papers.«arxiv-2308.16553».UniformMultiplicityEven`.

## Main declarations

- `Papers.«arxiv-2308.16553».IsSkolemSequence`,
  `Papers.«arxiv-2308.16553».exists_isSkolemSequence_iff`
- `Papers.«arxiv-2308.16553».skolemSeqFive`, `Papers.«arxiv-2308.16553».skolemMatchingK10`,
  `Papers.«arxiv-2308.16553».skolemMatching`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_of_isSkolemSequence`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_icc_iff`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_icc_and_eq_linear_iff`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_of_antitone_count`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_multiplicityList_of_antitone`,
  `Papers.«arxiv-2308.16553».skolemBlockExampleK56_spec`
- `Papers.«arxiv-2308.16553».oddUniformList`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_oddUniformList_iff`,
  `Papers.«arxiv-2308.16553».oddUniformExampleK32_spec`

## Source correspondence

- Section 4 Skolem definitions and order-$5$ example (`main.tex` lines 905–917):
  `IsSkolemSequence`, `skolemSeqFive`, `isSkolemSequence_skolemSeqFive`, `skolemMatchingK10`,
  `skolemMatchingK10_spec`, `exists_isPerfectMatching_of_isSkolemSequence`,
  `exists_isSkolemSequence_iff`.
- Proposition 4.1 (`\label{prop:Skolem}`, `main.tex` lines 920–930):
  `exists_isPerfectMatching_icc_iff`, `exists_isPerfectMatching_icc_and_eq_linear_iff`.
- Corollary 4.2 and Example 4.3 (`main.tex` lines 932–946):
  `exists_isPerfectMatching_of_antitone_count`,
  `exists_isPerfectMatching_multiplicityList_of_antitone`, `skolemBlockExampleK56`,
  `skolemBlockExampleK56_spec`.
- Proposition 4.4 (`\label{prop:odd}`) and Example 4.5 (`\label{ex:odd}`, `main.tex`
  lines 951–969): `oddUniformList`, `exists_isPerfectMatching_oddUniformList_iff`,
  `exists_isPerfectMatching_oddUniformList_and_eq_linear_iff`, `oddUniformExampleK32`,
  `oddUniformExampleK32_spec`.

-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 0. Shared Interval Parity and Multiset Helpers -/

private theorem filter_even_Icc_eq_map (m : ℕ) :
    (Finset.Icc 1 m).filter Even =
      (Finset.Icc 1 (m / 2)).map
        ⟨(2 * ·), fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h⟩ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map]
  refine ⟨fun ⟨⟨hx1, hxm⟩, k, hk⟩ ↦ ⟨k, ⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · change 2 * k = x
    omega
  · rintro ⟨k, ⟨hk1, hkm⟩, hkx⟩
    have hkx' : 2 * k = x := hkx
    exact ⟨⟨by omega, by omega⟩, k, by omega⟩

private theorem filter_odd_Icc_eq_map (u : ℕ) :
    (Finset.Icc 1 u).filter Odd =
      (Finset.range ((u + 1) / 2)).map
        ⟨(2 * · + 1), fun a b h ↦ by have hab : 2 * a + 1 = 2 * b + 1 := h; omega⟩ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hxu⟩, k, hk⟩ ↦ ⟨k, by omega, ?_⟩, ?_⟩
  · change 2 * k + 1 = x
    omega
  · rintro ⟨k, hk, hkx⟩
    have hkx' : 2 * k + 1 = x := hkx
    exact ⟨⟨by omega, by omega⟩, k, by omega⟩

private theorem card_filter_even_Icc_val (m : ℕ) :
    (((Finset.Icc 1 m).val).filter Even).card = m / 2 := by
  have hval : ((Finset.Icc 1 m).val).filter Even = ((Finset.Icc 1 m).filter Even).val := rfl
  rw [hval, filter_even_Icc_eq_map, Finset.card_val, Finset.card_map, Nat.card_Icc]
  omega

private theorem even_half_iff_mod_four (m : ℕ) :
    Even (m / 2) ↔ m % 4 = 0 ∨ m % 4 = 1 := by
  rw [Nat.even_iff]
  omega

private theorem univ_fin_map_succ_eq_Icc (n : ℕ) :
    (Finset.univ : Finset (Fin n)).val.map (fun d : Fin n ↦ d.val + 1) =
      (Finset.Icc 1 n).val := by
  have hset : (Finset.univ : Finset (Fin n)).map ⟨fun d : Fin n ↦ d.val + 1,
      fun d₁ d₂ h ↦ Fin.ext (by have hd : d₁.val + 1 = d₂.val + 1 := h; omega)⟩ =
        Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ⟨⟨x - 1, by omega⟩, ?_⟩⟩
    · have hd' : d.val + 1 = x := hd
      have := d.isLt
      omega
    · change (x - 1) + 1 = x
      omega
  rw [← hset, Finset.map_val]
  rfl

/-! ### 1. Skolem Sequences, Skolem's Theorem, and Distinct Consecutive Lengths -/

/-- A Skolem sequence of order $n$ is a sequence $s : \mathrm{Fin}(2n) \to \mathbb{N}$ in which
every integer $k \in [1, n]$ occurs at two indices $i < j$, and any two occurrences $s_i = s_j = k$
with $i < j$ satisfy $j - i = k$. -/
def IsSkolemSequence (n : ℕ) (s : Fin (2 * n) → ℕ) : Prop :=
  (∀ k ∈ Finset.Icc 1 n, ∃ i j : Fin (2 * n), i < j ∧ s i = k ∧ s j = k) ∧
    (∀ (i j : Fin (2 * n)) (k : ℕ),
      k ∈ Finset.Icc 1 n → s i = k → s j = k → i < j → j.val - i.val = k)

/-- Unfolding lemma for `IsSkolemSequence`. -/
theorem isSkolemSequence_def (n : ℕ) (s : Fin (2 * n) → ℕ) :
    IsSkolemSequence n s =
      ((∀ k ∈ Finset.Icc 1 n, ∃ i j : Fin (2 * n), i < j ∧ s i = k ∧ s j = k) ∧
        (∀ (i j : Fin (2 * n)) (k : ℕ),
          k ∈ Finset.Icc 1 n → s i = k → s j = k → i < j → j.val - i.val = k)) := by
  rfl

/-- Equivalence characterization for `IsSkolemSequence`. -/
@[simp, grind =]
theorem isSkolemSequence_iff {n : ℕ} {s : Fin (2 * n) → ℕ} :
    IsSkolemSequence n s ↔
      (∀ k ∈ Finset.Icc 1 n, ∃ i j : Fin (2 * n), i < j ∧ s i = k ∧ s j = k) ∧
        (∀ (i j : Fin (2 * n)) (k : ℕ),
          k ∈ Finset.Icc 1 n → s i = k → s j = k → i < j → j.val - i.val = k) := by
  rfl

/-- The Skolem sequence $S(5) = (1, 1, 3, 4, 5, 3, 2, 4, 2, 5)$ of order $5$. -/
def skolemSeqFive : Fin 10 → ℕ :=
  ![1, 1, 3, 4, 5, 3, 2, 4, 2, 5]

/-- Unfolding lemma for `skolemSeqFive`. -/
theorem skolemSeqFive_def : skolemSeqFive = ![1, 1, 3, 4, 5, 3, 2, 4, 2, 5] := by rfl

/-- `skolemSeqFive` is a Skolem sequence of order $5$. -/
theorem isSkolemSequence_skolemSeqFive : IsSkolemSequence 5 skolemSeqFive := by
  rw [isSkolemSequence_iff]
  decide

/-- The perfect matching $\{\{0, 1\}, \{6, 8\}, \{2, 5\}, \{3, 7\}, \{4, 9\}\}$ of $K_{10}$
associated with $S(5)$. -/
def skolemMatchingK10 : (SimpleGraph.completeGraph (Fin 10)).Subgraph :=
  subgraphOfDisjointPairs (![0, 6, 2, 3, 4] : Fin 5 → Fin 10) ![1, 8, 5, 7, 9] (by decide)

/-- Unfolding lemma for `skolemMatchingK10`. -/
theorem skolemMatchingK10_def :
    skolemMatchingK10 =
      subgraphOfDisjointPairs (![0, 6, 2, 3, 4] : Fin 5 → Fin 10) ![1, 8, 5, 7, 9] (by decide) := by
  rfl

/-- `skolemMatchingK10` is a perfect matching of $K_{10}$ with edge set
$\{\{0, 1\}, \{6, 8\}, \{2, 5\}, \{3, 7\}, \{4, 9\}\}$ and both circular and linear edge-length
multisets equal to $\{1, 2, 3, 4, 5\}$. -/
theorem skolemMatchingK10_spec :
    skolemMatchingK10.IsPerfectMatching ∧
      skolemMatchingK10.edgeSet = {s(0, 1), s(6, 8), s(2, 5), s(3, 7), s(4, 9)} ∧
      edgeLengths skolemMatchingK10 = (Finset.Icc 1 5).val ∧
      edgeLinearLengths skolemMatchingK10 = (Finset.Icc 1 5).val := by
  have hpm : skolemMatchingK10.IsPerfectMatching :=
    isPerfectMatching_subgraphOfDisjointPairs (n := 5) _ _ _ rfl
  have hedge : skolemMatchingK10.edgeSet = {s(0, 1), s(6, 8), s(2, 5), s(3, 7), s(4, 9)} := by
    ext e
    simp only [skolemMatchingK10, edgeSet_subgraphOfDisjointPairs, Set.mem_range,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [eq_comm]
  have hlin : edgeLinearLengths skolemMatchingK10 = (Finset.Icc 1 5).val := by
    rw [skolemMatchingK10, edgeLinearLengths_subgraphOfDisjointPairs]
    simp_rw [linearDist_def]
    decide
  have hcirc : edgeLengths skolemMatchingK10 = (Finset.Icc 1 5).val := by
    rw [← hlin]
    apply edgeLengths_eq_edgeLinearLengths_of_forall_le
    rw [hlin]
    decide
  exact ⟨hpm, hedge, hcirc, hlin⟩

/-- Every Skolem sequence of order $n$ induces a perfect matching $F$ of $K_{2n}$ whose circular
and linear edge-length multisets both equal $\{1, 2, \dots, n\}$. -/
theorem exists_isPerfectMatching_of_isSkolemSequence {n : ℕ} {s : Fin (2 * n) → ℕ}
    (hs : IsSkolemSequence n s) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = (Finset.Icc 1 n).val ∧
        edgeLinearLengths F = (Finset.Icc 1 n).val := by
  classical
  have hex : ∀ d : Fin n, ∃ p : Fin (2 * n) × Fin (2 * n),
      p.1 < p.2 ∧ s p.1 = d.val + 1 ∧ s p.2 = d.val + 1 := fun d ↦ by
    rcases hs.1 (d.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := d.isLt; omega⟩) with
      ⟨i, j, hij, hsi, hsj⟩
    exact ⟨(i, j), hij, hsi, hsj⟩
  let u : Fin n → Fin (2 * n) := fun d ↦ (Classical.choose (hex d)).1
  let w : Fin n → Fin (2 * n) := fun d ↦ (Classical.choose (hex d)).2
  have hspec : ∀ d : Fin n, u d < w d ∧ s (u d) = d.val + 1 ∧ s (w d) = d.val + 1 :=
    fun d ↦ Classical.choose_spec (hex d)
  have hinj : Function.Injective (Sum.elim u w) := by
    rintro (d₁ | d₁) (d₂ | d₂) h
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.1.symm.trans ((congrArg s h).trans (hspec d₂).2.1)
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.1.symm.trans ((congrArg s h).trans (hspec d₂).2.2)
      have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((ne_of_lt (hspec d₁).1) h)
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.2.symm.trans ((congrArg s h).trans (hspec d₂).2.1)
      have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((ne_of_lt (hspec d₁).1) h.symm)
    · have hs_eq : d₁.val + 1 = d₂.val + 1 :=
        (hspec d₁).2.2.symm.trans ((congrArg s h).trans (hspec d₂).2.2)
      exact congrArg Sum.inr (Fin.ext (by omega))
  let F := subgraphOfDisjointPairs u w hinj
  have hpm : F.IsPerfectMatching :=
    isPerfectMatching_subgraphOfDisjointPairs u w hinj (Fintype.card_fin n)
  have hlin : edgeLinearLengths F = (Finset.Icc 1 n).val := by
    rw [edgeLinearLengths_subgraphOfDisjointPairs]
    have hdist : ∀ d : Fin n, linearDist (u d) (w d) = d.val + 1 := fun d ↦ by
      rw [linearDist_eq_sub_of_le (hspec d).1.le]
      exact hs.2 (u d) (w d) (d.val + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by have := d.isLt; omega⟩)
        (hspec d).2.1 (hspec d).2.2 (hspec d).1
    rw [Multiset.map_congr rfl fun d _ ↦ hdist d]
    exact univ_fin_map_succ_eq_Icc n
  have hcirc : edgeLengths F = (Finset.Icc 1 n).val := by
    rw [← hlin]
    apply edgeLengths_eq_edgeLinearLengths_of_forall_le
    intro d hd
    rw [hlin, Finset.mem_val, Finset.mem_Icc] at hd
    omega
  exact ⟨F, hpm, hcirc, hlin⟩

private noncomputable def skolemSeqOfPairs {n : ℕ} (a b : Fin n → Fin (2 * n))
    (hsurj : Function.Surjective (Sum.elim a b)) : Fin (2 * n) → ℕ :=
  have hinj : Function.Injective (Sum.elim a b) :=
    injective_sumElim_of_surjective (Fintype.card_fin n) hsurj
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := Equiv.ofBijective (Sum.elim a b) ⟨hinj, hsurj⟩
  fun r ↦ match e.symm r with
    | .inl d => d.val + 1
    | .inr d => d.val + 1

private theorem isSkolemSequence_skolemSeqOfPairs {n : ℕ} (a b : Fin n → Fin (2 * n))
    (hdiff : ∀ d : Fin n, (b d).val = (a d).val + (d.val + 1))
    (hsurj : Function.Surjective (Sum.elim a b)) :
    IsSkolemSequence n (skolemSeqOfPairs a b hsurj) := by
  have hinj : Function.Injective (Sum.elim a b) :=
    injective_sumElim_of_surjective (Fintype.card_fin n) hsurj
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := Equiv.ofBijective (Sum.elim a b) ⟨hinj, hsurj⟩
  have hs_eval : ∀ x : Fin n ⊕ Fin n,
      skolemSeqOfPairs a b hsurj (e x) =
        Sum.elim (fun d : Fin n ↦ d.val + 1) (fun d : Fin n ↦ d.val + 1) x := by
    intro x
    simp only [skolemSeqOfPairs]
    have hsymm : (Equiv.ofBijective (Sum.elim a b) ⟨hinj, hsurj⟩).symm (e x) = x :=
      e.symm_apply_apply x
    rw [hsymm]
    cases x <;> rfl
  refine ⟨fun k hk ↦ ?_, fun i j k _ hsi hsj hij ↦ ?_⟩
  · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    let d : Fin n := ⟨k - 1, by omega⟩
    have hlt : a d < b d := Fin.lt_def.mpr (by rw [hdiff d]; omega)
    refine ⟨a d, b d, hlt, ?_, ?_⟩
    · have h := hs_eval (.inl d)
      change skolemSeqOfPairs a b hsurj (a d) = d.val + 1 at h
      rw [h]
      dsimp [d]
      omega
    · have h := hs_eval (.inr d)
      change skolemSeqOfPairs a b hsurj (b d) = d.val + 1 at h
      rw [h]
      dsimp [d]
      omega
  · obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    rw [hs_eval x] at hsi
    rw [hs_eval y] at hsj
    rcases x with d₁ | d₁ <;> rcases y with d₂ | d₂ <;> dsimp at hsi hsj
    · have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((lt_irrefl _) hij)
    · have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      change (b d₁).val - (a d₁).val = k
      rw [hdiff d₁]
      omega
    · have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      have hab : (b d₁).val < (a d₁).val := hij
      rw [hdiff d₁] at hab
      omega
    · have hd : d₁ = d₂ := Fin.ext (by omega)
      subst hd
      exact False.elim ((lt_irrefl _) hij)

private def skolemLeft4mVal (m k : ℕ) : ℕ :=
  if k % 2 = 0 then 2 * m - k / 2
  else if k = 1 then 7 * m - 1
  else if k = 4 * m - 1 then 2 * m
  else if k = 2 * m - 1 then 4 * m + 1
  else if 2 * m + 1 ≤ k then 4 * m + 2 + (4 * m - 3 - k) / 2
  else 5 * m + 1 + (2 * m - 3 - k) / 2

private theorem skolemRight4mVal_lt {m : ℕ} (hm : 1 ≤ m) (d : Fin (4 * m)) :
    skolemLeft4mVal m (d.val + 1) + (d.val + 1) < 2 * (4 * m) := by
  have hd := d.isLt
  simp only [skolemLeft4mVal]
  split_ifs <;> omega

private def skolemLeft4m {m : ℕ} (hm : 1 ≤ m) (d : Fin (4 * m)) : Fin (2 * (4 * m)) :=
  ⟨skolemLeft4mVal m (d.val + 1), by have := skolemRight4mVal_lt hm d; omega⟩

private def skolemRight4m {m : ℕ} (hm : 1 ≤ m) (d : Fin (4 * m)) : Fin (2 * (4 * m)) :=
  ⟨skolemLeft4mVal m (d.val + 1) + (d.val + 1), skolemRight4mVal_lt hm d⟩

private theorem surjective_skolem4m {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (Sum.elim (skolemLeft4m hm) (skolemRight4m hm)) := by
  intro z
  have hz := z.isLt
  have mkLeft : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m → skolemLeft4mVal m k = z.val →
      ∃ x, Sum.elim (skolemLeft4m hm) (skolemRight4m hm) x = z := fun k hk1 hkn heq ↦
    ⟨.inl ⟨k - 1, by omega⟩, Fin.ext (by
      change skolemLeft4mVal m (k - 1 + 1) = z.val
      rwa [Nat.sub_add_cancel hk1])⟩
  have mkRight : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m → skolemLeft4mVal m k + k = z.val →
      ∃ x, Sum.elim (skolemLeft4m hm) (skolemRight4m hm) x = z := fun k hk1 hkn heq ↦
    ⟨.inr ⟨k - 1, by omega⟩, Fin.ext (by
      change skolemLeft4mVal m (k - 1 + 1) + (k - 1 + 1) = z.val
      rwa [Nat.sub_add_cancel hk1])⟩
  by_cases h1 : z.val < 2 * m
  · exact mkLeft (2 * (2 * m - z.val)) (by omega) (by omega) (by simp [skolemLeft4mVal]; omega)
  · by_cases h2 : z.val = 2 * m
    · exact mkLeft (4 * m - 1) (by omega) (by omega)
        (by simp [skolemLeft4mVal]; split_ifs <;> omega)
    · by_cases h3 : z.val ≤ 4 * m
      · exact mkRight (2 * (z.val - 2 * m)) (by omega) (by omega) (by simp [skolemLeft4mVal]; omega)
      · by_cases h4 : z.val = 7 * m - 1
        · exact mkLeft 1 (by omega) (by omega) (by simp [skolemLeft4mVal]; omega)
        · by_cases h5 : z.val = 7 * m
          · exact mkRight 1 (by omega) (by omega) (by simp [skolemLeft4mVal]; omega)
          · by_cases h6 : z.val = 6 * m - 1
            · exact mkRight (4 * m - 1) (by omega) (by omega)
                (by simp [skolemLeft4mVal]; split_ifs <;> omega)
            · have hm2 : 2 ≤ m := by omega
              by_cases h7 : z.val = 4 * m + 1
              · exact mkLeft (2 * m - 1) (by omega) (by omega)
                  (by simp [skolemLeft4mVal]; split_ifs <;> omega)
              · by_cases h8 : z.val = 6 * m
                · exact mkRight (2 * m - 1) (by omega) (by omega)
                    (by simp [skolemLeft4mVal]; split_ifs <;> omega)
                · by_cases h9 : z.val ≤ 5 * m
                  · exact mkLeft (4 * m - 3 - 2 * (z.val - (4 * m + 2))) (by omega) (by omega)
                      (by simp [skolemLeft4mVal]; split_ifs <;> omega)
                  · by_cases h10 : z.val ≤ 6 * m - 2
                    · exact mkLeft (2 * m - 3 - 2 * (z.val - (5 * m + 1))) (by omega) (by omega)
                        (by simp [skolemLeft4mVal]; split_ifs <;> omega)
                    · by_cases h11 : z.val ≤ 7 * m - 2
                      · exact mkRight (2 * m - 3 - 2 * (7 * m - 2 - z.val)) (by omega) (by omega)
                          (by simp [skolemLeft4mVal]; split_ifs <;> omega)
                      · exact mkRight (4 * m - 3 - 2 * (8 * m - 1 - z.val)) (by omega) (by omega)
                          (by simp [skolemLeft4mVal]; split_ifs <;> omega)

private def skolemLeft4m1Val (m k : ℕ) : ℕ :=
  if k % 2 = 0 then 2 * m - k / 2
  else if k = 1 then 7 * m
  else if k = 4 * m + 1 then 2 * m
  else if k = 2 * m - 1 then 4 * m + 1
  else if 2 * m + 1 ≤ k then 4 * m + 2 + (4 * m - 1 - k) / 2
  else 5 * m + 2 + (2 * m - 3 - k) / 2

private theorem skolemRight4m1Val_lt {m : ℕ} (hm : 2 ≤ m) (d : Fin (4 * m + 1)) :
    skolemLeft4m1Val m (d.val + 1) + (d.val + 1) < 2 * (4 * m + 1) := by
  have hd := d.isLt
  simp only [skolemLeft4m1Val]
  split_ifs <;> omega

private def skolemLeft4m1 {m : ℕ} (hm : 2 ≤ m) (d : Fin (4 * m + 1)) : Fin (2 * (4 * m + 1)) :=
  ⟨skolemLeft4m1Val m (d.val + 1), by have := skolemRight4m1Val_lt hm d; omega⟩

private def skolemRight4m1 {m : ℕ} (hm : 2 ≤ m) (d : Fin (4 * m + 1)) : Fin (2 * (4 * m + 1)) :=
  ⟨skolemLeft4m1Val m (d.val + 1) + (d.val + 1), skolemRight4m1Val_lt hm d⟩

private theorem surjective_skolem4m1 {m : ℕ} (hm : 2 ≤ m) :
    Function.Surjective (Sum.elim (skolemLeft4m1 hm) (skolemRight4m1 hm)) := by
  intro z
  have hz := z.isLt
  have mkLeft : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m + 1 → skolemLeft4m1Val m k = z.val →
      ∃ x, Sum.elim (skolemLeft4m1 hm) (skolemRight4m1 hm) x = z := fun k hk1 hkn heq ↦
    ⟨.inl ⟨k - 1, by omega⟩, Fin.ext (by
      change skolemLeft4m1Val m (k - 1 + 1) = z.val
      rwa [Nat.sub_add_cancel hk1])⟩
  have mkRight : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m + 1 → skolemLeft4m1Val m k + k = z.val →
      ∃ x, Sum.elim (skolemLeft4m1 hm) (skolemRight4m1 hm) x = z := fun k hk1 hkn heq ↦
    ⟨.inr ⟨k - 1, by omega⟩, Fin.ext (by
      change skolemLeft4m1Val m (k - 1 + 1) + (k - 1 + 1) = z.val
      rwa [Nat.sub_add_cancel hk1])⟩
  by_cases h1 : z.val < 2 * m
  · exact mkLeft (2 * (2 * m - z.val)) (by omega) (by omega) (by simp [skolemLeft4m1Val]; omega)
  · by_cases h2 : z.val = 2 * m
    · exact mkLeft (4 * m + 1) (by omega) (by omega)
        (by simp [skolemLeft4m1Val]; split_ifs <;> omega)
    · by_cases h3 : z.val ≤ 4 * m
      · exact mkRight (2 * (z.val - 2 * m)) (by omega) (by omega)
          (by simp [skolemLeft4m1Val]; omega)
      · by_cases h4 : z.val = 4 * m + 1
        · exact mkLeft (2 * m - 1) (by omega) (by omega)
            (by simp [skolemLeft4m1Val]; split_ifs <;> omega)
        · by_cases h5 : z.val ≤ 5 * m + 1
          · exact mkLeft (4 * m - 1 - 2 * (z.val - (4 * m + 2))) (by omega) (by omega)
              (by simp [skolemLeft4m1Val]; split_ifs <;> omega)
          · by_cases h6 : z.val ≤ 6 * m - 1
            · exact mkLeft (2 * m - 3 - 2 * (z.val - (5 * m + 2))) (by omega) (by omega)
                (by simp [skolemLeft4m1Val]; split_ifs <;> omega)
            · by_cases h7 : z.val = 6 * m
              · exact mkRight (2 * m - 1) (by omega) (by omega)
                  (by simp [skolemLeft4m1Val]; split_ifs <;> omega)
              · by_cases h8 : z.val = 6 * m + 1
                · exact mkRight (4 * m + 1) (by omega) (by omega)
                    (by simp [skolemLeft4m1Val]; split_ifs <;> omega)
                · by_cases h9 : z.val ≤ 7 * m - 1
                  · exact mkRight (2 * m - 3 - 2 * (7 * m - 1 - z.val)) (by omega) (by omega)
                      (by simp [skolemLeft4m1Val]; split_ifs <;> omega)
                  · by_cases h10 : z.val = 7 * m
                    · exact mkLeft 1 (by omega) (by omega)
                        (by simp [skolemLeft4m1Val, h10])
                    · by_cases h11 : z.val = 7 * m + 1
                      · exact mkRight 1 (by omega) (by omega)
                          (by simp [skolemLeft4m1Val, h11])
                      · exact mkRight (4 * m - 1 - 2 * (8 * m + 1 - z.val)) (by omega) (by omega)
                          (by simp [skolemLeft4m1Val]; split_ifs <;> omega)

private theorem exists_skolemPairs_of_mod_four (n : ℕ) (hn : n % 4 = 0 ∨ n % 4 = 1) :
    ∃ a b : Fin n → Fin (2 * n),
      (∀ d : Fin n, (b d).val = (a d).val + (d.val + 1)) ∧
        Function.Surjective (Sum.elim a b) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨Fin.elim0, Fin.elim0, fun d ↦ d.elim0, fun z ↦ z.elim0⟩
  · by_cases hn1 : n = 1
    · subst hn1
      refine ⟨![0], ![1], fun d ↦ ?_, ?_⟩
      · fin_cases d; rfl
      · intro z; fin_cases z
        · exact ⟨.inl 0, rfl⟩
        · exact ⟨.inr 0, rfl⟩
    · by_cases hn5 : n = 5
      · subst hn5
        refine ⟨![0, 6, 2, 3, 4], ![1, 8, 5, 7, 9], ?_, ?_⟩
        · decide
        · decide
      · rcases hn with h0 | h1
        · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
          have hm1 : 1 ≤ m := by omega
          exact ⟨skolemLeft4m hm1, skolemRight4m hm1, fun _ ↦ rfl, surjective_skolem4m hm1⟩
        · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 1 := ⟨n / 4, by omega⟩
          have hm2 : 2 ≤ m := by omega
          exact ⟨skolemLeft4m1 hm2, skolemRight4m1 hm2, fun _ ↦ rfl, surjective_skolem4m1 hm2⟩

/-- Explicit perfect matching of $K_{2n}$ realizing $\{1, 2, \dots, n\}$ in both circular and
linear edge length whenever $n \equiv 0, 1 \pmod 4$. -/
noncomputable def skolemMatching (n : ℕ) (hn : n % 4 = 0 ∨ n % 4 = 1) :
    (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph :=
  let h := exists_skolemPairs_of_mod_four n hn
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  have hsurj : Function.Surjective (Sum.elim a b) :=
    (Classical.choose_spec (Classical.choose_spec h)).2
  subgraphOfDisjointPairs a b (injective_sumElim_of_surjective (Fintype.card_fin n) hsurj)

/-- `skolemMatching n hn` is a perfect matching of $K_{2n}$. -/
theorem isPerfectMatching_skolemMatching (n : ℕ) (hn : n % 4 = 0 ∨ n % 4 = 1) :
    (skolemMatching n hn).IsPerfectMatching := by
  simp only [skolemMatching]
  exact isPerfectMatching_subgraphOfDisjointPairs _ _ _ (Fintype.card_fin n)

/-- Linear edge-length multiset of `skolemMatching n hn` is $\{1, 2, \dots, n\}$. -/
@[simp, grind =]
theorem edgeLinearLengths_skolemMatching (n : ℕ) (hn : n % 4 = 0 ∨ n % 4 = 1) :
    edgeLinearLengths (skolemMatching n hn) = (Finset.Icc 1 n).val := by
  let h := exists_skolemPairs_of_mod_four n hn
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  change edgeLinearLengths (subgraphOfDisjointPairs a b _) = _
  rw [edgeLinearLengths_subgraphOfDisjointPairs]
  have hdist : ∀ d : Fin n, linearDist (a d) (b d) = d.val + 1 := fun d ↦ by
    have hbd : (b d).val = (a d).val + (d.val + 1) := hspec.1 d
    have hle : (a d).val ≤ (b d).val := by rw [hbd]; omega
    rw [linearDist_eq_sub_of_le hle, hbd]
    omega
  rw [Multiset.map_congr rfl fun d _ ↦ hdist d]
  exact univ_fin_map_succ_eq_Icc n

/-- Circular edge-length multiset of `skolemMatching n hn` is $\{1, 2, \dots, n\}$. -/
@[simp, grind =]
theorem edgeLengths_skolemMatching (n : ℕ) (hn : n % 4 = 0 ∨ n % 4 = 1) :
    edgeLengths (skolemMatching n hn) = (Finset.Icc 1 n).val := by
  rw [← edgeLinearLengths_skolemMatching n hn]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  intro d hd
  rw [edgeLinearLengths_skolemMatching, Finset.mem_val, Finset.mem_Icc] at hd
  omega

/-- Skolem's theorem: there exists a Skolem sequence of order $n$ if and only if
$n \equiv 0 \pmod 4$ or $n \equiv 1 \pmod 4$. -/
theorem exists_isSkolemSequence_iff (n : ℕ) :
    (∃ s : Fin (2 * n) → ℕ, IsSkolemSequence n s) ↔ (n % 4 = 0 ∨ n % 4 = 1) := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hn ↦ ?_⟩
  · rcases exists_isPerfectMatching_of_isSkolemSequence hs with ⟨F, hF, hL, _⟩
    have hev := even_card_filter_even_of_isPerfectMatching hF hL
    rwa [card_filter_even_Icc_val, even_half_iff_mod_four] at hev
  · rcases exists_skolemPairs_of_mod_four n hn with ⟨a, b, hdiff, hsurj⟩
    exact ⟨skolemSeqOfPairs a b hsurj, isSkolemSequence_skolemSeqOfPairs a b hdiff hsurj⟩

/-- The complete graph $K_{2n}$ admits a perfect matching whose circular edge-length multiset is
$\{1, 2, \dots, n\}$ if and only if $n \equiv 0, 1 \pmod 4$. -/
theorem exists_isPerfectMatching_icc_iff (n : ℕ) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = (Finset.Icc 1 n).val) ↔
      (n % 4 = 0 ∨ n % 4 = 1) := by
  refine ⟨fun ⟨F, hF, hL⟩ ↦ ?_, fun hn ↦ ?_⟩
  · have hev := even_card_filter_even_of_isPerfectMatching hF hL
    rwa [card_filter_even_Icc_val, even_half_iff_mod_four] at hev
  · exact ⟨skolemMatching n hn, isPerfectMatching_skolemMatching n hn,
      edgeLengths_skolemMatching n hn⟩

/-- Strengthened characterization for $\{1, 2, \dots, n\}$: $K_{2n}$ admits a perfect matching $F$
satisfying both $\ell(F) = \{1, 2, \dots, n\}$ and $\ell(F) = \ell'(F)$ if and only if
$n \equiv 0, 1 \pmod 4$. -/
theorem exists_isPerfectMatching_icc_and_eq_linear_iff (n : ℕ) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = (Finset.Icc 1 n).val ∧
        edgeLengths F = edgeLinearLengths F) ↔
      (n % 4 = 0 ∨ n % 4 = 1) := by
  refine ⟨fun ⟨F, hF, hL, _⟩ ↦ (exists_isPerfectMatching_icc_iff n).mp ⟨F, hF, hL⟩, fun hn ↦ ?_⟩
  refine ⟨skolemMatching n hn, isPerfectMatching_skolemMatching n hn,
    edgeLengths_skolemMatching n hn, ?_⟩
  rw [edgeLengths_skolemMatching, edgeLinearLengths_skolemMatching]

/-! ### 2. Antitone Multiplicity Lists via Skolem Block Concatenation -/

private theorem count_ge_one_of_antitone {L : Multiset ℕ} {t : ℕ}
    (hmono : ∀ i ∈ Finset.Icc 1 (t - 1), L.count (i + 1) ≤ L.count i)
    (hpos : 1 ≤ L.count t) :
    ∀ x ∈ Finset.Icc 1 t, 1 ≤ L.count x := by
  intro x hx
  rcases Finset.mem_Icc.mp hx with ⟨hx1, hxt⟩
  suffices ∀ d : ℕ, d ≤ t - 1 → 1 ≤ L.count (t - d) by
    have h := this (t - x) (by omega)
    rwa [show t - (t - x) = x by omega] at h
  intro d
  induction d with
  | zero => intro _; simpa using hpos
  | succ d ih =>
    intro hd
    have hprev : 1 ≤ L.count (t - d) := ih (by omega)
    have hstep := hmono (t - (d + 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show t - (d + 1) + 1 = t - d by omega] at hstep
    exact hprev.trans hstep

private theorem mod_four_of_count_triple {L : Multiset ℕ} {t : ℕ}
    (hsupp : ∀ x ∈ L, 1 ≤ x ∧ x ≤ t) (hpos : 1 ≤ L.count t)
    (hmod : ∀ k : ℕ,
      L.count (4 * k + 2) = L.count (4 * k + 3) ∧
        L.count (4 * k + 3) = L.count (4 * k + 4)) :
    t % 4 = 0 ∨ t % 4 = 1 := by
  by_contra hnot
  have hrem : t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hrem with h2 | h3
  · let k := t / 4
    have ht_eq : 4 * k + 2 = t := by omega
    have hzero : L.count (4 * k + 3) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ by have := (hsupp _ hm).2; omega
    have heq := (hmod k).1
    rw [ht_eq, hzero] at heq
    omega
  · let k := t / 4
    have ht_eq : 4 * k + 3 = t := by omega
    have hzero : L.count (4 * k + 4) = 0 :=
      Multiset.count_eq_zero.mpr fun hm ↦ by have := (hsupp _ hm).2; omega
    have heq := (hmod k).2
    rw [ht_eq, hzero] at heq
    omega

private theorem exists_linear_of_antitone_count :
    ∀ (m : ℕ) (L : Multiset ℕ) (t : ℕ),
      L.card = m → 1 ≤ t → (∀ x ∈ L, 1 ≤ x ∧ x ≤ t) →
      (∀ i ∈ Finset.Icc 1 (t - 1), L.count (i + 1) ≤ L.count i) →
      1 ≤ L.count t →
      (∀ k : ℕ,
        L.count (4 * k + 2) = L.count (4 * k + 3) ∧
          L.count (4 * k + 3) = L.count (4 * k + 4)) →
      ∃ F : (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph,
        F.IsPerfectMatching ∧ edgeLinearLengths F = L := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L t hcard ht1 hsupp hmono hpos hmod
    have ht_mod : t % 4 = 0 ∨ t % 4 = 1 := mod_four_of_count_triple hsupp hpos hmod
    have hall_ge1 : ∀ x ∈ Finset.Icc 1 t, 1 ≤ L.count x := count_ge_one_of_antitone hmono hpos
    have hicc_count : ∀ x : ℕ, ((Finset.Icc 1 t).val).count x = if 1 ≤ x ∧ x ≤ t then 1 else 0 := by
      intro x
      by_cases hx : 1 ≤ x ∧ x ≤ t
      · simp only [hx]
        exact Multiset.count_eq_one_of_mem (Finset.Icc 1 t).nodup (Finset.mem_Icc.mpr hx)
      · simp only [hx, ↓reduceIte]
        exact Multiset.count_eq_zero.mpr fun hm ↦ hx (Finset.mem_Icc.mp hm)
    have hicc_le : (Finset.Icc 1 t).val ≤ L := by
      rw [Multiset.le_iff_count]
      intro x
      rw [hicc_count x]
      split_ifs with hx
      · exact hall_ge1 x (Finset.mem_Icc.mpr hx)
      · omega
    let L' := L - (Finset.Icc 1 t).val
    have hL_decomp : (Finset.Icc 1 t).val + L' = L := add_tsub_cancel_of_le hicc_le
    have hcard_icc : ((Finset.Icc 1 t).val).card = t := by
      rw [Finset.card_val, Nat.card_Icc]; omega
    have htm : t ≤ m := by
      have hc := congrArg Multiset.card hL_decomp
      rw [Multiset.card_add, hcard_icc, hcard] at hc
      omega
    have hcard' : L'.card = m - t := by
      have hc := congrArg Multiset.card hL_decomp
      rw [Multiset.card_add, hcard_icc, hcard] at hc
      omega
    have hcount' : ∀ x : ℕ, L'.count x = L.count x - (if 1 ≤ x ∧ x ≤ t then 1 else 0) := by
      intro x
      rw [Multiset.count_sub, hicc_count]
    by_cases hemp : L' = 0
    · have hmt : t = m := by
        rw [hemp, Multiset.card_zero] at hcard'
        omega
      subst hmt
      have hL_eq : L = (Finset.Icc 1 t).val := by simpa [hemp] using hL_decomp.symm
      rw [hL_eq]
      exact ⟨skolemMatching t ht_mod, isPerfectMatching_skolemMatching t ht_mod,
        edgeLinearLengths_skolemMatching t ht_mod⟩
    · classical
      have hS_ne : L'.toFinset.Nonempty := by
        rcases Multiset.exists_mem_of_ne_zero hemp with ⟨x, hx⟩
        exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
      let t' := L'.toFinset.max' hS_ne
      have ht'_mem : t' ∈ L' := Multiset.mem_toFinset.mp (Finset.max'_mem _ hS_ne)
      have ht'_le_L : ∀ x ∈ L', x ≤ t' := fun x hx ↦
        Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)
      have hsupp_old : ∀ x ∈ L', 1 ≤ x ∧ x ≤ t := fun x hx ↦
        hsupp x (hL_decomp ▸ Multiset.mem_add.mpr (.inr hx))
      have ht'1 : 1 ≤ t' := (hsupp_old t' ht'_mem).1
      have ht'_le_t : t' ≤ t := (hsupp_old t' ht'_mem).2
      have hsupp' : ∀ x ∈ L', 1 ≤ x ∧ x ≤ t' := fun x hx ↦ ⟨(hsupp_old x hx).1, ht'_le_L x hx⟩
      have hpos' : 1 ≤ L'.count t' := Nat.succ_le_of_lt (Multiset.count_pos.mpr ht'_mem)
      have hmono' : ∀ i ∈ Finset.Icc 1 (t' - 1), L'.count (i + 1) ≤ L'.count i := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hit'⟩
        have hle := hmono i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
        rw [hcount', hcount']
        split_ifs <;> omega
      have hmod' : ∀ k : ℕ,
          L'.count (4 * k + 2) = L'.count (4 * k + 3) ∧
            L'.count (4 * k + 3) = L'.count (4 * k + 4) := by
        intro k
        have hk_split : 4 * k + 4 ≤ t ∨ t ≤ 4 * k + 1 := by omega
        rcases hk_split with hle_t | hgt_t
        · rw [hcount', hcount', hcount']
          have hm1 := (hmod k).1
          have hm2 := (hmod k).2
          split_ifs <;> omega
        · rw [hcount', hcount', hcount']
          have hz2 : L.count (4 * k + 2) = 0 :=
            Multiset.count_eq_zero.mpr fun hm ↦ by have := (hsupp _ hm).2; omega
          have hz3 : L.count (4 * k + 3) = 0 :=
            Multiset.count_eq_zero.mpr fun hm ↦ by have := (hsupp _ hm).2; omega
          have hz4 : L.count (4 * k + 4) = 0 :=
            Multiset.count_eq_zero.mpr fun hm ↦ by have := (hsupp _ hm).2; omega
          split_ifs <;> omega
      rcases ih (m - t) (by omega) L' t' hcard' ht'1 hsupp' hmono' hpos' hmod' with ⟨F₂, hF₂, hL₂⟩
      have hv_eq : 2 * t + 2 * (m - t) = 2 * m := by omega
      refine ⟨castSubgraph hv_eq (concatSubgraph (skolemMatching t ht_mod) F₂),
        (isPerfectMatching_castSubgraph hv_eq).mpr
          (isPerfectMatching_concatSubgraph (isPerfectMatching_skolemMatching t ht_mod) hF₂),
        ?_⟩
      rw [edgeLinearLengths_castSubgraph, edgeLinearLengths_concatSubgraph,
        edgeLinearLengths_skolemMatching, hL₂, hL_decomp]

/-- Let $1 \le t \le n$ and let $L$ be a multiset of size $n$ supported on $[1, t]$ whose
multiplicities satisfy $L.\mathrm{count}(i) \ge L.\mathrm{count}(i + 1)$ for $1 \le i \le t - 1$,
$L.\mathrm{count}(t) \ge 1$, and
$L.\mathrm{count}(4k + 2) = L.\mathrm{count}(4k + 3) = L.\mathrm{count}(4k + 4)$ for every
$k \in \mathbb{N}$. Then $K_{2n}$ admits a perfect matching $F$ such that
$\ell(F) = \ell'(F) = L$. -/
theorem exists_isPerfectMatching_of_antitone_count {t n : ℕ} {L : Multiset ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hsupp : ∀ x ∈ L, 1 ≤ x ∧ x ≤ t) (hcard : L.card = n)
    (hmono : ∀ i ∈ Finset.Icc 1 (t - 1), L.count (i + 1) ≤ L.count i)
    (hpos : 1 ≤ L.count t)
    (hmod : ∀ k : ℕ,
      L.count (4 * k + 2) = L.count (4 * k + 3) ∧
        L.count (4 * k + 3) = L.count (4 * k + 4)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = L ∧ edgeLinearLengths F = L := by
  rcases exists_linear_of_antitone_count n L t hcard ht1 hsupp hmono hpos hmod with ⟨F, hF, hlin⟩
  refine ⟨F, hF, ?_, hlin⟩
  rw [← hlin]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  intro d hd
  rw [hlin] at hd
  have hdt := (hsupp d hd).2
  omega

/-- Multiplicity-list formulation: for $1 \le t \le n$ and $a : \mathbb{N} \to \mathbb{N}$
supported on $[1, t]$ (so $a_i = 0$ for $i > t$) with $|L| = n$, $a_i \ge a_{i+1}$ for
$i \in [1, t - 1]$, $a_t \ge 1$, and $a_{4k+2} = a_{4k+3} = a_{4k+4}$ for all $k$, there exists a
perfect matching $F$ of $K_{2n}$ with $\ell(F) = \ell'(F) = \{1^{a_1}, \dots, t^{a_t}\}$. -/
theorem exists_isPerfectMatching_multiplicityList_of_antitone {t n : ℕ} {a : ℕ → ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hcard : (multiplicityList t a).card = n)
    (hmono : ∀ i ∈ Finset.Icc 1 (t - 1), a (i + 1) ≤ a i)
    (hpos : 1 ≤ a t)
    (hzero : ∀ i : ℕ, t < i → a i = 0)
    (hmod : ∀ k : ℕ, a (4 * k + 2) = a (4 * k + 3) ∧ a (4 * k + 3) = a (4 * k + 4)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = multiplicityList t a ∧
        edgeLinearLengths F = multiplicityList t a := by
  have hcount_eq : ∀ x : ℕ, 1 ≤ x → (multiplicityList t a).count x = a x := fun x hx1 ↦ by
    rw [count_multiplicityList]
    split_ifs with hx
    · rfl
    · exact (hzero x (by omega)).symm
  refine exists_isPerfectMatching_of_antitone_count ht1 htn
    (fun x hx ↦ (mem_multiplicityList.mp hx).1) hcard ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
    rw [hcount_eq (i + 1) (by omega), hcount_eq i hi1]
    exact hmono i hi
  · rw [hcount_eq t ht1]
    exact hpos
  · intro k
    rw [hcount_eq (4 * k + 2) (by omega), hcount_eq (4 * k + 3) (by omega),
      hcount_eq (4 * k + 4) (by omega)]
    exact hmod k

/-- Perfect matching $F_9 \cup (F_8 + 18) \cup (F_5 + 34) \cup (F_5 + 44) \cup (F_1 + 54)$ on
$K_{56}$ realizing $L = \{1^5, 2^4, 3^4, 4^4, 5^4, 6^2, 7^2, 8^2, 9\}$. -/
noncomputable def skolemBlockExampleK56 :
    (SimpleGraph.completeGraph (Fin (2 * 28))).Subgraph :=
  concatEvenBlocks
    [⟨9, skolemMatching 9 (Or.inr rfl)⟩,
     ⟨8, skolemMatching 8 (Or.inl rfl)⟩,
     ⟨5, skolemMatching 5 (Or.inr rfl)⟩,
     ⟨5, skolemMatching 5 (Or.inr rfl)⟩,
     ⟨1, skolemMatching 1 (Or.inr rfl)⟩]
    (by decide)

/-- `skolemBlockExampleK56` is a perfect matching of $K_{56}$ whose circular and linear
edge-length multisets both equal $\{1^5, 2^4, 3^4, 4^4, 5^4, 6^2, 7^2, 8^2, 9\}$. -/
theorem skolemBlockExampleK56_spec :
    skolemBlockExampleK56.IsPerfectMatching ∧
      edgeLengths skolemBlockExampleK56 =
        Multiset.replicate 5 1 + Multiset.replicate 4 2 + Multiset.replicate 4 3 +
          Multiset.replicate 4 4 + Multiset.replicate 4 5 + Multiset.replicate 2 6 +
          Multiset.replicate 2 7 + Multiset.replicate 2 8 + {9} ∧
      edgeLinearLengths skolemBlockExampleK56 =
        Multiset.replicate 5 1 + Multiset.replicate 4 2 + Multiset.replicate 4 3 +
          Multiset.replicate 4 4 + Multiset.replicate 4 5 + Multiset.replicate 2 6 +
          Multiset.replicate 2 7 + Multiset.replicate 2 8 + {9} := by
  have hpm : skolemBlockExampleK56.IsPerfectMatching := by
    refine isPerfectMatching_concatEvenBlocks (by decide) ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      exact isPerfectMatching_skolemMatching _ (by decide)
  have hlin : edgeLinearLengths skolemBlockExampleK56 =
      Multiset.replicate 5 1 + Multiset.replicate 4 2 + Multiset.replicate 4 3 +
        Multiset.replicate 4 4 + Multiset.replicate 4 5 + Multiset.replicate 2 6 +
        Multiset.replicate 2 7 + Multiset.replicate 2 8 + {9} := by
    rw [skolemBlockExampleK56, edgeLinearLengths_concatEvenBlocks]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      edgeLinearLengths_skolemMatching]
    decide
  refine ⟨hpm, ?_, hlin⟩
  rw [← hlin]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  rw [hlin]
  decide

/-! ### 3. Uniform Odd Edge-Length Lists -/

/-- The uniform odd-length multiset $\{1^t, 3^t, \dots, (2n/t - 1)^t\}$. -/
def oddUniformList (n t : ℕ) : Multiset ℕ :=
  ((Finset.Icc 1 (2 * n / t - 1)).filter Odd).val.bind fun x ↦ Multiset.replicate t x

/-- Unfolding lemma for `oddUniformList`. -/
theorem oddUniformList_def (n t : ℕ) :
    oddUniformList n t =
      ((Finset.Icc 1 (2 * n / t - 1)).filter Odd).val.bind fun x ↦ Multiset.replicate t x := by
  rfl

/-- When $n = mt$ with $t > 0$, `oddUniformList (m * t) t` consists of $t$ copies of $2j + 1$ for
each $0 \le j < m$. -/
theorem oddUniformList_mul_eq (m t : ℕ) (ht : 0 < t) :
    oddUniformList (m * t) t =
      (Finset.range m).val.bind fun j ↦ Multiset.replicate t (2 * j + 1) := by
  have hdiv : 2 * (m * t) / t = 2 * m := by
    rw [show 2 * (m * t) = (2 * m) * t by ring, Nat.mul_div_cancel _ ht]
  have hhalf : (2 * m - 1 + 1) / 2 = m := by omega
  rw [oddUniformList_def, hdiv, filter_odd_Icc_eq_map, hhalf, Finset.map_val, Multiset.bind_map]
  rfl

private theorem dvd_card_bind_replicate (s : Finset ℕ) (t : ℕ) :
    t ∣ (s.val.bind fun x ↦ Multiset.replicate t x).card := by
  rw [Multiset.card_bind]
  simp_rw [Function.comp_def, Multiset.card_replicate]
  rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
  exact dvd_mul_left t _

private def oddUniformLeft (m t : ℕ) (p : Fin t × Fin m) : Fin (2 * (m * t)) :=
  ⟨2 * m * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩

private def oddUniformRight (m t : ℕ) (p : Fin t × Fin m) : Fin (2 * (m * t)) :=
  ⟨2 * m * (p.1.val + 1) - p.2.val - 1, by
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    have hle : 2 * m * (p.1.val + 1) ≤ 2 * (m * t) := by nlinarith
    have hpos : p.2.val + 1 ≤ 2 * m * (p.1.val + 1) := by nlinarith
    omega⟩

private theorem surjective_oddUniformPairs (m t : ℕ) :
    Function.Surjective (Sum.elim (oddUniformLeft m t) (oddUniformRight m t)) := by
  intro z
  have hz := z.isLt
  have hm_pos : 0 < m := by nlinarith
  let i : Fin t := ⟨z.val / (2 * m), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)⟩
  let r := z.val % (2 * m)
  have hr_lt : r < 2 * m := Nat.mod_lt _ (by omega)
  have hz_eq : 2 * m * i.val + r = z.val := Nat.div_add_mod z.val (2 * m)
  by_cases hrm : r < m
  · exact ⟨.inl (i, ⟨r, hrm⟩), Fin.ext hz_eq⟩
  · refine ⟨.inr (i, ⟨2 * m - 1 - r, by omega⟩), Fin.ext ?_⟩
    change 2 * m * (i.val + 1) - (2 * m - 1 - r) - 1 = z.val
    have hmul : 2 * m * (i.val + 1) = 2 * m * i.val + 2 * m := by ring
    omega

private def oddUniformMatching (m t : ℕ) :
    (SimpleGraph.completeGraph (Fin (2 * (m * t)))).Subgraph :=
  have hcard : Fintype.card (Fin t × Fin m) = m * t := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  subgraphOfDisjointPairs (oddUniformLeft m t) (oddUniformRight m t)
    (injective_sumElim_of_surjective hcard (surjective_oddUniformPairs m t))

private theorem isPerfectMatching_oddUniformMatching (m t : ℕ) :
    (oddUniformMatching m t).IsPerfectMatching := by
  refine isPerfectMatching_subgraphOfDisjointPairs _ _ _ ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

private theorem edgeLinearLengths_oddUniformMatching (m t : ℕ) (ht : 0 < t) :
    edgeLinearLengths (oddUniformMatching m t) = oddUniformList (m * t) t := by
  rw [oddUniformMatching, edgeLinearLengths_subgraphOfDisjointPairs, oddUniformList_mul_eq m t ht]
  have hdist : ∀ p : Fin t × Fin m,
      linearDist (oddUniformLeft m t p) (oddUniformRight m t p) =
        2 * (m - 1 - p.2.val) + 1 := fun p ↦ by
    have hp2 := p.2.isLt
    have hmul : 2 * m * (p.1.val + 1) = 2 * m * p.1.val + 2 * m := by ring
    have hle : (oddUniformLeft m t p).val ≤ (oddUniformRight m t p).val := by
      simp only [oddUniformLeft, oddUniformRight]; omega
    rw [linearDist_eq_sub_of_le hle]
    simp only [oddUniformLeft, oddUniformRight]; omega
  rw [Multiset.map_congr rfl fun p _ ↦ hdist p]
  ext x
  rw [Multiset.count_bind]
  change ((Finset.univ : Finset (Fin t × Fin m)).val.map
      fun p : Fin t × Fin m ↦ 2 * (m - 1 - p.2.val) + 1).count x =
    ∑ j ∈ Finset.range m, (Multiset.replicate t (2 * j + 1)).count x
  rw [← Finset.univ_product_univ, Multiset.count_map]
  simp_rw [Multiset.count_replicate]
  by_cases hx_odd : ∃ j₀ < m, 2 * j₀ + 1 = x
  · rcases hx_odd with ⟨j₀, hj₀, rfl⟩
    have hrhs : (∑ j ∈ Finset.range m, if 2 * j + 1 = 2 * j₀ + 1 then t else 0) = t := by
      have heq_iff : ∀ j, 2 * j + 1 = 2 * j₀ + 1 ↔ j = j₀ := fun j ↦ by omega
      simp_rw [heq_iff]
      rw [Finset.sum_ite_eq' (Finset.range m) j₀ (fun _ ↦ t)]
      simp [hj₀]
    rw [hrhs, ← Finset.filter_val, Finset.card_val]
    let k₀ : Fin m := ⟨m - 1 - j₀, by omega⟩
    have hset : ((Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin m)).filter
        fun p : Fin t × Fin m ↦ 2 * j₀ + 1 = 2 * (m - 1 - p.2.val) + 1) =
        Finset.univ ×ˢ ({k₀} : Finset (Fin m)) := by
      ext ⟨i, k⟩
      have hk := k.isLt
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, k₀]
      omega
    rw [hset, Finset.card_product, Finset.card_fin, Finset.card_singleton, Nat.mul_one]
  · push Not at hx_odd
    have hrhs : (∑ j ∈ Finset.range m, if 2 * j + 1 = x then t else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hx_odd j (Finset.mem_range.mp hj)]
    rw [hrhs, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    rintro ⟨i, k⟩ _ hxk
    exact hx_odd (m - 1 - k.val) (by omega) hxk.symm

/-- For $t \ge 2$, the complete graph $K_{2n}$ admits a perfect matching whose circular edge-length
multiset is `oddUniformList n t` ($\{1^t, 3^t, \dots, (2n/t - 1)^t\}$) if and only if $t \mid n$. -/
theorem exists_isPerfectMatching_oddUniformList_iff {n t : ℕ} (ht : 2 ≤ t) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = oddUniformList n t) ↔
      t ∣ n := by
  refine ⟨fun ⟨F, hF, hL⟩ ↦ ?_, fun hdvd ↦ ?_⟩
  · have hcard := card_edgeLengths_of_isPerfectMatching hF
    rw [hL, oddUniformList_def] at hcard
    exact hcard ▸ dvd_card_bind_replicate _ t
  · rcases hdvd with ⟨m, hm⟩
    rw [Nat.mul_comm] at hm
    subst hm
    refine ⟨oddUniformMatching m t, isPerfectMatching_oddUniformMatching m t, ?_⟩
    rw [← edgeLinearLengths_oddUniformMatching m t (by omega)]
    apply edgeLengths_eq_edgeLinearLengths_of_forall_le
    intro d hd
    rw [edgeLinearLengths_oddUniformMatching m t (by omega),
      oddUniformList_mul_eq m t (by omega), Multiset.mem_bind] at hd
    rcases hd with ⟨j, hj, hmem⟩
    rw [Finset.mem_val, Finset.mem_range] at hj
    have hd_eq := Multiset.eq_of_mem_replicate hmem
    subst hd_eq
    have hle : 2 * j + 1 ≤ m * t := by nlinarith
    omega

/-- Strengthened characterization for uniform odd-length lists ($t \ge 2$): $K_{2n}$ admits a
perfect matching $F$ with $\ell(F) = \{1^t, 3^t, \dots, (2n/t - 1)^t\}$ and $\ell(F) = \ell'(F)$
if and only if $t \mid n$. -/
theorem exists_isPerfectMatching_oddUniformList_and_eq_linear_iff {n t : ℕ} (ht : 2 ≤ t) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = oddUniformList n t ∧
        edgeLengths F = edgeLinearLengths F) ↔
      t ∣ n := by
  refine ⟨fun ⟨F, hF, hL, _⟩ ↦
    (exists_isPerfectMatching_oddUniformList_iff ht).mp ⟨F, hF, hL⟩, fun hdvd ↦ ?_⟩
  rcases hdvd with ⟨m, hm⟩
  rw [Nat.mul_comm] at hm
  subst hm
  have hlin := edgeLinearLengths_oddUniformMatching m t (by omega)
  have hcirc : edgeLengths (oddUniformMatching m t) = oddUniformList (m * t) t := by
    rw [← hlin]
    apply edgeLengths_eq_edgeLinearLengths_of_forall_le
    intro d hd
    rw [hlin, oddUniformList_mul_eq m t (by omega), Multiset.mem_bind] at hd
    rcases hd with ⟨j, hj, hmem⟩
    rw [Finset.mem_val, Finset.mem_range] at hj
    have hd_eq := Multiset.eq_of_mem_replicate hmem
    subst hd_eq
    have hle : 2 * j + 1 ≤ m * t := by nlinarith
    omega
  exact ⟨oddUniformMatching m t, isPerfectMatching_oddUniformMatching m t, hcirc,
    hcirc.trans hlin.symm⟩

/-- Explicit perfect matching of $K_{32}$ realizing $\{1^4, 3^4, 5^4, 7^4\}$. -/
def oddUniformExampleK32 : (SimpleGraph.completeGraph (Fin 32)).Subgraph :=
  subgraphOfDisjointPairs
    (![0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27] : Fin 16 → Fin 32)
    ![7, 6, 5, 4, 15, 14, 13, 12, 23, 22, 21, 20, 31, 30, 29, 28]
    (by decide)

/-- `oddUniformExampleK32` is a perfect matching of $K_{32}$ whose circular and linear edge-length
multisets both equal $\{1^4, 3^4, 5^4, 7^4\}$. -/
theorem oddUniformExampleK32_spec :
    oddUniformExampleK32.IsPerfectMatching ∧
      edgeLengths oddUniformExampleK32 = oddUniformList 16 4 ∧
      edgeLinearLengths oddUniformExampleK32 = oddUniformList 16 4 ∧
      oddUniformList 16 4 =
        Multiset.replicate 4 1 + Multiset.replicate 4 3 +
          Multiset.replicate 4 5 + Multiset.replicate 4 7 := by
  have hpm : oddUniformExampleK32.IsPerfectMatching :=
    isPerfectMatching_subgraphOfDisjointPairs (n := 16) _ _ _ rfl
  have hlin : edgeLinearLengths oddUniformExampleK32 = oddUniformList 16 4 := by
    rw [oddUniformExampleK32, edgeLinearLengths_subgraphOfDisjointPairs, oddUniformList_def]
    simp_rw [linearDist_def]
    decide
  have hcirc : edgeLengths oddUniformExampleK32 = oddUniformList 16 4 := by
    rw [← hlin]
    apply edgeLengths_eq_edgeLinearLengths_of_forall_le
    rw [hlin, oddUniformList_def]
    decide
  exact ⟨hpm, hcirc, hlin, by rw [oddUniformList_def]; decide⟩

end Papers.arxiv_2308_16553
