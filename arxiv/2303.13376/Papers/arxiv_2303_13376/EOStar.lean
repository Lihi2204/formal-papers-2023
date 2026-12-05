module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yudhisthira Jamudulia, "Congruence
   properties on the parity of the numbers of $(a,b,m)$-copartitions of $n$", arXiv:2303.13376,
   https://arxiv.org/abs/2303.13376. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2303_13376.Basic

import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Ring

/-!
# Andrews' $\mathscr{EO}^*(n)$ Partition Function and Equivalence with $(1, 1, 2)$-Copartitions

This module formalizes Andrews' partition predicate and counting function $\mathscr{EO}^*(n)$ on
canonical integer partitions `Nat.Partition n`, proves $\mathscr{EO}^*(2n + 1) = 0$, and builds
an explicit combinatorial bijection between $(1, 1, 2)$-copartitions of $n$ and
$\mathscr{EO}^*$-partitions of $2n$, establishing $cp_{1,1,2}(n) = \mathscr{EO}^*(2n)$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13376.IsEOStarPartition`: predicate on `Nat.Partition n`, with
  `isEOStarPartition_def`, `isEOStarPartition_iff`, `isEOStarPartition_iff_finset`, and
  computable `instDecidableIsEOStarPartition`.
* `Papers.arxiv_2303_13376.eoStar`: counting function $\mathscr{EO}^*(n)$, with `eoStar_def`,
  `eoStar_eq_card_subtype`, `eoStar_eq_natCard`, and `eoStar_two_mul_add_one`.
* `Papers.arxiv_2303_13376.copartitionOneOneTwoEquivEOStar`,
  `Papers.arxiv_2303_13376.cp_one_one_two_eq_eoStar`: explicit bijection and identity
  $cp_{1,1,2}(n) = \mathscr{EO}^*(2n)$.
* `Papers.arxiv_2303_13376.eoStar_zero`, `eoStar_two`, `eoStar_four`, `eoStar_six`,
  `eoStar_eight`: small exact evaluations of $\mathscr{EO}^*(n)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2303.13376v1`):

* Lines `68-73` ($\mathscr{EO}^*(n)$): `IsEOStarPartition`, `eoStar`, `eoStar_two_mul_add_one`.
* Lines `84-86` (Theorem 1.1, citing Burson–Eichhorn Theorem 3.5):
  `copartitionOneOneTwoEquivEOStar`, `cp_one_one_two_eq_eoStar`.
-/

public section

namespace Papers.arxiv_2303_13376

open scoped Finset

/-! ### Andrews' $\mathscr{EO}^*(n)$ partition predicate -/

/-- A partition `p` of `n` is an $\mathscr{EO}^*$-partition if every even part of `p` is
strictly less than every odd part of `p`, and an integer appears as a part of `p` an odd number
of times if and only if it is the largest even part of `p`. -/
def IsEOStarPartition {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ e ∈ p.parts, ∀ o ∈ p.parts, Even e → Odd o → e < o) ∧
  (∀ x : ℕ, Odd (p.parts.count x) ↔
    Even x ∧ x ∈ p.parts ∧ ∀ e ∈ p.parts, Even e → e ≤ x)

/-- Definitional unfolding of `IsEOStarPartition`. -/
theorem isEOStarPartition_def {n : ℕ} :
    IsEOStarPartition (n := n) = fun p ↦
      (∀ e ∈ p.parts, ∀ o ∈ p.parts, Even e → Odd o → e < o) ∧
      (∀ x : ℕ, Odd (p.parts.count x) ↔
        Even x ∧ x ∈ p.parts ∧ ∀ e ∈ p.parts, Even e → e ≤ x) := by rfl

/-- Characterization of `IsEOStarPartition p`. -/
@[simp]
theorem isEOStarPartition_iff {n : ℕ} (p : Nat.Partition n) :
    IsEOStarPartition p ↔
      (∀ e ∈ p.parts, ∀ o ∈ p.parts, Even e → Odd o → e < o) ∧
      (∀ x : ℕ, Odd (p.parts.count x) ↔
        Even x ∧ x ∈ p.parts ∧ ∀ e ∈ p.parts, Even e → e ≤ x) := by rfl

/-- Every odd integer appears an even number of times in an $\mathscr{EO}^*$-partition. -/
theorem IsEOStarPartition.even_count_of_odd {n : ℕ} {p : Nat.Partition n}
    (hp : IsEOStarPartition p) {o : ℕ} (ho : Odd o) : Even (p.parts.count o) := by
  rw [← Nat.not_odd_iff_even, hp.2 o]
  exact fun ⟨heven, _⟩ ↦ Nat.not_even_iff_odd.mpr ho heven

/-- Finite-domain characterization of `IsEOStarPartition p` over `p.parts.toFinset`. -/
theorem isEOStarPartition_iff_finset {n : ℕ} (p : Nat.Partition n) :
    IsEOStarPartition p ↔
      (∀ e ∈ p.parts.toFinset, ∀ o ∈ p.parts.toFinset, Even e → Odd o → e < o) ∧
      (∀ x ∈ p.parts.toFinset, Odd (p.parts.count x) ↔
        Even x ∧ ∀ e ∈ p.parts.toFinset, Even e → e ≤ x) := by
  rw [isEOStarPartition_iff]
  refine and_congr (by simp only [Multiset.mem_toFinset]) ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · rw [Multiset.mem_toFinset] at hx; simpa [hx, Multiset.mem_toFinset] using h x
  · by_cases hx : x ∈ p.parts
    · simpa [hx, Multiset.mem_toFinset] using h x (Multiset.mem_toFinset.mpr hx)
    · rw [Multiset.count_eq_zero.mpr hx]; simp [hx]

/-- Computable decidability of `IsEOStarPartition p` via reduction to `p.parts.toFinset`. -/
instance instDecidableIsEOStarPartition {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsEOStarPartition p) :=
  decidable_of_iff _ (isEOStarPartition_iff_finset p).symm

private lemma even_sum_finset {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Every $\mathscr{EO}^*$-partition has even total sum. -/
theorem IsEOStarPartition.even_sum {n : ℕ} {p : Nat.Partition n} (hp : IsEOStarPartition p) :
    Even n := by
  rw [← p.parts_sum, Finset.sum_multiset_count]
  refine even_sum_finset _ _ fun x _ ↦ ?_
  rw [smul_eq_mul]
  exact (Nat.even_or_odd x).elim (fun hx ↦ hx.mul_left _)
    fun hx ↦ (hp.even_count_of_odd hx).mul_right x

/-! ### Counting function $\mathscr{EO}^*(n)$ -/

/-- Andrews' counting function $\mathscr{EO}^*(n)$, the number of $\mathscr{EO}^*$-partitions of
$n$. -/
def eoStar (n : ℕ) : ℕ := #(Finset.univ.filter (IsEOStarPartition (n := n)))

/-- Definitional unfolding of `eoStar`. -/
theorem eoStar_def (n : ℕ) : eoStar n = #(Finset.univ.filter (IsEOStarPartition (n := n))) := by
  rfl

/-- `eoStar n` equals `Fintype.card` of the subtype of $\mathscr{EO}^*$-partitions of `n`. -/
theorem eoStar_eq_card_subtype (n : ℕ) :
    eoStar n = Fintype.card { p : Nat.Partition n // IsEOStarPartition p } := by
  rw [eoStar_def, Fintype.card_subtype]

/-- `eoStar n` equals `Nat.card` of the subtype of $\mathscr{EO}^*$-partitions of `n`. -/
theorem eoStar_eq_natCard (n : ℕ) :
    eoStar n = Nat.card { p : Nat.Partition n // IsEOStarPartition p } := by
  rw [eoStar_eq_card_subtype, Nat.card_eq_fintype_card]

/-- There are no $\mathscr{EO}^*$-partitions of an odd integer: $\mathscr{EO}^*(2n + 1) = 0$. -/
theorem eoStar_two_mul_add_one (n : ℕ) : eoStar (2 * n + 1) = 0 := by
  rw [eoStar_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ hp ↦ Nat.not_even_two_mul_add_one n hp.even_sum

/-! ### Combinatorial bijection between `Copartition 1 1 2 n` and $\mathscr{EO}^*$-partitions -/

private def evenPartsOfDescList (L : List ℕ) : Multiset ℕ :=
  (Multiset.range L.length).bind fun j ↦
    Multiset.replicate (L.getD j 0 - L.getD (j + 1) 0) (2 * (j + 1))

private lemma getD_zero_of_le {L : List ℕ} {j : ℕ} (hj : L.length ≤ j) : L.getD j 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none hj]
private lemma getD_of_lt {L : List ℕ} {j : ℕ} (hj : j < L.length) : L.getD j 0 = L[j] := by
  simp [List.getD, hj]

private lemma mem_evenParts {L : List ℕ} {e : ℕ} (he : e ∈ evenPartsOfDescList L) :
    0 < e ∧ Even e ∧ e ≤ 2 * L.length := by
  rw [evenPartsOfDescList, Multiset.mem_bind] at he; obtain ⟨j, hj, hmem⟩ := he
  rw [Multiset.mem_range] at hj; have : e = 2 * (j + 1) := (Multiset.mem_replicate.mp hmem).2
  exact ⟨by omega, ⟨j + 1, by omega⟩, by omega⟩

private lemma evenParts_count (L : List ℕ) (x : ℕ) :
    (evenPartsOfDescList L).count x =
      if 0 < x ∧ Even x then L.getD (x / 2 - 1) 0 - L.getD (x / 2) 0 else 0 := by
  split_ifs with hx
  · obtain ⟨hx0, k, rfl⟩ := hx
    rw [(by omega : (k + k) / 2 - 1 = k - 1), (by omega : (k + k) / 2 = k),
      evenPartsOfDescList, Multiset.count_bind, ← Finset.range_val]
    change ∑ j ∈ Finset.range L.length,
      (Multiset.replicate (L.getD j 0 - L.getD (j + 1) 0) (2 * (j + 1))).count (k + k) = _
    by_cases hi : k - 1 < L.length
    · refine (Finset.sum_eq_single (k - 1) (fun j _ hne ↦ ?_)
        (fun hm ↦ absurd (Finset.mem_range.mpr hi) hm)).trans
        (by rw [(by omega : 2 * (k - 1 + 1) = k + k), Multiset.count_replicate_self,
              (by omega : k - 1 + 1 = k)])
      rw [Multiset.count_replicate]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [getD_zero_of_le (Nat.le_of_not_lt hi), getD_zero_of_le (by omega), Nat.sub_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [Multiset.count_replicate]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  · exact Multiset.count_eq_zero.mpr fun hm ↦ hx ⟨(mem_evenParts hm).1, (mem_evenParts hm).2.1⟩

private lemma getD_antitone {L : List ℕ} (hpair : L.Pairwise (· ≥ ·)) (j : ℕ) :
    L.getD (j + 1) 0 ≤ L.getD j 0 := by
  by_cases hj : j + 1 < L.length
  · rw [getD_of_lt hj, getD_of_lt (by omega)]
    exact List.pairwise_iff_getElem.mp hpair j (j + 1) (by omega) hj (by omega)
  · rw [getD_zero_of_le (Nat.le_of_not_lt hj)]; exact Nat.zero_le _

private lemma antitone_le {f : ℕ → ℕ} (hf : ∀ j, f (j + 1) ≤ f j) : ∀ {a b}, a ≤ b → f b ≤ f a
  | a, 0, h => by obtain rfl : a = 0 := (by omega); exact le_rfl
  | _, b + 1, h => (Nat.eq_or_lt_of_le h).elim (· ▸ le_rfl)
      fun hlt ↦ (hf b).trans (antitone_le hf (Nat.lt_succ_iff.mp hlt))

private lemma sum_Ico_sub {f : ℕ → ℕ} (hf : ∀ j, f (j + 1) ≤ f j) :
    ∀ {i s}, i ≤ s → ∑ j ∈ Finset.Ico i s, (f j - f (j + 1)) = f i - f s
  | i, 0, h => by obtain rfl : i = 0 := (by omega); simp
  | i, s + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have his : i ≤ s := Nat.lt_succ_iff.mp hlt
      have hIco : Finset.Ico i (s + 1) = insert s (Finset.Ico i s) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), sum_Ico_sub hf his]
      have := hf s; have := antitone_le hf his; omega

private lemma evenParts_sum {L : List ℕ} (hpair : L.Pairwise (· ≥ ·)) :
    (evenPartsOfDescList L).sum = 2 * L.sum := by
  have htele : ∀ n, ∑ j ∈ Finset.range n, (L.getD j 0 - L.getD (j + 1) 0) * (j + 1) +
      n * L.getD n 0 = ∑ j ∈ Finset.range n, L.getD j 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hadd := Nat.add_mul (L.getD n 0 - L.getD (n + 1) 0) (L.getD (n + 1) 0) (n + 1)
      rw [Nat.sub_add_cancel (getD_antitone hpair n), mul_comm (L.getD (n + 1) 0)] at hadd
      have hmul' : L.getD n 0 * (n + 1) = n * L.getD n 0 + L.getD n 0 := by ring
      omega
  have hget : ∀ M : List ℕ, ∑ j ∈ Finset.range M.length, M.getD j 0 = M.sum := fun M ↦ by
    induction M with
    | nil => simp
    | cons a M ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, ih, add_comm]
  rw [evenPartsOfDescList, Multiset.sum_bind, ← Finset.range_val]
  have hmul : ∑ j ∈ Finset.range L.length,
        (Multiset.replicate (L.getD j 0 - L.getD (j + 1) 0) (2 * (j + 1))).sum =
      2 * ∑ j ∈ Finset.range L.length, (L.getD j 0 - L.getD (j + 1) 0) * (j + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Multiset.sum_replicate, smul_eq_mul]; ring
  have ht := htele L.length
  rw [getD_zero_of_le le_rfl, mul_zero, add_zero, hget] at ht
  exact hmul.trans (congrArg (2 * ·) ht)

private lemma two_mul_len_mem {L : List ℕ} (hodd : ∀ y ∈ L, 1 ≤ y ∧ y % 2 = 1)
    (hs : 0 < L.length) : 2 * L.length ∈ evenPartsOfDescList L := by
  have hlt : L.length - 1 < L.length := by omega
  rw [← Multiset.count_pos, evenParts_count,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, ⟨L.length, two_mul _⟩⟩ h,
    (by omega : 2 * L.length / 2 = L.length), getD_of_lt hlt, getD_zero_of_le le_rfl,
    Nat.sub_zero]
  exact (hodd L[L.length - 1] (List.getElem_mem hlt)).1

private lemma odd_count_evenParts_iff {L : List ℕ} (hpair : L.Pairwise (· ≥ ·))
    (hodd : ∀ y ∈ L, 1 ≤ y ∧ y % 2 = 1) (x : ℕ) :
    Odd ((evenPartsOfDescList L).count x) ↔
      Even x ∧ x ∈ evenPartsOfDescList L ∧ ∀ e ∈ evenPartsOfDescList L, e ≤ x := by
  by_cases hs : L.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero hs; simp [evenPartsOfDescList]
  · have htop := two_mul_len_mem hodd (Nat.pos_of_ne_zero hs)
    have hrhs : (Even x ∧ x ∈ evenPartsOfDescList L ∧ ∀ e ∈ evenPartsOfDescList L, e ≤ x) ↔
        x = 2 * L.length :=
      ⟨fun ⟨_, hxm, hmax⟩ ↦ by have := (mem_evenParts hxm).2.2; have := hmax _ htop; omega,
       fun h ↦ h ▸ ⟨⟨L.length, by ring⟩, htop, fun _ he ↦ (mem_evenParts he).2.2⟩⟩
    rw [hrhs, evenParts_count]; split_ifs with hxpos
    · by_cases hx : x = 2 * L.length
      · subst hx; simp only [iff_true]; have hlt : L.length - 1 < L.length := by omega
        rw [(by omega : 2 * L.length / 2 = L.length), getD_of_lt hlt, getD_zero_of_le le_rfl,
          Nat.sub_zero, Nat.odd_iff]
        exact (hodd L[L.length - 1] (List.getElem_mem hlt)).2
      · simp only [hx, iff_false, Nat.not_odd_iff_even]; have := Nat.even_iff.mp hxpos.2
        by_cases hlt : x / 2 < L.length
        · have hj1 : x / 2 - 1 < L.length := by omega
          have hanti := getD_antitone hpair (x / 2 - 1)
          rw [(by omega : x / 2 - 1 + 1 = x / 2)] at hanti
          rw [getD_of_lt hj1, getD_of_lt hlt] at hanti ⊢; rw [Nat.even_iff]
          have := (hodd L[x / 2 - 1] (List.getElem_mem hj1)).2
          have := (hodd L[x / 2] (List.getElem_mem hlt)).2; omega
        · rw [getD_zero_of_le (by omega), getD_zero_of_le (by omega)]; exact ⟨0, rfl⟩
    · simp only [Nat.not_odd_zero, false_iff]; rintro rfl
      exact hxpos ⟨by omega, ⟨L.length, two_mul _⟩⟩

private def oddPartsOfγ (γ : Multiset ℕ) (s : ℕ) : Multiset ℕ :=
  γ.map (· + 2 * s) + γ.map (· + 2 * s)
private lemma mem_oddPartsOfγ {γ : Multiset ℕ} {s z : ℕ}
    (hγ : ∀ x ∈ γ, 1 ≤ x ∧ x % 2 = 1) (hz : z ∈ oddPartsOfγ γ s) : 2 * s + 1 ≤ z ∧ Odd z := by
  rw [oddPartsOfγ, Multiset.mem_add, or_self, Multiset.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz; obtain ⟨_, _⟩ := hγ x hx
  exact ⟨by omega, Nat.odd_iff.mpr (by omega)⟩
private lemma oddPartsOfγ_count_of_even {γ : Multiset ℕ} {s z : ℕ}
    (hγ : ∀ x ∈ γ, 1 ≤ x ∧ x % 2 = 1) (hz : Even z) : (oddPartsOfγ γ s).count z = 0 :=
  Multiset.count_eq_zero.mpr fun hm ↦ Nat.not_even_iff_odd.mpr (mem_oddPartsOfγ hγ hm).2 hz
private lemma oddPartsOfγ_count_shift (γ : Multiset ℕ) (s x : ℕ) :
    (oddPartsOfγ γ s).count (x + 2 * s) = 2 * γ.count x := by
  rw [oddPartsOfγ, Multiset.count_add,
    Multiset.count_map_eq_count' _ _ (add_left_injective (2 * s)), two_mul]
private lemma oddPartsOfγ_sum (γ : Multiset ℕ) (s : ℕ) :
    (oddPartsOfγ γ s).sum = 2 * γ.sum + 4 * γ.card * s := by
  have hmap : ∀ μ : Multiset ℕ, (μ.map (· + 2 * s)).sum = μ.sum + 2 * s * μ.card := fun μ ↦ by
    induction μ using Multiset.induction_on with
    | empty => simp
    | cons _ _ ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; ring
  rw [oddPartsOfγ, Multiset.sum_add, hmap]; ring

private def copartitionToEOStar {n : ℕ} (c : Copartition 1 1 2 n) :
    { p : Nat.Partition (2 * n) // IsEOStarPartition p } :=
  let L := (c.σ.sort (· ≤ ·)).reverse; let s := c.σ.card
  let E := evenPartsOfDescList L; let O := oddPartsOfγ c.γ s
  have hL_coe : (L : Multiset ℕ) = c.σ := by simp [L]
  have hL_len : L.length = s := by simp [L, s]
  have hL_pair : L.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Multiset.pairwise_sort c.σ _)
  have hL_odd : ∀ y ∈ L, 1 ≤ y ∧ y % 2 = 1 := fun y hy ↦
    c.σ_parts y (hL_coe ▸ Multiset.mem_coe.mpr hy)
  ⟨{ parts := E + O
     parts_pos := fun hz ↦ (Multiset.mem_add.mp hz).elim (fun h ↦ (mem_evenParts h).1)
       fun h ↦ by have := (mem_oddPartsOfγ c.γ_parts h).1; omega
     parts_sum := by
       have hL_sum : L.sum = c.σ.sum := by rw [← Multiset.sum_coe, hL_coe]
       rw [Multiset.sum_add, evenParts_sum hL_pair, hL_sum, oddPartsOfγ_sum]
       have hρ : c.ρ.sum = 2 * c.γ.card * s := c.ρ_sum_eq
       have hmul : 4 * c.γ.card * s = 2 * (2 * c.γ.card * s) := by ring
       have := c.sum_eq; omega }, by
    rw [isEOStarPartition_iff]; refine ⟨fun e he o ho heven hodd ↦ ?_, fun x ↦ ?_⟩
    · have heE := (Multiset.mem_add.mp he).resolve_right fun heO ↦
        Nat.not_even_iff_odd.mpr (mem_oddPartsOfγ c.γ_parts heO).2 heven
      have hoO := (Multiset.mem_add.mp ho).resolve_left fun hoE ↦
        Nat.not_even_iff_odd.mpr hodd (mem_evenParts hoE).2.1
      have := hL_len ▸ (mem_evenParts heE).2.2; have := (mem_oddPartsOfγ c.γ_parts hoO).1; omega
    · rw [Multiset.count_add]
      by_cases hx : Even x
      · rw [oddPartsOfγ_count_of_even c.γ_parts hx, add_zero,
          odd_count_evenParts_iff hL_pair hL_odd]
        refine and_congr_right fun _ ↦ and_congr ?_ ?_
        · simp only [Multiset.mem_add]
          exact ⟨Or.inl, fun h ↦ h.resolve_right fun hxO ↦
            Nat.not_even_iff_odd.mpr (mem_oddPartsOfγ c.γ_parts hxO).2 hx⟩
        · exact ⟨fun h e he hev ↦ h e ((Multiset.mem_add.mp he).resolve_right fun heO ↦
            Nat.not_even_iff_odd.mpr (mem_oddPartsOfγ c.γ_parts heO).2 hev),
            fun h e heE ↦ h e (Multiset.mem_add.mpr (Or.inl heE)) (mem_evenParts heE).2.1⟩
      · simp only [hx, false_and, iff_false, Nat.not_odd_iff_even]
        dsimp only [O]; rw [evenParts_count]
        rw [ite_eq_right_iff.mpr fun h : 0 < x ∧ Even x ↦ absurd h.2 hx, zero_add,
          oddPartsOfγ, Multiset.count_add]
        exact ⟨_, rfl⟩⟩

private def maxEvenHalf (P : Multiset ℕ) : ℕ :=
  if h : (P.toFinset.filter Even).Nonempty then ((P.toFinset.filter Even).max' h) / 2 else 0
private def γOfPartitionParts (P : Multiset ℕ) (s : ℕ) : Multiset ℕ :=
  (P.toFinset.filter Odd).val.bind fun y ↦ Multiset.replicate (P.count y / 2) (y - 2 * s)
private def σListOfPartitionParts (P : Multiset ℕ) (s : ℕ) : List ℕ :=
  List.ofFn fun i : Fin s ↦ ∑ j ∈ Finset.Ico i.1 s, P.count (2 * (j + 1))

private lemma σList_getD (P : Multiset ℕ) (s j : ℕ) :
    (σListOfPartitionParts P s).getD j 0 = ∑ m ∈ Finset.Ico j s, P.count (2 * (m + 1)) := by
  by_cases hj : j < s
  · rw [getD_of_lt (by simp [σListOfPartitionParts, hj])]; simp [σListOfPartitionParts]
  · have hle := Nat.le_of_not_lt hj
    rw [getD_zero_of_le (by simp [σListOfPartitionParts, hle]), Finset.Ico_eq_empty_of_le hle,
      Finset.sum_empty]

private lemma mem_γOfPartitionParts {P : Multiset ℕ} {s x : ℕ}
    (hodd_lb : ∀ y ∈ P, Odd y → 2 * s + 1 ≤ y) (hx : x ∈ γOfPartitionParts P s) :
    1 ≤ x ∧ x % 2 = 1 := by
  rw [γOfPartitionParts, Multiset.mem_bind] at hx; obtain ⟨y, hy, hmem⟩ := hx
  rw [Finset.mem_val, Finset.mem_filter, Multiset.mem_toFinset] at hy
  have : x = y - 2 * s := (Multiset.mem_replicate.mp hmem).2
  have := hodd_lb y hy.1 hy.2; have := Nat.odd_iff.mp hy.2; omega

private lemma γOfPartitionParts_count {P : Multiset ℕ} {s x : ℕ}
    (hodd_lb : ∀ y ∈ P, Odd y → 2 * s + 1 ≤ y) (hxmod : x % 2 = 1) :
    (γOfPartitionParts P s).count x = P.count (x + 2 * s) / 2 := by
  rw [γOfPartitionParts, Multiset.count_bind]
  change ∑ y ∈ P.toFinset.filter Odd,
    (Multiset.replicate (P.count y / 2) (y - 2 * s)).count x = P.count (x + 2 * s) / 2
  by_cases hmem : x + 2 * s ∈ P
  · have hfin : x + 2 * s ∈ P.toFinset.filter Odd :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, Nat.odd_iff.mpr (by omega)⟩
    refine (Finset.sum_eq_single (x + 2 * s) (fun y hy hne ↦ ?_)
      (fun habs ↦ absurd hfin habs)).trans
      (by rw [Nat.add_sub_cancel, Multiset.count_replicate_self])
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hy; have := hodd_lb y hy.1 hy.2
    rw [Multiset.count_replicate]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [Multiset.count_eq_zero.mpr hmem, Nat.zero_div]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hy
    have : y ≠ x + 2 * s := fun heq ↦ hmem (heq ▸ hy.1); have := hodd_lb y hy.1 hy.2
    rw [Multiset.count_replicate]; exact ite_eq_right_iff.mpr fun h ↦ by omega

private lemma maxEvenHalf_spec {m : ℕ} (p : Nat.Partition m) (hp : IsEOStarPartition p) :
    (∀ e ∈ p.parts, Even e → e ≤ 2 * maxEvenHalf p.parts) ∧
    (∀ y ∈ p.parts, Odd y → 2 * maxEvenHalf p.parts + 1 ≤ y) ∧
    (0 < maxEvenHalf p.parts → 2 * maxEvenHalf p.parts ∈ p.parts) := by
  unfold maxEvenHalf; split_ifs with hne
  · set M := (p.parts.toFinset.filter Even).max' hne
    have hMf := Finset.max'_mem (p.parts.toFinset.filter Even) hne
    rw [Finset.mem_filter, Multiset.mem_toFinset] at hMf
    have h2s : 2 * (M / 2) = M := by
      have := p.parts_pos hMf.1; have := Nat.even_iff.mp hMf.2; omega
    exact ⟨fun e he hev ↦ h2s.symm ▸ Finset.le_max' _ e
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr he, hev⟩),
      fun y hy hodd ↦ by have := hp.1 M hMf.1 y hy hMf.2 hodd; omega, fun _ ↦ h2s.symm ▸ hMf.1⟩
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun e he hev ↦ ?_, fun y hy _ ↦ by have := p.parts_pos hy; omega, by omega⟩
    have hm := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr he, hev⟩
    rw [hne] at hm; simp at hm

private lemma σList_pairwise (P : Multiset ℕ) (s : ℕ) :
    (σListOfPartitionParts P s).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  simp only [σListOfPartitionParts, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
  exact Finset.sum_le_sum_of_subset fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega

private lemma σList_parts {m : ℕ} (p : Nat.Partition m) (hp : IsEOStarPartition p)
    {y : ℕ} (hy : y ∈ σListOfPartitionParts p.parts (maxEvenHalf p.parts)) :
    1 ≤ y ∧ y % 2 = 1 := by
  obtain ⟨heven_ub, -, hs_mem⟩ := maxEvenHalf_spec p hp
  set P := p.parts; set s := maxEvenHalf P
  rw [σListOfPartitionParts, List.mem_ofFn] at hy; obtain ⟨⟨i, hi⟩, rfl⟩ := hy
  have h2s_mem : 2 * s ∈ P := hs_mem (by omega)
  have hodd_top : Odd (P.count (2 * s)) := (hp.2 (2 * s)).mpr ⟨⟨s, by ring⟩, h2s_mem, heven_ub⟩
  have hsplit : Finset.Ico i s = insert (s - 1) (Finset.Ico i (s - 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), (by omega : 2 * (s - 1 + 1) = 2 * s)]
  have heven_rest : Even (∑ j ∈ Finset.Ico i (s - 1), P.count (2 * (j + 1))) := by
    refine even_sum_finset _ _ fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj; rw [← Nat.not_odd_iff_even, hp.2]
    rintro ⟨-, -, hmax⟩; have := hmax (2 * s) h2s_mem ⟨s, by ring⟩; omega
  have hodd_sum := hodd_top.add_even heven_rest
  have := Nat.odd_iff.mp hodd_top; exact ⟨by omega, Nat.odd_iff.mp hodd_sum⟩

private lemma evenParts_σList {m : ℕ} (p : Nat.Partition m) (hp : IsEOStarPartition p) :
    evenPartsOfDescList (σListOfPartitionParts p.parts (maxEvenHalf p.parts)) =
      p.parts.filter Even := by
  obtain ⟨heven_ub, -, -⟩ := maxEvenHalf_spec p hp
  set P := p.parts; set s := maxEvenHalf P
  ext x; rw [evenParts_count, Multiset.count_filter]; split_ifs with h1 h2 h2
  · rw [σList_getD, σList_getD]; have hev := Nat.even_iff.mp h1.2
    by_cases hks : x / 2 - 1 < s
    · have hIco : Finset.Ico (x / 2 - 1) s = insert (x / 2 - 1) (Finset.Ico (x / 2) s) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp; omega), (by omega : 2 * (x / 2 - 1 + 1) = x)]; omega
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega),
        Finset.sum_empty]
      exact (Multiset.count_eq_zero.mpr fun hm ↦ by have := heven_ub _ hm h2; omega).symm
  · exact absurd h1.2 h2
  · have : ¬ 0 < x := fun hp0 ↦ h1 ⟨hp0, h2⟩; obtain rfl : x = 0 := by omega
    exact (Multiset.count_eq_zero.mpr fun h0 ↦ Nat.lt_irrefl 0 (p.parts_pos h0)).symm
  · rfl

private lemma oddParts_γOfParts {m : ℕ} (p : Nat.Partition m) (hp : IsEOStarPartition p) :
    oddPartsOfγ (γOfPartitionParts p.parts (maxEvenHalf p.parts)) (maxEvenHalf p.parts) =
      p.parts.filter Odd := by
  obtain ⟨-, hodd_lb, -⟩ := maxEvenHalf_spec p hp
  set P := p.parts; set s := maxEvenHalf P
  have hγ_parts : ∀ x ∈ γOfPartitionParts P s, 1 ≤ x ∧ x % 2 = 1 :=
    fun _ hx ↦ mem_γOfPartitionParts hodd_lb hx
  ext z; by_cases hz : Even z
  · rw [oddPartsOfγ_count_of_even hγ_parts hz, Multiset.count_filter,
      ite_eq_right_iff.mpr fun h ↦ absurd hz (Nat.not_even_iff_odd.mpr h)]
  · have hz_odd : Odd z := Nat.not_even_iff_odd.mp hz
    rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ absurd hz_odd h]
    by_cases hlb : 2 * s + 1 ≤ z
    · have hzeq : z = (z - 2 * s) + 2 * s := by omega
      have hxmod : (z - 2 * s) % 2 = 1 := by have := Nat.odd_iff.mp hz_odd; omega
      rw [hzeq, oddPartsOfγ_count_shift, γOfPartitionParts_count hodd_lb hxmod, ← hzeq]
      obtain ⟨c, hc⟩ := hp.even_count_of_odd hz_odd; rw [hc]; omega
    · rw [Multiset.count_eq_zero.mpr fun hm ↦ hlb (mem_oddPartsOfγ hγ_parts hm).1,
        Multiset.count_eq_zero.mpr fun hm ↦ hlb (hodd_lb z hm hz_odd)]

private def eoStarToCopartition {n : ℕ}
    (p : { p : Nat.Partition (2 * n) // IsEOStarPartition p }) : Copartition 1 1 2 n :=
  let P := p.1.parts; let s := maxEvenHalf P; let L := σListOfPartitionParts P s
  let γ : Multiset ℕ := γOfPartitionParts P s; let σ : Multiset ℕ := L
  { γ := γ, σ := σ
    ρ := if γ.card = 0 ∨ σ.card = 0 then 0 else Multiset.replicate σ.card (2 * γ.card)
    γ_parts := fun _ hx ↦ mem_γOfPartitionParts (maxEvenHalf_spec p.1 p.2).2.1 hx
    σ_parts := fun _ hy ↦ σList_parts p.1 p.2 (Multiset.mem_coe.mp hy)
    ρ_eq := rfl, nonempty_σ_of_zero := fun _ ↦ by omega, nonempty_γ_of_zero := fun _ ↦ by omega
    sum_eq := by
      have hE : (P.filter Even).sum = 2 * σ.sum := by
        rw [← evenParts_σList p.1 p.2, evenParts_sum (σList_pairwise P s), Multiset.sum_coe]
      have hO : (P.filter Odd).sum = 2 * γ.sum + 4 * γ.card * s := by
        rw [← oddParts_γOfParts p.1 p.2, oddPartsOfγ_sum]
      have hσc : σ.card = s := by simp [σ, L, σListOfPartitionParts]
      have hρ : (if γ.card = 0 ∨ σ.card = 0 then (0 : Multiset ℕ)
          else Multiset.replicate σ.card (2 * γ.card)).sum = 2 * γ.card * s := by
        rw [hσc]; split_ifs with h0
        · rcases h0 with h0 | h0 <;> simp [h0]
        · simp [Nat.mul_comm]
      have hmul : 4 * γ.card * s = 2 * (2 * γ.card * s) := by ring
      have hPs : (P.filter Even).sum + (P.filter Odd).sum = 2 * n := by
        rw [← Multiset.sum_add, Multiset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd.symm,
          Multiset.filter_add_not, p.1.parts_sum]
      omega }

/-- Explicit combinatorial equivalence between `(1, 1, 2)`-copartitions of `n` and
$\mathscr{EO}^*$-partitions of `2 * n`. -/
noncomputable def copartitionOneOneTwoEquivEOStar (n : ℕ) :
    Copartition 1 1 2 n ≃ { p : Nat.Partition (2 * n) // IsEOStarPartition p } where
  toFun := copartitionToEOStar
  invFun := eoStarToCopartition
  left_inv c := by
    set p := copartitionToEOStar c; set L := (c.σ.sort (· ≤ ·)).reverse
    obtain ⟨heven_ub, hodd_lb_p, hs_mem⟩ := maxEvenHalf_spec p.1 p.2
    have hL_coe : (L : Multiset ℕ) = c.σ := by simp [L]
    have hL_len : L.length = c.σ.card := by simp [L]
    have hL_pair : L.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Multiset.pairwise_sort c.σ _)
    have hL_odd : ∀ y ∈ L, 1 ≤ y ∧ y % 2 = 1 := fun y hy ↦
      c.σ_parts y (hL_coe ▸ Multiset.mem_coe.mpr hy)
    have hs : maxEvenHalf p.1.parts = c.σ.card := by
      apply le_antisymm
      · by_cases hs' : 0 < maxEvenHalf p.1.parts
        · have hm : 2 * maxEvenHalf p.1.parts ∈ evenPartsOfDescList L + oddPartsOfγ c.γ c.σ.card :=
            hs_mem hs'
          have hmE := (Multiset.mem_add.mp hm).resolve_right fun hmO ↦
            Nat.not_even_iff_odd.mpr (mem_oddPartsOfγ c.γ_parts hmO).2 ⟨_, two_mul _⟩
          have := hL_len ▸ (mem_evenParts hmE).2.2; omega
        · omega
      · by_cases hc : 0 < c.σ.card
        · have htop : 2 * L.length ∈ p.1.parts :=
            Multiset.mem_add.mpr (Or.inl (two_mul_len_mem hL_odd (hL_len ▸ hc)))
          have := heven_ub _ htop ⟨L.length, two_mul _⟩; omega
        · omega
    have hγ_eq : (eoStarToCopartition p).γ = c.γ := by
      change γOfPartitionParts (evenPartsOfDescList L + oddPartsOfγ c.γ c.σ.card)
        (maxEvenHalf p.1.parts) = c.γ; rw [hs]
      have hodd_lb :
          ∀ y ∈ evenPartsOfDescList L + oddPartsOfγ c.γ c.σ.card, Odd y → 2 * c.σ.card + 1 ≤ y :=
        fun y hy hodd ↦ by simpa [hs] using hodd_lb_p y hy hodd
      ext x; by_cases hx : 1 ≤ x ∧ x % 2 = 1
      · rw [γOfPartitionParts_count hodd_lb hx.2, Multiset.count_add, evenParts_count]
        rw [ite_eq_right_iff.mpr fun h : 0 < x + 2 * c.σ.card ∧ Even (x + 2 * c.σ.card) ↦ by
          have := Nat.even_iff.mp h.2; omega, zero_add, oddPartsOfγ_count_shift]; omega
      · rw [Multiset.count_eq_zero.mpr fun hm ↦ hx (mem_γOfPartitionParts hodd_lb hm),
          Multiset.count_eq_zero.mpr fun hm ↦ hx (c.γ_parts x hm)]
    have hσ_eq : (eoStarToCopartition p).σ = c.σ := by
      have hL_eq : σListOfPartitionParts p.1.parts (maxEvenHalf p.1.parts) = L := by
        rw [hs]; refine List.ext_getElem (by simp [σListOfPartitionParts, hL_len]) fun i _ hi2 ↦ ?_
        simp only [σListOfPartitionParts, List.getElem_ofFn]
        have hcongr : ∑ j ∈ Finset.Ico i c.σ.card, p.1.parts.count (2 * (j + 1)) =
            ∑ j ∈ Finset.Ico i L.length, (L.getD j 0 - L.getD (j + 1) 0) := by
          rw [hL_len]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (evenPartsOfDescList L + oddPartsOfγ c.γ c.σ.card).count (2 * (j + 1)) = _
          rw [Multiset.count_add, oddPartsOfγ_count_of_even c.γ_parts ⟨j + 1, by ring⟩, add_zero,
            evenParts_count]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, ⟨j + 1, by ring⟩⟩ h,
            (by omega : 2 * (j + 1) / 2 - 1 = j), (by omega : 2 * (j + 1) / 2 = j + 1)]
        rw [hcongr, sum_Ico_sub (getD_antitone hL_pair) (Nat.le_of_lt hi2), getD_of_lt hi2,
          getD_zero_of_le le_rfl, Nat.sub_zero]
      change (σListOfPartitionParts p.1.parts (maxEvenHalf p.1.parts) : Multiset ℕ) = c.σ
      rw [hL_eq, hL_coe]
    exact Copartition.ext hγ_eq (by rw [(eoStarToCopartition p).ρ_eq, c.ρ_eq, hγ_eq, hσ_eq]) hσ_eq
  right_inv p := by
    apply Subtype.ext; ext x
    set P := p.1.parts; set s := maxEvenHalf P; set L := σListOfPartitionParts P s
    have hsort : ((L : Multiset ℕ).sort (· ≤ ·)).reverse = L := by
      have hperm : List.Perm ((L : Multiset ℕ).sort (· ≤ ·)) L.reverse := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_reverse]
      rw [hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
        (List.pairwise_reverse.mpr (σList_pairwise P s)), List.reverse_reverse]
    have hparts : (copartitionToEOStar (eoStarToCopartition p)).1.parts = P := by
      change evenPartsOfDescList (((L : Multiset ℕ).sort (· ≤ ·)).reverse) +
        oddPartsOfγ (γOfPartitionParts P s) (L : Multiset ℕ).card = P
      have hcard : (L : Multiset ℕ).card = s := by simp [L, σListOfPartitionParts]
      rw [hsort, hcard, evenParts_σList p.1 p.2, oddParts_γOfParts p.1 p.2,
        Multiset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd.symm, Multiset.filter_add_not]
    rw [hparts]

/-- The number $cp_{1,1,2}(n)$ of $(1, 1, 2)$-copartitions of $n$ equals $\mathscr{EO}^*(2n)$. -/
theorem cp_one_one_two_eq_eoStar (n : ℕ) : cp 1 1 2 n = eoStar (2 * n) := by
  rw [cp_def, eoStar_eq_natCard]
  exact Nat.card_congr (copartitionOneOneTwoEquivEOStar n)

/-! ### Exact benchmark evaluations -/

private lemma eoStar_two_mul_of_count {n k : ℕ} (h : copartitionCount 1 1 2 n = k) :
    eoStar (2 * n) = k := by
  rw [← cp_one_one_two_eq_eoStar, cp_eq_copartitionCount 1 1 2 n (by omega), h]

/-- Exact value $\mathscr{EO}^*(0) = 1$. -/
theorem eoStar_zero : eoStar 0 = 1 := eoStar_two_mul_of_count (n := 0) (by decide)
/-- Exact value $\mathscr{EO}^*(2) = 2$. -/
theorem eoStar_two : eoStar 2 = 2 := eoStar_two_mul_of_count (n := 1) (by decide)
/-- Exact value $\mathscr{EO}^*(4) = 2$. -/
theorem eoStar_four : eoStar 4 = 2 := eoStar_two_mul_of_count (n := 2) (by decide)
/-- Exact value $\mathscr{EO}^*(6) = 4$. -/
theorem eoStar_six : eoStar 6 = 4 := eoStar_two_mul_of_count (n := 3) (by decide)
/-- Exact value $\mathscr{EO}^*(8) = 5$. -/
theorem eoStar_eight : eoStar 8 = 5 := eoStar_two_mul_of_count (n := 4) (by decide)

end Papers.arxiv_2303_13376
