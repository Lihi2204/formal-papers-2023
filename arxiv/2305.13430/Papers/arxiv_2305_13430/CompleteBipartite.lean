module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Esther Conrad, "Introduction
   to Robust Power Domination", arXiv:2305.13430 (v1), https://arxiv.org/abs/2305.13430.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13430.UniformBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Robust Power Domination of Complete Bipartite Graphs

This module formalizes Section 4 (*Complete bipartite graphs*) of Bjorkman and Conrad,
*Introduction to Robust Power Domination* (`arXiv:2305.13430v1`), including:

- the power dominating set characterization for `K_{n,m}`
  (`isPowerDominatingSet_completeBipartiteGraph_cases`, Observation 4.1, using
  `SimpleGraph.isPowerDominatingSet_completeBipartiteGraph_iff`);
- the Reverse Pigeonhole Principle (`reverse_pigeonhole`, Remark 4.2);
- exact values for `K_{3,3}` (`robustPowerDominationNumber_K33`, Theorem 4.3) and for `K_{3,m}`
  with `m ≥ ⌊k / 3⌋ + 3` (`robustPowerDominationNumber_K3m`, Theorem 4.4);
- general lower and upper bounds for `K_{n,m}` with `m ≥ n ≥ 4`
  (`robustPowerDominationNumber_completeBipartiteGraph_ge`, Theorem 4.5;
  `robustPowerDominationNumber_completeBipartiteGraph_le`, Theorem 4.6), together with the strict
  inequality example `γ̈_P^4(K_{4,6}) > 7` (`robustPowerDominationNumber_K46_four_gt_seven`);
- the exact formula for balanced complete bipartite graphs `K_{n,n}` with `n ≥ 4`
  (`robustPowerDominationNumber_completeBipartiteGraph_balanced`, Corollary 4.7).
-/

public section

namespace Papers.arxiv_2305_13430

open SimpleGraph

/-! ### Observation 4.1 and Remark 4.2 (Reverse Pigeonhole Principle) -/

/-- **Observation 4.1** (`obs:bip_pow_set`): any power dominating set of `K_{n,m}` contains at
least one vertex from each part, at least `n - 1` vertices from the left part, or at least `m - 1`
vertices from the right part. -/
theorem isPowerDominatingSet_completeBipartiteGraph_cases {n m : ℕ}
    {S : Set (Fin n ⊕ Fin m)}
    (hS : (completeBipartiteGraph (Fin n) (Fin m)).IsPowerDominatingSet S) :
    ((∃ x : Fin n, Sum.inl x ∈ S) ∧ (∃ y : Fin m, Sum.inr y ∈ S)) ∨
      n - 1 ≤ (S ∩ Set.range Sum.inl).ncard ∨
      m - 1 ≤ (S ∩ Set.range Sum.inr).ncard := by
  by_cases hn : 2 ≤ n
  · by_cases hm : 2 ≤ m
    · exact (isPowerDominatingSet_completeBipartiteGraph_iff hn hm S).mp hS
    · exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inl (by omega))

/-- **Remark 4.2** (`rem:rev_pigeonhole`, Reverse Pigeonhole Principle): if at most `k` objects are
distributed among a nonempty finite family of bins, some bin receives at most `⌊k / |ι|⌋`. -/
theorem reverse_pigeonhole {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℕ) (k : ℕ)
    (hsum : ∑ i : ι, f i ≤ k) :
    ∃ i : ι, f i ≤ k / Fintype.card ι := by
  by_contra h
  push Not at h
  have hge : ∀ i : ι, k / Fintype.card ι + 1 ≤ f i := fun i ↦ h i
  have hsum_ge : ∑ _i : ι, (k / Fintype.card ι + 1) ≤ ∑ i : ι, f i :=
    Finset.sum_le_sum fun i _ ↦ hge i
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_add, mul_one] at hsum_ge
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hdiv : Fintype.card ι * (k / Fintype.card ι) + k % Fintype.card ι = k :=
    Nat.div_add_mod k (Fintype.card ι)
  have hmod : k % Fintype.card ι < Fintype.card ι := Nat.mod_lt k hpos
  omega

private lemma reverse_pigeonhole_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℕ) (k : ℕ) (hsum : ∑ i ∈ s, f i ≤ k) :
    ∃ i ∈ s, f i ≤ k / s.card := by
  have _ : Nonempty {x // x ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  have hsum' : ∑ i : {x // x ∈ s}, f i.1 ≤ k := by
    rw [Finset.univ_eq_attach, Finset.sum_attach]
    exact hsum
  obtain ⟨⟨i, hi⟩, hle⟩ := reverse_pigeonhole (fun i : {x // x ∈ s} ↦ f i.1) k hsum'
  rw [Fintype.card_coe] at hle
  exact ⟨i, hi, hle⟩

/-! ### Private multiset, bipartite-side, and arithmetic helpers -/

private lemma multiset_card_eq_sum_count {V : Type*} [Fintype V] [DecidableEq V]
    (S : Multiset V) : S.card = ∑ v : V, S.count v := by
  rw [← Multiset.toFinset_sum_count_eq S]
  apply Finset.sum_subset (Finset.subset_univ S.toFinset)
  intro v _ hv
  exact Multiset.count_eq_zero.mpr (fun h ↦ hv (Multiset.mem_toFinset.mpr h))

private lemma multiset_filter_card_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (S : Multiset V) (p : V → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ v : V, if p v then S.count v else 0 := by
  rw [multiset_card_eq_sum_count]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Multiset.count_filter]

private lemma multiset_card_filter_eq {V : Type*} [DecidableEq V] (S : Multiset V) (v : V) :
    (S.filter (· = v)).card = S.count v := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.filter_cons, Multiset.count_cons]
    by_cases hav : a = v
    · subst hav; simp [ih]
    · have hva : v ≠ a := Ne.symm hav
      simp [hav, hva, ih]

private lemma multiset_filter_ne_card {V : Type*} [DecidableEq V] (S : Multiset V) (v : V) :
    (S.filter (· ≠ v)).card + S.count v = S.card := by
  have h := Multiset.filter_add_not (fun w : V ↦ w ≠ v) S
  have hcard : (S.filter (· ≠ v)).card + (S.filter (fun w : V ↦ ¬ w ≠ v)).card = S.card := by
    rw [← Multiset.card_add, h]
  have heq : (S.filter (fun w : V ↦ ¬ w ≠ v)).card = S.count v := by
    have hfilt : S.filter (fun w : V ↦ ¬ w ≠ v) = S.filter (· = v) := by
      congr 1; ext w; simp
    rw [hfilt, multiset_card_filter_eq]
  omega

private lemma exists_le_card_eq_of_le {α : Type*} {S A : Multiset α} {r : ℕ}
    (hAS : A ≤ S) (hAr : A.card ≤ r) (hrS : r ≤ S.card) :
    ∃ F : Multiset α, A ≤ F ∧ F ≤ S ∧ F.card = r := by
  classical
  have hrem : r - A.card ≤ (S - A).card := by
    rw [Multiset.card_sub hAS]
    omega
  obtain ⟨D, R, hDR, hDc⟩ := exists_add_eq_card_eq hrem
  refine ⟨A + D, Multiset.le_add_right A D, ?_, ?_⟩
  · calc A + D ≤ A + (D + R) := add_le_add_right (Multiset.le_add_right D R) A
      _ = A + (S - A) := by rw [hDR]
      _ = S := add_tsub_cancel_of_le hAS
  · rw [Multiset.card_add, hDc]
    omega

private def mkMultiset {V : Type*} [Fintype V] (f : V → ℕ) : Multiset V :=
  (Finset.univ : Finset V).val.bind (fun v ↦ Multiset.replicate (f v) v)

private lemma mkMultiset_count {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℕ) (v : V) :
    (mkMultiset f).count v = f v := by
  have hcb : (mkMultiset f).count v = ∑ w : V, (Multiset.replicate (f w) w).count v := by
    rw [mkMultiset, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
  rw [hcb, Finset.sum_eq_single v]
  · simp [Multiset.count_replicate_self]
  · intro w _ hwv
    simp [Multiset.count_replicate, hwv]
  · intro h; exact absurd (Finset.mem_univ v) h

private lemma mkMultiset_card {V : Type*} [Fintype V] (f : V → ℕ) :
    (mkMultiset f).card = ∑ v : V, f v := by
  rw [mkMultiset, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
  simp

private def countLeft {a b : ℕ} (S : Multiset (Fin a ⊕ Fin b)) : ℕ :=
  ∑ x : Fin a, S.count (Sum.inl x)

private def countRight {a b : ℕ} (S : Multiset (Fin a ⊕ Fin b)) : ℕ :=
  ∑ y : Fin b, S.count (Sum.inr y)

private lemma countLeft_add_countRight {a b : ℕ} (S : Multiset (Fin a ⊕ Fin b)) :
    countLeft S + countRight S = S.card := by
  rw [multiset_card_eq_sum_count S, Fintype.sum_sum_type]
  rfl

private lemma filter_isLeft_card {a b : ℕ} (S : Multiset (Fin a ⊕ Fin b)) :
    (S.filter (fun v ↦ v.isLeft = true)).card = countLeft S := by
  rw [multiset_filter_card_eq_sum, Fintype.sum_sum_type]
  simp [countLeft]

private lemma filter_not_isLeft_card {a b : ℕ} (S : Multiset (Fin a ⊕ Fin b)) :
    (S.filter (fun v ↦ ¬ v.isLeft = true)).card = countRight S := by
  rw [multiset_filter_card_eq_sum, Fintype.sum_sum_type]
  simp [countRight]

private def completeBipartiteGraph_comm (a b : ℕ) :
    completeBipartiteGraph (Fin a) (Fin b) ≃g completeBipartiteGraph (Fin b) (Fin a) where
  toEquiv := Equiv.sumComm (Fin a) (Fin b)
  map_rel_iff' := by
    rintro (x | y) (x' | y') <;> simp [completeBipartiteGraph]

private lemma int_floor_nat_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ⌊(a : ℝ) / (b : ℕ)⌋ = ((a / b : ℕ) : ℤ) := by
  have hbR : (0 : ℝ) < (b : ℕ) := Nat.cast_pos.mpr hb
  rw [Int.floor_eq_iff, le_div_iff₀ hbR, div_lt_iff₀ hbR]
  constructor
  · rw [Int.cast_natCast, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.div_mul_le_self a b)
  · rw [Int.cast_natCast, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul]
    exact Nat.cast_lt.mpr (by rw [mul_comm]; exact Nat.lt_mul_div_succ a hb)

private lemma sum_fin_ite_le (d i q : ℕ) (hi : i + 1 ≤ d) :
    ∑ x : Fin d, (if x.1 ≤ i then q + 1 else q) = q * d + (i + 1) := by
  have hsplit : ∀ x : Fin d, (if x.1 ≤ i then q + 1 else q) = q + (if x.1 ≤ i then 1 else 0) := by
    intro x; split_ifs <;> rfl
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hcard : (Finset.univ.filter (fun x : Fin d ↦ x.1 ≤ i)).card = i + 1 := by
    have heq : (Finset.univ.filter (fun x : Fin d ↦ x.1 ≤ i)).image Fin.val =
        Finset.range (i + 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩; omega
      · intro hk; exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
  rw [hcard, mul_comm]

private lemma not_isPowerDominatingSet_of_sub_inr_avoid_pair {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    {T : Set (Fin a ⊕ Fin b)} {y₁ y₂ : Fin b} (hne : y₁ ≠ y₂)
    (hsub : ∀ w ∈ T, ∃ y : Fin b, w = Sum.inr y ∧ y ≠ y₁ ∧ y ≠ y₂) :
    ¬ (completeBipartiteGraph (Fin a) (Fin b)).IsPowerDominatingSet T := by
  intro hPDS
  rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)] at hPDS
  rcases hPDS with ⟨⟨x, hx⟩, _⟩ | hX | hY
  · obtain ⟨y, heq, _, _⟩ := hsub _ hx
    nomatch heq
  · have hempty : T ∩ Set.range Sum.inl = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hw ⟨x, rfl⟩
      obtain ⟨y, heq, _, _⟩ := hsub _ hw
      nomatch heq
    rw [hempty, Set.ncard_empty] at hX
    omega
  · let U : Finset (Fin b) := (Finset.univ.erase y₁).erase y₂
    have hUcard : U.card = b - 2 := by
      have hy₂ : y₂ ∈ Finset.univ.erase y₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y₂⟩
      rw [Finset.card_erase_of_mem hy₂, Finset.card_erase_of_mem (Finset.mem_univ y₁),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hTsub : T ∩ Set.range Sum.inr ⊆ Sum.inr '' (U : Set (Fin b)) := by
      rintro w ⟨hw, _⟩
      obtain ⟨y, rfl, hy₁, hy₂⟩ := hsub _ hw
      exact ⟨y, by simp [U, hy₁, hy₂], rfl⟩
    have hle := Set.ncard_le_ncard hTsub (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset, hUcard] at hle
    omega

/-! ### Theorem 4.3: `K_{3,3}` -/

private lemma robustPowerDominationNumber_K33_mul_five_ge (q : ℕ) :
    6 * q + 2 ≤ robustPowerDominationNumber (completeBipartiteGraph (Fin 3) (Fin 3)) (5 * q) := by
  rw [le_robustPowerDominationNumber_iff]
  intro S hS
  by_contra hlt
  have hScard : S.card ≤ 6 * q + 1 := by omega
  have hsum_comp : ∑ v : Fin 3 ⊕ Fin 3, (S.card - S.count v) ≤ 30 * q + 5 := by
    have hadd : ∑ v : Fin 3 ⊕ Fin 3, (S.card - S.count v) + ∑ v : Fin 3 ⊕ Fin 3, S.count v =
        ∑ _v : Fin 3 ⊕ Fin 3, S.card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact Nat.sub_add_cancel (Multiset.count_le_card v S)
    rw [← multiset_card_eq_sum_count S, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, smul_eq_mul] at hadd
    omega
  obtain ⟨v, hv⟩ := reverse_pigeonhole (fun v : Fin 3 ⊕ Fin 3 ↦ S.card - S.count v)
    (30 * q + 5) hsum_comp
  have hcard6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
  rw [hcard6] at hv
  have hv5q : S.card - S.count v ≤ 5 * q := by omega
  let F : Multiset (Fin 3 ⊕ Fin 3) := S.filter (· ≠ v)
  have hFS : F ≤ S := Multiset.filter_le _ S
  have hFk : F.card ≤ 5 * q := by
    have := multiset_filter_ne_card S v
    dsimp only [F]
    omega
  have hPDS : (completeBipartiteGraph (Fin 3) (Fin 3)).IsPowerDominatingSet {w | w ∈ S - F} :=
    (isRobustPowerDominatingSet_iff_sub.mp hS) F hFS hFk
  have hsub : {w : Fin 3 ⊕ Fin 3 | w ∈ S - F} ⊆ ({v} : Set (Fin 3 ⊕ Fin 3)) := by
    intro w hw
    change w ∈ S - F at hw
    rw [Multiset.mem_sub] at hw
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    have hFc : F.count w = S.count w := by simp [F, hne]
    omega
  have hgp : (completeBipartiteGraph (Fin 3) (Fin 3)).powerDomNumber = 2 :=
    powerDomNumber_completeBipartiteGraph (by omega) (by omega)
  have h1 :=
    (completeBipartiteGraph (Fin 3) (Fin 3)).powerDomNumber_le_of_isPowerDominatingSet hPDS
  have h2 := Set.ncard_le_ncard hsub (Set.finite_singleton v)
  rw [Set.ncard_singleton] at h2
  omega

/-- **Theorem 4.3** (`thm:k33`): for all `k ≥ 0`, `γ̈_P^k(K_{3,3}) = k + ⌊k / 5⌋ + 2`. -/
theorem robustPowerDominationNumber_K33 (k : ℕ) :
    robustPowerDominationNumber (completeBipartiteGraph (Fin 3) (Fin 3)) k = k + k / 5 + 2 := by
  set G := completeBipartiteGraph (Fin 3) (Fin 3)
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [robustPowerDominationNumber_zero,
        powerDomNumber_completeBipartiteGraph (by omega) (by omega)]
    · have hgp : G.powerDomNumber = 2 :=
        powerDomNumber_completeBipartiteGraph (by omega) (by omega)
      have hs : maxUniformPowerDomSetSize G = 6 := maxUniformPowerDomSetSize_K33
      have hbound := robustPowerDominationNumber_le_ceil_uniform_of_eq_two (G := G) (k := k)
        hgp (by omega) hk
      rw [hs] at hbound
      have hsplit : ((6 : ℕ) : ℝ) * ((k : ℝ) + 1) / (((6 : ℕ) : ℝ) - 1) =
          (((k + 1 : ℤ) : ℝ) / (5 : ℕ)) + ((k + 1 : ℤ) : ℝ) := by
        push_cast; ring
      rw [hsplit, Int.ceil_add_intCast,
        ceil_div_eq_floor_sub_one_div_add_one (k + 1 : ℤ) (by omega : 0 < 5)] at hbound
      have hnum : ((((k + 1 : ℤ) : ℝ) - 1) / (5 : ℕ)) = (k : ℝ) / (5 : ℕ) := by
        push_cast; ring
      rw [hnum, int_floor_nat_div k (by omega : 0 < 5)] at hbound
      have hbound' : (robustPowerDominationNumber G k : ℤ) ≤ ((k + k / 5 + 2 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]; omega
      exact_mod_cast hbound'
  · have hq := robustPowerDominationNumber_K33_mul_five_ge (k / 5)
    have hadd := robustPowerDominationNumber_add_le G (5 * (k / 5)) (k % 5)
    have hdiv : 5 * (k / 5) + k % 5 = k := Nat.div_add_mod k 5
    rw [hdiv] at hadd
    dsimp only [G] at *
    omega

/-! ### Theorem 4.4: `K_{3,m}` for `m ≥ ⌊k / 3⌋ + 3` -/

private lemma robustPowerDominationNumber_K3m_mul_three_ge {q m : ℕ} (hm : q + 3 ≤ m) :
    4 * q + 2 ≤ robustPowerDominationNumber (completeBipartiteGraph (Fin 3) (Fin m)) (3 * q) := by
  have _ : Nonempty (Fin 3 ⊕ Fin m) := ⟨Sum.inl 0⟩
  rw [le_robustPowerDominationNumber_iff]
  intro S hS
  by_contra hlt
  have hScard : S.card ≤ 4 * q + 1 := by omega
  have hkS : 3 * q ≤ S.card := (isRobustPowerDominatingSet_iff_card_eq.mp hS).1
  let b : Fin 4 → ℕ := fun j ↦
    match j with
    | ⟨0, _⟩ => S.count (Sum.inl 0)
    | ⟨1, _⟩ => S.count (Sum.inl 1)
    | ⟨2, _⟩ => S.count (Sum.inl 2)
    | ⟨3, _⟩ => countRight S
  have hb_sum : ∑ j : Fin 4, b j = S.card := by
    rw [Fin.sum_univ_four]
    have hL : countLeft S = S.count (Sum.inl 0) + S.count (Sum.inl 1) + S.count (Sum.inl 2) := by
      simp [countLeft, Fin.sum_univ_three]
    have htot := countLeft_add_countRight S
    dsimp [b]
    omega
  have hb_le : ∀ j : Fin 4, b j ≤ S.card := by
    intro j
    have hsingle : b j ≤ ∑ i : Fin 4, b i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hsum_comp : ∑ j : Fin 4, (S.card - b j) ≤ 12 * q + 3 := by
    have hadd : ∑ j : Fin 4, (S.card - b j) + ∑ j : Fin 4, b j = ∑ _j : Fin 4, S.card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hb_le j)
    rw [hb_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
    omega
  obtain ⟨j, hj⟩ := reverse_pigeonhole (fun j : Fin 4 ↦ S.card - b j) (12 * q + 3) hsum_comp
  rw [Fintype.card_fin] at hj
  have hj3q : S.card - b j ≤ 3 * q := by omega
  have hkill_x : ∀ x : Fin 3, S.card - S.count (Sum.inl x) ≤ 3 * q → False := by
    intro x hx
    let F : Multiset (Fin 3 ⊕ Fin m) := S.filter (· ≠ Sum.inl x)
    have hFS : F ≤ S := Multiset.filter_le _ S
    have hFk : F.card ≤ 3 * q := by
      have := multiset_filter_ne_card S (Sum.inl x)
      dsimp only [F]
      omega
    have hPDS := (isRobustPowerDominatingSet_iff_sub.mp hS) F hFS hFk
    have hsub : {w : Fin 3 ⊕ Fin m | w ∈ S - F} ⊆ ({Sum.inl x} : Set (Fin 3 ⊕ Fin m)) := by
      intro w hw
      change w ∈ S - F at hw
      rw [Multiset.mem_sub] at hw
      by_contra hne
      rw [Set.mem_singleton_iff] at hne
      have hFc : F.count w = S.count w := by simp [F, hne]
      omega
    have hgp : (completeBipartiteGraph (Fin 3) (Fin m)).powerDomNumber = 2 :=
      powerDomNumber_completeBipartiteGraph (by omega) (by omega)
    have h1 :=
      (completeBipartiteGraph (Fin 3) (Fin m)).powerDomNumber_le_of_isPowerDominatingSet hPDS
    have h2 := Set.ncard_le_ncard hsub (Set.finite_singleton (Sum.inl x))
    rw [Set.ncard_singleton] at h2
    omega
  fin_cases j
  · exact hkill_x 0 hj3q
  · exact hkill_x 1 hj3q
  · exact hkill_x 2 hj3q
  · dsimp [b] at hj3q
    let A : Multiset (Fin 3 ⊕ Fin m) := S.filter (fun v ↦ v.isLeft = true)
    have hAS : A ≤ S := Multiset.filter_le _ S
    have hAc : A.card ≤ 3 * q := by
      rw [filter_isLeft_card]
      have := countLeft_add_countRight S
      omega
    obtain ⟨F, hAF, hFS, hFk⟩ := exists_le_card_eq_of_le hAS hAc hkS
    have hPDS := (isRobustPowerDominatingSet_iff_sub.mp hS) F hFS (le_of_eq hFk)
    have hnoL : ∀ x : Fin 3, Sum.inl x ∉ S - F := by
      intro x hx
      rw [Multiset.mem_sub] at hx
      have hle : A.count (Sum.inl x) ≤ F.count (Sum.inl x) := Multiset.count_le_of_le _ hAF
      have hAcx : A.count (Sum.inl x) = S.count (Sum.inl x) := by
        simp [A, Multiset.count_filter]
      omega
    rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)] at hPDS
    rcases hPDS with ⟨⟨x, hx⟩, _⟩ | hX | hY
    · exact hnoL x hx
    · have hempty : {w : Fin 3 ⊕ Fin m | w ∈ S - F} ∩ Set.range Sum.inl = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hw ⟨x, rfl⟩
        exact hnoL x hw
      rw [hempty, Set.ncard_empty] at hX
      omega
    · have h1 : ({w : Fin 3 ⊕ Fin m | w ∈ S - F} ∩ Set.range Sum.inr).ncard ≤
          ((S - F).toFinset : Set (Fin 3 ⊕ Fin m)).ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        rintro w ⟨hw, _⟩
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr hw)
      rw [Set.ncard_coe_finset] at h1
      have h2 : (S - F).toFinset.card ≤ (S - F).card := Multiset.toFinset_card_le _
      have h3 : (S - F).card = S.card - 3 * q := by rw [Multiset.card_sub hFS, hFk]
      omega

/-- **Theorem 4.4** (`thm:k3bgeqk/3+3`): for all `k ≥ 0` and `m ≥ ⌊k / 3⌋ + 3`,
`γ̈_P^k(K_{3,m}) = k + ⌊k / 3⌋ + 2`. -/
theorem robustPowerDominationNumber_K3m {k m : ℕ} (hm : k / 3 + 3 ≤ m) :
    robustPowerDominationNumber (completeBipartiteGraph (Fin 3) (Fin m)) k = k + k / 3 + 2 := by
  have _ : Nonempty (Fin 3 ⊕ Fin m) := ⟨Sum.inl 0⟩
  set G := completeBipartiteGraph (Fin 3) (Fin m)
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [robustPowerDominationNumber_zero,
        powerDomNumber_completeBipartiteGraph (by omega) (by omega)]
    · by_cases hm3 : m = 3
      · subst hm3
        have hk2 : k ≤ 2 := by omega
        have h33 := robustPowerDominationNumber_K33 k
        have hdiv : k / 5 = k / 3 := by omega
        dsimp only [G] at *
        omega
      · have hm4 : 4 ≤ m := by omega
        have hgp : G.powerDomNumber = 2 :=
          powerDomNumber_completeBipartiteGraph (by omega) (by omega)
        have hs : maxUniformPowerDomSetSize G = 4 := maxUniformPowerDomSetSize_K3m hm4
        have hbound := robustPowerDominationNumber_le_ceil_uniform_of_eq_two (G := G) (k := k)
          hgp (by omega) hk
        rw [hs] at hbound
        have hsplit : ((4 : ℕ) : ℝ) * ((k : ℝ) + 1) / (((4 : ℕ) : ℝ) - 1) =
            (((k + 1 : ℤ) : ℝ) / (3 : ℕ)) + ((k + 1 : ℤ) : ℝ) := by
          push_cast; ring
        rw [hsplit, Int.ceil_add_intCast,
          ceil_div_eq_floor_sub_one_div_add_one (k + 1 : ℤ) (by omega : 0 < 3)] at hbound
        have hnum : ((((k + 1 : ℤ) : ℝ) - 1) / (3 : ℕ)) = (k : ℝ) / (3 : ℕ) := by
          push_cast; ring
        rw [hnum, int_floor_nat_div k (by omega : 0 < 3)] at hbound
        have hbound' : (robustPowerDominationNumber G k : ℤ) ≤ ((k + k / 3 + 2 : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]; omega
        exact_mod_cast hbound'
  · have hq := robustPowerDominationNumber_K3m_mul_three_ge (q := k / 3) (m := m) hm
    have hadd := robustPowerDominationNumber_add_le G (3 * (k / 3)) (k % 3)
    have hdiv : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
    rw [hdiv] at hadd
    dsimp only [G] at *
    omega

/-! ### Theorem 4.5: Lower bound for `K_{n,m}` (`m ≥ n ≥ 4`) -/

private lemma bipartite_lower_side {a b n q i : ℕ}
    (ha : 4 ≤ a) (hn : 4 ≤ n) (hnb : n ≤ b) (hi : i ≤ n - 3)
    {S : Multiset (Fin a ⊕ Fin b)}
    (hS : IsRobustPowerDominatingSet (completeBipartiteGraph (Fin a) (Fin b))
      (q * (n + 2) + i) S)
    (hcard : S.card ≤ 2 * q * n + 2 * i + 1)
    (hside : countLeft S ≤ countRight S) : False := by
  have _ : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, by omega⟩⟩
  set k : ℕ := q * (n + 2) + i
  have h2qn : 2 * q * n = 2 * (q * n) := mul_assoc 2 q n
  rw [h2qn] at hcard
  have hkS : k ≤ S.card := (isRobustPowerDominatingSet_iff_card_eq.mp hS).1
  have htot := countLeft_add_countRight S
  let A : Multiset (Fin a ⊕ Fin b) := S.filter (fun v ↦ v.isLeft = true)
  have hAS : A ≤ S := Multiset.filter_le _ S
  have hAc : A.card ≤ q * n + i := by
    rw [filter_isLeft_card]
    omega
  have hr₁ : q * n + i ≤ S.card := by
    have : q * n + i ≤ k := by dsimp [k]; nlinarith
    omega
  obtain ⟨B, hAB, hBS, hBc⟩ := exists_le_card_eq_of_le hAS hAc hr₁
  set S₁ : Multiset (Fin a ⊕ Fin b) := S - B
  have hS₁_card : S₁.card ≤ q * n + i + 1 := by
    dsimp only [S₁]; rw [Multiset.card_sub hBS, hBc]; omega
  have hS₁_ge : 2 * q ≤ S₁.card := by
    rw [Multiset.card_sub hBS, hBc]
    have : q * n + i + 2 * q = k := by dsimp [k]; ring
    omega
  have hS₁_noL : ∀ x : Fin a, S₁.count (Sum.inl x) = 0 := by
    intro x
    rw [Multiset.count_sub]
    have hle : A.count (Sum.inl x) ≤ B.count (Sum.inl x) := Multiset.count_le_of_le _ hAB
    have hAx : A.count (Sum.inl x) = S.count (Sum.inl x) := by simp [A, Multiset.count_filter]
    omega
  have hS₁_sumR : ∑ y : Fin b, S₁.count (Sum.inr y) = S₁.card := by
    have h1 := countLeft_add_countRight S₁
    have hL0 : countLeft S₁ = 0 := Finset.sum_eq_zero fun x _ ↦ hS₁_noL x
    dsimp [countRight] at h1
    omega
  have _ : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  obtain ⟨y₁, hy₁_le⟩ := reverse_pigeonhole (fun y : Fin b ↦ S₁.count (Sum.inr y))
    (q * n + i + 1) (by omega)
  rw [Fintype.card_fin] at hy₁_le
  have hy₁_q : S₁.count (Sum.inr y₁) ≤ q := by
    have hdiv_mono : (q * n + i + 1) / b ≤ (q * n + i + 1) / n :=
      Nat.div_le_div_left hnb (by omega)
    have hdiv_eq : (q * n + i + 1) / n = q := by
      have : q * n + i + 1 = (i + 1) + n * q := by ring
      rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < n),
        Nat.div_eq_of_lt (by omega : i + 1 < n), zero_add]
    omega
  let A₁ : Multiset (Fin a ⊕ Fin b) := S₁.filter (· = Sum.inr y₁)
  have hA₁S₁ : A₁ ≤ S₁ := Multiset.filter_le _ S₁
  have hA₁c : A₁.card ≤ q := by
    dsimp only [A₁]
    rw [multiset_card_filter_eq]
    exact hy₁_q
  obtain ⟨B₁, hA₁B₁, hB₁S₁, hB₁c⟩ := exists_le_card_eq_of_le hA₁S₁ hA₁c (by omega : q ≤ S₁.card)
  set S₂ : Multiset (Fin a ⊕ Fin b) := S₁ - B₁
  have hS₂_card : S₂.card ≤ q * (n - 1) + i + 1 := by
    dsimp only [S₂]
    rw [Multiset.card_sub hB₁S₁, hB₁c]
    have : q * (n - 1) + q = q * n := by
      cases n with
      | zero => omega
      | succ n' => simp [Nat.mul_succ]
    omega
  have hS₂_noL : ∀ x : Fin a, S₂.count (Sum.inl x) = 0 := by
    intro x
    dsimp only [S₂]
    rw [Multiset.count_sub, hS₁_noL x, Nat.zero_sub]
  have hS₂_noy₁ : S₂.count (Sum.inr y₁) = 0 := by
    dsimp only [S₂]
    rw [Multiset.count_sub]
    have hle : A₁.count (Sum.inr y₁) ≤ B₁.count (Sum.inr y₁) := Multiset.count_le_of_le _ hA₁B₁
    have hA₁y : A₁.count (Sum.inr y₁) = S₁.count (Sum.inr y₁) := by
      simp [A₁]
    rw [hA₁y] at hle
    omega
  let U : Finset (Fin b) := Finset.univ.erase y₁
  have hUcard : U.card = b - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y₁), Finset.card_univ, Fintype.card_fin]
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hS₂_sumU : ∑ y ∈ U, S₂.count (Sum.inr y) = S₂.card := by
    have hsumR : ∑ y : Fin b, S₂.count (Sum.inr y) = S₂.card := by
      have h1 := countLeft_add_countRight S₂
      have hL0 : countLeft S₂ = 0 := Finset.sum_eq_zero fun x _ ↦ hS₂_noL x
      dsimp [countRight] at h1
      omega
    have herase := Finset.add_sum_erase Finset.univ (fun y : Fin b ↦ S₂.count (Sum.inr y))
      (Finset.mem_univ y₁)
    rw [hS₂_noy₁, zero_add] at herase
    exact herase.trans hsumR
  obtain ⟨y₂, hy₂U, hy₂_le⟩ := reverse_pigeonhole_finset hUne
    (fun y : Fin b ↦ S₂.count (Sum.inr y)) (q * (n - 1) + i + 1) (by omega)
  have hy₂ne : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂U).1
  rw [hUcard] at hy₂_le
  have hy₂_q : S₂.count (Sum.inr y₂) ≤ q := by
    have hdiv_mono : (q * (n - 1) + i + 1) / (b - 1) ≤ (q * (n - 1) + i + 1) / (n - 1) :=
      Nat.div_le_div_left (by omega) (by omega)
    have hdiv_eq : (q * (n - 1) + i + 1) / (n - 1) = q := by
      have : q * (n - 1) + i + 1 = (i + 1) + (n - 1) * q := by ring
      rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < n - 1),
        Nat.div_eq_of_lt (by omega : i + 1 < n - 1), zero_add]
    omega
  let B₂ : Multiset (Fin a ⊕ Fin b) := S₂.filter (· = Sum.inr y₂)
  have hB₂S₂ : B₂ ≤ S₂ := Multiset.filter_le _ S₂
  have hB₂c : B₂.card ≤ q := by
    dsimp only [B₂]
    rw [multiset_card_filter_eq]
    exact hy₂_q
  let F : Multiset (Fin a ⊕ Fin b) := B + B₁ + B₂
  have hFS : F ≤ S := by
    calc B + B₁ + B₂ ≤ B + B₁ + S₂ := add_le_add_right hB₂S₂ (B + B₁)
      _ = B + (B₁ + (S₁ - B₁)) := by rw [add_assoc]
      _ = B + S₁ := by rw [add_tsub_cancel_of_le hB₁S₁]
      _ = S := add_tsub_cancel_of_le hBS
  have hFk : F.card ≤ k := by
    simp only [F, Multiset.card_add]
    have : q * n + i + q + q = k := by dsimp [k]; ring
    omega
  have hPDS := (isRobustPowerDominatingSet_iff_sub.mp hS) F hFS hFk
  have hsub_eq : S - F = S₂ - B₂ := by
    ext w
    simp only [F, S₂, S₁, Multiset.count_sub, Multiset.count_add]
    omega
  rw [hsub_eq] at hPDS
  refine not_isPowerDominatingSet_of_sub_inr_avoid_pair (by omega) (by omega) hy₂ne.symm ?_ hPDS
  intro w hw
  change w ∈ S₂ - B₂ at hw
  rw [Multiset.mem_sub] at hw
  cases w with
  | inl x =>
    have := hS₂_noL x
    omega
  | inr y =>
    refine ⟨y, rfl, ?_, ?_⟩
    · rintro rfl; omega
    · rintro rfl
      have hB₂y : B₂.count (Sum.inr y) = S₂.count (Sum.inr y) := by
        simp [B₂]
      rw [hB₂y] at hw
      omega

private lemma bipartite_lower_of_mod_le {n m q i : ℕ}
    (hn : 4 ≤ n) (hnm : n ≤ m) (hi : i ≤ n - 3) :
    2 * q * n + 2 * i + 2 ≤
      robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin m)) (q * (n + 2) + i) := by
  rw [le_robustPowerDominationNumber_iff]
  intro S hS
  by_contra hlt
  have hcard : S.card ≤ 2 * q * n + 2 * i + 1 := by omega
  by_cases hside : countLeft S ≤ countRight S
  · exact bipartite_lower_side hn hn hnm hi hS hcard hside
  · let e := completeBipartiteGraph_comm n m
    let S' : Multiset (Fin m ⊕ Fin n) := S.map e
    have hS' : IsRobustPowerDominatingSet (completeBipartiteGraph (Fin m) (Fin n))
        (q * (n + 2) + i) S' := (isRobustPowerDominatingSet_map_iff e _ S).mpr hS
    have hcard' : S'.card ≤ 2 * q * n + 2 * i + 1 := by simpa [S'] using hcard
    have hL' : countLeft S' = countRight S := by
      dsimp [countLeft, countRight, S']
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcnt := Multiset.count_map_eq_count' (⇑e) S e.injective (Sum.inr y)
      simpa [e, completeBipartiteGraph_comm] using hcnt
    have hR' : countRight S' = countLeft S := by
      dsimp [countLeft, countRight, S']
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcnt := Multiset.count_map_eq_count' (⇑e) S e.injective (Sum.inl x)
      simpa [e, completeBipartiteGraph_comm] using hcnt
    exact bipartite_lower_side (by omega) hn le_rfl hi hS' hcard' (by omega)

private lemma div_mul_add_mod_right (k d : ℕ) : (k / d) * d + k % d = k := by
  rw [mul_comm]
  exact Nat.div_add_mod k d

/-- **Theorem 4.5** (`thm:bipartite_lower`): lower bound on `γ̈_P^k(K_{n,m})` for `m ≥ n ≥ 4` and
all `k ≥ 0`. -/
theorem robustPowerDominationNumber_completeBipartiteGraph_ge {n m : ℕ}
    (hn : 4 ≤ n) (hnm : n ≤ m) (k : ℕ) :
    (if k % (n + 2) ≤ n - 4 then 2 * (k + 1) - 4 * (k / (n + 2))
      else k + n - 1 + (n - 2) * (k / (n + 2))) ≤
      robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin m)) k := by
  have _ : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, by omega⟩⟩
  set q : ℕ := k / (n + 2)
  set i : ℕ := k % (n + 2)
  have hk_eq : q * (n + 2) + i = k := div_mul_add_mod_right k (n + 2)
  have hi_lt : i < n + 2 := Nat.mod_lt k (by omega)
  split_ifs with hmod
  · have hlow := bipartite_lower_of_mod_le (q := q) (i := i) hn hnm (by omega)
    rw [hk_eq] at hlow
    have heq : 2 * (k + 1) - 4 * q = 2 * q * n + 2 * i + 2 := by
      have : 2 * (k + 1) = 2 * q * n + 2 * i + 2 + 4 * q := by rw [← hk_eq]; ring
      omega
    omega
  · have hi_ge : n - 3 ≤ i := by omega
    have hbase := bipartite_lower_of_mod_le (q := q) (i := n - 3) hn hnm le_rfl
    have hadd := robustPowerDominationNumber_add_le
      (completeBipartiteGraph (Fin n) (Fin m)) (q * (n + 2) + (n - 3)) (i - (n - 3))
    have hksplit : q * (n + 2) + (n - 3) + (i - (n - 3)) = k := by omega
    rw [hksplit] at hadd
    have heq : k + n - 1 + (n - 2) * q = 2 * q * n + 2 * (n - 3) + 2 + (i - (n - 3)) := by
      zify [hn, hi_ge, show 2 ≤ n by omega, show 3 ≤ n by omega, show 1 ≤ k + n by omega]
      have hkZ : (k : ℤ) = (q : ℤ) * ((n : ℤ) + 2) + (i : ℤ) := by exact_mod_cast hk_eq.symm
      linarith
    omega

/-! ### Non-tightness example: `γ̈_P^4(K_{4,6}) > 7` -/

/-- **Section 4 Example** (`6.complete_bipartite.tex:430`): the lower bound of Theorem 4.5 is not
always tight, as `γ̈_P^4(K_{4,6}) > 7`. -/
theorem robustPowerDominationNumber_K46_four_gt_seven :
    7 < robustPowerDominationNumber (completeBipartiteGraph (Fin 4) (Fin 6)) 4 := by
  have hge : 7 ≤ robustPowerDominationNumber (completeBipartiteGraph (Fin 4) (Fin 6)) 4 := by
    have h := robustPowerDominationNumber_completeBipartiteGraph_ge (n := 4) (m := 6)
      (by omega) (by omega) 4
    simpa using h
  by_contra hle
  have heq : robustPowerDominationNumber (completeBipartiteGraph (Fin 4) (Fin 6)) 4 = 7 := by omega
  obtain ⟨S, hSmin⟩ := exists_isMinRobustPowerDominatingSet
    (completeBipartiteGraph (Fin 4) (Fin 6)) 4
  obtain ⟨hS, hScard⟩ := (isMinRobustPowerDominatingSet_iff _ _ _).mp hSmin
  rw [heq] at hScard
  have htot := countLeft_add_countRight S
  by_cases hL4 : countLeft S ≤ 4
  · let A : Multiset (Fin 4 ⊕ Fin 6) := S.filter (fun v ↦ v.isLeft = true)
    have hAS : A ≤ S := Multiset.filter_le _ S
    have hAc : A.card ≤ 4 := by rw [filter_isLeft_card]; exact hL4
    obtain ⟨F, hAF, hFS, hFk⟩ := exists_le_card_eq_of_le hAS hAc (by omega : 4 ≤ S.card)
    have hPDS := (isRobustPowerDominatingSet_iff_sub.mp hS) F hFS (le_of_eq hFk)
    have hnoL : ∀ x : Fin 4, Sum.inl x ∉ S - F := by
      intro x hx
      rw [Multiset.mem_sub] at hx
      have hle' : A.count (Sum.inl x) ≤ F.count (Sum.inl x) := Multiset.count_le_of_le _ hAF
      have hAx : A.count (Sum.inl x) = S.count (Sum.inl x) := by simp [A, Multiset.count_filter]
      omega
    rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)] at hPDS
    rcases hPDS with ⟨⟨x, hx⟩, _⟩ | hX | hY
    · exact hnoL x hx
    · have hempty : {w : Fin 4 ⊕ Fin 6 | w ∈ S - F} ∩ Set.range Sum.inl = ∅ := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hw ⟨x, rfl⟩; exact hnoL x hw
      rw [hempty, Set.ncard_empty] at hX; omega
    · have h1 : ({w : Fin 4 ⊕ Fin 6 | w ∈ S - F} ∩ Set.range Sum.inr).ncard ≤
          ((S - F).toFinset : Set (Fin 4 ⊕ Fin 6)).ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        rintro w ⟨hw, _⟩; exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr hw)

      rw [Set.ncard_coe_finset] at h1
      have h2 := Multiset.toFinset_card_le (S - F)
      have h3 : (S - F).card = 3 := by rw [Multiset.card_sub hFS, hFk, hScard]
      omega
  · have hR2 : countRight S ≤ 2 := by omega
    let A : Multiset (Fin 4 ⊕ Fin 6) := S.filter (fun v ↦ ¬ v.isLeft = true)
    have hAS : A ≤ S := Multiset.filter_le _ S
    have hAc : A.card ≤ 2 := by rw [filter_not_isLeft_card]; exact hR2
    obtain ⟨B, hAB, hBS, hBc⟩ := exists_le_card_eq_of_le hAS hAc (by omega : 2 ≤ S.card)
    set S₁ : Multiset (Fin 4 ⊕ Fin 6) := S - B
    have hS₁c : S₁.card = 5 := by rw [Multiset.card_sub hBS, hBc, hScard]
    have hS₁_noR : ∀ y : Fin 6, S₁.count (Sum.inr y) = 0 := by
      intro y
      rw [Multiset.count_sub]
      have hle' := Multiset.count_le_of_le (Sum.inr y) hAB
      have hAy : A.count (Sum.inr y) = S.count (Sum.inr y) := by simp [A, Multiset.count_filter]
      omega
    have hS₁_sumL : ∑ x : Fin 4, S₁.count (Sum.inl x) = 5 := by
      have h1 := countLeft_add_countRight S₁
      have hR0 : countRight S₁ = 0 := Finset.sum_eq_zero fun y _ ↦ hS₁_noR y
      dsimp [countLeft] at h1; omega
    obtain ⟨x₁, hx₁⟩ := reverse_pigeonhole (fun x : Fin 4 ↦ S₁.count (Sum.inl x)) 5 (by omega)
    rw [Fintype.card_fin] at hx₁
    let A₁ : Multiset (Fin 4 ⊕ Fin 6) := S₁.filter (· = Sum.inl x₁)
    have hA₁c : A₁.card ≤ 1 := by
      dsimp only [A₁]
      rw [multiset_card_filter_eq]
      omega
    obtain ⟨B₁, hA₁B₁, hB₁S₁, hB₁c⟩ :=
      exists_le_card_eq_of_le (Multiset.filter_le _ S₁) hA₁c (by omega : 1 ≤ S₁.card)
    set S₂ : Multiset (Fin 4 ⊕ Fin 6) := S₁ - B₁
    have hS₂c : S₂.card = 4 := by rw [Multiset.card_sub hB₁S₁, hB₁c, hS₁c]
    have hS₂_noR : ∀ y : Fin 6, S₂.count (Sum.inr y) = 0 := by
      intro y
      dsimp only [S₂]
      rw [Multiset.count_sub, hS₁_noR y, Nat.zero_sub]
    have hS₂_nox₁ : S₂.count (Sum.inl x₁) = 0 := by
      dsimp only [S₂]
      rw [Multiset.count_sub]
      have hle' := Multiset.count_le_of_le (Sum.inl x₁) hA₁B₁
      have hAx : A₁.count (Sum.inl x₁) = S₁.count (Sum.inl x₁) := by
        simp [A₁]
      rw [hAx] at hle'
      omega
    let U : Finset (Fin 4) := Finset.univ.erase x₁
    have hUcard : U.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, Fintype.card_fin]
    have hS₂_sumU : ∑ x ∈ U, S₂.count (Sum.inl x) = 4 := by
      have hsumL : ∑ x : Fin 4, S₂.count (Sum.inl x) = 4 := by
        have h1 := countLeft_add_countRight S₂
        have hR0 : countRight S₂ = 0 := Finset.sum_eq_zero fun y _ ↦ hS₂_noR y
        dsimp [countLeft] at h1; omega
      have herase := Finset.add_sum_erase Finset.univ (fun x : Fin 4 ↦ S₂.count (Sum.inl x))
        (Finset.mem_univ x₁)
      rw [hS₂_nox₁, zero_add] at herase
      exact herase.trans hsumL
    obtain ⟨x₂, hx₂U, hx₂⟩ :=
      reverse_pigeonhole_finset (Finset.card_pos.mp (by omega : 0 < U.card))
        (fun x : Fin 4 ↦ S₂.count (Sum.inl x)) 4 (by omega)
    have hx₂ne : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂U).1
    rw [hUcard] at hx₂
    let B₂ : Multiset (Fin 4 ⊕ Fin 6) := S₂.filter (· = Sum.inl x₂)
    have hB₂S₂ : B₂ ≤ S₂ := Multiset.filter_le _ S₂
    have hB₂c : B₂.card ≤ 1 := by
      dsimp only [B₂]
      rw [multiset_card_filter_eq]
      omega
    let F : Multiset (Fin 4 ⊕ Fin 6) := B + B₁ + B₂
    have hFS : F ≤ S := by
      calc B + B₁ + B₂ ≤ B + B₁ + S₂ := add_le_add_right hB₂S₂ (B + B₁)
        _ = B + (B₁ + (S₁ - B₁)) := by rw [add_assoc]
        _ = B + S₁ := by rw [add_tsub_cancel_of_le hB₁S₁]
        _ = S := add_tsub_cancel_of_le hBS
    have hFk : F.card ≤ 4 := by simp only [F, Multiset.card_add]; omega
    have hPDS := (isRobustPowerDominatingSet_iff_sub.mp hS) F hFS hFk
    have hsub_eq : S - F = S₂ - B₂ := by
      ext w; simp only [F, S₂, S₁, Multiset.count_sub, Multiset.count_add]; omega
    rw [hsub_eq] at hPDS
    let e := completeBipartiteGraph_comm 4 6
    have hPDS' : (completeBipartiteGraph (Fin 6) (Fin 4)).IsPowerDominatingSet
        (e '' {w : Fin 4 ⊕ Fin 6 | w ∈ S₂ - B₂}) :=
      (e.isPowerDominatingSet_image_iff _).mpr hPDS
    refine not_isPowerDominatingSet_of_sub_inr_avoid_pair (by omega) (by omega)
      hx₂ne.symm ?_ hPDS'
    rintro _ ⟨w, hw, rfl⟩
    change w ∈ S₂ - B₂ at hw
    rw [Multiset.mem_sub] at hw
    cases w with
    | inr y =>
      have := hS₂_noR y; omega
    | inl x =>
      refine ⟨x, rfl, ?_, ?_⟩
      · rintro rfl; omega
      · rintro rfl
        have hB₂x : B₂.count (Sum.inl x) = S₂.count (Sum.inl x) := by
          simp [B₂]
        rw [hB₂x] at hw
        omega

/-! ### Theorem 4.6: Upper bound for `K_{n,m}` (`m ≥ n ≥ 4`) -/

private lemma upper_side_card_ge {z m q i : ℕ} (hz : 4 ≤ z) (hzm : z ≤ m) (hi : i + 1 ≤ z)
    (c : Fin z → ℕ) (hbound : ∀ x : Fin z, c x ≤ if x.1 ≤ i then q + 1 else q)
    (hsum : q * (m - 2) + i + 2 ≤ ∑ x : Fin z, c x) :
    z - 1 ≤ (Finset.univ.filter (fun x : Fin z ↦ 0 < c x)).card := by
  let T : Finset (Fin z) := Finset.univ.filter (fun x : Fin z ↦ 0 < c x)
  change z - 1 ≤ T.card
  by_contra hlt
  have hTle : T.card ≤ m - 2 := by omega
  have hsum_T : ∑ x : Fin z, c x = ∑ x ∈ T, c x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro x _ hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hx
    exact hx
  have hle : ∑ x ∈ T, c x ≤ T.card * q + (T.filter (fun x : Fin z ↦ x.1 ≤ i)).card := by
    calc ∑ x ∈ T, c x
        ≤ ∑ x ∈ T, (if x.1 ≤ i then q + 1 else q) := Finset.sum_le_sum fun x _ ↦ hbound x
      _ = ∑ x ∈ T, (q + if x.1 ≤ i then 1 else 0) :=
          Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
      _ = T.card * q + (T.filter (fun x : Fin z ↦ x.1 ≤ i)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hfilt_le : (T.filter (fun x : Fin z ↦ x.1 ≤ i)).card ≤ i + 1 := by
    have hsub : T.filter (fun x : Fin z ↦ x.1 ≤ i) ⊆
        Finset.univ.filter (fun x : Fin z ↦ x.1 ≤ i) :=
      Finset.filter_subset_filter _ (Finset.subset_univ T)
    have hcard : (Finset.univ.filter (fun x : Fin z ↦ x.1 ≤ i)).card = i + 1 := by
      have heq : (Finset.univ.filter (fun x : Fin z ↦ x.1 ≤ i)).image Fin.val =
          Finset.range (i + 1) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; omega
        · intro hk; exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    exact (Finset.card_le_card hsub).trans hcard.le
  have hmul : T.card * q ≤ q * (m - 2) := by
    rw [mul_comm q]
    exact Nat.mul_le_mul_right q hTle
  omega

private lemma upper_uniform_side_card_ge {z m q : ℕ} (hz : 4 ≤ z) (hzm : z ≤ m)
    (c : Fin z → ℕ) (hbound : ∀ x : Fin z, c x ≤ q + 1)
    (hsum : q * (m - 2) + (m - 1) ≤ ∑ x : Fin z, c x) :
    z - 1 ≤ (Finset.univ.filter (fun x : Fin z ↦ 0 < c x)).card := by
  let T : Finset (Fin z) := Finset.univ.filter (fun x : Fin z ↦ 0 < c x)
  change z - 1 ≤ T.card
  by_contra hlt
  have hTle : T.card ≤ m - 2 := by omega
  have hsum_T : ∑ x : Fin z, c x = ∑ x ∈ T, c x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro x _ hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hx
    exact hx
  have hle : ∑ x ∈ T, c x ≤ T.card * (q + 1) := by
    calc ∑ x ∈ T, c x ≤ ∑ _x ∈ T, (q + 1) := Finset.sum_le_sum fun x _ ↦ hbound x
      _ = T.card * (q + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hmul : T.card * (q + 1) ≤ (m - 2) * (q + 1) := Nat.mul_le_mul_right (q + 1) hTle
  have hmul_eq : (m - 2) * (q + 1) = q * (m - 2) + (m - 2) := by ring
  omega

private lemma ncard_inter_range_inl_eq {n m : ℕ} (R : Multiset (Fin n ⊕ Fin m)) :
    ({w : Fin n ⊕ Fin m | w ∈ R} ∩ Set.range Sum.inl).ncard =
      (Finset.univ.filter (fun x : Fin n ↦ 0 < R.count (Sum.inl x))).card := by
  have heq : {w : Fin n ⊕ Fin m | w ∈ R} ∩ Set.range Sum.inl =
      Sum.inl '' ((Finset.univ.filter (fun x : Fin n ↦ 0 < R.count (Sum.inl x)) :
        Finset (Fin n)) : Set (Fin n)) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, Multiset.count_pos]
    constructor
    · rintro ⟨hw, x, rfl⟩; exact ⟨x, hw, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]

private lemma ncard_inter_range_inr_eq {n m : ℕ} (R : Multiset (Fin n ⊕ Fin m)) :
    ({w : Fin n ⊕ Fin m | w ∈ R} ∩ Set.range Sum.inr).ncard =
      (Finset.univ.filter (fun y : Fin m ↦ 0 < R.count (Sum.inr y))).card := by
  have heq : {w : Fin n ⊕ Fin m | w ∈ R} ∩ Set.range Sum.inr =
      Sum.inr '' ((Finset.univ.filter (fun y : Fin m ↦ 0 < R.count (Sum.inr y)) :
        Finset (Fin m)) : Set (Fin m)) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, Multiset.count_pos]
    constructor
    · rintro ⟨hw, y, rfl⟩; exact ⟨y, hw, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]

/-- **Theorem 4.6** (`thm:bipartite_upper`): upper bound on `γ̈_P^k(K_{n,m})` for `m ≥ n ≥ 4` and
all `k ≥ 0`. -/
theorem robustPowerDominationNumber_completeBipartiteGraph_le {n m : ℕ}
    (hn : 4 ≤ n) (hnm : n ≤ m) (k : ℕ) :
    (robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin m)) k : ℤ) ≤
      if k % (n + 2) ≤ n - 4 then
        2 * (k + 1 : ℤ) + ((m : ℤ) - n - 4) * ((k / (n + 2) : ℕ) : ℤ)
      else
        (k : ℤ) + m - 1 + ((m : ℤ) - 2) * ((k / (n + 2) : ℕ) : ℤ) := by
  have _ : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, by omega⟩⟩
  set G := completeBipartiteGraph (Fin n) (Fin m)
  set q : ℕ := k / (n + 2)
  set i : ℕ := k % (n + 2)
  have hk_eq : q * (n + 2) + i = k := div_mul_add_mod_right k (n + 2)
  have hi_lt : i < n + 2 := Nat.mod_lt k (by omega)
  split_ifs with hmod
  · let mult : Fin n ⊕ Fin m → ℕ := fun v ↦
      match v with
      | Sum.inl x => if x.1 ≤ i then q + 1 else q
      | Sum.inr y => if y.1 ≤ i then q + 1 else q
    let S : Multiset (Fin n ⊕ Fin m) := mkMultiset mult
    have hScard : S.card = q * (n + m) + 2 * (i + 1) := by
      rw [mkMultiset_card, Fintype.sum_sum_type]
      dsimp [mult]
      rw [sum_fin_ite_le n i q (by omega), sum_fin_ite_le m i q (by omega)]
      ring
    have hS_rPDS : IsRobustPowerDominatingSet G k S := by
      rw [isRobustPowerDominatingSet_iff_card_eq]
      refine ⟨?_, fun F hFS hFk ↦ ?_⟩
      · rw [hScard, ← hk_eq]
        have : q * (n + 2) ≤ q * (n + m) := Nat.mul_le_mul_left q (by omega)
        omega
      · set R : Multiset (Fin n ⊕ Fin m) := S - F
        have hRcard : R.card = q * (m - 2) + i + 2 := by
          dsimp only [R]
          rw [Multiset.card_sub hFS, hScard, hFk]
          have hm2 : q * (m - 2) + 2 * q = q * m := by
            obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
            simp; ring
          have : q * (n + m) + 2 * (i + 1) = q * (m - 2) + i + 2 + k := by
            rw [← hk_eq]; linarith
          omega
        rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)]
        by_cases hL : ∃ x : Fin n, Sum.inl x ∈ R
        · by_cases hR : ∃ y : Fin m, Sum.inr y ∈ R
          · exact Or.inl ⟨hL, hR⟩
          · right; left
            push Not at hR
            have hR0 : countRight R = 0 :=
              Finset.sum_eq_zero fun y _ ↦ Multiset.count_eq_zero.mpr (hR y)
            have hLsum : ∑ x : Fin n, R.count (Sum.inl x) = R.card := by
              have := countLeft_add_countRight R
              dsimp [countLeft] at this; omega
            rw [ncard_inter_range_inl_eq]
            refine upper_side_card_ge (q := q) (i := i) hn hnm (by omega)
              (fun x ↦ R.count (Sum.inl x)) ?_ (by omega)
            intro x
            exact (Multiset.count_le_of_le _ (Multiset.sub_le_self S F)).trans
              (by rw [mkMultiset_count])
        · right; right
          push Not at hL
          have hL0 : countLeft R = 0 :=
            Finset.sum_eq_zero fun x _ ↦ Multiset.count_eq_zero.mpr (hL x)
          have hRsum : ∑ y : Fin m, R.count (Sum.inr y) = R.card := by
            have := countLeft_add_countRight R
            dsimp [countRight] at this; omega
          rw [ncard_inter_range_inr_eq]
          refine upper_side_card_ge (q := q) (i := i) (by omega) le_rfl (by omega)
            (fun y ↦ R.count (Sum.inr y)) ?_ (by omega)
          intro y
          exact (Multiset.count_le_of_le _ (Multiset.sub_le_self S F)).trans
            (by rw [mkMultiset_count])
    have hle := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hS_rPDS
    rw [hScard] at hle
    have hleZ : (robustPowerDominationNumber G k : ℤ) ≤
        ((q * (n + m) + 2 * (i + 1) : ℕ) : ℤ) := Nat.cast_le.mpr hle
    have hkZ : (k : ℤ) = (q : ℤ) * ((n : ℤ) + 2) + (i : ℤ) := by exact_mod_cast hk_eq.symm
    change (robustPowerDominationNumber G k : ℤ) ≤
      2 * ((k : ℤ) + 1) + ((m : ℤ) - (n : ℤ) - 4) * (q : ℤ)
    push_cast at hleZ
    linarith
  · set k' : ℕ := q * (n + 2) + (n + 1)
    let S : Multiset (Fin n ⊕ Fin m) := mkMultiset (fun _ ↦ q + 1)
    have hScard : S.card = (q + 1) * (n + m) := by
      rw [mkMultiset_card, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    have hS_rPDS : IsRobustPowerDominatingSet G k' S := by
      rw [isRobustPowerDominatingSet_iff_card_eq]
      refine ⟨?_, fun F hFS hFk ↦ ?_⟩
      · rw [hScard]
        dsimp [k']; nlinarith
      · set R : Multiset (Fin n ⊕ Fin m) := S - F
        have hRcard : R.card = q * (m - 2) + (m - 1) := by
          dsimp only [R]
          rw [Multiset.card_sub hFS, hScard, hFk]
          have : (q + 1) * (n + m) = q * (m - 2) + (m - 1) + k' := by
            obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
            dsimp [k']; simp; ring
          omega
        rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)]
        by_cases hL : ∃ x : Fin n, Sum.inl x ∈ R
        · by_cases hR : ∃ y : Fin m, Sum.inr y ∈ R
          · exact Or.inl ⟨hL, hR⟩
          · right; left
            push Not at hR
            have hR0 : countRight R = 0 :=
              Finset.sum_eq_zero fun y _ ↦ Multiset.count_eq_zero.mpr (hR y)
            have hLsum : ∑ x : Fin n, R.count (Sum.inl x) = R.card := by
              have := countLeft_add_countRight R
              dsimp [countLeft] at this; omega
            rw [ncard_inter_range_inl_eq]
            refine upper_uniform_side_card_ge (q := q) hn hnm
              (fun x ↦ R.count (Sum.inl x)) ?_ (by omega)
            intro x
            exact (Multiset.count_le_of_le _ (Multiset.sub_le_self S F)).trans
              (by rw [mkMultiset_count])
        · right; right
          push Not at hL
          have hL0 : countLeft R = 0 :=
            Finset.sum_eq_zero fun x _ ↦ Multiset.count_eq_zero.mpr (hL x)
          have hRsum : ∑ y : Fin m, R.count (Sum.inr y) = R.card := by
            have := countLeft_add_countRight R
            dsimp [countRight] at this; omega
          rw [ncard_inter_range_inr_eq]
          refine upper_uniform_side_card_ge (q := q) (by omega) le_rfl
            (fun y ↦ R.count (Sum.inr y)) ?_ (by omega)
          intro y
          exact (Multiset.count_le_of_le _ (Multiset.sub_le_self S F)).trans
            (by rw [mkMultiset_count])
    have hle' := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hS_rPDS
    rw [hScard] at hle'
    have hadd := robustPowerDominationNumber_add_le G k (n + 1 - i)
    have hksum : k + (n + 1 - i) = k' := by dsimp [k']; omega
    rw [hksum] at hadd
    have hleZ : (robustPowerDominationNumber G k : ℤ) + ((n + 1 - i : ℕ) : ℤ) ≤
        (((q + 1) * (n + m) : ℕ) : ℤ) := by exact_mod_cast (hadd.trans hle')
    have hkZ : (k : ℤ) = (q : ℤ) * ((n : ℤ) + 2) + (i : ℤ) := by exact_mod_cast hk_eq.symm
    have hsubZ : ((n + 1 - i : ℕ) : ℤ) = (n : ℤ) + 1 - (i : ℤ) := by
      rw [Nat.cast_sub (by omega : i ≤ n + 1)]; push_cast; ring
    rw [hsubZ] at hleZ
    change (robustPowerDominationNumber G k : ℤ) ≤
      (k : ℤ) + (m : ℤ) - 1 + ((m : ℤ) - 2) * (q : ℤ)
    push_cast at hleZ
    linarith

/-! ### Corollary 4.7: Balanced complete bipartite graphs `K_{n,n}` (`n ≥ 4`) -/

/-- **Corollary 4.7** (`bipartite_balanced`): exact value of `γ̈_P^k(K_{n,n})` for `n ≥ 4` and all
`k ≥ 0`. -/
theorem robustPowerDominationNumber_completeBipartiteGraph_balanced {n : ℕ}
    (hn : 4 ≤ n) (k : ℕ) :
    robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin n)) k =
      if k % (n + 2) ≤ n - 3 then 2 * (k + 1) - 4 * (k / (n + 2))
      else k + n - 1 + (n - 2) * (k / (n + 2)) := by
  have hge := robustPowerDominationNumber_completeBipartiteGraph_ge hn le_rfl k
  have hle := robustPowerDominationNumber_completeBipartiteGraph_le hn le_rfl k
  set q : ℕ := k / (n + 2)
  set i : ℕ := k % (n + 2)
  have hk_eq : q * (n + 2) + i = k := div_mul_add_mod_right k (n + 2)
  have h4q : 4 * q ≤ 2 * (k + 1) := by
    have : q * 4 ≤ q * (n + 2) := Nat.mul_le_mul_left q (by omega)
    omega
  by_cases h1 : i ≤ n - 4
  · have h2 : i ≤ n - 3 := by omega
    simp only [h1, h2, ↓reduceIte] at hge hle ⊢
    have hle' : (robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin n)) k : ℤ) ≤
        ((2 * (k + 1) - 4 * q : ℕ) : ℤ) := by
      rw [Nat.cast_sub h4q]; push_cast; linarith
    have hleN : robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin n)) k ≤
        2 * (k + 1) - 4 * q := by exact_mod_cast hle'
    omega
  · simp only [h1, ↓reduceIte] at hge hle
    have hle' : (robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin n)) k : ℤ) ≤
        ((k + n - 1 + (n - 2) * q : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k + n), Nat.cast_mul,
        Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast; linarith
    have hleN : robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin n)) k ≤
        k + n - 1 + (n - 2) * q := by exact_mod_cast hle'
    have heq_val : robustPowerDominationNumber (completeBipartiteGraph (Fin n) (Fin n)) k =
        k + n - 1 + (n - 2) * q := by omega
    split_ifs with h2
    · have hi_eq : i = n - 3 := by omega
      rw [heq_val]
      zify [h4q, show 1 ≤ k + n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega]
      have hkZ : (k : ℤ) = (q : ℤ) * ((n : ℤ) + 2) + ((n : ℤ) - 3) := by
        have h1' : k = q * (n + 2) + (n - 3) := by omega
        zify [show 3 ≤ n by omega] at h1'
        linarith
      linarith
    · exact heq_val

end Papers.arxiv_2305_13430

end
