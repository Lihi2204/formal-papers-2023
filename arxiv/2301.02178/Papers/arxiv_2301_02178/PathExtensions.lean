/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Kshitij Gajjar, "Sum
   labelling graphs of maximum degree two", arXiv:2301.02178, https://arxiv.org/abs/2301.02178,
   DOI: https://doi.org/10.1016/j.disc.2024.113893. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02178.RangeBounds

import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Path-Extension Reductions for Sum Labellings (`arXiv:2301.02178`)

This module formalizes the Fibonacci path-extension constructions and sum-number reductions from
Section 5 of Henning Fernau and Kshitij Gajjar, *Sum Labelling Graphs of Maximum Degree Two*
(`arXiv:2301.02178`), proved under standard Lean axioms:

- **Constructive two-isolate path extension (`isSumLabeling_sum_pathGraph_of_two_isolates`)**:
  replaces two isolated vertices `(ι₁, ι₂)` (`ι₁ < ι₂`) of `G ⊕g ⊥₂` by a generalized Fibonacci
  labelling of `pathGraph k` (`k ≥ 2`) plus a single new isolated vertex whenever all vertex labels
  of `G` are strictly below `ι₂` and `ι₁ + ι₂` avoids all pairwise vertex sums of `G`.
- **General isolate reduction (, Corollary 1) and `σ(G) = 2` reduction
  (, Proposition 3)**: adjoining `pathGraph k` (`k ≥ 2`) reduces the sum
  number by at least `1` (`sumNumber_sum_pathGraph_le_sub_one`), yielding `σ(G + P_k) = 1` when
  `σ(G) = 2` (`sumNumber_sum_pathGraph_of_sumNumber_eq_two`,
  `sumNumber_sum_pathGraph_of_sumNumber_two`).
- **Preservation of `σ = 1` (, Proposition 5) and multi-path unions**:
  adjoining any `pathGraph k` (`k ≥ 2`) to an isolate-free graph with `σ(G) = 1` preserves sum
  number `1` (`sumNumber_sum_pathGraph_of_sumNumber_eq_one`), extending by list induction to
  arbitrary path collections `pathListGraph ps` (`sumNumber_sum_pathListGraph_of_sumNumber_eq_one`,
  `sumNumber_pathListGraph`, `sumNumber_sum_pathListGraph_of_sumNumber_eq_two`).

## Main declarations

- `Papers.arxiv_2301_02178.isSumLabeling_sum_pathGraph_of_two_isolates`.
- `Papers.arxiv_2301_02178.sumNumber_sum_pathGraph_le_sub_one`.
- `Papers.arxiv_2301_02178.sumNumber_sum_pathGraph_of_sumNumber_eq_two`,
  `Papers.arxiv_2301_02178.sumNumber_sum_pathGraph_of_sumNumber_two`.
- `Papers.arxiv_2301_02178.sumNumber_sum_pathGraph_of_sumNumber_eq_one`.
- `Papers.arxiv_2301_02178.sumNumber_sum_pathListGraph_of_sumNumber_eq_one`,
  `Papers.arxiv_2301_02178.sumNumber_pathListGraph`,
  `Papers.arxiv_2301_02178.sumNumber_sum_pathListGraph_of_sumNumber_eq_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
-  (Proposition 3, Section 5, lines 1543–1550):
  `isSumLabeling_sum_pathGraph_of_two_isolates`,
  `sumNumber_sum_pathGraph_of_sumNumber_eq_two`, `sumNumber_sum_pathGraph_of_sumNumber_two`.
-  (Corollary 1, Section 5, lines 1555–1559):
  `sumNumber_sum_pathGraph_le_sub_one`.
-  (Proposition 5, Section 5.2, lines 1811–1820):
  `sumNumber_sum_pathGraph_of_sumNumber_eq_one`,
  `sumNumber_sum_pathListGraph_of_sumNumber_eq_one`, `sumNumber_pathListGraph`,
  `sumNumber_sum_pathListGraph_of_sumNumber_eq_two`.

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

private lemma fin2_cases_or (a : Fin 2) : a = 0 ∨ a = 1 := by omega

/-! ### 1. Constructive Two-Isolate Path Extension and Sum-Number Reductions -/

section TwoIsolateExtension

/-- Constructive extension of a `2`-isolate sum labelling `f` of `G ⊕g ⊥₂` by `pathGraph k`
(`k ≥ 2`) whenever all vertex labels of `G` lie strictly below `f (.inr 1)`,
`f (.inr 0) < f (.inr 1)`, and `f (.inr 0) + f (.inr 1)` avoids all pairwise vertex sums of `G`. -/
theorem isSumLabeling_sum_pathGraph_of_two_isolates {V : Type*} {G : SimpleGraph V}
    {f : V ⊕ Fin 2 → ℕ} (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax : ∀ v : V, f (.inl v) < f (.inr 1))
    (hlt : f (.inr 0) < f (.inr 1))
    (hno : ∀ u v : V, u ≠ v → f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v))
    {k : ℕ} (hk : 2 ≤ k) :
    IsSumLabeling ((G ⊕g pathGraph k) ⊕g (⊥ : SimpleGraph (Fin 1)))
      (Sum.elim (Sum.elim (fun v : V ↦ f (.inl v))
        (fun i : Fin k ↦ sumFib (f (.inr 0)) (f (.inr 1)) i.val))
        (fun _ ↦ sumFib (f (.inr 0)) (f (.inr 1)) k)) := by
  set ι₁ := f (.inr 0)
  set ι₂ := f (.inr 1)
  have hι₁_pos : 0 < ι₁ := hf.pos (.inr 0)
  have hmono := sumFib_strictMono hι₁_pos hlt
  have hpos := sumFib_pos hι₁_pos (hι₁_pos.trans hlt)
  have hf_parts := isSumLabeling_sum_bot_iff.mp hf
  have hPath := isSumLabeling_sum_bot_iff.mp
    (isSumLabeling_pathGraph_sum_bot_one (k := k) hι₁_pos hlt)
  let g := Sum.elim (Sum.elim (fun v : V ↦ f (.inl v))
    (fun i : Fin k ↦ sumFib ι₁ ι₂ i.val)) (fun _ : Fin 1 ↦ sumFib ι₁ ι₂ k)
  have hlt_fib : ∀ (v : V) (m : ℕ), 1 ≤ m → f (.inl v) < sumFib ι₁ ι₂ m := fun v m hm ↦ by
    have h1 : ι₂ ≤ sumFib ι₁ ι₂ m := by simpa only [sumFib_one] using hmono.monotone hm
    exact lt_of_lt_of_le (hmax v) h1
  have hnot_range_f : ∀ {m : ℕ}, 2 ≤ m → ∀ x : V ⊕ Fin 2, sumFib ι₁ ι₂ m ≠ f x := by
    intro m hm x heq
    have hge : ι₁ + ι₂ ≤ sumFib ι₁ ι₂ m := sumFib_ge_add hι₁_pos hlt m hm
    rcases x with u | j
    · have hu := hmax u
      omega
    · rcases fin2_cases_or j with rfl | rfl
      · change sumFib ι₁ ι₂ m = ι₁ at heq; omega
      · change sumFib ι₁ ι₂ m = ι₂ at heq; omega
  have hno_cross : ∀ (u : V) (i : Fin k) (z : (V ⊕ Fin k) ⊕ Fin 1),
      f (.inl u) + sumFib ι₁ ι₂ i.val ≠ g z := by
    intro u i z hsum
    rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
    · have hi0' : i.val = 0 := by omega
      rw [hi0', sumFib_zero] at hsum
      rcases z with (w | j) | _
      · exact hf_parts.2.2.2.1 u 0 (.inl w) hsum
      · change f (.inl u) + ι₁ = sumFib ι₁ ι₂ j.val at hsum
        by_cases hj0 : j.val = 0
        · rw [hj0, sumFib_zero] at hsum
          have := hf.pos (.inl u)
          omega
        · by_cases hj1 : j.val = 1
          · rw [hj1, sumFib_one] at hsum
            exact hf_parts.2.2.2.1 u 0 (.inr 1) hsum
          · have hle := sumFib_ge_add hι₁_pos hlt j.val (by omega)
            have hu := hmax u
            omega
      · have hle := sumFib_ge_add hι₁_pos hlt k hk
        have hu := hmax u
        change f (.inl u) + ι₁ = sumFib ι₁ ι₂ k at hsum
        omega
    · rw [hi1, sumFib_one] at hsum
      rcases z with (w | j) | _
      · exact hf_parts.2.2.2.1 u 1 (.inl w) hsum
      · change f (.inl u) + ι₂ = sumFib ι₁ ι₂ j.val at hsum
        by_cases hj0 : j.val = 0
        · rw [hj0, sumFib_zero] at hsum
          have hu := hf.pos (.inl u)
          omega
        · by_cases hj1 : j.val = 1
          · rw [hj1, sumFib_one] at hsum
            have hu := hf.pos (.inl u)
            omega
          · by_cases hj2 : j.val = 2
            · rw [hj2, sumFib_add_two, sumFib_zero, sumFib_one] at hsum
              have heq_u : f (.inl u) = ι₁ := by omega
              exact absurd (hf.injective heq_u) (by simp)
            · have h3 : sumFib ι₁ ι₂ 3 ≤ sumFib ι₁ ι₂ j.val := hmono.monotone (by omega)
              have h3eq : sumFib ι₁ ι₂ 3 = ι₁ + 2 * ι₂ := by
                rw [sumFib_add_two (n := 1), sumFib_add_two (n := 0), sumFib_zero, sumFib_one]
                omega
              have hu := hmax u
              omega
      · change f (.inl u) + ι₂ = sumFib ι₁ ι₂ k at hsum
        by_cases hk2 : k = 2
        · rw [hk2, sumFib_add_two, sumFib_zero, sumFib_one] at hsum
          have heq_u : f (.inl u) = ι₁ := by omega
          exact absurd (hf.injective heq_u) (by simp)
        · have h3 : sumFib ι₁ ι₂ 3 ≤ sumFib ι₁ ι₂ k := hmono.monotone (by omega)
          have h3eq : sumFib ι₁ ι₂ 3 = ι₁ + 2 * ι₂ := by
            rw [sumFib_add_two (n := 1), sumFib_add_two (n := 0), sumFib_zero, sumFib_one]
            omega
          have hu := hmax u
          omega
    · have hlow : sumFib ι₁ ι₂ i.val < f (.inl u) + sumFib ι₁ ι₂ i.val :=
        Nat.lt_add_of_pos_left (hf.pos (.inl u))
      have hhigh : f (.inl u) + sumFib ι₁ ι₂ i.val < sumFib ι₁ ι₂ (i.val + 1) := by
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        have hlt_m : f (.inl u) < sumFib ι₁ ι₂ m := hlt_fib u m (by omega)
        have hrec : sumFib ι₁ ι₂ (i.val + 1) = sumFib ι₁ ι₂ m + sumFib ι₁ ι₂ i.val := by
          rw [hm, sumFib_add_two]
        omega
      rcases z with (w | j) | _
      · have hw := hlt_fib w i.val (by omega)
        change f (.inl u) + sumFib ι₁ ι₂ i.val = f (.inl w) at hsum
        omega
      · change f (.inl u) + sumFib ι₁ ι₂ i.val = sumFib ι₁ ι₂ j.val at hsum
        rcases le_or_gt j.val i.val with hji | hij
        · have := hmono.monotone hji; omega
        · have hstep : i.val + 1 ≤ j.val := hij
          have := hmono.monotone hstep
          omega
      · change f (.inl u) + sumFib ι₁ ι₂ i.val = sumFib ι₁ ι₂ k at hsum
        have hstep : i.val + 1 ≤ k := i.isLt
        have := hmono.monotone hstep
        omega
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ((v | i) | _)
    · exact hf.pos (.inl v)
    · exact hpos i.val
    · exact hpos k
  · rintro ((u | i) | _) ((v | j) | _) heq
    · exact congrArg (Sum.inl : V ⊕ Fin k → (V ⊕ Fin k) ⊕ Fin 1)
        (congrArg (Sum.inl : V → V ⊕ Fin k) (Sum.inl.inj (hf.injective heq)))
    · change f (.inl u) = sumFib ι₁ ι₂ j.val at heq
      by_cases hj0 : j.val = 0
      · rw [hj0, sumFib_zero] at heq
        exact absurd (hf.injective heq) (by simp)
      · by_cases hj1 : j.val = 1
        · rw [hj1, sumFib_one] at heq
          exact absurd heq (hmax u).ne
        · exact absurd heq.symm (hnot_range_f (by omega) (.inl u))
    · exact absurd heq.symm (hnot_range_f hk (.inl u))
    · change sumFib ι₁ ι₂ i.val = f (.inl v) at heq
      by_cases hi0 : i.val = 0
      · rw [hi0, sumFib_zero] at heq
        exact absurd (hf.injective heq) (by simp)
      · by_cases hi1 : i.val = 1
        · rw [hi1, sumFib_one] at heq
          exact absurd heq.symm (hmax v).ne
        · exact absurd heq (hnot_range_f (by omega) (.inl v))
    · change sumFib ι₁ ι₂ i.val = sumFib ι₁ ι₂ j.val at heq
      exact congrArg (Sum.inl : V ⊕ Fin k → (V ⊕ Fin k) ⊕ Fin 1)
        (congrArg (Sum.inr : Fin k → V ⊕ Fin k) (Fin.ext (hmono.injective heq)))
    · exact absurd heq (hmono i.isLt).ne
    · exact absurd heq (hnot_range_f hk (.inl v))
    · exact absurd heq.symm (hmono j.isLt).ne
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · rintro (u | i) (v | j) huv
    · constructor
      · intro hadj
        have hadjG : G.Adj u v := sum_adj_inl.mp hadj
        obtain ⟨w | t, hw⟩ := (hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mp hadjG
        · exact ⟨.inl (.inl w), hw⟩
        · rcases fin2_cases_or t with rfl | rfl
          · exact ⟨.inl (.inr ⟨0, by omega⟩), by simpa [sumFib_zero] using hw⟩
          · exact ⟨.inl (.inr ⟨1, hk⟩), by simpa [sumFib_one] using hw⟩
      · rintro ⟨(w | m) | _, hw⟩
        · exact sum_adj_inl.mpr ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr
            ⟨.inl w, hw⟩)
        · change f (.inl u) + f (.inl v) = sumFib ι₁ ι₂ m.val at hw
          by_cases hm0 : m.val = 0
          · rw [hm0, sumFib_zero] at hw
            exact sum_adj_inl.mpr ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr
              ⟨.inr 0, hw⟩)
          · by_cases hm1 : m.val = 1
            · rw [hm1, sumFib_one] at hw
              exact sum_adj_inl.mpr ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr
                ⟨.inr 1, hw⟩)
            · have hne : u ≠ v := fun h ↦ huv (congrArg Sum.inl h)
              by_cases hm2 : m.val = 2
              · rw [hm2, sumFib_add_two, sumFib_zero, sumFib_one] at hw
                exact absurd hw.symm (hno u v hne)
              · have h3 : sumFib ι₁ ι₂ 3 ≤ sumFib ι₁ ι₂ m.val := hmono.monotone (by omega)
                have h3eq : sumFib ι₁ ι₂ 3 = ι₁ + 2 * ι₂ := by
                  rw [sumFib_add_two (n := 1), sumFib_add_two (n := 0), sumFib_zero, sumFib_one]
                  omega
                have hu := hmax u
                have hv := hmax v
                omega
        · have hne : u ≠ v := fun h ↦ huv (congrArg Sum.inl h)
          change f (.inl u) + f (.inl v) = sumFib ι₁ ι₂ k at hw
          by_cases hk2 : k = 2
          · subst hk2
            rw [sumFib_add_two, sumFib_zero, sumFib_one] at hw
            exact absurd hw.symm (hno u v hne)
          · have h3 : sumFib ι₁ ι₂ 3 ≤ sumFib ι₁ ι₂ k := hmono.monotone (by omega)
            have h3eq : sumFib ι₁ ι₂ 3 = ι₁ + 2 * ι₂ := by
              rw [sumFib_add_two (n := 1), sumFib_add_two (n := 0), sumFib_zero, sumFib_one]
              omega
            have hu := hmax u
            have hv := hmax v
            omega
    · simp only [sum_adj, false_iff, not_exists]
      exact hno_cross u j
    · simp only [sum_adj, false_iff, not_exists]
      intro z hz
      exact hno_cross v i z (by rw [add_comm]; exact hz)
    · constructor
      · intro hadj
        have hadjP : (pathGraph k).Adj i j := sum_adj_inr.mp hadj
        obtain ⟨w | _, hw⟩ := (hPath.2.2.1 (fun h ↦ huv (congrArg Sum.inr h))).mp hadjP
        · exact ⟨.inl (.inr w), hw⟩
        · exact ⟨.inr 0, hw⟩
      · rintro ⟨(w | m) | _, hw⟩
        · have hge : ι₁ + ι₂ ≤ sumFib ι₁ ι₂ i.val + sumFib ι₁ ι₂ j.val := by
            have hi : ι₁ ≤ sumFib ι₁ ι₂ i.val := by simpa using hmono.monotone (Nat.zero_le i.val)
            have hj : ι₁ ≤ sumFib ι₁ ι₂ j.val := by simpa using hmono.monotone (Nat.zero_le j.val)
            have hneij : i.val ≠ j.val := Fin.val_ne_of_ne (fun h ↦ huv (congrArg Sum.inr h))
            rcases Nat.lt_or_gt_of_ne hneij with hij | hji
            · have h1j : 1 ≤ j.val := by omega
              have : ι₂ ≤ sumFib ι₁ ι₂ j.val := by simpa using hmono.monotone h1j
              omega
            · have h1i : 1 ≤ i.val := by omega
              have : ι₂ ≤ sumFib ι₁ ι₂ i.val := by simpa using hmono.monotone h1i
              omega
          have hwlt := hmax w
          change sumFib ι₁ ι₂ i.val + sumFib ι₁ ι₂ j.val = f (.inl w) at hw
          omega
        · exact sum_adj_inr.mpr ((hPath.2.2.1 (fun h ↦ huv (congrArg Sum.inr h))).mpr ⟨.inl m, hw⟩)
        · exact sum_adj_inr.mpr ((hPath.2.2.1 (fun h ↦ huv (congrArg Sum.inr h))).mpr ⟨.inr 0, hw⟩)
  · rintro (u | i) _ z hz
    · have hu := hmax u
      have hk_ge : ι₁ + ι₂ ≤ sumFib ι₁ ι₂ k := sumFib_ge_add hι₁_pos hlt k hk
      rcases z with (w | j) | _
      · have hw := hmax w
        change f (.inl u) + sumFib ι₁ ι₂ k = f (.inl w) at hz
        omega
      · have hj : sumFib ι₁ ι₂ j.val ≤ sumFib ι₁ ι₂ k := hmono.monotone j.isLt.le
        have hupos := hf.pos (.inl u)
        change f (.inl u) + sumFib ι₁ ι₂ k = sumFib ι₁ ι₂ j.val at hz
        omega
      · have hupos := hf.pos (.inl u)
        change f (.inl u) + sumFib ι₁ ι₂ k = sumFib ι₁ ι₂ k at hz
        omega
    · rcases z with (w | j) | _
      · have hw := hmax w
        have hk_ge : ι₁ + ι₂ ≤ sumFib ι₁ ι₂ k := sumFib_ge_add hι₁_pos hlt k hk
        change sumFib ι₁ ι₂ i.val + sumFib ι₁ ι₂ k = f (.inl w) at hz
        omega
      · exact hPath.2.2.2.1 i 0 (.inl j) hz
      · exact hPath.2.2.2.1 i 0 (.inr 0) hz
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- For a finite graph `G` without isolated vertices and `2 ≤ G.sumNumber`, if some optimal sum
labelling `f` of `G ⊕g ⊥_{G.sumNumber}` has two largest isolate labels `f (.inr i₁)` and
`f (.inr i₂)` whose sum is not realized by any pair of distinct vertices of `G`, then
`(G ⊕g pathGraph k).sumNumber ≤ G.sumNumber - 1` for every `k ≥ 2`. -/
theorem sumNumber_sum_pathGraph_le_sub_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoiso : G.HasNoIsolatedVertices) (h2 : 2 ≤ sumNumber G)
    {f : V ⊕ Fin (sumNumber G) → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G)))) f)
    {i₁ i₂ : Fin (sumNumber G)} (hi : i₁ ≠ i₂)
    (hmax₂ : ∀ j : Fin (sumNumber G), f (.inr j) ≤ f (.inr i₂))
    (hmax₁ : ∀ j : Fin (sumNumber G), j ≠ i₂ → f (.inr j) ≤ f (.inr i₁))
    (hno : ∀ u v : V, u ≠ v → f (.inr i₁) + f (.inr i₂) ≠ f (.inl u) + f (.inl v))
    {k : ℕ} (hk : 2 ≤ k) :
    sumNumber (G ⊕g pathGraph k) ≤ sumNumber G - 1 := by
  classical
  have := Fintype.ofFinite V
  have hVne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have h0 := sumNumber_bot_of_isEmpty G
    omega
  obtain ⟨m, hm⟩ : ∃ m, sumNumber G = m + 2 := ⟨(sumNumber G) - 2, by omega⟩
  have hcard_rest : Fintype.card {j : Fin (sumNumber G) // j ≠ i₁ ∧ j ≠ i₂} = m := by
    let s : Finset (Fin (sumNumber G)) := {i₁, i₂}
    have hs : s.card = 2 := Finset.card_pair hi
    have hcomp :
        Fintype.card {j : Fin (sumNumber G) // j ∉ s} =
          Fintype.card (Fin (sumNumber G)) - s.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have heq : {j : Fin (sumNumber G) // j ≠ i₁ ∧ j ≠ i₂} ≃ {j : Fin (sumNumber G) // j ∉ s} :=
      ⟨fun ⟨j, h1, h2⟩ ↦ ⟨j, by simp [s, h1, h2]⟩,
       fun ⟨j, hj⟩ ↦ ⟨j, by simp_all [s]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr heq, hcomp, Fintype.card_fin, hs, hm]
    omega
  let eRest : {j : Fin (sumNumber G) // j ≠ i₁ ∧ j ≠ i₂} ≃ Fin m :=
    Fintype.equivFinOfCardEq hcard_rest
  let eIso : Fin (sumNumber G) ≃ Fin m ⊕ Fin 2 :=
    { toFun := fun j ↦
        if h1 : j = i₁ then .inr 0
        else if h2' : j = i₂ then .inr 1
        else .inl (eRest ⟨j, h1, h2'⟩)
      invFun := Sum.elim (fun r ↦ (eRest.symm r).1) (fun t ↦ if t = 0 then i₁ else i₂)
      left_inv := fun j ↦ by
        by_cases h1 : j = i₁
        · simp [h1]
        · by_cases h2' : j = i₂
          · simp [h2', hi.symm]
          · simp [h1, h2']
      right_inv := by
        rintro (r | t)
        · have h1 := (eRest.symm r).2.1
          have h2' := (eRest.symm r).2.2
          simp [h1, h2']
        · rcases fin2_cases_or t with rfl | rfl
          · simp
          · simp [hi.symm] }
  let isoBot : (⊥ : SimpleGraph (Fin (sumNumber G))) ≃g
      ((⊥ : SimpleGraph (Fin m)) ⊕g (⊥ : SimpleGraph (Fin 2))) :=
    ⟨eIso, fun {a b} ↦ by cases eIso a <;> cases eIso b <;> simp⟩
  let iso : (G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G)))) ≃g
      ((G ⊕g (⊥ : SimpleGraph (Fin m))) ⊕g (⊥ : SimpleGraph (Fin 2))) :=
    (Iso.sumCongr Iso.refl isoBot).trans Iso.sumAssoc.symm
  let f' : (V ⊕ Fin m) ⊕ Fin 2 → ℕ := f ∘ iso.symm
  have hf' : IsSumLabeling ((G ⊕g (⊥ : SimpleGraph (Fin m))) ⊕g (⊥ : SimpleGraph (Fin 2))) f' :=
    ((Iso.isSumLabeling_comp_iff iso.symm)).mpr hf
  have hiso_inr0 : iso.symm (.inr 0) = .inr i₁ := rfl
  have hiso_inr1 : iso.symm (.inr 1) = .inr i₂ := by
    change Sum.inr (eIso.symm (.inr 1)) = .inr i₂
    simp [eIso]
  have hiso_inl : ∀ u : V, iso.symm (.inl (.inl u)) = .inl u := fun _ ↦ rfl
  have hiso_rem : ∀ r : Fin m, iso.symm (.inl (.inr r)) = .inr (eRest.symm r).1 := fun _ ↦ rfl
  have hι₁ : f' (.inr 0) = f (.inr i₁) := by simp [f', hiso_inr0]
  have hι₂ : f' (.inr 1) = f (.inr i₂) := by simp [f', hiso_inr1]
  have hι_lt : f' (.inr 0) < f' (.inr 1) := by
    rw [hι₁, hι₂]
    exact lt_of_le_of_ne (hmax₂ i₁) (fun h ↦ hi (Sum.inr.inj (hf.injective h)))
  obtain ⟨imax, himax_all, himax_V⟩ := hf.exists_inr_forall_inl_lt hnoiso
  have himax_eq : f (.inr imax) = f (.inr i₂) :=
    le_antisymm (hmax₂ imax) (himax_all (.inr i₂))
  have hmax' : ∀ x : V ⊕ Fin m, f' (.inl x) < f' (.inr 1) := by
    rintro (u | r)
    · rw [hι₂]; simp only [f', Function.comp_apply, hiso_inl]
      exact (himax_V u).trans_eq himax_eq
    · rw [hι₂]; simp only [f', Function.comp_apply, hiso_rem]
      have hne₂ := (eRest.symm r).2.2
      exact lt_of_le_of_ne ((hmax₁ _ hne₂).trans (hmax₂ i₁))
        (fun h ↦ hne₂ (Sum.inr.inj (hf.injective (h.trans himax_eq.symm |>.trans himax_eq))))
  have hno' :
      ∀ x y : V ⊕ Fin m, x ≠ y → f' (.inr 0) + f' (.inr 1) ≠ f' (.inl x) + f' (.inl y) := by
    intro x y hxy hsum
    rw [hι₁, hι₂] at hsum
    rcases x with u | r <;> rcases y with v | s
    · simp only [f', Function.comp_apply, hiso_inl] at hsum
      exact hno u v (fun h ↦ hxy (congrArg Sum.inl h)) hsum
    · simp only [f', Function.comp_apply, hiso_inl, hiso_rem] at hsum
      have hlt_u : f (.inl u) < f (.inr i₂) := (himax_V u).trans_eq himax_eq
      have hlt_s : f (.inr (eRest.symm s).1) < f (.inr i₁) :=
        lt_of_le_of_ne (hmax₁ _ (eRest.symm s).2.2)
          (fun h ↦ (eRest.symm s).2.1 (Sum.inr.inj (hf.injective h)))
      omega
    · simp only [f', Function.comp_apply, hiso_rem, hiso_inl] at hsum
      have hlt_v : f (.inl v) < f (.inr i₂) := (himax_V v).trans_eq himax_eq
      have hlt_r : f (.inr (eRest.symm r).1) < f (.inr i₁) :=
        lt_of_le_of_ne (hmax₁ _ (eRest.symm r).2.2)
          (fun h ↦ (eRest.symm r).2.1 (Sum.inr.inj (hf.injective h)))
      omega
    · simp only [f', Function.comp_apply, hiso_rem] at hsum
      have hlt_r : f (.inr (eRest.symm r).1) < f (.inr i₁) :=
        lt_of_le_of_ne (hmax₁ _ (eRest.symm r).2.2)
          (fun h ↦ (eRest.symm r).2.1 (Sum.inr.inj (hf.injective h)))
      have hlt_s : f (.inr (eRest.symm s).1) < f (.inr i₁) :=
        lt_of_le_of_ne (hmax₁ _ (eRest.symm s).2.2)
          (fun h ↦ (eRest.symm s).2.1 (Sum.inr.inj (hf.injective h)))
      have : f (.inr i₁) < f (.inr i₂) :=
        lt_of_le_of_ne (hmax₂ i₁) (fun h ↦ hi (Sum.inr.inj (hf.injective h)))
      omega
  have hExt := isSumLabeling_sum_pathGraph_of_two_isolates hf' hmax' hι_lt hno' hk
  let eFin : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (.inl 0) .inr
      left_inv := by
        rintro (i | r)
        · rw [Subsingleton.elim i 0]; rfl
        · rfl
      right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  let isoOut :
      (((G ⊕g (⊥ : SimpleGraph (Fin m))) ⊕g pathGraph k) ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g
        ((G ⊕g pathGraph k) ⊕g (⊥ : SimpleGraph (Fin (m + 1)))) :=
    { toEquiv :=
        { toFun := Sum.elim (Sum.elim (Sum.elim (fun v ↦ .inl (.inl v))
            (fun r ↦ .inr (eFin (.inr r)))) (fun p ↦ .inl (.inr p)))
            (fun u ↦ .inr (eFin (.inl u)))
          invFun := Sum.elim (Sum.elim (fun v ↦ .inl (.inl (.inl v)))
            (fun p ↦ .inl (.inr p)))
            (fun x ↦ match eFin.symm x with
              | .inl u => .inr u
              | .inr r => .inl (.inl (.inr r)))
          left_inv := by
            rintro (((v | r) | p) | u)
            · rfl
            · dsimp only [Sum.elim_inl, Sum.elim_inr]
              rw [eFin.symm_apply_apply]
            · rfl
            · dsimp only [Sum.elim_inr]
              rw [eFin.symm_apply_apply]
          right_inv := by
            rintro ((v | p) | x)
            · rfl
            · rfl
            · dsimp only [Sum.elim_inr]
              cases hx : eFin.symm x with
              | inl u =>
                have : x = eFin (.inl u) := by rw [← hx, eFin.apply_symm_apply]
                simp [this]
              | inr r =>
                have : x = eFin (.inr r) := by rw [← hx, eFin.apply_symm_apply]
                simp [this] }
      map_rel_iff' := by
        rintro (((u | r) | p) | a) (((v | s) | q) | b) <;> simp [sum_adj] }
  calc sumNumber (G ⊕g pathGraph k)
      ≤ m + 1 := sumNumber_le_of_isSumLabeling (((Iso.isSumLabeling_comp_iff isoOut.symm)).mpr hExt)
    _ = sumNumber G - 1 := by omega

/-- If a finite graph `G` without isolated vertices has `G.sumNumber = 2`, witnessed by a sum
labelling `f` of `G ⊕g ⊥₂` such that `f (.inr 0) + f (.inr 1)` is not the sum of two distinct
vertex labels of `G`, then `(G ⊕g pathGraph k).sumNumber = 1` for every `k ≥ 2`. -/
theorem sumNumber_sum_pathGraph_of_sumNumber_eq_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoiso : G.HasNoIsolatedVertices) (h2 : sumNumber G = 2)
    {f : V ⊕ Fin 2 → ℕ} (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hno : ∀ u v : V, u ≠ v → f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v))
    {k : ℕ} (hk : 2 ≤ k) :
    sumNumber (G ⊕g pathGraph k) = 1 := by
  have hpos : 1 ≤ sumNumber (G ⊕g pathGraph k) := by
    have : Nonempty (V ⊕ Fin k) := ⟨.inr ⟨0, by omega⟩⟩
    exact sumNumber_pos_of_hasNoIsolatedVertices
      (hasNoIsolatedVertices_sum hnoiso (hasNoIsolatedVertices_pathGraph hk))
  have hle : sumNumber (G ⊕g pathGraph k) ≤ 1 := by
    have hVne : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      have h0 := sumNumber_bot_of_isEmpty G
      rw [h2] at h0
      omega
    obtain ⟨imax, himax_all, himax_V⟩ := hf.exists_inr_forall_inl_lt hnoiso
    rcases fin2_cases_or imax with rfl | rfl
    · have hgt : f (.inr 1) < f (.inr 0) :=
        lt_of_le_of_ne (himax_all (.inr 1)) (hf.injective.ne (Sum.inr_injective.ne (by decide)))
      let iso : (G ⊕g (⊥ : SimpleGraph (Fin 2))) ≃g (G ⊕g (⊥ : SimpleGraph (Fin 2))) :=
        Iso.sumCongr Iso.refl ⟨Equiv.swap 0 1, fun {a b} ↦ by simp⟩
      let f' : V ⊕ Fin 2 → ℕ := f ∘ iso
      have hf' : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f' :=
        ((Iso.isSumLabeling_comp_iff iso)).mpr hf
      have hf'inl : ∀ v : V, f' (.inl v) = f (.inl v) := fun _ ↦ rfl
      have hf'0 : f' (.inr 0) = f (.inr 1) := rfl
      have hf'1 : f' (.inr 1) = f (.inr 0) := rfl
      refine sumNumber_le_of_isSumLabeling (isSumLabeling_sum_pathGraph_of_two_isolates hf'
        (fun v ↦ by rw [hf'inl, hf'1]; exact himax_V v) (by rw [hf'0, hf'1]; exact hgt)
        (fun u v huv ↦ by rw [hf'0, hf'1, hf'inl, hf'inl, add_comm]; exact hno u v huv) hk)
    · have hlt : f (.inr 0) < f (.inr 1) :=
        lt_of_le_of_ne (himax_all (.inr 0)) (hf.injective.ne (Sum.inr_injective.ne (by decide)))
      exact sumNumber_le_of_isSumLabeling (isSumLabeling_sum_pathGraph_of_two_isolates hf
        himax_V hlt hno hk)
  omega

/-- If a finite isolate-free graph `G` has `G.sumNumber = 2`, witnessed by an optimal sum
labelling `f` of `G ⊕g ⊥_{G.sumNumber}` whose two isolate labels do not sum to the sum of any two
distinct vertex labels of `G`, then `(G ⊕g pathGraph k).sumNumber = 1` for every `k ≥ 2`. -/
theorem sumNumber_sum_pathGraph_of_sumNumber_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoiso : G.HasNoIsolatedVertices) (hsum : sumNumber G = 2)
    {f : V ⊕ Fin (sumNumber G) → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G)))) f)
    (hno : ∀ i₁ i₂ : Fin (sumNumber G), i₁ ≠ i₂ →
      ∀ u v : V, u ≠ v → f (.inr i₁) + f (.inr i₂) ≠ f (.inl u) + f (.inl v))
    {k : ℕ} (hk : 2 ≤ k) :
    sumNumber (G ⊕g pathGraph k) = 1 := by
  let iso : G ⊕g (⊥ : SimpleGraph (Fin 2)) ≃g G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G))) :=
    Iso.sumCongr Iso.refl ⟨finCongr hsum.symm, fun {a b} ↦ by simp⟩
  let f₂ : V ⊕ Fin 2 → ℕ := f ∘ iso
  have hf₂ : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f₂ :=
    ((Iso.isSumLabeling_comp_iff iso)).mpr hf
  have hne01 : finCongr hsum.symm 0 ≠ finCongr hsum.symm 1 :=
    (finCongr hsum.symm).injective.ne (by decide)
  exact sumNumber_sum_pathGraph_of_sumNumber_eq_two hnoiso hsum hf₂
    (fun u v huv ↦ hno _ _ hne01 u v huv) hk

end TwoIsolateExtension

/-! ### 2. Preservation of Sum Number One and Multi-Path Unions -/

section OneIsolateAndMultiPath

/-- If a finite graph `G` without isolated vertices satisfies `G.sumNumber = 1`, then
`(G ⊕g pathGraph k).sumNumber = 1` for every `k ≥ 2`. -/
theorem sumNumber_sum_pathGraph_of_sumNumber_eq_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hnoiso : G.HasNoIsolatedVertices) (h1 : sumNumber G = 1) {k : ℕ} (hk : 2 ≤ k) :
    sumNumber (G ⊕g pathGraph k) = 1 := by
  classical
  have : Nonempty (V ⊕ Fin k) := ⟨.inr ⟨0, by omega⟩⟩
  refine le_antisymm ?_ (sumNumber_pos_of_hasNoIsolatedVertices
    (hasNoIsolatedVertices_sum hnoiso (hasNoIsolatedVertices_pathGraph hk)))
  obtain ⟨f₀, hf₀⟩ := isSumGraph_iff.mp (isSumGraph_sum_bot_sumNumber G)
  let iso₀ : G ⊕g (⊥ : SimpleGraph (Fin 1)) ≃g G ⊕g (⊥ : SimpleGraph (Fin (sumNumber G))) :=
    Iso.sumCongr Iso.refl ⟨finCongr h1.symm, fun {a b} ↦ by simp⟩
  let f : V ⊕ Fin 1 → ℕ := f₀ ∘ iso₀
  have hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 1))) f :=
    ((Iso.isSumLabeling_comp_iff iso₀)).mpr hf₀
  set ι := f (.inr 0)
  have hι_pos : 0 < ι := hf.pos (.inr 0)
  have hV_lt : ∀ v : V, f (.inl v) < ι := by
    intro v
    by_cases hV : Nonempty V
    · obtain ⟨i, _, hvi⟩ := hf.exists_inr_forall_inl_lt hnoiso
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      exact hvi v
    · exact False.elim (hV ⟨v⟩)
  have hf_parts := isSumLabeling_sum_bot_iff.mp hf
  have hPath := isSumLabeling_sum_bot_iff.mp
    (isSumLabeling_pathGraph_sum_bot_one (k := k) hι_pos (by omega : ι < 2 * ι))
  let g : (V ⊕ Fin k) ⊕ Fin 1 → ℕ :=
    Sum.elim (Sum.elim (fun v ↦ f (.inl v)) (fun i : Fin k ↦ sumFib ι (2 * ι) i.val))
      (fun _ ↦ sumFib ι (2 * ι) k)
  have hmono := sumFib_strictMono hι_pos (by omega : ι < 2 * ι)
  have hpos := sumFib_pos hι_pos (by omega : 0 < 2 * ι)
  have hfib_ge : ∀ m, 1 ≤ m → 2 * ι ≤ sumFib ι (2 * ι) m := fun m hm ↦ by
    simpa only [sumFib_one] using hmono.monotone hm
  have hlt_fib : ∀ (v : V) (m : ℕ), 1 ≤ m → f (.inl v) < sumFib ι (2 * ι) m := fun v m hm ↦
    lt_of_lt_of_le ((hV_lt v).trans (by omega : ι < 2 * ι)) (hfib_ge m hm)
  have hno_cross : ∀ (u : V) (i : Fin k) (z : (V ⊕ Fin k) ⊕ Fin 1),
      f (.inl u) + sumFib ι (2 * ι) i.val ≠ g z := by
    intro u i z hsum
    rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
    · have hi0' : i.val = 0 := by omega
      rw [hi0', sumFib_zero] at hsum
      rcases z with (w | j) | _
      · exact hf_parts.2.2.2.1 u 0 (.inl w) hsum
      · change f (.inl u) + ι = sumFib ι (2 * ι) j.val at hsum
        by_cases hj0 : j.val = 0
        · rw [hj0, sumFib_zero] at hsum
          have := hf.pos (.inl u)
          omega
        · have hj1 : 1 ≤ j.val := by omega
          have hge := hfib_ge j.val hj1
          have hu := hV_lt u
          omega
      · have hge := hfib_ge k (by omega)
        have hu := hV_lt u
        change f (.inl u) + ι = sumFib ι (2 * ι) k at hsum
        omega
    · have hlow : 2 * ι < f (.inl u) + 2 * ι := Nat.lt_add_of_pos_left (hf.pos (.inl u))
      have hhigh : f (.inl u) + 2 * ι < 3 * ι := by have := hV_lt u; omega
      rw [hi1, sumFib_one] at hsum
      rcases z with (w | j) | _
      · have := hV_lt w
        change f (.inl u) + 2 * ι = f (.inl w) at hsum
        omega
      · change f (.inl u) + 2 * ι = sumFib ι (2 * ι) j.val at hsum
        by_cases hj0 : j.val = 0
        · rw [hj0, sumFib_zero] at hsum; omega
        · by_cases hj1 : j.val = 1
          · rw [hj1, sumFib_one] at hsum; omega
          · have hge : 3 * ι ≤ sumFib ι (2 * ι) j.val := by
              have h2j : 2 ≤ j.val := by omega
              have hle2 := hmono.monotone h2j
              rw [sumFib_add_two, sumFib_zero, sumFib_one] at hle2
              omega
            omega
      · have hge : 3 * ι ≤ sumFib ι (2 * ι) k := by
          have hle2 := hmono.monotone hk
          rw [sumFib_add_two, sumFib_zero, sumFib_one] at hle2
          omega
        change f (.inl u) + 2 * ι = sumFib ι (2 * ι) k at hsum
        omega
    · have hlow : sumFib ι (2 * ι) i.val < f (.inl u) + sumFib ι (2 * ι) i.val :=
        Nat.lt_add_of_pos_left (hf.pos (.inl u))
      have hhigh : f (.inl u) + sumFib ι (2 * ι) i.val < sumFib ι (2 * ι) (i.val + 1) := by
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        have hltm : f (.inl u) < sumFib ι (2 * ι) m := by
          by_cases hm0 : m = 0
          · rw [hm0, sumFib_zero]; exact hV_lt u
          · exact hlt_fib u m (by omega)
        have hrec :
            sumFib ι (2 * ι) (i.val + 1) = sumFib ι (2 * ι) m + sumFib ι (2 * ι) i.val := by
          rw [hm, sumFib_add_two]
        omega
      rcases z with (w | j) | _
      · have hw := hlt_fib w i.val (by omega)
        change f (.inl u) + sumFib ι (2 * ι) i.val = f (.inl w) at hsum
        omega
      · change f (.inl u) + sumFib ι (2 * ι) i.val = sumFib ι (2 * ι) j.val at hsum
        rcases le_or_gt j.val i.val with hji | hij
        · have := hmono.monotone hji; omega
        · have hstep : i.val + 1 ≤ j.val := hij
          have := hmono.monotone hstep; omega
      · change f (.inl u) + sumFib ι (2 * ι) i.val = sumFib ι (2 * ι) k at hsum
        have hstep : i.val + 1 ≤ k := i.isLt
        have := hmono.monotone hstep
        omega
  refine sumNumber_le_of_isSumLabeling (f := g)
    (isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩)
  · rintro ((v | i) | _)
    · exact hf.pos (.inl v)
    · exact hpos i.val
    · exact hpos k
  · rintro ((u | i) | _) ((v | j) | _) heq
    · exact congrArg (Sum.inl : V ⊕ Fin k → (V ⊕ Fin k) ⊕ Fin 1)
        (congrArg (Sum.inl : V → V ⊕ Fin k) (Sum.inl.inj (hf.injective heq)))
    · change f (.inl u) = sumFib ι (2 * ι) j.val at heq
      by_cases hj0 : j.val = 0
      · rw [hj0, sumFib_zero] at heq
        exact absurd (hf.injective heq) (by simp)
      · have := hlt_fib u j.val (by omega)
        omega
    · have := hlt_fib u k (by omega)
      change f (.inl u) = sumFib ι (2 * ι) k at heq
      omega
    · change sumFib ι (2 * ι) i.val = f (.inl v) at heq
      by_cases hi0 : i.val = 0
      · rw [hi0, sumFib_zero] at heq
        exact absurd (hf.injective heq) (by simp)
      · have := hlt_fib v i.val (by omega)
        omega
    · change sumFib ι (2 * ι) i.val = sumFib ι (2 * ι) j.val at heq
      exact congrArg (Sum.inl : V ⊕ Fin k → (V ⊕ Fin k) ⊕ Fin 1)
        (congrArg (Sum.inr : Fin k → V ⊕ Fin k) (Fin.ext (hmono.injective heq)))
    · exact absurd heq (hmono i.isLt).ne
    · have := hlt_fib v k (by omega)
      change sumFib ι (2 * ι) k = f (.inl v) at heq
      omega
    · exact absurd heq.symm (hmono j.isLt).ne
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · rintro (u | i) (v | j) huv
    · constructor
      · intro hadj
        obtain ⟨w | t, hw⟩ := (hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mp
          (sum_adj_inl.mp hadj)
        · exact ⟨.inl (.inl w), hw⟩
        · have ht0 : t = 0 := Subsingleton.elim t 0
          subst ht0
          refine ⟨.inl (.inr ⟨0, by omega⟩), ?_⟩
          change f (.inl u) + f (.inl v) = sumFib ι (2 * ι) 0
          simpa [sumFib_zero] using hw
      · rintro ⟨(w | m) | _, hw⟩
        · exact sum_adj_inl.mpr ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr
            ⟨.inl w, hw⟩)
        · change f (.inl u) + f (.inl v) = sumFib ι (2 * ι) m.val at hw
          by_cases hm0 : m.val = 0
          · rw [hm0, sumFib_zero] at hw
            exact sum_adj_inl.mpr ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr
              ⟨.inr 0, hw⟩)
          · have hge := hfib_ge m.val (by omega)
            have hu := hV_lt u
            have hv := hV_lt v
            omega
        · have hge := hfib_ge k (by omega)
          have hu := hV_lt u
          have hv := hV_lt v
          change f (.inl u) + f (.inl v) = sumFib ι (2 * ι) k at hw
          omega
    · simp only [sum_adj, false_iff, not_exists]
      exact hno_cross u j
    · simp only [sum_adj, false_iff, not_exists]
      intro z hz
      exact hno_cross v i z (by rw [add_comm]; exact hz)
    · constructor
      · intro hadj
        obtain ⟨w | _, hw⟩ := (hPath.2.2.1 (fun h ↦ huv (congrArg Sum.inr h))).mp
          (sum_adj_inr.mp hadj)
        · exact ⟨.inl (.inr w), hw⟩
        · exact ⟨.inr 0, hw⟩
      · rintro ⟨(w | m) | _, hw⟩
        · have hneij : i.val ≠ j.val := Fin.val_ne_of_ne (fun h ↦ huv (congrArg Sum.inr h))
          have hge : 3 * ι ≤ sumFib ι (2 * ι) i.val + sumFib ι (2 * ι) j.val := by
            rcases Nat.lt_or_gt_of_ne hneij with hij | hji
            · have hi0 : ι ≤ sumFib ι (2 * ι) i.val := by
                simpa using hmono.monotone (Nat.zero_le i.val)
              have hj1 : 2 * ι ≤ sumFib ι (2 * ι) j.val := hfib_ge j.val (by omega)
              omega
            · have hj0 : ι ≤ sumFib ι (2 * ι) j.val := by
                simpa using hmono.monotone (Nat.zero_le j.val)
              have hi1 : 2 * ι ≤ sumFib ι (2 * ι) i.val := hfib_ge i.val (by omega)
              omega
          have hwlt := hV_lt w
          change sumFib ι (2 * ι) i.val + sumFib ι (2 * ι) j.val = f (.inl w) at hw
          omega
        · exact sum_adj_inr.mpr ((hPath.2.2.1 (fun h ↦ huv (congrArg Sum.inr h))).mpr ⟨.inl m, hw⟩)
        · exact sum_adj_inr.mpr ((hPath.2.2.1 (fun h ↦ huv (congrArg Sum.inr h))).mpr ⟨.inr 0, hw⟩)
  · rintro (u | i) _ z hz
    · have hu := hV_lt u
      have hk_ge := hfib_ge k (by omega)
      rcases z with (w | j) | _
      · have hw := hV_lt w
        change f (.inl u) + sumFib ι (2 * ι) k = f (.inl w) at hz
        omega
      · have hj : sumFib ι (2 * ι) j.val ≤ sumFib ι (2 * ι) k := hmono.monotone j.isLt.le
        have hupos := hf.pos (.inl u)
        change f (.inl u) + sumFib ι (2 * ι) k = sumFib ι (2 * ι) j.val at hz
        omega
      · have hupos := hf.pos (.inl u)
        change f (.inl u) + sumFib ι (2 * ι) k = sumFib ι (2 * ι) k at hz
        omega
    · rcases z with (w | j) | _
      · have hw := hV_lt w
        have hk_ge := hfib_ge k (by omega)
        change sumFib ι (2 * ι) i.val + sumFib ι (2 * ι) k = f (.inl w) at hz
        omega
      · exact hPath.2.2.2.1 i 0 (.inl j) hz
      · exact hPath.2.2.2.1 i 0 (.inr 0) hz
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- Appending any collection `ps` of paths of order at least `2` to a finite isolate-free graph
`G` with `G.sumNumber = 1` preserves sum number `1`. -/
theorem sumNumber_sum_pathListGraph_of_sumNumber_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hnoiso : G.HasNoIsolatedVertices) (h1 : sumNumber G = 1) :
    ∀ {ps : List ℕ}, (∀ k ∈ ps, 2 ≤ k) → sumNumber (G ⊕g pathListGraph ps) = 1
  | [], _ => by
    let iso : (G ⊕g pathListGraph []) ≃g G :=
      ⟨Equiv.sumEmpty V Empty,
        by rintro (u | e) (v | e') <;> first | exact e.elim | exact e'.elim | exact Iff.rfl⟩
    exact (Iso.sumNumber_eq iso).trans h1
  | k :: ps', hps => by
    have hk : 2 ≤ k := hps k (by simp)
    have hps' : ∀ m ∈ ps', 2 ≤ m := fun m hm ↦ hps m (by simp [hm])
    have hGk : sumNumber (G ⊕g pathGraph k) = 1 :=
      sumNumber_sum_pathGraph_of_sumNumber_eq_one hnoiso h1 hk
    have hno_Gk : (G ⊕g pathGraph k).HasNoIsolatedVertices :=
      hasNoIsolatedVertices_sum hnoiso (hasNoIsolatedVertices_pathGraph hk)
    have ih := sumNumber_sum_pathListGraph_of_sumNumber_eq_one hno_Gk hGk hps'
    let iso : (G ⊕g pathListGraph (k :: ps')) ≃g ((G ⊕g pathGraph k) ⊕g pathListGraph ps') :=
      Iso.sumAssoc.symm
    exact (Iso.sumNumber_eq iso).trans ih

/-- Every nonempty disjoint union of paths of order at least `2` has sum number `1`. -/
theorem sumNumber_pathListGraph {ps : List ℕ} (hne : ps ≠ []) (hps : ∀ k ∈ ps, 2 ≤ k) :
    sumNumber (pathListGraph ps) = 1 := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons k ps' =>
    have hk : 2 ≤ k := hps k (by simp)
    have hps' : ∀ m ∈ ps', 2 ≤ m := fun m hm ↦ hps m (by simp [hm])
    have hk1 : sumNumber (pathGraph k) = 1 := sumNumber_pathGraph hk
    have hstep := sumNumber_sum_pathListGraph_of_sumNumber_eq_one
      (hasNoIsolatedVertices_pathGraph hk) hk1 hps'
    let iso : pathListGraph (k :: ps') ≃g (pathGraph k ⊕g pathListGraph ps') := Iso.refl
    exact (Iso.sumNumber_eq iso).trans hstep

/-- Appending any nonempty collection `ps` of paths of order at least `2` to a finite isolate-free
graph `G` with `G.sumNumber = 2` satisfying the two-isolate non-collision invariant yields sum
number `1`. -/
theorem sumNumber_sum_pathListGraph_of_sumNumber_eq_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hnoiso : G.HasNoIsolatedVertices) (h2 : sumNumber G = 2)
    {f : V ⊕ Fin 2 → ℕ} (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hno : ∀ u v : V, u ≠ v → f (.inr 0) + f (.inr 1) ≠ f (.inl u) + f (.inl v))
    {ps : List ℕ} (hne : ps ≠ []) (hps : ∀ k ∈ ps, 2 ≤ k) :
    sumNumber (G ⊕g pathListGraph ps) = 1 := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons k ps' =>
    have hk : 2 ≤ k := hps k (by simp)
    have hps' : ∀ m ∈ ps', 2 ≤ m := fun m hm ↦ hps m (by simp [hm])
    have hGk : sumNumber (G ⊕g pathGraph k) = 1 :=
      sumNumber_sum_pathGraph_of_sumNumber_eq_two hnoiso h2 hf hno hk
    have hno_Gk : (G ⊕g pathGraph k).HasNoIsolatedVertices :=
      hasNoIsolatedVertices_sum hnoiso (hasNoIsolatedVertices_pathGraph hk)
    have ih := sumNumber_sum_pathListGraph_of_sumNumber_eq_one hno_Gk hGk hps'
    let iso : (G ⊕g pathListGraph (k :: ps')) ≃g ((G ⊕g pathGraph k) ⊕g pathListGraph ps') :=
      Iso.sumAssoc.symm
    exact (Iso.sumNumber_eq iso).trans ih

end OneIsolateAndMultiPath

end Papers.arxiv_2301_02178
