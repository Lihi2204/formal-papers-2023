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

public import Papers.arxiv_2301_02178.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Long-Cycle Fibonacci Schemes, `C₅` Special Cases, and `3 C₅` Examples (`arXiv:2301.02178`)

This module formalizes Section 4.2.1 (*Dealing with long cycles*, lines 966–1129) of Henning
Fernau and Kshitij Gajjar, *Sum Labelling Graphs of Maximum Degree Two* (`arXiv:2301.02178`),
under standard Lean axioms:

- **Fibonacci long-cycle chaining (`n ≥ 5`) and Lemma 6**: `fibCycleChainLabel`,
  `isSumLabeling_fibCycleChainLabel`, `fibCycleChainLabel_hasNTAP`, `fibCycleLabel`,
  `isSumLabeling_fibCycleLabel`, `fibCycleLabel_vertex_eq_fib`, and
  `fibCycleLabel_isolates_eq_fib`.
- **`C₅` Fibonacci base and STT `C₅`/`C₆`/`C₇` remarks**: `c5FibBaseLabel`,
  `isSumLabeling_c5FibBaseLabel`, `not_isSumLabeling_stt_five`,
  `not_isSumLabeling_sttOddCycleLabel_five`, `not_isSumLabeling_sttEvenCycleLabel_four`,
  `isSumLabeling_stt_six`, and `isSumLabeling_stt_seven`.
- **Lemma 7 counterexamples and sharp repairs**:
  `not_isSumLabeling_c5Special_typo`, `not_isSumLabeling_c5_n3_of_range_eq`,
  `c5SpecialThreeIsoRepaired`, `isSumLabeling_c5SpecialThreeIsoRepaired`,
  `c5OptimalNTAPBaseLabel`, `isSumLabeling_c5OptimalNTAPBaseLabel`,
  `c5OptimalNTAPBaseLabel_invariants`, `not_isSumLabeling_c5_sum_c3_typo`,
  `not_isSumLabeling_c5_sum_c3_of_range_eq`, and `isSumLabeling_c5_sum_c3_repaired`.
- **Lemma 8 parametric and concrete schemes**: `c5c4ParamLabel`,
  `not_isSumLabeling_c5c4ParamLabel_three_mul`, `isSumLabeling_c5c4ParamLabel`,
  `c5c4SpecialLabel`, `isSumLabeling_c5c4SpecialLabel`, `c5c4SpecialLabel_invariants`, and
  `isSumLabeling_c5_sum_c4_special`.
- **Figures 8 and 9**:
  `isSumLabeling_fig8_threeC5`, `not_isSumLabeling_fig9_threeC5_typo`,
  `not_isSumLabeling_fig9_threeC5_of_range_eq`, and `isSumLabeling_fig9_threeC5_repaired`.

## Source correspondence

Corresponds to Section 4.2.1 of `main.tex` (`arXiv:2301.02178`,
lines 966–1129).
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### Internal Helpers -/

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, hn⟩ => absurd hn (by omega)

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨_ + 3, hn⟩ => absurd hn (by omega)

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨_ + 4, hn⟩ => absurd hn (by omega)

private lemma fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4
  | ⟨_ + 5, hn⟩ => absurd hn (by omega)

private lemma fin6_cases {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ i : Fin 6, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5
  | ⟨_ + 6, hn⟩ => absurd hn (by omega)

private lemma sumElim_injective {A B C : Type*} {f : A → C} {g : B → C}
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : ∀ a b, f a ≠ g b) :
    Function.Injective (Sum.elim f g)
  | .inl _, .inl _, h => congrArg Sum.inl (hf h)
  | .inl a, .inr b, h => absurd h (hd a b)
  | .inr b, .inl a, h => absurd h.symm (hd a b)
  | .inr _, .inr _, h => congrArg Sum.inr (hg h)

private def NoThreeAdj {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ u v₁ v₂ v₃ : W, H.Adj u v₁ → H.Adj u v₂ → H.Adj u v₃ →
    v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → False

private lemma noThreeAdj_bot {W : Type*} : NoThreeAdj (⊥ : SimpleGraph W) :=
  fun _ _ _ _ h _ _ _ _ _ ↦ h

private lemma noThreeAdj_sum {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (hG : NoThreeAdj G) (hH : NoThreeAdj H) : NoThreeAdj (G ⊕g H) := by
  rintro (u | w) (v₁ | w₁) (v₂ | w₂) (v₃ | w₃) h1 h2 h3 h12 h13 h23
  · exact hG u v₁ v₂ v₃ (sum_adj_inl.mp h1) (sum_adj_inl.mp h2) (sum_adj_inl.mp h3)
      (fun h ↦ h12 (congrArg Sum.inl h)) (fun h ↦ h13 (congrArg Sum.inl h))
      (fun h ↦ h23 (congrArg Sum.inl h))
  all_goals simp only [sum_adj] at h1 h2 h3
  exact hH w w₁ w₂ w₃ h1 h2 h3 (fun h ↦ h12 (congrArg Sum.inr h))
    (fun h ↦ h13 (congrArg Sum.inr h)) (fun h ↦ h23 (congrArg Sum.inr h))

private lemma noThreeAdj_cycleGraph {n : ℕ} (hn : 3 ≤ n) : NoThreeAdj (cycleGraph n) := by
  intro u v₁ v₂ v₃ h1 h2 h3 h12 h13 h23
  rw [cycleGraph_adj_iff_val hn] at h1 h2 h3
  have := Fin.val_ne_of_ne h12; have := Fin.val_ne_of_ne h13; have := Fin.val_ne_of_ne h23
  omega

private lemma not_isSumLabeling_of_noThreeAdj_subset {W : Type*} {H : SimpleGraph W}
    (hH : NoThreeAdj H) {f : W → ℕ}
    (hsub : ({1, 3, 4, 7, 9, 12} : Set ℕ) ⊆ Set.range f) : ¬ (IsSumLabeling H) f := by
  intro hf
  obtain ⟨x1, hx1⟩ := hsub (by simp : (1 : ℕ) ∈ {1, 3, 4, 7, 9, 12})
  obtain ⟨x3, hx3⟩ := hsub (by simp : (3 : ℕ) ∈ {1, 3, 4, 7, 9, 12})
  obtain ⟨x4, hx4⟩ := hsub (by simp : (4 : ℕ) ∈ {1, 3, 4, 7, 9, 12})
  obtain ⟨x7, hx7⟩ := hsub (by simp : (7 : ℕ) ∈ {1, 3, 4, 7, 9, 12})
  obtain ⟨x9, hx9⟩ := hsub (by simp : (9 : ℕ) ∈ {1, 3, 4, 7, 9, 12})
  obtain ⟨x12, hx12⟩ := hsub (by simp : (12 : ℕ) ∈ {1, 3, 4, 7, 9, 12})
  exact hH x3 x1 x4 x9
    (hf.adj_of_add_eq (w := x4) (fun h ↦ by have := congrArg f h; omega) (by omega))
    (hf.adj_of_add_eq (w := x7) (fun h ↦ by have := congrArg f h; omega) (by omega))
    (hf.adj_of_add_eq (w := x12) (fun h ↦ by have := congrArg f h; omega) (by omega))
    (fun h ↦ by have := congrArg f h; omega) (fun h ↦ by have := congrArg f h; omega)
    (fun h ↦ by have := congrArg f h; omega)

/-! ### 1. Fibonacci Long-Cycle Chaining (`n ≥ 5`) and Lemma 6 -/

section FibonacciCycles

variable {V : Type*} {G : SimpleGraph V}

/-- Extended labelling attaching a cycle `cycleGraph n` (`n ≥ 5`) onto `(G ⊕g ⊥₂)` using the
generalized Fibonacci progression `sumFib (f (.inr 0)) (f (.inr 1))`. -/
@[expose]
def fibCycleChainLabel (f : V ⊕ Fin 2 → ℕ) (n : ℕ) : (V ⊕ Fin n) ⊕ Fin 2 → ℕ :=
  Sum.elim
    (Sum.elim (fun v ↦ f (.inl v)) (fun i : Fin n ↦ sumFib (f (.inr 0)) (f (.inr 1)) i.val))
    ![sumFib (f (.inr 0)) (f (.inr 1)) (n - 1) + f (.inr 0),
      sumFib (f (.inr 0)) (f (.inr 1)) n]

/-- Definitional expansion of `fibCycleChainLabel`. -/
theorem fibCycleChainLabel_def (f : V ⊕ Fin 2 → ℕ) (n : ℕ) :
    fibCycleChainLabel f n =
      Sum.elim
        (Sum.elim (fun v ↦ f (.inl v)) (fun i : Fin n ↦ sumFib (f (.inr 0)) (f (.inr 1)) i.val))
        ![sumFib (f (.inr 0)) (f (.inr 1)) (n - 1) + f (.inr 0),
          sumFib (f (.inr 0)) (f (.inr 1)) n] := rfl

@[simp] theorem fibCycleChainLabel_inl_inl (f : V ⊕ Fin 2 → ℕ) (n : ℕ) (v : V) :
    fibCycleChainLabel f n (.inl (.inl v)) = f (.inl v) := rfl

@[simp] theorem fibCycleChainLabel_inl_inr (f : V ⊕ Fin 2 → ℕ) (n : ℕ) (i : Fin n) :
    fibCycleChainLabel f n (.inl (.inr i)) = sumFib (f (.inr 0)) (f (.inr 1)) i.val := rfl

@[simp] theorem fibCycleChainLabel_inr (f : V ⊕ Fin 2 → ℕ) (n : ℕ) (i : Fin 2) :
    fibCycleChainLabel f n (.inr i) =
      ![sumFib (f (.inr 0)) (f (.inr 1)) (n - 1) + f (.inr 0),
        sumFib (f (.inr 0)) (f (.inr 1)) n] i := rfl

/-- Generalized Fibonacci sum labelling `λ_n(x, y)` of `cycleGraph n ⊕g ⊥₂` (`n ≥ 5`). -/
@[expose]
def fibCycleLabel (n x y : ℕ) : Fin n ⊕ Fin 2 → ℕ :=
  Sum.elim (fun i : Fin n ↦ sumFib x (x + y) i.val)
    ![sumFib x (x + y) (n - 1) + x, sumFib x (x + y) n]

/-- Definitional expansion of `fibCycleLabel`. -/
theorem fibCycleLabel_def (n x y : ℕ) :
    fibCycleLabel n x y =
      Sum.elim (fun i : Fin n ↦ sumFib x (x + y) i.val)
        ![sumFib x (x + y) (n - 1) + x, sumFib x (x + y) n] := rfl

@[simp] theorem fibCycleLabel_inl (n x y : ℕ) (i : Fin n) :
    fibCycleLabel n x y (.inl i) = sumFib x (x + y) i.val := rfl

@[simp] theorem fibCycleLabel_inr (n x y : ℕ) (j : Fin 2) :
    fibCycleLabel n x y (.inr j) = ![sumFib x (x + y) (n - 1) + x, sumFib x (x + y) n] j := rfl

/-- Attaching a long cycle `cycleGraph n` (`n ≥ 5`) via `fibCycleChainLabel` preserves `2`-isolate
sum-labelling validity together with all isolate-ordering and difference invariants required for
subsequent cycle or triangle extensions. -/
theorem isSumLabeling_fibCycleChainLabel {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax0 : ∀ v : V, f (.inl v) < f (.inr 0))
    (hlt : f (.inr 0) < f (.inr 1)) {n : ℕ} (hn : 5 ≤ n) :
    IsSumLabeling ((G ⊕g cycleGraph n) ⊕g (⊥ : SimpleGraph (Fin 2))) (fibCycleChainLabel f n) ∧
    (∀ w : V ⊕ Fin n, fibCycleChainLabel f n (.inl w) < fibCycleChainLabel f n (.inr 0)) ∧
    fibCycleChainLabel f n (.inr 0) < fibCycleChainLabel f n (.inr 1) ∧
    fibCycleChainLabel f n (.inr 1) - fibCycleChainLabel f n (.inr 0) ∉
      Set.range (fibCycleChainLabel f n ∘ Sum.inl) ∧
    fibCycleChainLabel f n (.inr 1) ≠ 2 * fibCycleChainLabel f n (.inr 0) := by
  set a := f (.inr 0)
  set b := f (.inr 1)
  have ha : 0 < a := hf.pos (.inr 0)
  have hmono := sumFib_strictMono ha hlt
  have hpos := sumFib_pos ha (ha.trans hlt)
  have hf_parts := isSumLabeling_sum_bot_iff.mp hf
  let g := fibCycleChainLabel f n
  have hg_inl_inl : ∀ v : V, g (.inl (.inl v)) = f (.inl v) := fun _ ↦ rfl
  have hg_inl_inr : ∀ i : Fin n, g (.inl (.inr i)) = sumFib a b i.val := fun _ ↦ rfl
  have hg_inr0 : g (.inr 0) = sumFib a b (n - 1) + a := rfl
  have hg_inr1 : g (.inr 1) = sumFib a b n := rfl
  have h2eq : sumFib a b 2 = a + b := rfl
  have h3eq : sumFib a b 3 = b + (a + b) := rfl
  have ha_le_fib : ∀ k : ℕ, a ≤ sumFib a b k := fun k ↦ by
    simpa only [sumFib_zero] using hmono.monotone (Nat.zero_le k)
  have ha_lt_fib : ∀ {m : ℕ}, 3 ≤ m → a < sumFib a b m := fun {m} hm ↦ by
    simpa only [sumFib_zero] using hmono (by omega : 0 < m)
  have hrec : sumFib a b n = sumFib a b (n - 2) + sumFib a b (n - 1) := by
    conv_lhs => rw [show n = (n - 2) + 2 from by omega]
    rw [sumFib_add_two, show (n - 2) + 1 = n - 1 from by omega]
  have hι12_lt : g (.inr 0) < g (.inr 1) := by
    rw [hg_inr0, hg_inr1, hrec]; have := ha_lt_fib (m := n - 2) (by omega); omega
  have hV_lt_ι1 : ∀ w : V ⊕ Fin n, g (.inl w) < g (.inr 0) := by
    rintro (v | i)
    · rw [hg_inl_inl, hg_inr0]; have := ha_le_fib (n - 1); have := hmax0 v; omega
    · rw [hg_inl_inr, hg_inr0]; have := hmono.monotone (by omega : i.val ≤ n - 1); omega
  have hle_inr1 : ∀ z : (V ⊕ Fin n) ⊕ Fin 2, g z ≤ g (.inr 1) := by
    rintro ((w | m) | l)
    · exact (hV_lt_ι1 (.inl w)).le.trans hι12_lt.le
    · exact (hV_lt_ι1 (.inr m)).le.trans hι12_lt.le
    · induction l using fin2_cases <;> [exact hι12_lt.le; exact le_rfl]
  have hnot_old_fib : ∀ (v : V) (m : ℕ), 2 ≤ m → f (.inl v) + a < sumFib a b m := fun v m hm ↦ by
    have := hmax0 v; have := hmono.monotone hm; omega
  have hno_fib_sub : ∀ i : Fin n, a + sumFib a b i.val ≠ sumFib a b (n - 2) := fun i heq ↦ by
    have heq' : sumFib a b 0 + sumFib a b i.val = sumFib a b (n - 2) := heq
    by_cases hi0 : i.val = 0
    · rw [hi0, sumFib_zero] at heq'; have := hmono.monotone (by omega : 3 ≤ n - 2); omega
    · obtain ⟨_, _⟩ := (sumFib_add_eq_iff ha hlt (by omega : 0 < i.val)).mp heq'; omega
  have hno_cross : ∀ (u : V) (i : Fin n) (z : (V ⊕ Fin n) ⊕ Fin 2),
      f (.inl u) + sumFib a b i.val ≠ g z := by
    intro u i z hsum
    rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
    · rw [show i.val = 0 from by omega, sumFib_zero] at hsum
      rcases z with (w | j) | k
      · exact hf_parts.2.2.2.1 u 0 (.inl w) hsum
      · rw [hg_inl_inr] at hsum
        by_cases hj0 : j.val = 0
        · rw [hj0, sumFib_zero] at hsum; have := hf.pos (.inl u); omega
        · by_cases hj1 : j.val = 1
          · rw [hj1, sumFib_one] at hsum; exact hf_parts.2.2.2.1 u 0 (.inr 1) hsum
          · have := hnot_old_fib u j.val (by omega); omega
      · have := hnot_old_fib u (n - 1) (by omega); have := hnot_old_fib u n (by omega)
        induction k using fin2_cases <;> [rw [hg_inr0] at hsum; rw [hg_inr1] at hsum] <;> omega
    · rw [hi1, sumFib_one] at hsum
      have := hmax0 u; have := hf.pos (.inl u)
      rcases z with (w | j) | k
      · exact hf_parts.2.2.2.1 u 1 (.inl w) hsum
      · rw [hg_inl_inr] at hsum
        rcases lt_or_ge j.val 3 with hjlt | hjge
        · rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj <;>
            rw [hj] at hsum <;> [rw [sumFib_zero] at hsum; rw [sumFib_one] at hsum;
              rw [h2eq] at hsum] <;> omega
        · have := hmono.monotone hjge; omega
      · have := hmono.monotone (by omega : 3 ≤ n - 1); have := hmono.monotone (by omega : 3 ≤ n)
        induction k using fin2_cases <;> [rw [hg_inr0] at hsum; rw [hg_inr1] at hsum] <;> omega
    · have hlow : sumFib a b i.val < f (.inl u) + sumFib a b i.val :=
        Nat.lt_add_of_pos_left (hf.pos (.inl u))
      have hhigh : f (.inl u) + sumFib a b i.val < sumFib a b (i.val + 1) := by
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        have hlt_m : f (.inl u) < sumFib a b m := by
          by_cases hm0 : m = 0
          · rw [hm0, sumFib_zero]; exact hmax0 u
          · exact (hmax0 u).trans (by simpa only [sumFib_zero] using hmono (by omega : 0 < m))
        rw [hm, sumFib_add_two]; omega
      rcases z with (w | j) | k
      · have := (hmax0 w).trans (by simpa only [sumFib_zero] using hmono (by omega : 0 < i.val))
        rw [hg_inl_inl] at hsum; omega
      · rw [hg_inl_inr] at hsum
        rcases le_or_gt j.val i.val with hji | hij
        · have := hmono.monotone hji; omega
        · have := hmono.monotone (Nat.add_one_le_iff.mpr hij); omega
      · induction k using fin2_cases
        · rw [hg_inr0] at hsum
          by_cases hi_last : i.val = n - 1
          · rw [hi_last] at hsum; have := hmax0 u; omega
          · have := hmono.monotone (by omega : i.val + 1 ≤ n - 1); omega
        · rw [hg_inr1] at hsum
          have := hmono.monotone (Nat.add_one_le_iff.mpr i.isLt); omega
  have his : IsSumLabeling ((G ⊕g cycleGraph n) ⊕g (⊥ : SimpleGraph (Fin 2))) g := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ((v | i) | k)
      · exact hf.pos (.inl v)
      · exact hpos i.val
      · induction k using fin2_cases <;> [exact Nat.add_pos_right _ ha; exact hpos n]
    · refine sumElim_injective
        (sumElim_injective (fun u v h ↦ Sum.inl.inj (hf.injective h))
          (fun i j h ↦ Fin.ext (hmono.injective h)) fun u j ↦ ?_)
        (fun k l h ↦ ?_) fun w l ↦ ?_
      · exact ((hmax0 u).trans_le (ha_le_fib j.val)).ne
      · induction k using fin2_cases <;> induction l using fin2_cases <;>
          first | rfl | exact absurd h hι12_lt.ne | exact absurd h hι12_lt.ne'
      · have h1 := hV_lt_ι1 w
        induction l using fin2_cases <;> [exact h1.ne; exact (h1.trans hι12_lt).ne]
    · rintro (u | i) (v | j) huv
      · constructor
        · intro hadj
          obtain ⟨w | k, hw⟩ :=
            (hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mp (sum_adj_inl.mp hadj)
          · exact ⟨.inl (.inl w), hw⟩
          · induction k using fin2_cases
            · exact ⟨.inl (.inr ⟨0, by omega⟩), by simpa [g, fibCycleChainLabel] using hw⟩
            · exact ⟨.inl (.inr ⟨1, by omega⟩), by simpa [g, fibCycleChainLabel] using hw⟩
        · rintro ⟨(w | m) | k, hw⟩
          · exact sum_adj_inl.mpr
              ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr ⟨.inl w, hw⟩)
          · rw [hg_inl_inl, hg_inl_inl, hg_inl_inr] at hw
            by_cases hm0 : m.val = 0
            · rw [hm0, sumFib_zero] at hw
              exact sum_adj_inl.mpr
                ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr ⟨.inr 0, hw⟩)
            · by_cases hm1 : m.val = 1
              · rw [hm1, sumFib_one] at hw
                exact sum_adj_inl.mpr
                  ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr ⟨.inr 1, hw⟩)
              · have := hmono.monotone (by omega : 2 ≤ m.val)
                have := hmax0 u; have := hmax0 v; omega
          · have := hmax0 v; have := hnot_old_fib u (n - 1) (by omega)
            have := hnot_old_fib u n (by omega)
            induction k using fin2_cases <;>
              [rw [hg_inl_inl, hg_inl_inl, hg_inr0] at hw;
               rw [hg_inl_inl, hg_inl_inl, hg_inr1] at hw] <;> omega
      · simp only [sum_adj, false_iff, not_exists]; exact hno_cross u j
      · simp only [sum_adj, false_iff, not_exists]
        intro z hz; exact hno_cross v i z (by rw [add_comm]; exact hz)
      · have hne : i.val ≠ j.val := Fin.val_ne_of_ne (fun h ↦ huv (congrArg Sum.inr h))
        rw [sum_adj_inr, cycleGraph_adj_iff_val (by omega)]
        constructor
        · rintro (h | h | ⟨hi0, hj1⟩ | ⟨hj0, hi1⟩)
          · have hsum : sumFib a b i.val + sumFib a b j.val = sumFib a b (i.val + 2) := by
              rw [sumFib_add_two, h]
            by_cases hi2 : i.val + 2 < n
            · exact ⟨.inl (.inr ⟨i.val + 2, hi2⟩), hsum⟩
            · have hin2 : i.val = n - 2 := by omega
              rw [hin2, show n - 2 + 2 = n from by omega] at hsum
              exact ⟨.inr 1, by rw [hg_inl_inr, hg_inl_inr, hg_inr1, hin2]; exact hsum⟩
          · have hsum : sumFib a b i.val + sumFib a b j.val = sumFib a b (j.val + 2) := by
              rw [sumFib_add_two, add_comm, h]
            by_cases hj2 : j.val + 2 < n
            · exact ⟨.inl (.inr ⟨j.val + 2, hj2⟩), hsum⟩
            · have hjn2 : j.val = n - 2 := by omega
              rw [hjn2, show n - 2 + 2 = n from by omega] at hsum
              exact ⟨.inr 1, by rw [hg_inl_inr, hg_inl_inr, hg_inr1, hjn2]; exact hsum⟩
          · exact ⟨.inr 0, by rw [hg_inl_inr, hg_inl_inr, hg_inr0, hi0, hj1, sumFib_zero, add_comm]⟩
          · exact ⟨.inr 0, by rw [hg_inl_inr, hg_inl_inr, hg_inr0, hj0, hi1, sumFib_zero]⟩
        · rintro ⟨(w | m) | k, hw⟩
          · rw [hg_inl_inr, hg_inl_inr, hg_inl_inl] at hw
            have := hmax0 w; have := ha_le_fib i.val; have := ha_le_fib j.val; omega
          · rw [hg_inl_inr, hg_inl_inr, hg_inl_inr] at hw
            rcases Nat.lt_or_gt_of_ne hne with hlt_ij | hgt_ij
            · exact Or.inl ((sumFib_add_eq_iff ha hlt hlt_ij).mp hw).2
            · have hw' : sumFib a b j.val + sumFib a b i.val = sumFib a b m.val := by omega
              exact Or.inr (Or.inl ((sumFib_add_eq_iff ha hlt hgt_ij).mp hw').2)
          · induction k using fin2_cases
            · rw [hg_inl_inr, hg_inl_inr, hg_inr0] at hw
              have hrec1 : sumFib a b (n - 1) = sumFib a b (n - 3) + sumFib a b (n - 2) := by
                conv_lhs => rw [show n - 1 = (n - 3) + 2 from by omega]
                rw [sumFib_add_two, show (n - 3) + 1 = n - 2 from by omega]
              rcases Nat.lt_or_gt_of_ne hne with hlt_ij | hgt_ij
              · by_cases hjn : j.val = n - 1
                · rw [hjn] at hw
                  exact Or.inr (Or.inr (Or.inl ⟨hmono.injective
                    (by rw [sumFib_zero]; omega : sumFib a b i.val = sumFib a b 0), hjn⟩))
                · have := hmono.monotone (by omega : i.val ≤ n - 3)
                  have := hmono.monotone (by omega : j.val ≤ n - 2); omega
              · by_cases hin : i.val = n - 1
                · rw [hin] at hw
                  exact Or.inr (Or.inr (Or.inr ⟨hmono.injective
                    (by rw [sumFib_zero]; omega : sumFib a b j.val = sumFib a b 0), hin⟩))
                · have := hmono.monotone (by omega : j.val ≤ n - 3)
                  have := hmono.monotone (by omega : i.val ≤ n - 2); omega
            · rw [hg_inl_inr, hg_inl_inr, hg_inr1] at hw
              rcases Nat.lt_or_gt_of_ne hne with hlt_ij | hgt_ij
              · obtain ⟨_, _⟩ := (sumFib_add_eq_iff ha hlt hlt_ij).mp hw; omega
              · have hw' : sumFib a b j.val + sumFib a b i.val = sumFib a b n := by omega
                obtain ⟨_, _⟩ := (sumFib_add_eq_iff ha hlt hgt_ij).mp hw'; omega
    · rintro (u | i) k z hz
      · have hgu : 0 < g (.inl (.inl u)) := hf.pos (.inl u)
        have := hle_inr1 z
        induction k using fin2_cases
        · rcases z with (w | m) | l
          · have := hV_lt_ι1 (.inl w); omega
          · have := hV_lt_ι1 (.inr m); omega
          · induction l using fin2_cases
            · omega
            · rw [hg_inl_inl, hg_inr0, hg_inr1, hrec] at hz
              have := hnot_old_fib u (n - 2) (by omega); omega
        · omega
      · have hgi : 0 < g (.inl (.inr i)) := hpos i.val
        have := hle_inr1 z
        induction k using fin2_cases
        · rcases z with (w | m) | l
          · have := hV_lt_ι1 (.inl w); omega
          · have := hV_lt_ι1 (.inr m); omega
          · induction l using fin2_cases
            · omega
            · rw [hg_inl_inr, hg_inr0, hg_inr1, hrec] at hz
              exact hno_fib_sub i (by omega)
        · omega
    · intro k l hkl z hz
      have : 0 < g (.inr 0) := by rw [hg_inr0]; omega
      have : 0 < g (.inr 1) := hpos n
      have := hle_inr1 z
      induction k using fin2_cases <;> induction l using fin2_cases <;>
        first | exact absurd rfl hkl | omega
  refine ⟨his, hV_lt_ι1, hι12_lt, ?_, ?_⟩
  · have hdiff_eq : g (.inr 1) - g (.inr 0) = sumFib a b (n - 2) - a := by
      rw [hg_inr0, hg_inr1, hrec]; omega
    rintro ⟨v | i, hv⟩
    · change g (.inl (.inl v)) = g (.inr 1) - g (.inr 0) at hv
      rw [hg_inl_inl, hdiff_eq] at hv
      have := hmax0 v; have := hmono.monotone (by omega : 3 ≤ n - 2); omega
    · change g (.inl (.inr i)) = g (.inr 1) - g (.inr 0) at hv
      rw [hg_inl_inr, hdiff_eq] at hv
      have := ha_lt_fib (m := n - 2) (by omega)
      exact hno_fib_sub i (by omega)
  · change g (.inr 1) ≠ 2 * g (.inr 0)
    rw [hg_inr0, hg_inr1, hrec]
    have := hmono.monotone (by omega : n - 2 ≤ n - 1); omega

/-- Attaching a long cycle `cycleGraph n` (`n ≥ 5`) via `fibCycleChainLabel` preserves `HasNTAP`
because every newly introduced label strictly exceeds all labels in `Set.range f`. -/
theorem fibCycleChainLabel_hasNTAP {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax0 : ∀ v : V, f (.inl v) < f (.inr 0))
    (hlt : f (.inr 0) < f (.inr 1)) {n : ℕ} (hn : 5 ≤ n)
    (hntap : HasNTAP (Set.range f)) :
    HasNTAP (Set.range (fibCycleChainLabel f n)) := by
  have ha : 0 < f (.inr 0) := hf.pos (.inr 0)
  have hmono := sumFib_strictMono ha hlt
  have hst : ∀ x : V ⊕ Fin 2, f x ≤ f (.inr 1) := by
    rintro (u | j)
    · exact ((hmax0 u).trans hlt).le
    · induction j using fin2_cases <;> [exact hlt.le; exact le_rfl]
  refine hntap.mono_of_forall_gt ?_ ?_
  · rintro _ ⟨v | i, rfl⟩
    · exact ⟨.inl (.inl v), rfl⟩
    · induction i using fin2_cases <;>
        [exact ⟨.inl (.inr ⟨0, by omega⟩), rfl⟩; exact ⟨.inl (.inr ⟨1, by omega⟩), rfl⟩]
  · rintro t ⟨(v | i) | k, rfl⟩ ht_not s ⟨x, rfl⟩
    · exact False.elim (ht_not ⟨.inl v, rfl⟩)
    · have hi2 : 2 ≤ i.val := by
        by_contra hlt2
        rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
        · exact ht_not ⟨.inr 0, by simp [fibCycleChainLabel, h0]⟩
        · exact ht_not ⟨.inr 1, by simp [fibCycleChainLabel, h1]⟩
      have := hst x
      have : f (.inr 0) + f (.inr 1) ≤ sumFib (f (.inr 0)) (f (.inr 1)) i.val := by
        simpa [sumFib_add_two, sumFib_zero, sumFib_one] using hmono.monotone hi2
      dsimp [fibCycleChainLabel]; omega
    · have := hst x
      have : f (.inr 1) ≤ sumFib (f (.inr 0)) (f (.inr 1)) (n - 1) := by
        simpa [sumFib_one] using hmono.monotone (by omega : 1 ≤ n - 1)
      have : f (.inr 1) < sumFib (f (.inr 0)) (f (.inr 1)) n := by
        simpa [sumFib_one] using hmono (by omega : 1 < n)
      induction k using fin2_cases <;> simp only [fibCycleChainLabel_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> omega

/-- For `n ≥ 5`, `0 < x`, and `x ≤ y`, `fibCycleLabel n x y` is a valid `2`-isolate sum labelling
of `cycleGraph n ⊕g ⊥₂`. -/
theorem isSumLabeling_fibCycleLabel {n x y : ℕ} (hn : 5 ≤ n) (hx : 0 < x) (hxy : x ≤ y) :
    IsSumLabeling (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) (fibCycleLabel n x y) := by
  let f₀ : Empty ⊕ Fin 2 → ℕ := Sum.elim Empty.elim ![x, x + y]
  have hf₀ : IsSumLabeling ((⊥ : SimpleGraph Empty) ⊕g (⊥ : SimpleGraph (Fin 2))) f₀ := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, sumElim_injective (fun e ↦ e.elim) (fun i j h ↦ ?_)
      (fun e ↦ e.elim), fun u ↦ u.elim, fun u ↦ u.elim, ?_⟩
    · rintro (e | i)
      · exact e.elim
      · induction i using fin2_cases <;> simp [f₀] <;> omega
    · induction i using fin2_cases <;> induction j using fin2_cases <;> dsimp at h <;>
        first | rfl | omega
    · intro i j hij z
      induction i using fin2_cases <;> induction j using fin2_cases <;> rcases z with e | k <;>
        first | exact absurd rfl hij | exact e.elim |
          (induction k using fin2_cases <;> simp [f₀] <;> omega)
  have hchain := (isSumLabeling_fibCycleChainLabel hf₀ (fun e ↦ e.elim)
    (by dsimp [f₀]; omega) hn).1
  let iso : (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin 2))) ≃g
      (((⊥ : SimpleGraph Empty) ⊕g cycleGraph n) ⊕g (⊥ : SimpleGraph (Fin 2))) :=
    Iso.sumCongr ⟨(Equiv.emptySum Empty (Fin n)).symm, fun {a b} ↦ by simp⟩ Iso.refl
  have hcomp : fibCycleLabel n x y = fibCycleChainLabel f₀ n ∘ iso := by
    ext (i | k) <;> [rfl; (induction k using fin2_cases <;> rfl)]
  exact hcomp ▸ (Iso.isSumLabeling_comp_iff iso).mpr hchain

/-- Explicit Fibonacci-number formula `F(k + 1) * x + F(k) * y` (`0`-indexed `k : Fin n`) for
vertex labels of `fibCycleLabel n x y`. -/
theorem fibCycleLabel_vertex_eq_fib (n x y : ℕ) (i : Fin n) :
    fibCycleLabel n x y (.inl i) = Nat.fib (i.val + 1) * x + Nat.fib i.val * y := by
  rw [fibCycleLabel_inl, sumFib_eq_fib]

/-- Explicit Fibonacci-number formulas `(F(n) + 1) * x + F(n - 1) * y` and
`F(n + 1) * x + F(n) * y` for the two isolate labels of `fibCycleLabel n x y` (`1 ≤ n`). -/
theorem fibCycleLabel_isolates_eq_fib {n : ℕ} (hn : 1 ≤ n) (x y : ℕ) :
    fibCycleLabel n x y (.inr 0) = (Nat.fib n + 1) * x + Nat.fib (n - 1) * y ∧
      fibCycleLabel n x y (.inr 1) = Nat.fib (n + 1) * x + Nat.fib n * y := by
  refine ⟨?_, by simp only [fibCycleLabel_inr, Matrix.cons_val_one, Matrix.cons_val_zero,
    sumFib_eq_fib]⟩
  simp only [fibCycleLabel_inr, Matrix.cons_val_zero, sumFib_eq_fib,
    show n - 1 + 1 = n from by omega]
  ring

end FibonacciCycles

/-! ### 2. `C₅` Fibonacci Base and Singla–Tiwari–Tripathi `C₅`/`C₆`/`C₇` Remarks -/

section C5FibBaseAndSTT

/-- Concrete Fibonacci `2`-isolate sum labelling `(1, 2, 3, 5, 8; 9, 13)` of `cycleGraph 5 ⊕g ⊥₂`
(`fibCycleLabel 5 1 1`). -/
@[expose]
def c5FibBaseLabel : Fin 5 ⊕ Fin 2 → ℕ := Sum.elim ![1, 2, 3, 5, 8] ![9, 13]

/-- Definitional expansion of `c5FibBaseLabel`. -/
theorem c5FibBaseLabel_def : c5FibBaseLabel = Sum.elim ![1, 2, 3, 5, 8] ![9, 13] := rfl

@[simp] theorem c5FibBaseLabel_inl (i : Fin 5) :
    c5FibBaseLabel (.inl i) = ![1, 2, 3, 5, 8] i := rfl

@[simp] theorem c5FibBaseLabel_inr (i : Fin 2) : c5FibBaseLabel (.inr i) = ![9, 13] i := rfl

/-- `c5FibBaseLabel` coincides with `fibCycleLabel 5 1 1`. -/
theorem c5FibBaseLabel_eq_fibCycleLabel : c5FibBaseLabel = fibCycleLabel 5 1 1 := by
  ext (u | i) <;> [induction u using fin5_cases <;> rfl; induction i using fin2_cases <;> rfl]

/-- `c5FibBaseLabel` is a valid `2`-isolate sum labelling of `cycleGraph 5 ⊕g ⊥₂` whose isolate
labels strictly exceed all cycle labels. -/
theorem isSumLabeling_c5FibBaseLabel :
    IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))) c5FibBaseLabel ∧
    (∀ u : Fin 5, c5FibBaseLabel (.inl u) < c5FibBaseLabel (.inr 0)) ∧
    c5FibBaseLabel (.inr 0) < c5FibBaseLabel (.inr 1) := by
  refine ⟨?_, fun u ↦ by induction u using fin5_cases <;> decide, by decide⟩
  rw [c5FibBaseLabel_eq_fibCycleLabel]
  exact isSumLabeling_fibCycleLabel (by decide) (by decide) (by decide)

/-- The `n = 5` instance `(2, 4, 5, 6, 3; 9, 11)` of Singla–Tiwari–Tripathi's odd-cycle formula
fails `IsSumLabeling` on `cycleGraph 5 ⊕g ⊥₂` (`2 + 9 = 11`). -/
theorem not_isSumLabeling_stt_five :
    ¬ IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim ![2, 4, 5, 6, 3] ![9, 11]) := by
  intro hf
  have hadj := hf.adj_of_add_eq (u := .inl 0) (v := .inr 0) (w := .inr 1) (by simp) (by decide)
  simp [sum_adj] at hadj

/-- `sttOddCycleLabel 5` evaluates to `(2, 4, 5, 6, 3; 9, 11)` and therefore fails on
`cycleGraph 5 ⊕g ⊥₂`. -/
theorem not_isSumLabeling_sttOddCycleLabel_five :
    ¬ IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))) (sttOddCycleLabel 5) := by
  have hEq : sttOddCycleLabel 5 = Sum.elim ![2, 4, 5, 6, 3] ![9, 11] := by
    ext (u | i) <;> [induction u using fin5_cases <;> decide;
      induction i using fin2_cases <;> decide]
  exact hEq ▸ not_isSumLabeling_stt_five

/-- `sttEvenCycleLabel 4` (`(2, 5, 4, 3; 7, 9)`) fails `IsSumLabeling` on `cycleGraph 4 ⊕g ⊥₂`
(`2 + 7 = 9`). -/
theorem not_isSumLabeling_sttEvenCycleLabel_four :
    ¬ IsSumLabeling (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))) (sttEvenCycleLabel 4) := by
  intro hf
  have hadj := hf.adj_of_add_eq (u := .inl 0) (v := .inr 0) (w := .inr 1) (by simp) (by decide)
  simp [sum_adj] at hadj

/-- The `n = 6` Singla–Tiwari–Tripathi labelling `(4, 9, 6, 7, 8, 5)` with isolates `(13, 15)`
(`sttEvenCycleLabel 6`) is a valid sum labelling of `cycleGraph 6 ⊕g ⊥₂` containing the NTAP
`4, 5, 6` with step `1`. -/
theorem isSumLabeling_stt_six :
    IsSumLabeling (cycleGraph 6 ⊕g (⊥ : SimpleGraph (Fin 2))) (sttEvenCycleLabel 6) ∧
    4 ∈ Set.range (sttEvenCycleLabel 6) ∧ 5 ∈ Set.range (sttEvenCycleLabel 6) ∧
    6 ∈ Set.range (sttEvenCycleLabel 6) ∧ 1 ∉ Set.range (sttEvenCycleLabel 6) := by
  refine ⟨isSumLabeling_sttEvenCycleLabel ⟨3, rfl⟩ (by decide), ⟨.inl 0, by decide⟩,
    ⟨.inl 5, by decide⟩, ⟨.inl 2, by decide⟩, ?_⟩
  rintro ⟨i | k, h⟩
  · induction i using fin6_cases <;> exact absurd h (by decide)
  · induction k using fin2_cases <;> exact absurd h (by decide)

/-- The `n = 7` Singla–Tiwari–Tripathi labelling `(4, 6, 9, 8, 7, 10, 5)` with isolates `(15, 17)`
(`sttOddCycleLabel 7`) is a valid sum labelling of `cycleGraph 7 ⊕g ⊥₂`. -/
theorem isSumLabeling_stt_seven :
    IsSumLabeling (cycleGraph 7 ⊕g (⊥ : SimpleGraph (Fin 2))) (sttOddCycleLabel 7) :=
  isSumLabeling_sttOddCycleLabel ⟨3, rfl⟩ (by decide)

end C5FibBaseAndSTT

/-! ### 3. Lemma 7 (`lem:C5-special`): Counterexamples and Sharp Repairs -/

section C5Special

/-- The printed `3`-isolate tuple `(1, 2, 7, 9, 3)` on `C₅` with isolates `(4, 12, 16)` is **not**
a valid sum labelling of `cycleGraph 5 ⊕g ⊥₃` (`3 + 4 = 7`). -/
theorem not_isSumLabeling_c5Special_typo :
    ¬ IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 3)))
      (Sum.elim ![1, 2, 7, 9, 3] ![4, 12, 16]) := by
  intro hf
  have hadj := hf.adj_of_add_eq (u := .inl 4) (v := .inr 0) (w := .inl 2) (by simp) (by decide)
  simp [sum_adj] at hadj

/-- Assignment-independent refutation for `{1, 2, 3, 4, 7, 9, 12, 16}`: no vertex labelling
`f : Fin 5 ⊕ Fin 3 → ℕ` with `Set.range f = {1, 2, 3, 4, 7, 9, 12, 16}` is a sum labelling of
`cycleGraph 5 ⊕g ⊥₃`, because `16` is the only element not participating in any sum within the
set, whereas `cycleGraph 5 ⊕g ⊥₃` has `3` isolated vertices. -/
theorem not_isSumLabeling_c5_n3_of_range_eq (f : Fin 5 ⊕ Fin 3 → ℕ)
    (hrange : Set.range f = {1, 2, 3, 4, 7, 9, 12, 16}) :
    ¬ IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 3))) f := by
  intro hf
  have hin : ∀ m ∈ ({1, 2, 3, 4, 7, 9, 12, 16} : Set ℕ), ∃ x, f x = m := fun m hm ↦ by
    rw [← hrange] at hm; exact hm
  have hiso_eq_16 : ∀ r : Fin 3, f (.inr r) = 16 := fun r ↦ by
    have hmem : f (.inr r) ∈ ({1, 2, 3, 4, 7, 9, 12, 16} : Set ℕ) := hrange ▸ ⟨.inr r, rfl⟩
    have hnot : ∀ {b c : ℕ}, b ≠ f (.inr r) → b ∈ ({1, 2, 3, 4, 7, 9, 12, 16} : Set ℕ) →
        c ∈ ({1, 2, 3, 4, 7, 9, 12, 16} : Set ℕ) → f (.inr r) + b ≠ c := by
      intro b c hne hb hc hsum
      obtain ⟨y, hy⟩ := hin b hb; obtain ⟨z, hz⟩ := hin c hc
      have hadj := hf.adj_of_add_eq (u := .inr r) (v := y) (w := z)
        (fun h ↦ hne (hy ▸ congrArg f h.symm)) (by omega)
      rcases y with u | s <;> simp [sum_adj] at hadj
    rcases hmem with h | h | h | h | h | h | h | h
    · exact absurd (by omega) (hnot (b := 2) (c := 3) (by omega) (by simp) (by simp))
    · exact absurd (by omega) (hnot (b := 1) (c := 3) (by omega) (by simp) (by simp))
    · exact absurd (by omega) (hnot (b := 4) (c := 7) (by omega) (by simp) (by simp))
    · exact absurd (by omega) (hnot (b := 3) (c := 7) (by omega) (by simp) (by simp))
    · exact absurd (by omega) (hnot (b := 9) (c := 16) (by omega) (by simp) (by simp))
    · exact absurd (by omega) (hnot (b := 7) (c := 16) (by omega) (by simp) (by simp))
    · exact absurd (by omega) (hnot (b := 4) (c := 16) (by omega) (by simp) (by simp))
    · exact h
  have h01 : (Sum.inr 0 : Fin 5 ⊕ Fin 3) = .inr 1 :=
    hf.injective ((hiso_eq_16 0).trans (hiso_eq_16 1).symm)
  simp at h01

/-- Repaired `3`-isolate `C₅` labelling `(1, 3, 10, 13, 4)` with isolates `(5, 17, 23)` and NTAP
`3, 10, 17` (step `7`). -/
@[expose]
def c5SpecialThreeIsoRepaired : Fin 5 ⊕ Fin 3 → ℕ := Sum.elim ![1, 3, 10, 13, 4] ![5, 17, 23]

/-- Definitional expansion of `c5SpecialThreeIsoRepaired`. -/
theorem c5SpecialThreeIsoRepaired_def :
    c5SpecialThreeIsoRepaired = Sum.elim ![1, 3, 10, 13, 4] ![5, 17, 23] := rfl

@[simp] theorem c5SpecialThreeIsoRepaired_inl (i : Fin 5) :
    c5SpecialThreeIsoRepaired (.inl i) = ![1, 3, 10, 13, 4] i := rfl

@[simp] theorem c5SpecialThreeIsoRepaired_inr (r : Fin 3) :
    c5SpecialThreeIsoRepaired (.inr r) = ![5, 17, 23] r := rfl

/-- `(1, 3, 10, 13, 4)` with isolates `(5, 17, 23)` is a valid `3`-isolate sum labelling of
`cycleGraph 5 ⊕g ⊥₃` containing the arithmetic progression `3, 10, 17` with step `7` absent. -/
theorem isSumLabeling_c5SpecialThreeIsoRepaired :
    IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 3))) c5SpecialThreeIsoRepaired ∧
    3 ∈ Set.range c5SpecialThreeIsoRepaired ∧ 10 ∈ Set.range c5SpecialThreeIsoRepaired ∧
    17 ∈ Set.range c5SpecialThreeIsoRepaired ∧ 7 ∉ Set.range c5SpecialThreeIsoRepaired ∧
    HasNTAP (Set.range c5SpecialThreeIsoRepaired) := by
  have hf_mem : ∀ m : ℕ, (∃ z, m = c5SpecialThreeIsoRepaired z) ↔
      m ∈ ([1, 3, 10, 13, 4, 5, 17, 23] : List ℕ) := by
    intro m; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor
    · rintro ⟨u | r, rfl⟩ <;> [induction u using fin5_cases <;> decide;
        induction r using fin3_cases <;> decide]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inl 3, rfl⟩, ⟨.inl 4, rfl⟩,
        ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩, ⟨.inr 2, rfl⟩]
  have his :
      IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 3))) c5SpecialThreeIsoRepaired := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, sumElim_injective (fun u v h ↦ ?_) (fun r s h ↦ ?_)
      (fun u r ↦ ?_), ?_, ?_, ?_⟩
    · rintro (u | r) <;> [induction u using fin5_cases <;> decide;
        induction r using fin3_cases <;> decide]
    · induction u using fin5_cases <;> induction v using fin5_cases <;>
        first | rfl | exact absurd h (by decide)
    · induction r using fin3_cases <;> induction s using fin3_cases <;>
        first | rfl | exact absurd h (by decide)
    · induction u using fin5_cases <;> induction r using fin3_cases <;> decide
    · intro u v huv; rw [hf_mem]
      induction u using fin5_cases <;> induction v using fin5_cases <;>
        first | exact absurd rfl huv | decide
    · intro u r z hz; have h := (hf_mem _).mp ⟨z, hz⟩
      induction u using fin5_cases <;> induction r using fin3_cases <;> exact absurd h (by decide)
    · intro r s hrs z hz; have h := (hf_mem _).mp ⟨z, hz⟩
      induction r using fin3_cases <;> induction s using fin3_cases <;>
        first | exact absurd rfl hrs | exact absurd h (by decide)
  have h7not : 7 ∉ Set.range c5SpecialThreeIsoRepaired := fun ⟨z, hz⟩ ↦
    absurd ((hf_mem 7).mp ⟨z, hz.symm⟩) (by decide)
  exact ⟨his, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inr 1, rfl⟩, h7not,
    hasNTAP_iff.mpr ⟨3, 7, by decide, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inr 1, rfl⟩, h7not⟩⟩

/-- Optimal `2`-isolate `C₅` sum labelling `(1, 4, 2, 6, 5)` with isolates `(8, 11)` and NTAP
`2, 5, 8` (step `3` absent). -/
@[expose]
def c5OptimalNTAPBaseLabel : Fin 5 ⊕ Fin 2 → ℕ := Sum.elim ![1, 4, 2, 6, 5] ![8, 11]

/-- Definitional expansion of `c5OptimalNTAPBaseLabel`. -/
theorem c5OptimalNTAPBaseLabel_def :
    c5OptimalNTAPBaseLabel = Sum.elim ![1, 4, 2, 6, 5] ![8, 11] := rfl

@[simp] theorem c5OptimalNTAPBaseLabel_inl (i : Fin 5) :
    c5OptimalNTAPBaseLabel (.inl i) = ![1, 4, 2, 6, 5] i := rfl

@[simp] theorem c5OptimalNTAPBaseLabel_inr (r : Fin 2) :
    c5OptimalNTAPBaseLabel (.inr r) = ![8, 11] r := rfl

/-- `(1, 4, 2, 6, 5)` with `2` isolates `(8, 11)` is a valid sum labelling of `cycleGraph 5 ⊕g ⊥₂`
containing the NTAP `2, 5, 8` with step `3 ∉ Set.range c5OptimalNTAPBaseLabel`. -/
theorem isSumLabeling_c5OptimalNTAPBaseLabel :
    IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))) c5OptimalNTAPBaseLabel ∧
    2 ∈ Set.range c5OptimalNTAPBaseLabel ∧ 5 ∈ Set.range c5OptimalNTAPBaseLabel ∧
    8 ∈ Set.range c5OptimalNTAPBaseLabel ∧ 3 ∉ Set.range c5OptimalNTAPBaseLabel ∧
    HasNTAP (Set.range c5OptimalNTAPBaseLabel) := by
  have hf_mem : ∀ m : ℕ, (∃ z, m = c5OptimalNTAPBaseLabel z) ↔
      m ∈ ([1, 4, 2, 6, 5, 8, 11] : List ℕ) := by
    intro m; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor
    · rintro ⟨u | r, rfl⟩ <;> [induction u using fin5_cases <;> decide;
        induction r using fin2_cases <;> decide]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inl 3, rfl⟩, ⟨.inl 4, rfl⟩,
        ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩]
  have his : IsSumLabeling (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 2))) c5OptimalNTAPBaseLabel := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, sumElim_injective (fun u v h ↦ ?_) (fun r s h ↦ ?_)
      (fun u r ↦ ?_), ?_, ?_, ?_⟩
    · rintro (u | r) <;> [induction u using fin5_cases <;> decide;
        induction r using fin2_cases <;> decide]
    · induction u using fin5_cases <;> induction v using fin5_cases <;>
        first | rfl | exact absurd h (by decide)
    · induction r using fin2_cases <;> induction s using fin2_cases <;>
        first | rfl | exact absurd h (by decide)
    · induction u using fin5_cases <;> induction r using fin2_cases <;> decide
    · intro u v huv; rw [hf_mem]
      induction u using fin5_cases <;> induction v using fin5_cases <;>
        first | exact absurd rfl huv | decide
    · intro u r z hz; have h := (hf_mem _).mp ⟨z, hz⟩
      induction u using fin5_cases <;> induction r using fin2_cases <;> exact absurd h (by decide)
    · intro r s hrs z hz; have h := (hf_mem _).mp ⟨z, hz⟩
      induction r using fin2_cases <;> induction s using fin2_cases <;>
        first | exact absurd rfl hrs | exact absurd h (by decide)
  have h3not : 3 ∉ Set.range c5OptimalNTAPBaseLabel := fun ⟨z, hz⟩ ↦
    absurd ((hf_mem 3).mp ⟨z, hz.symm⟩) (by decide)
  exact ⟨his, ⟨.inl 2, rfl⟩, ⟨.inl 4, rfl⟩, ⟨.inr 0, rfl⟩, h3not,
    hasNTAP_iff.mpr ⟨2, 3, by decide, ⟨.inl 2, rfl⟩, ⟨.inl 4, rfl⟩, ⟨.inr 0, rfl⟩, h3not⟩⟩

/-- Full chaining and `HasNTAP` invariants for `c5OptimalNTAPBaseLabel`. -/
theorem c5OptimalNTAPBaseLabel_invariants :
    (∀ u : Fin 5, c5OptimalNTAPBaseLabel (.inl u) < c5OptimalNTAPBaseLabel (.inr 0)) ∧
    c5OptimalNTAPBaseLabel (.inr 0) < c5OptimalNTAPBaseLabel (.inr 1) ∧
    c5OptimalNTAPBaseLabel (.inr 1) - c5OptimalNTAPBaseLabel (.inr 0) ∉
      Set.range (c5OptimalNTAPBaseLabel ∘ Sum.inl) ∧
    c5OptimalNTAPBaseLabel (.inr 1) ≠ 2 * c5OptimalNTAPBaseLabel (.inr 0) ∧
    HasNTAP (Set.range c5OptimalNTAPBaseLabel) := by
  refine ⟨fun u ↦ by induction u using fin5_cases <;> decide, by decide, ?_, by decide,
    isSumLabeling_c5OptimalNTAPBaseLabel.2.2.2.2.2⟩
  rintro ⟨u, hu⟩
  induction u using fin5_cases <;> exact absurd hu (by decide)

/-- Labelling `C₅` by `(1, 2, 7, 9, 3)`, `C₃` by `(4, 12, 16)`, and isolates by `(20, 28)` is
**not** a sum labelling of `(cycleGraph 5 ⊕g cycleGraph 3) ⊕g ⊥₂` (`3 + 4 = 7`). -/
theorem not_isSumLabeling_c5_sum_c3_typo :
    ¬ IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 3) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim (Sum.elim ![1, 2, 7, 9, 3] ![4, 12, 16]) ![20, 28]) := by
  intro hf
  have hadj := hf.adj_of_add_eq (u := .inl (.inl 4)) (v := .inl (.inr 0)) (w := .inl (.inl 2))
    (by simp) (by decide)
  simp [sum_adj] at hadj

/-- Assignment-independent refutation for `{1, 2, 3, 4, 7, 9, 12, 16, 20, 28}` on
`(cycleGraph 5 ⊕g cycleGraph 3) ⊕g ⊥₂` (the vertex labelled `3` would have degree at least `3`). -/
theorem not_isSumLabeling_c5_sum_c3_of_range_eq (f : (Fin 5 ⊕ Fin 3) ⊕ Fin 2 → ℕ)
    (hrange : Set.range f = {1, 2, 3, 4, 7, 9, 12, 16, 20, 28}) :
    ¬ IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 3) ⊕g (⊥ : SimpleGraph (Fin 2))) f :=
  not_isSumLabeling_of_noThreeAdj_subset
    (noThreeAdj_sum (noThreeAdj_sum (noThreeAdj_cycleGraph (by decide))
      (noThreeAdj_cycleGraph (by decide))) noThreeAdj_bot)
    (by rw [hrange]; intro m hm; simp at hm ⊢; omega)

/-- `(1, 4, 2, 6, 5)` on `C₅` and `(8, 11, 19)` on `C₃` with isolates `(27, 30)` is a valid
`2`-isolate sum labelling of `(cycleGraph 5 ⊕g cycleGraph 3) ⊕g ⊥₂` satisfying `HasNTAP`. -/
theorem isSumLabeling_c5_sum_c3_repaired :
    IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 3) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim (Sum.elim ![1, 4, 2, 6, 5] ![8, 11, 19]) ![27, 30]) ∧
    HasNTAP (Set.range (Sum.elim (Sum.elim ![1, 4, 2, 6, 5] ![8, 11, 19]) ![27, 30])) := by
  let f : (Fin 5 ⊕ Fin 3) ⊕ Fin 2 → ℕ :=
    Sum.elim (Sum.elim ![1, 4, 2, 6, 5] ![8, 11, 19]) ![27, 30]
  have hf_mem : ∀ m : ℕ, (∃ z, m = f z) ↔
      m ∈ ([1, 4, 2, 6, 5, 8, 11, 19, 27, 30] : List ℕ) := by
    intro m; simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor
    · rintro ⟨(u | v) | r, rfl⟩
      · induction u using fin5_cases <;> decide
      · induction v using fin3_cases <;> decide
      · induction r using fin2_cases <;> decide
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨.inl (.inl 0), rfl⟩, ⟨.inl (.inl 1), rfl⟩, ⟨.inl (.inl 2), rfl⟩,
        ⟨.inl (.inl 3), rfl⟩, ⟨.inl (.inl 4), rfl⟩, ⟨.inl (.inr 0), rfl⟩,
        ⟨.inl (.inr 1), rfl⟩, ⟨.inl (.inr 2), rfl⟩, ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩]
  have his : IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 3) ⊕g (⊥ : SimpleGraph (Fin 2))) f := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_,
      sumElim_injective (sumElim_injective (fun u₁ u₂ h ↦ ?_) (fun v₁ v₂ h ↦ ?_) (fun u v ↦ ?_))
        (fun r₁ r₂ h ↦ ?_) (fun w r ↦ ?_), ?_, ?_, ?_⟩
    · rintro ((u | v) | r)
      · induction u using fin5_cases <;> decide
      · induction v using fin3_cases <;> decide
      · induction r using fin2_cases <;> decide
    · induction u₁ using fin5_cases <;> induction u₂ using fin5_cases <;>
        first | rfl | exact absurd h (by decide)
    · induction v₁ using fin3_cases <;> induction v₂ using fin3_cases <;>
        first | rfl | exact absurd h (by decide)
    · induction u using fin5_cases <;> induction v using fin3_cases <;> decide
    · induction r₁ using fin2_cases <;> induction r₂ using fin2_cases <;>
        first | rfl | exact absurd h (by decide)
    · rcases w with u | v <;> [induction u using fin5_cases <;> induction r using fin2_cases <;>
        decide; induction v using fin3_cases <;> induction r using fin2_cases <;> decide]
    · rintro (u₁ | v₁) (u₂ | v₂) huv <;> rw [hf_mem]
      · induction u₁ using fin5_cases <;> induction u₂ using fin5_cases <;>
          first | exact absurd rfl huv | decide
      · induction u₁ using fin5_cases <;> induction v₂ using fin3_cases <;> decide
      · induction v₁ using fin3_cases <;> induction u₂ using fin5_cases <;> decide
      · induction v₁ using fin3_cases <;> induction v₂ using fin3_cases <;>
          first | exact absurd rfl huv | decide
    · rintro (u | v) r z hz <;> have h := (hf_mem _).mp ⟨z, hz⟩
      · induction u using fin5_cases <;> induction r using fin2_cases <;> exact absurd h (by decide)
      · induction v using fin3_cases <;> induction r using fin2_cases <;> exact absurd h (by decide)
    · intro r s hrs z hz; have h := (hf_mem _).mp ⟨z, hz⟩
      induction r using fin2_cases <;> induction s using fin2_cases <;>
        first | exact absurd rfl hrs | exact absurd h (by decide)
  exact ⟨his, hasNTAP_iff.mpr ⟨2, 3, by decide, ⟨.inl (.inl 2), rfl⟩, ⟨.inl (.inl 4), rfl⟩,
    ⟨.inl (.inr 0), rfl⟩, fun ⟨z, hz⟩ ↦ absurd ((hf_mem 3).mp ⟨z, hz.symm⟩) (by decide)⟩⟩

end C5Special

/-! ### 4. Lemma 8 (`lem:C5-C4-special`): Parametric and Concrete `C₅ + C₄` Schemes -/

section C5C4Special

/-- Parametric `2`-isolate labelling scheme for `(cycleGraph 5 ⊕g cycleGraph 4) ⊕g ⊥₂`:
`C₅` receives `(a, b, a + b, a + 2b, 2a + 3b)`, `C₄` receives `(c, 2b + c, 3a + 3b, 3a + 5b)`, and
the two isolates receive `(3a + 5b + c, 6a + 8b)`. -/
@[expose]
def c5c4ParamLabel (a b c : ℕ) : (Fin 5 ⊕ Fin 4) ⊕ Fin 2 → ℕ :=
  Sum.elim
    (Sum.elim ![a, b, a + b, a + 2 * b, 2 * a + 3 * b]
      ![c, 2 * b + c, 3 * a + 3 * b, 3 * a + 5 * b])
    ![3 * a + 5 * b + c, 6 * a + 8 * b]

/-- Definitional expansion of `c5c4ParamLabel`. -/
theorem c5c4ParamLabel_def (a b c : ℕ) :
    c5c4ParamLabel a b c =
      Sum.elim
        (Sum.elim ![a, b, a + b, a + 2 * b, 2 * a + 3 * b]
          ![c, 2 * b + c, 3 * a + 3 * b, 3 * a + 5 * b])
        ![3 * a + 5 * b + c, 6 * a + 8 * b] := rfl

@[simp] theorem c5c4ParamLabel_inl_inl (a b c : ℕ) (u : Fin 5) :
    c5c4ParamLabel a b c (.inl (.inl u)) = ![a, b, a + b, a + 2 * b, 2 * a + 3 * b] u := rfl

@[simp] theorem c5c4ParamLabel_inl_inr (a b c : ℕ) (v : Fin 4) :
    c5c4ParamLabel a b c (.inl (.inr v)) = ![c, 2 * b + c, 3 * a + 3 * b, 3 * a + 5 * b] v := rfl

@[simp] theorem c5c4ParamLabel_inr (a b c : ℕ) (r : Fin 2) :
    c5c4ParamLabel a b c (.inr r) = ![3 * a + 5 * b + c, 6 * a + 8 * b] r := rfl

/-- When `b = 3 * c` and `a = 2 * c`, `c5c4ParamLabel a b c` is **not** a sum labelling of
`(cycleGraph 5 ⊕g cycleGraph 4) ⊕g ⊥₂` (`a + (a + b) = 2 * b + c` creates a chord in `C₅`). -/
theorem not_isSumLabeling_c5c4ParamLabel_three_mul (c : ℕ) :
    ¬ IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (c5c4ParamLabel (2 * c) (3 * c) c) := by
  intro hf
  have hadj := hf.adj_of_add_eq (u := .inl (.inl 0)) (v := .inl (.inl 2)) (w := .inl (.inr 1))
    (by simp) (by simp; omega)
  simp only [sum_adj_inl] at hadj
  exact absurd hadj (by decide)

/-- General parametric `C₅ + C₄` theorem: for all `0 < c`, `a = 2 * c`, `a < b`, and `b ≠ 3 * c`,
`c5c4ParamLabel a b c` is a valid `2`-isolate sum labelling of
`(cycleGraph 5 ⊕g cycleGraph 4) ⊕g ⊥₂` containing the NTAP
`a + 2 * b, 3 * a + 5 * b + c, 6 * a + 8 * b` of step `2 * a + 3 * b + c`. -/
theorem isSumLabeling_c5c4ParamLabel {a b c : ℕ} (hc : 0 < c) (ha : a = 2 * c) (hab : a < b)
    (hb3 : b ≠ 3 * c) :
    IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (c5c4ParamLabel a b c) ∧
    HasNTAP (Set.range (c5c4ParamLabel a b c)) := by
  subst ha
  let f := c5c4ParamLabel (2 * c) b c
  have hf_mem : ∀ m : ℕ, (∃ z, m = f z) ↔
      m = 2 * c ∨ m = b ∨ m = 2 * c + b ∨ m = 2 * c + 2 * b ∨ m = 4 * c + 3 * b ∨
      m = c ∨ m = 2 * b + c ∨ m = 6 * c + 3 * b ∨ m = 6 * c + 5 * b ∨
      m = 7 * c + 5 * b ∨ m = 12 * c + 8 * b := by
    intro m; constructor
    · rintro ⟨(u | v) | r, rfl⟩
      · induction u using fin5_cases <;> dsimp [f, c5c4ParamLabel] <;> omega
      · induction v using fin4_cases <;> dsimp [f, c5c4ParamLabel] <;> omega
      · induction r using fin2_cases <;> dsimp [f, c5c4ParamLabel] <;> omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨.inl (.inl 0), rfl⟩, ⟨.inl (.inl 1), rfl⟩, ⟨.inl (.inl 2), rfl⟩,
        ⟨.inl (.inl 3), rfl⟩, ⟨.inl (.inl 4), by dsimp [f, c5c4ParamLabel]; omega⟩,
        ⟨.inl (.inr 0), rfl⟩, ⟨.inl (.inr 1), rfl⟩,
        ⟨.inl (.inr 2), by dsimp [f, c5c4ParamLabel]; omega⟩,
        ⟨.inl (.inr 3), by dsimp [f, c5c4ParamLabel]; omega⟩,
        ⟨.inr 0, by dsimp [f, c5c4ParamLabel]; omega⟩,
        ⟨.inr 1, by dsimp [f, c5c4ParamLabel]; omega⟩]
  have his : IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2))) f := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_,
      sumElim_injective (sumElim_injective (fun u₁ u₂ h ↦ ?_) (fun v₁ v₂ h ↦ ?_) (fun u v h ↦ ?_))
        (fun r₁ r₂ h ↦ ?_) (fun w r h ↦ ?_), ?_, ?_, ?_⟩
    · rintro ((u | v) | r)
      · induction u using fin5_cases <;> dsimp [f, c5c4ParamLabel] <;> omega
      · induction v using fin4_cases <;> dsimp [f, c5c4ParamLabel] <;> omega
      · induction r using fin2_cases <;> dsimp [f, c5c4ParamLabel] <;> omega
    · induction u₁ using fin5_cases <;> induction u₂ using fin5_cases <;>
        first | rfl | (dsimp at h; omega)
    · induction v₁ using fin4_cases <;> induction v₂ using fin4_cases <;>
        first | rfl | (dsimp at h; omega)
    · induction u using fin5_cases <;> induction v using fin4_cases <;> (dsimp at h; omega)
    · induction r₁ using fin2_cases <;> induction r₂ using fin2_cases <;>
        first | rfl | (dsimp at h; omega)
    · rcases w with u | v <;> [induction u using fin5_cases <;> induction r using fin2_cases <;>
        (dsimp at h; omega); induction v using fin4_cases <;> induction r using fin2_cases <;>
        (dsimp at h; omega)]
    · rintro (u₁ | v₁) (u₂ | v₂) huv <;> rw [hf_mem]
      · induction u₁ using fin5_cases <;> induction u₂ using fin5_cases <;>
          first | exact absurd rfl huv |
            (refine iff_of_true (by decide) ?_; dsimp [f, c5c4ParamLabel]; omega) |
            (refine iff_of_false (by decide) ?_; dsimp [f, c5c4ParamLabel]; omega)
      · induction u₁ using fin5_cases <;> induction v₂ using fin4_cases <;>
          (refine iff_of_false (by decide) ?_; dsimp [f, c5c4ParamLabel]; omega)
      · induction v₁ using fin4_cases <;> induction u₂ using fin5_cases <;>
          (refine iff_of_false (by decide) ?_; dsimp [f, c5c4ParamLabel]; omega)
      · induction v₁ using fin4_cases <;> induction v₂ using fin4_cases <;>
          first | exact absurd rfl huv |
            (refine iff_of_true (by decide) ?_; dsimp [f, c5c4ParamLabel]; omega) |
            (refine iff_of_false (by decide) ?_; dsimp [f, c5c4ParamLabel]; omega)
    · rintro (u | v) r z hz <;> have h := (hf_mem _).mp ⟨z, hz⟩
      · induction u using fin5_cases <;> induction r using fin2_cases <;>
          (dsimp [f, c5c4ParamLabel] at h; omega)
      · induction v using fin4_cases <;> induction r using fin2_cases <;>
          (dsimp [f, c5c4ParamLabel] at h; omega)
    · intro r s hrs z hz; have h := (hf_mem _).mp ⟨z, hz⟩
      induction r using fin2_cases <;> induction s using fin2_cases <;>
        first | exact absurd rfl hrs | (dsimp [f, c5c4ParamLabel] at h; omega)
  refine ⟨his, hasNTAP_iff.mpr ⟨2 * c + 2 * b, 5 * c + 3 * b, by omega,
    ⟨.inl (.inl 3), rfl⟩, ⟨.inr 0, by dsimp [f, c5c4ParamLabel]; omega⟩,
    ⟨.inr 1, by dsimp [f, c5c4ParamLabel]; omega⟩, ?_⟩⟩
  rintro ⟨z, hz⟩
  have := (hf_mem (5 * c + 3 * b)).mp ⟨z, hz.symm⟩
  omega

/-- Concrete `2`-isolate sum labelling `(2, 4, 6, 10, 16; 1, 9, 18, 26; 27, 44)` of
`(cycleGraph 5 ⊕g cycleGraph 4) ⊕g ⊥₂` (`c5c4ParamLabel 2 4 1`). -/
@[expose]
def c5c4SpecialLabel : (Fin 5 ⊕ Fin 4) ⊕ Fin 2 → ℕ :=
  Sum.elim (Sum.elim ![2, 4, 6, 10, 16] ![1, 9, 18, 26]) ![27, 44]

/-- Definitional expansion of `c5c4SpecialLabel`. -/
theorem c5c4SpecialLabel_def :
    c5c4SpecialLabel = Sum.elim (Sum.elim ![2, 4, 6, 10, 16] ![1, 9, 18, 26]) ![27, 44] := rfl

@[simp] theorem c5c4SpecialLabel_inl_inl (u : Fin 5) :
    c5c4SpecialLabel (.inl (.inl u)) = ![2, 4, 6, 10, 16] u := rfl

@[simp] theorem c5c4SpecialLabel_inl_inr (v : Fin 4) :
    c5c4SpecialLabel (.inl (.inr v)) = ![1, 9, 18, 26] v := rfl

@[simp] theorem c5c4SpecialLabel_inr (i : Fin 2) : c5c4SpecialLabel (.inr i) = ![27, 44] i := rfl

/-- `c5c4SpecialLabel` coincides with `c5c4ParamLabel 2 4 1`. -/
theorem c5c4SpecialLabel_eq_param : c5c4SpecialLabel = c5c4ParamLabel 2 4 1 := by
  ext ((u | v) | i)
  · induction u using fin5_cases <;> rfl
  · induction v using fin4_cases <;> rfl
  · induction i using fin2_cases <;> rfl

/-- `c5c4SpecialLabel` is a valid `2`-isolate sum labelling of
`(cycleGraph 5 ⊕g cycleGraph 4) ⊕g ⊥₂`. -/
theorem isSumLabeling_c5c4SpecialLabel :
    IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)))
      c5c4SpecialLabel := by
  rw [c5c4SpecialLabel_eq_param]
  exact (isSumLabeling_c5c4ParamLabel (a := 2) (b := 4) (c := 1)
    (by decide) rfl (by decide) (by decide)).1

/-- Full chaining and `HasNTAP` invariants for `c5c4SpecialLabel`. -/
theorem c5c4SpecialLabel_invariants :
    (∀ v : Fin 5 ⊕ Fin 4, c5c4SpecialLabel (.inl v) < c5c4SpecialLabel (.inr 0)) ∧
    c5c4SpecialLabel (.inr 0) < c5c4SpecialLabel (.inr 1) ∧
    c5c4SpecialLabel (.inr 1) - c5c4SpecialLabel (.inr 0) ∉
      Set.range (c5c4SpecialLabel ∘ Sum.inl) ∧
    c5c4SpecialLabel (.inr 1) ≠ 2 * c5c4SpecialLabel (.inr 0) ∧
    HasNTAP (Set.range c5c4SpecialLabel) := by
  refine ⟨?_, by decide, ?_, by decide, ?_⟩
  · rintro (u | v) <;> [induction u using fin5_cases <;> decide;
      induction v using fin4_cases <;> decide]
  · rintro ⟨u | v, h⟩ <;> [induction u using fin5_cases <;> exact absurd h (by decide);
      induction v using fin4_cases <;> exact absurd h (by decide)]
  · rw [c5c4SpecialLabel_eq_param]
    exact (isSumLabeling_c5c4ParamLabel (a := 2) (b := 4) (c := 1)
      (by decide) rfl (by decide) (by decide)).2

/-- Labelling `C₅` as `(2, 4, 6, 10, 16)`, `C₄` as `(1, 9, 18, 26)`, and two isolates as
`(27, 44)` (`c5c4SpecialLabel`) gives a valid sum labelling of
`(cycleGraph 5 ⊕g cycleGraph 4) ⊕g ⊥₂` containing the NTAP `10, 27, 44` (step `17` absent),
establishing `(cycleGraph 5 ⊕g cycleGraph 4).sumNumber = 2`. -/
theorem isSumLabeling_c5_sum_c4_special :
    IsSumLabeling ((cycleGraph 5 ⊕g cycleGraph 4) ⊕g (⊥ : SimpleGraph (Fin 2)))
      c5c4SpecialLabel ∧
    10 ∈ Set.range c5c4SpecialLabel ∧ 27 ∈ Set.range c5c4SpecialLabel ∧
    44 ∈ Set.range c5c4SpecialLabel ∧ 17 ∉ Set.range c5c4SpecialLabel ∧
    HasNTAP (Set.range c5c4SpecialLabel) ∧
    sumNumber (cycleGraph 5 ⊕g cycleGraph 4) = 2 := by
  have h17not : 17 ∉ Set.range c5c4SpecialLabel := by
    rintro ⟨(u | v) | i, h⟩
    · induction u using fin5_cases <;> exact absurd h (by decide)
    · induction v using fin4_cases <;> exact absurd h (by decide)
    · induction i using fin2_cases <;> exact absurd h (by decide)
  refine ⟨isSumLabeling_c5c4SpecialLabel, ⟨.inl (.inl 3), rfl⟩, ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩,
    h17not, hasNTAP_iff.mpr ⟨10, 17, by decide, ⟨.inl (.inl 3), rfl⟩, ⟨.inr 0, rfl⟩, ⟨.inr 1, rfl⟩,
      h17not⟩, ?_⟩
  let iso : cycleListGraph [5, 4] ≃g (cycleGraph 5 ⊕g cycleGraph 4) :=
    ({ toEquiv := Equiv.refl _
       map_rel_iff' := fun {a b} ↦ cycleListGraph_cons_adj a b } :
      cycleListGraph [5, 4] ≃g (cycleGraph 5 ⊕g cycleListGraph [4])).trans
      (Iso.sumCongr Iso.refl (cycleListGraphSingletonIso 4))
  have hge : 2 ≤ sumNumber (cycleListGraph [5, 4]) :=
    two_le_sumNumber_cycleListGraph (by simp) (by
      intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> decide)
  exact le_antisymm (sumNumber_le_of_isSumLabeling isSumLabeling_c5c4SpecialLabel)
    ((Iso.sumNumber_eq iso) ▸ hge)

end C5C4Special

/-! ### 5. Figures 8 and 9 (`fig:three-C5` and `fig:three-C5-with-Special`): `3 C₅` Labellings -/

section ThreeC5Figures

/-- Chaining `c5FibBaseLabel` (`(1, 2, 3, 5, 8; 9, 13)`) twice with `fibCycleChainLabel` (`n = 5`)
yields the valid `2`-isolate sum labelling
`(1, 2, 3, 5, 8; 9, 13, 22, 35, 57; 66, 92, 158, 250, 408)` of
`((cycleGraph 5 ⊕g cycleGraph 5) ⊕g cycleGraph 5) ⊕g ⊥₂` with isolates `474` and `658`. -/
theorem isSumLabeling_fig8_threeC5 :
    IsSumLabeling (((cycleGraph 5 ⊕g cycleGraph 5) ⊕g cycleGraph 5) ⊕g
      (⊥ : SimpleGraph (Fin 2)))
      (fibCycleChainLabel (fibCycleChainLabel c5FibBaseLabel 5) 5) ∧
    fibCycleChainLabel (fibCycleChainLabel c5FibBaseLabel 5) 5 =
      Sum.elim
        (Sum.elim (Sum.elim ![1, 2, 3, 5, 8] ![9, 13, 22, 35, 57]) ![66, 92, 158, 250, 408])
        ![474, 658] ∧
    fibCycleChainLabel (fibCycleChainLabel c5FibBaseLabel 5) 5 (.inr 0) = 474 ∧
    fibCycleChainLabel (fibCycleChainLabel c5FibBaseLabel 5) 5 (.inr 1) = 658 := by
  obtain ⟨h0_is, h0_max, h0_lt⟩ := isSumLabeling_c5FibBaseLabel
  obtain ⟨h1_is, h1_max, h1_lt, _, _⟩ :=
    isSumLabeling_fibCycleChainLabel (n := 5) h0_is h0_max h0_lt (by decide)
  obtain ⟨h2_is, _, _, _, _⟩ :=
    isSumLabeling_fibCycleChainLabel (n := 5) h1_is h1_max h1_lt (by decide)
  refine ⟨h2_is, ?_, by decide, by decide⟩
  ext (((u | v) | w) | r)
  · induction u using fin5_cases <;> rfl
  · induction v using fin5_cases <;> rfl
  · induction w using fin5_cases <;> rfl
  · induction r using fin2_cases <;> rfl

/-- The printed Figure 9 labelling `(1, 2, 7, 9, 3; 12, 16, 28, 44, 4; 48, 72, 120, 192, 312)`
with isolates `(360, 504)` fails `IsSumLabeling` on
`((cycleGraph 5 ⊕g cycleGraph 5) ⊕g cycleGraph 5) ⊕g ⊥₂` (`3 + 4 = 7`). -/
theorem not_isSumLabeling_fig9_threeC5_typo :
    ¬ IsSumLabeling (((cycleGraph 5 ⊕g cycleGraph 5) ⊕g cycleGraph 5) ⊕g
        (⊥ : SimpleGraph (Fin 2)))
      (Sum.elim
        (Sum.elim (Sum.elim ![1, 2, 7, 9, 3] ![12, 16, 28, 44, 4]) ![48, 72, 120, 192, 312])
        ![360, 504]) := by
  intro hf
  have hadj := hf.adj_of_add_eq (u := .inl (.inl (.inl 4))) (v := .inl (.inl (.inr 4)))
    (w := .inl (.inl (.inl 2))) (by simp) (by decide)
  simp [sum_adj] at hadj

/-- Assignment-independent refutation for the Figure 9 label set
`{1, 2, 3, 4, 7, 9, 12, 16, 28, 44, 48, 72, 120, 192, 312, 360, 504}` on
`((cycleGraph 5 ⊕g cycleGraph 5) ⊕g cycleGraph 5) ⊕g ⊥₂`. -/
theorem not_isSumLabeling_fig9_threeC5_of_range_eq
    (f : ((Fin 5 ⊕ Fin 5) ⊕ Fin 5) ⊕ Fin 2 → ℕ)
    (hrange : Set.range f =
      {1, 2, 3, 4, 7, 9, 12, 16, 28, 44, 48, 72, 120, 192, 312, 360, 504}) :
    ¬ IsSumLabeling (((cycleGraph 5 ⊕g cycleGraph 5) ⊕g cycleGraph 5) ⊕g
        (⊥ : SimpleGraph (Fin 2))) f :=
  not_isSumLabeling_of_noThreeAdj_subset
    (noThreeAdj_sum (noThreeAdj_sum (noThreeAdj_sum (noThreeAdj_cycleGraph (by decide))
      (noThreeAdj_cycleGraph (by decide))) (noThreeAdj_cycleGraph (by decide))) noThreeAdj_bot)
    (by rw [hrange]; intro m hm; simp at hm ⊢; omega)

/-- Chaining `c5OptimalNTAPBaseLabel` (`(1, 4, 2, 6, 5; 8, 11)`) twice with `fibCycleChainLabel`
(`n = 5`) yields a valid `2`-isolate sum labelling
`(1, 4, 2, 6, 5; 8, 11, 19, 30, 49; 57, 79, 136, 215, 351)` of
`((cycleGraph 5 ⊕g cycleGraph 5) ⊕g cycleGraph 5) ⊕g ⊥₂` satisfying `HasNTAP` with isolates
`408` and `566`. -/
theorem isSumLabeling_fig9_threeC5_repaired :
    IsSumLabeling (((cycleGraph 5 ⊕g cycleGraph 5) ⊕g cycleGraph 5) ⊕g
      (⊥ : SimpleGraph (Fin 2)))
      (fibCycleChainLabel (fibCycleChainLabel c5OptimalNTAPBaseLabel 5) 5) ∧
    HasNTAP (Set.range (fibCycleChainLabel (fibCycleChainLabel c5OptimalNTAPBaseLabel 5) 5)) ∧
    fibCycleChainLabel (fibCycleChainLabel c5OptimalNTAPBaseLabel 5) 5 =
      Sum.elim
        (Sum.elim (Sum.elim ![1, 4, 2, 6, 5] ![8, 11, 19, 30, 49]) ![57, 79, 136, 215, 351])
        ![408, 566] ∧
    fibCycleChainLabel (fibCycleChainLabel c5OptimalNTAPBaseLabel 5) 5 (.inr 0) = 408 ∧
    fibCycleChainLabel (fibCycleChainLabel c5OptimalNTAPBaseLabel 5) 5 (.inr 1) = 566 := by
  have h0_is := isSumLabeling_c5OptimalNTAPBaseLabel.1
  obtain ⟨h0_max, h0_lt, _, _, h0_ntap⟩ := c5OptimalNTAPBaseLabel_invariants
  obtain ⟨h1_is, h1_max, h1_lt, _, _⟩ :=
    isSumLabeling_fibCycleChainLabel (n := 5) h0_is h0_max h0_lt (by decide)
  have h1_ntap := fibCycleChainLabel_hasNTAP (n := 5) h0_is h0_max h0_lt (by decide) h0_ntap
  obtain ⟨h2_is, _, _, _, _⟩ :=
    isSumLabeling_fibCycleChainLabel (n := 5) h1_is h1_max h1_lt (by decide)
  have h2_ntap := fibCycleChainLabel_hasNTAP (n := 5) h1_is h1_max h1_lt (by decide) h1_ntap
  refine ⟨h2_is, h2_ntap, ?_, by decide, by decide⟩
  ext (((u | v) | w) | r)
  · induction u using fin5_cases <;> rfl
  · induction v using fin5_cases <;> rfl
  · induction w using fin5_cases <;> rfl
  · induction r using fin2_cases <;> rfl

end ThreeC5Figures

end Papers.arxiv_2301_02178
