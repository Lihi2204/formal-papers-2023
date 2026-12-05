module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Applications.MonadicDecomp
public import Papers.arxiv_2311_04031.Applications.WQO
public import Papers.arxiv_2311_04031.Defs
public import Papers.arxiv_2311_04031.Ramsey.MixedMainPolyTime
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Termination Proof Rule, Linear Liveness, Examples, and Non-Vacuity Witnesses

This module formalizes the termination and linear-liveness applications together with the
illustrative examples from Sections 1, 2, and 7:

* `Papers.arxiv_2311_04031.termination_proof_rule_of_ramsey` and
  `Papers.arxiv_2311_04031.wellFounded_flip_of_ramsey`: Section 1 termination proof rule
  (`main.tex:308-325`, eq. `proof-rule-re`).
* `Papers.arxiv_2311_04031.exTermR_covered_by_exTermT`: separating example
  `R = {(i+1, i) | i ∈ ℕ}`, `T = {(i, j) | i, j ∈ ℕ, i > j} ∪ {(i, i-1) | i ≤ 0}`
  (`main.tex:326-330`).
* `Papers.arxiv_2311_04031.progReachStep_hasInfiniteClique`: Section 2 non-terminating program
  infinite clique (`main.tex:666-674`).
* `Papers.arxiv_2311_04031.exRamseyQE_claimed_false_at_one_one`,
  `Papers.arxiv_2311_04031.exRamseyQE_claimed_not_equiv`, and
  `Papers.arxiv_2311_04031.exRamseyQE_repaired_iff`: public disproof and sharp repair for the
  Section 2 Ramsey quantifier-elimination example (`main.tex:678-681`).
* `Papers.arxiv_2311_04031.linear_liveness_distinct_iff` and
  `Papers.arxiv_2311_04031.linear_liveness_iff`: Section 7 linear-liveness characterization
  (`main.tex:1864-1887`, eq. `linear-liveness-formula`).
* `Papers.arxiv_2311_04031.nonvacuity_ramseyLin_elim`,
  `Papers.arxiv_2311_04031.nonvacuity_qfPresburgerWQO`, and
  `Papers.arxiv_2311_04031.nonvacuity_monadicDecomp`: unconditional non-degenerate
  joint-hypothesis non-vacuity witnesses for the core formula, WQO, and monadic-decomposability
  predicates.
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Part 1: Section 1 Termination Proof Rule (`main.tex:308-330`) -/

/-- **Section 1 Termination Proof Rule** (`main.tex:319-321`, eq. `proof-rule-re`):
If `T` is an inductive covering of `R` (`R ⊆ T` and `T ∘ R ⊆ T`), `T` is loop-free, and `T` has
no infinite directed clique, then `R` has no infinite chain `f 0 → f 1 → ⋯`. -/
theorem termination_proof_rule_of_ramsey {α : Type*} {R T : α → α → Prop}
    (hsub : ∀ x y, R x y → T x y)
    (hind : ∀ x y z, T x y → R y z → T x z)
    (hloop : ∀ x, ¬T x x)
    (hclique : ¬HasInfiniteClique T) :
    ¬∃ f : ℕ → α, ∀ n, R (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have hT : ∀ ⦃i j : ℕ⦄, i < j → T (f i) (f j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction k with
    | zero => exact hsub _ _ (hf i)
    | succ k ih => exact hind _ _ _ (ih (by omega)) (hf (i + k + 1))
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have ht := hT hij; rw [heq] at ht; exact hloop (f j) ht
    · have ht := hT hji; rw [← heq] at ht; exact hloop (f i) ht
  exact hclique ⟨f, hinj, hT⟩

/-- Under the hypotheses of eq. `proof-rule-re` (`main.tex:319`), the reverse relation `flip R` is
well-founded (`R` is terminating). -/
theorem wellFounded_flip_of_ramsey {α : Type*} {R T : α → α → Prop}
    (hsub : ∀ x y, R x y → T x y)
    (hind : ∀ x y z, T x y → R y z → T x z)
    (hloop : ∀ x, ¬T x x)
    (hclique : ¬HasInfiniteClique T) :
    WellFounded (flip R) := by
  classical
  refine ⟨fun x => ?_⟩
  by_contra hnot
  have hstep : ∀ y : α, ¬Acc (flip R) y → ∃ z : α, R y z ∧ ¬Acc (flip R) z := by
    intro y hy
    by_contra hall
    push Not at hall
    exact hy ⟨y, fun z hrz => hall z hrz⟩
  let seq : ℕ → { y : α // ¬Acc (flip R) y } :=
    Nat.rec ⟨x, hnot⟩ fun _ cur =>
      ⟨Classical.choose (hstep cur.1 cur.2), (Classical.choose_spec (hstep cur.1 cur.2)).2⟩
  apply termination_proof_rule_of_ramsey hsub hind hloop hclique
  refine ⟨fun n => (seq n).1, fun n => ?_⟩
  exact (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1

/-- Section 1 separating example relation `R = {(i + 1, i) | i ∈ ℕ}` (`main.tex:327`). -/
@[expose] def exTermR (i j : ℤ) : Prop :=
  0 ≤ j ∧ i = j + 1

/-- Section 1 separating covering `T = {(i, j) | i, j ∈ ℕ, i > j} ∪ {(i, i - 1) | i ≤ 0}`
(`main.tex:328`). -/
@[expose] def exTermT (i j : ℤ) : Prop :=
  (0 ≤ i ∧ 0 ≤ j ∧ j < i) ∨ (i ≤ 0 ∧ j = i - 1)

/-- The pair `(exTermR, exTermT)` satisfies eq. `proof-rule-re` (proving termination of `exTermR`),
even though `exTermT` itself is not well-founded (`main.tex:326-330`). -/
theorem exTermR_covered_by_exTermT :
    (∀ x y, exTermR x y → exTermT x y) ∧
    (∀ x y z, exTermT x y → exTermR y z → exTermT x z) ∧
    (∀ x, ¬exTermT x x) ∧
    ¬HasInfiniteClique exTermT ∧
    ¬WellFounded (flip exTermT) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨hy, rfl⟩
    left; omega
  · rintro x y z (⟨hx, hy, hlt⟩ | ⟨hx, hy⟩) ⟨hz, hyz⟩
    · left; omega
    · omega
  · intro x hx
    rcases hx with ⟨_, _, hlt⟩ | ⟨_, heq⟩ <;> omega
  · rintro ⟨f, hinj, hclique⟩
    have h01 := hclique (show 0 < 1 by omega)
    have h02 := hclique (show 0 < 2 by omega)
    rcases h01 with ⟨hf0, _, _⟩ | ⟨hf0, hf1⟩
    · have hdecr : ∀ n : ℕ, 0 ≤ f n ∧ f n ≤ f 0 - (n : ℤ) := by
        intro n
        induction n with
        | zero => exact ⟨hf0, by omega⟩
        | succ n ih =>
          have hstep := hclique (show n < n + 1 by omega)
          rcases hstep with ⟨_, hfn1, hlt⟩ | ⟨hfn0, _⟩
          · exact ⟨hfn1, by omega⟩
          · have hstep0 := hclique (show 0 < n + 1 by omega)
            rcases hstep0 with ⟨_, hfn1, _⟩ | ⟨h0le, _⟩
            · omega
            · omega
      have hbad := hdecr ((f 0).toNat + 1)
      omega
    · rcases h02 with ⟨_, _, _⟩ | ⟨_, hf2⟩
      · omega
      · have h12 : f 1 = f 2 := by omega
        exact absurd (hinj h12) (by decide)
  · intro hwf
    have hchain : ∀ n : ℕ, exTermT (-(n : ℤ)) (-((n + 1 : ℕ) : ℤ)) := fun n =>
      Or.inr ⟨by omega, by push_cast; omega⟩
    have hacc : ∀ n : ℕ, ¬Acc (flip exTermT) (-(n : ℤ)) → False := by
      intro n hna
      exact hna (hwf.apply (-(n : ℤ)))
    have hno : ∀ z : ℤ, Acc (flip exTermT) z → ∀ n : ℕ, z = -(n : ℤ) → False := by
      intro z hz
      induction hz with
      | intro y _ ih =>
        intro n hy
        subst hy
        exact ih (-((n + 1 : ℕ) : ℤ)) (hchain n) (n + 1) rfl
    exact hno 0 (hwf.apply 0) 0 rfl

/-! ### Part 2: Section 2 Non-Terminating Program Clique (`main.tex:666-674`) -/

/-- One-step under-approximation `→₁` of the while-loop in Figure 1 (`main.tex:667-668`). -/
@[expose] def progReachStep (x y : ℝ × ℝ) : Prop :=
  0 < x.1 ∧ 0 < x.2 ∧ (1 / 2 : ℝ) * x.1 + 1 / 2 ≤ y.1 ∧ y.2 ≤ x.2 - (⌊x.1⌋ : ℝ)

/-- The sequence `a_i = 1 - 2^{-(i+1)}`, `b_i = 1` forms an infinite clique for `progReachStep`
(`main.tex:671-674`). -/
theorem progReachStep_hasInfiniteClique : HasInfiniteClique progReachStep := by
  let f : ℕ → ℝ × ℝ := fun n => (1 - (1 / 2 : ℝ) ^ (n + 1), 1)
  have hpow_pos : ∀ n : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := fun n => by positivity
  have hpow_le_half : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := fun n => by
    have h1 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ']
    have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hpow_anti : ∀ ⦃i j : ℕ⦄, i < j → (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 2) := by
    intro i j hij
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow_lt : ∀ ⦃i j : ℕ⦄, i < j → (1 / 2 : ℝ) ^ (j + 1) < (1 / 2 : ℝ) ^ (i + 1) := by
    intro i j hij
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  refine ⟨f, ?_, fun i j hij => ?_⟩
  · intro i j heq
    by_contra hne
    have hfst : (f i).1 = (f j).1 := congrArg Prod.fst heq
    rcases lt_or_gt_of_ne hne with hij | hji
    · have := hpow_lt hij; simp only [f] at hfst; linarith
    · have := hpow_lt hji; simp only [f] at hfst; linarith
  · have hpos := hpow_pos i
    have hhalf := hpow_le_half i
    have hfl : ⌊(f i).1⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by simp only [f]; linarith,
      by simp only [f]; linarith⟩
    have hstep := hpow_anti hij
    have hpow2 : (1 / 2 : ℝ) ^ (i + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by rw [pow_succ']
    refine ⟨by simp only [f]; linarith, by simp only [f]; norm_num, ?_, ?_⟩
    · simp only [f]; linarith
    · simp only [f, hfl, Int.cast_zero, sub_zero, le_refl]

/-! ### Part 3: Section 2 Ramsey QE Illustration — Disproof & Sharp Repair (`main.tex:678-681`) -/

/-- Binary relation `φ(x, y, z)` from the Section 2 Ramsey QE illustration (`main.tex:678`):
`x₁ + (z₁ - x₁)/2 ≤ y₁ ≤ z₁ ∧ x₂ + (z₂ - x₂)/2 ≤ y₂ ≤ z₂ ∧ y₂ = ⌊y₁⌋`. -/
@[expose] def exRamseyQERel (z x y : ℝ × ℝ) : Prop :=
  x.1 + (z.1 - x.1) / 2 ≤ y.1 ∧ y.1 ≤ z.1 ∧
  x.2 + (z.2 - x.2) / 2 ≤ y.2 ∧ y.2 ≤ z.2 ∧
  y.2 = (⌊y.1⌋ : ℝ)

/-- Unrepaired equivalence RHS stated in `main.tex:681`:
`z₂ = ⌊z₁⌋ ∨ (z₁ = ⌊z₁⌋ ∧ z₂ = z₁ - 1)`. -/
@[expose] def exRamseyQEClaimed (z : ℝ × ℝ) : Prop :=
  z.2 = (⌊z.1⌋ : ℝ) ∨ (z.1 = (⌊z.1⌋ : ℝ) ∧ z.2 = z.1 - 1)

/-- Sharp repaired equivalence RHS for `∃^ram x, y : exRamseyQERel z x y`:
`(⌊z₁⌋ < z₁ ∧ z₂ = ⌊z₁⌋) ∨ (z₁ = ⌊z₁⌋ ∧ z₂ = z₁ - 1)`. -/
@[expose] def exRamseyQERepaired (z : ℝ × ℝ) : Prop :=
  ((⌊z.1⌋ : ℝ) < z.1 ∧ z.2 = (⌊z.1⌋ : ℝ)) ∨ (z.1 = (⌊z.1⌋ : ℝ) ∧ z.2 = z.1 - 1)

private theorem exRamseyQE_geom_bound {z : ℝ} {s : ℕ → ℝ}
    (hstep : ∀ n : ℕ, s (n + 1) + (z - s (n + 1)) / 2 ≤ s (n + 2)) :
    ∀ n : ℕ, z - s (n + 1) ≤ (z - s 1) / 2 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hstep n
    have h2 : z - s (n + 2) ≤ (z - s (n + 1)) / 2 := by linarith
    calc z - s (n + 2) ≤ (z - s (n + 1)) / 2 := h2
      _ ≤ ((z - s 1) / 2 ^ n) / 2 := by linarith
      _ = (z - s 1) / 2 ^ (n + 1) := by rw [div_div, pow_succ]

private theorem exRamseyQE_fst_lt {z : ℝ × ℝ} {a : ℕ → ℝ × ℝ} (hinj : Function.Injective a)
    (hclique : ∀ ⦃i j : ℕ⦄, i < j → exRamseyQERel z (a i) (a j)) :
    ∀ k : ℕ, (a (k + 1)).1 < z.1 := by
  intro k
  have hle : (a (k + 1)).1 ≤ z.1 := (hclique (Nat.zero_lt_succ k)).2.1
  by_contra hnot
  have heq : (a (k + 1)).1 = z.1 := le_antisymm hle (not_lt.mp hnot)
  have h1 := hclique (show k + 1 < k + 2 by omega)
  have h2 := hclique (show k + 1 < k + 3 by omega)
  have hf2 : (a (k + 2)).1 = z.1 := by linarith [h1.1, h1.2.1]
  have hf3 : (a (k + 3)).1 = z.1 := by linarith [h2.1, h2.2.1]
  have hs2 : (a (k + 2)).2 = (⌊z.1⌋ : ℝ) := by rw [h1.2.2.2.2, hf2]
  have hs3 : (a (k + 3)).2 = (⌊z.1⌋ : ℝ) := by rw [h2.2.2.2.2, hf3]
  have hpair : a (k + 2) = a (k + 3) := Prod.ext (hf2.trans hf3.symm) (hs2.trans hs3.symm)
  exact absurd (hinj hpair) (by omega)

/-- Sharp repaired characterization of the Section 2 Ramsey QE illustration (`main.tex:678-681`):
`∃^ram x, y : φ(x, y, z)` holds over `ℝ` iff `(⌊z₁⌋ < z₁ ∧ z₂ = ⌊z₁⌋) ∨ (z₁ = ⌊z₁⌋ ∧ z₂ = z₁ - 1)`.
-/
theorem exRamseyQE_repaired_iff (z : ℝ × ℝ) :
    HasInfiniteClique (exRamseyQERel z) ↔ exRamseyQERepaired z := by
  constructor
  · rintro ⟨a, hinj, hclique⟩
    have hlt1 : ∀ k : ℕ, (a (k + 1)).1 < z.1 := exRamseyQE_fst_lt hinj hclique
    have hb1 : ∀ n : ℕ, z.1 - (a (n + 1)).1 ≤ (z.1 - (a 1).1) / 2 ^ n :=
      exRamseyQE_geom_bound (s := fun n => (a n).1)
        fun n => (hclique (show n + 1 < n + 2 by omega)).1
    have hb2 : ∀ n : ℕ, z.2 - (a (n + 1)).2 ≤ (z.2 - (a 1).2) / 2 ^ n :=
      exRamseyQE_geom_bound (s := fun n => (a n).2)
        fun n => (hclique (show n + 1 < n + 2 by omega)).2.2.1
    have hle2 : ∀ n : ℕ, (a (n + 1)).2 ≤ z.2 := fun n =>
      (hclique (Nat.zero_lt_succ n)).2.2.2.1
    have hfl2 : ∀ n : ℕ, (a (n + 1)).2 = (⌊(a (n + 1)).1⌋ : ℝ) := fun n =>
      (hclique (Nat.zero_lt_succ n)).2.2.2.2
    have hfloor_le : (⌊z.1⌋ : ℝ) ≤ z.1 := Int.floor_le z.1
    rcases lt_or_eq_of_le hfloor_le with hstrict | hint
    · left
      refine ⟨hstrict, ?_⟩
      have hδ : 0 < z.1 - (⌊z.1⌋ : ℝ) := by linarith
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((z.1 - (a 1).1) / (z.1 - (⌊z.1⌋ : ℝ)))
      have hevent : ∀ n ≥ N₁, (a (n + 1)).2 = (⌊z.1⌋ : ℝ) := by
        intro n hn
        have h2pow : (N₁ : ℝ) < (2 : ℝ) ^ n := by
          have hnat : N₁ < 2 ^ n := Nat.lt_of_le_of_lt hn Nat.lt_two_pow_self
          exact_mod_cast hnat
        have hdiv : (z.1 - (a 1).1) / 2 ^ n < z.1 - (⌊z.1⌋ : ℝ) := by
          have hpos : (0 : ℝ) < 2 ^ n := by positivity
          rw [div_lt_iff₀ hpos]
          have h1 : (z.1 - (a 1).1) / (z.1 - (⌊z.1⌋ : ℝ)) < 2 ^ n := hN₁.trans h2pow
          have h2 := (div_lt_iff₀ hδ).mp h1
          linarith
        have hlow : (⌊z.1⌋ : ℝ) < (a (n + 1)).1 := by linarith [hb1 n]
        have hhigh : (a (n + 1)).1 < (⌊z.1⌋ : ℝ) + 1 :=
          (hlt1 n).trans (Int.lt_floor_add_one z.1)
        have hfl_eq : ⌊(a (n + 1)).1⌋ = ⌊z.1⌋ :=
          Int.floor_eq_iff.mpr ⟨le_of_lt hlow, hhigh⟩
        rw [hfl2 n, hfl_eq]
      have hge : (⌊z.1⌋ : ℝ) ≤ z.2 := by
        rw [← hevent N₁ (le_refl N₁)]; exact hle2 N₁
      by_contra hne
      have hpos : 0 < z.2 - (⌊z.1⌋ : ℝ) := by
        have : (⌊z.1⌋ : ℝ) < z.2 := lt_of_le_of_ne hge (Ne.symm hne)
        linarith
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((z.2 - (a 1).2) / (z.2 - (⌊z.1⌋ : ℝ)))
      let n := max N₁ N₂
      have h2pow : (N₂ : ℝ) < (2 : ℝ) ^ n := by
        have hnat : N₂ < 2 ^ n := Nat.lt_of_le_of_lt (le_max_right N₁ N₂) Nat.lt_two_pow_self
        exact_mod_cast hnat
      have hdiv : (z.2 - (a 1).2) / 2 ^ n < z.2 - (⌊z.1⌋ : ℝ) := by
        have hpos2 : (0 : ℝ) < 2 ^ n := by positivity
        rw [div_lt_iff₀ hpos2]
        have h1 : (z.2 - (a 1).2) / (z.2 - (⌊z.1⌋ : ℝ)) < 2 ^ n := hN₂.trans h2pow
        have h2 := (div_lt_iff₀ hpos).mp h1
        linarith
      have hev := hevent n (le_max_left N₁ N₂)
      linarith [hb2 n]
    · right
      refine ⟨hint.symm, ?_⟩
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (z.1 - (a 1).1)
      have hevent : ∀ n ≥ N₁, (a (n + 1)).2 = z.1 - 1 := by
        intro n hn
        have h2pow : (N₁ : ℝ) < (2 : ℝ) ^ n := by
          have hnat : N₁ < 2 ^ n := Nat.lt_of_le_of_lt hn Nat.lt_two_pow_self
          exact_mod_cast hnat
        have hdiv : (z.1 - (a 1).1) / 2 ^ n < 1 := by
          have hpos : (0 : ℝ) < 2 ^ n := by positivity
          rw [div_lt_one hpos]
          exact hN₁.trans h2pow
        have hlow : ((⌊z.1⌋ - 1 : ℤ) : ℝ) ≤ (a (n + 1)).1 := by
          push_cast; linarith [hb1 n]
        have hhigh : (a (n + 1)).1 < ((⌊z.1⌋ - 1 : ℤ) : ℝ) + 1 := by
          push_cast; linarith [hlt1 n]
        have hfl_eq : ⌊(a (n + 1)).1⌋ = ⌊z.1⌋ - 1 := Int.floor_eq_iff.mpr ⟨hlow, hhigh⟩
        rw [hfl2 n, hfl_eq]
        push_cast; linarith
      have hge : z.1 - 1 ≤ z.2 := by
        rw [← hevent N₁ (le_refl N₁)]; exact hle2 N₁
      by_contra hne
      have hpos : 0 < z.2 - (z.1 - 1) := by
        have : z.1 - 1 < z.2 := lt_of_le_of_ne hge (Ne.symm hne)
        linarith
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((z.2 - (a 1).2) / (z.2 - (z.1 - 1)))
      let n := max N₁ N₂
      have h2pow : (N₂ : ℝ) < (2 : ℝ) ^ n := by
        have hnat : N₂ < 2 ^ n := Nat.lt_of_le_of_lt (le_max_right N₁ N₂) Nat.lt_two_pow_self
        exact_mod_cast hnat
      have hdiv : (z.2 - (a 1).2) / 2 ^ n < z.2 - (z.1 - 1) := by
        have hpos2 : (0 : ℝ) < 2 ^ n := by positivity
        rw [div_lt_iff₀ hpos2]
        have h1 : (z.2 - (a 1).2) / (z.2 - (z.1 - 1)) < 2 ^ n := hN₂.trans h2pow
        have h2 := (div_lt_iff₀ hpos).mp h1
        linarith
      have hev := hevent n (le_max_left N₁ N₂)
      linarith [hb2 n]
  · rintro (⟨hstrict, hz2⟩ | ⟨hz1, hz2⟩)
    · let δ : ℝ := z.1 - (⌊z.1⌋ : ℝ)
      have hδ : 0 < δ := sub_pos.mpr hstrict
      let a : ℕ → ℝ × ℝ := fun n => (z.1 - δ / 2 ^ (n + 1), z.2)
      refine ⟨a, ?_, fun i j hij => ?_⟩
      · intro i j heq
        by_contra hne
        have hfst : (a i).1 = (a j).1 := congrArg Prod.fst heq
        rcases lt_or_gt_of_ne hne with hij | hji
        · have hpow : (2 : ℝ) ^ (i + 1) < (2 : ℝ) ^ (j + 1) :=
            pow_lt_pow_right₀ (by norm_num) (by omega)
          have hdiv : δ / (2 : ℝ) ^ (j + 1) < δ / (2 : ℝ) ^ (i + 1) :=
            div_lt_div_of_pos_left hδ (by positivity) hpow
          simp only [a] at hfst; linarith
        · have hpow : (2 : ℝ) ^ (j + 1) < (2 : ℝ) ^ (i + 1) :=
            pow_lt_pow_right₀ (by norm_num) (by omega)
          have hdiv : δ / (2 : ℝ) ^ (i + 1) < δ / (2 : ℝ) ^ (j + 1) :=
            div_lt_div_of_pos_left hδ (by positivity) hpow
          simp only [a] at hfst; linarith
      · have h2j_pos : (0 : ℝ) < 2 ^ (j + 1) := by positivity
        have h2i_pos : (0 : ℝ) < 2 ^ (i + 1) := by positivity
        have hpow_le : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hdiv_le : δ / (2 : ℝ) ^ (j + 1) ≤ δ / (2 : ℝ) ^ (i + 2) :=
          div_le_div_of_nonneg_left (le_of_lt hδ) (by positivity) hpow_le
        have hhalf : δ / (2 : ℝ) ^ (i + 2) = (δ / (2 : ℝ) ^ (i + 1)) / 2 := by
          rw [div_div, pow_succ]
        have hge_fl : (⌊z.1⌋ : ℝ) ≤ (a j).1 := by
          have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
          have : δ / (2 : ℝ) ^ (j + 1) ≤ δ := div_le_self (le_of_lt hδ) h2ge1
          simp only [a, δ] at this ⊢; linarith
        have hlt_fl : (a j).1 < (⌊z.1⌋ : ℝ) + 1 := by
          have : 0 < δ / (2 : ℝ) ^ (j + 1) := by positivity
          have := Int.lt_floor_add_one z.1
          simp only [a]; linarith
        have hfl_eq : ⌊(a j).1⌋ = ⌊z.1⌋ := Int.floor_eq_iff.mpr ⟨hge_fl, hlt_fl⟩
        refine ⟨?_, ?_, ?_, le_refl _, ?_⟩
        · simp only [a]; linarith
        · have : 0 < δ / (2 : ℝ) ^ (j + 1) := by positivity
          simp only [a]; linarith
        · simp only [a]; linarith
        · simp only [a, hfl_eq, hz2]
    · let a : ℕ → ℝ × ℝ := fun n => (z.1 - 1 / 2 ^ (n + 1), z.2)
      refine ⟨a, ?_, fun i j hij => ?_⟩
      · intro i j heq
        by_contra hne
        have hfst : (a i).1 = (a j).1 := congrArg Prod.fst heq
        rcases lt_or_gt_of_ne hne with hij | hji
        · have hpow : (2 : ℝ) ^ (i + 1) < (2 : ℝ) ^ (j + 1) :=
            pow_lt_pow_right₀ (by norm_num) (by omega)
          have hdiv : (1 : ℝ) / (2 : ℝ) ^ (j + 1) < 1 / (2 : ℝ) ^ (i + 1) :=
            div_lt_div_of_pos_left (by norm_num) (by positivity) hpow
          simp only [a] at hfst; linarith
        · have hpow : (2 : ℝ) ^ (j + 1) < (2 : ℝ) ^ (i + 1) :=
            pow_lt_pow_right₀ (by norm_num) (by omega)
          have hdiv : (1 : ℝ) / (2 : ℝ) ^ (i + 1) < 1 / (2 : ℝ) ^ (j + 1) :=
            div_lt_div_of_pos_left (by norm_num) (by positivity) hpow
          simp only [a] at hfst; linarith
      · have hpow_le : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hdiv_le : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 / (2 : ℝ) ^ (i + 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
        have hhalf : (1 : ℝ) / (2 : ℝ) ^ (i + 2) = ((1 : ℝ) / (2 : ℝ) ^ (i + 1)) / 2 := by
          rw [div_div, pow_succ]
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        have hdiv1 : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ 1 := div_le_self (by norm_num) h2ge1
        have hdiv0 : (0 : ℝ) < 1 / (2 : ℝ) ^ (j + 1) := by positivity
        have hfl_eq : ⌊(a j).1⌋ = ⌊z.1⌋ - 1 := by
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
          · push_cast; simp only [a]; linarith
          · push_cast; simp only [a]; linarith
        refine ⟨?_, ?_, ?_, le_refl _, ?_⟩
        · simp only [a]; linarith
        · simp only [a]; linarith
        · simp only [a]; linarith
        · simp only [a, hfl_eq, hz2]; push_cast; linarith

/-- Public disproof witness at `(z₁, z₂) = (1, 1)` for the Section 2 example (`main.tex:678-681`):
the claimed RHS `z₂ = ⌊z₁⌋ ∨ (z₁ = ⌊z₁⌋ ∧ z₂ = z₁ - 1)` holds at `(1, 1)`, whereas
`∃^ram x, y : φ(x, y, (1, 1))` does not. -/
theorem exRamseyQE_claimed_false_at_one_one :
    ¬HasInfiniteClique (exRamseyQERel (1, 1)) ∧ exRamseyQEClaimed (1, 1) := by
  refine ⟨?_, Or.inl (by norm_num)⟩
  rw [exRamseyQE_repaired_iff]
  simp only [exRamseyQERepaired, Int.floor_one, Int.cast_one]
  norm_num

/-- The unrepaired equivalence stated in `main.tex:678-681` fails globally over `ℝ × ℝ`. -/
theorem exRamseyQE_claimed_not_equiv :
    ¬∀ z : ℝ × ℝ, HasInfiniteClique (exRamseyQERel z) ↔ exRamseyQEClaimed z := by
  intro hall
  exact exRamseyQE_claimed_false_at_one_one.1
    ((hall (1, 1)).mpr exRamseyQE_claimed_false_at_one_one.2)

/-- Non-vacuity witness for both branches of `exRamseyQE_repaired_iff`: the Ramsey formula holds
at the integer point `(1, 0)` and the non-integer point `(3 / 2, 1)`. -/
theorem exRamseyQE_repaired_witness :
    HasInfiniteClique (exRamseyQERel (1, 0)) ∧ HasInfiniteClique (exRamseyQERel (3 / 2, 1)) := by
  rw [exRamseyQE_repaired_iff, exRamseyQE_repaired_iff]
  constructor
  · right
    simp only [Int.floor_one, Int.cast_one]
    norm_num
  · left
    have hfl : (⌊(3 / 2 : ℝ)⌋ : ℤ) = 1 := by
      rw [Int.floor_eq_iff]; norm_num
    simp only [hfl, Int.cast_one]
    norm_num

/-! ### Part 4: Section 7 Linear Liveness Characterization (`main.tex:1864-1887`) -/

/-- Linear liveness with infinitely many **pairwise distinct** data configurations at state `q`
(`main.tex:1876, 1886`). -/
@[expose] def HasLinearLivenessDistinct {Q D V : Type*}
    (step : Q × D → Q × D → Prop) (ψ : D → D → V → Prop) (q : Q) : Prop :=
  ∃ (r : ℕ → Q × D) (v : V) (idx : ℕ → ℕ),
    (∀ n, step (r n) (r (n + 1))) ∧
    StrictMono idx ∧
    (∀ k, (r (idx k)).1 = q) ∧
    Function.Injective (fun k => (r (idx k)).2) ∧
    ∀ ⦃i j : ℕ⦄, i < j → ψ (r (idx i)).2 (r (idx j)).2 v

/-- Full linear liveness (`main.tex:1876`): an infinite run visiting state `q` at infinitely many
steps `idx 0 < idx 1 < ⋯` (allowing repeated configurations) with `ψ (u_i, u_j, v)` for all
`i < j`. -/
@[expose] def HasLinearLiveness {Q D V : Type*}
    (step : Q × D → Q × D → Prop) (ψ : D → D → V → Prop) (q : Q) : Prop :=
  ∃ (r : ℕ → Q × D) (v : V) (idx : ℕ → ℕ),
    (∀ n, step (r n) (r (n + 1))) ∧
    StrictMono idx ∧
    (∀ k, (r (idx k)).1 = q) ∧
    ∀ ⦃i j : ℕ⦄, i < j → ψ (r (idx i)).2 (r (idx j)).2 v

private theorem exists_path_of_transGen {α : Type*} {step : α → α → Prop} {a b : α}
    (h : Relation.TransGen step a b) :
    ∃ (len : ℕ) (p : ℕ → α), 0 < len ∧ p 0 = a ∧ p len = b ∧
      ∀ t < len, step (p t) (p (t + 1)) := by
  induction h with
  | @single b' hab =>
    refine ⟨1, fun t => if t = 0 then a else b', Nat.zero_lt_one, by simp, by simp, ?_⟩
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using hab
  | @tail b' c' _ hbc ih =>
    obtain ⟨len, p, hpos, h0, hlen, hsteps⟩ := ih
    refine ⟨len + 1, fun t => if t ≤ len then p t else c', by omega, by simp [h0], by simp, ?_⟩
    intro t ht
    by_cases hlt : t < len
    · have h1 : t ≤ len := le_of_lt hlt
      have h2 : t + 1 ≤ len := hlt
      simp only [h1, h2, ↓reduceIte]
      exact hsteps t hlt
    · have hteq : t = len := by omega
      subst hteq
      simp only [le_refl, ↓reduceIte, show ¬(t + 1 ≤ t) by omega, hlen]
      exact hbc

private theorem exists_run_of_transGen_seq {α : Type*} {step : α → α → Prop} {c : ℕ → α}
    (h : ∀ k, Relation.TransGen step (c k) (c (k + 1))) :
    ∃ (r : ℕ → α) (idx : ℕ → ℕ),
      (∀ n, step (r n) (r (n + 1))) ∧ StrictMono idx ∧ ∀ k, r (idx k) = c k := by
  classical
  let len : ℕ → ℕ := fun k => Classical.choose (exists_path_of_transGen (h k))
  let path : ∀ k, ℕ → α := fun k => Classical.choose (Classical.choose_spec
    (exists_path_of_transGen (h k)))
  have hspec : ∀ k, 0 < len k ∧ path k 0 = c k ∧ path k (len k) = c (k + 1) ∧
      ∀ t < len k, step (path k t) (path k (t + 1)) := fun k =>
    Classical.choose_spec (Classical.choose_spec (exists_path_of_transGen (h k)))
  let idx : ℕ → ℕ := Nat.rec 0 fun k acc => acc + len k
  have hidx_zero : idx 0 = 0 := rfl
  have hidx_succ : ∀ k, idx (k + 1) = idx k + len k := fun _ => rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ fun k => by
    rw [hidx_succ]; have := (hspec k).1; omega
  have hidx_ge : ∀ k, k ≤ idx k := fun k => by
    induction k with
    | zero => exact le_refl 0
    | succ k ih => rw [hidx_succ]; have := (hspec k).1; omega
  have hex_block : ∀ n : ℕ, ∃ k, n < idx (k + 1) := fun n =>
    ⟨n, lt_of_le_of_lt (hidx_ge n) (hstrict (Nat.lt_succ_self n))⟩
  let blk : ℕ → ℕ := fun n => Nat.find (hex_block n)
  have hblk_lt : ∀ n, n < idx (blk n + 1) := fun n => Nat.find_spec (hex_block n)
  have hblk_ge : ∀ n, idx (blk n) ≤ n := fun n => by
    cases hbn : blk n with
    | zero => rw [hidx_zero]; exact Nat.zero_le n
    | succ m =>
      have hm_lt : m < Nat.find (hex_block n) := by change m < blk n; omega
      have hmin : ¬(n < idx (m + 1)) := Nat.find_min (hex_block n) hm_lt
      omega
  have hblk_unique : ∀ n k, idx k ≤ n → n < idx (k + 1) → blk n = k := by
    intro n k hlo hhi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hblk_lt n
      have hle : idx (blk n + 1) ≤ idx k := hstrict.monotone (show blk n + 1 ≤ k by omega)
      omega
    · exact Nat.find_min (hex_block n) hgt hhi
  let r : ℕ → α := fun n => path (blk n) (n - idx (blk n))
  refine ⟨r, idx, ?_, hstrict, ?_⟩
  · intro n
    set k := blk n
    have hlo : idx k ≤ n := hblk_ge n
    have hhi : n < idx (k + 1) := hblk_lt n
    have ht_lt : n - idx k < len k := by rw [hidx_succ] at hhi; omega
    have hstep := (hspec k).2.2.2 (n - idx k) ht_lt
    by_cases hlast : n + 1 < idx (k + 1)
    · have hblk1 : blk (n + 1) = k := hblk_unique (n + 1) k (by omega) hlast
      have hsub : n + 1 - idx k = (n - idx k) + 1 := by omega
      change step (path k (n - idx k)) (path (blk (n + 1)) (n + 1 - idx (blk (n + 1))))
      rw [hblk1, hsub]
      exact hstep
    · have heq : n + 1 = idx (k + 1) := by omega
      have hblk1 : blk (n + 1) = k + 1 := hblk_unique (n + 1) (k + 1) (by omega)
        (by rw [heq]; exact hstrict (Nat.lt_succ_self (k + 1)))
      have hlen_eq : n - idx k + 1 = len k := by rw [hidx_succ] at heq; omega
      change step (path k (n - idx k)) (path (blk (n + 1)) (n + 1 - idx (blk (n + 1))))
      rw [hblk1, heq, Nat.sub_self, (hspec (k + 1)).2.1, ← (hspec k).2.2.1, ← hlen_eq]
      exact hstep
  · intro k
    have hblk_k : blk (idx k) = k := hblk_unique (idx k) k (le_refl _)
      (hstrict (Nat.lt_succ_self k))
    change path (blk (idx k)) (idx k - idx (blk (idx k))) = c k
    rw [hblk_k, Nat.sub_self, (hspec k).2.1]

private theorem transGen_of_run_lt {α : Type*} {step : α → α → Prop} {r : ℕ → α}
    (hstep : ∀ n, step (r n) (r (n + 1))) {m n : ℕ} (h : m < n) :
    Relation.TransGen step (r m) (r n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction k with
  | zero => exact Relation.TransGen.single (hstep m)
  | succ k ih => exact Relation.TransGen.tail (ih (by omega)) (hstep (m + k + 1))

/-- **Section 7 Linear Liveness Equivalence (pairwise distinct configurations)**
(`main.tex:1885-1886`, eq. `linear-liveness-formula`):
There is an infinite run visiting state `q` at infinitely many pairwise distinct configurations
satisfying `ψ(u_i, u_j, v)` iff `∃ v, ∃^ram (x, y) : (q, x) →* (q, y) ∧ ψ(x, y, v)`. -/
theorem linear_liveness_distinct_iff {Q D V : Type*}
    (step : Q × D → Q × D → Prop) (ψ : D → D → V → Prop) (q : Q) :
    HasLinearLivenessDistinct step ψ q ↔
      ∃ v : V, HasInfiniteClique
        (fun x y => Relation.ReflTransGen step (q, x) (q, y) ∧ ψ x y v) := by
  constructor
  · rintro ⟨r, v, idx, hstep, hmono, hq, hinj, hψ⟩
    refine ⟨v, fun k => (r (idx k)).2, hinj, fun i j hij => ?_⟩
    have hreach : Relation.TransGen step (r (idx i)) (r (idx j)) :=
      transGen_of_run_lt hstep (hmono hij)
    have hri : r (idx i) = (q, (r (idx i)).2) := Prod.ext (hq i) rfl
    have hrj : r (idx j) = (q, (r (idx j)).2) := Prod.ext (hq j) rfl
    rw [hri, hrj] at hreach
    exact ⟨hreach.to_reflTransGen, hψ hij⟩
  · rintro ⟨v, u, hinj, hclique⟩
    have htrans : ∀ k, Relation.TransGen step (q, u k) (q, u (k + 1)) := fun k => by
      have hrt := (hclique (Nat.lt_succ_self k)).1
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrt with heq | ht
      · exact absurd (hinj (congrArg Prod.snd heq)) (by omega)
      · exact ht
    obtain ⟨r, idx, hstep, hmono, hridx⟩ := exists_run_of_transGen_seq htrans
    refine ⟨r, v, idx, hstep, hmono, fun k => by rw [hridx k], ?_, fun i j hij => ?_⟩
    · intro i j heq
      dsimp only at heq
      rw [hridx i, hridx j] at heq
      exact hinj heq
    · rw [hridx i, hridx j]
      exact (hclique hij).2

/-- **Section 7 Full Linear Liveness Equivalence** (`main.tex:1873-1886`):
Allowing repeated configurations along the infinite run, linear liveness holds at state `q` iff
either some configuration `(q, x)` has a non-empty loop `(q, x) →⁺ (q, x)` with `ψ(x, x, v)`, or
eq. `linear-liveness-formula` holds (`∃ v, ∃^ram (x, y) : (q, x) →* (q, y) ∧ ψ(x, y, v)`). -/
theorem linear_liveness_iff {Q D V : Type*}
    (step : Q × D → Q × D → Prop) (ψ : D → D → V → Prop) (q : Q) :
    HasLinearLiveness step ψ q ↔
      (∃ v x, Relation.TransGen step (q, x) (q, x) ∧ ψ x x v) ∨
      (∃ v, HasInfiniteClique (fun x y => Relation.ReflTransGen step (q, x) (q, y) ∧ ψ x y v)) := by
  classical
  constructor
  · rintro ⟨r, v, idx, hstep, hmono, hq, hψ⟩
    by_cases hinj : Function.Injective (fun k => (r (idx k)).2)
    · right
      exact (linear_liveness_distinct_iff step ψ q).mp ⟨r, v, idx, hstep, hmono, hq, hinj, hψ⟩
    · left
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hreach := transGen_of_run_lt hstep (hmono hij)
        have hri : r (idx i) = (q, (r (idx i)).2) := Prod.ext (hq i) rfl
        have hrj : r (idx j) = (q, (r (idx i)).2) := Prod.ext (hq j) heq.symm
        rw [hri, hrj] at hreach
        refine ⟨v, (r (idx i)).2, hreach, ?_⟩
        have := hψ hij
        rwa [← heq] at this
      · have hreach := transGen_of_run_lt hstep (hmono hji)
        have hrj : r (idx j) = (q, (r (idx j)).2) := Prod.ext (hq j) rfl
        have hri : r (idx i) = (q, (r (idx j)).2) := Prod.ext (hq i) heq
        rw [hrj, hri] at hreach
        refine ⟨v, (r (idx j)).2, hreach, ?_⟩
        have := hψ hji
        rwa [heq] at this
  · rintro (⟨v, x, hloop, hψ⟩ | hcl)
    · obtain ⟨r, idx, hstep, hmono, hridx⟩ :=
        exists_run_of_transGen_seq (c := fun _ => (q, x)) fun _ => hloop
      refine ⟨r, v, idx, hstep, hmono, fun k => by rw [hridx k], fun i j _ => ?_⟩
      rw [hridx i, hridx j]
      exact hψ
    · obtain ⟨r, v, idx, hstep, hmono, hq, _, hψ⟩ :=
        (linear_liveness_distinct_iff step ψ q).mpr hcl
      exact ⟨r, v, idx, hstep, hmono, hq, hψ⟩

/-- Public counterexample to equating full linear liveness (`main.tex:1876`, allowing repeated
configurations) solely with eq. `linear-liveness-formula` (`main.tex:1886`): a 1-state integer
counter system with a self-loop at `((), 0)` satisfies `HasLinearLiveness` for `ψ(x, y, _) :=
x = 0 ∧ y = 0`, whereas the Ramsey clique condition fails because `ψ` holds only at `0`. -/
theorem linear_liveness_loop_counterexample :
    let step : Unit × ℤ → Unit × ℤ → Prop := fun a b => a = ((), 0) ∧ b = ((), 0)
    let ψ : ℤ → ℤ → Unit → Prop := fun x y _ => x = 0 ∧ y = 0
    HasLinearLiveness step ψ () ∧
    ¬∃ v : Unit, HasInfiniteClique
      (fun x y => Relation.ReflTransGen step ((), x) ((), y) ∧ ψ x y v) := by
  intro step ψ
  refine ⟨⟨fun _ => ((), 0), (), id, fun _ => ⟨rfl, rfl⟩, strictMono_id, fun _ => rfl,
    fun _ _ _ => ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨_, f, hinj, hcl⟩
  have h01 := (hcl Nat.zero_lt_one).2
  have h0 : f 0 = 0 := h01.1
  have h1 : f 1 = 0 := h01.2
  exact absurd (hinj (h0.trans h1.symm)) (by decide)

/-! ### Part 5: Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-degenerate witness showing `RamseyLinInput.Holds` and `elimRamseyLIA` / `elimRamseyLRA`
are simultaneously satisfied on a nontrivial `dim = 1`, `numFree = 1` formula `x < y ∧ z < x`. -/
theorem nonvacuity_ramseyLin_elim :
    let inp : RamseyLinInput :=
      { dim := 1
        numFree := 1
        numBound := 0
        body := .and (.atom (LinAtom.mkLt (.var 0) (.var 1)))
          (.atom (LinAtom.mkLt (.var 2) (.var 0))) }
    inp.Holds ℤ (fun _ => 5) ∧ (elimRamseyLIA inp).Sat ℤ (fun _ => 5) ∧
    inp.Holds ℝ (fun _ => (5 : ℝ)) ∧ (elimRamseyLRA inp).Sat ℝ (fun _ => (5 : ℝ)) ∧
    inp.Holds ℚ (fun _ => (5 : ℚ)) ∧ (elimRamseyLRA inp).Sat ℚ (fun _ => (5 : ℚ)) := by
  intro inp
  have hZ : inp.Holds ℤ (fun _ => 5) := by
    refine ⟨fun n _ => (n : ℤ) + 6, ?_, fun i j hij => ⟨Fin.elim0, ?_⟩⟩
    · intro i j heq
      have h0 : (i : ℤ) + 6 = (j : ℤ) + 6 := congrFun heq ⟨0, Nat.zero_lt_one⟩
      omega
    · simp only [inp, BoolFormula.eval_atom,       BoolFormula.eval_and, LinAtom.eval_lt,
        LinAtom.mkLt_eq_lt, LinExpr.eval_sub,
        LinExpr.eval_var, sub_lt_zero]
      rw [extend4_x _ _ _ _ (Nat.zero_lt_one),
        show (1 : ℕ) = 1 + 0 from rfl, extend4_y _ _ _ _ (Nat.zero_lt_one),
        show (2 : ℕ) = 2 * 1 + 0 from rfl, extend4_z _ _ _ _ (Nat.zero_lt_one)]
      constructor <;> omega
  have hR : inp.Holds ℝ (fun _ => (5 : ℝ)) := by
    refine ⟨fun n _ => (n : ℝ) + 6, ?_, fun i j hij => ⟨Fin.elim0, ?_⟩⟩
    · intro i j heq
      have h0 : (i : ℝ) + 6 = (j : ℝ) + 6 := congrFun heq ⟨0, Nat.zero_lt_one⟩
      exact Nat.cast_injective (show (i : ℝ) = (j : ℝ) by linarith)
    · simp only [inp, BoolFormula.eval_atom,       BoolFormula.eval_and, LinAtom.eval_lt,
        LinAtom.mkLt_eq_lt, LinExpr.eval_sub,
        LinExpr.eval_var, sub_lt_zero]
      rw [extend4_x _ _ _ _ (Nat.zero_lt_one),
        show (1 : ℕ) = 1 + 0 from rfl, extend4_y _ _ _ _ (Nat.zero_lt_one),
        show (2 : ℕ) = 2 * 1 + 0 from rfl, extend4_z _ _ _ _ (Nat.zero_lt_one)]
      constructor
      · exact_mod_cast (by omega : i + 6 < j + 6)
      · exact_mod_cast (by omega : (5 : ℕ) < i + 6)
  have hQ : inp.Holds ℚ (fun _ => (5 : ℚ)) := by
    refine ⟨fun n _ => (n : ℚ) + 6, ?_, fun i j hij => ⟨Fin.elim0, ?_⟩⟩
    · intro i j heq
      have h0 : (i : ℚ) + 6 = (j : ℚ) + 6 := congrFun heq ⟨0, Nat.zero_lt_one⟩
      exact Nat.cast_injective (show (i : ℚ) = (j : ℚ) by linarith)
    · simp only [inp, BoolFormula.eval_atom,       BoolFormula.eval_and, LinAtom.eval_lt,
        LinAtom.mkLt_eq_lt, LinExpr.eval_sub,
        LinExpr.eval_var, sub_lt_zero]
      rw [extend4_x _ _ _ _ (Nat.zero_lt_one),
        show (1 : ℕ) = 1 + 0 from rfl, extend4_y _ _ _ _ (Nat.zero_lt_one),
        show (2 : ℕ) = 2 * 1 + 0 from rfl, extend4_z _ _ _ _ (Nat.zero_lt_one)]
      constructor
      · exact_mod_cast (by omega : i + 6 < j + 6)
      · exact_mod_cast (by omega : (5 : ℕ) < i + 6)
  exact ⟨hZ, (elimRamseyLIA_sat_iff inp _).mpr hZ,
    hR, (elimRamseyLRA_sat_iff_real inp _).mpr hR,
    hQ, (elimRamseyLRA_sat_iff_rat inp _).mpr hQ⟩

/-- Non-degenerate witness showing `QFPresburgerWQO` contains `(x ≤ y ∨ x < 0 ∧ y < 0)` on `ℤ`
and excludes strict inequality `x < y` on `ℤ`. -/
theorem nonvacuity_qfPresburgerWQO :
    ({ dim := 1
       body := .or (.not (.atom (LinAtom.mkLt (.var 1) (.var 0))))
         (.and (.atom (LinAtom.mkLt (.var 0) .zero)) (.atom (LinAtom.mkLt (.var 1) .zero))) } :
      QFBinLinFormula) ∈ QFPresburgerWQO ∧
    ({ dim := 1, body := .atom (LinAtom.mkLt (.var 0) (.var 1)) } :
      QFBinLinFormula) ∉ QFPresburgerWQO := by
  have h0 : ∀ (u v : Fin 1 → ℤ), extend2 u v 0 = u 0 :=
    fun u v => extend2_left u v Nat.zero_lt_one
  have h1 : ∀ (u v : Fin 1 → ℤ), extend2 u v 1 = v 0 := fun u v => by
    have := extend2_right u v (j := 0) Nat.zero_lt_one
    simpa [Nat.add_zero] using this
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro x
      simp only [QFBinLinFormula.rel_iff, BoolFormula.eval_atom,         BoolFormula.eval_not,
        BoolFormula.eval_and, BoolFormula.eval_or,
          LinAtom.eval_lt, LinAtom.mkLt_eq_lt,
        LinExpr.eval_sub, LinExpr.eval_var, sub_lt_zero, h0, h1]
      left; omega
    · intro x y z hxy hyz
      simp only [QFBinLinFormula.rel_iff, BoolFormula.eval_atom,         BoolFormula.eval_not,
        BoolFormula.eval_and, BoolFormula.eval_or,
          LinAtom.eval_lt, LinAtom.mkLt_eq_lt,
        LinExpr.eval_sub, LinExpr.eval_var, LinExpr.eval_zero, sub_lt_zero, h0, h1] at hxy hyz ⊢
      omega
    · intro f
      by_cases hneg : ∃ i j : ℕ, i < j ∧ f i 0 < 0 ∧ f j 0 < 0
      · obtain ⟨i, j, hij, hi, hj⟩ := hneg
        refine ⟨i, j, hij, ?_⟩
        simp only [QFBinLinFormula.rel_iff, BoolFormula.eval_atom,           BoolFormula.eval_not,
          BoolFormula.eval_and, BoolFormula.eval_or,
            LinAtom.eval_lt, LinAtom.mkLt_eq_lt,
          LinExpr.eval_sub, LinExpr.eval_var, LinExpr.eval_zero, sub_lt_zero, h0, h1]
        exact Or.inr ⟨hi, hj⟩
      · classical
        have htail : ∃ M : ℕ, ∀ m ≥ M, 0 ≤ f m 0 := by
          by_cases hex : ∃ k : ℕ, f k 0 < 0
          · obtain ⟨k, hk⟩ := hex
            refine ⟨k + 1, fun m hm => ?_⟩
            by_contra hlt
            push Not at hlt
            exact hneg ⟨k, m, by omega, hk, hlt⟩
          · push Not at hex
            exact ⟨0, fun m _ => hex m⟩
        obtain ⟨M, hM⟩ := htail
        have hexv : ∃ v : ℕ, ∃ m ≥ M, (f m 0).toNat = v := ⟨(f M 0).toNat, M, le_refl M, rfl⟩
        let v₀ := Nat.find hexv
        obtain ⟨m₀, hm₀, hvm₀⟩ := Nat.find_spec hexv
        have hmin : v₀ ≤ (f (m₀ + 1) 0).toNat :=
          Nat.find_min' hexv ⟨m₀ + 1, by omega, rfl⟩
        have hle : f m₀ 0 ≤ f (m₀ + 1) 0 := by
          have h1' := hM m₀ hm₀
          have h2' := hM (m₀ + 1) (by omega)
          omega
        refine ⟨m₀, m₀ + 1, Nat.lt_succ_self m₀, ?_⟩
        simp only [QFBinLinFormula.rel_iff, BoolFormula.eval_atom,           BoolFormula.eval_not,
          BoolFormula.eval_and, BoolFormula.eval_or,
            LinAtom.eval_lt, LinAtom.mkLt_eq_lt,
          LinExpr.eval_sub, LinExpr.eval_var, LinExpr.eval_zero, sub_lt_zero, h0, h1]
        exact Or.inl (by omega)
  · intro ⟨hrefl, _, _⟩
    have ha := hrefl (fun _ => 0)
    simp only [QFBinLinFormula.rel_iff, BoolFormula.eval_atom,         LinAtom.eval_lt,
      LinAtom.mkLt_eq_lt,
      LinExpr.eval_sub, LinExpr.eval_var, sub_lt_zero, h0, h1] at ha
    omega

/-- Unconditional non-degenerate witnesses showing `MonadicDecompLIA`, `MonadicDecompLRA`, and
`MonadicDecompLIRA` each contain nontrivial 2-variable monadic formulas (`x₀ < 0 ∨ x₁ = 0`) and
exclude nontrivial 2-variable diagonal formulas (`x₀ = x₁`). -/
theorem nonvacuity_monadicDecomp :
    let monLin : QFLinFormula :=
      { numVars := 2
        body := .or (.atom (LinAtom.mkLt (.var 0) .zero)) (.atom (LinAtom.mkEq (.var 1) .zero)) }
    let diagLin : QFLinFormula :=
      { numVars := 2
        body := .atom (LinAtom.mkEq (.var 0) (.var 1)) }
    let monLIRA : QFLIRAFormula :=
      { sorts := [true, false]
        body := .or (.atom (.lt (.var 0) (.const 0))) (.atom (.eq (.var 1) (.const 0))) }
    let diagLIRA : QFLIRAFormula :=
      { sorts := [false, false]
        body := .atom (.eq (.var 0) (.var 1)) }
    monLin ∈ MonadicDecompLIA ∧ diagLin ∉ MonadicDecompLIA ∧
    monLin ∈ MonadicDecompLRA ∧ diagLin ∉ MonadicDecompLRA ∧
    monLIRA ∈ MonadicDecompLIRA ∧ diagLIRA ∉ MonadicDecompLIRA := by
  intro monLin diagLin monLIRA diagLIRA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨monLin.body.map LIAModAtom.ofLinAtom, ?_, fun x => ?_⟩
    · intro a ha
      simp only [monLin, BoolFormula.map_atom,         BoolFormula.map_or,
        BoolFormula.atoms_atom,             BoolFormula.atoms_or, List.mem_append,
        List.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨0, fun p hp => by simp_all [LinAtom.mkLt_eq_lt
          ]⟩
      · exact ⟨1, fun p hp => by simp_all [LinAtom.mkEq_eq_eq
          ]⟩
    · simp [QFLinFormula.eval_iff, BoolFormula.eval_map, Function.comp_def]
  · change ¬IsMonadicDecomposableLIA diagLin
    rw [not_isMonadicDecomposableLIA_iff]
    refine ⟨⟨0, by decide⟩, fun n : ℕ => (n : ℤ), fun m n h => Nat.cast_injective h,
      fun m n hmn heq => ?_⟩
    have h := (heq (fun _ => (m : ℤ))).mp
    simp only [diagLin, QFLinFormula.eval_iff, BoolFormula.eval_atom,         LinAtom.eval_eq,
      LinAtom.mkEq_eq_eq,
      LinExpr.eval_sub, LinExpr.eval_var, sub_eq_zero] at h
    have h0 : ∀ a : ℤ, extendFin (Function.update (fun _ : Fin 2 => (m : ℤ)) ⟨0, by decide⟩ a) 0 =
        a := fun a => by rw [extendFin_of_lt _ (by decide)]; simp
    have h1 : ∀ a : ℤ, extendFin (Function.update (fun _ : Fin 2 => (m : ℤ)) ⟨0, by decide⟩ a) 1 =
        (m : ℤ) := fun a => by rw [extendFin_of_lt _ (by decide)]; simp
    rw [h0, h1, h0, h1] at h
    have := h rfl
    omega
  · refine ⟨monLin.body, ?_, fun _ => Iff.rfl⟩
    intro a ha
    simp only [monLin, BoolFormula.atoms_atom,       BoolFormula.atoms_or,         List.mem_append,
      List.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, fun p hp => by simp_all [LinAtom.mkLt_eq_lt,         ]⟩
    · exact ⟨1, fun p hp => by simp_all [LinAtom.mkEq_eq_eq,         ]⟩
  · change ¬IsMonadicDecomposableLRA diagLin
    rw [not_isMonadicDecomposableLRA_iff]
    refine ⟨⟨0, by decide⟩, fun n : ℕ => (n : ℝ), fun m n h => Nat.cast_injective h,
      fun m n hmn heq => ?_⟩
    have h := (heq (fun _ => (m : ℝ))).mp
    simp only [diagLin, QFLinFormula.eval_iff, BoolFormula.eval_atom,         LinAtom.eval_eq,
      LinAtom.mkEq_eq_eq,
      LinExpr.eval_sub, LinExpr.eval_var, sub_eq_zero] at h
    have h0 : ∀ a : ℝ, extendFin (Function.update (fun _ : Fin 2 => (m : ℝ)) ⟨0, by decide⟩ a) 0 =
        a := fun a => by rw [extendFin_of_lt _ (by decide)]; simp
    have h1 : ∀ a : ℝ, extendFin (Function.update (fun _ : Fin 2 => (m : ℝ)) ⟨0, by decide⟩ a) 1 =
        (m : ℝ) := fun a => by rw [extendFin_of_lt _ (by decide)]; simp
    rw [h0, h1, h0, h1] at h
    have hcast : (n : ℝ) ≠ (m : ℝ) := by exact_mod_cast (Nat.ne_of_gt hmn)
    exact hcast (h rfl)
  · refine ⟨.or (.atom (.lt (.var 0) (.const 0))) (.atom (.eq (.var 1) (.const 0))), ?_,
      fun x _ => Iff.rfl⟩
    intro a ha
    simp only [BoolFormula.atoms_atom,       BoolFormula.atoms_or,         List.mem_append,
      List.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, fun u hu => by simp_all⟩
    · exact ⟨1, fun u hu => by simp_all⟩
  · change ¬IsMonadicDecomposableLIRA diagLIRA
    rw [not_isMonadicDecomposableLIRA_iff]
    let i0 : Fin diagLIRA.sorts.length := ⟨0, by decide⟩
    have htriv : ∀ r : ℝ, diagLIRA.sorts[i0.val] = true → (⌊r⌋ : ℝ) = r := fun _ h => by
      simp [diagLIRA, i0] at h
    refine ⟨i0, fun n : ℕ => ⟨(n : ℝ), htriv _⟩,
      fun m n h => Nat.cast_injective (congrArg Subtype.val h), fun m n hmn heq => ?_⟩
    have hS : RespectsSorts diagLIRA.sorts (fun _ => (m : ℝ)) := fun j hj => by
      fin_cases j <;> simp [diagLIRA] at hj
    have h := (heq (fun _ => (m : ℝ)) hS).mp
    simp only [diagLIRA, QFLIRAFormula.eval_iff, BoolFormula.eval_atom,         LIRAAtom.eval_eq,
      LIRATerm.eval_var
          ] at h
    have h0 : ∀ a : ℝ,
        extendFin (Function.update (fun _ : Fin diagLIRA.sorts.length => (m : ℝ)) i0 a) 0 =
        a := fun a => by rw [extendFin_of_lt _ (by decide)]; simp [i0]
    have h1 : ∀ a : ℝ,
        extendFin (Function.update (fun _ : Fin diagLIRA.sorts.length => (m : ℝ)) i0 a) 1 =
        (m : ℝ) := fun a => by rw [extendFin_of_lt _ (by decide)]; simp [i0]
    rw [h0, h1, h0, h1] at h
    have hcast : (n : ℝ) ≠ (m : ℝ) := by exact_mod_cast (Nat.ne_of_gt hmn)
    exact hcast (h rfl)

end Papers.arxiv_2311_04031
