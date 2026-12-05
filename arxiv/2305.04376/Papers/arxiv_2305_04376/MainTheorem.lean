module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "A New
   Upper Bound on the Maximal Error Resilience of Interactive Error-Correcting Codes",
   arXiv:2305.04376, https://arxiv.org/abs/2305.04376. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04376.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_04376.Attack1
import Papers.arxiv_2305_04376.Attack2
import Papers.arxiv_2305_04376.Attack3

/-!
# Main Impossibility Bound (`13 / 47`) for Interactive Error-Correcting Codes

This module formalizes Section 4.4 (`lem:ineq` and `thm:13/47`) and the Introduction's
Main Result of Gupta and Zhang (`arXiv:2305.04376`), together with a concrete non-degenerate
intended-domain witness of an interactive `IECC`.

## Main results

* `Papers.arxiv_2305_04376.ineq_thirteen_forty_seven` (`lem:ineq`): convex-combination
  inequality showing `min {δ₁, δ₂, δ₃} ≤ 13 / 47` whenever `a₁ + b₁ = 21 / 47` and
  `a₁ + b₁ + a₂ + b₂ = 1`.
* `Papers.arxiv_2305_04376.not_isResilientGtHalf_thirteen_forty_seven` (`thm:13/47`): for
  sufficiently small `ε > 0` (explicitly `0 < ε < 1 / 10`) and all `k > 100 / ε^4`, no `iECC`
  for `x ∈ {0, 1}^k` is resilient to `α ≥ 13 / 47 + 2 * ε` errors with probability `> 1 / 2`.
* `Papers.arxiv_2305_04376.main_impossibility_bound` (Theorem `Main Result`): for
  sufficiently small `ε > 0` (explicitly `0 < ε < 1 / 5`), there exists `k₀ = k₀(ε)` such that
  for all `k > k₀`, no `iECC` for `x ∈ {0, 1}^k` is resilient to `13 / 47 + ε` adversarial
  bit flips.
* `Papers.arxiv_2305_04376.not_isFamilyErrorResilient_thirteen_forty_seven`: family-level
  formulation matching the paper's `iECC` definition.
* `Papers.arxiv_2305_04376.exists_nondegenerate_interactive_iecc`: unconditional
  non-degenerate witness showing that `IECC`, `IsErrorResilient`, and `IsResilientGtHalf` are
  jointly inhabited on genuine interactive protocols with positive Alice and Bob communication
  in both sections.
-/

public section

namespace Papers.arxiv_2305_04376

/-! ### Lemma `lem:ineq`: Convex combination bound `13 / 47` -/

/-- Generalization of Lemma `lem:ineq` allowing `a₁ + b₁ ≤ 21 / 47` (used to accommodate
integer floor rounding `n₁ = ⌊21 * n / 47⌋` without loss). -/
theorem ineq_thirteen_forty_seven_le {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ + b₁ ≤ 21 / 47) (htot : a₁ + b₁ + a₂ + b₂ = 1) :
    let δ₁ := (1 / 3 : ℝ) * a₁ + (1 / 3 : ℝ) * a₂
    let δ₂ := (1 / 4 : ℝ) * a₁ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * a₂
    let δ₃' := (1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * b₁ + (1 / 2 : ℝ) * b₂
    δ₁ ≤ 13 / 47 ∨ δ₂ ≤ 13 / 47 ∨ δ₃' ≤ 13 / 47 := by
  intro δ₁ δ₂ δ₃'
  by_contra hno
  push Not at hno
  rcases hno with ⟨hδ₁, hδ₂, hδ₃⟩
  have hcomb : (9 / 35 : ℝ) * δ₁ + (12 / 35 : ℝ) * δ₂ + (2 / 5 : ℝ) * δ₃' =
      1 / 5 + (6 / 35 : ℝ) * (a₁ + b₁) := by
    dsimp only [δ₁, δ₂, δ₃']
    linarith
  linarith

/-- Lemma `lem:ineq` (`arXiv:2305.04376`, main.tex:774; generalizes by dropping the unused
nonnegativity hypotheses): for any `a₁, b₁, a₂, b₂ ∈ ℝ` with `a₁ + b₁ = 21 / 47` and
`a₁ + b₁ + a₂ + b₂ = 1`, `min {δ₁, δ₂, δ₃} ≤ 13 / 47`. -/
theorem ineq_thirteen_forty_seven {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ + b₁ = 21 / 47) (htot : a₁ + b₁ + a₂ + b₂ = 1) :
    let δ₁ := (1 / 3 : ℝ) * a₁ + (1 / 3 : ℝ) * a₂
    let δ₂ := (1 / 4 : ℝ) * a₁ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * a₂
    let δ₃ := max ((1 / 2 : ℝ) * a₂ + (1 / 2 : ℝ) * b₂)
      ((1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * b₁ + (1 / 2 : ℝ) * b₂)
    min δ₁ (min δ₂ δ₃) ≤ 13 / 47 := by
  intro δ₁ δ₂ δ₃
  have hleft : (1 / 2 : ℝ) * a₂ + (1 / 2 : ℝ) * b₂ = 13 / 47 := by linarith
  rcases ineq_thirteen_forty_seven_le (le_of_eq h1) htot with hδ₁ | hδ₂ | hδ₃'
  · exact (min_le_left _ _).trans hδ₁
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans hδ₂)
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    dsimp only [δ₃]
    exact max_le (le_of_eq hleft) hδ₃'

/-! ### Theorem `thm:13/47` and Main Result -/

/-- Theorem `thm:13/47` (`arXiv:2305.04376`, main.tex:429 and main.tex:770): for sufficiently
small `ε > 0` (explicitly `ε₀ = 1 / 10`), for all `k > 100 / ε^4`, no `iECC` for
`x ∈ {0, 1}^k` is resilient to any error fraction `α ≥ 13 / 47 + 2 * ε` with probability
greater than `1 / 2`. -/
theorem not_isResilientGtHalf_thirteen_forty_seven :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ k : ℕ, 100 / ε ^ 4 < (k : ℝ) →
        ∀ (C : IECC k) (α : ℝ), 13 / 47 + 2 * ε ≤ α → ¬ IsResilientGtHalf C α := by
  refine ⟨1 / 10, by norm_num, fun ε hε0 hε1 k hk C α hα hres ↦ ?_⟩
  have hα_nonneg : 0 ≤ α := by linarith
  have hAk : k ≤ aliceCount C.proto.speaker := aliceCount_ge_of_isResilientGtHalf hα_nonneg hres
  set n := C.n
  have htot : aliceCount C.proto.speaker + bobCount C.proto.speaker = n :=
    aliceCount_add_bobCount C.proto.speaker
  have hnk : k ≤ n := by omega
  have hε4 : ε ^ 4 < 1 / 10000 := by
    have h2 : ε ^ 2 < 1 / 100 := by nlinarith
    nlinarith
  have hk_big : (1000000 : ℝ) < (k : ℝ) := by
    have h1 : (1000000 : ℝ) < 100 / ε ^ 4 := by
      rw [lt_div_iff₀ (pow_pos hε0 4)]
      linarith
    linarith
  have hk_ge2 : 2 ≤ k := by
    have : (2 : ℝ) < (k : ℝ) := by linarith
    have : 2 < k := by exact_mod_cast this
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnk
    linarith
  have hεn_big : (1000 : ℝ) < ε * (n : ℝ) := by
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnk
    have h1 : 100 / ε ^ 3 < ε * (k : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hk hε0
      have hrew : ε * (100 / ε ^ 4) = 100 / ε ^ 3 := by field_simp
      linarith
    have hε3 : ε ^ 3 < 1 / 1000 := by
      have h2 : ε ^ 2 < 1 / 100 := by nlinarith
      nlinarith
    have h2 : (1000 : ℝ) < 100 / ε ^ 3 := by
      rw [lt_div_iff₀ (pow_pos hε0 3)]
      linarith
    nlinarith
  have hlog_le : Real.log (1 / ε) ≤ 1 / ε := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / ε)
    linarith
  have hk_atk2 : 141 * Real.log (1 / ε) / (21 * ε ^ 3) ≤ (k : ℝ) := by
    have h1 : 141 * Real.log (1 / ε) / (21 * ε ^ 3) ≤ 141 / (21 * ε ^ 4) := by
      have hnum : 141 * Real.log (1 / ε) ≤ 141 * (1 / ε) := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 21 * ε ^ 3)
      have hrew : 141 * (1 / ε) / (21 * ε ^ 3) = 141 / (21 * ε ^ 4) := by field_simp
      linarith
    have h2 : 141 / (21 * ε ^ 4) < 100 / ε ^ 4 := by
      rw [div_lt_div_iff₀ (by positivity) (pow_pos hε0 4)]
      nlinarith [pow_pos hε0 4]
    linarith
  have hk_atk3 : 141 * Real.log (1 / ε) / (26 * ε ^ 3) < (k : ℝ) := by
    have h1 : 141 * Real.log (1 / ε) / (26 * ε ^ 3) ≤ 141 / (26 * ε ^ 4) := by
      have hnum : 141 * Real.log (1 / ε) ≤ 141 * (1 / ε) := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 26 * ε ^ 3)
      have hrew : 141 * (1 / ε) / (26 * ε ^ 3) = 141 / (26 * ε ^ 4) := by field_simp
      linarith
    have h2 : 141 / (26 * ε ^ 4) < 100 / ε ^ 4 := by
      rw [div_lt_div_iff₀ (by positivity) (pow_pos hε0 4)]
      nlinarith [pow_pos hε0 4]
    linarith
  -- Split the protocol at `n₁ = ⌊21 * n / 47⌋`.
  set n₁ := 21 * n / 47
  have hsplit : n₁ ≤ n := by dsimp only [n₁]; omega
  set A₁ := aliceCount (splitFirst C.proto hsplit).speaker
  set B₁ := bobCount (splitFirst C.proto hsplit).speaker
  set A₂ := aliceCount (splitSecond C.proto hsplit (fun _ _ ↦ false) (fun _ ↦ false)).speaker
  set B₂ := bobCount (splitSecond C.proto hsplit (fun _ _ ↦ false) (fun _ ↦ false)).speaker
  have h1_sum : A₁ + B₁ = n₁ := aliceCount_add_bobCount (splitFirst C.proto hsplit).speaker
  have h2_sum : A₂ + B₂ = n - n₁ :=
    aliceCount_add_bobCount (splitSecond C.proto hsplit (fun _ _ ↦ false) (fun _ ↦ false)).speaker
  have htot_split : (A₁ : ℝ) + (B₁ : ℝ) + (A₂ : ℝ) + (B₂ : ℝ) = (n : ℝ) := by
    have hnat : A₁ + B₁ + A₂ + B₂ = n := by omega
    exact_mod_cast hnat
  set a₁ : ℝ := (A₁ : ℝ) / n
  set b₁ : ℝ := (B₁ : ℝ) / n
  set a₂ : ℝ := (A₂ : ℝ) / n
  set b₂ : ℝ := (B₂ : ℝ) / n
  have ha1b1_le : a₁ + b₁ ≤ 21 / 47 := by
    have hnat : 47 * (A₁ + B₁) ≤ 21 * n := by dsimp only [n₁] at h1_sum; omega
    have hR : (47 : ℝ) * ((A₁ : ℝ) + (B₁ : ℝ)) ≤ 21 * (n : ℝ) := by exact_mod_cast hnat
    have heq : a₁ + b₁ = ((A₁ : ℝ) + (B₁ : ℝ)) / n := by dsimp only [a₁, b₁]; ring
    rw [heq, div_le_iff₀ hn_pos]
    linarith
  have hab_tot : a₁ + b₁ + a₂ + b₂ = 1 := by
    dsimp only [a₁, b₁, a₂, b₂]
    field_simp
    linarith
  have hbudget_α : (13 / 47 + 2 * ε) * (n : ℝ) ≤ α * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hα (le_of_lt hn_pos)
  rcases ineq_thirteen_forty_seven_le ha1b1_le hab_tot with hδ₁ | hδ₂ | hδ₃'
  · -- Attack 1 succeeds within `(13 / 47 + 2 * ε) * n`.
    have hatk1 := attack1_succeeds hk_ge2 hsplit C.proto
    have hle : (1 / 3 : ℝ) * A₁ + (1 / 3 : ℝ) * A₂ + 1 ≤ α * (n : ℝ) := by
      have hmul : ((1 / 3 : ℝ) * a₁ + (1 / 3 : ℝ) * a₂) * (n : ℝ) ≤ (13 / 47 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hδ₁ (le_of_lt hn_pos)
      have hrew : ((1 / 3 : ℝ) * a₁ + (1 / 3 : ℝ) * a₂) * (n : ℝ) =
          (1 / 3 : ℝ) * A₁ + (1 / 3 : ℝ) * A₂ := by
        dsimp only [a₁, a₂]; field_simp
      linarith only [hmul, hrew, hεn_big, hbudget_α]
    exact not_isResilientGtHalf_of_attackSucceedsWithBits (hatk1.mono hle) hres
  · -- Attack 2 succeeds within `(13 / 47 + 2 * ε) * n`.
    have hatk2 := attack2_succeeds C.proto hε0 hε1 hk_atk2 hAk
    have hle : (1 / 4 + 3 * ε / 2) * A₁ + (1 / 2 + ε) * B₁ + (1 / 3 : ℝ) * A₂ + 2 ≤
        α * (n : ℝ) := by
      have hmul : ((1 / 4 : ℝ) * a₁ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * a₂) * (n : ℝ) ≤
          (13 / 47 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ₂ (le_of_lt hn_pos)
      have hrew : ((1 / 4 : ℝ) * a₁ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * a₂) * (n : ℝ) =
          (1 / 4 : ℝ) * A₁ + (1 / 2 : ℝ) * B₁ + (1 / 3 : ℝ) * A₂ := by
        dsimp only [a₁, b₁, a₂]; field_simp
      have hA1nn : (0 : ℝ) ≤ A₁ := Nat.cast_nonneg A₁
      have hB1nn : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg B₁
      have hA2nn : (0 : ℝ) ≤ A₂ := Nat.cast_nonneg A₂
      have hB2nn : (0 : ℝ) ≤ B₂ := Nat.cast_nonneg B₂
      have hsum_le : (A₁ : ℝ) + (B₁ : ℝ) ≤ (n : ℝ) := by
        linarith only [htot_split, hA2nn, hB2nn]
      have hextra : (3 * ε / 2) * (A₁ : ℝ) + ε * (B₁ : ℝ) ≤ (3 * ε / 2) * (n : ℝ) := by
        have h1 : (3 * ε / 2) * ((A₁ : ℝ) + (B₁ : ℝ)) ≤ (3 * ε / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have h2 : ε * (B₁ : ℝ) ≤ (3 * ε / 2) * (B₁ : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hε0]) hB1nn
        linarith only [h1, h2]
      linarith only [hmul, hrew, hextra, hεn_big, hbudget_α]
    exact not_isResilientGtHalf_of_attackSucceedsWithBits (hatk2.mono hle) hres
  · -- Attack 3 succeeds within `(13 / 47 + 2 * ε) * n`.
    have hatk3 := attack3_succeeds C.proto hε0 hε1 hk_atk3 hAk
    have hA1nn : (0 : ℝ) ≤ A₁ := Nat.cast_nonneg A₁
    have hB1nn : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg B₁
    have hA2nn : (0 : ℝ) ≤ A₂ := Nat.cast_nonneg A₂
    have hB2nn : (0 : ℝ) ≤ B₂ := Nat.cast_nonneg B₂
    have hbranch1 : (1 / 2 + 2 * ε) * A₂ + (1 / 2 + ε) * B₂ ≤ (13 / 47 + 2 * ε) * (n : ℝ) := by
      have hn2_lt : (A₂ : ℝ) + (B₂ : ℝ) < (26 : ℝ) / 47 * n + 1 := by
        have hnat : 47 * (A₂ + B₂) < 26 * n + 47 := by dsimp only [n₁] at h2_sum; omega
        have hR : (47 : ℝ) * ((A₂ : ℝ) + (B₂ : ℝ)) < 26 * (n : ℝ) + 47 := by exact_mod_cast hnat
        linarith only [hR]
      have h1 : (1 / 2 + 2 * ε) * A₂ + (1 / 2 + ε) * B₂ ≤
          (1 / 2 + 2 * ε) * ((A₂ : ℝ) + (B₂ : ℝ)) := by
        have hB : (1 / 2 + ε) * (B₂ : ℝ) ≤ (1 / 2 + 2 * ε) * (B₂ : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hε0]) hB2nn
        linarith only [hB]
      have h2 : (1 / 2 + 2 * ε) * ((A₂ : ℝ) + (B₂ : ℝ)) <
          (1 / 2 + 2 * ε) * ((26 : ℝ) / 47 * n + 1) :=
        mul_lt_mul_of_pos_left hn2_lt (by linarith only [hε0])
      have h3 : (1 / 2 + 2 * ε) * ((26 : ℝ) / 47 * n + 1) =
          (13 / 47 : ℝ) * n + (52 / 47 : ℝ) * (ε * n) + 1 / 2 + 2 * ε := by ring
      linarith only [h1, h2, h3, hεn_big, hε1]
    have hbranch2 : (1 / 2 + ε) * A₁ + (1 / 2 + ε) * B₁ + (1 / 2 + ε) * B₂ ≤
        (13 / 47 + 2 * ε) * (n : ℝ) := by
      have hmul : ((1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * b₁ + (1 / 2 : ℝ) * b₂) * (n : ℝ) ≤
          (13 / 47 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ₃' (le_of_lt hn_pos)
      have hrew : ((1 / 2 : ℝ) * a₁ + (1 / 2 : ℝ) * b₁ + (1 / 2 : ℝ) * b₂) * (n : ℝ) =
          (1 / 2 : ℝ) * A₁ + (1 / 2 : ℝ) * B₁ + (1 / 2 : ℝ) * B₂ := by
        dsimp only [a₁, b₁, b₂]; field_simp
      have hsum_le : (A₁ : ℝ) + (B₁ : ℝ) + (B₂ : ℝ) ≤ (n : ℝ) := by
        linarith only [htot_split, hA2nn]
      have hextra : ε * ((A₁ : ℝ) + (B₁ : ℝ) + (B₂ : ℝ)) ≤ ε * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (le_of_lt hε0)
      linarith only [hmul, hrew, hextra, hεn_big]
    have hle : max ((1 / 2 + 2 * ε) * A₂ + (1 / 2 + ε) * B₂)
        ((1 / 2 + ε) * A₁ + (1 / 2 + ε) * B₁ + (1 / 2 + ε) * B₂) ≤ α * (n : ℝ) :=
      (max_le hbranch1 hbranch2).trans hbudget_α
    exact not_isResilientGtHalf_of_attackSucceedsWithBits (hatk3.mono hle) hres

/-- Theorem (Main Result) (`arXiv:2305.04376`, main.tex:289): for sufficiently small `ε > 0`,
there exists `k₀ = k₀(ε) ∈ ℕ` such that for all `k > k₀`, no `iECC` over the binary bit-flip
channel communicating `x ∈ {0, 1}^k` is resilient to `13 / 47 + ε` fraction of adversarial
bit flips. -/
theorem main_impossibility_bound :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ k₀ : ℕ, ∀ k > k₀, ∀ (C : IECC k), ¬ IsErrorResilient C (13 / 47 + ε) := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := not_isResilientGtHalf_thirteen_forty_seven
  refine ⟨2 * ε₀, by linarith, fun ε hε0 hε1 ↦ ?_⟩
  refine ⟨⌈100 / (ε / 2) ^ 4⌉₊, fun k hk C hres ↦ ?_⟩
  have hk_gt : 100 / (ε / 2) ^ 4 < (k : ℝ) := by
    have hceil : 100 / (ε / 2) ^ 4 ≤ (⌈100 / (ε / 2) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
    have hkR : (⌈100 / (ε / 2) ^ 4⌉₊ : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk
    linarith
  have hα : 13 / 47 + 2 * (ε / 2) ≤ 13 / 47 + ε := by linarith
  exact hmain (ε / 2) (by linarith) (by linarith) k hk_gt C (13 / 47 + ε) hα
    hres.to_isResilientGtHalf

/-- Family-level formulation of the Main Result matching the paper's `iECC` family definition
(`arXiv:2305.04376`, Section 3.1): for sufficiently small `ε > 0`, no family `π = {π_k}` of
`iECC`s is `(13 / 47 + ε)`-error resilient. -/
theorem not_isFamilyErrorResilient_thirteen_forty_seven :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ π : (k : ℕ) → IECC k, ¬ IsFamilyErrorResilient π (13 / 47 + ε) := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := main_impossibility_bound
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hε1 π hfam ↦ ?_⟩
  rw [isFamilyErrorResilient_iff] at hfam
  obtain ⟨k₀, hk₀⟩ := hfam
  obtain ⟨k₁, hk₁⟩ := hmain ε hε0 hε1
  exact hk₁ (max k₀ k₁ + 1) (by omega) (π (max k₀ k₁ + 1)) (hk₀ (max k₀ k₁ + 1) (by omega))

/-! ### Unconditional non-degenerate intended-domain witness -/

/-- A concrete alternating interactive protocol of length `2 * k` in which Alice transmits `x i`
in even round `2 * i` and Bob echoes the received bit in odd round `2 * i + 1`. -/
noncomputable def alternatingEchoIECC (k : ℕ) : IECC k where
  n := 2 * k
  proto :=
    { speaker := fun t ↦ if t.1 % 2 = 0 then .alice else .bob
      aliceSend := fun x t _ ↦ if h : t.1 / 2 < k then x ⟨t.1 / 2, h⟩ else false
      bobSend := fun t hist ↦
        if h : 0 < t.1 then hist ⟨t.1 - 1, by omega⟩ else false }
  decode := fun v ↦ PMF.pure fun i ↦ v ⟨2 * i.1, by omega⟩

/-- Unconditional intended-domain non-vacuity witness: for every `k ≥ 2`, `alternatingEchoIECC k`
is a genuine interactive `iECC` with `k` Alice bits, `k` Bob bits, and `0`-error resilience
(probability `1` and hence `> 1 / 2`). -/
theorem exists_nondegenerate_interactive_iecc (k : ℕ) :
    let C := alternatingEchoIECC k
    aliceCount C.proto.speaker = k ∧
    bobCount C.proto.speaker = k ∧
    IsErrorResilient C 0 ∧
    IsResilientGtHalf C 0 := by
  intro C
  have hCn : C.n = 2 * k := rfl
  have hA : aliceCount C.proto.speaker = k := by
    rw [aliceCount_eq_card]
    refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin k)).card = k)
    refine Finset.card_bij (fun (t : Fin (2 * k)) _ ↦ (⟨t.1 / 2, by omega⟩ : Fin k)) ?_ ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_filter] at ht₁ ht₂
      have hm1 : t₁.1 % 2 = 0 := by
        dsimp only [C, alternatingEchoIECC] at ht₁
        by_contra hne; simp [hne] at ht₁
      have hm2 : t₂.1 % 2 = 0 := by
        dsimp only [C, alternatingEchoIECC] at ht₂
        by_contra hne; simp [hne] at ht₂
      have hdiv : t₁.1 / 2 = t₂.1 / 2 := Fin.mk.inj heq
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨2 * i.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [C, alternatingEchoIECC]
      have hmod : (2 * i.1) % 2 = 0 := by omega
      simp [hmod]
  have hB : bobCount C.proto.speaker = k := by
    have htot := aliceCount_add_bobCount C.proto.speaker
    rw [hA] at htot
    have htot2 : k + bobCount C.proto.speaker = 2 * k := htot.trans hCn
    omega
  have hres : IsErrorResilient C 0 := by
    rw [isErrorResilient_iff]
    intro x adv hcor
    have hcor0 : corruptions C.proto adv x = 0 := by
      have hle : (corruptions C.proto adv x : ℝ) ≤ 0 := by simpa using hcor
      exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    have hno_flip : ∀ t : Fin C.n, (run C.proto adv x t).1 = (run C.proto adv x t).2 := by
      intro t
      by_contra hne
      have hpos : 0 < corruptions C.proto adv x := by
        rw [corruptions_eq_hammingDist, hammingDist_pos]
        intro heq
        have ht := congrFun heq t
        rw [sentBits_apply, transcript_apply] at ht
        exact hne ht
      omega
    have hview : (fun i : Fin k ↦ bobView C.proto adv x ⟨2 * i.1, by rw [hCn]; omega⟩) = x := by
      funext i
      let t : Fin C.n := ⟨2 * i.1, by rw [hCn]; omega⟩
      have hsp : C.proto.speaker t = .alice := by
        dsimp only [C, alternatingEchoIECC, t]
        have hmod : (2 * i.1) % 2 = 0 := by omega
        simp [hmod]
      have hsent := run_fst_alice C.proto adv x hsp
      have hrecv : (run C.proto adv x t).2 = (run C.proto adv x t).1 := (hno_flip t).symm
      rw [bobView_alice C.proto adv x hsp, hrecv, hsent]
      dsimp only [C, alternatingEchoIECC, t]
      have hlt : 2 * i.1 / 2 < k := by omega
      have hdiv : (⟨2 * i.1 / 2, hlt⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      simp only [hlt, ↓reduceDIte, hdiv]
    change PMF.pure (fun i : Fin k ↦ bobView C.proto adv x ⟨2 * i.1, by rw [hCn]; omega⟩) x = 1
    rw [hview, PMF.pure_apply_self]
  exact ⟨hA, hB, hres, hres.to_isResilientGtHalf⟩

end Papers.arxiv_2305_04376

end
