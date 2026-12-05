module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin",
   arXiv:2309.08762 (arXiv:2309.08762v1), https://arxiv.org/abs/2309.08762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2309_08762.KPlayer
public import Papers.arxiv_2309_08762.TwoPlayerChain

/-!
# Winning Probabilities and the Diaconis–Ethier `O(1 / N ^ 3)` Escape Bound

This module formalizes the winning-probability results cited in `arXiv:2309.08762v1`:

1. Two-player whole-pot winning probability `twoPlayerWinProb A B = A / (A + B)`.
2. Three-player whole-pot winning probability `threePlayerWholeWinProb A B C = A / (A + B + C)`.
3. The Diaconis–Ethier `O(1 / N ^ 3)` upper bound for the probability that player 3 goes broke
   first starting from initial capitals `(1, 1, N)`, proved via an explicit discrete superharmonic
   barrier combining a harmonic polynomial near the corner with a radial potential away from it.

## Main declarations

* `Papers.arxiv_2309_08762.twoPlayerWinProb`, `Papers.arxiv_2309_08762.twoPlayerWinProb_eq`:
  classical two-player winning probability `A / (A + B)`.
* `Papers.arxiv_2309_08762.threePlayerWholeWinProb`,
  `Papers.arxiv_2309_08762.threePlayerWholeWinProb_eq`,
  `Papers.arxiv_2309_08762.threePlayerWholeWinProb_one_one`: three-player whole-pot winning
  probability `A / (A + B + C)`.
* `Papers.arxiv_2309_08762.threePlayerThirdFirstRuinProb`,
  `Papers.arxiv_2309_08762.threePlayerThirdFirstRuinProb_one_one_le`,
  `Papers.arxiv_2309_08762.threePlayerThirdFirstRuinProb_one_one_le_cube`,
  `Papers.arxiv_2309_08762.threePlayerThirdFirstRuinProb_isBigO`: explicit and asymptotic
  `O(1 / N ^ 3)` bounds for player 3 being ruined first from `(1, 1, N)`.

## Source correspondence

* `main.tex` lines 348–355 (two-player winning probability and
  three-player Diaconis–Ethier `O(1 / N ^ 3)` asymptotic bound).

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2309_08762

/-! ### Whole-pot winning probabilities for two and three players -/

section WinningProbabilities

/-- Probability that player 1 wins the whole pot against player 2 from initial capitals `(A, B)`.
-/
def twoPlayerWinProb (A B : ℕ) : ℝ :=
  twoPlayerKernel.hitBeforeProb {p | 0 < p.1 ∧ p.2 = 0} {p | p.1 = 0} (A, B)

/-- Definitional unfolding of `twoPlayerWinProb`. -/
theorem twoPlayerWinProb_def (A B : ℕ) :
    twoPlayerWinProb A B =
      twoPlayerKernel.hitBeforeProb {p | 0 < p.1 ∧ p.2 = 0} {p | p.1 = 0} (A, B) := (rfl)

/-- **Two-player winning probability**: for all `A, B : ℕ`, player 1 wins the whole pot with
probability `A / (A + B)` (equal to `0` when `A = B = 0`). -/
theorem twoPlayerWinProb_eq (A B : ℕ) :
    twoPlayerWinProb A B = (A : ℝ) / ((A : ℝ) + B) := by
  let B₂ : Set (ℕ × ℕ) := {p | 0 < p.1 ∧ p.2 = 0}
  let C₂ : Set (ℕ × ℕ) := {p | p.1 = 0}
  let u : ℕ × ℕ → ℝ := fun p ↦ (p.1 : ℝ) / ((p.1 : ℝ) + p.2)
  have hB₂ : MeasurableSet B₂ := MeasurableSet.of_discrete
  have hC₂ : MeasurableSet C₂ := MeasurableSet.of_discrete
  have hBC : Disjoint B₂ C₂ := Set.disjoint_left.mpr fun p hpB hpC ↦ hpB.1.ne' hpC
  have hunion : B₂ ∪ C₂ = twoBoundary := by
    ext p; rw [Set.mem_union, mem_twoBoundary_iff]
    simp only [B₂, C₂, Set.mem_ofPred_eq]; omega
  have hhit : ∀ p : ℕ × ℕ, markovChainLaw (Measure.dirac p) twoPlayerKernel
      {ω | hittingAfter (fun k w ↦ w k) (B₂ ∪ C₂) 0 ω ≠ ⊤} = 1 := fun p ↦ by
    rw [hunion, ← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top
      measurableSet_twoBoundary 0)]
    have hae := twoPlayer_ae_ruinTime_ne_top p.1 p.2
    simp only [ruinTime_def, Prod.mk.eta] at hae
    exact ae_iff.mp hae
  have hu_bdd : ∃ M : ℝ, ∀ p : ℕ × ℕ, |u p| ≤ M := ⟨1, fun p ↦ by
    rw [abs_of_nonneg (by dsimp only [u]; positivity)]
    rcases eq_or_ne (p.1 + p.2) 0 with h0 | hne
    · have hp1 : p.1 = 0 := by omega
      simp [u, hp1]
    · have hpos : (0 : ℝ) < (p.1 : ℝ) + p.2 := by exact_mod_cast Nat.pos_of_ne_zero hne
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.2]) hpos.le⟩
  have heq := twoPlayerKernel.eq_hitBeforeProb_of_bounded hB₂ hC₂ hBC hhit
    (measurable_of_countable u) hu_bdd
    (fun p hpB ↦ by
      simp only [B₂, Set.mem_ofPred_eq] at hpB
      have hpos : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpB.1.ne'
      simp [u, hpB.2, div_self hpos])
    (fun p hpC ↦ by
      simp only [C₂, Set.mem_ofPred_eq] at hpC
      simp [u, hpC])
    (fun p hp_not ↦ by
      rw [hunion, mem_twoBoundary_iff, not_or] at hp_not
      have ha : 0 < p.1 := Nat.pos_of_ne_zero hp_not.1
      have hb : 0 < p.2 := Nat.pos_of_ne_zero hp_not.2
      rw [integral_twoPlayerKernel_of_pos u ha hb]
      dsimp only [u]
      rw [Nat.cast_sub ha, Nat.cast_sub hb]
      have hsum : (p.1 : ℝ) + (p.2 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hsum]; ring)
    (A, B)
  rw [twoPlayerWinProb_def, ← heq]

/-- Probability that player 1 wins the whole pot in the 3-player game until one player survives
from initial capitals `(A, B, C)`. -/
def threePlayerWholeWinProb (A B C : ℕ) : ℝ :=
  (kPlayerKernel 3).hitBeforeProb {s | 0 < s 0 ∧ s 1 = 0 ∧ s 2 = 0} {s | s 0 = 0} ![A, B, C]

/-- Definitional unfolding of `threePlayerWholeWinProb`. -/
theorem threePlayerWholeWinProb_def (A B C : ℕ) :
    threePlayerWholeWinProb A B C =
      (kPlayerKernel 3).hitBeforeProb {s | 0 < s 0 ∧ s 1 = 0 ∧ s 2 = 0} {s | s 0 = 0}
        ![A, B, C] := (rfl)

/-- **Three-player whole-pot winning probability**: for all `A, B, C : ℕ`, player 1 wins the
entire pot with probability `A / (A + B + C)` (equal to `0` when `A = B = C = 0`). -/
theorem threePlayerWholeWinProb_eq (A B C : ℕ) :
    threePlayerWholeWinProb A B C = (A : ℝ) / ((A : ℝ) + B + C) := by
  let B₃ : Set (Fin 3 → ℕ) := {s | 0 < s 0 ∧ s 1 = 0 ∧ s 2 = 0}
  let C₃ : Set (Fin 3 → ℕ) := {s | s 0 = 0}
  let u : (Fin 3 → ℕ) → ℝ := fun s ↦ (s 0 : ℝ) / ((s 0 : ℝ) + s 1 + s 2)
  have hB₃ : MeasurableSet B₃ := MeasurableSet.of_discrete
  have hC₃ : MeasurableSet C₃ := MeasurableSet.of_discrete
  have hBC : Disjoint B₃ C₃ := Set.disjoint_left.mpr fun s hsB hsC ↦ hsB.1.ne' hsC
  have hsub : kOneSurvivor 3 ⊆ B₃ ∪ C₃ := fun s hs ↦ by
    rw [mem_kOneSurvivor_iff] at hs
    by_cases hs0 : s 0 = 0
    · exact Or.inr hs0
    · refine Or.inl ⟨Nat.pos_of_ne_zero hs0, ?_, ?_⟩ <;>
      · by_contra hnz
        have hlt : 1 < (Finset.univ.filter fun i : Fin 3 ↦ 0 < s i).card :=
          Finset.one_lt_card.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.pos_of_ne_zero hs0⟩, _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.pos_of_ne_zero hnz⟩, by decide⟩
        omega
  have hhit : ∀ s : Fin 3 → ℕ, markovChainLaw (Measure.dirac s) (kPlayerKernel 3)
      {ω | hittingAfter (fun k w ↦ w k) (B₃ ∪ C₃) 0 ω ≠ ⊤} = 1 := fun s ↦ by
    rw [← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top (hB₃.union hC₃) 0)]
    refine ae_iff.mp ?_
    filter_upwards [kPlayer_ae_ruinTime_ne_top 3 s] with ω hω
    rw [ruinTime_def] at hω
    exact ((hittingAfter_anti (fun k w ↦ w k) 0 hsub ω).trans_lt (lt_top_iff_ne_top.mpr hω)).ne
  have hu_bdd : ∃ M : ℝ, ∀ s : Fin 3 → ℕ, |u s| ≤ M := ⟨1, fun s ↦ by
    rw [abs_of_nonneg (by dsimp only [u]; positivity)]
    rcases eq_or_ne (s 0 + s 1 + s 2) 0 with h0 | hne
    · have hs0 : s 0 = 0 := by omega
      simp [u, hs0]
    · have hpos : (0 : ℝ) < (s 0 : ℝ) + s 1 + s 2 := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hle_num : (s 0 : ℝ) ≤ (s 0 : ℝ) + s 1 + s 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) (s 1), Nat.cast_nonneg (α := ℝ) (s 2)]
      exact div_le_one_of_le₀ hle_num hpos.le⟩
  have heq := (kPlayerKernel 3).eq_hitBeforeProb_of_bounded hB₃ hC₃ hBC hhit
    (measurable_of_countable u) hu_bdd
    (fun s hsB ↦ by
      simp only [B₃, Set.mem_ofPred_eq] at hsB
      have hpos : (s 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsB.1.ne'
      simp [u, hsB.2.1, hsB.2.2, div_self hpos])
    (fun s hsC ↦ by
      simp only [C₃, Set.mem_ofPred_eq] at hsC
      simp [u, hsC])
    (fun s hs_not ↦ by
      have hs_not1 : s ∉ kOneSurvivor 3 := fun hs ↦ hs_not (hsub hs)
      rw [integral_kPlayerKernel_of_notMem u hs_not1]
      have hdenom : ∀ p ∈ kActivePairs 3 s,
          (kTransfer s p.1 p.2 0 : ℝ) + kTransfer s p.1 p.2 1 + kTransfer s p.1 p.2 2 =
            (s 0 : ℝ) + s 1 + s 2 := fun p hp ↦ by
        have hp' := mem_kActivePairs_iff.mp hp
        have hsum := sum_kTransfer_eq s hp'.1 hp'.2.1
        simp only [Fin.sum_univ_three] at hsum
        exact_mod_cast hsum
      have hnum_pair : ∀ p ∈ kActivePairs 3 s,
          (kTransfer s p.1 p.2 0 : ℝ) + (kTransfer s p.2 p.1 0 : ℝ) = 2 * (s 0 : ℝ) := fun p hp ↦ by
        have hp' := mem_kActivePairs_iff.mp hp
        by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0
        · exact absurd (hp1.trans hp2.symm) hp'.1
        · have hs0 : 0 < s 0 := hp1 ▸ hp'.2.1
          rw [hp1, kTransfer_apply_left s (hp1 ▸ hp'.1), kTransfer_apply_right,
            Nat.cast_sub hs0, Nat.cast_add, Nat.cast_one]
          ring
        · have hs0 : 0 < s 0 := hp2 ▸ hp'.2.2
          rw [hp2, kTransfer_apply_right, kTransfer_apply_left s (hp2 ▸ hp'.1.symm),
            Nat.cast_sub hs0, Nat.cast_add, Nat.cast_one]
          ring
        · rw [kTransfer_apply_of_ne s (Ne.symm hp1) (Ne.symm hp2),
            kTransfer_apply_of_ne s (Ne.symm hp2) (Ne.symm hp1)]
          ring
      have hswap : ∑ p ∈ kActivePairs 3 s, (kTransfer s p.2 p.1 0 : ℝ) =
          ∑ p ∈ kActivePairs 3 s, (kTransfer s p.1 p.2 0 : ℝ) :=
        Finset.sum_bij (fun p _ ↦ p.swap)
          (fun p hp ↦ by
            simp only [mem_kActivePairs_iff, Prod.fst_swap, Prod.snd_swap] at hp ⊢
            exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩)
          (fun a₁ _ a₂ _ h ↦ Prod.swap_inj.mp h)
          (fun p hp ↦ ⟨p.swap, by
            simp only [mem_kActivePairs_iff, Prod.fst_swap, Prod.snd_swap] at hp ⊢
            exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩, Prod.swap_swap p⟩)
          (fun _ _ ↦ rfl)
      have hsum_num : ∑ p ∈ kActivePairs 3 s, (kTransfer s p.1 p.2 0 : ℝ) =
          ((kActivePairs 3 s).card : ℝ) * (s 0 : ℝ) := by
        have h2 : 2 * ∑ p ∈ kActivePairs 3 s, (kTransfer s p.1 p.2 0 : ℝ) =
            2 * (((kActivePairs 3 s).card : ℝ) * (s 0 : ℝ)) := by
          calc 2 * ∑ p ∈ kActivePairs 3 s, (kTransfer s p.1 p.2 0 : ℝ)
              = (∑ p ∈ kActivePairs 3 s, (kTransfer s p.1 p.2 0 : ℝ)) +
                  (∑ p ∈ kActivePairs 3 s, (kTransfer s p.2 p.1 0 : ℝ)) := by rw [hswap]; ring
            _ = ∑ p ∈ kActivePairs 3 s,
                  ((kTransfer s p.1 p.2 0 : ℝ) + (kTransfer s p.2 p.1 0 : ℝ)) :=
                Finset.sum_add_distrib.symm
            _ = ∑ _p ∈ kActivePairs 3 s, 2 * (s 0 : ℝ) := Finset.sum_congr rfl hnum_pair
            _ = 2 * (((kActivePairs 3 s).card : ℝ) * (s 0 : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        linarith
      have hsum_u : ∑ p ∈ kActivePairs 3 s, u (kTransfer s p.1 p.2) =
          ((kActivePairs 3 s).card : ℝ) * u s := by
        dsimp only [u]
        calc ∑ p ∈ kActivePairs 3 s,
              (kTransfer s p.1 p.2 0 : ℝ) /
                ((kTransfer s p.1 p.2 0 : ℝ) + kTransfer s p.1 p.2 1 + kTransfer s p.1 p.2 2)
            = ∑ p ∈ kActivePairs 3 s,
                (kTransfer s p.1 p.2 0 : ℝ) / ((s 0 : ℝ) + s 1 + s 2) := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [hdenom p hp]
          _ = (∑ p ∈ kActivePairs 3 s, (kTransfer s p.1 p.2 0 : ℝ)) /
                ((s 0 : ℝ) + s 1 + s 2) := (Finset.sum_div _ _ _).symm
          _ = ((kActivePairs 3 s).card : ℝ) * ((s 0 : ℝ) / ((s 0 : ℝ) + s 1 + s 2)) := by
              rw [hsum_num, mul_div_assoc]
      have hcard_ne : ((kActivePairs 3 s).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (kActivePairs_nonempty_of_notMem hs_not1).card_ne_zero
      rw [hsum_u, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul])
    ![A, B, C]
  rw [threePlayerWholeWinProb_def, ← heq]
  simp [u]

/-- Whole-pot winning probability for player 1 from initial capitals `(1, 1, N)` is
`1 / (N + 2)`. -/
theorem threePlayerWholeWinProb_one_one (N : ℕ) :
    threePlayerWholeWinProb 1 1 N = 1 / ((N : ℝ) + 2) := by
  rw [threePlayerWholeWinProb_eq]
  norm_num only
  ring

end WinningProbabilities

/-! ### Diaconis–Ethier `O(1/N^3)` bound for player 3 going broke first -/

section EscapeBound

/-- Probability that player 3 goes broke strictly before either player 1 or player 2 goes broke
in `threePlayerKernel` from initial capitals `(A, B, C)`. -/
def threePlayerThirdFirstRuinProb (A B C : ℕ) : ℝ :=
  threePlayerKernel.hitBeforeProb {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.2 = 0}
    {p | p.1 = 0 ∨ p.2.1 = 0} (A, B, C)

/-- Definitional unfolding of `threePlayerThirdFirstRuinProb`. -/
theorem threePlayerThirdFirstRuinProb_def (A B C : ℕ) :
    threePlayerThirdFirstRuinProb A B C =
      threePlayerKernel.hitBeforeProb {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.2 = 0}
        {p | p.1 = 0 ∨ p.2.1 = 0} (A, B, C) := (rfl)

private def dePhi1 (a c : ℕ) : ℝ := 1 - (c : ℝ) ^ 2 / ((a : ℝ) + c) ^ 2

private def dePhi (a b c : ℕ) : ℝ := min (dePhi1 a c) (dePhi1 b c)

private def deHarm (M a b : ℕ) : ℝ :=
  48 * (a : ℝ) * (b : ℝ) * ((a : ℝ) + b) / (M : ℝ) ^ 3

private def deBarrier (M a b c : ℕ) : ℝ :=
  if (M + 1) / 2 ≤ a + b then dePhi a b c else min (dePhi a b c) (deHarm M a b)

private def deBarrierENN (M : ℕ) (p : ℕ × ℕ × ℕ) : ℝ≥0∞ :=
  if p.1 + p.2.1 + p.2.2 = M then ENNReal.ofReal (deBarrier M p.1 p.2.1 p.2.2) else 1

private lemma dePhi1_nonneg (a c : ℕ) : 0 ≤ dePhi1 a c := by
  dsimp only [dePhi1]
  rcases eq_or_ne (a + c) 0 with h0 | hne
  · have hc : c = 0 := by omega
    simp [hc]
  · have hpos : (0 : ℝ) < (a : ℝ) + c := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hsq : (c : ℝ) ^ 2 ≤ ((a : ℝ) + c) ^ 2 := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) a]
    linarith [div_le_one_of_le₀ hsq (sq_nonneg _)]

private lemma dePhi_nonneg (a b c : ℕ) : 0 ≤ dePhi a b c :=
  le_min (dePhi1_nonneg a c) (dePhi1_nonneg b c)

private lemma deBarrier_nonneg (M a b c : ℕ) : 0 ≤ deBarrier M a b c := by
  dsimp only [deBarrier]; split_ifs
  · exact dePhi_nonneg a b c
  · exact le_min (dePhi_nonneg a b c) (by dsimp only [deHarm]; positivity)

private lemma dePhi1_superharmonic {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    (1 / 6 : ℝ) * (dePhi1 (a + 1) c + dePhi1 (a - 1) c +
      dePhi1 (a + 1) (c - 1) + dePhi1 (a - 1) (c + 1) +
      dePhi1 a (c - 1) + dePhi1 a (c + 1)) ≤ dePhi1 a c := by
  set x : ℝ := (a : ℝ) + c
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hx2 : 2 ≤ x := by dsimp only [x]; linarith
  have hx0 : x ≠ 0 := by linarith
  have hxm : x - 1 ≠ 0 := by linarith
  have hxp : x + 1 ≠ 0 := by linarith
  have hden : 0 < x ^ 2 * (x - 1) ^ 2 * (x + 1) ^ 2 := by positivity
  have hid : (6 * dePhi1 a c - (dePhi1 (a + 1) c + dePhi1 (a - 1) c +
      dePhi1 (a + 1) (c - 1) + dePhi1 (a - 1) (c + 1) +
      dePhi1 a (c - 1) + dePhi1 a (c + 1))) * (x ^ 2 * (x - 1) ^ 2 * (x + 1) ^ 2) =
      2 * x ^ 2 * (2 * (a : ℝ) ^ 2 - 1) + 4 * (c : ℝ) ^ 2 * (2 * x ^ 2 - 1) + 2 := by
    dsimp only [dePhi1]
    rw [Nat.cast_sub ha, Nat.cast_sub hc]
    push_cast
    have ha_eq : (a : ℝ) = x - c := by dsimp only [x]; ring
    rw [show (a : ℝ) + 1 + c = x + 1 by dsimp only [x]; ring,
      show (a : ℝ) - 1 + c = x - 1 by dsimp only [x]; ring,
      show (a : ℝ) + 1 + ((c : ℝ) - 1) = x by dsimp only [x]; ring,
      show (a : ℝ) - 1 + ((c : ℝ) + 1) = x by dsimp only [x]; ring,
      show (a : ℝ) + ((c : ℝ) - 1) = x - 1 by dsimp only [x]; ring,
      show (a : ℝ) + ((c : ℝ) + 1) = x + 1 by dsimp only [x]; ring,
      show (a : ℝ) + c = x from rfl]
    field_simp [hx0, hxm, hxp]
    rw [ha_eq]
    ring
  have hrhs : 0 ≤ 2 * x ^ 2 * (2 * (a : ℝ) ^ 2 - 1) + 4 * (c : ℝ) ^ 2 * (2 * x ^ 2 - 1) + 2 := by
    have h1 : 0 ≤ 2 * (a : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ 2 * x ^ 2 - 1 := by nlinarith
    positivity
  have hdiff : 0 ≤ 6 * dePhi1 a c - (dePhi1 (a + 1) c + dePhi1 (a - 1) c +
      dePhi1 (a + 1) (c - 1) + dePhi1 (a - 1) (c + 1) +
      dePhi1 a (c - 1) + dePhi1 a (c + 1)) := nonneg_of_mul_nonneg_left (hid ▸ hrhs) hden
  linarith

private lemma dePhi_superharmonic {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (1 / 6 : ℝ) * (dePhi (a + 1) (b - 1) c + dePhi (a - 1) (b + 1) c +
      dePhi (a + 1) b (c - 1) + dePhi (a - 1) b (c + 1) +
      dePhi a (b + 1) (c - 1) + dePhi a (b - 1) (c + 1)) ≤ dePhi a b c := by
  have h1 : (1 / 6 : ℝ) * (dePhi (a + 1) (b - 1) c + dePhi (a - 1) (b + 1) c +
      dePhi (a + 1) b (c - 1) + dePhi (a - 1) b (c + 1) +
      dePhi a (b + 1) (c - 1) + dePhi a (b - 1) (c + 1)) ≤ dePhi1 a c := by
    have hm : dePhi (a + 1) (b - 1) c + dePhi (a - 1) (b + 1) c +
        dePhi (a + 1) b (c - 1) + dePhi (a - 1) b (c + 1) +
        dePhi a (b + 1) (c - 1) + dePhi a (b - 1) (c + 1) ≤
        dePhi1 (a + 1) c + dePhi1 (a - 1) c + dePhi1 (a + 1) (c - 1) +
        dePhi1 (a - 1) (c + 1) + dePhi1 a (c - 1) + dePhi1 a (c + 1) := by
      dsimp only [dePhi]
      linarith [min_le_left (dePhi1 (a + 1) c) (dePhi1 (b - 1) c),
        min_le_left (dePhi1 (a - 1) c) (dePhi1 (b + 1) c),
        min_le_left (dePhi1 (a + 1) (c - 1)) (dePhi1 b (c - 1)),
        min_le_left (dePhi1 (a - 1) (c + 1)) (dePhi1 b (c + 1)),
        min_le_left (dePhi1 a (c - 1)) (dePhi1 (b + 1) (c - 1)),
        min_le_left (dePhi1 a (c + 1)) (dePhi1 (b - 1) (c + 1))]
    exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans (dePhi1_superharmonic ha hc)
  have h2 : (1 / 6 : ℝ) * (dePhi (a + 1) (b - 1) c + dePhi (a - 1) (b + 1) c +
      dePhi (a + 1) b (c - 1) + dePhi (a - 1) b (c + 1) +
      dePhi a (b + 1) (c - 1) + dePhi a (b - 1) (c + 1)) ≤ dePhi1 b c := by
    have hm : dePhi (a + 1) (b - 1) c + dePhi (a - 1) (b + 1) c +
        dePhi (a + 1) b (c - 1) + dePhi (a - 1) b (c + 1) +
        dePhi a (b + 1) (c - 1) + dePhi a (b - 1) (c + 1) ≤
        dePhi1 (b + 1) c + dePhi1 (b - 1) c + dePhi1 (b + 1) (c - 1) +
        dePhi1 (b - 1) (c + 1) + dePhi1 b (c - 1) + dePhi1 b (c + 1) := by
      dsimp only [dePhi]
      linarith [min_le_right (dePhi1 (a + 1) c) (dePhi1 (b - 1) c),
        min_le_right (dePhi1 (a - 1) c) (dePhi1 (b + 1) c),
        min_le_right (dePhi1 (a + 1) (c - 1)) (dePhi1 b (c - 1)),
        min_le_right (dePhi1 (a - 1) (c + 1)) (dePhi1 b (c + 1)),
        min_le_right (dePhi1 a (c - 1)) (dePhi1 (b + 1) (c - 1)),
        min_le_right (dePhi1 a (c + 1)) (dePhi1 (b - 1) (c + 1))]
    exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans (dePhi1_superharmonic hb hc)
  exact le_min h1 h2

private lemma deHarm_harmonic (M : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 6 : ℝ) * (deHarm M (a + 1) (b - 1) + deHarm M (a - 1) (b + 1) +
      deHarm M (a + 1) b + deHarm M (a - 1) b +
      deHarm M a (b + 1) + deHarm M a (b - 1)) = deHarm M a b := by
  dsimp only [deHarm]
  rw [Nat.cast_sub ha, Nat.cast_sub hb]
  push_cast
  ring

private lemma dePhi_le_deHarm_of_le {M a b c : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hsum : a + b + c = M) (hseam : a + b = (M + 1) / 2) :
    dePhi a b c ≤ deHarm M a b := by
  have hM_le : M ≤ 2 * (a + b) := by omega
  have hac_pos : (0 : ℝ) < (a : ℝ) + c := by
    have : 0 < a := ha
    positivity
  have hab_pos : (0 : ℝ) < (a : ℝ) + b := by
    have : 0 < a := ha
    positivity
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hnum : (a : ℝ) + 2 * c ≤ 6 * (b : ℝ) := by
    exact_mod_cast (by omega : a + 2 * c ≤ 6 * b)
  have hden : ((a : ℝ) + b) ^ 2 ≤ ((a : ℝ) + c) ^ 2 := by
    have hle : a + b ≤ a + c := by omega
    have hle_real : (a : ℝ) + b ≤ (a : ℝ) + c := by exact_mod_cast hle
    gcongr
  have hM_real : (M : ℝ) ≤ 2 * ((a : ℝ) + b) := by exact_mod_cast hM_le
  calc dePhi a b c ≤ dePhi1 a c := min_le_left _ _
    _ = (a : ℝ) * ((a : ℝ) + 2 * c) / ((a : ℝ) + c) ^ 2 := by
        dsimp only [dePhi1]; field_simp [hac_pos.ne']; ring
    _ ≤ (a : ℝ) * (6 * (b : ℝ)) / ((a : ℝ) + b) ^ 2 := by
        gcongr
    _ = 48 * (a : ℝ) * (b : ℝ) * ((a : ℝ) + b) / (2 * ((a : ℝ) + b)) ^ 3 := by
        field_simp [hab_pos.ne']; ring
    _ ≤ 48 * (a : ℝ) * (b : ℝ) * ((a : ℝ) + b) / (M : ℝ) ^ 3 := by
        gcongr

private lemma dePhi_le_deHarm_on_seam {M a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b + c = M) (hseam : a + b = (M + 1) / 2) :
    dePhi a b c ≤ deHarm M a b := by
  rcases le_or_gt a b with hab | hba
  · exact dePhi_le_deHarm_of_le ha hab hsum hseam
  · have hswap1 : dePhi a b c = dePhi b a c := min_comm _ _
    have hswap2 : deHarm M a b = deHarm M b a := by dsimp only [deHarm]; ring
    rw [hswap1, hswap2]
    exact dePhi_le_deHarm_of_le hb hba.le (by omega) (by omega)

private lemma deBarrier_le_dePhi (M a b c : ℕ) : deBarrier M a b c ≤ dePhi a b c := by
  dsimp only [deBarrier]; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma deBarrier_le_deHarm_of_step {M a b a' b' c' : ℕ}
    (ha' : 0 < a') (hb' : 0 < b') (hsum : a' + b' + c' = M)
    (hlt : a + b < (M + 1) / 2) (hstep : a' + b' ≤ a + b + 1) :
    deBarrier M a' b' c' ≤ deHarm M a' b' := by
  dsimp only [deBarrier]; split_ifs with hcond
  · exact dePhi_le_deHarm_on_seam ha' hb' hsum (by omega)
  · exact min_le_right _ _

private lemma deBarrier_superharmonic {M a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = M) :
    (1 / 6 : ℝ) * (deBarrier M (a + 1) (b - 1) c + deBarrier M (a - 1) (b + 1) c +
      deBarrier M (a + 1) b (c - 1) + deBarrier M (a - 1) b (c + 1) +
      deBarrier M a (b + 1) (c - 1) + deBarrier M a (b - 1) (c + 1)) ≤
      deBarrier M a b c := by
  have hphi : (1 / 6 : ℝ) * (deBarrier M (a + 1) (b - 1) c + deBarrier M (a - 1) (b + 1) c +
      deBarrier M (a + 1) b (c - 1) + deBarrier M (a - 1) b (c + 1) +
      deBarrier M a (b + 1) (c - 1) + deBarrier M a (b - 1) (c + 1)) ≤ dePhi a b c := by
    have hm : deBarrier M (a + 1) (b - 1) c + deBarrier M (a - 1) (b + 1) c +
        deBarrier M (a + 1) b (c - 1) + deBarrier M (a - 1) b (c + 1) +
        deBarrier M a (b + 1) (c - 1) + deBarrier M a (b - 1) (c + 1) ≤
        dePhi (a + 1) (b - 1) c + dePhi (a - 1) (b + 1) c +
        dePhi (a + 1) b (c - 1) + dePhi (a - 1) b (c + 1) +
        dePhi a (b + 1) (c - 1) + dePhi a (b - 1) (c + 1) := by
      linarith [deBarrier_le_dePhi M (a + 1) (b - 1) c, deBarrier_le_dePhi M (a - 1) (b + 1) c,
        deBarrier_le_dePhi M (a + 1) b (c - 1), deBarrier_le_dePhi M (a - 1) b (c + 1),
        deBarrier_le_dePhi M a (b + 1) (c - 1), deBarrier_le_dePhi M a (b - 1) (c + 1)]
    exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans (dePhi_superharmonic ha hb hc)
  by_cases hcond : (M + 1) / 2 ≤ a + b
  · simp only [deBarrier, hcond, ↓reduceIte]; exact hphi
  · have hlt : a + b < (M + 1) / 2 := Nat.lt_of_not_le hcond
    have hharm : (1 / 6 : ℝ) * (deBarrier M (a + 1) (b - 1) c + deBarrier M (a - 1) (b + 1) c +
        deBarrier M (a + 1) b (c - 1) + deBarrier M (a - 1) b (c + 1) +
        deBarrier M a (b + 1) (c - 1) + deBarrier M a (b - 1) (c + 1)) ≤ deHarm M a b := by
      have h3 := deBarrier_le_deHarm_of_step (M := M) (a := a) (b := b)
        (a' := a + 1) (b' := b) (c' := c - 1) (by omega) hb (by omega) hlt (by omega)
      have h5 := deBarrier_le_deHarm_of_step (M := M) (a := a) (b := b)
        (a' := a) (b' := b + 1) (c' := c - 1) ha (by omega) (by omega) hlt (by omega)
      have h1 : deBarrier M (a + 1) (b - 1) c ≤ deHarm M (a + 1) (b - 1) := by
        have hlt1 : ¬(M + 1) / 2 ≤ a + 1 + (b - 1) := by omega
        simp only [deBarrier, hlt1, ↓reduceIte]; exact min_le_right _ _
      have h2 : deBarrier M (a - 1) (b + 1) c ≤ deHarm M (a - 1) (b + 1) := by
        have hlt2 : ¬(M + 1) / 2 ≤ a - 1 + (b + 1) := by omega
        simp only [deBarrier, hlt2, ↓reduceIte]; exact min_le_right _ _
      have h4 : deBarrier M (a - 1) b (c + 1) ≤ deHarm M (a - 1) b := by
        have hlt4 : ¬(M + 1) / 2 ≤ a - 1 + b := by omega
        simp only [deBarrier, hlt4, ↓reduceIte]; exact min_le_right _ _
      have h6 : deBarrier M a (b - 1) (c + 1) ≤ deHarm M a (b - 1) := by
        have hlt6 : ¬(M + 1) / 2 ≤ a + (b - 1) := by omega
        simp only [deBarrier, hlt6, ↓reduceIte]; exact min_le_right _ _
      have hm : deBarrier M (a + 1) (b - 1) c + deBarrier M (a - 1) (b + 1) c +
          deBarrier M (a + 1) b (c - 1) + deBarrier M (a - 1) b (c + 1) +
          deBarrier M a (b + 1) (c - 1) + deBarrier M a (b - 1) (c + 1) ≤
          deHarm M (a + 1) (b - 1) + deHarm M (a - 1) (b + 1) +
          deHarm M (a + 1) b + deHarm M (a - 1) b +
          deHarm M a (b + 1) + deHarm M a (b - 1) := by linarith
      exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans_eq (deHarm_harmonic M ha hb)
    simp only [deBarrier, hcond, ↓reduceIte]; exact le_min hphi hharm

private lemma lintegral_add6_dirac {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞}
    (hf : Measurable f) (x₁ x₂ x₃ x₄ x₅ x₆ : α) :
    ∫⁻ y, f y ∂(Measure.dirac x₁ + Measure.dirac x₂ + Measure.dirac x₃ +
        Measure.dirac x₄ + Measure.dirac x₅ + Measure.dirac x₆) =
      f x₁ + f x₂ + f x₃ + f x₄ + f x₅ + f x₆ := by
  simp only [lintegral_add_measure, lintegral_dirac' _ hf]

private lemma dePhi1_le_one (a c : ℕ) : dePhi1 a c ≤ 1 := by
  dsimp only [dePhi1]; linarith [div_nonneg (sq_nonneg (c : ℝ)) (sq_nonneg ((a : ℝ) + c))]

private lemma deBarrier_le_one (M a b c : ℕ) : deBarrier M a b c ≤ 1 :=
  (deBarrier_le_dePhi M a b c).trans ((min_le_left _ _).trans (dePhi1_le_one a c))

private lemma deBarrierENN_le_one (M : ℕ) (p : ℕ × ℕ × ℕ) : deBarrierENN M p ≤ 1 := by
  dsimp only [deBarrierENN]; split_ifs
  · exact ENNReal.ofReal_le_one.mpr (deBarrier_le_one M p.1 p.2.1 p.2.2)
  · exact le_rfl

private lemma ofReal_sum6_nonneg {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c +
      ENNReal.ofReal d + ENNReal.ofReal e + ENNReal.ofReal f =
      ENNReal.ofReal (a + b + c + d + e + f) := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by positivity) hc,
    ← ENNReal.ofReal_add (by positivity) hd, ← ENNReal.ofReal_add (by positivity) he,
    ← ENNReal.ofReal_add (by positivity) hf]

private lemma threePlayerThirdFirstRuinProb_le_deBarrier (N : ℕ) :
    threePlayerThirdFirstRuinProb 1 1 N ≤ deBarrier (N + 2) 1 1 N := by
  let B : Set (ℕ × ℕ × ℕ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.2 = 0}
  let C : Set (ℕ × ℕ × ℕ) := {p | p.1 = 0 ∨ p.2.1 = 0}
  let M : ℕ := N + 2
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hg_meas : Measurable (deBarrierENN M) := measurable_of_countable _
  have hbdry : ∀ p ∈ B \ C, 1 ≤ deBarrierENN M p := by
    intro p ⟨hpB, _⟩
    simp only [B, Set.mem_ofPred_eq] at hpB
    dsimp only [deBarrierENN]; split_ifs with hsum
    · have hseam : (M + 1) / 2 ≤ p.1 + p.2.1 := by omega
      simp only [deBarrier, hseam, ↓reduceIte, dePhi, dePhi1, hpB.2.2]
      norm_num
    · exact le_rfl
  have hstep : ∀ p ∉ B ∪ C, ∫⁻ y, deBarrierENN M y ∂threePlayerKernel p ≤ deBarrierENN M p := by
    intro ⟨a, b, c⟩ hp_not
    have ha : 0 < a := by
      by_contra ha0
      exact hp_not (Or.inr (Or.inl (Nat.eq_zero_of_not_pos ha0)))
    have hb : 0 < b := by
      by_contra hb0
      exact hp_not (Or.inr (Or.inr (Nat.eq_zero_of_not_pos hb0)))
    have hc : 0 < c := by
      by_contra hc0
      exact hp_not (Or.inl ⟨ha, hb, Nat.eq_zero_of_not_pos hc0⟩)
    rw [threePlayerKernel_apply_of_pos ha hb hc, lintegral_smul_measure,
      lintegral_add6_dirac hg_meas]
    by_cases hsum : a + b + c = M
    · have hs1 : (a + 1) + (b - 1) + c = M := by omega
      have hs2 : (a - 1) + (b + 1) + c = M := by omega
      have hs3 : (a + 1) + b + (c - 1) = M := by omega
      have hs4 : (a - 1) + b + (c + 1) = M := by omega
      have hs5 : a + (b + 1) + (c - 1) = M := by omega
      have hs6 : a + (b - 1) + (c + 1) = M := by omega
      simp only [deBarrierENN, hsum, hs1, hs2, hs3, hs4, hs5, hs6, ↓reduceIte]
      rw [ofReal_sum6_nonneg (deBarrier_nonneg _ _ _ _) (deBarrier_nonneg _ _ _ _)
          (deBarrier_nonneg _ _ _ _) (deBarrier_nonneg _ _ _ _)
          (deBarrier_nonneg _ _ _ _) (deBarrier_nonneg _ _ _ _),
        smul_eq_mul,
        show (6⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 6 : ℝ) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (deBarrier_superharmonic ha hb hc hsum)
    · have hsum_ne : deBarrierENN M (a, b, c) = 1 := by
        simp only [deBarrierENN, hsum, ↓reduceIte]
      rw [hsum_ne]
      calc (6⁻¹ : ℝ≥0∞) * (deBarrierENN M (a + 1, b - 1, c) + deBarrierENN M (a - 1, b + 1, c) +
            deBarrierENN M (a + 1, b, c - 1) + deBarrierENN M (a - 1, b, c + 1) +
            deBarrierENN M (a, b + 1, c - 1) + deBarrierENN M (a, b - 1, c + 1))
          ≤ (6⁻¹ : ℝ≥0∞) * (1 + 1 + 1 + 1 + 1 + 1) := by
            refine mul_le_mul_right (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
              (deBarrierENN_le_one M _) (deBarrierENN_le_one M _))
              (deBarrierENN_le_one M _)) (deBarrierENN_le_one M _))
              (deBarrierENN_le_one M _)) (deBarrierENN_le_one M _)) _
        _ = 1 := by
            rw [show (1 + 1 + 1 + 1 + 1 + 1 : ℝ≥0∞) = 6 by norm_num,
              ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]
  have hle := threePlayerKernel.ennrealHitBeforeProb_le_of_superharmonic hB hC hg_meas hbdry hstep
    (1, 1, N)
  have hsum_init : (1 : ℕ) + 1 + N = M := by omega
  have hval : deBarrierENN M (1, 1, N) = ENNReal.ofReal (deBarrier M 1 1 N) := by
    simp only [deBarrierENN, hsum_init, ↓reduceIte]
  rw [hval] at hle
  rw [threePlayerThirdFirstRuinProb_def, Kernel.hitBeforeProb_eq_toReal_ennrealHitBeforeProb]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (deBarrier_nonneg M 1 1 N))

/-- **Diaconis–Ethier explicit upper bound**: for all `N ≥ 1`, the probability that player 3 goes
broke first starting from `(1, 1, N)` is at most `96 / (N + 2) ^ 3`. -/
theorem threePlayerThirdFirstRuinProb_one_one_le {N : ℕ} (hN : 1 ≤ N) :
    threePlayerThirdFirstRuinProb 1 1 N ≤ 96 / ((N : ℝ) + 2) ^ 3 := by
  rcases lt_or_ge N 3 with hlt | hge
  · have hle1 : threePlayerThirdFirstRuinProb 1 1 N ≤ 1 :=
      threePlayerKernel.hitBeforeProb_le_one _ _ _
    have hcase : N = 1 ∨ N = 2 := by omega
    rcases hcase with rfl | rfl <;> linarith [show (1 : ℝ) ≤ 96 / (((1 : ℕ) : ℝ) + 2) ^ 3 by
      norm_num, show (1 : ℝ) ≤ 96 / (((2 : ℕ) : ℝ) + 2) ^ 3 by norm_num]
  · have hbar := threePlayerThirdFirstRuinProb_le_deBarrier N
    have hcond : ¬ (N + 2 + 1) / 2 ≤ 1 + 1 := by omega
    have hle_harm : deBarrier (N + 2) 1 1 N ≤ deHarm (N + 2) 1 1 := by
      simp only [deBarrier, hcond, ↓reduceIte]; exact min_le_right _ _
    have heq : deHarm (N + 2) 1 1 = 96 / ((N : ℝ) + 2) ^ 3 := by
      dsimp only [deHarm]; push_cast; ring
    exact hbar.trans (hle_harm.trans_eq heq)

/-- **Diaconis–Ethier inverse-cube bound**: for all `N ≥ 1`, the probability that player 3 goes
broke first starting from `(1, 1, N)` is at most `144 / N ^ 3`. -/
theorem threePlayerThirdFirstRuinProb_one_one_le_cube {N : ℕ} (hN : 1 ≤ N) :
    threePlayerThirdFirstRuinProb 1 1 N ≤ 144 / (N : ℝ) ^ 3 := by
  have h1 := threePlayerThirdFirstRuinProb_one_one_le hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 96 / ((N : ℝ) + 2) ^ 3 ≤ 96 / (N : ℝ) ^ 3 := by gcongr; linarith
  have h3 : 96 / (N : ℝ) ^ 3 ≤ 144 / (N : ℝ) ^ 3 := by gcongr; norm_num
  exact h1.trans (h2.trans h3)

/-- **Diaconis–Ethier asymptotic bound**: starting from `(1, 1, N)`, the probability that player 3
goes broke first is `O(1 / N ^ 3)` as `N → ∞`. -/
theorem threePlayerThirdFirstRuinProb_isBigO :
    (fun N : ℕ ↦ threePlayerThirdFirstRuinProb 1 1 N) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ)⁻¹ ^ 3) := by
  refine IsBigO.of_bound 144 (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [threePlayerThirdFirstRuinProb_def,
    Real.norm_of_nonneg (threePlayerKernel.hitBeforeProb_nonneg _ _ _),
    Real.norm_of_nonneg (by positivity)]
  rw [← threePlayerThirdFirstRuinProb_def]
  exact (threePlayerThirdFirstRuinProb_one_one_le_cube hN).trans_eq
    (by rw [div_eq_mul_inv, inv_pow])

end EscapeBound

end Papers.arxiv_2309_08762

end
