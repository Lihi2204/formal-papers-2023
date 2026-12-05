module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingtian Liu, Élie Awwad, Yves Jaouën,
   "Multi-dimensional Energy Limitation in Sphere Shaping for Nonlinear Interference Noise
   Mitigation", arXiv:2311.17726 (v1), https://arxiv.org/abs/2311.17726v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SphereShaping.Basic
public import PaperLib.InformationTheory.Coding.SphereShaping.Dispersion
public import PaperLib.InformationTheory.Coding.SphereShaping.Trellis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Band-Limited Enumerative Sphere Shaping (4D-BL-ESS)

Formalizes the theoretical formulation, trellis enumeration, dyadic distribution matching,
shaping rate loss bounds, 4D slot-energy sandwiching, Energy Dispersion Index (EDI) suppression,
and linear-vs-nonlinear regime comparison of four-dimensional band-limited enumerative sphere
shaping (4D-BL-ESS) from Jingtian Liu, Élie Awwad, and Yves Jaouën, *Multi-dimensional Energy
Limitation in Sphere Shaping for Nonlinear Interference Noise Mitigation* (`arXiv:2311.17726v1`,
Section II, Eq. (1), and Table I), proved under standard Lean axioms.

## Main declarations

* **Accumulated 4D energy, Eq. (1) trellis predicate, and 4D-BL-ESS codebook**:
  `Papers.arxiv_2311_17726.accum4DEnergy`, `Papers.arxiv_2311_17726.accum4DEnergy_def`,
  `Papers.arxiv_2311_17726.accum4DEnergy_zero`, `Papers.arxiv_2311_17726.accum4DEnergy_self`,
  `Papers.arxiv_2311_17726.accum4DEnergy_mono`, `Papers.arxiv_2311_17726.slot4DEnergy`,
  `Papers.arxiv_2311_17726.slot4DEnergy_def`,
  `Papers.arxiv_2311_17726.slot4DEnergy_add_accum4DEnergy`,
  `Papers.arxiv_2311_17726.fourDimBLPredicate`,
  `Papers.arxiv_2311_17726.fourDimBLPredicate_def`,
  `Papers.arxiv_2311_17726.fourDimBLPredicate_iff`,
  `Papers.arxiv_2311_17726.instDecidableRelFourDimBLPredicate`,
  `Papers.arxiv_2311_17726.fourDimBLCodebook`,
  `Papers.arxiv_2311_17726.fourDimBLCodebook_def`,
  `Papers.arxiv_2311_17726.mem_fourDimBLCodebook_iff`,
  `Papers.arxiv_2311_17726.oneBased_band_iff_eq_one`,
  `Papers.arxiv_2311_17726.fourDimBLPredicate_eq_oneBased`.
* **Backward trellis counting and dyadic distribution matching**:
  `Papers.arxiv_2311_17726.fourDimBLTrellisCount`,
  `Papers.arxiv_2311_17726.fourDimBLTrellisCount_def`,
  `Papers.arxiv_2311_17726.fourDimBLTrellisCount_self`,
  `Papers.arxiv_2311_17726.fourDimBLTrellisCount_eq_of_lt`,
  `Papers.arxiv_2311_17726.fourDimBLTrellisCount_zero_zero_eq_card`,
  `Papers.arxiv_2311_17726.fourDimBLRankEquiv`,
  `Papers.arxiv_2311_17726.fourDimBLRankEquiv_def`,
  `Papers.arxiv_2311_17726.fourDimBLRankEquiv_lt_iff`,
  `Papers.arxiv_2311_17726.fourDimBLDyadicEncoder`,
  `Papers.arxiv_2311_17726.fourDimBLDyadicEncoder_def`,
  `Papers.arxiv_2311_17726.fourDimBLRankEquiv_dyadicEncoder`,
  `Papers.arxiv_2311_17726.fourDimBLDyadicEncoder_lt_iff`,
  `Papers.arxiv_2311_17726.mem_range_fourDimBLDyadicEncoder_iff`.
* **ESS containment, cardinality, and rate-loss bounds**:
  `Papers.arxiv_2311_17726.fourDimBLCodebook_subset_essCodebook`,
  `Papers.arxiv_2311_17726.card_fourDimBLCodebook_le_essCodebook`,
  `Papers.arxiv_2311_17726.unshapedRateLoss_ess_le_fourDimBL`,
  `Papers.arxiv_2311_17726.fourDimBLCodebook_nonneg_finiteLengthRateLoss`,
  `Papers.arxiv_2311_17726.fourDimBLCodebook_mono_energy`,
  `Papers.arxiv_2311_17726.fourDimBLCodebook_mono_band`.
* **4D slot-energy sandwiching, EDI suppression, and regime trade-off**:
  `Papers.arxiv_2311_17726.slot4DEnergy_mem_Icc_of_mem_fourDimBL`,
  `Papers.arxiv_2311_17726.slot4DEnergy_mem_Icc_constSlope`,
  `Papers.arxiv_2311_17726.fourDimBL_window_oscillation_and_edi_le`,
  `Papers.arxiv_2311_17726.fourDimBL_linear_vs_nonlinear_regime`,
  `Papers.arxiv_2311_17726.fourDimBL_nonvacuity_witness`,
  `Papers.arxiv_2311_17726.fig1_trellis_count_and_text_bound_witness`.

## Source correspondence

* `ACP23.tex`, Section II (`\section{Principle}`):
  * Toy sequence comparison (`(3, 3, 3, 3, 1, 1, 1, 1)` vs. `(1, 3, 1, 3, 1, 3, 1, 3)`):
    `accum4DEnergy`, `slot4DEnergy`, and `fourDimBL_nonvacuity_witness`.
  * Fig. 1 (`4D-BL-ESS.pdf`, `64`-QAM, `N = 8`, `E_{\mathrm{max}} = 48`) and 1-based band
    constraint `4 + 28(i - 1) ≤ E_{4D,i} ≤ 20 + 28(i - 1)`:
    `oneBased_band_iff_eq_one`, `fourDimBLTrellisCount`, `fourDimBLRankEquiv`,
    `fourDimBLDyadicEncoder`, `fourDimBL_nonvacuity_witness`, and
    `fig1_trellis_count_and_text_bound_witness`.
  * General 4D-BL-ESS constraint Eq. (1),
    `A + i K_1 ≤ E_{4D,i} ≤ \mathrm{min}(B + i K_2, E_{\mathrm{max}})`:
    `fourDimBLPredicate`, `fourDimBLCodebook`, `mem_fourDimBLCodebook_iff`,
    `slot4DEnergy_mem_Icc_of_mem_fourDimBL`, `slot4DEnergy_mem_Icc_constSlope`, and
    `fourDimBL_window_oscillation_and_edi_le`.
  * Table I and Linear vs. Nonlinear 4D-BL-ESS regime comparison:
    `fourDimBLCodebook_subset_essCodebook`, `card_fourDimBLCodebook_le_essCodebook`,
    `unshapedRateLoss_ess_le_fourDimBL`, `fourDimBLCodebook_nonneg_finiteLengthRateLoss`, and
    `fourDimBL_linear_vs_nonlinear_regime`.

## Formalization Notes

* In `arXiv:2311.17726v1` (`ACP23.tex`, Section II, line 90), the
  text describing the running `64`-QAM trellis example (`N = 8`, `E_{\mathrm{max}} = 48`) writes
  the upper energy bound as `4 + 28(i - 1) ≤ E_{4D,i} ≤ 28 + 28(i - 1)` (`A = -24, B = 0,
  K_1 = K_2 = 28`). At `i = 1` (`n = 4`), that non-strict bound permits `E_{4D,1} = 28` (for
  example `(1, 1, 1, 5, 1, 1, 1, 1)`, which has `E_{4D,1} = 28` and `E_{4D,2} = 32 ∈ [32, 48]`)
  and yields `337` admissible sequences (`88` paths through `(n = 4, e = 28)`), whereas Fig. 1
  (`4D-BL-ESS.pdf`) prunes `(n = 4, e = 28)` as `0/28` and displays `T_0^0 = 249` paths, which
  corresponds to `4 + 28(i - 1) ≤ E_{4D,i} ≤ 20 + 28(i - 1)` (`A = -24, B = -8, K_1 = K_2 = 28`).
  Both counts and the separating codeword are verified in
  `fig1_trellis_count_and_text_bound_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2311_17726

open PaperLib.InformationTheory

/-! ### 1. Accumulated 4D Energy, Slot Energy, and Band-Limited Trellis Predicate -/

section Definitions

/-- Accumulated 4D symbol energy `E_{4D,i}(w) = \sum_{r < 4i} w_r^2` after `i` four-dimensional
time slots along a sequence `w : Fin (4 * m) → ℕ`. -/
def accum4DEnergy {m : ℕ} (w : Fin (4 * m) → ℕ) (i : ℕ) : ℕ :=
  SphereShaping.finPartialEnergy w (4 * i)

/-- Definitional unfolding of `accum4DEnergy`. -/
theorem accum4DEnergy_def {m : ℕ} (w : Fin (4 * m) → ℕ) (i : ℕ) :
    accum4DEnergy w i = SphereShaping.finPartialEnergy w (4 * i) :=
  rfl

/-- At time slot `i = 0`, the accumulated 4D energy vanishes. -/
@[simp, grind =]
theorem accum4DEnergy_zero {m : ℕ} (w : Fin (4 * m) → ℕ) :
    accum4DEnergy w 0 = 0 := by
  simp [accum4DEnergy_def]

/-- At the terminal time slot `i = m`, `accum4DEnergy w m` equals the total sequence energy. -/
@[simp, grind =]
theorem accum4DEnergy_self {m : ℕ} (w : Fin (4 * m) → ℕ) :
    accum4DEnergy w m = ∑ k : Fin (4 * m), (w k) ^ 2 := by
  rw [accum4DEnergy_def, SphereShaping.finPartialEnergy_self]

/-- Accumulated 4D energy is monotone nondecreasing in the time-slot index `i`. -/
theorem accum4DEnergy_mono {m : ℕ} {w : Fin (4 * m) → ℕ} {i j : ℕ} (hij : i ≤ j) :
    accum4DEnergy w i ≤ accum4DEnergy w j := by
  rw [accum4DEnergy_def, accum4DEnergy_def]
  exact SphereShaping.finPartialEnergy_mono (Nat.mul_le_mul_left 4 hij)

/-- Energy of the `j`-th four-dimensional symbol slot (`j : Fin m`) of `w : Fin (4 * m) → ℕ`. -/
def slot4DEnergy {m : ℕ} (w : Fin (4 * m) → ℕ) (j : Fin m) : ℕ :=
  SphereShaping.finSlotEnergy w j

/-- Definitional unfolding of `slot4DEnergy`. -/
theorem slot4DEnergy_def {m : ℕ} (w : Fin (4 * m) → ℕ) (j : Fin m) :
    slot4DEnergy w j = SphereShaping.finSlotEnergy w j :=
  rfl

/-- Exact prefix-energy decomposition of a single 4D symbol slot:
`slot4DEnergy w j + accum4DEnergy w j = accum4DEnergy w (j + 1)`. -/
theorem slot4DEnergy_add_accum4DEnergy {m : ℕ} (w : Fin (4 * m) → ℕ) (j : Fin m) :
    slot4DEnergy w j + accum4DEnergy w j = accum4DEnergy w ((j : ℕ) + 1) := by
  rw [slot4DEnergy_def, accum4DEnergy_def, accum4DEnergy_def, Nat.mul_comm 4 (j : ℕ),
    Nat.mul_comm 4 ((j : ℕ) + 1)]
  exact SphereShaping.finSlotEnergy_add_finPartialEnergy w j

/-- Trellis state predicate for four-dimensional band-limited enumerative sphere shaping:
every trellis state `(n, e)` satisfies `e ≤ Emax`, and at every 4D symbol boundary `n = 4 * i`
(`1 ≤ i ≤ m`) the accumulated 4D energy satisfies
`A + i * K₁ ≤ e ≤ \mathrm{min}(B + i * K₂, Emax)`. -/
def fourDimBLPredicate (m Emax : ℕ) (A B K₁ K₂ : ℤ) (n e : ℕ) : Prop :=
  e ≤ Emax ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → n = 4 * i →
    A + (i : ℤ) * K₁ ≤ (e : ℤ) ∧ (e : ℤ) ≤ min (B + (i : ℤ) * K₂) (Emax : ℤ)

/-- Definitional unfolding of `fourDimBLPredicate`. -/
theorem fourDimBLPredicate_def (m Emax : ℕ) (A B K₁ K₂ : ℤ) (n e : ℕ) :
    fourDimBLPredicate m Emax A B K₁ K₂ n e =
      (e ≤ Emax ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → n = 4 * i →
        A + (i : ℤ) * K₁ ≤ (e : ℤ) ∧ (e : ℤ) ≤ min (B + (i : ℤ) * K₂) (Emax : ℤ)) :=
  rfl

/-- Logical characterization of `fourDimBLPredicate`. -/
@[simp, grind =]
theorem fourDimBLPredicate_iff (m Emax : ℕ) (A B K₁ K₂ : ℤ) (n e : ℕ) :
    fourDimBLPredicate m Emax A B K₁ K₂ n e ↔
      e ≤ Emax ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → n = 4 * i →
        A + (i : ℤ) * K₁ ≤ (e : ℤ) ∧ (e : ℤ) ≤ min (B + (i : ℤ) * K₂) (Emax : ℤ) :=
  Iff.rfl

/-- Computable decidability of `fourDimBLPredicate m Emax A B K₁ K₂`. -/
instance instDecidableRelFourDimBLPredicate (m Emax : ℕ) (A B K₁ K₂ : ℤ) :
    DecidableRel (fourDimBLPredicate m Emax A B K₁ K₂) := fun n e ↦
  decidable_of_iff
    (e ≤ Emax ∧ ∀ i : Fin (m + 1), 1 ≤ (i : ℕ) → n = 4 * (i : ℕ) →
      A + ((i : ℕ) : ℤ) * K₁ ≤ (e : ℤ) ∧
        (e : ℤ) ≤ min (B + ((i : ℕ) : ℤ) * K₂) (Emax : ℤ))
    ⟨fun ⟨he, hi⟩ ↦ ⟨he, fun i hi1 him hn ↦ hi ⟨i, Nat.lt_succ_of_le him⟩ hi1 hn⟩,
     fun ⟨he, hi⟩ ↦ ⟨he, fun i hi1 hn ↦ hi i hi1 (Nat.le_of_lt_succ i.isLt) hn⟩⟩

/-- Four-dimensional band-limited enumerative sphere shaping (4D-BL-ESS) codebook over the
`K`-ary odd-amplitude alphabet `{1, 3, ..., 2K - 1}` with `m` four-dimensional slots (block
length `4 * m`), global energy ceiling `Emax`, and linear band parameters `A, B, K₁, K₂`. -/
def fourDimBLCodebook (K m Emax : ℕ) (A B K₁ K₂ : ℤ) : Finset (Fin (4 * m) → ℕ) :=
  SphereShaping.energyShapedCodebook (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂)

/-- Definitional unfolding of `fourDimBLCodebook`. -/
theorem fourDimBLCodebook_def (K m Emax : ℕ) (A B K₁ K₂ : ℤ) :
    fourDimBLCodebook K m Emax A B K₁ K₂ =
      SphereShaping.energyShapedCodebook (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
        (fourDimBLPredicate m Emax A B K₁ K₂) :=
  rfl

/-- Backward dynamic-programming trellis path count `T_n^e` for 4D-BL-ESS from state `(n, e)`
to terminal stage `4 * m`. -/
def fourDimBLTrellisCount (K m Emax : ℕ) (A B K₁ K₂ : ℤ) (n e : ℕ) : ℕ :=
  SphereShaping.trellisCount (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂) n e

/-- Definitional unfolding of `fourDimBLTrellisCount`. -/
theorem fourDimBLTrellisCount_def (K m Emax : ℕ) (A B K₁ K₂ : ℤ) (n e : ℕ) :
    fourDimBLTrellisCount K m Emax A B K₁ K₂ n e =
      SphereShaping.trellisCount (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
        (fourDimBLPredicate m Emax A B K₁ K₂) n e :=
  rfl

/-- Terminal-stage evaluation of `fourDimBLTrellisCount`. -/
@[simp, grind =]
theorem fourDimBLTrellisCount_self (K m Emax : ℕ) (A B K₁ K₂ : ℤ) (e : ℕ) :
    fourDimBLTrellisCount K m Emax A B K₁ K₂ (4 * m) e =
      if fourDimBLPredicate m Emax A B K₁ K₂ (4 * m) e then 1 else 0 := by
  rw [fourDimBLTrellisCount_def, SphereShaping.trellisCount_self]

/-- Backward one-step dynamic-programming recursion for `fourDimBLTrellisCount` at `n < 4 * m`. -/
theorem fourDimBLTrellisCount_eq_of_lt (K m Emax : ℕ) (A B K₁ K₂ : ℤ)
    {n : ℕ} (hn : n < 4 * m) (e : ℕ) :
    fourDimBLTrellisCount K m Emax A B K₁ K₂ n e =
      if fourDimBLPredicate m Emax A B K₁ K₂ n e then
        ∑ a ∈ SphereShaping.oddAmplitudeAlphabet K,
          fourDimBLTrellisCount K m Emax A B K₁ K₂ (n + 1) (e + a ^ 2)
      else 0 := by
  rw [fourDimBLTrellisCount_def]
  exact SphereShaping.trellisCount_eq_of_lt
    (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂) hn e

end Definitions

/-! ### 2. Core Theoretical Properties, Trellis Enumeration, and Rate-Loss Bounds -/

section CoreProperties

/-- Exact membership characterization of the 4D-BL-ESS codebook `fourDimBLCodebook`:
a sequence `w : Fin (4 * m) → ℕ` belongs to `fourDimBLCodebook K m Emax A B K₁ K₂` iff all
coordinates lie in `oddAmplitudeAlphabet K`, its total energy is at most `Emax`, and at every
4D slot boundary `1 ≤ i ≤ m` its accumulated 4D energy `accum4DEnergy w i` satisfies
`A + i * K₁ ≤ accum4DEnergy w i ≤ \mathrm{min}(B + i * K₂, Emax)`. -/
@[simp, grind =]
theorem mem_fourDimBLCodebook_iff {K m Emax : ℕ} {A B K₁ K₂ : ℤ} {w : Fin (4 * m) → ℕ} :
    w ∈ fourDimBLCodebook K m Emax A B K₁ K₂ ↔
      (∀ r, w r ∈ SphereShaping.oddAmplitudeAlphabet K) ∧
        accum4DEnergy w m ≤ Emax ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ m →
          A + (i : ℤ) * K₁ ≤ (accum4DEnergy w i : ℤ) ∧
            (accum4DEnergy w i : ℤ) ≤ min (B + (i : ℤ) * K₂) (Emax : ℤ) := by
  rw [fourDimBLCodebook_def, SphereShaping.mem_energyShapedCodebook_iff]
  simp only [fourDimBLPredicate_iff]
  constructor
  · rintro ⟨hwA, hP⟩
    refine ⟨hwA, ?_, fun i hi1 him ↦ ?_⟩
    · rw [accum4DEnergy_def]
      exact (hP (Fin.last (4 * m))).1
    · rw [accum4DEnergy_def]
      exact (hP ⟨4 * i, by omega⟩).2 i hi1 him rfl
  · rintro ⟨hwA, hEmax, hband⟩
    refine ⟨hwA, fun n ↦ ⟨?_, fun i hi1 him hn ↦ ?_⟩⟩
    · rw [accum4DEnergy_def] at hEmax
      exact (SphereShaping.finPartialEnergy_mono (Nat.le_of_lt_succ n.isLt)).trans hEmax
    · rw [hn, ← accum4DEnergy_def]
      exact hband i hi1 him

/-- Root trellis path count equals 4D-BL-ESS codebook cardinality:
`fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0 = (fourDimBLCodebook K m Emax A B K₁ K₂).card`. -/
theorem fourDimBLTrellisCount_zero_zero_eq_card (K m Emax : ℕ) (A B K₁ K₂ : ℤ) :
    fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0 =
      (fourDimBLCodebook K m Emax A B K₁ K₂).card := by
  rw [fourDimBLTrellisCount_def, fourDimBLCodebook_def]
  exact SphereShaping.trellisCount_zero_zero_eq_card
    (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂)

/-- Lexicographic enumerative rank equivalence between `fourDimBLCodebook K m Emax A B K₁ K₂`
and `Fin (fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0)`. -/
def fourDimBLRankEquiv (K m Emax : ℕ) (A B K₁ K₂ : ℤ) :
    fourDimBLCodebook K m Emax A B K₁ K₂ ≃
      Fin (fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0) :=
  SphereShaping.trellisRankEquiv (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂)

/-- Definitional unfolding of `fourDimBLRankEquiv`. -/
theorem fourDimBLRankEquiv_def (K m Emax : ℕ) (A B K₁ K₂ : ℤ) :
    fourDimBLRankEquiv K m Emax A B K₁ K₂ =
      SphereShaping.trellisRankEquiv (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
        (fourDimBLPredicate m Emax A B K₁ K₂) :=
  rfl

/-- `fourDimBLRankEquiv` strictly preserves lexicographic order on `List.ofFn`. -/
theorem fourDimBLRankEquiv_lt_iff (K m Emax : ℕ) (A B K₁ K₂ : ℤ)
    (u v : fourDimBLCodebook K m Emax A B K₁ K₂) :
    fourDimBLRankEquiv K m Emax A B K₁ K₂ u < fourDimBLRankEquiv K m Emax A B K₁ K₂ v ↔
      List.ofFn u.1 < List.ofFn v.1 :=
  SphereShaping.trellisRankEquiv_lt_iff (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂) u v

/-- Fixed-rate `k`-bit dyadic distribution matcher embedding `Fin (2 ^ k)` into
`fourDimBLCodebook K m Emax A B K₁ K₂` whenever
`2 ^ k ≤ fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0`. -/
def fourDimBLDyadicEncoder (K m Emax : ℕ) (A B K₁ K₂ : ℤ) {k : ℕ}
    (hk : 2 ^ k ≤ fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0) :
    Fin (2 ^ k) ↪ fourDimBLCodebook K m Emax A B K₁ K₂ :=
  SphereShaping.dyadicShapingEncoder (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂) hk

/-- Definitional unfolding of `fourDimBLDyadicEncoder`. -/
theorem fourDimBLDyadicEncoder_def (K m Emax : ℕ) (A B K₁ K₂ : ℤ) {k : ℕ}
    (hk : 2 ^ k ≤ fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0)
    (r : Fin (2 ^ k)) :
    fourDimBLDyadicEncoder K m Emax A B K₁ K₂ hk r =
      (fourDimBLRankEquiv K m Emax A B K₁ K₂).symm (Fin.castLE hk r) :=
  SphereShaping.dyadicShapingEncoder_def (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂) hk r

/-- Applying `fourDimBLRankEquiv` to the output of `fourDimBLDyadicEncoder` recovers `r`. -/
@[grind =]
theorem fourDimBLRankEquiv_dyadicEncoder (K m Emax : ℕ) (A B K₁ K₂ : ℤ) {k : ℕ}
    (hk : 2 ^ k ≤ fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0)
    (r : Fin (2 ^ k)) :
    (fourDimBLRankEquiv K m Emax A B K₁ K₂
      (fourDimBLDyadicEncoder K m Emax A B K₁ K₂ hk r) : ℕ) = r :=
  SphereShaping.trellisRankEquiv_dyadicShapingEncoder
    (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂) hk r

/-- `fourDimBLDyadicEncoder` strictly preserves lexicographic order on `List.ofFn`. -/
theorem fourDimBLDyadicEncoder_lt_iff (K m Emax : ℕ) (A B K₁ K₂ : ℤ) {k : ℕ}
    (hk : 2 ^ k ≤ fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0)
    (r₁ r₂ : Fin (2 ^ k)) :
    List.ofFn (fourDimBLDyadicEncoder K m Emax A B K₁ K₂ hk r₁).1 <
      List.ofFn (fourDimBLDyadicEncoder K m Emax A B K₁ K₂ hk r₂).1 ↔ r₁ < r₂ :=
  SphereShaping.dyadicShapingEncoder_lt_iff
    (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂) hk r₁ r₂

/-- The range of `fourDimBLDyadicEncoder` consists of codewords of enumerative rank `< 2 ^ k`. -/
theorem mem_range_fourDimBLDyadicEncoder_iff (K m Emax : ℕ) (A B K₁ K₂ : ℤ) {k : ℕ}
    (hk : 2 ^ k ≤ fourDimBLTrellisCount K m Emax A B K₁ K₂ 0 0)
    (w : fourDimBLCodebook K m Emax A B K₁ K₂) :
    w ∈ Set.range (fourDimBLDyadicEncoder K m Emax A B K₁ K₂ hk) ↔
      (fourDimBLRankEquiv K m Emax A B K₁ K₂ w : ℕ) < 2 ^ k :=
  SphereShaping.mem_range_dyadicShapingEncoder_iff
    (SphereShaping.oddAmplitudeAlphabet K) (4 * m)
    (fourDimBLPredicate m Emax A B K₁ K₂) hk w

/-- Exact equivalence between `1`-based offset bounds `a₀ + (i - 1) * K₁ ≤ e ≤ b₀ + (i - 1) * K₂`
(for `1 ≤ i`) and zero-indexed linear bounds `(a₀ - K₁) + i * K₁ ≤ e ≤ (b₀ - K₂) + i * K₂`. -/
theorem oneBased_band_iff_eq_one (a₀ b₀ K₁ K₂ : ℤ) {i : ℕ} (hi : 1 ≤ i) (e : ℤ) :
    (a₀ + ((i - 1 : ℕ) : ℤ) * K₁ ≤ e ∧ e ≤ b₀ + ((i - 1 : ℕ) : ℤ) * K₂) ↔
      ((a₀ - K₁) + (i : ℤ) * K₁ ≤ e ∧ e ≤ (b₀ - K₂) + (i : ℤ) * K₂) := by
  have hi_cast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  rw [hi_cast]
  have h1 : a₀ + ((i : ℤ) - 1) * K₁ = (a₀ - K₁) + (i : ℤ) * K₁ := by ring
  have h2 : b₀ + ((i : ℤ) - 1) * K₂ = (b₀ - K₂) + (i : ℤ) * K₂ := by ring
  rw [h1, h2]

/-- Reparameterization of `fourDimBLPredicate` in terms of `1`-based slot offsets `a₀, b₀`. -/
theorem fourDimBLPredicate_eq_oneBased (m Emax : ℕ) (a₀ b₀ K₁ K₂ : ℤ) (n e : ℕ) :
    fourDimBLPredicate m Emax (a₀ - K₁) (b₀ - K₂) K₁ K₂ n e ↔
      e ≤ Emax ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → n = 4 * i →
        a₀ + ((i - 1 : ℕ) : ℤ) * K₁ ≤ (e : ℤ) ∧
          (e : ℤ) ≤ min (b₀ + ((i - 1 : ℕ) : ℤ) * K₂) (Emax : ℤ) := by
  simp only [fourDimBLPredicate_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun i hi _ _ ↦ ?_
  have hi_cast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  rw [hi_cast]
  have h1 : (a₀ - K₁) + (i : ℤ) * K₁ = a₀ + ((i : ℤ) - 1) * K₁ := by ring
  have h2 : (b₀ - K₂) + (i : ℤ) * K₂ = b₀ + ((i : ℤ) - 1) * K₂ := by ring
  rw [h1, h2]

/-- Every 4D-BL-ESS codebook is a subset of the conventional ESS codebook with the same `Emax`. -/
theorem fourDimBLCodebook_subset_essCodebook (K m Emax : ℕ) (A B K₁ K₂ : ℤ) :
    fourDimBLCodebook K m Emax A B K₁ K₂ ⊆
      SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet K)
        (4 * m) Emax := by
  rw [fourDimBLCodebook_def, SphereShaping.essCodebook_def]
  exact SphereShaping.energyShapedCodebook_subset_of_imp fun n e h ↦
    (SphereShaping.essStatePred_iff Emax n e).mpr
      ((fourDimBLPredicate_iff m Emax A B K₁ K₂ n e).mp h).1

/-- Adding 4D energy constraints never increases codebook cardinality relative to conventional ESS
with the same `Emax`. -/
theorem card_fourDimBLCodebook_le_essCodebook (K m Emax : ℕ) (A B K₁ K₂ : ℤ) :
    (fourDimBLCodebook K m Emax A B K₁ K₂).card ≤
      (SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet K)
        (4 * m) Emax).card :=
  Finset.card_le_card (fourDimBLCodebook_subset_essCodebook K m Emax A B K₁ K₂)

/-- Adding 4D energy constraints cannot decrease unshaped rate loss relative to conventional ESS
with the same `Emax`. -/
theorem unshapedRateLoss_ess_le_fourDimBL (K m Emax : ℕ) (A B K₁ K₂ : ℤ) :
    SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
        (SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet K)
          (4 * m) Emax) ≤
      SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
        (fourDimBLCodebook K m Emax A B K₁ K₂) :=
  SphereShaping.unshapedRateLoss_le_of_subset
    (SphereShaping.oddAmplitudeAlphabet K)
    (fourDimBLCodebook_subset_essCodebook K m Emax A B K₁ K₂)

/-- For any nonempty 4D-BL-ESS codebook with `0 < m`, the finite-length shaping rate loss is
nonnegative. -/
theorem fourDimBLCodebook_nonneg_finiteLengthRateLoss (K m Emax : ℕ) (A B K₁ K₂ : ℤ)
    (hC : (fourDimBLCodebook K m Emax A B K₁ K₂).Nonempty) (hm : 0 < m) :
    0 ≤ SphereShaping.finiteLengthRateLoss
      (fourDimBLCodebook K m Emax A B K₁ K₂) hC (by omega : 0 < 4 * m) :=
  SphereShaping.finiteLengthRateLoss_nonneg
    (fourDimBLCodebook K m Emax A B K₁ K₂) hC (by omega)

/-- Monotonicity of `fourDimBLCodebook` with respect to the energy ceiling `Emax`. -/
theorem fourDimBLCodebook_mono_energy (K m : ℕ) {E₁ E₂ : ℕ} (hE : E₁ ≤ E₂)
    (A B K₁ K₂ : ℤ) :
    fourDimBLCodebook K m E₁ A B K₁ K₂ ⊆ fourDimBLCodebook K m E₂ A B K₁ K₂ := by
  rw [fourDimBLCodebook_def, fourDimBLCodebook_def]
  refine SphereShaping.energyShapedCodebook_subset_of_imp fun n e h ↦ ?_
  obtain ⟨he, hband⟩ := (fourDimBLPredicate_iff m E₁ A B K₁ K₂ n e).mp h
  refine (fourDimBLPredicate_iff m E₂ A B K₁ K₂ n e).mpr ⟨he.trans hE, fun i hi1 him hn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hband i hi1 him hn
  have hE_cast : (E₁ : ℤ) ≤ (E₂ : ℤ) := by exact_mod_cast hE
  exact ⟨hlo, hhi.trans (min_le_min_left _ hE_cast)⟩

/-- Monotonicity of `fourDimBLCodebook` with respect to widening the 4D band parameters. -/
theorem fourDimBLCodebook_mono_band (K m Emax : ℕ) {A₁ A₂ B₁ B₂ K₁₁ K₂₁ K₁₂ K₂₂ : ℤ}
    (hA : A₂ ≤ A₁) (hB : B₁ ≤ B₂) (hK₁ : K₂₁ ≤ K₁₁) (hK₂ : K₁₂ ≤ K₂₂) :
    fourDimBLCodebook K m Emax A₁ B₁ K₁₁ K₁₂ ⊆
      fourDimBLCodebook K m Emax A₂ B₂ K₂₁ K₂₂ := by
  rw [fourDimBLCodebook_def, fourDimBLCodebook_def]
  refine SphereShaping.energyShapedCodebook_subset_of_imp fun n e h ↦ ?_
  obtain ⟨he, hband⟩ := (fourDimBLPredicate_iff m Emax A₁ B₁ K₁₁ K₁₂ n e).mp h
  refine (fourDimBLPredicate_iff m Emax A₂ B₂ K₂₁ K₂₂ n e).mpr ⟨he, fun i hi1 him hn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hband i hi1 him hn
  have hi_nn : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
  have hlo' : A₂ + (i : ℤ) * K₂₁ ≤ A₁ + (i : ℤ) * K₁₁ :=
    add_le_add hA (mul_le_mul_of_nonneg_left hK₁ hi_nn)
  have hhi' : B₁ + (i : ℤ) * K₁₂ ≤ B₂ + (i : ℤ) * K₂₂ :=
    add_le_add hB (mul_le_mul_of_nonneg_left hK₂ hi_nn)
  exact ⟨hlo'.trans hlo, hhi.trans (min_le_min_right _ hhi')⟩

end CoreProperties

/-! ### 3. 4D Symbol Energy Sandwiching, EDI Suppression, and Regime Comparison -/

section SlotAndDispersion

/-- **4D Symbol Energy Sandwich Theorem**: for every `w ∈ fourDimBLCodebook K m Emax A B K₁ K₂`
and every interior 4D symbol index `j : Fin m` with `1 ≤ (j : ℕ)` (`i = j + 1 ≥ 2`), the
single-slot 4D energy `slot4DEnergy w j` satisfies
`K₁ - (B - A + j * (K₂ - K₁)) ≤ slot4DEnergy w j` and
`slot4DEnergy w j ≤ \mathrm{min}(B + (j + 1) * K₂, Emax) - (A + j * K₁)`. -/
theorem slot4DEnergy_mem_Icc_of_mem_fourDimBL {K m Emax : ℕ} {A B K₁ K₂ : ℤ}
    {w : Fin (4 * m) → ℕ} (hw : w ∈ fourDimBLCodebook K m Emax A B K₁ K₂)
    {j : Fin m} (hj : 1 ≤ (j : ℕ)) :
    K₁ - (B - A + (j : ℤ) * (K₂ - K₁)) ≤ (slot4DEnergy w j : ℤ) ∧
      (slot4DEnergy w j : ℤ) ≤
        min (B + ((j : ℕ) + 1 : ℤ) * K₂) (Emax : ℤ) - (A + (j : ℤ) * K₁) := by
  obtain ⟨_, _, hband⟩ := mem_fourDimBLCodebook_iff.mp hw
  obtain ⟨h1_lo, h1_hi⟩ := hband (j : ℕ) hj j.isLt.le
  obtain ⟨h2_lo, h2_hi⟩ := hband ((j : ℕ) + 1) (by omega) j.isLt
  have h1_hi' : (accum4DEnergy w j : ℤ) ≤ B + (j : ℤ) * K₂ :=
    h1_hi.trans (min_le_left _ _)
  have hsum : (slot4DEnergy w j : ℤ) + (accum4DEnergy w j : ℤ) =
      (accum4DEnergy w ((j : ℕ) + 1) : ℤ) := by
    exact_mod_cast slot4DEnergy_add_accum4DEnergy w j
  have h2_lo' : A + ((j : ℤ) + 1) * K₁ ≤ (accum4DEnergy w ((j : ℕ) + 1) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using h2_lo
  have h2_hi' : (accum4DEnergy w ((j : ℕ) + 1) : ℤ) ≤
      min (B + ((j : ℕ) + 1 : ℤ) * K₂) (Emax : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using h2_hi
  constructor <;> linarith

/-- **Constant-slope 4D symbol energy sandwich**: when `K₁ = K₂ = K₀`, every interior 4D symbol
slot energy `slot4DEnergy w j` (`1 ≤ (j : ℕ)`) lies in `[K₀ - (B - A), K₀ + (B - A)]`. -/
theorem slot4DEnergy_mem_Icc_constSlope {K m Emax : ℕ} {A B K₀ : ℤ}
    {w : Fin (4 * m) → ℕ} (hw : w ∈ fourDimBLCodebook K m Emax A B K₀ K₀)
    {j : Fin m} (hj : 1 ≤ (j : ℕ)) :
    K₀ - (B - A) ≤ (slot4DEnergy w j : ℤ) ∧
      (slot4DEnergy w j : ℤ) ≤ K₀ + (B - A) := by
  obtain ⟨hlo, hhi⟩ := slot4DEnergy_mem_Icc_of_mem_fourDimBL hw hj
  have hlo_eq : K₀ - (B - A + (j : ℤ) * (K₀ - K₀)) = K₀ - (B - A) := by ring
  have hhi_le :
      min (B + ((j : ℕ) + 1 : ℤ) * K₀) (Emax : ℤ) - (A + (j : ℤ) * K₀) ≤
        K₀ + (B - A) := by
    have hmin : min (B + ((j : ℕ) + 1 : ℤ) * K₀) (Emax : ℤ) ≤
        B + ((j : ℕ) + 1 : ℤ) * K₀ := min_le_left _ _
    linarith
  exact ⟨hlo_eq ▸ hlo, hhi.trans hhi_le⟩

private lemma fourDimBLCodebook_linearBand {K m Emax : ℕ} {A B K₀ : ℤ}
    {w : Fin (4 * m) → ℕ} (hw : w ∈ fourDimBLCodebook K m Emax A B K₀ K₀) :
    ∀ i : ℕ, 1 ≤ i → i ≤ m →
      A + (i : ℤ) * K₀ ≤ (SphereShaping.finPartialEnergy w (i * 4) : ℤ) ∧
        (SphereShaping.finPartialEnergy w (i * 4) : ℤ) ≤ B + (i : ℤ) * K₀ := by
  intro i hi1 him
  obtain ⟨_, _, hband⟩ := mem_fourDimBLCodebook_iff.mp hw
  obtain ⟨hlo, hhi⟩ := hband i hi1 him
  rw [accum4DEnergy_def, Nat.mul_comm 4 i] at hlo hhi
  exact ⟨hlo, hhi.trans (min_le_left _ _)⟩

/-- **Uniform 4D window-energy oscillation and EDI suppression theorem**: when `K₁ = K₂ = K₀`,
for any ensemble `s ⊆ fourDimBLCodebook K m Emax A B K₀ K₀` with weights `p` (`hp_nn`, `hp_sum`)
and any interior `W`-slot window (`1 ≤ t`, `t + W ≤ m`), every `w ∈ s` satisfies
`\lvert \mathrm{finWindowSlotEnergy}\; W\; w\; t - W K₀ \rvert ≤ B - A`, the ensemble
window-energy variance is at most `(B - A)^2`, and whenever the expected window energy is
strictly positive, the Energy Dispersion Index is at most `(B - A)^2 / E[\mathrm{window}]`. -/
theorem fourDimBL_window_oscillation_and_edi_le
    {K m Emax : ℕ} {A B K₀ : ℤ}
    (s : Finset (Fin (4 * m) → ℕ))
    (hs : s ⊆ fourDimBLCodebook K m Emax A B K₀ K₀)
    (p : (Fin (4 * m) → ℕ) → ℝ)
    (hp_nn : ∀ w ∈ s, 0 ≤ p w) (hp_sum : ∑ w ∈ s, p w = 1)
    {t W : ℕ} (ht : 1 ≤ t) (htW : t + W ≤ m) :
    (∀ w ∈ s,
      |(SphereShaping.finWindowSlotEnergy W w t : ℝ) - (W : ℝ) * K₀| ≤
        ((B - A : ℤ) : ℝ)) ∧
      SphereShaping.finsetVariance s p
          (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)) ≤
        ((B - A : ℤ) : ℝ) ^ 2 ∧
      (0 < SphereShaping.finsetExpectation s p
          (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)) →
        SphereShaping.finsetDispersionIndex s p
            (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)) ≤
          ((B - A : ℤ) : ℝ) ^ 2 /
            SphereShaping.finsetExpectation s p
              (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ))) := by
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := SphereShaping.finWindowSlotEnergy_mem_Icc_of_linearBand
      w (fourDimBLCodebook_linearBand (hs hw)) ht htW
    have hlo' : (W : ℝ) * (K₀ : ℝ) - ((B - A : ℤ) : ℝ) ≤
        (SphereShaping.finWindowSlotEnergy W w t : ℝ) := by
      exact_mod_cast hlo
    have hhi' : (SphereShaping.finWindowSlotEnergy W w t : ℝ) ≤
        (W : ℝ) * (K₀ : ℝ) + ((B - A : ℤ) : ℝ) := by
      exact_mod_cast hhi
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · exact SphereShaping.windowEnergy_variance_and_edi_le_of_linearBand
      s p hp_nn hp_sum (fun w hw ↦ fourDimBLCodebook_linearBand (hs hw)) ht htW

/-- **Linear vs. Nonlinear 4D-BL-ESS Regime Comparison**:
1. *Linear regime*: for `Emax_lin ≤ Emax_1D`, the `Emax_lin` codebooks embed into the `Emax_1D`
   codebooks (yielding lower ambient ESS unshaped rate-loss ceiling at `Emax_1D` and higher
   unshaped rate-loss floor at `Emax_lin`), while any more tightly constrained subcodebook
   `C_1D ⊆ fourDimBLCodebook K m Emax_lin A_l B_l K_l K_l` incurs at least the unshaped rate loss
   of `fourDimBLCodebook K m Emax_lin A_l B_l K_l K_l`.
2. *Nonlinear regime*: matching `Emax_nl = Emax_1D` preserves the ambient ESS unshaped rate-loss
   ceiling while narrowing the 4D band width `0 ≤ B_nl - A_nl ≤ B_l - A_l` tightens the Popoviciu
   4D window-energy variance and EDI upper bounds `(B_nl - A_nl)^2 ≤ (B_l - A_l)^2` (strictly
   when `B_nl - A_nl < B_l - A_l`). -/
theorem fourDimBL_linear_vs_nonlinear_regime
    (K m Emax_lin Emax_1D : ℕ) (A_l B_l K_l A_nl B_nl K_nl : ℤ) :
    (Emax_lin ≤ Emax_1D →
      fourDimBLCodebook K m Emax_lin A_l B_l K_l K_l ⊆
        fourDimBLCodebook K m Emax_1D A_l B_l K_l K_l ∧
      SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
          (fourDimBLCodebook K m Emax_1D A_l B_l K_l K_l) ≤
        SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
          (fourDimBLCodebook K m Emax_lin A_l B_l K_l K_l) ∧
      SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
          (SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet K)
            (4 * m) Emax_1D) ≤
        SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
          (SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet K)
            (4 * m) Emax_lin) ∧
      ∀ C_1D : Finset (Fin (4 * m) → ℕ),
        C_1D ⊆ fourDimBLCodebook K m Emax_lin A_l B_l K_l K_l →
        SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
            (fourDimBLCodebook K m Emax_lin A_l B_l K_l K_l) ≤
          SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
            C_1D) ∧
    (∀ {Emax_nl : ℕ}, Emax_nl = Emax_1D → A_nl ≤ B_nl → B_nl - A_nl ≤ B_l - A_l →
      ((B_nl - A_nl : ℤ) : ℝ) ^ 2 ≤ ((B_l - A_l : ℤ) : ℝ) ^ 2 ∧
      (B_nl - A_nl < B_l - A_l →
        ((B_nl - A_nl : ℤ) : ℝ) ^ 2 < ((B_l - A_l : ℤ) : ℝ) ^ 2) ∧
      SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
          (SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet K)
            (4 * m) Emax_nl) =
        SphereShaping.unshapedRateLoss (SphereShaping.oddAmplitudeAlphabet K)
          (SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet K)
            (4 * m) Emax_1D) ∧
      ∀ (s : Finset (Fin (4 * m) → ℕ)),
        s ⊆ fourDimBLCodebook K m Emax_nl A_nl B_nl K_nl K_nl →
        ∀ (p : (Fin (4 * m) → ℕ) → ℝ),
        (∀ w ∈ s, 0 ≤ p w) → (∑ w ∈ s, p w = 1) →
        ∀ {t W : ℕ}, 1 ≤ t → t + W ≤ m →
        SphereShaping.finsetVariance s p
            (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)) ≤
          ((B_nl - A_nl : ℤ) : ℝ) ^ 2 ∧
        ((B_nl - A_nl : ℤ) : ℝ) ^ 2 ≤ ((B_l - A_l : ℤ) : ℝ) ^ 2 ∧
        (0 < SphereShaping.finsetExpectation s p
            (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)) →
          SphereShaping.finsetDispersionIndex s p
              (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)) ≤
            ((B_nl - A_nl : ℤ) : ℝ) ^ 2 /
              SphereShaping.finsetExpectation s p
                (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)) ∧
          ((B_nl - A_nl : ℤ) : ℝ) ^ 2 /
            SphereShaping.finsetExpectation s p
              (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)) ≤
            ((B_l - A_l : ℤ) : ℝ) ^ 2 /
              SphereShaping.finsetExpectation s p
                (fun w ↦ (SphereShaping.finWindowSlotEnergy W w t : ℝ)))) := by
  refine ⟨fun hE ↦ ?_, fun {Emax_nl} hEeq hAnlBnl hwidth ↦ ?_⟩
  · have hsub := fourDimBLCodebook_mono_energy K m hE A_l B_l K_l K_l
    exact ⟨hsub,
      SphereShaping.unshapedRateLoss_le_of_subset
        (SphereShaping.oddAmplitudeAlphabet K) hsub,
      SphereShaping.unshapedRateLoss_le_of_subset
        (SphereShaping.oddAmplitudeAlphabet K)
        (SphereShaping.essCodebook_mono_energy hE),
      fun C_1D hC1D ↦ SphereShaping.unshapedRateLoss_le_of_subset
        (SphereShaping.oddAmplitudeAlphabet K) hC1D⟩
  · have hx0 : (0 : ℝ) ≤ ((B_nl - A_nl : ℤ) : ℝ) := by
      exact_mod_cast Int.sub_nonneg.mpr hAnlBnl
    have hxy : ((B_nl - A_nl : ℤ) : ℝ) ≤ ((B_l - A_l : ℤ) : ℝ) := by
      exact_mod_cast hwidth
    have hsq : ((B_nl - A_nl : ℤ) : ℝ) ^ 2 ≤ ((B_l - A_l : ℤ) : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) hxy
    refine ⟨hsq, fun hlt ↦ ?_, by rw [hEeq], fun s hs p hp_nn hp_sum {t W} ht htW ↦ ?_⟩
    · have hxylt : ((B_nl - A_nl : ℤ) : ℝ) < ((B_l - A_l : ℤ) : ℝ) := by
        exact_mod_cast hlt
      exact sq_lt_sq' (by linarith) hxylt
    · obtain ⟨_, hvar, hedi⟩ := fourDimBL_window_oscillation_and_edi_le
        s hs p hp_nn hp_sum ht htW
      exact ⟨hvar, hsq, fun hEpos ↦
        ⟨hedi hEpos, div_le_div_of_nonneg_right hsq hEpos.le⟩⟩

end SlotAndDispersion

/-! ### 4. Concrete `64`-QAM (`K = 4`) Non-Vacuity and Trellis Witnesses -/

section Witnesses

private lemma finPartialEnergy_four_of_eight (w : Fin 8 → ℕ) :
    SphereShaping.finPartialEnergy w 4 =
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
  rw [SphereShaping.finPartialEnergy_succ w (by decide),
    SphereShaping.finPartialEnergy_succ w (by decide),
    SphereShaping.finPartialEnergy_succ w (by decide),
    SphereShaping.finPartialEnergy_succ w (by decide),
    SphereShaping.finPartialEnergy_zero]
  simp [add_assoc]

private lemma finPartialEnergy_eight (w : Fin 8 → ℕ) :
    SphereShaping.finPartialEnergy w 8 =
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 +
        w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2 := by
  rw [SphereShaping.finPartialEnergy_succ w (by decide),
    SphereShaping.finPartialEnergy_succ w (by decide),
    SphereShaping.finPartialEnergy_succ w (by decide),
    SphereShaping.finPartialEnergy_succ w (by decide),
    finPartialEnergy_four_of_eight]
  simp [add_assoc]

private lemma slot4DEnergy_one_of_eight (w : Fin 8 → ℕ) :
    slot4DEnergy (m := 2) w ⟨1, by decide⟩ =
      w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2 := by
  have h := slot4DEnergy_add_accum4DEnergy (m := 2) w ⟨1, by decide⟩
  change slot4DEnergy (m := 2) w ⟨1, by decide⟩ + accum4DEnergy (m := 2) w 1 =
    accum4DEnergy (m := 2) w 2 at h
  rw [accum4DEnergy_def, accum4DEnergy_def] at h
  change slot4DEnergy (m := 2) w ⟨1, by decide⟩ + SphereShaping.finPartialEnergy w 4 =
    SphereShaping.finPartialEnergy w 8 at h
  rw [finPartialEnergy_four_of_eight, finPartialEnergy_eight] at h
  omega

private lemma mem_fig1Codebook_iff (w : Fin 8 → ℕ) :
    w ∈ fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 ↔
      (∀ r : Fin 8, w r ∈ ({1, 3, 5, 7} : Finset ℕ)) ∧
        4 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 ∧
        w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 ≤ 20 ∧
        32 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 +
          w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2 ∧
        w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 +
          w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2 ≤ 48 := by
  rw [mem_fourDimBLCodebook_iff, SphereShaping.oddAmplitudeAlphabet_four]
  have hE1 : accum4DEnergy (m := 2) w 1 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
    rw [accum4DEnergy_def, finPartialEnergy_four_of_eight]
  have hE2 : accum4DEnergy (m := 2) w 2 =
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 +
        w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2 := by
    rw [accum4DEnergy_def, finPartialEnergy_eight]
  constructor
  · rintro ⟨hwA, hEmax, hband⟩
    have h1 := hband 1 (by decide) (by decide)
    have h2 := hband 2 (by decide) (by decide)
    rw [hE1] at h1
    rw [hE2] at h2 hEmax
    exact ⟨hwA, by omega, by omega, by omega, hEmax⟩
  · rintro ⟨hwA, h1_lo, h1_hi, h2_lo, h2_hi⟩
    refine ⟨hwA, by rw [hE2]; exact h2_hi, fun i hi1 him ↦ ?_⟩
    interval_cases i
    · rw [hE1]; omega
    · rw [hE2]; omega

private def trellisCountEval (A : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (N : ℕ) :
    ℕ → ℕ → ℕ
  | 0, e => if P N e then 1 else 0
  | rem + 1, e =>
    if P (N - (rem + 1)) e then ∑ a ∈ A, trellisCountEval A P N rem (e + a ^ 2) else 0

private lemma trellisCountAux_eq_eval (A : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (N : ℕ) : ∀ rem e, SphereShaping.trellisCountAux A P N rem e = trellisCountEval A P N rem e
  | 0, e => by rw [SphereShaping.trellisCountAux_zero]; rfl
  | rem + 1, e => by
    rw [SphereShaping.trellisCountAux_succ]
    simp only [trellisCountEval, trellisCountAux_eq_eval A P N rem]

private lemma fourDimBLTrellisCount_fig1 :
    fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 0 0 = 249 := by
  rw [fourDimBLTrellisCount_def, SphereShaping.trellisCount_def,
    SphereShaping.oddAmplitudeAlphabet_four, ite_eq_left (Nat.zero_le _), trellisCountAux_eq_eval]
  decide

private lemma fourDimBLTrellisCount_text :
    fourDimBLTrellisCount 4 2 48 (-24) 0 28 28 0 0 = 337 := by
  rw [fourDimBLTrellisCount_def, SphereShaping.trellisCount_def,
    SphereShaping.oddAmplitudeAlphabet_four, ite_eq_left (Nat.zero_le _), trellisCountAux_eq_eval]
  decide

private lemma card_fig1Codebook :
    (fourDimBLCodebook 4 2 48 (-24) (-8) 28 28).card = 249 := by
  rw [← fourDimBLTrellisCount_zero_zero_eq_card]
  exact fourDimBLTrellisCount_fig1

private lemma mem_fig1Codebook_of_bounds (w : Fin 8 → ℕ)
    (hwA : ∀ r : Fin 8, w r ∈ ({1, 3, 5, 7} : Finset ℕ))
    (h1_lo : 4 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2)
    (h1_hi : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 ≤ 20)
    (h2_lo : 32 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 +
      w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2)
    (h2_hi : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 +
      w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2 ≤ 48) :
    w ∈ fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 :=
  (mem_fig1Codebook_iff w).mpr ⟨hwA, h1_lo, h1_hi, h2_lo, h2_hi⟩

private lemma hwAlt_mem_fig1 :
    (![1, 3, 1, 3, 1, 3, 1, 3] : Fin 8 → ℕ) ∈
      fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 :=
  mem_fig1Codebook_of_bounds _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma hwLow_mem_fig1 :
    (![3, 3, 1, 1, 1, 3, 1, 1] : Fin 8 → ℕ) ∈
      fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 :=
  mem_fig1Codebook_of_bounds _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma hwHigh_mem_fig1 :
    (![1, 1, 1, 1, 5, 3, 3, 1] : Fin 8 → ℕ) ∈
      fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 :=
  mem_fig1Codebook_of_bounds _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma hwClust_mem_ess :
    (![3, 3, 3, 3, 1, 1, 1, 1] : Fin 8 → ℕ) ∈
      SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet 4) 8 48 := by
  rw [SphereShaping.mem_essCodebook_iff, SphereShaping.oddAmplitudeAlphabet_four]
  exact ⟨by decide, by decide⟩

private lemma hwClust_notMem_fig1 :
    (![3, 3, 3, 3, 1, 1, 1, 1] : Fin 8 → ℕ) ∉
      fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 := by
  rw [mem_fig1Codebook_iff]
  decide

private lemma hwBoundary_notMem_fig1 :
    (![1, 1, 1, 5, 1, 1, 1, 1] : Fin 8 → ℕ) ∉
      fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 := by
  rw [mem_fig1Codebook_iff]
  decide

private lemma hwBoundary_mem_text :
    (![1, 1, 1, 5, 1, 1, 1, 1] : Fin 8 → ℕ) ∈
      fourDimBLCodebook 4 2 48 (-24) 0 28 28 := by
  rw [mem_fourDimBLCodebook_iff, SphereShaping.oddAmplitudeAlphabet_four]
  refine ⟨by decide, ?_, fun i hi1 him ↦ ?_⟩
  · rw [accum4DEnergy_def, finPartialEnergy_eight]
    decide
  · interval_cases i
    · rw [accum4DEnergy_def, finPartialEnergy_four_of_eight]
      decide
    · rw [accum4DEnergy_def, finPartialEnergy_eight]
      decide

/-- Concrete non-degenerate `64`-QAM (`K = 4`, `m = 2`, `Emax = 48`, `A = -24`, `B = -8`,
`K₁ = K₂ = 28`) inhabitation witness demonstrating:
1. `fourDimBLCodebook 4 2 48 (-24) (-8) 28 28` is nonempty (`card = 249`) and contained in
   `essCodebook (oddAmplitudeAlphabet 4) 8 48`, while separating the alternating sequence
   `(1, 3, 1, 3, 1, 3, 1, 3)` from its iso-moment clustered permutation
   `(3, 3, 3, 3, 1, 1, 1, 1)`.
2. `2 ^ 7 ≤ fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 0 0` (`128 ≤ 249`), inhabiting the
   `7`-bit dyadic distribution matcher `fourDimBLDyadicEncoder`.
3. Nonnegativity of `finiteLengthRateLoss`, and exact saturation of both the interior 4D
   symbol energy sandwich `[12, 44]` and the Popoviciu 4D variance (`256`) and EDI (`64 / 7`)
   bounds on a non-degenerate two-codeword ensemble. -/
theorem fourDimBL_nonvacuity_witness :
    ∃ (hC : (fourDimBLCodebook 4 2 48 (-24) (-8) 28 28).Nonempty),
      fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 ⊆
        SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet 4) 8 48 ∧
      fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 0 0 = 249 ∧
      (fourDimBLCodebook 4 2 48 (-24) (-8) 28 28).card = 249 ∧
      2 ^ 7 ≤ fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 0 0 ∧
      (![1, 3, 1, 3, 1, 3, 1, 3] : Fin 8 → ℕ) ∈
        fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 ∧
      (![3, 3, 1, 1, 1, 3, 1, 1] : Fin 8 → ℕ) ∈
        fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 ∧
      (![1, 1, 1, 1, 5, 3, 3, 1] : Fin 8 → ℕ) ∈
        fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 ∧
      (![3, 3, 3, 3, 1, 1, 1, 1] : Fin 8 → ℕ) ∈
        SphereShaping.essCodebook (SphereShaping.oddAmplitudeAlphabet 4) 8 48 ∧
      (![3, 3, 3, 3, 1, 1, 1, 1] : Fin 8 → ℕ) ∉
        fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 ∧
      slot4DEnergy (m := 2) ![3, 3, 1, 1, 1, 3, 1, 1] ⟨1, by decide⟩ = 12 ∧
      slot4DEnergy (m := 2) ![1, 1, 1, 1, 5, 3, 3, 1] ⟨1, by decide⟩ = 44 ∧
      0 ≤ SphereShaping.finiteLengthRateLoss
        (fourDimBLCodebook 4 2 48 (-24) (-8) 28 28) hC (by decide : 0 < 4 * 2) ∧
      ∃ (s : Finset (Fin 8 → ℕ)) (p : (Fin 8 → ℕ) → ℝ),
        s ⊆ fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 ∧
        (∀ w ∈ s, 0 ≤ p w) ∧
        ∑ w ∈ s, p w = 1 ∧
        0 < SphereShaping.finsetExpectation s p
          (fun w ↦ (SphereShaping.finWindowSlotEnergy (d := 4) (m := 2) 1 w 1 : ℝ)) ∧
        SphereShaping.finsetExpectation s p
          (fun w ↦ (SphereShaping.finWindowSlotEnergy (d := 4) (m := 2) 1 w 1 : ℝ)) = 28 ∧
        SphereShaping.finsetVariance s p
          (fun w ↦ (SphereShaping.finWindowSlotEnergy (d := 4) (m := 2) 1 w 1 : ℝ)) =
          ((-8 - (-24) : ℤ) : ℝ) ^ 2 ∧
        SphereShaping.finsetDispersionIndex s p
          (fun w ↦ (SphereShaping.finWindowSlotEnergy (d := 4) (m := 2) 1 w 1 : ℝ)) =
          ((-8 - (-24) : ℤ) : ℝ) ^ 2 / SphereShaping.finsetExpectation s p
            (fun w ↦ (SphereShaping.finWindowSlotEnergy (d := 4) (m := 2) 1 w 1 : ℝ)) := by
  have hC : (fourDimBLCodebook 4 2 48 (-24) (-8) 28 28).Nonempty := ⟨_, hwAlt_mem_fig1⟩
  have hdyad : 2 ^ 7 ≤ fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 0 0 := by
    rw [fourDimBLTrellisCount_fig1]
    omega
  have hsLow : slot4DEnergy (m := 2) ![3, 3, 1, 1, 1, 3, 1, 1] ⟨1, by decide⟩ = 12 := by
    rw [slot4DEnergy_one_of_eight]
    decide
  have hsHigh : slot4DEnergy (m := 2) ![1, 1, 1, 1, 5, 3, 3, 1] ⟨1, by decide⟩ = 44 := by
    rw [slot4DEnergy_one_of_eight]
    decide
  let wLow : Fin 8 → ℕ := ![3, 3, 1, 1, 1, 3, 1, 1]
  let wHigh : Fin 8 → ℕ := ![1, 1, 1, 1, 5, 3, 3, 1]
  let s : Finset (Fin 8 → ℕ) := {wLow, wHigh}
  let p : (Fin 8 → ℕ) → ℝ := fun _ ↦ 1 / 2
  let X : (Fin 8 → ℕ) → ℝ :=
    fun w ↦ (SphereShaping.finWindowSlotEnergy (d := 4) (m := 2) 1 w 1 : ℝ)
  have hne : wLow ≠ wHigh := by decide
  have hs_sub : s ⊆ fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 := by
    intro w hw
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hwLow_mem_fig1
    · exact hwHigh_mem_fig1
  have hp_nn : ∀ w ∈ s, 0 ≤ p w := fun _ _ ↦ by norm_num
  have hp_sum : ∑ w ∈ s, p w = 1 := by
    rw [Finset.sum_pair hne]
    norm_num
  have hXLow_nat :
      SphereShaping.finWindowSlotEnergy (d := 4) (m := 2) 1 wLow 1 = 12 := by
    rw [SphereShaping.finWindowSlotEnergy_eq_sum_of_le (d := 4) (m := 2) wLow (by decide),
      Fin.sum_univ_one]
    exact hsLow
  have hXHigh_nat :
      SphereShaping.finWindowSlotEnergy (d := 4) (m := 2) 1 wHigh 1 = 44 := by
    rw [SphereShaping.finWindowSlotEnergy_eq_sum_of_le (d := 4) (m := 2) wHigh (by decide),
      Fin.sum_univ_one]
    exact hsHigh
  have hXLow : X wLow = 12 := by simp [X, hXLow_nat]
  have hXHigh : X wHigh = 44 := by simp [X, hXHigh_nat]
  have hE : SphereShaping.finsetExpectation s p X = 28 := by
    rw [SphereShaping.finsetExpectation_def, Finset.sum_pair hne, hXLow, hXHigh]
    norm_num
  have hvar : SphereShaping.finsetVariance s p X = ((-8 - (-24) : ℤ) : ℝ) ^ 2 := by
    rw [SphereShaping.finsetVariance_def, Finset.sum_pair hne, hE, hXLow, hXHigh]
    norm_num
  have hedi : SphereShaping.finsetDispersionIndex s p X =
      ((-8 - (-24) : ℤ) : ℝ) ^ 2 / SphereShaping.finsetExpectation s p X := by
    rw [SphereShaping.finsetDispersionIndex_def, hvar]
  exact ⟨hC, fourDimBLCodebook_subset_essCodebook 4 2 48 (-24) (-8) 28 28,
    fourDimBLTrellisCount_fig1, card_fig1Codebook, hdyad, hwAlt_mem_fig1, hwLow_mem_fig1,
    hwHigh_mem_fig1, hwClust_mem_ess, hwClust_notMem_fig1, hsLow, hsHigh,
    fourDimBLCodebook_nonneg_finiteLengthRateLoss 4 2 48 (-24) (-8) 28 28 hC (by decide),
    s, p, hs_sub, hp_nn, hp_sum, by linarith, hE, hvar, hedi⟩

/-- Concrete verification of the `64`-QAM (`N = 8`, `Emax = 48`) trellis boundary discrepancy:
under the `1`-based upper bound `20 + 28(i - 1)` (`B = -8`), the root path count is `249` and
`(1, 1, 1, 5, 1, 1, 1, 1)` (having `accum4DEnergy = 28` at `i = 1`) is excluded, whereas under
`28 + 28(i - 1)` (`B = 0`), `(1, 1, 1, 5, 1, 1, 1, 1)` is admitted and the root path count is
`337`. -/
theorem fig1_trellis_count_and_text_bound_witness :
    fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 0 0 = 249 ∧
      (![1, 1, 1, 5, 1, 1, 1, 1] : Fin 8 → ℕ) ∉
        fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 ∧
      fourDimBLTrellisCount 4 2 48 (-24) 0 28 28 0 0 = 337 ∧
      (![1, 1, 1, 5, 1, 1, 1, 1] : Fin 8 → ℕ) ∈
        fourDimBLCodebook 4 2 48 (-24) 0 28 28 :=
  ⟨fourDimBLTrellisCount_fig1, hwBoundary_notMem_fig1,
    fourDimBLTrellisCount_text, hwBoundary_mem_text⟩

end Witnesses

end Papers.arxiv_2311_17726
