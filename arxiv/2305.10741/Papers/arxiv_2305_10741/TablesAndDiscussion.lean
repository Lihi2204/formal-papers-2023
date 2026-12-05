module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Gopal Benerjee, Adrish Banerjee,
   "Bounds on Size of Homopolymer Free Codes", arXiv:2305.10741 (v1),
   https://arxiv.org/abs/2305.10741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10741/README.md.
-/

public import Papers.arxiv_2305_10741.Bounds
public import Papers.arxiv_2305_10741.PeriodicSpheres

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Average HF Ball Sizes, Tables 1–4, Run-Length Generalization, and Non-Vacuity

This module formalizes Section 5 (Discussions and Comparisons), Table 1, and Appendix B
(Tables 2–4) of `arXiv:2305.10741v1`, together with a joint intended-domain non-vacuity witness:
1. **Exact average HF sphere and ball sizes over `hfWords n α`**: closed-form moments of `tau`
   over `hfWords n α` (`sum_tau_two_hfWords`, `sum_tau_three_hfWords`,
   `sum_tau_two_mul_hfWords`) yielding the exact radius-1 and radius-2 average closed ball sizes
   `avgHFBallSize_hfWords_one`, `avgHFBallSize_hfWords_two_dna_len_two`,
   `avgHFBallSize_hfWords_two_dna_len_three`, and `avgHFBallSize_hfWords_two_dna`, plus the
   Section 5 constant-term erratum (`erratum_avgHFBallSize_two_dna`).
2. **Table 1 & Appendix B Tables 2–4**: verification of the Table 1 Upper/Lower Bound 1 and 3
   formulas (including the `(n, d) = (5, 4)` typo `8` vs `40`, `erratum_table1_n5_d4`), Table 2
   extremal sphere formulas (`table2_dna_extremal_len5`), and the Table 3 (`n = 4`) and Table 4
   (`n = 5`) HF DNA sphere-size classifications.
3. **Run-length `t ≥ 2` generalization (Section 5, lines 607–608)**: `IsRunFreeSeq`,
   `IsRunFreeCode`, `maxRunFreeCodeCard`, monotonicity `maxHFCodeCard_le_maxRunFreeCodeCard`, and
   transfer of the HF Gilbert–Varshamov lower bound (`lowerBound1_runFree`).
4. **Joint intended-domain non-vacuity**: `joint_nonvacuity_dna_five_three` instantiates a
   concrete maximal `(5, M, 3)_4` HF DNA code satisfying all Section 2–4 hypotheses simultaneously.

## Main declarations
* `sum_tau_two_hfWords`, `sum_tau_three_hfWords`, `sum_tau_two_mul_hfWords`.
* `avgHFBallSize_hfWords_one`, `avgHFBallSize_hfWords_one_dna`,
  `avgHFBallSize_hfWords_two_dna_len_two`, `avgHFBallSize_hfWords_two_dna_len_three`,
  `avgHFBallSize_hfWords_two_dna`, `erratum_avgHFBallSize_two_dna`.
* `erratum_table1_n5_d4`, `table1_dna_bounds_len_five`, `table2_dna_extremal_len5`,
  `table3_dna_len4_profiles`, `table4_dna_len5_representatives`.
* `IsRunFreeSeq`, `IsRunFreeCode`, `maxRunFreeCodeCard`, `maxHFCodeCard_le_maxRunFreeCodeCard`,
  `lowerBound1_runFree`.
* `joint_nonvacuity_dna_five_three`.

## Source correspondence
* `Arxiv.tex` (`arXiv:2305.10741v1`):
  * Table `\label{Table}` & Section 5 (lines 560–609): `avgHFBallSize_hfWords_one_dna`,
    `avgHFBallSize_hfWords_two_dna_len_two`, `avgHFBallSize_hfWords_two_dna_len_three`,
    `avgHFBallSize_hfWords_two_dna`, `erratum_avgHFBallSize_two_dna`, `erratum_table1_n5_d4`,
    `table1_dna_bounds_len_five`, `IsRunFreeSeq`, `maxHFCodeCard_le_maxRunFreeCodeCard`,
    `lowerBound1_runFree`.
  * Appendix B (`\label{App. Table}`, lines 785–984): `table2_dna_extremal_len5`,
    `table3_dna_len4_profiles`, `table4_dna_len5_representatives`.

## Formalization Notes
* **Section 5 (line 600)**: for `q = 4` and `n ≥ 4`, the average radius-2 closed ball size over
  `hfWords n α` is `(8 / 9) * (n + 2) ^ 2 - 23 / 9` rather than `(8 / 9) * (n + 2) ^ 2 + 235 / 9`
  (proved in `avgHFBallSize_hfWords_two_dna` and `erratum_avgHFBallSize_two_dna`, and consistent
  with Table 1's `d = 5` Upper Bound 3 entries `7, 17, 41, 101` and `d = 3` Lower Bound 3 entries
  `8, 18, 42, 102`).
* **Table 1 (line 570)**: the Upper Bound 1 entry at `(n, d) = (5, 4)` prints `8` (copied from
  `d = 5`) whereas `⌊4 * 3 ^ 4 / minHFBallSize 5 1 (Fin 4)⌋ = ⌊324 / 8⌋ = 40`
  (`erratum_table1_n5_d4`).
-/

public section

namespace Papers.arxiv_2305_10741

open Finset

/-! ### Exact sums of `tau` over `hfWords n α` -/

section TauSums

private lemma snoc_inj_word {n : ℕ} {α : Type*} (z : Fin (n + 1) → α) :
    Function.Injective (Fin.snoc (α := fun _ ↦ α) z) := fun b₁ b₂ h ↦ by
  simpa only [Fin.snoc_last] using congrFun h (Fin.last (n + 1))

private lemma hfWords_succ_succ_eq_biUnion (m : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    hfWords (m + 2) α =
      (hfWords (m + 1) α).biUnion fun z ↦
        (Finset.univ.erase (z (Fin.last m))).image (Fin.snoc (α := fun _ ↦ α) z) := by
  ext w; rw [mem_hfWords, Finset.mem_biUnion]
  constructor
  · intro hw
    refine ⟨Fin.init w, mem_hfWords.mpr hw.init, Finset.mem_image.mpr ?_⟩
    refine ⟨w (Fin.last (m + 1)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      Fin.snoc_init_self w⟩
    have hsnoc : IsHFSeq (Fin.snoc (Fin.init w) (w (Fin.last (m + 1)))) := by
      simpa only [Fin.snoc_init_self] using hw
    exact ((isHFSeq_snoc_iff (Fin.init w) (w (Fin.last (m + 1)))).mp hsnoc).2.symm
  · rintro ⟨z, hz, hw⟩
    rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    rw [isHFSeq_snoc_iff]; exact ⟨mem_hfWords.mp hz, (Finset.mem_erase.mp hb).1.symm⟩

private lemma pairwiseDisjoint_hfWords_snoc (m : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    (hfWords (m + 1) α : Set (Fin (m + 1) → α)).PairwiseDisjoint
      (fun z ↦ (Finset.univ.erase (z (Fin.last m))).image (Fin.snoc (α := fun _ ↦ α) z)) := by
  intro z₁ _ z₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  rintro w hw₁ hw₂
  rcases Finset.mem_image.mp hw₁ with ⟨b₁, _, rfl⟩
  rcases Finset.mem_image.mp hw₂ with ⟨b₂, _, heq⟩
  have hinit : Fin.init (Fin.snoc z₁ b₁ : Fin (m + 2) → α) =
      Fin.init (Fin.snoc z₂ b₂ : Fin (m + 2) → α) := congrArg Fin.init heq.symm
  simp only [Fin.init_snoc] at hinit; exact hne hinit

private lemma sum_hfWords_snoc {m : ℕ} {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (f : (Fin (m + 2) → α) → M) :
    ∑ w ∈ hfWords (m + 2) α, f w =
      ∑ z ∈ hfWords (m + 1) α, ∑ b ∈ Finset.univ.erase (z (Fin.last m)),
        f (Fin.snoc (α := fun _ ↦ α) z b) := by
  rw [hfWords_succ_succ_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_hfWords_snoc m α)]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_image fun _ _ _ _ h ↦ snoc_inj_word z h

private lemma tau_snoc_of_le {m : ℕ} {α : Type*} [DecidableEq α] (z : Fin (m + 1) → α) (b : α)
    {ℓ k : ℕ} (hk : 2 ≤ k) (hkm : k - 1 + ℓ ≤ m + 1) :
    tau (Fin.snoc (α := fun _ ↦ α) z b) ℓ k = tau z ℓ k := by
  rw [tau_eq_ite _ hk (by omega), tau_eq_ite z hk hkm]
  have h1 : (⟨k - 2, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨k - 2, by omega⟩ := rfl
  have h2 : (⟨k - 2 + ℓ, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨k - 2 + ℓ, by omega⟩ := rfl
  rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Exact sum of `tau a 2 k` over all HF sequences of length `n` (`2 ≤ k < n`):
`∑ a ∈ hfWords n α, tau a 2 k = q * (q - 1) ^ (n - 2)`. -/
theorem sum_tau_two_hfWords {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (α : Type*) [Fintype α] [DecidableEq α] :
    ∑ a ∈ hfWords n α, tau a 2 k = Fintype.card α * (Fintype.card α - 1) ^ (n - 2) := by
  have hk_le : k + 1 ≤ n := hkn
  induction n, hk_le using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [sum_hfWords_snoc]
    have hinner : ∀ z ∈ hfWords (m + 1) α,
        ∑ b ∈ Finset.univ.erase (z (Fin.last m)),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 2 (m + 1) = 1 := by
      intro z hz
      have hlast : z ⟨(m - 1) + 1, by omega⟩ = z (Fin.last m) :=
        congrArg z (Fin.ext (by simp [Fin.last]; omega))
      have hmem : z ⟨m - 1, by omega⟩ ∈ Finset.univ.erase (z (Fin.last m)) :=
        Finset.mem_erase.mpr ⟨hlast ▸ (mem_hfWords.mp hz).ne_succ (i := m - 1) (by omega),
          Finset.mem_univ _⟩
      have hval : ∀ b ∈ Finset.univ.erase (z (Fin.last m)),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 2 (m + 1) =
            if b = z ⟨m - 1, by omega⟩ then 1 else 0 := by
        intro b _
        rw [tau_eq_ite _ hk (by omega)]
        have h1 : (⟨m + 1 - 2, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨m - 1, by omega⟩ :=
          Fin.ext (by simp)
        have h2 : (⟨m + 1 - 2 + 2, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
        by_cases hb : b = z ⟨m - 1, by omega⟩ <;> simp [hb, eq_comm]
      rw [Finset.sum_congr rfl hval, Finset.sum_ite_eq' _ _ (fun _ ↦ 1)]; simp [hmem]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one,
      card_hfWords_succ m α]; rfl
  | succ d hd ih =>
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [sum_hfWords_snoc]
    have hinner : ∀ z ∈ hfWords (m + 1) α,
        ∑ b ∈ Finset.univ.erase (z (Fin.last m)), tau (Fin.snoc (α := fun _ ↦ α) z b) 2 k =
          (Fintype.card α - 1) * tau z 2 k := by
      intro z _
      have hcongr : ∀ b ∈ Finset.univ.erase (z (Fin.last m)),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 2 k = tau z 2 k := fun b _ ↦
        tau_snoc_of_le z b hk (by omega)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih hd]
    rw [show m + 2 - 2 = (m + 1 - 2) + 1 by omega, pow_succ]; ring

/-- Exact sum of `tau a 3 k` over all HF sequences of length `n` (`2 ≤ k`, `k + 1 < n`):
`∑ a ∈ hfWords n α, tau a 3 k = q * (q - 2) * (q - 1) ^ (n - 3)`. -/
theorem sum_tau_three_hfWords {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 < n)
    (α : Type*) [Fintype α] [DecidableEq α] :
    ∑ a ∈ hfWords n α, tau a 3 k =
      Fintype.card α * (Fintype.card α - 2) * (Fintype.card α - 1) ^ (n - 3) := by
  have hk_le : k + 2 ≤ n := hkn
  induction n, hk_le using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hstep1 := sum_hfWords_snoc (m := m + 2) (α := α) (fun w ↦ tau w 3 (m + 2))
    rw [hstep1]
    have hinner1 : ∀ z ∈ hfWords (m + 3) α,
        ∑ b ∈ Finset.univ.erase (z (Fin.last (m + 2))),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 3 (m + 2) =
            if z ⟨m, by omega⟩ = z (Fin.last (m + 2)) then 0 else 1 := by
      intro z _
      have hval : ∀ b ∈ Finset.univ.erase (z (Fin.last (m + 2))),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 3 (m + 2) =
            if b = z ⟨m, by omega⟩ then 1 else 0 := by
        intro b _
        rw [tau_eq_ite _ hk (by omega)]
        have h1 : (⟨m + 2 - 2, by omega⟩ : Fin (m + 4)) = Fin.castSucc ⟨m, by omega⟩ :=
          Fin.ext (by simp)
        have h2 : (⟨m + 2 - 2 + 3, by omega⟩ : Fin (m + 4)) = Fin.last (m + 3) :=
          Fin.ext (by simp [Fin.last])
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
        by_cases hb : b = z ⟨m, by omega⟩ <;> simp [hb, eq_comm]
      rw [Finset.sum_congr rfl hval, Finset.sum_ite_eq' _ _ (fun _ ↦ 1)]
      by_cases heq : z ⟨m, by omega⟩ = z (Fin.last (m + 2)) <;> simp [heq]
    rw [Finset.sum_congr rfl hinner1, sum_hfWords_snoc (m := m + 1) (α := α)]
    have hinner2 : ∀ u ∈ hfWords (m + 2) α,
        ∑ c ∈ Finset.univ.erase (u (Fin.last (m + 1))),
          (if (Fin.snoc (α := fun _ ↦ α) u c) ⟨m, by omega⟩ =
              (Fin.snoc (α := fun _ ↦ α) u c) (Fin.last (m + 2)) then 0 else 1) =
            Fintype.card α - 2 := by
      intro u hu
      have hcast : ∀ c : α,
          (Fin.snoc (α := fun _ ↦ α) u c) ⟨m, by omega⟩ = u ⟨m, by omega⟩ := fun c ↦ by
        have h1 : (⟨m, by omega⟩ : Fin (m + 3)) = Fin.castSucc ⟨m, by omega⟩ := rfl
        rw [h1, Fin.snoc_castSucc]
      simp only [hcast, Fin.snoc_last]
      have hlast : u ⟨m + 1, by omega⟩ = u (Fin.last (m + 1)) :=
        congrArg u (Fin.ext (by simp [Fin.last]))
      have hne : u ⟨m, by omega⟩ ≠ u (Fin.last (m + 1)) :=
        hlast ▸ (mem_hfWords.mp hu).ne_succ (i := m) (by omega)
      have hmem : u ⟨m, by omega⟩ ∈ Finset.univ.erase (u (Fin.last (m + 1))) :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      have hc : ∀ c : α, (if u ⟨m, by omega⟩ = c then 0 else 1) +
          (if c = u ⟨m, by omega⟩ then 1 else 0) = 1 := fun c ↦ by
        by_cases h : c = u ⟨m, by omega⟩ <;> simp [h, eq_comm]
      have hsum_one : ∑ c ∈ Finset.univ.erase (u (Fin.last (m + 1))),
          ((if u ⟨m, by omega⟩ = c then 0 else 1) +
            (if c = u ⟨m, by omega⟩ then 1 else 0)) =
          (Finset.univ.erase (u (Fin.last (m + 1)))).card := by simp [hc]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum_one
      simp only [hmem, ↓reduceIte, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ] at hsum_one
      omega
    rw [Finset.sum_congr rfl hinner2, Finset.sum_const, smul_eq_mul,
      card_hfWords_succ (m + 1) α]
    simp only [show m + 2 + 2 - 3 = m + 1 by omega]; ring
  | succ d hd ih =>
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [sum_hfWords_snoc]
    have hinner : ∀ z ∈ hfWords (m + 1) α,
        ∑ b ∈ Finset.univ.erase (z (Fin.last m)), tau (Fin.snoc (α := fun _ ↦ α) z b) 3 k =
          (Fintype.card α - 1) * tau z 3 k := by
      intro z _
      have hcongr : ∀ b ∈ Finset.univ.erase (z (Fin.last m)),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 3 k = tau z 3 k := fun b _ ↦
        tau_snoc_of_le z b hk (by omega)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih hd]
    rw [show m + 2 - 3 = (m + 1 - 3) + 1 by omega, pow_succ]; ring

/-- Exact sum of `tau a 2 i * tau a 2 j` over `hfWords n α` when `2 ≤ i`, `i + 2 ≤ j`, `j < n`:
`∑ a ∈ hfWords n α, tau a 2 i * tau a 2 j = q * (q - 1) ^ (n - 3)`. -/
theorem sum_tau_two_mul_hfWords {n i j : ℕ} (hi : 2 ≤ i) (hij : i + 2 ≤ j) (hjn : j < n)
    (α : Type*) [Fintype α] [DecidableEq α] :
    ∑ a ∈ hfWords n α, tau a 2 i * tau a 2 j =
      Fintype.card α * (Fintype.card α - 1) ^ (n - 3) := by
  have hj_le : j + 1 ≤ n := hjn
  induction n, hj_le using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [sum_hfWords_snoc]
    have hinner : ∀ z ∈ hfWords (m + 1) α,
        ∑ b ∈ Finset.univ.erase (z (Fin.last m)),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 2 i *
            tau (Fin.snoc (α := fun _ ↦ α) z b) 2 (m + 1) = tau z 2 i := by
      intro z hz
      have hlast : z ⟨(m - 1) + 1, by omega⟩ = z (Fin.last m) :=
        congrArg z (Fin.ext (by simp [Fin.last]; omega))
      have hmem : z ⟨m - 1, by omega⟩ ∈ Finset.univ.erase (z (Fin.last m)) :=
        Finset.mem_erase.mpr ⟨hlast ▸ (mem_hfWords.mp hz).ne_succ (i := m - 1) (by omega),
          Finset.mem_univ _⟩
      have hval : ∀ b ∈ Finset.univ.erase (z (Fin.last m)),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 2 i *
            tau (Fin.snoc (α := fun _ ↦ α) z b) 2 (m + 1) =
              if b = z ⟨m - 1, by omega⟩ then tau z 2 i else 0 := by
        intro b _
        rw [tau_snoc_of_le z b hi (by omega), tau_eq_ite _ (by omega : 2 ≤ m + 1) (by omega)]
        have h1 : (⟨m + 1 - 2, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨m - 1, by omega⟩ :=
          Fin.ext (by simp)
        have h2 : (⟨m + 1 - 2 + 2, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
        by_cases hb : b = z ⟨m - 1, by omega⟩ <;> simp [hb, eq_comm]
      rw [Finset.sum_congr rfl hval, Finset.sum_ite_eq']; simp [hmem]
    rw [Finset.sum_congr rfl hinner, sum_tau_two_hfWords hi (by omega : i < m + 1) α]
    rfl
  | succ d hd ih =>
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [sum_hfWords_snoc]
    have hinner : ∀ z ∈ hfWords (m + 1) α,
        ∑ b ∈ Finset.univ.erase (z (Fin.last m)),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 2 i * tau (Fin.snoc (α := fun _ ↦ α) z b) 2 j =
            (Fintype.card α - 1) * (tau z 2 i * tau z 2 j) := by
      intro z _
      have hcongr : ∀ b ∈ Finset.univ.erase (z (Fin.last m)),
          tau (Fin.snoc (α := fun _ ↦ α) z b) 2 i * tau (Fin.snoc (α := fun _ ↦ α) z b) 2 j =
            tau z 2 i * tau z 2 j := fun b _ ↦ by
        rw [tau_snoc_of_le z b hi (by omega), tau_snoc_of_le z b (by omega) (by omega)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih hd]
    rw [show m + 2 - 3 = (m + 1 - 3) + 1 by omega, pow_succ]; ring

end TauSums

/-! ### Exact average HF ball sizes over `hfWords n α` and Section 5 Erratum -/

section AverageBallSize

private lemma sum_Ico_card_pair_int_ge4 (n : ℕ) (hn : 4 ≤ n) :
    2 * ∑ i ∈ Finset.Ico 2 (n - 2), ∑ _j ∈ Finset.Ico (i + 2) n, (1 : ℤ) =
      ((n : ℤ) - 4) * ((n : ℤ) - 3) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hinner : ∀ i ∈ Finset.Ico 2 (m - 1),
        ∑ _j ∈ Finset.Ico (i + 2) (m + 1), (1 : ℤ) =
          (∑ _j ∈ Finset.Ico (i + 2) m, (1 : ℤ)) + 1 := fun i hi ↦
      Finset.sum_Ico_succ_top (by rw [Finset.mem_Ico] at hi; omega) (fun _ ↦ (1 : ℤ))
    rw [show m + 1 - 2 = m - 1 by omega, Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [show m - 1 = (m - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ m - 2)]
    simp only [Finset.Ico_eq_empty_of_le (show m ≤ (m - 2) + 2 by omega), Finset.sum_empty,
      add_zero, show (m - 2) + 1 - 2 = m - 3 by omega, mul_add, ih]
    push_cast [show 3 ≤ m by omega]; ring

/-- Exact average radius-1 closed HF ball size over `hfWords n α` for `2 ≤ n` and
`3 ≤ Fintype.card α`:
`avgHFBallSize (hfWords n α) 1 = 3 + n * (q - 3) + (n - 2) / (q - 1)`. -/
theorem avgHFBallSize_hfWords_one {n : ℕ} (hn : 2 ≤ n) (α : Type*)
    [Fintype α] [DecidableEq α] (hq : 3 ≤ Fintype.card α) :
    let q : ℝ := Fintype.card α
    avgHFBallSize (hfWords n α) 1 = 3 + (n : ℝ) * (q - 3) + ((n : ℝ) - 2) / (q - 1) := by
  dsimp only; set q := Fintype.card α
  have hne : (hfWords n α).Nonempty := hfWords_nonempty α (by omega)
  have hpos : (0 : ℝ) < ((hfWords n α).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard : (hfWords n α).card = q * (q - 1) ^ (n - 1) := card_hfWords (by omega : 1 ≤ n) α
  have hball : ∀ a ∈ hfWords n α,
      hfBallCard a 1 = 3 + n * (q - 3) + ∑ k ∈ Finset.Ico 2 n, tau a 2 k := by
    intro a ha
    rw [hfBallCard_eq_sum_card_hfSphere, Finset.sum_range_succ, Finset.sum_range_one,
      hfSphere_zero_of_isHFSeq (mem_hfWords.mp ha), Finset.card_singleton,
      card_hfSphere_one (by omega) hq (mem_hfWords.mp ha)]
    ring
  have hsum : ∑ a ∈ hfWords n α, hfBallCard a 1 =
      (hfWords n α).card * (3 + n * (q - 3)) +
        (n - 2) * (q * (q - 1) ^ (n - 2)) := by
    rw [Finset.sum_congr rfl hball, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_comm]
    have htau : ∀ k ∈ Finset.Ico 2 n,
        ∑ a ∈ hfWords n α, tau a 2 k = q * (q - 1) ^ (n - 2) := fun k hk ↦
      sum_tau_two_hfWords (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 α
    rw [Finset.sum_congr rfl htau, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [← mul_right_inj' hpos.ne', card_mul_avgHFBallSize hne 1]
  have hcast := congrArg (Nat.cast (R := ℝ)) hsum
  have hpow : (q - 1) ^ (n - 1) = (q - 1) ^ (n - 2) * (q - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  rw [hcard, hpow] at hcast ⊢
  push_cast [hq, hn, show 1 ≤ q by omega] at hcast ⊢
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [hcast]; field_simp [hq1]

/-- Specialization of `avgHFBallSize_hfWords_one` to DNA alphabets (`Fintype.card α = 4`,
`2 ≤ n`): `avgHFBallSize (hfWords n α) 1 = (4 * n + 7) / 3`. -/
theorem avgHFBallSize_hfWords_one_dna {n : ℕ} (hn : 2 ≤ n) {α : Type*}
    [Fintype α] [DecidableEq α] (hq : Fintype.card α = 4) :
    avgHFBallSize (hfWords n α) 1 = (4 * (n : ℝ) + 7) / 3 := by
  rw [avgHFBallSize_hfWords_one hn α (by omega), hq]; push_cast; ring

/-- Over any alphabet `α` of cardinality `4`, the average radius-2 closed HF ball size over
`hfWords 2 α` is `12`. -/
theorem avgHFBallSize_hfWords_two_dna_len_two {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = 4) :
    avgHFBallSize (hfWords 2 α) 2 = 12 := by
  have hne : (hfWords 2 α).Nonempty := hfWords_nonempty α (by omega)
  have hpos : (0 : ℝ) < ((hfWords 2 α).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hball : ∀ a ∈ hfWords 2 α, (hfBallCard a 2 : ℝ) = 12 := by
    intro a _
    have hnat : hfBallCard a 2 = 12 := by
      rw [hfBallCard_def, hfBall_eq_hfWords_of_le a (by omega : 2 ≤ 2),
        card_hfWords (by omega) α, hq]; norm_num
    exact_mod_cast hnat
  rw [← mul_right_inj' hpos.ne', card_mul_avgHFBallSize hne 2, Finset.sum_congr rfl hball,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Over any alphabet `α` of cardinality `4`, the average radius-2 closed HF ball size over
`hfWords 3 α` is `59 / 3`. -/
theorem avgHFBallSize_hfWords_two_dna_len_three {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = 4) :
    avgHFBallSize (hfWords 3 α) 2 = 59 / 3 := by
  have hne : (hfWords 3 α).Nonempty := hfWords_nonempty α (by omega)
  have hpos : (0 : ℝ) < ((hfWords 3 α).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard : (hfWords 3 α).card = 36 := by rw [card_hfWords (by omega) α, hq]; rfl
  have hball : ∀ a ∈ hfWords 3 α, (hfBallCard a 2 : ℤ) = 20 - (tau a 2 2 : ℤ) := by
    intro a ha
    have ha' := mem_hfWords.mp ha
    have hb : hfBallCard a 2 = 1 + (hfSphere a 1).card + (hfSphere a 2).card := by
      rw [hfBallCard_eq_sum_card_hfSphere, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hfSphere_zero_of_isHFSeq ha', Finset.card_singleton]
    have hs1 := card_hfSphere_one_int (by omega : 1 ≤ 3) ha'
    have hs2 := card_hfSphere_two_int (by omega : 3 ≤ 3) ha'
    dsimp only at hs2; rw [hq] at hs1 hs2
    have hcast : (hfBallCard a 2 : ℤ) = 1 + ((hfSphere a 1).card : ℤ) +
        ((hfSphere a 2).card : ℤ) := by exact_mod_cast hb
    rw [hcast, hs1, hs2]; simp; ring
  have hsum : ∑ a ∈ hfWords 3 α, (hfBallCard a 2 : ℤ) = 708 := by
    rw [Finset.sum_congr rfl hball, Finset.sum_sub_distrib, Finset.sum_const, hcard]
    have htau := sum_tau_two_hfWords (n := 3) (k := 2) (by omega) (by omega) α
    rw [hq] at htau
    have htau_int : ∑ a ∈ hfWords 3 α, (tau a 2 2 : ℤ) = 12 := by exact_mod_cast htau
    rw [htau_int]; norm_num
  rw [← mul_right_inj' hpos.ne', card_mul_avgHFBallSize hne 2, hcard]
  have hsum_real : (∑ a ∈ hfWords 3 α, (hfBallCard a 2 : ℝ)) = 708 := by exact_mod_cast hsum
  rw [hsum_real]; norm_num

/-- For `4 ≤ n` and any alphabet `α` of cardinality `4`, the average radius-2 closed HF ball size
over `hfWords n α` is `(8 / 9) * (n + 2) ^ 2 - 23 / 9`. -/
theorem avgHFBallSize_hfWords_two_dna {n : ℕ} (hn : 4 ≤ n) {α : Type*}
    [Fintype α] [DecidableEq α] (hq : Fintype.card α = 4) :
    avgHFBallSize (hfWords n α) 2 = (8 / 9 : ℝ) * ((n : ℝ) + 2) ^ 2 - 23 / 9 := by
  have hne : (hfWords n α).Nonempty := hfWords_nonempty α (by omega)
  have hpos : (0 : ℝ) < ((hfWords n α).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard : (hfWords n α).card = 36 * 3 ^ (n - 3) := by
    rw [card_hfWords (by omega : 1 ≤ n) α, hq,
      show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
  set M : ℤ := 3 ^ (n - 3)
  have htau2 : ∀ k : ℕ, 2 ≤ k → k < n →
      ∑ a ∈ hfWords n α, (tau a 2 k : ℤ) = 12 * M := fun k hk1 hk2 ↦ by
    have h := sum_tau_two_hfWords hk1 hk2 α
    rw [hq, show n - 2 = (n - 3) + 1 by omega, pow_succ] at h
    have hint := congrArg (Nat.cast (R := ℤ)) h
    push_cast at hint; dsimp only [M]; linarith
  have htau3 : ∀ k : ℕ, 2 ≤ k → k + 1 < n →
      ∑ a ∈ hfWords n α, (tau a 3 k : ℤ) = 8 * M := fun k hk1 hk2 ↦ by
    have h := sum_tau_three_hfWords hk1 hk2 α
    rw [hq] at h
    have hint := congrArg (Nat.cast (R := ℤ)) h
    push_cast at hint; dsimp only [M]; linarith
  have htaumul : ∀ i j : ℕ, 2 ≤ i → i + 2 ≤ j → j < n →
      ∑ a ∈ hfWords n α, (tau a 2 i : ℤ) * (tau a 2 j : ℤ) = 4 * M :=
    fun i j hi hij hj ↦ by
      have h := sum_tau_two_mul_hfWords hi hij hj α
      rw [hq] at h
      have hint := congrArg (Nat.cast (R := ℤ)) h
      simpa [M] using hint
  have hball : ∀ a ∈ hfWords n α,
      (hfBallCard a 2 : ℤ) =
        ((5 + 5 * (n : ℤ) - (∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ))
          - (∑ k ∈ Finset.Ico 2 (n - 1), (tau a 3 k : ℤ)))
          + 2 * ((∑ j ∈ Finset.Ico 3 n, (1 + (tau a 2 j : ℤ)))
              + (∑ i ∈ Finset.Ico 2 (n - 1), (1 + (tau a 2 i : ℤ)))))
          + (∑ i ∈ Finset.Ico 2 (n - 2), ((1 + (tau a 2 i : ℤ)) *
              ∑ j ∈ Finset.Ico (i + 2) n, (1 + (tau a 2 j : ℤ)))) := by
    intro a ha
    have ha' := mem_hfWords.mp ha
    have hb : hfBallCard a 2 = 1 + (hfSphere a 1).card + (hfSphere a 2).card := by
      rw [hfBallCard_eq_sum_card_hfSphere, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hfSphere_zero_of_isHFSeq ha', Finset.card_singleton]
    have hs1 := card_hfSphere_one_int (by omega : 1 ≤ n) ha'
    have hs2 := card_hfSphere_two_int (by omega : 3 ≤ n) ha'
    dsimp only at hs2; rw [hq] at hs1 hs2
    have hcast : (hfBallCard a 2 : ℤ) = 1 + ((hfSphere a 1).card : ℤ) +
        ((hfSphere a 2).card : ℤ) := by exact_mod_cast hb
    rw [hcast, hs1, hs2]; norm_num; ring
  have hs_tau2_all : ∑ a ∈ hfWords n α, ∑ k ∈ Finset.Ico 2 n, (tau a 2 k : ℤ) =
      ((n : ℤ) - 2) * (12 * M) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k hk ↦
      htau2 k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul]; push_cast [show 2 ≤ n by omega]; ring
  have hs_tau3_all : ∑ a ∈ hfWords n α, ∑ k ∈ Finset.Ico 2 (n - 1), (tau a 3 k : ℤ) =
      ((n : ℤ) - 3) * (8 * M) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k hk ↦
      htau3 k (Finset.mem_Ico.mp hk).1 (by have := (Finset.mem_Ico.mp hk).2; omega),
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    push_cast [show 3 ≤ n by omega, show n - 1 - 2 = n - 3 by omega]; ring
  have hs_one_plus : ∀ a₀ b₀ : ℕ, 2 ≤ a₀ → a₀ ≤ b₀ → b₀ ≤ n →
      ∑ a ∈ hfWords n α, ∑ k ∈ Finset.Ico a₀ b₀, (1 + (tau a 2 k : ℤ)) =
        ((b₀ : ℤ) - (a₀ : ℤ)) * (48 * M) := fun a₀ b₀ ha₀ hab hb₀ ↦ by
    rw [Finset.sum_comm]
    have hk_eq : ∀ k ∈ Finset.Ico a₀ b₀,
        ∑ a ∈ hfWords n α, (1 + (tau a 2 k : ℤ)) = 48 * M := fun k hk ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard,
        htau2 k (by have := (Finset.mem_Ico.mp hk).1; omega)
          (by have := (Finset.mem_Ico.mp hk).2; omega), nsmul_eq_mul]
      push_cast; dsimp only [M]; ring
    rw [Finset.sum_congr rfl hk_eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    push_cast [hab]; ring
  have hs_pair :
      ∑ a ∈ hfWords n α, ∑ i ∈ Finset.Ico 2 (n - 2),
        ((1 + (tau a 2 i : ℤ)) * ∑ j ∈ Finset.Ico (i + 2) n, (1 + (tau a 2 j : ℤ))) =
          ((n : ℤ) - 4) * ((n : ℤ) - 3) * (32 * M) := by
    rw [Finset.sum_comm]
    have hi_eq : ∀ i ∈ Finset.Ico 2 (n - 2),
        ∑ a ∈ hfWords n α, ((1 + (tau a 2 i : ℤ)) *
          ∑ j ∈ Finset.Ico (i + 2) n, (1 + (tau a 2 j : ℤ))) =
            ∑ _j ∈ Finset.Ico (i + 2) n, (64 * M) := by
      intro i hi
      have hi1 := (Finset.mem_Ico.mp hi).1
      have hi2 := (Finset.mem_Ico.mp hi).2
      have hmul : ∀ a : Fin n → α,
          (1 + (tau a 2 i : ℤ)) * ∑ j ∈ Finset.Ico (i + 2) n, (1 + (tau a 2 j : ℤ)) =
            ∑ j ∈ Finset.Ico (i + 2) n,
              (1 + (tau a 2 i : ℤ) + (tau a 2 j : ℤ) + (tau a 2 i : ℤ) * (tau a 2 j : ℤ)) :=
        fun a ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hj2 := (Finset.mem_Ico.mp hj).2
      simp only [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
        htau2 i hi1 (by omega), htau2 j (by omega) hj2, htaumul i j hi1 hj1 hj2]
      push_cast; dsimp only [M]; ring
    rw [Finset.sum_congr rfl hi_eq]
    have hfactor : ∑ i ∈ Finset.Ico 2 (n - 2), ∑ _j ∈ Finset.Ico (i + 2) n, (64 * M) =
        (32 * M) * ((2 : ℤ) * ∑ i ∈ Finset.Ico 2 (n - 2),
          ∑ _j ∈ Finset.Ico (i + 2) n, (1 : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, sum_Ico_card_pair_int_ge4 n hn]; ring
  have hsum_int : ∑ a ∈ hfWords n α, (hfBallCard a 2 : ℤ) =
      (32 * ((n : ℤ) + 2) ^ 2 - 92) * M := by
    rw [Finset.sum_congr rfl hball, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_add_distrib, hs_tau2_all, hs_tau3_all,
      hs_one_plus 3 n (by omega) (by omega) le_rfl,
      hs_one_plus 2 (n - 1) le_rfl (by omega) (by omega), hs_pair]
    push_cast [show 1 ≤ n by omega]; dsimp only [M]; ring
  rw [← mul_right_inj' hpos.ne', card_mul_avgHFBallSize hne 2, hcard]
  have hsum_real : (∑ a ∈ hfWords n α, (hfBallCard a 2 : ℝ)) =
      ((32 * ((n : ℤ) + 2) ^ 2 - 92) * M : ℤ) := by exact_mod_cast hsum_int
  rw [hsum_real]; dsimp only [M]; push_cast; ring

/-- For every `4 ≤ n` and alphabet `α` of cardinality `4`, `(8 / 9) * (n + 2) ^ 2 + 235 / 9`
differs from the average radius-2 closed ball size `avgHFBallSize (hfWords n α) 2` by `258 / 9`
(for example, `avgHFBallSize (hfWords 4 (Fin 4)) 2 = 265 / 9`). -/
theorem erratum_avgHFBallSize_two_dna {n : ℕ} (hn : 4 ≤ n) {α : Type*}
    [Fintype α] [DecidableEq α] (hq : Fintype.card α = 4) :
    avgHFBallSize (hfWords n α) 2 ≠ (8 / 9 : ℝ) * ((n : ℝ) + 2) ^ 2 + 235 / 9 ∧
      avgHFBallSize (hfWords 4 (Fin 4)) 2 = 265 / 9 := by
  rw [avgHFBallSize_hfWords_two_dna hn hq,
    avgHFBallSize_hfWords_two_dna (show 4 ≤ 4 by omega) (Fintype.card_fin 4)]
  exact ⟨by linarith, by norm_num⟩

end AverageBallSize

/-! ### Table 1 and Appendix B Tables 2–4 verifications -/

section Tables

/-- Exact dynamic-programming evaluation of `hfSphereEndCard` (`S_{\mathbf{a}}(r; b)`) over
`Fin 4` in `O(n * r * 4)` steps. -/
private def sphereEndDP : {m : ℕ} → (Fin (m + 1) → Fin 4) → ℕ → Fin 4 → ℕ
  | 0, a, 0, b => if a 0 = b then 1 else 0
  | 0, a, 1, b => if a 0 = b then 0 else 1
  | 0, _, _ + 2, _ => 0
  | m + 1, a, 0, b =>
      if a (Fin.last (m + 1)) = b then sphereEndDP (Fin.init a) 0 (Fin.init a (Fin.last m)) else 0
  | m + 1, a, r + 1, b =>
      let r' := if a (Fin.last (m + 1)) = b then r + 1 else r
      ((List.finRange 4).filter (· ≠ b)).map (sphereEndDP (Fin.init a) r') |>.sum

private lemma sum_erase_fin4_eq (b : Fin 4) (f : Fin 4 → ℕ) :
    ∑ c ∈ Finset.univ.erase b, f c = (((List.finRange 4).filter (· ≠ b)).map f).sum := by
  have hset : Finset.univ.erase b = ((List.finRange 4).filter (· ≠ b)).toFinset := by
    ext c; simp
  rw [hset, List.sum_toFinset _ ((List.nodup_finRange 4).filter _)]

private lemma hfSphereEndCard_eq_dp :
    ∀ {m : ℕ} {a : Fin (m + 1) → Fin 4} (_ha : IsHFSeq a) (r : ℕ) (b : Fin 4),
      hfSphereEndCard (Nat.succ_pos m) a r b = sphereEndDP a r b
  | 0, a, ha, 0, b => by
      rw [hfSphereEndCard_def, hfSphere_zero_of_isHFSeq ha, Finset.filter_singleton]
      dsimp only [sphereEndDP]
      by_cases h : a 0 = b <;> simp [h]
  | 0, a, _, 1, b => hfSphereEndCard_one a b
  | 0, a, _, r + 2, b => by
      rw [hfSphereEndCard_def, hfSphere_eq_empty_of_lt a (by omega)]
      simp [sphereEndDP]
  | m + 1, a, ha, 0, b => by
      rw [hfSphereEndCard_def, hfSphere_zero_of_isHFSeq ha, Finset.filter_singleton]
      have hidx : (⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) zero_lt_one⟩ : Fin (m + 2)) =
          Fin.last (m + 1) := rfl
      have hself := hfSphereEndCard_eq_dp ha.init 0 (Fin.init a (Fin.last m))
      rw [hfSphereEndCard_def, hfSphere_zero_of_isHFSeq ha.init, Finset.filter_singleton] at hself
      have hidx0 : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) zero_lt_one⟩ : Fin (m + 1)) =
          Fin.last m := rfl
      simp only [hidx0, ↓reduceIte, Finset.card_singleton] at hself
      dsimp only [sphereEndDP]
      rw [hidx, ← hself]
      by_cases h : a (Fin.last (m + 1)) = b <;> simp [h]
  | m + 1, a, ha, r + 1, b => by
      rw [hfSphereEndCard_step (by omega) (by omega) a b]
      have hidx : (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
      have hpref : prefixWord a (m + 1 + 1 - 1) (by omega) = Fin.init a := prefixWord_eq_init a
      rw [hidx, hpref]
      dsimp only [sphereEndDP]
      by_cases h : a (Fin.last (m + 1)) = b
      · simp only [h, ↓reduceIte]
        rw [← sum_erase_fin4_eq]
        exact Finset.sum_congr rfl fun c _ ↦ hfSphereEndCard_eq_dp ha.init (r + 1) c
      · simp only [h, ↓reduceIte, Nat.add_sub_cancel]
        rw [← sum_erase_fin4_eq]
        exact Finset.sum_congr rfl fun c _ ↦ hfSphereEndCard_eq_dp ha.init r c

/-- Fast `O(n * r)` evaluation of `(hfSphere a r).card` via `sphereEndDP`. -/
private def hfSphereCardDP {m : ℕ} (a : Fin (m + 1) → Fin 4) (r : ℕ) : ℕ :=
  ((List.finRange 4).map (sphereEndDP a r)).sum

private lemma hfSphere_card_eq_dp {m : ℕ} {a : Fin (m + 1) → Fin 4} (ha : IsHFSeq a) (r : ℕ) :
    (hfSphere a r).card = hfSphereCardDP a r := by
  rw [card_hfSphere_eq_sum_hfSphereEndCard (Nat.succ_pos m) a r]
  have huniv : (Finset.univ : Finset (Fin 4)) = (List.finRange 4).toFinset := by ext c; simp
  rw [Finset.sum_congr rfl fun b _ ↦ hfSphereEndCard_eq_dp ha r b, huniv,
    List.sum_toFinset _ (List.nodup_finRange 4)]
  rfl

/-- Constructive duplicate-free list of all HF words of length `n` over `Fin 4`. -/
private def hfWordsList : (n : ℕ) → List (Fin n → Fin 4)
  | 0 => [Fin.elim0]
  | 1 => (List.finRange 4).map fun b _ ↦ b
  | m + 2 =>
      (hfWordsList (m + 1)).flatMap fun z ↦
        ((List.finRange 4).filter fun b ↦ z (Fin.last m) ≠ b).map
          (Fin.snoc (α := fun _ ↦ Fin 4) z)

private lemma nodup_hfWordsList : ∀ n : ℕ, (hfWordsList n).Nodup
  | 0 => by simp [hfWordsList]
  | 1 => (List.nodup_finRange 4).map fun a b h ↦ congrFun h 0
  | m + 2 => by
      rw [hfWordsList, List.nodup_flatMap]
      refine ⟨fun z _ ↦ ((List.nodup_finRange 4).filter _).map (snoc_inj_word z), ?_⟩
      refine (nodup_hfWordsList (m + 1)).pairwise_of_forall_ne fun z₁ _ z₂ _ hne w hw₁ hw₂ ↦ ?_
      rcases List.mem_map.mp hw₁ with ⟨b₁, _, rfl⟩
      rcases List.mem_map.mp hw₂ with ⟨b₂, _, heq⟩
      have hinit : Fin.init (Fin.snoc z₁ b₁ : Fin (m + 2) → Fin 4) =
          Fin.init (Fin.snoc z₂ b₂ : Fin (m + 2) → Fin 4) := congrArg Fin.init heq.symm
      simp only [Fin.init_snoc] at hinit; exact hne hinit

private lemma mem_hfWordsList_iff : ∀ {n : ℕ} (w : Fin n → Fin 4),
    w ∈ hfWordsList n ↔ IsHFSeq w
  | 0, w => by
      simp only [hfWordsList, List.mem_singleton, isHFSeq_zero, iff_true]
      ext i; exact Fin.elim0 i
  | 1, w => by
      simp only [hfWordsList, List.mem_map, List.mem_finRange, true_and, isHFSeq_one, iff_true]
      exact ⟨w 0, by ext i; fin_cases i; rfl⟩
  | m + 2, w => by
      simp only [hfWordsList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨z, hz, b, hne, rfl⟩
        exact (isHFSeq_snoc_iff z b).mpr ⟨(mem_hfWordsList_iff z).mp hz, hne⟩
      · intro hw
        have hsnoc : IsHFSeq (Fin.snoc (Fin.init w) (w (Fin.last (m + 1)))) := by
          simpa only [Fin.snoc_init_self] using hw
        rcases (isHFSeq_snoc_iff (Fin.init w) (w (Fin.last (m + 1)))).mp hsnoc with ⟨hinit, hne⟩
        exact ⟨Fin.init w, (mem_hfWordsList_iff _).mpr hinit, w (Fin.last (m + 1)), hne,
          Fin.snoc_init_self w⟩

private lemma filter_hfWords_card_eq_countP {n : ℕ} (p : (Fin n → Fin 4) → Bool) :
    ((hfWords n (Fin 4)).filter fun a ↦ p a = true).card = (hfWordsList n).countP p := by
  have htoFinset : (hfWordsList n).toFinset = hfWords n (Fin 4) := by
    ext w; simp [mem_hfWordsList_iff]
  rw [← htoFinset, ← List.toFinset_filter, List.card_toFinset,
    ((nodup_hfWordsList n).filter _).dedup, List.countP_eq_length_filter]

/-- Over `Fin 4` at `(n, d) = (5, 4)`, `minHFBallSize 5 ((4 - 1) / 2) (Fin 4) = 8`, so the
sphere-packing quotient `⌊4 * 3 ^ (5 - 1) / minHFBallSize 5 ((4 - 1) / 2) (Fin 4)⌋` equals `40`
(`40 ≠ 8`). -/
theorem erratum_table1_n5_d4 :
    minHFBallSize 5 ((4 - 1) / 2) (Fin 4) = 8 ∧
      Nat.floor (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) /
        (minHFBallSize 5 ((4 - 1) / 2) (Fin 4) : ℝ)) = 40 ∧
      (40 : ℕ) ≠ 8 := by
  have hmin : minHFBallSize 5 ((4 - 1) / 2) (Fin 4) = 8 := by
    change minHFBallSize 5 1 (Fin 4) = 8
    rw [minHFBallSize_one (by omega) (Fin 4) (by decide)]; decide
  refine ⟨hmin, ?_, by decide⟩
  rw [hmin, Nat.floor_eq_iff (by positivity)]; norm_num

/-- Over `Fin 4` at block length `n = 5`, evaluates the sphere-packing floor bounds and
Gilbert–Varshamov ceiling bounds using `minHFBallSize 5 1 (Fin 4)`, `maxHFBallSize 5 1 (Fin 4)`,
and the radius-1 and radius-2 average closed ball sizes over `hfWords 5 (Fin 4)`. -/
theorem table1_dna_bounds_len_five :
    let U1 := avgHFBallSize (hfWords 5 (Fin 4)) 1
    let U2 := avgHFBallSize (hfWords 5 (Fin 4)) 2
    Nat.floor (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / (minHFBallSize 5 1 (Fin 4) : ℝ)) = 40 ∧
      Nat.floor (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / U1) = 36 ∧
      Nat.floor (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / U2) = 7 ∧
      Nat.ceil (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / (maxHFBallSize 5 1 (Fin 4) : ℝ)) = 30 ∧
      Nat.ceil (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / U1) = 36 ∧
      Nat.ceil (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / U2) = 8 := by
  have hmin : minHFBallSize 5 1 (Fin 4) = 8 := by
    rw [minHFBallSize_one (by omega) (Fin 4) (by decide)]; decide
  have hmax : maxHFBallSize 5 1 (Fin 4) = 11 := by
    rw [maxHFBallSize_one (by omega) (Fin 4) (by decide)]; decide
  have hU1 : avgHFBallSize (hfWords 5 (Fin 4)) 1 = 9 := by
    rw [avgHFBallSize_hfWords_one_dna (by omega) (Fintype.card_fin 4)]; norm_num
  have hU2 : avgHFBallSize (hfWords 5 (Fin 4)) 2 = 369 / 9 := by
    rw [avgHFBallSize_hfWords_two_dna (by omega) (Fintype.card_fin 4)]; norm_num
  dsimp only; rw [hmin, hmax, hU1, hU2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.floor_eq_iff (by positivity)]; norm_num
  · rw [Nat.floor_eq_iff (by positivity)]; norm_num
  · rw [Nat.floor_eq_iff (by positivity)]; norm_num
  · rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  · rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  · rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

private lemma prof5_eq_dp {a : Fin 5 → Fin 4} (ha : IsHFSeq a) :
    ((hfSphere a 1).card, (hfSphere a 2).card, (hfSphere a 3).card,
      (hfSphere a 4).card, (hfSphere a 5).card) =
      (hfSphereCardDP a 1, hfSphereCardDP a 2, hfSphereCardDP a 3,
        hfSphereCardDP a 4, hfSphereCardDP a 5) := by
  simp only [hfSphere_card_eq_dp ha]

/-- Over `Fin 4` at length `5`, the period-3 sequence `![0, 1, 2, 0, 1]` and period-2 sequence
`![0, 1, 0, 1, 0]` have radius-`(1, 2, 3, 4, 5)` HF sphere-size profiles `(7, 29, 79, 127, 81)` and
`(10, 36, 74, 104, 99)`, respectively. -/
theorem table2_dna_extremal_len5 :
    let prof (a : Fin 5 → Fin 4) : ℕ × ℕ × ℕ × ℕ × ℕ :=
      ((hfSphere a 1).card, (hfSphere a 2).card, (hfSphere a 3).card,
        (hfSphere a 4).card, (hfSphere a 5).card)
    prof ![0, 1, 2, 0, 1] = (7, 29, 79, 127, 81) ∧
      prof ![0, 1, 0, 1, 0] = (10, 36, 74, 104, 99) := by
  dsimp only
  rw [prof5_eq_dp (by rw [isHFSeq_iff]; decide), prof5_eq_dp (by rw [isHFSeq_iff]; decide)]
  exact ⟨by decide, by decide⟩

/-- Partition of `hfWords 4 (Fin 4)` by radius-`(1, 2, 3, 4)` HF sphere-size profile into four
classes `(6, 21, 44, 36)`, `(6, 22, 42, 37)`, `(7, 22, 39, 39)`, and `(8, 22, 36, 41)` of
cardinalities `24, 24, 48, 12` (summing to `108`). -/
theorem table3_dna_len4_profiles :
    let prof (a : Fin 4 → Fin 4) : ℕ × ℕ × ℕ × ℕ :=
      ((hfSphere a 1).card, (hfSphere a 2).card, (hfSphere a 3).card, (hfSphere a 4).card)
    ((hfWords 4 (Fin 4)).filter fun a ↦ prof a = (6, 21, 44, 36)).card = 24 ∧
      ((hfWords 4 (Fin 4)).filter fun a ↦ prof a = (6, 22, 42, 37)).card = 24 ∧
      ((hfWords 4 (Fin 4)).filter fun a ↦ prof a = (7, 22, 39, 39)).card = 48 ∧
      ((hfWords 4 (Fin 4)).filter fun a ↦ prof a = (8, 22, 36, 41)).card = 12 := by
  dsimp only
  have hconv : ∀ p : ℕ × ℕ × ℕ × ℕ,
      ((hfWords 4 (Fin 4)).filter fun a ↦
        ((hfSphere a 1).card, (hfSphere a 2).card, (hfSphere a 3).card,
          (hfSphere a 4).card) = p).card =
      (hfWordsList 4).countP fun a ↦
        decide ((hfSphereCardDP a 1, hfSphereCardDP a 2, hfSphereCardDP a 3,
          hfSphereCardDP a 4) = p) := fun p ↦ by
    have hfilt : ((hfWords 4 (Fin 4)).filter fun a ↦
        ((hfSphere a 1).card, (hfSphere a 2).card, (hfSphere a 3).card,
          (hfSphere a 4).card) = p) =
        ((hfWords 4 (Fin 4)).filter fun a ↦
          decide ((hfSphereCardDP a 1, hfSphereCardDP a 2, hfSphereCardDP a 3,
            hfSphereCardDP a 4) = p) = true) := by
      refine Finset.filter_congr fun a ha ↦ ?_
      simp [hfSphere_card_eq_dp (mem_hfWords.mp ha)]
    rw [hfilt, filter_hfWords_card_eq_countP]
  rw [hconv, hconv, hconv, hconv]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact radius-`(1, 2, 3, 4, 5)` HF sphere-size profiles for representatives of the ten profile
classes in `hfWords 5 (Fin 4)`. -/
theorem table4_dna_len5_representatives :
    let prof (a : Fin 5 → Fin 4) : ℕ × ℕ × ℕ × ℕ × ℕ :=
      ((hfSphere a 1).card, (hfSphere a 2).card, (hfSphere a 3).card,
        (hfSphere a 4).card, (hfSphere a 5).card)
    prof ![0, 1, 2, 0, 1] = (7, 29, 79, 127, 81) ∧
      prof ![0, 1, 2, 0, 3] = (7, 30, 79, 124, 83) ∧
      prof ![0, 1, 2, 3, 0] = (7, 31, 80, 119, 86) ∧
      prof ![0, 1, 0, 2, 1] = (8, 31, 79, 117, 88) ∧
      prof ![0, 1, 0, 2, 3] = (8, 32, 79, 114, 90) ∧
      prof ![0, 1, 2, 1, 3] = (8, 33, 76, 117, 89) ∧
      prof ![0, 1, 2, 1, 0] = (8, 33, 77, 115, 90) ∧
      prof ![0, 1, 0, 1, 2] = (9, 34, 76, 110, 94) ∧
      prof ![0, 1, 0, 2, 0] = (9, 34, 77, 108, 95) ∧
      prof ![0, 1, 0, 1, 0] = (10, 36, 74, 104, 99) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [prof5_eq_dp (by rw [isHFSeq_iff]; decide)]; decide)

end Tables

/-! ### Run-length `t ≥ 2` homopolymer generalization -/

section RunLengthGeneralization

/-- A sequence `z : Fin n → α` is free from homopolymers of run-length `ℓ ≥ t` if no `t`
consecutive coordinates are all equal (for `t = 2`, this coincides with `IsHFSeq`). -/
def IsRunFreeSeq {n : ℕ} {α : Type*} (t : ℕ) (z : Fin n → α) : Prop :=
  ∀ i : Fin n, ∀ h : i.1 + t ≤ n, ¬ ∀ k : Fin t,
    z ⟨i.1 + k.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.2 i.1) h⟩ = z i

/-- Equivalence between `IsHFSeq z` and `IsRunFreeSeq 2 z`. -/
theorem isHFSeq_iff_isRunFreeSeq_two {n : ℕ} {α : Type*} (z : Fin n → α) :
    IsHFSeq z ↔ IsRunFreeSeq 2 z := by
  rw [isHFSeq_iff]
  constructor
  · intro hz i hi hall
    exact hz i (by omega) (hall ⟨1, by omega⟩).symm
  · intro hr i hi heq
    apply hr i (by omega)
    intro k; fin_cases k
    · exact congrArg z (Fin.ext (by simp))
    · exact heq.symm

/-- Monotonicity in run-length threshold: for `2 ≤ t`, every homopolymer free sequence is free
from homopolymers of run-length `≥ t`. -/
theorem IsHFSeq.isRunFreeSeq {n : ℕ} {α : Type*} {z : Fin n → α} (hz : IsHFSeq z)
    {t : ℕ} (ht : 2 ≤ t) : IsRunFreeSeq t z := by
  intro i hi hall
  exact (isHFSeq_iff.mp hz i (by omega)) (hall ⟨1, by omega⟩).symm

/-- An `(n, M, d)_q` code whose codewords are free from homopolymers of run-length `≥ t`. -/
def IsRunFreeCode {n : ℕ} {α : Type*} [DecidableEq α]
    (t d : ℕ) (C : Finset (Fin n → α)) : Prop :=
  (∀ c ∈ C, IsRunFreeSeq t c) ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂

/-- Maximum cardinality of a length-`n`, minimum-distance-`d` code free from homopolymers of
run-length `≥ t`. -/
noncomputable def maxRunFreeCodeCard (n t d : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] : ℕ := by
  classical
  exact (Finset.univ.filter fun C : Finset (Fin n → α) ↦ IsRunFreeCode t d C).sup Finset.card

/-- For `2 ≤ t`, every `(n, M, d)_q` HF code is a run-length-`t`-free code, so
`maxHFCodeCard n d α ≤ maxRunFreeCodeCard n t d α`. -/
theorem maxHFCodeCard_le_maxRunFreeCodeCard {n t d : ℕ} (ht : 2 ≤ t) (α : Type*)
    [Fintype α] [DecidableEq α] :
    maxHFCodeCard n d α ≤ maxRunFreeCodeCard n t d α := by
  classical
  obtain ⟨C, hCmax, hcard⟩ := exists_isMaximalHFCode_card_eq_maxHFCodeCard n d α
  rcases isHFCode_iff.mp (isMaximalHFCode_iff.mp hCmax).1 with ⟨hhf, hdist⟩
  rw [← hcard]; unfold maxRunFreeCodeCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ C, fun c hc ↦ (hhf c hc).isRunFreeSeq ht, hdist⟩)

/-- For `1 ≤ n`, `1 ≤ d`, `2 ≤ t`, and `2 ≤ Fintype.card α`, the unrestricted HF Gilbert–Varshamov
ceiling bound also lower-bounds `maxRunFreeCodeCard n t d α`. -/
theorem lowerBound1_runFree {n t d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (ht : 2 ≤ t)
    {α : Type*} [Fintype α] [DecidableEq α] (hq : 2 ≤ Fintype.card α) :
    Nat.ceil (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) /
      (maxHFBallSize n (d - 1) α : ℝ)) ≤ maxRunFreeCodeCard n t d α :=
  (lowerBound1 hn hd hq).trans (maxHFCodeCard_le_maxRunFreeCodeCard ht α)

end RunLengthGeneralization

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness** on DNA alphabet `Fin 4` at block length `n = 5`
and minimum distance `d = 3`: exhibits a nontrivial inclusion-maximal `(5, M, 3)_4` HF code `C`
simultaneously inhabiting all extremal code families (`cmin`, `cmax`, and positive average ball
sizes `U₁, U₂ > 0`) so that all sphere-packing and Gilbert–Varshamov bounds apply non-vacuously on a
single intended-domain object. -/
theorem joint_nonvacuity_dna_five_three :
    ∃ (C : Finset (Fin 5 → Fin 4)) (cmin cmax : Fin 5 → Fin 4) (U₁ U₂ : ℝ),
      IsMaximalHFCode 3 C ∧ (C : Set (Fin 5 → Fin 4)).Nontrivial ∧
        cmin ∈ C ∧ cmax ∈ C ∧
        (∀ c ∈ C, hfBallCard cmin 1 ≤ hfBallCard c 1) ∧
        (∀ c ∈ C, hfBallCard c 2 ≤ hfBallCard cmax 2) ∧
        0 < U₁ ∧ avgHFBallSize C 1 = U₁ ∧
        0 < U₂ ∧ avgHFBallSize C 2 = U₂ ∧
        Nat.ceil (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / (maxHFBallSize 5 2 (Fin 4) : ℝ)) ≤
          maxHFCodeCard 5 3 (Fin 4) ∧
        maxHFCodeCard 5 3 (Fin 4) ≤
          Nat.floor (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / (minHFBallSize 5 1 (Fin 4) : ℝ)) ∧
        Nat.ceil (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / U₂) ≤
          maxHFCodeCardWithAvg 5 3 2 (Fin 4) U₂ ∧
        maxHFCodeCardWithAvg 5 3 1 (Fin 4) U₁ ≤
          Nat.floor (((4 * 3 ^ (5 - 1) : ℕ) : ℝ) / U₁) := by
  obtain ⟨C, hCmax, hcard⟩ := exists_isMaximalHFCode_card_eq_maxHFCodeCard 5 3 (Fin 4)
  have hC := (isMaximalHFCode_iff.mp hCmax).1
  have hlb := dna_lowerBound1 (n := 5) (d := 3) (by omega) (by omega) (Fintype.card_fin 4)
  have hub := dna_upperBound1 (n := 5) (d := 3) (by omega) (Fintype.card_fin 4)
  have h2_le : 2 ≤ maxHFCodeCard 5 3 (Fin 4) := by
    let x : Fin 5 → Fin 4 := ![0, 1, 0, 1, 0]
    let y : Fin 5 → Fin 4 := ![1, 0, 1, 0, 1]
    have hpair : IsHFCode 3 ({x, y} : Finset (Fin 5 → Fin 4)) := by
      refine isHFCode_iff.mpr ⟨fun c hc ↦ ?_, fun a ha b hb hab ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> rw [isHFSeq_iff] <;> decide
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | decide
    have hc2 : ({x, y} : Finset (Fin 5 → Fin 4)).card = 2 := by decide
    exact hc2 ▸ hpair.card_le_maxHFCodeCard
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hCnt : (C : Set (Fin 5 → Fin 4)).Nontrivial :=
    Finset.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨cmin, hcmin, hmin⟩ := exists_mem_hfBallCard_min hCne 1
  obtain ⟨cmax1, hcmax1, hmax1⟩ := exists_mem_hfBallCard_max hCne 1
  obtain ⟨cmin2, hcmin2, hmin2⟩ := exists_mem_hfBallCard_min hCne 2
  obtain ⟨cmax, hcmax, hmax⟩ := exists_mem_hfBallCard_max hCne 2
  let U₁ := avgHFBallSize C 1
  let U₂ := avgHFBallSize C 2
  have hU₁ : 0 < U₁ := by
    have hmin_pos := one_le_hfBallCard_of_isHFSeq ((isHFCode_iff.mp hC).1 cmin hcmin) 1
    have hle := (bound_inequality hC hCne hcmin hcmax1 hmin hmax1).2.1
    have : (1 : ℝ) ≤ (hfBallCard cmin 1 : ℝ) := by exact_mod_cast hmin_pos
    linarith
  have hU₂ : 0 < U₂ := by
    have hmin_pos := one_le_hfBallCard_of_isHFSeq ((isHFCode_iff.mp hC).1 cmin2 hcmin2) 2
    have hle := (bound_inequality hC hCne hcmin2 hcmax hmin2 hmax).2.1
    have : (1 : ℝ) ≤ (hfBallCard cmin2 2 : ℝ) := by exact_mod_cast hmin_pos
    linarith
  refine ⟨C, cmin, cmax, U₁, U₂, hCmax, hCnt, hcmin, hcmax, hmin, hmax,
    hU₁, rfl, hU₂, rfl, hlb, hub,
    dna_lowerBound3_of_exists_maximal (n := 5) (d := 3) (by omega) (by omega)
      (Fintype.card_fin 4) hU₂ hCmax hCne rfl,
    dna_upperBound3 (n := 5) (d := 3) (by omega) (Fintype.card_fin 4) hU₁⟩

end NonVacuity

end Papers.arxiv_2305_10741
