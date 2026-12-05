module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Yeeka Yau, "An
   artificial neural network approach to finding the key length of the Vigenère cipher",
   arXiv:2312.09956, https://arxiv.org/abs/2312.09956. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09956.Defs
public import Mathlib.Data.Nat.GCD.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Babbage–Kasiski Test and Index of Coincidence (`arXiv:2312.09956`)

Formalizes the classical cryptanalytic tests reviewed in Sections 2.1–2.2 of Millichap and Yau
(`arXiv:2312.09956`):

* Babbage–Kasiski repeated `n`-gram alignment and GCD divisibility (§2.1, `main.tex:108–114`).
* Friedman's Index of Coincidence `IC(ℳ)` (Equation (1), `main.tex:122`), its exact distinct-pair
  probability interpretation (`main.tex:120`), shift and monoalphabetic-substitution invariance
  (`main.tex:131`), Cauchy–Schwarz lower bound, average coset IC (Table 1 item 9 / Table 4 item 7),
  and Friedman's English key-length estimate (Equation (2), `main.tex:128`).
-/

public section

namespace Papers.arxiv_2312_09956

/-- Predicate asserting that a text `M` contains an identical `n`-gram starting at distinct
positions `i₁ < i₂` (§2.1, `main.tex:111`). -/
def HasRepeatedNGram {N : ℕ} (M : Fin N → ZMod 26) (n : ℕ) (i₁ i₂ : Fin N) : Prop :=
  ∃ hlt : i₁.1 < i₂.1, ∃ hbound : i₂.1 + n ≤ N,
    ∀ r : Fin n, M ⟨i₁.1 + r.1, by omega⟩ = M ⟨i₂.1 + r.1, by omega⟩

/-- Characterization of `HasRepeatedNGram`. -/
theorem hasRepeatedNGram_iff {N : ℕ} (M : Fin N → ZMod 26) (n : ℕ) (i₁ i₂ : Fin N) :
    HasRepeatedNGram M n i₁ i₂ ↔
      ∃ hlt : i₁.1 < i₂.1, ∃ hbound : i₂.1 + n ≤ N,
        ∀ r : Fin n, M ⟨i₁.1 + r.1, by omega⟩ = M ⟨i₂.1 + r.1, by omega⟩ := by
  rfl

/-- Whether `M` contains at least one repeated trigram (`n = 3`) or quadgram (`n = 4`)
(Table 1 items 2 & 10, `main.tex:292,300,313`). -/
def hasRepeatedSeq {N : ℕ} (M : Fin N → ZMod 26) : Prop :=
  ∃ i₁ i₂ : Fin N, HasRepeatedNGram M 3 i₁ i₂ ∨ HasRepeatedNGram M 4 i₁ i₂

/-- Repeated `n`-grams are invariant under any monoalphabetic substitution `σ`. -/
theorem hasRepeatedNGram_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26)) (M : Fin N → ZMod 26)
    (n : ℕ) (i₁ i₂ : Fin N) :
    HasRepeatedNGram (σ ∘ M) n i₁ i₂ ↔ HasRepeatedNGram M n i₁ i₂ := by
  simp only [HasRepeatedNGram, Function.comp_apply, σ.injective.eq_iff]

/-- Presence of repeated 3/4-grams is invariant under monoalphabetic Caesar shifts. -/
theorem hasRepeatedSeq_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    hasRepeatedSeq (caesarShift s M) ↔ hasRepeatedSeq M := by
  rw [caesarShift_eq_comp_addRight]
  simp only [hasRepeatedSeq, hasRepeatedNGram_comp_equiv]

/-- Babbage–Kasiski alignment theorem (§2.1, `main.tex:111`): if a plaintext `M` has a repeated
`n`-gram at positions `i₁ < i₂` whose separation `i₂ - i₁` is a multiple of the key length `k`,
then the Vigenère ciphertext preserves that repeated `n`-gram at `(i₁, i₂)`. -/
theorem babbage_kasiski_repetition {N k n : ℕ} (hk : 0 < k) (M : Fin N → ZMod 26)
    (key : Fin k → ZMod 26) {i₁ i₂ : Fin N} (hrep : HasRepeatedNGram M n i₁ i₂)
    (hdvd : k ∣ i₂.1 - i₁.1) :
    HasRepeatedNGram (vigenereEncrypt hk M key) n i₁ i₂ := by
  rcases hrep with ⟨hlt, hbound, hmatch⟩
  refine ⟨hlt, hbound, fun r ↦ ?_⟩
  simp only [vigenereEncrypt_apply]
  rw [hmatch r]
  congr 2
  apply Fin.ext
  change (i₁.1 + r.1) % k = (i₂.1 + r.1) % k
  rcases hdvd with ⟨q, hq⟩
  have hi2 : i₂.1 + r.1 = (i₁.1 + r.1) + k * q := by omega
  rw [hi2, Nat.add_mul_mod_self_left]

/-- Babbage–Kasiski GCD theorem (§2.1, `main.tex:111`): for any finite set `P` of key-aligned
repeated `n`-gram index pairs in a plaintext `M`, every pair in `P` remains a repeated `n`-gram
in the Vigenère ciphertext `vigenereEncrypt hk M key`, and the true key length `k` divides the
greatest common divisor of all observed separation distances `i₂ - i₁` across `P`. -/
theorem babbage_kasiski_gcd_dvd {N k n : ℕ} (hk : 0 < k) (M : Fin N → ZMod 26)
    (key : Fin k → ZMod 26) (P : Finset (Fin N × Fin N))
    (hP : ∀ p ∈ P, HasRepeatedNGram M n p.1 p.2 ∧ k ∣ p.2.1 - p.1.1) :
    (∀ p ∈ P, HasRepeatedNGram (vigenereEncrypt hk M key) n p.1 p.2) ∧
      k ∣ P.gcd (fun p ↦ p.2.1 - p.1.1) :=
  ⟨fun p hp ↦ babbage_kasiski_repetition hk M key (hP p hp).1 (hP p hp).2,
    Finset.dvd_gcd fun p hp ↦ (hP p hp).2⟩

/-- Index of Coincidence `IC(ℳ)` of a text `M` of length `N` over `ZMod 26`
(§2.2 Equation (1), `main.tex:122`):
`IC(ℳ) = (∑_{a} f_a (f_a - 1)) / (N (N - 1))`. -/
noncomputable def indexOfCoincidence {N : ℕ} (M : Fin N → ZMod 26) : ℝ :=
  (∑ a : ZMod 26, (letterCount M a : ℝ) * ((letterCount M a : ℝ) - 1)) /
    ((N : ℝ) * ((N : ℝ) - 1))

/-- Average Index of Coincidence across the `m` cosets of `M`
(§2.2 `main.tex:131`; Table 1 item 9 / Table 4 item 7, `main.tex:299,399`). -/
noncomputable def avgCosetIC {N : ℕ} (M : Fin N → ZMod 26) (m : ℕ) : ℝ :=
  (∑ j : Fin m, indexOfCoincidence (coset M m j)) / (m : ℝ)

private theorem card_distinct_matching_pairs {N : ℕ} (M : Fin N → ZMod 26) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2)).card =
      ∑ a : ZMod 26, letterCount M a * (letterCount M a - 1) := by
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2))
    (t := (Finset.univ : Finset (ZMod 26)))
    (f := fun p ↦ M p.1) (fun _ _ ↦ Finset.mem_univ _)
  rw [hfiber]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ M i = a)
  have hS : S.card = letterCount M a := (letterCount_eq_card M a).symm
  have hset :
      (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2)).filter
          (fun p ↦ M p.1 = a) =
        S.offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, S]
    constructor
    · rintro ⟨⟨hne, heq⟩, hi⟩
      exact ⟨hi, heq.symm.trans hi, hne⟩
    · rintro ⟨hi, hj, hne⟩
      exact ⟨⟨hne, hi.trans hj.symm⟩, hi⟩
  rw [hset, Finset.offDiag_card, hS, Nat.mul_sub_left_distrib, mul_one]

/-- Probabilistic interpretation of the Index of Coincidence (§2.2, `main.tex:120`):
for `N ≥ 2`, `IC(ℳ)` is the exact probability that two distinct positions chosen uniformly at
random from `ℳ` carry the same letter. -/
theorem indexOfCoincidence_eq_prob_distinct_pairs {N : ℕ} (M : Fin N → ZMod 26) :
    indexOfCoincidence M =
      ((Finset.univ.filter
          (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2)).card : ℝ) /
        ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [indexOfCoincidence, card_distinct_matching_pairs]
  congr 1
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases Nat.eq_zero_or_pos (letterCount M a) with h0 | hpos
  · simp [h0]
  · rw [Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one]

/-- For every text `M`, `0 ≤ IC(ℳ)`. -/
theorem indexOfCoincidence_nonneg {N : ℕ} (M : Fin N → ZMod 26) :
    0 ≤ indexOfCoincidence M := by
  rw [indexOfCoincidence_eq_prob_distinct_pairs]
  rcases lt_or_ge N 2 with hlt | hge
  · have hden : (N : ℝ) * ((N : ℝ) - 1) = 0 := by
      have h01 : N = 0 ∨ N = 1 := by omega
      rcases h01 with rfl | rfl <;> norm_num
    rw [hden, div_zero]
  · have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
      have hN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hge
      nlinarith
    exact div_nonneg (Nat.cast_nonneg _) hden.le

/-- For every text `M`, `IC(ℳ) ≤ 1`. -/
theorem indexOfCoincidence_le_one {N : ℕ} (M : Fin N → ZMod 26) :
    indexOfCoincidence M ≤ 1 := by
  rw [indexOfCoincidence_eq_prob_distinct_pairs]
  rcases lt_or_ge N 2 with hlt | hge
  · have hden : (N : ℝ) * ((N : ℝ) - 1) = 0 := by
      have h01 : N = 0 ∨ N = 1 := by omega
      rcases h01 with rfl | rfl <;> norm_num
    rw [hden, div_zero]
    norm_num
  · have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
      have hN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hge
      nlinarith
    rw [div_le_one hden]
    have hsub :
        Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2) ⊆
          (Finset.univ : Finset (Fin N)).offDiag := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag] at hp ⊢
      exact hp.1
    have hcard :
        (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2)).card ≤
          N * (N - 1) := by
      calc
        _ ≤ ((Finset.univ : Finset (Fin N)).offDiag).card := Finset.card_le_card hsub
        _ = N * N - N := by simp [Finset.offDiag_card]
        _ = N * (N - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hcast :
        ((Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2)).card : ℝ) ≤
          ((N * (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hN1 : 1 ≤ N := by omega
    rwa [Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_one] at hcast

/-- For a text of length `N ≥ 2`, `IC(ℳ) = 1` if and only if all letters of `ℳ` are identical. -/
theorem indexOfCoincidence_eq_one_iff {N : ℕ} (hN : 2 ≤ N) (M : Fin N → ZMod 26) :
    indexOfCoincidence M = 1 ↔ ∀ i j : Fin N, M i = M j := by
  rw [indexOfCoincidence_eq_prob_distinct_pairs]
  have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  rw [div_eq_one_iff_eq hden.ne']
  have hN1 : 1 ≤ N := by omega
  have hden_nat : ((N : ℝ) * ((N : ℝ) - 1)) = ((N * (N - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_one]
  rw [hden_nat, Nat.cast_inj]
  have hoff : ((Finset.univ : Finset (Fin N)).offDiag).card = N * (N - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.mul_sub_left_distrib, mul_one]
  have hsub :
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2) ⊆
        (Finset.univ : Finset (Fin N)).offDiag := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag] at hp ⊢
    exact hp.1
  rw [← hoff]
  constructor
  · intro hcard i j
    have heq :
        Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ M p.1 = M p.2) =
          (Finset.univ : Finset (Fin N)).offDiag :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    by_cases hij : i = j
    · rw [hij]
    · have hmem : (i, j) ∈ (Finset.univ : Finset (Fin N)).offDiag := by
        simp [hij]
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2.2
  · intro hconst
    congr 1
    apply Finset.Subset.antisymm hsub
    intro p hp
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hconst p.1 p.2⟩

/-- Cauchy–Schwarz lower bound on the Index of Coincidence for texts of length `N ≥ 2`:
`IC(ℳ) ≥ (N / 26 - 1) / (N - 1)` (approaching `1 / 26 ≈ 0.0385` for large `N`). -/
theorem indexOfCoincidence_cauchy_schwarz_lower_bound {N : ℕ} (hN : 2 ≤ N)
    (M : Fin N → ZMod 26) :
    ((N : ℝ) / 26 - 1) / ((N : ℝ) - 1) ≤ indexOfCoincidence M := by
  rw [indexOfCoincidence]
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hsum : (∑ a : ZMod 26, (letterCount M a : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_letterCount M
  have hcs : (N : ℝ) ^ 2 ≤ 26 * ∑ a : ZMod 26, (letterCount M a : ℝ) ^ 2 := by
    have hsq :
        (0 : ℝ) ≤ ∑ a : ZMod 26, (26 * (letterCount M a : ℝ) - (N : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand :
        (∑ a : ZMod 26, (26 * (letterCount M a : ℝ) - (N : ℝ)) ^ 2) =
          26 * (26 * (∑ a : ZMod 26, (letterCount M a : ℝ) ^ 2) - (N : ℝ) ^ 2) := by
      have hterm :
          (∑ a : ZMod 26, (26 * (letterCount M a : ℝ) - (N : ℝ)) ^ 2) =
            ∑ a : ZMod 26,
              (676 * (letterCount M a : ℝ) ^ 2 - 52 * (N : ℝ) * (letterCount M a : ℝ) +
                (N : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum]
      norm_num
      ring
    linarith
  have hnum :
      (N : ℝ) * ((N : ℝ) / 26 - 1) ≤
        ∑ a : ZMod 26, (letterCount M a : ℝ) * ((letterCount M a : ℝ) - 1) := by
    have hexp :
        (∑ a : ZMod 26, (letterCount M a : ℝ) * ((letterCount M a : ℝ) - 1)) =
          (∑ a : ZMod 26, (letterCount M a : ℝ) ^ 2) - (N : ℝ) := by
      have hsub_eq :
          (∑ a : ZMod 26, (letterCount M a : ℝ) * ((letterCount M a : ℝ) - 1)) =
            ∑ a : ZMod 26, ((letterCount M a : ℝ) ^ 2 - (letterCount M a : ℝ)) := by
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hsub_eq, Finset.sum_sub_distrib, hsum]
    rw [hexp]
    linarith
  rw [div_le_div_iff₀ hN1pos (mul_pos hNpos hN1pos)]
  nlinarith

/-- The Index of Coincidence is invariant under any monoalphabetic substitution
`σ : Equiv.Perm (ZMod 26)` (§2.2, `main.tex:131`). -/
theorem indexOfCoincidence_comp_equiv {N : ℕ} (σ : Equiv.Perm (ZMod 26))
    (M : Fin N → ZMod 26) :
    indexOfCoincidence (σ ∘ M) = indexOfCoincidence M := by
  simp only [indexOfCoincidence]
  congr 1
  refine Fintype.sum_equiv σ.symm _ _ fun a ↦ ?_
  rw [letterCount_comp_equiv_apply]

/-- Shift invariance of the Index of Coincidence (§2.2, `main.tex:131`):
`IC` of a Caesar-shifted text equals `IC` of the original text. -/
theorem indexOfCoincidence_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) :
    indexOfCoincidence (caesarShift s M) = indexOfCoincidence M := by
  rw [caesarShift_eq_comp_addRight]
  exact indexOfCoincidence_comp_equiv _ M

/-- Vigenère coset IC invariance (§2.2, `main.tex:131`): whenever `m` is a multiple of the true
key length `k`, every ciphertext coset has the same Index of Coincidence as the corresponding
plaintext coset. -/
theorem indexOfCoincidence_coset_vigenereEncrypt {N k m : ℕ} (hk : 0 < k) (hkm : k ∣ m)
    (M : Fin N → ZMod 26) (key : Fin k → ZMod 26) (j : Fin m) :
    indexOfCoincidence (coset (vigenereEncrypt hk M key) m j) =
      indexOfCoincidence (coset M m j) := by
  rw [coset_vigenereEncrypt_of_dvd hk hkm]
  exact indexOfCoincidence_caesarShift _ _

/-- Average coset IC is invariant under Vigenère encryption whenever `k ∣ m`. -/
theorem avgCosetIC_vigenereEncrypt_of_dvd {N k m : ℕ} (hk : 0 < k) (hkm : k ∣ m)
    (M : Fin N → ZMod 26) (key : Fin k → ZMod 26) :
    avgCosetIC (vigenereEncrypt hk M key) m = avgCosetIC M m := by
  simp only [avgCosetIC]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact indexOfCoincidence_coset_vigenereEncrypt hk hkm M key j

/-- Average coset IC is invariant under monoalphabetic Caesar shifts. -/
theorem avgCosetIC_caesarShift {N : ℕ} (s : ZMod 26) (M : Fin N → ZMod 26) (m : ℕ) :
    avgCosetIC (caesarShift s M) m = avgCosetIC M m := by
  simp only [avgCosetIC]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coset_caesarShift]
  exact indexOfCoincidence_caesarShift s _

/-- Approximate Index of Coincidence of English plaintext used in Equation (2) and Table 1/4
(`main.tex:128,294,396`). -/
def icEnglish : ℝ := 0.066

/-- Approximate Index of Coincidence of uniform random text used in Equation (2)
(`main.tex:128`). -/
def icRandom : ℝ := 0.038

/-- Friedman's key-length estimation formula (§2.2 Equation (2), `main.tex:128`):
`k ≈ 0.028 * N / (IC(ℳ) * (N - 1) - 0.038 * N + 0.066)`. -/
noncomputable def friedmanKeyLengthEstimate (N : ℕ) (ic : ℝ) : ℝ :=
  (0.028 * (N : ℝ)) / (ic * ((N : ℝ) - 1) - 0.038 * (N : ℝ) + 0.066)

/-- Exact inversion identity for Equation (2) (`main.tex:128`): when `ic` equals the Friedman
same-coset / cross-coset mixture `((N - k) / (k (N - 1))) * 0.066 + ((k - 1) N / (k (N - 1))) *
0.038` for `k > 0` and `N > 1`, `friedmanKeyLengthEstimate N ic` recovers `k` exactly. -/
theorem friedmanKeyLengthEstimate_exact_recovery {N k : ℕ} (hk : 0 < k) (hN : 1 < N) :
    friedmanKeyLengthEstimate N
        ((((N : ℝ) - (k : ℝ)) / ((k : ℝ) * ((N : ℝ) - 1))) * icEnglish +
          ((((k : ℝ) - 1) * (N : ℝ)) / ((k : ℝ) * ((N : ℝ) - 1))) * icRandom) =
      (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [friedmanKeyLengthEstimate, icEnglish, icRandom]
  have hden :
      ((((N : ℝ) - (k : ℝ)) / ((k : ℝ) * ((N : ℝ) - 1))) * 0.066 +
          ((((k : ℝ) - 1) * (N : ℝ)) / ((k : ℝ) * ((N : ℝ) - 1))) * 0.038) * ((N : ℝ) - 1) -
        0.038 * (N : ℝ) + 0.066 = (0.028 * (N : ℝ)) / (k : ℝ) := by
    field_simp [hk_ne, hN1_ne]
    ring
  rw [hden]
  have hnum_ne : (0.028 * (N : ℝ)) ≠ 0 := by positivity
  field_simp [hk_ne, hnum_ne]

end Papers.arxiv_2312_09956
