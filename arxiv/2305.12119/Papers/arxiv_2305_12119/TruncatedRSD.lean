module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship
public import Papers.arxiv_2305_12119.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Random Serial Dictatorship (`TruncatedRSD`)

Formalizes Algorithm 2 (`def:alg-truncated-rsd`), Theorem `thm:rsd-near-perfect`, and its
constant-distortion corollary (`main.tex:543-575`) of Nima Anari, Moses Charikar, and Prasanna
Ramakrishnan, *Distortion in metric matching with ordinal preferences* (`arXiv:2305.12119`).

## Main definitions

- `truncatedRSDMatch`: the partial matching of size `min m n` formed by the first `m` steps of
  serial dictatorship under ordering `σ : Equiv.Perm (Fin n)` (`def:alg-truncated-rsd`).
- `truncatedRSDExpectedCost`: exact expectation of `partialMatchingCost d (truncatedRSDMatch P m σ)`
  under a uniformly random `σ : Equiv.Perm (Fin n)`.
- `truncatedRSDMatrix`: marginal fractional matching `x_{a,b} = ℙ[a matched to b in TruncatedRSD]`.

## Main results

- `truncatedRSD_expected_cost`: Theorem `thm:rsd-near-perfect` (`main.tex:554-557`),
  `𝔼[cost(M)] ≤ (m / (n + 1 - m)) * optCost d` for every `m ≤ n` and consistent pseudometric `d`.
- `truncatedRSD_constant_distortion`: Corollary (`main.tex:560-562`), for every `ε ∈ (0, 1]`,
  setting `m = ⌊(1 - ε) n⌋` gives a randomized partial matching of size `⌊(1 - ε) n⌋` with
  expected distortion at most `(1 - ε) / ε`.
- `fracCost_truncatedRSDMatrix`: `fracCost d (truncatedRSDMatrix P m)` equals
  `truncatedRSDExpectedCost d P m`.

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 7 (`sec:near-perfect`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset
open Cslib.GameTheory.RandomAssignment (Profile serialDictatorship)
open Cslib.Algorithms.Lean.StableMatching (Matching)

/-! ### TruncatedRSD definition and basic properties -/

/-- The partial matching produced by running `TruncatedRSD` (`def:alg-truncated-rsd`,
`main.tex:544-551`) for `m` steps under agent arrival order `σ : Equiv.Perm (Fin n)`: the first
`m` agents `σ r` (`r.val < m`) each take their favorite remaining item, matching them to
`serialDictatorship P σ (σ r)`. -/
noncomputable def truncatedRSDMatch {n : ℕ} (P : Profile n) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  ((Finset.univ : Finset (Fin n)).filter fun r : Fin n ↦ r.val < m).image
    fun r ↦ (σ r, serialDictatorship P σ (σ r))

theorem truncatedRSDMatch_isPartialMatching {n : ℕ} (P : Profile n) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    IsPartialMatching (truncatedRSDMatch P m σ) := by
  rw [isPartialMatching_iff]
  constructor
  · intro e₁ h₁ e₂ h₂ hfst
    rcases Finset.mem_image.1 h₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨r₂, _, rfl⟩
    have hr : r₁ = r₂ := σ.injective hfst
    subst hr; rfl
  · intro e₁ h₁ e₂ h₂ hsnd
    rcases Finset.mem_image.1 h₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨r₂, _, rfl⟩
    have hr : r₁ = r₂ := σ.injective ((serialDictatorship P σ).injective hsnd)
    subst hr; rfl

theorem card_truncatedRSDMatch {n : ℕ} (P : Profile n) {m : ℕ} (hm : m ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (truncatedRSDMatch P m σ).card = m := by
  unfold truncatedRSDMatch
  rw [Finset.card_image_of_injective]
  · have hbij : ((Finset.univ : Finset (Fin n)).filter fun r : Fin n ↦ r.val < m).card =
        (Finset.range m).card := by
      refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.2 (Finset.mem_filter.1 hr).2
      · intro r₁ _ r₂ _ hEq; exact Fin.ext hEq
      · intro k hk
        have hkm : k < m := Finset.mem_range.1 hk
        exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  · intro r₁ r₂ hEq
    exact σ.injective (congrArg Prod.fst hEq)

theorem partialMatchingCost_truncatedRSDMatch {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (P : Profile n) (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    partialMatchingCost d (truncatedRSDMatch P m σ) =
      ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r : Fin n ↦ r.val < m),
        abDist d (σ r) (serialDictatorship P σ (σ r)) := by
  rw [partialMatchingCost_eq, truncatedRSDMatch, Finset.sum_image]
  intro r₁ _ r₂ _ hEq
  exact σ.injective (congrArg Prod.fst hEq)

/-- Expected cost of `TruncatedRSD` (`m` steps) under a uniformly random agent arrival order
`σ : Equiv.Perm (Fin n)`. -/
noncomputable def truncatedRSDExpectedCost {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (P : Profile n) (m : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin n), partialMatchingCost d (truncatedRSDMatch P m σ)

/-- Marginal fractional matching `x_{a, b} = ℙ[a matched to b in TruncatedRSD(P, m)]`
(`main.tex:583-584`). -/
noncomputable def truncatedRSDMatrix {n : ℕ} (P : Profile n) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ ((Nat.factorial n : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin n), if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0

theorem truncatedRSDMatrix_apply {n : ℕ} (P : Profile n) (m : ℕ) (a b : Fin n) :
    truncatedRSDMatrix P m a b =
      ((Nat.factorial n : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin n), if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0 := by
  rfl

theorem truncatedRSDMatrix_nonneg {n : ℕ} (P : Profile n) (m : ℕ) (a b : Fin n) :
    0 ≤ truncatedRSDMatrix P m a b := by
  unfold truncatedRSDMatrix
  refine mul_nonneg (inv_nonneg.2 (by positivity)) (Finset.sum_nonneg fun σ _ ↦ ?_)
  split_ifs <;> norm_num

theorem isFractionalMatching_truncatedRSDMatrix {n : ℕ} (P : Profile n) (m : ℕ) :
    IsFractionalMatching (truncatedRSDMatrix P m) := by
  rw [isFractionalMatching_iff]
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  refine ⟨truncatedRSDMatrix_nonneg P m, fun a ↦ ?_, fun b ↦ ?_⟩
  · unfold truncatedRSDMatrix
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∑ b : Fin n, (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0) ≤ 1 := by
      intro σ
      by_cases hex : ∃ b : Fin n, (a, b) ∈ truncatedRSDMatch P m σ
      · rcases hex with ⟨b₀, hb₀⟩
        rw [Finset.sum_eq_single b₀]
        · simp [hb₀]
        · intro b _ hne
          have hnot : (a, b) ∉ truncatedRSDMatch P m σ := fun hb ↦
            hne (congrArg Prod.snd
              (((isPartialMatching_iff _).1 (truncatedRSDMatch_isPartialMatching P m σ)).1
                (a, b) hb (a, b₀) hb₀ rfl))
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hex
        have h0 : ∑ b : Fin n, (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [hex b]
        linarith
    calc
      ((Nat.factorial n : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
            ∑ b : Fin n, (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0)
          ≤ ((Nat.factorial n : ℝ)⁻¹) * ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hinner σ)
              (inv_nonneg.2 (le_of_lt hfact_pos))
      _ = ((Nat.factorial n : ℝ)⁻¹) * (Nat.factorial n : ℝ) := by
            rw [Finset.sum_const, hcard_perm, nsmul_eq_mul, mul_one]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hfact_pos)
  · unfold truncatedRSDMatrix
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∑ a : Fin n, (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0) ≤ 1 := by
      intro σ
      by_cases hex : ∃ a : Fin n, (a, b) ∈ truncatedRSDMatch P m σ
      · rcases hex with ⟨a₀, ha₀⟩
        rw [Finset.sum_eq_single a₀]
        · simp [ha₀]
        · intro a _ hne
          have hnot : (a, b) ∉ truncatedRSDMatch P m σ := fun ha ↦
            hne (congrArg Prod.fst
              (((isPartialMatching_iff _).1 (truncatedRSDMatch_isPartialMatching P m σ)).2
                (a, b) ha (a₀, b) ha₀ rfl))
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hex
        have h0 : ∑ a : Fin n, (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by simp [hex a]
        linarith
    calc
      ((Nat.factorial n : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
            ∑ a : Fin n, (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0)
          ≤ ((Nat.factorial n : ℝ)⁻¹) * ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hinner σ)
              (inv_nonneg.2 (le_of_lt hfact_pos))
      _ = ((Nat.factorial n : ℝ)⁻¹) * (Nat.factorial n : ℝ) := by
            rw [Finset.sum_const, hcard_perm, nsmul_eq_mul, mul_one]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hfact_pos)

theorem sum_truncatedRSDMatrix {n : ℕ} (P : Profile n) {m : ℕ} (hm : m ≤ n) :
    ∑ a : Fin n, ∑ b : Fin n, truncatedRSDMatrix P m a b = (m : ℝ) := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  unfold truncatedRSDMatrix
  have hswap : ∑ a : Fin n, ∑ b : Fin n,
      ((Nat.factorial n : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin n), (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0) =
      ((Nat.factorial n : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin n),
          ∑ a : Fin n, ∑ b : Fin n,
            if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0 := by
    have h1 : ∀ a : Fin n, ∑ b : Fin n, ((Nat.factorial n : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin n), (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0) =
        ((Nat.factorial n : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), ∑ b : Fin n,
          (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0) := fun a ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ a : Fin n, ∑ b : Fin n,
        (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0) = (m : ℝ) := by
    intro σ
    rw [← Finset.sum_product']
    have huniv :
        (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) = Finset.univ := by
      ext p; simp
    rw [huniv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦ p ∈ truncatedRSDMatch P m σ) =
        truncatedRSDMatch P m σ := by
      ext p; simp
    rw [hfilt, card_truncatedRSDMatch P hm σ]
  simp_rw [hinner]
  rw [Finset.sum_const, hcard_perm, nsmul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hfact_pos)]

theorem fracCost_truncatedRSDMatrix {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (P : Profile n) (m : ℕ) :
    fracCost d (truncatedRSDMatrix P m) = truncatedRSDExpectedCost d P m := by
  rw [fracCost_eq, truncatedRSDExpectedCost]
  unfold truncatedRSDMatrix
  have h1 : ∀ a : Fin n, ∑ b : Fin n,
      (((Nat.factorial n : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin n), (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0)) *
        abDist d a b =
      ((Nat.factorial n : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), ∑ b : Fin n,
        (if (a, b) ∈ truncatedRSDMatch P m σ then abDist d a b else 0) := by
    intro a
    have hstep : ∀ b : Fin n,
        (((Nat.factorial n : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin n), (if (a, b) ∈ truncatedRSDMatch P m σ then (1 : ℝ) else 0)) *
          abDist d a b =
        ((Nat.factorial n : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
          (if (a, b) ∈ truncatedRSDMatch P m σ then abDist d a b else 0) := by
      intro b
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hstep]
    rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_product', partialMatchingCost_eq]
  have huniv : (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext p; simp
  rw [huniv, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦ p ∈ truncatedRSDMatch P m σ) =
      truncatedRSDMatch P m σ := by
    ext p; simp
  rw [hfilt]

/-! ### Proof of Theorem `thm:rsd-near-perfect` (`main.tex:554-575`) -/

private theorem serialDictatorship_prefix_eq {n : ℕ} (P : Profile n)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {k : ℕ} (hagree : ∀ r : Fin n, r.val < k → σ₁ r = σ₂ r) :
    ∀ r : Fin n, r.val < k → serialDictatorship P σ₁ (σ₁ r) = serialDictatorship P σ₂ (σ₂ r) := by
  have hind : ∀ (m : ℕ) (hm : m < n) (hmk : m < k),
      serialDictatorship P σ₁ (σ₁ ⟨m, hm⟩) = serialDictatorship P σ₂ (σ₂ ⟨m, hm⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hmk
      let r : Fin n := ⟨m, hm⟩
      have ha : σ₁ r = σ₂ r := hagree r hmk
      let b₁ := serialDictatorship P σ₁ (σ₁ r)
      let b₂ := serialDictatorship P σ₂ (σ₂ r)
      by_contra hne
      rcases lt_trichotomy ((P (σ₁ r)).symm b₂) ((P (σ₁ r)).symm b₁) with hlt | heq | hgt
      · obtain ⟨j, hj_lt, hj_eq⟩ :=
          Cslib.GameTheory.RandomAssignment.serialDictatorship_taken_before P σ₁ hlt
        let s : Fin n := σ₁.symm j
        have hs_lt : s.val < m := by
          have : (σ₁.symm (σ₁ r)).val = m := by simp [r]
          omega
        have hih := ih s.val hs_lt s.isLt (lt_trans hs_lt hmk)
        have hjs : σ₁ s = j := by simp [s]
        have h1 : serialDictatorship P σ₁ (σ₁ s) = b₂ := by rwa [hjs]
        have h2 : serialDictatorship P σ₂ (σ₂ s) = b₂ := hih.symm.trans h1
        have hsr : s = r := σ₂.injective ((serialDictatorship P σ₂).injective h2)
        have hv := congrArg Fin.val hsr
        dsimp [r] at hv; omega
      · exact hne ((P (σ₁ r)).symm.injective heq).symm
      · have hlt' : (P (σ₂ r)).symm b₁ < (P (σ₂ r)).symm b₂ := by rwa [← ha]
        obtain ⟨j, hj_lt, hj_eq⟩ :=
          Cslib.GameTheory.RandomAssignment.serialDictatorship_taken_before P σ₂ hlt'
        let s : Fin n := σ₂.symm j
        have hs_lt : s.val < m := by
          have : (σ₂.symm (σ₂ r)).val = m := by simp [r]
          omega
        have hih := ih s.val hs_lt s.isLt (lt_trans hs_lt hmk)
        have hjs : σ₂ s = j := by simp [s]
        have h1 : serialDictatorship P σ₂ (σ₂ s) = b₁ := by rwa [hjs]
        have h2 : serialDictatorship P σ₁ (σ₁ s) = b₁ := hih.trans h1
        have hsr : s = r := σ₁.injective ((serialDictatorship P σ₁).injective h2)
        have hv := congrArg Fin.val hsr
        dsimp [r] at hv; omega
  intro r hr
  exact hind r.val r.isLt hr

/-- Completing permutation `N_i` constructed inductively from `Mopt`: on the first `i` agents
`σ 0, ..., σ (i - 1)`, it matches `σ r ↦ serialDictatorship P σ (σ r)`, and on the remaining
`n - i` unmatched agents it maintains a bijection to the remaining `n - i` unmatched items. -/
private noncomputable def remPerm {n : ℕ} (P : Profile n) (Mopt : Matching n)
    (σ : Equiv.Perm (Fin n)) : ℕ → Matching n
  | 0 => Mopt
  | i + 1 =>
    if h : i < n then
      let N := remPerm P Mopt σ i
      N.trans (Equiv.swap (N (σ ⟨i, h⟩)) (serialDictatorship P σ (σ ⟨i, h⟩)))
    else remPerm P Mopt σ i

private theorem remPerm_prefix_eq {n : ℕ} (P : Profile n) (Mopt : Matching n)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {i : ℕ} (hagree : ∀ r : Fin n, r.val < i → σ₁ r = σ₂ r) :
    remPerm P Mopt σ₁ i = remPerm P Mopt σ₂ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hprev := ih fun r hr ↦ hagree r (Nat.lt_succ_of_lt hr)
    unfold remPerm
    split_ifs with h
    · have hσ : σ₁ ⟨i, h⟩ = σ₂ ⟨i, h⟩ := hagree ⟨i, h⟩ (Nat.lt_succ_self i)
      have hsd : serialDictatorship P σ₁ (σ₁ ⟨i, h⟩) = serialDictatorship P σ₂ (σ₂ ⟨i, h⟩) :=
        serialDictatorship_prefix_eq P hagree ⟨i, h⟩ (Nat.lt_succ_self i)
      rw [hprev, hsd, hσ]
    · exact hprev

private theorem remPerm_eq_sd_of_lt {n : ℕ} (P : Profile n) (Mopt : Matching n)
    (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    ∀ r : Fin n, r.val < i → remPerm P Mopt σ i (σ r) = serialDictatorship P σ (σ r) := by
  induction i with
  | zero => intro r hr; omega
  | succ i ih =>
    intro r hr
    unfold remPerm
    split_ifs with h
    · by_cases hri : r.val = i
      · have hr_eq : r = ⟨i, h⟩ := Fin.ext hri
        subst hr_eq
        simp
      · have hrlt : r.val < i := by omega
        have hprev := ih r hrlt
        have hr_ne : r ≠ ⟨i, h⟩ := fun hEq ↦ hri (congrArg Fin.val hEq)
        have hne1 : remPerm P Mopt σ i (σ r) ≠ remPerm P Mopt σ i (σ ⟨i, h⟩) :=
          (remPerm P Mopt σ i).injective.ne (σ.injective.ne hr_ne)
        have hne2 : remPerm P Mopt σ i (σ r) ≠ serialDictatorship P σ (σ ⟨i, h⟩) := by
          rw [hprev]
          exact (serialDictatorship P σ).injective.ne (σ.injective.ne hr_ne)
        dsimp only
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hprev]
    · exact ih r (by omega)

private theorem dist_sd_le_remPerm {n : ℕ} {P : Profile n} {d : PseudoMetricSpace (Fin n ⊕ Fin n)}
    (hcon : ConsistentMetric P d) (Mopt : Matching n) (σ : Equiv.Perm (Fin n))
    {i : ℕ} (hi : i < n) :
    abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) ≤
      abDist d (σ ⟨i, hi⟩) (remPerm P Mopt σ i (σ ⟨i, hi⟩)) := by
  apply (consistentMetric_iff_rank_le P d).1 hcon
  by_contra hgt
  push Not at hgt
  have hlt : (P (σ ⟨i, hi⟩)).symm (remPerm P Mopt σ i (σ ⟨i, hi⟩)) <
      (P (σ ⟨i, hi⟩)).symm (serialDictatorship P σ (σ ⟨i, hi⟩)) := hgt
  obtain ⟨j, hj_lt, hj_eq⟩ :=
    Cslib.GameTheory.RandomAssignment.serialDictatorship_taken_before P σ hlt
  let s : Fin n := σ.symm j
  have hs_lt : s.val < i := by
    have : (σ.symm (σ ⟨i, hi⟩)).val = i := by simp
    omega
  have hrem_s := remPerm_eq_sd_of_lt P Mopt σ i s hs_lt
  have hjs : σ s = j := by simp [s]
  have hrem_eq : remPerm P Mopt σ i (σ s) = remPerm P Mopt σ i (σ ⟨i, hi⟩) := by
    rw [hrem_s, hjs, hj_eq]
  have hsr : s = ⟨i, hi⟩ := σ.injective ((remPerm P Mopt σ i).injective hrem_eq)
  have hv := congrArg Fin.val hsr
  dsimp only at hv; omega

private noncomputable def remCost {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (P : Profile n) (Mopt : Matching n) (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℝ :=
  ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r : Fin n ↦ i ≤ r.val),
    abDist d (σ r) (remPerm P Mopt σ i (σ r))

private theorem remCost_succ_le {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (P : Profile n) (Mopt : Matching n) (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    remCost d P Mopt σ (i + 1) ≤
      remCost d P Mopt σ i + abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) := by
  let N := remPerm P Mopt σ i
  let r₀ : Fin n := ⟨i, hi⟩
  let a := σ r₀
  let b := serialDictatorship P σ a
  let b' := N a
  let a' := N.symm b
  let r' : Fin n := σ.symm a'
  have hN_succ : remPerm P Mopt σ (i + 1) = N.trans (Equiv.swap b' b) := by
    unfold remPerm; simp only [hi, ↓reduceDIte]; rfl
  let S_i := (Finset.univ : Finset (Fin n)).filter fun r : Fin n ↦ i ≤ r.val
  let S_i1 := (Finset.univ : Finset (Fin n)).filter fun r : Fin n ↦ i + 1 ≤ r.val
  have hS_split : S_i = insert r₀ S_i1 := by
    ext r
    simp only [S_i, S_i1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, r₀]
    omega
  have hr₀_not : r₀ ∉ S_i1 := by
    simp only [S_i1, Finset.mem_filter, Finset.mem_univ, true_and, r₀]; omega
  have hrem_i : remCost d P Mopt σ i = abDist d a b' + ∑ r ∈ S_i1, abDist d (σ r) (N (σ r)) := by
    unfold remCost
    change ∑ r ∈ S_i, abDist d (σ r) (N (σ r)) = _
    rw [hS_split, Finset.sum_insert hr₀_not]
  have hrem_i1 : remCost d P Mopt σ (i + 1) =
      ∑ r ∈ S_i1, abDist d (σ r) (Equiv.swap b' b (N (σ r))) := by
    unfold remCost
    change ∑ r ∈ S_i1, abDist d (σ r) (remPerm P Mopt σ (i + 1) (σ r)) = _
    simp only [hN_succ, Equiv.trans_apply]
  rw [hrem_i, hrem_i1]
  by_cases hbb' : b = b'
  · have hswap : Equiv.swap b' b = Equiv.refl _ := by rw [hbb', Equiv.swap_self]
    simp only [hswap, Equiv.refl_apply]
    have h1 : 0 ≤ abDist d a b' := abDist_nonneg d a b'
    have h2 : 0 ≤ abDist d a b := abDist_nonneg d a b
    linarith
  · -- `a' ≠ a` and `r' ∈ S_i1`.
    have hr'_ge : i + 1 ≤ r'.val := by
      by_contra hlt
      push Not at hlt
      by_cases hri : r'.val = i
      · have : r' = r₀ := Fin.ext hri
        have haa' : a' = a := by
          have := congrArg σ this
          simpa [r', a] using this
        have : b = b' := by
          calc b = N a' := by simp [a']
            _ = N a := by rw [haa']
            _ = b' := rfl
        exact hbb' this
      · have hr'lt : r'.val < i := by omega
        have hsd := remPerm_eq_sd_of_lt P Mopt σ i r' hr'lt
        have hN_r' : N (σ r') = b := by simp [r', a', N]
        have hsd_eq : serialDictatorship P σ (σ r') = serialDictatorship P σ (σ r₀) := by
          rw [← hsd]; exact hN_r'
        have hr'r0 : r' = r₀ := σ.injective ((serialDictatorship P σ).injective hsd_eq)
        have hv := congrArg Fin.val hr'r0
        dsimp [r₀] at hv; omega
    have hr'_mem : r' ∈ S_i1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr'_ge⟩
    have hsum_i1 : ∑ r ∈ S_i1, abDist d (σ r) (Equiv.swap b' b (N (σ r))) =
        abDist d a' b' + ∑ r ∈ S_i1.erase r', abDist d (σ r) (N (σ r)) := by
      rw [← Finset.add_sum_erase S_i1 _ hr'_mem]
      congr 1
      · have hσr' : σ r' = a' := by simp [r']
        have hNa' : N a' = b := by simp [a']
        rw [hσr', hNa', Equiv.swap_apply_right]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_ne_r' : r ≠ r' := (Finset.mem_erase.1 hr).1
        have hr_ne_r0 : r ≠ r₀ := fun h ↦ hr₀_not (h ▸ (Finset.mem_erase.1 hr).2)
        have hne1 : N (σ r) ≠ b' := N.injective.ne (σ.injective.ne hr_ne_r0)
        have hne2 : N (σ r) ≠ b := by
          intro hEq
          have : σ r = a' := N.injective (by simpa [a'] using hEq)
          exact hr_ne_r' (σ.injective (by simpa [r'] using this))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hsum_i : ∑ r ∈ S_i1, abDist d (σ r) (N (σ r)) =
        abDist d a' b + ∑ r ∈ S_i1.erase r', abDist d (σ r) (N (σ r)) := by
      rw [← Finset.add_sum_erase S_i1 _ hr'_mem]
      congr 1
      have hσr' : σ r' = a' := by simp [r']
      have hNa' : N a' = b := by simp [a']
      rw [hσr', hNa']
    -- Triangle inequality: `d(a', b') ≤ d(a', b) + d(b, a) + d(a, b')`.
    have htri : abDist d a' b' ≤ abDist d a' b + abDist d a b + abDist d a b' := by
      rw [abDist_eq, abDist_eq, abDist_eq, abDist_eq]
      have h1 := d.dist_triangle (.inl a') (.inr b) (.inr b')
      have h2 := d.dist_triangle (.inr b) (.inl a) (.inr b')
      rw [d.dist_comm (.inr b) (.inl a)] at h2
      linarith
    rw [hsum_i1, hsum_i]
    linarith

private theorem sum_step_cost_le {n : ℕ} {P : Profile n} {d : PseudoMetricSpace (Fin n ⊕ Fin n)}
    (hcon : ConsistentMetric P d) (Mopt : Matching n) {i : ℕ} (hi : i < n) :
    ((n - i : ℕ) : ℝ) *
      ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) ≤
    ∑ σ : Equiv.Perm (Fin n), remCost d P Mopt σ i := by
  let S_i := (Finset.univ : Finset (Fin n)).filter fun r : Fin n ↦ i ≤ r.val
  have hcard_Si : S_i.card = n - i := by
    have hbij : S_i.card = (Finset.Ico i n).card := by
      refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hr).2, r.isLt⟩
      · intro r₁ _ r₂ _ hEq; exact Fin.ext hEq
      · intro k hk
        rcases Finset.mem_Ico.1 hk with ⟨hki, hkn⟩
        exact ⟨⟨k, hkn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hki⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have h1 : ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) ≤
      ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (remPerm P Mopt σ i (σ ⟨i, hi⟩)) :=
    Finset.sum_le_sum fun σ _ ↦ dist_sd_le_remPerm hcon Mopt σ hi
  have hswap_eq : ∀ r ∈ S_i,
      ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (remPerm P Mopt σ i (σ ⟨i, hi⟩)) =
      ∑ σ : Equiv.Perm (Fin n), abDist d (σ r) (remPerm P Mopt σ i (σ r)) := by
    intro r hr
    have hri : i ≤ r.val := (Finset.mem_filter.1 hr).2
    let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨i, hi⟩ r
    let reidx : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun σ ↦ τ.trans σ
        invFun := fun σ ↦ τ.trans σ
        left_inv := fun σ ↦ by ext x; simp [τ]
        right_inv := fun σ ↦ by ext x; simp [τ] }
    rw [← Equiv.sum_comp reidx]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hagree : ∀ s : Fin n, s.val < i → (reidx σ) s = σ s := by
      intro s hs
      have hs1 : s ≠ ⟨i, hi⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hs2 : s ≠ r := fun h ↦ by have := congrArg Fin.val h; omega
      simp [reidx, τ, Equiv.swap_apply_of_ne_of_ne hs1 hs2]
    have hrem := remPerm_prefix_eq P Mopt hagree
    have hval : (reidx σ) ⟨i, hi⟩ = σ r := by simp [reidx, τ]
    rw [hrem, hval]
  calc
    ((n - i : ℕ) : ℝ) *
        ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩))
      ≤ ((n - i : ℕ) : ℝ) *
          ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (remPerm P Mopt σ i (σ ⟨i, hi⟩)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∑ _r ∈ S_i,
          ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (remPerm P Mopt σ i (σ ⟨i, hi⟩)) := by
        rw [Finset.sum_const, hcard_Si, nsmul_eq_mul]
    _ = ∑ r ∈ S_i,
          ∑ σ : Equiv.Perm (Fin n), abDist d (σ r) (remPerm P Mopt σ i (σ r)) :=
        Finset.sum_congr rfl hswap_eq
    _ = ∑ σ : Equiv.Perm (Fin n), remCost d P Mopt σ i := by
        rw [Finset.sum_comm]
        rfl

/-- Theorem `thm:rsd-near-perfect` (`main.tex:554-575`): for any `m ≤ n`, any preference profile
`P : Profile n`, and any consistent pseudometric `d`, the expected cost of `TruncatedRSD` after
`m` steps satisfies `𝔼[cost(M)] ≤ (m / (n + 1 - m)) * optCost d`. -/
theorem truncatedRSD_expected_cost {n : ℕ} (P : Profile n) {m : ℕ} (hm : m ≤ n)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (hcon : ConsistentMetric P d) :
    truncatedRSDExpectedCost d P m ≤ ((m : ℝ) / ((n + 1 - m : ℕ) : ℝ)) * optCost d := by
  obtain ⟨Mopt, hMopt⟩ := exists_optMatching d
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hind : ∀ i ≤ n,
      (∑ σ : Equiv.Perm (Fin n), remCost d P Mopt σ i ≤
        (Nat.factorial n : ℝ) * (((n + 1 : ℕ) : ℝ) / ((n + 1 - i : ℕ) : ℝ)) * optCost d) ∧
      (∑ σ : Equiv.Perm (Fin n), partialMatchingCost d (truncatedRSDMatch P i σ) ≤
        (Nat.factorial n : ℝ) * ((i : ℝ) / ((n + 1 - i : ℕ) : ℝ)) * optCost d) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hrem0 : ∀ σ : Equiv.Perm (Fin n), remCost d P Mopt σ 0 = optCost d := by
        intro σ
        unfold remCost
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun r : Fin n ↦ 0 ≤ r.val) =
            Finset.univ := by ext r; simp
        rw [hfilt, ← hMopt, matchingCost_eq]
        simp only [remPerm]
        exact Equiv.sum_comp σ (fun a ↦ abDist d a (Mopt a))
      have hpart0 : ∀ σ : Equiv.Perm (Fin n),
          partialMatchingCost d (truncatedRSDMatch P 0 σ) = 0 := by
        intro σ
        rw [partialMatchingCost_truncatedRSDMatch]
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun r : Fin n ↦ r.val < 0) = ∅ := by
          ext r; simp
        rw [hfilt, Finset.sum_empty]
      constructor
      · simp_rw [hrem0]
        rw [Finset.sum_const, hcard_perm, nsmul_eq_mul]
        have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.sub_zero, div_self hpos, mul_one, le_refl]
      · simp_rw [hpart0]
        simp
    | succ i ih =>
      intro hi1
      have hi : i < n := by omega
      obtain ⟨ih_rem, ih_part⟩ := ih (le_of_lt hi)
      have hstep := sum_step_cost_le hcon Mopt hi
      have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - i by omega)
      have hn1i_pos : (0 : ℝ) < ((n + 1 - i : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n + 1 - i by omega)
      have hstep_div :
          ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) ≤
            (∑ σ : Equiv.Perm (Fin n), remCost d P Mopt σ i) / ((n - i : ℕ) : ℝ) :=
        (le_div_iff₀ hni_pos).2 (by linarith)
      have hstep_opt :
          ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) ≤
            (Nat.factorial n : ℝ) *
              (((n + 1 : ℕ) : ℝ) / (((n + 1 - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ))) * optCost d := by
        calc
          ∑ σ : Equiv.Perm (Fin n), abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩))
              ≤ (∑ σ : Equiv.Perm (Fin n), remCost d P Mopt σ i) / ((n - i : ℕ) : ℝ) := hstep_div
          _ ≤ ((Nat.factorial n : ℝ) * (((n + 1 : ℕ) : ℝ) / ((n + 1 - i : ℕ) : ℝ)) * optCost d) /
                ((n - i : ℕ) : ℝ) := div_le_div_of_nonneg_right ih_rem (le_of_lt hni_pos)
          _ = (Nat.factorial n : ℝ) *
                (((n + 1 : ℕ) : ℝ) / (((n + 1 - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ))) * optCost d := by
                ring
      have hsub_eq : (n + 1 - (i + 1) : ℕ) = n - i := by omega
      have hsub_add : ((n + 1 - i : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n + 1 - i = (n - i) + 1 by omega)
      have hopt_nn : 0 ≤ optCost d := by rw [← hMopt]; exact matchingCost_nonneg d Mopt
      constructor
      · -- Bound `∑ σ, remCost (i + 1) ≤ n! * ((n + 1) / (n - i)) * optCost d`.
        have hsum_le : ∑ σ : Equiv.Perm (Fin n), remCost d P Mopt σ (i + 1) ≤
            (∑ σ : Equiv.Perm (Fin n), remCost d P Mopt σ i) +
              ∑ σ : Equiv.Perm (Fin n),
                abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun σ _ ↦ remCost_succ_le d P Mopt σ hi
        have halg : ((n + 1 : ℕ) : ℝ) / ((n + 1 - i : ℕ) : ℝ) +
            ((n + 1 : ℕ) : ℝ) / (((n + 1 - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ)) =
            ((n + 1 : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
          have h1 : ((n - i : ℕ) : ℝ) ≠ 0 := ne_of_gt hni_pos
          have h2 : ((n + 1 - i : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1i_pos
          field_simp [h1, h2]
          rw [hsub_add]
        rw [hsub_eq]
        calc
          ∑ σ : Equiv.Perm (Fin n), remCost d P Mopt σ (i + 1)
              ≤ (Nat.factorial n : ℝ) * (((n + 1 : ℕ) : ℝ) / ((n + 1 - i : ℕ) : ℝ)) * optCost d +
                (Nat.factorial n : ℝ) *
                  (((n + 1 : ℕ) : ℝ) / (((n + 1 - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ))) * optCost d :=
                le_trans hsum_le (add_le_add ih_rem hstep_opt)
          _ = (Nat.factorial n : ℝ) *
                (((n + 1 : ℕ) : ℝ) / ((n + 1 - i : ℕ) : ℝ) +
                  ((n + 1 : ℕ) : ℝ) / (((n + 1 - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ))) * optCost d := by
                ring
          _ = (Nat.factorial n : ℝ) * (((n + 1 : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) * optCost d := by
                rw [halg]
      · -- Bound `∑ σ, partialMatchingCost (i + 1) ≤ n! * ((i + 1) / (n - i)) * optCost d`.
        have hpart_succ : ∀ σ : Equiv.Perm (Fin n),
            partialMatchingCost d (truncatedRSDMatch P (i + 1) σ) =
              partialMatchingCost d (truncatedRSDMatch P i σ) +
                abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) := by
          intro σ
          rw [partialMatchingCost_truncatedRSDMatch, partialMatchingCost_truncatedRSDMatch]
          have hfilt :
              (Finset.univ : Finset (Fin n)).filter (fun r : Fin n ↦ r.val < i + 1) =
              insert ⟨i, hi⟩
                ((Finset.univ : Finset (Fin n)).filter (fun r : Fin n ↦ r.val < i)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hnot : (⟨i, hi⟩ : Fin n) ∉
              (Finset.univ : Finset (Fin n)).filter (fun r : Fin n ↦ r.val < i) := by
            simp
          rw [hfilt, Finset.sum_insert hnot, add_comm]
        have hsum_part : ∑ σ : Equiv.Perm (Fin n),
            partialMatchingCost d (truncatedRSDMatch P (i + 1) σ) =
            (∑ σ : Equiv.Perm (Fin n), partialMatchingCost d (truncatedRSDMatch P i σ)) +
              ∑ σ : Equiv.Perm (Fin n),
                abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩)) := by
          simp_rw [hpart_succ]
          exact Finset.sum_add_distrib
        have halg : (i : ℝ) / ((n + 1 - i : ℕ) : ℝ) +
            ((n + 1 : ℕ) : ℝ) / (((n + 1 - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ)) =
            ((i + 1 : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
          have h1 : ((n - i : ℕ) : ℝ) ≠ 0 := ne_of_gt hni_pos
          have h2 : ((n + 1 - i : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1i_pos
          have hn_cast : ((n + 1 : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) + (i : ℝ) + 1 := by
            exact_mod_cast (show n + 1 = (n - i) + i + 1 by omega)
          field_simp [h1, h2]
          rw [hsub_add, hn_cast]
          push_cast
          ring
        rw [hsub_eq, hsum_part]
        calc
          (∑ σ : Equiv.Perm (Fin n), partialMatchingCost d (truncatedRSDMatch P i σ)) +
              ∑ σ : Equiv.Perm (Fin n),
                abDist d (σ ⟨i, hi⟩) (serialDictatorship P σ (σ ⟨i, hi⟩))
              ≤ (Nat.factorial n : ℝ) * ((i : ℝ) / ((n + 1 - i : ℕ) : ℝ)) * optCost d +
                (Nat.factorial n : ℝ) *
                  (((n + 1 : ℕ) : ℝ) / (((n + 1 - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ))) * optCost d :=
                add_le_add ih_part hstep_opt
          _ = (Nat.factorial n : ℝ) *
                ((i : ℝ) / ((n + 1 - i : ℕ) : ℝ) +
                  ((n + 1 : ℕ) : ℝ) / (((n + 1 - i : ℕ) : ℝ) * ((n - i : ℕ) : ℝ))) * optCost d := by
                ring
          _ = (Nat.factorial n : ℝ) * (((i + 1 : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) * optCost d := by
                rw [halg]
  unfold truncatedRSDExpectedCost
  have hpart := (hind m hm).2
  calc
    ((Nat.factorial n : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin n), partialMatchingCost d (truncatedRSDMatch P m σ)
        ≤ ((Nat.factorial n : ℝ)⁻¹) *
            ((Nat.factorial n : ℝ) * ((m : ℝ) / ((n + 1 - m : ℕ) : ℝ)) * optCost d) :=
          mul_le_mul_of_nonneg_left hpart (inv_nonneg.2 (le_of_lt hfact_pos))
    _ = ((m : ℝ) / ((n + 1 - m : ℕ) : ℝ)) * optCost d := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hfact_pos), one_mul]

/-- Corollary in Section 7 (`main.tex:560-562`): for every `ε ∈ (0, 1]` and `n : ℕ`, setting
`m = ⌊(1 - ε) n⌋` gives a randomized partial matching of size `m` (`m ≥ (1 - ε) n - 1`, and exact
size `(1 - ε) n` whenever `(1 - ε) n` is an integer) with expected distortion at most
`(1 - ε) / ε`. -/
theorem truncatedRSD_constant_distortion {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (hcon : ConsistentMetric P d) :
    let m := Nat.floor ((1 - ε) * (n : ℝ))
    m ≤ n ∧
    (∀ σ : Equiv.Perm (Fin n),
      IsPartialMatching (truncatedRSDMatch P m σ) ∧ (truncatedRSDMatch P m σ).card = m) ∧
    truncatedRSDExpectedCost d P m ≤ ((1 - ε) / ε) * optCost d := by
  intro m
  have h1m_nn : 0 ≤ (1 - ε) * (n : ℝ) := mul_nonneg (by linarith) (by positivity)
  have hm_le_real : (m : ℝ) ≤ (1 - ε) * (n : ℝ) := Nat.floor_le h1m_nn
  have hm_le_n : m ≤ n := by
    have hle : (m : ℝ) ≤ (n : ℝ) := le_trans hm_le_real (by nlinarith)
    exact_mod_cast hle
  refine ⟨hm_le_n, fun σ ↦ ⟨truncatedRSDMatch_isPartialMatching P m σ,
    card_truncatedRSDMatch P hm_le_n σ⟩, ?_⟩
  have hbase := truncatedRSD_expected_cost P hm_le_n d hcon
  have hopt_nn : 0 ≤ optCost d := by
    obtain ⟨M, hM⟩ := exists_optMatching d; rw [← hM]; exact matchingCost_nonneg d M
  have hdenom_pos : (0 : ℝ) < ((n + 1 - m : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n + 1 - m by omega)
  have hratio : (m : ℝ) / ((n + 1 - m : ℕ) : ℝ) ≤ (1 - ε) / ε := by
    rw [div_le_div_iff₀ hdenom_pos hε0]
    have hsub : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) + 1 - (m : ℝ) := by
      have : n + 1 - m + m = n + 1 := by omega
      have hcast : ((n + 1 - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    rw [hsub]
    nlinarith
  exact le_trans hbase (mul_le_mul_of_nonneg_right hratio hopt_nn)

end Papers.arxiv_2305_12119

end
