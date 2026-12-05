module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Pye, Ittai Abraham, "Fever:
   Optimal Responsive View Synchronisation", arXiv:2301.09881, https://arxiv.org/abs/2301.09881.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2301_09881.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fever: Random Leader Permutations (Table 1) and Bounded Clock Drift (Section 5.2)

This module formalizes two extensions from Andrew Lewis-Pye and Ittai Abraham,
*Fever: Optimal Responsive View Synchronisation* (`arXiv:2301.09881`):

1. **Static oblivious adversary with random leader permutations** (Section 4, line 495, and
   Table 1): when leaders are chosen by successive uniform random permutations of `Fin n`, the
   expected number of consecutive Byzantine leaders before the next correct leader is exactly
   `f / (n - f + 1) < 1 / 2` (for `f ≤ t < n / 3`), giving `𝔼[f*] = O(1)`, expected latency
   `O(Δ)`, and expected word complexity `O(n)`.
2. **Bounded clock drift under oscillating synchrony and asynchrony** (Section 5.2,
   lines 508–536): relaxing identical clock speeds to bounded drift rate `ρ`, we prove that
   partial clock synchronisation `(†_{Γ, τ})` is maintained for all `τ ≥ 0` whenever synchronous
   intervals of length `ℓ` occur within every `T_max` and the drift budget satisfies
   `2 * ρ * (2 * T_max + ℓ) ≤ min (Γ - Δ₀) ((1 - ρ) * u)`, and instantiate this on the paper's
   atomic-clock parameters (`Δ = 1 s`, `Γ = 2 s`, `u = 10⁻² s`, drift `1 s / 10⁸ yr`,
   `T_max = 10⁵ yr`).

## Main definitions

* `leadingByzCount`: Number of Byzantine processors preceding the first correct processor in a
  permutation `σ : Equiv.Perm (Fin n)`.
* `expectedLeadingByz`: Exact uniform expectation of `leadingByzCount` over `Equiv.Perm (Fin n)`.
* `BoundedDriftModel`: Continuous-time model with bounded hardware clock drift `ρ`, minimum QC
  formation time `u`, and oscillating synchronous intervals `(t_i, t_i + ℓ)`.

## Main results

* `sum_leadingByzCount_eq`: Exact identity `(n - f + 1) * ∑ σ, leadingByzCount B σ = f * n!`.
* `expectedLeadingByz_lt_half`: For `f ≤ t < n / 3`, `expectedLeadingByz B < 1 / 2`.
* `expected_random_leader_bounds`: Expected word complexity `O(n)` and expected latency `O(Δ)`
  under a static oblivious adversary.
* `BoundedDriftModel.partialClockSync_forever`: Preservation of `(†_{Γ, τ})` for all `τ ≥ 0`
  under bounded clock drift and oscillating synchrony.
* `atomic_clock_drift_budget`: Verification of the paper's Section 5.2 atomic-clock parameters.
-/

public section

namespace Papers.arxiv_2301_09881

/-! ### Part 1: Static Oblivious Adversary with Random Leader Permutations (Table 1, line 495) -/

section RandomLeaders

/-- Whether processor `b ∈ B` appears strictly before every correct processor (`∉ B`) in the
leader ordering `σ : Equiv.Perm (Fin n)`. -/
def AppearsBeforeAllCorrect {n : ℕ} (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (b : Fin n) : Prop :=
  ∀ c, c ∉ B → σ.symm b < σ.symm c

instance instDecidableAppearsBeforeAllCorrect {n : ℕ} (B : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (b : Fin n) : Decidable (AppearsBeforeAllCorrect B σ b) :=
  inferInstanceAs (Decidable (∀ c, c ∉ B → σ.symm b < σ.symm c))

/-- Number of consecutive Byzantine leaders at the start of permutation `σ` before the first
correct leader (equivalently, the number of Byzantine processors appearing before all correct
processors in `σ`). -/
def leadingByzCount {n : ℕ} (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (B.filter fun b => AppearsBeforeAllCorrect B σ b).card

/-- Characterization: `leadingByzCount B σ` equals the index `r` of the first correct leader in
`σ` whenever a correct processor exists. -/
theorem leadingByzCount_eq_first_correct_index {n : ℕ} {B : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n)) {r : Fin n}
    (hr_corr : σ r ∉ B) (hr_min : ∀ i : Fin n, i < r → σ i ∈ B) :
    leadingByzCount B σ = r.val := by
  unfold leadingByzCount
  have hbij : (B.filter fun b => AppearsBeforeAllCorrect B σ b) =
      (Finset.univ.filter fun i : Fin n => i < r).image σ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hbB, hbefore⟩
      refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
      have hlt := hbefore (σ r) hr_corr
      simpa using hlt
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hr_min i hi, fun c hc => ?_⟩
      simp only [Equiv.symm_apply_apply]
      by_contra hle
      push Not at hle
      have hlt : σ.symm c < r := lt_of_le_of_lt hle hi
      have hmem : σ (σ.symm c) ∈ B := hr_min (σ.symm c) hlt
      rw [Equiv.apply_symm_apply] at hmem
      exact hc hmem
  rw [hbij, Finset.card_image_of_injective _ σ.injective]
  have hcard : (Finset.univ.filter fun i : Fin n => i < r).card = r.val := by
    have heq : (Finset.univ.filter fun i : Fin n => i < r).image Fin.val = Finset.range r.val := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm
        exact ⟨⟨m, lt_trans hm r.isLt⟩, hm, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
  exact hcard

/-- Exact combinatorial identity: over all `n!` permutations of `Fin n`,
`(n - f + 1) * ∑ σ, leadingByzCount B σ = f * n!`. -/
theorem sum_leadingByzCount_eq {n : ℕ} (B : Finset (Fin n)) :
    (n - B.card + 1) * ∑ σ : Equiv.Perm (Fin n), leadingByzCount B σ =
      B.card * Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  -- Step 1: Rewrite sum of filtered cardinalities by swapping sums over `σ` and `b ∈ B`.
  have hswap : ∑ σ : Equiv.Perm (Fin n), leadingByzCount B σ =
      ∑ b ∈ B, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        AppearsBeforeAllCorrect B σ b).card := by
    unfold leadingByzCount
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  -- Step 2: For each `b ∈ B`, show `(n - |B| + 1) * |A_b| = n!` by symmetry across
  -- `S_b = insert b (univ \ B)`.
  have hper_b : ∀ b ∈ B,
      (n - B.card + 1) *
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => AppearsBeforeAllCorrect B σ b).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    intro b hb
    set S := insert b (Finset.univ \ B)
    have hb_not_sdiff : b ∉ Finset.univ \ B := by simp [hb]
    have hS_card : S.card = n - B.card + 1 := by
      rw [Finset.card_insert_of_notMem hb_not_sdiff, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
    -- For each `x ∈ S`, let `A x` be permutations where `x` appears earliest among `S`.
    let A : Fin n → Finset (Equiv.Perm (Fin n)) := fun x =>
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ y ∈ S, y ≠ x → σ.symm x < σ.symm y
    have hAb_eq : A b =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) => AppearsBeforeAllCorrect B σ b := by
      ext σ
      dsimp only [A]
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, AppearsBeforeAllCorrect, S, Finset.mem_insert,
        Finset.mem_sdiff]
      constructor
      · intro h c hc
        exact h c (Or.inr hc) (fun hcb => hc (hcb ▸ hb))
      · intro h y hy hne
        rcases hy with rfl | hy'
        · exact absurd rfl hne
        · exact h y hy'
    -- Every `A x` (`x ∈ S`) has the same cardinality as `A b` via swapping `b` and `x`.
    have hcard_eq : ∀ x ∈ S, (A x).card = (A b).card := by
      intro x hx
      refine Finset.card_bij (fun σ _ => Equiv.swap b x * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        intro y hy hyb
        have hsymm : (Equiv.swap b x * σ).symm = σ.symm * Equiv.swap b x := by
          simp [Equiv.Perm.mul_def, Equiv.symm_swap]
        rw [hsymm]
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
        by_cases hyx : y = x
        · subst hyx
          rw [Equiv.swap_apply_right]
          exact hσ b (Finset.mem_insert_self b _) (Ne.symm hyb)
        · rw [Equiv.swap_apply_of_ne_of_ne hyb hyx]
          exact hσ y hy hyx
      · intro σ₁ _ σ₂ _ h
        exact mul_left_cancel h
      · intro τ hτ
        refine ⟨Equiv.swap b x * τ, ?_, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          intro y hy hyx
          have hsymm : (Equiv.swap b x * τ).symm = τ.symm * Equiv.swap b x := by
            simp [Equiv.Perm.mul_def, Equiv.symm_swap]
          rw [hsymm]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
          by_cases hyb : y = b
          · subst hyb
            rw [Equiv.swap_apply_left]
            exact hτ x hx hyx.symm
          · rw [Equiv.swap_apply_of_ne_of_ne hyb hyx]
            exact hτ y hy hyb
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    -- The `A x` (`x ∈ S`) are pairwise disjoint and cover all permutations.
    have hdisj : (S : Set (Fin n)).PairwiseDisjoint A := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hlt1 := h1 x₂ hx₂ hne.symm
      have hlt2 := h2 x₁ hx₁ hne
      exact lt_asymm hlt1 hlt2
    have hcover : S.biUnion A = Finset.univ := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      have hSne : S.Nonempty := ⟨b, Finset.mem_insert_self b _⟩
      obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image S (fun y => σ.symm y) hSne
      refine ⟨x, hxS, ?_⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hyS hyne
      have hle : σ.symm x ≤ σ.symm y := hxmin y hyS
      exact lt_of_le_of_ne hle (fun heq => hyne (σ.symm.injective heq).symm)
    have hsum := Finset.card_biUnion hdisj
    rw [hcover, Finset.card_univ] at hsum
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul, hS_card, hAb_eq] at hsum
    exact hsum.symm
  rw [Finset.sum_congr rfl hper_b, Finset.sum_const, smul_eq_mul]

/-- Exact uniform expectation of `leadingByzCount B σ` over `σ : Equiv.Perm (Fin n)`
(Table 1 & Section 4 line 495). -/
noncomputable def expectedLeadingByz {n : ℕ} (B : Finset (Fin n)) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (leadingByzCount B σ : ℝ)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- Exact closed form: `expectedLeadingByz B = f / (n - f + 1)`. -/
theorem expectedLeadingByz_eq {n : ℕ} (B : Finset (Fin n)) :
    expectedLeadingByz B = (B.card : ℝ) / ((n - B.card + 1 : ℕ) : ℝ) := by
  unfold expectedLeadingByz
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  have hdenom_pos : (0 : ℝ) < ((n - B.card + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (n - B.card)
  rw [div_eq_div_iff (ne_of_gt hcard_pos) (ne_of_gt hdenom_pos)]
  have hnat := sum_leadingByzCount_eq B
  have hreal : ((n - B.card + 1 : ℕ) : ℝ) *
      (∑ σ : Equiv.Perm (Fin n), (leadingByzCount B σ : ℝ)) =
      (B.card : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Under optimal resilience `f ≤ t < n / 3`, the expected run of consecutive Byzantine leaders
before the next correct leader in a random permutation is strictly less than `1 / 2`. -/
theorem expectedLeadingByz_lt_half {P : FeverParams} {B : Finset (Fin P.n)}
    (hB : B.card ≤ P.t) : expectedLeadingByz B < 1 / 2 := by
  rw [expectedLeadingByz_eq]
  have h3t : 3 * P.t < P.n := P.three_mul_t_lt
  have hdenom_pos : (0 : ℝ) < ((P.n - B.card + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (P.n - B.card)
  rw [div_lt_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
  have hnat : 2 * B.card < P.n - B.card + 1 := by omega
  have hreal : (2 * B.card : ℝ) < ((P.n - B.card + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Table 1 / Line 495 (Static oblivious adversary)**: across two consecutive independent random
permutations (covering any wraparound between `v₀` and `v₁` in Lemma 5), the expected count
`f*` of Byzantine leaders satisfies `𝔼[f*] < 2 = O(1)`, yielding expected Fever word complexity
`≤ 8 * n = O(n)` and expected latency `≤ 4 * k * x * Δ = O(Δ)`. -/
theorem expected_random_leader_bounds {P : FeverParams} {B : Finset (Fin P.n)}
    (hB : B.card ≤ P.t) :
    4 * expectedLeadingByz B < 2 ∧
    (4 * expectedLeadingByz B + 6) * (P.n : ℝ) < 8 * (P.n : ℝ) ∧
    (4 * expectedLeadingByz B + 2) * (P.k : ℝ) * P.Γ < 4 * (P.k : ℝ) * P.Γ := by
  have hlt : expectedLeadingByz B < 1 / 2 := expectedLeadingByz_lt_half hB
  have hn : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast P.hn
  have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.hk_pos
  have hkΓ : 0 < (P.k : ℝ) * P.Γ := mul_pos hk P.hΓ_pos
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith
  · nlinarith

end RandomLeaders

/-! ### Part 2: Bounded Clock Drift & Oscillating Synchrony (Section 5.2, lines 508–536) -/

section BoundedDrift

/-- Continuous-time model of Fever under bounded hardware clock drift `ρ` and oscillating
synchronous/asynchronous intervals `(t_i, t_i + ℓ)` (Section 5.2, lines 508–536 of
`arXiv:2301.09881`).

The model abstracts the three structural clock-spread properties established in Section 5.2:
1. Initial partial clock synchronisation with tighter bound `Δ₀ ≤ Δ` (`(†_{Δ₀, 0})`).
2. Every synchronous interval `(t_i, t_i + ℓ)` during which `(†_{Γ, τ})` holds contains a
   resynchronisation point `τ_s ∈ [t_i, t_i + ℓ]` where `(†_{Δ₀, τ_s})` is restored.
3. Between any resynchronisation point `τ₀` and a later time `τ ≥ τ₀`, clock drift at rate `≤ ρ`
   per clock (relative rate `≤ 2 * ρ`), combined with VC jumps (which preserve spread up to
   drift) and QC jumps (which reset spread to at most `Γ - (1 - ρ) * u` thanks to minimum QC
   formation latency `u`), keeps the spread bounded by
   `max Δ₀ (Γ - (1 - ρ) * u) + 2 * ρ * (τ - τ₀)`. -/
structure BoundedDriftModel (P : FeverParams) where
  /-- Set of Byzantine processors (`|B| ≤ t`). -/
  byzantine : Finset (Fin P.n)
  /-- Resilience bound `|B| ≤ t`. -/
  hbyz : byzantine.card ≤ P.t
  /-- Local clock values `clock p τ` of processor `p` at global time `τ`. -/
  clock : Fin P.n → ℝ → ℝ
  /-- Hardware clock drift rate `ρ` (`0 ≤ ρ < 1`). -/
  ρ : ℝ
  /-- Drift rate is non-negative. -/
  hρ_nonneg : 0 ≤ ρ
  /-- Drift rate is strictly less than `1`. -/
  hρ_lt_one : ρ < 1
  /-- Tighter resynchronisation spread `Δ₀` (in Section 5.2, `Δ₀ = Δ` with `Γ = 2 * Δ`). -/
  Δ₀ : ℝ
  /-- `Δ₀ ≤ Δ`. -/
  hΔ₀_le : Δ₀ ≤ P.Δ
  /-- Minimum elapsed time `u > 0` between `t + 1` correct processors entering a view and a
  correct processor seeing a QC for that view (line 525). -/
  u : ℝ
  /-- `0 < u`. -/
  hu_pos : 0 < u
  /-- Length `ℓ ≥ 0` of each synchronous interval `(t_i, t_i + ℓ)` (line 514: `ℓ = 3(t + 3)Γ`). -/
  ℓ : ℝ
  /-- `0 ≤ ℓ`. -/
  hℓ_nonneg : 0 ≤ ℓ
  /-- Maximum separation `T_max > 0` between consecutive synchronous intervals (line 524). -/
  T_max : ℝ
  /-- `0 < T_max`. -/
  hT_pos : 0 < T_max
  /-- Sequence `(t_i)_{i ≥ 0}` of start times of synchronous intervals `(t_i, t_i + ℓ)`. -/
  syncStart : ℕ → ℝ
  /-- `0 ≤ t_0`. -/
  hsync_zero_nonneg : 0 ≤ syncStart 0
  /-- `t_0 < T_max` (line 524). -/
  hsync_zero_lt : syncStart 0 < T_max
  /-- Consecutive intervals are disjoint: `t_i + ℓ ≤ t_{i+1}` (line 517). -/
  hsync_step_ge : ∀ i, syncStart i + ℓ ≤ syncStart (i + 1)
  /-- Consecutive intervals occur within `T_max`: `t_{i+1} - t_i < T_max` (line 524). -/
  hsync_step_lt : ∀ i, syncStart (i + 1) - syncStart i < T_max
  /-- Synchronous intervals cover all non-negative times (`t_i → ∞`). -/
  hsync_unbounded : ∀ τ : ℝ, ∃ i : ℕ, τ < syncStart i
  /-- Initial tighter clock synchronisation `(†_{Δ₀, 0})` (line 526). -/
  hinit_tight : PartialClockSync P byzantine Δ₀ (fun p => clock p 0)
  /-- Bullet 1 (line 530): if `(†_{Γ, τ})` holds throughout `[0, t_i + ℓ]`, then the synchronous
  interval `[t_i, t_i + ℓ]` restores `(†_{Δ₀, τ_s})` at some `τ_s ∈ [t_i, t_i + ℓ]`. -/
  hsync_restore : ∀ i,
    (∀ τ, 0 ≤ τ → τ ≤ syncStart i + ℓ → PartialClockSync P byzantine P.Γ (fun p => clock p τ)) →
    ∃ τs, syncStart i ≤ τs ∧ τs ≤ syncStart i + ℓ ∧
      PartialClockSync P byzantine Δ₀ (fun p => clock p τs)
  /-- Bullets 2–3 (lines 531–532): starting from any time `τ₀ ≥ 0` with spread `Γ₀`
  (`(†_{Γ₀, τ₀})`), by time `τ ≥ τ₀` the spread grows by at most `2 * ρ * (τ - τ₀)` from
  `max Γ₀ (Γ - (1 - ρ) * u)` (VC jumps do not increase spread; QC jumps reset spread to at most
  `Γ - (1 - ρ) * u`). -/
  hspread_evolution : ∀ τ₀ τ Γ₀, 0 ≤ τ₀ → τ₀ ≤ τ →
    PartialClockSync P byzantine Γ₀ (fun p => clock p τ₀) →
    PartialClockSync P byzantine (max Γ₀ (P.Γ - (1 - ρ) * u) + 2 * ρ * (τ - τ₀))
      (fun p => clock p τ)

namespace BoundedDriftModel

variable {P : FeverParams} (M : BoundedDriftModel P)

/-- **Section 5.2 Preservation Theorem** (lines 528–535 of `arXiv:2301.09881`): if the drift over
`2 * T_max` (the maximum elapsed time from a resynchronisation point `τ_s ≥ t_{i-1}` to any
point `τ < t_{i+1}`) fits within the headroom `min (Γ - Δ₀) ((1 - ρ) * u)`, then partial clock
synchronisation `(†_{Γ, τ})` holds for **all** `τ ≥ 0`. -/
theorem partialClockSync_forever
    (hbudget_Δ : M.Δ₀ + 2 * M.ρ * (2 * M.T_max) ≤ P.Γ)
    (hbudget_u : 2 * M.ρ * (2 * M.T_max) ≤ (1 - M.ρ) * M.u) :
    ∀ τ : ℝ, 0 ≤ τ → PartialClockSync P M.byzantine P.Γ (fun p => M.clock p τ) := by
  have hmax : max M.Δ₀ (P.Γ - (1 - M.ρ) * M.u) + 2 * M.ρ * (2 * M.T_max) ≤ P.Γ := by
    rcases le_total M.Δ₀ (P.Γ - (1 - M.ρ) * M.u) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  have hsync_nonneg : ∀ m : ℕ, 0 ≤ M.syncStart m := by
    intro m
    induction m with
    | zero => exact M.hsync_zero_nonneg
    | succ m ihm => linarith [M.hsync_step_ge m, M.hℓ_nonneg]
  have hpropagate : ∀ τ₀ τ, 0 ≤ τ₀ → τ₀ ≤ τ → τ - τ₀ ≤ 2 * M.T_max →
      PartialClockSync P M.byzantine M.Δ₀ (fun p => M.clock p τ₀) →
      PartialClockSync P M.byzantine P.Γ (fun p => M.clock p τ) := by
    intro τ₀ τ hτ₀ hle hdiff hsync₀
    refine (M.hspread_evolution τ₀ τ M.Δ₀ hτ₀ hle hsync₀).mono ?_
    have h2ρ : 0 ≤ 2 * M.ρ := by linarith [M.hρ_nonneg]
    have hdrift : 2 * M.ρ * (τ - τ₀) ≤ 2 * M.ρ * (2 * M.T_max) := by nlinarith
    linarith
  -- Prove by induction on `i : ℕ` that `(†_{Γ, τ})` holds for all `0 ≤ τ ≤ syncStart i`.
  have hind : ∀ i : ℕ, ∀ τ : ℝ, 0 ≤ τ → τ ≤ M.syncStart i →
      PartialClockSync P M.byzantine P.Γ (fun p => M.clock p τ) := by
    intro i
    induction i with
    | zero =>
      intro τ hτ0 hτ_le
      exact hpropagate 0 τ (le_refl 0) hτ0 (by linarith [M.hsync_zero_lt, M.hT_pos]) M.hinit_tight
    | succ i ih =>
      -- First extend from `[0, syncStart i]` to `[0, syncStart i + ℓ]`
      have hbound_i : ∀ τ : ℝ, 0 ≤ τ → τ ≤ M.syncStart i + M.ℓ →
          PartialClockSync P M.byzantine P.Γ (fun p => M.clock p τ) := by
        intro τ hτ0 hτ_le
        rcases le_or_gt τ (M.syncStart i) with hle | hgt
        · exact ih τ hτ0 hle
        · have hτ_le_next : τ ≤ M.syncStart (i + 1) := le_trans hτ_le (M.hsync_step_ge i)
          cases i with
          | zero =>
            exact hpropagate 0 τ (le_refl 0) hτ0
              (by linarith [M.hsync_zero_lt, M.hsync_step_lt 0]) M.hinit_tight
          | succ j =>
            have hprev_all : ∀ τ', 0 ≤ τ' → τ' ≤ M.syncStart j + M.ℓ →
                PartialClockSync P M.byzantine P.Γ (fun p => M.clock p τ') :=
              fun τ' h0 hle' => ih τ' h0 (le_trans hle' (M.hsync_step_ge j))
            obtain ⟨τs, hτs_ge, _, hτs_sync⟩ := M.hsync_restore j hprev_all
            have hτs_le_τ : τs ≤ τ := by linarith [M.hsync_step_ge j]
            exact hpropagate τs τ (le_trans (hsync_nonneg j) hτs_ge) hτs_le_τ
              (by linarith [M.hsync_step_lt j, M.hsync_step_lt (j + 1)]) hτs_sync
      -- Now restore at `syncStart i` and propagate across `[syncStart i, syncStart (i + 1)]`.
      obtain ⟨τs, hτs_ge, hτs_le, hτs_sync⟩ := M.hsync_restore i hbound_i
      intro τ hτ0 hτ_le
      rcases le_or_gt τ τs with hle | hgt
      · exact hbound_i τ hτ0 (le_trans hle hτs_le)
      · exact hpropagate τs τ (le_trans (hsync_nonneg i) hτs_ge) (le_of_lt hgt)
          (by linarith [M.hsync_step_lt i, M.hT_pos]) hτs_sync
  intro τ hτ0
  obtain ⟨i, hi⟩ := M.hsync_unbounded τ
  exact hind i τ hτ0 (le_of_lt hi)

end BoundedDriftModel

/-- **Section 5.2 Concrete Atomic-Clock Instantiation** (lines 522–535 of `arXiv:2301.09881`):
with `Δ = 1` s, `Γ = 2` s, `u = 10⁻²` s, atomic-clock drift `ρ = 1 s / (10⁸ years)` (with
`1 year = 31557600 s`), and synchronous interval gap `T_max = 10⁵ years`, both drift budget
inequalities of `BoundedDriftModel.partialClockSync_forever` hold with strict slack (the drift
budget is `≈ 5 × 10⁵` years, well above `2 * T_max = 2 × 10⁵` years). -/
theorem atomic_clock_drift_budget :
    let yearSec : ℝ := 31557600
    let Δ : ℝ := 1
    let Γ : ℝ := 2
    let u : ℝ := (1 : ℝ) / 100
    let ρ : ℝ := 1 / (100000000 * yearSec)
    let T_max : ℝ := 100000 * yearSec
    Δ + 2 * ρ * (2 * T_max) ≤ Γ ∧ 2 * ρ * (2 * T_max) ≤ (1 - ρ) * u := by
  norm_num

end BoundedDrift

end Papers.arxiv_2301_09881
