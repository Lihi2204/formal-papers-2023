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
public import Papers.arxiv_2301_09881.DriftingExecution
public import Papers.arxiv_2301_09881.ScheduledExecution

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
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
   `f / (n - f + 1) < 1 / 2` (for `f ≤ t < n / 3`). Coupling three successive permutations plus
   a round-robin fallback (`permLead3`) to schedule-parameterized continuous-time executions
   (`ObliviousRandomLeaderExecutions`, under the `σ`-independent GST epoch restriction
   `eCur ∈ [n, 2n)`), we prove that the uniform expectation of execution latency `t* - GST` is
   `< 3 * k * Γ = O(Δ)` and the uniform expectation of Fever word complexity in
   `(GST + 2 * Δ, t*]` is `< 8 * n = O(n)`.
2. **Bounded clock drift under oscillating synchrony and asynchrony** (Section 5.2,
   lines 508–536): `DriftingTrace` and `DriftingFeverExecution` (in `DriftingTrace.lean` and
   `DriftingExecution.lean`, publicly re-exported here) derive `spread_evolution`, `sync_restore`,
   and `partialClockSync_forever` as **theorems** from the trace-level semantics under the sharp
   repaired spacing condition `(1 + ρ) / (1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ`. This
   module also records `atomic_clock_drift_budget_drift` and preserves the compatibility wrapper
   `BoundedDriftModel`.

## Main definitions

* `leadingByzCount`, `expectedLeadingByz`: Byzantine-leader prefix count and uniform expectation.
* `permLead3`, `ObliviousRandomLeaderExecutions`: Continuous-time execution family under three
  successive random leader permutations (with round-robin fallback for `e ≥ 3n`) against a static
  oblivious adversary fixing `byzantine`, `gst`, and `eCur ∈ [n, 2n)` independently of `σ`.
* `BoundedDriftModel`: Abstracted Section 5.2 spread-evolution wrapper preserved for compatibility.

## Main results

* `sum_leadingByzCount_eq`, `expectedLeadingByz_eq`, `expectedLeadingByz_lt_half`,
  `expected_random_leader_bounds`.
* `expected_random_leader_latency`, `expected_random_leader_word_complexity`.
* `atomic_clock_drift_budget_drift`: Verifies
  `(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ` and the atomic-clock drift budget
  for `Γ = 6Δ`, `x_vc = 2`.
* `BoundedDriftModel.partialClockSync_forever`, `atomic_clock_drift_budget`.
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


/-- Epoch leader schedule built from three successive permutations
`σ : Fin 3 → Equiv.Perm (Fin P.n)` covering epochs `[0, 3 * n)`, followed by round-robin fallback
for `e ≥ 3 * n`. -/
def permLead3 {P : FeverParams} (σ : Fin 3 → Equiv.Perm (Fin P.n)) (e : ℕ) : Fin P.n :=
  if h0 : e < P.n then σ 0 ⟨e, h0⟩
  else if h1 : e < 2 * P.n then σ 1 ⟨e - P.n, by omega⟩
  else if h2 : e < 3 * P.n then σ 2 ⟨e - 2 * P.n, by omega⟩
  else ⟨e % P.n, Nat.mod_lt e P.hn⟩

/-- Under `permLead3 σ` and `|B| ≤ t`, infinitely many future epochs have a correct leader. -/
theorem permLead3_future {P : FeverParams} (B : Finset (Fin P.n)) (hB : B.card ≤ P.t)
    (σ : Fin 3 → Equiv.Perm (Fin P.n)) :
    ∀ e₀ : ℕ, ∃ e ≥ e₀, permLead3 σ e ∉ B := by
  intro e₀
  obtain ⟨c, hc⟩ := correctSet_nonempty hB
  rw [mem_correctSet_iff] at hc
  refine ⟨(e₀ / P.n + 3) * P.n + c.val, ?_, ?_⟩
  · have hdiv := Nat.div_add_mod e₀ P.n
    have hmod := Nat.mod_lt e₀ P.hn
    have hcomm : P.n * (e₀ / P.n) = (e₀ / P.n) * P.n := Nat.mul_comm _ _
    nlinarith
  · have hmul : 3 * P.n ≤ (e₀ / P.n + 3) * P.n :=
      Nat.mul_le_mul_right P.n (Nat.le_add_left 3 (e₀ / P.n))
    have hge3 : ¬ (e₀ / P.n + 3) * P.n + c.val < 3 * P.n := by omega
    have hge1 : ¬ (e₀ / P.n + 3) * P.n + c.val < P.n := by omega
    have hge2 : ¬ (e₀ / P.n + 3) * P.n + c.val < 2 * P.n := by omega
    unfold permLead3
    split_ifs
    have hmod : ((e₀ / P.n + 3) * P.n + c.val) % P.n = c.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    have hfin : (⟨((e₀ / P.n + 3) * P.n + c.val) % P.n,
        Nat.mod_lt _ P.hn⟩ : Fin P.n) = c := Fin.ext hmod
    rwa [hfin]

private def shiftPerm (P : FeverParams) (a : ℕ) : Equiv.Perm (Fin P.n) where
  toFun j := ⟨(a + j.val) % P.n, Nat.mod_lt _ P.hn⟩
  invFun k := ⟨(P.n - a % P.n + k.val) % P.n, Nat.mod_lt _ P.hn⟩
  left_inv j := by
    ext; dsimp only
    have hmod_lt : a % P.n < P.n := Nat.mod_lt a P.hn
    have hdiv : (a / P.n) * P.n + a % P.n = a := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod a P.n
    have h1 : (P.n - a % P.n + (a + j.val) % P.n) % P.n =
        (P.n - a % P.n + (a + j.val)) % P.n := by
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : P.n - a % P.n + (a + j.val) = (1 + a / P.n) * P.n + j.val := by
      have hsub : P.n - a % P.n + (a + j.val) = P.n + (a / P.n) * P.n + j.val := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
    rw [h1, h2, Nat.add_comm ((1 + a / P.n) * P.n) j.val, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt j.isLt]
  right_inv k := by
    ext; dsimp only
    have hmod_lt : a % P.n < P.n := Nat.mod_lt a P.hn
    have hdiv : (a / P.n) * P.n + a % P.n = a := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod a P.n
    have h1 : (a + (P.n - a % P.n + k.val) % P.n) % P.n =
        (a + (P.n - a % P.n + k.val)) % P.n := by
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : a + (P.n - a % P.n + k.val) = (a / P.n + 1) * P.n + k.val := by
      have hsub : a + (P.n - a % P.n + k.val) = (a / P.n) * P.n + P.n + k.val := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
    rw [h1, h2, Nat.add_comm ((a / P.n + 1) * P.n) k.val, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt k.isLt]

private def revPerm (P : FeverParams) : Equiv.Perm (Fin P.n) where
  toFun j := ⟨P.n - 1 - j.val, by omega⟩
  invFun j := ⟨P.n - 1 - j.val, by omega⟩
  left_inv j := by ext; dsimp only; omega
  right_inv j := by ext; dsimp only; omega

private theorem exists_first_correct_index {P : FeverParams} (B : Finset (Fin P.n))
    (hB : B.card ≤ P.t) (π : Equiv.Perm (Fin P.n)) :
    ∃ r : Fin P.n, π r ∉ B ∧ (∀ i : Fin P.n, i < r → π i ∈ B) ∧
      leadingByzCount B π = r.val := by
  classical
  have hne : (Finset.univ.filter fun i : Fin P.n => π i ∉ B).Nonempty := by
    obtain ⟨c, hc⟩ := correctSet_nonempty hB
    rw [mem_correctSet_iff] at hc
    exact ⟨π.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc⟩⟩
  set r := (Finset.univ.filter fun i : Fin P.n => π i ∉ B).min' hne
  have hr_mem := Finset.min'_mem _ hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_mem
  have hr_min : ∀ i : Fin P.n, i < r → π i ∈ B := by
    intro i hi
    by_contra hnot
    have hmem : i ∈ Finset.univ.filter fun j : Fin P.n => π j ∉ B :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    exact absurd (lt_of_lt_of_le hi (Finset.min'_le _ i hmem)) (lt_irrefl i)
  exact ⟨r, hr_mem, hr_min, leadingByzCount_eq_first_correct_index π hr_mem hr_min⟩

/-- Sum invariance under right multiplication by any fixed permutation `π`. -/
theorem sum_leadingByzCount_mul_right {n : ℕ} (B : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), (leadingByzCount B (σ * π) : ℝ)) =
      ∑ σ : Equiv.Perm (Fin n), (leadingByzCount B σ : ℝ) :=
  Fintype.sum_equiv (Equiv.mulRight π) _ _ fun _ => rfl

/-- A static oblivious adversary fixing `byzantine`, `gst`, and the current epoch
`e_cur ∈ [n, 2n)` reached at `GST` independently of the random leader permutations
`σ : Fin 3 → Equiv.Perm (Fin P.n)`, producing a family of valid `ScheduledFeverExecution`s
under `permLead3 σ` (Section 4 line 495 & Table 1). -/
structure ObliviousRandomLeaderExecutions (P : FeverParams) where
  /-- Fixed Byzantine set chosen at start without knowledge of `σ`. -/
  byzantine : Finset (Fin P.n)
  /-- Resilience bound `|B| ≤ t`. -/
  hbyz : byzantine.card ≤ P.t
  /-- Fixed `GST ≥ 0` chosen without knowledge of `σ`. -/
  gst : ℝ
  /-- `0 ≤ gst`. -/
  hgst : 0 ≤ gst
  /-- Epoch reached by maximum-clock correct processor at `GST`, fixed inside `[n, 2n)`. -/
  eCur : ℕ
  /-- `n ≤ eCur`. -/
  he_cur_lo : P.n ≤ eCur
  /-- `eCur < 2 * n`. -/
  he_cur_hi : eCur < 2 * P.n
  /-- Execution trace for each random permutation triple `σ : Fin 3 → Equiv.Perm (Fin P.n)`. -/
  exec : ∀ σ : Fin 3 → Equiv.Perm (Fin P.n), ScheduledFeverExecution P (permLead3 σ)
  /-- All executions share the oblivious adversary's Byzantine set. -/
  hbyz_eq : ∀ σ, (exec σ).byzantine = byzantine
  /-- All executions share the oblivious adversary's `gst`. -/
  hgst_eq : ∀ σ, (exec σ).gst = gst
  /-- In every execution, a maximum-clock correct processor at `GST` is in epoch `eCur`. -/
  hgst_epoch : ∀ σ, ∃ (p : Fin P.n) (v : ℕ), p ∉ byzantine ∧
    (∀ q, q ∉ byzantine → (exec σ).toRawTrace.clock q gst ≤ (exec σ).toRawTrace.clock p gst) ∧
    (exec σ).toRawTrace.view p gst = some v ∧ v / P.k = eCur

private theorem permLead3_fwd_bound {P : FeverParams} (B : Finset (Fin P.n))
    (hB : B.card ≤ P.t) {e_cur : ℕ} (hlo : P.n ≤ e_cur) (hhi : e_cur < 2 * P.n)
    (σ : Fin 3 → Equiv.Perm (Fin P.n)) :
    let m := e_cur - P.n
    ∃ d ≤ leadingByzCount B (σ 1 * shiftPerm P (m + 1)) + leadingByzCount B (σ 2),
      permLead3 σ (e_cur + 1 + d) ∉ B := by
  intro m
  obtain ⟨r₁, hr₁_corr, _, hr₁_eq⟩ :=
    exists_first_correct_index B hB (σ 1 * shiftPerm P (m + 1))
  obtain ⟨r₂, hr₂_corr, _, hr₂_eq⟩ := exists_first_correct_index B hB (σ 2)
  rw [hr₁_eq, hr₂_eq]
  by_cases hlt : m + 1 + r₁.val < P.n
  · refine ⟨r₁.val, Nat.le_add_right _ _, ?_⟩
    have hge1 : ¬ e_cur + 1 + r₁.val < P.n := by omega
    have hlt2 : e_cur + 1 + r₁.val < 2 * P.n := by omega
    unfold permLead3
    split_ifs
    have hmod : (m + 1 + r₁.val) % P.n = m + 1 + r₁.val := Nat.mod_eq_of_lt hlt
    have hfin : (⟨e_cur + 1 + r₁.val - P.n, by omega⟩ : Fin P.n) = shiftPerm P (m + 1) r₁ := by
      ext; dsimp [shiftPerm]; rw [hmod]; omega
    rw [hfin]
    exact hr₁_corr
  · have hr₂_lt : r₂.val < P.n := r₂.isLt
    refine ⟨(P.n - 1 - m) + r₂.val, by omega, ?_⟩
    have heq : e_cur + 1 + ((P.n - 1 - m) + r₂.val) = 2 * P.n + r₂.val := by omega
    have hge1 : ¬ 2 * P.n + r₂.val < P.n := by omega
    have hge2 : ¬ 2 * P.n + r₂.val < 2 * P.n := by omega
    have hlt3 : 2 * P.n + r₂.val < 3 * P.n := by omega
    rw [heq]
    unfold permLead3
    split_ifs
    have hfin : (⟨2 * P.n + r₂.val - 2 * P.n, by omega⟩ : Fin P.n) = r₂ := by
      ext; dsimp only; omega
    rw [hfin]
    exact hr₂_corr

private theorem permLead3_bwd_bound {P : FeverParams} (B : Finset (Fin P.n))
    (hB : B.card ≤ P.t) {e_cur : ℕ} (hlo : P.n ≤ e_cur) (hhi : e_cur < 2 * P.n)
    (σ : Fin 3 → Equiv.Perm (Fin P.n)) :
    let m := e_cur - P.n
    ∃ e₀ < e_cur, permLead3 σ e₀ ∉ B ∧
      e_cur - e₀ ≤
        leadingByzCount B (σ 1 * (shiftPerm P m * revPerm P)) +
          leadingByzCount B (σ 0 * revPerm P) + 1 := by
  intro m
  obtain ⟨r₁, hr₁_corr, _, hr₁_eq⟩ :=
    exists_first_correct_index B hB (σ 1 * (shiftPerm P m * revPerm P))
  obtain ⟨r₀, hr₀_corr, _, hr₀_eq⟩ := exists_first_correct_index B hB (σ 0 * revPerm P)
  rw [hr₁_eq, hr₀_eq]
  have hr₀_lt : r₀.val < P.n := r₀.isLt
  by_cases hlt : r₁.val < m
  · refine ⟨e_cur - 1 - r₁.val, by omega, ?_, by omega⟩
    have hge1 : ¬ e_cur - 1 - r₁.val < P.n := by omega
    have hlt2 : e_cur - 1 - r₁.val < 2 * P.n := by omega
    unfold permLead3
    split_ifs
    have hfin : (⟨e_cur - 1 - r₁.val - P.n, by omega⟩ : Fin P.n) =
        (shiftPerm P m * revPerm P) r₁ := by
      ext; dsimp [Equiv.Perm.mul_apply, shiftPerm, revPerm]
      have hsum : m + (P.n - 1 - r₁.val) = P.n + (m - 1 - r₁.val) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hfin]
    exact hr₁_corr
  · refine ⟨P.n - 1 - r₀.val, by omega, ?_, by omega⟩
    have hlt1 : P.n - 1 - r₀.val < P.n := by omega
    unfold permLead3
    split_ifs
    have hfin : (⟨P.n - 1 - r₀.val, hlt1⟩ : Fin P.n) = revPerm P r₀ := by
      ext; rfl
    rw [hfin]
    exact hr₀_corr

private def fin3Equiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun f := (f 0, f 1, f 2)
  invFun x i := match i with
    | 0 => x.1
    | 1 => x.2.1
    | 2 => x.2.2
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨a, b, c⟩
    rfl

private theorem sum_fin3_comp {P : FeverParams} (idx : Fin 3)
    (f : Equiv.Perm (Fin P.n) → ℝ) :
    (∑ σ : Fin 3 → Equiv.Perm (Fin P.n), f (σ idx)) =
      (Fintype.card (Equiv.Perm (Fin P.n)) : ℝ) ^ 2 *
        ∑ τ : Equiv.Perm (Fin P.n), f τ := by
  fin_cases idx <;> dsimp
  · rw [Fintype.sum_equiv (fin3Equiv _) (fun σ => f (σ 0)) (fun x => f x.1) fun _ => rfl]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  · rw [Fintype.sum_equiv (fin3Equiv _) (fun σ => f (σ 1)) (fun x => f x.2.1) fun _ => rfl]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  · rw [Fintype.sum_equiv (fin3Equiv _) (fun σ => f (σ 2)) (fun x => f x.2.2) fun _ => rfl]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

private theorem avg_fin3_leadingByz {P : FeverParams} (B : Finset (Fin P.n))
    (π : Equiv.Perm (Fin P.n)) (idx : Fin 3) :
    (∑ σ : Fin 3 → Equiv.Perm (Fin P.n), (leadingByzCount B (σ idx * π) : ℝ)) /
      (Fintype.card (Fin 3 → Equiv.Perm (Fin P.n)) : ℝ) = expectedLeadingByz B := by
  have hcard3 : (Fintype.card (Fin 3 → Equiv.Perm (Fin P.n)) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin P.n)) : ℝ) ^ 3 := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have hsum : (∑ σ : Fin 3 → Equiv.Perm (Fin P.n), (leadingByzCount B (σ idx * π) : ℝ)) =
      (Fintype.card (Equiv.Perm (Fin P.n)) : ℝ) ^ 2 *
        ∑ τ : Equiv.Perm (Fin P.n), (leadingByzCount B τ : ℝ) := by
    rw [← sum_leadingByzCount_mul_right B π]
    exact sum_fin3_comp (P := P) idx fun τ => (leadingByzCount B (τ * π) : ℝ)
  have hpos : (Fintype.card (Equiv.Perm (Fin P.n)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin P.n))).ne'
  rw [hsum, hcard3, expectedLeadingByz]
  field_simp

/-- **Table 1 / Line 495 (Trace-coupled expected latency bound)**: over three independent
uniform random leader permutations against a static oblivious adversary,
`𝔼[t* - GST] ≤ (2 * 𝔼[leadingByz] + 2) * k * Γ < 3 * k * Γ = O(Δ)`. -/
theorem expected_random_leader_latency {P : FeverParams}
    (F : ObliviousRandomLeaderExecutions P) :
    (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
        ((F.exec σ).tStar (by rw [F.hbyz_eq]; exact permLead3_future F.byzantine F.hbyz σ) -
          F.gst)) /
      (Fintype.card (Fin 3 → Equiv.Perm (Fin P.n)) : ℝ) <
      3 * (P.k : ℝ) * P.Γ := by
  let m := F.eCur - P.n
  let hfut : ∀ σ, ∀ e₀ : ℕ, ∃ e ≥ e₀, permLead3 σ e ∉ (F.exec σ).byzantine :=
    fun σ => by rw [F.hbyz_eq]; exact permLead3_future F.byzantine F.hbyz σ
  let d_fwd : (Fin 3 → Equiv.Perm (Fin P.n)) → ℕ := fun σ =>
    leadingByzCount F.byzantine (σ 1 * shiftPerm P (m + 1)) +
      leadingByzCount F.byzantine (σ 2)
  have hpt : ∀ σ : Fin 3 → Equiv.Perm (Fin P.n),
      (F.exec σ).tStar (hfut σ) - F.gst ≤
        (((d_fwd σ : ℝ) + 2) * (P.k : ℝ) * P.Γ) := by
    intro σ
    obtain ⟨p, v, hp, hmax, hpv, hv_div⟩ := F.hgst_epoch σ
    have hp' : p ∉ (F.exec σ).byzantine := by rwa [F.hbyz_eq]
    have hmax' : ∀ q, q ∉ (F.exec σ).byzantine →
        (F.exec σ).toRawTrace.clock q (F.exec σ).gst ≤
          (F.exec σ).toRawTrace.clock p (F.exec σ).gst := by
      intro q hq; rw [F.hgst_eq]; exact hmax q (by rwa [F.hbyz_eq] at hq)
    have hpv' : (F.exec σ).toRawTrace.view p (F.exec σ).gst = some v := by
      rwa [F.hgst_eq]
    have hfwd : ∃ d ≤ d_fwd σ, permLead3 σ (v / P.k + 1 + d) ∉ (F.exec σ).byzantine := by
      rw [hv_div, F.hbyz_eq]
      exact permLead3_fwd_bound F.byzantine F.hbyz F.he_cur_lo F.he_cur_hi σ
    have hlat := (F.exec σ).latency_le_of_gst_epoch (hfut σ) hp' hmax' hpv' hfwd
    rw [F.hgst_eq] at hlat
    push_cast at hlat
    exact hlat
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin 3 → Equiv.Perm (Fin P.n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin 3 → Equiv.Perm (Fin P.n))
  have hsum_le := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hpt σ
  let C : ℝ := (Fintype.card (Fin 3 → Equiv.Perm (Fin P.n)) : ℝ)
  have hC_ne : C ≠ 0 := ne_of_gt hcard_pos
  have hsum_d :
      (∑ σ : Fin 3 → Equiv.Perm (Fin P.n), (((d_fwd σ : ℝ) + 2) * (P.k : ℝ) * P.Γ)) / C =
        (((∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 1 * shiftPerm P (m + 1)) : ℝ)) / C) +
          ((∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 2 * 1) : ℝ)) / C) + 2) *
          (P.k : ℝ) * P.Γ := by
    have hlin : (∑ σ : Fin 3 → Equiv.Perm (Fin P.n), (((d_fwd σ : ℝ) + 2) * (P.k : ℝ) * P.Γ)) =
        ((∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 1 * shiftPerm P (m + 1)) : ℝ)) +
          (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 2 * 1) : ℝ)) + 2 * C) *
          (P.k : ℝ) * P.Γ := by
      have h1 : ∀ σ : Fin 3 → Equiv.Perm (Fin P.n),
          (((d_fwd σ : ℝ) + 2) * (P.k : ℝ) * P.Γ) =
            ((leadingByzCount F.byzantine (σ 1 * shiftPerm P (m + 1)) : ℝ) +
              (leadingByzCount F.byzantine (σ 2 * 1) : ℝ) + 2) * ((P.k : ℝ) * P.Γ) := by
        intro σ; dsimp only [d_fwd]; push_cast; simp only [mul_one]; ring
      simp_rw [h1, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change ((∑ x : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (x 1 * shiftPerm P (m + 1)) : ℝ)) +
          (∑ x : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (x 2 * 1) : ℝ)) + C * 2) * ((P.k : ℝ) * P.Γ) = _
      ring
    rw [hlin]
    field_simp
  have havg_le : (∑ σ : Fin 3 → Equiv.Perm (Fin P.n), ((F.exec σ).tStar (hfut σ) - F.gst)) / C ≤
      (2 * expectedLeadingByz F.byzantine + 2) * (P.k : ℝ) * P.Γ := by
    calc (∑ σ : Fin 3 → Equiv.Perm (Fin P.n), ((F.exec σ).tStar (hfut σ) - F.gst)) / C
        ≤ (∑ σ : Fin 3 → Equiv.Perm (Fin P.n), (((d_fwd σ : ℝ) + 2) * (P.k : ℝ) * P.Γ)) / C :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hcard_pos)
      _ = (2 * expectedLeadingByz F.byzantine + 2) * (P.k : ℝ) * P.Γ := by
          rw [hsum_d, avg_fin3_leadingByz F.byzantine (shiftPerm P (m + 1)) 1,
            avg_fin3_leadingByz F.byzantine 1 2]
          ring
  have hlt := expectedLeadingByz_lt_half F.hbyz
  have hkΓ : 0 < (P.k : ℝ) * P.Γ := mul_pos (by exact_mod_cast P.hk_pos) P.hΓ_pos
  nlinarith

/-- **Table 1 / Line 495 (Trace-coupled expected word complexity bound)**: over three independent
uniform random leader permutations against a static oblivious adversary,
`𝔼[words in (GST + 2Δ, t*]] ≤ (4 * 𝔼[leadingByz] + 6) * n < 8 * n = O(n)`. -/
theorem expected_random_leader_word_complexity {P : FeverParams}
    (F : ObliviousRandomLeaderExecutions P) (V : ℕ) :
    (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
        ((F.exec σ).toRawTrace.scheduledFeverWordCount (permLead3 σ) (F.gst + 2 * P.Δ)
          ((F.exec σ).tStar (by rw [F.hbyz_eq]; exact permLead3_future F.byzantine F.hbyz σ))
          V : ℝ)) /
      (Fintype.card (Fin 3 → Equiv.Perm (Fin P.n)) : ℝ) <
      8 * (P.n : ℝ) := by
  let m := F.eCur - P.n
  let hfut : ∀ σ, ∀ e₀ : ℕ, ∃ e ≥ e₀, permLead3 σ e ∉ (F.exec σ).byzantine :=
    fun σ => by rw [F.hbyz_eq]; exact permLead3_future F.byzantine F.hbyz σ
  let d_fwd : (Fin 3 → Equiv.Perm (Fin P.n)) → ℕ := fun σ =>
    leadingByzCount F.byzantine (σ 1 * shiftPerm P (m + 1)) +
      leadingByzCount F.byzantine (σ 2)
  let d_bwd : (Fin 3 → Equiv.Perm (Fin P.n)) → ℕ := fun σ =>
    leadingByzCount F.byzantine (σ 1 * (shiftPerm P m * revPerm P)) +
      leadingByzCount F.byzantine (σ 0 * revPerm P)
  have hpt : ∀ σ : Fin 3 → Equiv.Perm (Fin P.n),
      ((F.exec σ).toRawTrace.scheduledFeverWordCount (permLead3 σ) (F.gst + 2 * P.Δ)
        ((F.exec σ).tStar (hfut σ)) V : ℝ) ≤
        (((d_fwd σ : ℝ) + (d_bwd σ : ℝ) + 6) * (P.n : ℝ)) := by
    intro σ
    obtain ⟨p, v, hp, hmax, hpv, hv_div⟩ := F.hgst_epoch σ
    have hp' : p ∉ (F.exec σ).byzantine := by rwa [F.hbyz_eq]
    have hmax' : ∀ q, q ∉ (F.exec σ).byzantine →
        (F.exec σ).toRawTrace.clock q (F.exec σ).gst ≤
          (F.exec σ).toRawTrace.clock p (F.exec σ).gst := by
      intro q hq; rw [F.hgst_eq]; exact hmax q (by rwa [F.hbyz_eq] at hq)
    have hpv' : (F.exec σ).toRawTrace.view p (F.exec σ).gst = some v := by
      rwa [F.hgst_eq]
    have hfwd : ∃ d ≤ d_fwd σ, permLead3 σ (v / P.k + 1 + d) ∉ (F.exec σ).byzantine := by
      rw [hv_div, F.hbyz_eq]
      exact permLead3_fwd_bound F.byzantine F.hbyz F.he_cur_lo F.he_cur_hi σ
    have hbwd : (∃ e₀ < v / P.k, permLead3 σ e₀ ∉ (F.exec σ).byzantine ∧
        v / P.k - e₀ ≤ d_bwd σ + 1) ∨ v / P.k ≤ d_bwd σ + 1 := by
      left; rw [hv_div, F.hbyz_eq]
      exact permLead3_bwd_bound F.byzantine F.hbyz F.he_cur_lo F.he_cur_hi σ
    have hw := (F.exec σ).wordCount_le_of_gst_epoch (hfut σ) hp' hmax' hpv' hfwd hbwd V
    rw [F.hgst_eq] at hw
    have hw_r : ((F.exec σ).toRawTrace.scheduledFeverWordCount (permLead3 σ) (F.gst + 2 * P.Δ)
        ((F.exec σ).tStar (hfut σ)) V : ℝ) ≤
        ((d_fwd σ + d_bwd σ + 6 : ℕ) : ℝ) * (P.n : ℝ) := by exact_mod_cast hw
    push_cast at hw_r
    exact hw_r
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin 3 → Equiv.Perm (Fin P.n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin 3 → Equiv.Perm (Fin P.n))
  have hsum_le := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hpt σ
  let C : ℝ := (Fintype.card (Fin 3 → Equiv.Perm (Fin P.n)) : ℝ)
  have hC_ne : C ≠ 0 := ne_of_gt hcard_pos
  have hsum_w :
      (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
          (((d_fwd σ : ℝ) + (d_bwd σ : ℝ) + 6) * (P.n : ℝ))) / C =
        (((∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 1 * shiftPerm P (m + 1)) : ℝ)) / C) +
          ((∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 2 * 1) : ℝ)) / C) +
          ((∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 1 * (shiftPerm P m * revPerm P)) : ℝ)) / C) +
          ((∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 0 * revPerm P) : ℝ)) / C) + 6) * (P.n : ℝ) := by
    have hlin : (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
          (((d_fwd σ : ℝ) + (d_bwd σ : ℝ) + 6) * (P.n : ℝ))) =
        ((∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 1 * shiftPerm P (m + 1)) : ℝ)) +
          (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 2 * 1) : ℝ)) +
          (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 1 * (shiftPerm P m * revPerm P)) : ℝ)) +
          (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (σ 0 * revPerm P) : ℝ)) + 6 * C) * (P.n : ℝ) := by
      have h1 : ∀ σ : Fin 3 → Equiv.Perm (Fin P.n),
          (((d_fwd σ : ℝ) + (d_bwd σ : ℝ) + 6) * (P.n : ℝ)) =
            ((leadingByzCount F.byzantine (σ 1 * shiftPerm P (m + 1)) : ℝ) +
              (leadingByzCount F.byzantine (σ 2 * 1) : ℝ) +
              (leadingByzCount F.byzantine (σ 1 * (shiftPerm P m * revPerm P)) : ℝ) +
              (leadingByzCount F.byzantine (σ 0 * revPerm P) : ℝ) + 6) * (P.n : ℝ) := by
        intro σ; dsimp only [d_fwd, d_bwd]; push_cast; simp only [mul_one]; ring
      simp_rw [h1, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change ((∑ x : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (x 1 * shiftPerm P (m + 1)) : ℝ)) +
          (∑ x : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (x 2 * 1) : ℝ)) +
          (∑ x : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (x 1 * (shiftPerm P m * revPerm P)) : ℝ)) +
          (∑ x : Fin 3 → Equiv.Perm (Fin P.n),
            (leadingByzCount F.byzantine (x 0 * revPerm P) : ℝ)) + C * 6) * (P.n : ℝ) = _
      ring
    rw [hlin]
    field_simp
  have havg_le : (∑ σ, ((F.exec σ).toRawTrace.scheduledFeverWordCount (permLead3 σ)
        (F.gst + 2 * P.Δ) ((F.exec σ).tStar (hfut σ)) V : ℝ)) / C ≤
      (4 * expectedLeadingByz F.byzantine + 6) * (P.n : ℝ) := by
    calc (∑ σ, ((F.exec σ).toRawTrace.scheduledFeverWordCount (permLead3 σ) (F.gst + 2 * P.Δ)
            ((F.exec σ).tStar (hfut σ)) V : ℝ)) / C
        ≤ (∑ σ : Fin 3 → Equiv.Perm (Fin P.n),
            (((d_fwd σ : ℝ) + (d_bwd σ : ℝ) + 6) * (P.n : ℝ))) / C :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hcard_pos)
      _ = (4 * expectedLeadingByz F.byzantine + 6) * (P.n : ℝ) := by
          rw [hsum_w, avg_fin3_leadingByz F.byzantine (shiftPerm P (m + 1)) 1,
            avg_fin3_leadingByz F.byzantine 1 2,
            avg_fin3_leadingByz F.byzantine (shiftPerm P m * revPerm P) 1,
            avg_fin3_leadingByz F.byzantine (revPerm P) 0]
          ring
  have hlt := expectedLeadingByz_lt_half F.hbyz
  have hn : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast P.hn
  nlinarith

end RandomLeaders

/-! ### Part 2: Bounded Clock Drift & Oscillating Synchrony (Section 5.2, lines 508–536) -/

section BoundedDrift

/-- **Section 5.2 Atomic-Clock Drift Budget for `DriftingFeverExecution`**: verifies the sharp
repaired spacing condition `(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ`, the
post-restoration spread drift budget `syncRestoredSpread + 2ρ(2T_max) ≤ Γ`, and the QC latency
drift budget `2ρ(2T_max) ≤ (1 - ρ)u` for `k = 3`, `Δ = 1`, `x_vc = 2`, `x = 6` (`Γ = 6`),
`u = 10⁻²`, `ρ = 1 / (10⁸ yr)`, and `T_max = 10⁵ yr`. -/
theorem atomic_clock_drift_budget_drift :
    let yearSec : ℝ := 31557600
    let k : ℕ := 3
    let Δ : ℝ := 1
    let x_vc : ℝ := 2
    let Γ : ℝ := 6
    let u : ℝ := (1 : ℝ) / 100
    let ρ : ℝ := 1 / (100000000 * yearSec)
    let T_max : ℝ := 100000 * yearSec
    let restored := max ((1 + ρ) * Δ) ((2 * ρ / (1 - ρ)) * Γ + (1 + ρ) * (x_vc + 3) * Δ)
    (1 + ρ) / (1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < (k : ℝ) * Γ ∧
      restored + 2 * ρ * (2 * T_max) ≤ Γ ∧
      2 * ρ * (2 * T_max) ≤ (1 - ρ) * u := by
  norm_num

/-- Abstract Section 5.2 bounded clock drift wrapper preserved for backwards compatibility. -/
structure BoundedDriftModel (P : FeverParams) where
  /-- Byzantine processor subset. -/
  byzantine : Finset (Fin P.n)
  /-- Resilience bound `|B| ≤ t`. -/
  hbyz : byzantine.card ≤ P.t
  /-- Local clock trajectory `clock p τ`. -/
  clock : Fin P.n → ℝ → ℝ
  /-- Hardware drift rate `ρ`. -/
  ρ : ℝ
  /-- `0 ≤ ρ`. -/
  hρ_nonneg : 0 ≤ ρ
  /-- `ρ < 1`. -/
  hρ_lt_one : ρ < 1
  /-- Post-resynchronization spread bound `Δ₀ ≤ Δ`. -/
  Δ₀ : ℝ
  /-- `Δ₀ ≤ Δ`. -/
  hΔ₀_le : Δ₀ ≤ P.Δ
  /-- Minimum QC formation latency `u > 0`. -/
  u : ℝ
  /-- `0 < u`. -/
  hu_pos : 0 < u
  /-- Synchronous interval length `ℓ ≥ 0`. -/
  ℓ : ℝ
  /-- `0 ≤ ℓ`. -/
  hℓ_nonneg : 0 ≤ ℓ
  /-- Maximum gap `tMax > 0` between consecutive synchronous intervals. -/
  tMax : ℝ
  /-- `0 < tMax`. -/
  hT_pos : 0 < tMax
  /-- Sequence `(t_i)_{i ≥ 0}` of synchronous interval start times. -/
  syncStart : ℕ → ℝ
  hsync_zero_nonneg : 0 ≤ syncStart 0
  hsync_zero_lt : syncStart 0 < tMax
  hsync_step_ge : ∀ i, syncStart i + ℓ ≤ syncStart (i + 1)
  hsync_step_lt : ∀ i, syncStart (i + 1) - syncStart i < tMax
  hsync_unbounded : ∀ τ : ℝ, ∃ i : ℕ, τ < syncStart i
  hinit_tight : PartialClockSync P byzantine Δ₀ (fun p => clock p 0)
  hsync_restore : ∀ i,
    (∀ τ, 0 ≤ τ → τ ≤ syncStart i + ℓ → PartialClockSync P byzantine P.Γ (fun p => clock p τ)) →
    ∃ τs, syncStart i ≤ τs ∧ τs ≤ syncStart i + ℓ ∧
      PartialClockSync P byzantine Δ₀ (fun p => clock p τs)
  hspread_evolution : ∀ τ₀ τ Γ₀, 0 ≤ τ₀ → τ₀ ≤ τ →
    PartialClockSync P byzantine Γ₀ (fun p => clock p τ₀) →
    PartialClockSync P byzantine (max Γ₀ (P.Γ - (1 - ρ) * u) + 2 * ρ * (τ - τ₀))
      (fun p => clock p τ)

namespace BoundedDriftModel

variable {P : FeverParams} (M : BoundedDriftModel P)

/-- Global preservation theorem for `BoundedDriftModel`. -/
theorem partialClockSync_forever
    (hbudget_Δ : M.Δ₀ + 2 * M.ρ * (2 * M.tMax) ≤ P.Γ)
    (hbudget_u : 2 * M.ρ * (2 * M.tMax) ≤ (1 - M.ρ) * M.u) :
    ∀ τ : ℝ, 0 ≤ τ → PartialClockSync P M.byzantine P.Γ (fun p => M.clock p τ) :=
  partialClockSync_forever_core M.byzantine M.clock M.ρ M.Δ₀ M.u M.ℓ M.tMax M.hρ_nonneg
    M.hℓ_nonneg M.hT_pos M.syncStart M.hsync_zero_nonneg M.hsync_zero_lt M.hsync_step_ge
    M.hsync_step_lt M.hsync_unbounded M.hinit_tight M.hsync_restore M.hspread_evolution
    hbudget_Δ hbudget_u

end BoundedDriftModel

/-- Concrete Section 5.2 atomic-clock drift budget verification for `BoundedDriftModel`. -/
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
