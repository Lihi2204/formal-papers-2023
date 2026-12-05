module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, Avishay Tal, Hongxun Wu, Junzhao
   Yang, "Tight Time-Space Lower Bounds for Constant-Pass Learning", arXiv:2310.08070,
   https://arxiv.org/abs/2310.08070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08070.TwoPass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Branching Programs, Parameter Schedule, and Modified States (`arXiv:2310.08070`)

This module defines `BridgedBP` (generalizing `LearningBP` with between-pass deterministic maps),
the multi-pass parameter schedule (`multi-pass-stop-rules.tex`, Table 1), and the deduplicated
modified multi-pass state `MPState` with cardinality bounds.
-/

namespace Papers.arxiv_2310_08070

public section

/-! ### Bridged Multi-Pass Branching Programs (`BridgedBP`) -/

/-- A `q`-pass deterministic learning branching program with deterministic between-pass maps
`bridge : Fin q → V → V`: pass `0` starts at `bridge 0 start`, and pass `p + 1` starts at
`bridge (p + 1) v_p` where `v_p` is the ending vertex of pass `p`. Ordinary `LearningBP` programs
are embedded via `bridge := fun _ v => v`. -/
structure BridgedBP (q T : ℕ) (V A X : Type*) where
  /-- Initial state before pass `0`. -/
  start : V
  /-- Deterministic pre- and post-processing transition before each pass `p : Fin q`. -/
  bridge : Fin q → V → V
  /-- Within-pass transition `step p i v a b` at pass `p`, step `i`. -/
  step : Fin q → Fin T → V → A → ℤˣ → V
  /-- Output hypothesis map at the final layer. -/
  output : V → X

namespace BridgedBP

/-- Embed an ordinary `LearningBP` into `BridgedBP` with identity bridges. -/
def ofLearningBP {q T : ℕ} {V A X : Type*} (B : LearningBP q T V A X) :
    BridgedBP q T V A X where
  start := B.start
  bridge _ v := v
  step := B.step
  output := B.output

/-- Run the first `k ≤ T` steps of pass `p` starting from `v₀`. -/
def runPassPrefix {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (p : Fin q) (v₀ : V) :
    (k : ℕ) → k ≤ T → V
  | 0, _ => v₀
  | k + 1, hk =>
    let vPrev := B.runPassPrefix M x a p v₀ k (Nat.le_of_succ_le hk)
    B.step p ⟨k, hk⟩ vPrev (a ⟨k, hk⟩) (M (a ⟨k, hk⟩) x)

theorem runPassPrefix_zero {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (p : Fin q) (v₀ : V) (h0 : 0 ≤ T) :
    B.runPassPrefix M x a p v₀ 0 h0 = v₀ := by
  rfl

theorem runPassPrefix_succ {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (p : Fin q) (v₀ : V) (k : ℕ) (hk : k + 1 ≤ T) :
    B.runPassPrefix M x a p v₀ (k + 1) hk =
      B.step p ⟨k, hk⟩ (B.runPassPrefix M x a p v₀ k (Nat.le_of_succ_le hk))
        (a ⟨k, hk⟩) (M (a ⟨k, hk⟩) x) := by
  rfl

/-- Run a full pass `p` starting from `v₀`. -/
def runPass {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (p : Fin q) (v₀ : V) : V :=
  B.runPassPrefix M x a p v₀ T le_rfl

theorem runPass_eq_runPassPrefix {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (p : Fin q) (v₀ : V) :
    B.runPass M x a p v₀ = B.runPassPrefix M x a p v₀ T le_rfl := by
  rfl

/-- Run the first `k ≤ q` passes of `B`, applying `bridge ⟨p, _⟩` before pass `p`. -/
def runPasses {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) : (k : ℕ) → k ≤ q → V
  | 0, _ => B.start
  | k + 1, hk =>
    let vPrev := B.runPasses M x a k (Nat.le_of_succ_le hk)
    B.runPass M x a ⟨k, hk⟩ (B.bridge ⟨k, hk⟩ vPrev)

theorem runPasses_zero {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (h0 : 0 ≤ q) :
    B.runPasses M x a 0 h0 = B.start := by
  rfl

theorem runPasses_succ {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (k : ℕ) (hk : k + 1 ≤ q) :
    B.runPasses M x a (k + 1) hk =
      B.runPass M x a ⟨k, hk⟩ (B.bridge ⟨k, hk⟩ (B.runPasses M x a k (Nat.le_of_succ_le hk))) := by
  rfl

/-- Final vertex reached after all `q` passes of `B`. -/
def finalVertex {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) : V :=
  B.runPasses M x a q le_rfl

theorem finalVertex_eq {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) :
    B.finalVertex M x a = B.runPasses M x a q le_rfl := by
  rfl

theorem ofLearningBP_runPassPrefix {q T : ℕ} {V A X : Type*} (B : LearningBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (p : Fin q) (v₀ : V) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (ofLearningBP B).runPassPrefix M x a p v₀ k hk = B.runPassPrefix M x a p v₀ k hk := by
  intro k
  induction k with
  | zero => intro _; rw [runPassPrefix_zero, LearningBP.runPassPrefix_zero]
  | succ k ih =>
    intro hk
    rw [runPassPrefix_succ, LearningBP.runPassPrefix_succ, ih (Nat.le_of_succ_le hk)]
    rfl

theorem ofLearningBP_finalVertex {q T : ℕ} {V A X : Type*} (B : LearningBP q T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) :
    (ofLearningBP B).finalVertex M x a = B.finalVertex M x a := by
  have h : ∀ (k : ℕ) (hk : k ≤ q),
      (ofLearningBP B).runPasses M x a k hk = B.runPasses M x a k hk := by
    intro k
    induction k with
    | zero => intro _; rw [runPasses_zero, LearningBP.runPasses_zero]; rfl
    | succ k ih =>
      intro hk
      rw [runPasses_succ, LearningBP.runPasses_succ, runPass_eq_runPassPrefix,
        LearningBP.runPass_eq_runPassPrefix, ofLearningBP_runPassPrefix, ih (Nat.le_of_succ_le hk)]
      rfl
  rw [finalVertex_eq, LearningBP.finalVertex_eq]
  exact h q le_rfl

theorem runPassPrefix_congr_label {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x₁ x₂ : X) (a : Fin T → A) (p : Fin q) (v₀ : V) :
    ∀ (k : ℕ) (hk : k ≤ T),
      (∀ t : Fin T, t.val < k → M (a t) x₁ = M (a t) x₂) →
      B.runPassPrefix M x₁ a p v₀ k hk = B.runPassPrefix M x₂ a p v₀ k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk hM
    rw [runPassPrefix_succ, runPassPrefix_succ,
      ih (Nat.le_of_succ_le hk) (fun t ht => hM t (Nat.lt_succ_of_lt ht)),
      hM ⟨k, hk⟩ (Nat.lt_succ_self k)]

theorem finalVertex_congr_label {q T : ℕ} {V A X : Type*} (B : BridgedBP q T V A X)
    (M : A → X → ℤˣ) (x₁ x₂ : X) (a : Fin T → A)
    (hM : ∀ t : Fin T, M (a t) x₁ = M (a t) x₂) :
    B.finalVertex M x₁ a = B.finalVertex M x₂ a := by
  have h : ∀ (k : ℕ) (hk : k ≤ q),
      B.runPasses M x₁ a k hk = B.runPasses M x₂ a k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [runPasses_succ, runPasses_succ, runPass_eq_runPassPrefix, runPass_eq_runPassPrefix,
        ih (Nat.le_of_succ_le hk)]
      exact B.runPassPrefix_congr_label M x₁ x₂ a ⟨k, hk⟩ _ T le_rfl (fun t _ => hM t)
  exact h q le_rfl

/-- Degenerate `T ≤ 1` good-event theorem for any `BridgedBP`: at most one sample bit is ever
observed across all `q` passes, so conditioning on a final vertex boosts probabilities by at most
`2` (outside a `0`-probability or `≤ 2^(-ell)` bad event). -/
theorem exists_goodEvent_of_T_le_one {q T : ℕ} {V A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ) {ell : ℝ} (hell : 1 ≤ ell) (hT : T ≤ 1) :
    ∃ G : X × (Fin T → A) → Prop,
      unifProb (fun p => ¬ G p) ≤ (2 : ℝ) ^ (-ell) ∧
      ∀ v : V,
        0 < unifProb (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p) →
        l2Norm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ ∧
        linfNorm (condDistX (fun p : X × (Fin T → A) => B.finalVertex M p.1 p.2 = v ∧ G p)) ≤
          (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
  classical
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hXinv_pos : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ := inv_pos.mpr hXpos
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨fun _ => True, by
      rw [unifProb_congr (fun _ => not_true), unifProb_false]
      positivity, fun v hv => ?_⟩
    have hconst : ∀ p₁ p₂ : X × (Fin 0 → A),
        B.finalVertex M p₁.1 p₁.2 = B.finalVertex M p₂.1 p₂.2 := fun p₁ p₂ =>
      B.finalVertex_congr_label M p₁.1 p₂.1 p₁.2 (fun t => Fin.elim0 t) |>.trans
        (by congr 1; funext t; exact Fin.elim0 t)
    rcases (unifProb_pos_iff _).mp hv with ⟨p₀, hp₀, _⟩
    have hdist : condDistX (fun p : X × (Fin 0 → A) => B.finalVertex M p.1 p.2 = v ∧ True) =
        fun _ => (Fintype.card X : ℝ)⁻¹ := by
      have hc : condDistX (fun p : X × (Fin 0 → A) => B.finalVertex M p.1 p.2 = v ∧ True) =
          condDistX (fun _ : X × (Fin 0 → A) => True) :=
        condDistX_congr fun p => iff_true_intro ⟨(hconst p p₀).trans hp₀, trivial⟩
      rw [hc]
      exact funext condDistX_true
    rw [hdist]
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (ell + 1) := Real.one_le_rpow (by norm_num) (by linarith)
    have hlinf : linfNorm (fun _ : X => (Fintype.card X : ℝ)⁻¹) ≤
        (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
      rw [linfNorm_le_iff]
      intro x
      rw [abs_of_nonneg (le_of_lt hXinv_pos)]
      calc (Fintype.card X : ℝ)⁻¹ = 1 * (Fintype.card X : ℝ)⁻¹ := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h1le (le_of_lt hXinv_pos)
    exact ⟨(l2Norm_le_linfNorm _).trans hlinf, hlinf⟩
  · have hT1 : T = 1 := by omega
    subst hT1
    let bad : X × (Fin 1 → A) → Prop := fun p =>
      unifProb (fun x : X => M (p.2 0) x = M (p.2 0) p.1) < (2 : ℝ) ^ (-ell)
    refine ⟨fun p => ¬ bad p, ?_, ?_⟩
    · have hnot : unifProb (fun p => ¬ ¬ bad p) = unifProb bad :=
        unifProb_congr fun _ => not_not
      rw [hnot]
      have hbad_eq : unifProb bad =
          (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
            unifProb (fun x : X => unifProb (fun x' : X => M a x' = M a x) < (2 : ℝ) ^ (-ell)) := by
        rw [unifProb_eq_card_div, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_one,
          Nat.cast_mul, div_eq_mul_inv, mul_inv, mul_comm (Fintype.card X : ℝ)⁻¹, ← mul_assoc]
        have hcount : ((Finset.univ.filter bad).card : ℝ) =
            ∑ a : A, ((Finset.univ.filter (fun x : X =>
              unifProb (fun x' : X => M a x' = M a x) < (2 : ℝ) ^ (-ell))).card : ℝ) := by
          have heq : (Finset.univ.filter bad).card =
              ∑ a : A, (Finset.univ.filter (fun x : X =>
                unifProb (fun x' : X => M a x' = M a x) < (2 : ℝ) ^ (-ell))).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun p _ => ⟨p.2 0, p.1⟩) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
              exact (Finset.mem_filter.mp hp).2
            · intro p₁ _ p₂ _ h
              injection h with ha hx
              refine Prod.ext hx ?_
              funext i
              rw [Fin.eq_zero i]
              exact ha
            · intro ⟨a, x⟩ h
              refine ⟨(x, fun _ => a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              exact (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
          exact_mod_cast heq
        rw [hcount, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [unifProb_eq_card_div, div_eq_mul_inv]; ring
      have hper_a : ∀ a : A,
          unifProb (fun x : X => unifProb (fun x' : X => M a x' = M a x) < (2 : ℝ) ^ (-ell)) ≤
            (2 : ℝ) ^ (-ell) := by
        intro a
        let p1 := unifProb (fun x : X => M a x = (1 : ℤˣ))
        let pm1 := unifProb (fun x : X => M a x = (-1 : ℤˣ))
        have hsum : p1 + pm1 = 1 := by
          have hpm1 : pm1 = unifProb (fun x : X => ¬ M a x = (1 : ℤˣ)) := by
            refine unifProb_congr fun x => ?_
            rcases Int.units_eq_one_or (M a x) with h | h <;> simp [h]
          have hcard_add : (Finset.univ.filter (fun x : X => M a x = (1 : ℤˣ))).card +
              (Finset.univ.filter (fun x : X => ¬ M a x = (1 : ℤˣ))).card = Fintype.card X := by
            rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
            have h1 : ∀ x : X, (if M a x = (1 : ℤˣ) then 1 else 0) +
                (if ¬ M a x = (1 : ℤˣ) then 1 else 0) = 1 := fun x => by
              by_cases h : M a x = (1 : ℤˣ) <;> simp [h]
            simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          dsimp only [p1]
          rw [hpm1, unifProb_eq_card_div, unifProb_eq_card_div, ← add_div, ← Nat.cast_add,
            hcard_add, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
        by_cases h1 : p1 < (2 : ℝ) ^ (-ell)
        · have h2 : ¬ pm1 < (2 : ℝ) ^ (-ell) := by
            have hle : (2 : ℝ) ^ (-ell) ≤ 1 / 2 := by
              calc (2 : ℝ) ^ (-ell) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 1 / 2 := by norm_num
            linarith
          have hmono : unifProb (fun x : X =>
              unifProb (fun x' : X => M a x' = M a x) < (2 : ℝ) ^ (-ell)) ≤ p1 := by
            refine unifProb_mono fun x hx => ?_
            rcases Int.units_eq_one_or (M a x) with h | h
            · exact h
            · exfalso; rw [h] at hx; exact h2 hx
          exact hmono.trans (le_of_lt h1)
        · by_cases h2 : pm1 < (2 : ℝ) ^ (-ell)
          · have hmono : unifProb (fun x : X =>
                unifProb (fun x' : X => M a x' = M a x) < (2 : ℝ) ^ (-ell)) ≤ pm1 := by
              refine unifProb_mono fun x hx => ?_
              rcases Int.units_eq_one_or (M a x) with h | h
              · exfalso; rw [h] at hx; exact h1 hx
              · exact h
            exact hmono.trans (le_of_lt h2)
          · have h0 : unifProb (fun x : X =>
                unifProb (fun x' : X => M a x' = M a x) < (2 : ℝ) ^ (-ell)) = 0 := by
              rw [unifProb_eq_zero_iff]
              intro x hx
              rcases Int.units_eq_one_or (M a x) with h | h
              · rw [h] at hx; exact h1 hx
              · rw [h] at hx; exact h2 hx
            rw [h0]; positivity
      rw [hbad_eq]
      calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A, _
          ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _a : A, (2 : ℝ) ^ (-ell) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hper_a a)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (2 : ℝ) ^ (-ell) := by
            have hApos : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            simp [Finset.sum_const, nsmul_eq_mul, hApos]
    · intro v hv
      set Ev : X × (Fin 1 → A) → Prop := fun p => B.finalVertex M p.1 p.2 = v ∧ ¬ bad p
      have hlinf : linfNorm (condDistX Ev) ≤ (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ := by
        rw [linfNorm_le_iff]
        intro x₀
        rw [abs_of_nonneg (condDistX_nonneg _ _), condDistX_eq_div_unifProb]
        have hnum_le : unifProb (fun p : X × (Fin 1 → A) => p.1 = x₀ ∧ Ev p) ≤
            (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ * unifProb Ev := by
          have hApos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          have hprob_ev : unifProb Ev =
              (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
                unifProb (fun x : X => Ev (x, fun _ => a)) := by
            rw [unifProb_eq_card_div, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
              pow_one, Nat.cast_mul, div_eq_mul_inv, mul_inv, mul_comm (Fintype.card X : ℝ)⁻¹,
              ← mul_assoc]
            have hc : ((Finset.univ.filter Ev).card : ℝ) =
                ∑ a : A, ((Finset.univ.filter (fun x : X => Ev (x, fun _ => a))).card : ℝ) := by
              have heq : (Finset.univ.filter Ev).card =
                  ∑ a : A, (Finset.univ.filter (fun x : X => Ev (x, fun _ => a))).card := by
                rw [← Finset.card_sigma]
                refine Finset.card_bij (fun p _ => ⟨p.2 0, p.1⟩) ?_ ?_ ?_
                · intro p hp
                  simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
                  have he : (fun _ : Fin 1 => p.2 0) = p.2 := by
                    funext i; rw [Fin.eq_zero i]
                  rw [he]; exact (Finset.mem_filter.mp hp).2
                · intro p₁ _ p₂ _ h
                  injection h with ha hx
                  refine Prod.ext hx ?_
                  funext i; rw [Fin.eq_zero i]; exact ha
                · intro ⟨a, x⟩ h
                  refine ⟨(x, fun _ => a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  exact (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
              exact_mod_cast heq
            rw [hc, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by
              rw [unifProb_eq_card_div, div_eq_mul_inv]; ring
          have hprob_num : unifProb (fun p : X × (Fin 1 → A) => p.1 = x₀ ∧ Ev p) =
              (Fintype.card A : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
                ((Finset.univ.filter (fun a : A => Ev (x₀, fun _ => a))).card : ℝ) := by
            rw [unifProb_eq_card_div, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
              pow_one, Nat.cast_mul, div_eq_mul_inv, mul_inv]
            have hc : ((Finset.univ.filter (fun p : X × (Fin 1 → A) => p.1 = x₀ ∧ Ev p)).card : ℝ) =
                ((Finset.univ.filter (fun a : A => Ev (x₀, fun _ => a))).card : ℝ) := by
              congr 1
              refine Finset.card_bij (fun p _ => p.2 0) ?_ ?_ ?_
              · intro p hp
                rcases (Finset.mem_filter.mp hp).2 with ⟨hx0, hev⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have he : (x₀, fun _ : Fin 1 => p.2 0) = p := by
                  refine Prod.ext hx0.symm ?_
                  funext i; rw [Fin.eq_zero i]
                rwa [he]
              · intro p₁ hp₁ p₂ hp₂ ha
                refine Prod.ext ((Finset.mem_filter.mp hp₁).2.1.trans
                  (Finset.mem_filter.mp hp₂).2.1.symm) ?_
                funext i; rw [Fin.eq_zero i]; exact ha
              · intro a ha
                exact ⟨(x₀, fun _ => a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
                  (Finset.mem_filter.mp ha).2⟩, rfl⟩
            rw [hc]; ring
          rw [hprob_num, hprob_ev]
          have hper_a : ∀ a : A,
              (if Ev (x₀, fun _ => a) then (1 : ℝ) else 0) ≤
                (2 : ℝ) ^ ell * unifProb (fun x : X => Ev (x, fun _ => a)) := by
            intro a
            split_ifs with ha
            · have hge : (2 : ℝ) ^ (-ell) ≤ unifProb (fun x : X => M a x = M a x₀) :=
                not_lt.mp ha.2
              have hmono : unifProb (fun x : X => M a x = M a x₀) ≤
                  unifProb (fun x : X => Ev (x, fun _ => a)) := by
                refine unifProb_mono fun x hx => ?_
                have hfv : B.finalVertex M x (fun _ => a) = B.finalVertex M x₀ (fun _ => a) :=
                  B.finalVertex_congr_label M x x₀ (fun _ => a) (fun _ => hx)
                refine ⟨hfv.trans ha.1, ?_⟩
                simpa only [bad, hx] using ha.2
              calc (1 : ℝ) = (2 : ℝ) ^ ell * (2 : ℝ) ^ (-ell) := by
                    rw [← Real.rpow_add (by norm_num)]; simp
                _ ≤ (2 : ℝ) ^ ell * unifProb (fun x : X => M a x = M a x₀) :=
                    mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg (by norm_num) _)
                _ ≤ (2 : ℝ) ^ ell * unifProb (fun x : X => Ev (x, fun _ => a)) :=
                    mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (by norm_num) _)
            · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifProb_nonneg _)
          have hsum_le : ((Finset.univ.filter (fun a : A => Ev (x₀, fun _ => a))).card : ℝ) ≤
              (2 : ℝ) ^ ell * ∑ a : A, unifProb (fun x : X => Ev (x, fun _ => a)) := by
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun a _ => ?_
            simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hper_a a
          calc (Fintype.card A : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
                ((Finset.univ.filter (fun a : A => Ev (x₀, fun _ => a))).card : ℝ)
              ≤ (Fintype.card A : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ *
                  ((2 : ℝ) ^ ell * ∑ a : A, unifProb (fun x : X => Ev (x, fun _ => a))) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ *
                  ((Fintype.card A : ℝ)⁻¹ * ∑ a : A, unifProb (fun x : X => Ev (x, fun _ => a))) :=
                by ring
        rw [div_le_iff₀ hv]
        calc unifProb (fun p => p.1 = x₀ ∧ Ev p)
            ≤ (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ * unifProb Ev := hnum_le
          _ ≤ (2 : ℝ) ^ (ell + 1) * (Fintype.card X : ℝ)⁻¹ * unifProb Ev :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (le_of_lt hXinv_pos))
                (le_of_lt hv)
      exact ⟨(l2Norm_le_linfNorm (condDistX Ev)).trans hlinf, hlinf⟩

end BridgedBP

/-! ### Multi-Pass Parameter Schedule (`multi-pass-stop-rules.tex`, Table 1) -/

/-- `0`-indexed pass-`j` significant-state threshold: `ℓ_s^{(j+1)} = ℓ · 100^(3^j - 1)`. -/
@[expose] def mpEllS (ell : ℝ) (j : ℕ) : ℝ :=
  ell * (100 : ℝ) ^ (3 ^ j - 1)

/-- `0`-indexed pass-`j` bias-counter threshold: `0` at `j = 0`, and
`ℓ · (100^(3^j - 1) - 1) / 2` for `j ≥ 1`. -/
@[expose] noncomputable def mpEllBias (ell : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else ell * (((100 : ℝ) ^ (3 ^ j - 1) - 1) / 2)

/-- `0`-indexed pass-`j` flat threshold for the transfer lemma: `ℓ_flat^{(j+1)} = ℓ · 100^(3^j)`. -/
@[expose] def mpEllFlat (ell : ℝ) (j : ℕ) : ℝ :=
  ell * (100 : ℝ) ^ (3 ^ j)

/-- `0`-indexed pass-`j` goodness threshold for transferring into pass `j + 1`:
`300 ℓ + 1` at `j = 0` (via 1-pass GRT), and `ℓ · 2^(j + 4) · 100^(2 · 3^j)` for `j ≥ 1`. -/
@[expose] def mpEllGood (ell : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 300 * ell + 1 else ell * (2 : ℝ) ^ (j + 4) * (100 : ℝ) ^ (2 * 3 ^ j)

/-- `0`-indexed pass-`j` high-probability counter cap (`0` for pass `0`, `⌊ℓ⌋₊` for `j ≥ 1`). -/
@[expose] noncomputable def mpChCap (ell : ℝ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else Nat.floor ell

/-- `0`-indexed pass-`j` bias counter cap (`0` for pass `0`, `⌊mpEllBias ℓ j⌋₊` for `j ≥ 1`). -/
@[expose] noncomputable def mpCbCap (ell : ℝ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else Nat.floor (mpEllBias ell j)

theorem mpEllS_zero (ell : ℝ) : mpEllS ell 0 = ell := by
  simp [mpEllS]

theorem mpEllBias_zero (ell : ℝ) : mpEllBias ell 0 = 0 := by
  simp [mpEllBias]

theorem mpChCap_zero (ell : ℝ) : mpChCap ell 0 = 0 := by
  simp [mpChCap]

theorem mpChCap_succ (ell : ℝ) (j : ℕ) : mpChCap ell (j + 1) = Nat.floor ell := by
  simp [mpChCap]

theorem mpCbCap_zero (ell : ℝ) : mpCbCap ell 0 = 0 := by
  simp [mpCbCap]

theorem mpCbCap_succ (ell : ℝ) (j : ℕ) :
    mpCbCap ell (j + 1) = Nat.floor (mpEllBias ell (j + 1)) := by
  simp [mpCbCap]

theorem mpEllS_eq (ell : ℝ) (j : ℕ) : mpEllS ell j = ell * (100 : ℝ) ^ (3 ^ j - 1) :=
  rfl

theorem mpEllFlat_eq (ell : ℝ) (j : ℕ) : mpEllFlat ell j = ell * (100 : ℝ) ^ (3 ^ j) :=
  rfl

theorem mpEllGood_zero (ell : ℝ) : mpEllGood ell 0 = 300 * ell + 1 := by
  simp [mpEllGood]

theorem mpEllGood_succ (ell : ℝ) (j : ℕ) :
    mpEllGood ell (j + 1) = ell * (2 : ℝ) ^ (j + 5) * (100 : ℝ) ^ (2 * 3 ^ (j + 1)) := by
  simp only [mpEllGood, Nat.succ_ne_zero, ↓reduceIte]

theorem mpEllGood_nonneg {ell : ℝ} (h : 0 ≤ ell) (j : ℕ) : 0 ≤ mpEllGood ell j := by
  cases j with
  | zero => rw [mpEllGood_zero]; positivity
  | succ j' => rw [mpEllGood_succ]; positivity

theorem mpEllS_nonneg {ell : ℝ} (h : 0 ≤ ell) (j : ℕ) : 0 ≤ mpEllS ell j := by
  unfold mpEllS; positivity

theorem mpEllBias_nonneg {ell : ℝ} (h : 0 ≤ ell) (j : ℕ) : 0 ≤ mpEllBias ell j := by
  unfold mpEllBias
  split_ifs
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ (100 : ℝ) ^ (3 ^ j - 1) := one_le_pow₀ (by norm_num)
    nlinarith

theorem mpChCap_le {ell : ℝ} (h : 0 ≤ ell) (j : ℕ) : (mpChCap ell j : ℝ) ≤ ell := by
  unfold mpChCap
  split_ifs
  · simpa using h
  · exact Nat.floor_le h

theorem mpCbCap_le {ell : ℝ} (h : 0 ≤ ell) (j : ℕ) : (mpCbCap ell j : ℝ) ≤ mpEllBias ell j := by
  unfold mpCbCap
  split_ifs with hj
  · simp [mpEllBias, hj]
  · exact Nat.floor_le (mpEllBias_nonneg h j)

theorem mpEllS_mono {ell : ℝ} (h : 0 ≤ ell) {i j : ℕ} (hij : i ≤ j) :
    mpEllS ell i ≤ mpEllS ell j := by
  unfold mpEllS
  refine mul_le_mul_of_nonneg_left ?_ h
  exact pow_le_pow_right₀ (by norm_num)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hij) 1)

theorem mpEllS_eq_flat_div_100 (ell : ℝ) (j : ℕ) :
    100 * mpEllS ell j = mpEllFlat ell j := by
  unfold mpEllS mpEllFlat
  have hpos : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
  have hpow : (100 : ℝ) * (100 : ℝ) ^ (3 ^ j - 1) = (100 : ℝ) ^ (3 ^ j) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  calc 100 * (ell * (100 : ℝ) ^ (3 ^ j - 1))
      = ell * (100 * (100 : ℝ) ^ (3 ^ j - 1)) := by ring
    _ = ell * (100 : ℝ) ^ (3 ^ j) := by rw [hpow]

theorem mpEllBias_le_half_S {ell : ℝ} (h : 0 ≤ ell) (j : ℕ) :
    mpEllBias ell j ≤ (1 / 2 : ℝ) * mpEllS ell j := by
  unfold mpEllBias mpEllS
  split_ifs
  · positivity
  · nlinarith

theorem mpEllS_sub_bias_ge {ell : ℝ} (hell : 15 ≤ ell) (j : ℕ) (hj : 1 ≤ j) :
    (1 / 3 : ℝ) * mpEllS ell j ≤ mpEllS ell j - mpEllBias ell j - ell - 5 := by
  have hj0 : j ≠ 0 := by omega
  unfold mpEllS mpEllBias
  simp only [hj0, ↓reduceIte]
  have h3 : 2 ≤ 3 ^ j - 1 := by
    have : 3 ≤ 3 ^ j := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hj
    omega
  have h100 : (10000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ j - 1) := by
    calc (10000 : ℝ) = (100 : ℝ) ^ 2 := by norm_num
      _ ≤ (100 : ℝ) ^ (3 ^ j - 1) := pow_le_pow_right₀ (by norm_num) h3
  nlinarith

/-- Key exponent growth inequality: `64 * q^(4*q) * 3^(q-1) ≤ 100^(3^(q-1))` for all `q ≥ 2`. -/
theorem sixtyfour_q_pow_le_hundred_tower :
    ∀ q : ℕ, 2 ≤ q →
      (64 : ℝ) * (q : ℝ) ^ (4 * q) * (3 : ℝ) ^ (q - 1) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
  intro q hq
  induction q with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hstep_base : ((m + 1 : ℕ) : ℝ) ^ (4 * (m + 1)) ≤
          (6 : ℝ) ^ m * (16 : ℝ) * (2 : ℝ) ^ (4 * m) * (m : ℝ) ^ (4 * m) := by
        have hratio : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 3 / 2 := by
          rw [div_le_iff₀ (by linarith)]; push_cast; linarith
        have h1 : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (4 * m) ≤ (6 : ℝ) ^ m := by
          calc (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (4 * m)
              ≤ (3 / 2 : ℝ) ^ (4 * m) := pow_le_pow_left₀ (by positivity) hratio _
            _ = ((3 / 2 : ℝ) ^ 4) ^ m := by rw [pow_mul]
            _ ≤ (6 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by norm_num) _
        have h2 : ((m + 1 : ℕ) : ℝ) ^ (4 * m) ≤ (6 : ℝ) ^ m * (m : ℝ) ^ (4 * m) := by
          rw [div_pow, div_le_iff₀ (pow_pos (by linarith) _)] at h1
          exact h1
        have h3 : ((m + 1 : ℕ) : ℝ) ^ 4 ≤ (16 : ℝ) * (2 : ℝ) ^ (4 * m) := by
          have hm2pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
          have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ m := by push_cast; linarith
          calc ((m + 1 : ℕ) : ℝ) ^ 4
              ≤ (2 * (2 : ℝ) ^ m) ^ 4 := pow_le_pow_left₀ (by positivity) hm1 4
            _ = 16 * ((2 : ℝ) ^ m) ^ 4 := by ring
            _ = 16 * (2 : ℝ) ^ (4 * m) := by rw [← pow_mul, mul_comm m 4]
        calc ((m + 1 : ℕ) : ℝ) ^ (4 * (m + 1))
            = ((m + 1 : ℕ) : ℝ) ^ (4 * m) * ((m + 1 : ℕ) : ℝ) ^ 4 := by
              rw [mul_add, mul_one, pow_add]
          _ ≤ ((6 : ℝ) ^ m * (m : ℝ) ^ (4 * m)) * ((16 : ℝ) * (2 : ℝ) ^ (4 * m)) :=
              mul_le_mul h2 h3 (by positivity) (by positivity)
          _ = (6 : ℝ) ^ m * 16 * (2 : ℝ) ^ (4 * m) * (m : ℝ) ^ (4 * m) := by ring
      have hfac : (3 : ℝ) * ((6 : ℝ) ^ m * 16 * (2 : ℝ) ^ (4 * m)) ≤
          (100 : ℝ) ^ (2 * 3 ^ (m - 1)) := by
        have hexp : m + 1 ≤ 2 * 3 ^ (m - 1) := by
          have h3ge : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ 2 * 3 ^ k := by
            intro k hk
            induction k with
            | zero => omega
            | succ r ihr =>
              by_cases hr : r = 0
              · subst hr; norm_num
              · have := ihr (by omega); rw [pow_succ]; omega
          have := h3ge (m - 1) (by omega)
          omega
        calc (3 : ℝ) * ((6 : ℝ) ^ m * 16 * (2 : ℝ) ^ (4 * m))
            = 48 * (6 * (2 : ℝ) ^ 4) ^ m := by rw [mul_pow, ← pow_mul, mul_comm 4 m]; ring
          _ ≤ 100 * (100 : ℝ) ^ m :=
              mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) m)
                (by positivity) (by norm_num)
          _ = (100 : ℝ) ^ (m + 1) := (pow_succ' 100 m).symm
          _ ≤ (100 : ℝ) ^ (2 * 3 ^ (m - 1)) := pow_le_pow_right₀ (by norm_num) hexp
      have h3eq : 3 ^ m = 3 ^ (m - 1) + 2 * 3 ^ (m - 1) := by
        have h1 : 3 ^ m = 3 * 3 ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        omega
      have h3m : (3 : ℝ) ^ m = (3 : ℝ) * (3 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      simp only [Nat.add_sub_cancel]
      calc (64 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (4 * (m + 1)) * (3 : ℝ) ^ m
          ≤ 64 * ((6 : ℝ) ^ m * 16 * (2 : ℝ) ^ (4 * m) * (m : ℝ) ^ (4 * m)) *
              (3 * (3 : ℝ) ^ (m - 1)) := by
            rw [h3m]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hstep_base (by norm_num)) (by positivity)
        _ = (64 * (m : ℝ) ^ (4 * m) * (3 : ℝ) ^ (m - 1)) *
              (3 * ((6 : ℝ) ^ m * 16 * (2 : ℝ) ^ (4 * m))) := by ring
        _ ≤ (100 : ℝ) ^ (3 ^ (m - 1)) * (100 : ℝ) ^ (2 * 3 ^ (m - 1)) :=
            mul_le_mul hih hfac (by positivity) (by positivity)
        _ = (100 : ℝ) ^ (3 ^ m) := by rw [← pow_add, ← h3eq]

/-- Helper: `2^(t + 4) ≤ 100^(3^t - 2)` for all `t ≥ 1`. -/
theorem two_pow_le_hundred_pow_sub_two :
    ∀ t : ℕ, 1 ≤ t → (2 : ℝ) ^ (t + 4) ≤ (100 : ℝ) ^ (3 ^ t - 2) := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have h3ge : 3 ^ k - 2 + 1 ≤ 3 ^ (k + 1) - 2 := by
        have : 3 ≤ 3 ^ k := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk1
        rw [pow_succ]; omega
      calc (2 : ℝ) ^ (k + 1 + 4) = 2 * (2 : ℝ) ^ (k + 4) := by
            rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ']
        _ ≤ 100 * (100 : ℝ) ^ (3 ^ k - 2) :=
            mul_le_mul (by norm_num) hih (by positivity) (by norm_num)
        _ = (100 : ℝ) ^ (3 ^ k - 2 + 1) := (pow_succ' 100 _).symm
        _ ≤ (100 : ℝ) ^ (3 ^ (k + 1) - 2) := pow_le_pow_right₀ (by norm_num) h3ge

/-- Goodness-vs-bias dominance: for all `j : ℕ` and `15 ≤ ell`,
`mpEllBias ell (j + 1) - mpEllBias ell j - mpEllGood ell j - ell - 10 ≥
  (1 / 4) * mpEllS ell (j + 1)`. -/
theorem mpEllBias_succ_sub_good_ge {ell : ℝ} (hell : 15 ≤ ell) (j : ℕ) :
    (1 / 4 : ℝ) * mpEllS ell (j + 1) ≤
      mpEllBias ell (j + 1) - mpEllBias ell j - mpEllGood ell j - ell - 10 := by
  by_cases hj : j = 0
  · subst hj
    simp only [mpEllS, mpEllBias, mpEllGood, Nat.reduceAdd, pow_one, one_ne_zero, ↓reduceIte]
    norm_num
    linarith
  · have hj1 : 1 ≤ j := by omega
    have hpow := two_pow_le_hundred_pow_sub_two j hj1
    have h3j_ge3 : 3 ≤ 3 ^ j := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hj1
    have h1 : (100 : ℝ) ^ (2 * 3 ^ j) * (100 : ℝ) ^ (3 ^ j - 2) * 100 =
        (100 : ℝ) ^ (3 ^ (j + 1) - 1) := by
      rw [← pow_add, ← pow_succ]
      congr 1; rw [pow_succ]; omega
    have hgood_le : mpEllGood ell j ≤ (1 / 100 : ℝ) * mpEllS ell (j + 1) := by
      unfold mpEllGood mpEllS
      simp only [hj, ↓reduceIte]
      have hmul : (2 : ℝ) ^ (j + 4) * (100 : ℝ) ^ (2 * 3 ^ j) ≤
          (1 / 100 : ℝ) * (100 : ℝ) ^ (3 ^ (j + 1) - 1) := by
        rw [← h1]
        have hle := mul_le_mul_of_nonneg_right hpow
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (2 * 3 ^ j))
        linarith
      nlinarith
    have hbias_prev : mpEllBias ell j ≤ (1 / 100 : ℝ) * mpEllS ell (j + 1) := by
      have hle1 := mpEllBias_le_half_S (by linarith : (0 : ℝ) ≤ ell) j
      have hle2 : mpEllS ell j ≤ (1 / 100 : ℝ) * mpEllS ell (j + 1) := by
        unfold mpEllS
        have hsub : 3 ^ j - 1 + 1 ≤ 3 ^ (j + 1) - 1 := by rw [pow_succ]; omega
        have hp : (100 : ℝ) * (100 : ℝ) ^ (3 ^ j - 1) ≤ (100 : ℝ) ^ (3 ^ (j + 1) - 1) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) hsub
        nlinarith
      linarith [mpEllS_nonneg (by linarith : (0 : ℝ) ≤ ell) (j + 1)]
    have hS_big : 10000 * ell ≤ mpEllS ell (j + 1) := by
      unfold mpEllS
      have hge : (10000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (j + 1) - 1) := by
        calc (10000 : ℝ) = (100 : ℝ) ^ 2 := by norm_num
          _ ≤ (100 : ℝ) ^ (3 ^ (j + 1) - 1) :=
              pow_le_pow_right₀ (by norm_num) (by rw [pow_succ]; omega)
      nlinarith
    have hbias_succ : mpEllBias ell (j + 1) = (1 / 2 : ℝ) * mpEllS ell (j + 1) - ell / 2 := by
      unfold mpEllBias mpEllS
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      ring
    linarith

/-- Flat-threshold dominance for pass elimination (`multi-pass-transfer.tex:522`): for all `j ≥ 1`
and `15 ≤ ell`,
`2 * mpEllS ell j + mpEllGood ell (j - 1) + 100 * ell + (j : ℝ) + 10 ≤ mpEllFlat ell j`. -/
theorem mpEllFlat_dom {ell : ℝ} (hell : 15 ≤ ell) {j : ℕ} (hj : 1 ≤ j) :
    2 * mpEllS ell j + mpEllGood ell (j - 1) + 100 * ell + (j : ℝ) + 10 ≤ mpEllFlat ell j := by
  have hS : 2 * mpEllS ell j = (2 / 100 : ℝ) * mpEllFlat ell j := by
    linarith [mpEllS_eq_flat_div_100 ell j]
  have hflat_big : 1000000 * ell ≤ mpEllFlat ell j := by
    unfold mpEllFlat
    have hge : (1000000 : ℝ) ≤ (100 : ℝ) ^ (3 ^ j) := by
      calc (1000000 : ℝ) = (100 : ℝ) ^ 3 := by norm_num
        _ ≤ (100 : ℝ) ^ (3 ^ j) :=
            pow_le_pow_right₀ (by norm_num) (by
              calc 3 = 3 ^ 1 := by norm_num
                _ ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hj)
    nlinarith
  have hj_le_flat : (j : ℝ) ≤ (1 / 100 : ℝ) * mpEllFlat ell j := by
    have hj_le_pow : (j : ℝ) ≤ (100 : ℝ) ^ (3 ^ j - 1) := by
      have hnat : j ≤ 3 ^ j - 1 := by
        have hstep : ∀ n : ℕ, n + 1 ≤ 3 ^ n := by
          intro n
          induction n with
          | zero => norm_num
          | succ k ihk => rw [pow_succ]; omega
        have := hstep j
        omega
      have h1 : j ≤ 100 ^ (3 ^ j - 1) :=
        hnat.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 100)))
      exact_mod_cast h1
    have hmul := mul_le_mul_of_nonneg_right hj_le_pow (by linarith : (0 : ℝ) ≤ ell)
    have hS' : mpEllS ell j = (1 / 100 : ℝ) * mpEllFlat ell j := by
      linarith [mpEllS_eq_flat_div_100 ell j]
    unfold mpEllS at hS'
    nlinarith
  by_cases hj1 : j = 1
  · subst hj1
    simp only [Nat.sub_self, mpEllGood, ↓reduceIte, Nat.cast_one]
    linarith
  · have hm1 : 1 ≤ j - 1 := by omega
    have hm0 : j - 1 ≠ 0 := by omega
    have hpow := two_pow_le_hundred_pow_sub_two (j - 1) hm1
    have h3m : 3 ^ (j - 1) + 2 * 3 ^ (j - 1) = 3 ^ j := by
      have : 3 ^ j = 3 * 3 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
      omega
    have hgood_le : mpEllGood ell (j - 1) ≤ (1 / 100 : ℝ) * mpEllFlat ell j := by
      unfold mpEllGood mpEllFlat
      simp only [hm0, ↓reduceIte]
      have h2le : (2 : ℝ) ^ (j - 1 + 4) * (100 : ℝ) ^ (2 * 3 ^ (j - 1)) ≤
          (1 / 100 : ℝ) * (100 : ℝ) ^ (3 ^ j) := by
        have h3ge : 2 ≤ 3 ^ (j - 1) := by
          calc 2 ≤ 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by omega) hm1
        have hmul := mul_le_mul_of_nonneg_right hpow
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (2 * 3 ^ (j - 1)))
        have hpeq : (100 : ℝ) ^ (3 ^ (j - 1) - 2) * (100 : ℝ) ^ (2 * 3 ^ (j - 1)) * 10000 =
            (100 : ℝ) ^ (3 ^ j) := by
          have : (10000 : ℝ) = (100 : ℝ) ^ 2 := by norm_num
          rw [this, ← pow_add, ← pow_add]
          congr 1; omega
        have hpos_p : (0 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (j - 1) - 2) *
            (100 : ℝ) ^ (2 * 3 ^ (j - 1)) := by positivity
        linarith
      nlinarith
    linarith

/-- Subprogram base-parameter dominance: for `1 ≤ j < q`, setting
`ell' := 2^(j + 3) * mpEllFlat ell (j - 1)` gives
`10 * j * 100^(3^(j - 1)) * ell' ≤ 10 * q * 100^(3^(q - 1)) * ell`. -/
theorem mpSubParam_dom {ell : ℝ} (hell : 0 ≤ ell) {j q : ℕ} (hj : 1 ≤ j) (hjq : j < q) :
    10 * (j : ℝ) * (100 : ℝ) ^ (3 ^ (j - 1)) *
        ((2 : ℝ) ^ (j + 3) * mpEllFlat ell (j - 1)) ≤
      10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by
  unfold mpEllFlat
  have h2le : (2 : ℝ) ^ (j + 3) ≤ (100 : ℝ) ^ (3 ^ (j - 1)) := by
    by_cases hj1 : j = 1
    · subst hj1; norm_num
    · have hm1 : 1 ≤ j - 1 := by omega
      have h := two_pow_le_hundred_pow_sub_two (j - 1) hm1
      have heq : j - 1 + 4 = j + 3 := by omega
      rw [heq] at h
      exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  have h3le : 3 * 3 ^ (j - 1) ≤ 3 ^ (q - 1) := by
    have : 3 * 3 ^ (j - 1) = 3 ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj]
    rw [this]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hjqR : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hjq
  have h100 : (100 : ℝ) ^ (3 ^ (j - 1)) * (100 : ℝ) ^ (3 ^ (j - 1)) *
      (100 : ℝ) ^ (3 ^ (j - 1)) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc 10 * (j : ℝ) * (100 : ℝ) ^ (3 ^ (j - 1)) *
          ((2 : ℝ) ^ (j + 3) * (ell * (100 : ℝ) ^ (3 ^ (j - 1))))
      = 10 * (j : ℝ) * ((2 : ℝ) ^ (j + 3) * ((100 : ℝ) ^ (3 ^ (j - 1)) *
          (100 : ℝ) ^ (3 ^ (j - 1)))) * ell := by ring
    _ ≤ 10 * (q : ℝ) * ((100 : ℝ) ^ (3 ^ (j - 1)) * ((100 : ℝ) ^ (3 ^ (j - 1)) *
          (100 : ℝ) ^ (3 ^ (j - 1)))) * ell := by
        refine mul_le_mul_of_nonneg_right ?_ hell
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h2le (by positivity)
    _ ≤ 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hell
        linarith

/-! ### Deduplicated Modified Multi-Pass States (`MPState`) -/

/-- Deduplicated modified vertex state for `0`-indexed pass `j` (`multi-pass-notation.tex:37-48`
and `multi-pass-transfer.tex:342-357`):
- `starts : Fin (j + 1) → V`: starting vertices of passes `0..j`.
- `ends : Fin j → V`: ending vertices of prior passes `0..j-1`.
- `endCh`, `endCb`: ending counters of prior passes `0..j-1`.
- `curV : Fin (j + 1) → V`: simulated current-layer vertices of passes `0..j`.
- `curCh`, `curCb`: simulated current-layer counters of passes `0..j`. -/
@[ext]
structure MPState (V : Type*) (chCap cbCap : ℕ → ℕ) (j : ℕ) where
  /-- Starting vertices of passes `0..j`. -/
  starts : Fin (j + 1) → V
  /-- Ending vertices of prior passes `0..j-1`. -/
  ends : Fin j → V
  /-- Ending high-probability counters of prior passes `0..j-1`. -/
  endCh : ∀ t : Fin j, Fin (chCap t.val + 1)
  /-- Ending bias counters of prior passes `0..j-1`. -/
  endCb : ∀ t : Fin j, Fin (cbCap t.val + 1)
  /-- Simulated current-layer vertices of passes `0..j`. -/
  curV : Fin (j + 1) → V
  /-- Simulated current-layer high-probability counters of passes `0..j`. -/
  curCh : ∀ t : Fin (j + 1), Fin (chCap t.val + 1)
  /-- Simulated current-layer bias counters of passes `0..j`. -/
  curCb : ∀ t : Fin (j + 1), Fin (cbCap t.val + 1)

namespace MPState

/-- Product equivalence witnessing `Fintype (MPState V chCap cbCap j)` and its exact cardinality. -/
@[expose] def equivProd (V : Type*) (chCap cbCap : ℕ → ℕ) (j : ℕ) :
    MPState V chCap cbCap j ≃
      (Fin (j + 1) → V) × (Fin j → V) ×
      (∀ t : Fin j, Fin (chCap t.val + 1)) × (∀ t : Fin j, Fin (cbCap t.val + 1)) ×
      (Fin (j + 1) → V) ×
      (∀ t : Fin (j + 1), Fin (chCap t.val + 1)) × (∀ t : Fin (j + 1), Fin (cbCap t.val + 1)) where
  toFun u := (u.starts, u.ends, u.endCh, u.endCb, u.curV, u.curCh, u.curCb)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintype (V : Type*) [Fintype V] (chCap cbCap : ℕ → ℕ) (j : ℕ) :
    Fintype (MPState V chCap cbCap j) :=
  Fintype.ofEquiv _ (equivProd V chCap cbCap j).symm

theorem card_eq (V : Type*) [Fintype V] (chCap cbCap : ℕ → ℕ) (j : ℕ) :
    Fintype.card (MPState V chCap cbCap j) =
      (Fintype.card V) ^ (3 * j + 2) *
        (∏ t : Fin j, (chCap t.val + 1) * (cbCap t.val + 1)) *
        (∏ t : Fin (j + 1), (chCap t.val + 1) * (cbCap t.val + 1)) := by
  rw [Fintype.card_congr (equivProd V chCap cbCap j)]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, Finset.prod_mul_distrib]
  have hV : Fintype.card V ^ (j + 1) * Fintype.card V ^ j * Fintype.card V ^ (j + 1) =
      Fintype.card V ^ (3 * j + 2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [← hV]; ring

/-- Project a pass-`(j + 1)` modified vertex `v` to the remembered current-layer pass-`j` vertex
`v'_j`. -/
@[expose] def prevCur {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) : MPState V chCap cbCap j where
  starts t := u.starts t.castSucc
  ends t := u.ends t.castSucc
  endCh t := u.endCh t.castSucc
  endCb t := u.endCb t.castSucc
  curV t := u.curV t.castSucc
  curCh t := u.curCh t.castSucc
  curCb t := u.curCb t.castSucc

theorem prevCur_starts {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin (j + 1)) :
    u.prevCur.starts t = u.starts t.castSucc := rfl

theorem prevCur_ends {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin j) :
    u.prevCur.ends t = u.ends t.castSucc := rfl

theorem prevCur_endCh {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin j) :
    u.prevCur.endCh t = u.endCh t.castSucc := rfl

theorem prevCur_endCb {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin j) :
    u.prevCur.endCb t = u.endCb t.castSucc := rfl

theorem prevCur_curV {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin (j + 1)) :
    u.prevCur.curV t = u.curV t.castSucc := rfl

theorem prevCur_curCh {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin (j + 1)) :
    u.prevCur.curCh t = u.curCh t.castSucc := rfl

theorem prevCur_curCb {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin (j + 1)) :
    u.prevCur.curCb t = u.curCb t.castSucc := rfl

/-- Extract the remembered layer-`T` modified vertex `v_j` of pass `j` from a pass-`(j + 1)`
modified vertex `u`. -/
@[expose] def prevFinal {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) : MPState V chCap cbCap j where
  starts t := u.starts t.castSucc
  ends t := u.ends t.castSucc
  endCh t := u.endCh t.castSucc
  endCb t := u.endCb t.castSucc
  curV := u.ends
  curCh := u.endCh
  curCb := u.endCb

theorem prevFinal_starts {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin (j + 1)) :
    u.prevFinal.starts t = u.starts t.castSucc := rfl

theorem prevFinal_ends {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin j) :
    u.prevFinal.ends t = u.ends t.castSucc := rfl

theorem prevFinal_curV {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin (j + 1)) :
    u.prevFinal.curV t = u.ends t := rfl

theorem prevFinal_curCh {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin (j + 1)) :
    u.prevFinal.curCh t = u.endCh t := rfl

theorem prevFinal_curCb {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : Fin (j + 1)) :
    u.prevFinal.curCb t = u.endCb t := rfl

/-- Project a pass-`j` modified vertex iteratively down to pass `t ≤ j` (current layer). -/
@[expose] def projCur {V : Type*} {chCap cbCap : ℕ → ℕ} :
    ∀ {j : ℕ}, MPState V chCap cbCap j → (t : ℕ) → t ≤ j → MPState V chCap cbCap t
  | 0, u, 0, _ => u
  | j + 1, u, t, ht =>
    if h : t = j + 1 then h ▸ u
    else projCur u.prevCur t (by omega)

theorem projCur_self {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap j) : u.projCur j le_rfl = u := by
  cases j <;> simp [projCur]

theorem projCur_le {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap (j + 1)) (t : ℕ) (ht : t ≤ j) :
    u.projCur t (Nat.le_succ_of_le ht) = u.prevCur.projCur t ht := by
  have hne : t ≠ j + 1 := by omega
  simp [projCur, hne]

/-- Consistency of a layer-`T` state `v` of pass `j`: every simulated prior pass `t < j` has
reached its remembered ending state and ending counters. -/
@[expose] def IsFinalConsistent {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v : MPState V chCap cbCap j) : Prop :=
  (∀ t : Fin j, v.curV t.castSucc = v.ends t) ∧
  (∀ t : Fin j, v.curCh t.castSucc = v.endCh t) ∧
  (∀ t : Fin j, v.curCb t.castSucc = v.endCb t)

/-- Layer-`0` predicate for pass `j`: current vertices equal `starts` and all current counters
are `0`. -/
@[expose] def IsLayerZero {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u : MPState V chCap cbCap j) : Prop :=
  u.curV = u.starts ∧
  (∀ t : Fin (j + 1), (u.curCh t).val = 0) ∧
  (∀ t : Fin (j + 1), (u.curCb t).val = 0)

theorem isLayerZero_prevCur {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    {u : MPState V chCap cbCap (j + 1)} (h : u.IsLayerZero) :
    u.prevCur.IsLayerZero := by
  rcases h with ⟨hv, hch, hcb⟩
  refine ⟨funext fun t => congrFun hv t.castSucc, fun t => hch t.castSucc, fun t => hcb t.castSucc⟩

theorem prevCur_eq_prevFinal_of_isFinalConsistent {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    {v : MPState V chCap cbCap (j + 1)} (hc : v.IsFinalConsistent) :
    v.prevCur = v.prevFinal := by
  ext t
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hc.1 t
  · exact congrArg Fin.val (hc.2.1 t)
  · exact congrArg Fin.val (hc.2.2 t)

/-- Construct the layer-`0` state of pass `j + 1` given its starting vertex `s_new` and the
previous pass's final modified vertex `v_prev`. -/
@[expose] def liftStart {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) :
    MPState V chCap cbCap (j + 1) where
  starts := Fin.snoc v_prev.starts s_new
  ends := v_prev.curV
  endCh := v_prev.curCh
  endCb := v_prev.curCb
  curV := Fin.snoc v_prev.starts s_new
  curCh _ := ⟨0, Nat.zero_lt_succ _⟩
  curCb _ := ⟨0, Nat.zero_lt_succ _⟩

theorem liftStart_starts {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) :
    (liftStart v_prev s_new).starts = Fin.snoc v_prev.starts s_new := rfl

theorem liftStart_ends {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) :
    (liftStart v_prev s_new).ends = v_prev.curV := rfl

theorem liftStart_endCh {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) :
    (liftStart v_prev s_new).endCh = v_prev.curCh := rfl

theorem liftStart_endCb {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) :
    (liftStart v_prev s_new).endCb = v_prev.curCb := rfl

theorem liftStart_curV {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) :
    (liftStart v_prev s_new).curV = Fin.snoc v_prev.starts s_new := rfl

theorem liftStart_curCh {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) (t : Fin (j + 2)) :
    (liftStart v_prev s_new).curCh t = ⟨0, Nat.zero_lt_succ _⟩ := rfl

theorem liftStart_curCb {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) (t : Fin (j + 2)) :
    (liftStart v_prev s_new).curCb t = ⟨0, Nat.zero_lt_succ _⟩ := rfl

theorem liftStart_isLayerZero {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) :
    (liftStart v_prev s_new).IsLayerZero :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem liftStart_prevFinal {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (v_prev : MPState V chCap cbCap j) (s_new : V) (hc : v_prev.IsFinalConsistent) :
    (liftStart v_prev s_new).prevFinal = v_prev := by
  ext t
  · simp [liftStart, prevFinal]
  · exact hc.1 t
  · exact congrArg Fin.val (hc.2.1 t)
  · exact congrArg Fin.val (hc.2.2 t)
  · rfl
  · rfl
  · rfl

/-- Construct the layer-`0` state of pass `0` starting from `s₀ : V`. -/
@[expose] def startZero {V : Type*} {chCap cbCap : ℕ → ℕ} (s₀ : V) : MPState V chCap cbCap 0 where
  starts _ := s₀
  ends t := Fin.elim0 t
  endCh t := Fin.elim0 t
  endCb t := Fin.elim0 t
  curV _ := s₀
  curCh _ := ⟨0, Nat.zero_lt_succ _⟩
  curCb _ := ⟨0, Nat.zero_lt_succ _⟩

/-- Same-history relation: `u₁` and `u₂` have identical `(starts, ends, endCh, endCb)`. -/
@[expose] def SameHistory {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    (u₁ u₂ : MPState V chCap cbCap j) : Prop :=
  u₁.starts = u₂.starts ∧ u₁.ends = u₂.ends ∧ u₁.endCh = u₂.endCh ∧ u₁.endCb = u₂.endCb

/-- Bridge-compatibility of a pass-`j` modified state with a `BridgedBP q T V A X` (`j < q`):
`starts 0 = B.bridge 0 B.start` and `starts (t + 1) = B.bridge (t + 1) (ends t)`. -/
@[expose] def BridgeCompat {q T : ℕ} {V A X : Type*} {chCap cbCap : ℕ → ℕ}
    (B : BridgedBP q T V A X) {j : ℕ} (hj : j < q) (u : MPState V chCap cbCap j) : Prop :=
  u.starts ⟨0, Nat.zero_lt_succ j⟩ = B.bridge ⟨0, by omega⟩ B.start ∧
  ∀ t : Fin j, u.starts t.succ = B.bridge ⟨t.val + 1, by omega⟩ (u.ends t)

theorem BridgeCompat.prevCur {q T : ℕ} {V A X : Type*} {chCap cbCap : ℕ → ℕ}
    {B : BridgedBP q T V A X} {j : ℕ} {hj : j + 1 < q} {u : MPState V chCap cbCap (j + 1)}
    (h : BridgeCompat B hj u) : BridgeCompat B (by omega) u.prevCur :=
  ⟨h.1, fun t => h.2 t.castSucc⟩

theorem BridgeCompat.prevFinal {q T : ℕ} {V A X : Type*} {chCap cbCap : ℕ → ℕ}
    {B : BridgedBP q T V A X} {j : ℕ} {hj : j + 1 < q} {u : MPState V chCap cbCap (j + 1)}
    (h : BridgeCompat B hj u) : BridgeCompat B (by omega) u.prevFinal :=
  ⟨h.1, fun t => h.2 t.castSucc⟩

theorem BridgeCompat.of_sameHistory {q T : ℕ} {V A X : Type*} {chCap cbCap : ℕ → ℕ}
    {B : BridgedBP q T V A X} {j : ℕ} {hj : j < q} {u₁ u₂ : MPState V chCap cbCap j}
    (h : BridgeCompat B hj u₁) (hs : SameHistory u₁ u₂) : BridgeCompat B hj u₂ := by
  rcases hs with ⟨h1, h2, _, _⟩
  exact ⟨by rw [← h1]; exact h.1, fun t => by rw [← h1, ← h2]; exact h.2 t⟩

/-- Exponential upper bound on the counter product in `MPState.card_eq`. -/
theorem counter_prod_le {ell : ℝ} (hell : 15 ≤ ell) {q j : ℕ} (hq : 2 ≤ q) (hjq : j < q) :
    ((∏ t : Fin (j + 1), (mpChCap ell t.val + 1) * (mpCbCap ell t.val + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) := by
  have hper : ∀ t : Fin (j + 1),
      (((mpChCap ell t.val + 1) * (mpCbCap ell t.val + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell) := by
    intro t
    have hch : ((mpChCap ell t.val + 1 : ℕ) : ℝ) ≤ 2 * ell := by
      have := mpChCap_le (by linarith : 0 ≤ ell) t.val
      push_cast; linarith
    have hcb : ((mpCbCap ell t.val + 1 : ℕ) : ℝ) ≤ 2 * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by
      have h1 := mpCbCap_le (by linarith : 0 ≤ ell) t.val
      have h2 := mpEllBias_le_half_S (by linarith : 0 ≤ ell) t.val
      have h3 : mpEllS ell t.val ≤ (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by
        unfold mpEllS
        have hp : (100 : ℝ) ^ (3 ^ t.val - 1) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) :=
          pow_le_pow_right₀ (by norm_num)
            ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        nlinarith
      have h100 : (1 : ℝ) ≤ (100 : ℝ) ^ (3 ^ (q - 1)) := one_le_pow₀ (by norm_num)
      push_cast; nlinarith
    have h100_le : (100 : ℝ) ^ (3 ^ (q - 1)) ≤ (2 : ℝ) ^ (7 * (3 : ℝ) ^ (q - 1)) := by
      calc (100 : ℝ) ^ (3 ^ (q - 1))
          ≤ ((2 : ℝ) ^ (7 : ℕ)) ^ (3 ^ (q - 1)) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (2 : ℝ) ^ (7 * 3 ^ (q - 1)) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ (7 * (3 : ℝ) ^ (q - 1)) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
    have hell_sq : ell ^ 2 ≤ (2 : ℝ) ^ (2 * ell) := by
      have hexp : ell ≤ Real.exp (ell * Real.log 2) := by
        have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        have h2 : (2 / 3 : ℝ) * ell ≤ ell * Real.log 2 := by nlinarith
        have h3 : ell ≤ Real.exp ((2 / 3 : ℝ) * ell) := by
          have ha := Real.add_one_le_exp (ell / 3)
          have hsq : (ell / 3) ^ 2 ≤ (Real.exp (ell / 3)) ^ 2 :=
            sq_le_sq' (by linarith [Real.exp_pos (ell / 3)]) (by linarith)
          rw [← Real.exp_nat_mul] at hsq
          have heq : (2 : ℕ) * (ell / 3) = (2 / 3 : ℝ) * ell := by push_cast; ring
          rw [heq] at hsq
          nlinarith
        exact h3.trans (Real.exp_le_exp.mpr h2)
      have hle2 : ell ≤ (2 : ℝ) ^ ell := by
        rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      calc ell ^ 2 ≤ ((2 : ℝ) ^ ell) ^ 2 := sq_le_sq' (by linarith) hle2
        _ = (2 : ℝ) ^ (2 * ell) := by
            rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
    calc (((mpChCap ell t.val + 1) * (mpCbCap ell t.val + 1) : ℕ) : ℝ)
        = ((mpChCap ell t.val + 1 : ℕ) : ℝ) * ((mpCbCap ell t.val + 1 : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ (2 * ell) * (2 * (100 : ℝ) ^ (3 ^ (q - 1)) * ell) :=
          mul_le_mul hch hcb (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ^ 2 := by norm_num; ring
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (7 * (3 : ℝ) ^ (q - 1)) * (2 : ℝ) ^ (2 * ell) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h100_le (by positivity)) hell_sq
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  calc ((∏ t : Fin (j + 1), (mpChCap ell t.val + 1) * (mpCbCap ell t.val + 1) : ℕ) : ℝ)
      = ∏ t : Fin (j + 1), (((mpChCap ell t.val + 1) * (mpCbCap ell t.val + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
    _ ≤ ∏ _t : Fin (j + 1), (2 : ℝ) ^ (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell) := by
        gcongr with t _
        exact hper t
    _ = ((2 : ℝ) ^ (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) ^ (j + 1) := by simp
    _ = (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hjq' : ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hjq
        exact mul_le_mul_of_nonneg_right hjq' (by positivity)

/-- Combined upper bound on `|MPState V (mpChCap ell) (mpCbCap ell) j|` for any `j < q` (`q ≥ 2`):
`|MPState| ≤ 2^(k_ext * ell / (16 * q^(4*q - 1))) * 2^(k_ext * ell / (32 * q^(4*q)))` and in
particular `≤ 2^((1 / 8) * k_ext * ell)` (and `|V_sub| ≤ 2^(k_ext * ell / (8 * j^(4*j)))`). -/
theorem card_mpState_le {V : Type*} [Fintype V] {k_ext ell : ℝ} {q j : ℕ}
    (hq : 2 ≤ q) (hjq : j < q) (hell : 15 ≤ ell)
    (hk : 10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q)))) :
    (Fintype.card (MPState V (mpChCap ell) (mpCbCap ell) j) : ℝ) ≤
      (2 : ℝ) ^ (((3 * j + 2 : ℕ) : ℝ) * k_ext * ell / (8 * (q : ℝ) ^ (4 * q)) +
        k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) := by
  rw [MPState.card_eq]
  push_cast
  have hVpow : (Fintype.card V : ℝ) ^ (3 * j + 2) ≤
      (2 : ℝ) ^ (((3 * j + 2 : ℕ) : ℝ) * k_ext * ell / (8 * (q : ℝ) ^ (4 * q))) := by
    calc (Fintype.card V : ℝ) ^ (3 * j + 2)
        ≤ ((2 : ℝ) ^ (k_ext * ell / (8 * (q : ℝ) ^ (4 * q)))) ^ (3 * j + 2) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcardV _
      _ = (2 : ℝ) ^ (((3 * j + 2 : ℕ) : ℝ) * k_ext * ell / (8 * (q : ℝ) ^ (4 * q))) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hP2 := counter_prod_le hell hq hjq
  have hP1 : ((∏ t : Fin j, (mpChCap ell t.val + 1) * (mpCbCap ell t.val + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) := by
    have hsub : (∏ t : Fin j, (mpChCap ell t.val + 1) * (mpCbCap ell t.val + 1)) ≤
        ∏ t : Fin (j + 1), (mpChCap ell t.val + 1) * (mpCbCap ell t.val + 1) := by
      rw [Fin.prod_univ_castSucc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.cast_le.mpr hsub).trans hP2
  have htower := sixtyfour_q_pow_le_hundred_tower q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ (4 * q) := by positivity
  have hcnt_exp : 2 * ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) ≤
      k_ext * ell / (16 * (q : ℝ) ^ (4 * q)) := by
    rw [le_div_iff₀ (by positivity)]
    have h3ge3 : (3 : ℝ) ≤ (3 : ℝ) ^ (q - 1) := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := by norm_num
        _ ≤ (3 : ℝ) ^ (q - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlin : 2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell ≤ 2 * (3 : ℝ) ^ (q - 1) * ell := by nlinarith
    have hq100 : (0 : ℝ) ≤ (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) := by positivity
    calc 2 * ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) * (16 * (q : ℝ) ^ (4 * q))
        ≤ 2 * ((q : ℝ) * (2 * (3 : ℝ) ^ (q - 1) * ell)) * (16 * (q : ℝ) ^ (4 * q)) := by
          gcongr
      _ = (q : ℝ) * (64 * (q : ℝ) ^ (4 * q) * (3 : ℝ) ^ (q - 1)) * ell := by ring
      _ ≤ (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell := by gcongr
      _ = ((q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell) * 1 := (mul_one _).symm
      _ ≤ ((q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell) * (10 * ell) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (10 * (q : ℝ) * (100 : ℝ) ^ (3 ^ (q - 1)) * ell) * ell := by ring
      _ ≤ k_ext * ell := mul_le_mul_of_nonneg_right hk (by linarith)
  have hcast : ((3 * j + 2 : ℕ) : ℝ) = 3 * (j : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hVpow
  calc (Fintype.card V : ℝ) ^ (3 * j + 2) *
        (∏ t : Fin j, (((mpChCap ell t.val : ℝ) + 1) * ((mpCbCap ell t.val : ℝ) + 1))) *
        (∏ t : Fin (j + 1), (((mpChCap ell t.val : ℝ) + 1) * ((mpCbCap ell t.val : ℝ) + 1)))
      ≤ (2 : ℝ) ^ ((3 * (j : ℝ) + 2) * k_ext * ell / (8 * (q : ℝ) ^ (4 * q))) *
          (2 : ℝ) ^ ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) *
          (2 : ℝ) ^ ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) := by
        have hP1' : (∏ t : Fin j,
              (((mpChCap ell t.val : ℝ) + 1) * ((mpCbCap ell t.val : ℝ) + 1))) ≤
            (2 : ℝ) ^ ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) := by
          simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hP1
        have hP2' : (∏ t : Fin (j + 1),
              (((mpChCap ell t.val : ℝ) + 1) * ((mpCbCap ell t.val : ℝ) + 1))) ≤
            (2 : ℝ) ^ ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell)) := by
          simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hP2
        exact mul_le_mul (mul_le_mul hVpow hP1' (by positivity) (by positivity)) hP2'
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((3 * (j : ℝ) + 2) * k_ext * ell / (8 * (q : ℝ) ^ (4 * q)) +
          2 * ((q : ℝ) * (2 + 7 * (3 : ℝ) ^ (q - 1) + 2 * ell))) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ((3 * (j : ℝ) + 2) * k_ext * ell / (8 * (q : ℝ) ^ (4 * q)) +
          k_ext * ell / (16 * (q : ℝ) ^ (4 * q))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end MPState

end

end Papers.arxiv_2310_08070
