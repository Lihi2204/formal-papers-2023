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

public import Papers.arxiv_2310_08070.Defs
public import Papers.arxiv_2310_08070.OnePassGRT
public import Papers.arxiv_2310_08070.Potential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Pass Modified Program and Transfer Lemma (`arXiv:2310.08070`)

This module formalizes Section 4.1–4.2 (`setup.tex`) and Section 4.4 (`two-pass-transfer.tex`) of
Lyu–Tal–Wu–Yang (`arXiv:2310.08070`).

## Main definitions

- `TwoPassVert`: Stage-1/Stage-2 modified second-pass state `(v1Cur, v2Cur, ch, cb)` for a fixed
  remembered first-pass final vertex `v₁`.
- `pass1BP`, `pass1SuffixBP`: first-pass subprogram and suffix subprogram starting from `(i, v')`.
- `twoPassReach1`, `twoPassReach2`, `twoPassFullReach2`: truncated reachability events `v₀ → v'`,
  `v₁ → v`, and `v₀ → v` with edge-level stopping on counter overflow.

## Main results

- `fact_small_high_prob_set`: high-probability edge set size bound (`two-pass-analysis.tex`,
  Fact 1).
- `claim_flat_no_sigv`: flat truncation preserves mass and caps `ℓ_∞`-norm
  (`two-pass-transfer.tex`, Claim 1).
- `claim_unlikely_Gbar`: good suffix event `G_{v'}` fails with conditional probability at most
  `2^(-ℓ_s^(1) + 2)` (`two-pass-transfer.tex`, Claim 2).
- `lemma_two_pass_transfer_prefix`, `lemma_two_pass_transfer`: prefix-measurable and standard
  Two-Pass Transfer Lemma (`two-pass-transfer.tex`, Lemma 6 / `lemma:two-pass-transfer`).
-/

namespace Papers.arxiv_2310_08070

public section

/-! ### Prefix-Suffix Conditional Independence & Generic Flatness / High-Prob Facts -/

/-- Prefix-suffix conditional independence (bounding suffix given `x`): if `E₁` depends only on
`(x, a_{< i})` and `E₂` is a suffix event on `(x, a_{≥ i})` with `Pr[E₂(x, ·)] ≤ M` for all `x`,
then `Pr[E₁ ∧ E₂] ≤ Pr[E₁] · M`. -/
theorem unifProb_prefix_and_suffix_le {T i : ℕ} (hi : i ≤ T) {A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A]
    (E₁ : X × (Fin T → A) → Prop)
    (hpref : ∀ x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) → (E₁ (x, a₁) ↔ E₁ (x, a₂)))
    (E₂ : X × (Fin (T - i) → A) → Prop) {M : ℝ}
    (hM : ∀ x : X, unifProb (fun suf : Fin (T - i) → A => E₂ (x, suf)) ≤ M) :
    unifProb (fun p : X × (Fin T → A) => E₁ p ∧ E₂ (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      unifProb E₁ * M := by
  let e : (X × (Fin T → A)) ≃ X × (Fin i → A) × (Fin (T - i) → A) :=
    Equiv.prodCongr (Equiv.refl X) (streamSplitEquiv hi A)
  let dummy : Fin (T - i) → A := fun _ => Classical.arbitrary A
  let E₁' : X × (Fin i → A) → Prop := fun q => E₁ (q.1, (streamSplitEquiv hi A).symm (q.2, dummy))
  have hE₁_eq : ∀ x pref suf,
      E₁ (x, (streamSplitEquiv hi A).symm (pref, suf)) ↔ E₁' (x, pref) := by
    intro x pref suf
    refine hpref x _ _ fun t ht => ?_
    rw [streamSplitEquiv_symm_lt hi A pref suf t ht, streamSplitEquiv_symm_lt hi A pref dummy t ht]
  have hL : unifProb (fun p : X × (Fin T → A) =>
        E₁ p ∧ E₂ (p.1, (streamSplitEquiv hi A p.2).2)) =
      unifProb (fun q : X × (Fin i → A) × (Fin (T - i) → A) =>
        E₁' (q.1, q.2.1) ∧ E₂ (q.1, q.2.2)) := by
    rw [← unifProb_equiv e.symm]
    refine unifProb_congr fun ⟨x, pref, suf⟩ => ?_
    have h1 : e.symm (x, (pref, suf)) = (x, (streamSplitEquiv hi A).symm (pref, suf)) := rfl
    rw [h1]
    dsimp only
    rw [Equiv.apply_symm_apply, hE₁_eq]
  have hR : unifProb E₁ = unifProb E₁' := by
    rw [← unifProb_equiv e.symm]
    have hc : unifProb (fun q : X × (Fin i → A) × (Fin (T - i) → A) => E₁ (e.symm q)) =
        unifProb (fun q : (X × (Fin i → A)) × (Fin (T - i) → A) => E₁' q.1) := by
      rw [← unifProb_equiv (Equiv.prodAssoc X (Fin i → A) (Fin (T - i) → A))]
      refine unifProb_congr fun ⟨⟨x, pref⟩, suf⟩ => ?_
      exact hE₁_eq x pref suf
    rw [hc, unifProb_fst]
  rw [hL, hR]
  exact unifProb_and_indep_given_x_le E₁' E₂ hM

/-- Symmetric prefix-suffix conditional independence (bounding prefix given `x`). -/
theorem unifProb_prefix_and_suffix_le' {T i : ℕ} (hi : i ≤ T) {A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A]
    (E₁ : X × (Fin T → A) → Prop)
    (hpref : ∀ x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) → (E₁ (x, a₁) ↔ E₁ (x, a₂)))
    (E₂ : X × (Fin (T - i) → A) → Prop) {M : ℝ}
    (hM : ∀ x : X, unifProb (fun as : Fin T → A => E₁ (x, as)) ≤ M) :
    unifProb (fun p : X × (Fin T → A) => E₁ p ∧ E₂ (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      M * unifProb E₂ := by
  let e : (X × (Fin T → A)) ≃ X × (Fin i → A) × (Fin (T - i) → A) :=
    Equiv.prodCongr (Equiv.refl X) (streamSplitEquiv hi A)
  let dummy : Fin (T - i) → A := fun _ => Classical.arbitrary A
  let E₁' : X × (Fin i → A) → Prop := fun q => E₁ (q.1, (streamSplitEquiv hi A).symm (q.2, dummy))
  have hE₁_eq : ∀ x pref suf,
      E₁ (x, (streamSplitEquiv hi A).symm (pref, suf)) ↔ E₁' (x, pref) := by
    intro x pref suf
    refine hpref x _ _ fun t ht => ?_
    rw [streamSplitEquiv_symm_lt hi A pref suf t ht, streamSplitEquiv_symm_lt hi A pref dummy t ht]
  have hL : unifProb (fun p : X × (Fin T → A) =>
        E₁ p ∧ E₂ (p.1, (streamSplitEquiv hi A p.2).2)) =
      unifProb (fun q : X × (Fin i → A) × (Fin (T - i) → A) =>
        E₁' (q.1, q.2.1) ∧ E₂ (q.1, q.2.2)) := by
    rw [← unifProb_equiv e.symm]
    refine unifProb_congr fun ⟨x, pref, suf⟩ => ?_
    have h1 : e.symm (x, (pref, suf)) = (x, (streamSplitEquiv hi A).symm (pref, suf)) := rfl
    rw [h1]
    dsimp only
    rw [Equiv.apply_symm_apply, hE₁_eq]
  have hM' : ∀ x : X, unifProb (fun pref : Fin i → A => E₁' (x, pref)) ≤ M := by
    intro x
    have heq : unifProb (fun pref : Fin i → A => E₁' (x, pref)) =
        unifProb (fun as : Fin T → A => E₁ (x, as)) := by
      rw [← unifProb_equiv (streamSplitEquiv hi A).symm]
      have h1 : unifProb (fun q : (Fin i → A) × (Fin (T - i) → A) =>
            E₁ (x, (streamSplitEquiv hi A).symm q)) =
          unifProb (fun q : (Fin i → A) × (Fin (T - i) → A) => E₁' (x, q.1)) :=
        unifProb_congr fun ⟨pref, suf⟩ => hE₁_eq x pref suf
      rw [h1, unifProb_fst (E₁ := fun pref => E₁' (x, pref))]
    rw [heq]
    exact hM x
  rw [hL]
  exact unifProb_and_indep_given_x_le' E₁' E₂ hM'

/-- **Fact 1 (`two-pass-analysis.tex:48-51`, `fact:small-high-prob-set`)**:
Under any conditioning event `E`, the fraction of `a ∈ A` with
`Pr[a_i = a | E] ≥ 2^(k_ext / 2) · |A|⁻¹` is at most `2^(-k_ext / 2)`. -/
theorem fact_small_high_prob_set {T : ℕ} {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    (E : X × (Fin T → A) → Prop) (i : Fin T) (k_ext : ℝ) :
    unifProb (fun a : A =>
        (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤ condProb (fun p => p.2 i = a) E) ≤
      (2 : ℝ) ^ (-(k_ext / 2)) := by
  classical
  let H : A → Prop := fun a =>
    (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤ condProb (fun p => p.2 i = a) E
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k_ext / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hApos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hE : 0 < unifProb E
  · have hsum1 : ∑ a : A, condProb (fun p => p.2 i = a) E = 1 := by
      have hmul : (∑ a : A, condProb (fun p => p.2 i = a) E) * unifProb E = unifProb E := by
        rw [Finset.sum_mul]
        have hterm : ∀ a : A, condProb (fun p => p.2 i = a) E * unifProb E =
            unifProb (fun p : X × (Fin T → A) => p.2 i = a ∧ E p) := fun a =>
          (unifProb_and_eq_condProb_mul _ _).symm
        simp_rw [hterm]
        rw [← unifProb_sum_disjoint Finset.univ]
        · exact unifProb_congr fun p =>
            ⟨fun ⟨_, _, _, hEp⟩ => hEp, fun hEp => ⟨p.2 i, Finset.mem_univ _, rfl, hEp⟩⟩
        · intro a₁ _ a₂ _ hne p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
          exact hne (h1.symm.trans h2)
      exact mul_right_cancel₀ (ne_of_gt hE) (by rwa [one_mul])
    have hcard_mul : unifProb H * (2 : ℝ) ^ (k_ext / 2) ≤ 1 := by
      calc unifProb H * (2 : ℝ) ^ (k_ext / 2)
          = ((Finset.univ.filter H).card : ℝ) *
              ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹) := by
              rw [unifProb_eq_card_div, div_eq_mul_inv]; ring
        _ = ∑ _a ∈ Finset.univ.filter H, (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Finset.univ.filter H, condProb (fun p => p.2 i = a) E :=
              Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a : A, condProb (fun p => p.2 i = a) E :=
              Finset.sum_le_univ_sum_of_nonneg fun a => condProb_nonneg _ _
        _ = 1 := hsum1
    have hinv : unifProb H ≤ ((2 : ℝ) ^ (k_ext / 2))⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀ h2pos).mpr hcard_mul
    rwa [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hinv
  · have hE0 : unifProb E = 0 := le_antisymm (not_lt.mp hE) (unifProb_nonneg _)
    have hH0 : unifProb H = 0 := by
      rw [unifProb_eq_zero_iff]
      intro a ha
      have hc0 : condProb (fun p => p.2 i = a) E = 0 := by
        rw [condProb_eq_div, hE0, div_zero]
      dsimp only [H] at ha
      rw [hc0] at ha
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ :=
        mul_pos h2pos (inv_pos.mpr hApos)
      linarith
    rw [hH0]
    exact Real.rpow_nonneg (by norm_num) _

/-- **Claim 1 (`two-pass-transfer.tex:122-135`, `claim:flat-no-sigv`)**:
Given any event `R` whose posterior satisfies `‖ℙ_{x | R}‖₂ ≤ 2^(ℓ_s) · |X|⁻¹` and any
flatness threshold `ℓ_flat ≥ 2 ℓ_s + 1`, the truncated event
`R_flat p := R p ∧ ℙ_{x | R}(p.1) ≤ 2^(ℓ_flat) · |X|⁻¹` satisfies both:
1. `Pr[R ∧ ¬ R_flat] ≤ 2^(2 ℓ_s - ℓ_flat) · Pr[R]`, and
2. `∀ x', ℙ_{x | R_flat}(x') ≤ 2^(ℓ_flat + 1) · |X|⁻¹`. -/
theorem claim_flat_no_sigv {X Ω : Type*} [Fintype X] [Fintype Ω] [Nonempty X]
    (R : X × Ω → Prop) {ell_s ell_flat : ℝ}
    (hflat_ge : 2 * ell_s + 1 ≤ ell_flat)
    (hl2 : l2Norm (condDistX R) ≤ (2 : ℝ) ^ ell_s * (Fintype.card X : ℝ)⁻¹) :
    let R_flat : X × Ω → Prop := fun p =>
      R p ∧ condDistX R p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹
    unifProb (fun p => R p ∧ ¬ R_flat p) ≤ (2 : ℝ) ^ (2 * ell_s - ell_flat) * unifProb R ∧
    ∀ x' : X, condDistX R_flat x' ≤ (2 : ℝ) ^ (ell_flat + 1) * (Fintype.card X : ℝ)⁻¹ := by
  classical
  dsimp only
  set R_flat : X × Ω → Prop := fun p =>
    R p ∧ condDistX R p.1 ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹
  set badX : X → Prop := fun x => (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ < condDistX R x
  have htail_le : massOf badX (condDistX R) ≤ (2 : ℝ) ^ (2 * ell_s - ell_flat) := by
    have h1 := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := ell_s) (ell_sigv := ell_flat)
      le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) hl2
      (fun t => Fin.elim0 t)
    have h1' : massOf (fun x : X =>
        (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ ≤ condDistX R x ∨
        ∃ t : Fin (1 - 1),
          (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x) (condDistX R) ≤
        (2 : ℝ) ^ (2 * ell_s - ell_flat) := by
      simpa only [Nat.cast_one, one_mul] using h1
    exact (massOf_mono (fun x hx => Or.inl (le_of_lt hx)) (condDistX_nonneg _)).trans h1'
  have htail_half : massOf badX (condDistX R) ≤ 1 / 2 := by
    calc massOf badX (condDistX R)
        ≤ (2 : ℝ) ^ (2 * ell_s - ell_flat) := htail_le
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  constructor
  · have hcongr : unifProb (fun p => R p ∧ ¬ R_flat p) = unifProb (fun p => R p ∧ badX p.1) :=
      unifProb_congr fun p => by simp only [R_flat, badX, not_and, not_le]; tauto
    rw [hcongr, unifProb_and_of_X_pred_massOf R badX, mul_comm]
    exact mul_le_mul_of_nonneg_right htail_le (unifProb_nonneg _)
  · intro x'
    by_cases hRpos : 0 < unifProb R
    · have hkeep_ge : (1 / 2 : ℝ) ≤ massOf (fun x => ¬ badX x) (condDistX R) := by
        have htot := massOf_add_compl badX (condDistX R)
        rw [sum_condDistX hRpos] at htot
        linarith
      have hRf_ge : (1 / 2 : ℝ) * unifProb R ≤ unifProb R_flat := by
        have hcongr : unifProb R_flat = unifProb (fun p => R p ∧ ¬ badX p.1) :=
          unifProb_congr fun p => by simp [R_flat, badX]
        rw [hcongr, unifProb_and_of_X_pred_massOf R (fun x => ¬ badX x)]
        nlinarith [le_of_lt hRpos]
      by_cases hx : ¬ badX x'
      · have hx_le : condDistX R x' ≤ (2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹ :=
          not_lt.mp hx
        have hnum : unifProb (fun p => p.1 = x' ∧ R_flat p) ≤
            unifProb (fun p => p.1 = x' ∧ R p) :=
          unifProb_mono fun _ h => ⟨h.1, h.2.1⟩
        rw [condDistX_eq_div_unifProb]
        calc unifProb (fun p => p.1 = x' ∧ R_flat p) / unifProb R_flat
            ≤ unifProb (fun p => p.1 = x' ∧ R p) / ((1 / 2 : ℝ) * unifProb R) :=
              div_le_div₀ (unifProb_nonneg _) hnum (by positivity) hRf_ge
          _ = 2 * condDistX R x' := by
              rw [condDistX_eq_div_unifProb]
              field_simp [ne_of_gt hRpos]
          _ ≤ 2 * ((2 : ℝ) ^ ell_flat * (Fintype.card X : ℝ)⁻¹) := by linarith
          _ = (2 : ℝ) ^ (ell_flat + 1) * (Fintype.card X : ℝ)⁻¹ := by
              rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
      · have h0 : unifProb (fun p => p.1 = x' ∧ R_flat p) = 0 := by
          rw [unifProb_eq_zero_iff]
          rintro p ⟨hp1, hp2⟩
          apply hx
          rw [← hp1]
          exact not_lt.mpr hp2.2
        rw [condDistX_eq_div_unifProb, h0, zero_div]
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    · have hR0 : unifProb R = 0 := le_antisymm (not_lt.mp hRpos) (unifProb_nonneg _)
      have h0 : unifProb (fun p => p.1 = x' ∧ R_flat p) = 0 :=
        le_antisymm ((unifProb_mono fun _ h => h.2.1).trans (le_of_eq hR0)) (unifProb_nonneg _)
      rw [condDistX_eq_div_unifProb, h0, zero_div]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-! ### Pass-1 Subprogram, Suffix Subprogram, and Two-Pass Modified Program -/

/-- Extract the first pass of a 2-pass `LearningBP` as a 1-pass `LearningBP`. -/
def pass1BP {T : ℕ} {V A X : Type*} (B : LearningBP 2 T V A X) : LearningBP 1 T V A X where
  start := B.start
  step _ i v a b := B.step ⟨0, by omega⟩ i v a b
  output := B.output

theorem pass1BP_runPassPrefix {T : ℕ} {V A X : Type*} (B : LearningBP 2 T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (v : V) (k : ℕ) (hk : k ≤ T) :
    (pass1BP B).runPassPrefix M x a ⟨0, Nat.zero_lt_one⟩ v k hk =
      B.runPassPrefix M x a ⟨0, by omega⟩ v k hk := by
  induction k with
  | zero => simp only [LearningBP.runPassPrefix_zero]
  | succ k ih =>
    simp only [LearningBP.runPassPrefix_succ, ih (Nat.le_of_succ_le hk)]
    rfl

theorem pass1BP_finalVertex {T : ℕ} {V A X : Type*} (B : LearningBP 2 T V A X)
    (M : A → X → ℤˣ) (x : X) (a : Fin T → A) :
    (pass1BP B).finalVertex M x a = B.runPass M x a ⟨0, by omega⟩ B.start := by
  rw [LearningBP.finalVertex_eq, LearningBP.runPasses_succ, LearningBP.runPasses_zero,
    LearningBP.runPass_eq_runPassPrefix, LearningBP.runPass_eq_runPassPrefix]
  exact pass1BP_runPassPrefix B M x a B.start T le_rfl

/-- Suffix subprogram of pass 1 starting at layer `i ≤ T` from vertex `v'` (`two-pass-transfer.tex`,
Definition 5 / `def:good-event`). -/
def pass1SuffixBP {T : ℕ} {V A X : Type*} (B : LearningBP 2 T V A X)
    (i : ℕ) (hi : i ≤ T) (v' : V) : LearningBP 1 (T - i) V A X where
  start := v'
  step _ t u a b := B.step ⟨0, by omega⟩ ⟨i + t.val, by omega⟩ u a b
  output := B.output

theorem pass1SuffixBP_finalVertex {T i : ℕ} (hi : i ≤ T) {V A X : Type*}
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ) (x : X) (a : Fin T → A) (v' : V) :
    (pass1SuffixBP B i hi v').finalVertex M x (streamSplitEquiv hi A a).2 =
      B.runPassSlice M x a ⟨0, by omega⟩ v' i (T - i) (by omega) := by
  have hgen : ∀ (d : ℕ) (hd : d ≤ T - i),
      (pass1SuffixBP B i hi v').runPassPrefix M x (streamSplitEquiv hi A a).2
        ⟨0, Nat.zero_lt_one⟩ v' d hd =
        B.runPassSlice M x a ⟨0, by omega⟩ v' i d (by omega) := by
    intro d
    induction d with
    | zero => intro _; rw [LearningBP.runPassPrefix_zero, LearningBP.runPassSlice_zero]
    | succ d ih =>
      intro hd
      rw [LearningBP.runPassPrefix_succ, LearningBP.runPassSlice_succ, ih (Nat.le_of_succ_le hd)]
      rfl
  rw [LearningBP.finalVertex_eq, LearningBP.runPasses_succ, LearningBP.runPasses_zero,
    LearningBP.runPass_eq_runPassPrefix]
  exact hgen (T - i) le_rfl

/-- First-pass truncated reachability `v₀ → v'` (`setup.tex:103-107`). -/
noncomputable def twoPassReach1 {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ) (r_ext ell_s1 ell_sigv : ℝ)
    (k : ℕ) (hk : k ≤ T) (v' : V) (p : X × (Fin T → A)) : Prop :=
  onePassReach (pass1BP B) M r_ext ell_s1 ell_sigv k hk v' p

theorem twoPassReach1_prefix {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ) (r_ext ell_s1 ell_sigv : ℝ)
    (k : ℕ) (hk : k ≤ T) (v' : V) (x : X) (a₁ a₂ : Fin T → A)
    (h : ∀ t : Fin T, t.val < k → a₁ t = a₂ t) :
    twoPassReach1 B M r_ext ell_s1 ell_sigv k hk v' (x, a₁) ↔
      twoPassReach1 B M r_ext ell_s1 ell_sigv k hk v' (x, a₂) :=
  onePassReach_prefix (pass1BP B) M r_ext ell_s1 ell_sigv k hk v' x a₁ a₂ h

theorem twoPassReach1_eq_runPassPrefix {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ) (r_ext ell_s1 ell_sigv : ℝ)
    (k : ℕ) (hk : k ≤ T) (v' : V) (p : X × (Fin T → A))
    (hr : twoPassReach1 B M r_ext ell_s1 ell_sigv k hk v' p) :
    B.runPassPrefix M p.1 p.2 ⟨0, by omega⟩ B.start k hk = v' := by
  rw [← pass1BP_runPassPrefix B M p.1 p.2 B.start k hk]
  exact onePassReach_eq_runPassPrefix (pass1BP B) M r_ext ell_s1 ell_sigv k hk v' p hr

theorem twoPassReach1_disjoint {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ) (r_ext ell_s1 ell_sigv : ℝ)
    (k : ℕ) (hk : k ≤ T) (u₁ u₂ : V) (p : X × (Fin T → A))
    (h1 : twoPassReach1 B M r_ext ell_s1 ell_sigv k hk u₁ p)
    (h2 : twoPassReach1 B M r_ext ell_s1 ell_sigv k hk u₂ p) : u₁ = u₂ :=
  onePassReach_disjoint (pass1BP B) M r_ext ell_s1 ell_sigv k hk u₁ u₂ p h1 h2

theorem twoPassReach1_eq {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ) (r_ext ell_s1 ell_sigv : ℝ)
    (k : ℕ) (hk : k ≤ T) (v : V) :
    twoPassReach1 B M r_ext ell_s1 ell_sigv k hk v =
      onePassReach (pass1BP B) M r_ext ell_s1 ell_sigv k hk v := by
  rfl

theorem twoPassReach1_zero {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ) (r_ext ell_s1 ell_sigv : ℝ)
    (h0 : 0 ≤ T) (v : V) (p : X × (Fin T → A)) :
    twoPassReach1 B M r_ext ell_s1 ell_sigv 0 h0 v p ↔ v = B.start :=
  onePassReach_zero (pass1BP B) M r_ext ell_s1 ell_sigv h0 v p

theorem twoPassReach1_succ {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ) (r_ext ell_s1 ell_sigv : ℝ)
    (k : ℕ) (hk : k + 1 ≤ T) (v : V) (p : X × (Fin T → A)) :
    twoPassReach1 B M r_ext ell_s1 ell_sigv (k + 1) hk v p ↔
      ∃ u : V,
        let R := twoPassReach1 B M r_ext ell_s1 ell_sigv k (Nat.le_of_succ_le hk) u
        let Pu := condDistX R
        R p ∧
        l2Norm Pu < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
        Pu p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
        |innerX (fun x => signReal (M (p.2 ⟨k, hk⟩) x)) Pu| <
          2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
        B.step ⟨0, by omega⟩ ⟨k, hk⟩ u (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) = v :=
  onePassReach_succ (pass1BP B) M r_ext ell_s1 ell_sigv k hk v p

/-- Stage-1/Stage-2 modified second-pass state for a fixed remembered first-pass final vertex
`v₁ ∈ V` (`setup.tex:24-51`). Counters are bounded by `chCap` and `cbCap` because overflow stops
on the edge. -/
@[ext]
structure TwoPassVert (V : Type*) (chCap cbCap : ℕ) where
  /-- Simulated first-pass layer-`i` vertex `v'`. -/
  v1Cur : V
  /-- Original second-pass layer-`i` vertex `v_{B₀}`. -/
  v2Cur : V
  /-- High-probability edge counter `ch ∈ [0, chCap]`. -/
  ch : Fin (chCap + 1)
  /-- Biasness counter `cb ∈ [0, cbCap]`. -/
  cb : Fin (cbCap + 1)
  deriving DecidableEq

/-- Product equivalence witnessing finiteness and exact cardinality of `TwoPassVert`. -/
@[expose] def twoPassVertEquiv (V : Type*) (chCap cbCap : ℕ) :
    TwoPassVert V chCap cbCap ≃ V × V × Fin (chCap + 1) × Fin (cbCap + 1) where
  toFun v := (v.v1Cur, v.v2Cur, v.ch, v.cb)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeTwoPassVert {V : Type*} [Fintype V] {chCap cbCap : ℕ} :
    Fintype (TwoPassVert V chCap cbCap) :=
  Fintype.ofEquiv _ (twoPassVertEquiv V chCap cbCap).symm

theorem card_twoPassVert (V : Type*) [Fintype V] (chCap cbCap : ℕ) :
    Fintype.card (TwoPassVert V chCap cbCap) =
      Fintype.card V * Fintype.card V * (chCap + 1) * (cbCap + 1) := by
  rw [Fintype.card_congr (twoPassVertEquiv V chCap cbCap)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Layer-by-layer second-pass truncated reachability `v₁ → v` (`setup.tex:160-207`) for a fixed
remembered first-pass final vertex `v₁ ∈ V`, with edge-level stopping on counter overflow. -/
noncomputable def twoPassReach2 {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) : (k : ℕ) → k ≤ T → TwoPassVert V chCap cbCap → X × (Fin T → A) → Prop
  | 0, _, v, _ => v = ⟨B.start, v₁, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩
  | k + 1, hk, v, p =>
    let hk_le : k ≤ T := Nat.le_of_succ_le hk
    let R1 : V → X × (Fin T → A) → Prop := twoPassReach1 B M r_ext ell_s1 ell_sigv k hk_le
    let R2 : TwoPassVert V chCap cbCap → X × (Fin T → A) → Prop :=
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk_le
    let R1T : X × (Fin T → A) → Prop := twoPassReach1 B M r_ext ell_s1 ell_sigv T le_rfl v₁
    let a : A := p.2 ⟨k, hk⟩
    let b : ℤˣ := M a p.1
    ∃ u : TwoPassVert V chCap cbCap,
      let Pu1 := condDistX (R1 u.v1Cur)
      let Pu2 := condDistX (R2 u)
      let isHigh : Prop :=
        (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
          condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = a) (fun q => R1T q ∧ R2 u q)
      let isBad2 : Prop :=
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M a x)) Pu2|
      let Δ : ℕ := biasDelta (massOf (fun x => M a x = b) Pu2)
      let chNext : ℕ := by classical exact if isHigh then u.ch.val + 1 else u.ch.val
      let cbNext : ℕ := by classical exact if isHigh then u.cb.val + Δ else u.cb.val
      R2 u p ∧
      l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
      Pu1 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
      |innerX (fun x => signReal (M a x)) Pu1| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
      l2Norm Pu2 < (2 : ℝ) ^ ell_s2 * (Fintype.card X : ℝ)⁻¹ ∧
      Pu2 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
      ¬ (isBad2 ∧ ¬ isHigh) ∧
      ∃ (hch : chNext ≤ chCap) (hcb : cbNext ≤ cbCap),
        v = ⟨B.step ⟨0, by omega⟩ ⟨k, hk⟩ u.v1Cur a b,
             B.step ⟨1, by omega⟩ ⟨k, hk⟩ u.v2Cur a b,
             ⟨chNext, Nat.lt_succ_of_le hch⟩,
             ⟨cbNext, Nat.lt_succ_of_le hcb⟩⟩

/-- Combined two-pass truncated reachability `v₀ → v` (`(v₀ → v₁) ∧ (v₁ → v)`). -/
def twoPassFullReach2 {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k ≤ T) (v : TwoPassVert V chCap cbCap)
    (p : X × (Fin T → A)) : Prop :=
  twoPassReach1 B M r_ext ell_s1 ell_sigv T le_rfl v₁ p ∧
    twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk v p

/-- High-probability edge predicate `a ∈ High(u)` at layer `k < T` of the second pass. -/
def twoPassHigh2 {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k < T) (u : TwoPassVert V chCap cbCap) (a : A) : Prop :=
  (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
    condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = a)
      (twoPassFullReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k
        (Nat.le_of_lt hk) u)

/-- Next-layer transition of the modified second-pass program (on non-overflowing edges). -/
noncomputable def twoPassStep2 {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k < T) (u : TwoPassVert V chCap cbCap) (a : A) (b : ℤˣ) :
    TwoPassVert V chCap cbCap := by
  classical
  let Pu2 := condDistX
    (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k (Nat.le_of_lt hk) u)
  let isHigh := twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a
  let Δ := biasDelta (massOf (fun x => M a x = b) Pu2)
  let chNext := if isHigh then u.ch.val + 1 else u.ch.val
  let cbNext := if isHigh then u.cb.val + Δ else u.cb.val
  exact ⟨B.step ⟨0, by omega⟩ ⟨k, hk⟩ u.v1Cur a b,
         B.step ⟨1, by omega⟩ ⟨k, hk⟩ u.v2Cur a b,
         if h : chNext ≤ chCap then ⟨chNext, Nat.lt_succ_of_le h⟩ else u.ch,
         if h : cbNext ≤ cbCap then ⟨cbNext, Nat.lt_succ_of_le h⟩ else u.cb⟩

theorem twoPassReach2_prefix {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ) (v₁ : V) :
    ∀ (k : ℕ) (hk : k ≤ T) (v : TwoPassVert V chCap cbCap) (x : X) (a₁ a₂ : Fin T → A),
      (∀ t : Fin T, t.val < k → a₁ t = a₂ t) →
      (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk v (x, a₁) ↔
       twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk v (x, a₂)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; exact Iff.rfl
  | succ k ih =>
    intro hk v x a₁ a₂ h
    have hak : a₁ ⟨k, hk⟩ = a₂ ⟨k, hk⟩ := h ⟨k, hk⟩ (Nat.lt_succ_self k)
    have hprev : ∀ t : Fin T, t.val < k → a₁ t = a₂ t := fun t ht => h t (Nat.lt_succ_of_lt ht)
    simp only [twoPassReach2]
    refine exists_congr fun u => ?_
    rw [ih (Nat.le_of_succ_le hk) u x a₁ a₂ hprev]
    simp only [hak]

theorem twoPassReach2_implies_reach1 {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ) (v₁ : V) :
    ∀ (k : ℕ) (hk : k ≤ T) (v : TwoPassVert V chCap cbCap) (p : X × (Fin T → A)),
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk v p →
      twoPassReach1 B M r_ext ell_s1 ell_sigv k hk v.v1Cur p := by
  intro k
  induction k with
  | zero =>
    intro hk v p hr
    rw [twoPassReach2] at hr
    subst hr
    rw [twoPassReach1, onePassReach_zero]
    rfl
  | succ k ih =>
    intro hk v p hr
    rcases hr with ⟨u, hru, h1l2, h1val, h1bad, _, _, _, _, _, rfl⟩
    rw [twoPassReach1, onePassReach_succ]
    exact ⟨u.v1Cur, ih (Nat.le_of_succ_le hk) u p hru, h1l2, h1val, h1bad, rfl⟩

theorem twoPassReach2_v2Cur_eq {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ) (v₁ : V) :
    ∀ (k : ℕ) (hk : k ≤ T) (v : TwoPassVert V chCap cbCap) (p : X × (Fin T → A)),
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk v p →
      B.runPassPrefix M p.1 p.2 ⟨1, by omega⟩ v₁ k hk = v.v2Cur := by
  intro k
  induction k with
  | zero =>
    intro hk v p hr
    rw [twoPassReach2] at hr
    subst hr
    rw [LearningBP.runPassPrefix_zero]
  | succ k ih =>
    intro hk v p hr
    rcases hr with ⟨u, hru, _, _, _, _, _, _, _, _, rfl⟩
    simp only [LearningBP.runPassPrefix_succ, ih (Nat.le_of_succ_le hk) u p hru]

theorem twoPassReach2_disjoint {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ) (v₁ : V) :
    ∀ (k : ℕ) (hk : k ≤ T) (u₁ u₂ : TwoPassVert V chCap cbCap) (p : X × (Fin T → A)),
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u₁ p →
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u₂ p →
      u₁ = u₂ := by
  intro k
  induction k with
  | zero =>
    intro _ u₁ u₂ _ h1 h2
    rw [twoPassReach2] at h1 h2
    exact h1.trans h2.symm
  | succ k ih =>
    intro hk u₁ u₂ p h1 h2
    rcases h1 with ⟨w₁, hw₁, _, _, _, _, _, _, hch₁, hcb₁, rfl⟩
    rcases h2 with ⟨w₂, hw₂, _, _, _, _, _, _, hch₂, hcb₂, rfl⟩
    have hw : w₁ = w₂ := ih (Nat.le_of_succ_le hk) w₁ w₂ p hw₁ hw₂
    subst hw
    rfl

/-! ### Two-Pass Transfer Lemma (`two-pass-transfer.tex`, Claim 2 & Lemma 6) -/

/-- **Claim 2 (`two-pass-transfer.tex:181-228`, `Claim:UnlikelyGbar`)**:
For any layer `i ≤ T` and non-significant first-pass state `v'`, the good suffix event `G_{v'}`
produced by `theo_GRT_extractor_general` on `pass1SuffixBP B i hi v'` with parameter `4 ℓ_s^(1)`
satisfies:
1. `Pr[(v₀ → v') ∧ ¬ G_{v'}] ≤ 2^(-ℓ_s^(1) + 2) · Pr[v₀ → v']`, and
2. for every final vertex `v₁`, `‖ℙ_{x | (v' ⇝ v₁) ∧ G_{v'}}‖_∞ ≤ 2^(12 ℓ_s^(1) + 4) · |X|⁻¹`. -/
theorem claim_unlikely_Gbar {T i : ℕ} (hi : i ≤ T) {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell_s1 ell_sigv r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hell_s1 : 4 ≤ ell_s1)
    (hell_ext : 16 * ell_s1 + 4 ≤ ell_ext)
    (hr_rext : 2 * r_len ≤ r_ext)
    (hr_ell : 3 * r_len ≤ 4 * ell_s1)
    (hk_ext : max (4 * ell_s1 + r_len + 2) (max (12 * r_len + 4) 16) ≤ k_ext)
    (hwidth : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * k_ext * ell_s1))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (v' : V)
    (hnonsig : l2Norm (condDistX (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v')) ≤
      (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹) :
    ∃ G : X × (Fin (T - i) → A) → Prop,
      unifProb (fun p : X × (Fin T → A) =>
        twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v' p ∧
          ¬ G (p.1, (streamSplitEquiv hi A p.2).2)) ≤
        (2 : ℝ) ^ (-ell_s1 + 2) *
          unifProb (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v') ∧
      ∀ v₁ : V,
        0 < unifProb (fun q : X × (Fin (T - i) → A) =>
          (pass1SuffixBP B i hi v').finalVertex M q.1 q.2 = v₁ ∧ G q) →
        linfNorm (condDistX (fun q : X × (Fin (T - i) → A) =>
          (pass1SuffixBP B i hi v').finalVertex M q.1 q.2 = v₁ ∧ G q)) ≤
          (2 : ℝ) ^ (12 * ell_s1 + 4) * (Fintype.card X : ℝ)⁻¹ := by
  have hwidth' : (Nat.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * k_ext * (4 * ell_s1)) := by
    rw [Nat.card_eq_fintype_card]
    convert hwidth using 2
    ring
  have hT_sub : ((T - i : ℕ) : ℝ) ≤ (2 : ℝ) ^ r_len :=
    (Nat.cast_le.mpr (Nat.sub_le T i)).trans hT
  rcases theo_GRT_extractor_general M hM (by linarith : 1 ≤ 4 * ell_s1)
      (by linarith : 4 * (4 * ell_s1) + 4 ≤ ell_ext)
      (Or.inr ⟨hr_rext, by linarith⟩) hr_ell hk_ext
      (pass1SuffixBP B i hi v') hwidth' hT_sub with ⟨G, hG_fail, hG_flat⟩
  refine ⟨G, ?_, fun v₁ hv₁ => ?_⟩
  · set R := twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v'
    set R_flat : X × (Fin T → A) → Prop := fun p =>
      R p ∧ condDistX R p.1 ≤ (2 : ℝ) ^ (3 * ell_s1) * (Fintype.card X : ℝ)⁻¹
    rcases claim_flat_no_sigv R (ell_s := ell_s1) (ell_flat := 3 * ell_s1)
      (by linarith) hnonsig with ⟨htail, hflat⟩
    have hsplit : unifProb (fun p : X × (Fin T → A) =>
          R p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2)) ≤
        unifProb (fun p : X × (Fin T → A) =>
          R_flat p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2)) +
        unifProb (fun p : X × (Fin T → A) => R p ∧ ¬ R_flat p) := by
      refine (unifProb_mono fun p hp => ?_).trans (unifProb_or_le _ _)
      by_cases hf : R_flat p
      · exact Or.inl ⟨hf, hp.2⟩
      · exact Or.inr ⟨hp.1, hf⟩
    have hRf_pref : ∀ x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) →
        (R_flat (x, a₁) ↔ R_flat (x, a₂)) := fun x a₁ a₂ h => by
      dsimp only [R_flat, R]
      rw [twoPassReach1_prefix B M r_ext ell_s1 ell_sigv i hi v' x a₁ a₂ h]
    have hfirst : unifProb (fun p : X × (Fin T → A) =>
          R_flat p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2)) ≤
        (2 : ℝ) ^ (-ell_s1 + 1) * unifProb R := by
      have hM_bound : ∀ x : X,
          unifProb (fun as : Fin T → A => R_flat (x, as)) ≤
            (2 : ℝ) ^ (3 * ell_s1 + 1) * unifProb R := fun x =>
        (lemma_flat_dist hflat x).trans
          (mul_le_mul_of_nonneg_left (unifProb_mono fun _ h => h.1)
            (Real.rpow_nonneg (by norm_num) _))
      have h1 := unifProb_prefix_and_suffix_le' hi R_flat hRf_pref
        (fun q => ¬ G q) hM_bound
      calc unifProb (fun p : X × (Fin T → A) =>
              R_flat p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2))
          ≤ ((2 : ℝ) ^ (3 * ell_s1 + 1) * unifProb R) * unifProb (fun q => ¬ G q) := h1
        _ ≤ ((2 : ℝ) ^ (3 * ell_s1 + 1) * unifProb R) * (2 : ℝ) ^ (-(4 * ell_s1)) :=
            mul_le_mul_of_nonneg_left hG_fail
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifProb_nonneg _))
        _ = ((2 : ℝ) ^ (3 * ell_s1 + 1) * (2 : ℝ) ^ (-(4 * ell_s1))) * unifProb R := by ring
        _ = (2 : ℝ) ^ (-ell_s1 + 1) * unifProb R := by
            rw [← Real.rpow_add (by norm_num)]; congr 2; ring
    have hsecond : unifProb (fun p : X × (Fin T → A) => R p ∧ ¬ R_flat p) ≤
        (2 : ℝ) ^ (-ell_s1) * unifProb R := by
      refine htail.trans (mul_le_mul_of_nonneg_right ?_ (unifProb_nonneg _))
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hadd : (2 : ℝ) ^ (-ell_s1 + 1) + (2 : ℝ) ^ (-ell_s1) ≤ (2 : ℝ) ^ (-ell_s1 + 2) := by
      have h1 : (2 : ℝ) ^ (-ell_s1 + 1) = 2 * (2 : ℝ) ^ (-ell_s1) := by
        rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have h2 : (2 : ℝ) ^ (-ell_s1 + 2) = 4 * (2 : ℝ) ^ (-ell_s1) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
      rw [h1, h2]
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-ell_s1)]
    calc unifProb (fun p : X × (Fin T → A) =>
            R p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2))
        ≤ (2 : ℝ) ^ (-ell_s1 + 1) * unifProb R + (2 : ℝ) ^ (-ell_s1) * unifProb R := by linarith
      _ = ((2 : ℝ) ^ (-ell_s1 + 1) + (2 : ℝ) ^ (-ell_s1)) * unifProb R := by ring
      _ ≤ (2 : ℝ) ^ (-ell_s1 + 2) * unifProb R :=
          mul_le_mul_of_nonneg_right hadd (unifProb_nonneg _)
  · convert (hG_flat v₁ hv₁).2 using 3
    ring

/-- **Prefix-Measurable Two-Pass Transfer Lemma (`two-pass-transfer.tex`, Lemma 6)**:
For any layer `i ≤ T`, non-significant first-pass state `v'`, and prefix-measurable family
`F : V → X × (Fin T → A) → Prop` (indexed by `v₁ ∈ V`, depending only on `(x, a_{< i})` and
implying `v₀ → v'`), if `∀ v₁, Pr[F v₁] ≤ Pr[v₀ → v'] · 2^(-k)`, then
`∑ v₁, Pr[(v₀ → v₁) ∧ F v₁] ≤ Pr[v₀ → v'] · (2^(-k + 12 ℓ_s^(1) + 4) + 2^(-ℓ_s^(1) + 2))`. -/
theorem lemma_two_pass_transfer_prefix {T i : ℕ} (hi : i ≤ T) {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell_s1 ell_sigv r_len k : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hell_s1 : 4 ≤ ell_s1)
    (hell_ext : 16 * ell_s1 + 4 ≤ ell_ext)
    (hr_rext : 2 * r_len ≤ r_ext)
    (hr_ell : 3 * r_len ≤ 4 * ell_s1)
    (hk_ext : max (4 * ell_s1 + r_len + 2) (max (12 * r_len + 4) 16) ≤ k_ext)
    (hwidth : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * k_ext * ell_s1))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (v' : V)
    (hnonsig : l2Norm (condDistX (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v')) ≤
      (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹)
    (F : V → X × (Fin T → A) → Prop)
    (hF_pref : ∀ v₁ x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) →
      (F v₁ (x, a₁) ↔ F v₁ (x, a₂)))
    (hF_imp : ∀ v₁ p, F v₁ p → twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v' p)
    (hF_bound : ∀ v₁ : V,
      unifProb (F v₁) ≤
        unifProb (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v') * (2 : ℝ) ^ (-k)) :
    ∑ v₁ : V, unifProb (fun p : X × (Fin T → A) =>
        twoPassReach1 B M r_ext ell_s1 ell_sigv T le_rfl v₁ p ∧ F v₁ p) ≤
      unifProb (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v') *
        ((2 : ℝ) ^ (-k + 12 * ell_s1 + 4) + (2 : ℝ) ^ (-ell_s1 + 2)) := by
  classical
  set R1i := twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v'
  set R1T := twoPassReach1 B M r_ext ell_s1 ell_sigv T le_rfl
  rcases claim_unlikely_Gbar hi B M hM hell_s1 hell_ext hr_rext hr_ell hk_ext hwidth hT v'
      hnonsig with ⟨G, hG_unlikely, hG_flat⟩
  let sufEv : V → X × (Fin (T - i) → A) → Prop := fun v₁ q =>
    (pass1SuffixBP B i hi v').finalVertex M q.1 q.2 = v₁ ∧ G q
  have hsplit : ∑ v₁ : V, unifProb (fun p => R1T v₁ p ∧ F v₁ p) ≤
      (∑ v₁ : V, unifProb (fun p => F v₁ p ∧ sufEv v₁ (p.1, (streamSplitEquiv hi A p.2).2))) +
      (∑ v₁ : V, unifProb (fun p =>
        R1T v₁ p ∧ R1i p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v₁ _ => ?_
    refine (unifProb_mono fun p ⟨hT1, hF1⟩ => ?_).trans (unifProb_or_le _ _)
    have hRi : R1i p := hF_imp v₁ p hF1
    by_cases hGp : G (p.1, (streamSplitEquiv hi A p.2).2)
    · refine Or.inl ⟨hF1, ?_, hGp⟩
      rw [pass1SuffixBP_finalVertex]
      have hpref_eq := twoPassReach1_eq_runPassPrefix B M r_ext ell_s1 ell_sigv i hi v' p hRi
      have hfull_eq := twoPassReach1_eq_runPassPrefix B M r_ext ell_s1 ell_sigv T le_rfl v₁ p hT1
      rw [← hpref_eq, ← LearningBP.runPassPrefix_add]
      have hadd : i + (T - i) = T := Nat.add_sub_of_le hi
      convert hfull_eq using 2
    · exact Or.inr ⟨hT1, hRi, hGp⟩
  -- Part 1: `G_{v'}` holds (`two-pass-transfer.tex:256-276`).
  have hpart1 : ∑ v₁ : V,
        unifProb (fun p => F v₁ p ∧ sufEv v₁ (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      unifProb R1i * (2 : ℝ) ^ (-k + 12 * ell_s1 + 4) := by
    have hper_v₁ : ∀ v₁ : V,
        unifProb (fun p => F v₁ p ∧ sufEv v₁ (p.1, (streamSplitEquiv hi A p.2).2)) ≤
          (unifProb R1i * (2 : ℝ) ^ (-k)) *
            ((2 : ℝ) ^ (12 * ell_s1 + 4) * unifProb (sufEv v₁)) := by
      intro v₁
      have hM_suf : ∀ x : X,
          unifProb (fun suf : Fin (T - i) → A => sufEv v₁ (x, suf)) ≤
            (2 : ℝ) ^ (12 * ell_s1 + 4) * unifProb (sufEv v₁) := by
        intro x
        by_cases hpos : 0 < unifProb (sufEv v₁)
        · exact lemma_flat_dist (fun x' => (le_linfNorm _ x').trans (hG_flat v₁ hpos)) x
        · have h0 : unifProb (sufEv v₁) = 0 := le_antisymm (not_lt.mp hpos) (unifProb_nonneg _)
          have hnot := (unifProb_eq_zero_iff _).mp h0
          have hx0 : unifProb (fun suf : Fin (T - i) → A => sufEv v₁ (x, suf)) = 0 :=
            (unifProb_eq_zero_iff _).mpr fun suf => hnot (x, suf)
          rw [hx0, h0, mul_zero]
      exact (unifProb_prefix_and_suffix_le hi (F v₁) (hF_pref v₁) (sufEv v₁) hM_suf).trans
        (mul_le_mul_of_nonneg_right (hF_bound v₁)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifProb_nonneg _)))
    have hsum_suf : ∑ v₁ : V, unifProb (sufEv v₁) ≤ 1 := by
      rw [← unifProb_sum_disjoint Finset.univ]
      · exact unifProb_le_one _
      · intro u₁ _ u₂ _ hne q ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        exact hne (h1.symm.trans h2)
    calc ∑ v₁ : V, unifProb (fun p => F v₁ p ∧ sufEv v₁ (p.1, (streamSplitEquiv hi A p.2).2))
        ≤ ∑ v₁ : V, (unifProb R1i * (2 : ℝ) ^ (-k)) *
            ((2 : ℝ) ^ (12 * ell_s1 + 4) * unifProb (sufEv v₁)) :=
          Finset.sum_le_sum fun v₁ _ => hper_v₁ v₁
      _ = unifProb R1i * ((2 : ℝ) ^ (-k) * (2 : ℝ) ^ (12 * ell_s1 + 4)) *
            (∑ v₁ : V, unifProb (sufEv v₁)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₁ _ => by ring
      _ ≤ unifProb R1i * ((2 : ℝ) ^ (-k) * (2 : ℝ) ^ (12 * ell_s1 + 4)) * 1 :=
          mul_le_mul_of_nonneg_left hsum_suf
            (mul_nonneg (unifProb_nonneg _)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)))
      _ = unifProb R1i * (2 : ℝ) ^ (-k + 12 * ell_s1 + 4) := by
          rw [mul_one, ← Real.rpow_add (by norm_num)]; congr 2; ring
  -- Part 2: `¬ G_{v'}` holds (`two-pass-transfer.tex:286-293`).
  have hpart2 : ∑ v₁ : V,
        unifProb (fun p => R1T v₁ p ∧ R1i p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2)) ≤
      unifProb R1i * (2 : ℝ) ^ (-ell_s1 + 2) := by
    have hdisj_sum : (∑ v₁ : V,
          unifProb (fun p => R1T v₁ p ∧ R1i p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2))) ≤
        unifProb (fun p => R1i p ∧ ¬ G (p.1, (streamSplitEquiv hi A p.2).2)) := by
      rw [← unifProb_sum_disjoint Finset.univ]
      · exact unifProb_mono fun p ⟨_, _, _, hRi, hnG⟩ => ⟨hRi, hnG⟩
      · intro u₁ _ u₂ _ hne p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        exact hne (twoPassReach1_disjoint B M r_ext ell_s1 ell_sigv T le_rfl u₁ u₂ p h1 h2)
    exact hdisj_sum.trans (by linarith [hG_unlikely])
  linarith

/-- **Lemma 6 (`two-pass-transfer.tex:4-14`, `lemma:two-pass-transfer` / `lemma:Gv-magic`)**:
Exact paper statement of the Two-Pass Transfer Lemma for any event `E(x, v)` on modified
second-pass vertices `v ∈ S_{v', v₁, i}`. -/
theorem lemma_two_pass_transfer {T i : ℕ} (hi : i ≤ T) {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell_s1 ell_s2 ell_sigv r_len k : ℝ} {chCap cbCap : ℕ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hell_s1 : 4 ≤ ell_s1)
    (hell_ext : 16 * ell_s1 + 4 ≤ ell_ext)
    (hr_rext : 2 * r_len ≤ r_ext)
    (hr_ell : 3 * r_len ≤ 4 * ell_s1)
    (hk_ext : max (4 * ell_s1 + r_len + 2) (max (12 * r_len + 4) 16) ≤ k_ext)
    (hwidth : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * k_ext * ell_s1))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len)
    (v' : V)
    (hnonsig : l2Norm (condDistX (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v')) ≤
      (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹)
    (E : V → X → TwoPassVert V chCap cbCap → Prop)
    (hassum : ∀ v₁ : V,
      ∑ v ∈ (by classical exact
          (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter (fun v => v.v1Cur = v')),
        unifProb (fun p =>
          twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i hi v p ∧
            E v₁ p.1 v) ≤
      unifProb (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v') * (2 : ℝ) ^ (-k)) :
    ∑ v₁ : V, ∑ v ∈ (by classical exact
        (Finset.univ : Finset (TwoPassVert V chCap cbCap)).filter (fun v => v.v1Cur = v')),
      unifProb (fun p =>
        twoPassFullReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i hi v p ∧
          E v₁ p.1 v) ≤
      unifProb (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v') *
        ((2 : ℝ) ^ (-k + 12 * ell_s1 + 4) + (2 : ℝ) ^ (-ell_s1 + 2)) := by
  classical
  set S : Finset (TwoPassVert V chCap cbCap) := Finset.univ.filter (fun v => v.v1Cur = v')
  let F : V → X × (Fin T → A) → Prop := fun v₁ p =>
    ∃ v ∈ S,
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i hi v p ∧ E v₁ p.1 v
  have hF_pref : ∀ v₁ x a₁ a₂, (∀ t : Fin T, t.val < i → a₁ t = a₂ t) →
      (F v₁ (x, a₁) ↔ F v₁ (x, a₂)) := fun v₁ x a₁ a₂ h =>
    exists_congr fun v => and_congr_right fun _ => and_congr_left fun _ =>
      twoPassReach2_prefix B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i hi v x a₁ a₂ h
  have hF_imp : ∀ v₁ p, F v₁ p → twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v' p := by
    rintro v₁ p ⟨v, hv, hr2, _⟩
    have hv' : v.v1Cur = v' := (Finset.mem_filter.mp hv).2
    rw [← hv']
    exact twoPassReach2_implies_reach1 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i hi
      v p hr2
  have hF_bound : ∀ v₁ : V,
      unifProb (F v₁) ≤
        unifProb (twoPassReach1 B M r_ext ell_s1 ell_sigv i hi v') * (2 : ℝ) ^ (-k) := by
    intro v₁
    have heq : unifProb (F v₁) = ∑ v ∈ S,
        unifProb (fun p =>
          twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i hi v p ∧
            E v₁ p.1 v) :=
      unifProb_sum_disjoint S _ fun u₁ _ u₂ _ hne p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ =>
        hne (twoPassReach2_disjoint B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i hi
          u₁ u₂ p h1 h2)
    rw [heq]
    exact hassum v₁
  have htr := lemma_two_pass_transfer_prefix hi B M hM hell_s1 hell_ext hr_rext hr_ell hk_ext
    hwidth hT v' hnonsig F hF_pref hF_imp hF_bound
  refine (le_of_eq ?_).trans htr
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [← unifProb_sum_disjoint S]
  · refine unifProb_congr fun p => ?_
    simp only [twoPassFullReach2, F]
    constructor
    · rintro ⟨v, hv, ⟨hT1, hr2⟩, hE⟩; exact ⟨hT1, v, hv, hr2, hE⟩
    · rintro ⟨hT1, v, hv, hr2, hE⟩; exact ⟨v, hv, ⟨hT1, hr2⟩, hE⟩
  · intro u₁ _ u₂ _ hne p ⟨⟨⟨_, h1⟩, _⟩, ⟨⟨_, h2⟩, _⟩⟩
    exact hne (twoPassReach2_disjoint B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i hi
      u₁ u₂ p h1 h2)

/-! ### Exported API for `TwoPass` and Generic High-Probability Edge Overflow Bound -/

theorem twoPassFullReach2_iff {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k ≤ T) (v : TwoPassVert V chCap cbCap) (p : X × (Fin T → A)) :
    twoPassFullReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk v p ↔
      twoPassReach1 B M r_ext ell_s1 ell_sigv T le_rfl v₁ p ∧
        twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk v p := by
  rfl

theorem twoPassHigh2_iff {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k < T) (u : TwoPassVert V chCap cbCap) (a : A) :
    twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a ↔
      (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
        condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = a)
          (twoPassFullReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k
            (Nat.le_of_lt hk) u) := by
  rfl

theorem twoPassHigh2_unifProb_le {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k < T) (u : TwoPassVert V chCap cbCap) :
    unifProb (twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u) ≤
      (2 : ℝ) ^ (-(k_ext / 2)) :=
  fact_small_high_prob_set _ ⟨k, hk⟩ k_ext

theorem twoPassReach2_zero {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (h0 : 0 ≤ T) (v : TwoPassVert V chCap cbCap) (p : X × (Fin T → A)) :
    twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ 0 h0 v p ↔
      v = ⟨B.start, v₁, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩ := by
  rfl

theorem twoPassReach2_succ {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k + 1 ≤ T) (v : TwoPassVert V chCap cbCap) (p : X × (Fin T → A)) :
    twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ (k + 1) hk v p ↔
      let hk_le : k ≤ T := Nat.le_of_succ_le hk
      let R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv k hk_le
      let R2 := twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk_le
      let a := p.2 ⟨k, hk⟩
      let b := M a p.1
      ∃ u : TwoPassVert V chCap cbCap,
        let Pu1 := condDistX (R1 u.v1Cur)
        let Pu2 := condDistX (R2 u)
        let isHigh := twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a
        let isBad2 :=
          2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
            |innerX (fun x => signReal (M a x)) Pu2|
        let Δ := biasDelta (massOf (fun x => M a x = b) Pu2)
        let chNext := by classical exact if isHigh then u.ch.val + 1 else u.ch.val
        let cbNext := by classical exact if isHigh then u.cb.val + Δ else u.cb.val
        R2 u p ∧
        l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
        Pu1 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
        |innerX (fun x => signReal (M a x)) Pu1| <
          2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
        l2Norm Pu2 < (2 : ℝ) ^ ell_s2 * (Fintype.card X : ℝ)⁻¹ ∧
        Pu2 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
        ¬ (isBad2 ∧ ¬ isHigh) ∧
        chNext ≤ chCap ∧ cbNext ≤ cbCap ∧
        twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a b = v := by
  classical
  dsimp only
  simp only [twoPassReach2, twoPassStep2, twoPassHigh2]
  refine exists_congr fun u => ?_
  have hfull : twoPassFullReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k
      (Nat.le_of_succ_le hk) u =
      fun q => twoPassReach1 B M r_ext ell_s1 ell_sigv T le_rfl v₁ q ∧
        twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k
          (Nat.le_of_succ_le hk) u q := rfl
  simp only [hfull]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, hch, hcb, rfl⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, hch, hcb, ?_⟩
    simp [hch, hcb]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, hch, hcb, hv⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, hch, hcb, ?_⟩
    rw [← hv]
    simp [hch, hcb]

theorem twoPassStep2_v1Cur {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k < T) (u : TwoPassVert V chCap cbCap) (a : A) (b : ℤˣ) :
    (twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a b).v1Cur =
      B.step ⟨0, by omega⟩ ⟨k, hk⟩ u.v1Cur a b := by
  rfl

theorem twoPassStep2_counters_nonHigh {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k < T) (u : TwoPassVert V chCap cbCap) (a : A) (b : ℤˣ)
    (hnh : ¬ twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a) :
    (twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a b).ch.val =
      u.ch.val ∧
    (twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a b).cb.val =
      u.cb.val := by
  classical
  have hch_le : u.ch.val ≤ chCap := Nat.le_of_lt_succ u.ch.isLt
  have hcb_le : u.cb.val ≤ cbCap := Nat.le_of_lt_succ u.cb.isLt
  simp [twoPassStep2, hnh, hch_le, hcb_le]

theorem twoPassStep2_counters_high {T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell_s1 ell_s2 ell_sigv : ℝ) (chCap cbCap : ℕ)
    (v₁ : V) (k : ℕ) (hk : k < T) (u : TwoPassVert V chCap cbCap) (a : A) (b : ℤˣ)
    (hh : twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a)
    (hch : u.ch.val + 1 ≤ chCap)
    (hcb : u.cb.val + biasDelta (massOf (fun x => M a x = b) (condDistX
      (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k
        (Nat.le_of_lt hk) u))) ≤ cbCap) :
    (twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a b).ch.val =
      u.ch.val + 1 ∧
    (twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k hk u a b).cb.val =
      u.cb.val + biasDelta (massOf (fun x => M a x = b) (condDistX
        (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ k
          (Nat.le_of_lt hk) u))) := by
  classical
  simp [twoPassStep2, hh, hch, hcb]

/-- Generic adaptive high-probability edge overflow bound (`two-pass-analysis.tex:33-58`,
`multi-pass-analysis.tex:30-38`): for any prefix-measurable disjoint reachability family with a
step-1 high-edge counter `ch` and `Pr[a ∈ high k u] ≤ 2^(-k_ext / 2)`, the probability of
reaching a step where `ch u ≥ chCap` and traversing another high-probability edge is at most
`T^(chCap + 1) · 2^(-(k_ext / 2) * (chCap + 1))`. -/
theorem highProb_overflow_le {T : ℕ} {V₂ A X : Type*}
    [Finite V₂] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (reach : (k : ℕ) → k ≤ T → V₂ → X × (Fin T → A) → Prop)
    (ch : (k : ℕ) → k ≤ T → V₂ → ℕ)
    (high : (k : ℕ) → k < T → V₂ → A → Prop)
    {k_ext : ℝ} (chCap : ℕ)
    (hpref : ∀ k hk u x a₁ a₂, (∀ t : Fin T, t.val < k → a₁ t = a₂ t) →
      (reach k hk u (x, a₁) ↔ reach k hk u (x, a₂)))
    (hdisj : ∀ k hk u₁ u₂ p, reach k hk u₁ p → reach k hk u₂ p → u₁ = u₂)
    (hch0 : ∀ h0 u p, reach 0 h0 u p → ch 0 h0 u = 0)
    (hch_step : ∀ k (hk : k + 1 ≤ T) v p, reach (k + 1) hk v p →
      ∃ u : V₂, reach k (Nat.le_of_succ_le hk) u p ∧
        (ch (k + 1) hk v = ch k (Nat.le_of_succ_le hk) u ∨
         (high k hk u (p.2 ⟨k, hk⟩) ∧ ch (k + 1) hk v = ch k (Nat.le_of_succ_le hk) u + 1)))
    (hhigh : ∀ k hk u, unifProb (high k hk u) ≤ (2 : ℝ) ^ (-(k_ext / 2))) :
    unifProb (fun p : X × (Fin T → A) =>
      ∃ (k : ℕ) (hk : k < T) (u : V₂),
        reach k (Nat.le_of_lt hk) u p ∧ high k hk u (p.2 ⟨k, hk⟩) ∧
          chCap ≤ ch k (Nat.le_of_lt hk) u) ≤
      (T : ℝ) ^ (chCap + 1) * (2 : ℝ) ^ (-(k_ext / 2) * ((chCap + 1 : ℕ) : ℝ)) := by
  classical
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  let hitS : Finset (Fin T) → (k : ℕ) → k ≤ T → X × (Fin T → A) → Prop :=
    fun S k hk p =>
      ∀ (t : Fin T), t.val < k → t ∈ S →
        ∃ u : V₂, reach t.val (Nat.le_of_lt t.isLt) u p ∧ high t.val t.isLt u (p.2 t)
  have hhitS_pref : ∀ S k hk x a₁ a₂, (∀ t : Fin T, t.val < k → a₁ t = a₂ t) →
      (hitS S k hk (x, a₁) ↔ hitS S k hk (x, a₂)) := by
    intro S k hk x a₁ a₂ h
    refine forall_congr' fun t => imp_congr_right fun htk => imp_congr_right fun _ => ?_
    refine exists_congr fun u => ?_
    dsimp only
    rw [h t htk, hpref t.val (Nat.le_of_lt t.isLt) u x a₁ a₂ (fun s hs => h s (lt_trans hs htk))]
  have hhitS_prob : ∀ S (k : ℕ) (hk : k ≤ T),
      unifProb (hitS S k hk) ≤
        (2 : ℝ) ^ (-(k_ext / 2) * ((S.filter (fun t : Fin T => t.val < k)).card : ℝ)) := by
    intro S k
    induction k with
    | zero =>
      intro _
      have hfilt : (S.filter (fun t : Fin T => t.val < 0)).card = 0 := by simp
      rw [hfilt]
      simp only [Nat.cast_zero, mul_zero, Real.rpow_zero]
      exact unifProb_le_one _
    | succ k ih =>
      intro hk
      let idx : Fin T := ⟨k, hk⟩
      by_cases hmem : idx ∈ S
      · have hfilt_card : (S.filter (fun t : Fin T => t.val < k + 1)).card =
            (S.filter (fun t : Fin T => t.val < k)).card + 1 := by
          have heq : S.filter (fun t : Fin T => t.val < k + 1) =
              insert idx (S.filter (fun t : Fin T => t.val < k)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨htS, hlt⟩
              by_cases htk : t.val = k
              · exact Or.inl (Fin.ext htk)
              · exact Or.inr ⟨htS, by omega⟩
            · rintro (rfl | ⟨htS, hlt⟩)
              · exact ⟨hmem, Nat.lt_succ_self k⟩
              · exact ⟨htS, Nat.lt_succ_of_lt hlt⟩
          rw [heq, Finset.card_insert_of_notMem]
          simp [idx]
        have hpart : unifProb (hitS S (k + 1) hk) =
            ∑ u : V₂, unifProb (fun p : X × (Fin T → A) =>
              hitS S k (Nat.le_of_succ_le hk) p ∧
                reach k (Nat.le_of_succ_le hk) u p ∧ high k hk u (p.2 idx)) := by
          rw [← unifProb_sum_disjoint Finset.univ]
          · refine unifProb_congr fun p => ?_
            constructor
            · intro h
              rcases h idx (Nat.lt_succ_self k) hmem with ⟨u, hru, hhu⟩
              exact ⟨u, Finset.mem_univ _,
                fun t htk htS => h t (Nat.lt_succ_of_lt htk) htS, hru, hhu⟩
            · rintro ⟨u, _, hprev, hru, hhu⟩ t hlt htS
              by_cases htk : t.val < k
              · exact hprev t htk htS
              · have heq : t = idx := Fin.ext (show t.val = k by omega)
                subst heq
                exact ⟨u, hru, hhu⟩
          · intro u₁ _ u₂ _ hne p ⟨⟨_, h1, _⟩, ⟨_, h2, _⟩⟩
            exact hne (hdisj k (Nat.le_of_succ_le hk) u₁ u₂ p h1 h2)
        have hper_u : ∀ u : V₂,
            unifProb (fun p : X × (Fin T → A) =>
              hitS S k (Nat.le_of_succ_le hk) p ∧
                reach k (Nat.le_of_succ_le hk) u p ∧ high k hk u (p.2 idx)) =
            unifProb (fun p : X × (Fin T → A) =>
              hitS S k (Nat.le_of_succ_le hk) p ∧ reach k (Nat.le_of_succ_le hk) u p) *
              unifProb (high k hk u) := by
          intro u
          have hsum_a : unifProb (fun p : X × (Fin T → A) =>
                hitS S k (Nat.le_of_succ_le hk) p ∧
                  reach k (Nat.le_of_succ_le hk) u p ∧ high k hk u (p.2 idx)) =
              ∑ a ∈ Finset.univ.filter (high k hk u),
                unifProb (fun p : X × (Fin T → A) =>
                  (hitS S k (Nat.le_of_succ_le hk) p ∧ reach k (Nat.le_of_succ_le hk) u p) ∧
                    p.2 idx = a) := by
            rw [← unifProb_sum_disjoint]
            · refine unifProb_congr fun p => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2, h3⟩; exact ⟨p.2 idx, h3, ⟨h1, h2⟩, rfl⟩
              · rintro ⟨a, ha, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2, ha⟩
            · intro a₁ _ a₂ _ hne p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
              exact hne (h1.symm.trans h2)
          rw [hsum_a]
          have hpref_u : ∀ x a₁ a₂, (∀ t : Fin T, t.val < idx.val → a₁ t = a₂ t) →
              ((hitS S k (Nat.le_of_succ_le hk) (x, a₁) ∧
                  reach k (Nat.le_of_succ_le hk) u (x, a₁)) ↔
               (hitS S k (Nat.le_of_succ_le hk) (x, a₂) ∧
                  reach k (Nat.le_of_succ_le hk) u (x, a₂))) := fun x a₁ a₂ h => by
            rw [hhitS_pref S k (Nat.le_of_succ_le hk) x a₁ a₂ h,
              hpref k (Nat.le_of_succ_le hk) u x a₁ a₂ h]
          have hcoord : ∀ a : A,
              unifProb (fun p : X × (Fin T → A) =>
                (hitS S k (Nat.le_of_succ_le hk) p ∧ reach k (Nat.le_of_succ_le hk) u p) ∧
                  p.2 idx = a) =
              (Fintype.card A : ℝ)⁻¹ *
                unifProb (fun p : X × (Fin T → A) =>
                  hitS S k (Nat.le_of_succ_le hk) p ∧ reach k (Nat.le_of_succ_le hk) u p) := by
            intro a
            have h := unifProb_prefix_and_coord idx
              (fun p => hitS S k (Nat.le_of_succ_le hk) p ∧ reach k (Nat.le_of_succ_le hk) u p)
              hpref_u (fun _ => True) a
            simpa using h
          simp_rw [hcoord, Finset.sum_const, nsmul_eq_mul, unifProb_eq_card_div, div_eq_mul_inv]
          ring
        have hsum_reach : (∑ u : V₂, unifProb (fun p : X × (Fin T → A) =>
              hitS S k (Nat.le_of_succ_le hk) p ∧ reach k (Nat.le_of_succ_le hk) u p)) ≤
            unifProb (hitS S k (Nat.le_of_succ_le hk)) := by
          rw [← unifProb_sum_disjoint Finset.univ]
          · exact unifProb_mono fun _ ⟨_, _, h1, _⟩ => h1
          · intro u₁ _ u₂ _ hne p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
            exact hne (hdisj k (Nat.le_of_succ_le hk) u₁ u₂ p h1 h2)
        calc unifProb (hitS S (k + 1) hk)
            = ∑ u : V₂, unifProb (fun p => hitS S k (Nat.le_of_succ_le hk) p ∧
                reach k (Nat.le_of_succ_le hk) u p) * unifProb (high k hk u) := by
              rw [hpart]; exact Finset.sum_congr rfl fun u _ => hper_u u
          _ ≤ ∑ u : V₂, unifProb (fun p => hitS S k (Nat.le_of_succ_le hk) p ∧
                reach k (Nat.le_of_succ_le hk) u p) * (2 : ℝ) ^ (-(k_ext / 2)) :=
              Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_left (hhigh k hk u) (unifProb_nonneg _)
          _ = (∑ u : V₂, unifProb (fun p => hitS S k (Nat.le_of_succ_le hk) p ∧
                reach k (Nat.le_of_succ_le hk) u p)) * (2 : ℝ) ^ (-(k_ext / 2)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ unifProb (hitS S k (Nat.le_of_succ_le hk)) * (2 : ℝ) ^ (-(k_ext / 2)) :=
              mul_le_mul_of_nonneg_right hsum_reach (Real.rpow_nonneg (by norm_num) _)
          _ ≤ (2 : ℝ) ^ (-(k_ext / 2) * ((S.filter (fun t : Fin T => t.val < k)).card : ℝ)) *
                (2 : ℝ) ^ (-(k_ext / 2)) :=
              mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk))
                (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (-(k_ext / 2) *
                ((S.filter (fun t : Fin T => t.val < k + 1)).card : ℝ)) := by
              rw [hfilt_card, ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      · have hfilt_eq : S.filter (fun t : Fin T => t.val < k + 1) =
            S.filter (fun t : Fin T => t.val < k) := by
          ext t
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨htS, hlt⟩
            refine ⟨htS, ?_⟩
            by_contra hge
            have heq : t = idx := Fin.ext (show t.val = k by omega)
            exact hmem (heq ▸ htS)
          · rintro ⟨htS, hlt⟩; exact ⟨htS, Nat.lt_succ_of_lt hlt⟩
        rw [hfilt_eq]
        refine (unifProb_mono fun p h t htk htS => h t (Nat.lt_succ_of_lt htk) htS).trans
          (ih (Nat.le_of_succ_le hk))
  -- Witness `S ⊆ {t | t.val < k}` of size `ch k hk u` whenever `reach k hk u p`.
  have hwitness : ∀ (k : ℕ) (hk : k ≤ T) (u : V₂) (p : X × (Fin T → A)),
      reach k hk u p →
      ∃ S : Finset (Fin T), (∀ t ∈ S, t.val < k) ∧ S.card = ch k hk u ∧ hitS S k hk p := by
    intro k
    induction k with
    | zero =>
      intro hk u p hr
      exact ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), (hch0 hk u p hr).symm,
        fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk v p hr
      rcases hch_step k hk v p hr with ⟨u, hru, hsame | ⟨hh, hinc⟩⟩
      · rcases ih (Nat.le_of_succ_le hk) u p hru with ⟨S, hSlt, hScard, hShit⟩
        refine ⟨S, fun t ht => Nat.lt_succ_of_lt (hSlt t ht), hScard.trans hsame.symm, ?_⟩
        intro t _ htS
        exact hShit t (hSlt t htS) htS
      · rcases ih (Nat.le_of_succ_le hk) u p hru with ⟨S, hSlt, hScard, hShit⟩
        set idx : Fin T := ⟨k, hk⟩
        have hnot : idx ∉ S := fun h => Nat.lt_irrefl k (hSlt idx h)
        refine ⟨insert idx S, ?_, ?_, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | htS
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt (hSlt t htS)
        · rw [Finset.card_insert_of_notMem hnot, hScard, hinc]
        · intro t _ htS
          rcases Finset.mem_insert.mp htS with rfl | htS
          · exact ⟨u, hru, hh⟩
          · exact hShit t (hSlt t htS) htS
  -- Any overflow trajectory yields a subset `S` of size `chCap + 1` with `hitS S T le_rfl p`.
  have hcov : ∀ p : X × (Fin T → A),
      (∃ (k : ℕ) (hk : k < T) (u : V₂),
        reach k (Nat.le_of_lt hk) u p ∧ high k hk u (p.2 ⟨k, hk⟩) ∧
          chCap ≤ ch k (Nat.le_of_lt hk) u) →
      ∃ S ∈ (Finset.univ : Finset (Fin T)).powersetCard (chCap + 1), hitS S T le_rfl p := by
    rintro p ⟨k, hk, u, hru, hhu, hge⟩
    rcases hwitness k (Nat.le_of_lt hk) u p hru with ⟨S₀, hS₀lt, hS₀card, hS₀hit⟩
    have hle : chCap ≤ S₀.card := by omega
    rcases Finset.exists_subset_card_eq hle with ⟨S₁, hS₁sub, hS₁card⟩
    set idx : Fin T := ⟨k, hk⟩
    have hnot : idx ∉ S₁ := fun h => Nat.lt_irrefl k (hS₀lt idx (hS₁sub h))
    refine ⟨insert idx S₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, hS₁card]
    · intro t _ ht
      rcases Finset.mem_insert.mp ht with rfl | ht₁
      · exact ⟨u, hru, hhu⟩
      · exact hS₀hit t (hS₀lt t (hS₁sub ht₁)) (hS₁sub ht₁)
  have hchoose_le : (Nat.choose T (chCap + 1) : ℝ) ≤ (T : ℝ) ^ (chCap + 1) := by
    have hnat : Nat.choose T (chCap + 1) ≤ T ^ (chCap + 1) := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow T (chCap + 1))
    exact_mod_cast hnat
  calc unifProb (fun p : X × (Fin T → A) =>
          ∃ (k : ℕ) (hk : k < T) (u : V₂),
            reach k (Nat.le_of_lt hk) u p ∧ high k hk u (p.2 ⟨k, hk⟩) ∧
              chCap ≤ ch k (Nat.le_of_lt hk) u)
      ≤ unifProb (fun p => ∃ S ∈ (Finset.univ : Finset (Fin T)).powersetCard (chCap + 1),
          hitS S T le_rfl p) := unifProb_mono hcov
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin T)).powersetCard (chCap + 1),
          unifProb (hitS S T le_rfl) := unifProb_exists_le _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin T)).powersetCard (chCap + 1),
          (2 : ℝ) ^ (-(k_ext / 2) * ((chCap + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hScard : (S.filter (fun t : Fin T => t.val < T)).card = chCap + 1 := by
          have hall : S.filter (fun t : Fin T => t.val < T) = S :=
            Finset.filter_true_of_mem fun t _ => t.isLt
          rw [hall]
          exact (Finset.mem_powersetCard.mp hS).2
        simpa only [hScard] using hhitS_prob S T le_rfl
    _ = (Nat.choose T (chCap + 1) : ℝ) * (2 : ℝ) ^ (-(k_ext / 2) * ((chCap + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ (T : ℝ) ^ (chCap + 1) * (2 : ℝ) ^ (-(k_ext / 2) * ((chCap + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hchoose_le (Real.rpow_nonneg (by norm_num) _)

end

end Papers.arxiv_2310_08070
