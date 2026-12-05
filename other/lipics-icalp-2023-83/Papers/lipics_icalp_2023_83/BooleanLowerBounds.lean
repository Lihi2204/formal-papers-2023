module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer and Michael Whitmeyer,
   "Searching for Regularity in Bounded Functions", lipics-icalp-2023-83, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.83. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2023_83.Defs
public import Papers.lipics_icalp_2023_83.SubspaceFourier
public import Papers.lipics_icalp_2023_83.LowerBounds
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-explicit Boolean Lower Bounds

This module formalizes Section 5.2.1 and Appendix C of Iyer and Whitmeyer (*Searching for
Regularity in Bounded Functions*, LIPIcs ICALP 2023):

- **Proposition 28** (`prop28_bounded_to_boolean`): for `1 ≤ n`, `τ > 0`, and `f : 𝔽₂ⁿ → [-1, 1]`,
  there exists `g : 𝔽₂ⁿ → Bool` such that `|subspaceFourierCoeff f V α γ - subspaceFourierCoeff
  (signVal ∘ g) V α γ| ≤ τ` on every affine subspace `U` with `|U| ≥ 4 n² / τ²`.
- **Lemma 29** (`lemma29_boolean_lower`): for `d ≥ 3` and `0 < δ < (2 C(n, d))⁻¹`, there exists a
  Boolean function `g : 𝔽₂ⁿ → Bool` with
  `r(signVal ∘ g, δ) ≥ n - max(2 d n^{1 / (d - 1)}, log₂(16 n² / δ²))`.
- **Corollary 30** (`cor30_boolean_explicit_deg`): for `n ≥ 4`, `3 ≤ d ≤ log₂ n / (log₂(log₂ n)
  + 1)`, and `δ = (2 n^d)⁻¹`, there exists `g : 𝔽₂ⁿ → Bool` with
  `r(signVal ∘ g, δ) ≥ n - 2 d n^{1 / (d - 1)}`.
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators

section BooleanNonExplicit

open scoped ENNReal

private theorem prod_eq_mul_compl {n : ℕ} (S : Finset (BitString n))
    (g : BitString n → ℝ≥0∞) :
    (∏ x : BitString n, g x) = (∏ y : ↥S, g y.1) * ∏ z : ↥Sᶜ, g z.1 := by
  classical
  have h1 := (Finset.prod_mul_prod_compl S g).symm
  rw [h1]
  congr 1
  · exact (Finset.prod_coe_sort S g).symm
  · exact (Finset.prod_coe_sort Sᶜ g).symm

private theorem two_pow_add_one_sq_mul_exp_lt_one {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ ((n + 1) ^ 2) * Real.exp (-2 * (n : ℝ) ^ 2) < 1 := by
  have hexp_ge : (5 / 2 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    have hsum : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hpow4 : (4 * (n + 1) ^ 2 : ℕ) ≤ 9 * n ^ 2 := by
    nlinarith [show 2 ≤ n from hn]
  have hlt98 : ((2 : ℝ) ^ 9) < (5 / 2 : ℝ) ^ 8 := by norm_num
  have hpow4_lt : ((2 : ℝ) ^ ((n + 1) ^ 2)) ^ 4 < (Real.exp (2 * (n : ℝ) ^ 2)) ^ 4 := by
    calc
      ((2 : ℝ) ^ ((n + 1) ^ 2)) ^ 4 = (2 : ℝ) ^ (4 * (n + 1) ^ 2) := by
          rw [← pow_mul, mul_comm]
      _ ≤ (2 : ℝ) ^ (9 * n ^ 2) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hpow4
      _ = ((2 : ℝ) ^ 9) ^ (n ^ 2) := by rw [pow_mul]
      _ < ((5 / 2 : ℝ) ^ 8) ^ (n ^ 2) :=
          pow_lt_pow_left₀ hlt98 (by positivity) (by nlinarith)
      _ = ((5 / 2 : ℝ) ^ (2 * n ^ 2)) ^ 4 := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ ((Real.exp 1) ^ (2 * n ^ 2)) ^ 4 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          exact pow_le_pow_left₀ (by positivity) hexp_ge.le _
      _ = (Real.exp (2 * (n : ℝ) ^ 2)) ^ 4 := by
          congr 1
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have hlt : (2 : ℝ) ^ ((n + 1) ^ 2) < Real.exp (2 * (n : ℝ) ^ 2) :=
    (pow_lt_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp hpow4_lt
  rw [show (-2 * (n : ℝ) ^ 2) = -(2 * (n : ℝ) ^ 2) by ring, Real.exp_neg,
    mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
  simpa [mul_comm] using hlt

private theorem card_affineSubspace_finset {n : ℕ} (U : AffineSubspace Bool (BitString n))
    (hUne : (U : Set (BitString n)).Nonempty) :
    #(@Finset.filter (BitString n) (· ∈ U) (fun x => Classical.propDecidable (x ∈ U))
        Finset.univ) = 2 ^ finrank Bool U.direction := by
  classical
  obtain ⟨α, hα⟩ := hUne
  have hUeq : AffineSubspace.mk' α U.direction = U := AffineSubspace.mk'_eq hα
  rw [← card_submoduleFinset U.direction]
  conv_lhs => rw [← hUeq]
  refine Finset.card_bij (fun y _ => y + α) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy
    rw [mem_submoduleFinset]
    simpa [AffineSubspace.mem_mk', vsub_eq_sub, show ∀ a b : BitString n, a - b = a + b from
      fun a b => funext fun i => by cases a i <;> cases b i <;> rfl,
      add_assoc, BitString.add_self] using hy.2
  · intro y₁ _ y₂ _ h
    simpa [add_assoc] using congrArg (· + α) h
  · intro x hx
    rw [mem_submoduleFinset] at hx
    refine ⟨x + α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [AffineSubspace.mem_mk', vsub_eq_sub]
      have : (x + α) - α = x := funext fun i => by
        rw [Pi.sub_apply, Pi.add_apply]
        cases x i <;> cases α i <;> rfl
      rwa [this]
    · simp [add_assoc, BitString.add_self]

private theorem toOuterMeasure_map_eq {α β : Type*} [Finite α] [Finite β]
    (q : PMF α) (f : α → β) (T : Set β) :
    (q.map f).toOuterMeasure T = q.toOuterMeasure (f ⁻¹' T) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [PMF.toOuterMeasure_apply_fintype, Set.indicator_apply, PMF.map_apply,
    tsum_fintype, Set.mem_preimage]
  calc
    ∑ b : β, (if b ∈ T then ∑ a : α, (if b = f a then q a else 0) else 0)
      = ∑ b : β, ∑ a : α, (if b ∈ T then (if b = f a then q a else 0) else 0) :=
        Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    _ = ∑ a : α, ∑ b : β, (if b ∈ T then (if b = f a then q a else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ a : α, if f a ∈ T then q a else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (f a)]
        · simp
        · intro b _ hne
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ (f a)) hnot

/-- **Proposition 28 ([12], Claim 1.2)**: For `1 ≤ n`, `τ > 0`, and `f : 𝔽₂ⁿ → [-1, 1]`, there
exists `g : 𝔽₂ⁿ → Bool` such that for every nonempty affine subspace `U` with `|U| ≥ 4 n² / τ²`
and any `γ : 𝔽₂ⁿ`, `|subspaceFourierCoeff f U.direction α γ - subspaceFourierCoeff
(signVal ∘ g) U.direction α γ| ≤ τ`. -/
theorem prop28_bounded_to_boolean {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (f : BitString n → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ g : BitString n → Bool,
      ∀ U : AffineSubspace Bool (BitString n), ∀ α ∈ U,
        4 * (n : ℝ) ^ 2 / τ ^ 2 ≤ (2 : ℝ) ^ finrank Bool U.direction →
        ∀ γ : BitString n,
          |subspaceFourierCoeff f U.direction α γ -
            subspaceFourierCoeff (fun x => signVal (g x)) U.direction α γ| ≤ τ := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨fun x => decide (f x < 0), fun U α _ hU γ => ?_⟩
    have hdim_le : finrank Bool U.direction ≤ 1 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U.direction
    have hpow_le : (2 : ℝ) ^ finrank Bool U.direction ≤ 2 := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hdim_le
    have hτ1 : 1 ≤ τ := by
      have hU' : 4 * (1 : ℝ) ^ 2 / τ ^ 2 ≤ (2 : ℝ) ^ finrank Bool U.direction := by
        simpa using hU
      have hsq : 4 * (1 : ℝ) ^ 2 / τ ^ 2 ≤ 2 := hU'.trans hpow_le
      have h4 : (2 : ℝ) ≤ τ ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hτ)] at hsq
        linarith
      nlinarith
    have hdiff_le : ∀ x : BitString 1, |f x - signVal (decide (f x < 0))| ≤ 1 := fun x => by
      have hle := abs_le.mp (hf x)
      by_cases hx : f x < 0
      · simp only [hx, decide_true, signVal_true, sub_neg_eq_add]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hx0 : 0 ≤ f x := le_of_not_gt hx
        simp only [hx, decide_false, signVal_false]
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hcoeff :
        |subspaceFourierCoeff f U.direction α γ -
          subspaceFourierCoeff (fun x => signVal (decide (f x < 0))) U.direction α γ| ≤ 1 := by
      simp only [subspaceFourierCoeff_eq_expect]
      have hsub :
          (submoduleFinset U.direction).expect (fun x => f (x + α) * vecChi γ x) -
            (submoduleFinset U.direction).expect
              (fun x => signVal (decide (f (x + α) < 0)) * vecChi γ x) =
            (submoduleFinset U.direction).expect
              (fun x => (f (x + α) - signVal (decide (f (x + α) < 0))) * vecChi γ x) := by
        rw [← Finset.expect_sub_distrib]
        refine Finset.expect_congr rfl fun x _ => by ring
      have hcard_nn : |(#(submoduleFinset U.direction) : ℝ)| = #(submoduleFinset U.direction) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [hsub, Finset.expect_eq_sum_div_card, abs_div, hcard_nn]
      have hcard_pos : (0 : ℝ) < #(submoduleFinset U.direction) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (submoduleFinset_nonempty U.direction))
      rw [div_le_one hcard_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle_sum : ∑ x ∈ submoduleFinset U.direction,
          |(f (x + α) - signVal (decide (f (x + α) < 0))) * vecChi γ x| ≤
          ∑ _x ∈ submoduleFinset U.direction, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_vecChi, mul_one]
        exact hdiff_le _
      simpa using hle_sum
    exact hcoeff.trans hτ1
  · let p : BitString n → PMF Bool := fun x =>
      PMF.ofFintype (fun b : Bool =>
        if b then ENNReal.ofReal ((1 - f x) / 2) else ENNReal.ofReal ((1 + f x) / 2)) (by
        have hle := abs_le.mp (hf x)
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          show (1 - f x) / 2 + (1 + f x) / 2 = 1 by ring]
        simp)
    have hp_mean : ∀ x, ∑ b : Bool, (p x b).toReal * signVal b = f x := fun x => by
      have hle := abs_le.mp (hf x)
      rw [Fintype.sum_bool]
      simp only [p, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false,
        signVal_true, signVal_false]
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    let Q : PMF (BitString n → Bool) := Cslib.Probability.PMF.pi p
    let tasks := (Finset.univ : Finset ((Fin n → BitString n) × BitString n × BitString n)).filter
      fun t => 4 * (n : ℝ) ^ 2 / τ ^ 2 ≤
        (2 : ℝ) ^ finrank Bool (Submodule.span Bool (Set.range t.1))
    let badEvent : ((Fin n → BitString n) × BitString n × BitString n) →
        Set (BitString n → Bool) := fun t =>
      {g | τ < |subspaceFourierCoeff f (Submodule.span Bool (Set.range t.1)) t.2.1 t.2.2 -
        subspaceFourierCoeff (fun x => signVal (g x))
          (Submodule.span Bool (Set.range t.1)) t.2.1 t.2.2|}
    have htask_prob : ∀ t ∈ tasks,
        (Q.toOuterMeasure (badEvent t)).toReal ≤ 2 * Real.exp (-2 * (n : ℝ) ^ 2) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      let V := Submodule.span Bool (Set.range t.1)
      let α := t.2.1
      let γ := t.2.2
      let U := AffineSubspace.mk' α V
      let S : Finset (BitString n) := Finset.univ.filter (· ∈ U)
      have hU_ne : (U : Set (BitString n)).Nonempty := AffineSubspace.mk'_nonempty α V
      have hS_card : (#S : ℝ) = (2 : ℝ) ^ finrank Bool V := by
        have h := card_affineSubspace_finset U hU_ne
        rw [AffineSubspace.direction_mk'] at h
        exact_mod_cast h
      have hS_pos : (0 : ℝ) < #S := by rw [hS_card]; positivity
      let res : (BitString n → Bool) → (↥S → Bool) := fun g y => g y.1
      have hmap : Q.map res = Cslib.Probability.PMF.pi (fun y : ↥S => p y.1) := by
        ext h
        rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
        let e : (BitString n → Bool) ≃ (↥S → Bool) × (↥Sᶜ → Bool) :=
          { toFun := fun g => (fun y => g y.1, fun z => g z.1)
            invFun := fun hk x =>
              if hx : x ∈ S then hk.1 ⟨x, hx⟩ else hk.2 ⟨x, Finset.mem_compl.mpr hx⟩
            left_inv := fun g => funext fun x => by
              by_cases hx : x ∈ S <;> simp [hx]
            right_inv := fun ⟨h1, h2⟩ => Prod.ext
              (funext fun y => by simp [y.2])
              (funext fun z => by
                have hz : z.1 ∉ S := Finset.mem_compl.mp z.2
                simp [hz]) }
        rw [Fintype.sum_equiv e _ (fun hk =>
          if hk.1 = h then
            (∏ y : ↥S, p y.1 (hk.1 y)) * (∏ z : ↥Sᶜ, p z.1 (hk.2 z))
          else 0)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
          · simp only [ite_true, ← Finset.mul_sum]
            have hsum_compl : ∑ h2 : ↥Sᶜ → Bool, ∏ z : ↥Sᶜ, p z.1 (h2 z) = 1 := by
              rw [← Fintype.prod_sum (fun z : ↥Sᶜ => fun b => p z.1 b)]
              refine Finset.prod_eq_one fun z _ => ?_
              simpa [tsum_fintype] using (p z.1).tsum_coe
            rw [hsum_compl, mul_one]
          · intro h1 _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ h) hnot
        · intro g
          dsimp only [Q, res, e]
          rw [Cslib.Probability.PMF.pi_apply]
          simp only [Equiv.coe_fn_mk]
          by_cases hres : (fun y : ↥S => g y.1) = h
          · simp only [hres, ite_true]
            exact prod_eq_mul_compl S (fun x => p x (g x))
          · have hres' : h ≠ (fun y : ↥S => g y.1) := fun heq => hres heq.symm
            simp only [hres, hres', ite_false]
      let score : ↥S → Bool → ℝ := fun y b => signVal b * vecChi γ y.1 + 1
      have hscore_bd : ∀ y b, b ∈ (p y.1).support → score y b ∈ Set.Icc 0 2 := fun y b _ => by
        dsimp only [score]
        have h1 : |signVal b * vecChi γ y.1| = 1 := by
          rw [abs_mul, abs_signVal, abs_vecChi, mul_one]
        have := abs_le.mp h1.le
        exact ⟨by linarith, by linarith⟩
      have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
        (fun y : ↥S => p y.1) score (bound := 2) (ε := (#S : ℝ) * τ) (by norm_num)
        hscore_bd (by positivity)
      rw [← hmap] at hhoeff
      have hmean_sum :
          ∑ y : ↥S, ∑ b : Bool, (p y.1 b).toReal * score y b =
            ∑ y : ↥S, (f y.1 * vecChi γ y.1 + 1) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hlin : (fun b => (p y.1 b).toReal * score y b) =
            fun b => (p y.1 b).toReal * signVal b * vecChi γ y.1 + (p y.1 b).toReal :=
          funext fun b => by dsimp only [score]; ring
        rw [Finset.sum_congr rfl fun b _ => congrFun hlin b, Finset.sum_add_distrib,
          ← Finset.sum_mul, hp_mean y.1]
        have hsum1 : ∑ b : Bool, (p y.1 b).toReal = 1 := by
          have hle := abs_le.mp (hf y.1)
          rw [Fintype.sum_bool]
          simp only [p, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false]
          rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
          ring
        rw [hsum1]
      have hevent_sub : badEvent t ⊆ res ⁻¹' {h | (#S : ℝ) * τ ≤
          |(∑ y : ↥S, score y (h y)) - ∑ y : ↥S, ∑ b : Bool, (p y.1 b).toReal * score y b|} := by
        intro g hg
        rw [Set.mem_preimage, Set.mem_ofPred_eq, hmean_sum]
        have hdiff_eq :
            |(∑ y : ↥S, score y (res g y)) - ∑ y : ↥S, (f y.1 * vecChi γ y.1 + 1)| =
              (#S : ℝ) * |subspaceFourierCoeff f V α γ -
                subspaceFourierCoeff (fun x => signVal (g x)) V α γ| := by
          have hs_diff :
              (∑ y : ↥S, score y (res g y)) - ∑ y : ↥S, (f y.1 * vecChi γ y.1 + 1) =
                -(∑ y ∈ S, (f y - signVal (g y)) * vecChi γ y) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort S, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [score, res]
            ring
          have hsub_diff :
              subspaceFourierCoeff f V α γ -
                subspaceFourierCoeff (fun x => signVal (g x)) V α γ =
                vecChi γ α * ((#S : ℝ)⁻¹ * ∑ y ∈ S, (f y - signVal (g y)) * vecChi γ y) := by
            have hbij :
                ∑ x ∈ submoduleFinset V, (f (x + α) - signVal (g (x + α))) * vecChi γ x =
                  vecChi γ α * ∑ y ∈ S, (f y - signVal (g y)) * vecChi γ y := by
              rw [Finset.mul_sum]
              have hneg : ∀ u : BitString n, -u = u :=
                fun u => neg_eq_iff_add_eq_zero.mpr (BitString.add_self u)
              refine Finset.sum_bij (fun x _ => x + α) ?_ ?_ ?_ ?_
              · intro x hx
                rw [mem_submoduleFinset] at hx
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_neg, hneg]
                simpa [add_assoc, BitString.add_self] using hx
              · intro x _ y _ hxy
                simpa [add_assoc, BitString.add_self] using congrArg (· + α) hxy
              · intro y hy
                rw [Finset.mem_filter, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_neg,
                  hneg] at hy
                refine ⟨y + α, mem_submoduleFinset.mpr hy.2, ?_⟩
                simp [add_assoc, BitString.add_self]
              · intro x _
                rw [vecChi_add_right, vecChi_eq_signVal γ α]
                cases γ ⬝ᵥ α <;> simp [signVal]
            have hcard_eq : (#(submoduleFinset V) : ℝ) = #S := by
              rw [card_submoduleFinset]
              push_cast
              exact hS_card.symm
            rw [subspaceFourierCoeff_eq_expect, subspaceFourierCoeff_eq_expect,
              Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, div_eq_inv_mul,
              div_eq_inv_mul, ← mul_sub, ← Finset.sum_sub_distrib, hcard_eq]
            have hsub_sum :
                (∑ x ∈ submoduleFinset V,
                  (f (x + α) * vecChi γ x - signVal (g (x + α)) * vecChi γ x)) =
                  ∑ x ∈ submoduleFinset V, (f (x + α) - signVal (g (x + α))) * vecChi γ x :=
              Finset.sum_congr rfl fun x _ => by ring
            rw [hsub_sum, hbij]
            ring
          rw [hs_diff, abs_neg, hsub_diff, abs_mul, abs_vecChi, one_mul, abs_mul, abs_inv,
            abs_of_nonneg hS_pos.le, ← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul]
        rw [hdiff_eq]
        exact (mul_le_mul_iff_right₀ hS_pos).mpr (le_of_lt hg)
      have hprob_le : (Q.toOuterMeasure (badEvent t)).toReal ≤
          ((Q.map res).toOuterMeasure {h | (#S : ℝ) * τ ≤
            |(∑ y : ↥S, score y (h y)) -
              ∑ y : ↥S, ∑ b : Bool, (p y.1 b).toReal * score y b|}).toReal := by
        refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
        rw [toOuterMeasure_map_eq Q res]
        exact MeasureTheory.measure_mono hevent_sub
      have hexp_le :
          Real.exp (-2 * ((#S : ℝ) * τ) ^ 2 / (Fintype.card ↥S * (2 : ℝ) ^ 2)) ≤
            Real.exp (-2 * (n : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        rw [Fintype.card_coe]
        have hsimpl : -2 * ((#S : ℝ) * τ) ^ 2 / ((#S : ℝ) * (2 : ℝ) ^ 2) =
            -(#S : ℝ) * τ ^ 2 / 2 := by
          field_simp
        rw [hsimpl]
        have hbd : 4 * (n : ℝ) ^ 2 / τ ^ 2 ≤ (#S : ℝ) := by
          rw [hS_card]; exact ht.2
        have hbd2 : 4 * (n : ℝ) ^ 2 ≤ (#S : ℝ) * τ ^ 2 := by
          rwa [div_le_iff₀ (sq_pos_of_pos hτ)] at hbd
        linarith
      exact hprob_le.trans (hhoeff.trans (by
        refine mul_le_mul_of_nonneg_left hexp_le (by norm_num)))
    have hUnion_lt : (Q.toOuterMeasure (⋃ t ∈ tasks, badEvent t)).toReal < 1 := by
      have hle_sum : Q.toOuterMeasure (⋃ t ∈ tasks, badEvent t) ≤
          ∑ t ∈ tasks, Q.toOuterMeasure (badEvent t) :=
        MeasureTheory.measure_biUnion_finset_le tasks badEvent
      have hreal_sum : (Q.toOuterMeasure (⋃ t ∈ tasks, badEvent t)).toReal ≤
          ∑ t ∈ tasks, (Q.toOuterMeasure (badEvent t)).toReal := by
        have htop : ∑ t ∈ tasks, Q.toOuterMeasure (badEvent t) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun t _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
        exact (ENNReal.toReal_mono htop hle_sum).trans_eq
          (ENNReal.toReal_sum fun t _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      have hcards : (#tasks : ℝ) ≤ (2 : ℝ) ^ (n ^ 2 + 2 * n) := by
        have hsub : #tasks ≤ 2 ^ (n ^ 2 + 2 * n) := by
          refine (Finset.card_filter_le _ _).trans_eq ?_
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, ← pow_add,
            ← pow_add]
          congr 1
          ring
        exact_mod_cast hsub
      have hbound : (Q.toOuterMeasure (⋃ t ∈ tasks, badEvent t)).toReal ≤
          (2 : ℝ) ^ ((n + 1) ^ 2) * Real.exp (-2 * (n : ℝ) ^ 2) := by
        calc
          (Q.toOuterMeasure (⋃ t ∈ tasks, badEvent t)).toReal
            ≤ ∑ t ∈ tasks, (Q.toOuterMeasure (badEvent t)).toReal := hreal_sum
          _ ≤ ∑ _t ∈ tasks, 2 * Real.exp (-2 * (n : ℝ) ^ 2) := Finset.sum_le_sum htask_prob
          _ = (#tasks : ℝ) * (2 * Real.exp (-2 * (n : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (n ^ 2 + 2 * n) * (2 * Real.exp (-2 * (n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hcards (by positivity)
          _ = (2 : ℝ) ^ ((n + 1) ^ 2) * Real.exp (-2 * (n : ℝ) ^ 2) := by
              rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_succ]
              ring
      exact hbound.trans_lt (two_pow_add_one_sq_mul_exp_lt_one hn2)
    have hcompl_pos : 0 < (Q.toOuterMeasure (⋃ t ∈ tasks, badEvent t)ᶜ).toReal := by
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl Q
        (⋃ t ∈ tasks, badEvent t)
      linarith
    obtain ⟨g, hg_mem, _⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff Q _).mp hcompl_pos
    refine ⟨g, fun U α hα hU_card γ => ?_⟩
    obtain ⟨vs, hvs⟩ := exists_fin_generators U.direction rfl
    have hdim_le : finrank Bool U.direction ≤ n := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U.direction
    let vs' : Fin n → BitString n := fun i =>
      if h : i.1 < finrank Bool U.direction then vs ⟨i.1, h⟩ else 0
    have hvs' : Submodule.span Bool (Set.range vs') = U.direction := by
      rw [← hvs]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        dsimp only [vs']
        split_ifs with hi
        · exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
        · exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have heq : vs' ⟨j.1, lt_of_lt_of_le j.2 hdim_le⟩ = vs j := by
          dsimp only [vs']
          exact dite_eq_left_of_eq_true (eq_true j.2)
        exact heq ▸ Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 hdim_le⟩, rfl⟩
    have hmem_tasks : (vs', α, γ) ∈ tasks := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rwa [hvs']
    have hg_not : g ∉ badEvent (vs', α, γ) := fun hbad =>
      hg_mem (Set.mem_biUnion hmem_tasks hbad)
    rw [Set.mem_ofPred_eq, not_lt, hvs'] at hg_not
    exact hg_not

/-- **Lemma 29**: For `d ≥ 3` and `0 < δ < (2 C(n, d))⁻¹`, there exists a Boolean function
`g : 𝔽₂ⁿ → Bool` with
`r(signVal ∘ g, δ) ≥ n - max(2 d n^{1 / (d - 1)}, log₂(16 n² / δ²))`. -/
theorem lemma29_boolean_lower {d n : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < (2 * (n.choose d : ℝ))⁻¹) :
    ∃ g : BitString n → Bool,
      (n : ℝ) - max (2 * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)))
        (Real.logb 2 (16 * (n : ℝ) ^ 2 / δ ^ 2)) ≤
        (regularityCodim (fun x => signVal (g x)) δ : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ => false, ?_⟩
    have h0_rpow : (0 : ℝ) ^ (1 / ((d : ℝ) - 1)) = 0 := Real.zero_rpow (by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      exact one_div_ne_zero (by linarith))
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.logb_zero, h0_rpow, max_self, sub_zero]
    exact Nat.cast_nonneg _
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let δ' : ℝ := 3 * δ / 2
    have hδ' : δ' < (n.choose d : ℝ)⁻¹ := by
      by_cases hch : n.choose d = 0
      · simp [hch] at hδ
        linarith
      · have hpos : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hch)
        rw [inv_eq_one_div, lt_div_iff₀ (by positivity)] at hδ
        rw [inv_eq_one_div, lt_div_iff₀ hpos]
        dsimp only [δ']
        linarith
    obtain ⟨f, _, hf_bd, hf_low⟩ := lemma27_degree_d_lower hd hδ'
    obtain ⟨g, hg⟩ := prop28_bounded_to_boolean hn1 (by positivity : 0 < δ / 2) f hf_bd
    refine ⟨g, ?_⟩
    obtain ⟨U, hUne, hcodim, hreg⟩ :=
      exists_affineSubspace_regularityCodim (fun x => signVal (g x)) δ
    have hdim_le : finrank Bool U.direction ≤ n := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U.direction
    have hcodim_real :
        (regularityCodim (fun x => signVal (g x)) δ : ℝ) =
          (n : ℝ) - finrank Bool U.direction := by
      rw [← hcodim, Fintype.card_fin, Nat.cast_sub hdim_le]
    rw [hcodim_real]
    by_contra hlt
    push Not at hlt
    have hdim_gt_max : max (2 * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)))
        (Real.logb 2 (16 * (n : ℝ) ^ 2 / δ ^ 2)) < finrank Bool U.direction := by
      linarith
    have hdim_gt1 : 2 * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) < finrank Bool U.direction :=
      lt_of_le_of_lt (le_max_left _ _) hdim_gt_max
    have hdim_gt2 : Real.logb 2 (16 * (n : ℝ) ^ 2 / δ ^ 2) < finrank Bool U.direction :=
      lt_of_le_of_lt (le_max_right _ _) hdim_gt_max
    have hdim_pow : 4 * (n : ℝ) ^ 2 / (δ / 2) ^ 2 ≤ (2 : ℝ) ^ finrank Bool U.direction := by
      have harg_pos : (0 : ℝ) < 16 * (n : ℝ) ^ 2 / δ ^ 2 := by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        positivity
      have heq_arg : 4 * (n : ℝ) ^ 2 / (δ / 2) ^ 2 = 16 * (n : ℝ) ^ 2 / δ ^ 2 := by ring
      rw [heq_arg, ← Real.rpow_natCast (2 : ℝ) (finrank Bool U.direction)]
      exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) harg_pos).mp hdim_gt2.le
    have hf_reg : IsSubspaceRegular f U δ' := by
      intro γ hγ α hα
      have h1 := hreg γ hγ α hα
      have h2 := hg U α hα hdim_pow γ
      have h3 : |subspaceFourierCoeff f U.direction α γ| ≤
          |subspaceFourierCoeff (fun x => signVal (g x)) U.direction α γ| +
            |subspaceFourierCoeff f U.direction α γ -
              subspaceFourierCoeff (fun x => signVal (g x)) U.direction α γ| := by
        have := abs_add_le (subspaceFourierCoeff (fun x => signVal (g x)) U.direction α γ)
          (subspaceFourierCoeff f U.direction α γ -
            subspaceFourierCoeff (fun x => signVal (g x)) U.direction α γ)
        simpa [add_sub_cancel] using this
      dsimp only [δ']
      linarith
    have hr_le : regularityCodim f δ' ≤ n - finrank Bool U.direction := by
      simpa [Fintype.card_fin] using regularityCodim_le_of_isSubspaceRegular hUne hf_reg
    have hr_real : (regularityCodim f δ' : ℝ) ≤ (n : ℝ) - finrank Bool U.direction := by
      have : (regularityCodim f δ' : ℝ) ≤ ((n - finrank Bool U.direction : ℕ) : ℝ) := by
        exact_mod_cast hr_le
      rwa [Nat.cast_sub hdim_le] at this
    linarith

/-- **Corollary 30**: For `3 ≤ d ≤ log₂ n / (log₂(log₂ n) + 1)` and `δ = (2 n^d)⁻¹`, there
exists a Boolean function `g : 𝔽₂ⁿ → Bool` with `r(signVal ∘ g, δ) ≥ n - 2 d n^{1 / (d - 1)}`. -/
theorem cor30_boolean_explicit_deg {d n : ℕ} (hd : 3 ≤ d)
    (hd_ub : (d : ℝ) ≤ Real.logb 2 n / (Real.logb 2 (Real.logb 2 n) + 1)) :
    ∃ g : BitString n → Bool,
      (n : ℝ) - 2 * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) ≤
        (regularityCodim (fun x => signVal (g x)) ((2 * (n : ℝ) ^ d)⁻¹) : ℝ) := by
  have hn_ge4 : 4 ≤ n := by
    by_contra hlt
    have hn_le3 : n ≤ 3 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    have h3d : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rcases Nat.lt_or_eq_of_le hn_le3 with hn_le2 | rfl
    · interval_cases n
      · simp at hd_ub; linarith
      · simp at hd_ub; linarith
      · have h2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
        rw [h2] at hd_ub
        simp at hd_ub
        linarith
    · have hlog_lt : Real.logb 2 (3 : ℕ) < 2 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
        norm_num
      have hlog_gt1 : 1 < Real.logb 2 (3 : ℕ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
        norm_num
      have hlog2_pos : 0 < Real.logb 2 (Real.logb 2 (3 : ℕ)) :=
        Real.logb_pos (by norm_num) hlog_gt1
      have hdiv_lt : Real.logb 2 (3 : ℕ) / (Real.logb 2 (Real.logb 2 (3 : ℕ)) + 1) < 2 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
  have hlogn_ge2 : 2 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
    calc
      (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      _ ≤ (n : ℝ) := hn_ge4_r
  have hloglogn_ge1 : 1 ≤ Real.logb 2 (Real.logb 2 n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    calc
      (2 : ℝ) ^ (1 : ℝ) = 2 := by norm_num
      _ ≤ Real.logb 2 n := hlogn_ge2
  have hden_pos : 0 < Real.logb 2 (Real.logb 2 n) + 1 := by linarith
  have hd_mul : (d : ℝ) * (Real.logb 2 (Real.logb 2 n) + 1) ≤ Real.logb 2 n := by
    rwa [le_div_iff₀ hden_pos] at hd_ub
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlog2_logn : Real.logb 2 (2 * Real.logb 2 n) ≤ Real.logb 2 n / ((d : ℝ) - 1) := by
    have hmul_eq : Real.logb 2 (2 * Real.logb 2 n) = Real.logb 2 (Real.logb 2 n) + 1 := by
      rw [Real.logb_mul (by norm_num) (by linarith),
        Real.logb_self_eq_one (by norm_num)]
      ring
    rw [hmul_eq, le_div_iff₀ hd1_pos]
    nlinarith [show (0 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) + 1 from hden_pos.le]
  have h2logn_le : 2 * Real.logb 2 n ≤ (n : ℝ) ^ (1 / ((d : ℝ) - 1)) := by
    have hrhs : Real.logb 2 n / ((d : ℝ) - 1) =
        Real.logb 2 ((n : ℝ) ^ (1 / ((d : ℝ) - 1))) := by
      rw [Real.logb, Real.logb, Real.log_rpow hn_pos]
      ring
    rw [hrhs] at hlog2_logn
    exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mp hlog2_logn
  let δ : ℝ := (2 * (n : ℝ) ^ d)⁻¹
  have hδ0 : 0 < δ := by positivity
  have hchoose_lt : n.choose d < n ^ d := by
    have hdesc : n.choose d * Nat.factorial d = n.descFactorial d :=
      (mul_comm (n.choose d) (Nat.factorial d)).trans
        (Nat.descFactorial_eq_factorial_mul_choose n d).symm
    have hdesc_le : n.descFactorial d ≤ n ^ d := Nat.descFactorial_le_pow n d
    have hfac_gt1 : 1 < Nat.factorial d := by
      have h3 : Nat.factorial 3 ≤ Nat.factorial d := Nat.factorial_le hd
      norm_num [Nat.factorial] at h3
      omega
    by_cases hdn : d ≤ n
    · have hpos : 0 < n.choose d := Nat.choose_pos hdn
      nlinarith [hdesc, hdesc_le, hfac_gt1]
    · rw [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hdn)]
      positivity
  have hδ_lt : δ < (2 * (n.choose d : ℝ))⁻¹ := by
    dsimp only [δ]
    have hd_le_n : d ≤ n := by
      have hd_le_log : (d : ℝ) ≤ Real.logb 2 n := by nlinarith
      have hn_lt_pow : (n : ℝ) < (2 : ℝ) ^ (n : ℝ) := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      have hlog_lt_n : Real.logb 2 n < n :=
        (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hn_pos).mpr hn_lt_pow
      exact_mod_cast (hd_le_log.trans_lt hlog_lt_n).le
    have hch_pos : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.choose_pos hd_le_n)
    have hpos_nd : (0 : ℝ) < 2 * (n : ℝ) ^ d := by positivity
    rw [inv_lt_inv₀ hpos_nd (by positivity)]
    have hch_r : (n.choose d : ℝ) < (n : ℝ) ^ d := by exact_mod_cast hchoose_lt
    linarith
  obtain ⟨g, hg⟩ := lemma29_boolean_lower hd hδ0 hδ_lt
  refine ⟨g, ?_⟩
  have hlog_le : Real.logb 2 (16 * (n : ℝ) ^ 2 / δ ^ 2) ≤
      2 * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) := by
    have harg : 16 * (n : ℝ) ^ 2 / δ ^ 2 = (2 : ℝ) ^ 6 * (n : ℝ) ^ (2 * d + 2) := by
      dsimp only [δ]
      rw [inv_pow, div_inv_eq_mul, mul_pow, ← pow_mul]
      norm_num
      ring
    rw [harg, Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have h6 : (6 : ℝ) ≤ d * Real.logb 2 n := by nlinarith
    have hstep1 : 6 + (2 * (d : ℝ) + 2) * Real.logb 2 n ≤ 4 * (d : ℝ) * Real.logb 2 n := by
      nlinarith
    have hstep2 : 4 * (d : ℝ) * Real.logb 2 n ≤ 2 * (d : ℝ) * (n : ℝ) ^ (1 / ((d : ℝ) - 1)) := by
      nlinarith
    exact hstep1.trans hstep2
  rw [max_eq_left hlog_le] at hg
  exact hg

end BooleanNonExplicit

end Papers.lipics_icalp_2023_83
