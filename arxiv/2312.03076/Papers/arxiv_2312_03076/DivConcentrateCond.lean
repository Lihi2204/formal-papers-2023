module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.DivConcentrateDefs
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Divergence Cost Concentration from a Prefix (`external-info.tex:115-122`)

Proves the prefix-conditioned counterpart of `lemma_divconcentrate` used in Step 3 of the external
marginal information simulation (`external-info.tex:115-122`): conditioned on any fixed `(x₀, y₀)`
and transcript prefix `m_{≤ ℓ}` (`ℓ ≥ 1`) in the support of a `β`-smooth protocol `p`, along any
frontier `r` with `ℓ ≤ r(x₀, y₀, m')` and `d_{r(x₀, y₀, m')} - d_ℓ ≤ τ`, the conditional
probability that Alice's odd-round or Bob's even-round log-likelihood ratio over `(ℓ, r]` deviates
from `d^A_r - d^A_ℓ` or `d^B_r - d^B_ℓ` by at least `α` is at most `2 * exp(-α^2 / (72 * τ))`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section DivConcentrateCond

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
/-- Prefix-conditioned Hoeffding–Azuma concentration along a frontier `r ≥ ℓ` (`ℓ ≥ 1`) for an
arbitrary round mask `mask : ℕ → Bool`. -/
theorem lemma_divconcentrate_cond_mask [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    (ℓ : Fin (C + 1)) (hℓ : 1 ≤ ℓ.val)
    {r : X → Y → Transcript M → ℕ} (hr : IsFrontier r)
    {x₀ : X} {y₀ : Y} {m₀ : Transcript M} (hmem₀ : (x₀, y₀, m₀) ∈ p.support)
    {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hd_ub : ∀ m', (x₀, y₀, m') ∈ p.support → prefixLE m' ℓ = prefixLE m₀ ℓ →
      ℓ.val ≤ r x₀ y₀ m' ∧
        divCost p x₀ y₀ m' (r x₀ y₀ m') - divCost p x₀ y₀ m' ℓ.val ≤ τ)
    (mask : ℕ → Bool) :
    (∑ m' : Transcript M,
      @ite _ (prefixLE m' ℓ = prefixLE m₀ ℓ ∧
        α ≤ |(∑ i : Fin (C + 1),
            if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ mask i.val then
              Real.logb 2 (condMsgGivenXY p i x₀ y₀ m' / condMsgGivenPrefix p i m')
            else 0) -
          (∑ i : Fin (C + 1),
            if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ mask i.val then
              (if i.val % 2 = 1 then divStepA p x₀ m' i else divStepB p y₀ m' i)
            else 0)|) (Classical.propDecidable _)
        ((p (x₀, y₀, m')).toReal / (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal) 0) ≤
      2 * Real.exp (-α ^ 2 / (72 * τ)) := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  let stoppedDivFrom (m : Transcript M) (k : ℕ) : ℝ :=
    ∑ i : Fin (C + 1), if ℓ.val < i.val ∧ i.val ≤ min k (r x₀ y₀ m) then
      (if i.val % 2 = 1 then divStepA p x₀ m i else divStepB p y₀ m i) else 0
  let stepLog (m : Transcript M) (i : Fin (C + 1)) : ℝ :=
    if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m ∧ mask i.val then
      Real.logb 2 (condMsgGivenXY p i x₀ y₀ m / condMsgGivenPrefix p i m)
    else 0
  let stepMean (m : Transcript M) (i : Fin (C + 1)) : ℝ :=
    if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m ∧ mask i.val then
      (if i.val % 2 = 1 then divStepA p x₀ m i else divStepB p y₀ m i)
    else 0
  let tVal (m : Transcript M) (i : Fin (C + 1)) : ℝ := stepLog m i - stepMean m i
  have hfront_le : ∀ (k : Fin (C + 1)) (m m' : Transcript M),
      prefixLE m' k = prefixLE m k → ∀ j : ℕ, j ≤ k.val + 1 →
        (j ≤ r x₀ y₀ m' ↔ j ≤ r x₀ y₀ m) := by
    intro k m m' hpre j hj
    have hlt_imp : ∀ m₁ m₂ : Transcript M, prefixLE m₁ k = prefixLE m₂ k →
        r x₀ y₀ m₁ ≤ k.val → r x₀ y₀ m₁ = r x₀ y₀ m₂ := fun m₁ m₂ hpr hr1 =>
      hr.2 x₀ y₀ m₁ m₂ fun l hl => by
        have hl' : l.val ≤ k.val := le_trans hl (le_trans (min_le_left _ _) hr1)
        exact congrFun hpr ⟨l, hl'⟩
    constructor
    · intro h1; by_contra h2; push Not at h2
      have h3 : r x₀ y₀ m ≤ k.val := by omega
      have := (hlt_imp m m' hpre.symm h3).symm; omega
    · intro h1; by_contra h2; push Not at h2
      have h3 : r x₀ y₀ m' ≤ k.val := by omega
      have := hlt_imp m' m hpre h3; omega
  have hdivA_pre : ∀ (m m' : Transcript M) (i : Fin (C + 1)),
      prefixLT m' i = prefixLT m i → divStepA p x₀ m' i = divStepA p x₀ m i := by
    intro m m' i hpre; simp_rw [divStepA_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hle_eq : prefixLE (Function.update m' i v) i = prefixLE (Function.update m i v) i := by
      funext j; rcases j with ⟨j1, hj1⟩; dsimp only [prefixLE_apply]
      by_cases hj : j1 = i
      · subst hj; simp
      · have hlt : j1.val < i.val := by
          have : j1.val ≠ i.val := fun h => hj (Fin.ext h); omega
        have := congrFun hpre ⟨j1, hlt⟩
        simpa [prefixLT_apply, Function.update_of_ne hj] using this
    have hlt_eq : prefixLT (Function.update m' i v) i = prefixLT (Function.update m i v) i :=
      funext fun j => congrFun hle_eq ⟨j.1, le_of_lt j.2⟩
    have h1 : condMsgGivenX p i x₀ (Function.update m' i v) =
        condMsgGivenX p i x₀ (Function.update m i v) := by
      simp_rw [condMsgGivenX_eq_div]; rw [hle_eq, hlt_eq]
    have h2 : condMsgGivenPrefix p i (Function.update m' i v) =
        condMsgGivenPrefix p i (Function.update m i v) := by
      simp_rw [condMsgGivenPrefix_eq_div]; rw [hle_eq, hlt_eq]
    rw [h1, h2]
  have hdivB_pre : ∀ (m m' : Transcript M) (i : Fin (C + 1)),
      prefixLT m' i = prefixLT m i → divStepB p y₀ m' i = divStepB p y₀ m i := by
    intro m m' i hpre; simp_rw [divStepB_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hle_eq : prefixLE (Function.update m' i v) i = prefixLE (Function.update m i v) i := by
      funext j; rcases j with ⟨j1, hj1⟩; dsimp only [prefixLE_apply]
      by_cases hj : j1 = i
      · subst hj; simp
      · have hlt : j1.val < i.val := by
          have : j1.val ≠ i.val := fun h => hj (Fin.ext h); omega
        have := congrFun hpre ⟨j1, hlt⟩
        simpa [prefixLT_apply, Function.update_of_ne hj] using this
    have hlt_eq : prefixLT (Function.update m' i v) i = prefixLT (Function.update m i v) i :=
      funext fun j => congrFun hle_eq ⟨j.1, le_of_lt j.2⟩
    have h1 : condMsgGivenY p i y₀ (Function.update m' i v) =
        condMsgGivenY p i y₀ (Function.update m i v) := by
      simp_rw [condMsgGivenY_eq_div]; rw [hle_eq, hlt_eq]
    have h2 : condMsgGivenPrefix p i (Function.update m' i v) =
        condMsgGivenPrefix p i (Function.update m i v) := by
      simp_rw [condMsgGivenPrefix_eq_div]; rw [hle_eq, hlt_eq]
    rw [h1, h2]
  have hmgf : ∀ (lam : ℝ),
      (∑ m' : Transcript M,
        if prefixLE m' ℓ = prefixLE m₀ ℓ then
          ((p (x₀, y₀, m')).toReal / (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal) *
            Real.exp (lam * ∑ i : Fin (C + 1), tVal m' i)
        else 0) ≤ Real.exp (18 * τ * lam ^ 2) := by
    intro lam
    have hind : ∀ (n : ℕ) (hn : n ≤ C - ℓ.val),
        let k : Fin (C + 1) := ⟨C - n, by omega⟩
        ∀ (m : Transcript M),
          (x₀, y₀, m) ∈ p.support →
          prefixLE m ℓ = prefixLE m₀ ℓ →
          (∑ m' : Transcript M,
            if prefixLE m' k = prefixLE m k then
              ((p (x₀, y₀, m')).toReal / (margXYPrefixLE p k (x₀, y₀, prefixLE m k)).toReal) *
                Real.exp (lam * ∑ i : Fin (C + 1), if k.val < i.val then tVal m' i else 0)
            else 0) ≤
          Real.exp (18 * lam ^ 2 * (τ - stoppedDivFrom m k.val)) := by
      intro n
      induction n with
      | zero =>
        intro _ k m hmem hpre_ℓ
        have hk_eq : k.val = C := by dsimp [k]
        have hsum_tail : ∀ m', (∑ i : Fin (C + 1), if k.val < i.val then tVal m' i else 0) = 0 :=
          fun m' => Finset.sum_eq_zero fun i _ => by
            rw [hk_eq]; simp [not_lt.mpr (Nat.le_of_lt_succ i.isLt)]
        simp_rw [hsum_tail, mul_zero, Real.exp_zero, mul_one]
        have hiff : ∀ m' : Transcript M, prefixLE m' k = prefixLE m k ↔ m' = m := fun m' => by
          constructor
          · intro h; funext j; exact congrFun h ⟨j, by rw [hk_eq]; exact Nat.le_of_lt_succ j.isLt⟩
          · rintro rfl; rfl
        have hsum1 : (∑ m' : Transcript M,
            if prefixLE m' k = prefixLE m k then
              (p (x₀, y₀, m')).toReal / (margXYPrefixLE p k (x₀, y₀, prefixLE m k)).toReal
            else 0) = 1 := by
          simp_rw [hiff]; rw [Finset.sum_ite_eq' Finset.univ m]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hm_eq : (margXYPrefixLE p k (x₀, y₀, prefixLE m k)).toReal =
              (p (x₀, y₀, m)).toReal := by
            rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type,
              Finset.sum_eq_single x₀]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single y₀]
              · rw [Finset.sum_eq_single m]
                · simp
                · intro m' _ hm'
                  simp [show prefixLE m k ≠ prefixLE m' k from fun h => hm' ((hiff m').mp h.symm)]
                · intro hc; exact absurd (Finset.mem_univ _) hc
              · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy'.symm]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          rw [hm_eq, div_self ((pmf_toReal_pos_iff _ _).mpr hmem).ne']
        rw [hsum1]
        obtain ⟨hℓ_r, hd_le⟩ := hd_ub m hmem hpre_ℓ
        have hsd : stoppedDivFrom m k.val =
            divCost p x₀ y₀ m (r x₀ y₀ m) - divCost p x₀ y₀ m ℓ.val := by
          dsimp [stoppedDivFrom, divCost_eq, divCostA_eq, divCostB_eq]
          rw [hk_eq, min_eq_right (hr.1 x₀ y₀ m).2, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hlt2 : i.val < 2
          · have h1 : ¬(ℓ.val < i.val) := by omega
            have h2 : ¬(2 ≤ i.val) := by omega
            simp [h1, h2]
          · have hge2 : 2 ≤ i.val := by omega
            by_cases hleℓ : i.val ≤ ℓ.val
            · have h1 : ¬(ℓ.val < i.val) := by omega
              have hle_r : i.val ≤ r x₀ y₀ m := le_trans hleℓ hℓ_r
              simp [h1, hge2, hleℓ, hle_r]
            · have hgtℓ : ℓ.val < i.val := by omega
              by_cases hle_r : i.val ≤ r x₀ y₀ m
              · by_cases ho : i.val % 2 = 1
                · simp [hgtℓ, hge2, hleℓ, hle_r, ho]
                · have he : i.val % 2 = 0 := by omega
                  simp [hgtℓ, hge2, hleℓ, hle_r, he]
              · simp [hle_r, hleℓ]
        rw [hsd]
        exact Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr hd_le))
      | succ n ih =>
        intro hn k m hmem hpre_ℓ
        let k1 : Fin (C + 1) := ⟨C - n, by omega⟩
        have hk1_val : k1.val = k.val + 1 := by dsimp [k, k1]; omega
        have hℓ_le_k : ℓ.val ≤ k.val := by dsimp [k]; omega
        have hden_k_pos : 0 < (margXYPrefixLE p k (x₀, y₀, prefixLE m k)).toReal := by
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
            ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
              (Finset.mem_univ (x₀, y₀, m))).trans' (by simp))
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun m' : Transcript M => m' k1)
          (fun _ _ => Finset.mem_univ _)]
        let Δd : ℝ := if ℓ.val < k1.val ∧ k1.val ≤ r x₀ y₀ m then
            (if k1.val % 2 = 1 then divStepA p x₀ m k1 else divStepB p y₀ m k1) else 0
        have hΔd_nn : 0 ≤ Δd := by
          dsimp [Δd]; split_ifs
          · exact divStepA_nonneg p x₀ m k1
          · exact divStepB_nonneg p y₀ m k1
          · exact le_rfl
        let w_v (v : M k1) : ℝ :=
          (margXYPrefixLE p k1 (x₀, y₀, prefixLE (Function.update m k1 v) k1)).toReal /
          (margXYPrefixLE p k (x₀, y₀, prefixLE m k)).toReal
        let t_v (v : M k1) : ℝ := tVal (Function.update m k1 v) k1
        have hfiber_ub : ∀ v : M k1,
            (∑ m' ∈ Finset.univ.filter (fun m' : Transcript M => m' k1 = v),
              if prefixLE m' k = prefixLE m k then
                ((p (x₀, y₀, m')).toReal / (margXYPrefixLE p k (x₀, y₀, prefixLE m k)).toReal) *
                  Real.exp (lam * ∑ i : Fin (C + 1), if k.val < i.val then tVal m' i else 0)
              else 0) ≤
            w_v v * Real.exp (lam * t_v v) *
              Real.exp (18 * lam ^ 2 * (τ - stoppedDivFrom m k.val - Δd)) := by
          intro v
          by_cases hmv : (margXYPrefixLE p k1 (x₀, y₀,
            prefixLE (Function.update m k1 v) k1)).toReal = 0
          · have h0 : ∀ m' ∈ Finset.univ.filter (fun m' : Transcript M => m' k1 = v),
                (if prefixLE m' k = prefixLE m k then
                  ((p (x₀, y₀, m')).toReal / (margXYPrefixLE p k (x₀, y₀, prefixLE m k)).toReal) *
                    Real.exp (lam * ∑ i : Fin (C + 1), if k.val < i.val then tVal m' i else 0)
                else 0) = 0 := fun m' hm' => by
              split_ifs with hpre
              · have hp0 : (p (x₀, y₀, m')).toReal = 0 := by
                  have hle : (p (x₀, y₀, m')).toReal ≤
                      (margXYPrefixLE p k1 (x₀, y₀,
                        prefixLE (Function.update m k1 v) k1)).toReal := by
                    rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
                    have hpeq : prefixLE (Function.update m k1 v) k1 = prefixLE m' k1 := by
                      funext j; rcases j with ⟨j1, hj1⟩; dsimp only [prefixLE_apply]
                      by_cases hj : j1 = k1
                      · subst hj; simp [(Finset.mem_filter.mp hm').2]
                      · have hlt : j1.val ≤ k.val := by
                          have : j1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                        have := congrFun hpre ⟨j1, hlt⟩
                        simpa [prefixLE_apply, Function.update_of_ne hj] using this.symm
                    exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                      (Finset.mem_univ (x₀, y₀, m'))).trans' (by simp [hpeq])
                  linarith [ENNReal.toReal_nonneg (a := p (x₀, y₀, m'))]
                simp [hp0]
              · rfl
            rw [Finset.sum_eq_zero h0]; dsimp [w_v]; rw [hmv, zero_div, zero_mul, zero_mul]
          · have hden_v_pos : 0 < (margXYPrefixLE p k1 (x₀, y₀,
              prefixLE (Function.update m k1 v) k1)).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hmv)
            have hex_mv : ∃ m_v : Transcript M, (x₀, y₀, m_v) ∈ p.support ∧
                prefixLE m_v k1 = prefixLE (Function.update m k1 v) k1 := by
              by_contra hall; push Not at hall
              have hz : (margXYPrefixLE p k1 (x₀, y₀,
                prefixLE (Function.update m k1 v) k1)).toReal = 0 := by
                rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
                refine Finset.sum_eq_zero fun ⟨ux, uy, um⟩ _ => ?_
                split_ifs with h'
                · rw [(p.apply_eq_zero_iff _).mpr (by
                    intro hsup; simp only [Prod.mk.injEq] at h'
                    rw [← h'.1, ← h'.2.1] at hsup; exact hall um hsup h'.2.2.symm),
                    ENNReal.toReal_zero]
                · rfl
              linarith
            obtain ⟨m_v, hsup_v, hpre_v⟩ := hex_mv
            have hpre_v_k : prefixLE m_v k = prefixLE m k := funext fun j => by
              have := congrFun hpre_v ⟨j.1, by have := j.2; omega⟩
              have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
              simpa [prefixLE_apply, Function.update_of_ne hne] using this
            have hpre_v_ℓ : prefixLE m_v ℓ = prefixLE m₀ ℓ := by
              rw [← hpre_ℓ]; funext j
              exact congrFun hpre_v_k ⟨j.1, le_trans j.2 hℓ_le_k⟩
            have hsd_step : stoppedDivFrom m_v k1.val = stoppedDivFrom m k.val + Δd := by
              dsimp [stoppedDivFrom, Δd]
              have hsplit : ∀ i : Fin (C + 1),
                  (if ℓ.val < i.val ∧ i.val ≤ min k1.val (r x₀ y₀ m_v) then
                    (if i.val % 2 = 1 then divStepA p x₀ m_v i else divStepB p y₀ m_v i) else 0) =
                  (if ℓ.val < i.val ∧ i.val ≤ min k.val (r x₀ y₀ m) then
                    (if i.val % 2 = 1 then divStepA p x₀ m i else divStepB p y₀ m i) else 0) +
                  (if i = k1 then
                    if ℓ.val < k1.val ∧ k1.val ≤ r x₀ y₀ m then
                      (if k1.val % 2 = 1 then divStepA p x₀ m k1 else divStepB p y₀ m k1) else 0
                   else 0) := fun i => by
                by_cases hik : i = k1
                · subst hik
                  have hnot : ¬(k1.val ≤ min k.val (r x₀ y₀ m)) := by
                    intro h; have := le_trans h (min_le_left _ _); omega
                  have hiff_r : k1.val ≤ min k1.val (r x₀ y₀ m_v) ↔ k1.val ≤ r x₀ y₀ m := by
                    rw [le_min_iff]
                    have hfr := hfront_le k m m_v hpre_v_k k1.val (by omega)
                    exact ⟨fun h => hfr.mp h.2, fun h => ⟨le_rfl, hfr.mpr h⟩⟩
                  have hlt_eq : prefixLT m_v k1 = prefixLT m k1 := funext fun j =>
                    congrFun hpre_v_k ⟨j.1, by have := j.2; omega⟩
                  simp only [hnot, and_false, ↓reduceIte, zero_add, hiff_r,
                    hdivA_pre m m_v k1 hlt_eq, hdivB_pre m m_v k1 hlt_eq]
                · simp only [hik, ↓reduceIte, add_zero]
                  by_cases hle_k : i.val ≤ k.val
                  · have hiff_r : i.val ≤ r x₀ y₀ m_v ↔ i.val ≤ r x₀ y₀ m :=
                      hfront_le k m m_v hpre_v_k i.val (by omega)
                    have hmin : (i.val ≤ min k1.val (r x₀ y₀ m_v)) ↔
                        (i.val ≤ min k.val (r x₀ y₀ m)) := by
                      simp only [le_min_iff, hiff_r]; omega
                    have hlt_eq : prefixLT m_v i = prefixLT m i := funext fun j =>
                      congrFun hpre_v_k ⟨j.1, by have := j.2; omega⟩
                    simp only [hmin, hdivA_pre m m_v i hlt_eq, hdivB_pre m m_v i hlt_eq]
                  · have hne_k1 : i.val ≠ k1.val := fun h => hik (Fin.ext h)
                    have h1 : ¬(i.val ≤ min k1.val (r x₀ y₀ m_v)) := fun h => by
                      have := le_trans h (min_le_left _ _); omega
                    have h2 : ¬(i.val ≤ min k.val (r x₀ y₀ m)) := fun h => by
                      have := le_trans h (min_le_left _ _); omega
                    simp [h1, h2]
              simp_rw [hsplit]
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k1]
              simp
            have hih := ih (by omega) m_v hsup_v hpre_v_ℓ
            dsimp only at hih
            have hrewrite_fiber :
                (∑ m' ∈ Finset.univ.filter (fun m' : Transcript M => m' k1 = v),
                  if prefixLE m' k = prefixLE m k then
                    ((p (x₀, y₀, m')).toReal / (margXYPrefixLE p k (x₀, y₀, prefixLE m k)).toReal) *
                      Real.exp (lam * ∑ i : Fin (C + 1), if k.val < i.val then tVal m' i else 0)
                  else 0) =
                w_v v * Real.exp (lam * t_v v) *
                  (∑ m' : Transcript M,
                    if prefixLE m' k1 = prefixLE m_v k1 then
                      ((p (x₀, y₀, m')).toReal /
                        (margXYPrefixLE p k1 (x₀, y₀, prefixLE m_v k1)).toReal) *
                        Real.exp (lam * ∑ i : Fin (C + 1), if k1.val < i.val then tVal m' i else 0)
                    else 0) := by
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m' _ => ?_
              have hiff_pre : (m' k1 = v ∧ prefixLE m' k = prefixLE m k) ↔
                  prefixLE m' k1 = prefixLE m_v k1 := by
                rw [hpre_v]; constructor
                · rintro ⟨h1, h2⟩; funext j; rcases j with ⟨j1, hj1⟩; dsimp only [prefixLE_apply]
                  by_cases hj : j1 = k1
                  · subst hj; simp [h1]
                  · have hlt : j1.val ≤ k.val := by
                      have : j1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                    have := congrFun h2 ⟨j1, hlt⟩
                    simpa [prefixLE_apply, Function.update_of_ne hj] using this
                · intro h
                  refine ⟨?_, ?_⟩
                  · have := congrFun h ⟨k1, le_rfl⟩; simpa [prefixLE_apply] using this
                  · funext j
                    have := congrFun h ⟨j.1, by have := j.2; omega⟩
                    have hne : j.1 ≠ k1 := fun h' => by have := j.2; rw [h'] at this; omega
                    simpa [prefixLE_apply, Function.update_of_ne hne] using this
              by_cases hcond : prefixLE m' k1 = prefixLE m_v k1
              · have hpair := hiff_pre.mpr hcond
                simp only [hcond, hpair.1, hpair.2, ↓reduceIte]
                have ht_eq : tVal m' k1 = t_v v := by
                  dsimp [t_v, tVal, stepLog, stepMean]
                  have hfr : k1.val ≤ r x₀ y₀ m' ↔ k1.val ≤ r x₀ y₀ (Function.update m k1 v) := by
                    have h1 := hfront_le k m m' hpair.2 k1.val (by omega)
                    have h2 := hfront_le k m (Function.update m k1 v)
                      (funext fun j => by
                        have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                        simp [prefixLE_apply, Function.update_of_ne hne]) k1.val (by omega)
                    exact h1.trans h2.symm
                  have hle_eq : prefixLE m' k1 = prefixLE (Function.update m k1 v) k1 :=
                    hcond.trans hpre_v
                  have hlt_eq : prefixLT m' k1 = prefixLT (Function.update m k1 v) k1 :=
                    funext fun j => congrFun hle_eq ⟨j.1, le_of_lt j.2⟩
                  have hc1 : condMsgGivenXY p k1 x₀ y₀ m' =
                      condMsgGivenXY p k1 x₀ y₀ (Function.update m k1 v) := by
                    simp_rw [condMsgGivenXY_eq_div]; rw [hle_eq, hlt_eq]
                  have hc2 : condMsgGivenPrefix p k1 m' =
                      condMsgGivenPrefix p k1 (Function.update m k1 v) := by
                    simp_rw [condMsgGivenPrefix_eq_div]; rw [hle_eq, hlt_eq]
                  rw [hdivA_pre (Function.update m k1 v) m' k1 hlt_eq,
                    hdivB_pre (Function.update m k1 v) m' k1 hlt_eq, hc1, hc2]
                  simp [hfr]
                have htail_split : (∑ i : Fin (C + 1), if k.val < i.val then tVal m' i else 0) =
                    tVal m' k1 + ∑ i : Fin (C + 1), if k1.val < i.val then tVal m' i else 0 := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k1)]
                  simp only [show k.val < k1.val by omega, ↓reduceIte]
                  congr 1; rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k1)]
                  simp only [lt_irrefl, ↓reduceIte, add_zero]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hne : i.val ≠ k1.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                  have : k.val < i.val ↔ k1.val < i.val := by omega
                  simp [this]
                rw [htail_split, ht_eq, mul_add, Real.exp_add, hpre_v]
                dsimp [w_v]; field_simp [hden_k_pos.ne', hden_v_pos.ne']
              · have hnot : ¬(m' k1 = v ∧ prefixLE m' k = prefixLE m k) := mt hiff_pre.mp hcond
                by_cases h1 : m' k1 = v
                · have h2 : prefixLE m' k ≠ prefixLE m k := fun hc => hnot ⟨h1, hc⟩
                  simp [hcond, h1, h2]
                · simp [hcond, h1]
            rw [hsd_step, ← sub_sub] at hih
            rw [hrewrite_fiber]
            refine mul_le_mul_of_nonneg_left hih (by dsimp [w_v]; positivity)
        calc
          _ ≤ ∑ v : M k1, w_v v * Real.exp (lam * t_v v) *
                Real.exp (18 * lam ^ 2 * (τ - stoppedDivFrom m k.val - Δd)) :=
              Finset.sum_le_sum fun v _ => hfiber_ub v
          _ = (∑ v : M k1, w_v v * Real.exp (lam * t_v v)) *
                Real.exp (18 * lam ^ 2 * (τ - stoppedDivFrom m k.val - Δd)) := by
                rw [← Finset.sum_mul]
          _ ≤ Real.exp (18 * lam ^ 2 * Δd) *
                Real.exp (18 * lam ^ 2 * (τ - stoppedDivFrom m k.val - Δd)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              have hsum_w : ∑ v : M k1, w_v v = 1 := by
                dsimp [w_v]; rw [← Finset.sum_div, div_eq_one_iff_eq hden_k_pos.ne']
                simp_rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hu : (x₀, y₀, prefixLE m k) = (u.1, u.2.1, prefixLE u.2.2 k)
                · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
                  · have heq : (x₀, y₀, prefixLE (Function.update m k1 (u.2.2 k1)) k1) =
                        (u.1, u.2.1, prefixLE u.2.2 k1) := by
                      simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, hu.2.1, funext fun j => ?_⟩
                      rcases j with ⟨j1, hj1⟩; dsimp only [prefixLE_apply]
                      by_cases hj : j1 = k1
                      · subst hj; simp
                      · have hlt : j1.val ≤ k.val := by
                          have : j1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                        have := congrFun hu.2.2 ⟨j1, hlt⟩
                        simpa [prefixLE_apply, Function.update_of_ne hj] using this
                    simp [heq]
                  · intro v _ hv; split_ifs with h'
                    · exfalso; apply hv
                      have := congrFun (congrArg (fun z => z.2.2) h') ⟨k1, le_rfl⟩
                      simpa [prefixLE_apply] using this
                    · rfl
                  · intro hc; exact absurd (Finset.mem_univ _) hc
                · simp only [hu, ↓reduceIte]; refine (Finset.sum_eq_zero fun v _ => ?_)
                  split_ifs with h'
                  · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
                    exact ⟨h'.1, h'.2.1, funext fun j => by
                      have := congrFun h'.2.2 ⟨j.1, by have := j.2; omega⟩
                      have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                      simpa [prefixLE_apply, Function.update_of_ne hne] using this⟩
                  · rfl
              by_cases hact : ℓ.val < k1.val ∧ k1.val ≤ r x₀ y₀ m ∧ mask k1.val
              · have hk1_ge2 : 2 ≤ k1.val := by omega
                have hk1_gt1 : 1 < k1.val := by omega
                let sAct : Finset (M k1) := Finset.univ.filter fun v => w_v v ≠ 0
                have hsum_s : ∑ v ∈ sAct, w_v v = 1 := by
                  rw [Finset.sum_filter, ← hsum_w]
                  exact Finset.sum_congr rfl fun v _ => by by_cases h : w_v v = 0 <;> simp [h]
                have hw_eq : ∀ v : M k1,
                    w_v v = condMsgGivenXY p k1 x₀ y₀ (Function.update m k1 v) := fun v => by
                  dsimp [w_v, condMsgGivenXY_eq_div]; congr 1
                  rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply_toReal,
                    PMF.map_apply_toReal]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  have hiff : ((x₀, y₀, prefixLT (Function.update m k1 v) k1) =
                      (u.1, u.2.1, prefixLT u.2.2 k1)) ↔
                      ((x₀, y₀, prefixLE m k) = (u.1, u.2.1, prefixLE u.2.2 k)) := by
                    simp only [Prod.mk.injEq]; constructor
                    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, funext fun j => ?_⟩
                      have := congrFun h3 ⟨j.1, by have := j.2; omega⟩
                      have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                      simpa [prefixLT_apply, prefixLE_apply, Function.update_of_ne hne] using this
                    · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, funext fun j => ?_⟩
                      have := congrFun h3 ⟨j.1, by have := j.2; omega⟩
                      have hne : j.1 ≠ k1 := Fin.ne_of_lt j.2
                      simpa [prefixLT_apply, prefixLE_apply, Function.update_of_ne hne] using this
                  by_cases h : (x₀, y₀, prefixLE m k) =
                    (u.1, u.2.1, prefixLE u.2.2 k) <;> simp [h, hiff]
                have hpre_lt : ∀ v : M k1, prefixLT (Function.update m k1 v) k1 =
                    prefixLT m k1 := fun v =>
                  funext fun j => by simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt j.2)]
                have hfr_v : ∀ v : M k1, k1.val ≤ r x₀ y₀ (Function.update m k1 v) := fun v =>
                  (hfront_le k m (Function.update m k1 v) (funext fun j => by
                    have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                    simp [prefixLE_apply,
                      Function.update_of_ne hne]) k1.val (by omega)).mpr hact.2.1
                have hmean_eq : ∀ v ∈ sAct, t_v v =
                    Real.logb 2 (w_v v / condMsgGivenPrefix p k1 (Function.update m k1 v)) -
                      Δd := fun v _ => by
                  dsimp [t_v, tVal, stepLog, stepMean, Δd]
                  simp only [hact.1, hfr_v v, hact.2.1, hact.2.2, and_self, ↓reduceIte,
                    hdivA_pre m _ k1 (hpre_lt v), hdivB_pre m _ k1 (hpre_lt v), hw_eq v]
                have hkl_eq : ∑ v ∈ sAct,
                    w_v v * Real.logb 2
                      (w_v v / condMsgGivenPrefix p k1 (Function.update m k1 v)) = Δd := by
                  have hcond_eq : ∀ v ∈ sAct,
                      w_v v = if k1.val % 2 = 1 then
                          condMsgGivenX p k1 x₀ (Function.update m k1 v)
                        else condMsgGivenY p k1 y₀ (Function.update m k1 v) := fun v hv => by
                    have hw_pos : 0 < w_v v :=
                      lt_of_le_of_ne (by dsimp [w_v]; positivity)
                        (Ne.symm (Finset.mem_filter.mp hv).2)
                    have hnum_pos : 0 < (margXYPrefixLE p k1 (x₀, y₀,
                        prefixLE (Function.update m k1 v) k1)).toReal := by
                      dsimp [w_v] at hw_pos
                      exact (div_pos_iff_of_pos_right hden_k_pos).mp hw_pos
                    have hex_mv : ∃ m_v, (x₀, y₀, m_v) ∈ p.support ∧
                        prefixLE m_v k1 = prefixLE (Function.update m k1 v) k1 := by
                      by_contra hall; push Not at hall
                      have hz : (margXYPrefixLE p k1 (x₀, y₀,
                          prefixLE (Function.update m k1 v) k1)).toReal = 0 := by
                        rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
                        refine Finset.sum_eq_zero fun ⟨ux, uy, um⟩ _ => ?_
                        split_ifs with h'
                        · rw [(p.apply_eq_zero_iff _).mpr (by
                            intro hsup; simp only [Prod.mk.injEq] at h'
                            rw [← h'.1, ← h'.2.1] at hsup; exact hall um hsup h'.2.2.symm),
                            ENNReal.toReal_zero]
                        · rfl
                      linarith
                    obtain ⟨m_v, hsup_v, hpeq⟩ := hex_mv
                    have hlt_v : prefixLT m_v k1 = prefixLT (Function.update m k1 v) k1 :=
                      funext fun j => congrFun hpeq ⟨j.1, le_of_lt j.2⟩
                    rw [hw_eq v]
                    have h1 := hp.condMsgGivenXY_eq (by omega : 0 < k1.val) hsup_v
                    have h2 : condMsgGivenXY p k1 x₀ y₀ m_v =
                        condMsgGivenXY p k1 x₀ y₀ (Function.update m k1 v) := by
                      simp_rw [condMsgGivenXY_eq_div]; rw [hpeq, hlt_v]
                    have h3 : condMsgGivenX p k1 x₀ m_v =
                        condMsgGivenX p k1 x₀ (Function.update m k1 v) := by
                      simp_rw [condMsgGivenX_eq_div]; rw [hpeq, hlt_v]
                    have h4 : condMsgGivenY p k1 y₀ m_v =
                        condMsgGivenY p k1 y₀ (Function.update m k1 v) := by
                      simp_rw [condMsgGivenY_eq_div]; rw [hpeq, hlt_v]
                    rw [← h2, h1, h3, h4]
                  have hq_ne_of_act : ∀ v ∈ sAct,
                      condMsgGivenPrefix p k1 (Function.update m k1 v) ≠ 0 := fun v _ => by
                    have hge := condMsgGivenPrefix_ge_of_smooth hβ1 hsm hmem hk1_gt1 v; linarith
                  dsimp [Δd]; simp only [hact.1, hact.2.1, and_self, ↓reduceIte]
                  split_ifs with hodd
                  · have hsum_c : ∑ v : M k1,
                        condMsgGivenX p k1 x₀ (Function.update m k1 v) = 1 := by
                      have hden_pos : 0 < (margXPrefixLT p k1 (x₀, prefixLT m k1)).toReal := by
                        rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
                        exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
                          ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                            (Finset.mem_univ (x₀, y₀, m))).trans' (by simp))
                      simp_rw [condMsgGivenX_eq_div]; simp_rw [hpre_lt]
                      rw [← Finset.sum_div, div_eq_one_iff_eq hden_pos.ne']
                      rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
                      simp_rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                      by_cases hu : (x₀, prefixLT m k1) = (u.1, prefixLT u.2.2 k1)
                      · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
                        · have heq : (x₀, prefixLE (Function.update m k1 (u.2.2 k1)) k1) =
                              (u.1, prefixLE u.2.2 k1) := by
                            simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, funext fun j => ?_⟩
                            rcases j with ⟨j1, hj1⟩; dsimp only [prefixLE_apply]
                            by_cases hj : j1 = k1
                            · subst hj; simp
                            · have hlt : j1.val < k1.val := by
                                have : j1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                              simpa [prefixLT_apply, Function.update_of_ne hj] using
                                congrFun hu.2 ⟨j1, hlt⟩
                          simp [heq]
                        · intro v _ hv; split_ifs with h'
                          · exfalso; apply hv
                            have := congrFun (Prod.mk.inj h').2 ⟨k1, le_rfl⟩
                            simpa [prefixLE_apply] using this
                          · rfl
                        · intro hc; exact absurd (Finset.mem_univ _) hc
                      · simp only [hu, ↓reduceIte]
                        refine (Finset.sum_eq_zero fun v _ => ?_)
                        split_ifs with h'
                        · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
                          exact ⟨h'.1, funext fun j => by
                            have := congrFun h'.2 ⟨j.1, le_of_lt j.2⟩
                            simpa [prefixLE_apply, prefixLT_apply,
                              Function.update_of_ne (Fin.ne_of_lt j.2)] using this⟩
                        · rfl
                    have hc_zero : ∀ v : M k1, w_v v = 0 →
                        condMsgGivenX p k1 x₀ (Function.update m k1 v) = 0 := by
                      have hrest0 : ∑ v ∈ Finset.univ.filter (fun v : M k1 => w_v v = 0),
                          condMsgGivenX p k1 x₀ (Function.update m k1 v) = 0 := by
                        have hpart : (∑ v ∈ sAct,
                            condMsgGivenX p k1 x₀ (Function.update m k1 v)) +
                            (∑ v ∈ Finset.univ.filter (fun v : M k1 => w_v v = 0),
                              condMsgGivenX p k1 x₀ (Function.update m k1 v)) =
                            ∑ v : M k1, condMsgGivenX p k1 x₀ (Function.update m k1 v) := by
                          rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
                          exact Finset.sum_congr rfl fun v _ => by
                            by_cases h : w_v v = 0 <;> simp [h]
                        have hact_sum : ∑ v ∈ sAct,
                            condMsgGivenX p k1 x₀ (Function.update m k1 v) = 1 := by
                          rw [← hsum_s]; refine Finset.sum_congr rfl fun v hv => ?_
                          have hceq := hcond_eq v hv
                          simp only [hodd, ↓reduceIte] at hceq; exact hceq.symm
                        linarith
                      intro v hv
                      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
                        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp hrest0 v
                          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
                    simp_rw [divStepA_eq]; rw [Finset.sum_filter]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    by_cases hv : w_v v = 0
                    · simp [hv, hc_zero v hv]
                    · have hmem_s : v ∈ sAct := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                      have hceq := hcond_eq v hmem_s; simp only [hodd, ↓reduceIte] at hceq
                      simp [hceq, hq_ne_of_act v hmem_s]
                  · have hsum_c : ∑ v : M k1,
                        condMsgGivenY p k1 y₀ (Function.update m k1 v) = 1 := by
                      have hden_pos : 0 < (margYPrefixLT p k1 (y₀, prefixLT m k1)).toReal := by
                        rw [margYPrefixLT_eq_map, PMF.map_apply_toReal]
                        exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
                          ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                            (Finset.mem_univ (x₀, y₀, m))).trans' (by simp))
                      simp_rw [condMsgGivenY_eq_div]; simp_rw [hpre_lt]
                      rw [← Finset.sum_div, div_eq_one_iff_eq hden_pos.ne']
                      rw [margYPrefixLT_eq_map, PMF.map_apply_toReal]
                      simp_rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                      by_cases hu : (y₀, prefixLT m k1) = (u.2.1, prefixLT u.2.2 k1)
                      · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
                        · have heq : (y₀, prefixLE (Function.update m k1 (u.2.2 k1)) k1) =
                              (u.2.1, prefixLE u.2.2 k1) := by
                            simp only [Prod.mk.injEq] at hu ⊢; refine ⟨hu.1, funext fun j => ?_⟩
                            rcases j with ⟨j1, hj1⟩; dsimp only [prefixLE_apply]
                            by_cases hj : j1 = k1
                            · subst hj; simp
                            · have hlt : j1.val < k1.val := by
                                have : j1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                              simpa [prefixLT_apply, Function.update_of_ne hj] using
                                congrFun hu.2 ⟨j1, hlt⟩
                          simp [heq]
                        · intro v _ hv; split_ifs with h'
                          · exfalso; apply hv
                            have := congrFun (Prod.mk.inj h').2 ⟨k1, le_rfl⟩
                            simpa [prefixLE_apply] using this
                          · rfl
                        · intro hc; exact absurd (Finset.mem_univ _) hc
                      · simp only [hu, ↓reduceIte]
                        refine (Finset.sum_eq_zero fun v _ => ?_)
                        split_ifs with h'
                        · exfalso; apply hu; simp only [Prod.mk.injEq] at h' ⊢
                          exact ⟨h'.1, funext fun j => by
                            have := congrFun h'.2 ⟨j.1, le_of_lt j.2⟩
                            simpa [prefixLE_apply, prefixLT_apply,
                              Function.update_of_ne (Fin.ne_of_lt j.2)] using this⟩
                        · rfl
                    have hc_zero : ∀ v : M k1, w_v v = 0 →
                        condMsgGivenY p k1 y₀ (Function.update m k1 v) = 0 := by
                      have hrest0 : ∑ v ∈ Finset.univ.filter (fun v : M k1 => w_v v = 0),
                          condMsgGivenY p k1 y₀ (Function.update m k1 v) = 0 := by
                        have hpart : (∑ v ∈ sAct,
                            condMsgGivenY p k1 y₀ (Function.update m k1 v)) +
                            (∑ v ∈ Finset.univ.filter (fun v : M k1 => w_v v = 0),
                              condMsgGivenY p k1 y₀ (Function.update m k1 v)) =
                            ∑ v : M k1, condMsgGivenY p k1 y₀ (Function.update m k1 v) := by
                          rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
                          exact Finset.sum_congr rfl fun v _ => by
                            by_cases h : w_v v = 0 <;> simp [h]
                        have hact_sum : ∑ v ∈ sAct,
                            condMsgGivenY p k1 y₀ (Function.update m k1 v) = 1 := by
                          rw [← hsum_s]; refine Finset.sum_congr rfl fun v hv => ?_
                          have hceq := hcond_eq v hv
                          simp only [hodd, ↓reduceIte] at hceq; exact hceq.symm
                        linarith
                      intro v hv
                      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
                        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp hrest0 v
                          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
                    simp_rw [divStepB_eq]; rw [Finset.sum_filter]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    by_cases hv : w_v v = 0
                    · simp [hv, hc_zero v hv]
                    · have hmem_s : v ∈ sAct := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                      have hceq := hcond_eq v hmem_s; simp only [hodd, ↓reduceIte] at hceq
                      simp [hceq, hq_ne_of_act v hmem_s]
                have hmean_s : ∑ v ∈ sAct, w_v v * t_v v = 0 := by
                  rw [Finset.sum_congr rfl fun v hv => by rw [hmean_eq v hv]]
                  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_s, one_mul,
                    hkl_eq, sub_self]
                have hrange_s : ∀ v ∈ sAct,
                    -6 * Real.sqrt Δd - Δd ≤ t_v v ∧ t_v v ≤ 6 * Real.sqrt Δd - Δd := by
                  intro v hv
                  set qv : ℝ := condMsgGivenPrefix p k1 (Function.update m k1 v)
                  have hw_ge14 : 1 / 4 ≤ w_v v ∧ w_v v ≤ 3 / 4 := by
                    have hw_pos : 0 < w_v v :=
                      lt_of_le_of_ne (by dsimp [w_v]; positivity)
                        (Ne.symm (Finset.mem_filter.mp hv).2)
                    have hnum_pos : 0 < (margXYPrefixLE p k1 (x₀, y₀,
                        prefixLE (Function.update m k1 v) k1)).toReal := by
                      dsimp [w_v] at hw_pos; exact (div_pos_iff_of_pos_right hden_k_pos).mp hw_pos
                    have hex_mv : ∃ m_v, (x₀, y₀, m_v) ∈ p.support ∧
                        prefixLE m_v k1 = prefixLE (Function.update m k1 v) k1 := by
                      by_contra hall; push Not at hall
                      have hz : (margXYPrefixLE p k1 (x₀, y₀,
                          prefixLE (Function.update m k1 v) k1)).toReal = 0 := by
                        rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
                        refine Finset.sum_eq_zero fun ⟨ux, uy, um⟩ _ => ?_
                        split_ifs with h'
                        · rw [(p.apply_eq_zero_iff _).mpr (by
                            intro hsup; simp only [Prod.mk.injEq] at h'
                            rw [← h'.1, ← h'.2.1] at hsup; exact hall um hsup h'.2.2.symm),
                            ENNReal.toReal_zero]
                        · rfl
                      linarith
                    obtain ⟨m_v, hsup_v, hpeq⟩ := hex_mv
                    have hlt_v : prefixLT m_v k1 = prefixLT (Function.update m k1 v) k1 :=
                      funext fun j => congrFun hpeq ⟨j.1, le_of_lt j.2⟩
                    have hsm' := hsm.2 x₀ y₀ m_v k1 hk1_gt1 hsup_v
                    have hce : condMsgGivenXY p k1 x₀ y₀ m_v = w_v v := by
                      rw [hw_eq v]; simp_rw [condMsgGivenXY_eq_div]; rw [hpeq, hlt_v]
                    rw [hce, abs_le] at hsm'; constructor <;> linarith
                  have hqv_ge14 : 1 / 4 ≤ qv := by
                    have := condMsgGivenPrefix_ge_of_smooth hβ1 hsm hmem hk1_gt1 v; linarith
                  have hqv_sum1 : ∑ u : M k1, condMsgGivenPrefix p k1 (Function.update m k1 u) =
                      1 := by
                    have hpre_pos : 0 < (margPrefixLT p k1 (prefixLT m k1)).toReal := by
                      rw [margPrefixLT_eq_map, PMF.map_apply_toReal]
                      exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
                        ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                          (Finset.mem_univ (x₀, y₀, m))).trans' (by simp))
                    simp_rw [condMsgGivenPrefix_eq_div]; simp_rw [hpre_lt]
                    rw [← Finset.sum_div, div_eq_one_iff_eq hpre_pos.ne']
                    rw [margPrefixLT_eq_map, PMF.map_apply_toReal]
                    simp_rw [margPrefixLE_eq_map, PMF.map_apply_toReal]
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                    by_cases hu : prefixLT m k1 = prefixLT u.2.2 k1
                    · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
                      · have heq : prefixLE (Function.update m k1 (u.2.2 k1)) k1 =
                            prefixLE u.2.2 k1 := by
                          funext j; rcases j with ⟨j1, hj1⟩; dsimp only [prefixLE_apply]
                          by_cases hj : j1 = k1
                          · subst hj; simp
                          · have hlt : j1.val < k1.val := by
                              have : j1.val ≠ k1.val := fun h => hj (Fin.ext h); omega
                            simpa [prefixLT_apply, Function.update_of_ne hj] using
                              congrFun hu ⟨j1, hlt⟩
                        simp [heq]
                      · intro u' _ hu'; split_ifs with h'
                        · exfalso; apply hu'
                          have := congrFun h' ⟨k1, le_rfl⟩; simpa [prefixLE_apply] using this
                        · rfl
                      · intro hc; exact absurd (Finset.mem_univ _) hc
                    · simp only [hu, ↓reduceIte]
                      refine (Finset.sum_eq_zero fun u' _ => ?_)
                      split_ifs with h'
                      · exfalso; apply hu; funext j
                        have := congrFun h' ⟨j.1, le_of_lt j.2⟩
                        simpa [prefixLE_apply, prefixLT_apply,
                          Function.update_of_ne (Fin.ne_of_lt j.2)] using this
                      · rfl
                  have hother : ∃ v' : M k1, v' ≠ v ∧ ∀ u : M k1, u = v ∨ u = v' := by
                    let eB : M k1 ≃ Bool := Equiv.cast (hsm.1 k1 hk1_gt1)
                    refine ⟨eB.symm (!(eB v)), ?_, ?_⟩
                    · intro hc; have := congrArg eB hc; simp at this
                    · intro u
                      have h2 : eB u = eB v ∨ eB u = !(eB v) := by
                        cases eB u <;> cases eB v <;> decide
                      rcases h2 with h | h
                      · exact Or.inl (eB.injective h)
                      · exact Or.inr (eB.injective (by simpa using h))
                  obtain ⟨v', hv'_ne, hall_u⟩ := hother
                  have hw'_eq : w_v v' = 1 - w_v v := by
                    have h2 : ∑ u : M k1, w_v u = w_v v + w_v v' := by
                      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
                        Finset.sum_eq_single v']
                      · intro u hu hne; exfalso
                        rcases hall_u u with rfl | rfl
                        · exact (Finset.mem_erase.mp hu).1 rfl
                        · exact hne rfl
                      · intro hc; exfalso
                        exact hc (Finset.mem_erase.mpr ⟨hv'_ne, Finset.mem_univ _⟩)
                    linarith
                  have hq'_eq : condMsgGivenPrefix p k1 (Function.update m k1 v') = 1 - qv := by
                    have h2 : ∑ u : M k1, condMsgGivenPrefix p k1 (Function.update m k1 u) =
                        qv + condMsgGivenPrefix p k1 (Function.update m k1 v') := by
                      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
                        Finset.sum_eq_single v']
                      · intro u hu hne; exfalso
                        rcases hall_u u with rfl | rfl
                        · exact (Finset.mem_erase.mp hu).1 rfl
                        · exact hne rfl
                      · intro hc; exfalso
                        exact hc (Finset.mem_erase.mpr ⟨hv'_ne, Finset.mem_univ _⟩)
                    linarith
                  have hqv_le34 : qv ≤ 3 / 4 := by
                    have := condMsgGivenPrefix_ge_of_smooth hβ1 hsm hmem hk1_gt1 v'; linarith
                  have hΔd_eq : Δd = w_v v * Real.logb 2 (w_v v / qv) +
                      (1 - w_v v) * Real.logb 2 ((1 - w_v v) / (1 - qv)) := by
                    rw [← hkl_eq, Finset.sum_filter,
                      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
                      Finset.sum_eq_single v']
                    · have hv_ne : w_v v ≠ 0 := (Finset.mem_filter.mp hv).2
                      have hv'_ne0 : w_v v' ≠ 0 := by linarith
                      simp only [hv_ne, hv'_ne0, ne_eq, not_false_eq_true, ↓reduceIte]
                      rw [hw'_eq, hq'_eq]
                    · intro u hu hne; exfalso
                      rcases hall_u u with rfl | rfl
                      · exact (Finset.mem_erase.mp hu).1 rfl
                      · exact hne rfl
                    · intro hc; exfalso
                      exact hc (Finset.mem_erase.mpr ⟨hv'_ne, Finset.mem_univ _⟩)
                  have hdiff : |w_v v - qv| ≤ Real.sqrt Δd := by
                    have hsq := binary_pinsker_sq_le (by linarith : 0 < w_v v)
                      (by linarith : w_v v < 1)
                      (by linarith : 0 < qv) (by linarith : qv < 1)
                    rw [← hΔd_eq] at hsq
                    have h1 := Real.sqrt_le_sqrt hsq
                    rwa [Real.sqrt_sq_eq_abs] at h1
                  have habs := abs_logb_ratio_le_of_smooth hw_ge14.1 hqv_ge14 hdiff
                  rw [abs_le] at habs
                  rw [hmean_eq v hv]; constructor <;> linarith
                have hhoeff := hoeffding_lemma_finset (s := sAct) (w := w_v) (t := t_v)
                  (fun _ _ => by dsimp [w_v]; positivity) hsum_s hmean_s hrange_s lam
                have hwidth :
                    lam ^ 2 * (6 * Real.sqrt Δd - Δd - (-6 * Real.sqrt Δd - Δd)) ^ 2 / 8 =
                    18 * lam ^ 2 * Δd := by
                  have h1 : 6 * Real.sqrt Δd - Δd - (-6 * Real.sqrt Δd - Δd) =
                      12 * Real.sqrt Δd := by ring
                  rw [h1, mul_pow, Real.sq_sqrt hΔd_nn]; ring
                rw [hwidth] at hhoeff
                have hsum_eq_s : ∑ v : M k1, w_v v * Real.exp (lam * t_v v) =
                    ∑ v ∈ sAct, w_v v * Real.exp (lam * t_v v) := by
                  rw [Finset.sum_filter]
                  exact Finset.sum_congr rfl fun v _ => by by_cases h : w_v v = 0 <;> simp [h]
                rw [hsum_eq_s]; exact hhoeff
              · have ht0 : ∀ v : M k1, t_v v = 0 := fun v => by
                  have hfr : k1.val ≤ r x₀ y₀ (Function.update m k1 v) ↔ k1.val ≤ r x₀ y₀ m :=
                    hfront_le k m (Function.update m k1 v) (funext fun j => by
                      have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                      simp [prefixLE_apply, Function.update_of_ne hne]) k1.val (by omega)
                  dsimp [t_v, tVal, stepLog, stepMean]
                  simp only [hfr, hact, ↓reduceIte, sub_self]
                simp_rw [ht0, mul_zero, Real.exp_zero, mul_one, hsum_w]
                exact Real.one_le_exp (by positivity)
          _ = Real.exp (18 * lam ^ 2 * (τ - stoppedDivFrom m k.val)) := by
              rw [← Real.exp_add]; congr 1; ring
    have hih := hind (C - ℓ.val) le_rfl m₀ hmem₀ rfl
    have hk_eq : (⟨C - (C - ℓ.val), by have := ℓ.isLt; omega⟩ : Fin (C + 1)) = ℓ :=
      Fin.ext (by have := ℓ.isLt; dsimp; omega)
    rw [hk_eq] at hih
    have hsd_ℓ : stoppedDivFrom m₀ ℓ.val = 0 :=
      Finset.sum_eq_zero fun i _ => by
        split_ifs with c1 c2 <;>
          first | rfl | (exfalso; have := le_trans c1.2 (min_le_left _ _); omega)
    have htail_ℓ : ∀ m', (∑ i : Fin (C + 1), if ℓ.val < i.val then tVal m' i else 0) =
        ∑ i : Fin (C + 1), tVal m' i := fun m' =>
      Finset.sum_congr rfl fun i _ => by
        by_cases h : ℓ.val < i.val
        · simp [h]
        · simp only [h, ↓reduceIte]; dsimp [tVal, stepLog, stepMean]; simp [h]
    simp_rw [htail_ℓ, hsd_ℓ, sub_zero] at hih
    exact hih.trans_eq (by congr 1; ring)
  have hpos_tail := hmgf (α / (36 * τ))
  have hneg_tail := hmgf (-(α / (36 * τ)))
  have hlam_pos : 0 < α / (36 * τ) := by positivity
  have hopt : 18 * τ * (α / (36 * τ)) ^ 2 - (α / (36 * τ)) * α = -α ^ 2 / (72 * τ) := by
    field_simp [hτ.ne']; ring
  let wCond (m' : Transcript M) : ℝ :=
    (p (x₀, y₀, m')).toReal / (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal
  have hw_nn : ∀ m', 0 ≤ wCond m' := fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have htail_pos :
      (∑ m' : Transcript M,
        if prefixLE m' ℓ = prefixLE m₀ ℓ ∧ α ≤ ∑ i : Fin (C + 1), tVal m' i
        then wCond m' else 0) ≤ Real.exp (-α ^ 2 / (72 * τ)) := by
    have h1 : Real.exp ((α / (36 * τ)) * α) *
        (∑ m' : Transcript M,
          if prefixLE m' ℓ = prefixLE m₀ ℓ ∧ α ≤ ∑ i : Fin (C + 1), tVal m' i
          then wCond m' else 0) ≤ Real.exp (18 * τ * (α / (36 * τ)) ^ 2) := by
      refine le_trans ?_ hpos_tail
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m' _ => ?_
      by_cases hpre : prefixLE m' ℓ = prefixLE m₀ ℓ
      · by_cases ht : α ≤ ∑ i : Fin (C + 1), tVal m' i
        · simp only [hpre, ht, and_self, ↓reduceIte, mul_comm (Real.exp _)]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hlam_pos.le)) (hw_nn m')
        · simp only [hpre, ht, and_false, ↓reduceIte, mul_zero]
          exact mul_nonneg (hw_nn m') (Real.exp_pos _).le
      · simp [hpre]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(α / (36 * τ) * α))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add,
      show -(α / (36 * τ) * α) + 18 * τ * (α / (36 * τ)) ^ 2 = -α ^ 2 / (72 * τ) by
        linarith [hopt]] at h2
    exact h2
  have htail_neg :
      (∑ m' : Transcript M,
        if prefixLE m' ℓ = prefixLE m₀ ℓ ∧ α ≤ -(∑ i : Fin (C + 1), tVal m' i)
        then wCond m' else 0) ≤ Real.exp (-α ^ 2 / (72 * τ)) := by
    have h1 : Real.exp ((α / (36 * τ)) * α) *
        (∑ m' : Transcript M,
          if prefixLE m' ℓ = prefixLE m₀ ℓ ∧ α ≤ -(∑ i : Fin (C + 1), tVal m' i)
          then wCond m' else 0) ≤ Real.exp (18 * τ * (-(α / (36 * τ))) ^ 2) := by
      refine le_trans ?_ hneg_tail
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m' _ => ?_
      by_cases hpre : prefixLE m' ℓ = prefixLE m₀ ℓ
      · by_cases ht : α ≤ -(∑ i : Fin (C + 1), tVal m' i)
        · simp only [hpre, ht, and_self, ↓reduceIte, mul_comm (Real.exp _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw_nn m')
          have := mul_le_mul_of_nonneg_left ht hlam_pos.le; linarith
        · simp only [hpre, ht, and_false, ↓reduceIte, mul_zero]
          exact mul_nonneg (hw_nn m') (Real.exp_pos _).le
      · simp [hpre]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(α / (36 * τ) * α))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add,
      neg_sq, show -(α / (36 * τ) * α) + 18 * τ * (α / (36 * τ)) ^ 2 = -α ^ 2 / (72 * τ) by
        linarith [hopt]] at h2
    exact h2
  have hunion :
      (∑ m' : Transcript M,
        if prefixLE m' ℓ = prefixLE m₀ ℓ ∧ α ≤ |∑ i : Fin (C + 1), tVal m' i|
        then wCond m' else 0) ≤
      (∑ m' : Transcript M,
        if prefixLE m' ℓ = prefixLE m₀ ℓ ∧ α ≤ ∑ i : Fin (C + 1), tVal m' i
        then wCond m' else 0) +
      (∑ m' : Transcript M,
        if prefixLE m' ℓ = prefixLE m₀ ℓ ∧ α ≤ -(∑ i : Fin (C + 1), tVal m' i)
        then wCond m' else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun m' _ => ?_
    by_cases hpre : prefixLE m' ℓ = prefixLE m₀ ℓ
    · by_cases h1 : α ≤ ∑ i : Fin (C + 1), tVal m' i
      · have habs : α ≤ |∑ i : Fin (C + 1), tVal m' i| := h1.trans (le_abs_self _)
        simp only [hpre, h1, habs, and_self, ↓reduceIte]
        split_ifs <;> linarith [hw_nn m']
      · by_cases h2 : α ≤ -(∑ i : Fin (C + 1), tVal m' i)
        · have habs : α ≤ |∑ i : Fin (C + 1), tVal m' i| := h2.trans (neg_le_abs _)
          simp [hpre, h1, h2, habs]
        · have habs : ¬(α ≤ |∑ i : Fin (C + 1), tVal m' i|) := by
            rw [le_abs]; push Not; exact ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
          simp [hpre, h1, h2, habs]
    · simp [hpre]
  have hsum_eq : ∀ m' : Transcript M,
      (∑ i : Fin (C + 1),
        if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ mask i.val then
          Real.logb 2 (condMsgGivenXY p i x₀ y₀ m' / condMsgGivenPrefix p i m')
        else 0) -
      (∑ i : Fin (C + 1),
        if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ mask i.val then
          (if i.val % 2 = 1 then divStepA p x₀ m' i else divStepB p y₀ m' i)
        else 0) =
      ∑ i : Fin (C + 1), tVal m' i := fun m' => by
    dsimp [tVal, stepLog, stepMean]; rw [Finset.sum_sub_distrib]
  simp_rw [hsum_eq]
  dsimp only [wCond] at htail_pos htail_neg hunion
  exact (Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans_le
    (hunion.trans (by linarith))

omit [Fintype X] [Fintype Y] in
/-- Alice (`i` odd) and Bob (`i` even) prefix-conditioned concentration
(`external-info.tex:121`). -/
theorem lemma_divconcentrate_cond_AB [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    (ℓ : Fin (C + 1)) (hℓ : 1 ≤ ℓ.val)
    {r : X → Y → Transcript M → ℕ} (hr : IsFrontier r)
    {x₀ : X} {y₀ : Y} {m₀ : Transcript M} (hmem₀ : (x₀, y₀, m₀) ∈ p.support)
    {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hd_ub : ∀ m', (x₀, y₀, m') ∈ p.support → prefixLE m' ℓ = prefixLE m₀ ℓ →
      ℓ.val ≤ r x₀ y₀ m' ∧
        divCost p x₀ y₀ m' (r x₀ y₀ m') - divCost p x₀ y₀ m' ℓ.val ≤ τ) :
    (∑ m' : Transcript M,
      @ite _ (prefixLE m' ℓ = prefixLE m₀ ℓ ∧
        α ≤ |(∑ i : Fin (C + 1),
            if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ i.val % 2 = 1 then
              Real.logb 2 (condMsgGivenX p i x₀ m' / condMsgGivenPrefix p i m')
            else 0) -
          (divCostA p x₀ m' (r x₀ y₀ m') -
            divCostA p x₀ m' ℓ.val)|) (Classical.propDecidable _) ((p (x₀, y₀,
              m')).toReal / (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal) (0)) ≤
                2 * Real.exp (-α ^ 2 / (72 * τ)) ∧
    (∑ m' : Transcript M,
      @ite _ (prefixLE m' ℓ = prefixLE m₀ ℓ ∧
        α ≤ |(∑ i : Fin (C + 1),
            if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ i.val % 2 = 0 then
              Real.logb 2 (condMsgGivenY p i y₀ m' / condMsgGivenPrefix p i m')
            else 0) -
          (divCostB p y₀ m' (r x₀ y₀ m') -
            divCostB p y₀ m' ℓ.val)|) (Classical.propDecidable _) ((p (x₀, y₀,
              m')).toReal / (margXYPrefixLE p ℓ (x₀, y₀, prefixLE m₀ ℓ)).toReal) (0)) ≤
                2 * Real.exp (-α ^ 2 / (72 * τ)) := by
  classical
  refine ⟨?_, ?_⟩
  · refine le_trans ?_
      (lemma_divconcentrate_cond_mask hp hβ0 hβ1 hsm ℓ hℓ hr hmem₀ hτ hα hd_ub
        (fun n => decide (n % 2 = 1)))
    refine Finset.sum_le_sum fun m' _ => ?_
    by_cases hsup : (x₀, y₀, m') ∈ p.support
    · by_cases hpre : prefixLE m' ℓ = prefixLE m₀ ℓ
      · have hℓ_r := (hd_ub m' hsup hpre).1
        have hlog_eq : (∑ i : Fin (C + 1),
            if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ i.val % 2 = 1 then
              Real.logb 2 (condMsgGivenX p i x₀ m' / condMsgGivenPrefix p i m')
            else 0) =
            ∑ i : Fin (C + 1),
              if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ decide (i.val % 2 = 1) = true then
                Real.logb 2 (condMsgGivenXY p i x₀ y₀ m' / condMsgGivenPrefix p i m')
              else 0 := Finset.sum_congr rfl fun i _ => by
          simp only [decide_eq_true_eq]
          split_ifs with h
          · have hc := hp.condMsgGivenXY_eq (by omega : 0 < i.val) hsup
            simp only [h.2.2, ↓reduceIte] at hc
            rw [hc]
          · rfl
        have hd_eq : divCostA p x₀ m' (r x₀ y₀ m') - divCostA p x₀ m' ℓ.val =
            ∑ i : Fin (C + 1),
              if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ decide (i.val % 2 = 1) = true then
                (if i.val % 2 = 1 then divStepA p x₀ m' i else divStepB p y₀ m' i)
              else 0 := by
          dsimp [divCostA_eq]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [decide_eq_true_eq]
          by_cases hlt2 : i.val < 2
          · have h1 : ¬(ℓ.val < i.val) := by omega
            have h2 : ¬(2 ≤ i.val) := by omega
            simp [h1, h2]
          · have hge2 : 2 ≤ i.val := by omega
            by_cases hleℓ : i.val ≤ ℓ.val
            · have h1 : ¬(ℓ.val < i.val) := by omega
              have hle_r : i.val ≤ r x₀ y₀ m' := le_trans hleℓ hℓ_r
              simp [h1, hge2, hleℓ, hle_r]
            · have hgtℓ : ℓ.val < i.val := by omega
              by_cases hle_r : i.val ≤ r x₀ y₀ m'
              · by_cases ho : i.val % 2 = 1
                · simp [hgtℓ, hge2, hleℓ, hle_r, ho]
                · simp [ho]
              · simp [hle_r, hleℓ]
        rw [hlog_eq, hd_eq]
      · simp only [hpre, false_and, ↓reduceIte, le_rfl]
    · have hp0 : (p (x₀, y₀, m')).toReal = 0 := by
        rw [(p.apply_eq_zero_iff _).mpr hsup, ENNReal.toReal_zero]
      simp only [hp0, zero_div, ite_self, le_rfl]
  · refine le_trans ?_
      (lemma_divconcentrate_cond_mask hp hβ0 hβ1 hsm ℓ hℓ hr hmem₀ hτ hα hd_ub
        (fun n => decide (n % 2 = 0)))
    refine Finset.sum_le_sum fun m' _ => ?_
    by_cases hsup : (x₀, y₀, m') ∈ p.support
    · by_cases hpre : prefixLE m' ℓ = prefixLE m₀ ℓ
      · have hℓ_r := (hd_ub m' hsup hpre).1
        have hlog_eq : (∑ i : Fin (C + 1),
            if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ i.val % 2 = 0 then
              Real.logb 2 (condMsgGivenY p i y₀ m' / condMsgGivenPrefix p i m')
            else 0) =
            ∑ i : Fin (C + 1),
              if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ decide (i.val % 2 = 0) = true then
                Real.logb 2 (condMsgGivenXY p i x₀ y₀ m' / condMsgGivenPrefix p i m')
              else 0 := Finset.sum_congr rfl fun i _ => by
          simp only [decide_eq_true_eq]
          split_ifs with h
          · have hc := hp.condMsgGivenXY_eq (by omega : 0 < i.val) hsup
            have hodd : i.val % 2 ≠ 1 := by omega
            simp only [hodd, ↓reduceIte] at hc
            rw [hc]
          · rfl
        have hd_eq : divCostB p y₀ m' (r x₀ y₀ m') - divCostB p y₀ m' ℓ.val =
            ∑ i : Fin (C + 1),
              if ℓ.val < i.val ∧ i.val ≤ r x₀ y₀ m' ∧ decide (i.val % 2 = 0) = true then
                (if i.val % 2 = 1 then divStepA p x₀ m' i else divStepB p y₀ m' i)
              else 0 := by
          dsimp [divCostB_eq]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [decide_eq_true_eq]
          by_cases hlt2 : i.val < 2
          · have h1 : ¬(ℓ.val < i.val) := by omega
            have h2 : ¬(2 ≤ i.val) := by omega
            simp [h1, h2]
          · have hge2 : 2 ≤ i.val := by omega
            by_cases hleℓ : i.val ≤ ℓ.val
            · have h1 : ¬(ℓ.val < i.val) := by omega
              have hle_r : i.val ≤ r x₀ y₀ m' := le_trans hleℓ hℓ_r
              simp [h1, hge2, hleℓ, hle_r]
            · have hgtℓ : ℓ.val < i.val := by omega
              by_cases hle_r : i.val ≤ r x₀ y₀ m'
              · by_cases hev : i.val % 2 = 0
                · simp [hgtℓ, hge2, hleℓ, hle_r, hev]
                · simp [hev]
              · simp [hle_r, hleℓ]
        rw [hlog_eq, hd_eq]
      · simp only [hpre, false_and, ↓reduceIte, le_rfl]
    · have hp0 : (p (x₀, y₀, m')).toReal = 0 := by
        rw [(p.apply_eq_zero_iff _).mpr hsup, ENNReal.toReal_zero]
      simp only [hp0, zero_div, ite_self, le_rfl]

end DivConcentrateCond

end Papers.arxiv_2312_03076
