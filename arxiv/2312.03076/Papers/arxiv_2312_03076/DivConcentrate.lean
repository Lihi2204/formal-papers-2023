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
# Divergence Cost Concentration for Smooth Protocols

This module formalizes Section 7.2 (`sim-analysis-2.tex:299-382`) of Iyer and Rao, *XOR Lemmas for
Communication via Marginal Information* (arXiv:2312.03076):

* `divCostA`, `divCostB`, `divCost` (`sim-analysis-2.tex:300-304`): per-party and total cumulative
  divergence costs along a transcript prefix.
* `divCostA_step_le`, `divCostB_step_le` (`eqn:smoothness`): for a $\beta$-smooth protocol
  ($\beta \le 1/4$), each step increases $d^A$ or $d^B$ by at most $12 \beta$.
* `IsFrontier`, `badFrontier`, `badFrontierA`, `badFrontierB` (`badfrontiers`).
* `lemma_divconcentrate` (`divconcentrate`, `sim-analysis-2.tex:338-341`): Hoeffding–Azuma
  martingale concentration of the log-likelihood ratio around the divergence cost along any
  frontier with $d_{r(xym)}(xym) \le \tau$.
-/


public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section DivConcentrate

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
/-- **Lemma (`divconcentrate`, `sim-analysis-2.tex:338-341`)**:
Let `p` be a `β`-smooth (`0 < β ≤ 1/4`) `C`-message bit-by-bit protocol distribution, and let `r`
be a frontier such that `d_{r(xym)}(x, y, m) ≤ τ` (`τ > 0`) for all `(x, y, m) ∈ p.support`.
Then for all `α > 0`,
`p(F_{r, α}), p(F^A_{r, α}), p(F^B_{r, α}) ≤ 2 * exp(-α^2 / (72 * τ))`. -/
theorem lemma_divconcentrate [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (_hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {r : X → Y → Transcript M → ℕ} (hr : IsFrontier r)
    {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hd_ub : ∀ x y m, (x, y, m) ∈ p.support → divCost p x y m (r x y m) ≤ τ) :
    (p.toOuterMeasure (badFrontier p r α)).toReal ≤ 2 * Real.exp (-α ^ 2 / (72 * τ)) ∧
    (p.toOuterMeasure (badFrontierA p r α)).toReal ≤ 2 * Real.exp (-α ^ 2 / (72 * τ)) ∧
    (p.toOuterMeasure (badFrontierB p r α)).toReal ≤ 2 * Real.exp (-α ^ 2 / (72 * τ)) := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  -- Stopped divergence cost `d_{min(k, r(x,y,m))}(x, y, m)`, which equals `0` at `k = 1`,
  -- equals `divCost p x y m (r x y m) ≤ τ` at `k = C`, and depends only on `prefixLE m k`!
  let stoppedDiv (x : X) (y : Y) (m : Transcript M) (k : ℕ) : ℝ :=
    ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ min k (r x y m) then
      (if i.val % 2 = 1 then divStepA p x m i else divStepB p y m i) else 0
  have hgen : ∀ (mask : ℕ → Bool),
      (p.toOuterMeasure { t | α ≤ |(∑ i : Fin (C + 1),
          if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ mask i.val then
            Real.logb 2 (condMsgGivenXY p i t.1 t.2.1 t.2.2 /
              condMsgGivenPrefix p i t.2.2) else 0) -
          (∑ i : Fin (C + 1),
            if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ mask i.val then
              (if i.val % 2 = 1 then divStepA p t.1 t.2.2 i else divStepB p t.2.1 t.2.2 i)
            else 0)| }).toReal ≤
        2 * Real.exp (-α ^ 2 / (72 * τ)) := by
    intro mask
    let stepLog (x : X) (y : Y) (m : Transcript M) (i : Fin (C + 1)) : ℝ :=
      if 2 ≤ i.val ∧ i.val ≤ r x y m ∧ mask i.val then
        Real.logb 2 (condMsgGivenXY p i x y m / condMsgGivenPrefix p i m)
      else 0
    let stepMean (x : X) (y : Y) (m : Transcript M) (i : Fin (C + 1)) : ℝ :=
      if 2 ≤ i.val ∧ i.val ≤ r x y m ∧ mask i.val then
        (if i.val % 2 = 1 then divStepA p x m i else divStepB p y m i)
      else 0
    let tVal (x : X) (y : Y) (m : Transcript M) (i : Fin (C + 1)) : ℝ :=
      stepLog x y m i - stepMean x y m i
    -- Frontier invariance: if `prefixLE m' k = prefixLE m k`, then for `j ≤ k + 1`:
    -- `j ≤ r x y m' ↔ j ≤ r x y m`!
    have hfront_le : ∀ (k : Fin (C + 1)) (x : X) (y : Y) (m m' : Transcript M),
        prefixLE m' k = prefixLE m k → ∀ j : ℕ, j ≤ k.val + 1 → (j ≤ r x y m' ↔ j ≤ r x y m) := by
      intro k x y m m' hpre j hj
      have hlt_imp : ∀ m₁ m₂ : Transcript M, prefixLE m₁ k = prefixLE m₂ k →
          r x y m₁ ≤ k.val → r x y m₁ = r x y m₂ := fun m₁ m₂ hpr hr1 =>
        hr.2 x y m₁ m₂ fun l hl => by
          have hl' : l.val ≤ k.val := le_trans hl (le_trans (min_le_left _ _) hr1)
          exact congrFun hpr ⟨l, hl'⟩
      constructor
      · intro h1; by_contra h2; push Not at h2
        have h3 : r x y m ≤ k.val := by omega
        have := (hlt_imp m m' hpre.symm h3).symm; omega
      · intro h1; by_contra h2; push Not at h2
        have h3 : r x y m' ≤ k.val := by omega
        have := hlt_imp m' m hpre h3; omega
    -- Also `divStepA`/`divStepB` at `i` depend only on `prefixLT m i`.
    have hdivA_pre : ∀ (x : X) (m m' : Transcript M) (i : Fin (C + 1)),
        prefixLT m' i = prefixLT m i → divStepA p x m' i = divStepA p x m i := by
      intro x m m' i hpre; simp_rw [divStepA_eq]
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
      have h1 : condMsgGivenX p i x (Function.update m' i v) =
          condMsgGivenX p i x (Function.update m i v) := by
        simp_rw [condMsgGivenX_eq_div]; rw [hle_eq, hlt_eq]
      have h2 : condMsgGivenPrefix p i (Function.update m' i v) =
          condMsgGivenPrefix p i (Function.update m i v) := by
        simp_rw [condMsgGivenPrefix_eq_div]; rw [hle_eq, hlt_eq]
      rw [h1, h2]
    have hdivB_pre : ∀ (y : Y) (m m' : Transcript M) (i : Fin (C + 1)),
        prefixLT m' i = prefixLT m i → divStepB p y m' i = divStepB p y m i := by
      intro y m m' i hpre; simp_rw [divStepB_eq]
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
      have h1 : condMsgGivenY p i y (Function.update m' i v) =
          condMsgGivenY p i y (Function.update m i v) := by
        simp_rw [condMsgGivenY_eq_div]; rw [hle_eq, hlt_eq]
      have h2 : condMsgGivenPrefix p i (Function.update m' i v) =
          condMsgGivenPrefix p i (Function.update m i v) := by
        simp_rw [condMsgGivenPrefix_eq_div]; rw [hle_eq, hlt_eq]
      rw [h1, h2]
    -- Backward induction on `n = 0..C` with `k = C - n`!
    have hmgf : ∀ (lam : ℝ),
        (∑ t : X × Y × Transcript M, (p t).toReal *
          Real.exp (lam * ∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i)) ≤
        Real.exp (18 * τ * lam ^ 2) := by
      intro lam
      have hind : ∀ (n : ℕ) (hn : n ≤ C),
          let k : Fin (C + 1) := ⟨C - n, by omega⟩
          ∀ (x : X) (y : Y) (m : Transcript M),
            (x, y, m) ∈ p.support →
            (∑ m' : Transcript M,
              if prefixLE m' k = prefixLE m k then
                ((p (x, y, m')).toReal / (margXYPrefixLE p k (x, y, prefixLE m k)).toReal) *
                  Real.exp (lam * ∑ i : Fin (C + 1), if k.val < i.val then tVal x y m' i else 0)
              else 0) ≤
            Real.exp (18 * lam ^ 2 * (τ - stoppedDiv x y m k.val)) := by
        intro n
        induction n with
        | zero =>
          intro _ k x y m hmem
          have hk_eq : k.val = C := by dsimp [k]
          have hsum_tail : ∀ m', (∑ i : Fin (C + 1), if k.val < i.val then tVal x y m' i else 0) =
            0 :=
            fun m' => Finset.sum_eq_zero fun i _ => by
              rw [hk_eq]; simp [not_lt.mpr (Nat.le_of_lt_succ i.isLt)]
          simp_rw [hsum_tail, mul_zero, Real.exp_zero, mul_one]
          have hiff : ∀ m' : Transcript M, prefixLE m' k = prefixLE m k ↔ m' = m := fun m' => by
            constructor
            · intro h; funext j; exact congrFun h ⟨j, by rw [hk_eq]; exact Nat.le_of_lt_succ j.isLt⟩
            · rintro rfl; rfl
          have hsum1 : (∑ m' : Transcript M,
              if prefixLE m' k = prefixLE m k then
                (p (x, y, m')).toReal / (margXYPrefixLE p k (x, y, prefixLE m k)).toReal
              else 0) = 1 := by
            simp_rw [hiff]; rw [Finset.sum_ite_eq' Finset.univ m]; simp only [Finset.mem_univ,
              ↓reduceIte]
            have hm_eq : (margXYPrefixLE p k (x, y, prefixLE m k)).toReal =
              (p (x, y, m)).toReal := by
              rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type,
                Finset.sum_eq_single x]
              · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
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
          have hsd : stoppedDiv x y m k.val = divCost p x y m (r x y m) := by
            dsimp [stoppedDiv, divCost_eq, divCostA_eq, divCostB_eq]
            rw [hk_eq, min_eq_right (hr.1 x y m).2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : 2 ≤ i.val
            · by_cases h2 : i.val ≤ r x y m
              · by_cases ho : i.val % 2 = 1
                · simp [h1, h2, ho]
                · have he : i.val % 2 = 0 := by omega
                  simp [h1, h2, he]
              · simp [h2]
            · simp [h1]
          rw [hsd]
          exact Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr (hd_ub x y m hmem)))
        | succ n ih =>
          intro hn k x y m hmem
          let k1 : Fin (C + 1) := ⟨C - n, by omega⟩
          have hk1_val : k1.val = k.val + 1 := by dsimp [k, k1]; omega
          have hden_k_pos : 0 < (margXYPrefixLE p k (x, y, prefixLE m k)).toReal := by
            rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
            exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
              ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ (x,
                y, m))).trans' (by simp))
          -- Partition `m'` with `prefixLE m' k = prefixLE m k` by `v = m' k1`!
          rw [← Finset.sum_fiberwise_of_maps_to (g :=
            fun m' : Transcript M => m' k1) (fun _ _ => Finset.mem_univ _)]
          -- Compute `Δd` at step `k1` (depends only on `prefixLE m k`)!
          let Δd : ℝ := if 2 ≤ k1.val ∧ k1.val ≤ r x y m then
              (if k1.val % 2 = 1 then divStepA p x m k1 else divStepB p y m k1) else 0
          have hΔd_nn : 0 ≤ Δd := by
            dsimp [Δd]; split_ifs
            · exact divStepA_nonneg p x m k1
            · exact divStepB_nonneg p y m k1
            · exact le_rfl
          -- Bound each fiber `v : M k1` by `w_v * exp(lam * t_v) * exp(18 * lam^2 * (τ - stoppedDiv
          -- ... k - Δd))`!
          let w_v (v : M k1) : ℝ :=
            (margXYPrefixLE p k1 (x, y, prefixLE (Function.update m k1 v) k1)).toReal /
            (margXYPrefixLE p k (x, y, prefixLE m k)).toReal
          let t_v (v : M k1) : ℝ := tVal x y (Function.update m k1 v) k1
          have hfiber_ub : ∀ v : M k1,
              (∑ m' ∈ Finset.univ.filter (fun m' : Transcript M => m' k1 = v),
                if prefixLE m' k = prefixLE m k then
                  ((p (x, y, m')).toReal / (margXYPrefixLE p k (x, y, prefixLE m k)).toReal) *
                    Real.exp (lam * ∑ i : Fin (C + 1), if k.val < i.val then tVal x y m' i else 0)
                else 0) ≤
              w_v v * Real.exp (lam * t_v v) *
                Real.exp (18 * lam ^ 2 * (τ - stoppedDiv x y m k.val - Δd)) := by
            intro v
            by_cases hmv : (margXYPrefixLE p k1 (x, y,
              prefixLE (Function.update m k1 v) k1)).toReal = 0
            · -- Fiber has zero mass!
              have h0 : ∀ m' ∈ Finset.univ.filter (fun m' : Transcript M => m' k1 = v),
                  (if prefixLE m' k = prefixLE m k then
                    ((p (x, y, m')).toReal / (margXYPrefixLE p k (x, y, prefixLE m k)).toReal) *
                      Real.exp (lam * ∑ i : Fin (C + 1), if k.val < i.val then tVal x y m' i else 0)
                  else 0) = 0 := fun m' hm' => by
                split_ifs with hpre
                · have hp0 : (p (x, y, m')).toReal = 0 := by
                    have hle : (p (x, y, m')).toReal ≤
                        (margXYPrefixLE p k1 (x, y,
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
                        (Finset.mem_univ (x, y, m'))).trans' (by simp [hpeq])
                    linarith [ENNReal.toReal_nonneg (a := p (x, y, m'))]
                  simp [hp0]
                · rfl
              rw [Finset.sum_eq_zero h0]; dsimp [w_v]; rw [hmv, zero_div, zero_mul, zero_mul]
            · -- Positive fiber mass: pick witness `m_v ∈ p.support`!
              have hden_v_pos : 0 < (margXYPrefixLE p k1 (x, y,
                prefixLE (Function.update m k1 v) k1)).toReal :=
                lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hmv)
              have hex_mv : ∃ m_v : Transcript M, (x, y, m_v) ∈ p.support ∧
                  prefixLE m_v k1 = prefixLE (Function.update m k1 v) k1 := by
                by_contra hall; push Not at hall
                have hz : (margXYPrefixLE p k1 (x, y,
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
              -- Relate `stoppedDiv x y m_v k1.val` to `stoppedDiv x y m k.val + Δd`!
              have hsd_step : stoppedDiv x y m_v k1.val = stoppedDiv x y m k.val + Δd := by
                dsimp [stoppedDiv, Δd]
                -- Split off `k1` from the sum!
                have hsplit : ∀ i : Fin (C + 1),
                    (if 2 ≤ i.val ∧ i.val ≤ min k1.val (r x y m_v) then
                      (if i.val % 2 = 1 then divStepA p x m_v i else divStepB p y m_v i) else 0) =
                    (if 2 ≤ i.val ∧ i.val ≤ min k.val (r x y m) then
                      (if i.val % 2 = 1 then divStepA p x m i else divStepB p y m i) else 0) +
                    (if i = k1 then
                      if 2 ≤ k1.val ∧ k1.val ≤ r x y m then
                        (if k1.val % 2 = 1 then divStepA p x m k1 else divStepB p y m k1) else 0
                     else 0) := fun i => by
                  by_cases hik : i = k1
                  · subst hik
                    have hnot : ¬ (k1.val ≤ min k.val (r x y m)) := by
                      intro h; have := le_trans h (min_le_left _ _); omega
                    have hiff_r : k1.val ≤ min k1.val (r x y m_v) ↔ k1.val ≤ r x y m := by
                      rw [le_min_iff]
                      have hfr := hfront_le k x y m m_v hpre_v_k k1.val (by omega)
                      exact ⟨fun h => hfr.mp h.2, fun h => ⟨le_rfl, hfr.mpr h⟩⟩
                    have hlt_eq : prefixLT m_v k1 = prefixLT m k1 := funext fun j =>
                      congrFun hpre_v_k ⟨j.1, by have := j.2; omega⟩
                    simp only [hnot, and_false, ↓reduceIte, zero_add, hiff_r,
                      hdivA_pre x m m_v k1 hlt_eq, hdivB_pre y m m_v k1 hlt_eq]
                  · simp only [hik, ↓reduceIte, add_zero]
                    by_cases hle_k : i.val ≤ k.val
                    · have hiff_r : i.val ≤ r x y m_v ↔ i.val ≤ r x y m :=
                        hfront_le k x y m m_v hpre_v_k i.val (by omega)
                      have hmin : (i.val ≤ min k1.val (r x y m_v)) ↔
                        (i.val ≤ min k.val (r x y m)) := by
                        simp only [le_min_iff, hiff_r]; omega
                      have hlt_eq : prefixLT m_v i = prefixLT m i := funext fun j =>
                        congrFun hpre_v_k ⟨j.1, by have := j.2; omega⟩
                      simp only [hmin, hdivA_pre x m m_v i hlt_eq, hdivB_pre y m m_v i hlt_eq]
                    · have hne_k1 : i.val ≠ k1.val := fun h => hik (Fin.ext h)
                      have h1 : ¬ (i.val ≤ min k1.val (r x y m_v)) := fun h => by
                        have := le_trans h (min_le_left _ _); omega
                      have h2 : ¬ (i.val ≤ min k.val (r x y m)) := fun h => by
                        have := le_trans h (min_le_left _ _); omega
                      simp [h1, h2]
                simp_rw [hsplit]
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k1]
                simp
              -- Apply `ih` to `m_v`!
              have hih := ih (by omega) x y m_v hsup_v
              dsimp only at hih
              have hrewrite_fiber :
                  (∑ m' ∈ Finset.univ.filter (fun m' : Transcript M => m' k1 = v),
                    if prefixLE m' k = prefixLE m k then
                      ((p (x, y, m')).toReal / (margXYPrefixLE p k (x, y, prefixLE m k)).toReal) *
                        Real.exp (lam * ∑ i : Fin (C +
                          1), if k.val < i.val then tVal x y m' i else 0)
                    else 0) =
                  w_v v * Real.exp (lam * t_v v) *
                    (∑ m' : Transcript M,
                      if prefixLE m' k1 = prefixLE m_v k1 then
                        ((p (x, y, m')).toReal / (margXYPrefixLE p k1 (x, y,
                          prefixLE m_v k1)).toReal) *
                          Real.exp (lam * ∑ i : Fin (C +
                            1), if k1.val < i.val then tVal x y m' i else 0)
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
                  -- Show `tVal x y m' k1 = t_v v` and split `∑_{i > k} = tVal ... k1 + ∑_{i > k1}`!
                  have ht_eq : tVal x y m' k1 = t_v v := by
                    dsimp [t_v, tVal, stepLog, stepMean]
                    have hfr : k1.val ≤ r x y m' ↔ k1.val ≤ r x y (Function.update m k1 v) := by
                      have h1 := hfront_le k x y m m' hpair.2 k1.val (by omega)
                      have h2 := hfront_le k x y m (Function.update m k1 v)
                        (funext fun j => by
                          have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                          simp [prefixLE_apply, Function.update_of_ne hne]) k1.val (by omega)
                      exact h1.trans h2.symm
                    have hle_eq : prefixLE m' k1 = prefixLE (Function.update m k1 v) k1 :=
                      hcond.trans hpre_v
                    have hlt_eq : prefixLT m' k1 = prefixLT (Function.update m k1 v) k1 :=
                      funext fun j => congrFun hle_eq ⟨j.1, le_of_lt j.2⟩
                    have hc1 : condMsgGivenXY p k1 x y m' =
                      condMsgGivenXY p k1 x y (Function.update m k1 v) := by
                      simp_rw [condMsgGivenXY_eq_div]; rw [hle_eq, hlt_eq]
                    have hc2 : condMsgGivenPrefix p k1 m' =
                      condMsgGivenPrefix p k1 (Function.update m k1 v) := by
                      simp_rw [condMsgGivenPrefix_eq_div]; rw [hle_eq, hlt_eq]
                    rw [hdivA_pre x (Function.update m k1 v) m' k1 hlt_eq,
                      hdivB_pre y (Function.update m k1 v) m' k1 hlt_eq, hc1, hc2]
                    simp [hfr]
                  have htail_split : (∑ i : Fin (C +
                    1), if k.val < i.val then tVal x y m' i else 0) =
                      tVal x y m' k1 + ∑ i : Fin (C +
                        1), if k1.val < i.val then tVal x y m' i else 0 := by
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
                · have hnot : ¬ (m' k1 = v ∧ prefixLE m' k = prefixLE m k) := mt hiff_pre.mp hcond
                  by_cases h1 : m' k1 = v
                  · have h2 : prefixLE m' k ≠ prefixLE m k := fun hc => hnot ⟨h1, hc⟩
                    simp [hcond, h1, h2]
                  · simp [hcond, h1]
              rw [hsd_step, ← sub_sub] at hih
              rw [hrewrite_fiber]
              refine mul_le_mul_of_nonneg_left hih (by dsimp [w_v]; positivity)
          calc
            _ ≤ ∑ v : M k1, w_v v * Real.exp (lam * t_v v) *
                  Real.exp (18 * lam ^ 2 * (τ - stoppedDiv x y m k.val - Δd)) :=
                Finset.sum_le_sum fun v _ => hfiber_ub v
            _ = (∑ v : M k1, w_v v * Real.exp (lam * t_v v)) *
                  Real.exp (18 * lam ^ 2 * (τ - stoppedDiv x y m k.val - Δd)) := by
                    rw [← Finset.sum_mul]
            _ ≤ Real.exp (18 * lam ^ 2 * Δd) *
                  Real.exp (18 * lam ^ 2 * (τ - stoppedDiv x y m k.val - Δd)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                -- Apply `hoeffding_lemma_finset` to `w_v, t_v`!
                have hsum_w : ∑ v : M k1, w_v v = 1 := by
                  dsimp [w_v]; rw [← Finset.sum_div, div_eq_one_iff_eq hden_k_pos.ne']
                  simp_rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                  by_cases hu : (x, y, prefixLE m k) = (u.1, u.2.1, prefixLE u.2.2 k)
                  · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
                    · have heq : (x, y, prefixLE (Function.update m k1 (u.2.2 k1)) k1) =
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
                by_cases hact : 2 ≤ k1.val ∧ k1.val ≤ r x y m ∧ mask k1.val
                · -- Active step: apply `hoeffding_lemma_finset` on
                  -- `s := Finset.univ.filter (fun v => w_v v ≠ 0)`!
                  let sAct : Finset (M k1) := Finset.univ.filter fun v => w_v v ≠ 0
                  have hsum_s : ∑ v ∈ sAct, w_v v = 1 := by
                    rw [Finset.sum_filter, ← hsum_w]
                    exact Finset.sum_congr rfl fun v _ => by by_cases h : w_v v = 0 <;> simp [h]
                  -- For every `v ∈ sAct`, `w_v v = condMsgGivenXY p k1 x y (update m k1 v)`,
                  -- `|logb 2 (w_v v / q_v v)| ≤ 6 * √Δd`, and `∑ w_v v * t_v v = 0`!
                  have hw_eq : ∀ v : M k1, w_v v =
                    condMsgGivenXY p k1 x y (Function.update m k1 v) := fun v => by
                    dsimp [w_v, condMsgGivenXY_eq_div]; congr 1
                    rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply_toReal,
                      PMF.map_apply_toReal]
                    refine Finset.sum_congr rfl fun u _ => ?_
                    have hiff : ((x, y, prefixLT (Function.update m k1 v) k1) =
                      (u.1, u.2.1, prefixLT u.2.2 k1)) ↔
                        ((x, y, prefixLE m k) = (u.1, u.2.1, prefixLE u.2.2 k)) := by
                      simp only [Prod.mk.injEq]; constructor
                      · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, funext fun j => ?_⟩
                        have := congrFun h3 ⟨j.1, by have := j.2; omega⟩
                        have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                        simpa [prefixLT_apply, prefixLE_apply, Function.update_of_ne hne] using this
                      · rintro ⟨h1, h2, h3⟩; refine ⟨h1, h2, funext fun j => ?_⟩
                        have := congrFun h3 ⟨j.1, by have := j.2; omega⟩
                        have hne : j.1 ≠ k1 := Fin.ne_of_lt j.2
                        simpa [prefixLT_apply, prefixLE_apply, Function.update_of_ne hne] using this
                    by_cases h : (x, y, prefixLE m k) =
                      (u.1, u.2.1, prefixLE u.2.2 k) <;> simp [h, hiff]
                  have hfr_v : ∀ v : M k1, k1.val ≤ r x y (Function.update m k1 v) := fun v =>
                    (hfront_le k x y m (Function.update m k1 v) (funext fun j => by
                      have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                      simp [prefixLE_apply,
                        Function.update_of_ne hne]) k1.val (by omega)).mpr hact.2.1
                  have hpre_lt : ∀ v : M k1, prefixLT (Function.update m k1 v) k1 =
                    prefixLT m k1 := fun v =>
                    funext fun j => by simp [prefixLT_apply,
                      Function.update_of_ne (Fin.ne_of_lt j.2)]
                  have hmean_eq : ∀ v ∈ sAct, t_v v =
                      Real.logb 2 (w_v v / condMsgGivenPrefix p k1 (Function.update m k1 v)) -
                        Δd := fun v _ => by
                    dsimp [t_v, tVal, stepLog, stepMean, Δd]
                    simp only [hact.1, hfr_v v, hact.2.1, hact.2.2, and_self, ↓reduceIte,
                      hdivA_pre x m _ k1 (hpre_lt v), hdivB_pre y m _ k1 (hpre_lt v), hw_eq v]
                  have hkl_eq : ∑ v ∈ sAct,
                    w_v v * Real.logb 2 (w_v v /
                      condMsgGivenPrefix p k1 (Function.update m k1 v)) = Δd := by
                    have hcond_eq : ∀ v ∈ sAct,
                        w_v v = if k1.val % 2 =
                          1 then condMsgGivenX p k1 x (Function.update m k1 v)
                                else condMsgGivenY p k1 y (Function.update m k1 v) :=
                                  fun v hv => by
                      have hw_pos : 0 < w_v v :=
                        lt_of_le_of_ne (by dsimp [w_v]; positivity)
                          (Ne.symm (Finset.mem_filter.mp hv).2)
                      have hnum_pos : 0 < (margXYPrefixLE p k1 (x, y,
                        prefixLE (Function.update m k1 v) k1)).toReal := by
                        dsimp [w_v] at hw_pos
                        exact (div_pos_iff_of_pos_right hden_k_pos).mp hw_pos
                      have hex_mv : ∃ m_v, (x, y, m_v) ∈ p.support ∧
                        prefixLE m_v k1 = prefixLE (Function.update m k1 v) k1 := by
                        by_contra hall; push Not at hall
                        have hz : (margXYPrefixLE p k1 (x, y,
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
                      have h2 : condMsgGivenXY p k1 x y m_v =
                        condMsgGivenXY p k1 x y (Function.update m k1 v) := by
                        simp_rw [condMsgGivenXY_eq_div]; rw [hpeq, hlt_v]
                      have h3 : condMsgGivenX p k1 x m_v =
                        condMsgGivenX p k1 x (Function.update m k1 v) := by
                        simp_rw [condMsgGivenX_eq_div]; rw [hpeq, hlt_v]
                      have h4 : condMsgGivenY p k1 y m_v =
                        condMsgGivenY p k1 y (Function.update m k1 v) := by
                        simp_rw [condMsgGivenY_eq_div]; rw [hpeq, hlt_v]
                      rw [← h2, h1, h3, h4]
                    have hq_ne_of_act : ∀ v ∈ sAct,
                        condMsgGivenPrefix p k1 (Function.update m k1 v) ≠ 0 := fun v _ => by
                      have hge := condMsgGivenPrefix_ge_of_smooth hβ1 hsm hmem hact.1 v; linarith
                    dsimp [Δd]; simp only [hact.1, hact.2.1, and_self, ↓reduceIte]
                    split_ifs with hodd
                    · have hsum_c : ∑ v : M k1, condMsgGivenX p k1 x (Function.update m k1 v) =
                      1 := by
                        have hden_pos : 0 < (margXPrefixLT p k1 (x, prefixLT m k1)).toReal := by
                          rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
                          exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
                            ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                              (Finset.mem_univ (x, y, m))).trans' (by simp))
                        simp_rw [condMsgGivenX_eq_div]; simp_rw [hpre_lt]; rw [← Finset.sum_div,
                          div_eq_one_iff_eq hden_pos.ne']
                        rw [margXPrefixLT_eq_map,
                          PMF.map_apply_toReal]; simp_rw [margXPrefixLE_eq_map,
                          PMF.map_apply_toReal]
                        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                        by_cases hu : (x, prefixLT m k1) = (u.1, prefixLT u.2.2 k1)
                        · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
                          · have heq : (x, prefixLE (Function.update m k1 (u.2.2 k1)) k1) =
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
                          condMsgGivenX p k1 x (Function.update m k1 v) = 0 := by
                        have hrest0 : ∑ v ∈ Finset.univ.filter (fun v : M k1 => w_v v = 0),
                            condMsgGivenX p k1 x (Function.update m k1 v) = 0 := by
                          have hpart : (∑ v ∈ sAct,
                              condMsgGivenX p k1 x (Function.update m k1 v)) +
                              (∑ v ∈ Finset.univ.filter (fun v : M k1 => w_v v = 0),
                                condMsgGivenX p k1 x (Function.update m k1 v)) =
                              ∑ v : M k1, condMsgGivenX p k1 x (Function.update m k1 v) := by
                            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
                            exact Finset.sum_congr rfl fun v _ => by
                              by_cases h : w_v v = 0 <;> simp [h]
                          have hact_sum : ∑ v ∈ sAct,
                              condMsgGivenX p k1 x (Function.update m k1 v) = 1 := by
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
                    · have hsum_c : ∑ v : M k1, condMsgGivenY p k1 y (Function.update m k1 v) =
                          1 := by
                        have hden_pos : 0 < (margYPrefixLT p k1 (y, prefixLT m k1)).toReal := by
                          rw [margYPrefixLT_eq_map, PMF.map_apply_toReal]
                          exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
                            ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                              (Finset.mem_univ (x, y, m))).trans' (by simp))
                        simp_rw [condMsgGivenY_eq_div]; simp_rw [hpre_lt]; rw [← Finset.sum_div,
                          div_eq_one_iff_eq hden_pos.ne']
                        rw [margYPrefixLT_eq_map,
                          PMF.map_apply_toReal]; simp_rw [margYPrefixLE_eq_map,
                          PMF.map_apply_toReal]
                        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                        by_cases hu : (y, prefixLT m k1) = (u.2.1, prefixLT u.2.2 k1)
                        · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 k1)]
                          · have heq : (y, prefixLE (Function.update m k1 (u.2.2 k1)) k1) =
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
                          condMsgGivenY p k1 y (Function.update m k1 v) = 0 := by
                        have hrest0 : ∑ v ∈ Finset.univ.filter (fun v : M k1 => w_v v = 0),
                            condMsgGivenY p k1 y (Function.update m k1 v) = 0 := by
                          have hpart : (∑ v ∈ sAct,
                              condMsgGivenY p k1 y (Function.update m k1 v)) +
                              (∑ v ∈ Finset.univ.filter (fun v : M k1 => w_v v = 0),
                                condMsgGivenY p k1 y (Function.update m k1 v)) =
                              ∑ v : M k1, condMsgGivenY p k1 y (Function.update m k1 v) := by
                            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
                            exact Finset.sum_congr rfl fun v _ => by
                              by_cases h : w_v v = 0 <;> simp [h]
                          have hact_sum : ∑ v ∈ sAct,
                              condMsgGivenY p k1 y (Function.update m k1 v) = 1 := by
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
                  -- Range bound on `t_v v` for `v ∈ sAct`: `a = -6 * √Δd - Δd`, `b = 6 * √Δd - Δd`!
                  have hrange_s : ∀ v ∈ sAct,
                      -6 * Real.sqrt Δd - Δd ≤ t_v v ∧ t_v v ≤ 6 * Real.sqrt Δd - Δd := by
                    intro v hv
                    set qv : ℝ := condMsgGivenPrefix p k1 (Function.update m k1 v)
                    have hw_ge14 : 1 / 4 ≤ w_v v ∧ w_v v ≤ 3 / 4 := by
                      have hw_pos : 0 < w_v v :=
                        lt_of_le_of_ne (by dsimp [w_v]; positivity)
                          (Ne.symm (Finset.mem_filter.mp hv).2)
                      have hnum_pos : 0 < (margXYPrefixLE p k1 (x, y,
                        prefixLE (Function.update m k1 v) k1)).toReal := by
                        dsimp [w_v] at hw_pos; exact (div_pos_iff_of_pos_right hden_k_pos).mp hw_pos
                      have hex_mv : ∃ m_v, (x, y, m_v) ∈ p.support ∧
                          prefixLE m_v k1 = prefixLE (Function.update m k1 v) k1 := by
                        by_contra hall; push Not at hall
                        have hz : (margXYPrefixLE p k1 (x, y,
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
                      have hsm' := hsm.2 x y m_v k1 hact.1 hsup_v
                      have hce : condMsgGivenXY p k1 x y m_v = w_v v := by
                        rw [hw_eq v]; simp_rw [condMsgGivenXY_eq_div]; rw [hpeq, hlt_v]
                      rw [hce, abs_le] at hsm'; constructor <;> linarith
                    have hqv_ge14 : 1 / 4 ≤ qv := by
                      have := condMsgGivenPrefix_ge_of_smooth hβ1 hsm hmem hact.1 v; linarith
                    have hqv_sum1 : ∑ u : M k1, condMsgGivenPrefix p k1 (Function.update m k1 u) =
                      1 := by
                      have hpre_pos : 0 < (margPrefixLT p k1 (prefixLT m k1)).toReal := by
                        rw [margPrefixLT_eq_map, PMF.map_apply_toReal]
                        exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem)
                          ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                            (Finset.mem_univ (x, y, m))).trans' (by simp))
                      simp_rw [condMsgGivenPrefix_eq_div]; simp_rw [hpre_lt]; rw [← Finset.sum_div,
                        div_eq_one_iff_eq hpre_pos.ne']
                      rw [margPrefixLT_eq_map, PMF.map_apply_toReal]; simp_rw [margPrefixLE_eq_map,
                        PMF.map_apply_toReal]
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
                            have := congrFun h' ⟨k1, le_rfl⟩
                            simpa [prefixLE_apply] using this
                          · rfl
                        · intro hc; exact absurd (Finset.mem_univ _) hc
                      · simp only [hu, ↓reduceIte]; refine (Finset.sum_eq_zero fun u' _ => ?_)
                        split_ifs with h'
                        · exfalso; apply hu; funext j
                          have := congrFun h' ⟨j.1, le_of_lt j.2⟩
                          simpa [prefixLE_apply, prefixLT_apply,
                            Function.update_of_ne (Fin.ne_of_lt j.2)] using this
                        · rfl
                    -- Since `M k1 = Bool`, there is a unique other element `v' ≠ v` with `w_v v' =
                    -- 1 - w_v v`, `qv' = 1 - qv`!
                    have hother : ∃ v' : M k1, v' ≠ v ∧ ∀ u : M k1, u = v ∨ u = v' := by
                      let eB : M k1 ≃ Bool := Equiv.cast (hsm.1 k1 hact.1)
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
                        · intro hc; exfalso; exact hc (Finset.mem_erase.mpr ⟨hv'_ne,
                          Finset.mem_univ _⟩)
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
                        · intro hc; exfalso; exact hc (Finset.mem_erase.mpr ⟨hv'_ne,
                          Finset.mem_univ _⟩)
                      linarith
                    have hqv_le34 : qv ≤ 3 / 4 := by
                      have := condMsgGivenPrefix_ge_of_smooth hβ1 hsm hmem hact.1 v'; linarith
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
                      · intro hc; exfalso; exact hc (Finset.mem_erase.mpr ⟨hv'_ne,
                        Finset.mem_univ _⟩)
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
                · -- Inactive step: `t_v v = 0` for all `v`, so
                  -- LHS = `∑ w_v = 1 ≤ exp(18 * lam^2 * Δd)`!
                  have ht0 : ∀ v : M k1, t_v v = 0 := fun v => by
                    have hfr : k1.val ≤ r x y (Function.update m k1 v) ↔ k1.val ≤ r x y m :=
                      hfront_le k x y m (Function.update m k1 v) (funext fun j => by
                        have hne : j.1 ≠ k1 := fun h => by have := j.2; rw [h] at this; omega
                        simp [prefixLE_apply, Function.update_of_ne hne]) k1.val (by omega)
                    dsimp [t_v, tVal, stepLog, stepMean]; simp [hfr, hact]
                  simp_rw [ht0, mul_zero, Real.exp_zero, mul_one, hsum_w]
                  exact Real.one_le_exp (by positivity)
            _ = Real.exp (18 * lam ^ 2 * (τ - stoppedDiv x y m k.val)) := by
                rw [← Real.exp_add]; congr 1; ring
      -- Conclude `hmgf` at `k = 1` (if `C ≥ 1`, else `C = 0` has `tVal = 0` everywhere)!
      by_cases hC0 : C = 0
      · have ht0 : ∀ t : X × Y × Transcript M, (∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i) = 0 :=
          fun t => Finset.sum_eq_zero fun i _ => by
            have := i.isLt
            dsimp [tVal, stepLog, stepMean]
            simp [show ¬(2 ≤ i.val) by omega]
        simp_rw [ht0, mul_zero, Real.exp_zero, mul_one, PMF.sum_toReal]
        exact Real.one_le_exp (by positivity)
      · have hC1 : 1 ≤ C := by omega
        let k1 : Fin (C + 1) := ⟨1, by omega⟩
        -- Partition `t = (x, y, m)` by `(x, y, prefixLE m k1)` and apply `hind (C - 1)` to each
        -- fiber!
        have hsd1 : ∀ x y m, stoppedDiv x y m 1 = 0 := fun x y m =>
          Finset.sum_eq_zero fun i _ => by
            split_ifs with c1 c2 <;>
              first | rfl | (exfalso; have := le_trans c1.2 (min_le_left _ _); omega)
        have htail1 : ∀ x y m, (∑ i : Fin (C + 1), tVal x y m i) =
            ∑ i : Fin (C + 1), if 1 < i.val then tVal x y m i else 0 := fun x y m =>
          Finset.sum_congr rfl fun i _ => by
            by_cases h : 1 < i.val
            · simp [h]
            · simp only [h, ↓reduceIte]; dsimp [tVal, stepLog, stepMean]
              simp [show ¬ (2 ≤ i.val) by omega]
        simp_rw [htail1]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        calc
          ∑ x : X, ∑ y : Y, ∑ m : Transcript M, (p (x, y, m)).toReal *
              Real.exp (lam * ∑ i : Fin (C + 1), if 1 < i.val then tVal x y m i else 0)
            = ∑ x : X, ∑ y : Y, ∑ pre : PrefixLE M k1,
                (margXYPrefixLE p k1 (x, y, pre)).toReal *
                (∑ m' : Transcript M, if prefixLE m' k1 = pre then
                  ((p (x, y, m')).toReal / (margXYPrefixLE p k1 (x, y, pre)).toReal) *
                    Real.exp (lam * ∑ i : Fin (C + 1), if 1 < i.val then tVal x y m' i else 0)
                else 0) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Transcript M => prefixLE m k1)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun pre _ => ?_
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m' _ => ?_
              split_ifs with hpre
              · by_cases hden0 : (margXYPrefixLE p k1 (x, y, pre)).toReal = 0
                · have hp0 : (p (x, y, m')).toReal = 0 := by
                    have hle : (p (x, y, m')).toReal ≤
                      (margXYPrefixLE p k1 (x, y, pre)).toReal := by
                      rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
                      exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                        (Finset.mem_univ (x, y, m'))).trans' (by simp [hpre])
                    linarith [ENNReal.toReal_nonneg (a := p (x, y, m'))]
                  simp [hden0, hp0]
                · field_simp [hden0]
              · simp
          _ ≤ ∑ x : X, ∑ y : Y, ∑ pre : PrefixLE M k1,
                (margXYPrefixLE p k1 (x, y, pre)).toReal * Real.exp (18 * τ * lam ^ 2) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                Finset.sum_le_sum fun pre _ => ?_
              by_cases hden0 : (margXYPrefixLE p k1 (x, y, pre)).toReal = 0
              · rw [hden0, zero_mul, zero_mul]
              · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hpos : 0 < (margXYPrefixLE p k1 (x, y, pre)).toReal :=
                  lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden0)
                have hex : ∃ m, (x, y, m) ∈ p.support ∧ prefixLE m k1 = pre := by
                  by_contra hall; push Not at hall
                  have hz : (margXYPrefixLE p k1 (x, y, pre)).toReal = 0 := by
                    rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
                    refine Finset.sum_eq_zero fun ⟨ux, uy, um⟩ _ => ?_
                    split_ifs with h'
                    · rw [(p.apply_eq_zero_iff _).mpr (by
                        intro hsup; simp only [Prod.mk.injEq] at h'
                        rw [← h'.1, ← h'.2.1] at hsup; exact hall um hsup h'.2.2.symm),
                        ENNReal.toReal_zero]
                    · rfl
                  linarith
                obtain ⟨m, hmem_m, hpre_m⟩ := hex
                have hih := hind (C - 1) (by omega) x y m hmem_m
                have hk_eq : (⟨C - (C - 1), by omega⟩ : Fin (C + 1)) = k1 :=
                  Fin.ext (by dsimp [k1]; omega)
                rw [hk_eq, hpre_m, hsd1, sub_zero] at hih
                refine hih.trans_eq (by congr 1; ring)
          _ = Real.exp (18 * τ * lam ^ 2) := by
              simp_rw [← Finset.sum_mul]
              have htot : ∑ x : X, ∑ y : Y, ∑ pre : PrefixLE M k1,
                  (margXYPrefixLE p k1 (x, y, pre)).toReal = 1 := by
                simpa [Fintype.sum_prod_type] using PMF.sum_toReal (margXYPrefixLE p k1)
              rw [htot, one_mul]
    have hpos_tail := hmgf (α / (36 * τ))
    have hneg_tail := hmgf (-(α / (36 * τ)))
    -- Union bound on `|S| ≥ α` ↔ `S ≥ α ∨ -S ≥ α`!
    have hlam_pos : 0 < α / (36 * τ) := by positivity
    have hopt : 18 * τ * (α / (36 * τ)) ^ 2 - (α / (36 * τ)) * α = -α ^ 2 / (72 * τ) := by
      field_simp [hτ.ne']; ring
    -- Apply Markov to positive and negative tails directly from `hpos_tail`, `hneg_tail`!
    have htail_pos : (p.toOuterMeasure { t | α ≤
      ∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i }).toReal ≤
        Real.exp (-α ^ 2 / (72 * τ)) := by
      have h1 : Real.exp ((α / (36 * τ)) * α) *
          (p.toOuterMeasure { t | α ≤ ∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i }).toReal ≤
          Real.exp (18 * τ * (α / (36 * τ)) ^ 2) := by
        refine le_trans ?_ hpos_tail
        rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs with ht
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hlam_pos.le)) ENNReal.toReal_nonneg
        · rw [mul_zero]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(α / (36 * τ) * α))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
        ← Real.exp_add, show -(α / (36 * τ) * α) + 18 * τ * (α / (36 * τ)) ^ 2 =
          -α ^ 2 / (72 * τ) by
          linarith [hopt]] at h2
      exact h2
    have htail_neg : (p.toOuterMeasure { t | α ≤
      -(∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i) }).toReal ≤
        Real.exp (-α ^ 2 / (72 * τ)) := by
      have h1 : Real.exp ((α / (36 * τ)) * α) *
          (p.toOuterMeasure { t | α ≤ -(∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i) }).toReal ≤
          Real.exp (18 * τ * (-(α / (36 * τ))) ^ 2) := by
        refine le_trans ?_ hneg_tail
        rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs with ht
        · rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
          have := mul_le_mul_of_nonneg_left ht hlam_pos.le; linarith
        · rw [mul_zero]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(α / (36 * τ) * α))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
        ← Real.exp_add, neg_sq, show -(α / (36 * τ) * α) + 18 * τ * (α / (36 * τ)) ^ 2 =
          -α ^ 2 / (72 * τ) by
          linarith [hopt]] at h2
      exact h2
    have hunion : (p.toOuterMeasure { t | α ≤
      |∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i| }).toReal ≤
        (p.toOuterMeasure { t | α ≤ ∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i }).toReal +
        (p.toOuterMeasure { t | α ≤ -(∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i) }).toReal := by
      simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases h1 : α ≤ ∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i
      · have habs : α ≤ |∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i| := h1.trans (le_abs_self _)
        simp only [Set.mem_ofPred_eq, h1, habs, ↓reduceIte]
        split_ifs <;> linarith [ENNReal.toReal_nonneg (a := p t)]
      · by_cases h2 : α ≤ -(∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i)
        · have habs : α ≤ |∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i| := h2.trans (neg_le_abs _)
          simp [h1, h2, habs]
        · have habs : ¬ (α ≤ |∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i|) := by
            rw [le_abs]; push Not; exact ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
          simp [h1, h2, habs]
    have hsum_eq : ∀ t : X × Y × Transcript M,
        (∑ i : Fin (C + 1),
          if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ mask i.val then
            Real.logb 2 (condMsgGivenXY p i t.1 t.2.1 t.2.2 /
              condMsgGivenPrefix p i t.2.2) else 0) -
        (∑ i : Fin (C + 1),
          if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ mask i.val then
            (if i.val % 2 = 1 then divStepA p t.1 t.2.2 i else divStepB p t.2.1 t.2.2 i)
          else 0) =
        ∑ i : Fin (C + 1), tVal t.1 t.2.1 t.2.2 i := fun t => by
      dsimp [tVal, stepLog, stepMean]; rw [Finset.sum_sub_distrib]
    simp_rw [hsum_eq]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- `badFrontier` (`mask = fun _ => true`)
    have h1 := hgen (fun _ => true)
    refine le_trans ?_ h1
    refine le_of_eq ?_
    congr 2; ext t
    simp only [mem_badFrontier, and_true, divCost_eq, divCostA_eq, divCostB_eq]
    suffices h :
        (∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 1
          then divStepA p t.1 t.2.2 i else 0) +
        (∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 0
          then divStepB p t.2.1 t.2.2 i else 0) =
        ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 then
          (if i.val % 2 = 1 then divStepA p t.1 t.2.2 i else divStepB p t.2.1 t.2.2 i) else 0 by
      rw [h]; rfl
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : 2 ≤ i.val
    · by_cases h2 : i.val ≤ r t.1 t.2.1 t.2.2
      · by_cases ho : i.val % 2 = 1
        · simp [h1, h2, ho]
        · have he : i.val % 2 = 0 := by omega
          simp [h1, h2, he]
      · simp [h2]
    · simp [h1]
  · -- `badFrontierA` (`mask = fun n => decide (n % 2 = 1)`)
    have h1 := hgen (fun n => decide (n % 2 = 1))
    refine le_trans ?_ h1
    refine le_of_eq ?_
    congr 2; ext t
    simp only [mem_badFrontierA, decide_eq_true_eq, divCostA_eq]
    suffices h :
        (∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 1
          then divStepA p t.1 t.2.2 i else 0) =
        ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 1 then
          (if i.val % 2 = 1 then divStepA p t.1 t.2.2 i else divStepB p t.2.1 t.2.2 i) else 0 by
      rw [h]; rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ho : i.val % 2 = 1
    · simp [ho]
    · simp [ho]
  · -- `badFrontierB` (`mask = fun n => decide (n % 2 = 0)`)
    have h1 := hgen (fun n => decide (n % 2 = 0))
    refine le_trans ?_ h1
    refine le_of_eq ?_
    congr 2; ext t
    simp only [mem_badFrontierB, decide_eq_true_eq, divCostB_eq]
    suffices h :
        (∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 0
          then divStepB p t.2.1 t.2.2 i else 0) =
        ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r t.1 t.2.1 t.2.2 ∧ i.val % 2 = 0 then
          (if i.val % 2 = 1 then divStepA p t.1 t.2.2 i else divStepB p t.2.1 t.2.2 i) else 0 by
      rw [h]; rfl
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : i.val % 2 = 0
    · simp [he]
    · simp [he]

end DivConcentrate

end Papers.arxiv_2312_03076
