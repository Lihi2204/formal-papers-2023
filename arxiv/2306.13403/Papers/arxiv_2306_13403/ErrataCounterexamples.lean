module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Freddie Manners, Terence Tao,
   "Sumsets and entropy revisited", arXiv:2306.13403, https://arxiv.org/abs/2306.13403, DOI:
   https://doi.org/10.1002/rsa.21252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2306.13403`

This module formalizes compiling Lean counterexamples on genuine group-valued `PMF`s for four
statement and proof-step discrepancies identified in Ben Green, Freddie Manners, and Terence Tao,
*Sumsets and entropy revisited* (`arXiv:2306.13403`) (see `ErrataLemma31.lean` for Lemma 3.1):

1. **Appendix A, Eq. (A.16)**: `counterexample_hzy_coupled` constructs a
   finitely supported coupling `π : PMF (ℤ × ℤ)` (defining dependent `Z = π.map Prod.fst` and
   `Y = π.map Prod.snd`) and `X = π.map (fun zy ↦ zy.1 - zy.2)` such that
   `H(Z - Y) - H(Y) > ∑ z, p_Z(z) D_KL(z - Y ‖ X)`.
2. **Section 5, Lemma 5.3 (`\label{lem:lp}`, Eq. (5.10) `\label{total-tv-bound}`)**:
   `counterexample_lem_lp_l2_middle` exhibits three distributions `p₁, p₂, p₃` on `ZMod 4`
   satisfying `‖p₁ - u‖₁ + ‖p₂ - u‖₂ + ‖p₃ - u‖₁ = 1 ≤ 1` for which no coupling `(X, Y)` on
   `ZMod 4` has marginals `p₁, p₂` and difference `p₃`.
3. **Appendix B (lines 1286–1288)**: `counterexample_renyi_exp_H1` shows at `G = ℤ`, `A = {0}`
   that `exp(H₁(U_A + U_A)) = 1 ≠ exp(σ_ent[A]) * |A| = exp(1)`, and
   `renyi_identities_uniformFinset` proves the repaired Rényi identities
   `exp(H₀(X)) = |A + A|`, `exp(H₁(X)) = σ_ent[A] * |A|`, and `exp(H₂(X)) = |A|^4 / E[A]`.
4. **Section 5, Proposition 1.3 (`\label{sec3-prop}`, line 708)**:
   `counterexample_prop13_subgroup_dist_lt_log_two` shows on `G = ZMod 2` with `H = ⊤` and `H' = ⊥`
   that `H ≠ H'`, yet `d_ent(U_H, U_{H'}) = (1 / 2) * log 2 < log 2` (so the sharp lower bound
   when `H' < H` is `(1 / 2) * log 2`, which still suffices to contradict `25 ε`).

## Main declarations

- `Papers.arxiv_2306_13403.counterexample_hzy_coupled`
- `Papers.arxiv_2306_13403.counterexample_lem_lp_l2_middle`
- `Papers.arxiv_2306_13403.counterexample_renyi_exp_H1`
- `Papers.arxiv_2306_13403.renyi_identities_uniformFinset`
- `Papers.arxiv_2306_13403.counterexample_prop13_subgroup_dist_lt_log_two`

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Appendix A, Eq. (A.16) (`\label{hzy}`, lines 1263–1269): `counterexample_hzy_coupled`.
- Section 5, Lemma 5.3 (`\label{lem:lp}`, Eq. (5.10) `\label{total-tv-bound}`, lines 609–616):
  `counterexample_lem_lp_l2_middle`.
- Appendix B (lines 1285–1289): `counterexample_renyi_exp_H1`, `renyi_identities_uniformFinset`.
- Section 5, Proposition 1.3 (`\label{sec3-prop}`, line 708):
  `counterexample_prop13_subgroup_dist_lt_log_two`.

## Formalization Notes

All items (together with `ErrataLemma31.lean`) document verified mathematical discrepancies in
`arXiv:2306.13403` with explicit compiling counterexamples and repaired statements.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set InformationTheory

namespace Papers.arxiv_2306_13403

section CounterexampleHZY

private lemma eval_map_finset3 {β : Type*} [DecidableEq β] (π : PMF (ℤ × ℤ))
    (hπ_out : ∀ p ∉ ({(0, 0), (0, 1), (1, 0)} : Finset (ℤ × ℤ)), π p = 0)
    (hπ00 : π (0, 0) = (2 : ℝ≥0∞)⁻¹) (hπ01 : π (0, 1) = (4 : ℝ≥0∞)⁻¹)
    (hπ10 : π (1, 0) = (4 : ℝ≥0∞)⁻¹) (f : ℤ × ℤ → β) (y : β) :
    PMF.map f π y = (if y = f (0, 0) then (2 : ℝ≥0∞)⁻¹ else 0) +
      ((if y = f (0, 1) then (4 : ℝ≥0∞)⁻¹ else 0) +
       (if y = f (1, 0) then (4 : ℝ≥0∞)⁻¹ else 0)) := by
  let s : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0)}
  rw [PMF.map_apply, tsum_eq_sum (s := s) fun p hp ↦ by simp [hπ_out p hp]]
  dsimp only [s]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hπ00, hπ01, hπ10]; convert rfl

/-- **Counterexample to the conditional KL inequality for dependent `(Z, Y)`**:
on `G = ℤ`, let `π` assign mass `1/2` to `(0, 0)`, `1/4` to `(0, 1)`, and `1/4` to `(1, 0)`, with
marginals `Z = π.map Prod.fst`, `Y = π.map Prod.snd`, and `X = π.map (fun zy ↦ zy.1 - zy.2)`.
Then `π` has finite support, `(Y.map (z - ·)).support ⊆ X.support` for every `z ∈ Z.support`,
`H(Z - Y) - H(Y) = (3/4) log 3 - (1/2) log 2`, and
`∑ z, p_Z(z) D_KL(z - Y ‖ X) = (3/4) log 3 - (5/8) log 2 < H(Z - Y) - H(Y)` (gap `(1/8) log 2`).
-/
theorem counterexample_hzy_coupled :
    ∃ (π : PMF (ℤ × ℤ)) (hZ : (π.map Prod.fst).support.Finite),
      let Z := π.map Prod.fst
      let Y := π.map Prod.snd
      let X := π.map (fun zy ↦ zy.1 - zy.2)
      π.support.Finite ∧
      (∀ z ∈ hZ.toFinset, (Y.map (z - ·)).support ⊆ X.support) ∧
      ∑ z ∈ hZ.toFinset, (Z z).toReal * pmfKLDiv (Y.map (z - ·)) X <
        pmfEntropy X - pmfEntropy Y := by
  let s : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0)}
  let w : ℤ × ℤ → ℝ≥0∞ := fun p ↦
    if p = (0, 0) then (2 : ℝ≥0∞)⁻¹ else
    if p = (0, 1) then (4 : ℝ≥0∞)⁻¹ else
    if p = (1, 0) then (4 : ℝ≥0∞)⁻¹ else 0
  have hw_out : ∀ p ∉ s, w p = 0 := fun p hp ↦ by
    have h1 : p ≠ (0, 0) := fun h ↦ hp (by simp [s, h])
    have h2 : p ≠ (0, 1) := fun h ↦ hp (by simp [s, h])
    have h3 : p ≠ (1, 0) := fun h ↦ hp (by simp [s, h])
    simp [w, h1, h2, h3]
  have hw_sum : ∑ p ∈ s, w p = 1 := by
    have h00 : (0, 0) ∉ ({(0, 1), (1, 0)} : Finset (ℤ × ℤ)) := by decide
    have h01 : ((0 : ℤ), (1 : ℤ)) ≠ ((1 : ℤ), (0 : ℤ)) := by decide
    rw [show s = insert (0, 0) {(0, 1), (1, 0)} from rfl, Finset.sum_insert h00,
      Finset.sum_pair h01]
    have hw00 : w (0, 0) = (2 : ℝ≥0∞)⁻¹ := by simp [w]
    have hw01 : w (0, 1) = (4 : ℝ≥0∞)⁻¹ := by simp [w]
    have hw10 : w (1, 0) = (4 : ℝ≥0∞)⁻¹ := by simp [w]
    rw [hw00, hw01, hw10, ← ENNReal.toReal_eq_one_iff,
      ENNReal.toReal_add (by simp) (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩),
      ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  let π : PMF (ℤ × ℤ) := PMF.ofFinset w s hw_sum hw_out
  have hπ_apply : ∀ p, π p = w p := fun _ ↦ rfl
  have hπ_supp : π.support ⊆ (s : Set (ℤ × ℤ)) := by
    intro p hp; rw [PMF.mem_support_iff, hπ_apply] at hp
    by_contra hnot; exact hp (hw_out p (Finset.mem_coe.not.1 hnot))
  have hπ_fin : π.support.Finite := s.finite_toSet.subset hπ_supp
  let Z := π.map Prod.fst
  let Y := π.map Prod.snd
  let X := π.map (fun zy ↦ zy.1 - zy.2)
  have hZ_fin : Z.support.Finite := by rw [PMF.support_map]; exact hπ_fin.image _
  have eval_map : ∀ (f : ℤ × ℤ → ℤ) (y : ℤ),
      PMF.map f π y =
        (if y = f (0, 0) then (2 : ℝ≥0∞)⁻¹ else 0) +
        ((if y = f (0, 1) then (4 : ℝ≥0∞)⁻¹ else 0) +
         (if y = f (1, 0) then (4 : ℝ≥0∞)⁻¹ else 0)) := fun f y ↦
    eval_map_finset3 π hw_out (by simp [hπ_apply, w]) (by simp [hπ_apply, w])
      (by simp [hπ_apply, w]) f y
  have hinv2 : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hinv4 : ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hZ_val : ∀ z : ℤ, (Z z).toReal =
      if z = 0 then 3 / 4 else if z = 1 then 1 / 4 else 0 := fun z ↦ by
    change (PMF.map Prod.fst π z).toReal = _
    rw [eval_map Prod.fst z]
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide : (0 : ℤ) ≠ 1), add_zero,
        ENNReal.toReal_add (by simp) (by simp), hinv2, hinv4]; norm_num
    · rcases eq_or_ne z 1 with rfl | hz1
      · rw [ite_eq_right (by decide : (1 : ℤ) ≠ 0), ite_eq_right (by decide : (1 : ℤ) ≠ 0),
          ite_eq_left rfl, zero_add, zero_add, ite_eq_right (by decide : (1 : ℤ) ≠ 0),
          ite_eq_left rfl, hinv4]
      · simp [hz0, hz1]
  have hY_val : ∀ y : ℤ, (Y y).toReal =
      if y = 0 then 3 / 4 else if y = 1 then 1 / 4 else 0 := fun y ↦ by
    change (PMF.map Prod.snd π y).toReal = _
    rw [eval_map Prod.snd y]
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [ite_eq_left rfl, ite_eq_right (by decide : (0 : ℤ) ≠ 1), ite_eq_left rfl, zero_add,
        ENNReal.toReal_add (by simp) (by simp), hinv2, hinv4]; norm_num
    · rcases eq_or_ne y 1 with rfl | hy1
      · rw [ite_eq_right (by decide : (1 : ℤ) ≠ 0), ite_eq_left rfl,
          ite_eq_right (by decide : (1 : ℤ) ≠ 0), add_zero, zero_add,
          ite_eq_right (by decide : (1 : ℤ) ≠ 0), ite_eq_left rfl, hinv4]
      · simp [hy0, hy1]
  have hX_val : ∀ x : ℤ, (X x).toReal =
      if x = -1 then 1 / 4 else if x = 0 then 1 / 2 else if x = 1 then 1 / 4 else 0 := fun x ↦ by
    change (PMF.map (fun zy ↦ zy.1 - zy.2) π x).toReal = _
    rw [eval_map (fun zy ↦ zy.1 - zy.2) x]
    rcases eq_or_ne x (-1) with rfl | hx1
    · rw [ite_eq_right (by decide : (-1 : ℤ) ≠ 0 - 0), ite_eq_left (by decide : (-1 : ℤ) = 0 - 1),
        ite_eq_right (by decide : (-1 : ℤ) ≠ 1 - 0), zero_add, add_zero, hinv4, ite_eq_left rfl]
    · rcases eq_or_ne x 0 with rfl | hx0
      · rw [ite_eq_left (by decide : (0 : ℤ) = 0 - 0),
          ite_eq_right (by decide : (0 : ℤ) ≠ 0 - 1),
          ite_eq_right (by decide : (0 : ℤ) ≠ 1 - 0), add_zero, add_zero, hinv2,
          ite_eq_right (by decide : (0 : ℤ) ≠ -1), ite_eq_left rfl]
      · rcases eq_or_ne x 1 with rfl | hxp1
        · rw [ite_eq_right (by decide : (1 : ℤ) ≠ 0 - 0),
            ite_eq_right (by decide : (1 : ℤ) ≠ 0 - 1),
            ite_eq_left (by decide : (1 : ℤ) = 1 - 0), zero_add, zero_add, hinv4,
            ite_eq_right (by decide : (1 : ℤ) ≠ -1), ite_eq_right (by decide : (1 : ℤ) ≠ 0),
            ite_eq_left rfl]
        · have hn0 : x ≠ 0 - 0 := by omega
          have hn1 : x ≠ 0 - 1 := by omega
          have hp1 : x ≠ 1 - 0 := by omega
          rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hp1, ite_eq_right hx1,
            ite_eq_right hx0, ite_eq_right hxp1]
          simp
  have hZ_supp : Z.support ⊆ ({0, 1} : Finset ℤ) := by
    intro z hz; rw [PMF.mem_support_iff] at hz
    by_contra hnot
    have h0 : (Z z).toReal = 0 := by
      rw [hZ_val z]; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hnot
      simp [hnot.1, hnot.2]
    exact hz ((ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (Z.apply_ne_top z))
  have hZ0_pos : Z 0 ≠ 0 := fun h ↦ by
    have := congrArg ENNReal.toReal h; rw [hZ_val 0] at this; norm_num at this
  have hZ1_pos : Z 1 ≠ 0 := fun h ↦ by
    have := congrArg ENNReal.toReal h; rw [hZ_val 1] at this; norm_num at this
  have hZ_toFinset : hZ_fin.toFinset = ({0, 1} : Finset ℤ) := by
    ext z; simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hz; simpa using hZ_supp ((Z.mem_support_iff z).2 hz)
    · rintro (rfl | rfl) <;> assumption
  have hY_supp : Y.support ⊆ ({0, 1} : Finset ℤ) := by
    intro y hy; rw [PMF.mem_support_iff] at hy
    by_contra hnot
    have h0 : (Y y).toReal = 0 := by
      rw [hY_val y]; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hnot
      simp [hnot.1, hnot.2]
    exact hy ((ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (Y.apply_ne_top y))
  have hX_supp : X.support ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro x hx; rw [PMF.mem_support_iff] at hx
    by_contra hnot
    have h0 : (X x).toReal = 0 := by
      rw [hX_val x]; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hnot
      simp [hnot.1, hnot.2.1, hnot.2.2]
    exact hx ((ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (X.apply_ne_top x))
  have hX_full : ∀ x ∈ ({-1, 0, 1} : Finset ℤ), x ∈ X.support := fun x hx ↦ by
    rw [PMF.mem_support_iff]; intro h0
    have htr := congrArg ENNReal.toReal h0
    rw [hX_val x] at htr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num at htr
  have hHY : pmfEntropy Y = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    rw [pmfEntropy_eq_sum_finset hY_supp, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1),
      hY_val 0, hY_val 1]
    simp only [ite_true, show (1 : ℤ) ≠ 0 by decide, ite_false, Real.negMulLog]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, h4]; ring
  have hHX : pmfEntropy X = (3 / 2 : ℝ) * Real.log 2 := by
    rw [pmfEntropy_eq_sum_finset hX_supp,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hX_val (-1), hX_val 0, hX_val 1]
    simp only [ite_true, show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide,
      show (1 : ℤ) ≠ 0 by decide, ite_false, Real.negMulLog]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, h4]; ring
  have hY0_apply : ∀ t : ℤ, (Y.map ((0 : ℤ) - ·) t).toReal =
      if t = -1 then 1 / 4 else if t = 0 then 3 / 4 else 0 := fun t ↦ by
    rw [PMF.map_apply, tsum_eq_single (-t) fun y hy ↦ by
      have hne : t ≠ 0 - y := fun h ↦ hy (by linarith)
      rw [ite_eq_right hne]]
    simp only [sub_neg_eq_add, zero_add, ite_true]
    rw [hY_val (-t)]
    rcases eq_or_ne t (-1) with rfl | ht1
    · simp
    · rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · have hnt0 : -t ≠ 0 := by omega
        have hnt1 : -t ≠ 1 := by omega
        simp [ht1, ht0, hnt0, hnt1]
  have hY1_apply : ∀ t : ℤ, (Y.map ((1 : ℤ) - ·) t).toReal =
      if t = 0 then 1 / 4 else if t = 1 then 3 / 4 else 0 := fun t ↦ by
    rw [PMF.map_apply, tsum_eq_single (1 - t) fun y hy ↦ by
      have hne : t ≠ 1 - y := fun h ↦ hy (by linarith)
      rw [ite_eq_right hne]]
    simp only [sub_sub_cancel, ite_true]
    rw [hY_val (1 - t)]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · rcases eq_or_ne t 1 with rfl | ht1
      · simp
      · have h1t0 : 1 - t ≠ 0 := by omega
        have h1t1 : 1 - t ≠ 1 := by omega
        simp [ht0, ht1, h1t0, h1t1]
  have hs0 : (Y.map ((0 : ℤ) - ·)).support ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro t ht; rw [PMF.mem_support_iff] at ht
    by_contra hnot
    have htr : (Y.map ((0 : ℤ) - ·) t).toReal = 0 := by
      rw [hY0_apply t]; simp only [Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hnot
      simp [hnot.1, hnot.2.1]
    exact ht ((ENNReal.toReal_eq_zero_iff _).1 htr |>.resolve_right ((Y.map _).apply_ne_top t))
  have hs1 : (Y.map ((1 : ℤ) - ·)).support ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro t ht; rw [PMF.mem_support_iff] at ht
    by_contra hnot
    have htr : (Y.map ((1 : ℤ) - ·) t).toReal = 0 := by
      rw [hY1_apply t]; simp only [Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hnot
      simp [hnot.2.1, hnot.2.2]
    exact ht ((ENNReal.toReal_eq_zero_iff _).1 htr |>.resolve_right ((Y.map _).apply_ne_top t))
  have hKL0 : pmfKLDiv (Y.map ((0 : ℤ) - ·)) X =
      (3 / 4 : ℝ) * (Real.log 3 - Real.log 2) := by
    rw [pmfKLDiv_eq_sum_finset hs0 fun t ht ↦ hX_full t (hs0 ht),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1),
      hY0_apply (-1), hY0_apply 0, hY0_apply 1, hX_val (-1), hX_val 0, hX_val 1]
    simp only [ite_true, show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide,
      show (1 : ℤ) ≠ 0 by decide, ite_false]
    norm_num [Real.log_one, Real.log_div]
  have hKL1 : pmfKLDiv (Y.map ((1 : ℤ) - ·)) X =
      (3 / 4 : ℝ) * Real.log 3 - (1 / 4 : ℝ) * Real.log 2 := by
    rw [pmfKLDiv_eq_sum_finset hs1 fun t ht ↦ hX_full t (hs1 ht),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1),
      hY1_apply (-1), hY1_apply 0, hY1_apply 1, hX_val (-1), hX_val 0, hX_val 1]
    simp only [ite_true, show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide,
      show (1 : ℤ) ≠ 0 by decide, ite_false]
    norm_num [Real.log_one, Real.log_div]
    ring
  have hsupp_in_X : ∀ z ∈ hZ_fin.toFinset, (Y.map (z - ·)).support ⊆ X.support := by
    intro z hz
    rw [hZ_toFinset] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact fun t ht ↦ hX_full t (hs0 ht)
    · exact fun t ht ↦ hX_full t (hs1 ht)
  refine ⟨π, hZ_fin, hπ_fin, hsupp_in_X, ?_⟩
  rw [hZ_toFinset, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hZ_val 0, hZ_val 1]
  simp only [ite_true, show (1 : ℤ) ≠ 0 by decide, ite_false]
  rw [hKL0, hKL1, hHX, hHY]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end CounterexampleHZY

section CounterexampleLemma53

/-- **Counterexample to the `ℓ²`-middle norm coupling condition on `ZMod 4`**:
on `H = ZMod 4`, let `p₁ = (5/16, 3/16, 5/16, 3/16)`, `p₂ = (1/2, 0, 1/2, 0)`, and
`p₃ = (3/16, 5/16, 3/16, 5/16)`. Then `‖p₁ - u_H‖₁ + ‖p₂ - u_H‖₂ + ‖p₃ - u_H‖₁ = 1 ≤ 1`,
yet no coupling `(X, Y)` on `ZMod 4` satisfies `p_X = p₁`, `p_Y = p₂`, and `p_{X - Y} = p₃`:
since `Y ∈ {0, 2}` almost surely, `X - Y` has the same parity as `X`, forcing
`P(X - Y ∈ {0, 2}) = P(X ∈ {0, 2}) = 5/8 ≠ 3/8`. -/
theorem counterexample_lem_lp_l2_middle :
    ∃ p₁ p₂ p₃ : PMF (ZMod 4),
      let u : PMF (ZMod 4) := PMF.uniformFintype (ZMod 4)
      (∑ x : ZMod 4, |(p₁ x).toReal - (u x).toReal|) +
        Real.sqrt (∑ x : ZMod 4, ((p₂ x).toReal - (u x).toReal) ^ 2) +
        (∑ x : ZMod 4, |(p₃ x).toReal - (u x).toReal|) = 1 ∧
      ¬ ∃ π : PMF (ZMod 4 × ZMod 4),
          π.map Prod.fst = p₁ ∧ π.map Prod.snd = p₂ ∧
            π.map (fun xy ↦ xy.1 - xy.2) = p₃ := by
  let f₁ : ZMod 4 → ℝ≥0∞ := fun x ↦ if x = 0 ∨ x = 2 then (5 / 16 : ℝ≥0∞) else (3 / 16 : ℝ≥0∞)
  let f₂ : ZMod 4 → ℝ≥0∞ := fun x ↦ if x = 0 ∨ x = 2 then (1 / 2 : ℝ≥0∞) else 0
  let f₃ : ZMod 4 → ℝ≥0∞ := fun x ↦ if x = 0 ∨ x = 2 then (3 / 16 : ℝ≥0∞) else (5 / 16 : ℝ≥0∞)
  have hsum_z4 : ∀ (g : ZMod 4 → ℝ≥0∞), ∑ x : ZMod 4, g x = g 0 + g 1 + g 2 + g 3 := fun g ↦ by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]; ring
  have hsum_z4_real : ∀ (g : ZMod 4 → ℝ), ∑ x : ZMod 4, g x = g 0 + g 1 + g 2 + g 3 := fun g ↦ by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]; ring
  have hc0 : (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 2 := by decide
  have hc1 : ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
  have hc2 : (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 2 := by decide
  have hc3 : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
  have hsum_z4_even : ∀ a b : ℝ≥0∞, a ≠ ∞ → b ≠ ∞ → a.toReal + b.toReal + a.toReal + b.toReal = 1 →
      ∑ x : ZMod 4, (if x = 0 ∨ x = 2 then a else b) = 1 := fun a b ha hb hab ↦ by
    rw [hsum_z4, ite_eq_left hc0, ite_eq_right hc1, ite_eq_left hc2, ite_eq_right hc3,
      ← ENNReal.toReal_eq_one_iff,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha, hb⟩, ha⟩) hb,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) ha, ENNReal.toReal_add ha hb]
    exact hab
  have h5_ne : (5 / 16 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
  have h3_ne : (3 / 16 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
  have h2_ne : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
  have hf₁ : ∑ x : ZMod 4, f₁ x = 1 := hsum_z4_even _ _ h5_ne h3_ne
    (by simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]; norm_num)
  have hf₂ : ∑ x : ZMod 4, f₂ x = 1 := hsum_z4_even _ _ h2_ne (by simp)
    (by simp only [ENNReal.toReal_zero, ENNReal.toReal_div, ENNReal.toReal_ofNat]; norm_num)
  have hf₃ : ∑ x : ZMod 4, f₃ x = 1 := hsum_z4_even _ _ h3_ne h5_ne
    (by simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]; norm_num)
  let p₁ : PMF (ZMod 4) := PMF.ofFintype f₁ hf₁; let p₂ : PMF (ZMod 4) := PMF.ofFintype f₂ hf₂
  let p₃ : PMF (ZMod 4) := PMF.ofFintype f₃ hf₃
  refine ⟨p₁, p₂, p₃, ?_, ?_⟩
  · have hu : ∀ x : ZMod 4, (PMF.uniformFintype (ZMod 4) x).toReal = 1 / 4 := fun _ ↦ by
      rw [PMF.uniformFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
    have hp₁ : ∀ x : ZMod 4, (p₁ x).toReal = if x = 0 ∨ x = 2 then 5 / 16 else 3 / 16 := fun x ↦ by
      change (f₁ x).toReal = _; dsimp [f₁]; split_ifs <;> simp [ENNReal.toReal_div]
    have hp₂ : ∀ x : ZMod 4, (p₂ x).toReal = if x = 0 ∨ x = 2 then 1 / 2 else 0 := fun x ↦ by
      change (f₂ x).toReal = _; dsimp [f₂]; split_ifs <;> simp
    have hp₃ : ∀ x : ZMod 4, (p₃ x).toReal = if x = 0 ∨ x = 2 then 3 / 16 else 5 / 16 := fun x ↦ by
      change (f₃ x).toReal = _; dsimp [f₃]; split_ifs <;> simp [ENNReal.toReal_div]
    rw [hsum_z4_real, hsum_z4_real, hsum_z4_real]
    simp only [hu, hp₁, hp₂, hp₃, ite_eq_right hc1, ite_eq_right hc3]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rintro ⟨π, h1, h2, h3⟩
    have hπ_odd : ∀ x y : ZMod 4, y = 1 ∨ y = 3 → π (x, y) = 0 := fun x y hy ↦ by
      have hsum : ∑ a : ZMod 4, π (a, y) = p₂ y := by
        rw [← h2, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]; dsimp only; symm
        rw [Fintype.sum_eq_single y fun b hby ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hby.symm]]
        exact Fintype.sum_congr _ _ fun a ↦ by simp
      have hp2_0 : p₂ y = 0 := by
        change f₂ y = 0
        rcases hy with rfl | rfl <;> [exact ite_eq_right hc1; exact ite_eq_right hc3]
      rw [hp2_0] at hsum
      exact le_antisymm (hsum ▸ Finset.single_le_sum (f := fun a : ZMod 4 ↦ π (a, y))
        (fun _ _ ↦ bot_le) (Finset.mem_univ x)) bot_le
    have heven₁ : (p₁ 0 + p₁ 2).toReal = 5 / 8 := by
      change (f₁ 0 + f₁ 2).toReal = 5 / 8
      rw [show f₁ 0 = 5 / 16 from ite_eq_left hc0, show f₁ 2 = 5 / 16 from ite_eq_left hc2,
        ENNReal.toReal_add h5_ne h5_ne, ENNReal.toReal_div]; norm_num
    have heven₃ : (p₃ 0 + p₃ 2).toReal = 3 / 8 := by
      change (f₃ 0 + f₃ 2).toReal = 3 / 8
      rw [show f₃ 0 = 3 / 16 from ite_eq_left hc0, show f₃ 2 = 3 / 16 from ite_eq_left hc2,
        ENNReal.toReal_add h3_ne h3_ne, ENNReal.toReal_div]; norm_num
    have hm1 : ∀ x : ZMod 4, p₁ x = π (x, 0) + π (x, 2) := fun x ↦ by
      rw [← h1, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x (fun a _ hax ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Ne.symm hax]) (by simp)]
      dsimp only; rw [hsum_z4]; simp only [ite_true]
      rw [hπ_odd x 1 (Or.inl rfl), hπ_odd x 3 (Or.inr rfl), add_zero, add_zero]
    have hdiff_sum : ∀ z : ZMod 4, p₃ z = π (z, 0) + π (z + 2, 2) := fun z ↦ by
      rw [← h3, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]; dsimp only
      have hne_add2 : ∀ t : ZMod 4, t ≠ t + 2 := by decide
      have hne_sub2 : ∀ t : ZMod 4, t ≠ t - 2 := by decide
      have hrow : ∀ x : ZMod 4, (∑ y : ZMod 4, if z = x - y then π (x, y) else 0) =
          (if x = z then π (z, 0) else 0) + (if x = z + 2 then π (z + 2, 2) else 0) := fun x ↦ by
        rw [hsum_z4, hπ_odd x 1 (Or.inl rfl), hπ_odd x 3 (Or.inr rfl)]
        simp only [ite_self, add_zero]
        by_cases hxz : x = z
        · subst hxz; simp [hne_add2 x, hne_sub2 x]
        · by_cases hxz2 : x = z + 2
          · subst hxz2
            have hsub2 : z = z + 2 - 2 := by ring
            have hsub0 : z ≠ z + 2 - 0 := by rw [sub_zero]; exact hne_add2 z
            rw [ite_eq_right hsub0, ite_eq_left hsub2, ite_eq_right hxz, ite_eq_left rfl, zero_add]
          · have hsub0 : z ≠ x - 0 := fun h ↦ hxz (by simpa using h.symm)
            have hsub2 : z ≠ x - 2 := fun h ↦ hxz2 (by rw [h, sub_add_cancel])
            rw [ite_eq_right hsub0, ite_eq_right hsub2, ite_eq_right hxz, ite_eq_right hxz2,
              add_zero]
      trans ∑ x : ZMod 4,
          ((if x = z then π (z, 0) else 0) + (if x = z + 2 then π (z + 2, 2) else 0))
      · exact Fintype.sum_congr _ _ fun x ↦ by convert hrow x
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ z), ite_eq_left (Finset.mem_univ (z + 2))]
    have heq_sums : p₁ 0 + p₁ 2 = p₃ 0 + p₃ 2 := by
      rw [hm1 0, hm1 2, hdiff_sum 0, hdiff_sum 2, zero_add,
        show (2 : ZMod 4) + 2 = 0 by decide]; ac_rfl
    have hcontra := congrArg ENNReal.toReal heq_sums
    rw [heven₁, heven₃] at hcontra; norm_num at hcontra

end CounterexampleLemma53

section AppendixBRenyi

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Counterexample to the `exp(σ_ent[A])` normalization for `exp(H₁(U_A + U_A))`**:
on `G = ℤ`, for `A = {0}`, `X = U_A + U_A` satisfies `exp(H₁(X)) = 1`, whereas
`exp(σ_ent[A]) * |A| = exp(1) ≠ 1`. -/
theorem counterexample_renyi_exp_H1 :
    let A : Finset ℤ := {0}
    let hA : A.Nonempty := Finset.singleton_nonempty 0
    let X := (PMF.uniformFinset A hA).addConv (PMF.uniformFinset A hA)
    Real.exp (pmfEntropy X) = 1 ∧
      Real.exp (entropicDoublingFinset A hA) * (#A : ℝ) = Real.exp 1 ∧
      Real.exp (pmfEntropy X) ≠ Real.exp (entropicDoublingFinset A hA) * (#A : ℝ) := by
  intro A hA X
  have hX : X = PMF.pure 0 := by
    dsimp [X]; rw [PMF.uniformFinset_singleton, PMF.addConv_pure_right, PMF.pure_map]; simp
  have hexp1 : Real.exp (pmfEntropy X) = 1 := by rw [hX, pmfEntropy_pure, Real.exp_zero]
  have hexp2 : Real.exp (entropicDoublingFinset A hA) * (#A : ℝ) = Real.exp 1 := by
    rw [entropicDoublingFinset_singleton_zero_int]; simp [A]
  refine ⟨hexp1, hexp2, ?_⟩
  rw [hexp1, hexp2]; exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne

private lemma addEnergy_le_card_pow_four (A : Finset G) : E[A] ≤ #A ^ 4 := by
  rw [Finset.addEnergy, show #A ^ 4 = #((A ×ˢ A) ×ˢ (A ×ˢ A)) by
    simp only [Finset.card_product]; ring]
  exact Finset.card_filter_le _ _

/-- **Repaired Rényi entropy identities for `U_A + U'_A`**: for every nonempty finite subset `A`
of an abelian group `G` and independent sum `X = U_A + U'_A`:
1. `exp(H₀(X)) = |A + A|`,
2. `exp(H₁(X)) = σ_ent[A] * |A|`,
3. `exp(H₂(X)) = |A|⁴ / E[A]`. -/
theorem renyi_identities_uniformFinset {A : Finset G} (hA : A.Nonempty) :
    let X := (PMF.uniformFinset A hA).addConv (PMF.uniformFinset A hA)
    Real.exp (pmfRenyiEntropy 0 X).toReal = (#(A + A) : ℝ) ∧
      Real.exp (pmfRenyiEntropy 1 X).toReal = entropicDoublingFinset A hA * (#A : ℝ) ∧
      Real.exp (pmfRenyiEntropy 2 X).toReal = (#A : ℝ) ^ 4 / (E[A] : ℝ) := by
  intro X
  let u := PMF.uniformFinset A hA
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hAApos : (0 : ℝ) < #(A + A) := Nat.cast_pos.mpr (hA.add hA).card_pos
  have hEpos : (0 : ℝ) < (E[A] : ℝ) := Nat.cast_pos.mpr (Finset.addEnergy_self_pos hA)
  have hsupp_eq : X.support = ((A + A : Finset G) : Set G) := by
    dsimp [X]; rw [PMF.support_addConv, PMF.support_uniformFinset, Finset.coe_add]
  have hH0 : Real.exp (pmfRenyiEntropy 0 X).toReal = (#(A + A) : ℝ) := by
    rw [pmfRenyiEntropy_zero, pmfHartleyEntropy_def, hsupp_eq, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.log_pos_real (Nat.cast_ne_zero.mpr (hA.add hA).card_pos.ne')
        (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast, EReal.real_coe_toENNReal,
      ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (hA.add hA).card_pos)),
      Real.exp_log hAApos]
  have hH1 : Real.exp (pmfRenyiEntropy 1 X).toReal = entropicDoublingFinset A hA * (#A : ℝ) := by
    rw [pmfRenyiEntropy_one, ← pmfEntropy_def, entropicDoublingFinset_def, entropicDoubling_def,
      Real.exp_sub, pmfEntropy_uniformFinset A hA, Real.exp_log hApos, div_mul_cancel₀ _ hApos.ne']
  have hH2 : Real.exp (pmfRenyiEntropy 2 X).toReal = (#A : ℝ) ^ 4 / (E[A] : ℝ) := by
    rw [pmfRenyiEntropy_of_ne (by norm_num) (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hp_apply : ∀ x : G, (X x).toReal =
        (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = x} : ℝ) / (#A : ℝ) ^ 2 := fun x ↦ by
      have htsum : X x =
          ∑ xy ∈ A ×ˢ A, if x = xy.1 + xy.2 then (#A : ℝ≥0∞)⁻¹ * (#A : ℝ≥0∞)⁻¹ else 0 := by
        dsimp only [X]
        rw [PMF.addConv_def, PMF.map_apply, tsum_eq_sum (s := A ×ˢ A) fun xy hxy ↦ by
          simp only [PMF.prod_apply, PMF.uniformFinset_apply, Finset.mem_product,
            not_and_or] at hxy ⊢
          rcases hxy with h1 | h2
          · simp [h1]
          · simp [h2]]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        rcases Finset.mem_product.1 hxy with ⟨h1, h2⟩; simp [h1, h2]
      have hcard_eq :
          ∑ xy ∈ A ×ˢ A, (if x = xy.1 + xy.2 then (#A : ℝ≥0∞)⁻¹ * (#A : ℝ≥0∞)⁻¹ else 0) =
          (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = x} : ℝ≥0∞) * ((#A : ℝ≥0∞)⁻¹ * (#A : ℝ≥0∞)⁻¹) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfil : (A ×ˢ A).filter (fun xy ↦ x = xy.1 + xy.2) =
            (A ×ˢ A).filter (fun xy ↦ xy.1 + xy.2 = x) := by ext xy; simp [eq_comm]
        rw [hfil]
      rw [htsum, hcard_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, sq, mul_inv]
    have htsum_eq : ∑' x : G, X x ^ (2 : ℝ) = ENNReal.ofReal ((E[A] : ℝ) / (#A : ℝ) ^ 4) := by
      rw [tsum_eq_sum (s := A + A) fun x hx ↦ by
        have hx_not : x ∉ X.support := by rw [hsupp_eq, Finset.mem_coe]; exact hx
        simp [(X.apply_eq_zero_iff x).2 hx_not]]
      have hcongr : ∑ x ∈ A + A, X x ^ (2 : ℝ) =
          ∑ x ∈ A + A, ENNReal.ofReal ((X x).toReal ^ 2) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
            ENNReal.ofReal_toReal (X.apply_ne_top x)]
      rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ sq_nonneg _]
      congr 1; simp_rw [hp_apply, div_pow, ← Finset.sum_div]
      rw [show (∑ x ∈ A + A, (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = x} : ℝ) ^ 2) = (E[A] : ℝ) by
        rw [Finset.addEnergy_eq_sum_sq']; push_cast; rfl]
      ring
    have hSpos : 0 < (E[A] : ℝ) / (#A : ℝ) ^ 4 := div_pos hEpos (pow_pos hApos 4)
    rw [htsum_eq, ENNReal.log_ofReal_of_pos hSpos]
    have hval_eq :
        (((1 - (2 : ℝ))⁻¹ : ℝ) * (Real.log ((E[A] : ℝ) / (#A : ℝ) ^ 4) : EReal)).toENNReal =
        ENNReal.ofReal (Real.log ((#A : ℝ) ^ 4 / (E[A] : ℝ))) := by
      rw [← EReal.coe_mul, EReal.real_coe_toENNReal, show (1 - (2 : ℝ))⁻¹ = -1 by norm_num,
        neg_one_mul, ← Real.log_inv, inv_div]
    rw [hval_eq, ENNReal.toReal_ofReal (Real.log_nonneg (by
        rw [one_le_div hEpos]; exact_mod_cast addEnergy_le_card_pow_four A)),
      Real.exp_log (div_pos (pow_pos hApos 4) hEpos)]
  exact ⟨hH0, hH1, hH2⟩

end AppendixBRenyi

section CounterexampleProp13Subgroup

/-- **Counterexample showing strict subgroup distance can be `(1 / 2) * log 2 < log 2`**:
for `G = ZMod 2`, `H = ⊤`, and `H' = ⊥`, we have `H ≠ H'`, yet `H + H' = H` has size `|H|` rather
than `≥ 2 max(|H|, |H'|)` and `d_ent(U_H, U_{H'}) = (1 / 2) * log 2 < log 2`. -/
theorem counterexample_prop13_subgroup_dist_lt_log_two :
    ∃ (H H' : AddSubgroup (ZMod 2)) (H_fin H'_fin : Finset (ZMod 2))
      (_ : (H : Set (ZMod 2)) = (H_fin : Set (ZMod 2)))
      (_ : (H' : Set (ZMod 2)) = (H'_fin : Set (ZMod 2)))
      (hH : H_fin.Nonempty) (hH' : H'_fin.Nonempty),
      H ≠ H' ∧
      entropicRuzsaDist (PMF.uniformFinset H_fin hH) (PMF.uniformFinset H'_fin hH') =
        (1 / 2 : ℝ) * Real.log 2 ∧
      entropicRuzsaDist (PMF.uniformFinset H_fin hH) (PMF.uniformFinset H'_fin hH') <
        Real.log 2 := by
  let H : AddSubgroup (ZMod 2) := ⊤; let H' : AddSubgroup (ZMod 2) := ⊥
  let H_fin : Finset (ZMod 2) := Finset.univ; let H'_fin : Finset (ZMod 2) := {0}
  have hHne : H_fin.Nonempty := ⟨0, Finset.mem_univ _⟩
  have hH'ne : H'_fin.Nonempty := Finset.singleton_nonempty 0
  have hne : H ≠ H' := fun heq ↦ by
    have h1 : (1 : ZMod 2) ∈ H' := heq ▸ (by simp [H] : (1 : ZMod 2) ∈ H)
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  have hdist : entropicRuzsaDist (PMF.uniformFinset H_fin hHne)
      (PMF.uniformFinset H'_fin hH'ne) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [show PMF.uniformFinset H'_fin hH'ne = PMF.pure 0 from PMF.uniformFinset_singleton 0,
      entropicRuzsaDist_pure_right, pmfEntropy_uniformFinset H_fin hHne,
      show #H_fin = 2 from by simp [H_fin, ZMod.card]]
    ring
  exact ⟨H, H', H_fin, H'_fin, by simp [H, H_fin], by ext x; simp [H', H'_fin], hHne, hH'ne,
    hne, hdist, by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩

end CounterexampleProp13Subgroup

end Papers.arxiv_2306_13403

end
