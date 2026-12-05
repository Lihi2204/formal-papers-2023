module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.Defs
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1: Matching Almost Everywhere for Symmetric Golden Maps

This module formalizes Subsection 2.1 of Dajani and Sanderson (arXiv:2301.08623):
- explicit orbit cases (i)–(vi) across `[1, β]`,
- Proposition 2.1 (`difference_of_orbits`) and Figure 2 transition rules,
- Proposition 2.2 (`hasSMatching_iff_same_time`) and matching-index properties,
- Equation (5) (`matching_final_digits` and `matching_of_final_digits`),
- Lemma 2.3 (`ell_alpha_iff_matching`, `matchingIndex_eq_ellAlpha_add`),
- Corollary 2.4 (`S_alpha_matching_hole`, plus `erratum_S_alpha_matching_hole_beta`),
- Lemma 2.5 (`S_alpha_and_B`) and Corollary 2.6 (`B_matching_hole`),
- Parry's invariant density and ergodicity of the golden mean `β`-transformation `B`
  (`parryDensity_β_eq`, `parryMeasure_β_Ico_inv_β`, `ergodic_B_parryMeasure`),
- Proposition 2.7 (`matching_ae`),
- Lemma 2.8 (`T_as_passage_of_S`) and Proposition 2.9 (`T_matching_iff_S_matching`).
-/

@[expose] public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Private `ℕ∞` infimum, definitional bridges, and orbit helpers -/

private lemma J_neg_eq : J_neg = Ico (-1) (-(1 / β)) := rfl
private lemma J_zero_eq : J_zero = Icc (-(1 / β)) (1 / β) := rfl
private lemma J_pos_eq : J_pos = Ioc (1 / β) 1 := rfl
private lemma digitB_eq (x : ℝ) : digitB x = if x < 1 / β then 0 else 1 := rfl
private lemma dSeq_eq (α : ℝ) (k : ℕ) : dSeq α k = digitT ((S α)^[k] 1) := rfl
private lemma eSeq_eq (α : ℝ) (k : ℕ) : eSeq α k = digitT ((S α)^[k] (1 - α)) := rfl
private lemma matchingIndex_eq (α : ℝ) :
    matchingIndex α =
      sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ 1 ≤ k ∧ (S α)^[k] 1 = (S α)^[k] (1 - α)} := rfl
private lemma ellAlphaPt_eq (α x : ℝ) :
    ellAlphaPt α x = sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ (S α)^[k] |x| ≤ 0} - 1 := rfl
private lemma ellAlpha_eq (α : ℝ) :
    ellAlpha α = min (ellAlphaPt α 1) (ellAlphaPt α (1 - α)) := rfl

private lemma sInf_natCast_lt_top_iff (P : ℕ → Prop) :
    sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ P k} < ⊤ ↔ ∃ k : ℕ, P k := by
  rw [lt_top_iff_ne_top, ne_eq, sInf_eq_top]
  exact ⟨fun h => by by_contra hall; push Not at hall; exact h fun _ ⟨k, _, hk⟩ => (hall k hk).elim,
    fun ⟨k, hk⟩ hall => ENat.natCast_ne_top k (hall k ⟨k, rfl, hk⟩)⟩

private lemma sInf_natCast_eq_coe_iff (P : ℕ → Prop) (n : ℕ) :
    sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ P k} = (n : ℕ∞) ↔ P n ∧ ∀ k < n, ¬ P k := by
  classical
  refine ⟨fun h => ?_, fun ⟨hn, hlt⟩ => le_antisymm (sInf_le ⟨n, rfl, hn⟩)
    (le_sInf fun _ ⟨k, hk, hPk⟩ =>
      hk ▸ Nat.cast_le.mpr (by by_contra h; exact hlt k (by omega) hPk))⟩
  obtain ⟨k₀, hk₀⟩ := (sInf_natCast_lt_top_iff P).mp (h ▸ ENat.natCast_lt_top n)
  have hmin : sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ P k} = (Nat.find ⟨k₀, hk₀⟩ : ℕ∞) :=
    le_antisymm (sInf_le ⟨_, rfl, Nat.find_spec ⟨k₀, hk₀⟩⟩)
      (le_sInf fun _ ⟨k, hk, hPk⟩ => hk ▸ Nat.cast_le.mpr (Nat.find_min' ⟨k₀, hk₀⟩ hPk))
  have hne : Nat.find ⟨k₀, hk₀⟩ = n := Nat.cast_injective (hmin.symm.trans h)
  exact ⟨hne ▸ Nat.find_spec ⟨k₀, hk₀⟩, fun k hk => Nat.find_min ⟨k₀, hk₀⟩ (hne.symm ▸ hk)⟩

private lemma sInf_natCast_eq_top_iff (P : ℕ → Prop) :
    sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ P k} = ⊤ ↔ ∀ k : ℕ, ¬ P k := by
  rw [← not_lt_top_iff, sInf_natCast_lt_top_iff]; push Not; rfl
private lemma sInf_natCast_eq_of_iff {P Q : ℕ → Prop} (h : ∀ k, P k ↔ Q k) :
    sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ P k} = sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ Q k} := by
  congr 1; ext m; exact exists_congr fun k => and_congr_right fun _ => h k
private lemma S_iterate_eq_of_le {α : ℝ} {k n : ℕ} (hkn : k ≤ n)
    (heq : (S α)^[k] 1 = (S α)^[k] (1 - α)) : (S α)^[n] 1 = (S α)^[n] (1 - α) := by
  rw [← Nat.sub_add_cancel hkn, Function.iterate_add_apply, Function.iterate_add_apply, heq]
private lemma iterate_mod_of_eq {f : ℝ → ℝ} {x : ℝ} {p : ℕ} (hp : f^[p] x = x) (k : ℕ) :
    f^[k] x = f^[k % p] x := by
  have hmul (q : ℕ) : f^[p * q] x = x :=
    Nat.rec rfl (fun _ ih => by rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hp]) q
  conv_lhs => rw [← Nat.div_add_mod k p, add_comm, Function.iterate_add_apply, hmul]
private lemma one_sub_α_mem_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) : 1 - α ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hα.2, β_lt_two], by linarith [hα.1]⟩
private lemma S_iterate_one_mem_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (k : ℕ) :
    (S α)^[k] 1 ∈ Icc (-1 : ℝ) 1 := S_iterate_mem_Icc hα ⟨by norm_num, le_rfl⟩ k
private lemma S_iterate_one_sub_mem_Icc {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (k : ℕ) :
    (S α)^[k] (1 - α) ∈ Icc (-1 : ℝ) 1 := S_iterate_mem_Icc hα (one_sub_α_mem_Icc hα) k
private lemma α_div_β_eq (α : ℝ) : α / β = α * (β - 1) := by rw [div_eq_mul_one_div, inv_β_eq]
private lemma S_inv_β (α : ℝ) : S α (1 / β) = 1 := by
  rw [S_of_mem_J_zero ⟨by linarith [inv_β_pos], le_rfl⟩, mul_one_div_cancel β_ne_zero]
private lemma S_inv_β_sq (α : ℝ) : S α (1 / β ^ 2) = 1 / β := by
  rw [S_of_mem_J_zero (by
    rw [J_zero_eq, mem_Icc, inv_β_eq, inv_β_sq_eq]
    exact ⟨by linarith [β_lt_two], by linarith [three_halves_lt_β]⟩), inv_β_sq_eq, inv_β_eq]
  nlinarith [β_sq]
private lemma S_inv_β_cube (α : ℝ) : S α (1 / β ^ 3) = 1 / β ^ 2 := by
  rw [S_of_mem_J_zero (by
    rw [J_zero_eq, mem_Icc, inv_β_eq, inv_β_cube_eq]
    exact ⟨by linarith [three_halves_lt_β], by linarith [β_lt_two]⟩), inv_β_cube_eq, inv_β_sq_eq]
  nlinarith [β_sq]
private lemma S_two_eq {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (h1 : S α 1 ∈ J_zero) (g1 : S α (1 - α) ∈ J_zero) :
    (S α)^[2] 1 = β ^ 2 - β * α ∧ (S α)^[2] (1 - α) = β ^ 2 - β ^ 2 * α :=
  ⟨by rw [Function.iterate_succ_apply', Function.iterate_one, S_of_mem_J_zero h1, S_one]; ring,
   by rw [Function.iterate_succ_apply', Function.iterate_one, S_of_mem_J_zero g1,
     S_one_sub_α hα]; ring⟩
private lemma ceil_β : ⌈β⌉₊ = 2 := le_antisymm
  (Nat.ceil_le.mpr (by norm_num; exact β_lt_two.le))
  (Nat.lt_ceil.mpr (by norm_num; exact one_lt_β))
private lemma enat_sub_one_eq {n : ℕ} (hn : 1 ≤ n) : (n : ℕ∞) - 1 = ((n - 1 : ℕ) : ℕ∞) := by
  cases n with | zero => omega | succ n => simp

/-! ### Explicit orbit cases (i)–(vi) -/

/-- Case (i): for `α ∈ (1 + 1/β², β]`, matching occurs at index `2` with digits `1, 0` and
`0, -1`. -/
theorem orbit_case_i {α : ℝ} (hα : α ∈ Ioc (1 + 1 / β ^ 2) β) :
    S α 1 ∈ Ico (0 : ℝ) (1 / β ^ 3) ∧ S α 1 ∈ J_zero ∧ S α (1 - α) ∈ J_neg ∧
    (S α)^[2] 1 = (S α)^[2] (1 - α) ∧ (S α)^[2] 1 ∈ J_zero ∧
    HasSMatching α ∧ matchingIndex α = 2 ∧
    dSeq α 0 = 1 ∧ dSeq α 1 = 0 ∧ eSeq α 0 = 0 ∧ eSeq α 1 = -1 := by
  have h1 : 3 - β < α := by have := hα.1; rw [inv_β_sq_eq] at this; linarith
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨by linarith [β_lt_two], hα.2⟩
  have hS1_Ico : S α 1 ∈ Ico (0 : ℝ) (1 / β ^ 3) := by
    rw [S_one, mem_Ico, inv_β_cube_eq]; exact ⟨by linarith [hα.2], by linarith⟩
  have hS1_J0 : S α 1 ∈ J_zero := by
    rw [J_zero_eq, mem_Icc, inv_β_eq]; have h := hS1_Ico; rw [inv_β_cube_eq] at h
    exact ⟨by linarith [one_lt_β, h.1], by linarith [β_lt_two, h.2]⟩
  have hS1a_Jn : S α (1 - α) ∈ J_neg := by
    rw [S_one_sub_α hαIcc, J_neg_eq, mem_Ico, inv_β_eq]
    exact ⟨by nlinarith [hα.2, β_sq, β_pos], by nlinarith [h1, β_sq, β_pos]⟩
  have h2_eq : (S α)^[2] 1 = (S α)^[2] (1 - α) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, S_of_mem_J_zero hS1_J0, S_one,
      Function.iterate_succ_apply', Function.iterate_one, S_of_mem_J_neg hS1a_Jn,
      S_one_sub_α hαIcc]; nlinarith [β_sq]
  have hm : matchingIndex α = 2 := by
    rw [matchingIndex_eq, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, sInf_natCast_eq_coe_iff]
    refine ⟨⟨by omega, h2_eq⟩, fun k hk ⟨hk1, hkeq⟩ => ?_⟩
    obtain rfl : k = 1 := by omega
    rw [Function.iterate_one] at hkeq; linarith [hS1_Ico.1, hS1a_Jn.2, inv_β_pos]
  refine ⟨hS1_Ico, hS1_J0, hS1a_Jn, h2_eq, h2_eq ▸ S_mem_J_zero_of_mem_J_neg hαIcc hS1a_Jn,
    ⟨2, 2, by omega, by omega, h2_eq⟩, hm, ?_, ?_, ?_, ?_⟩ <;>
    simp only [dSeq_eq, eSeq_eq, Function.iterate_zero_apply, Function.iterate_one, digitT_one,
      digitT_of_mem_J_zero hS1_J0, digitT_of_mem_J_zero (one_sub_α_mem_J_zero hαIcc),
      digitT_of_mem_J_neg hS1a_Jn]

/-- Case (ii): at `α = 1 + 1/β²`, both orbits are 4-periodic, disjoint in sign, and
`S_α` has no matching. -/
theorem orbit_case_ii :
    let α : ℝ := 1 + 1 / β ^ 2
    (∀ k : ℕ, (S α)^[k] 1 =
      if k % 4 = 0 then 1 else if k % 4 = 1 then 1 / β ^ 3
      else if k % 4 = 2 then 1 / β ^ 2 else 1 / β) ∧
    (∀ k : ℕ, (S α)^[k] (1 - α) =
      if k % 4 = 0 then -(1 / β ^ 2) else if k % 4 = 1 then -(1 / β)
      else if k % 4 = 2 then -1 else -(1 / β ^ 3)) ∧
    ¬ HasSMatching α ∧
    (∀ j : ℕ, (S α)^[j] 1 - (S α)^[j] (1 - α) ∈ ({α / β, α} : Set ℝ)) := by
  set α : ℝ := 1 + 1 / β ^ 2 with hα_def
  have h1 : S α 1 = 1 / β ^ 3 := by rw [S_one, hα_def, inv_β_sq_eq, inv_β_cube_eq]; ring
  have h2 : (S α)^[2] 1 = 1 / β ^ 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, S_inv_β_cube]
  have h3 : (S α)^[3] 1 = 1 / β := by rw [Function.iterate_succ_apply', h2, S_inv_β_sq]
  have h4 : (S α)^[4] 1 = 1 := by rw [Function.iterate_succ_apply', h3, S_inv_β]
  have horb1 (k : ℕ) : (S α)^[k] 1 =
      if k % 4 = 0 then 1 else if k % 4 = 1 then 1 / β ^ 3
      else if k % 4 = 2 then 1 / β ^ 2 else 1 / β := by
    rw [iterate_mod_of_eq h4 k]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with hm | hm | hm | hm <;>
      simp [hm, h1, h2, h3]
  have horb2 (k : ℕ) : (S α)^[k] (1 - α) = -(S α)^[k + 2] 1 := by
    rw [show 1 - α = -((S α)^[2] 1) by rw [h2, hα_def]; ring,
      S_iterate_neg, ← Function.iterate_add_apply]
  have horb2' (k : ℕ) : (S α)^[k] (1 - α) =
      if k % 4 = 0 then -(1 / β ^ 2) else if k % 4 = 1 then -(1 / β)
      else if k % 4 = 2 then -1 else -(1 / β ^ 3) := by
    rw [horb2, horb1]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with hm | hm | hm | hm <;>
      simp [hm, show (k + 2) % 4 = (k % 4 + 2) % 4 by omega]
  have hpos (k : ℕ) : 0 < (S α)^[k] 1 := by rw [horb1]; split_ifs <;> positivity [β_pos]
  refine ⟨horb1, horb2', fun ⟨M, N, _, _, hMN⟩ => by
    rw [horb2] at hMN; linarith [hpos M, hpos (N + 2)], fun j => ?_⟩
  rw [horb1, horb2', mem_insert_iff, mem_singleton_iff]
  have hα_div : α / β = 1 / β + 1 / β ^ 3 := by rw [hα_def]; field_simp [β_ne_zero]
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with hm | hm | hm | hm
  · right; simp [hm, hα_def]
  · left; simp [hm, hα_div]; ring
  · right; simp [hm, hα_def]; ring
  · left; simp [hm, hα_div]

/-- Case (iii): for `α ∈ (1 + 1/β³, 1 + 1/β²)`, matching occurs at index `4` with digits
`1, 0, 0, 1` and `0, 0, -1, 0`. -/
theorem orbit_case_iii {α : ℝ} (hα : α ∈ Ioo (1 + 1 / β ^ 3) (1 + 1 / β ^ 2)) :
    (S α)^[4] 1 = (S α)^[4] (1 - α) ∧ (S α)^[4] 1 ∈ J_zero ∧
    HasSMatching α ∧ matchingIndex α = 4 ∧
    (dSeq α 0, dSeq α 1, dSeq α 2, dSeq α 3) = (1, 0, 0, 1) ∧
    (eSeq α 0, eSeq α 1, eSeq α 2, eSeq α 3) = (0, 0, -1, 0) ∧
    (∀ j : ℕ, (S α)^[j] 1 - (S α)^[j] (1 - α) ∈ ({0, α / β, α, β * α} : Set ℝ)) := by
  have hlo : 2 * β - 2 < α := by have := hα.1; rw [inv_β_cube_eq] at this; linarith
  have hhi : α < 3 - β := by have := hα.2; rw [inv_β_sq_eq] at this; linarith
  have hαIcc : α ∈ Icc (1 : ℝ) β :=
    ⟨by linarith [three_halves_lt_β], by linarith [three_halves_lt_β]⟩
  have h1_J0 : S α 1 ∈ J_zero := by
    rw [S_one, J_zero_eq, mem_Icc, inv_β_eq]; constructor <;> linarith [three_halves_lt_β, β_lt_two]
  have g1_J0 : S α (1 - α) ∈ J_zero := by
    rw [S_one_sub_α hαIcc, J_zero_eq, mem_Icc, inv_β_eq]
    constructor <;> nlinarith [β_sq, three_halves_lt_β, β_lt_two]
  obtain ⟨h2_eq, g2_eq⟩ := S_two_eq hαIcc h1_J0 g1_J0
  have h2_J0 : (S α)^[2] 1 ∈ J_zero := by
    rw [h2_eq, J_zero_eq, mem_Icc, inv_β_eq]
    constructor <;> nlinarith [β_sq, three_halves_lt_β, β_lt_two]
  have g2_Jn : (S α)^[2] (1 - α) ∈ J_neg := by
    rw [g2_eq, J_neg_eq, mem_Ico, inv_β_eq]
    constructor <;> nlinarith [β_sq, three_halves_lt_β, β_lt_two]
  have h3_eq : (S α)^[3] 1 = β ^ 3 - β ^ 2 * α := by
    rw [Function.iterate_succ_apply', S_of_mem_J_zero h2_J0, h2_eq]; ring
  have g3_eq : (S α)^[3] (1 - α) = β ^ 3 - (β ^ 3 - 1) * α := by
    rw [Function.iterate_succ_apply', S_of_mem_J_neg g2_Jn, g2_eq]; ring
  have h3_Jp : (S α)^[3] 1 ∈ J_pos := by
    rw [h3_eq, J_pos_eq, mem_Ioc, inv_β_eq]
    constructor <;> nlinarith [β_cube, β_sq, three_halves_lt_β, β_lt_two]
  have g3_J0 : (S α)^[3] (1 - α) ∈ J_zero := by
    rw [g3_eq, J_zero_eq, mem_Icc, inv_β_eq]
    constructor <;> nlinarith [β_cube, β_sq, three_halves_lt_β, β_lt_two]
  have h4_eq : (S α)^[4] 1 = (S α)^[4] (1 - α) := by
    rw [Function.iterate_succ_apply', S_of_mem_J_pos h3_Jp, h3_eq,
      Function.iterate_succ_apply', S_of_mem_J_zero g3_J0, g3_eq]
    nlinarith [β_pow_four, β_cube, β_sq]
  have hd1 : (S α)^[1] 1 - (S α)^[1] (1 - α) = α / β := by
    rw [Function.iterate_one, S_one, S_one_sub_α hαIcc, α_div_β_eq]; ring
  have hd2 : (S α)^[2] 1 - (S α)^[2] (1 - α) = α := by rw [h2_eq, g2_eq]; nlinarith [β_sq]
  have hd3 : (S α)^[3] 1 - (S α)^[3] (1 - α) = α / β := by
    rw [h3_eq, g3_eq, α_div_β_eq]; nlinarith [β_cube, β_sq]
  have hm : matchingIndex α = 4 := by
    rw [matchingIndex_eq, show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, sInf_natCast_eq_coe_iff]
    refine ⟨⟨by omega, h4_eq⟩, fun k hk ⟨hk1, hkeq⟩ => ?_⟩
    have : 0 < α / β := div_pos (by linarith [hαIcc.1]) β_pos
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
      linarith [hd1, hd2, hd3, hαIcc.1]
  refine ⟨h4_eq, by rw [Function.iterate_succ_apply']; exact S_mem_J_zero_of_mem_J_pos hαIcc h3_Jp,
    ⟨4, 4, by omega, by omega, h4_eq⟩, hm,
    by simp only [dSeq_eq, Function.iterate_zero_apply, Function.iterate_one, digitT_one,
      digitT_of_mem_J_zero h1_J0, digitT_of_mem_J_zero h2_J0, digitT_of_mem_J_pos h3_Jp],
    by simp only [eSeq_eq, Function.iterate_zero_apply, Function.iterate_one,
      digitT_of_mem_J_zero (one_sub_α_mem_J_zero hαIcc), digitT_of_mem_J_zero g1_J0,
      digitT_of_mem_J_neg g2_Jn, digitT_of_mem_J_zero g3_J0], fun j => ?_⟩
  rcases lt_or_ge j 4 with hj | hj
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      first | (rw [hd1]; simp) | (rw [hd2]; simp) | (rw [hd3]; simp) | simp
  · rw [S_iterate_eq_of_le hj h4_eq, sub_self]; simp

/-- Case (iv): at `α = 1 + 1/β³`, `1` is 3-periodic, `S_α^k(1 - α) = -S_α^k(1)` for `k ≥ 1`,
`S_α` has no matching, and orbit differences lie in `{α/β, α, β*α}`. -/
theorem orbit_case_iv :
    let α : ℝ := 1 + 1 / β ^ 3
    (∀ k : ℕ, (S α)^[k] 1 =
      if k % 3 = 0 then 1 else if k % 3 = 1 then 1 / β ^ 2 else 1 / β) ∧
    (∀ k : ℕ, 1 ≤ k → (S α)^[k] (1 - α) = -(S α)^[k] 1) ∧
    ¬ HasSMatching α ∧
    (∀ j : ℕ, (S α)^[j] 1 - (S α)^[j] (1 - α) ∈ ({α / β, α, β * α} : Set ℝ)) := by
  set α : ℝ := 1 + 1 / β ^ 3 with hα_def
  have hα_eq : α = 2 / β := one_add_inv_β_cube_eq
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨by rw [hα_def, inv_β_cube_eq]; linarith [three_halves_lt_β],
    (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β).le⟩
  have h1 : S α 1 = 1 / β ^ 2 := by rw [S_one, hα_def, inv_β_cube_eq, inv_β_sq_eq]; ring
  have h2 : (S α)^[2] 1 = 1 / β := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, S_inv_β_sq]
  have h3 : (S α)^[3] 1 = 1 := by rw [Function.iterate_succ_apply', h2, S_inv_β]
  have horb1 (k : ℕ) : (S α)^[k] 1 =
      if k % 3 = 0 then 1 else if k % 3 = 1 then 1 / β ^ 2 else 1 / β := by
    rw [iterate_mod_of_eq h3 k]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hm | hm | hm <;> simp [hm, h1, h2]
  have hS1a : S α (1 - α) = -(S α 1) := by
    rw [S_one_sub_α hαIcc, h1, hα_def, inv_β_cube_eq, inv_β_sq_eq]; nlinarith [β_sq]
  have horb2 (k : ℕ) (hk : 1 ≤ k) : (S α)^[k] (1 - α) = -(S α)^[k] 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hS1a, S_iterate_neg]
  have hpos (k : ℕ) : 0 < (S α)^[k] 1 := by rw [horb1]; split_ifs <;> positivity [β_pos]
  refine ⟨horb1, horb2, fun ⟨M, N, _, hN, hMN⟩ => by
    rw [horb2 N hN] at hMN; linarith [hpos M, hpos N], fun j => ?_⟩
  cases j with
  | zero => simp
  | succ j =>
    rw [horb2 (j + 1) (Nat.succ_pos _), sub_neg_eq_add, horb1, mem_insert_iff, mem_insert_iff,
      mem_singleton_iff]
    rcases (by omega : (j + 1) % 3 = 0 ∨ (j + 1) % 3 = 1 ∨ (j + 1) % 3 = 2) with hm | hm | hm
    · right; right; simp only [hm, ↓reduceIte, hα_eq]; field_simp [β_ne_zero]; ring
    · left; simp only [hm, Nat.one_ne_zero, ↓reduceIte, hα_eq]; field_simp [β_ne_zero]; ring
    · right; left; simp only [hm, Nat.reduceEqDiff, ↓reduceIte, hα_eq]; ring

/-- Case (v): for `α ∈ (1, 1 + 1/β³)`, the first four digits of `1` are `1, 0, 1, 0` and the
first three digits of `1 - α` are `0, 0, 0`. -/
theorem orbit_case_v {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) (1 + 1 / β ^ 3)) :
    S α 1 ∈ Ioo (1 / β ^ 2) (1 / β) ∧ S α (1 - α) ∈ Ioo (-(1 / β ^ 2)) 0 ∧
    (S α)^[2] 1 ∈ Ioo (1 / β) 1 ∧ (S α)^[2] (1 - α) ∈ Ioo (-(1 / β)) 0 ∧
    (S α)^[3] 1 ∈ Ioo (-(1 / β ^ 3)) (1 / β) ∧ (S α)^[3] (1 - α) ∈ Ioo (-1 : ℝ) 0 ∧
    (dSeq α 0, dSeq α 1, dSeq α 2, dSeq α 3) = (1, 0, 1, 0) ∧
    (eSeq α 0, eSeq α 1, eSeq α 2) = (0, 0, 0) := by
  have hhi : α < 2 * β - 2 := by have := hα.2; rw [inv_β_cube_eq] at this; linarith
  have hαIcc : α ∈ Icc (1 : ℝ) β :=
    ⟨hα.1.le, (hα.2.trans (one_add_inv_β_cube_lt.trans one_add_inv_β_sq_lt_β)).le⟩
  have h1 : S α 1 ∈ Ioo (1 / β ^ 2) (1 / β) := by
    rw [S_one, mem_Ioo, inv_β_sq_eq, inv_β_eq]; exact ⟨by linarith, by linarith [hα.1]⟩
  have g1 : S α (1 - α) ∈ Ioo (-(1 / β ^ 2)) 0 := by
    rw [S_one_sub_α hαIcc, mem_Ioo, inv_β_sq_eq]
    exact ⟨by nlinarith [β_sq, β_pos], by nlinarith [hα.1, β_pos]⟩
  have h1_J0 : S α 1 ∈ J_zero :=
    ⟨by rw [inv_β_eq]; linarith [h1.1, inv_β_sq_eq, three_halves_lt_β, β_lt_two], h1.2.le⟩
  have g1_J0 : S α (1 - α) ∈ J_zero := ⟨by
    rw [inv_β_eq]; linarith [g1.1, inv_β_sq_eq, three_halves_lt_β, β_lt_two],
    by linarith [g1.2, inv_β_pos]⟩
  obtain ⟨h2_eq, g2_eq⟩ := S_two_eq hαIcc h1_J0 g1_J0
  have h2 : (S α)^[2] 1 ∈ Ioo (1 / β) 1 := by
    rw [h2_eq, mem_Ioo, inv_β_eq]; exact ⟨by nlinarith [β_sq, β_pos], by nlinarith [hα.1, β_sq]⟩
  have g2 : (S α)^[2] (1 - α) ∈ Ioo (-(1 / β)) 0 := by
    rw [g2_eq, mem_Ioo, inv_β_eq]; exact ⟨by nlinarith [β_sq, β_pos], by nlinarith [hα.1, β_sq]⟩
  have h2_Jp : (S α)^[2] 1 ∈ J_pos := ⟨h2.1, h2.2.le⟩
  have g2_J0 : (S α)^[2] (1 - α) ∈ J_zero := ⟨g2.1.le, by linarith [g2.2, inv_β_pos]⟩
  have h3_eq : (S α)^[3] 1 = β ^ 3 - (β ^ 2 + 1) * α := by
    rw [Function.iterate_succ_apply', S_of_mem_J_pos h2_Jp, h2_eq]; ring
  have g3_eq : (S α)^[3] (1 - α) = β ^ 3 - β ^ 3 * α := by
    rw [Function.iterate_succ_apply', S_of_mem_J_zero g2_J0, g2_eq]; ring
  have h3 : (S α)^[3] 1 ∈ Ioo (-(1 / β ^ 3)) (1 / β) := by
    rw [h3_eq, mem_Ioo, inv_β_cube_eq, inv_β_eq]
    exact ⟨by nlinarith [β_cube, β_sq, three_halves_lt_β], by nlinarith [hα.1, β_cube, β_sq]⟩
  have g3 : (S α)^[3] (1 - α) ∈ Ioo (-1 : ℝ) 0 := by
    rw [g3_eq, mem_Ioo]
    exact ⟨by nlinarith [β_cube, β_sq, pow_pos β_pos 3], by nlinarith [hα.1, β_cube, β_pos]⟩
  have h3_J0 : (S α)^[3] 1 ∈ J_zero :=
    Function.iterate_succ_apply' (S α) 2 1 ▸ S_mem_J_zero_of_mem_J_pos hαIcc h2_Jp
  exact ⟨h1, g1, h2, g2, h3, g3,
    by simp only [dSeq_eq, Function.iterate_zero_apply, Function.iterate_one, digitT_one,
      digitT_of_mem_J_zero h1_J0, digitT_of_mem_J_pos h2_Jp, digitT_of_mem_J_zero h3_J0],
    by simp only [eSeq_eq, Function.iterate_zero_apply, Function.iterate_one,
      digitT_of_mem_J_zero (one_sub_α_mem_J_zero hαIcc), digitT_of_mem_J_zero g1_J0,
      digitT_of_mem_J_zero g2_J0]⟩

/-- Case (vi): at `α = 1`, `1` oscillates between `1` and `1/β`, `0` is fixed, and
`S_1` has no matching. -/
theorem orbit_case_vi :
    (∀ k : ℕ, (S 1)^[k] 1 = if k % 2 = 0 then 1 else 1 / β) ∧
    (∀ k : ℕ, (S 1)^[k] 0 = 0) ∧ ¬ HasSMatching 1 := by
  have h1 : S 1 1 = 1 / β := by rw [S_one, inv_β_eq]
  have h2 : (S 1)^[2] 1 = 1 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, S_inv_β]
  have horb (k : ℕ) : (S 1)^[k] 1 = if k % 2 = 0 then 1 else 1 / β := by
    rw [iterate_mod_of_eq h2 k]
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm, h1]
  refine ⟨horb, S_iterate_zero 1, fun ⟨M, N, _, _, hMN⟩ => ?_⟩
  rw [sub_self, S_iterate_zero, horb] at hMN; split_ifs at hMN <;> linarith [inv_β_pos]

/-! ### Proposition 2.1 and Figure 2 transition rules -/

lemma S_iterate_sub_succ (α : ℝ) (k : ℕ) :
    (S α)^[k + 1] 1 - (S α)^[k + 1] (1 - α) =
      β * ((S α)^[k] 1 - (S α)^[k] (1 - α)) - ((dSeq α k : ℝ) - (eSeq α k : ℝ)) * α := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  change (β * (S α)^[k] 1 - (dSeq α k : ℝ) * α) -
      (β * (S α)^[k] (1 - α) - (eSeq α k : ℝ) * α) = _
  ring

private lemma digitT_pair_of_sub_Ioo {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hlo : 1 / β < x - y) (hhi : x - y < 2 / β) :
    (digitT x, digitT y) = (1, 0) ∨ (digitT x, digitT y) = (0, -1) ∨
      (digitT x, digitT y) = (0, 0) := by
  have h2β : 1 < 2 / β := (one_lt_div β_pos).mpr β_lt_two
  have hsum : 2 / β = 1 / β + 1 / β := by ring
  rcases digitT_mem x with h1 | h1 | h1 <;> rcases digitT_mem y with h2 | h2 | h2 <;>
    first
    | exact Or.inl (Prod.ext h1 h2)
    | exact Or.inr (Or.inl (Prod.ext h1 h2))
    | exact Or.inr (Or.inr (Prod.ext h1 h2))
    | (exfalso; linarith [digitT_eq_neg_one_iff.mp h1, hy.1])
    | (exfalso; linarith [digitT_eq_one_iff.mp h2, hx.2])
    | (exfalso; linarith [digitT_eq_one_iff.mp h1, digitT_eq_neg_one_iff.mp h2])

private lemma digitT_pair_of_sub_gt_β {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hgt : β < x - y) : digitT x = 1 ∧ digitT y = -1 := by
  rw [digitT_eq_one_iff, digitT_eq_neg_one_iff, inv_β_eq]
  exact ⟨by linarith [hy.1], by linarith [hx.2]⟩

/-- Proposition 2.1: for all `α ∈ [1, β]` and `j ≥ 0`,
`S_α^j(1) - S_α^j(1 - α) ∈ {0, α/β, α, β α}`. -/
theorem difference_of_orbits {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (j : ℕ) :
    (S α)^[j] 1 - (S α)^[j] (1 - α) ∈ ({0, α / β, α, β * α} : Set ℝ) := by
  by_cases h1 : α = 1
  · subst h1; rcases orbit_case_vi with ⟨horb, h0, _⟩
    rw [sub_self, h0, horb]; split_ifs <;> simp
  have h1lt : 1 < α := lt_of_le_of_ne hα.1 (Ne.symm h1)
  have hβα : β * (α / β) = α := mul_div_cancel₀ α β_ne_zero
  by_cases h2 : α < 1 + 1 / β ^ 3
  · induction j with
    | zero => simp
    | succ k ih =>
      have hxk := S_iterate_one_mem_Icc hα k; have hyk := S_iterate_one_sub_mem_Icc hα k
      have hstep := S_iterate_sub_succ α k; rw [dSeq_eq, eSeq_eq] at hstep
      simp only [mem_insert_iff, mem_singleton_iff] at ih ⊢
      rcases ih with h0 | hdiv | heq | hmul
      · left; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          sub_eq_zero.mp h0, sub_self]
      · rcases digitT_pair_of_sub_Ioo hxk hyk (hdiv ▸ div_lt_div_of_pos_right h1lt β_pos)
          (hdiv ▸ div_lt_div_of_pos_right (hα.2.trans_lt β_lt_two) β_pos) with hp | hp | hp <;>
          obtain ⟨hd, he⟩ := Prod.mk.inj hp
        · left; rw [hstep, hdiv, hβα, hd, he]; norm_num
        · left; rw [hstep, hdiv, hβα, hd, he]; norm_num
        · right; right; left; rw [hstep, hdiv, hβα, hd, he]; norm_num
      · rcases digitT_pair_of_sub_Ioo hxk hyk (by rw [heq]; exact inv_β_lt_one.trans h1lt)
          (by rw [heq, ← one_add_inv_β_cube_eq]; exact h2) with hp | hp | hp <;>
          obtain ⟨hd, he⟩ := Prod.mk.inj hp
        · right; left; rw [hstep, heq, α_div_β_eq, hd, he]; push_cast; ring
        · right; left; rw [hstep, heq, α_div_β_eq, hd, he]; push_cast; ring
        · right; right; right; rw [hstep, heq, hd, he]; norm_num
      · obtain ⟨hd, he⟩ := digitT_pair_of_sub_gt_β hxk hyk (by rw [hmul]; nlinarith [h1lt, β_pos])
        right; left; rw [hstep, hmul, α_div_β_eq, hd, he]; push_cast; linear_combination α * β_sq
  push Not at h2
  rcases eq_or_lt_of_le h2 with rfl | h3
  · have h := orbit_case_iv.2.2.2 j; simp only [mem_insert_iff, mem_singleton_iff] at h ⊢; tauto
  rcases lt_trichotomy α (1 + 1 / β ^ 2) with h4 | rfl | h4
  · exact (orbit_case_iii ⟨h3, h4⟩).2.2.2.2.2.2 j
  · have h := orbit_case_ii.2.2.2 j; simp only [mem_insert_iff, mem_singleton_iff] at h ⊢; tauto
  · have h2eq := (orbit_case_i ⟨h4, hα.2⟩).2.2.2.1
    rcases lt_or_ge j 2 with hj | hj
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp
      · simp only [Function.iterate_one, S_one, S_one_sub_α hα, mem_insert_iff, mem_singleton_iff]
        right; left; rw [α_div_β_eq]; ring
    · rw [S_iterate_eq_of_le hj h2eq, sub_self]; simp

lemma difference_ge_div_β_of_ne {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {j : ℕ}
    (hne : (S α)^[j] 1 ≠ (S α)^[j] (1 - α)) : α / β ≤ (S α)^[j] 1 - (S α)^[j] (1 - α) := by
  have hmem := difference_of_orbits hα j; have hα0 : 0 < α := by linarith [hα.1]
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h0 | h | h | h
  · exact (hne (sub_eq_zero.mp h0)).elim
  · rw [h]
  · rw [h]; exact (div_le_iff₀ β_pos).mpr (by nlinarith [one_lt_β])
  · rw [h]; exact (div_le_iff₀ β_pos).mpr (by nlinarith [one_lt_β, β_sq])

lemma dSeq_mem_of_ne {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {j : ℕ}
    (hne : (S α)^[j] 1 ≠ (S α)^[j] (1 - α)) : dSeq α j ∈ ({0, 1} : Set ℤ) := by
  have hge := (div_le_div_of_nonneg_right hα.1 β_pos.le).trans (difference_ge_div_β_of_ne hα hne)
  rcases digitT_mem ((S α)^[j] 1) with h | h | h
  · linarith [digitT_eq_neg_one_iff.mp h, (S_iterate_one_sub_mem_Icc hα j).1,
      (one_lt_div β_pos).mpr β_lt_two, show 2 / β = 1 / β + 1 / β by ring]
  · exact Or.inl h
  · exact Or.inr h

lemma eSeq_mem_of_ne {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {j : ℕ}
    (hne : (S α)^[j] 1 ≠ (S α)^[j] (1 - α)) : eSeq α j ∈ ({-1, 0} : Set ℤ) := by
  have hge := (div_le_div_of_nonneg_right hα.1 β_pos.le).trans (difference_ge_div_β_of_ne hα hne)
  rcases digitT_mem ((S α)^[j] (1 - α)) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · linarith [digitT_eq_one_iff.mp h, (S_iterate_one_mem_Icc hα j).2,
      (one_lt_div β_pos).mpr β_lt_two, show 2 / β = 1 / β + 1 / β by ring]

lemma transition_of_diff_eq_zero {α : ℝ} {k : ℕ}
    (h : (S α)^[k] 1 - (S α)^[k] (1 - α) = 0) :
    (S α)^[k + 1] 1 - (S α)^[k + 1] (1 - α) = 0 ∧ dSeq α k = eSeq α k := by
  have heq := sub_eq_zero.mp h
  exact ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, sub_self],
    by rw [dSeq_eq, eSeq_eq, heq]⟩

lemma transition_of_diff_eq_div_β {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {k : ℕ}
    (h : (S α)^[k] 1 - (S α)^[k] (1 - α) = α / β) :
    ((dSeq α k, eSeq α k) = (1, 0) ∨ (dSeq α k, eSeq α k) = (0, -1) ∨
      (dSeq α k, eSeq α k) = (0, 0)) ∧
    (S α)^[k + 1] 1 - (S α)^[k + 1] (1 - α) =
      if dSeq α k = 0 ∧ eSeq α k = 0 then α else 0 := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hne : (S α)^[k] 1 ≠ (S α)^[k] (1 - α) := fun heq => by
    rw [heq, sub_self] at h; linarith [div_pos hα0 β_pos]
  have hd := dSeq_mem_of_ne hα hne; have he := eSeq_mem_of_ne hα hne
  have hnext := difference_of_orbits hα (k + 1); have hstep := S_iterate_sub_succ α k
  have hβα : β * (α / β) = α := mul_div_cancel₀ α β_ne_zero
  simp only [mem_insert_iff, mem_singleton_iff] at hd he hnext
  rcases hd with hd | hd <;> rcases he with he | he
  · exact ⟨Or.inr (Or.inl (Prod.ext hd he)), by rw [hstep, h, hβα, hd, he]; norm_num⟩
  · exact ⟨Or.inr (Or.inr (Prod.ext hd he)), by rw [hstep, h, hβα, hd, he]; norm_num⟩
  · exfalso; rw [hstep, h, hβα, hd, he] at hnext; norm_num at hnext
    rcases hnext with h0 | h0 | h0 | h0 <;> linarith [div_pos hα0 β_pos, mul_pos β_pos hα0]
  · exact ⟨Or.inl (Prod.ext hd he), by rw [hstep, h, hβα, hd, he]; norm_num⟩

lemma transition_of_diff_eq_α {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {k : ℕ}
    (h : (S α)^[k] 1 - (S α)^[k] (1 - α) = α) :
    ((dSeq α k, eSeq α k) = (1, 0) ∨ (dSeq α k, eSeq α k) = (0, -1) ∨
      (dSeq α k, eSeq α k) = (0, 0)) ∧
    (S α)^[k + 1] 1 - (S α)^[k + 1] (1 - α) =
      if dSeq α k = 0 ∧ eSeq α k = 0 then β * α else α / β := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hne : (S α)^[k] 1 ≠ (S α)^[k] (1 - α) := fun heq => by rw [heq, sub_self] at h; linarith
  have hd := dSeq_mem_of_ne hα hne; have he := eSeq_mem_of_ne hα hne
  have hnext := difference_of_orbits hα (k + 1); have hstep := S_iterate_sub_succ α k
  simp only [mem_insert_iff, mem_singleton_iff] at hd he hnext
  rcases hd with hd | hd <;> rcases he with he | he
  · exact ⟨Or.inr (Or.inl (Prod.ext hd he)), by rw [hstep, h, hd, he, α_div_β_eq]; norm_num; ring⟩
  · exact ⟨Or.inr (Or.inr (Prod.ext hd he)), by rw [hstep, h, hd, he]; norm_num⟩
  · exfalso; rw [hstep, h, hd, he] at hnext; push_cast at hnext
    rcases hnext with h0 | h0 | h0 | h0 <;>
      nlinarith [β_lt_two, div_pos hα0 β_pos, mul_pos β_pos hα0]
  · exact ⟨Or.inl (Prod.ext hd he), by rw [hstep, h, hd, he, α_div_β_eq]; norm_num; ring⟩

lemma transition_of_diff_eq_β_mul_α {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {k : ℕ}
    (h : (S α)^[k] 1 - (S α)^[k] (1 - α) = β * α) :
    (dSeq α k, eSeq α k) = (1, -1) ∧
    (S α)^[k + 1] 1 - (S α)^[k + 1] (1 - α) = α / β := by
  by_cases h1 : α = 1
  · subst h1; exfalso; rcases orbit_case_vi with ⟨horb, h0, _⟩
    rw [sub_self, h0, horb, sub_zero, mul_one] at h
    split_ifs at h <;> linarith [one_lt_β, inv_β_lt_one]
  obtain ⟨hd, he⟩ := digitT_pair_of_sub_gt_β (S_iterate_one_mem_Icc hα k)
    (S_iterate_one_sub_mem_Icc hα k)
    (by rw [h]; nlinarith [lt_of_le_of_ne hα.1 (Ne.symm h1), β_pos])
  refine ⟨Prod.ext hd he, ?_⟩
  rw [S_iterate_sub_succ, h, show dSeq α k = 1 from hd, show eSeq α k = -1 from he, α_div_β_eq]
  push_cast; linear_combination α * β_sq

/-! ### Proposition 2.2 and matching index properties -/

private lemma S_iterate_nonpos_of_le_inv_β_sq {α x : ℝ}
    (hle : ∀ j : ℕ, (S α)^[j] x ≤ 1 / β ^ 2) (j : ℕ) : (S α)^[j] x ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hpow (k : ℕ) : (S α)^[j + k] x = β ^ k * (S α)^[j] x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : (S α)^[j + k] x ∈ J_zero := ⟨by
        have : 0 < (S α)^[j + k] x := by rw [ih]; positivity [β_pos]
        linarith [inv_β_pos],
        (hle (j + k)).trans (by rw [inv_β_sq_eq, inv_β_eq]; linarith [three_halves_lt_β])⟩
      rw [← Nat.add_assoc, Function.iterate_succ_apply', S_of_mem_J_zero hmem, ih]; ring
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt one_lt_β)
    ((1 / β ^ 2 + 1) / (S α)^[j] x)).exists
  exact not_lt_of_ge (((div_le_iff₀ hpos).mp hk).trans (hpow k ▸ hle (j + k))) (lt_add_one _)

/-- Proposition 2.2: `S_α` has matching iff the orbits of `1` and `1 - α` meet at the same time
`m ≥ 1`. -/
theorem hasSMatching_iff_same_time {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    HasSMatching α ↔ ∃ m : ℕ, 1 ≤ m ∧ (S α)^[m] 1 = (S α)^[m] (1 - α) := by
  refine ⟨?_, fun ⟨m, hm, heq⟩ => ⟨m, m, hm, hm, heq⟩⟩
  rintro ⟨M, N, hM, hN, hMN⟩; by_contra hno; push Not at hno
  have hne : ∀ j : ℕ, (S α)^[j] 1 ≠ (S α)^[j] (1 - α) := fun j => by
    cases j with | zero => simp; linarith [hα.1] | succ j => exact hno (j + 1) (Nat.succ_pos j)
  have hdiff (j : ℕ) : 1 / β ≤ (S α)^[j] 1 - (S α)^[j] (1 - α) :=
    (div_le_div_of_nonneg_right hα.1 β_pos.le).trans (difference_ge_div_β_of_ne hα (hne j))
  have h1a_nonpos : (S α)^[N] (1 - α) ≤ 0 := S_iterate_nonpos_of_le_inv_β_sq
    (fun j => by linarith [(S_iterate_one_mem_Icc hα j).2, hdiff j, inv_β_add_inv_β_sq]) N
  have h1_nonneg : 0 ≤ (S α)^[M] 1 := by
    have hle := S_iterate_nonpos_of_le_inv_β_sq (x := -1) (fun j => by
      rw [S_iterate_neg]; linarith [(S_iterate_one_sub_mem_Icc hα j).1, hdiff j,
        inv_β_add_inv_β_sq]) M
    rw [S_iterate_neg] at hle; linarith
  have hzero : (S α)^[M] 1 = 0 := le_antisymm (hMN ▸ h1a_nonpos) h1_nonneg
  have hm1 : (S α)^[max M N] 1 = 0 := by
    rw [← Nat.sub_add_cancel (le_max_left M N), Function.iterate_add_apply, hzero, S_iterate_zero]
  have hm2 : (S α)^[max M N] (1 - α) = 0 := by
    rw [← Nat.sub_add_cancel (le_max_right M N), Function.iterate_add_apply, ← hMN, hzero,
      S_iterate_zero]
  exact hno (max M N) (hM.trans (le_max_left M N)) (hm1.trans hm2.symm)

theorem matchingIndex_lt_top_iff {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    HasSMatching α ↔ matchingIndex α < ⊤ := by
  rw [hasSMatching_iff_same_time hα, matchingIndex_eq, sInf_natCast_lt_top_iff]

theorem S_iterate_matchingIndex_eq {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) :
    1 ≤ m ∧ (S α)^[m] 1 = (S α)^[m] (1 - α) ∧
      ∀ k < m, (S α)^[k] 1 ≠ (S α)^[k] (1 - α) := by
  obtain ⟨⟨hm1, hmeq⟩, hlt⟩ := (sInf_natCast_eq_coe_iff _ m).mp hm
  exact ⟨hm1, hmeq, fun | 0, _ => by simp; linarith [hα.1]
                        | k + 1, hk => fun h => hlt _ hk ⟨Nat.succ_pos k, h⟩⟩

private lemma prev_diff_of_diff_eq_zero {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {k : ℕ}
    (hne : (S α)^[k] 1 ≠ (S α)^[k] (1 - α))
    (hnext : (S α)^[k + 1] 1 - (S α)^[k + 1] (1 - α) = 0) :
    (S α)^[k] 1 - (S α)^[k] (1 - α) = α / β ∧
      ((dSeq α k, eSeq α k) = (1, 0) ∨ (dSeq α k, eSeq α k) = (0, -1)) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hd := difference_of_orbits hα k; simp only [mem_insert_iff, mem_singleton_iff] at hd
  rcases hd with h0 | hdiv | hαeq | hmul
  · exact (hne (sub_eq_zero.mp h0)).elim
  · obtain ⟨hp, hval⟩ := transition_of_diff_eq_div_β hα hdiv
    refine ⟨hdiv, hp.imp_right fun h' => h'.resolve_right fun h00 => ?_⟩
    obtain ⟨hd', he'⟩ := Prod.mk.inj h00
    rw [hd', he'] at hval; simp only [and_self, ↓reduceIte] at hval; linarith
  · obtain ⟨_, hval⟩ := transition_of_diff_eq_α hα hαeq
    split_ifs at hval <;> linarith [div_pos hα0 β_pos, mul_pos β_pos hα0]
  · obtain ⟨_, hval⟩ := transition_of_diff_eq_β_mul_α hα hmul; linarith [div_pos hα0 β_pos]

theorem S_iterate_matchingIndex_mem_J_zero {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) : (S α)^[m] 1 ∈ J_zero := by
  obtain ⟨hm1, hmeq, hlt⟩ := S_iterate_matchingIndex_eq hα hm
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  obtain ⟨_, hp⟩ := prev_diff_of_diff_eq_zero hα (hlt (m - 1) (by omega))
    (by rw [hm_eq, hmeq, sub_self])
  rcases hp with h10 | h01
  · rw [← hm_eq, Function.iterate_succ_apply']
    exact S_mem_J_zero_of_mem_J_pos hα
      ⟨digitT_eq_one_iff.mp (Prod.mk.inj h10).1, (S_iterate_one_mem_Icc hα (m - 1)).2⟩
  · rw [hmeq, ← hm_eq, Function.iterate_succ_apply']
    exact S_mem_J_zero_of_mem_J_neg hα
      ⟨(S_iterate_one_sub_mem_Icc hα (m - 1)).1, digitT_eq_neg_one_iff.mp (Prod.mk.inj h01).2⟩

/-! ### Equation (5): final three digits before matching -/

/-- Equation (5) (forward): if `m(α) = m > 2`, the differences at `m - 3` and `m - 1` equal `α/β`
and the final three digit pairs before matching are `((0, 1, 0), (0, 0, -1))` or
`((0, 0, 1), (0, -1, 0))`. -/
theorem matching_final_digits {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ}
    (hm : matchingIndex α = (m : ℕ∞)) (hm2 : 2 < m) :
    (S α)^[m - 3] 1 - (S α)^[m - 3] (1 - α) = α / β ∧
    (S α)^[m - 1] 1 - (S α)^[m - 1] (1 - α) = α / β ∧
    (((dSeq α (m - 3), dSeq α (m - 2), dSeq α (m - 1)),
      (eSeq α (m - 3), eSeq α (m - 2), eSeq α (m - 1))) = ((0, 1, 0), (0, 0, -1)) ∨
     ((dSeq α (m - 3), dSeq α (m - 2), dSeq α (m - 1)),
      (eSeq α (m - 3), eSeq α (m - 2), eSeq α (m - 1))) = ((0, 0, 1), (0, -1, 0))) := by
  obtain ⟨_, hmeq, hlt⟩ := S_iterate_matchingIndex_eq hα hm
  have hα0 : 0 < α := by linarith [hα.1]
  have ⟨h1m, h2m, h3m⟩ : m - 1 + 1 = m ∧ m - 2 + 1 = m - 1 ∧ m - 3 + 1 = m - 2 := by omega
  have hd_zero (hd2 : dSeq α (m - 2) ≠ 0) : dSeq α (m - 1) = 0 :=
    h2m ▸ sSeq_succ_eq_zero_of_ne_zero hα (x := 1) ⟨by norm_num, le_rfl⟩ hd2
  have he_zero (he2 : eSeq α (m - 2) ≠ 0) : eSeq α (m - 1) = 0 :=
    h2m ▸ sSeq_succ_eq_zero_of_ne_zero hα (x := 1 - α) (one_sub_α_mem_Icc hα) he2
  have hdiff1 := prev_diff_of_diff_eq_zero hα (hlt (m - 1) (by omega))
    (by rw [h1m, hmeq, sub_self])
  have hα_ne_div : α ≠ α / β := fun h => by nlinarith [(eq_div_iff β_ne_zero).mp h, one_lt_β]
  have hdiff2 : (S α)^[m - 2] 1 - (S α)^[m - 2] (1 - α) = α ∧
      ((dSeq α (m - 2), eSeq α (m - 2)) = (1, 0) ∨
        (dSeq α (m - 2), eSeq α (m - 2)) = (0, -1)) := by
    have hnext : (S α)^[m - 2 + 1] 1 - (S α)^[m - 2 + 1] (1 - α) = α / β := h2m ▸ hdiff1.1
    have hd := difference_of_orbits hα (m - 2); simp only [mem_insert_iff, mem_singleton_iff] at hd
    rcases hd with h | h | h | h
    · exact (hlt (m - 2) (by omega) (sub_eq_zero.mp h)).elim
    · have hval := (transition_of_diff_eq_div_β hα h).2
      split_ifs at hval
      · exact (hα_ne_div (hval.symm.trans hnext)).elim
      · linarith [div_pos hα0 β_pos]
    · obtain ⟨hp, hval⟩ := transition_of_diff_eq_α hα h
      refine ⟨h, hp.imp_right fun h' => h'.resolve_right fun h00 => ?_⟩
      obtain ⟨hd', he'⟩ := Prod.mk.inj h00
      rw [hd', he'] at hval; simp only [and_self, ↓reduceIte] at hval
      nlinarith [(eq_div_iff β_ne_zero).mp (hval.symm.trans hnext), one_lt_β, β_sq]
    · exfalso; obtain ⟨hd2, he2⟩ := Prod.mk.inj (transition_of_diff_eq_β_mul_α hα h).1
      rcases hdiff1.2 with hp | hp <;> simp [hd_zero (by omega), he_zero (by omega)] at hp
  have hdiff3 : (S α)^[m - 3] 1 - (S α)^[m - 3] (1 - α) = α / β ∧
      (dSeq α (m - 3), eSeq α (m - 3)) = (0, 0) := by
    have hnext : (S α)^[m - 3 + 1] 1 - (S α)^[m - 3 + 1] (1 - α) = α := h3m ▸ hdiff2.1
    have hd := difference_of_orbits hα (m - 3); simp only [mem_insert_iff, mem_singleton_iff] at hd
    rcases hd with h | h | h | h
    · exact (hlt (m - 3) (by omega) (sub_eq_zero.mp h)).elim
    · have hval := (transition_of_diff_eq_div_β hα h).2
      split_ifs at hval with h00
      · exact ⟨h, Prod.ext h00.1 h00.2⟩
      · linarith
    · have hval := (transition_of_diff_eq_α hα h).2
      split_ifs at hval
      · nlinarith [one_lt_β]
      · exact (hα_ne_div (hnext.symm.trans hval)).elim
    · exact (hα_ne_div (hnext.symm.trans (transition_of_diff_eq_β_mul_α hα h).2)).elim
  obtain ⟨hd3, he3⟩ := Prod.mk.inj hdiff3.2; refine ⟨hdiff3.1, hdiff1.1, ?_⟩
  rcases hdiff2.2 with h2 | h2 <;> rcases hdiff1.2 with h1 | h1 <;>
    obtain ⟨hd2, he2⟩ := Prod.mk.inj h2 <;> obtain ⟨hd1, he1⟩ := Prod.mk.inj h1
  · have := hd_zero (by omega); omega
  · left; simp [hd3, he3, hd2, he2, hd1, he1]
  · right; simp [hd3, he3, hd2, he2, hd1, he1]
  · have := he_zero (by omega); omega

/-- Equation (5) (converse): if three consecutive digit pairs at `m - 3, m - 2, m - 1` (`m > 2`)
match Equation (5), then `S_α` has matching with index `m`. -/
theorem matching_of_final_digits {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) {m : ℕ} (hm2 : 2 < m)
    (hdig :
      (((dSeq α (m - 3), dSeq α (m - 2), dSeq α (m - 1)),
        (eSeq α (m - 3), eSeq α (m - 2), eSeq α (m - 1))) = ((0, 1, 0), (0, 0, -1)) ∨
       ((dSeq α (m - 3), dSeq α (m - 2), dSeq α (m - 1)),
        (eSeq α (m - 3), eSeq α (m - 2), eSeq α (m - 1))) = ((0, 0, 1), (0, -1, 0)))) :
    HasSMatching α ∧ matchingIndex α = (m : ℕ∞) := by
  have ⟨h1m, h2m, h3m⟩ : m - 1 + 1 = m ∧ m - 2 + 1 = m - 1 ∧ m - 3 + 1 = m - 2 := by omega
  have hinfo : dSeq α (m - 3) = 0 ∧ eSeq α (m - 3) = 0 ∧
      ¬ (dSeq α (m - 2) = 0 ∧ eSeq α (m - 2) = 0) ∧
      ¬ (dSeq α (m - 1) = 0 ∧ eSeq α (m - 1) = 0) ∧ dSeq α (m - 1) ≠ eSeq α (m - 1) := by
    rcases hdig with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  have hne_lt (k : ℕ) (hk : k < m) : (S α)^[k] 1 ≠ (S α)^[k] (1 - α) := fun heq => hinfo.2.2.2.2
    (by rw [dSeq_eq, eSeq_eq, S_iterate_eq_of_le (by omega : k ≤ m - 1) heq])
  have hdiff3 : (S α)^[m - 3] 1 - (S α)^[m - 3] (1 - α) = α / β := by
    have hd := difference_of_orbits hα (m - 3); simp only [mem_insert_iff, mem_singleton_iff] at hd
    rcases hd with h | h | h | h
    · exact (hne_lt (m - 3) (by omega) (sub_eq_zero.mp h)).elim
    · exact h
    · exfalso; have hval := (transition_of_diff_eq_α hα h).2
      rw [hinfo.1, hinfo.2.1, h3m] at hval; simp only [and_self, ↓reduceIte] at hval
      obtain ⟨hd2, he2⟩ := Prod.mk.inj (transition_of_diff_eq_β_mul_α hα hval).1
      rcases hdig with hd | hd <;> simp only [Prod.mk.injEq] at hd <;> omega
    · exfalso; obtain ⟨hd3, _⟩ := Prod.mk.inj (transition_of_diff_eq_β_mul_α hα h).1; omega
  have hdiff2 : (S α)^[m - 2] 1 - (S α)^[m - 2] (1 - α) = α := by
    have hval := (transition_of_diff_eq_div_β hα hdiff3).2
    rw [h3m, hinfo.1, hinfo.2.1] at hval; simpa using hval
  have hdiff1 : (S α)^[m - 1] 1 - (S α)^[m - 1] (1 - α) = α / β := by
    simpa [h2m, hinfo.2.2.1] using (transition_of_diff_eq_α hα hdiff2).2
  have hmeq : (S α)^[m] 1 = (S α)^[m] (1 - α) := sub_eq_zero.mp <| by
    simpa [h1m, hinfo.2.2.2.1] using (transition_of_diff_eq_div_β hα hdiff1).2
  refine ⟨⟨m, m, by omega, by omega, hmeq⟩, ?_⟩
  rw [matchingIndex_eq, sInf_natCast_eq_coe_iff]
  exact ⟨⟨by omega, hmeq⟩, fun k hk ⟨_, hkeq⟩ => hne_lt k hk hkeq⟩

/-! ### Lemma 2.3: matching via `ℓ_α` -/

private lemma ellAlphaPt_lt_top_iff {α x : ℝ} :
    ellAlphaPt α x < ⊤ ↔ ∃ k : ℕ, (S α)^[k] |x| ≤ 0 := by
  rw [ellAlphaPt_eq]; refine ⟨fun h => (sInf_natCast_lt_top_iff _).mp ?_, fun h => ?_⟩
  · by_contra htop; rw [not_lt_top_iff.mp htop] at h; simp at h
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ((sInf_natCast_lt_top_iff _).mpr h).ne
    rw [← hn]; exact lt_of_le_of_lt tsub_le_self (ENat.natCast_lt_top n)

private lemma ellAlphaPt_eq_coe_iff_of_pos {α x : ℝ} (hx : 0 < x) (n : ℕ) :
    ellAlphaPt α x = (n : ℕ∞) ↔ (S α)^[n + 1] x ≤ 0 ∧ ∀ k ≤ n, 0 < (S α)^[k] x := by
  rw [ellAlphaPt_eq, abs_of_pos hx]; refine ⟨fun h => ?_, fun ⟨hsucc, hpos⟩ => ?_⟩
  · have hlt : sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ (S α)^[k] x ≤ 0} < ⊤ := by
      by_contra htop; rw [not_lt_top_iff.mp htop] at h; simp at h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨hmle, hmlt⟩ := (sInf_natCast_eq_coe_iff _ m).mp hm.symm
    have hm1 : 1 ≤ m := by
      cases m with | zero => simp at hmle; linarith | succ _ => omega
    have hmsucc : m = n + 1 := by
      rw [← hm, enat_sub_one_eq hm1] at h; have := Nat.cast_injective h; omega
    exact ⟨hmsucc ▸ hmle, fun k hk => lt_of_not_ge (hmlt k (by omega))⟩
  · rw [(sInf_natCast_eq_coe_iff _ (n + 1)).mpr ⟨hsucc, fun k hk => not_le.mpr (hpos k (by omega))⟩,
      enat_sub_one_eq (Nat.succ_pos n)]; simp

private lemma pos_of_le_ellAlphaPt {α x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : (k : ℕ∞) ≤ ellAlphaPt α x) : 0 < (S α)^[k] x := by
  by_contra hle; push Not at hle
  have hk1 : 1 ≤ k := by cases k with | zero => simp at hle; linarith | succ _ => omega
  have hinf : sInf {j : ℕ∞ | ∃ r : ℕ, j = r ∧ (S α)^[r] |x| ≤ 0} ≤ (k : ℕ∞) :=
    sInf_le ⟨k, rfl, by rwa [abs_of_pos hx]⟩
  exact not_lt_of_ge hk <| (tsub_le_tsub_right hinf 1).trans_lt <|
    (enat_sub_one_eq hk1).trans_lt (Nat.cast_lt.mpr (by omega))

/-- Lemma 2.3 (matching index bound): if `ℓ_α < ∞`, then `m(α) ∈ {ℓ_α + 1, ℓ_α + 2}`. -/
theorem matchingIndex_eq_ellAlpha_add {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β)
    (hℓ : ellAlpha α < ⊤) :
    matchingIndex α = ellAlpha α + 1 ∨ matchingIndex α = ellAlpha α + 2 := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  obtain ⟨ℓ, hℓ_eq⟩ := ENat.ne_top_iff_exists.mp hℓ.ne
  have hℓ_symm : ellAlpha α = (ℓ : ℕ∞) := hℓ_eq.symm
  have hα_pos : 0 < α - 1 := by linarith [hα.1]
  have hne_le (k : ℕ) (hk : k ≤ ℓ) : (S α)^[k] 1 ≠ (S α)^[k] (1 - α) := by
    have hp := pos_of_le_ellAlphaPt zero_lt_one
      ((Nat.cast_le.mpr hk).trans (by rw [← hℓ_symm]; exact min_le_left _ _))
    have hn : 0 < (S α)^[k] (α - 1) := pos_of_le_ellAlphaPt hα_pos (by
      rw [show α - 1 = -(1 - α) by ring, ellAlphaPt_neg]
      exact (Nat.cast_le.mpr hk).trans (by rw [← hℓ_symm]; exact min_le_right _ _))
    rw [show α - 1 = -(1 - α) by ring, S_iterate_neg] at hn; linarith
  have hstep : (S α)^[ℓ + 1] 1 = (S α)^[ℓ + 1] (1 - α) ∨
      (S α)^[ℓ + 2] 1 = (S α)^[ℓ + 2] (1 - α) := by
    have hdiv_gt : 1 / β < α / β := div_lt_div_of_pos_right hα.1 β_pos
    have hd := difference_of_orbits hαIcc (ℓ + 1)
    simp only [mem_insert_iff, mem_singleton_iff] at hd
    rcases min_choice (ellAlphaPt α 1) (ellAlphaPt α (1 - α)) with hm | hm
    · obtain ⟨hle, _⟩ := (ellAlphaPt_eq_coe_iff_of_pos zero_lt_one ℓ).mp (hm.symm.trans hℓ_symm)
      have hy := (S_iterate_one_sub_mem_Icc hαIcc (ℓ + 1)).1
      rcases hd with h0 | hdiv | hαeq | hmul
      · exact Or.inl (sub_eq_zero.mp h0)
      · right; have he : eSeq α (ℓ + 1) = -1 := digitT_eq_neg_one_iff.mpr (by linarith)
        exact sub_eq_zero.mp (by simpa [he] using (transition_of_diff_eq_div_β hαIcc hdiv).2)
      · linarith [hα.1]
      · nlinarith [hα.1, one_lt_β]
    · have h2 : ellAlphaPt α (α - 1) = (ℓ : ℕ∞) := by
        rw [show α - 1 = -(1 - α) by ring, ellAlphaPt_neg]; exact hm.symm.trans hℓ_symm
      obtain ⟨hle, _⟩ := (ellAlphaPt_eq_coe_iff_of_pos hα_pos ℓ).mp h2
      rw [show α - 1 = -(1 - α) by ring, S_iterate_neg] at hle
      have hx := (S_iterate_one_mem_Icc hαIcc (ℓ + 1)).2
      rcases hd with h0 | hdiv | hαeq | hmul
      · exact Or.inl (sub_eq_zero.mp h0)
      · right; have hd1 : dSeq α (ℓ + 1) = 1 := digitT_eq_one_iff.mpr (by linarith)
        exact sub_eq_zero.mp (by simpa [hd1] using (transition_of_diff_eq_div_β hαIcc hdiv).2)
      · linarith [hα.1]
      · nlinarith [hα.1, one_lt_β]
  rw [hℓ_symm]; by_cases h1 : (S α)^[ℓ + 1] 1 = (S α)^[ℓ + 1] (1 - α)
  · left; rw [matchingIndex_eq, show (ℓ : ℕ∞) + 1 = ((ℓ + 1 : ℕ) : ℕ∞) by norm_cast,
      sInf_natCast_eq_coe_iff]
    exact ⟨⟨Nat.succ_pos _, h1⟩, fun k hk ⟨_, hkeq⟩ => hne_le k (by omega) hkeq⟩
  · right; rw [matchingIndex_eq, show (ℓ : ℕ∞) + 2 = ((ℓ + 2 : ℕ) : ℕ∞) by norm_cast,
      sInf_natCast_eq_coe_iff]
    exact ⟨⟨by omega, hstep.resolve_left h1⟩, fun k hk ⟨_, hkeq⟩ =>
      (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (fun h => hne_le k (by omega) hkeq)
        fun h => h1 (h ▸ hkeq)⟩

/-- Lemma 2.3 (equivalence): for `α ∈ (1, β]`, `S_α` has matching iff `ℓ_α < ∞`. -/
theorem ell_alpha_iff_matching {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    HasSMatching α ↔ ellAlpha α < ⊤ := by
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  refine ⟨fun hm => ?_, fun hℓ => ?_⟩
  · obtain ⟨m, _, hmeq⟩ := (hasSMatching_iff_same_time hαIcc).mp hm
    rw [ellAlpha_eq, min_lt_iff]
    rcases le_total ((S α)^[m] 1) 0 with hle | hge
    · exact Or.inl (ellAlphaPt_lt_top_iff.mpr ⟨m, by simpa using hle⟩)
    · right; refine ellAlphaPt_lt_top_iff.mpr ⟨m, ?_⟩
      rw [abs_of_neg (by linarith [hα.1]), S_iterate_neg, ← hmeq]; linarith
  · rw [matchingIndex_lt_top_iff hαIcc]
    rcases matchingIndex_eq_ellAlpha_add hα hℓ with h | h <;> rw [h] <;>
      exact ENat.add_lt_top.mpr ⟨hℓ, ENat.natCast_lt_top _⟩

/-! ### Corollary 2.4: matching hole for `S_α` and boundary erratum at `α = β` -/

private lemma S_le_zero_iff_mem_hole {α x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    S α x ≤ 0 ↔ x ∈ Ioc (1 / β) (α / β) := by
  by_cases hle : x ≤ 1 / β
  · rw [S_of_mem_J_zero ⟨by linarith [hx.1, inv_β_pos], hle⟩]
    exact ⟨fun h => by linarith [mul_pos β_pos hx.1], fun h => by linarith [h.1]⟩
  · push Not at hle; rw [S_of_mem_J_pos ⟨hle, hx.2⟩, mem_Ioc, sub_nonpos, le_div_iff₀' β_pos]
    exact ⟨fun h => ⟨hle, h⟩, And.right⟩

private lemma ellAlphaPt_eq_sInf_hole_of_mem_Ioc {α x : ℝ} (hα : α ∈ Ioc (1 : ℝ) β)
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    ellAlphaPt α x = sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ (S α)^[k] x ∈ Ioc (1 / β) (α / β)} := by
  have hhole (k : ℕ) (hp : 0 < (S α)^[k] x) :
      (S α)^[k] x ∈ Ioc (1 / β) (α / β) ↔ (S α)^[k + 1] x ≤ 0 := by
    rw [Function.iterate_succ_apply']
    exact (S_le_zero_iff_mem_hole ⟨hp,
      (S_iterate_mem_Icc ⟨hα.1.le, hα.2⟩ ⟨by linarith [hx.1], hx.2⟩ k).2⟩).symm
  by_cases hlt : ellAlphaPt α x < ⊤
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨hsucc, hpos⟩ := (ellAlphaPt_eq_coe_iff_of_pos hx.1 n).mp hn.symm
    rw [← hn]; symm; rw [sInf_natCast_eq_coe_iff]
    exact ⟨(hhole n (hpos n le_rfl)).mpr hsucc,
      fun k hk => by rw [hhole k (hpos k hk.le)]; exact not_le.mpr (hpos (k + 1) hk)⟩
  · have htop : ellAlphaPt α x = ⊤ := not_lt_top_iff.mp hlt
    have hpos (k : ℕ) : 0 < (S α)^[k] x := by
      by_contra hle; push Not at hle
      exact lt_irrefl ⊤ (htop ▸ ellAlphaPt_lt_top_iff.mpr ⟨k, by rwa [abs_of_pos hx.1]⟩)
    rw [htop]; symm; rw [sInf_natCast_eq_top_iff]
    exact fun k => by rw [hhole k (hpos k)]; exact not_le.mpr (hpos (k + 1))

/-- Corollary 2.4 (`ℓ_α(1)` infimum characterization, sharp for all `α ∈ (1, β]`). -/
theorem ellAlphaPt_one_eq_sInf_hole {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    ellAlphaPt α 1 = sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ (S α)^[k] 1 ∈ Ioc (1 / β) (α / β)} :=
  ellAlphaPt_eq_sInf_hole_of_mem_Ioc hα ⟨zero_lt_one, le_rfl⟩

/-- Corollary 2.4 (`ℓ_α(1 - α)` infimum characterization, sharp for all `α ∈ (1, β]`). -/
theorem ellAlphaPt_one_sub_eq_sInf_hole {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    ellAlphaPt α (1 - α) =
      sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ (S α)^[k] (1 - α) ∈ Ico (-(α / β)) (-(1 / β))} := by
  have hx : α - 1 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2, β_lt_two]⟩
  rw [← ellAlphaPt_neg, show -(1 - α) = α - 1 by ring, ellAlphaPt_eq_sInf_hole_of_mem_Ioc hα hx]
  refine sInf_natCast_eq_of_iff fun k => ?_
  rw [show α - 1 = -(1 - α) by ring, S_iterate_neg, mem_Ioc, mem_Ico]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Corollary 2.4 (sharp `j ≥ 0` form for all `α ∈ (1, β]`). -/
theorem S_alpha_matching_hole {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    HasSMatching α ↔
      ∃ j : ℕ, (S α)^[j] 1 ∈ Ioc (1 / β) (α / β) ∨
        (S α)^[j] (1 - α) ∈ Ico (-(α / β)) (-(1 / β)) := by
  rw [ell_alpha_iff_matching hα, ellAlpha_eq, min_lt_iff,
    ellAlphaPt_one_eq_sInf_hole hα, ellAlphaPt_one_sub_eq_sInf_hole hα,
    sInf_natCast_lt_top_iff, sInf_natCast_lt_top_iff, exists_or]

/-- Corollary 2.4 (`j ≥ 1` form, valid for all `α ∈ (1, β]`). -/
theorem S_alpha_matching_hole_pos {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    HasSMatching α ↔
      ∃ j : ℕ, 1 ≤ j ∧ ((S α)^[j] 1 ∈ Ioc (1 / β) (α / β) ∨
        (S α)^[j] (1 - α) ∈ Ico (-(α / β)) (-(1 / β))) := by
  rw [S_alpha_matching_hole hα]; refine ⟨?_, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
  rintro ⟨_ | j, hj⟩
  · rcases hj with h1 | h2
    · simp only [Function.iterate_zero_apply, mem_Ioc] at h1
      have hαβ : α = β := le_antisymm hα.2 (by linarith [(le_div_iff₀ β_pos).mp h1.2])
      subst hαβ; refine ⟨1, le_rfl, Or.inr ?_⟩
      rw [Function.iterate_one, S_one_sub_α ⟨one_lt_β.le, le_rfl⟩, mem_Ico,
        div_self β_ne_zero, inv_β_eq]
      exact ⟨by nlinarith [β_sq], by nlinarith [β_sq, one_lt_β]⟩
    · simp only [Function.iterate_zero_apply, mem_Ico] at h2
      have := h2.2; rw [inv_β_eq] at this; linarith [hα.2]
  · exact ⟨j + 1, Nat.succ_pos j, hj⟩

/-- Corollary 2.4 (`j ≥ 1` infimum equality for `ℓ_α(1)` on `(1, β)`). -/
theorem ellAlphaPt_one_eq_sInf_hole_pos {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) β) :
    ellAlphaPt α 1 =
      sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ 1 ≤ k ∧ (S α)^[k] 1 ∈ Ioc (1 / β) (α / β)} := by
  rw [ellAlphaPt_one_eq_sInf_hole ⟨hα.1, hα.2.le⟩]
  refine sInf_natCast_eq_of_iff fun | 0 => ?_ | k + 1 => ⟨fun h => ⟨Nat.succ_pos k, h⟩, And.right⟩
  refine ⟨fun hk => ?_, And.right⟩
  simp only [Function.iterate_zero_apply, mem_Ioc] at hk
  linarith [(div_lt_one β_pos).mpr hα.2, hk.2]

/-- Corollary 2.4 (`j ≥ 1` infimum equality for `ℓ_α(1 - α)` on `(1, β)`). -/
theorem ellAlphaPt_one_sub_eq_sInf_hole_pos {α : ℝ} (hα : α ∈ Ioo (1 : ℝ) β) :
    ellAlphaPt α (1 - α) =
      sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ 1 ≤ k ∧
        (S α)^[k] (1 - α) ∈ Ico (-(α / β)) (-(1 / β))} := by
  rw [ellAlphaPt_one_sub_eq_sInf_hole ⟨hα.1, hα.2.le⟩]
  refine sInf_natCast_eq_of_iff fun | 0 => ?_ | k + 1 => ⟨fun h => ⟨Nat.succ_pos k, h⟩, And.right⟩
  refine ⟨fun hk => ?_, And.right⟩
  simp only [Function.iterate_zero_apply, mem_Ico] at hk
  have := hk.2; rw [inv_β_eq] at this; linarith [hα.2]

/-- Boundary counterexample at `α = β` for the `j ≥ 1` infimum clause of Corollary 2.4:
`ℓ_β(1) = 0`, whereas the `j ≥ 1` hole-entry set for `1` is empty (infimum `⊤`). -/
theorem erratum_S_alpha_matching_hole_beta :
    ellAlphaPt β 1 = 0 ∧
      sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ 1 ≤ k ∧ (S β)^[k] 1 ∈ Ioc (1 / β) (β / β)} = ⊤ := by
  have hS1 : S β 1 = 0 := by rw [S_one, sub_self]
  refine ⟨?_, ?_⟩
  · rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, ellAlphaPt_eq_coe_iff_of_pos zero_lt_one]
    exact ⟨by simp [hS1], fun k hk => by rw [Nat.eq_zero_of_le_zero hk]; simp⟩
  · rw [sInf_natCast_eq_top_iff]; rintro (_ | r) ⟨hk1, hmem⟩
    · omega
    · rw [Function.iterate_succ_apply, hS1, S_iterate_zero] at hmem; linarith [hmem.1, inv_β_pos]

/-! ### Lemma 2.5 and Corollary 2.6: coupling `S_α` with `B` -/

/-- Lemma 2.5: for `α ∈ (1, β]` and `x ∈ {1, α - 1}`, `S_α` and `B` are rescalings of each other
up to `ℓ_α(x)`, their digits agree strictly before `ℓ_α(x)`, and `ℓ_α(x)` is the first entry time
of `x / α` into `(1 / (β α), 1 / β]` under `B`. -/
theorem S_alpha_and_B {α x : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) (hx : x ∈ ({1, α - 1} : Set ℝ)) :
    (∀ j : ℕ, (j : ℕ∞) ≤ ellAlphaPt α x → (S α)^[j] x = α * B^[j] (x / α)) ∧
    (∀ j : ℕ, (j : ℕ∞) < ellAlphaPt α x → sSeq α x j = bSeq (x / α) j) ∧
    ellAlphaPt α x =
      sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ B^[k] (x / α) ∈ Ioc (1 / (β * α)) (1 / β)} := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hαIcc : α ∈ Icc (1 : ℝ) β := ⟨hα.1.le, hα.2⟩
  have hxIoc : x ∈ Ioc (0 : ℝ) 1 := by
    rcases hx with rfl | rfl <;> exact ⟨by linarith [hα.1], by linarith [hα.2, β_lt_two]⟩
  have hxIcc : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hxIoc.1], hxIoc.2⟩
  have hxdiv : x / α ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hxIoc.1.le hα0.le, (div_le_one hα0).mpr (hxIoc.2.trans hα.1.le)⟩
  have hstep (j : ℕ) (hj : (j : ℕ∞) < ellAlphaPt α x) (heq : (S α)^[j] x = α * B^[j] (x / α)) :
      sSeq α x j = bSeq (x / α) j ∧ (S α)^[j + 1] x = α * B^[j + 1] (x / α) := by
    have hmemS : (S α)^[j] x ∈ Ioc (0 : ℝ) 1 :=
      ⟨pos_of_le_ellAlphaPt hxIoc.1 hj.le, (S_iterate_mem_Icc hαIcc hxIcc j).2⟩
    have hmemB : B^[j] (x / α) ∈ Icc (0 : ℝ) 1 := B_iterate_mem_Icc hxdiv j
    by_cases hle : (S α)^[j] x ≤ 1 / β
    · have hJ0 : (S α)^[j] x ∈ J_zero := ⟨by linarith [hmemS.1, inv_β_pos], hle⟩
      have hBlt : B^[j] (x / α) < 1 / β := lt_of_mul_lt_mul_left
        (by rw [← heq]; exact hle.trans_lt (by nlinarith [hα.1, inv_β_pos])) hα0.le
      have hb : digitB (B^[j] (x / α)) = 0 := by simp only [digitB_eq, hBlt, ↓reduceIte]
      refine ⟨(digitT_of_mem_J_zero hJ0).trans hb.symm, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        S_of_mem_J_zero hJ0, B_eq_of_mem_Icc hmemB, hb, heq]; push_cast; ring
    · push Not at hle
      have hgt : α / β < (S α)^[j] x := lt_of_not_ge fun hle' =>
        not_lt_of_ge ((ellAlphaPt_eq_sInf_hole_of_mem_Ioc hα hxIoc).symm ▸
          sInf_le ⟨j, rfl, ⟨hle, hle'⟩⟩) hj
      have hJp : (S α)^[j] x ∈ J_pos := ⟨hle, hmemS.2⟩
      have hBge : 1 / β ≤ B^[j] (x / α) := (lt_of_mul_lt_mul_left
        (by rw [← heq]; linarith [show α * (1 / β) = α / β by ring]) hα0.le).le
      have hb : digitB (B^[j] (x / α)) = 1 := by simp only [digitB_eq, not_lt.mpr hBge, ↓reduceIte]
      refine ⟨(digitT_of_mem_J_pos hJp).trans hb.symm, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        S_of_mem_J_pos hJp, B_eq_of_mem_Icc hmemB, hb, heq]; push_cast; ring
  have h1 (j : ℕ) : (j : ℕ∞) ≤ ellAlphaPt α x → (S α)^[j] x = α * B^[j] (x / α) := by
    induction j with
    | zero => intro _; simp [mul_div_cancel₀ x hα0.ne']
    | succ j ih =>
      intro hj; have hjlt := lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hj
      exact (hstep j hjlt (ih hjlt.le)).2
  have hiff (k : ℕ) (hk : (k : ℕ∞) ≤ ellAlphaPt α x) :
      (S α)^[k] x ∈ Ioc (1 / β) (α / β) ↔ B^[k] (x / α) ∈ Ioc (1 / (β * α)) (1 / β) := by
    rw [h1 k hk, mem_Ioc, mem_Ioc, div_lt_iff₀ β_pos, le_div_iff₀ β_pos,
      div_lt_iff₀ (mul_pos β_pos hα0), le_div_iff₀ β_pos]
    constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨h1, fun j hj => (hstep j hj (h1 j hj.le)).1, ?_⟩
  have hS := ellAlphaPt_eq_sInf_hole_of_mem_Ioc hα hxIoc
  by_cases hlt : ellAlphaPt α x < ⊤
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hn] at hS ⊢; obtain ⟨hPn, hPprev⟩ := (sInf_natCast_eq_coe_iff _ n).mp hS.symm
    symm; rw [sInf_natCast_eq_coe_iff]
    exact ⟨(hiff n (hn ▸ le_rfl)).mp hPn, fun k hk =>
      (hiff k (hn ▸ Nat.cast_le.mpr hk.le)).not.mp (hPprev k hk)⟩
  · have htop : ellAlphaPt α x = ⊤ := not_lt_top_iff.mp hlt
    rw [htop] at hS ⊢; symm; rw [sInf_natCast_eq_top_iff]
    exact fun k => (hiff k (htop ▸ le_top)).not.mp ((sInf_natCast_eq_top_iff _).mp hS.symm k)

/-- Corollary 2.6 (`ℓ_α(1)` via `B`). -/
theorem ellAlphaPt_one_eq_sInf_B_hole {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    ellAlphaPt α 1 =
      sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ B^[k] (1 / α) ∈ Ioc (1 / (β * α)) (1 / β)} :=
  (S_alpha_and_B hα (Or.inl rfl)).2.2

/-- Corollary 2.6 (`ℓ_α(1 - α)` via `B`). -/
theorem ellAlphaPt_one_sub_eq_sInf_B_hole {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    ellAlphaPt α (1 - α) =
      sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ B^[k] (1 - 1 / α) ∈ Ioc (1 / (β * α)) (1 / β)} := by
  have hα0 : α ≠ 0 := by linarith [hα.1]
  rw [← ellAlphaPt_neg, show -(1 - α) = α - 1 by ring,
    (S_alpha_and_B hα (Or.inr rfl)).2.2, show (α - 1) / α = 1 - 1 / α by field_simp [hα0]]

/-- Corollary 2.6: for `α ∈ (1, β]`, `S_α` has matching iff the `B`-orbit of `1/α` or `1 - 1/α`
enters `(1 / (β α), 1 / β]`. -/
theorem B_matching_hole {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) β) :
    HasSMatching α ↔
      ∃ j : ℕ, B^[j] (1 / α) ∈ Ioc (1 / (β * α)) (1 / β) ∨
        B^[j] (1 - 1 / α) ∈ Ioc (1 / (β * α)) (1 / β) := by
  rw [ell_alpha_iff_matching hα, ellAlpha_eq, min_lt_iff,
    ellAlphaPt_one_eq_sInf_B_hole hα, ellAlphaPt_one_sub_eq_sInf_B_hole hα,
    sInf_natCast_lt_top_iff, sInf_natCast_lt_top_iff, exists_or]

/-! ### Golden mean Parry measure and ergodicity of `B` -/

private lemma upperBetaOrbit_β (n : ℕ) :
    Dynamics.upperBetaOrbit β n = if Even n then 1 else 1 / β := by
  have h1 : Dynamics.upperBetaMap β 1 = 1 / β := by
    rw [Dynamics.upperBetaMap_apply, mul_one, ceil_β, inv_β_eq]; norm_num
  have h2 : Dynamics.upperBetaMap β (1 / β) = 1 := by
    rw [Dynamics.upperBetaMap_apply, mul_one_div_cancel β_ne_zero]; norm_num
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.upperBetaOrbit_succ, ih]; by_cases he : Even n
    · simp only [he, Nat.even_add_one, not_true_eq_false, ↓reduceIte, h1]
    · simp only [he, Nat.even_add_one, not_false_eq_true, ↓reduceIte, h2]

private lemma unnormParryDensity_β_eq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Dynamics.unnormParryDensity β x = if x < 1 / β then β + 1 else β := by
  rw [Dynamics.unnormParryDensity_def]; split_ifs with hlt
  · have hfn : (fun n : ℕ => (1 / β) ^ n * (if x < Dynamics.upperBetaOrbit β n then 1 else 0)) =
        fun n : ℕ => (1 / β) ^ n := by
      ext n; rw [upperBetaOrbit_β]; split_ifs <;> simp_all [hlt.trans inv_β_lt_one]
    rw [hfn, tsum_geometric_of_lt_one inv_β_pos.le inv_β_lt_one, inv_β_eq]
    have hne : 1 - (β - 1) ≠ 0 := by linarith [β_lt_two]
    field_simp [hne]; nlinarith [β_sq]
  · have hfn : (fun n : ℕ => (1 / β) ^ n * (if x < Dynamics.upperBetaOrbit β n then 1 else 0)) =
        fun n : ℕ => if Even n then (1 / β) ^ n else 0 := by
      ext n; rw [upperBetaOrbit_β]; split_ifs <;> simp_all [hx.2]
    have hsq_lt : (1 / β) ^ 2 < 1 := by rw [one_div_pow, inv_β_sq_eq]; linarith [three_halves_lt_β]
    have hval : (1 - (1 / β) ^ 2)⁻¹ = β := by
      rw [one_div_pow, inv_β_sq_eq]; have hne : 1 - (2 - β) ≠ 0 := by linarith [one_lt_β]
      field_simp [hne]; linarith [β_sq]
    have hsum := hasSum_geometric_of_lt_one (sq_nonneg (1 / β)) hsq_lt
    rw [hval] at hsum; rw [hfn]; refine HasSum.tsum_eq ?_
    rw [← (mul_right_injective₀ two_ne_zero).hasSum_iff fun n hn => by
      simp [show ¬ Even n from fun ⟨k, hk⟩ => hn ⟨k, by dsimp; omega⟩]]
    simpa only [Function.comp_def, even_two, Even.mul_right, ↓reduceIte, pow_mul] using hsum

/-- Explicit step-function formula for Parry's invariant density of the golden mean map `B`
(Section 3, p. 17). -/
theorem parryDensity_β_eq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Dynamics.parryDensity β x =
      if x < 1 / β then (5 + 3 * Real.sqrt 5) / 10 else (5 + Real.sqrt 5) / 10 := by
  have hint := Dynamics.integrableOn_unnormParryDensity_Ico one_lt_β
  have hβdef : β = (1 + Real.sqrt 5) / 2 := rfl
  have hnorm : Dynamics.parryNormConst β = Real.sqrt 5 := by
    have hi1 : ∫ y in Ico (0 : ℝ) (1 / β), Dynamics.unnormParryDensity β y =
        (1 / β) * (β + 1) := by
      rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => β + 1) fun y hy => by
        rw [unnormParryDensity_β_eq ⟨hy.1, hy.2.trans inv_β_lt_one⟩, ite_eq_left_iff]
        exact fun h => (h hy.2).elim]
      simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, sub_zero,
        max_eq_left inv_β_pos.le]
    have hi2 : ∫ y in Ico (1 / β) 1, Dynamics.unnormParryDensity β y = (1 - 1 / β) * β := by
      rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => β) fun y hy => by
        rw [unnormParryDensity_β_eq ⟨inv_β_pos.le.trans hy.1, hy.2⟩, ite_eq_right_iff]
        exact fun h => (not_lt.mpr hy.1 h).elim]
      simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ico,
        max_eq_left (sub_nonneg.mpr inv_β_lt_one.le)]
    rw [Dynamics.parryNormConst_def, (Ico_union_Ico_eq_Ico inv_β_pos.le inv_β_lt_one.le).symm,
      setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
        (hint.mono_set (Ico_subset_Ico_right inv_β_lt_one.le))
        (hint.mono_set (Ico_subset_Ico_left inv_β_pos.le)), hi1, hi2, inv_β_eq]
    nlinarith [β_sq, hβdef]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Dynamics.parryDensity_def, unnormParryDensity_β_eq hx, hnorm]
  split_ifs <;> rw [div_eq_div_iff (by positivity) (by norm_num), hβdef] <;> nlinarith [hs5]

/-- The golden mean Parry measure gives `[0, 1/β)` measure `(5 + √5) / 10`. -/
theorem parryMeasure_β_Ico_inv_β :
    (Dynamics.parryMeasure β).real (Ico 0 (1 / β)) = (5 + Real.sqrt 5) / 10 := by
  have hval : Dynamics.parryMeasure β (Ico 0 (1 / β)) =
      ENNReal.ofReal ((5 + Real.sqrt 5) / 10) := by
    rw [Dynamics.parryMeasure_def, withDensity_apply _ measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico_right inv_β_lt_one.le),
      setLIntegral_congr_fun measurableSet_Ico
        (g := fun _ => ENNReal.ofReal ((5 + 3 * Real.sqrt 5) / 10)) fun x hx => by
          rw [parryDensity_β_eq ⟨hx.1, hx.2.trans inv_β_lt_one⟩,
            ite_eq_left_iff.mpr fun h => (h hx.2).elim],
      setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; have hβdef : β = (1 + Real.sqrt 5) / 2 := rfl
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [inv_β_eq, hβdef]; nlinarith [hs5]
  rw [Measure.real_def, hval, ENNReal.toReal_ofReal (by positivity)]

private lemma parryMeasure_β_eq_zero_iff {E : Set ℝ} (hE : MeasurableSet E) :
    Dynamics.parryMeasure β E = 0 ↔ volume (E ∩ Ico (0 : ℝ) 1) = 0 := by
  rw [Dynamics.parryMeasure_def, withDensity_apply _ hE, Measure.restrict_restrict hE]
  refine ⟨fun h0 => ?_, fun h0 => nonpos_iff_eq_zero.mp <|
    (setLIntegral_mono' (hE.inter measurableSet_Ico) fun x hx =>
      ENNReal.ofReal_le_ofReal (Dynamics.parryDensity_le one_lt_β hx.2.1)).trans
      (by rw [setLIntegral_const, h0, mul_zero])⟩
  have hle : ENNReal.ofReal ((β - 1) / β) * volume (E ∩ Ico 0 1) ≤ 0 := h0 ▸
    setLIntegral_const _ _ ▸ setLIntegral_mono' (hE.inter measurableSet_Ico) fun x hx =>
      ENNReal.ofReal_le_ofReal (Dynamics.le_parryDensity_of_mem_Ico one_lt_β hx.2)
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left
    (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr one_lt_β) β_pos)).ne'

private lemma betaCylinder_β_full (n : ℕ) (w : Fin n → ℕ)
    (hne : (Dynamics.betaCylinder β n w).Nonempty) :
    ∃ (a : ℝ) (N : ℕ), n ≤ N ∧ Dynamics.betaCylinder β n w = Ico a (a + 1 / β ^ N) ∧
      ∀ x ∈ Dynamics.betaCylinder β n w, B^[N] x = β ^ N * (x - a) := by
  obtain ⟨a, _, m, _, hC, haff, hbij⟩ :=
    Dynamics.exists_Ico_eq_betaCylinder_of_nonempty β_pos n w hne
  change ∀ x ∈ Dynamics.betaCylinder β n w, B^[n] x = β ^ n * (x - a) at haff
  rw [upperBetaOrbit_β m] at hC hbij; split_ifs at hC hbij
  · exact ⟨a, n, le_rfl, hC, haff⟩
  · refine ⟨a, n + 1, Nat.le_succ n, by rw [hC, div_div, ← pow_succ'], fun x hx => ?_⟩
    have hBn : B^[n] x ∈ Dynamics.betaBranch β 0 := by
      rw [Dynamics.betaBranch_of_pos β_pos, Nat.cast_zero, zero_div, zero_add,
        min_eq_left inv_β_lt_one.le]; exact hbij.mapsTo hx
    rw [Function.iterate_succ_apply',
      show B (B^[n] x) = β * B^[n] x - ((0 : ℕ) : ℝ) from
        Dynamics.betaMap_eq_on_betaBranch β 0 hBn, haff x hx]
    simp [pow_succ', mul_assoc]

/-- Ergodicity of the golden mean `β`-transformation `B` with respect to Parry's invariant
measure `Dynamics.parryMeasure β`. -/
theorem ergodic_B_parryMeasure : Ergodic B (Dynamics.parryMeasure β) := by
  refine Ergodic.of_preimage_eq (Dynamics.measurePreserving_betaMap_parryMeasure one_lt_β) ?_
  intro A hA hinv
  have hinv_iter (N : ℕ) : (B^[N]) ⁻¹' A = A :=
    Nat.rec rfl (fun _ ih => by rw [Function.iterate_succ', preimage_comp, hinv, ih]) N
  set v : ℝ≥0∞ := volume (A ∩ Ico (0 : ℝ) 1) with hv_def
  have hv_le : v ≤ 1 := (measure_mono inter_subset_right).trans (by simp [Real.volume_Ico])
  let μ₁ : Measure ℝ := (volume.restrict (Ico (0 : ℝ) 1)).restrict A
  let μ₂ : Measure ℝ := v • volume.restrict (Ico (0 : ℝ) 1)
  have : IsFiniteMeasure μ₁ := ⟨by
    simp only [μ₁, Measure.restrict_apply .univ, univ_inter, Measure.restrict_apply hA]
    exact lt_of_le_of_lt hv_le ENNReal.one_lt_top⟩
  have hcyl_eq (n : ℕ) (w : Fin n → ℕ) :
      μ₁ (Dynamics.betaCylinder β n w) = μ₂ (Dynamics.betaCylinder β n w) := by
    rcases (Dynamics.betaCylinder β n w).eq_empty_or_nonempty with hE | hne
    · simp [hE]
    obtain ⟨a, N, _, hC, haff⟩ := betaCylinder_β_full n w hne
    have hCm : MeasurableSet (Dynamics.betaCylinder β n w) := hC ▸ measurableSet_Ico
    have hCsub := Dynamics.betaCylinder_subset_Ico β n w
    have hpre : Dynamics.betaCylinder β n w ∩ A =
        (fun x : ℝ => β ^ N * (x - a)) ⁻¹' (A ∩ Ico 0 1) := by
      have hbn : 0 < β ^ N := pow_pos β_pos N
      have hiff (x : ℝ) : x ∈ Dynamics.betaCylinder β n w ↔ β ^ N * (x - a) ∈ Ico (0 : ℝ) 1 := by
        rw [hC, mem_Ico, mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ => ⟨mul_nonneg hbn.le (sub_nonneg.mpr h1),
            by nlinarith [mul_one_div_cancel hbn.ne']⟩,
          fun ⟨h1, h2⟩ => ⟨by nlinarith, by have := (lt_div_iff₀' hbn).mpr h2; linarith⟩⟩
      ext x; refine ⟨fun ⟨hxC, hxA⟩ => ⟨?_, (hiff x).mp hxC⟩, fun ⟨hBxA, hBxI⟩ => ?_⟩
      · dsimp only; rwa [← haff x hxC, ← mem_preimage, hinv_iter N]
      · have hxC := (hiff x).mpr hBxI
        exact ⟨hxC, by dsimp only at hBxA; rwa [← haff x hxC, ← mem_preimage, hinv_iter N] at hBxA⟩
    have hvol_pre : volume ((fun x : ℝ => β ^ N * (x - a)) ⁻¹' (A ∩ Ico (0 : ℝ) 1)) =
        ENNReal.ofReal (1 / β ^ N) * v := by
      rw [show (fun x : ℝ => β ^ N * (x - a)) ⁻¹' (A ∩ Ico (0 : ℝ) 1) =
          (fun x : ℝ => x + (-a)) ⁻¹' ((fun y : ℝ => β ^ N * y) ⁻¹' (A ∩ Ico (0 : ℝ) 1)) from
        by ext x; simp [sub_eq_add_neg], measure_preimage_add_right volume (-a),
        Real.volume_preimage_mul_left (pow_ne_zero N β_ne_zero),
        abs_of_pos (inv_pos.mpr (pow_pos β_pos N)), one_div]
    rw [Measure.restrict_apply hCm, Measure.restrict_apply (hCm.inter hA), inter_right_comm,
      inter_eq_left.mpr hCsub, smul_apply, smul_eq_mul, Measure.restrict_apply hCm,
      inter_eq_left.mpr hCsub, hpre, hvol_pre, hC, Real.volume_Ico, add_sub_cancel_left, mul_comm]
  have hIco_sub {u w : ℝ} (hu : 0 ≤ u) (_ : u < w) (hw : w ≤ 1) : μ₁ (Ico u w) = μ₂ (Ico u w) := by
    have happrox (n : ℕ) :
        μ₁ (Ico u w) ≤ μ₂ (Ico u w) + ENNReal.ofReal (2 * (1 / β) ^ n) ∧
        μ₂ (Ico u w) ≤ μ₁ (Ico u w) + ENNReal.ofReal (2 * (1 / β) ^ n) := by
      classical
      let f : (Fin n → Fin 2) → Set ℝ := fun g => Dynamics.betaCylinder β n (fun i => (g i).1)
      let F : Finset (Fin n → Fin 2) := Finset.univ.filter (fun g => f g ⊆ Ico u w)
      let S_n : Set ℝ := ⋃ g ∈ F, f g
      have hf_meas (g : Fin n → Fin 2) : MeasurableSet (f g) := by
        rcases (f g).eq_empty_or_nonempty with hE | hne
        · exact hE ▸ .empty
        · obtain ⟨_, _, _, hC, _⟩ := betaCylinder_β_full n (fun i => (g i).1) hne
          exact show MeasurableSet (Dynamics.betaCylinder β n _) from hC ▸ measurableSet_Ico
      have hdisj : PairwiseDisjoint (↑F : Set (Fin n → Fin 2)) f := fun g₁ _ g₂ _ hne =>
        Dynamics.pairwise_disjoint_betaCylinder β n fun heq =>
          hne (funext fun i => Fin.ext (congr_fun heq i))
      have hS_eq : μ₁ S_n = μ₂ S_n := by
        rw [measure_biUnion_finset hdisj fun g _ => hf_meas g,
          measure_biUnion_finset hdisj fun g _ => hf_meas g]
        exact Finset.sum_congr rfl fun g _ => hcyl_eq n _
      have hS_sub : S_n ⊆ Ico u w := iUnion₂_subset fun g hg => (Finset.mem_filter.mp hg).2
      have hS_meas : MeasurableSet S_n := Finset.measurableSet_biUnion F fun g _ => hf_meas g
      have hdiff_sub : Ico u w \ S_n ⊆ Ico u (u + (1 / β) ^ n) ∪ Ico (w - (1 / β) ^ n) w := by
        intro x ⟨hxuw, hxnot⟩
        obtain ⟨g₀, hxg₀⟩ := mem_iUnion.mp <| (Dynamics.iUnion_betaCylinder β_pos n).symm ▸
          show x ∈ Ico (0 : ℝ) 1 from ⟨hu.trans hxuw.1, hxuw.2.trans_le hw⟩
        have hg₀_lt (i : Fin n) : g₀ i < 2 := by
          by_contra hge; push Not at hge
          have hmem := hxg₀.2 i
          rw [Dynamics.betaBranch_eq_empty_of_ceil_le (ceil_β.symm ▸ hge)] at hmem; exact hmem
        let g : Fin n → Fin 2 := fun i => ⟨g₀ i, hg₀_lt i⟩
        obtain ⟨y, hyg, hynot⟩ := Set.not_subset.mp fun hs =>
          hxnot (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hs⟩) hxg₀)
        obtain ⟨a, N, hleN, hC, _⟩ := betaCylinder_β_full n (fun i => (g i).1) ⟨x, hxg₀⟩
        have hxg' : x ∈ Ico a (a + 1 / β ^ N) := hC ▸ hxg₀
        have hyg' : y ∈ Ico a (a + 1 / β ^ N) := hC ▸ hyg
        have hpow : 1 / β ^ N ≤ (1 / β) ^ n := one_div_pow β n ▸
          div_le_div_of_nonneg_left zero_le_one (pow_pos β_pos n)
            (pow_le_pow_right₀ one_lt_β.le hleN)
        rw [mem_Ico, not_and_or, not_le, not_lt] at hynot
        rcases hynot with hylt | hyge
        · exact Or.inl ⟨hxuw.1, by linarith [hxg'.2, hyg'.1]⟩
        · exact Or.inr ⟨by linarith [hxg'.1, hyg'.2], hxuw.2⟩
      have hvol_diff : volume (Ico u w \ S_n) ≤ ENNReal.ofReal (2 * (1 / β) ^ n) := by
        have hpos : 0 ≤ (1 / β) ^ n := pow_nonneg inv_β_pos.le n
        refine (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans_eq ?_)
        simp only [Real.volume_Ico, add_sub_cancel_left, sub_sub_cancel,
          ← ENNReal.ofReal_add hpos hpos, two_mul]
      have hbnd (ν₁ ν₂ : Measure ℝ) (hν₁ : ∀ s, ν₁ s ≤ volume s) (hS : ν₁ S_n = ν₂ S_n) :
          ν₁ (Ico u w) ≤ ν₂ (Ico u w) + ENNReal.ofReal (2 * (1 / β) ^ n) := by
        conv_lhs => rw [← union_sdiff_cancel hS_sub]
        rw [measure_union disjoint_sdiff_self_right (measurableSet_Ico.diff hS_meas), hS]
        exact add_le_add (measure_mono hS_sub) ((hν₁ _).trans hvol_diff)
      exact ⟨hbnd μ₁ μ₂ (fun s => (Measure.restrict_le_self _).trans (Measure.restrict_le_self s))
          hS_eq,
        hbnd μ₂ μ₁ (fun s => (mul_le_of_le_one_left bot_le hv_le).trans
          (Measure.restrict_le_self s)) hS_eq.symm⟩
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / β) ^ n)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one inv_β_pos.le inv_β_lt_one).const_mul 2
    exact le_antisymm
      (ge_of_tendsto (by simpa using htend.const_add (μ₂ (Ico u w)))
        (Eventually.of_forall fun n => (happrox n).1))
      (ge_of_tendsto (by simpa using htend.const_add (μ₁ (Ico u w)))
        (Eventually.of_forall fun n => (happrox n).2))
  have hμ_eq : μ₁ = μ₂ := Measure.ext_of_Ico_finite μ₁ μ₂
    (by simp only [μ₁, μ₂, Measure.restrict_apply .univ, univ_inter, Measure.restrict_apply hA,
      smul_apply, smul_eq_mul, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one, hv_def])
    fun a b _ => by
      have h1 : μ₁ (Ico a b) = μ₁ (Ico a b ∩ Ico (0 : ℝ) 1) := by
        simp only [μ₁, Measure.restrict_apply' hA, Measure.restrict_apply' measurableSet_Ico]
        congr 1; ext x; simp only [mem_inter_iff]; tauto
      have h2 : μ₂ (Ico a b) = μ₂ (Ico a b ∩ Ico (0 : ℝ) 1) := by
        simp only [μ₂, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ico]
        congr 2; ext x; simp only [mem_inter_iff]; tauto
      rw [h1, h2, Ico_inter_Ico]
      by_cases hlt : max a 0 < min b 1
      · exact hIco_sub (le_max_right a 0) hlt (min_le_right b 1)
      · rw [Ico_eq_empty hlt, measure_empty, measure_empty]
  have hvv : v = v * v := by
    simpa [μ₁, μ₂, Measure.restrict_apply hA, hv_def] using
      congrArg (fun μ : Measure ℝ => μ A) hμ_eq
  have hv01 : v = 0 ∨ v = 1 := (eq_or_ne v 0).imp_right fun h0 =>
    ((ENNReal.mul_right_inj h0 (lt_of_le_of_lt hv_le ENNReal.one_lt_top).ne).mp
      (by simpa using hvv)).symm
  rw [eventuallyEmptyOrUniv_iff']
  rcases hv01 with h0 | h1
  · exact Or.inl (ae_eq_empty.mpr ((parryMeasure_β_eq_zero_iff hA).mpr h0))
  · right; have hsum : v + volume (Aᶜ ∩ Ico (0 : ℝ) 1) = 1 := by
      rw [hv_def, ← measure_union (disjoint_compl_right.mono inter_subset_left inter_subset_left)
        (hA.compl.inter measurableSet_Ico), ← union_inter_distrib_right, union_compl_self,
        univ_inter, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
    exact ae_eq_univ.mpr ((parryMeasure_β_eq_zero_iff hA.compl).mpr
      ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa [h1] using hsum)))

/-- Every positive-measure measurable subset of `[0, 1)` is hit by `B^[j] x` (`j ≥ 1`) for
Lebesgue-a.e. `x ∈ [0, 1)`. -/
theorem ae_exists_iterate_B_mem {U : Set ℝ} (hU : MeasurableSet U) (hUsub : U ⊆ Ico (0 : ℝ) 1)
    (hUpos : 0 < volume U) :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), ∃ j ≥ 1, B^[j] x ∈ U := by
  let μ := Dynamics.parryMeasure β
  have : IsProbabilityMeasure μ := Dynamics.isProbabilityMeasure_parryMeasure one_lt_β
  let F₀ : Set ℝ := ⋂ j : ℕ, (B^[j]) ⁻¹' Uᶜ
  have hF₀m : MeasurableSet F₀ :=
    MeasurableSet.iInter fun j => hU.compl.preimage (measurable_B.iterate j)
  have hsub : F₀ ⊆ B ⁻¹' F₀ := fun x hx => by
    simp only [F₀, mem_preimage, mem_iInter, mem_compl_iff] at hx ⊢
    exact fun j => by rw [← Function.iterate_succ_apply]; exact hx (j + 1)
  have hmeq : μ (B ⁻¹' F₀) = μ F₀ :=
    (Dynamics.measurePreserving_betaMap_parryMeasure one_lt_β).measure_preimage
      hF₀m.nullMeasurableSet
  have hae : B ⁻¹' F₀ =ᵐ[μ] F₀ := ae_eq_set.mpr
    ⟨by rw [measure_sdiff hsub hF₀m.nullMeasurableSet (measure_ne_top μ _), hmeq, tsub_self],
     by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
  have hU_pos_μ : 0 < μ U := by
    rw [pos_iff_ne_zero, ne_eq, parryMeasure_β_eq_zero_iff hU, inter_eq_left.mpr hUsub]
    exact hUpos.ne'
  have hF₀_zero : μ F₀ = 0 :=
    (ergodic_B_parryMeasure.measure_self_or_compl_eq_zero hF₀m.nullMeasurableSet hae).resolve_right
      fun hc0 => (hc0 ▸ lt_of_lt_of_le hU_pos_μ (measure_mono (show U ⊆ F₀ᶜ from fun x hxU hxF =>
        (mem_iInter.mp hxF 0 : x ∈ Uᶜ) hxU))).false
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ico]
  convert (parryMeasure_β_eq_zero_iff (hF₀m.preimage measurable_B)).mp (hmeq.trans hF₀_zero) using 2
  ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, F₀, mem_iInter, mem_compl_iff]
  refine and_congr_left fun _ => ⟨fun h j => by
      rw [← Function.iterate_succ_apply]; exact fun hm => h ⟨j + 1, Nat.succ_pos j, hm⟩,
    fun h ⟨j, hj, hm⟩ => by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact h r (by simpa [Function.iterate_succ_apply] using hm)⟩

/-! ### Proposition 2.7: matching for Lebesgue-a.e. `α ∈ [1, β]` -/

/-- Proposition 2.7 (measure-zero form): the non-matching parameters in `[1, β]` have Lebesgue
measure `0`. -/
theorem volume_not_hasSMatching : volume {α ∈ Icc (1 : ℝ) β | ¬ HasSMatching α} = 0 := by
  have hAk (k : ℕ) (hk : 5 ≤ k) :
      volume {α ∈ Ioc ((k : ℝ) / ((k : ℝ) - β)) β | ¬ HasSMatching α} = 0 := by
    have hk_r : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk_sub : 0 < (k : ℝ) - β := by linarith [β_lt_two]
    have hUk_lo : 0 < 1 / β - 1 / (k : ℝ) := by
      rw [inv_β_eq]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hk_r,
        three_halves_lt_β]
    let U : Set ℝ := Ioc (1 / β - 1 / (k : ℝ)) (1 / β)
    let N : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | ¬ ∃ j ≥ 1, B^[j] x ∈ U}
    have hN_zero : volume N = 0 := by
      have hae := ae_exists_iterate_B_mem measurableSet_Ioc
        (fun x hx => ⟨(hUk_lo.trans hx.1).le, hx.2.trans_lt inv_β_lt_one⟩)
        (by rw [Real.volume_Ioc, sub_sub_cancel, ENNReal.ofReal_pos]
            exact div_pos zero_lt_one hk_pos)
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hae
      convert hae using 2; ext x; simp only [N, mem_ofPred_eq, mem_inter_iff]; tauto
    have hsub : {α ∈ Ioc ((k : ℝ) / ((k : ℝ) - β)) β | ¬ HasSMatching α} ⊆
        (fun y : ℝ => y⁻¹) '' (N ∩ Ioi 0) := by
      rintro α ⟨⟨hlo, hhi⟩, hnm⟩
      have h1lt : 1 < α := ((one_lt_div hk_sub).mpr (by linarith [β_pos])).trans hlo
      have hα0 : 0 < α := by linarith
      refine ⟨α⁻¹, ⟨⟨⟨inv_nonneg.mpr hα0.le, inv_lt_one_of_one_lt₀ h1lt⟩, ?_⟩,
        inv_pos.mpr hα0⟩, inv_inv α⟩
      rintro ⟨j, _, hjU⟩
      have hbound : 1 / (β * α) < 1 / β - 1 / (k : ℝ) := by
        have hmul : (k : ℝ) < α * ((k : ℝ) - β) := (div_lt_iff₀ hk_sub).mp hlo
        rw [div_sub_div _ _ β_ne_zero hk_pos.ne',
          div_lt_div_iff₀ (mul_pos β_pos hα0) (mul_pos β_pos hk_pos)]; nlinarith [β_pos]
      exact hnm ((B_matching_hole ⟨h1lt, hhi⟩).mpr ⟨j, Or.inl (by
        rw [show (1 : ℝ) / α = α⁻¹ from one_div α]; exact ⟨hbound.trans hjU.1, hjU.2⟩)⟩)
    exact measure_mono_null hsub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (differentiableOn_inv.mono fun _ hy => hy.2.ne')
        (measure_mono_null inter_subset_left hN_zero))
  have hcover : {α ∈ Icc (1 : ℝ) β | ¬ HasSMatching α} ⊆ ({1} : Set ℝ) ∪ ⋃ n : ℕ,
      {α ∈ Ioc (((n + 5 : ℕ) : ℝ) / (((n + 5 : ℕ) : ℝ) - β)) β | ¬ HasSMatching α} := by
    rintro α ⟨⟨h1, hβ⟩, hnm⟩
    rcases eq_or_lt_of_le h1 with rfl | h1lt
    · exact Or.inl rfl
    · right; obtain ⟨n, hn⟩ := exists_nat_gt (β * α / (α - 1))
      refine mem_iUnion.mpr ⟨n, ⟨(div_lt_iff₀ (by
        have : (5 : ℝ) ≤ (n + 5 : ℕ) := by exact_mod_cast Nat.le_add_left 5 n
        linarith [β_lt_two])).mpr ?_, hβ⟩, hnm⟩
      have hgt : β * α / (α - 1) < ((n + 5 : ℕ) : ℝ) :=
        lt_trans hn (by exact_mod_cast Nat.lt_add_of_pos_right (by omega : 0 < 5))
      linarith [(div_lt_iff₀ (sub_pos.mpr h1lt)).mp hgt]
  exact measure_mono_null hcover (measure_union_null (measure_singleton 1)
    (measure_iUnion_null fun n => hAk (n + 5) (Nat.le_add_left 5 n)))

/-- Proposition 2.7: `S_α` has matching for Lebesgue-a.e. `α ∈ [1, β]`. -/
theorem matching_ae : ∀ᵐ α ∂(volume.restrict (Icc (1 : ℝ) β)), HasSMatching α := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
  convert volume_not_hasSMatching using 2; ext α; simp [and_comm]

/-! ### Lemma 2.8 and Proposition 2.9: matching for `T_α` and `S_α` coincide -/

/-- Existence of the strictly monotone enumeration of visit times to `J_0` under `S_α`. -/
theorem exists_strictMono_S_mem_J_zero {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Set.range j = {n : ℕ | (S α)^[n] x ∈ J_zero} := by
  let P : ℕ → Prop := fun n => (S α)^[n] x ∈ J_zero
  have hinf : (Set.ofPred P).Infinite := Set.infinite_of_forall_exists_gt fun N => by
    rcases (J_zero_union_J_pm.symm ▸ S_iterate_mem_Icc hα hx (N + 1) :
      (S α)^[N + 1] x ∈ J_zero ∪ J_pm) with h0 | hpm
    · exact ⟨N + 1, h0, Nat.lt_succ_self N⟩
    · refine ⟨N + 2, ?_, by omega⟩
      change (S α)^[N + 2] x ∈ J_zero
      rw [Function.iterate_succ_apply']; exact S_mem_J_zero_of_mem_J_pm hα hpm
  exact ⟨Nat.nth P, Nat.nth_strictMono hinf, Nat.range_nth_of_infinite hinf⟩

/-- Lemma 2.8: the `k`-th iterate of `T_α` (`k ≥ 1`) equals `S_α^{j_k + 1}`, where `j` strictly
enumerates `{n ≥ 0 | S_α^n(x) ∈ J_0}`. -/
theorem T_as_passage_of_S {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1)
    {j : ℕ → ℕ} (hj_mono : StrictMono j)
    (hj_range : Set.range j = {n : ℕ | (S α)^[n] x ∈ J_zero}) (k : ℕ) :
    (T α)^[k + 1] x = (S α)^[j k + 1] x := by
  have hj_mem (n : ℕ) : n ∈ Set.range j ↔ (S α)^[n] x ∈ J_zero := by rw [hj_range]; rfl
  have hle_next (k m : ℕ) (hlt : j k < m) (hm : m ∈ Set.range j) : j (k + 1) ≤ m := by
    obtain ⟨r, rfl⟩ := hm; exact hj_mono.monotone (hj_mono.lt_iff_lt.mp hlt)
  induction k with
  | zero =>
    rw [Function.iterate_one]
    rcases (J_zero_union_J_pm.symm ▸ hx : x ∈ J_zero ∪ J_pm) with h0 | hpm
    · obtain ⟨r, hr⟩ := (hj_mem 0).mpr h0
      have hj0 : j 0 = 0 := Nat.eq_zero_of_le_zero ((hj_mono.monotone (Nat.zero_le r)).trans_eq hr)
      rw [hj0, Function.iterate_one, T_eq_S_of_mem_J_zero h0]
    · obtain ⟨r, hr⟩ := (hj_mem 1).mpr
        (by rw [Function.iterate_one]; exact S_mem_J_zero_of_mem_J_pm hα hpm)
      have hle : j 0 ≤ j r := hj_mono.monotone (Nat.zero_le r)
      have hne0 : j 0 ≠ 0 := fun h =>
        Set.disjoint_left.mp disjoint_J_zero_J_pm ((hj_mem 0).mp ⟨0, h⟩) hpm
      rw [show j 0 = 1 by omega, T_eq_S_sq_of_mem_J_pm hα hpm,
        Function.iterate_succ_apply', Function.iterate_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]; set y := (S α)^[j k + 1] x
    have hgt : j k < j (k + 1) := hj_mono (Nat.lt_add_one k)
    rcases (J_zero_union_J_pm.symm ▸ S_iterate_mem_Icc hα hx (j k + 1) : y ∈ J_zero ∪ J_pm) with
      h0 | hpm
    · have hle := hle_next k (j k + 1) (by omega) ((hj_mem _).mpr h0)
      rw [show j (k + 1) = j k + 1 by omega, T_eq_S_of_mem_J_zero h0,
        ← Function.iterate_succ_apply' (S α)]
    · have hle := hle_next k (j k + 2) (by omega) ((hj_mem _).mpr
        (by rw [Function.iterate_succ_apply']; exact S_mem_J_zero_of_mem_J_pm hα hpm))
      have hne : j (k + 1) ≠ j k + 1 := fun h =>
        Set.disjoint_left.mp disjoint_J_zero_J_pm ((hj_mem _).mp ⟨k + 1, h⟩) hpm
      rw [show j (k + 1) = j k + 2 by omega, T_eq_S_sq_of_mem_J_pm hα hpm]
      simp only [y, ← Function.iterate_succ_apply']

/-- Proposition 2.9: for every `α ∈ [1, β]`, `T_α` has matching iff `S_α` has matching. -/
theorem T_matching_iff_S_matching {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    HasTMatching α ↔ HasSMatching α := by
  have h1_Icc : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hS1a_eq : β * (1 - α) = S α (1 - α) := (S_one_sub_α hα).symm
  have hS1a_Icc : β * (1 - α) ∈ Icc (-1 : ℝ) 1 := hS1a_eq ▸ S_mem_Icc hα (one_sub_α_mem_Icc hα)
  obtain ⟨j₁, hj₁_mono, hj₁_range⟩ := exists_strictMono_S_mem_J_zero hα h1_Icc
  obtain ⟨j₂, hj₂_mono, hj₂_range⟩ := exists_strictMono_S_mem_J_zero hα hS1a_Icc
  refine ⟨fun ⟨M, N, hM, hN, hMN⟩ => ?_, fun hS => ?_⟩
  · obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [T_as_passage_of_S hα h1_Icc hj₁_mono hj₁_range M',
      T_as_passage_of_S hα hS1a_Icc hj₂_mono hj₂_range N', hS1a_eq,
      ← Function.iterate_succ_apply] at hMN
    exact ⟨j₁ M' + 1, j₂ N' + 2, Nat.succ_pos _, by omega, hMN⟩
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ((matchingIndex_lt_top_iff hα).mp hS).ne
    obtain ⟨hm1, hmeq, _⟩ := S_iterate_matchingIndex_eq hα hm.symm
    have hmJ0 : (S α)^[m] 1 ∈ J_zero := S_iterate_matchingIndex_mem_J_zero hα hm.symm
    obtain ⟨k₁, hk₁⟩ : m ∈ Set.range j₁ := hj₁_range.symm ▸ hmJ0
    obtain ⟨k₂, hk₂⟩ : m - 1 ∈ Set.range j₂ := by
      rw [hj₂_range, mem_ofPred_eq, hS1a_eq, ← Function.iterate_succ_apply,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hm1, ← hmeq]; exact hmJ0
    refine ⟨k₁ + 1, k₂ + 1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
    rw [T_as_passage_of_S hα h1_Icc hj₁_mono hj₁_range k₁,
      T_as_passage_of_S hα hS1a_Icc hj₂_mono hj₂_range k₂, hk₁, hk₂, hS1a_eq,
      ← Function.iterate_succ_apply, Nat.succ_eq_add_one, show m - 1 + 1 + 1 = m + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply', hmeq]

end Papers.arxiv_2301_08623
