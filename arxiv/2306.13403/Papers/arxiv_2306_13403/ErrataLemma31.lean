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
# Counterexample for Lemma 3.1 (Section 3, Eq. (3.2)) in `arXiv:2306.13403`

This module formalizes an explicit finite-group counterexample showing that the maximal entropic
Ruzsa distance bound `d*_ent(Z, Y) ≤ C * d_ent(p, q) + (H(q) - H(z)) / 2` in Lemma 3.1
(`\label{s-comp}`, Eq. (3.2) `\label{zy-bound}`) of Green–Manners–Tao, *Sumsets and entropy
revisited* (`arXiv:2306.13403`), can fail at `C = 4` for the `D_KL(x - q ‖ p - q) ≤ C * d_ent(p, q)`
sublevel set `S` when `Z` and `Y` are allowed to be dependent.

## Main declarations

- `Papers.arxiv_2306_13403.counterexample_lemma31_construction`

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Section 3, Lemma 3.1 (`\label{s-comp}`, Eq. (3.2) `\label{zy-bound}`, lines 408–466):
  `counterexample_lemma31_construction`.

## Formalization Notes

Documents a verified mathematical discrepancy in Eq. (3.2) of `arXiv:2306.13403` with a compiling
counterexample on `G = ZMod (2 ^ 40) × ZMod (2 ^ 40) × ZMod 2`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set InformationTheory

namespace Papers.arxiv_2306_13403

section LogHelpers

private lemma log_nat_interval {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (k : ℝ) * Real.log 2 + (1 - (2 : ℝ) ^ k / n) ≤ Real.log n ∧
      Real.log n ≤ (k : ℝ) * Real.log 2 + (n / (2 : ℝ) ^ k - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv_pos : 0 < (n : ℝ) / (2 : ℝ) ^ k := div_pos hn_pos h2k_pos
  have heq : Real.log n = k * Real.log 2 + Real.log ((n : ℝ) / (2 : ℝ) ^ k) := by
    rw [Real.log_div hn_pos.ne' h2k_pos.ne', Real.log_pow]; ring
  have hlo : 1 - (2 : ℝ) ^ k / n ≤ Real.log ((n : ℝ) / (2 : ℝ) ^ k) := by
    have h := Real.one_sub_inv_le_log_of_pos hdiv_pos; rwa [inv_div] at h
  rw [heq]; exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hdiv_pos]⟩

end LogHelpers

section CounterexampleLemma31

private lemma zmod2_one_sub_eq_one {a : ZMod 2} (h : 1 - a = 1) : a = 0 := by
  fin_cases a <;> first | rfl | exact absurd h (by decide)

private lemma zmod2_zero_sub_eq_one {a : ZMod 2} (h : 0 - a = 1) : a = 1 := by
  fin_cases a <;> first | rfl | exact absurd h (by decide)

private lemma zmod2_one_sub_eq_zero {a : ZMod 2} (h : 1 - a = 0) : a = 1 := by
  fin_cases a <;> first | rfl | exact absurd h (by decide)

private lemma zmod2_zero_sub_eq_zero {a : ZMod 2} (h : 0 - a = 0) : a = 0 := by
  fin_cases a <;> first | rfl | exact absurd h (by decide)

private lemma counterexample_lemma31_of_eq {M : ℕ} [NeZero M] (hM : M = 2 ^ 40) :
    ∃ (p q : PMF (ZMod M × ZMod M × ZMod 2))
      (hp : p.support.Finite) (_hq : q.support.Finite),
      let C : ℝ := 4
      let k := entropicRuzsaDist p q
      let S := hp.toFinset.filter fun x ↦ pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤ C * k
      ∃ (z : PMF (ZMod M × ZMod M × ZMod 2)), z.support ⊆ (S : Set (ZMod M × ZMod M × ZMod 2)) ∧
        C * k + (pmfEntropy q - pmfEntropy z) / 2 < maxEntropicRuzsaDist z q := by
  have hM_pos : 0 < M := hM ▸ by positivity
  let G := ZMod M × ZMod M × ZMod 2
  let A₁ : Finset G := Finset.univ.image (fun a : ZMod M ↦ (a, 0, 0))
  let A₂ : Finset G := Finset.univ.image (fun b : ZMod M ↦ (0, b, 1))
  let A₂₀ : Finset G := Finset.univ.image (fun b : ZMod M ↦ (0, b, 0))
  let B₁ : Finset G := Finset.univ.image (fun ab : ZMod M × ZMod M ↦ (ab.1, ab.2, 1))
  have hA₁_inj : Function.Injective (fun a : ZMod M ↦ ((a, 0, 0) : G)) := fun a₁ a₂ h ↦ by
    injection h
  have hA₂_inj : Function.Injective (fun b : ZMod M ↦ ((0, b, 1) : G)) := fun b₁ b₂ h ↦ by
    injection h with _ h'; injection h'
  have hA₂₀_inj : Function.Injective (fun b : ZMod M ↦ ((0, b, 0) : G)) := fun b₁ b₂ h ↦ by
    injection h with _ h'; injection h'
  have hB₁_inj : Function.Injective (fun ab : ZMod M × ZMod M ↦ ((ab.1, ab.2, 1) : G)) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; injection h with ha h'; injection h' with hb _; subst ha hb; rfl
  have hA₁_card : #A₁ = M := by
    rw [Finset.card_image_of_injective _ hA₁_inj, Finset.card_univ, ZMod.card]
  have hA₂_card : #A₂ = M := by
    rw [Finset.card_image_of_injective _ hA₂_inj, Finset.card_univ, ZMod.card]
  have hA₂₀_card : #A₂₀ = M := by
    rw [Finset.card_image_of_injective _ hA₂₀_inj, Finset.card_univ, ZMod.card]
  have hB₁_card : #B₁ = M * M := by
    rw [Finset.card_image_of_injective _ hB₁_inj, Finset.card_univ, Fintype.card_prod,
      ZMod.card]
  have hA₁_ne : A₁.Nonempty := by rw [← Finset.card_pos, hA₁_card]; exact hM_pos
  have hA₂_ne : A₂.Nonempty := by rw [← Finset.card_pos, hA₂_card]; exact hM_pos
  have hB₁_ne : B₁.Nonempty := by rw [← Finset.card_pos, hB₁_card]; positivity
  have mem_A₁ : ∀ g : G, g ∈ A₁ ↔ g.2.1 = 0 ∧ g.2.2 = 0 := fun ⟨a, b, z⟩ ↦ by
    simp only [A₁, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a', h⟩ ↦ ⟨(congrArg (fun p : G ↦ p.2.1) h).symm,
        (congrArg (fun p : G ↦ p.2.2) h).symm⟩,
      fun ⟨hb, hz⟩ ↦ ⟨a, Prod.ext rfl (Prod.ext hb.symm hz.symm)⟩⟩
  have mem_A₂ : ∀ g : G, g ∈ A₂ ↔ g.1 = 0 ∧ g.2.2 = 1 := fun ⟨a, b, z⟩ ↦ by
    simp only [A₂, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b', h⟩ ↦ ⟨(congrArg (fun p : G ↦ p.1) h).symm,
        (congrArg (fun p : G ↦ p.2.2) h).symm⟩,
      fun ⟨ha, hz⟩ ↦ ⟨b, Prod.ext ha.symm (Prod.ext rfl hz.symm)⟩⟩
  have mem_A₂₀ : ∀ g : G, g ∈ A₂₀ ↔ g.1 = 0 ∧ g.2.2 = 0 := fun ⟨a, b, z⟩ ↦ by
    simp only [A₂₀, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b', h⟩ ↦ ⟨(congrArg (fun p : G ↦ p.1) h).symm,
        (congrArg (fun p : G ↦ p.2.2) h).symm⟩,
      fun ⟨ha, hz⟩ ↦ ⟨b, Prod.ext ha.symm (Prod.ext rfl hz.symm)⟩⟩
  have mem_B₁ : ∀ g : G, g ∈ B₁ ↔ g.2.2 = 1 := fun ⟨a, b, z⟩ ↦ by
    simp only [B₁, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ab, h⟩ ↦ (congrArg (fun p : G ↦ p.2.2) h).symm,
      fun hz ↦ ⟨(a, b), Prod.ext rfl (Prod.ext rfl hz.symm)⟩⟩
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]; intro g hg₁ hg₂
    rw [mem_A₁] at hg₁; rw [mem_A₂] at hg₂
    exact (by decide : (1 : ZMod 2) ≠ 0) (hg₂.2.symm.trans hg₁.2)
  let u₁ := PMF.uniformFinset A₁ hA₁_ne
  let u₂ := PMF.uniformFinset A₂ hA₂_ne
  have hmix_p : (15 / 16 : ℝ≥0) + (1 / 16 : ℝ≥0) = 1 := by norm_num
  have hmix_q : (13 / 16 : ℝ≥0) + (3 / 16 : ℝ≥0) = 1 := by norm_num
  have hmix_z : (3 / 16 : ℝ≥0) + (13 / 16 : ℝ≥0) = 1 := by norm_num
  let p : PMF G := u₁.mix hmix_p u₂
  let q : PMF G := u₁.mix hmix_q u₂
  let z : PMF G := u₁.mix hmix_z u₂
  have hp_supp_eq : p.support = ((A₁ ∪ A₂ : Finset G) : Set G) := by
    rw [PMF.support_mix (by norm_num) (by norm_num)]; simp [u₁, u₂, Finset.coe_union]
  have hq_supp_eq : q.support = ((A₁ ∪ A₂ : Finset G) : Set G) := by
    rw [PMF.support_mix (by norm_num) (by norm_num)]; simp [u₁, u₂, Finset.coe_union]
  have hz_supp_eq : z.support = ((A₁ ∪ A₂ : Finset G) : Set G) := by
    rw [PMF.support_mix (by norm_num) (by norm_num)]; simp [u₁, u₂, Finset.coe_union]
  have hp_fin : p.support.Finite := by rw [hp_supp_eq]; exact (A₁ ∪ A₂).finite_toSet
  have hq_fin : q.support.Finite := by rw [hq_supp_eq]; exact (A₁ ∪ A₂).finite_toSet
  have hz_fin : z.support.Finite := by rw [hz_supp_eq]; exact (A₁ ∪ A₂).finite_toSet
  have hp_toFinset : hp_fin.toFinset = A₁ ∪ A₂ := by
    ext g; simp [hp_supp_eq]
  have htoReal_M_inv₁ : ((#A₁ : ℝ≥0∞)⁻¹).toReal = (M : ℝ)⁻¹ := by
    rw [hA₁_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have htoReal_M_inv₂ : ((#A₂ : ℝ≥0∞)⁻¹).toReal = (M : ℝ)⁻¹ := by
    rw [hA₂_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hp_val : ∀ x : G, (p x).toReal =
      if x ∈ A₁ then 15 / (16 * M : ℝ) else if x ∈ A₂ then 1 / (16 * M : ℝ) else 0 := fun x ↦ by
    change (u₁.mix hmix_p u₂ x).toReal = _; rw [PMF.mix_apply]
    by_cases hx₁ : x ∈ A₁
    · have hx₂ : x ∉ A₂ := Finset.disjoint_left.1 hdisj hx₁
      rw [PMF.uniformFinset_apply_of_mem hA₁_ne hx₁, PMF.uniformFinset_apply_of_notMem hA₂_ne hx₂,
        mul_zero, add_zero, ENNReal.toReal_mul, htoReal_M_inv₁, ite_eq_left hx₁]
      change ((15 / 16 : ℝ≥0) : ℝ≥0∞).toReal * (M : ℝ)⁻¹ = _
      norm_num [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · by_cases hx₂ : x ∈ A₂
      · rw [PMF.uniformFinset_apply_of_notMem hA₁_ne hx₁,
          PMF.uniformFinset_apply_of_mem hA₂_ne hx₂, mul_zero, zero_add, ENNReal.toReal_mul,
          htoReal_M_inv₂, ite_eq_right hx₁, ite_eq_left hx₂]
        norm_num [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      · rw [PMF.uniformFinset_apply_of_notMem hA₁_ne hx₁,
          PMF.uniformFinset_apply_of_notMem hA₂_ne hx₂, mul_zero, mul_zero, add_zero,
          ENNReal.toReal_zero, ite_eq_right hx₁, ite_eq_right hx₂]
  have hq_val : ∀ y : G, (q y).toReal =
      if y ∈ A₁ then 13 / (16 * M : ℝ) else if y ∈ A₂ then 3 / (16 * M : ℝ) else 0 := fun y ↦ by
    change (u₁.mix hmix_q u₂ y).toReal = _; rw [PMF.mix_apply]
    by_cases hy₁ : y ∈ A₁
    · have hy₂ : y ∉ A₂ := Finset.disjoint_left.1 hdisj hy₁
      rw [PMF.uniformFinset_apply_of_mem hA₁_ne hy₁, PMF.uniformFinset_apply_of_notMem hA₂_ne hy₂,
        mul_zero, add_zero, ENNReal.toReal_mul, htoReal_M_inv₁, ite_eq_left hy₁]
      change ((13 / 16 : ℝ≥0) : ℝ≥0∞).toReal * (M : ℝ)⁻¹ = _
      norm_num [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · by_cases hy₂ : y ∈ A₂
      · rw [PMF.uniformFinset_apply_of_notMem hA₁_ne hy₁,
          PMF.uniformFinset_apply_of_mem hA₂_ne hy₂, mul_zero, zero_add, ENNReal.toReal_mul,
          htoReal_M_inv₂, ite_eq_right hy₁, ite_eq_left hy₂]
        norm_num [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      · rw [PMF.uniformFinset_apply_of_notMem hA₁_ne hy₁,
          PMF.uniformFinset_apply_of_notMem hA₂_ne hy₂, mul_zero, mul_zero, add_zero,
          ENNReal.toReal_zero, ite_eq_right hy₁, ite_eq_right hy₂]
  have hne01_z2 : (1 : ZMod 2) ≠ 0 := by decide
  have hne10_z2 : (0 : ZMod 2) ≠ 1 := by decide
  have hsub_supp : (p.subConv q).support ⊆ ((A₁ ∪ A₂₀ ∪ B₁ : Finset G) : Set G) := by
    rintro t ht; rw [PMF.support_subConv, hp_supp_eq, hq_supp_eq] at ht
    rcases Set.mem_sub.1 ht with ⟨⟨x1, x2, x3⟩, hx, ⟨y1, y2, y3⟩, hy, rfl⟩
    simp only [Finset.coe_union, Finset.mem_coe, Set.mem_union] at hx hy ⊢
    rw [mem_A₁] at hx hy; rw [mem_A₂] at hx hy
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · left; left; rw [mem_A₁]
      exact ⟨sub_eq_zero.mpr (hx1.trans hy1.symm), sub_eq_zero.mpr (hx2.trans hy2.symm)⟩
    · right; rw [mem_B₁]; change x3 - y3 = 1
      rw [show x3 = 0 from hx2, show y3 = 1 from hy2]; decide
    · right; rw [mem_B₁]; change x3 - y3 = 1
      rw [show x3 = 1 from hx2, show y3 = 0 from hy2]; decide
    · left; right; rw [mem_A₂₀]
      exact ⟨sub_eq_zero.mpr (hx1.trans hy1.symm), sub_eq_zero.mpr (hx2.trans hy2.symm)⟩
  have hsub_val : ∀ t : G, (p.subConv q t).toReal =
      if t = 0 then 99 / (128 * M : ℝ)
      else if t ∈ A₁ then 195 / (256 * M : ℝ)
      else if t ∈ A₂₀ then 3 / (256 * M : ℝ)
      else if t ∈ B₁ then 29 / (128 * M * M : ℝ)
      else 0 := fun t ↦ by
    have htsum : p.subConv q t = ∑ x ∈ A₁ ∪ A₂, p x * q (x - t) := by
      rw [PMF.subConv_apply, tsum_eq_sum (s := A₁ ∪ A₂) fun x hx ↦ by
        simp [(p.apply_eq_zero_iff x).2 (by rw [hp_supp_eq]; simpa using hx)]]
    have htoReal : (p.subConv q t).toReal =
        ∑ x ∈ A₁ ∪ A₂, (p x).toReal * (q (x - t)).toReal := by
      rw [htsum, ENNReal.toReal_sum fun x _ ↦
        ENNReal.mul_ne_top (p.apply_ne_top _) (q.apply_ne_top _)]
      exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul
    rw [htoReal, Finset.sum_union hdisj]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hsum₁ : ∑ x ∈ A₁, (p x).toReal * (q (x - t)).toReal =
        (if t ∈ A₁ then 195 / (256 * M : ℝ) else 0) +
        (if t ∈ B₁ then 45 / (256 * M * M : ℝ) else 0) := by
      have hcongr : ∑ x ∈ A₁, (p x).toReal * (q (x - t)).toReal =
          ∑ x ∈ A₁, (15 / (16 * M : ℝ)) * (q (x - t)).toReal :=
        Finset.sum_congr rfl fun x hx ↦ by rw [hp_val x, ite_eq_left hx]
      rw [hcongr, ← Finset.mul_sum]
      by_cases ht1 : t ∈ A₁
      · have hnotB : t ∉ B₁ := fun hb ↦ hne01_z2 (((mem_B₁ t).1 hb).symm.trans ((mem_A₁ t).1 ht1).2)
        have hsum_q : ∑ x ∈ A₁, (q (x - t)).toReal = 13 / 16 := by
          have hq_each : ∀ x ∈ A₁, (q (x - t)).toReal = 13 / (16 * M : ℝ) := fun x hx ↦ by
            have hx_m := (mem_A₁ x).1 hx; have ht_m := (mem_A₁ t).1 ht1
            have hmem : x - t ∈ A₁ := (mem_A₁ _).2
              ⟨by change x.2.1 - t.2.1 = 0; rw [hx_m.1, ht_m.1, sub_self],
               by change x.2.2 - t.2.2 = 0; rw [hx_m.2, ht_m.2, sub_self]⟩
            rw [hq_val, ite_eq_left hmem]
          rw [Finset.sum_congr rfl hq_each, Finset.sum_const, hA₁_card, nsmul_eq_mul]; field_simp
        rw [ite_eq_left ht1, ite_eq_right hnotB, hsum_q, add_zero]; ring
      · by_cases htB : t ∈ B₁
        · have huniq : ∀ x ∈ A₁, x - t ∈ A₁ → False := fun x hx hmem ↦ by
            rw [mem_A₁] at hx hmem; rw [mem_B₁] at htB
            have h01 : (0 : ZMod 2) = 1 := by
              have hsub2 : (x - t).2.2 = 0 := hmem.2
              rw [Prod.snd_sub, Prod.snd_sub, hx.2, htB, zero_sub] at hsub2
              exact (by decide : -(1 : ZMod 2) = 1) ▸ hsub2.symm
            exact hne10_z2 h01
          have huniq2 : ∀ x ∈ A₁, (x - t ∈ A₂ ↔ x = (t.1, 0, 0)) := fun x hx ↦ by
            rw [mem_A₁] at hx; rw [mem_A₂]; rw [mem_B₁] at htB
            exact ⟨fun ⟨h1, _⟩ ↦ Prod.ext (sub_eq_zero.1 h1) (Prod.ext hx.1 hx.2),
              fun h ↦ h ▸ ⟨sub_self _, by change (0 : ZMod 2) - t.2.2 = 1; rw [htB]; decide⟩⟩
          have ht0_mem : (t.1, (0 : ZMod M), (0 : ZMod 2)) ∈ A₁ := (mem_A₁ _).2 ⟨rfl, rfl⟩
          have hsum_q : ∑ x ∈ A₁, (q (x - t)).toReal = 3 / (16 * M : ℝ) := by
            rw [Finset.sum_eq_single (t.1, 0, 0) (fun x hx hne ↦ by
                rw [hq_val, ite_eq_right (fun h ↦ huniq x hx h),
                  ite_eq_right (fun h ↦ hne ((huniq2 x hx).1 h))])
              (fun h ↦ (h ht0_mem).elim)]
            have hnot1 : (t.1, (0 : ZMod M), (0 : ZMod 2)) - t ∉ A₁ := fun h ↦ huniq _ ht0_mem h
            have hmem2 : (t.1, (0 : ZMod M), (0 : ZMod 2)) - t ∈ A₂ := (huniq2 _ ht0_mem).2 rfl
            rw [hq_val, ite_eq_right hnot1, ite_eq_left hmem2]
          rw [ite_eq_right ht1, ite_eq_left htB, hsum_q, zero_add]; ring
        · have hzero : ∀ x ∈ A₁, (q (x - t)).toReal = 0 := fun x hx ↦ by
            rw [mem_A₁] at hx
            have hnot1 : x - t ∉ A₁ := fun h ↦ by
              rw [mem_A₁] at h; apply ht1; rw [mem_A₁]
              have h1 : x.2.1 - t.2.1 = 0 := h.1
              have h2 : x.2.2 - t.2.2 = 0 := h.2
              rw [hx.1, zero_sub, neg_eq_zero] at h1
              rw [hx.2] at h2
              exact ⟨h1, zmod2_zero_sub_eq_zero h2⟩
            have hnot2 : x - t ∉ A₂ := fun h ↦ by
              rw [mem_A₂] at h; apply htB; rw [mem_B₁]
              have hsub2 : x.2.2 - t.2.2 = 1 := h.2
              rw [hx.2] at hsub2
              exact zmod2_zero_sub_eq_one hsub2
            rw [hq_val, ite_eq_right hnot1, ite_eq_right hnot2]
          rw [ite_eq_right ht1, ite_eq_right htB, Finset.sum_eq_zero fun x hx ↦ hzero x hx]
          simp
    have hsum₂ : ∑ x ∈ A₂, (p x).toReal * (q (x - t)).toReal =
        (if t ∈ A₂₀ then 3 / (256 * M : ℝ) else 0) +
        (if t ∈ B₁ then 13 / (256 * M * M : ℝ) else 0) := by
      have hcongr : ∑ x ∈ A₂, (p x).toReal * (q (x - t)).toReal =
          ∑ x ∈ A₂, (1 / (16 * M : ℝ)) * (q (x - t)).toReal :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [hp_val x, ite_eq_right (Finset.disjoint_right.1 hdisj hx), ite_eq_left hx]
      rw [hcongr, ← Finset.mul_sum]
      by_cases ht20 : t ∈ A₂₀
      · have hnotB : t ∉ B₁ := fun hb ↦
          hne01_z2 (((mem_B₁ t).1 hb).symm.trans ((mem_A₂₀ t).1 ht20).2)
        have hsum_q : ∑ x ∈ A₂, (q (x - t)).toReal = 3 / 16 := by
          have hq_each : ∀ x ∈ A₂, (q (x - t)).toReal = 3 / (16 * M : ℝ) := fun x hx ↦ by
            have hx_m := (mem_A₂ x).1 hx; have ht_m := (mem_A₂₀ t).1 ht20
            have hmem : x - t ∈ A₂ := (mem_A₂ _).2
              ⟨by change x.1 - t.1 = 0; rw [hx_m.1, ht_m.1, sub_self],
               by change x.2.2 - t.2.2 = 1; rw [hx_m.2, ht_m.2, sub_zero]⟩
            rw [hq_val, ite_eq_right (Finset.disjoint_right.1 hdisj hmem), ite_eq_left hmem]
          rw [Finset.sum_congr rfl hq_each, Finset.sum_const, hA₂_card, nsmul_eq_mul]; field_simp
        rw [ite_eq_left ht20, ite_eq_right hnotB, hsum_q, add_zero]; ring
      · by_cases htB : t ∈ B₁
        · have huniq : ∀ x ∈ A₂, x - t ∈ A₂ → False := fun x hx hmem ↦ by
            rw [mem_A₂] at hx hmem; rw [mem_B₁] at htB
            have h01 : (0 : ZMod 2) = 1 := by
              have hsub2 : x.2.2 - t.2.2 = 1 := hmem.2
              rwa [hx.2, htB, sub_self] at hsub2
            exact hne10_z2 h01
          have huniq1 : ∀ x ∈ A₂, (x - t ∈ A₁ ↔ x = (0, t.2.1, 1)) := fun x hx ↦ by
            rw [mem_A₂] at hx; rw [mem_A₁]; rw [mem_B₁] at htB
            exact ⟨fun ⟨h2, _⟩ ↦ Prod.ext hx.1 (Prod.ext (sub_eq_zero.1 h2) hx.2),
              fun h ↦ h ▸ ⟨sub_self _, by change (1 : ZMod 2) - t.2.2 = 0; rw [htB, sub_self]⟩⟩
          have ht0_mem : ((0 : ZMod M), t.2.1, (1 : ZMod 2)) ∈ A₂ := (mem_A₂ _).2 ⟨rfl, rfl⟩
          have hsum_q : ∑ x ∈ A₂, (q (x - t)).toReal = 13 / (16 * M : ℝ) := by
            rw [Finset.sum_eq_single ((0 : ZMod M), t.2.1, (1 : ZMod 2)) (fun x hx hne ↦ by
                rw [hq_val, ite_eq_right (fun h ↦ hne ((huniq1 x hx).1 h)),
                  ite_eq_right (fun h ↦ huniq x hx h)])
              (fun h ↦ (h ht0_mem).elim)]
            have hmem1 : ((0 : ZMod M), t.2.1, (1 : ZMod 2)) - t ∈ A₁ := (huniq1 _ ht0_mem).2 rfl
            rw [hq_val, ite_eq_left hmem1]
          rw [ite_eq_right ht20, ite_eq_left htB, hsum_q, zero_add]; ring
        · have hzero : ∀ x ∈ A₂, (q (x - t)).toReal = 0 := fun x hx ↦ by
            rw [mem_A₂] at hx
            have hnot1 : x - t ∉ A₁ := fun h ↦ by
              rw [mem_A₁] at h; apply htB; rw [mem_B₁]
              have hsub2 : x.2.2 - t.2.2 = 0 := h.2
              rw [hx.2] at hsub2
              exact zmod2_one_sub_eq_zero hsub2
            have hnot2 : x - t ∉ A₂ := fun h ↦ by
              rw [mem_A₂] at h; apply ht20; rw [mem_A₂₀]
              have hsub1 : x.1 - t.1 = 0 := h.1
              have hsub2 : x.2.2 - t.2.2 = 1 := h.2
              rw [hx.1, zero_sub, neg_eq_zero] at hsub1
              rw [hx.2] at hsub2
              exact ⟨hsub1, zmod2_one_sub_eq_one hsub2⟩
            rw [hq_val, ite_eq_right hnot1, ite_eq_right hnot2]
          rw [ite_eq_right ht20, ite_eq_right htB, Finset.sum_eq_zero fun x hx ↦ hzero x hx]
          simp
    rw [hsum₁, hsum₂]
    by_cases ht0 : t = 0
    · subst ht0
      have htA₁ : (0 : G) ∈ A₁ := (mem_A₁ 0).2 ⟨rfl, rfl⟩
      have htA₂₀ : (0 : G) ∈ A₂₀ := (mem_A₂₀ 0).2 ⟨rfl, rfl⟩
      have htB : (0 : G) ∉ B₁ := fun h ↦ hne10_z2 ((mem_B₁ 0).1 h)
      simp only [htA₁, htA₂₀, htB, ↓reduceIte]; ring
    · have hnot_both : ¬ (t ∈ A₁ ∧ t ∈ A₂₀) := fun ⟨h1, h2⟩ ↦ by
        rw [mem_A₁] at h1; rw [mem_A₂₀] at h2
        exact ht0 (Prod.ext h2.1 (Prod.ext h1.1 h1.2))
      by_cases htA₁ : t ∈ A₁
      · have htA₂₀ : t ∉ A₂₀ := fun h ↦ hnot_both ⟨htA₁, h⟩
        have htB : t ∉ B₁ := fun h ↦ hne01_z2 (((mem_B₁ t).1 h).symm.trans ((mem_A₁ t).1 htA₁).2)
        simp only [ht0, htA₁, htA₂₀, htB, ↓reduceIte]; ring
      · by_cases htA₂₀ : t ∈ A₂₀
        · have htB : t ∉ B₁ := fun h ↦ hne01_z2
            (((mem_B₁ t).1 h).symm.trans ((mem_A₂₀ t).1 htA₂₀).2)
          simp only [ht0, htA₁, htA₂₀, htB, ↓reduceIte]; ring
        · by_cases htB : t ∈ B₁
          · simp only [ht0, htA₁, htA₂₀, htB, ↓reduceIte]; ring
          · simp only [ht0, htA₁, htA₂₀, htB, ↓reduceIte]; ring
  have hsub_full : ∀ t ∈ A₁ ∪ A₂₀ ∪ B₁, t ∈ (p.subConv q).support := fun t ht ↦ by
    rw [PMF.mem_support_iff]; intro h0
    have htr := congrArg ENNReal.toReal h0; rw [hsub_val t, ENNReal.toReal_zero] at htr
    have hM_pos' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    simp only [Finset.mem_union] at ht
    by_cases ht0 : t = 0
    · rw [ite_eq_left ht0] at htr; linarith [show (0 : ℝ) < 99 / (128 * M) by positivity]
    · by_cases htA₁ : t ∈ A₁
      · rw [ite_eq_right ht0, ite_eq_left htA₁] at htr
        linarith [show (0 : ℝ) < 195 / (256 * M) by positivity]
      · by_cases htA₂₀ : t ∈ A₂₀
        · rw [ite_eq_right ht0, ite_eq_right htA₁, ite_eq_left htA₂₀] at htr
          linarith [show (0 : ℝ) < 3 / (256 * M) by positivity]
        · have htB : t ∈ B₁ := ht.resolve_left (fun h ↦ h.elim htA₁ htA₂₀)
          rw [ite_eq_right ht0, ite_eq_right htA₁, ite_eq_right htA₂₀, ite_eq_left htB] at htr
          linarith [show (0 : ℝ) < 29 / (128 * M * M) by positivity]
  have hM_pos' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM_eq_pow : (M : ℝ) = (2 : ℝ) ^ (40 : ℕ) := by rw [hM, Nat.cast_pow, Nat.cast_ofNat]
  have hlogM : Real.log M = (40 : ℝ) * Real.log 2 := by
    rw [hM_eq_pow, Real.log_pow]; norm_num
  have hHp : pmfEntropy p = Real.log M + (1 / 16 : ℝ) * Real.log 16 +
      (15 / 16 : ℝ) * Real.log (16 / 15) := by
    rw [pmfEntropy_eq_sum_finset (by rw [hp_supp_eq, Finset.coe_union]),
      Finset.sum_union hdisj]
    have hs1 : ∑ x ∈ A₁, Real.negMulLog (p x).toReal =
        (15 / 16 : ℝ) * Real.log (16 * M / 15) := by
      have hcongr : ∑ x ∈ A₁, Real.negMulLog (p x).toReal =
          ∑ _x ∈ A₁, (15 / (16 * M : ℝ)) * Real.log (16 * M / 15) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [hp_val x, ite_eq_left hx, Real.negMulLog, neg_mul, ← mul_neg,
            ← Real.log_inv, inv_div]
      rw [hcongr, Finset.sum_const, hA₁_card, nsmul_eq_mul]
      field_simp
    have hs2 : ∑ x ∈ A₂, Real.negMulLog (p x).toReal =
        (1 / 16 : ℝ) * Real.log (16 * M) := by
      have hcongr : ∑ x ∈ A₂, Real.negMulLog (p x).toReal =
          ∑ _x ∈ A₂, (1 / (16 * M : ℝ)) * Real.log (16 * M) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hx₁ : x ∉ A₁ := Finset.disjoint_right.1 hdisj hx
          rw [hp_val x, ite_eq_right hx₁, ite_eq_left hx, Real.negMulLog,
            neg_mul, ← mul_neg, one_div, Real.log_inv, neg_neg]
      rw [hcongr, Finset.sum_const, hA₂_card, nsmul_eq_mul]
      field_simp
    rw [hs1, hs2, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) hM_pos'.ne',
      Real.log_div (by norm_num) (by norm_num)]
    ring
  have hHq : pmfEntropy q = Real.log M + (3 / 16 : ℝ) * Real.log (16 / 3) +
      (13 / 16 : ℝ) * Real.log (16 / 13) := by
    rw [pmfEntropy_eq_sum_finset (by rw [hq_supp_eq, Finset.coe_union]),
      Finset.sum_union hdisj]
    have hs1 : ∑ x ∈ A₁, Real.negMulLog (q x).toReal =
        (13 / 16 : ℝ) * Real.log (16 * M / 13) := by
      have hcongr : ∑ x ∈ A₁, Real.negMulLog (q x).toReal =
          ∑ _x ∈ A₁, (13 / (16 * M : ℝ)) * Real.log (16 * M / 13) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [hq_val x, ite_eq_left hx, Real.negMulLog, neg_mul, ← mul_neg,
            ← Real.log_inv, inv_div]
      rw [hcongr, Finset.sum_const, hA₁_card, nsmul_eq_mul]
      field_simp
    have hs2 : ∑ x ∈ A₂, Real.negMulLog (q x).toReal =
        (3 / 16 : ℝ) * Real.log (16 * M / 3) := by
      have hcongr : ∑ x ∈ A₂, Real.negMulLog (q x).toReal =
          ∑ _x ∈ A₂, (3 / (16 * M : ℝ)) * Real.log (16 * M / 3) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hx₁ : x ∉ A₁ := Finset.disjoint_right.1 hdisj hx
          rw [hq_val x, ite_eq_right hx₁, ite_eq_left hx, Real.negMulLog,
            neg_mul, ← mul_neg, ← Real.log_inv, inv_div]
      rw [hcongr, Finset.sum_const, hA₂_card, nsmul_eq_mul]
      field_simp
    rw [hs1, hs2, Real.log_div (by positivity) (by norm_num),
      Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) hM_pos'.ne',
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  have h0_A₁ : (0 : G) ∈ A₁ := (mem_A₁ 0).2 ⟨rfl, rfl⟩
  have h0_A₂₀ : (0 : G) ∈ A₂₀ := (mem_A₂₀ 0).2 ⟨rfl, rfl⟩
  have h0_B₁ : (0 : G) ∉ B₁ := fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) ((mem_B₁ 0).1 h)
  have hdisj_A1_A20 : Disjoint (A₁.erase 0) (A₂₀.erase 0) := by
    rw [Finset.disjoint_left]; intro g hg₁ hg₂
    rw [Finset.mem_erase, mem_A₁] at hg₁; rw [Finset.mem_erase, mem_A₂₀] at hg₂
    exact hg₁.1 (Prod.ext hg₂.2.1 (Prod.ext hg₁.2.1 hg₁.2.2))
  have hdisj_12_B1 : Disjoint (insert (0 : G) (A₁.erase 0 ∪ A₂₀.erase 0)) B₁ := by
    rw [Finset.disjoint_left]; intro g hg hB
    rw [mem_B₁] at hB
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hg
    rcases hg with rfl | ⟨_, h1⟩ | ⟨_, h2⟩
    · exact (by decide : (0 : ZMod 2) ≠ 1) hB
    · rw [mem_A₁] at h1; exact (by decide : (1 : ZMod 2) ≠ 0) (hB.symm.trans h1.2)
    · rw [mem_A₂₀] at h2; exact (by decide : (1 : ZMod 2) ≠ 0) (hB.symm.trans h2.2)
  have hdecomp : A₁ ∪ A₂₀ ∪ B₁ = insert (0 : G) (A₁.erase 0 ∪ A₂₀.erase 0) ∪ B₁ := by
    ext g; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((hg | hg) | hg)
      · by_cases h0 : g = 0
        · left; left; exact h0
        · left; right; left; exact ⟨h0, hg⟩
      · by_cases h0 : g = 0
        · left; left; exact h0
        · left; right; right; exact ⟨h0, hg⟩
      · right; exact hg
    · rintro ((rfl | ⟨_, hg⟩ | ⟨_, hg⟩) | hg)
      · left; left; exact h0_A₁
      · left; left; exact hg
      · left; right; exact hg
      · right; exact hg
  have hHsub : pmfEntropy (p.subConv q) =
      (99 / (128 * M : ℝ)) * Real.log (128 * M / 99) +
      (((M - 1 : ℕ) : ℝ) / M) * (195 / 256 : ℝ) * Real.log (256 * M / 195) +
      (((M - 1 : ℕ) : ℝ) / M) * (3 / 256 : ℝ) * Real.log (256 * M / 3) +
      (29 / 128 : ℝ) * Real.log (128 * M * M / 29) := by
    rw [pmfEntropy_eq_sum_finset hsub_supp, hdecomp, Finset.sum_union hdisj_12_B1,
      Finset.sum_insert (fun h ↦ by simp at h), Finset.sum_union hdisj_A1_A20]
    have ht0 : Real.negMulLog (p.subConv q 0).toReal =
        (99 / (128 * M : ℝ)) * Real.log (128 * M / 99) := by
      rw [hsub_val 0, ite_eq_left rfl, Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv,
        inv_div]
    have htA1 : ∑ t ∈ A₁.erase 0, Real.negMulLog (p.subConv q t).toReal =
        (((M - 1 : ℕ) : ℝ) / M) * (195 / 256 : ℝ) * Real.log (256 * M / 195) := by
      have hcongr : ∑ t ∈ A₁.erase 0, Real.negMulLog (p.subConv q t).toReal =
          ∑ _t ∈ A₁.erase 0, (195 / (256 * M : ℝ)) * Real.log (256 * M / 195) :=
        Finset.sum_congr rfl fun t ht ↦ by
          rcases Finset.mem_erase.1 ht with ⟨hne, ht1⟩
          rw [hsub_val t, ite_eq_right hne, ite_eq_left ht1, Real.negMulLog,
            neg_mul, ← mul_neg, ← Real.log_inv, inv_div]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0_A₁, hA₁_card, nsmul_eq_mul]
      ring
    have htA20 : ∑ t ∈ A₂₀.erase 0, Real.negMulLog (p.subConv q t).toReal =
        (((M - 1 : ℕ) : ℝ) / M) * (3 / 256 : ℝ) * Real.log (256 * M / 3) := by
      have hcongr : ∑ t ∈ A₂₀.erase 0, Real.negMulLog (p.subConv q t).toReal =
          ∑ _t ∈ A₂₀.erase 0, (3 / (256 * M : ℝ)) * Real.log (256 * M / 3) :=
        Finset.sum_congr rfl fun t ht ↦ by
          rcases Finset.mem_erase.1 ht with ⟨hne, ht2⟩
          have ht1 : t ∉ A₁ := fun h ↦ hne <| by
            rw [mem_A₁] at h; rw [mem_A₂₀] at ht2; exact Prod.ext ht2.1 (Prod.ext h.1 h.2)
          rw [hsub_val t, ite_eq_right hne, ite_eq_right ht1, ite_eq_left ht2, Real.negMulLog,
            neg_mul, ← mul_neg, ← Real.log_inv, inv_div]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0_A₂₀, hA₂₀_card, nsmul_eq_mul]
      ring
    have htB1 : ∑ t ∈ B₁, Real.negMulLog (p.subConv q t).toReal =
        (29 / 128 : ℝ) * Real.log (128 * M * M / 29) := by
      have hcongr : ∑ t ∈ B₁, Real.negMulLog (p.subConv q t).toReal =
          ∑ _t ∈ B₁, (29 / (128 * M * M : ℝ)) * Real.log (128 * M * M / 29) :=
        Finset.sum_congr rfl fun t ht ↦ by
          have hne : t ≠ 0 := fun h0 ↦ h0_B₁ (h0 ▸ ht)
          have ht1 : t ∉ A₁ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0)
            (((mem_B₁ t).1 ht).symm.trans ((mem_A₁ t).1 h).2)
          have ht2 : t ∉ A₂₀ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0)
            (((mem_B₁ t).1 ht).symm.trans ((mem_A₂₀ t).1 h).2)
          rw [hsub_val t, ite_eq_right hne, ite_eq_right ht1, ite_eq_right ht2, ite_eq_left ht,
            Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv, inv_div]
      rw [hcongr, Finset.sum_const, hB₁_card, nsmul_eq_mul, Nat.cast_mul]
      field_simp
    rw [ht0, htA1, htA20, htB1]; ring
  have hlog2_lo : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have hlog3 := log_nat_interval (n := 3) (by norm_num) 2
  have hlog13 := log_nat_interval (n := 13) (by norm_num) 4
  have hlog15 := log_nat_interval (n := 15) (by norm_num) 4
  have hlog29 := log_nat_interval (n := 29) (by norm_num) 5
  have hlog99 := log_nat_interval (n := 99) (by norm_num) 7
  have hlog195 := log_nat_interval (n := 195) (by norm_num) 8
  have hlog16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hlog128_eq : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have hlog256_eq : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  have hM_ge : (10 ^ 12 : ℝ) ≤ M := by rw [hM_eq_pow]; norm_num
  have hinvM_le : (1 : ℝ) / M ≤ 1 / 10 ^ 12 := one_div_le_one_div_of_le (by norm_num) hM_ge
  have hm1_div_M_ge : 1 - (1 : ℝ) / 10 ^ 12 ≤ ((M - 1 : ℕ) : ℝ) / M := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast, sub_div, div_self hM_pos'.ne']; linarith
  have hm1_div_M_le : ((M - 1 : ℕ) : ℝ) / M ≤ 1 := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast, sub_div, div_self hM_pos'.ne']
    have : 0 ≤ (1 : ℝ) / M := by positivity
    linarith
  have hKL_bound : ∀ x ∈ A₁ ∪ A₂, pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤
      4 * entropicRuzsaDist p q := by
    have hk_lo : (156 : ℝ) / 25 ≤ entropicRuzsaDist p q := by
      rw [entropicRuzsaDist_def, hHsub, hHp, hHq]
      rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
        Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
        Real.log_mul (by norm_num) hM_pos'.ne', Real.log_mul (by norm_num) hM_pos'.ne',
        Real.log_mul (by positivity) hM_pos'.ne', Real.log_mul (by norm_num) hM_pos'.ne',
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        hlogM, hlog16_eq, hlog128_eq, hlog256_eq]
      have h_t0_nn :
          0 ≤ (99 / (128 * (M : ℝ))) * (7 * Real.log 2 + 40 * Real.log 2 - Real.log 99) := by
        have h2 : 0 ≤ 7 * Real.log 2 + 40 * Real.log 2 - Real.log 99 := by
          linarith only [hlog99.2, hlog2_lo]
        positivity
      have h_l195_nn : 0 ≤ 8 * Real.log 2 + 40 * Real.log 2 - Real.log 195 := by
        linarith only [hlog195.2, hlog2_lo]
      have h_l3_nn : 0 ≤ 8 * Real.log 2 + 40 * Real.log 2 - Real.log 3 := by
        linarith only [hlog3.2, hlog2_lo]
      have h_mul1 : (1 - (1 : ℝ) / 10 ^ 12) * (195 / 256 : ℝ) *
          (8 * Real.log 2 + 40 * Real.log 2 - Real.log 195) ≤
          (((M - 1 : ℕ) : ℝ) / M) * (195 / 256 : ℝ) *
            (8 * Real.log 2 + 40 * Real.log 2 - Real.log 195) := by
        have h1 : (1 - (1 : ℝ) / 10 ^ 12) * (195 / 256 : ℝ) ≤
            (((M - 1 : ℕ) : ℝ) / M) * (195 / 256 : ℝ) :=
          mul_le_mul_of_nonneg_right hm1_div_M_ge (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 h_l195_nn
      have h_mul2 : (1 - (1 : ℝ) / 10 ^ 12) * (3 / 256 : ℝ) *
          (8 * Real.log 2 + 40 * Real.log 2 - Real.log 3) ≤
          (((M - 1 : ℕ) : ℝ) / M) * (3 / 256 : ℝ) *
            (8 * Real.log 2 + 40 * Real.log 2 - Real.log 3) := by
        have h1 : (1 - (1 : ℝ) / 10 ^ 12) * (3 / 256 : ℝ) ≤
            (((M - 1 : ℕ) : ℝ) / M) * (3 / 256 : ℝ) :=
          mul_le_mul_of_nonneg_right hm1_div_M_ge (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 h_l3_nn
      linarith only [hlog3.1, hlog3.2, hlog13.1, hlog15.1, hlog29.2, hlog99.2, hlog195.2,
        hlog2_lo, hlog2_hi, h_t0_nn, h_mul1, h_mul2]
    intro x hx
    have hmap_supp :
        (q.map (x - ·)).support ⊆ ((A₁ ∪ A₂₀ ∪ B₁ : Finset G) : Set G) := fun t ht ↦ by
      rw [PMF.support_map, hq_supp_eq] at ht
      rcases ht with ⟨y, hy, rfl⟩
      exact hsub_supp (by
        rw [PMF.support_subConv, hp_supp_eq, hq_supp_eq]
        exact ⟨x, by simpa using hx, y, hy, rfl⟩)
    have hmap_val : ∀ t : G, (q.map (x - ·) t).toReal = (q (x - t)).toReal := fun t ↦ by
      rw [PMF.map_apply, tsum_eq_single (x - t) fun y hy ↦ by
        simp [show t ≠ x - y from fun h ↦ hy (by rw [h, sub_sub_cancel])]]
      simp
    rw [pmfKLDiv_eq_sum_finset hmap_supp fun t ht ↦ hsub_full t (hmap_supp ht)]
    rw [hdecomp, Finset.sum_union hdisj_12_B1, Finset.sum_insert (fun h ↦ by simp at h),
      Finset.sum_union hdisj_A1_A20]
    simp only [hmap_val]
    rcases Finset.mem_union.1 hx with hx₁ | hx₂
    · have hx₁_m := (mem_A₁ x).1 hx₁
      have h_not_A2 : ∀ t ∈ A₂₀.erase 0, (q (x - t)).toReal = 0 := fun t ht ↦ by
        rcases Finset.mem_erase.1 ht with ⟨hne, ht20⟩
        have ht20_m := (mem_A₂₀ t).1 ht20
        have hnot1 : x - t ∉ A₁ := fun h ↦ hne <| by
          have hm := (mem_A₁ (x - t)).1 h
          have hsub21 : x.2.1 - t.2.1 = 0 := hm.1
          rw [hx₁_m.1, zero_sub, neg_eq_zero] at hsub21
          exact Prod.ext ht20_m.1 (Prod.ext hsub21 ht20_m.2)
        have hnot2 : x - t ∉ A₂ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) <| by
          have hm := (mem_A₂ (x - t)).1 h
          have hsub2 : x.2.2 - t.2.2 = 1 := hm.2
          rw [hx₁_m.2, ht20_m.2, sub_zero] at hsub2
          exact hsub2.symm
        rw [hq_val, ite_eq_right hnot1, ite_eq_right hnot2]
      have h_A20_sum : ∑ t ∈ A₂₀.erase 0, (q (x - t)).toReal *
          Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by rw [h_not_A2 t ht, zero_mul]
      have ht0_term :
          (q (x - 0)).toReal * Real.log ((q (x - 0)).toReal / (p.subConv q 0).toReal) =
          (13 / (16 * M : ℝ)) * Real.log (104 / 99 : ℝ) := by
        rw [sub_zero, hq_val x, ite_eq_left hx₁, hsub_val 0, ite_eq_left rfl]
        congr 2; field_simp; ring
      have htA1_sum : ∑ t ∈ A₁.erase 0, (q (x - t)).toReal *
          Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) =
          (((M - 1 : ℕ) : ℝ) / M) * (13 / 16 : ℝ) * Real.log (16 / 15 : ℝ) := by
        have hcongr : ∑ t ∈ A₁.erase 0, (q (x - t)).toReal *
              Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) =
            ∑ _t ∈ A₁.erase 0, (13 / (16 * M : ℝ)) * Real.log (16 / 15 : ℝ) :=
          Finset.sum_congr rfl fun t ht ↦ by
            rcases Finset.mem_erase.1 ht with ⟨hne, ht1⟩
            have ht1_m := (mem_A₁ t).1 ht1
            have hmem : x - t ∈ A₁ := (mem_A₁ _).2
              ⟨by change x.2.1 - t.2.1 = 0; rw [hx₁_m.1, ht1_m.1, sub_self],
               by change x.2.2 - t.2.2 = 0; rw [hx₁_m.2, ht1_m.2, sub_self]⟩
            rw [hq_val, ite_eq_left hmem, hsub_val t, ite_eq_right hne, ite_eq_left ht1]
            congr 2; field_simp; ring
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0_A₁, hA₁_card, nsmul_eq_mul]
        ring
      have hB1_sum : ∑ t ∈ B₁, (q (x - t)).toReal *
          Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) =
          (3 / 16 : ℝ) * Real.log (24 * M / 29 : ℝ) := by
        let F₁ : Finset G := Finset.univ.image (fun b : ZMod M ↦ (x.1, b, 1))
        have hF1_inj : Function.Injective (fun b : ZMod M ↦ ((x.1, b, 1) : G)) := fun b₁ b₂ h ↦ by
          injection h with _ h'; exact (Prod.mk.inj h').1
        have hF1_card : #F₁ = M := by
          rw [Finset.card_image_of_injective _ hF1_inj, Finset.card_univ, ZMod.card]
        have hF1_sub : F₁ ⊆ B₁ := fun t ht ↦ by
          rcases Finset.mem_image.1 ht with ⟨b, _, rfl⟩; exact (mem_B₁ _).2 rfl
        have h_out : ∀ t ∈ B₁, t ∉ F₁ → (q (x - t)).toReal = 0 := fun t ht hnot ↦ by
          have htB := (mem_B₁ t).1 ht
          have hnot1 : x - t ∉ A₁ := fun h ↦ by
            have hm := (mem_A₁ (x - t)).1 h
            have hsub2 : x.2.2 - t.2.2 = 0 := hm.2
            rw [hx₁_m.2, htB] at hsub2
            exact (by decide : (0 : ZMod 2) - 1 ≠ 0) hsub2
          have hnot2 : x - t ∉ A₂ := fun h ↦ hnot <| by
            have hm := (mem_A₂ (x - t)).1 h
            refine Finset.mem_image.2
              ⟨t.2.1, Finset.mem_univ _, Prod.ext ?_ (Prod.ext rfl htB.symm)⟩
            exact sub_eq_zero.1 hm.1
          rw [hq_val, ite_eq_right hnot1, ite_eq_right hnot2]
        rw [← Finset.sum_subset hF1_sub fun t ht hnot ↦ by rw [h_out t ht hnot, zero_mul]]
        have hcongr : ∑ t ∈ F₁, (q (x - t)).toReal *
              Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) =
            ∑ _t ∈ F₁, (3 / (16 * M : ℝ)) * Real.log (24 * M / 29 : ℝ) :=
          Finset.sum_congr rfl fun t ht ↦ by
            rcases Finset.mem_image.1 ht with ⟨b, _, rfl⟩
            have htB : (x.1, b, (1 : ZMod 2)) ∈ B₁ := (mem_B₁ _).2 rfl
            have hne : (x.1, b, (1 : ZMod 2)) ≠ 0 := fun h ↦ h0_B₁ (h ▸ htB)
            have ht1 : (x.1, b, (1 : ZMod 2)) ∉ A₁ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0)
              ((mem_A₁ _).1 h).2
            have ht2 : (x.1, b, (1 : ZMod 2)) ∉ A₂₀ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0)
              ((mem_A₂₀ _).1 h).2
            have hmem2 : x - (x.1, b, 1) ∈ A₂ := (mem_A₂ _).2 ⟨sub_self _, by
              have hz : x.2.2 - 1 = (1 : ZMod 2) := by rw [hx₁_m.2]; decide
              exact hz⟩
            have hnot1 : x - (x.1, b, 1) ∉ A₁ := Finset.disjoint_right.1 hdisj hmem2
            rw [hq_val, ite_eq_right hnot1, ite_eq_left hmem2,
              hsub_val, ite_eq_right hne, ite_eq_right ht1, ite_eq_right ht2, ite_eq_left htB]
            congr 2; field_simp; ring
        rw [hcongr, Finset.sum_const, hF1_card, nsmul_eq_mul]
        field_simp
      rw [ht0_term, htA1_sum, h_A20_sum, hB1_sum]
      have h104 : Real.log (104 / 99 : ℝ) ≤ 5 / 99 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 104 / 99)
        linarith only [h]
      have h16_15 : Real.log (16 / 15 : ℝ) ≤ 1 / 15 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
        linarith only [h]
      have h24M_29 : Real.log (24 * M / 29 : ℝ) ≤ Real.log M :=
        Real.log_le_log (by positivity) (by linarith only [hM_pos'])
      have ht0_le : (13 / (16 * (M : ℝ))) * Real.log (104 / 99 : ℝ) ≤ 1 := by
        have h1 : 13 / (16 * (M : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hM_ge]
        have hnn : 0 ≤ Real.log (104 / 99 : ℝ) := Real.log_nonneg (by norm_num)
        exact (mul_le_mul h1 h104 hnn (by norm_num)).trans (by norm_num)
      have htA1_le : (((M - 1 : ℕ) : ℝ) / M) * (13 / 16 : ℝ) * Real.log (16 / 15 : ℝ) ≤ 1 := by
        have h1 : (((M - 1 : ℕ) : ℝ) / M) * (13 / 16 : ℝ) ≤ 1 := by
          have : 0 ≤ (13 / 16 : ℝ) := by norm_num
          linarith only [mul_le_mul_of_nonneg_right hm1_div_M_le this]
        have hnn : 0 ≤ Real.log (16 / 15 : ℝ) := Real.log_nonneg (by norm_num)
        exact (mul_le_mul h1 h16_15 hnn (by norm_num)).trans (by norm_num)
      rw [hlogM] at h24M_29
      linarith only [ht0_le, htA1_le, h24M_29, hlog2_hi, hk_lo]
    · have hx₂_m := (mem_A₂ x).1 hx₂
      have h_not_A1 : ∀ t ∈ A₁.erase 0, (q (x - t)).toReal = 0 := fun t ht ↦ by
        rcases Finset.mem_erase.1 ht with ⟨hne, ht1⟩
        have ht1_m := (mem_A₁ t).1 ht1
        have hnot1 : x - t ∉ A₁ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) <| by
          have hm := (mem_A₁ (x - t)).1 h
          have hsub2 : x.2.2 - t.2.2 = 0 := hm.2
          rw [hx₂_m.2, ht1_m.2, sub_zero] at hsub2
          exact hsub2
        have hnot2 : x - t ∉ A₂ := fun h ↦ hne <| by
          have hm := (mem_A₂ (x - t)).1 h
          have hsub1 : x.1 - t.1 = 0 := hm.1
          rw [hx₂_m.1, zero_sub, neg_eq_zero] at hsub1
          exact Prod.ext hsub1 (Prod.ext ht1_m.1 ht1_m.2)
        rw [hq_val, ite_eq_right hnot1, ite_eq_right hnot2]
      have h_A1_sum : ∑ t ∈ A₁.erase 0, (q (x - t)).toReal *
          Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by rw [h_not_A1 t ht, zero_mul]
      have ht0_term :
          (q (x - 0)).toReal * Real.log ((q (x - 0)).toReal / (p.subConv q 0).toReal) =
          (3 / (16 * M : ℝ)) * Real.log (8 / 33 : ℝ) := by
        have hx₁_not : x ∉ A₁ := Finset.disjoint_right.1 hdisj hx₂
        rw [sub_zero, hq_val x, ite_eq_right hx₁_not, ite_eq_left hx₂, hsub_val 0, ite_eq_left rfl]
        congr 2; field_simp; ring
      have htA20_sum : ∑ t ∈ A₂₀.erase 0, (q (x - t)).toReal *
          Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) =
          (((M - 1 : ℕ) : ℝ) / M) * (3 / 16 : ℝ) * Real.log (16 : ℝ) := by
        have hcongr : ∑ t ∈ A₂₀.erase 0, (q (x - t)).toReal *
              Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) =
            ∑ _t ∈ A₂₀.erase 0, (3 / (16 * M : ℝ)) * Real.log (16 : ℝ) :=
          Finset.sum_congr rfl fun t ht ↦ by
            rcases Finset.mem_erase.1 ht with ⟨hne, ht20⟩
            have ht20_m := (mem_A₂₀ t).1 ht20
            have hmem2 : x - t ∈ A₂ := (mem_A₂ _).2
              ⟨by change x.1 - t.1 = 0; rw [hx₂_m.1, ht20_m.1, sub_self],
               by change x.2.2 - t.2.2 = 1; rw [hx₂_m.2, ht20_m.2, sub_zero]⟩
            have hnot1 : x - t ∉ A₁ := Finset.disjoint_right.1 hdisj hmem2
            have ht1 : t ∉ A₁ := fun h ↦ hne <| by
              rw [mem_A₁] at h; exact Prod.ext ht20_m.1 (Prod.ext h.1 h.2)
            rw [hq_val, ite_eq_right hnot1, ite_eq_left hmem2, hsub_val t,
              ite_eq_right hne, ite_eq_right ht1, ite_eq_left ht20]
            congr 2; field_simp; ring
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0_A₂₀, hA₂₀_card, nsmul_eq_mul]
        ring
      have hB1_sum : ∑ t ∈ B₁, (q (x - t)).toReal *
          Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) =
          (13 / 16 : ℝ) * Real.log (104 * M / 29 : ℝ) := by
        let F₂ : Finset G := Finset.univ.image (fun a : ZMod M ↦ (a, x.2.1, 1))
        have hF2_inj : Function.Injective (fun a : ZMod M ↦ ((a, x.2.1, 1) : G)) := fun a₁ a₂ h ↦ by
          injection h
        have hF2_card : #F₂ = M := by
          rw [Finset.card_image_of_injective _ hF2_inj, Finset.card_univ, ZMod.card]
        have hF2_sub : F₂ ⊆ B₁ := fun t ht ↦ by
          rcases Finset.mem_image.1 ht with ⟨a, _, rfl⟩; exact (mem_B₁ _).2 rfl
        have h_out : ∀ t ∈ B₁, t ∉ F₂ → (q (x - t)).toReal = 0 := fun t ht hnot ↦ by
          have htB := (mem_B₁ t).1 ht
          have hnot1 : x - t ∉ A₁ := fun h ↦ hnot <| by
            have hm := (mem_A₁ (x - t)).1 h
            refine Finset.mem_image.2 ⟨t.1, Finset.mem_univ _, Prod.ext rfl (Prod.ext ?_ htB.symm)⟩
            exact sub_eq_zero.1 hm.1
          have hnot2 : x - t ∉ A₂ := fun h ↦ by
            have hm := (mem_A₂ (x - t)).1 h
            have hsub2 : x.2.2 - t.2.2 = 1 := hm.2
            rw [hx₂_m.2, htB, sub_self] at hsub2
            exact (by decide : (0 : ZMod 2) ≠ 1) hsub2
          rw [hq_val, ite_eq_right hnot1, ite_eq_right hnot2]
        rw [← Finset.sum_subset hF2_sub fun t ht hnot ↦ by rw [h_out t ht hnot, zero_mul]]
        have hcongr : ∑ t ∈ F₂, (q (x - t)).toReal *
              Real.log ((q (x - t)).toReal / (p.subConv q t).toReal) =
            ∑ _t ∈ F₂, (13 / (16 * M : ℝ)) * Real.log (104 * M / 29 : ℝ) :=
          Finset.sum_congr rfl fun t ht ↦ by
            rcases Finset.mem_image.1 ht with ⟨a, _, rfl⟩
            have htB : (a, x.2.1, (1 : ZMod 2)) ∈ B₁ := (mem_B₁ _).2 rfl
            have hne : (a, x.2.1, (1 : ZMod 2)) ≠ 0 := fun h ↦ h0_B₁ (h ▸ htB)
            have ht1 : (a, x.2.1, (1 : ZMod 2)) ∉ A₁ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0)
              ((mem_A₁ _).1 h).2
            have ht2 : (a, x.2.1, (1 : ZMod 2)) ∉ A₂₀ := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0)
              ((mem_A₂₀ _).1 h).2
            have hmem1 : x - (a, x.2.1, 1) ∈ A₁ := (mem_A₁ _).2 ⟨sub_self _, by
              have hz : x.2.2 - 1 = (0 : ZMod 2) := by rw [hx₂_m.2]; decide
              exact hz⟩
            rw [hq_val, ite_eq_left hmem1, hsub_val, ite_eq_right hne, ite_eq_right ht1,
              ite_eq_right ht2, ite_eq_left htB]
            congr 2; field_simp; ring
        rw [hcongr, Finset.sum_const, hF2_card, nsmul_eq_mul]
        field_simp
      rw [ht0_term, h_A1_sum, htA20_sum, hB1_sum]
      have ht0_neg : (3 / (16 * (M : ℝ))) * Real.log (8 / 33 : ℝ) ≤ 0 := by
        have hle1 : (8 / 33 : ℝ) ≤ 1 := by norm_num
        have hln : Real.log (8 / 33 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) hle1
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hln
      have h104M : Real.log (104 * (M : ℝ) / 29) =
          Real.log (104 : ℝ) + Real.log M - Real.log 29 := by
        rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) hM_pos'.ne']
      have hlog104_le : Real.log (104 : ℝ) ≤ 7 * Real.log 2 := by
        have h1 : Real.log (104 : ℝ) ≤ Real.log (128 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        linarith only [h1, hlog128_eq]
      have h316_le : (((M - 1 : ℕ) : ℝ) / M) * (3 / 16 : ℝ) * (4 * Real.log 2) ≤
          (3 / 16 : ℝ) * (4 * Real.log 2) := by
        have hnn : 0 ≤ (3 / 16 : ℝ) * (4 * Real.log 2) :=
          mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
        linarith only [mul_le_mul_of_nonneg_right hm1_div_M_le hnn]
      rw [h104M, hlogM, hlog16_eq]
      linarith only [ht0_neg, hlog104_le, h316_le, hlog29.1, hlog2_hi, hk_lo]
  let C : ℝ := 4; let k := entropicRuzsaDist p q
  let S := hp_fin.toFinset.filter fun x ↦ pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤ C * k
  have hS_eq : S = A₁ ∪ A₂ := by
    dsimp [S]; rw [hp_toFinset]; exact Finset.filter_true_of_mem fun x hx ↦ hKL_bound x hx
  have hz_supp_S : z.support ⊆ (S : Set G) := by rw [hS_eq, hz_supp_eq]
  have map_mix : ∀ {a b : ℝ≥0} (hab : a + b = 1) (μ ν : PMF (G × G)) (f : G × G → G),
      (μ.mix hab ν).map f = (μ.map f).mix hab (ν.map f) := fun {a b} hab μ ν f ↦ by
    classical
    ext y; rw [PMF.map_apply, PMF.mix_apply, PMF.map_apply, PMF.map_apply]
    trans ∑' x, ((a : ℝ≥0∞) * (if y = f x then μ x else 0) +
        (b : ℝ≥0∞) * (if y = f x then ν x else 0))
    · exact tsum_congr fun x ↦ by by_cases hy : y = f x <;> simp [hy, PMF.mix_apply]
    · rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]; convert rfl
  have mix_comm : ∀ {a b : ℝ≥0} (hab : a + b = 1) (μ ν : PMF G),
      μ.mix hab ν = ν.mix (by rw [add_comm, hab]) μ := fun hab μ ν ↦ by
    ext x; simp [PMF.mix_apply, add_comm]
  let π_coupl : PMF (G × G) := (u₂.prod u₁).mix hmix_q (u₁.prod u₂)
  have hπ_fst : π_coupl.map Prod.fst = z := by
    dsimp [π_coupl, z]; rw [map_mix, PMF.prod_map_fst, PMF.prod_map_fst, mix_comm]
  have hπ_snd : π_coupl.map Prod.snd = q := by
    dsimp [π_coupl, q]; rw [map_mix, PMF.prod_map_snd, PMF.prod_map_snd]
  have hu2_sub_u1 : u₂.subConv u₁ = PMF.uniformFinset B₁ hB₁_ne := by
    ext g
    rw [PMF.subConv_apply, tsum_eq_sum (s := A₂) fun x hx ↦ by
      simp [u₂, (u₂.apply_eq_zero_iff x).2 (by simpa [u₂] using hx)]]
    by_cases hgB : g ∈ B₁
    · rw [PMF.uniformFinset_apply_of_mem hB₁_ne hgB, hB₁_card]
      have hgB_m := (mem_B₁ g).1 hgB
      have huniq : ∀ x ∈ A₂, (x - g ∈ A₁ ↔ x = (0, g.2.1, 1)) := fun x hx ↦ by
        rw [mem_A₂] at hx; rw [mem_A₁]; constructor
        · rintro ⟨h2, _⟩; exact Prod.ext hx.1 (Prod.ext (sub_eq_zero.1 h2) hx.2)
        · rintro rfl; exact ⟨sub_self _, by change (1 : ZMod 2) - g.2.2 = 0; rw [hgB_m, sub_self]⟩
      have hg0_mem : ((0 : ZMod M), g.2.1, (1 : ZMod 2)) ∈ A₂ := (mem_A₂ _).2 ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single ((0 : ZMod M), g.2.1, (1 : ZMod 2))
        (fun x hx hne ↦ by
          have hnot : x - g ∉ A₁ := fun h ↦ hne ((huniq x hx).1 h)
          simp [u₁, hnot])
        (fun h ↦ (h hg0_mem).elim)]
      have hmem1 : ((0 : ZMod M), g.2.1, (1 : ZMod 2)) - g ∈ A₁ := (huniq _ hg0_mem).2 rfl
      rw [PMF.uniformFinset_apply_of_mem hA₂_ne hg0_mem,
        PMF.uniformFinset_apply_of_mem hA₁_ne hmem1, hA₁_card, hA₂_card,
        Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hM_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top M))]
    · rw [PMF.uniformFinset_apply_of_notMem hB₁_ne hgB]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hnot1 : x - g ∉ A₁ := fun h ↦ hgB <| by
        rw [mem_A₂] at hx; rw [mem_A₁] at h; rw [mem_B₁]
        have hsub2 : x.2.2 - g.2.2 = 0 := h.2
        rw [hx.2] at hsub2; exact zmod2_one_sub_eq_zero hsub2
      simp [u₁, hnot1]
  have hu1_sub_u2 : u₁.subConv u₂ = PMF.uniformFinset B₁ hB₁_ne := by
    ext g
    rw [PMF.subConv_apply, tsum_eq_sum (s := A₁) fun x hx ↦ by
      simp [u₁, (u₁.apply_eq_zero_iff x).2 (by simpa [u₁] using hx)]]
    by_cases hgB : g ∈ B₁
    · rw [PMF.uniformFinset_apply_of_mem hB₁_ne hgB, hB₁_card]
      have hgB_m := (mem_B₁ g).1 hgB
      have huniq : ∀ x ∈ A₁, (x - g ∈ A₂ ↔ x = (g.1, 0, 0)) := fun x hx ↦ by
        rw [mem_A₁] at hx; rw [mem_A₂]; constructor
        · rintro ⟨h1, _⟩; exact Prod.ext (sub_eq_zero.1 h1) (Prod.ext hx.1 hx.2)
        · rintro rfl; exact ⟨sub_self _, by change (0 : ZMod 2) - g.2.2 = 1; rw [hgB_m]; decide⟩
      have hg0_mem : (g.1, (0 : ZMod M), (0 : ZMod 2)) ∈ A₁ := (mem_A₁ _).2 ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single (g.1, 0, 0)
        (fun x hx hne ↦ by
          have hnot : x - g ∉ A₂ := fun h ↦ hne ((huniq x hx).1 h)
          simp [u₂, hnot])
        (fun h ↦ (h hg0_mem).elim)]
      have hmem2 : (g.1, (0 : ZMod M), (0 : ZMod 2)) - g ∈ A₂ := (huniq _ hg0_mem).2 rfl
      rw [PMF.uniformFinset_apply_of_mem hA₁_ne hg0_mem,
        PMF.uniformFinset_apply_of_mem hA₂_ne hmem2, hA₁_card, hA₂_card,
        Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hM_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top M))]
    · rw [PMF.uniformFinset_apply_of_notMem hB₁_ne hgB]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hnot2 : x - g ∉ A₂ := fun h ↦ hgB <| by
        rw [mem_A₁] at hx; rw [mem_A₂] at h; rw [mem_B₁]
        have hsub2 : x.2.2 - g.2.2 = 1 := h.2
        rw [hx.2] at hsub2; exact zmod2_zero_sub_eq_one hsub2
      simp [u₂, hnot2]
  have hπ_diff : π_coupl.map (fun xy ↦ xy.1 - xy.2) = PMF.uniformFinset B₁ hB₁_ne := by
    dsimp [π_coupl]; rw [map_mix]
    have h1 : (u₂.prod u₁).map (fun xy : G × G ↦ xy.1 - xy.2) = u₂.subConv u₁ := rfl
    have h2 : (u₁.prod u₂).map (fun xy : G × G ↦ xy.1 - xy.2) = u₁.subConv u₂ := rfl
    rw [h1, h2, hu2_sub_u1, hu1_sub_u2]
    ext g; simp only [PMF.mix_apply]
    rw [← add_mul, ← ENNReal.coe_add, hmix_q, ENNReal.coe_one, one_mul]
  have hcoup_lb : 2 * Real.log M - (pmfEntropy z + pmfEntropy q) / 2 ≤
      maxEntropicRuzsaDist z q := by
    have h := coupling_sub_le_maxEntropicRuzsaDist hz_fin hq_fin hπ_fst hπ_snd
    rw [hπ_diff, pmfEntropy_uniformFinset B₁ hB₁_ne, hB₁_card, Nat.cast_mul,
      Real.log_mul hM_pos'.ne' hM_pos'.ne', ← two_mul] at h
    exact h
  have hk_ub : 4 * entropicRuzsaDist p q < 2 * Real.log M - pmfEntropy q := by
    rw [entropicRuzsaDist_def, hHsub, hHp, hHq,
      Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
      Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) hM_pos'.ne', Real.log_mul (by norm_num) hM_pos'.ne',
      Real.log_mul (by positivity) hM_pos'.ne', Real.log_mul (by norm_num) hM_pos'.ne',
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), hlogM, hlog16_eq, hlog128_eq, hlog256_eq]
    have ht0_ub : (99 / (128 * (M : ℝ))) * (7 * Real.log 2 + 40 * Real.log 2 - Real.log 99) ≤
        (99 / (128 * (10 ^ 12 : ℝ))) * (47 * Real.log 2) := by
      have h1 : Real.log (99 : ℝ) ≥ 0 := Real.log_nonneg (by norm_num)
      have h2 : 7 * Real.log 2 + 40 * Real.log 2 - Real.log 99 ≤ 47 * Real.log 2 := by
        linarith only [h1]
      have h3 : (99 / (128 * (M : ℝ))) ≤ 99 / (128 * (10 ^ 12 : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hM_ge])
      exact mul_le_mul h3 h2 (by linarith only [hlog99.2, hlog2_lo]) (by positivity)
    have h_l195_nn : 0 ≤ 8 * Real.log 2 + 40 * Real.log 2 - Real.log 195 := by
      linarith only [hlog195.2, hlog2_lo]
    have h_l3_nn : 0 ≤ 8 * Real.log 2 + 40 * Real.log 2 - Real.log 3 := by
      linarith only [hlog3.2, hlog2_lo]
    have ht1_ub : (((M - 1 : ℕ) : ℝ) / M) * (195 / 256 : ℝ) *
        (8 * Real.log 2 + 40 * Real.log 2 - Real.log 195) ≤
        (195 / 256 : ℝ) * (8 * Real.log 2 + 40 * Real.log 2 - Real.log 195) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm1_div_M_le (by norm_num) |>.trans_eq (one_mul _)) h_l195_nn
    have ht2_ub : (((M - 1 : ℕ) : ℝ) / M) * (3 / 256 : ℝ) *
        (8 * Real.log 2 + 40 * Real.log 2 - Real.log 3) ≤
        (3 / 256 : ℝ) * (8 * Real.log 2 + 40 * Real.log 2 - Real.log 3) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm1_div_M_le (by norm_num) |>.trans_eq (one_mul _)) h_l3_nn
    linarith only [hlog3.1, hlog3.2, hlog13.1, hlog13.2, hlog15.2, hlog29.1, hlog195.1,
      hlog2_lo, hlog2_hi, ht0_ub, ht1_ub, ht2_ub]
  refine ⟨p, q, hp_fin, hq_fin, z, hz_supp_S, by linarith only [hcoup_lb, hk_ub]⟩

/-- **Counterexample to the maximal-distance sublevel bound for dependent `(Z, Y)`**:
on the abelian group `G = ZMod (2 ^ 40) × ZMod (2 ^ 40) × ZMod 2`, let
`A₁ = H₁ × {0} × {0}` and `A₂ = {0} × H₂ × {1}` (`|A₁| = |A₂| = 2^40`), and set
`p = (15/16) U_{A₁} + (1/16) U_{A₂}` and `q = (13/16) U_{A₁} + (3/16) U_{A₂}`. Then at `C = 4`,
the sublevel set `S` equals `A₁ ∪ A₂`, yet `z = (3/16) U_{A₁} + (13/16) U_{A₂}` satisfies
`maxEntropicRuzsaDist z q > 4 * d_ent(p, q) + (H(q) - H(z)) / 2`. -/
theorem counterexample_lemma31_construction :
    ∃ (M : ℕ) (_ : NeZero M) (p q : PMF (ZMod M × ZMod M × ZMod 2))
      (hp : p.support.Finite) (_hq : q.support.Finite),
      let C : ℝ := 4
      let k := entropicRuzsaDist p q
      let S := hp.toFinset.filter fun x ↦ pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤ C * k
      ∃ (z : PMF (ZMod M × ZMod M × ZMod 2)), z.support ⊆ (S : Set (ZMod M × ZMod M × ZMod 2)) ∧
        C * k + (pmfEntropy q - pmfEntropy z) / 2 < maxEntropicRuzsaDist z q :=
  ⟨2 ^ 40, ⟨by positivity⟩, counterexample_lemma31_of_eq rfl⟩

end CounterexampleLemma31

end Papers.arxiv_2306_13403

end
