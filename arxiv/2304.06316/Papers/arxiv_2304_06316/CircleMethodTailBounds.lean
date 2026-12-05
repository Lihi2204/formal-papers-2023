module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.CircleMethodDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ZMod.Units

/-!
# Farey-Tail and Small-Arc Error Bounds (`b-error-2`, `b-error-3`)

This module proves the uniform Farey-tail chord integral estimate for `1 ≤ k ≤ 12` and
establishes the explicit error bounds of Lemmas `\ref{b-error-2}` (`L1073–1082`) and
`\ref{b-error-3}` (`L1124–1133`) of `main.tex` (`arXiv:2304.06316v1`)
for `crankS1Tail`, `crankS2Tail`, `crankHatS1Err`, and `crankHatS2Err` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».norm_chordMainIntegrand_tail_add_le`
- `Papers.«arxiv-2304.06316».explicitErrT6`, `Papers.«arxiv-2304.06316».explicitErrT6_def`,
  `Papers.«arxiv-2304.06316».norm_crankS1Tail_le`
- `Papers.«arxiv-2304.06316».explicitErrT7`, `Papers.«arxiv-2304.06316».explicitErrT7_def`,
  `Papers.«arxiv-2304.06316».norm_crankS2Tail_le`
- `Papers.«arxiv-2304.06316».explicitErrT8`, `Papers.«arxiv-2304.06316».explicitErrT8_def`,
  `Papers.«arxiv-2304.06316».norm_crankHatS1Err_le`
- `Papers.«arxiv-2304.06316».explicitErrT9`, `Papers.«arxiv-2304.06316».explicitErrT9_def`,
  `Papers.«arxiv-2304.06316».norm_crankHatS2Err_le`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Farey tail integral bound (`L1058–1070`, `L1086–1120`):
    `Papers.«arxiv-2304.06316».norm_chordMainIntegrand_tail_add_le`.
  - Lemma `\ref{b-error-2}` (`L1073–1082`): `Papers.«arxiv-2304.06316».explicitErrT6`,
    `Papers.«arxiv-2304.06316».explicitErrT7`, `Papers.«arxiv-2304.06316».norm_crankS1Tail_le`,
    `Papers.«arxiv-2304.06316».norm_crankS2Tail_le`.
  - Lemma `\ref{b-error-3}` (`L1124–1133`): `Papers.«arxiv-2304.06316».explicitErrT8`,
    `Papers.«arxiv-2304.06316».explicitErrT9`, `Papers.«arxiv-2304.06316».norm_crankHatS1Err_le`,
    `Papers.«arxiv-2304.06316».norm_crankHatS2Err_le`.

## Formalization notes

At `main.tex:597, 967, 1086`, the source writes `Re(1 / z) < p` and `|z| ≤ √(2 / n)` on the Farey
tail `1 / (p (N + p)) ≤ |Φ| ≤ 1 / (p N)`, whereas `Re(1 / z) / p` can reach `1.494` and
`n |z|²` can reach `2.5`. Keeping the exact factor `2 π (1 - k / (24 n))` in `chordMainIntegrand`,
`Papers.«arxiv-2304.06316».norm_chordMainIntegrand_tail_add_le` proves the combined tail bound
literally for all `1 ≤ k ≤ 12`, `1 ≤ n`, and `1 ≤ p ≤ Nat.sqrt n`, so Lemmas `\ref{b-error-2}` and
`\ref{b-error-3}` hold verbatim.
-/

public section

namespace Papers.arxiv_2304_06316

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-! ### 1. Conjugated Inverse-Sine Sum Helper -/

private lemma card_fiber_surjective_hom {G H : Type*} [Group G] [Fintype G] [Group H]
    [DecidableEq H] {φ : G →* H} (hφ : Function.Surjective φ) (h : H) :
    #{g : G | φ g = h} = Nat.card φ.ker := by
  classical
  rw [Nat.card_eq_fintype_card]
  obtain ⟨g₀, rfl⟩ := hφ h
  refine Finset.card_bij (fun g hg ↦ ⟨g₀⁻¹ * g, ?_⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ heq ↦ mul_left_cancel (Subtype.mk.inj heq)) ?_
  · rw [MonoidHom.mem_ker, map_mul, map_inv, (mem_filter.mp hg).2, inv_mul_cancel]
  · rintro ⟨k, hk⟩ _
    exact ⟨g₀ * k, mem_filter.mpr ⟨mem_univ _, by rw [MonoidHom.mem_ker] at hk; simp [hk]⟩,
      by simp⟩

private lemma sum_comp_surjective_hom_real {G H : Type*} [Group G] [Fintype G] [Group H]
    [Fintype H] {φ : G →* H} (hφ : Function.Surjective φ) (f : H → ℝ) :
    (∑ g : G, f (φ g)) = (Nat.card φ.ker : ℝ) * ∑ h : H, f h := by
  classical
  rw [Finset.sum_comp, Finset.image_univ_of_surjective hφ, mul_sum]
  exact sum_congr rfl fun h _ ↦ by rw [card_fiber_surjective_hom hφ h, nsmul_eq_mul]

private lemma sum_coprimeResidues_eq_sum_units_real {p : ℕ} [NeZero p] (f : ℕ → ℝ) :
    ∑ h ∈ coprimeResidues p, f h = ∑ w : (ZMod p)ˣ, f (w : ZMod p).val := by
  symm
  refine Finset.sum_bij (fun (w : (ZMod p)ˣ) _ ↦ (w : ZMod p).val) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro w _; rw [coprimeResidues_def, mem_filter, mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime w⟩
  · intro w₁ _ w₂ _ heq; exact Units.ext (ZMod.val_injective p heq)
  · intro h hh
    rw [coprimeResidues_def, mem_filter, mem_range] at hh
    refine ⟨ZMod.unitOfCoprime h hh.2, mem_univ _, ?_⟩
    change (h : ZMod p).val = h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hh.1]

private lemma abs_sin_pi_div_congr {c : ℕ} (hc : 0 < c) {x y : ℤ} (hxy : x ≡ y [ZMOD (c : ℤ)]) :
    |Real.sin (Real.pi * (x : ℝ) / (c : ℝ))| = |Real.sin (Real.pi * (y : ℝ) / (c : ℝ))| := by
  obtain ⟨q, hq⟩ := hxy.symm.dvd
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hxR : (x : ℝ) = (y : ℝ) + (c : ℝ) * (q : ℝ) := by
    have : x = y + (c : ℤ) * q := by linarith
    exact_mod_cast this
  have harg : Real.pi * (x : ℝ) / (c : ℝ) =
      Real.pi * (y : ℝ) / (c : ℝ) + (q : ℝ) * Real.pi := by rw [hxR]; field_simp [hcR]
  rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

private lemma sum_inv_abs_sin_modNegInv_eq {a c p : ℕ} (hc : 0 < c) (hp : 1 ≤ p)
    (hcp : c ∣ p) (hcop : Nat.Coprime a c) :
    ∑ h ∈ coprimeResidues p,
        (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ =
      ∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / (c : ℝ))|)⁻¹ := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero c := ⟨hc.ne'⟩
  let φ : (ZMod p)ˣ →* (ZMod c)ˣ := ZMod.unitsMap hcp
  have hφ : Function.Surjective φ := ZMod.unitsMap_surjective hcp
  let ua : (ZMod c)ˣ := ZMod.unitOfCoprime a hcop
  let χ : (ZMod c)ˣ ≃ (ZMod c)ˣ := (Equiv.inv (ZMod c)ˣ).trans (Equiv.mulLeft (-ua))
  let g : (ZMod c)ˣ → ℝ := fun v ↦
    (|Real.sin (Real.pi * ((v : ZMod c).val : ℝ) / (c : ℝ))|)⁻¹
  have hval_cast : ∀ w : (ZMod p)ˣ,
      ((w : ZMod p).val : ZMod c) = ((ZMod.unitsMap hcp w : (ZMod c)ˣ) : ZMod c) := by
    intro w
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hcp)]
    conv_rhs => rw [← ZMod.natCast_zmod_val (w : ZMod p)]
    rw [map_natCast]
  have hlhs_eq :
      (∑ h ∈ coprimeResidues p,
          (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹) =
        ∑ w : (ZMod p)ˣ, g (χ (φ w)) := by
    rw [sum_coprimeResidues_eq_sum_units_real]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [g, χ, φ]
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
    have hw_gcd : Int.gcd ((w : ZMod p).val : ℤ) p = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (ZMod.val_coe_unit_coprime w).gcd_eq_one
    have hmul_c : ((w : ZMod p).val : ℤ) * modNegInv ((w : ZMod p).val : ℤ) p ≡ -1 [ZMOD (c : ℤ)] :=
      (mul_modNegInv_modEq_neg_one hw_gcd).of_dvd (Int.natCast_dvd_natCast.mpr hcp)
    have hmod_inv : ((w : ZMod p).val : ZMod c) *
        (modNegInv ((w : ZMod p).val : ℤ) p : ZMod c) = -1 := by
      rw [← ZMod.intCast_eq_intCast_iff] at hmul_c; simpa using hmul_c
    have hinv_cast : (modNegInv ((w : ZMod p).val : ℤ) p : ZMod c) =
        -((ZMod.unitsMap hcp w)⁻¹ : (ZMod c)ˣ) := by
      rw [hval_cast w] at hmod_inv
      have hunit : IsUnit ((ZMod.unitsMap hcp w : (ZMod c)ˣ) : ZMod c) := Units.isUnit _
      refine hunit.mul_left_cancel ?_
      rw [hmod_inv, mul_neg, Units.mul_inv]
    have hprod_cast : ((a : ℤ) * modNegInv ((w : ZMod p).val : ℤ) p : ℤ) ≡
        ((((-ua * (ZMod.unitsMap hcp w)⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ℤ) [ZMOD (c : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast
      rw [hinv_cast, ZMod.natCast_zmod_val, show (a : ZMod c) = (ua : ZMod c) from rfl]
      ring
    rw [show Real.pi * (a : ℝ) * (modNegInv ((w : ZMod p).val : ℤ) p : ℝ) / (c : ℝ) =
        Real.pi * (((a : ℤ) * modNegInv ((w : ZMod p).val : ℤ) p : ℤ) : ℝ) / (c : ℝ) by
      push_cast; ring, abs_sin_pi_div_congr hc hprod_cast]
    simp only [Int.cast_natCast]
  have hrhs_eq :
      (∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / (c : ℝ))|)⁻¹) =
        ∑ w : (ZMod p)ˣ, g (φ w) := by
    rw [sum_coprimeResidues_eq_sum_units_real]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [g, φ]
    have hmod_w : (((w : ZMod p).val : ℤ)) ≡
        (((ZMod.unitsMap hcp w : (ZMod c)ˣ) : ZMod c).val : ℤ) [ZMOD (c : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [ZMod.natCast_zmod_val, hval_cast w]
    rw [show ((w : ZMod p).val : ℝ) = (((w : ZMod p).val : ℤ) : ℝ) by norm_cast,
      show (((ZMod.unitsMap hcp w : (ZMod c)ˣ) : ZMod c).val : ℝ) =
        ((((ZMod.unitsMap hcp w : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℝ) by norm_cast,
      abs_sin_pi_div_congr hc hmod_w]
  rw [hlhs_eq, hrhs_eq, sum_comp_surjective_hom_real hφ (fun v ↦ g (χ v)),
    sum_comp_surjective_hom_real hφ g, Equiv.sum_comp χ g]

/-! ### 2. Uniform Farey-Tail Chord Integral Bound -/

private noncomputable def expPoly3 (y : ℝ) : ℝ := 1 + y + y ^ 2 / 2 + 2 * y ^ 3 / 9

private lemma exp_le_expPoly3 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ expPoly3 y := by
  have hy_abs : |y| ≤ 1 := by rwa [abs_of_nonneg hy0]
  have h := (abs_sub_le_iff.mp (Real.exp_bound hy_abs (n := 3) (by decide))).1
  have hsum : (∑ m ∈ Finset.range 3, y ^ m / (Nat.factorial m : ℝ)) = 1 + y + y ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  have herr : |y| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℝ))) = 2 * y ^ 3 / 9 := by
    rw [abs_of_nonneg hy0]; norm_num [Nat.factorial]; ring
  rw [expPoly3]; linarith

private lemma exp_pos_le_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.exp x ≤ (expPoly3 (x / 2)) ^ 2 := by
  have h := exp_le_expPoly3 (by linarith : 0 ≤ x / 2) (by linarith : x / 2 ≤ 1)
  have hexp : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp]; exact pow_le_pow_left₀ (Real.exp_pos _).le h 2

private lemma exp_neg_le_inv_add_one {x : ℝ} (hx0 : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

private lemma rpow_one_fourth_le_of_pow_four {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ≤ B ^ 4) : A ^ (1 / 4 : ℝ) ≤ B := by
  have hpow : (A ^ (1 / 4 : ℝ)) ^ 4 = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
  refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg hA _) hB (by decide : 4 ≠ 0)).mp ?_
  rwa [hpow]

private lemma rpow_five_halves_le_of_sq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ^ 5 ≤ B ^ 2) : A ^ (5 / 2 : ℝ) ≤ B := by
  have hpow : (A ^ (5 / 2 : ℝ)) ^ 2 = A ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA, ← Real.rpow_natCast]; norm_num
  refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg hA _) hB (by decide : 2 ≠ 0)).mp ?_
  rwa [hpow]

private lemma rpow_sub_two_div_four_mul_exp_le {u c_exp : ℝ} (hu : 0 < u) {k : ℕ}
    (hk2 : 2 ≤ k) (hk12 : k ≤ 12) :
    u ^ (((k : ℝ) - 2) / 4) * Real.exp ((k : ℝ) * c_exp) ≤
      max (Real.exp (2 * c_exp)) (u ^ (5 / 2 : ℝ) * Real.exp (12 * c_exp)) := by
  let b : ℝ := u ^ (1 / 4 : ℝ) * Real.exp c_exp
  have hb_pos : 0 < b := mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)
  have hdecomp : u ^ (((k : ℝ) - 2) / 4) * Real.exp ((k : ℝ) * c_exp) =
      u ^ (-(1 / 2 : ℝ)) * b ^ k := by
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) k, ← Real.rpow_mul hu.le,
      ← mul_assoc, ← Real.rpow_add hu, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hdecomp]
  rcases le_or_gt b 1 with hb | hb
  · have hbk : b ^ k ≤ b ^ 2 := pow_le_pow_of_le_one hb_pos.le hb hk2
    have heq : u ^ (-(1 / 2 : ℝ)) * b ^ 2 = Real.exp (2 * c_exp) := by
      dsimp only [b]
      rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hu.le,
        ← mul_assoc, ← Real.rpow_add hu,
        show -(1 / 2 : ℝ) + (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 0 by norm_num,
        Real.rpow_zero, one_mul, ← Real.exp_nat_mul]
      congr 1
    exact (mul_le_mul_of_nonneg_left hbk (Real.rpow_nonneg hu.le _)).trans (heq ▸ le_max_left _ _)
  · have hbk : b ^ k ≤ b ^ 12 := pow_le_pow_right₀ hb.le hk12
    have heq : u ^ (-(1 / 2 : ℝ)) * b ^ 12 = u ^ (5 / 2 : ℝ) * Real.exp (12 * c_exp) := by
      dsimp only [b]
      rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 12, ← Real.rpow_mul hu.le,
        ← mul_assoc, ← Real.rpow_add hu, ← Real.exp_nat_mul]
      congr 2; norm_num
    exact (mul_le_mul_of_nonneg_left hbk (Real.rpow_nonneg hu.le _)).trans
      (heq ▸ le_max_right _ _)

private noncomputable def tailPair (k p n pL pR : ℕ) (t : ℝ) : ℂ :=
  (∫ Φ in (-(1 / ((p : ℝ) * (Nat.sqrt n : ℝ))))..(-(1 / ((p : ℝ) * ((pL : ℝ) + (p : ℝ))))),
      chordMainIntegrand k p n t Φ) +
    (∫ Φ in (1 / ((p : ℝ) * ((pR : ℝ) + (p : ℝ))))..(1 / ((p : ℝ) * (Nat.sqrt n : ℝ))),
      chordMainIntegrand k p n t Φ)

private noncomputable def tailBoundRHS (k n p : ℕ) (t : ℝ) : ℝ :=
  4 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
    (n : ℝ) ^ (-(k : ℝ) / 4) / (p : ℝ)

private lemma norm_chordMainIntegrand_pointwise_le {k p n : ℕ} (hk1 : 1 ≤ k) (_hk12 : k ≤ 12)
    (hn : 1 ≤ n) (hp1 : 1 ≤ p) {t M U : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ) / 24)
    (hM_pos : 0 < M) (hU_pos : 0 < U)
    {Φ : ℝ} (hΦ_lo : 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + (p : ℝ))) ≤ |Φ|)
    (hΦ_hi : |Φ| ≤ 1 / ((p : ℝ) * (Nat.sqrt n : ℝ)))
    (hM_le : M ≤ (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / ((Nat.sqrt n : ℝ) + (p : ℝ)) ^ 2)
    (hU_ge : (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (Nat.sqrt n : ℝ) ^ 2 ≤ U) :
    ‖chordMainIntegrand k p n t Φ‖ ≤
      (if k = 1 then (2 / M) ^ (1 / 4 : ℝ) else (U / 2) ^ (((k : ℝ) - 2) / 4)) *
        (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
        Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        Real.exp ((k : ℝ) * (Real.pi / 12 * max (1 / M - 1) 0 - Real.pi / (12 * (n : ℝ)))) := by
  set N : ℕ := Nat.sqrt n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have : 1 ≤ N := Nat.sqrt_pos.mpr hn; positivity
  set z : ℂ := chordZ p n Φ
  set S : ℝ := (n : ℝ) * (((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2)
  have hz_ne : z ≠ 0 := chordZ_ne_zero hp1 hn Φ
  have hS_pos : 0 < S := by
    dsimp only [S]; have : 0 < ((p : ℝ) / (n : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg ((p : ℝ) * Φ)]
  have hS_eq : S = (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) * ((p : ℝ) * Φ) ^ 2 := by
    dsimp only [S]; field_simp [hn_pos.ne']
  have hpΦ_lo : 1 / ((N : ℝ) + (p : ℝ)) ≤ |(p : ℝ) * Φ| := by
    rw [abs_mul, abs_of_pos hp_pos]
    exact (mul_le_mul_of_nonneg_left hΦ_lo hp_pos.le).trans_eq' (by field_simp [hp_pos.ne'])
  have hpΦ_hi : |(p : ℝ) * Φ| ≤ 1 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hp_pos]
    exact (mul_le_mul_of_nonneg_left hΦ_hi hp_pos.le).trans_eq (by field_simp [hp_pos.ne'])
  have hS_lo : M ≤ S := by
    have hsq : 1 / ((N : ℝ) + (p : ℝ)) ^ 2 ≤ ((p : ℝ) * Φ) ^ 2 := by
      rw [← sq_abs ((p : ℝ) * Φ), ← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hpΦ_lo 2
    have hmul := mul_le_mul_of_nonneg_left hsq hn_pos.le
    rw [show (n : ℝ) * (1 / ((N : ℝ) + (p : ℝ)) ^ 2) =
      (n : ℝ) / ((N : ℝ) + (p : ℝ)) ^ 2 by ring] at hmul
    rw [hS_eq]; linarith
  have hS_hi : S ≤ U := by
    have hsq : ((p : ℝ) * Φ) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
      rw [← sq_abs ((p : ℝ) * Φ), ← one_div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hpΦ_hi 2
    have hmul := mul_le_mul_of_nonneg_left hsq hn_pos.le
    rw [show (n : ℝ) * (1 / (N : ℝ) ^ 2) = (n : ℝ) / (N : ℝ) ^ 2 by ring] at hmul
    rw [hS_eq]; linarith
  have hpow_norm : ‖z ^ ((k : ℂ) / 2 - 1)‖ =
      (S / 2) ^ (((k : ℝ) - 2) / 4) * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) *
        (n : ℝ) ^ ((2 - (k : ℝ)) / 4) := by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hznorm_sq : ‖z‖ ^ 2 = S / (n : ℝ) := by
      dsimp only [z, S]; rw [norm_chordZ_eq, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne']
    have hcp : ‖z ^ ((((k : ℝ) - 2) / 2 : ℝ) : ℂ)‖ = ‖z‖ ^ (((k : ℝ) - 2) / 2) := by
      rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp, Real.rpow_def_of_pos hz_pos]
      congr 1; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.log_re]
    rw [show ((k : ℂ) / 2 - 1) = ((((k : ℝ) - 2) / 2 : ℝ) : ℂ) by push_cast; ring, hcp,
      show ((k : ℝ) - 2) / 2 = 2 * (((k : ℝ) - 2) / 4) by ring, Real.rpow_mul hz_pos.le,
      Real.rpow_two, hznorm_sq, show S / (n : ℝ) = (S / 2) * 2 * (n : ℝ)⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one (n : ℝ),
      ← Real.rpow_mul hn_pos.le, show (-1 : ℝ) * (((k : ℝ) - 2) / 4) = (2 - (k : ℝ)) / 4 by ring]
  have hpow_le : (S / 2) ^ (((k : ℝ) - 2) / 4) ≤
      (if k = 1 then (2 / M) ^ (1 / 4 : ℝ) else (U / 2) ^ (((k : ℝ) - 2) / 4)) := by
    by_cases hk_eq : k = 1
    · subst hk_eq
      rw [ite_eq_left rfl, show (((1 : ℕ) : ℝ) - 2) / 4 = -(1 / 4 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_eq_one_div, one_div_div]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left zero_le_two hM_pos hS_lo)
        (by norm_num)
    · rw [ite_eq_right hk_eq]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hexp_re :
      (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24) + (t : ℂ) / z)).re =
        2 * Real.pi + 2 * Real.pi * t +
          2 * Real.pi * (t * (1 / S - 1) - (k : ℝ) / (24 * (n : ℝ))) := by
    have h1 : (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24))).re =
        2 * Real.pi * (1 - (k : ℝ) / (24 * (n : ℝ))) := by
      rw [show (2 * Real.pi / (p : ℂ)) = (((2 * Real.pi / (p : ℝ) : ℝ)) : ℂ) by push_cast; rfl,
        show ((n : ℂ) - (k : ℂ) / 24) = ((((n : ℝ) - (k : ℝ) / 24 : ℝ)) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, mul_comm z, Complex.re_ofReal_mul]
      dsimp only [z]; rw [chordZ_re]; field_simp [hp_pos.ne', hn_pos.ne']
    have h2 : (2 * Real.pi / (p : ℂ) * ((t : ℂ) / z)).re = 2 * Real.pi * t * (1 / S) := by
      rw [mul_div_assoc', show (2 * Real.pi / (p : ℂ) * (t : ℂ)) =
          (((2 * Real.pi * t / (p : ℝ) : ℝ)) : ℂ) by push_cast; ring,
        div_eq_mul_inv, ← one_div, Complex.re_ofReal_mul]
      dsimp only [z]; rw [re_inv_chordZ_eq]
      have : ((p : ℝ) / (n : ℝ)) / (((p : ℝ) / (n : ℝ)) ^ 2 + ((p : ℝ) * Φ) ^ 2) =
          (p : ℝ) / S := by dsimp only [S]; field_simp [hn_pos.ne']
      rw [this]; field_simp [hp_pos.ne', hS_pos.ne']
    rw [mul_add, Complex.add_re, h1, h2]; ring
  have hexp_le :
      ‖Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24) + (t : ℂ) / z))‖ ≤
        Real.exp (2 * Real.pi + 2 * Real.pi * t) *
          Real.exp ((k : ℝ) * (Real.pi / 12 * max (1 / M - 1) 0 - Real.pi / (12 * (n : ℝ)))) := by
    rw [Complex.norm_exp, hexp_re, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1S : 1 / S - 1 ≤ max (1 / M - 1) 0 :=
      (by linarith [one_div_le_one_div_of_le hM_pos hS_lo] : 1 / S - 1 ≤ 1 / M - 1).trans
        (le_max_left _ _)
    have ht_step : t * (1 / S - 1) ≤ (k : ℝ) / 24 * max (1 / M - 1) 0 :=
      (mul_le_mul_of_nonneg_left h1S ht0).trans (mul_le_mul_of_nonneg_right htk (le_max_right _ _))
    have hpi_mul := mul_le_mul_of_nonneg_left ht_step (by positivity : 0 ≤ 2 * Real.pi)
    linarith [show 2 * Real.pi * (t * (1 / S - 1) - (k : ℝ) / (24 * (n : ℝ))) =
        2 * Real.pi * (t * (1 / S - 1)) - (k : ℝ) * (Real.pi / (12 * (n : ℝ))) by ring,
      show 2 * Real.pi * ((k : ℝ) / 24 * max (1 / M - 1) 0) -
          (k : ℝ) * (Real.pi / (12 * (n : ℝ))) =
        (k : ℝ) * (Real.pi / 12 * max (1 / M - 1) 0 - Real.pi / (12 * (n : ℝ))) by ring]
  rw [chordMainIntegrand_def, norm_mul, hpow_norm]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le
    (by positivity)) (by positivity)) hexp_le (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma tail_bound_of_params {k p n pL pR : ℕ}
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (_hpN : p ≤ Nat.sqrt n)
    (hpL : pL ≤ Nat.sqrt n) (hpR : pR ≤ Nat.sqrt n)
    (hNL : Nat.sqrt n < pL + p) (hNR : Nat.sqrt n < pR + p)
    {t L_hi M_lo U_hi c_exp : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ) / 24)
    (hL_nn : 0 ≤ L_hi) (hM_pos : 0 < M_lo) (hU_pos : 0 < U_hi)
    (hL_ge : Real.sqrt (n : ℝ) * (p : ℝ) /
        (2 * (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) + (p : ℝ))) ≤ L_hi)
    (hM_le : M_lo ≤ (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / ((Nat.sqrt n : ℝ) + (p : ℝ)) ^ 2)
    (hU_ge : (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (Nat.sqrt n : ℝ) ^ 2 ≤ U_hi)
    (hc_exp : Real.pi / 12 * max (1 / M_lo - 1) 0 - Real.pi / (12 * (n : ℝ)) ≤ c_exp)
    (h1 : k = 1 → L_hi * (2 / M_lo) ^ (1 / 4 : ℝ) * Real.exp c_exp ≤ 1)
    (h2 : 2 ≤ k → L_hi * max (Real.exp (2 * c_exp))
        ((U_hi / 2) ^ (5 / 2 : ℝ) * Real.exp (12 * c_exp)) ≤ 1) :
    ‖tailPair k p n pL pR t‖ ≤ tailBoundRHS k n p t := by
  set N : ℕ := Nat.sqrt n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have : 1 ≤ N := Nat.sqrt_pos.mpr hn; positivity
  let F : ℝ :=
    if k = 1 then (2 / M_lo) ^ (1 / 4 : ℝ) else (U_hi / 2) ^ (((k : ℝ) - 2) / 4)
  let B : ℝ := F * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
      Real.exp (2 * Real.pi + 2 * Real.pi * t) * Real.exp ((k : ℝ) * c_exp)
  have hF_nn : 0 ≤ F := by dsimp [F]; split_ifs <;> positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hpt : ∀ Φ : ℝ, 1 / ((p : ℝ) * ((N : ℝ) + (p : ℝ))) ≤ |Φ| →
      |Φ| ≤ 1 / ((p : ℝ) * (N : ℝ)) → ‖chordMainIntegrand k p n t Φ‖ ≤ B := fun Φ hlo hhi ↦ by
    refine (norm_chordMainIntegrand_pointwise_le hk1 hk12 hn hp1 ht0 htk hM_pos hU_pos
      hlo hhi hM_le hU_ge).trans ?_
    dsimp only [B, F]; gcongr
  have hint_bd : ∀ {a b : ℝ}, a ≤ b →
      (∀ Φ ∈ Set.Ioc a b, 1 / ((p : ℝ) * ((N : ℝ) + (p : ℝ))) ≤ |Φ| ∧
        |Φ| ≤ 1 / ((p : ℝ) * (N : ℝ))) →
      ‖∫ Φ in a..b, chordMainIntegrand k p n t Φ‖ ≤ B * |b - a| := fun hab hmem ↦
    intervalIntegral.norm_integral_le_of_norm_le_const fun Φ hΦ ↦ by
      rw [Set.uIoc_of_le hab] at hΦ; exact hpt Φ (hmem Φ hΦ).1 (hmem Φ hΦ).2
  have hL_le : -(1 / ((p : ℝ) * (N : ℝ))) ≤ -(1 / ((p : ℝ) * ((pL : ℝ) + (p : ℝ)))) :=
    neg_le_neg (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hNL.le) hp_pos.le))
  have hR_le : 1 / ((p : ℝ) * ((pR : ℝ) + (p : ℝ))) ≤ 1 / ((p : ℝ) * (N : ℝ)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hNR.le) hp_pos.le)
  have hintL := hint_bd hL_le fun Φ hΦ ↦ by
    have hneg : Φ ≤ -(1 / ((p : ℝ) * ((N : ℝ) + (p : ℝ)))) :=
      hΦ.2.trans (neg_le_neg (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hpL p) hp_pos.le)))
    have hΦ_neg : Φ < 0 := lt_of_le_of_lt hneg (neg_lt_zero.mpr (one_div_pos.mpr (by positivity)))
    rw [abs_of_neg hΦ_neg]; exact ⟨by linarith, by linarith [hΦ.1]⟩
  have hintR := hint_bd hR_le fun Φ hΦ ↦ by
    have hpos : 1 / ((p : ℝ) * ((N : ℝ) + (p : ℝ))) ≤ Φ :=
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.add_le_add_right hpR p) hp_pos.le)).trans hΦ.1.le
    have hΦ_pos : 0 < Φ := lt_of_lt_of_le (one_div_pos.mpr (by positivity)) hpos
    rw [abs_of_pos hΦ_pos]; exact ⟨hpos, hΦ.2⟩
  have hlen_sub : ∀ {q : ℕ}, q ≤ N →
      1 / ((p : ℝ) * (N : ℝ)) - 1 / ((p : ℝ) * ((q : ℝ) + (p : ℝ))) ≤
        1 / ((N : ℝ) * ((N : ℝ) + (p : ℝ))) := fun {q} hq ↦ by
    have hsub : 1 / ((p : ℝ) * ((N : ℝ) + (p : ℝ))) ≤ 1 / ((p : ℝ) * ((q : ℝ) + (p : ℝ))) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hq p) hp_pos.le)
    have hden : 1 / ((p : ℝ) * (N : ℝ)) - 1 / ((p : ℝ) * ((N : ℝ) + (p : ℝ))) =
        1 / ((N : ℝ) * ((N : ℝ) + (p : ℝ))) := by field_simp [hp_pos.ne', hN_pos.ne']; ring
    linarith
  have hlenL : |-(1 / ((p : ℝ) * ((pL : ℝ) + (p : ℝ)))) - -(1 / ((p : ℝ) * (N : ℝ)))| ≤
      1 / ((N : ℝ) * ((N : ℝ) + (p : ℝ))) := by
    rw [abs_of_nonneg (by linarith)]; simpa [sub_neg_eq_add, add_comm] using hlen_sub hpL
  have hlenR : |1 / ((p : ℝ) * (N : ℝ)) - 1 / ((p : ℝ) * ((pR : ℝ) + (p : ℝ)))| ≤
      1 / ((N : ℝ) * ((N : ℝ) + (p : ℝ))) := by
    rw [abs_of_nonneg (by linarith)]; exact hlen_sub hpR
  have hnorm_total : ‖tailPair k p n pL pR t‖ ≤ B * (2 / ((N : ℝ) * ((N : ℝ) + (p : ℝ)))) := by
    rw [tailPair]
    refine (norm_add_le _ _).trans ((add_le_add hintL hintR).trans ?_)
    have h1 := mul_le_mul_of_nonneg_left hlenL hB_nn
    have h2 := mul_le_mul_of_nonneg_left hlenR hB_nn
    linarith [show B * (2 / ((N : ℝ) * ((N : ℝ) + (p : ℝ)))) =
        B * (1 / ((N : ℝ) * ((N : ℝ) + (p : ℝ)))) +
          B * (1 / ((N : ℝ) * ((N : ℝ) + (p : ℝ)))) by ring]
  have hratio_le : F * Real.exp ((k : ℝ) * c_exp) *
      (Real.sqrt (n : ℝ) * (p : ℝ) / (2 * (N : ℝ) * ((N : ℝ) + (p : ℝ)))) ≤ 1 := by
    have hprod_le : F * Real.exp ((k : ℝ) * c_exp) *
          (Real.sqrt (n : ℝ) * (p : ℝ) / (2 * (N : ℝ) * ((N : ℝ) + (p : ℝ)))) ≤
        L_hi * (F * Real.exp ((k : ℝ) * c_exp)) :=
      (mul_le_mul_of_nonneg_left hL_ge (by positivity)).trans_eq (by ring)
    refine hprod_le.trans ?_
    by_cases hk_eq : k = 1
    · simp only [F, hk_eq, ↓reduceIte, Nat.cast_one, one_mul]; rw [← mul_assoc]; exact h1 hk_eq
    · have hk2 : 2 ≤ k := by omega
      simp only [F, hk_eq, ↓reduceIte]
      have hbd := rpow_sub_two_div_four_mul_exp_le (by positivity : 0 < U_hi / 2)
        (c_exp := c_exp) hk2 hk12
      exact (mul_le_mul_of_nonneg_left hbd hL_nn).trans (h2 hk2)
  have hsqrt_split : (n : ℝ) ^ ((2 - (k : ℝ)) / 4) =
      Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(k : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; ring
  have hB_rew : B * (2 / ((N : ℝ) * ((N : ℝ) + (p : ℝ)))) =
      (F * Real.exp ((k : ℝ) * c_exp) *
        (Real.sqrt (n : ℝ) * (p : ℝ) / (2 * (N : ℝ) * ((N : ℝ) + (p : ℝ))))) *
        tailBoundRHS k n p t := by
    dsimp only [B, tailBoundRHS]; rw [hsqrt_split]; field_simp [hp_pos.ne', hN_pos.ne']; ring
  exact hnorm_total.trans (hB_rew ▸ mul_le_of_le_one_left
    (by dsimp [tailBoundRHS]; positivity) hratio_le)

private lemma amgm_tail_lower {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    2 * x / (1 + x) ≤ x ^ 2 / α + α / (1 + x) ^ 2 := by
  have hx1 : 0 < 1 + x := by linarith
  have hsq : 0 ≤ (x * (1 + x) - α) ^ 2 := sq_nonneg _
  rw [div_add_div _ _ hα.ne' (pow_ne_zero 2 hx1.ne'), div_le_div_iff₀ hx1 (by positivity)]
  nlinarith

private lemma sos_tail_lower_half {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hα : 1 ≤ α) :
    2 / 3 ≤ x ^ 2 / α + α / (1 + x) ^ 2 := by
  have hx1_pos : 0 < 1 + x := by linarith
  have hα_pos : 0 < α := by linarith
  have hprod : x * (1 + x) ≤ 1 := by nlinarith
  have hprod_sq : x ^ 2 * (1 + x) ^ 2 ≤ α := by
    have : 0 ≤ x * (1 + x) := by positivity
    nlinarith
  have hmono : x ^ 2 + 1 / (1 + x) ^ 2 ≤ x ^ 2 / α + α / (1 + x) ^ 2 := by
    have hdiff : (x ^ 2 / α + α / (1 + x) ^ 2) - (x ^ 2 + 1 / (1 + x) ^ 2) =
        (α - 1) * (α - x ^ 2 * (1 + x) ^ 2) / (α * (1 + x) ^ 2) := by
      field_simp [hα_pos.ne', hx1_pos.ne']; ring
    have hnn : 0 ≤ (α - 1) * (α - x ^ 2 * (1 + x) ^ 2) / (α * (1 + x) ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have hsos : 2 / 3 ≤ x ^ 2 + 1 / (1 + x) ^ 2 := by
    have hdiff : x ^ 2 + 1 / (1 + x) ^ 2 - 2 / 3 =
        (3 * (x ^ 2 + x - 1 / 2) ^ 2 + (x - 1 / 2) ^ 2) / (3 * (1 + x) ^ 2) := by
      field_simp [hx1_pos.ne']; ring
    have hnn : 0 ≤ (3 * (x ^ 2 + x - 1 / 2) ^ 2 + (x - 1 / 2) ^ 2) / (3 * (1 + x) ^ 2) := by
      positivity
    linarith
  linarith

private lemma upper_quad_mono {x x_hi α α_hi : ℝ} (hx0 : 0 ≤ x) (hxx : x ≤ x_hi)
    (hx1 : x_hi ≤ 1) (hα1 : 1 ≤ α) (hαα : α ≤ α_hi) :
    x ^ 2 / α + α ≤ x_hi ^ 2 / α_hi + α_hi := by
  have hα_pos : 0 < α := by linarith
  have hα_hi_pos : 0 < α_hi := by linarith
  have hdiff : (x_hi ^ 2 / α_hi + α_hi) - (x ^ 2 / α + α) =
      (x_hi - x) * (x_hi + x) / α +
        (α_hi - α) * (α * α_hi - x_hi ^ 2) / (α * α_hi) := by
    field_simp [hα_pos.ne', hα_hi_pos.ne']; ring
  have h1 : 0 ≤ (x_hi - x) * (x_hi + x) / α :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hα_pos.le
  have hx_sq : x_hi ^ 2 ≤ 1 := by nlinarith
  have hα_prod : 1 ≤ α * α_hi := by nlinarith
  have h2 : 0 ≤ (α_hi - α) * (α * α_hi - x_hi ^ 2) / (α * α_hi) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

private lemma tail_bound_of_nonneg_rat {k p n pL pR : ℕ}
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n)
    (hpL : pL ≤ Nat.sqrt n) (hpR : pR ≤ Nat.sqrt n)
    (hNL : Nat.sqrt n < pL + p) (hNR : Nat.sqrt n < pR + p)
    {t L_hi M_lo U_hi c_hi : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ) / 24)
    (hL_pos : 0 < L_hi) (hM_pos : 0 < M_lo) (hU_pos : 0 < U_hi)
    (hc0 : 0 ≤ c_hi) (hc12 : 12 * c_hi ≤ 2)
    (hL_ge : Real.sqrt (n : ℝ) * (p : ℝ) /
        (2 * (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) + (p : ℝ))) ≤ L_hi)
    (hM_le : M_lo ≤ (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / ((Nat.sqrt n : ℝ) + (p : ℝ)) ^ 2)
    (hU_ge : (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (Nat.sqrt n : ℝ) ^ 2 ≤ U_hi)
    (hc_ge : (3.1416 : ℝ) / 12 * max (1 / M_lo - 1) 0 ≤ c_hi)
    (hv1 : L_hi ^ 4 * (expPoly3 c_hi) ^ 4 * (2 / M_lo) ≤ 1)
    (hv2 : L_hi * expPoly3 (2 * c_hi) ≤ 1)
    (hv12 : L_hi ^ 2 * (U_hi / 2) ^ 5 * ((expPoly3 (6 * c_hi)) ^ 2) ^ 2 ≤ 1) :
    ‖tailPair k p n pL pR t‖ ≤ tailBoundRHS k n p t := by
  refine tail_bound_of_params hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk hL_pos.le hM_pos
    hU_pos hL_ge hM_le hU_ge (c_exp := c_hi) ?_ ?_ ?_
  · have hpi := Real.pi_lt_d4
    have hmx : 0 ≤ max (1 / M_lo - 1) 0 := le_max_right _ _
    have hnn : 0 ≤ Real.pi / (12 * (n : ℝ)) := by positivity
    nlinarith only [hpi, hmx, hnn, hc_ge]
  · intro _
    let E1 : ℝ := expPoly3 c_hi
    have hE1_pos : 0 < E1 := by dsimp [E1]; rw [expPoly3]; positivity
    have hexp1 : Real.exp c_hi ≤ E1 := exp_le_expPoly3 hc0 (by linarith only [hc12])
    have hpow4 : 2 / M_lo ≤ (1 / (L_hi * E1)) ^ 4 := by
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      calc (2 / M_lo) * (L_hi * E1) ^ 4 = L_hi ^ 4 * E1 ^ 4 * (2 / M_lo) := by ring
        _ ≤ 1 := hv1
    have hrpow := rpow_one_fourth_le_of_pow_four (by positivity) (by positivity) hpow4
    calc L_hi * (2 / M_lo) ^ (1 / 4 : ℝ) * Real.exp c_hi
        ≤ L_hi * (1 / (L_hi * E1)) * E1 := by gcongr
      _ = 1 := by field_simp [hL_pos.ne', hE1_pos.ne']
  · intro _
    rw [mul_max_of_nonneg _ _ hL_pos.le]
    refine max_le ?_ ?_
    · have hexp2 : Real.exp (2 * c_hi) ≤ expPoly3 (2 * c_hi) :=
        exp_le_expPoly3 (by linarith only [hc0]) (by linarith only [hc12])
      exact (mul_le_mul_of_nonneg_left hexp2 hL_pos.le).trans hv2
    · let E12 : ℝ := (expPoly3 (6 * c_hi)) ^ 2
      have hE12_pos : 0 < E12 := by dsimp [E12]; rw [expPoly3]; positivity
      have hexp12 : Real.exp (12 * c_hi) ≤ E12 := by
        simpa [show (12 * c_hi) / 2 = 6 * c_hi by ring] using
          exp_pos_le_div_two (by linarith only [hc0]) hc12
      have hpow2 : (U_hi / 2) ^ 5 ≤ (1 / (L_hi * E12)) ^ 2 := by
        rw [show (1 / (L_hi * E12)) ^ 2 = 1 / (L_hi * E12) ^ 2 by ring, le_div_iff₀ (by positivity)]
        calc (U_hi / 2) ^ 5 * (L_hi * E12) ^ 2 = L_hi ^ 2 * (U_hi / 2) ^ 5 * E12 ^ 2 := by ring
          _ ≤ 1 := hv12
      have hrpow := rpow_five_halves_le_of_sq (by positivity) (by positivity) hpow2
      calc L_hi * ((U_hi / 2) ^ (5 / 2 : ℝ) * Real.exp (12 * c_hi))
          ≤ L_hi * ((1 / (L_hi * E12)) * E12) := by gcongr
        _ = 1 := by field_simp [hL_pos.ne', hE12_pos.ne']

private lemma tail_bound_N_ge_four_interval {k p n pL pR : ℕ}
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n)
    (hpL : pL ≤ Nat.sqrt n) (hpR : pR ≤ Nat.sqrt n)
    (hNL : Nat.sqrt n < pL + p) (hNR : Nat.sqrt n < pR + p) (hN4 : 4 ≤ Nat.sqrt n)
    {t x_lo x_hi c_hi : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ) / 24)
    (hx_nn : 0 ≤ x_lo) (hx_ge : x_lo ≤ (p : ℝ) / (Nat.sqrt n : ℝ))
    (hx_le : (p : ℝ) / (Nat.sqrt n : ℝ) ≤ x_hi) (hx_hi_pos : 0 < x_hi) (hx_hi_one : x_hi ≤ 1)
    (hhalf : x_lo = 0 → x_hi ≤ 1 / 2) (hc0 : 0 ≤ c_hi) (hc12 : 12 * c_hi ≤ 2)
    (hc_ge : (3.1416 : ℝ) / 12 *
        max (1 / (if x_lo = 0 then (2 / 3 : ℝ) else 2 * x_lo / (1 + x_lo)) - 1) 0 ≤ c_hi)
    (hv1 : (5 * x_hi / (8 * (1 + x_hi))) ^ 4 * (expPoly3 c_hi) ^ 4 *
        (2 / (if x_lo = 0 then (2 / 3 : ℝ) else 2 * x_lo / (1 + x_lo))) ≤ 1)
    (hv2 : (5 * x_hi / (8 * (1 + x_hi))) * expPoly3 (2 * c_hi) ≤ 1)
    (hv12 : (5 * x_hi / (8 * (1 + x_hi))) ^ 2 * ((16 / 25 * x_hi ^ 2 + 25 / 16) / 2) ^ 5 *
        ((expPoly3 (6 * c_hi)) ^ 2) ^ 2 ≤ 1) :
    ‖tailPair k p n pL pR t‖ ≤ tailBoundRHS k n p t := by
  set N : ℕ := Nat.sqrt n
  set x : ℝ := (p : ℝ) / (N : ℝ)
  set α : ℝ := (n : ℝ) / (N : ℝ) ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have : 4 ≤ N := hN4; positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hx_pos : 0 < x := div_pos hp_pos hN_pos
  have hα_ge : 1 ≤ α := by
    dsimp only [α]; rw [one_le_div (by positivity)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : N ^ 2 ≤ n)
  have hα_le : α ≤ 25 / 16 := by
    dsimp only [α]; rw [div_le_iff₀ (by positivity)]
    have hn_lt : n < (N + 1) ^ 2 := by simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt n
    have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hnR : (n : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hn_lt.le
    nlinarith only [hnR, hN4R]
  have hsqrt_α : Real.sqrt α ≤ 5 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hα_le]⟩
  have hL_ge : Real.sqrt (n : ℝ) * (p : ℝ) / (2 * (N : ℝ) * ((N : ℝ) + (p : ℝ))) ≤
      5 * x_hi / (8 * (1 + x_hi)) := by
    have hrew : Real.sqrt (n : ℝ) * (p : ℝ) / (2 * (N : ℝ) * ((N : ℝ) + (p : ℝ))) =
        Real.sqrt α * (x / (2 * (1 + x))) := by
      have hsq : Real.sqrt (n : ℝ) = Real.sqrt α * (N : ℝ) := by
        have : (n : ℝ) = α * (N : ℝ) ^ 2 := by dsimp only [α]; field_simp [hN_pos.ne']
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hN_pos.le]
      rw [hsq]; dsimp only [x]; field_simp [hN_pos.ne']
    have hx_mono : x / (2 * (1 + x)) ≤ x_hi / (2 * (1 + x_hi)) := by
      rw [div_le_div_iff₀ (by linarith only [hx_pos]) (by linarith only [hx_hi_pos])]
      linarith only [hx_le]
    rw [hrew]
    calc Real.sqrt α * (x / (2 * (1 + x)))
        ≤ (5 / 4) * (x_hi / (2 * (1 + x_hi))) :=
          mul_le_mul hsqrt_α hx_mono (by positivity) (by positivity)
      _ = 5 * x_hi / (8 * (1 + x_hi)) := by
          field_simp [show 1 + x_hi ≠ 0 by linarith only [hx_hi_pos]]; ring
  have hM_le : (if x_lo = 0 then (2 / 3 : ℝ) else 2 * x_lo / (1 + x_lo)) ≤
      (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / ((N : ℝ) + (p : ℝ)) ^ 2 := by
    have hrew : (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / ((N : ℝ) + (p : ℝ)) ^ 2 =
        x ^ 2 / α + α / (1 + x) ^ 2 := by dsimp only [x, α]; field_simp [hN_pos.ne', hn_pos.ne']
    rw [hrew]
    by_cases hx0 : x_lo = 0
    · simp only [hx0, ↓reduceIte]
      exact sos_tail_lower_half hx_pos.le (hx_le.trans (hhalf hx0)) hα_ge
    · simp only [hx0, ↓reduceIte]
      have hxlo_pos : 0 < x_lo := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      have hmono : 2 * x_lo / (1 + x_lo) ≤ 2 * x / (1 + x) := by
        rw [div_le_div_iff₀ (by linarith only [hxlo_pos]) (by linarith only [hx_pos])]
        linarith only [hx_ge]
      exact hmono.trans (amgm_tail_lower hx_pos (by positivity))
  have hU_ge : (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (N : ℝ) ^ 2 ≤
      16 / 25 * x_hi ^ 2 + 25 / 16 := by
    have hrew : (p : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (N : ℝ) ^ 2 = x ^ 2 / α + α := by
      dsimp only [x, α]; field_simp [hN_pos.ne', hn_pos.ne']
    rw [hrew]
    calc x ^ 2 / α + α ≤ x_hi ^ 2 / (25 / 16) + 25 / 16 :=
          upper_quad_mono hx_pos.le hx_le hx_hi_one hα_ge hα_le
      _ = 16 / 25 * x_hi ^ 2 + 25 / 16 := by ring
  have hM_pos : 0 < (if x_lo = 0 then (2 / 3 : ℝ) else 2 * x_lo / (1 + x_lo)) := by
    by_cases hx0 : x_lo = 0
    · simp only [hx0, ↓reduceIte]; norm_num
    · simp only [hx0, ↓reduceIte]
      have hxlo_pos : 0 < x_lo := lt_of_le_of_ne hx_nn (Ne.symm hx0); positivity
  exact tail_bound_of_nonneg_rat hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk
    (by positivity) hM_pos (by positivity) hc0 hc12 hL_ge hM_le hU_ge hc_ge hv1 hv2 hv12

private lemma tail_bound_amgm_upper {k p n pL pR N₀ p₀ n_lo n_hi : ℕ}
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n)
    (hpL : pL ≤ Nat.sqrt n) (hpR : pR ≤ Nat.sqrt n)
    (hNL : Nat.sqrt n < pL + p) (hNR : Nat.sqrt n < pR + p)
    (hN_eq : Nat.sqrt n = N₀) (hp_eq : p = p₀) (hn_lo : n_lo ≤ n) (hn_hi : n ≤ n_hi)
    (hN₀ : 0 < N₀) (hp₀ : 0 < p₀) (hpN₀ : p₀ ≤ N₀)
    {t L_hi M_lo U_hi c_hi : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ) / 24)
    (hL_pos : 0 < L_hi) (hM_pos : 0 < M_lo) (hU_pos : 0 < U_hi) (hc0 : 0 ≤ c_hi)
    (hc12 : 12 * c_hi ≤ 2)
    (hL_ge : Real.sqrt (n : ℝ) * (p₀ : ℝ) / (2 * (N₀ : ℝ) * ((N₀ : ℝ) + (p₀ : ℝ))) ≤ L_hi)
    (hM_amgm : M_lo ≤ 2 * ((p₀ : ℝ) / (N₀ : ℝ)) / (1 + (p₀ : ℝ) / (N₀ : ℝ)))
    (hU_top : ((p₀ : ℝ) / (N₀ : ℝ)) ^ 2 / ((n_hi : ℝ) / (N₀ : ℝ) ^ 2) +
        (n_hi : ℝ) / (N₀ : ℝ) ^ 2 ≤ U_hi)
    (hn_lo_ge : (N₀ : ℝ) ^ 2 ≤ (n_lo : ℝ))
    (hc_ge : (3.1416 : ℝ) / 12 * max (1 / M_lo - 1) 0 ≤ c_hi)
    (hv1 : L_hi ^ 4 * (expPoly3 c_hi) ^ 4 * (2 / M_lo) ≤ 1)
    (hv2 : L_hi * expPoly3 (2 * c_hi) ≤ 1)
    (hv12 : L_hi ^ 2 * (U_hi / 2) ^ 5 * ((expPoly3 (6 * c_hi)) ^ 2) ^ 2 ≤ 1) :
    ‖tailPair k p n pL pR t‖ ≤ tailBoundRHS k n p t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by positivity
  set x : ℝ := (p₀ : ℝ) / (N₀ : ℝ)
  set α : ℝ := (n : ℝ) / (N₀ : ℝ) ^ 2
  have hx_pos : 0 < x := div_pos hp₀_pos hN_pos
  have hx_one : x ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hpN₀)
  have hα_ge : 1 ≤ α := by
    dsimp only [α]; rw [one_le_div (by positivity)]
    have : (n_lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
    linarith only [hn_lo_ge, this]
  have hα_le : α ≤ (n_hi : ℝ) / (N₀ : ℝ) ^ 2 := by
    dsimp only [α]; exact div_le_div_of_nonneg_right (by exact_mod_cast hn_hi) (by positivity)
  refine tail_bound_of_nonneg_rat hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk
    hL_pos hM_pos hU_pos hc0 hc12 ?_ ?_ ?_ hc_ge hv1 hv2 hv12
  · rwa [hN_eq, hp_eq]
  · rw [hN_eq, hp_eq]
    have hrew : (p₀ : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / ((N₀ : ℝ) + (p₀ : ℝ)) ^ 2 =
        x ^ 2 / α + α / (1 + x) ^ 2 := by dsimp only [x, α]; field_simp [hN_pos.ne', hn_pos.ne']
    rw [hrew]; exact hM_amgm.trans (amgm_tail_lower hx_pos (by positivity))
  · rw [hN_eq, hp_eq]
    have hrew : (p₀ : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / (N₀ : ℝ) ^ 2 = x ^ 2 / α + α := by
      dsimp only [x, α]; field_simp [hN_pos.ne', hn_pos.ne']
    rw [hrew]; exact (upper_quad_mono hx_pos.le le_rfl hx_one hα_ge hα_le).trans hU_top

/-- Combined left and right Farey-tail integral estimate on `chordMainIntegrand` for
`1 ≤ k ≤ 12`, `1 ≤ n`, `1 ≤ p ≤ Nat.sqrt n`, `pL, pR ≤ Nat.sqrt n`, `Nat.sqrt n < pL + p`,
`Nat.sqrt n < pR + p`, and `0 ≤ t ≤ k / 24` (`L1058–1070`, `L1086–1120`). -/
theorem norm_chordMainIntegrand_tail_add_le {k p n pL pR : ℕ}
    (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n)
    (hpL : pL ≤ Nat.sqrt n) (hpR : pR ≤ Nat.sqrt n)
    (hNL : Nat.sqrt n < pL + p) (hNR : Nat.sqrt n < pR + p)
    {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ (k : ℝ) / 24) :
    ‖(∫ Φ in (-(1 / ((p : ℝ) * (Nat.sqrt n : ℝ))))..
          (-(1 / ((p : ℝ) * ((pL : ℝ) + (p : ℝ))))),
        chordMainIntegrand k p n t Φ) +
      (∫ Φ in (1 / ((p : ℝ) * ((pR : ℝ) + (p : ℝ))))..
          (1 / ((p : ℝ) * (Nat.sqrt n : ℝ))),
        chordMainIntegrand k p n t Φ)‖ ≤
      4 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        (n : ℝ) ^ (-(k : ℝ) / 4) / (p : ℝ) := by
  change ‖tailPair k p n pL pR t‖ ≤ tailBoundRHS k n p t
  set N : ℕ := Nat.sqrt n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN1 : 1 ≤ N := Nat.sqrt_pos.mpr hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  by_cases hN4 : 4 ≤ N
  · set x : ℝ := (p : ℝ) / (N : ℝ)
    have hx_pos : 0 < x := div_pos hp_pos hN_pos
    have hx_one : x ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hpN)
    by_cases hx1 : x ≤ 1 / 2
    · exact tail_bound_N_ge_four_interval hk1 hk12 hn hp1 hpN hpL hpR hNL hNR hN4 ht0 htk
        (x_lo := 0) (x_hi := 1 / 2) (c_hi := 1 / 7) le_rfl hx_pos.le hx1 (by norm_num)
        (by norm_num) (fun _ ↦ le_rfl) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])
    · by_cases hx2 : x ≤ 14 / 25
      · exact tail_bound_N_ge_four_interval hk1 hk12 hn hp1 hpN hpL hpR hNL hNR hN4 ht0 htk
          (x_lo := 1 / 2) (x_hi := 14 / 25) (c_hi := 1 / 7) (by norm_num) (by linarith) hx2
          (by norm_num) (by norm_num) (fun h ↦ absurd h (by norm_num)) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num [expPoly3]) (by norm_num [expPoly3])
          (by norm_num [expPoly3])
      · by_cases hx3 : x ≤ 13 / 20
        · exact tail_bound_N_ge_four_interval hk1 hk12 hn hp1 hpN hpL hpR hNL hNR hN4 ht0 htk
            (x_lo := 14 / 25) (x_hi := 13 / 20) (c_hi := 1 / 9) (by norm_num) (by linarith) hx3
            (by norm_num) (by norm_num) (fun h ↦ absurd h (by norm_num)) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [expPoly3]) (by norm_num [expPoly3])
            (by norm_num [expPoly3])
        · exact tail_bound_N_ge_four_interval hk1 hk12 hn hp1 hpN hpL hpR hNL hNR hN4 ht0 htk
            (x_lo := 13 / 20) (x_hi := 1) (c_hi := 1 / 14) (by norm_num) (by linarith) hx_one
            (by norm_num) (by norm_num) (fun h ↦ absurd h (by norm_num)) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [expPoly3]) (by norm_num [expPoly3])
            (by norm_num [expPoly3])
  · have hN_sq : N ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    have hn_lt : n < (N + 1) ^ 2 := by simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt n
    rcases (by omega : N = 1 ∨ N = 2 ∨ N = 3) with hN_val | hN_val | hN_val
    · have hp_eq : p = 1 := by omega
      subst hp_eq
      have hn_hi : n ≤ 3 := by rw [hN_val] at hn_lt; omega
      have hN_eq : Nat.sqrt n = 1 := hN_val
      dsimp only [N] at hpN hpL hpR hNL hNR
      interval_cases n
      · refine tail_bound_of_nonneg_rat hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk
          (L_hi := 1 / 4) (M_lo := 5 / 4) (U_hi := 2) (c_hi := 0) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by rw [hN_eq]; norm_num)
          (by rw [hN_eq]; norm_num) (by rw [hN_eq]; norm_num) (by norm_num)
          (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])
      · have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        refine tail_bound_of_nonneg_rat hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk
          (L_hi := 3 / 8) (M_lo := 1) (U_hi := 5 / 2) (c_hi := 0) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by rw [hN_eq]; norm_num; linarith)
          (by rw [hN_eq]; norm_num) (by rw [hN_eq]; norm_num) (by norm_num)
          (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])
      · have hsq3 : Real.sqrt 3 ≤ 7 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        refine tail_bound_of_params hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk
          (L_hi := 7 / 16) (M_lo := 13 / 12) (U_hi := 10 / 3) (c_exp := -(3.1415 : ℝ) / 36)
          (by norm_num) (by norm_num) (by norm_num) (by rw [hN_eq]; norm_num; linarith)
          (by rw [hN_eq]; norm_num) (by rw [hN_eq]; norm_num)
          (by have := Real.pi_gt_d4; norm_num; linarith) ?_ ?_
        · intro _
          have hexp := exp_neg_le_inv_add_one (x := (3.1415 : ℝ) / 36) (by norm_num)
          have hrpow := rpow_one_fourth_le_of_pow_four (A := (2 : ℝ) / (13 / 12)) (B := 16 / 7)
            (by norm_num) (by norm_num) (by norm_num)
          rw [show -(3.1415 : ℝ) / 36 = -((3.1415 : ℝ) / 36) by ring]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by norm_num)) hexp
            (by positivity) (by norm_num)).trans (by norm_num)
        · intro _
          rw [mul_max_of_nonneg _ _ (by norm_num)]
          refine max_le ?_ ?_
          · have hexp2 := exp_neg_le_inv_add_one (x := 2 * (3.1415 : ℝ) / 36) (by norm_num)
            rw [show 2 * (-(3.1415 : ℝ) / 36) = -(2 * (3.1415 : ℝ) / 36) by ring]
            exact (mul_le_mul_of_nonneg_left hexp2 (by norm_num)).trans (by norm_num)
          · have hexp12 := exp_neg_le_inv_add_one (x := 12 * (3.1415 : ℝ) / 36) (by norm_num)
            have hrpow := rpow_five_halves_le_of_sq (A := (10 / 3 : ℝ) / 2) (B := 4)
              (by norm_num) (by norm_num) (by norm_num)
            rw [show 12 * (-(3.1415 : ℝ) / 36) = -(12 * (3.1415 : ℝ) / 36) by ring]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul hrpow hexp12 (by positivity)
              (by norm_num)) (by norm_num)).trans (by norm_num)
    · have hn_lo : 4 ≤ n := by rw [hN_val] at hN_sq; omega
      have hn_hi : n ≤ 8 := by rw [hN_val] at hn_lt; omega
      have hN_eq : Nat.sqrt n = 2 := hN_val
      rcases (by rw [hN_val] at hpN; omega : p = 1 ∨ p = 2) with hp_eq | hp_eq
      · by_cases hn4 : n = 4
        · subst hn4; subst hp_eq
          have hsq4 : Real.sqrt 4 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          refine tail_bound_of_nonneg_rat hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk
            (L_hi := 1 / 6) (M_lo := 25 / 36) (U_hi := 5 / 4) (c_hi := 3 / 25) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by rw [hN_eq]; norm_num; linarith) (by rw [hN_eq]; norm_num) (by rw [hN_eq]; norm_num)
            (by norm_num) (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])
        · have hn5 : 5 ≤ n := by omega
          have hn5R : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
          have hn8R : (n : ℝ) ≤ 8 := by exact_mod_cast hn_hi
          have hsq8 : Real.sqrt (n : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
          subst hp_eq
          refine tail_bound_of_nonneg_rat hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk
            (L_hi := 1 / 4) (M_lo := 34 / 45) (U_hi := 17 / 8) (c_hi := 1 / 11) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by rw [hN_eq]; norm_num; linarith) ?_ ?_ (by norm_num)
            (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])
          · rw [hN_eq]
            have hdiff : ((1 : ℕ) : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / ((2 : ℝ) + (1 : ℕ)) ^ 2 -
                34 / 45 = (5 * (n : ℝ) - 9) * ((n : ℝ) - 5) / (45 * (n : ℝ)) := by
              field_simp [hn_pos.ne']; ring
            have : 0 ≤ (5 * (n : ℝ) - 9) * ((n : ℝ) - 5) / (45 * (n : ℝ)) :=
              div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
            linarith
          · rw [hN_eq]
            have hup := upper_quad_mono (x := 1 / 2) (x_hi := 1 / 2) (α := (n : ℝ) / 4)
              (α_hi := 2) (by norm_num) le_rfl (by norm_num) (by linarith) (by linarith)
            have hrew : (((1 : ℕ) : ℝ) ^ 2 / (n : ℝ) + (n : ℝ) / ((2 : ℕ) : ℝ) ^ 2) =
                (1 / 2 : ℝ) ^ 2 / ((n : ℝ) / 4) + (n : ℝ) / 4 := by
              field_simp [hn_pos.ne']; ring
            linarith
      · have hn8R : (n : ℝ) ≤ 8 := by exact_mod_cast hn_hi
        have hsq8 : Real.sqrt (n : ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        exact tail_bound_amgm_upper hk1 hk12 hn hp1 hpN hpL hpR hNL hNR hN_eq hp_eq
          hn_lo hn_hi (by decide) (by decide) (by decide) ht0 htk (L_hi := 3 / 8) (M_lo := 1)
          (U_hi := 5 / 2) (c_hi := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])
    · have hn_lo : 9 ≤ n := by rw [hN_val] at hN_sq; omega
      have hn_hi : n ≤ 15 := by rw [hN_val] at hn_lt; omega
      have hn9R : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
      have hn15R : (n : ℝ) ≤ 15 := by exact_mod_cast hn_hi
      have hsq15 : Real.sqrt (n : ℝ) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      have hN_eq : Nat.sqrt n = 3 := hN_val
      rcases (by rw [hN_val] at hpN; omega : p = 1 ∨ p = 2 ∨ p = 3) with hp_eq | hp_eq | hp_eq
      · subst hp_eq
        refine tail_bound_of_nonneg_rat hk1 hk12 hn hp1 hpN hpL hpR hNL hNR ht0 htk
          (L_hi := 1 / 6) (M_lo := 151 / 240) (U_hi := 16 / 9) (c_hi := 4 / 25) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by rw [hN_eq]; norm_num; linarith) ?_ ?_ (by norm_num)
          (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])
        · rw [hN_eq]
          have h1 : (1 : ℝ) / 15 ≤ (n : ℝ)⁻¹ := by simpa using one_div_le_one_div_of_le hn_pos hn15R
          have h2 : (9 : ℝ) / 16 ≤ (n : ℝ) / 16 := div_le_div_of_nonneg_right hn9R (by norm_num)
          norm_num; linarith
        · rw [hN_eq]
          have h1 : (n : ℝ)⁻¹ ≤ 1 / 9 := by simpa using one_div_le_one_div_of_le (by norm_num) hn9R
          have h2 : (n : ℝ) / 9 ≤ 15 / 9 := div_le_div_of_nonneg_right hn15R (by norm_num)
          norm_num; linarith
      · exact tail_bound_amgm_upper hk1 hk12 hn hp1 hpN hpL hpR hNL hNR hN_eq hp_eq
          hn_lo hn_hi (by decide) (by decide) (by decide) ht0 htk (L_hi := 4 / 15) (M_lo := 4 / 5)
          (U_hi := 29 / 15) (c_hi := 1 / 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])
      · exact tail_bound_amgm_upper hk1 hk12 hn hp1 hpN hpL hpR hNL hNR hN_eq hp_eq
          hn_lo hn_hi (by decide) (by decide) (by decide) ht0 htk (L_hi := 1 / 3) (M_lo := 1)
          (U_hi := 34 / 15) (c_hi := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num; linarith) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num [expPoly3]) (by norm_num [expPoly3]) (by norm_num [expPoly3])

/-! ### 3. Explicit Farey-Tail Error Bounds (`\ref{b-error-2}`) -/

private lemma one_sub_pi_sq_div_24_pos : 0 < 1 - Real.pi ^ 2 / 24 := by
  have hpi := Real.pi_lt_d4
  nlinarith only [hpi, Real.pi_pos]

private lemma one_add_log_half_sub_nonneg {c : ℕ} (hc3 : 3 ≤ c) :
    0 ≤ 1 + Real.log (((c : ℝ) - 1) / 2) := by
  have hcR : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
  have : 0 ≤ Real.log (((c : ℝ) - 1) / 2) := Real.log_nonneg (by linarith)
  linarith

private lemma one_sub_exp_neg_two_pi_div_pos {c : ℕ} (hc : 0 < c) :
    0 < 1 - Real.exp (-2 * Real.pi / (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have : Real.exp (-2 * Real.pi / (c : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hc_pos)
  linarith

private lemma norm_sum_filter_Icc_sqrt_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    {f : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter P, ‖f p‖ ≤ B) :
    ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter P, f p‖ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * B := by
  have hcard : (((Finset.Icc 1 (Nat.sqrt n)).filter P).card : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hle : ((Finset.Icc 1 (Nat.sqrt n)).filter P).card ≤ Nat.sqrt n :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
    calc (((Finset.Icc 1 (Nat.sqrt n)).filter P).card : ℝ)
        ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hle
      _ = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  calc ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter P, f p‖
      ≤ ∑ _p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter P, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hf)
    _ = (((Finset.Icc 1 (Nat.sqrt n)).filter P).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_right hcard hB

private lemma norm_exp_two_pi_I_div_mul (p : ℕ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I / (p : ℂ) * (x : ℂ) =
      ((2 * Real.pi / (p : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_b_summand_eq (k a c p h : ℕ) (m₁ m₂ : ℤ) :
    ‖(dedekindOmega (h : ℤ) p ^ k /
        (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
      Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
        (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
        ((m₁ : ℂ) * (h : ℂ) + (m₂ : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ =
      (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ := by
  rw [norm_mul, norm_mul, norm_div, norm_pow, norm_dedekindOmega, one_pow, Complex.norm_real,
    Real.norm_eq_abs, one_div,
    show (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
        (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) =
      (((-Real.pi * (a : ℝ) ^ 2 * (reducedP1 p c : ℝ) * (modNegInv (h : ℤ) p : ℝ) /
        (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one,
    show ((m₁ : ℂ) * (h : ℂ) + (m₂ : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
      (((m₁ : ℝ) * (h : ℝ) + (m₂ : ℝ) * (modNegInv (h : ℤ) p : ℝ) : ℝ) : ℂ) by push_cast; ring,
    norm_exp_two_pi_I_div_mul, mul_one]

private lemma norm_sigmaOnePrefactor_le (k a c p h n : ℕ) :
    ‖sigmaOnePrefactor k a c p h n‖ ≤
      (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ := by
  rw [sigmaOnePrefactor_def, show Complex.I *
      (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) *
      (dedekindOmega (h : ℤ) p ^ k /
        (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
      Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
        (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * ((-(n : ℤ) : ℂ) * (h : ℂ))) =
      Complex.I * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) *
        ((dedekindOmega (h : ℤ) p ^ k /
          (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          (((-(n : ℤ) : ℤ) : ℂ) * (h : ℂ) + ((0 : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ)))) by
      simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]; ring]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
    norm_b_summand_eq k a c p h (-n) 0]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _)) (Real.abs_sin_le_one _)

private lemma norm_sumB_le {a c p : ℕ} (k : ℕ) (m₁ m₂ : ℤ)
    (hodd : Odd c) (_ha0 : 0 < a) (_hac : a < c) (hcop : Nat.Coprime a c)
    (hp1 : 1 ≤ p) (hcp : c ∣ p) :
    ‖sumB (a : ℤ) c p k m₁ m₂‖ ≤
      2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
  have hc : 0 < c := by omega
  have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hodd; omega
  rw [sumB_def, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans ?_
  refine (norm_sum_le _ _).trans ?_
  simp only [Int.cast_natCast]
  simp_rw [norm_b_summand_eq k a c p _ m₁ m₂]
  rw [sum_inv_abs_sin_modNegInv_eq hc hp1 hcp hcop]
  exact sum_inv_abs_sin_le hp1 hodd hc3 hcp

private lemma norm_sigmaTwoBranchKernel_le (k a c p h n : ℕ) (m : ℤ) :
    ‖sigmaTwoBranchKernel k a c p h n m‖ ≤ 2 := by
  rw [sigmaTwoBranchKernel_def, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, norm_zpow, norm_neg, norm_one,
    one_zpow, mul_one, norm_pow, norm_dedekindOmega, one_pow, mul_one,
    show ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
      (((-(n : ℝ) * (h : ℝ) + (m : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ) by
        push_cast; ring,
    norm_exp_two_pi_I_div_mul, mul_one]
  linarith [Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ))]

private lemma norm_sumD_le (a : ℤ) (c p k : ℕ) (m₁ m₂ : ℤ) :
    ‖sumD a c p k m₁ m₂‖ ≤ (p : ℝ) := by
  rw [sumD_def, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ h ∈ coprimeResidues p,
      ‖dedekindOmega (h : ℤ) p ^ k *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((m₁ : ℂ) * (h : ℂ) + (m₂ : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ = 1 := fun h _ ↦ by
    rw [norm_mul, norm_pow, norm_dedekindOmega, one_pow, one_mul,
      show ((m₁ : ℂ) * (h : ℂ) + (m₂ : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
        (((m₁ : ℝ) * (h : ℝ) + (m₂ : ℝ) * (modNegInv (h : ℤ) p : ℝ) : ℝ) : ℂ) by
          push_cast; ring,
      norm_exp_two_pi_I_div_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, coprimeResidues_def]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

private lemma norm_sum_filter_exp_le {c k : ℕ} (hc : 0 < c) (S : Finset ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ r, δ r ≤ deltaZero c k - (r : ℝ) / (c : ℝ)) {A : ℝ} (hA : 0 ≤ A) {g : ℕ → ℂ}
    (hg : ∀ r ∈ S, ‖g r‖ ≤ A * Real.exp (2 * Real.pi * δ r)) :
    ‖∑ r ∈ S, g r‖ ≤
      A * (Real.exp (2 * Real.pi * deltaZero c k) / (1 - Real.exp (-2 * Real.pi / (c : ℝ)))) := by
  set q : ℝ := Real.exp (-2 * Real.pi / (c : ℝ))
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hc_pos)
  have hexp_sum : ∑ r ∈ S, Real.exp (2 * Real.pi * δ r) ≤
      Real.exp (2 * Real.pi * deltaZero c k) / (1 - q) := by
    have hterm : ∀ r ∈ S, Real.exp (2 * Real.pi * δ r) ≤
        Real.exp (2 * Real.pi * deltaZero c k) * q ^ r := fun r _ ↦ by
      have hfr := hδ r
      have hle : 2 * Real.pi * δ r ≤
          2 * Real.pi * deltaZero c k + (r : ℝ) * (-2 * Real.pi / (c : ℝ)) := by
        have : (r : ℝ) * (-2 * Real.pi / (c : ℝ)) = -(2 * Real.pi * ((r : ℝ) / (c : ℝ))) := by ring
        nlinarith [Real.pi_pos]
      calc Real.exp (2 * Real.pi * δ r)
          ≤ Real.exp (2 * Real.pi * deltaZero c k + (r : ℝ) * (-2 * Real.pi / (c : ℝ))) :=
            Real.exp_le_exp.mpr hle
        _ = Real.exp (2 * Real.pi * deltaZero c k) * q ^ r := by
            rw [Real.exp_add, ← Real.exp_nat_mul]
    calc ∑ r ∈ S, Real.exp (2 * Real.pi * δ r)
        ≤ ∑ r ∈ S, Real.exp (2 * Real.pi * deltaZero c k) * q ^ r := Finset.sum_le_sum hterm
      _ = Real.exp (2 * Real.pi * deltaZero c k) * ∑ r ∈ S, q ^ r := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (2 * Real.pi * deltaZero c k) * ∑' r : ℕ, q ^ r := by
          gcongr
          exact Summable.sum_le_tsum S (fun _ _ ↦ pow_nonneg hq0 _)
            (summable_geometric_of_lt_one hq0 hq1)
      _ = Real.exp (2 * Real.pi * deltaZero c k) / (1 - q) := by
          rw [tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hg).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hexp_sum hA

private lemma norm_sum_branch_add_le {a c p k : ℕ} (M : ℕ) (hc : 0 < c) (hndvd : ¬ c ∣ p)
    (hcop : Nat.Coprime a c) {A : ℝ} (hA : 0 ≤ A) {gp gm : ℕ → ℂ}
    (hgp : ∀ r, 0 < deltaPlus (a : ℤ) c p r k →
      ‖gp r‖ ≤ A * Real.exp (2 * Real.pi * deltaPlus (a : ℤ) c p r k))
    (hgm : ∀ r, 0 < deltaMinus (a : ℤ) c p r k →
      ‖gm r‖ ≤ A * Real.exp (2 * Real.pi * deltaMinus (a : ℤ) c p r k)) :
    ‖(∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k), gp r) +
        (∑ r ∈ (Finset.range M).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k), gm r)‖ ≤
      2 * A * (Real.exp (2 * Real.pi * deltaZero c k) /
        (1 - Real.exp (-2 * Real.pi / (c : ℝ)))) := by
  have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa using hcop.gcd_eq_one
  obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt hc hndvd hcopZ
  have ⟨hc1_pos, hc1_le⟩ := reducedC1_pos_and_le (p := p) hc
  have hc1_posR : (0 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast hc1_pos
  have hplus := norm_sum_filter_exp_le (c := c) (k := k) hc
    ((Finset.range M).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k))
    (fun r ↦ deltaPlus (a : ℤ) c p r k) (fun r ↦ by
      have h0 := deltaPlus_le_deltaZero (a := (a : ℤ)) (c := c) (p := p) (r := 0) (k := k)
        hl_pos hl_lt hc1_le
      have hl1 : (1 : ℝ) ≤ (paramL (a : ℤ) p c : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ paramL (a : ℤ) p c)
      have hstep : 1 / (c : ℝ) ≤ (paramL (a : ℤ) p c : ℝ) / (reducedC1 p c : ℝ) :=
        (one_div_le_one_div_of_le hc1_posR (by exact_mod_cast hc1_le)).trans
          (div_le_div_of_nonneg_right hl1 hc1_posR.le)
      have hrew : deltaPlus (a : ℤ) c p r k = deltaPlus (a : ℤ) c p 0 k -
          (r : ℝ) * ((paramL (a : ℤ) p c : ℝ) / (reducedC1 p c : ℝ)) := by
        rw [deltaPlus_def, deltaPlus_def]; simp only [Nat.cast_zero]; ring
      have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg r)
      rw [← div_eq_mul_one_div] at hmul; linarith)
    hA (fun r hr ↦ hgp r (Finset.mem_filter.mp hr).2)
  have hminus := norm_sum_filter_exp_le (c := c) (k := k) hc
    ((Finset.range M).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k))
    (fun r ↦ deltaMinus (a : ℤ) c p r k) (fun r ↦ by
      have h0 := deltaMinus_lt_deltaZero (a := (a : ℤ)) (c := c) (p := p) (r := 0) (k := k)
        hl_pos hl_lt hc1_le
      have hc1_sub : (1 : ℝ) ≤ (reducedC1 p c : ℝ) - (paramL (a : ℤ) p c : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ (reducedC1 p c : ℤ) - paramL (a : ℤ) p c)
      have hstep : 1 / (c : ℝ) ≤ 1 - (paramL (a : ℤ) p c : ℝ) / (reducedC1 p c : ℝ) := by
        rw [show 1 - (paramL (a : ℤ) p c : ℝ) / (reducedC1 p c : ℝ) =
            ((reducedC1 p c : ℝ) - (paramL (a : ℤ) p c : ℝ)) / (reducedC1 p c : ℝ) by
          field_simp [hc1_posR.ne']]
        exact (one_div_le_one_div_of_le hc1_posR (by exact_mod_cast hc1_le)).trans
          (div_le_div_of_nonneg_right hc1_sub hc1_posR.le)
      have hrew : deltaMinus (a : ℤ) c p r k = deltaMinus (a : ℤ) c p 0 k -
          (r : ℝ) * (1 - (paramL (a : ℤ) p c : ℝ) / (reducedC1 p c : ℝ)) := by
        rw [deltaMinus_def, deltaMinus_def]; simp only [Nat.cast_zero]; ring
      have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg r)
      rw [← div_eq_mul_one_div] at hmul; linarith)
    hA (fun r hr ↦ hgm r (Finset.mem_filter.mp hr).2)
  exact (norm_add_le _ _).trans (by linarith)

private noncomputable def fareyTailInt (k p n N h : ℕ) (t : ℝ) : ℂ :=
  (∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
      (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
    chordMainIntegrand k p n t Φ) +
   (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
      (1 / ((p : ℝ) * (N : ℝ))),
    chordMainIntegrand k p n t Φ)

private lemma norm_fareyTailInt_le {k p n h : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n) {t : ℝ} (ht0 : 0 ≤ t)
    (htk : t ≤ (k : ℝ) / 24) :
    ‖fareyTailInt k p n (Nat.sqrt n) h t‖ ≤
      4 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        (n : ℝ) ^ (-(k : ℝ) / 4) / (p : ℝ) :=
  norm_chordMainIntegrand_tail_add_le hk1 hk12 hn hp1 hpN
    (fareyLeftDenom_le (h : ℤ) p (Nat.sqrt n)) (fareyRightDenom_le (h : ℤ) p (Nat.sqrt n))
    (lt_fareyLeftDenom_add (h : ℤ) hp1) (lt_fareyRightDenom_add (h : ℤ) hp1) ht0 htk

/-- Explicit bound $\tilde{T}_6(k, c, n)$ for the Farey-tail error $S_{1\mathrm{err}}$ in Lemma
`\ref{b-error-2}` (`L1076`). -/
noncomputable def explicitErrT6 (k c n : ℕ) : ℝ :=
  8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
    (1 + Real.log (((c : ℝ) - 1) / 2)) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) /
    (Real.pi * (1 - Real.pi ^ 2 / 24))

/-- Definitional unfolding of `explicitErrT6`. -/
theorem explicitErrT6_def (k c n : ℕ) :
    explicitErrT6 k c n =
      8 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
        (1 + Real.log (((c : ℝ) - 1) / 2)) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) /
        (Real.pi * (1 - Real.pi ^ 2 / 24)) := by rfl

/-- Explicit Farey-tail error bound $\|S_{1\mathrm{err}}\| \le \tilde{T}_6$ (`L1076`) for all
`1 ≤ k ≤ 12`, odd `c`, `0 < a < c`, `Nat.Coprime a c`, and `1 ≤ n`. -/
theorem norm_crankS1Tail_le {k a c n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) (hn : 1 ≤ n) :
    ‖crankS1Tail k a c n‖ ≤ explicitErrT6 k c n := by
  have hc : 0 < c := by omega
  have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hodd; omega
  have hlog_nn := one_add_log_half_sub_nonneg hc3
  have hden_pos : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) :=
    mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set N : ℕ := Nat.sqrt n
  set K : ℝ := 4 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) *
      Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) * (n : ℝ) ^ (-(k : ℝ) / 4)
  let termP : ℕ → ℂ := fun p ↦
    ∑ h ∈ coprimeResidues p, sigmaOnePrefactor k a c p h n * fareyTailInt k p n N h ((k : ℝ) / 24)
  rw [crankS1Tail_def, norm_neg]
  change ‖∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p), termP p‖ ≤ explicitErrT6 k c n
  have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p), ‖termP p‖ ≤
      2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) * K := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hcp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have htail : ∀ h : ℕ, ‖fareyTailInt k p n N h ((k : ℝ) / 24)‖ ≤ K / (p : ℝ) := fun h ↦ by
      have hbd := norm_fareyTailInt_le hk1 hk12 hn hp1 hpN (h := h) (t := (k : ℝ) / 24)
        (by positivity) le_rfl
      rwa [show 2 * Real.pi + 2 * Real.pi * ((k : ℝ) / 24) =
        2 * Real.pi + (k : ℝ) * Real.pi / 12 by ring] at hbd
    have hsin_sum : ∑ h ∈ coprimeResidues p, ‖sigmaOnePrefactor k a c p h n‖ ≤
        2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) :=
      calc ∑ h ∈ coprimeResidues p, ‖sigmaOnePrefactor k a c p h n‖
          ≤ ∑ h ∈ coprimeResidues p,
              (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ :=
            Finset.sum_le_sum fun h _ ↦ norm_sigmaOnePrefactor_le k a c p h n
        _ = ∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / (c : ℝ))|)⁻¹ :=
            sum_inv_abs_sin_modNegInv_eq hc hp1 hcp hcop
        _ ≤ _ := sum_inv_abs_sin_le hp1 hodd hc3 hcp
    calc ‖termP p‖
        ≤ ∑ h ∈ coprimeResidues p, ‖sigmaOnePrefactor k a c p h n‖ * (K / (p : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (htail h) (norm_nonneg _)
      _ = (∑ h ∈ coprimeResidues p, ‖sigmaOnePrefactor k a c p h n‖) * (K / (p : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
            (Real.pi * (1 - Real.pi ^ 2 / 24))) * (K / (p : ℝ)) := by gcongr
      _ = 2 * (1 + Real.log (((c : ℝ) - 1) / 2)) / (Real.pi * (1 - Real.pi ^ 2 / 24)) * K := by
          field_simp [hp_pos.ne', hden_pos.ne']
  refine (norm_sum_filter_Icc_sqrt_le n (fun p ↦ c ∣ p) (by positivity) hp_bd).trans_eq ?_
  have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / 4) =
      (n : ℝ) ^ ((2 - (k : ℝ)) / 4) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [explicitErrT6_def]; dsimp only [K]; rw [← hrpow]; ring

/-- Explicit bound $\tilde{T}_7(k, c, n)$ for the Farey-tail error $S_{2\mathrm{err}}$ in Lemma
`\ref{b-error-2}` (`L1080`). -/
noncomputable def explicitErrT7 (k c n : ℕ) : ℝ :=
  16 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) * (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
    (Real.exp (2 * Real.pi * deltaZero c k) / (1 - Real.exp (-2 * Real.pi / (c : ℝ))))

/-- Definitional unfolding of `explicitErrT7`. -/
theorem explicitErrT7_def (k c n : ℕ) :
    explicitErrT7 k c n =
      16 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
        (n : ℝ) ^ ((2 - (k : ℝ)) / 4) *
        (Real.exp (2 * Real.pi * deltaZero c k) / (1 - Real.exp (-2 * Real.pi / (c : ℝ)))) := by
  rfl

/-- Explicit Farey-tail error bound $\|S_{2\mathrm{err}}\| \le \tilde{T}_7$ (`L1080`) for all
`1 ≤ k ≤ 12`, odd `c`, `0 < a < c`, `Nat.Coprime a c`, and `1 ≤ n`. -/
theorem norm_crankS2Tail_le {k a c n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (_hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) (hn : 1 ≤ n) :
    ‖crankS2Tail k a c n‖ ≤ explicitErrT7 k c n := by
  have hc : 0 < c := by omega
  have hden_pos := one_sub_exp_neg_two_pi_div_pos hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa using hcop.gcd_eq_one
  set N : ℕ := Nat.sqrt n
  set K : ℝ := 4 * (2 : ℝ) ^ (((k : ℝ) - 2) / 4) * Real.exp (2 * Real.pi) *
      (n : ℝ) ^ (-(k : ℝ) / 4)
  set G : ℝ := Real.exp (2 * Real.pi * deltaZero c k) / (1 - Real.exp (-2 * Real.pi / (c : ℝ)))
  let tailPlus : ℕ → ℕ → ℕ → ℂ := fun p h r ↦
    sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
      fareyTailInt k p n N h (deltaPlus (a : ℤ) c p r k)
  let tailMinus : ℕ → ℕ → ℕ → ℂ := fun p h r ↦
    sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
      fareyTailInt k p n N h (deltaMinus (a : ℤ) c p r k)
  let branchSum : ℕ → ℕ → ℂ := fun p h ↦
    (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
      tailPlus p h r) +
    (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
      tailMinus p h r)
  let tailSum : ℕ → ℂ := fun p ↦ ∑ h ∈ coprimeResidues p, branchSum p h
  rw [crankS2Tail_def, norm_neg]
  change ‖∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p), tailSum p‖ ≤ explicitErrT7 k c n
  have hp_bd : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p), ‖tailSum p‖ ≤ 4 * K * G := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hndvd⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    obtain ⟨hl_pos, hl_lt⟩ := paramL_pos_and_lt hc hndvd hcopZ
    have htail_bd : ∀ (h : ℕ) {δ : ℝ}, 0 ≤ δ → δ ≤ (k : ℝ) / 24 →
        ‖fareyTailInt k p n N h δ‖ ≤ (K / (p : ℝ)) * Real.exp (2 * Real.pi * δ) :=
      fun h {δ} hδ0 hδk ↦ (norm_fareyTailInt_le hk1 hk12 hn hp1 hpN (h := h) hδ0 hδk).trans_eq
        (by dsimp only [K]; rw [Real.exp_add]; ring)
    have hh_bd : ∀ h ∈ coprimeResidues p, ‖branchSum p h‖ ≤ 4 * (K / (p : ℝ)) * G := fun h _ ↦ by
      have hbr := norm_sum_branch_add_le (a := a) (c := c) (p := p) (k := k) (k * c + 1)
        hc hndvd hcop (A := 2 * (K / (p : ℝ))) (by positivity)
        (gp := tailPlus p h) (gm := tailMinus p h)
        (fun r hr ↦ by
          dsimp only [tailPlus]; rw [norm_mul, mul_assoc]
          exact mul_le_mul (norm_sigmaTwoBranchKernel_le k a c p h n _)
            (htail_bd h hr.le (deltaPlus_le_k_div (r := r) (k := k) hl_pos hl_lt))
            (norm_nonneg _) (by positivity))
        (fun r hr ↦ by
          dsimp only [tailMinus]; rw [norm_mul, mul_assoc]
          exact mul_le_mul (norm_sigmaTwoBranchKernel_le k a c p h n _)
            (htail_bd h hr.le (deltaMinus_lt_k_div (r := r) (k := k) hl_pos hl_lt).le)
            (norm_nonneg _) (by positivity))
      exact hbr.trans_eq (by dsimp only [G]; ring)
    have hcard_p : ((coprimeResidues p).card : ℝ) ≤ (p : ℝ) := by
      rw [coprimeResidues_def]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    calc ‖tailSum p‖
        ≤ ∑ _h ∈ coprimeResidues p, (4 * (K / (p : ℝ)) * G) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hh_bd)
      _ = ((coprimeResidues p).card : ℝ) * (4 * (K / (p : ℝ)) * G) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (4 * (K / (p : ℝ)) * G) := mul_le_mul_of_nonneg_right hcard_p (by positivity)
      _ = 4 * K * G := by field_simp [hp_pos.ne']
  refine (norm_sum_filter_Icc_sqrt_le n (fun p ↦ ¬ c ∣ p) (by positivity) hp_bd).trans_eq ?_
  have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / 4) =
      (n : ℝ) ^ ((2 - (k : ℝ)) / 4) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [explicitErrT7_def]; dsimp only [K, G]; rw [← hrpow]; ring

/-! ### 4. Explicit Small-Arc Contour Error Bounds (`\ref{b-error-3}`) -/

/-- Explicit bound $\tilde{T}_8(k, c, n)$ for the small-arc error $\hat{S}_{1\mathrm{err}}$ in
Lemma `\ref{b-error-3}` (`L1127`). -/
noncomputable def explicitErrT8 (k c n : ℕ) : ℝ :=
  4 * ((2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
      (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ)) *
    (1 + Real.log (((c : ℝ) - 1) / 2)) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
    (n : ℝ) ^ ((4 - (k : ℝ)) / 8) / (Real.pi * (1 - Real.pi ^ 2 / 24))

/-- Definitional unfolding of `explicitErrT8`. -/
theorem explicitErrT8_def (k c n : ℕ) :
    explicitErrT8 k c n =
      4 * ((2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
          (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ)) *
        (1 + Real.log (((c : ℝ) - 1) / 2)) * Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) *
        (n : ℝ) ^ ((4 - (k : ℝ)) / 8) / (Real.pi * (1 - Real.pi ^ 2 / 24)) := by rfl

/-- Explicit small-arc contour error bound $\|\hat{S}_{1\mathrm{err}}\| \le \tilde{T}_8$ (`L1127`)
for all `1 ≤ k ≤ 12`, odd `c`, `0 < a < c`, `Nat.Coprime a c`, and `1 ≤ n`. -/
theorem norm_crankHatS1Err_le {k a c n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) (hn : 1 ≤ n) :
    ‖crankHatS1Err k a c n‖ ≤ explicitErrT8 k c n := by
  have hc3 : 3 ≤ c := by obtain ⟨m, rfl⟩ := hodd; omega
  have hlog_nn := one_add_log_half_sub_nonneg hc3
  have hden_pos : 0 < Real.pi * (1 - Real.pi ^ 2 / 24) :=
    mul_pos Real.pi_pos one_sub_pi_sq_div_24_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set Ck : ℝ := (2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
      (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ)
  let errTerm : ℕ → ℂ := fun p ↦
    sumB (a : ℤ) c p k (-n) 0 * chordBesselError k p n (Nat.sqrt n) ((k : ℝ) / 24)
  rw [crankHatS1Err_def, norm_mul, Complex.norm_I, one_mul]
  change ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p), errTerm p‖ ≤
    explicitErrT8 k c n
  have hp_bd : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p), ‖errTerm p‖ ≤
      4 * Ck * (1 + Real.log (((c : ℝ) - 1) / 2)) *
        Real.exp (2 * Real.pi + (k : ℝ) * Real.pi / 12) * (n : ℝ) ^ (-(k : ℝ) / 8) /
        (Real.pi * (1 - Real.pi ^ 2 / 24)) := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hcp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hB := norm_sumB_le k (-n) 0 hodd ha0 hac hcop hp1 hcp
    have hk_pos : (0 : ℝ) < (k : ℝ) / 24 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hE := norm_chordBesselError_le hk1 hk12 hn hp1 hpN hk_pos
    rw [show 2 * Real.pi + 2 * Real.pi * ((k : ℝ) / 24) =
      2 * Real.pi + (k : ℝ) * Real.pi / 12 by ring] at hE
    dsimp only [errTerm]; rw [norm_mul]
    exact (mul_le_mul hB hE (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [Ck]; field_simp [hp_pos.ne', hden_pos.ne']; ring)
  refine (norm_sum_filter_Icc_sqrt_le n (fun p ↦ c ∣ p) (by positivity) hp_bd).trans_eq ?_
  have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / 8) =
      (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [explicitErrT8_def]; dsimp only [Ck]; rw [← hrpow]; ring

/-- Explicit bound $\tilde{T}_9(k, c, n)$ for the small-arc error $\hat{S}_{2\mathrm{err}}$ in
Lemma `\ref{b-error-3}` (`L1131`). -/
noncomputable def explicitErrT9 (k c n : ℕ) : ℝ :=
  8 * ((2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
      (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ)) *
    (Real.exp (2 * Real.pi + 2 * Real.pi * deltaZero c k) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) /
      (1 - Real.exp (-2 * Real.pi / (c : ℝ))))

/-- Definitional unfolding of `explicitErrT9`. -/
theorem explicitErrT9_def (k c n : ℕ) :
    explicitErrT9 k c n =
      8 * ((2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
          (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ)) *
        (Real.exp (2 * Real.pi + 2 * Real.pi * deltaZero c k) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) /
          (1 - Real.exp (-2 * Real.pi / (c : ℝ)))) := by rfl

/-- Explicit small-arc contour error bound $\|\hat{S}_{2\mathrm{err}}\| \le \tilde{T}_9$ (`L1131`)
for all `1 ≤ k ≤ 12`, odd `c`, `0 < a < c`, `Nat.Coprime a c`, and `1 ≤ n`. -/
theorem norm_crankHatS2Err_le {k a c n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (_hodd : Odd c)
    (ha0 : 0 < a) (hac : a < c) (hcop : Nat.Coprime a c) (hn : 1 ≤ n) :
    ‖crankHatS2Err k a c n‖ ≤ explicitErrT9 k c n := by
  have hc : 0 < c := by omega
  have hden_pos := one_sub_exp_neg_two_pi_div_pos hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set Ck : ℝ := (2 : ℝ) ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) +
      (2 : ℝ) ^ (((k : ℝ) + 4) / 4) / (k : ℝ)
  set G : ℝ := Real.exp (2 * Real.pi * deltaZero c k) / (1 - Real.exp (-2 * Real.pi / (c : ℝ)))
  let errPlus : ℕ → ℕ → ℂ := fun p r ↦
    sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) *
      chordBesselError k p n (Nat.sqrt n) (deltaPlus (a : ℤ) c p r k)
  let errMinus : ℕ → ℕ → ℂ := fun p r ↦
    sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) *
      chordBesselError k p n (Nat.sqrt n) (deltaMinus (a : ℤ) c p r k)
  let errSum : ℕ → ℂ := fun p ↦
    (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
      errPlus p r) +
    (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
      errMinus p r)
  rw [crankHatS2Err_def, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs]
  change 2 * |Real.sin (Real.pi * (a : ℝ) / (c : ℝ))| *
      ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p), errSum p‖ ≤
    explicitErrT9 k c n
  have hout : 2 * |Real.sin (Real.pi * (a : ℝ) / (c : ℝ))| ≤ 2 := by
    linarith [Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ))]
  have hp_bd : ∀ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
      ‖errSum p‖ ≤ 4 * Ck * Real.exp (2 * Real.pi) * (n : ℝ) ^ (-(k : ℝ) / 8) * G := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hndvd⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hterm_bd : ∀ (m : ℤ) {δ : ℝ}, 0 < δ →
        ‖sumD (a : ℤ) c p k (-n) m * chordBesselError k p n (Nat.sqrt n) δ‖ ≤
          2 * Ck * Real.exp (2 * Real.pi) * (n : ℝ) ^ (-(k : ℝ) / 8) *
            Real.exp (2 * Real.pi * δ) := fun m {δ} hδ ↦ by
      have hD := norm_sumD_le (a : ℤ) c p k (-n) m
      have hE := norm_chordBesselError_le hk1 hk12 hn hp1 hpN hδ
      rw [norm_mul]
      exact (mul_le_mul hD hE (norm_nonneg _) (by positivity)).trans_eq
        (by rw [Real.exp_add]; dsimp only [Ck]; field_simp [hp_pos.ne'])
    exact (norm_sum_branch_add_le (a := a) (c := c) (p := p) (k := k) (k * c + 1)
      hc hndvd hcop (A := 2 * Ck * Real.exp (2 * Real.pi) * (n : ℝ) ^ (-(k : ℝ) / 8))
      (by positivity) (gp := errPlus p) (gm := errMinus p)
      (fun r hr ↦ hterm_bd _ hr) (fun r hr ↦ hterm_bd _ hr)).trans_eq (by dsimp only [G]; ring)
  have hsum_bd :
      ‖∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p), errSum p‖ ≤
        4 * Ck * Real.exp (2 * Real.pi) * (n : ℝ) ^ ((4 - (k : ℝ)) / 8) * G := by
    refine (norm_sum_filter_Icc_sqrt_le n (fun p ↦ ¬ c ∣ p) (by positivity) hp_bd).trans_eq ?_
    have hrpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / 8) =
        (n : ℝ) ^ ((4 - (k : ℝ)) / 8) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [← hrpow]; ring
  exact (mul_le_mul hout hsum_bd (norm_nonneg _) zero_le_two).trans_eq
    (by rw [explicitErrT9_def]; dsimp only [Ck, G]; rw [Real.exp_add]; ring)

end Papers.arxiv_2304_06316
