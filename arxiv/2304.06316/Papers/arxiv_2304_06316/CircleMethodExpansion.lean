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
public import Papers.arxiv_2304_06316.ParameterBounds

import Papers.arxiv_2304_06316.Transformation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Units

/-!
# Circle-Method Appell--Lerch Expansion and Explicit $S_2$ / $T_{\mathrm{err}}$ Bounds

This module establishes the conjugated inverse-sine fiber identity, the $k \le 12$ bound
`constC1 k < 1`, the explicit Appell--Lerch expansion of the non-principal remainder integrand
`sigmaTwoErrIntegrand` ($c \nmid p$), and the general error function `errFuncGen` in Section 4
(`L671--735`, `L885`, `L961`, `L1008--1048`) of `main.tex`
(`arXiv:2304.06316v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».sum_inv_abs_sin_modNegInv_eq`,
  `Papers.«arxiv-2304.06316».sum_inv_abs_sin_modNegInv_le`
- `Papers.«arxiv-2304.06316».constC1_lt_one_of_le`
- `Papers.«arxiv-2304.06316».sigmaTwoErrIntegrandExpansion`,
  `Papers.«arxiv-2304.06316».sigmaTwoErrIntegrand_eq_expansion`
- `Papers.«arxiv-2304.06316».errFuncGen`, `Papers.«arxiv-2304.06316».errFuncGen_three_eq`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Conjugated inverse-sine fiber step (`L885`, `L973`): `sum_inv_abs_sin_modNegInv_eq`,
    `sum_inv_abs_sin_modNegInv_le`.
  - Appell--Lerch expansion of $T_{\mathrm{err}}$ (`L671--735`, `L1008--1017`, `L961`):
    `sigmaTwoErrIntegrandExpansion`, `sigmaTwoErrIntegrand_eq_expansion`, `errFuncGen`.

## Formalization notes

In `main.tex` (`L885`, `L973`), the conjugation step writes $\beta h' \to h$ modulo $p$, which
fails when $\gcd(\beta, p/c) > 1$; the inverse-sine sum only depends on $h \bmod c$, so
`sum_inv_abs_sin_modNegInv_eq` proves the identity via the surjective homomorphism
`ZMod.unitsMap` from `(ZMod p)ˣ` onto `(ZMod c)ˣ` and unit inversion on `(ZMod c)ˣ`.
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset MeasureTheory
open scoped BigOperators Real Topology

/-! ### 1. Conjugated Inverse-Sine Fiber Identity and `constC1` Bound -/

private lemma card_fiber_surjective_hom {G H : Type*} [Group G] [Fintype G] [Group H]
    [DecidableEq H] {φ : G →* H} (hφ : Function.Surjective φ) (y : H) :
    #{g : G | φ g = y} = Nat.card φ.ker := by
  classical
  rw [Nat.card_eq_fintype_card]
  obtain ⟨g₀, rfl⟩ := hφ y
  refine Finset.card_bij (fun g hg ↦ ⟨g₀⁻¹ * g, ?_⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ heq ↦ mul_left_cancel (Subtype.mk.inj heq)) ?_
  · rw [MonoidHom.mem_ker, map_mul, map_inv, (mem_filter.mp hg).2, inv_mul_cancel]
  · rintro ⟨k, hk⟩ _
    exact ⟨g₀ * k, mem_filter.mpr ⟨mem_univ _, by rw [MonoidHom.mem_ker] at hk; simp [hk]⟩,
      by simp⟩

private lemma sum_comp_surjective_hom {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    {φ : G →* H} (hφ : Function.Surjective φ) (f : H → ℝ) :
    (∑ g : G, f (φ g)) = (Nat.card φ.ker : ℝ) * ∑ y : H, f y := by
  classical
  rw [Finset.sum_comp, Finset.image_univ_of_surjective hφ, mul_sum]
  exact sum_congr rfl fun y _ ↦ by rw [card_fiber_surjective_hom hφ y, nsmul_eq_mul]

private lemma sum_coprimeResidues_eq_sum_units {p : ℕ} [NeZero p] (f : ℕ → ℝ) :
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

private lemma inv_abs_sin_int_eq_zmod_val {c : ℕ} (hc : 0 < c) (x : ℤ) :
    (|Real.sin (Real.pi * (x : ℝ) / (c : ℝ))|)⁻¹ =
      (|Real.sin (Real.pi * (((x : ZMod c).val : ℕ) : ℝ) / (c : ℝ))|)⁻¹ := by
  have : NeZero c := ⟨hc.ne'⟩
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hval : (((x : ZMod c).val : ℕ) : ℤ) = x % (c : ℤ) := ZMod.val_intCast x
  have hsplit : x = ((x : ZMod c).val : ℤ) + (x / (c : ℤ)) * (c : ℤ) := by
    rw [hval, mul_comm]; exact (Int.emod_add_mul_ediv x (c : ℤ)).symm
  have harg : Real.pi * (x : ℝ) / (c : ℝ) =
      Real.pi * (((x : ZMod c).val : ℕ) : ℝ) / (c : ℝ) + ((x / (c : ℤ) : ℤ) : ℝ) * Real.pi := by
    have hR : (x : ℝ) = (((x : ZMod c).val : ℕ) : ℝ) + ((x / (c : ℤ) : ℤ) : ℝ) * (c : ℝ) := by
      exact_mod_cast hsplit
    rw [hR]; field_simp [hcR]
  rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Conjugated inverse-sine fiber identity modulo `c` (`L885`, `L973` repaired): for `0 < c`,
`1 ≤ p`, `c ∣ p`, and `Nat.Coprime a c`, replacing `h` by `a * modNegInv h p` preserves
`∑ h ∈ coprimeResidues p, |sin(π h / c)|⁻¹` via surjectivity of `(ZMod p)ˣ →* (ZMod c)ˣ` and
unit inversion on `(ZMod c)ˣ`. -/
theorem sum_inv_abs_sin_modNegInv_eq {a c p : ℕ} (hc : 0 < c) (hp : 1 ≤ p) (hcp : c ∣ p)
    (hcop : Nat.Coprime a c) :
    ∑ h ∈ coprimeResidues p,
        (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ =
      ∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / (c : ℝ))|)⁻¹ := by
  have : NeZero c := ⟨hc.ne'⟩
  have : NeZero p := ⟨by omega⟩
  let φ : (ZMod p)ˣ →* (ZMod c)ˣ := ZMod.unitsMap hcp
  have hφ : Function.Surjective φ := ZMod.unitsMap_surjective hcp
  let f : (ZMod c)ˣ → ℝ := fun u ↦ (|Real.sin (Real.pi * ((u : ZMod c).val : ℝ) / (c : ℝ))|)⁻¹
  let ua : (ZMod c)ˣ := ZMod.unitOfCoprime a hcop
  have h_lhs :
      (∑ h ∈ coprimeResidues p,
          (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹) =
        ∑ w : (ZMod p)ˣ, f (ua * (φ w)⁻¹) := by
    rw [sum_coprimeResidues_eq_sum_units (fun h ↦
      (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    set h : ℕ := (w : ZMod p).val
    have hcop_hp : Nat.Coprime h p := ZMod.val_coe_unit_coprime w
    have hh' : (h : ℤ) * modNegInv (h : ℤ) p ≡ -1 [ZMOD (p : ℤ)] :=
      mul_modNegInv_modEq_neg_one (by simpa [Int.gcd_natCast_natCast] using hcop_hp)
    have hh'c : (h : ℤ) * modNegInv (h : ℤ) p ≡ -1 [ZMOD (c : ℤ)] :=
      hh'.of_dvd (Int.ofNat_dvd.mpr hcp)
    have hzc : (((w : ZMod p).cast : ZMod c) * (modNegInv (h : ℤ) p : ZMod c)) = -1 := by
      have hz := (ZMod.intCast_eq_intCast_iff _ _ c).mpr hh'c
      have hw_cast : (h : ZMod c) = ((w : ZMod p).cast : ZMod c) := by
        rw [← ZMod.natCast_zmod_val (w : ZMod p), ZMod.cast_natCast hcp]
      push_cast at hz; rwa [hw_cast] at hz
    have hneg_h' : (-(modNegInv (h : ℤ) p : ZMod c)) = (((φ w)⁻¹ : (ZMod c)ˣ) : ZMod c) := by
      have hunit : IsUnit ((φ w : (ZMod c)ˣ) : ZMod c) := Units.isUnit _
      refine hunit.mul_left_cancel ?_
      rw [ZMod.unitsMap_val hcp w, mul_neg, hzc, neg_neg, ← ZMod.unitsMap_val hcp w,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hcast_eq : ((-((a : ℤ) * modNegInv (h : ℤ) p) : ℤ) : ZMod c) =
        ((ua * (φ w)⁻¹ : (ZMod c)ˣ) : ZMod c) := by
      push_cast; rw [← mul_neg, hneg_h']; rfl
    have hsin_neg :
        (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ =
          (|Real.sin (Real.pi * ((-((a : ℤ) * modNegInv (h : ℤ) p) : ℤ) : ℝ) / (c : ℝ))|)⁻¹ := by
      rw [show Real.pi * ((-((a : ℤ) * modNegInv (h : ℤ) p) : ℤ) : ℝ) / (c : ℝ) =
          -(Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) by push_cast; ring,
        Real.sin_neg, abs_neg]
    rw [hsin_neg, inv_abs_sin_int_eq_zmod_val hc, hcast_eq]
  have h_rhs :
      (∑ h ∈ coprimeResidues p, (|Real.sin (Real.pi * (h : ℝ) / (c : ℝ))|)⁻¹) =
        ∑ w : (ZMod p)ˣ, f (φ w) := by
    rw [sum_coprimeResidues_eq_sum_units (fun h ↦ (|Real.sin (Real.pi * (h : ℝ) / (c : ℝ))|)⁻¹)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    set h : ℕ := (w : ZMod p).val
    have hcast_eq : ((h : ℤ) : ZMod c) = ((φ w : (ZMod c)ˣ) : ZMod c) := by
      rw [Int.cast_natCast, ZMod.unitsMap_val hcp w, ← ZMod.natCast_zmod_val (w : ZMod p),
        ZMod.cast_natCast hcp]
    rw [show (|Real.sin (Real.pi * (h : ℝ) / (c : ℝ))|)⁻¹ =
        (|Real.sin (Real.pi * ((h : ℤ) : ℝ) / (c : ℝ))|)⁻¹ by push_cast; rfl,
      inv_abs_sin_int_eq_zmod_val hc, hcast_eq]
  let e : (ZMod c)ˣ ≃ (ZMod c)ˣ :=
    { toFun := fun u ↦ ua * u⁻¹, invFun := fun u ↦ ua * u⁻¹
      left_inv := fun u ↦ by simp, right_inv := fun u ↦ by simp }
  rw [h_lhs, h_rhs, sum_comp_surjective_hom hφ (fun u ↦ f (ua * u⁻¹)),
    sum_comp_surjective_hom hφ f]
  exact congrArg _ (Equiv.sum_comp e f)

/-- Conjugated inverse-sine harmonic bound (`L885`, `L973` repaired): combines
`sum_inv_abs_sin_modNegInv_eq` with `sum_inv_abs_sin_le`. -/
theorem sum_inv_abs_sin_modNegInv_le {a c p : ℕ} (hc_odd : Odd c) (hc : 3 ≤ c)
    (hp : 1 ≤ p) (hcp : c ∣ p) (hcop : Nat.Coprime a c) :
    ∑ h ∈ coprimeResidues p,
        (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ ≤
      2 * (p : ℝ) * (1 + Real.log (((c : ℝ) - 1) / 2)) /
        (Real.pi * (1 - Real.pi ^ 2 / 24)) := by
  rw [sum_inv_abs_sin_modNegInv_eq (by omega) hp hcp hcop]
  exact sum_inv_abs_sin_le (by omega) hc_odd hc hcp

private lemma exp_neg_pi_lt : Real.exp (-Real.pi) < 0.044 := by
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have he1 : Real.exp (-1) < 0.36788 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have he3 : Real.exp (-3) < 0.04979 := by
    have hpow : Real.exp (-3) = (Real.exp (-1)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by decide : 3 ≠ 0)
    linarith [this]
  have he01415 : Real.exp (-0.1415) < 0.8685 := by
    have h1 : (1 : ℝ) + 0.1415 + 0.1415 ^ 2 / 2 ≤ Real.exp 0.1415 := by
      have h := Real.sum_le_exp_of_nonneg (x := (0.1415 : ℝ)) (by norm_num) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using h
    rw [Real.exp_neg]
    have : (Real.exp 0.1415)⁻¹ ≤ (1 + 0.1415 + 0.1415 ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    linarith
  have hsplit : Real.exp (-Real.pi) ≤ Real.exp (-3) * Real.exp (-0.1415) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  nlinarith [Real.exp_pos (-3 : ℝ), Real.exp_pos (-0.1415 : ℝ)]

private lemma finset_prod_one_sub_ge_one_sub_sum {n : ℕ} (a : ℕ → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1n : 0 ≤ 1 - a n := by linarith [ha1 n]
    have hmul : (1 - ∑ i ∈ Finset.range n, a i) * (1 - a n) ≤
        (∏ i ∈ Finset.range n, (1 - a i)) * (1 - a n) :=
      mul_le_mul_of_nonneg_right ih h1n
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, a i := Finset.sum_nonneg fun i _ ↦ ha0 i
    nlinarith [ha0 n]

/-- Quantitative upper bound `constC1 k < 1` for all `k ≤ 12`. -/
theorem constC1_lt_one_of_le {k : ℕ} (hk : k ≤ 12) : constC1 k < 1 := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq_ub : q < 0.044 := exp_neg_pi_lt
  have hq1 : q < 1 := by linarith
  have hq_abs : |q| < 1 := by rwa [abs_of_pos hq0]
  have hs := tsum_real_weightedPartitionCount_eq_tprod (α := fun _ ↦ k)
    (hasPolyWeightGrowth_const k) hq_abs
  have hs_eq : (∑' n : ℕ, (weightedPartitionCount (fun _ ↦ k) n : ℝ) * q ^ n) = 1 + constC1 k := by
    have hsumm : Summable (fun n : ℕ ↦ (weightedPartitionCount (fun _ ↦ k) n : ℝ) * q ^ n) :=
      summable_real_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const k) hq_abs
    rw [hsumm.tsum_eq_zero_add]
    simp only [← coloredPartitionCount_eq_weightedPartitionCount,
      coloredPartitionCount_zero_right, Nat.cast_one, pow_zero, mul_one, constC1_def]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hprod_lb : ∀ N : ℕ,
      1 - q / (1 - q) ≤ ∏ j ∈ Finset.range N, (1 - q ^ (j + 1)) := fun N ↦ by
    have hge := finset_prod_one_sub_ge_one_sub_sum (n := N) (fun j ↦ q ^ (j + 1))
      (fun j ↦ pow_nonneg hq0.le _) (fun j ↦ pow_le_one₀ hq0.le hq1.le)
    have hsum_le : (∑ j ∈ Finset.range N, q ^ (j + 1)) ≤ q / (1 - q) := by
      have hg : ∑' j : ℕ, q ^ (j + 1) = q / (1 - q) := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
      rw [← hg]
      exact Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ pow_nonneg hq0.le _)
        ((summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective)
    linarith
  have hm_prod := multipliable_real_inv_one_sub_pow (hasPolyWeightGrowth_const k) hq_abs
  have hfin_le : ∀ N : ℕ,
      (∏ j ∈ Finset.range N, ((1 - q ^ (j + 1)) ^ k)⁻¹) ≤ (1 - q / (1 - q))⁻¹ ^ k := fun N ↦ by
    have hprod_pos : 0 < ∏ j ∈ Finset.range N, (1 - q ^ (j + 1)) :=
      Finset.prod_pos fun j _ ↦ by
        have : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)
        linarith
    have hrew : (∏ j ∈ Finset.range N, ((1 - q ^ (j + 1)) ^ k)⁻¹) =
        ((∏ j ∈ Finset.range N, (1 - q ^ (j + 1)))⁻¹) ^ k := by
      calc ∏ j ∈ Finset.range N, ((1 - q ^ (j + 1)) ^ k)⁻¹
          = ∏ j ∈ Finset.range N, ((1 - q ^ (j + 1))⁻¹) ^ k :=
            Finset.prod_congr rfl fun _ _ ↦ (inv_pow _ k).symm
        _ = (∏ j ∈ Finset.range N, (1 - q ^ (j + 1))⁻¹) ^ k := Finset.prod_pow _ _ _
        _ = ((∏ j ∈ Finset.range N, (1 - q ^ (j + 1)))⁻¹) ^ k := by rw [Finset.prod_inv_distrib]
    rw [hrew]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hprod_pos.le) ?_ k
    exact inv_anti₀ (by
      have : q / (1 - q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith) (hprod_lb N)
  have htprod_le : (∏' j : ℕ, ((1 - q ^ (j + 1)) ^ k)⁻¹) ≤ (1 - q / (1 - q))⁻¹ ^ k :=
    le_of_tendsto hm_prod.hasProd.tendsto_prod_nat (Eventually.of_forall hfin_le)
  have hinv_lt : (1 - q / (1 - q))⁻¹ < 1.05 := by
    have hq_lb : 1 - q / (1 - q) > 1 - 0.044 / (1 - 0.044) := by
      have h1 : q / (1 - q) < 0.044 / (1 - 0.044) := by
        have : q * (1 - 0.044) < 0.044 * (1 - q) := by nlinarith
        exact (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr this
      linarith
    have : (1 - q / (1 - q))⁻¹ < (1 - 0.044 / (1 - 0.044))⁻¹ :=
      inv_strictAnti₀ (by norm_num) hq_lb
    linarith
  have hnum_lt : (1 - q / (1 - q))⁻¹ ^ k < 1.8 := by
    have hpow_le : (1 - q / (1 - q))⁻¹ ^ k ≤ (1.05 : ℝ) ^ k :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by
        have : q / (1 - q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith)) hinv_lt.le k
    have hpow_12 : (1.05 : ℝ) ^ k ≤ (1.05 : ℝ) ^ 12 :=
      pow_le_pow_right₀ (by norm_num) hk
    have hnum12 : (1.05 : ℝ) ^ 12 < 1.8 := by norm_num
    linarith
  linarith [hs, hs_eq, htprod_le, hnum_lt]

/-! ### 2. Appell--Lerch Expansion and Pointwise Bound on `sigmaTwoErrIntegrand` (`c ∤ p`) -/

private lemma filter_range_eq_range_card {M : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hanti : ∀ ⦃r₁ r₂ : ℕ⦄, r₁ ≤ r₂ → P r₂ → P r₁) :
    (Finset.range M).filter P = Finset.range ((Finset.range M).filter P).card := by
  set S := (Finset.range M).filter P
  have hclosed : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → r₂ ∈ S → r₁ ∈ S := fun r₁ r₂ hle hr₂ ↦ by
    rw [mem_filter, mem_range] at hr₂ ⊢
    exact ⟨lt_of_le_of_lt hle hr₂.1, hanti hle hr₂.2⟩
  ext x
  rw [mem_range]
  constructor
  · intro hx
    have hsub : Finset.range (x + 1) ⊆ S := fun y hy ↦
      hclosed y x (Nat.lt_succ_iff.mp (mem_range.mp hy)) hx
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  · intro hx
    by_contra hnx
    have hsub : S ⊆ Finset.range x := fun y hy ↦ by
      rw [mem_range]
      by_contra hge
      exact hnx (hclosed x y (by omega) hy)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega

private lemma filter_deltaPlus_eq_range {a : ℤ} {c p k : ℕ}
    (hl_pos : 0 < paramL a p c) (hc1_pos : 0 < reducedC1 p c) :
    (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k) =
      Finset.range ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k)).card :=
  filter_range_eq_range_card _ fun _ _ hle hpos ↦
    lt_of_lt_of_le hpos (deltaPlus_antitone_r hl_pos hc1_pos hle)

private lemma filter_deltaMinus_eq_range {a : ℤ} {c p k : ℕ}
    (hl_lt : paramL a p c < (reducedC1 p c : ℤ)) (hc1_pos : 0 < reducedC1 p c) :
    (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k) =
      Finset.range ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k)).card :=
  filter_range_eq_range_card _ fun _ _ hle hpos ↦
    lt_of_lt_of_le hpos (deltaMinus_antitone_r hl_lt hc1_pos hle)

private lemma tail_false_of_lt_kc_div {c p k : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hanti : ∀ ⦃r₁ r₂ : ℕ⦄, r₁ ≤ r₂ → P r₂ → P r₁) (hc1_le : reducedC1 p c ≤ c)
    (hlt : ∀ r, P r → (r : ℝ) < (k : ℝ) * (reducedC1 p c : ℝ) / 24) (s : ℕ) :
    ¬ P (((Finset.range (k * c + 1)).filter P).card + s) := by
  intro hp
  set r₀ := ((Finset.range (k * c + 1)).filter P).card
  have hlt_kc := hlt (r₀ + s) hp
  have hc1R : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h24 : (k : ℝ) * (reducedC1 p c : ℝ) / 24 ≤ (k : ℝ) * (c : ℝ) := by
    nlinarith [mul_nonneg hk_nn (Nat.cast_nonneg c)]
  have hlt_M : r₀ + s < k * c + 1 := by
    have h1 : ((r₀ + s : ℕ) : ℝ) < ((k * c + 1 : ℕ) : ℝ) := by
      push_cast at hlt_kc ⊢; linarith
    exact_mod_cast h1
  have hmem : r₀ + s ∈ (Finset.range (k * c + 1)).filter P :=
    mem_filter.mpr ⟨mem_range.mpr hlt_M, hp⟩
  rw [filter_range_eq_range_card _ hanti, mem_range] at hmem
  omega

private lemma deltaPlus_tail_nonpos {a : ℤ} {c p k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_le : reducedC1 p c ≤ c) (s : ℕ) :
    deltaPlus a c p
      (((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k)).card + s) k ≤ 0 := by
  have hc1_pos : 0 < reducedC1 p c := by exact_mod_cast lt_trans hl_pos hl_lt
  exact not_lt.mp <| tail_false_of_lt_kc_div (fun r ↦ 0 < deltaPlus a c p r k)
    (fun _ _ hle hpos ↦ lt_of_lt_of_le hpos (deltaPlus_antitone_r hl_pos hc1_pos hle))
    hc1_le (fun r hr ↦ lt_kc_div_of_deltaPlus_pos hl_pos hl_lt hr) s

private lemma deltaMinus_tail_nonpos {a : ℤ} {c p k : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_le : reducedC1 p c ≤ c) (s : ℕ) :
    deltaMinus a c p
      (((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k)).card + s) k ≤ 0 := by
  have hc1_pos : 0 < reducedC1 p c := by exact_mod_cast lt_trans hl_pos hl_lt
  exact not_lt.mp <| tail_false_of_lt_kc_div (fun r ↦ 0 < deltaMinus a c p r k)
    (fun _ _ hle hpos ↦ lt_of_lt_of_le hpos (deltaMinus_antitone_r hl_lt hc1_pos hle))
    hc1_le (fun r hr ↦ lt_kc_div_of_deltaMinus_pos hl_pos hl_lt hr) s

private lemma deltaPlus_tail_le {a : ℤ} {c p k : ℕ} (hc : 0 < c)
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_le : reducedC1 p c ≤ c) (s : ℕ) :
    deltaPlus a c p
      (((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k)).card + s) k ≤
      -(s : ℝ) / (c : ℝ) := by
  set r₀ := ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k)).card
  have h0 : deltaPlus a c p r₀ k ≤ 0 := by simpa using deltaPlus_tail_nonpos hl_pos hl_lt hc1_le 0
  have hstep : deltaPlus a c p (r₀ + s) k =
      deltaPlus a c p r₀ k - (s : ℝ) * ((paramL a p c : ℝ) / (reducedC1 p c : ℝ)) := by
    rw [deltaPlus_def, deltaPlus_def]; push_cast; ring
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc1R : (0 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast lt_trans hl_pos hl_lt
  have hratio : 1 / (c : ℝ) ≤ (paramL a p c : ℝ) / (reducedC1 p c : ℝ) := by
    have hl1 : (1 : ℝ) ≤ (paramL a p c : ℝ) := by exact_mod_cast hl_pos
    have hc1c : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
    rw [div_le_div_iff₀ hcR hc1R]; nlinarith
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hmul := mul_le_mul_of_nonneg_left hratio hs_nn
  rw [mul_one_div] at hmul
  rw [neg_div]
  linarith

private lemma deltaMinus_tail_le {a : ℤ} {c p k : ℕ} (hc : 0 < c)
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_le : reducedC1 p c ≤ c) (s : ℕ) :
    deltaMinus a c p
      (((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k)).card + s) k ≤
      -(s : ℝ) / (c : ℝ) := by
  set r₀ := ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k)).card
  have h0 : deltaMinus a c p r₀ k ≤ 0 := by simpa using deltaMinus_tail_nonpos hl_pos hl_lt hc1_le 0
  have hstep : deltaMinus a c p (r₀ + s) k =
      deltaMinus a c p r₀ k - (s : ℝ) * (1 - (paramL a p c : ℝ) / (reducedC1 p c : ℝ)) := by
    rw [deltaMinus_def, deltaMinus_def]; push_cast; ring
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc1R : (0 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast lt_trans hl_pos hl_lt
  have hratio : 1 / (c : ℝ) ≤ 1 - (paramL a p c : ℝ) / (reducedC1 p c : ℝ) := by
    have hdiff : (1 : ℝ) ≤ (reducedC1 p c : ℝ) - (paramL a p c : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ (reducedC1 p c : ℤ) - paramL a p c)
    have hc1c : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
    rw [one_sub_div hc1R.ne', div_le_div_iff₀ hcR hc1R]; nlinarith
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hmul := mul_le_mul_of_nonneg_left hratio hs_nn
  rw [mul_one_div] at hmul
  rw [neg_div]
  linarith

private lemma norm_exp_two_pi_I_real_mul_tauTwo (h' : ℤ) (p : ℕ) (z : ℂ) (α : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * tauTwo h' p z)‖ =
      Real.exp (-(2 * Real.pi / (p : ℝ) * α * ((1 : ℂ) / z).re)) := by
  rw [Complex.norm_exp]; congr 1
  have hsplit : 2 * Real.pi * Complex.I * (α : ℂ) * tauTwo h' p z =
      ((2 * Real.pi * α * (h' : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I -
        ((2 * Real.pi / (p : ℝ) * α : ℝ) : ℂ) * ((1 : ℂ) / z) := by
    rw [tauTwo_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hsplit, sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_sub,
    Complex.re_ofReal_mul]

private lemma norm_exp_phase_mul_tauTwo (s : ℝ) (a : ℕ) (h' : ℤ) (c p : ℕ) (α : ℝ) (z : ℂ) :
    ‖Complex.exp ((s : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * tauTwo h' p z)‖ =
      Real.exp (-(2 * Real.pi / (p : ℝ) * α * ((1 : ℂ) / z).re)) := by
  rw [norm_mul, show (s : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ) =
      (((s * Real.pi * ((a : ℝ) * (h' : ℝ)) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_two_pi_I_real_mul_tauTwo]

private lemma norm_exp_phase_mul_tauTwo_lt_one (s : ℝ) {a c p : ℕ} (h' : ℤ) {α : ℝ}
    (hα : 0 < α) (hp : 1 ≤ p) {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.exp ((s : ℂ) * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * tauTwo h' p z)‖ < 1 := by
  rw [norm_exp_phase_mul_tauTwo, Real.exp_lt_one_iff]
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hinv_re : 0 < ((1 : ℂ) / z).re := by
    rw [one_div, Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.mpr hz0)
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  exact neg_neg_of_pos (by positivity)

private lemma norm_exp_two_pi_div_mul_chordZ_inv (p n : ℕ) (Φ δ : ℝ) :
    ‖Complex.exp (2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ))‖ =
      Real.exp (2 * Real.pi / (p : ℝ) * δ * ((1 : ℂ) / chordZ p n Φ).re) := by
  rw [Complex.norm_exp]; congr 1
  have hsplit : 2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ) =
      ((2 * Real.pi / (p : ℝ) * δ : ℝ) : ℂ) * ((1 : ℂ) / chordZ p n Φ) := by
    push_cast; ring
  rw [hsplit, Complex.re_ofReal_mul]

private lemma exp_two_pi_div_mul_re_inv_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)))
    {δ : ℝ} (hδ : δ ≤ 0) :
    Real.exp (2 * Real.pi / (p : ℝ) * δ * ((1 : ℂ) / chordZ p n Φ).re) ≤
      Real.exp (Real.pi * δ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  refine Real.exp_le_exp.mpr ?_
  have hfac : 2 * Real.pi / (p : ℝ) * δ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by positivity) hp_pos.le) hδ
  have hge := re_inv_chordZ_ge_half_mul hp hn hpN hΦ
  calc 2 * Real.pi / (p : ℝ) * δ * ((1 : ℂ) / chordZ p n Φ).re
      ≤ 2 * Real.pi / (p : ℝ) * δ * ((p : ℝ) / 2) := mul_le_mul_of_nonpos_left hge hfac
    _ = Real.pi * δ := by field_simp [hp_pos.ne']

private lemma inv_qPochhammerInf_pow_sub_one_eq_mul_tsum (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1 =
      q * ∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q ^ j := by
  have hs : Summable fun j : ℕ ↦ (coloredPartitionCount k j : ℂ) * q ^ j := by
    simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
    exact summable_complex_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const k) hq
  rw [inv_qPochhammerInf_pow_eq_tsum k hq, hs.tsum_eq_zero_add]
  simp only [coloredPartitionCount_zero_right, Nat.cast_one, pow_zero, mul_one,
    add_sub_cancel_left]
  rw [← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [pow_succ']; ring

private lemma norm_tsum_coloredPartitionCount_mul_pow_le (k : ℕ) {q : ℂ}
    (hq : ‖q‖ ≤ Real.exp (-Real.pi)) :
    ‖∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q ^ j‖ ≤
      Real.exp Real.pi * constC1 k := by
  have hdom : Summable fun j : ℕ ↦
      Real.exp Real.pi * ((coloredPartitionCount k (j + 1) : ℝ) *
        Real.exp (-Real.pi * ((j : ℝ) + 1))) :=
    (summable_constC1 k).mul_left (Real.exp Real.pi)
  have hle : ∀ j : ℕ, ‖(coloredPartitionCount k (j + 1) : ℂ) * q ^ j‖ ≤
      Real.exp Real.pi * ((coloredPartitionCount k (j + 1) : ℝ) *
        Real.exp (-Real.pi * ((j : ℝ) + 1))) := fun j ↦ by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hpow : ‖q‖ ^ j ≤ Real.exp Real.pi * Real.exp (-Real.pi * ((j : ℝ) + 1)) := by
      have hexp : Real.exp Real.pi * Real.exp (-Real.pi * ((j : ℝ) + 1)) =
          (Real.exp (-Real.pi)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hexp]
      exact pow_le_pow_left₀ (norm_nonneg q) hq j
    calc (coloredPartitionCount k (j + 1) : ℝ) * ‖q‖ ^ j
        ≤ (coloredPartitionCount k (j + 1) : ℝ) *
            (Real.exp Real.pi * Real.exp (-Real.pi * ((j : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = Real.exp Real.pi * ((coloredPartitionCount k (j + 1) : ℝ) *
            Real.exp (-Real.pi * ((j : ℝ) + 1))) := by ring
  have hs : Summable fun j : ℕ ↦ ‖(coloredPartitionCount k (j + 1) : ℂ) * q ^ j‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  calc ∑' j : ℕ, ‖(coloredPartitionCount k (j + 1) : ℂ) * q ^ j‖
      ≤ ∑' j : ℕ, Real.exp Real.pi * ((coloredPartitionCount k (j + 1) : ℝ) *
          Real.exp (-Real.pi * ((j : ℝ) + 1))) :=
        Summable.tsum_le_tsum hle hs hdom
    _ = Real.exp Real.pi * constC1 k := by rw [tsum_mul_left, constC1_def]

private noncomputable def sigmaTwoErrPhase (k a c p h n : ℕ) (Φ : ℝ) : ℂ :=
  let h' : ℤ := modNegInv (h : ℤ) p
  let z : ℂ := chordZ p n Φ
  let l : ℤ := paramL (a : ℤ) p c
  let c₁ : ℕ := reducedC1 p c
  let p₁ : ℕ := reducedP1 p c
  Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) -
    Real.pi * Complex.I * (a : ℂ) ^ 2 * (p₁ : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) +
    2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) -
    2 * Real.pi * Complex.I * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2)) * ((h' : ℂ) / (p : ℂ)) +
    2 * Real.pi / ((p : ℂ) * z) * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2) + (k : ℂ) / 24))

private noncomputable def sigmaTwoErrPre (k a c p h n : ℕ) (Φ : ℝ) : ℂ :=
  let z : ℂ := chordZ p n Φ
  let l : ℤ := paramL (a : ℤ) p c
  2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + l) * dedekindOmega (h : ℤ) p ^ k *
    z ^ ((k : ℂ) / 2 - 1) *
    Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24))) *
    sigmaTwoErrPhase k a c p h n Φ

private lemma sigmaTwoErrPre_mul_eq (k a c p h n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) (Φ : ℝ)
    (m : ℤ) (δ : ℝ) (E : ℂ)
    (hE : sigmaTwoErrPhase k a c p h n Φ * E =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) +
        2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ))) :
    sigmaTwoErrPre k a c p h n Φ * E =
      sigmaTwoBranchKernel k a c p h n m * chordMainIntegrand k p n δ Φ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : chordZ p n Φ ≠ 0 := chordZ_ne_zero hp hn Φ
  rw [sigmaTwoErrPre, mul_assoc _ (sigmaTwoErrPhase k a c p h n Φ) E, hE,
    sigmaTwoBranchKernel_def, chordMainIntegrand_def]
  have hexp :
      Complex.exp (2 * Real.pi / (p : ℂ) *
          (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24))) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) +
          2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) *
        Complex.exp (2 * Real.pi / (p : ℂ) *
          (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24) + (δ : ℂ) / chordZ p n Φ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hp0, hz0]
    ring
  linear_combination
    (2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
      (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c) *
      dedekindOmega (h : ℤ) p ^ k * chordZ p n Φ ^ ((k : ℂ) / 2 - 1)) * hexp

/-- Explicit 6-piece Appell--Lerch remainder expansion of `sigmaTwoErrIntegrand` for `c ∤ p`
(`L671--735`, `L1008--1048`). -/
noncomputable def sigmaTwoErrIntegrandExpansion (k a c p h n : ℕ) (Φ : ℝ) : ℂ :=
  let h' : ℤ := modNegInv (h : ℤ) p
  let z : ℂ := chordZ p n Φ
  let τ₂ : ℂ := tauTwo h' p z
  let q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
  let l : ℤ := paramL (a : ℤ) p c
  let c₁ : ℕ := reducedC1 p c
  let r₀Plus : ℕ :=
    ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k)).card
  let r₀Minus : ℕ :=
    ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k)).card
  let P : ℂ := (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k
  let pre : ℂ := sigmaTwoErrPre k a c p h n Φ
  let w₀ : ℂ :=
    Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (c₁ : ℂ)) * τ₂)
  let w₁ : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (c₁ : ℂ)) * τ₂)
  (∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)) *
      chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ) +
    (∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)) *
      chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ) +
    pre * ((P - 1) *
      (Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) / (1 - w₀))) +
    pre * ((P - 1) *
      (Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) / (1 - w₁))) +
    pre * (P * ∑' s : ℕ, (-1 : ℂ) ^ (s + 1) *
      Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((s : ℂ) + 1) * ((s : ℂ) + 2) / 2 + (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
      (1 - Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) + 1 + (l : ℂ) / (c₁ : ℂ)) * τ₂))) +
    pre * (P * ∑' s : ℕ, (-1 : ℂ) ^ (s + 1) *
      Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((s : ℂ) + 2) * ((s : ℂ) + 3) / 2 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) + 2 - (l : ℂ) / (c₁ : ℂ)) * τ₂)))

/-- Definitional unfolding of `sigmaTwoErrIntegrandExpansion`. -/
theorem sigmaTwoErrIntegrandExpansion_def (k a c p h n : ℕ) (Φ : ℝ) :
    sigmaTwoErrIntegrandExpansion k a c p h n Φ =
      let h' : ℤ := modNegInv (h : ℤ) p
      let z : ℂ := chordZ p n Φ
      let τ₂ : ℂ := tauTwo h' p z
      let q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
      let l : ℤ := paramL (a : ℤ) p c
      let c₁ : ℕ := reducedC1 p c
      let p₁ : ℕ := reducedP1 p c
      let r₀Plus : ℕ :=
        ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k)).card
      let r₀Minus : ℕ :=
        ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k)).card
      let P : ℂ := (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k
      let pre : ℂ :=
        2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
          (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + l) * dedekindOmega (h : ℤ) p ^ k *
          z ^ ((k : ℂ) / 2 - 1) *
          Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24))) *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) -
            Real.pi * Complex.I * (a : ℂ) ^ 2 * (p₁ : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) +
            2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) -
            2 * Real.pi * Complex.I * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2)) * ((h' : ℂ) / (p : ℂ)) +
            2 * Real.pi / ((p : ℂ) * z) * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2) + (k : ℂ) / 24))
      let w₀ : ℂ :=
        Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (c₁ : ℂ)) * τ₂)
      let w₁ : ℂ :=
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (c₁ : ℂ)) * τ₂)
      (∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)) *
          chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ) +
        (∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)) *
          chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ) +
        pre * ((P - 1) *
          (Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) / (1 - w₀))) +
        pre * ((P - 1) *
          (Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
            (1 - w₁))) +
        pre * (P * ∑' s : ℕ, (-1 : ℂ) ^ (s + 1) *
          Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((s : ℂ) + 1) * ((s : ℂ) + 2) / 2 + (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
          (1 - Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) + 1 + (l : ℂ) / (c₁ : ℂ)) * τ₂))) +
        pre * (P * ∑' s : ℕ, (-1 : ℂ) ^ (s + 1) *
          Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((s : ℂ) + 2) * ((s : ℂ) + 3) / 2 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((s : ℂ) + 2 - (l : ℂ) / (c₁ : ℂ)) * τ₂))) := by rfl

private lemma sigmaTwo_m0_term_eq (k a c p h n r : ℕ) (hc : 0 < c) (hp : 1 ≤ p) (hn : 1 ≤ n)
    (Φ : ℝ) :
    let h' : ℤ := modNegInv (h : ℤ) p
    let z : ℂ := chordZ p n Φ
    let τ₂ : ℂ := tauTwo h' p z
    let l : ℤ := paramL (a : ℤ) p c
    let c₁ : ℕ := reducedC1 p c
    sigmaTwoErrPre k a c p h n Φ *
      (Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (c₁ : ℂ)) * τ₂)) ^ r) =
      sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
        chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ := by
  intro h' z τ₂ l c₁
  refine sigmaTwoErrPre_mul_eq k a c p h n hp hn Φ (mPlus (a : ℤ) c p r)
    (deltaPlus (a : ℤ) c p r k) _ ?_
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc10 : (reducedC1 p c : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (reducedC1_pos_and_le (p := p) hc).1; omega)
  have hz0 : chordZ p n Φ ≠ 0 := chordZ_ne_zero hp hn Φ
  have hm_cast : ((mPlus (a : ℤ) c p r : ℤ) : ℂ) =
      -(a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (p : ℂ) / (2 * (c : ℂ) * (c₁ : ℂ)) +
        (l : ℂ) * (a : ℂ) * (p : ℂ) / ((c : ℂ) * (c₁ : ℂ)) -
        (l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2) + (r : ℂ) * (l : ℂ) / (c₁ : ℂ) -
        (p : ℂ) * (r : ℂ) * (a : ℂ) / (c : ℂ) + (l : ℂ) / (2 * (c₁ : ℂ)) -
        (a : ℂ) * (p : ℂ) / (2 * (c : ℂ)) := by
    have hR := congrArg (Complex.ofReal : ℝ → ℂ) (cast_mPlus_eq (a : ℤ) hc p r)
    push_cast at hR; exact hR
  dsimp only [sigmaTwoErrPhase, h', z, τ₂, l, c₁] at hm_cast ⊢
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
  rw [hm_cast, deltaPlus_def]
  congr 1; rw [tauTwo_def]; push_cast; field_simp [hc0, hp0, hc10, hz0]
  ring_nf; rw [Complex.I_sq]; ring

private lemma sigmaTwo_mneg1_term_eq (k a c p h n r : ℕ) (hc : 0 < c) (hp : 1 ≤ p) (hn : 1 ≤ n)
    (Φ : ℝ) :
    let h' : ℤ := modNegInv (h : ℤ) p
    let z : ℂ := chordZ p n Φ
    let τ₂ : ℂ := tauTwo h' p z
    let l : ℤ := paramL (a : ℤ) p c
    let c₁ : ℕ := reducedC1 p c
    sigmaTwoErrPre k a c p h n Φ *
      (Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) *
        (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (c₁ : ℂ)) * τ₂)) ^ r) =
      sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
        chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ := by
  intro h' z τ₂ l c₁
  refine sigmaTwoErrPre_mul_eq k a c p h n hp hn Φ (mMinus (a : ℤ) c p r)
    (deltaMinus (a : ℤ) c p r k) _ ?_
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc10 : (reducedC1 p c : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (reducedC1_pos_and_le (p := p) hc).1; omega)
  have hz0 : chordZ p n Φ ≠ 0 := chordZ_ne_zero hp hn Φ
  have hm_cast : ((mMinus (a : ℤ) c p r : ℤ) : ℂ) =
      -(a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (p : ℂ) / (2 * (c : ℂ) * (c₁ : ℂ)) +
        (l : ℂ) * (a : ℂ) * (p : ℂ) / ((c : ℂ) * (c₁ : ℂ)) -
        (l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2) + (r : ℂ) -
        (r : ℂ) * (l : ℂ) / (c₁ : ℂ) + (p : ℂ) * (r : ℂ) * (a : ℂ) / (c : ℂ) + 1 -
        (l : ℂ) / (2 * (c₁ : ℂ)) + (a : ℂ) * (p : ℂ) / (2 * (c : ℂ)) := by
    have hR := congrArg (Complex.ofReal : ℝ → ℂ) (cast_mMinus_eq (a : ℤ) hc p r)
    push_cast at hR; exact hR
  dsimp only [sigmaTwoErrPhase, h', z, τ₂, l, c₁] at hm_cast ⊢
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
  rw [hm_cast, deltaMinus_def]
  congr 1; rw [tauTwo_def]; push_cast; field_simp [hc0, hp0, hc10, hz0]
  ring_nf; rw [Complex.I_sq]; ring

/-- Exact Appell--Lerch expansion identity `sigmaTwoErrIntegrand = sigmaTwoErrIntegrandExpansion`
for `c ∤ p` (`L671--735`, `L1008--1017`). -/
theorem sigmaTwoErrIntegrand_eq_expansion (k : ℕ) {a c p h n : ℕ} (hc_odd : Odd c)
    (hcop : Nat.Coprime a c) (hp : 1 ≤ p) (hndvd : ¬ c ∣ p) (hn : 1 ≤ n)
    (hh : h ∈ coprimeResidues p) (Φ : ℝ) :
    sigmaTwoErrIntegrand k a c p h n Φ = sigmaTwoErrIntegrandExpansion k a c p h n Φ := by
  have hc : 0 < c := hc_odd.pos
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set h' : ℤ := modNegInv (h : ℤ) p
  set z : ℂ := chordZ p n Φ
  set τ₂ : ℂ := tauTwo h' p z
  set q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
  set l : ℤ := paramL (a : ℤ) p c
  set c₁ : ℕ := reducedC1 p c
  set p₁ : ℕ := reducedP1 p c
  have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa [Int.gcd_natCast_natCast] using hcop
  have hl_bounds := paramL_pos_and_lt (a := (a : ℤ)) (p := p) (c := c) hc hndvd hcopZ
  have hc1_pos : 0 < c₁ := (reducedC1_pos_and_le hc).1
  have hc10 : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc1_pos.ne'
  have hc10' : (reducedC1 p c : ℂ) ≠ 0 := hc10
  have hz_re : 0 < z.re := by dsimp [z]; rw [chordZ_re]; positivity
  have hz0 : z ≠ 0 := chordZ_ne_zero hp hn Φ
  have hz0' : chordZ p n Φ ≠ 0 := hz0
  have hcop_hp : Nat.Coprime h p := by
    rw [coprimeResidues_def, Finset.mem_filter] at hh; exact hh.2
  have hh' : (h : ℤ) * h' ≡ -1 [ZMOD (p : ℤ)] :=
    mul_modNegInv_modEq_neg_one (by simpa [Int.gcd_natCast_natCast] using hcop_hp)
  have hq_arg : Complex.exp (-2 * Real.pi / (n : ℂ) +
        2 * Real.pi * Complex.I * (((h : ℝ) / (p : ℝ) + Φ : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * tauOne (h : ℤ) p z) := by
    congr 1; dsimp [z]; rw [tauOne_def, chordZ_def]; push_cast; field_simp [hp0, hn0]
    ring_nf; simp [Complex.I_sq]; ring
  have hw_arg : Complex.exp (2 * Real.pi -
        2 * Real.pi * Complex.I * (n : ℂ) * (((h : ℝ) / (p : ℝ) + Φ : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) +
        2 * Real.pi * (n : ℂ) * z / (p : ℂ)) := by
    congr 1; dsimp [z]; rw [chordZ_def]; push_cast; field_simp [hp0, hn0]; ring
  have hq1_0 : q₁ ≠ 0 := Complex.exp_ne_zero _
  have hq1_norm : ‖q₁‖ < 1 := norm_exp_two_pi_I_tauTwo_lt_one hz_re (by omega)
  have hqp0 : TauCeti.qPochhammerInf q₁ q₁ ^ k ≠ 0 :=
    pow_ne_zero k (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1_norm hq1_norm)
  set P : ℂ := (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k
  set pre : ℂ := sigmaTwoErrPre k a c p h n Φ
  let g : ℤ → ℂ := fun m ↦
    (-1 : ℂ) ^ m * Complex.exp (-Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℂ) * ((m : ℂ) + 1)) / 2 +
          (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (2 * (c : ℂ))) * τ₂) /
      (1 - Complex.exp (-2 * Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((m : ℂ) + (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (c : ℂ)) * τ₂))
  have hcrank_eq : crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ) =
      pre * P * ∑' m : ℤ, g m := by
    rw [crankCircleIntegrand_def, hq_arg, hw_arg]
    rw [show (((a : ℝ) / (c : ℝ) : ℝ) : ℂ) = ((a : ℤ) : ℂ) / (c : ℂ) by push_cast; rfl]
    rw [kCrankGenSeries_tauOne_eq_not_dvd k hc hc_odd (by omega) hndvd hcopZ hh' hz_re]
    rw [kCrankAuxSeries_def]
    simp only [Complex.ofReal_intCast, Complex.ofReal_natCast]
    have hsin : Complex.sin (Real.pi * (((a : ℤ) : ℂ) / (c : ℂ))) =
        (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) := by
      rw [show Real.pi * (((a : ℤ) : ℂ) / (c : ℂ)) =
          ((Real.pi * (a : ℝ) / (c : ℝ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
    have hsign : (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + l + 1) =
        -((-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + l)) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
    set G₁ := Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (p₁ : ℂ) * (h' : ℂ) /
        ((c : ℂ) * (c₁ : ℂ)) +
      2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) +
      (k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z))
    set G₂ := Complex.exp (-2 * Real.pi * Complex.I * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2)) * τ₂)
    set G₃ := Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) +
      2 * Real.pi * (n : ℂ) * z / (p : ℂ))
    have hexp_pre : G₁ * G₂ * G₃ =
        Complex.exp (2 * Real.pi / (p : ℂ) * (z * ((n : ℂ) - (k : ℂ) / 24))) *
          sigmaTwoErrPhase k a c p h n Φ := by
      dsimp only [G₁, G₂, G₃, sigmaTwoErrPhase, h', z, τ₂, l, c₁, p₁]
      simp only [← Complex.exp_add]
      congr 1; rw [tauTwo_def]; field_simp [hc0, hp0, hc10', hz0']
      ring_nf; rw [Complex.I_sq]; ring
    have hII : (4 : ℂ) * Complex.I * (Complex.I / (2 * TauCeti.qPochhammerInf q₁ q₁ ^ k)) =
        -2 * P := by
      dsimp [P]; rw [inv_pow]; field_simp [hqp0]; rw [Complex.I_sq]; ring
    have hconst :
        4 * Complex.I * (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + l + 1) *
            Complex.sin (Real.pi * (((a : ℤ) : ℂ) / (c : ℂ))) * z ^ ((k : ℂ) / 2 - 1) *
            dedekindOmega (h : ℤ) p ^ k * G₁ * G₂ *
            (Complex.I / (2 * TauCeti.qPochhammerInf q₁ q₁ ^ k)) * G₃ = pre * P := by
      dsimp only [pre, sigmaTwoErrPre]; rw [hsin, hsign]
      linear_combination (-((-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + l)) *
          (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * z ^ ((k : ℂ) / 2 - 1) *
          dedekindOmega (h : ℤ) p ^ k * G₁ * G₂ * G₃) * hII +
        (2 * P * (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + l) *
          (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * z ^ ((k : ℂ) / 2 - 1) *
          dedekindOmega (h : ℤ) p ^ k) * hexp_pre
    have hreassoc : ∀ u v w s : ℂ, u * (v * s) * w = (u * v * w) * s := fun _ _ _ _ ↦ by ring
    rw [hreassoc]
    exact congrArg (· * ∑' m : ℤ, g m) hconst
  set ω₃ : ℂ := -(h' : ℂ) * ((a : ℂ) / (c : ℂ)) + ((l : ℂ) / (c₁ : ℂ)) * τ₂
  set x₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ω₃)
  have hx3_0 : x₃ ≠ 0 := Complex.exp_ne_zero _
  have hg_eq : ∀ m : ℤ, g m = Complex.exp (Real.pi * Complex.I * ω₃) *
      ((-1 : ℂ) ^ m * q₁ ^ (m * (m + 1) / 2) / (1 - x₃ * q₁ ^ m)) := fun m ↦ by
    have hm2C : ((m * (m + 1) / 2 : ℤ) : ℂ) = (m : ℂ) * ((m : ℂ) + 1) / 2 := by
      have h2 : (2 : ℤ) ∣ m * (m + 1) := (Int.even_mul_succ_self m).two_dvd
      have hC : (2 : ℂ) * ((m * (m + 1) / 2 : ℤ) : ℂ) = (m : ℂ) * ((m : ℂ) + 1) := by
        exact_mod_cast (by obtain ⟨t, ht⟩ := h2; rw [ht, Int.mul_ediv_cancel_left _ (by decide)])
      linear_combination hC / 2
    have hnum : Complex.exp (Real.pi * Complex.I * ω₃) * q₁ ^ (m * (m + 1) / 2) =
        Complex.exp (-Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((m : ℂ) * ((m : ℂ) + 1)) / 2 +
              (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (2 * (c : ℂ))) * τ₂) := by
      dsimp [q₁, ω₃]; rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; rw [hm2C]; field_simp [hc0, hc10]; ring
    have hden : x₃ * q₁ ^ m =
        Complex.exp (-2 * Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((m : ℂ) + (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (c : ℂ)) * τ₂) := by
      dsimp [x₃, q₁, ω₃]; rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hc0, hc10]; ring
    dsimp only [g]; rw [mul_assoc ((-1 : ℂ) ^ m), ← hnum, ← hden]; ring
  have hg_sum : Summable g :=
    ((summable_kCrankAppellTerm (x := x₃) hq1_0 hq1_norm hx3_0).mul_left _).congr
      fun m ↦ (hg_eq m).symm
  obtain ⟨hnat, hneg0⟩ := summable_int_iff_summable_nat_and_neg.mp hg_sum
  have hneg1 : Summable fun s : ℕ ↦ g (-((s + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr hneg0
  have hneg1' : Summable fun s : ℕ ↦ g (-((s : ℤ) + 1)) :=
    hneg1.congr fun s ↦ by push_cast; rfl
  have hsplit_int : (∑' m : ℤ, g m) = g 0 + (∑' s : ℕ, g ((s + 1 : ℕ) : ℤ)) +
      (g (-1) + ∑' s : ℕ, g (-((s + 2 : ℕ) : ℤ))) := by
    rw [tsum_of_nat_of_neg_add_one hnat hneg1', hnat.tsum_eq_zero_add,
      hneg1'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add]
    congr 2
  set w₀ : ℂ :=
    Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (c₁ : ℂ)) * τ₂)
  set w₁ : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (c₁ : ℂ)) * τ₂)
  have hw0_norm : ‖w₀‖ < 1 := by
    have hα : (0 : ℝ) < (l : ℝ) / (c₁ : ℝ) :=
      div_pos (by exact_mod_cast hl_bounds.1) (by exact_mod_cast hc1_pos)
    simpa [w₀] using norm_exp_phase_mul_tauTwo_lt_one (-2) h' hα hp hz_re
  have hw1_norm : ‖w₁‖ < 1 := by
    have hα : (0 : ℝ) < 1 - (l : ℝ) / (c₁ : ℝ) :=
      sub_pos.mpr ((div_lt_one (by exact_mod_cast hc1_pos)).mpr (by exact_mod_cast hl_bounds.2))
    simpa [w₁] using norm_exp_phase_mul_tauTwo_lt_one 2 h' hα hp hz_re
  have hg0 : g 0 =
      Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
        (1 - w₀) := by
    dsimp [g, w₀]; simp only [Int.cast_zero, zpow_zero, zero_mul, zero_add, zero_div, one_mul]
    congr 2 <;> congr 1 <;> push_cast <;> field_simp [hc0, hc10]
  have hg_neg_nat : ∀ m : ℕ, 1 ≤ m → g (-(m : ℤ)) =
      (-1 : ℂ) ^ (m - 1) * Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((m : ℂ) * ((m : ℂ) + 1)) / 2 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (l : ℂ) / (c₁ : ℂ)) * τ₂)) := by
    intro m hm1
    dsimp only [g]
    set wm : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (l : ℂ) / (c₁ : ℂ)) * τ₂)
    set um : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((-(m : ℤ) : ℤ) : ℂ) + (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (c : ℂ)) * τ₂)
    have hwm_norm : ‖wm‖ < 1 := by
      have hα : 0 < (m : ℝ) - (l : ℝ) / (c₁ : ℝ) := by
        have hl1 : (l : ℝ) / (c₁ : ℝ) < 1 :=
          (div_lt_one (by exact_mod_cast hc1_pos)).mpr (by exact_mod_cast hl_bounds.2)
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      simpa [wm] using norm_exp_phase_mul_tauTwo_lt_one 2 h' hα hp hz_re
    have h1wm : 1 - wm ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
      have : ‖wm‖ = 1 := by rw [← h1, norm_one]
      linarith
    have hum_wm : um * wm = 1 := by
      dsimp [um, wm]; rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add]
      have hz1 : -2 * Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ) +
          2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ) = 0 := by push_cast; ring
      have hz2 : 2 * Real.pi * Complex.I *
            (((-(m : ℤ) : ℤ) : ℂ) + (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (c : ℂ)) * τ₂ +
          2 * Real.pi * Complex.I * ((m : ℂ) - (l : ℂ) / (c₁ : ℂ)) * τ₂ = 0 := by
        push_cast; field_simp [hc0, hc10]; ring
      rw [hz1, hz2, Complex.exp_zero, mul_one]
    have h1u : 1 - um = -um * (1 - wm) := by linear_combination -hum_wm
    have hm_sign : (-1 : ℂ) ^ (-(m : ℤ)) = -((-1 : ℂ) ^ (m - 1)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one,
        show (-1 : ℂ) ^ m = (-1 : ℂ) ^ ((m - 1) + 1) by congr 1; omega, pow_succ]
      ring
    have he1 : Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ)) =
        Complex.exp (-Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (2 * Real.pi * Complex.I *
          (((m : ℂ) * ((m : ℂ) + 1)) / 2 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((-(m : ℤ) : ℤ) : ℂ) + (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (c : ℂ)) * τ₂) =
        Complex.exp (2 * Real.pi * Complex.I *
          ((((-(m : ℤ) : ℤ) : ℂ) * (((-(m : ℤ) : ℤ) : ℂ) + 1)) / 2 +
            (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (2 * (c : ℂ))) * τ₂) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hc0, hc10]; ring
    have hum_ne : um ≠ 0 := by
      dsimp [um]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hden_ne : 1 - um ≠ 0 := by rw [h1u]; exact mul_ne_zero (neg_ne_zero.mpr hum_ne) h1wm
    have hprod :
        Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((m : ℂ) * ((m : ℂ) + 1)) / 2 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) * um =
          Complex.exp (-Real.pi * Complex.I * (((a : ℤ) * h' : ℤ) : ℂ) / (c : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((-(m : ℤ) : ℤ) : ℂ) * (((-(m : ℤ) : ℤ) : ℂ) + 1)) / 2 +
                (((l : ℝ) * (c : ℝ) / (c₁ : ℝ) : ℝ) : ℂ) / (2 * (c : ℂ))) * τ₂) := by
      dsimp only [um]; rw [mul_mul_mul_comm, he1, he2]
    change _ / (1 - um) = _ / (1 - wm)
    rw [div_eq_div_iff hden_ne h1wm, h1u, hm_sign, mul_assoc (-((-1 : ℂ) ^ (m - 1))), ← hprod]
    ring
  have hg_m1 : g (-1) =
      Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
        (1 - w₁) := by
    have h1 := hg_neg_nat 1 le_rfl
    simpa [w₁, Nat.cast_one] using h1
  have hg_pos : ∀ s : ℕ, g ((s + 1 : ℕ) : ℤ) =
      (-1 : ℂ) ^ (s + 1) * Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((s : ℂ) + 1) * ((s : ℂ) + 2) / 2 + (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
        (1 - Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) + 1 + (l : ℂ) / (c₁ : ℂ)) * τ₂)) := by
    intro s; dsimp [g]
    rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    push_cast
    have h1 : (((s : ℂ) + 1) * ((s : ℂ) + 1 + 1) / 2 +
        (l : ℂ) * (c : ℂ) / (c₁ : ℂ) / (2 * (c : ℂ))) =
        ((s : ℂ) + 1) * ((s : ℂ) + 2) / 2 + (l : ℂ) / (2 * (c₁ : ℂ)) := by
      field_simp [hc0, hc10]; ring
    have h2 : (s : ℂ) + 1 + (l : ℂ) * (c : ℂ) / (c₁ : ℂ) / (c : ℂ) =
        (s : ℂ) + 1 + (l : ℂ) / (c₁ : ℂ) := by
      field_simp [hc0, hc10]
    rw [h1, h2]
  have hg_neg : ∀ s : ℕ, g (-((s + 2 : ℕ) : ℤ)) =
      (-1 : ℂ) ^ (s + 1) * Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((s : ℂ) + 2) * ((s : ℂ) + 3) / 2 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) + 2 - (l : ℂ) / (c₁ : ℂ)) * τ₂)) := by
    intro s
    have hs := hg_neg_nat (s + 2) (by omega)
    rw [show (s + 2 : ℕ) - 1 = s + 1 by omega] at hs
    push_cast at hs ⊢
    rw [show (s : ℂ) + 2 + 1 = (s : ℂ) + 3 by ring] at hs
    exact hs
  set r₀Plus : ℕ :=
    ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k)).card
  set r₀Minus : ℕ :=
    ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k)).card
  have hm0_split :
      pre * g 0 =
        (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
          sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
            chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ) +
        (∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)) *
          chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ) := by
    have hgeom := hasSum_geometric_of_norm_lt_one hw0_norm
    let u0 : ℕ → ℂ := fun r ↦ pre *
      (Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) * w₀ ^ r)
    have hu0_sum : Summable u0 := (hgeom.summable.mul_left _).mul_left _
    have hu0_tsum : pre * g 0 = ∑' r : ℕ, u0 r := by
      rw [hg0, div_eq_mul_inv, ← hgeom.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    rw [hu0_tsum, ← hu0_sum.sum_add_tsum_nat_add r₀Plus,
      filter_deltaPlus_eq_range hl_bounds.1 hc1_pos]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ sigmaTwo_m0_term_eq k a c p h n r hc hp hn Φ
    · refine tsum_congr fun s ↦ ?_
      rw [add_comm s r₀Plus]
      exact sigmaTwo_m0_term_eq k a c p h n (r₀Plus + s) hc hp hn Φ
  have hm1_split :
      pre * g (-1) =
        (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
          sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
            chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ) +
        (∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)) *
          chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ) := by
    have hgeom := hasSum_geometric_of_norm_lt_one hw1_norm
    let u1 : ℕ → ℂ := fun r ↦ pre *
      (Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) * w₁ ^ r)
    have hu1_sum : Summable u1 := (hgeom.summable.mul_left _).mul_left _
    have hu1_tsum : pre * g (-1) = ∑' r : ℕ, u1 r := by
      rw [hg_m1, div_eq_mul_inv, ← hgeom.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
    rw [hu1_tsum, ← hu1_sum.sum_add_tsum_nat_add r₀Minus,
      filter_deltaMinus_eq_range hl_bounds.2 hc1_pos]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ sigmaTwo_mneg1_term_eq k a c p h n r hc hp hn Φ
    · refine tsum_congr fun s ↦ ?_
      rw [add_comm s r₀Minus]
      exact sigmaTwo_mneg1_term_eq k a c p h n (r₀Minus + s) hc hp hn Φ
  rw [sigmaTwoErrIntegrand_def, hcrank_eq, hsplit_int]
  dsimp only [sigmaTwoErrIntegrandExpansion]
  have hP_split : pre * P * (g 0 + ∑' s : ℕ, g ((s + 1 : ℕ) : ℤ) +
        (g (-1) + ∑' s : ℕ, g (-((s + 2 : ℕ) : ℤ)))) =
      pre * g 0 + pre * g (-1) + pre * ((P - 1) * g 0) + pre * ((P - 1) * g (-1)) +
        pre * (P * ∑' s : ℕ, g ((s + 1 : ℕ) : ℤ)) +
        pre * (P * ∑' s : ℕ, g (-((s + 2 : ℕ) : ℤ))) := by ring
  rw [hP_split, hm0_split, hm1_split, hg0, hg_m1]
  simp_rw [hg_pos, hg_neg]
  dsimp only [h', z, τ₂, q₁, l, c₁, r₀Plus, r₀Minus, P, pre, w₀, w₁]
  ring

/-- General-$k$ version of `errFunc3` matching $f(c)$ in Lemma 4.2 (`L961`). -/
noncomputable def errFuncGen (k c : ℕ) : ℝ :=
  Real.exp ((k : ℝ) * Real.pi / 24) *
      (1 + constC1 k * Real.exp (Real.pi * deltaZero c k)) /
      (1 - Real.exp (-Real.pi / (c : ℝ))) +
    (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
      (1 + constC1 k) * constC2 +
    (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
      (1 + constC1 k) * constC3

/-- Definitional unfolding of `errFuncGen`. -/
theorem errFuncGen_def (k c : ℕ) :
    errFuncGen k c =
      Real.exp ((k : ℝ) * Real.pi / 24) *
          (1 + constC1 k * Real.exp (Real.pi * deltaZero c k)) /
          (1 - Real.exp (-Real.pi / (c : ℝ))) +
        (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
          (1 + constC1 k) * constC2 +
        (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
          (1 + constC1 k) * constC3 := by rfl

/-- Specialization `errFuncGen 3 c = errFunc3 c`. -/
theorem errFuncGen_three_eq (c : ℕ) : errFuncGen 3 c = errFunc3 c := by
  rw [errFuncGen_def, errFunc3_def]; norm_num

end Papers.arxiv_2304_06316
