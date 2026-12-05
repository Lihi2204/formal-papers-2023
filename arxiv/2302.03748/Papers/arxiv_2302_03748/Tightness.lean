module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miquel Ortega, Juanjo Rué, Oriol Serra,
   "Product-free sets in the free group", arXiv:2302.03748, https://arxiv.org/abs/2302.03748,
   DOI: https://doi.org/10.1112/mtk.12255. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProductFree
public import Papers.arxiv_2302_03748.LayerMeasure

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Tightness Construction for Strongly $k$-Product-Free Sets in Free Groups

This module formalizes the extremal tightness construction in `FreeGroup α` over a finite alphabet
`α` from `kproductfree.tex`:
- The signed letter-count homomorphism `FG.signedCountMod x k : FreeGroup α →*
  Multiplicative (ZMod k)` sending a word to the number of occurrences of `x` minus the number of
  occurrences of `x⁻¹` in its reduced form modulo `k`.
- The extremal set `FG.congrOneModSet x k` of words with signed `x`-count congruent to `1`
  modulo `k`, shown to be strongly `k`-product-free (hence product-free at `k = 2`), and at modulus
  `Nat.leastNonDivisorPred k` shown to be `k`-product-free for every `k ≥ 2`.
- Exact upper asymptotic density `FG.upperLayerDensity (congrOneModSet x k) = 1 / k` for
  every finite alphabet `α`, generator `x : α`, and modulus `k ≥ 2`, proved both for `|α| = 1`
  (explicit cyclic counting on `ℤ`) and for `|α| ≥ 2` (finite Fourier decomposition on spheres
  paired with a 3-step complex contraction of the last-letter recurrence).

## Main declarations

- `FG.signedCountMod`, `FG.signedCountMod_def`, `FG.signedCountMod_of_self`,
  `FG.signedCountMod_of_ne`, `FG.signedCountMod_one`, `FG.signedCountMod_mul`,
  `FG.signedCountMod_inv`, `FG.signedCountMod_eq_count_sub`.
- `FG.congrOneModSet`, `FG.congrOneModSet_def`, `FG.mem_congrOneModSet_iff`,
  `FG.of_mem_congrOneModSet`, `FG.mem_congrOneModSet_iff_count_sub`,
  `FG.isStronglyMulFree_congrOneModSet`, `FG.isMulFree_congrOneModSet_two`,
  `FG.isKMulFree_congrOneModSet_leastNonDivisorPred`.
- `FG.upperLayerDensity_congrOneModSet`, `FG.upperLayerDensity_congrOneModSet_two`,
  `FG.upperLayerDensity_congrOneModSet_leastNonDivisorPred`, `FG.nonvacuity_congrOneModSet`.

## Source correspondence

Corresponds to `kproductfree.tex`:
- Section 1 tightness construction (immediately following ):
  `FG.signedCountMod`, `FG.signedCountMod_eq_count_sub`, `FG.congrOneModSet`,
  `FG.mem_congrOneModSet_iff_count_sub`, `FG.isStronglyMulFree_congrOneModSet`,
  `FG.isMulFree_congrOneModSet_two`, `FG.upperLayerDensity_congrOneModSet`,
  `FG.upperLayerDensity_congrOneModSet_two`, `FG.nonvacuity_congrOneModSet`.
- Section 4: `FG.isKMulFree_congrOneModSet_leastNonDivisorPred`,
  `FG.upperLayerDensity_congrOneModSet_leastNonDivisorPred`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2302_03748

open scoped FG

/-! ### Private Algebraic, Cyclic, and Complex Contraction Helpers -/

private lemma image_ofAdd_addFold {A : Type*} [AddSemigroup A] (S : Set A) :
    ∀ k : ℕ, Multiplicative.ofAdd '' Set.addFold S k =
      Set.mulFold (Multiplicative.ofAdd '' S) k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [Set.addFold_succ_succ, Set.mulFold_succ_succ, ← image_ofAdd_addFold S (k + 1)]
    ext z; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd a, Set.mem_image_of_mem _ ha,
        Multiplicative.ofAdd b, Set.mem_image_of_mem _ hb, (ofAdd_add a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, Set.add_mem_add ha hb, ofAdd_add a b⟩

private lemma isKMulFree_ofAdd_image {A : Type*} [AddSemigroup A] {k : ℕ} {S : Set A}
    (hS : S.IsKSumFree k) : (Multiplicative.ofAdd '' S).IsKMulFree k := by
  rw [Set.isKSumFree_iff_disjoint_addFold] at hS
  rw [Set.isKMulFree_iff_disjoint_mulFold, ← image_ofAdd_addFold]
  exact Set.disjoint_image_of_injective Multiplicative.ofAdd.injective hS

private lemma isStronglyMulFree_ofAdd_image {A : Type*} [AddSemigroup A] {k : ℕ} {S : Set A}
    (hS : S.IsStronglySumFree k) : (Multiplicative.ofAdd '' S).IsStronglyMulFree k :=
  fun _ h2 hℓk ↦ isKMulFree_ofAdd_image (hS h2 hℓk)

private lemma card_filter_Icc_zmod_eq_mul (k : ℕ) [NeZero k] (r : ZMod k) (q : ℕ) :
    ((Finset.Icc 1 (k * q)).filter fun m : ℕ ↦ (m : ZMod k) = r).card = q := by
  have hkpos : 0 < k := NeZero.pos k
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 (k * (q + 1)) =
        Finset.Icc 1 (k * q) ∪ Finset.Icc (k * q + 1) (k * q + k) := by
      rw [mul_add, mul_one]; ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (k * q)) (Finset.Icc (k * q + 1) (k * q + k)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    let t : ℕ := if r.val = 0 then k else r.val
    have ht_lo : 1 ≤ t := by dsimp only [t]; split_ifs with h0 <;> omega
    have ht_hi : t ≤ k := by
      dsimp only [t]; split_ifs with h0
      · exact le_rfl
      · exact (ZMod.val_lt r).le
    have ht_cast : (t : ZMod k) = r := by
      dsimp only [t]; split_ifs with h0
      · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero r).mp h0).symm
      · exact ZMod.natCast_zmod_val r
    have hblock : (Finset.Icc (k * q + 1) (k * q + k)).filter (fun m : ℕ ↦ (m : ZMod k) = r) =
        {k * q + t} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hmr⟩
        have hsub : ((m - k * q : ℕ) : ZMod k) = (t : ZMod k) := by
          have heq : (m : ZMod k) = ((k * q : ℕ) : ZMod k) + ((m - k * q : ℕ) : ZMod k) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
          rw [hmr, ← ht_cast] at heq
          simpa [Nat.cast_mul, ZMod.natCast_self] using heq.symm
        have hmod : (m - k * q) % k = t % k := by
          simpa only [ZMod.val_natCast] using congrArg ZMod.val hsub
        have hmt : m - k * q = t := by
          by_cases hmk : m - k * q = k <;> by_cases htk : t = k
          · omega
          · rw [hmk, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [htk, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
        omega
      · rintro rfl
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ht_cast]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hblock,
      Finset.card_singleton]

private lemma tendsto_card_filter_Icc_zmod_div (k : ℕ) [NeZero k] (r : ZMod k) :
    Filter.Tendsto
      (fun n : ℕ ↦ (((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = r).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / (k : ℝ))) := by
  have hkpos : 0 < k := NeZero.pos k
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hlo : Filter.Tendsto (fun n : ℕ ↦ 1 / (k : ℝ) - 1 / (n : ℝ))
      Filter.atTop (nhds (1 / (k : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hhi : Filter.Tendsto (fun n : ℕ ↦ 1 / (k : ℝ) + 1 / (n : ℝ))
      Filter.atTop (nhds (1 / (k : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hsand : ∀ n : ℕ,
      (n / k : ℕ) ≤ ((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = r).card ∧
        ((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = r).card ≤ n / k + 1 := fun n ↦ by
    have hlt : n < k * (n / k + 1) := by rw [mul_add, mul_one]; exact Nat.lt_mul_div_succ n hkpos
    constructor
    · rw [← card_filter_Icc_zmod_eq_mul k r (n / k)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2.trans (Nat.mul_div_le n k)⟩)
    · rw [← card_filter_Icc_zmod_eq_mul k r (n / k + 1)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2.trans hlt.le⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hqR : (n : ℝ) < (k : ℝ) * (((n / k : ℕ) : ℝ) + 1) := by
      have hlt : n < k * (n / k + 1) := by rw [mul_add, mul_one]; exact Nat.lt_mul_div_succ n hkpos
      exact_mod_cast hlt
    have hcardR : ((n / k : ℕ) : ℝ) ≤
        (((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = r).card : ℝ) :=
      Nat.cast_le.mpr (hsand n).1
    have hge1 : (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k : ℕ) : ℝ) := by
      have : (n : ℝ) / (k : ℝ) < ((n / k : ℕ) : ℝ) + 1 := (div_lt_iff₀' hkR).mpr hqR
      linarith
    calc
      1 / (k : ℝ) - 1 / (n : ℝ) = ((n : ℝ) / (k : ℝ) - 1) / (n : ℝ) := by
        field_simp [hkR.ne', hnR.ne']
      _ ≤ (((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = r).card : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (hge1.trans hcardR) hnR.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hqR : (k : ℝ) * ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
    have hcardR : (((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = r).card : ℝ) ≤
        ((n / k : ℕ) : ℝ) + 1 := by exact_mod_cast (hsand n).2
    have hle1 : ((n / k : ℕ) : ℝ) + 1 ≤ (n : ℝ) / (k : ℝ) + 1 := by
      have : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀' hkR).mpr hqR
      linarith
    calc
      (((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = r).card : ℝ) / (n : ℝ)
          ≤ ((n : ℝ) / (k : ℝ) + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hcardR.trans hle1) hnR.le
      _ = 1 / (k : ℝ) + 1 / (n : ℝ) := by field_simp [hkR.ne', hnR.ne']

private noncomputable def primRoot (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))

private lemma norm_primRoot (k : ℕ) : ‖primRoot k‖ = 1 := by
  have heq : 2 * (Real.pi : ℂ) * Complex.I / (k : ℂ) =
      ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [primRoot, heq, Complex.norm_exp_ofReal_mul_I]

private lemma primRoot_pow_k {k : ℕ} (hk : 0 < k) : primRoot k ^ k = 1 := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [primRoot, ← Complex.exp_nat_mul]
  have heq : (k : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hkC]
  rw [heq, Complex.exp_two_pi_mul_I]

private lemma primRoot_pow_ne_one {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    primRoot k ^ j ≠ 1 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  intro h; rw [primRoot, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (j : ℂ) / (k : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi <| by
    calc ((j : ℂ) / (k : ℂ)) * (2 * Real.pi * Complex.I)
          = (j : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have h3 : (j : ℝ) / (k : ℝ) = (n : ℝ) := by
    simpa [← Complex.ofReal_natCast, ← Complex.ofReal_intCast, ← Complex.ofReal_div] using
      congrArg Complex.re h2
  have hjnZ : (j : ℤ) = n * (k : ℤ) := by exact_mod_cast (div_eq_iff hkR.ne').mp h3
  have : 0 < n := by nlinarith [show (0 : ℤ) < j by omega, show (j : ℤ) < k by omega]
  nlinarith [show (0 : ℤ) < j by omega, show (j : ℤ) < k by omega]

private lemma primRoot_orthogonality {k m : ℕ} (hk : 2 ≤ k) (hm : m < k) :
    ∑ j ∈ Finset.range k, (primRoot k ^ j)⁻¹ * (primRoot k ^ j) ^ m =
      if m = 1 then (k : ℂ) else 0 := by
  have hne0 : primRoot k ≠ 0 := fun h0 ↦ by have := norm_primRoot k; simp [h0] at this
  split_ifs with hm1
  · subst hm1
    have hterm : ∀ j ∈ Finset.range k, (primRoot k ^ j)⁻¹ * (primRoot k ^ j) ^ 1 = 1 :=
      fun j _ ↦ by rw [pow_one, inv_mul_cancel₀ (pow_ne_zero j hne0)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · set u : ℂ := (primRoot k)⁻¹ * primRoot k ^ m
    have hterm : ∀ j ∈ Finset.range k, (primRoot k ^ j)⁻¹ * (primRoot k ^ j) ^ m = u ^ j :=
      fun j _ ↦ by rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm j m]
    have hu_pow : u ^ k = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm m k, pow_mul, primRoot_pow_k (by omega),
        inv_one, one_pow, mul_one]
    have hu_ne : u ≠ 1 := by
      intro hu1
      have hzm : primRoot k ^ m = primRoot k := by
        simpa [u, mul_assoc, mul_inv_cancel_left₀ hne0] using congrArg (primRoot k * ·) hu1
      rcases eq_or_ne m 0 with rfl | hm0
      · exact primRoot_pow_ne_one (k := k) (j := 1) le_rfl (by omega)
          (by simpa [pow_one] using hzm.symm)
      · have hsub : primRoot k ^ (m - 1) = 1 := by
          have : primRoot k ^ (m - 1) * primRoot k = primRoot k := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), hzm]
          exact mul_right_cancel₀ hne0 (by simpa using this)
        exact primRoot_pow_ne_one (k := k) (j := m - 1) (by omega) (by omega) hsub
    rw [Finset.sum_congr rfl hterm, geom_sum_eq hu_ne, hu_pow, sub_self, zero_div]

private lemma unit_circle_contraction_coeff_bounds {C : ℝ} (hC : 2 ≤ C) {ζ : ℂ}
    (hnorm : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    ‖ζ + ((C - 1 : ℝ) : ℂ)‖ < C ∧
      ‖star ζ + ((C - 1 : ℝ) : ℂ)‖ = ‖ζ + ((C - 1 : ℝ) : ℂ)‖ ∧
      ‖(C : ℂ) * (ζ + star ζ) + (((C - 1 : ℝ) : ℂ)) ^ 2‖ < C ^ 2 + 1 := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq ζ
    rw [Complex.normSq_apply, hnorm, one_pow] at h1; nlinarith
  have hre_ge : -1 ≤ ζ.re := by nlinarith [sq_nonneg ζ.im]
  have hre_lt : ζ.re < 1 := by
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg ζ.im]) fun heq ↦ hne ?_
    have him : ζ.im = 0 := by nlinarith [sq_nonneg ζ.im]
    exact Complex.ext (by simp [heq]) (by simp [him])
  have h1 : ‖ζ + ((C - 1 : ℝ) : ℂ)‖ < C := by
    have hnsq : ‖ζ + ((C - 1 : ℝ) : ℂ)‖ ^ 2 < C ^ 2 := by
      have h0 := Complex.normSq_eq_norm_sq (ζ + ((C - 1 : ℝ) : ℂ))
      rw [Complex.normSq_apply] at h0
      have hre : (ζ + ((C - 1 : ℝ) : ℂ)).re = ζ.re + (C - 1) := by simp
      have him : (ζ + ((C - 1 : ℝ) : ℂ)).im = ζ.im := by simp
      rw [hre, him] at h0; nlinarith
    nlinarith [norm_nonneg (ζ + ((C - 1 : ℝ) : ℂ))]
  have h2 : ‖star ζ + ((C - 1 : ℝ) : ℂ)‖ = ‖ζ + ((C - 1 : ℝ) : ℂ)‖ := by
    have heq : star ζ + ((C - 1 : ℝ) : ℂ) = star (ζ + ((C - 1 : ℝ) : ℂ)) := by simp [star_add]
    rw [heq, norm_star]
  have h3 : ‖(C : ℂ) * (ζ + star ζ) + (((C - 1 : ℝ) : ℂ)) ^ 2‖ < C ^ 2 + 1 := by
    have hsum : ζ + star ζ = ((2 * ζ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
    have heq : (C : ℂ) * (ζ + star ζ) + (((C - 1 : ℝ) : ℂ)) ^ 2 =
        ((2 * C * ζ.re + (C - 1) ^ 2 : ℝ) : ℂ) := by rw [hsum]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by nlinarith [sq_nonneg (C - 1)], by nlinarith⟩
  exact ⟨h1, h2, h3⟩

private lemma tendsto_zero_of_three_step_recurrence
    {C : ℝ} (hC : 2 ≤ C) {ζ : ℂ} (hnorm : ‖ζ‖ = 1) (hne : ζ ≠ 1)
    {P Q R : ℕ → ℂ}
    (hP : ∀ m, P (m + 1) = ζ * (P m + R m))
    (hQ : ∀ m, Q (m + 1) = star ζ * (Q m + R m))
    (hR : ∀ m, R (m + 1) = (C : ℂ) * (P m + Q m) + ((C : ℂ) - 1) * R m) :
    Filter.Tendsto
      (fun m : ℕ ↦ (P m + Q m + R m) / (((C + 2 : ℝ) : ℂ) * ((C + 1 : ℝ) : ℂ) ^ m))
      Filter.atTop (nhds 0) := by
  have hCpos : 0 < C := by linarith
  have hC1pos : 0 < C + 1 := by linarith
  have hC2pos : 0 < C + 2 := by linarith
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCpos.ne'
  have hC1_ne : ((C + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC1pos.ne'
  obtain ⟨hc1_lt, hstar_add, hc2_lt⟩ := unit_circle_contraction_coeff_bounds hC hnorm hne
  let p : ℕ → ℂ := fun m ↦ P m / ((C + 1 : ℝ) : ℂ) ^ m
  let q' : ℕ → ℂ := fun m ↦ Q m / ((C + 1 : ℝ) : ℂ) ^ m
  let r : ℕ → ℂ := fun m ↦ R m / ((C : ℂ) * ((C + 1 : ℝ) : ℂ) ^ m)
  let M : ℕ → ℝ := fun m ↦ max ‖p m‖ (max ‖q' m‖ ‖r m‖)
  have hMp : ∀ m, ‖p m‖ ≤ M m := fun m ↦ le_max_left _ _
  have hMq : ∀ m, ‖q' m‖ ≤ M m := fun m ↦ (le_max_left _ _).trans (le_max_right _ _)
  have hMr : ∀ m, ‖r m‖ ≤ M m := fun m ↦ (le_max_right _ _).trans (le_max_right _ _)
  have hMnn : ∀ m, 0 ≤ M m := fun m ↦ (norm_nonneg _).trans (hMp m)
  have hp_rec : ∀ m, p (m + 1) = ζ * (p m + (C : ℂ) * r m) / ((C + 1 : ℝ) : ℂ) := fun m ↦ by
    dsimp only [p, r]; rw [hP m, pow_succ]
    have hpne : ((C + 1 : ℝ) : ℂ) ^ m ≠ 0 := pow_ne_zero m hC1_ne
    field_simp [hC_ne, hC1_ne, hpne]
  have hq_rec : ∀ m, q' (m + 1) = star ζ * (q' m + (C : ℂ) * r m) / ((C + 1 : ℝ) : ℂ) :=
      fun m ↦ by
    dsimp only [q', r]; rw [hQ m, pow_succ]
    have hpne : ((C + 1 : ℝ) : ℂ) ^ m ≠ 0 := pow_ne_zero m hC1_ne
    field_simp [hC_ne, hC1_ne, hpne]
  have hr_rec : ∀ m,
      r (m + 1) = (p m + q' m + ((C - 1 : ℝ) : ℂ) * r m) / ((C + 1 : ℝ) : ℂ) := fun m ↦ by
    dsimp only [p, q', r]; rw [hR m, pow_succ]
    have hpne : ((C + 1 : ℝ) : ℂ) ^ m ≠ 0 := pow_ne_zero m hC1_ne
    have hsub : ((C - 1 : ℝ) : ℂ) = (C : ℂ) - 1 := by push_cast; ring
    rw [hsub]; field_simp [hC_ne, hC1_ne, hpne]
  have hp_bd : ∀ m, ‖p (m + 1)‖ ≤ (‖p m‖ + C * ‖r m‖) / (C + 1) := fun m ↦ by
    rw [hp_rec m, norm_div, norm_mul, hnorm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hC1pos.le]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans_eq ?_) hC1pos.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCpos.le]
  have hq_bd : ∀ m, ‖q' (m + 1)‖ ≤ (‖q' m‖ + C * ‖r m‖) / (C + 1) := fun m ↦ by
    rw [hq_rec m, norm_div, norm_mul, norm_star, hnorm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hC1pos.le]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans_eq ?_) hC1pos.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCpos.le]
  have hr_bd : ∀ m, ‖r (m + 1)‖ ≤ (‖p m‖ + ‖q' m‖ + (C - 1) * ‖r m‖) / (C + 1) := fun m ↦ by
    rw [hr_rec m, norm_div, Complex.norm_real, Real.norm_of_nonneg hC1pos.le]
    refine div_le_div_of_nonneg_right ?_ hC1pos.le
    have h1 := norm_add_le (p m + q' m) (((C - 1 : ℝ) : ℂ) * r m)
    have h2 := norm_add_le (p m) (q' m)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    linarith
  have hM_anti : Antitone M := antitone_nat_of_succ_le fun m ↦ max_le
    ((hp_bd m).trans ((div_le_iff₀ hC1pos).mpr (by nlinarith [hMp m, hMr m])))
    (max_le ((hq_bd m).trans ((div_le_iff₀ hC1pos).mpr (by nlinarith [hMq m, hMr m])))
      ((hr_bd m).trans ((div_le_iff₀ hC1pos).mpr (by nlinarith [hMp m, hMq m, hMr m]))))
  set c₁ : ℝ := ‖ζ + ((C - 1 : ℝ) : ℂ)‖
  set c₂ : ℝ := ‖(C : ℂ) * (ζ + star ζ) + (((C - 1 : ℝ) : ℂ)) ^ 2‖
  set γ : ℝ := (2 * c₁ + c₂) / (C + 1) ^ 2
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_lt : γ < 1 := (div_lt_one (sq_pos_of_pos hC1pos)).mpr (by nlinarith)
  have hr_two : ∀ m, ‖r (m + 2)‖ ≤ γ * M m := fun m ↦ by
    have hr2 : r (m + 2) =
        ((ζ + ((C - 1 : ℝ) : ℂ)) * p m + (star ζ + ((C - 1 : ℝ) : ℂ)) * q' m +
          ((C : ℂ) * (ζ + star ζ) + (((C - 1 : ℝ) : ℂ)) ^ 2) * r m) /
            ((C + 1 : ℝ) : ℂ) ^ 2 := by
      rw [hr_rec (m + 1), hp_rec m, hq_rec m, hr_rec m]; field_simp [hC1_ne]; ring
    rw [hr2, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hC1pos.le,
      show γ * M m = ((2 * c₁ + c₂) * M m) / (C + 1) ^ 2 by rw [mul_div_right_comm]]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h1 := norm_add_le ((ζ + ((C - 1 : ℝ) : ℂ)) * p m + (star ζ + ((C - 1 : ℝ) : ℂ)) * q' m)
      (((C : ℂ) * (ζ + star ζ) + (((C - 1 : ℝ) : ℂ)) ^ 2) * r m)
    have h2 := norm_add_le ((ζ + ((C - 1 : ℝ) : ℂ)) * p m) ((star ζ + ((C - 1 : ℝ) : ℂ)) * q' m)
    simp only [norm_mul, hstar_add] at h1 h2
    change _ ≤ (2 * c₁ + c₂) * M m
    nlinarith [hMp m, hMq m, hMr m, norm_nonneg (ζ + ((C - 1 : ℝ) : ℂ)),
      norm_nonneg ((C : ℂ) * (ζ + star ζ) + (((C - 1 : ℝ) : ℂ)) ^ 2)]
  set β : ℝ := max ((1 + C * γ) / (C + 1)) ((2 + (C - 1) * γ) / (C + 1))
  have hβ_nn : 0 ≤ β := le_trans (by positivity) (le_max_left _ _)
  have hβ_lt : β < 1 := max_lt ((div_lt_one hC1pos).mpr (by nlinarith))
    ((div_lt_one hC1pos).mpr (by nlinarith))
  have hM_three : ∀ m, M (m + 3) ≤ β * M m := fun m ↦ by
    have hp2 : ‖p (m + 2)‖ ≤ M m := (hMp (m + 2)).trans (hM_anti (by omega))
    have hq2 : ‖q' (m + 2)‖ ≤ M m := (hMq (m + 2)).trans (hM_anti (by omega))
    have hr2 : ‖r (m + 2)‖ ≤ γ * M m := hr_two m
    refine max_le ?_ (max_le ?_ ?_)
    · exact ((hp_bd (m + 2)).trans (by
        rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right (by nlinarith) hC1pos.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hMnn m))
    · exact ((hq_bd (m + 2)).trans (by
        rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right (by nlinarith) hC1pos.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hMnn m))
    · exact ((hr_bd (m + 2)).trans (by
        rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right (by nlinarith) hC1pos.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hMnn m))
  have hM_mul3 : ∀ t : ℕ, M (3 * t) ≤ β ^ t * M 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 3 * (t + 1) = 3 * t + 3 by omega, pow_succ', mul_assoc]
      exact (hM_three (3 * t)).trans (mul_le_mul_of_nonneg_left ih hβ_nn)
  have hM_zero : Filter.Tendsto M Filter.atTop (nhds 0) := by
    have hdiv3 : Filter.Tendsto (fun m : ℕ ↦ m / 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨3 * N, fun m hm ↦ by omega⟩
    have hhi : Filter.Tendsto (fun m : ℕ ↦ β ^ (m / 3) * M 0) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ_nn hβ_lt).comp hdiv3).mul_const (M 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi hMnn fun m ↦
      (hM_anti (Nat.mul_div_le m 3)).trans (hM_mul3 (m / 3))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM_zero
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have havg : (P m + Q m + R m) / (((C + 2 : ℝ) : ℂ) * ((C + 1 : ℝ) : ℂ) ^ m) =
      (p m + q' m + (C : ℂ) * r m) / ((C + 2 : ℝ) : ℂ) := by
    dsimp only [p, q', r]
    have hpne : ((C + 1 : ℝ) : ℂ) ^ m ≠ 0 := pow_ne_zero m hC1_ne
    have hC2_ne : ((C + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC2pos.ne'
    field_simp [hC_ne, hC1_ne, hC2_ne, hpne]
  rw [havg, norm_div, Complex.norm_real, Real.norm_of_nonneg hC2pos.le, div_le_iff₀ hC2pos]
  have h1 := norm_add_le (p m + q' m) ((C : ℂ) * r m)
  have h2 := norm_add_le (p m) (q' m)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCpos.le] at h1
  nlinarith [hMp m, hMq m, hMr m]

namespace FG

open _root_.FreeGroup

/-! ### 1. Signed Letter-Count Homomorphism Modulo `k` -/

section SignedCountMod

variable {α : Type*}

/-- The group homomorphism sending a word in `FreeGroup α` to the signed count of the generator `x`
modulo `k`, valued in `Multiplicative (ZMod k)`. -/
noncomputable def signedCountMod (x : α) (k : ℕ) : FreeGroup α →* Multiplicative (ZMod k) :=
  lift fun a ↦ by
    classical exact if a = x then Multiplicative.ofAdd (1 : ZMod k) else 1

/-- Definitional unfolding of `signedCountMod`. -/
lemma signedCountMod_def (x : α) (k : ℕ) :
    signedCountMod x k =
      lift fun a ↦ by
        classical exact if a = x then Multiplicative.ofAdd (1 : ZMod k) else 1 := rfl

@[simp, grind =]
theorem signedCountMod_of_self (x : α) (k : ℕ) :
    signedCountMod x k (of x) = Multiplicative.ofAdd (1 : ZMod k) := by
  classical simp [signedCountMod_def]

@[simp]
theorem signedCountMod_of_ne {x a : α} (k : ℕ) (h : a ≠ x) :
    signedCountMod x k (of a) = 1 := by
  classical simp [signedCountMod_def, h]

/-- `signedCountMod` maps `1` to `1`. -/
theorem signedCountMod_one (x : α) (k : ℕ) : signedCountMod x k 1 = 1 := _root_.map_one _

/-- `signedCountMod` preserves multiplication. -/
theorem signedCountMod_mul (x : α) (k : ℕ) (u v : FreeGroup α) :
    signedCountMod x k (u * v) = signedCountMod x k u * signedCountMod x k v := _root_.map_mul _ u v

/-- `signedCountMod` preserves inverses. -/
theorem signedCountMod_inv (x : α) (k : ℕ) (w : FreeGroup α) :
    signedCountMod x k w⁻¹ = (signedCountMod x k w)⁻¹ := _root_.map_inv _ w

private lemma signedCountMod_mk_eq_count_sub [DecidableEq α] (x : α) (k : ℕ) (L : List (α × Bool)) :
    signedCountMod x k (mk L) =
      Multiplicative.ofAdd
        (((L.count (x, true) : ℤ) - (L.count (x, false) : ℤ) : ℤ) : ZMod k) := by
  induction L with
  | nil =>
    rw [← one_eq_mk, signedCountMod_one]
    simp [ofAdd_zero]
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    have hcons : mk ((a, b) :: t) = mk [(a, b)] * mk t := by
      rw [mul_mk, List.singleton_append]
    rw [hcons, signedCountMod_mul, ih]
    cases b with
    | true =>
      change signedCountMod x k (of a) * _ = _
      by_cases hax : a = x
      · subst hax
        rw [signedCountMod_of_self, ← ofAdd_add]
        congr 1; simp; ring
      · rw [signedCountMod_of_ne k hax, one_mul]
        congr 1; simp [hax]
    | false =>
      have hinv : mk [(a, false)] = (of a)⁻¹ := by rw [of, inv_mk_singleton]; rfl
      rw [hinv, signedCountMod_inv]
      by_cases hax : a = x
      · subst hax
        rw [signedCountMod_of_self, ← ofAdd_neg, ← ofAdd_add]
        congr 1; simp; ring
      · rw [signedCountMod_of_ne k hax, inv_one, one_mul]
        congr 1; simp [hax]

/-- The homomorphism `signedCountMod x k` evaluates a word `w` to the number of `x`
minus the number of `x⁻¹` in its reduced form modulo `k`. -/
theorem signedCountMod_eq_count_sub [DecidableEq α] (x : α) (k : ℕ) (w : FreeGroup α) :
    signedCountMod x k w =
      Multiplicative.ofAdd
        ((((reducedWord w).count (x, true) : ℤ) - ((reducedWord w).count (x, false) : ℤ) : ℤ) :
          ZMod k) := by
  simpa only [mk_reducedWord] using signedCountMod_mk_eq_count_sub x k (reducedWord w)

end SignedCountMod

/-! ### 2. Extremal Set `FG.congrOneModSet` -/

section CongrOneModSet

variable {α : Type*}

/-- The set of words in `FreeGroup α` whose signed count of `x` is congruent to `1` modulo `k`. -/
def congrOneModSet (x : α) (k : ℕ) : Set (FreeGroup α) :=
  {w : FreeGroup α | signedCountMod x k w = Multiplicative.ofAdd (1 : ZMod k)}

/-- Definitional unfolding of `congrOneModSet`. -/
lemma congrOneModSet_def (x : α) (k : ℕ) :
    congrOneModSet x k =
      {w : FreeGroup α | signedCountMod x k w = Multiplicative.ofAdd (1 : ZMod k)} := rfl

@[simp, grind =]
lemma mem_congrOneModSet_iff {x : α} {k : ℕ} {w : FreeGroup α} :
    w ∈ congrOneModSet x k ↔ signedCountMod x k w = Multiplicative.ofAdd (1 : ZMod k) := Iff.rfl

/-- Every generator `of x` belongs to `congrOneModSet x k`. -/
theorem of_mem_congrOneModSet (x : α) (k : ℕ) : of x ∈ congrOneModSet x k := by
  rw [mem_congrOneModSet_iff, signedCountMod_of_self]

/-- Membership in `congrOneModSet x k` in terms of the signed count of `x` minus `x⁻¹` in
`reducedWord w` modulo `k`. -/
theorem mem_congrOneModSet_iff_count_sub [DecidableEq α] {x : α} {k : ℕ} {w : FreeGroup α} :
    w ∈ congrOneModSet x k ↔
      ((((reducedWord w).count (x, true) : ℤ) -
        ((reducedWord w).count (x, false) : ℤ) : ℤ) : ZMod k) = 1 := by
  rw [mem_congrOneModSet_iff, signedCountMod_eq_count_sub,
    Multiplicative.ofAdd.injective.eq_iff]

private lemma congrOneModSet_eq_preimage (x : α) (k : ℕ) :
    congrOneModSet x k =
      (signedCountMod x k) ⁻¹' (Multiplicative.ofAdd '' ({(1 : ZMod k)} : Set (ZMod k))) := by
  ext w; simp

/-- For every generator `x : α` and modulus `k : ℕ`, `congrOneModSet x k` is strongly
`k`-product-free. -/
theorem isStronglyMulFree_congrOneModSet (x : α) (k : ℕ) :
    (congrOneModSet x k).IsStronglyMulFree k := by
  rw [congrOneModSet_eq_preimage]
  have hz : ({(1 : ZMod k)} : Set (ZMod k)).IsStronglySumFree k := by
    simpa only [Finset.coe_singleton] using Finset.isStronglySumFree_singleton_one_zmod k
  exact (isStronglyMulFree_ofAdd_image hz).preimage (signedCountMod x k)

/-- For every generator `x : α`, `congrOneModSet x 2` is product-free. -/
theorem isMulFree_congrOneModSet_two (x : α) : (congrOneModSet x 2).IsMulFree :=
  Set.isStronglyMulFree_two_iff.mp (isStronglyMulFree_congrOneModSet x 2)

/-- For every generator `x : α` and `k ≥ 2`,
`congrOneModSet x (Nat.leastNonDivisorPred k)` is `k`-product-free. -/
theorem isKMulFree_congrOneModSet_leastNonDivisorPred (x : α) {k : ℕ} (hk : 2 ≤ k) :
    (congrOneModSet x (Nat.leastNonDivisorPred k)).IsKMulFree k := by
  rw [congrOneModSet_eq_preimage]
  exact (isKMulFree_ofAdd_image (Set.isKSumFree_singleton_one_zmod_leastNonDivisorPred hk)).preimage
    (signedCountMod x (Nat.leastNonDivisorPred k))

end CongrOneModSet

/-! ### 3. Exact Upper Asymptotic Density `1 / k` -/

section UpperLayerDensity

private lemma list_eq_replicate_of_isReduced_subsingleton {α : Type*} [Subsingleton α] (x : α)
    {L : List (α × Bool)} (hred : IsReduced L) (hne : L ≠ []) :
    L = List.replicate L.length (x, (L.head hne).2) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons p t ih =>
    cases t with
    | nil => rcases p with ⟨a, b⟩; simp [Subsingleton.elim a x]
    | cons q t' =>
      have hpq : p = q := by
        rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
        have h1 : a₁ = a₂ := Subsingleton.elim a₁ a₂
        exact Prod.ext h1 ((isReduced_cons_cons.mp hred).1 h1)
      subst hpq
      have htail := ih (isReduced_cons_cons.mp hred).2 (List.cons_ne_nil p t')
      rcases p with ⟨a, b⟩
      simp only [List.length_cons, List.head_cons, List.replicate_succ] at htail ⊢
      exact congrArg₂ List.cons (Prod.ext (Subsingleton.elim a x) rfl) htail

private lemma sphereSet_succ_of_subsingleton {α : Type*} [Subsingleton α] (x : α) (m : ℕ) :
    sphereSet α (m + 1) = {of x ^ (m + 1), (of x)⁻¹ ^ (m + 1)} := by
  classical
  ext w; simp only [mem_sphereSet_iff, wordLen_eq_length_toWord, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hlen
    have hne : w.toWord ≠ [] := fun h ↦ by simp [h] at hlen
    have hrep := list_eq_replicate_of_isReduced_subsingleton x isReduced_toWord hne
    rw [hlen] at hrep
    cases hb : (w.toWord.head hne).2 with
    | true =>
      left; exact toWord_injective (by rw [hrep, hb, toWord_of_pow])
    | false =>
      right; apply toWord_injective
      rw [hrep, hb, inv_pow, toWord_inv, toWord_of_pow]
      simp [invRev, List.map_replicate, List.reverse_replicate]
  · rintro (rfl | rfl)
    · simp [toWord_of_pow]
    · simp [inv_pow, toWord_inv, toWord_of_pow, invRev_length]

private lemma upperLayerDensity_congrOneModSet_subsingleton {α : Type*} [Finite α]
    [Subsingleton α] (x : α) {k : ℕ} (hk : 2 ≤ k) :
    upperLayerDensity (congrOneModSet x k) = 1 / (k : ℝ) := by
  classical
  have : Nonempty α := ⟨x⟩
  have : NeZero k := ⟨by omega⟩
  let _ := Fintype.ofFinite α
  have hcard1 : Fintype.card α = 1 := Fintype.card_eq_one_iff.mpr ⟨x, fun a ↦ Subsingleton.elim a x⟩
  have hsphere : ∀ m : ℕ, 1 ≤ m →
      (layerMeasure α).real (congrOneModSet x k ∩ sphereSet α m) =
        (if (m : ZMod k) = 1 then (1 / 2 : ℝ) else 0) +
          (if (m : ZMod k) = -1 then (1 / 2 : ℝ) else 0) := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hne : of x ^ (r + 1) ≠ (of x)⁻¹ ^ (r + 1) := fun heq ↦ by
      have htw := congrArg toWord heq
      rw [toWord_of_pow, inv_pow, toWord_inv, toWord_of_pow] at htw
      simp [invRev, List.map_replicate, List.reverse_replicate] at htw
    have hcardS : Nat.card (sphereSet α (r + 1)) = 2 := by
      rw [natCard_sphereSet_succ, hcard1]; simp
    have hmeas_sing : ∀ w : FreeGroup α, w ∈ sphereSet α (r + 1) →
        (layerMeasure α).real {w} = (1 / 2 : ℝ) := fun w hw ↦ by
      rw [layerMeasure_real_singleton, mem_sphereSet_iff.mp hw, hcardS]; norm_num
    have hpow_mem : of x ^ (r + 1) ∈ congrOneModSet x k ↔ ((r + 1 : ℕ) : ZMod k) = 1 := by
      rw [mem_congrOneModSet_iff, map_pow, signedCountMod_of_self, ← ofAdd_nsmul,
        Multiplicative.ofAdd.injective.eq_iff, nsmul_one]
    have hinv_mem : (of x)⁻¹ ^ (r + 1) ∈ congrOneModSet x k ↔ ((r + 1 : ℕ) : ZMod k) = -1 := by
      rw [mem_congrOneModSet_iff, map_pow, signedCountMod_inv, signedCountMod_of_self,
        ← ofAdd_neg, ← ofAdd_nsmul, Multiplicative.ofAdd.injective.eq_iff, smul_neg, nsmul_one,
        neg_eq_iff_eq_neg]
    have hdecomp : congrOneModSet x k ∩ sphereSet α (r + 1) =
        (congrOneModSet x k ∩ {of x ^ (r + 1)}) ∪ (congrOneModSet x k ∩ {(of x)⁻¹ ^ (r + 1)}) := by
      rw [sphereSet_succ_of_subsingleton x r, Set.insert_eq, Set.inter_union_distrib_left]
    have hdisj : Disjoint (congrOneModSet x k ∩ {of x ^ (r + 1)})
        (congrOneModSet x k ∩ {(of x)⁻¹ ^ (r + 1)}) :=
      (Set.disjoint_singleton.mpr hne).mono Set.inter_subset_right Set.inter_subset_right
    have hsing_meas : ∀ (w : FreeGroup α) (P : Prop) [Decidable P],
        w ∈ sphereSet α (r + 1) → (w ∈ congrOneModSet x k ↔ P) →
        (layerMeasure α).real (congrOneModSet x k ∩ {w}) = if P then (1 / 2 : ℝ) else 0 := by
      intro w P _ hw hiff
      by_cases hP : P
      · simp only [hP, ↓reduceIte]
        rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (hiff.mpr hP)), hmeas_sing w hw]
      · simp only [hP, ↓reduceIte]
        rw [Set.inter_singleton_eq_empty.mpr (fun hm' ↦ hP (hiff.mp hm'))]; simp
    rw [hdecomp, layerMeasure_real_union hdisj
      ((Set.finite_singleton _).subset Set.inter_subset_right)
      ((Set.finite_singleton _).subset Set.inter_subset_right),
      hsing_meas _ _ (by rw [sphereSet_succ_of_subsingleton x r]; exact Or.inl rfl) hpow_mem,
      hsing_meas _ _ (by rw [sphereSet_succ_of_subsingleton x r]; exact Or.inr rfl) hinv_mem]
  rw [upperLayerDensity_eq_limsup_Icc]
  refine Filter.Tendsto.limsup_eq ?_
  have hsum_eq : ∀ n : ℕ,
      (∑ i ∈ Finset.Icc 1 n, (layerMeasure α).real (congrOneModSet x k ∩ sphereSet α i)) / (n : ℝ) =
        (1 / 2 : ℝ) *
          ((((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = 1).card : ℝ) / (n : ℝ)) +
        (1 / 2 : ℝ) *
          ((((Finset.Icc 1 n).filter fun m : ℕ ↦ (m : ZMod k) = -1).card : ℝ) / (n : ℝ)) := by
    intro n
    have hcongr : ∑ i ∈ Finset.Icc 1 n,
        (layerMeasure α).real (congrOneModSet x k ∩ sphereSet α i) =
        ∑ i ∈ Finset.Icc 1 n,
          ((if (i : ZMod k) = 1 then (1 / 2 : ℝ) else 0) +
            (if (i : ZMod k) = -1 then (1 / 2 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun i hi ↦ hsphere i (Finset.mem_Icc.mp hi).1
    rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  simp_rw [hsum_eq]
  have hlim := ((tendsto_card_filter_Icc_zmod_div k (1 : ZMod k)).const_mul (1 / 2 : ℝ)).add
    ((tendsto_card_filter_Icc_zmod_div k (-1 : ZMod k)).const_mul (1 / 2 : ℝ))
  have hval : (1 / 2 : ℝ) * (1 / (k : ℝ)) + (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (k : ℝ) := by ring
  rwa [hval] at hlim

private lemma lastFinset_succ_eq_image {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (a : α × Bool) :
    (wordSphereFinset α (m + 2)).filter (fun w ↦ w.toWord.getLast? = some a) =
      ((wordSphereFinset α (m + 1)).filter
        fun w ↦ w.toWord.getLast? ≠ some (a.1, !a.2)).image (fun w ↦ w * mk [a]) := by
  ext w'
  simp only [Finset.mem_filter, mem_wordSphereFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨hlen, hlast⟩
    have hne : w'.toWord ≠ [] := fun h ↦ by simp [h] at hlen
    have hget : w'.toWord.getLast hne = a := by
      have := List.getLast?_eq_some_getLast hne; rw [hlast] at this
      exact Option.some.inj this.symm
    set l := w'.toWord.dropLast
    have hsplit : l ++ [a] = w'.toWord := hget ▸ List.dropLast_append_getLast hne
    have hl_red : IsReduced l := isReduced_toWord.infix (List.dropLast_prefix _).isInfix
    have hl_len : l.length = m + 1 := by
      have := congrArg List.length hsplit; simp at this; omega
    refine ⟨mk l, ⟨by rw [toWord_mk, hl_red.reduce_eq, hl_len], ?_⟩,
      by rw [mul_mk, hsplit, mk_toWord]⟩
    rw [toWord_mk, hl_red.reduce_eq]
    intro hbad
    have hchain := (List.isChain_append.1 (hsplit ▸ isReduced_toWord (x := w'))).2.2
    have hb : (a.1, !a.2).2 = a.2 :=
      hchain (a.1, !a.2) (Option.mem_def.mpr hbad) a (by simp) rfl
    cases h : a.2 <;> simp [h] at hb
  · rintro ⟨w, ⟨hw_len, hw_last⟩, rfl⟩
    rw [toWord_mul_mk_eq a.1 a.2 w, ite_eq_right_iff.mpr fun h ↦ (hw_last h).elim,
      List.concat_eq_append]
    exact ⟨by simp [hw_len], by simp⟩

private lemma tendsto_sphere_char_avg_zero {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) (x : α) {k j : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j < k) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (∑ w ∈ wordSphereFinset α (m + 1),
          (primRoot k ^ j) ^ (signedCountMod x k w).toAdd.val) /
            ((wordSphereFinset α (m + 1)).card : ℂ))
      Filter.atTop (nhds 0) := by
  have : Fact (1 < k) := ⟨hk⟩
  set ζ : ℂ := primRoot k ^ j
  have hnorm : ‖ζ‖ = 1 := by rw [norm_pow, norm_primRoot, one_pow]
  have hne : ζ ≠ 1 := primRoot_pow_ne_one hj1 hjk
  have hpowk : ζ ^ k = 1 := by
    rw [← pow_mul, mul_comm j k, pow_mul, primRoot_pow_k (by omega), one_pow]
  have hstar_eq_inv : star ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_right <| by
    rw [Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  let χ : FreeGroup α → ℂ := fun w ↦ ζ ^ (signedCountMod x k w).toAdd.val
  have hpow_mod : ∀ n : ℕ, ζ ^ (n % k) = ζ ^ n := fun n ↦ by
    conv_rhs => rw [(Nat.div_add_mod n k).symm, pow_add, pow_mul, hpowk, one_pow, one_mul]
  have hχ_mul : ∀ u v : FreeGroup α, χ (u * v) = χ u * χ v := fun u v ↦ by
    dsimp only [χ]; rw [signedCountMod_mul, toAdd_mul, ZMod.val_add, hpow_mod, pow_add]
  have hχ_x_true : χ (mk [(x, true)]) = ζ := by
    change ζ ^ (signedCountMod x k (of x)).toAdd.val = ζ
    rw [signedCountMod_of_self, toAdd_ofAdd, ZMod.val_one, pow_one]
  have hχ_x_false : χ (mk [(x, false)]) = star ζ := by
    have hinv : mk [(x, false)] = (of x)⁻¹ := by rw [of, inv_mk_singleton]; rfl
    have h1 : χ (of x) * χ (of x)⁻¹ = 1 := by
      rw [← hχ_mul, mul_inv_cancel]
      dsimp only [χ]; rw [signedCountMod_one, toAdd_one, ZMod.val_zero, pow_zero]
    rw [hinv, hstar_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by simpa [of, hχ_x_true] using h1)
  have hχ_other : ∀ a : α × Bool, a.1 ≠ x → χ (mk [a]) = 1 := by
    rintro ⟨a, b⟩ ha; dsimp only [χ]
    cases b with
    | true =>
      change ζ ^ (signedCountMod x k (of a)).toAdd.val = 1
      rw [signedCountMod_of_ne k ha, toAdd_one, ZMod.val_zero, pow_zero]
    | false =>
      have hinv : mk [(a, false)] = (of a)⁻¹ := by rw [of, inv_mk_singleton]; rfl
      rw [hinv, signedCountMod_inv, signedCountMod_of_ne k ha, inv_one, toAdd_one,
        ZMod.val_zero, pow_zero]
  let F : ℕ → α × Bool → ℂ := fun m a ↦
    ∑ w ∈ (wordSphereFinset α (m + 1)).filter (fun w ↦ w.toWord.getLast? = some a), χ w
  let T : ℕ → ℂ := fun m ↦ ∑ w ∈ wordSphereFinset α (m + 1), χ w
  have hT_eq : ∀ m : ℕ, T m = ∑ a : α × Bool, F m a := fun m ↦ by
    dsimp only [T, F]
    have hbi : wordSphereFinset α (m + 1) =
        (Finset.univ : Finset (α × Bool)).biUnion fun a ↦
          (wordSphereFinset α (m + 1)).filter fun w ↦ w.toWord.getLast? = some a := by
      ext w; simp only [mem_wordSphereFinset_iff, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_filter, true_and]
      refine ⟨fun hlen ↦ ?_, fun ⟨_, hlen, _⟩ ↦ hlen⟩
      have hne : w.toWord ≠ [] := fun h ↦ by simp [h] at hlen
      exact ⟨w.toWord.getLast hne, hlen, List.getLast?_eq_some_getLast hne⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (α × Bool)) : Set (α × Bool))
        (fun a ↦ (wordSphereFinset α (m + 1)).filter fun w ↦ w.toWord.getLast? = some a) := by
      intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw₁ hw₂
      simp only [Finset.mem_filter] at hw₁ hw₂
      exact hne (Option.some.inj (hw₁.2.symm.trans hw₂.2))
    conv_lhs => rw [hbi]; exact Finset.sum_biUnion hdisj
  have hF_rec : ∀ m a, F (m + 1) a = χ (mk [a]) * (T m - F m (a.1, !a.2)) := fun m a ↦ by
    dsimp only [F]
    rw [lastFinset_succ_eq_image m a, Finset.sum_image (fun _ _ _ _ h ↦ mul_right_cancel h)]
    have hmul : ∀ w ∈ (wordSphereFinset α (m + 1)).filter
        (fun w ↦ w.toWord.getLast? ≠ some (a.1, !a.2)),
        χ (w * mk [a]) = χ (mk [a]) * χ w := fun w _ ↦ by rw [hχ_mul, mul_comm]
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]; congr 1
    have hadd := Finset.sum_filter_add_sum_filter_not (wordSphereFinset α (m + 1))
      (fun w ↦ w.toWord.getLast? = some (a.1, !a.2)) χ
    dsimp only [T]; linear_combination hadd
  let others : Finset (α × Bool) := Finset.univ.filter fun a : α × Bool ↦ a.1 ≠ x
  let P : ℕ → ℂ := fun m ↦ F m (x, true)
  let Q : ℕ → ℂ := fun m ↦ F m (x, false)
  let R : ℕ → ℂ := fun m ↦ ∑ a ∈ others, F m a
  have hcard_others : others.card = 2 * Fintype.card α - 2 := by
    have hcomp : others = Finset.univ \ {(x, true), (x, false)} := by
      ext ⟨a, b⟩; cases b <;> simp [others]
    have hpair : ({(x, true), (x, false)} : Finset (α × Bool)).card = 2 := by
      rw [Finset.card_pair]; simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, hpair, mul_comm]
  have hT_split : ∀ m, T m = P m + Q m + R m := fun m ↦ by
    rw [hT_eq m]
    have huniv : (Finset.univ : Finset (α × Bool)) =
        insert (x, true) (insert (x, false) others) := by
      ext ⟨a, b⟩; cases b <;> by_cases h : a = x <;> simp [others, h]
    rw [huniv, Finset.sum_insert (by simp [others]), Finset.sum_insert (by simp [others])]
    dsimp only [P, Q, R]; ring
  set C : ℝ := ((2 * Fintype.card α - 2 : ℕ) : ℝ)
  have hC : 2 ≤ C := by dsimp only [C]; exact_mod_cast (show 2 ≤ 2 * Fintype.card α - 2 by omega)
  have hP_rec : ∀ m, P (m + 1) = ζ * (P m + R m) := fun m ↦ by
    dsimp only [P]; rw [hF_rec m (x, true), hχ_x_true, hT_split m, Bool.not_true]
    dsimp only [P, Q, R]; ring
  have hQ_rec : ∀ m, Q (m + 1) = star ζ * (Q m + R m) := fun m ↦ by
    dsimp only [Q]; rw [hF_rec m (x, false), hχ_x_false, hT_split m, Bool.not_false]
    dsimp only [P, Q, R]; ring
  have hR_rec : ∀ m, R (m + 1) = (C : ℂ) * (P m + Q m) + ((C : ℂ) - 1) * R m := fun m ↦ by
    dsimp only [R]
    have hterm : ∀ a ∈ others, F (m + 1) a = T m - F m (a.1, !a.2) := fun a ha ↦ by
      rw [hF_rec m a, hχ_other a (Finset.mem_filter.mp ha).2, one_mul]
    have hbij : ∑ a ∈ others, F m (a.1, !a.2) = ∑ a ∈ others, F m a := by
      refine Finset.sum_bij (fun a _ ↦ (a.1, !a.2)) (fun _ ha ↦ by simpa [others] using ha)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ ?_) (fun ⟨a, b⟩ ha ↦ ⟨(a, !b), by simpa [others] using ha,
          by simp⟩) (fun _ _ ↦ rfl)
      simp only [Prod.mk.injEq, Bool.not_inj_iff] at h; exact Prod.ext h.1 h.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard_others, hbij, hT_split m]
    dsimp only [P, Q, R, C]; push_cast; ring
  have hlim := tendsto_zero_of_three_step_recurrence hC hnorm hne hP_rec hQ_rec hR_rec
  have hfun : (fun m : ℕ ↦ (∑ w ∈ wordSphereFinset α (m + 1),
      ζ ^ (signedCountMod x k w).toAdd.val) / ((wordSphereFinset α (m + 1)).card : ℂ)) =
      fun m : ℕ ↦ (P m + Q m + R m) / (((C + 2 : ℝ) : ℂ) * ((C + 1 : ℝ) : ℂ) ^ m) := by
    funext m
    change T m / ((wordSphereFinset α (m + 1)).card : ℂ) = _
    rw [hT_split m, card_wordSphereFinset_succ]; congr 1
    have h2q : C + 2 = (2 * Fintype.card α : ℝ) := by
      dsimp only [C]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2q1 : C + 1 = ((2 * Fintype.card α - 1 : ℕ) : ℝ) := by
      dsimp only [C]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2q, h2q1]; push_cast; rfl
  rwa [hfun]

private lemma layerMeasure_real_congrOneModSet_sphereSet_fourier {α : Type*} [Fintype α]
    [DecidableEq α] (hq : 2 ≤ Fintype.card α) (x : α) {k : ℕ} [NeZero k] (hk : 2 ≤ k) (m : ℕ) :
    (((layerMeasure α).real (congrOneModSet x k ∩ sphereSet α (m + 1)) : ℝ) : ℂ) =
      1 / (k : ℂ) + (1 / (k : ℂ)) * ∑ j ∈ Finset.Ico 1 k,
        (primRoot k ^ j)⁻¹ *
          ((∑ w ∈ wordSphereFinset α (m + 1),
            (primRoot k ^ j) ^ (signedCountMod x k w).toAdd.val) /
              ((wordSphereFinset α (m + 1)).card : ℂ)) := by
  classical
  have : Fact (1 < k) := ⟨hk⟩
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S := wordSphereFinset α (m + 1)
  have hS_coe : (S : Set (FreeGroup α)) = sphereSet α (m + 1) := by
    rw [sphereSet_eq_wordSphere, coe_wordSphereFinset]
  have hS_pos : 0 < S.card := by
    rw [card_wordSphereFinset_succ]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hS_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  have hfin : (congrOneModSet x k ∩ sphereSet α (m + 1)).Finite :=
    (finite_sphereSet α (m + 1)).subset Set.inter_subset_right
  have htoF : hfin.toFinset = S.filter (fun w ↦ w ∈ congrOneModSet x k) := by
    ext w; simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.mem_filter,
      ← hS_coe, Finset.mem_coe, and_comm]
  have hcard_eq : Nat.card (sphereSet α (m + 1)) = S.card := by
    rw [← hS_coe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hmeasR : (layerMeasure α).real (congrOneModSet x k ∩ sphereSet α (m + 1)) =
      ((S.filter fun w ↦ w ∈ congrOneModSet x k).card : ℝ) / (S.card : ℝ) := by
    rw [layerMeasure_real_eq_sum_toFinset hfin, htoF]
    have hterm : ∀ w ∈ S.filter (fun w ↦ w ∈ congrOneModSet x k),
        (layerMeasure α).real {w} = (S.card : ℝ)⁻¹ := fun w hw ↦ by
      rw [layerMeasure_real_singleton,
        show (wordLen w) = m + 1 from mem_sphereSet_iff.mp
          (hS_coe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hw).1), hcard_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hind : ((S.filter fun w ↦ w ∈ congrOneModSet x k).card : ℂ) =
      (1 / (k : ℂ)) * ∑ j ∈ Finset.range k,
        (primRoot k ^ j)⁻¹ *
          ∑ w ∈ S, (primRoot k ^ j) ^ (signedCountMod x k w).toAdd.val := by
    have h1 : ((S.filter fun w ↦ w ∈ congrOneModSet x k).card : ℂ) =
        ∑ w ∈ S, if (signedCountMod x k w).toAdd.val = 1 then (1 : ℂ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp only [Finset.mem_filter, mem_congrOneModSet_iff, and_congr_right_iff]
      intro _; refine ⟨fun h ↦ by rw [h, toAdd_ofAdd, ZMod.val_one], fun h ↦ ?_⟩
      apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd]
      exact ZMod.val_injective k (by rw [h, ZMod.val_one])
    have h2 : ∀ w ∈ S, (if (signedCountMod x k w).toAdd.val = 1 then (1 : ℂ) else 0) =
        (1 / (k : ℂ)) * ∑ j ∈ Finset.range k,
          (primRoot k ^ j)⁻¹ * (primRoot k ^ j) ^ (signedCountMod x k w).toAdd.val := fun w _ ↦ by
      rw [primRoot_orthogonality hk (ZMod.val_lt _)]; split_ifs <;> simp [hkC]
    rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
  have hrange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hmeasR, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, hind,
    hrange, Finset.sum_insert (by simp)]
  simp only [pow_zero, inv_one, one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [mul_add, add_div, mul_div_assoc, div_self hS_ne, mul_one, mul_div_assoc,
    div_eq_mul_inv (∑ j ∈ Finset.Ico 1 k, _), Finset.sum_mul]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← div_eq_mul_inv, mul_div_assoc]

private lemma upperLayerDensity_congrOneModSet_two_le {α : Type*} [Finite α]
    (x : α) {k : ℕ} (hk : 2 ≤ k) (hcard : 2 ≤ Nat.card α) :
    upperLayerDensity (congrOneModSet x k) = 1 / (k : ℝ) := by
  classical
  have : Nonempty α := ⟨x⟩
  have : NeZero k := ⟨by omega⟩
  let _ := Fintype.ofFinite α
  have hq : 2 ≤ Fintype.card α := by rwa [Nat.card_eq_fintype_card] at hcard
  have hsum_zero : Filter.Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.Ico 1 k,
        (primRoot k ^ j)⁻¹ *
          ((∑ w ∈ wordSphereFinset α (m + 1),
            (primRoot k ^ j) ^ (signedCountMod x k w).toAdd.val) /
              ((wordSphereFinset α (m + 1)).card : ℂ)))
      Filter.atTop (nhds 0) := by
    rw [← Finset.sum_const_zero (s := Finset.Ico 1 k)]
    exact tendsto_finsetSum (Finset.Ico 1 k) fun j hj ↦ by
      have hj' := Finset.mem_Ico.mp hj
      simpa using (tendsto_sphere_char_avg_zero hq x hk hj'.1 hj'.2).const_mul (primRoot k ^ j)⁻¹
  have hsphere_limC : Filter.Tendsto
      (fun m : ℕ ↦
        (((layerMeasure α).real (congrOneModSet x k ∩ sphereSet α (m + 1)) : ℝ) : ℂ))
      Filter.atTop (nhds (1 / (k : ℂ))) := by
    simp_rw [layerMeasure_real_congrOneModSet_sphereSet_fourier hq x hk]
    simpa using tendsto_const_nhds.add (hsum_zero.const_mul (1 / (k : ℂ)))
  have hsphere_lim : Filter.Tendsto
      (fun m : ℕ ↦ (layerMeasure α).real (congrOneModSet x k ∩ sphereSet α (m + 1)))
      Filter.atTop (nhds (1 / (k : ℝ))) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hsphere_limC
    simpa [Function.comp_def, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_div] using hre
  rw [upperLayerDensity_eq_limsup_Icc]
  refine Filter.Tendsto.limsup_eq ?_
  have hces := hsphere_lim.cesaro
  have hcongr : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (layerMeasure α).real (congrOneModSet x k ∩ sphereSet α (i + 1))) =
      fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n,
        (layerMeasure α).real (congrOneModSet x k ∩ sphereSet α i)) / (n : ℝ) := by
    funext n; rw [div_eq_inv_mul]; congr 1
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj
                     exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  rwa [hcongr] at hces

/-- **Tightness density theorem**: for any finite alphabet `α`, generator `x : α`, and modulus
`k ≥ 2`, the strongly `k`-product-free set `congrOneModSet x k` has exact upper
asymptotic density `1 / k`. -/
theorem upperLayerDensity_congrOneModSet {α : Type*} [Finite α] (x : α) {k : ℕ} (hk : 2 ≤ k) :
    upperLayerDensity (congrOneModSet x k) = 1 / (k : ℝ) := by
  by_cases hcard : 2 ≤ Nat.card α
  · exact upperLayerDensity_congrOneModSet_two_le x hk hcard
  · have : Nonempty α := ⟨x⟩
    have h1 : Nat.card α = 1 := by have hpos : 0 < Nat.card α := Nat.card_pos; omega
    have : Subsingleton α := (Nat.card_eq_one_iff_unique.mp h1).1
    exact upperLayerDensity_congrOneModSet_subsingleton x hk

/-- Tightness at `k = 2`: the product-free set `congrOneModSet x 2` has exact upper
asymptotic density `1 / 2`. -/
theorem upperLayerDensity_congrOneModSet_two {α : Type*} [Finite α] (x : α) :
    upperLayerDensity (congrOneModSet x 2) = 1 / 2 := by
  simpa using upperLayerDensity_congrOneModSet x (k := 2) le_rfl

/-- Tightness at the Łuczak–Schoen threshold `Nat.leastNonDivisorPred k`: for every `k ≥ 2`, the
`k`-product-free set `congrOneModSet x (Nat.leastNonDivisorPred k)` has exact upper
asymptotic density `1 / Nat.leastNonDivisorPred k`. -/
theorem upperLayerDensity_congrOneModSet_leastNonDivisorPred {α : Type*} [Finite α]
    (x : α) {k : ℕ} (hk : 2 ≤ k) :
    upperLayerDensity (congrOneModSet x (Nat.leastNonDivisorPred k)) =
      1 / (Nat.leastNonDivisorPred k : ℝ) :=
  upperLayerDensity_congrOneModSet x (Nat.two_le_leastNonDivisorPred hk)

/-- Unconditional non-degenerate joint-hypothesis witness on `FreeGroup (Fin 2)` for the
tightness construction `congrOneModSet` (Section 1, following ). -/
theorem nonvacuity_congrOneModSet {k : ℕ} (hk : 2 ≤ k) :
    let x : Fin 2 := 0
    let S : Set (FreeGroup (Fin 2)) := congrOneModSet x k
    2 ≤ Nat.card (Fin 2) ∧
      S.Nonempty ∧
      S.IsStronglyMulFree k ∧
      upperLayerDensity S = 1 / (k : ℝ) := by
  intro x S
  exact ⟨by simp, ⟨of x, of_mem_congrOneModSet x k⟩, isStronglyMulFree_congrOneModSet x k,
    upperLayerDensity_congrOneModSet x hk⟩

end UpperLayerDensity

end FG

end Papers.arxiv_2302_03748
