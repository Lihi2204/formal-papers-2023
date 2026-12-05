module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Weight
public import Papers.lipics_itcs_2023_84.Conjectures
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Influence and `L_∞` Convex-Hull Examples (Examples 34–35)

This module formalizes Examples 34 and 35 from Section 5 of "Fractional Certificates for Bounded
Functions" (`lipics-itcs-2023-84`):

* **Example 34** (`example34_subcubes`): subcubes `x_0 = 0` and `y_0 = 1` have `Inf_∞ = 1` and
  `d_∞(x, conv(Y)) = 1`.
* **Example 35** (`example35_hamming_balls`): complementary Hamming balls `|x| ≤ n/2 - √n` and
  `|y| ≥ n/2 + √n` (`n ≥ 4`) have density `≥ exp(-280)`, `Inf_∞ ≤ exp(320) / √n`, interior point
  `0^n` at `d_∞ > 1/2`, and boundary points at `d_∞ ≤ 6 / √n`.
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators

/-! ## Example 34: Complementary Subcubes -/

/-- **Example 34**: For `0 < n`, the half-cubes `X = {x | x 0 = false}` and `Y = {y | y 0 = true}`
are nonempty, have `maxInfSet X = 1` and `maxInfSet Y = 1`, and satisfy `d_∞(x, conv(Y)) = 1`
for every `x ∈ X`. -/
theorem example34_subcubes {n : ℕ} (hn : 0 < n) :
    let i₀ : Fin n := ⟨0, hn⟩
    let X : Finset (BitString n) := subcube {i₀} (fun _ => false)
    let Y : Finset (BitString n) := subcube {i₀} (fun _ => true)
    X.Nonempty ∧ Y.Nonempty ∧
      infSet X i₀ = 1 ∧ (∀ i : Fin n, i ≠ i₀ → infSet X i = 0) ∧ maxInfSet X = 1 ∧
      infSet Y i₀ = 1 ∧ (∀ i : Fin n, i ≠ i₀ → infSet Y i = 0) ∧ maxInfSet Y = 1 ∧
      ∀ x ∈ X, lInftyDistConv x Y = 1 := by
  classical
  dsimp only
  let i₀ : Fin n := ⟨0, hn⟩
  let X : Finset (BitString n) := subcube {i₀} (fun _ => false)
  let Y : Finset (BitString n) := subcube {i₀} (fun _ => true)
  have hXne : X.Nonempty := subcube_nonempty _ _
  have hYne : Y.Nonempty := subcube_nonempty _ _
  have hmemX : ∀ x : BitString n, x ∈ X ↔ x i₀ = false := fun x => by simp [X]
  have hmemY : ∀ y : BitString n, y ∈ Y ↔ y i₀ = true := fun y => by simp [Y]
  have hinfX0 : infSet X i₀ = 1 := by
    rw [infSet_eq_of_nonempty hXne]
    have hfilt : X.filter (fun x => Function.update x i₀ (!x i₀) ∉ X) = X := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      rw [hmemX] at hx ⊢
      simp [hx]
    rw [hfilt]
    have hpos : (#X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hXne).ne'
    exact div_self hpos
  have hinfXi : ∀ i : Fin n, i ≠ i₀ → infSet X i = 0 := by
    intro i hi
    rw [infSet_eq_of_nonempty hXne]
    have hfilt : X.filter (fun x => Function.update x i (!x i) ∉ X) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hx
      rw [hmemX] at hx ⊢
      simp [hi.symm, hx]
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
  have hmaxX : maxInfSet X = 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxInfSet_le_iff hn]
      intro i
      by_cases h : i = i₀
      · subst h; rw [hinfX0]
      · rw [hinfXi i h]; norm_num
    · rw [← hinfX0]
      exact infSet_le_maxInfSet X i₀
  have hinfY0 : infSet Y i₀ = 1 := by
    rw [infSet_eq_of_nonempty hYne]
    have hfilt : Y.filter (fun y => Function.update y i₀ (!y i₀) ∉ Y) = Y := by
      ext y
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hy
      rw [hmemY] at hy ⊢
      simp [hy]
    rw [hfilt]
    have hpos : (#Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hYne).ne'
    exact div_self hpos
  have hinfYi : ∀ i : Fin n, i ≠ i₀ → infSet Y i = 0 := by
    intro i hi
    rw [infSet_eq_of_nonempty hYne]
    have hfilt : Y.filter (fun y => Function.update y i (!y i) ∉ Y) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hy
      rw [hmemY] at hy ⊢
      simp [hi.symm, hy]
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
  have hmaxY : maxInfSet Y = 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxInfSet_le_iff hn]
      intro i
      by_cases h : i = i₀
      · subst h; rw [hinfY0]
      · rw [hinfYi i h]; norm_num
    · rw [← hinfY0]
      exact infSet_le_maxInfSet Y i₀
  refine ⟨hXne, hYne, hinfX0, hinfXi, hmaxX, hinfY0, hinfYi, hmaxY, fun x hx => ?_⟩
  let K := convexHull ℝ (bitVec '' (Y : Set (BitString n)))
  have hK : K.Nonempty := ⟨bitVec (fun _ => true), subset_convexHull _ _
    ⟨fun _ => true, (hmemY _).mpr rfl, rfl⟩⟩
  have : Nonempty K := hK.to_subtype
  have hconv1 : ∀ u ∈ K, u i₀ = 1 := by
    have hsub : K ⊆ {u : Fin n → ℝ | u i₀ = 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        simp [bitVec_apply, (hmemY y).mp hy]
      · intro u hu v hv a b _ _ hab
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
        rw [hu, hv]
        linarith
    exact fun u hu => hsub hu
  refine le_antisymm ?_ ?_
  · have hy0 : bitVec (fun _ => true) ∈ K :=
      subset_convexHull _ _ ⟨fun _ => true, (hmemY _).mpr rfl, rfl⟩
    have hnorm : ‖bitVec x - bitVec (fun _ => true)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      cases hx' : x i <;> simp [bitVec_apply, hx']
    have hbdd : BddBelow (Set.range fun y : K => ‖bitVec x - y.1‖) :=
      ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩
    exact (ciInf_le hbdd ⟨bitVec (fun _ => true), hy0⟩).trans hnorm
  · refine le_ciInf fun ⟨u, hu⟩ => ?_
    have hci := norm_le_pi_norm (bitVec x - u) i₀
    have hxi : bitVec x i₀ = 0 := by simp [bitVec_apply, (hmemX x).mp hx]
    have hui : u i₀ = 1 := hconv1 u hu
    have h1 : ‖(bitVec x - u) i₀‖ = 1 := by
      simp only [Pi.sub_apply, hxi, hui, zero_sub, Real.norm_eq_abs, abs_neg, abs_one]
    exact h1.symm.le.trans hci

/-! ## Example 35: Complementary Hamming Balls -/

/-- The lower Hamming ball `{x : {0, 1}^n | weight x ≤ n/2 - √n}`. -/
@[expose] noncomputable def hammingBallLow (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun x => (weight x : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n

/-- The upper Hamming ball `{y : {0, 1}^n | n/2 + √n ≤ weight y}`. -/
@[expose] noncomputable def hammingBallHigh (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun y => (n : ℝ) / 2 + Real.sqrt n ≤ (weight y : ℝ)

private theorem card_hammingBallHigh_eq_low (n : ℕ) :
    #(hammingBallHigh n) = #(hammingBallLow n) := by
  refine Finset.card_bij (fun y _ i => !y i) ?_ ?_ ?_
  · intro y hy
    simp only [hammingBallHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [hammingBallLow, Finset.mem_filter, Finset.mem_univ, true_and]
    have hwn : (weight (fun i => !y i) : ℝ) = (n : ℝ) - (weight y : ℝ) := by
      have h1 := weight_not_add y
      rw [Fintype.card_fin] at h1
      have h2 : ((weight (fun i => !y i) + weight y : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    linarith
  · intro y₁ _ y₂ _ h
    funext i
    have := congrFun h i
    simp_all
  · intro x hx
    refine ⟨fun i => !x i, ?_, ?_⟩
    · simp only [hammingBallLow, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [hammingBallHigh, Finset.mem_filter, Finset.mem_univ, true_and]
      have hwn : (weight (fun i => !x i) : ℝ) = (n : ℝ) - (weight x : ℝ) := by
        have h1 := weight_not_add x
        rw [Fintype.card_fin] at h1
        have h2 : ((weight (fun i => !x i) + weight x : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      linarith
    · funext i
      simp

private theorem expect_weight_sub_half_sq (n : ℕ) :
    𝔼 x : BitString n, ((weight x : ℝ) - (n : ℝ) / 2) ^ 2 = (n : ℝ) / 4 := by
  have hlin : ∀ x : BitString n,
      (weight x : ℝ) - (n : ℝ) / 2 = -(1 / 2 : ℝ) * ∑ i : Fin n, signVal (x i) := by
    intro x
    rw [weight_eq_sum_toNat]
    push_cast
    have hsum : ∑ i : Fin n, ((x i).toNat : ℝ) - (n : ℝ) / 2 =
        ∑ i : Fin n, (((x i).toNat : ℝ) - 1 / 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp [signVal]; norm_num
  simp_rw [hlin]
  have hsq : ∀ x : BitString n,
      (-(1 / 2 : ℝ) * ∑ i : Fin n, signVal (x i)) ^ 2 =
        (1 / 4 : ℝ) * (∑ i : Fin n, signVal (x i)) ^ 2 := fun x => by ring
  simp_rw [hsq, ← Finset.mul_expect]
  have hexp : 𝔼 x : BitString n, (∑ i : Fin n, signVal (x i)) ^ 2 = (n : ℝ) := by
    have hpow : ∀ x : BitString n, (∑ i : Fin n, signVal (x i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, signVal (x i) * signVal (x j) := fun x => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hpow, Finset.expect_sum_comm]
    have hdiag : ∀ i j : Fin n,
        𝔼 x : BitString n, signVal (x i) * signVal (x j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      split_ifs with hij
      · subst hij
        simp_rw [signVal_mul_self]
        exact Finset.expect_const Finset.univ_nonempty 1
      · let e : BitString n ≃ BitString n :=
          { toFun := fun x => Function.update x i (!x i)
            invFun := fun x => Function.update x i (!x i)
            left_inv := fun x => by funext k; by_cases hk : k = i <;> simp [hk]
            right_inv := fun x => by funext k; by_cases hk : k = i <;> simp [hk] }
        have hneg : (𝔼 x : BitString n, signVal (x i) * signVal (x j)) =
            -(𝔼 x : BitString n, signVal (x i) * signVal (x j)) := by
          conv_lhs =>
            rw [← Fintype.expect_equiv e
              (fun x => signVal (e x i) * signVal (e x j))
              (fun x => signVal (x i) * signVal (x j))
              (fun _ => rfl)]
          have hpt : ∀ x : BitString n,
              signVal (e x i) * signVal (e x j) = -(signVal (x i) * signVal (x j)) := by
            intro x
            have hx1 : e x i = !x i := Function.update_self i (!x i) x
            have hx2 : e x j = x j := Function.update_of_ne (Ne.symm hij) (!x i) x
            rw [hx1, hx2]
            cases x i <;> cases x j <;> simp [signVal]
          simp_rw [hpt, Finset.expect_neg_distrib]
        linarith
    simp_rw [hdiag]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hexp]
  ring

private theorem exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hpos : 0 < 1 - u := by linarith
  have h1 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have h2 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have h3 : (1 - u)⁻¹ ≤ Real.exp (2 * u) := h1.trans h2
  have h4 := inv_anti₀ (inv_pos.mpr hpos) h3
  rw [inv_inv, ← Real.exp_neg] at h4
  simpa [neg_mul] using h4

private theorem exp_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul
      (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem choose_sub_ge_exp_mul_choose {n t : ℕ} (hn : 400 ≤ n)
    (ht : (t : ℝ) ≤ 2 * Real.sqrt n + 2) :
    Real.exp (-40) * (n.choose (n / 2) : ℝ) ≤ (n.choose (n / 2 - t) : ℝ) := by
  set m := n / 2
  have hm_ge : 200 ≤ m := by omega
  have hsqrt_ge : (20 : ℝ) ≤ Real.sqrt n := by
    have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h : Real.sqrt 400 ≤ Real.sqrt n := Real.sqrt_le_sqrt h400
    rwa [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 20 := by
    have hsq : Real.sqrt n * 20 ≤ n := by
      have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), hsqrt_ge]
    linarith
  have hm_real : (n : ℝ) / 2 - 1 / 2 ≤ (m : ℝ) := by
    have hdiv : n ≤ 2 * m + 1 := by omega
    have : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hdiv
    linarith
  have hm_gt : (t : ℝ) < (m : ℝ) := by linarith
  have ht_le_m : t ≤ m := by exact_mod_cast hm_gt.le
  have hprod : ∀ k : ℕ, k ≤ t →
      (n.choose (m - k) : ℝ) =
        (n.choose m : ℝ) * ∏ s ∈ Finset.range k,
          ((m - s : ℝ) / (n - m + 1 + s : ℝ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ t := Nat.le_of_succ_le hk
      have hkm : k < m := by omega
      have hsucc := Nat.choose_succ_right_eq n (m - (k + 1))
      have hadd : m - (k + 1) + 1 = m - k := by omega
      rw [hadd] at hsucc
      have hcast : ((n.choose (m - (k + 1)) : ℝ) * ((n - (m - (k + 1)) : ℕ) : ℝ)) =
          ((n.choose (m - k) : ℝ) * ((m - k : ℕ) : ℝ)) := by
        exact_mod_cast hsucc.symm
      have heq1 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      have heq2 : ((n - (m - (k + 1)) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) + 1 + (k : ℝ) := by
        have hle1 : m - (k + 1) ≤ n := by omega
        rw [Nat.cast_sub hle1, Nat.cast_sub (by omega)]
        push_cast
        ring
      have hden_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) + 1 + (k : ℝ) := by
        have h2m : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [heq1, heq2] at hcast
      calc
        (n.choose (m - (k + 1)) : ℝ)
            = ((n.choose (m - (k + 1)) : ℝ) * ((n : ℝ) - (m : ℝ) + 1 + (k : ℝ))) /
                ((n : ℝ) - (m : ℝ) + 1 + (k : ℝ)) := (mul_div_cancel_right₀ _ hden_pos.ne').symm
        _ = ((n.choose (m - k) : ℝ) * ((m : ℝ) - (k : ℝ))) /
                ((n : ℝ) - (m : ℝ) + 1 + (k : ℝ)) := by rw [hcast]
        _ = (n.choose (m - k) : ℝ) * (((m : ℝ) - (k : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (k : ℝ))) := by
              rw [mul_div_assoc]
        _ = (n.choose m : ℝ) * ∏ s ∈ Finset.range (k + 1),
              ((m - s : ℝ) / (n - m + 1 + s : ℝ)) := by
              rw [ih hk_le, mul_assoc, Finset.prod_range_succ]
  rw [hprod t le_rfl]
  have hfactor : ∀ s ∈ Finset.range t,
      Real.exp (-2 * (((n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (s : ℝ)) /
        ((n : ℝ) - (m : ℝ) + 1 + (s : ℝ)))) ≤
        ((m : ℝ) - (s : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (s : ℝ)) := by
    intro s hs
    have hs_lt : (s : ℝ) < (t : ℝ) := by exact_mod_cast Finset.mem_range.mp hs
    set den := (n : ℝ) - (m : ℝ) + 1 + (s : ℝ)
    set num := (n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (s : ℝ)
    have hden_ge : (n : ℝ) / 2 ≤ den := by
      have : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
      linarith [Nat.cast_nonneg (α := ℝ) s]
    have hden_pos : 0 < den := by linarith [show (400 : ℝ) ≤ n from by exact_mod_cast hn]
    have hnum_nn : 0 ≤ num := by
      have : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
      linarith [Nat.cast_nonneg (α := ℝ) s]
    have hnum_le : num ≤ 4 * Real.sqrt n + 6 := by linarith
    have hu_le : num / den ≤ 1 / 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 4 * Real.sqrt n + 6 ≤ (n : ℝ) / 4 := by linarith
      linarith
    have hsub_eq : ((m : ℝ) - (s : ℝ)) / den = 1 - num / den := by
      field_simp [den, num]
      ring
    rw [hsub_eq]
    exact exp_neg_two_mul_le_one_sub (div_nonneg hnum_nn hden_pos.le) hu_le
  have hprod_le : Real.exp (-2 * ∑ s ∈ Finset.range t,
      (((n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (s : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (s : ℝ)))) ≤
      ∏ s ∈ Finset.range t, ((m : ℝ) - (s : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (s : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact exp_prod_le_prod (Finset.range t) _ _ (fun _ _ => (Real.exp_pos _).le) hfactor
  have hsum_le : ∑ s ∈ Finset.range t,
      (((n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (s : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (s : ℝ))) ≤ 20 := by
    have hterm : ∀ s ∈ Finset.range t,
        ((n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (s : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (s : ℝ)) ≤
          (4 * Real.sqrt n + 6) / ((n : ℝ) / 2) := by
      intro s hs
      have hs_lt : (s : ℝ) < (t : ℝ) := by exact_mod_cast Finset.mem_range.mp hs
      have h2m : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
      have hden : (n : ℝ) / 2 ≤ (n : ℝ) - (m : ℝ) + 1 + (s : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) s]
      have hnum : (n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (s : ℝ) ≤ 4 * Real.sqrt n + 6 := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
        linarith [show (400 : ℝ) ≤ n from by exact_mod_cast hn]
      exact div_le_div₀ (by positivity) hnum hn_pos hden
    calc
      ∑ s ∈ Finset.range t,
          ((n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (s : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (s : ℝ))
          ≤ ∑ _s ∈ Finset.range t, (4 * Real.sqrt n + 6) / ((n : ℝ) / 2) :=
            Finset.sum_le_sum hterm
      _ = (t : ℝ) * ((4 * Real.sqrt n + 6) / ((n : ℝ) / 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * Real.sqrt n + 2) * ((4 * Real.sqrt n + 6) / ((n : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_right ht (by positivity)
      _ ≤ 20 := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              linarith [show (400 : ℝ) ≤ n from by exact_mod_cast hn]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            nlinarith
  have hexp40 : Real.exp (-40) ≤ ∏ s ∈ Finset.range t,
      ((m : ℝ) - (s : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (s : ℝ)) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hprod_le
  rw [mul_comm (Real.exp (-40))]
  exact mul_le_mul_of_nonneg_left hexp40 (Nat.cast_nonneg _)

/-- For `4 ≤ n`, both complementary Hamming balls `hammingBallLow n` and `hammingBallHigh n`
have density at least `exp(-280)`. -/
theorem hamming_ball_density {n : ℕ} (hn : 4 ≤ n) :
    Real.exp (-280) * (2 : ℝ) ^ n ≤ (#(hammingBallLow n) : ℝ) := by
  by_cases hn400 : n < 400
  · have hzero_mem : (fun _ : Fin n => false) ∈ hammingBallLow n := by
      simp only [hammingBallLow, Finset.mem_filter, Finset.mem_univ, true_and, weight_eq_sum_toNat,
        Bool.toNat_false, Finset.sum_const_zero, Nat.cast_zero, sub_nonneg]
      have h4n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq : (2 * Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        nlinarith
      have hpos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [Real.sqrt_nonneg n]
    have hcard_one : (1 : ℝ) ≤ (#(hammingBallLow n) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, hzero_mem⟩
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h400 : (400 : ℝ) * Real.log 2 ≤ 280 := by linarith
    have hexp : Real.exp (-280) * (2 : ℝ) ^ 400 ≤ 1 := by
      have h2eq : (2 : ℝ) ^ 400 = Real.exp (((400 : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2eq, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by norm_num at h400 ⊢; linarith)
    have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 400 :=
      pow_le_pow_right₀ (by norm_num) hn400.le
    calc
      Real.exp (-280) * (2 : ℝ) ^ n ≤ Real.exp (-280) * (2 : ℝ) ^ 400 :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ ≤ 1 := hexp
      _ ≤ (#(hammingBallLow n) : ℝ) := hcard_one
  · have hn_ge : 400 ≤ n := Nat.not_lt.mp hn400
    have hsqrt_ge : (20 : ℝ) ≤ Real.sqrt n := by
      have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have h := Real.sqrt_le_sqrt h400
      rwa [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    let Bad : Finset (BitString n) :=
      Finset.univ.filter fun x => 2 * Real.sqrt n < |(weight x : ℝ) - (n : ℝ) / 2|
    have hcheb : (#Bad : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ n := by
      have hsum_bad : ∑ x ∈ Bad, (4 * (n : ℝ)) ≤
          ∑ x : BitString n, ((weight x : ℝ) - (n : ℝ) / 2) ^ 2 := by
        have h1 : ∀ x ∈ Bad, 4 * (n : ℝ) ≤ ((weight x : ℝ) - (n : ℝ) / 2) ^ 2 := by
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          have hsq : (2 * Real.sqrt n) ^ 2 ≤ ((weight x : ℝ) - (n : ℝ) / 2) ^ 2 := by
            rw [← sq_abs ((weight x : ℝ) - (n : ℝ) / 2)]
            nlinarith [Real.sqrt_nonneg n]
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
          linarith
        exact (Finset.sum_le_sum h1).trans
          (Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _)
      have hcard_univ : (#(Finset.univ : Finset (BitString n)) : ℝ) = (2 : ℝ) ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      have hexp := expect_weight_sub_half_sq n
      rw [Finset.expect_eq_sum_div_card, hcard_univ, div_eq_iff (by positivity)] at hexp
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_bad
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      nlinarith
    let Good : Finset (BitString n) := Finset.univ \ Bad
    have hGood_card : (15 / 16 : ℝ) * (2 : ℝ) ^ n ≤ (#Good : ℝ) := by
      have hcard_univ : (#(Finset.univ : Finset (BitString n)) : ℝ) = (2 : ℝ) ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      have hsub : Bad ⊆ Finset.univ := Finset.subset_univ _
      have hcard : #(Finset.univ \ Bad) = #(Finset.univ : Finset (BitString n)) - #Bad :=
        Finset.card_sdiff_of_subset hsub
      have hdiff : (#Good : ℝ) = (2 : ℝ) ^ n - (#Bad : ℝ) := by
        dsimp only [Good]
        rw [hcard, Nat.cast_sub (Finset.card_le_card hsub), hcard_univ]
      linarith
    let L : Finset ℕ := (Finset.range (n + 1)).filter fun k =>
      |(k : ℝ) - (n : ℝ) / 2| ≤ 2 * Real.sqrt n
    have hGood_sub : Good ⊆ L.biUnion (weightLayer n) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hnbad : ¬(2 * Real.sqrt n < |(weight x : ℝ) - (n : ℝ) / 2|) := by
        intro hlt
        exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      refine Finset.mem_biUnion.mpr ⟨weight x, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_length x)), not_lt.mp hnbad⟩,
        mem_weightLayer.mpr rfl⟩
    have hL_card : (#L : ℝ) ≤ 5 * Real.sqrt n := by
      let a0 : ℕ := Nat.floor ((n : ℝ) / 2 - 2 * Real.sqrt n)
      let b0 : ℕ := Nat.ceil ((n : ℝ) / 2 + 2 * Real.sqrt n)
      have hL_sub : L ⊆ Finset.Icc a0 b0 := by
        intro k hk
        have hkm := (Finset.mem_filter.mp hk).2
        have hlo : (n : ℝ) / 2 - 2 * Real.sqrt n ≤ (k : ℝ) := by
          linarith [(abs_le.mp hkm).1]
        have hhi : (k : ℝ) ≤ (n : ℝ) / 2 + 2 * Real.sqrt n := by
          linarith [(abs_le.mp hkm).2]
        refine Finset.mem_Icc.mpr ⟨?_, by exact_mod_cast hhi.trans (Nat.le_ceil _)⟩
        by_contra hlt
        push Not at hlt
        have hfl : ((a0 : ℕ) : ℝ) ≤ (n : ℝ) / 2 - 2 * Real.sqrt n :=
          Nat.floor_le (by
            have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
            nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), hsqrt_ge])
        have hka : (k : ℝ) + 1 ≤ (a0 : ℝ) := by exact_mod_cast hlt
        linarith
      have hIcc : (#(Finset.Icc a0 b0) : ℝ) ≤ 5 * Real.sqrt n := by
        rw [Nat.card_Icc]
        by_cases hab : a0 ≤ b0 + 1
        · have hlo_nn : 0 ≤ (n : ℝ) / 2 - 2 * Real.sqrt n := by
            have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
            nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), hsqrt_ge]
          have hfa : (n : ℝ) / 2 - 2 * Real.sqrt n - 1 < (a0 : ℝ) :=
            Nat.sub_one_lt_floor _
          have hcb : (b0 : ℝ) < (n : ℝ) / 2 + 2 * Real.sqrt n + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
          linarith
        · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
          positivity
      exact (Nat.cast_le.mpr (Finset.card_le_card hL_sub)).trans hIcc
    have hcentral : (15 / 16 : ℝ) * (2 : ℝ) ^ n ≤ 5 * Real.sqrt n * (n.choose (n / 2) : ℝ) := by
      calc
        (15 / 16 : ℝ) * (2 : ℝ) ^ n ≤ (#Good : ℝ) := hGood_card
        _ ≤ (#(L.biUnion (weightLayer n)) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hGood_sub)
        _ ≤ ∑ k ∈ L, (#(weightLayer n k) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ = ∑ k ∈ L, (n.choose k : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [card_weightLayer]
        _ ≤ ∑ _k ∈ L, (n.choose (n / 2) : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact_mod_cast Nat.choose_le_middle k n
        _ = (#L : ℝ) * (n.choose (n / 2) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 5 * Real.sqrt n * (n.choose (n / 2) : ℝ) :=
            mul_le_mul_of_nonneg_right hL_card (Nat.cast_nonneg _)
    let q := Nat.ceil (Real.sqrt n)
    have hq_ge : Real.sqrt n ≤ (q : ℝ) := Nat.le_ceil _
    have hq_lt : (q : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg n)
    let ts : Finset ℕ := (Finset.range q).image fun s => q + 1 + s
    have hts_card : #ts = q := by
      rw [Finset.card_image_of_injective _ fun s₁ s₂ h => by omega, Finset.card_range]
    have hsub_low : ts.biUnion (fun t => weightLayer n (n / 2 - t)) ⊆ hammingBallLow n := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
      rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
      rw [mem_weightLayer] at hxt
      simp only [hammingBallLow, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht_le_m : q + 1 + s ≤ n / 2 := by
        have hlt : (q + 1 + s : ℝ) ≤ 2 * Real.sqrt n + 2 := by
          have hs' : (s : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hs)
          linarith
        have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        have hm : (n : ℝ) / 2 - 1 ≤ (n / 2 : ℕ) := by
          have : n ≤ 2 * (n / 2) + 1 := by omega
          have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        have : (q + 1 + s : ℝ) ≤ (n / 2 : ℕ) := by
          nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), hsqrt_ge]
        exact_mod_cast this
      rw [hxt, Nat.cast_sub ht_le_m]
      have hm_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have : 2 * (n / 2) ≤ n := by omega
        have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have ht_ge : Real.sqrt n ≤ ((q + 1 + s : ℕ) : ℝ) := by
        have : (q : ℝ) ≤ ((q + 1 + s : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ q + 1 + s)
        linarith
      linarith
    have hdisj_layers : (ts : Set ℕ).PairwiseDisjoint (fun t => weightLayer n (n / 2 - t)) := by
      intro t₁ ht₁ t₂ ht₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [mem_weightLayer] at hx₁ hx₂
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₁) with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₂) with ⟨s₂, hs₂, rfl⟩
      have hs₁' : (s₁ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Finset.mem_range.mp hs₁
      have hs₂' : (s₂ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Finset.mem_range.mp hs₂
      have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have hm : (n : ℝ) / 2 - 1 ≤ (n / 2 : ℕ) := by
        have : n ≤ 2 * (n / 2) + 1 := by omega
        have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have h1_le : (q + 1 + s₁ : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
        nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), hsqrt_ge]
      have h2_le : (q + 1 + s₂ : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
        nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), hsqrt_ge]
      have hn1 : q + 1 + s₁ ≤ n / 2 := by exact_mod_cast h1_le
      have hn2 : q + 1 + s₂ ≤ n / 2 := by exact_mod_cast h2_le
      omega
    have hlow_sum : ∑ t ∈ ts, Real.exp (-40) * (n.choose (n / 2) : ℝ) ≤
        (#(hammingBallLow n) : ℝ) := by
      calc
        ∑ t ∈ ts, Real.exp (-40) * (n.choose (n / 2) : ℝ)
            ≤ ∑ t ∈ ts, (n.choose (n / 2 - t) : ℝ) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
              refine choose_sub_ge_exp_mul_choose hn_ge ?_
              have hs' : (s : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Finset.mem_range.mp hs
              push_cast
              linarith
        _ = ∑ t ∈ ts, (#(weightLayer n (n / 2 - t)) : ℝ) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [card_weightLayer]
        _ = (#(ts.biUnion (fun t => weightLayer n (n / 2 - t))) : ℝ) := by
              exact_mod_cast (Finset.card_biUnion hdisj_layers).symm
        _ ≤ (#(hammingBallLow n) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_low)
    rw [Finset.sum_const, hts_card, nsmul_eq_mul] at hlow_sum
    have hsqrt_pos : 0 < Real.sqrt n := by linarith
    have hstep1 : Real.exp (-40) * (3 / 16 : ℝ) * (2 : ℝ) ^ n ≤
        (q : ℝ) * (Real.exp (-40) * (n.choose (n / 2) : ℝ)) := by
      have h1 : (3 / 16 : ℝ) * (2 : ℝ) ^ n ≤ Real.sqrt n * (n.choose (n / 2) : ℝ) := by
        linarith
      have h2 : Real.sqrt n * (n.choose (n / 2) : ℝ) ≤ (q : ℝ) * (n.choose (n / 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hq_ge (Nat.cast_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (-40 : ℝ)).le
      linarith
    have hexp240 : Real.exp (-280) ≤ Real.exp (-40) * (3 / 16 : ℝ) := by
      have h1 : (16 / 3 : ℝ) ≤ Real.exp 240 := by linarith [Real.add_one_le_exp (240 : ℝ)]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-280 : ℝ)).le
      rw [← Real.exp_add] at h2
      norm_num at h2
      linarith
    exact (mul_le_mul_of_nonneg_right hexp240 (by positivity)).trans (hstep1.trans hlow_sum)

private theorem card_central_choose_le {n : ℕ} (hn : 400 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ Real.exp 40 * (2 : ℝ) ^ n / Real.sqrt n := by
  let q := Nat.ceil (Real.sqrt n)
  have hq_ge : Real.sqrt n ≤ (q : ℝ) := Nat.le_ceil _
  have hq_lt : (q : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg n)
  have hsqrt_pos : 0 < Real.sqrt n := by
    have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h := Real.sqrt_le_sqrt h400
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    linarith
  have hdisj : ((Finset.range q : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun t => weightLayer n (n / 2 - t)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_weightLayer] at hx₁ hx₂
    have ht₁' := Finset.mem_range.mp (Finset.mem_coe.mp ht₁)
    have ht₂' := Finset.mem_range.mp (Finset.mem_coe.mp ht₂)
    have hsqrt_ge : (20 : ℝ) ≤ Real.sqrt n := by
      have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h := Real.sqrt_le_sqrt h400
      rwa [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hm_ge : (q : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      have hm : (n : ℝ) / 2 - 1 ≤ (n / 2 : ℕ) := by
        have : n ≤ 2 * (n / 2) + 1 := by omega
        have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), hsqrt_ge]
    have hqm : q ≤ n / 2 := by exact_mod_cast hm_ge
    omega
  have hsum_le_pow : ∑ t ∈ Finset.range q, Real.exp (-40) * (n.choose (n / 2) : ℝ) ≤
      (2 : ℝ) ^ n := by
    calc
      ∑ t ∈ Finset.range q, Real.exp (-40) * (n.choose (n / 2) : ℝ)
          ≤ ∑ t ∈ Finset.range q, (n.choose (n / 2 - t) : ℝ) := by
            refine Finset.sum_le_sum fun t ht => ?_
            refine choose_sub_ge_exp_mul_choose hn ?_
            have ht' : (t : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Finset.mem_range.mp ht
            linarith
      _ = ∑ t ∈ Finset.range q, (#(weightLayer n (n / 2 - t)) : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [card_weightLayer]
      _ = (#((Finset.range q).biUnion (fun t => weightLayer n (n / 2 - t))) : ℝ) := by
            exact_mod_cast (Finset.card_biUnion hdisj).symm
      _ ≤ (#(Finset.univ : Finset (BitString n)) : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_univ _)
      _ = (2 : ℝ) ^ n := by simp [Fintype.card_bool, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le_pow
  have hstep : Real.sqrt n * (Real.exp (-40) * (n.choose (n / 2) : ℝ)) ≤ (2 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_right hq_ge (by positivity)).trans hsum_le_pow
  have hexp_cancel : Real.exp 40 * Real.exp (-40) = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [le_div_iff₀ hsqrt_pos]
  calc
    (n.choose (n / 2) : ℝ) * Real.sqrt n
        = (Real.exp 40 * Real.exp (-40)) * ((n.choose (n / 2) : ℝ) * Real.sqrt n) := by
          rw [hexp_cancel, one_mul]
    _ = Real.exp 40 * (Real.sqrt n * (Real.exp (-40) * (n.choose (n / 2) : ℝ))) := by ring
    _ ≤ Real.exp 40 * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le

private theorem infSet_hammingBallLow_le {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    infSet (hammingBallLow n) i ≤ Real.exp 320 / Real.sqrt n := by
  classical
  have hXdens : Real.exp (-280) * (2 : ℝ) ^ n ≤ (#(hammingBallLow n) : ℝ) :=
    hamming_ball_density hn
  have hXne : (hammingBallLow n).Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#(hammingBallLow n) : ℝ) := lt_of_lt_of_le (by positivity) hXdens
    exact_mod_cast h)
  have hsqrt_pos : 0 < Real.sqrt n := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact Real.sqrt_pos.mpr this
  rw [infSet_eq_of_nonempty hXne]
  by_cases hn400 : n < 400
  · have hsqrt_lt : Real.sqrt n < 20 := by
      have : (n : ℝ) < 20 ^ 2 := by exact_mod_cast (by omega : n < 400)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg n) this
    have h20 : (20 : ℝ) ≤ Real.exp 320 := by linarith [Real.add_one_le_exp (320 : ℝ)]
    have hle1 : (#((hammingBallLow n).filter fun x => Function.update x i (!x i) ∉
        hammingBallLow n) : ℝ) / (#(hammingBallLow n) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast Finset.card_pos.mpr hXne)]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ (hammingBallLow n))
    have hge1 : (1 : ℝ) ≤ Real.exp 320 / Real.sqrt n := by
      rw [le_div_iff₀ hsqrt_pos]
      linarith
    exact hle1.trans hge1
  · have hn_ge : 400 ≤ n := Nat.not_lt.mp hn400
    let k := Nat.floor ((n : ℝ) / 2 - Real.sqrt n)
    have hsub_layer : (hammingBallLow n).filter
        (fun x => Function.update x i (!x i) ∉ hammingBallLow n) ⊆ weightLayer n k := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hfx⟩
      have hwx : (weight x : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n := (Finset.mem_filter.mp hxX).2
      have hwf : ¬((weight (Function.update x i (!x i)) : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n) := by
        intro h
        exact hfx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hxi : x i = false := by
        by_contra htrue
        have hxtrue : x i = true := Bool.eq_true_of_not_eq_false htrue
        have hw_dec : weight (Function.update x i (!x i)) + 1 = weight x := by
          simpa [hxtrue] using weight_update_false (x := x) hxtrue
        have hw_le : (weight (Function.update x i (!x i)) : ℝ) ≤ (weight x : ℝ) := by
          exact_mod_cast (by omega : weight (Function.update x i (!x i)) ≤ weight x)
        exact hwf (hw_le.trans hwx)
      have hw_inc : weight (Function.update x i (!x i)) = weight x + 1 := by
        simpa [hxi] using weight_update_true (x := x) hxi
      have hgt : (n : ℝ) / 2 - Real.sqrt n < (weight x : ℝ) + 1 := by
        have : (n : ℝ) / 2 - Real.sqrt n < (weight (Function.update x i (!x i)) : ℝ) :=
          lt_of_not_ge hwf
        rw [hw_inc, Nat.cast_add, Nat.cast_one] at this
        exact this
      rw [mem_weightLayer]
      have hk_ge : weight x ≤ k := Nat.le_floor hwx
      have hk_lt : k < weight x + 1 := by
        by_contra hge
        push Not at hge
        have hfl : (weight x : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : weight x + 1 ≤ k)
        have hle := Nat.floor_le (by
          have h400 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
          nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n)] :
          0 ≤ (n : ℝ) / 2 - Real.sqrt n)
        linarith
      omega
    have hnum_le : (#((hammingBallLow n).filter
        fun x => Function.update x i (!x i) ∉ hammingBallLow n) : ℝ) ≤
        Real.exp 40 * (2 : ℝ) ^ n / Real.sqrt n := by
      calc
        (#((hammingBallLow n).filter
            fun x => Function.update x i (!x i) ∉ hammingBallLow n) : ℝ)
            ≤ (#(weightLayer n k) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_layer)
        _ = (n.choose k : ℝ) := by rw [card_weightLayer]
        _ ≤ (n.choose (n / 2) : ℝ) := by exact_mod_cast Nat.choose_le_middle k n
        _ ≤ Real.exp 40 * (2 : ℝ) ^ n / Real.sqrt n := card_central_choose_le hn_ge
    have hdiv_le : (#((hammingBallLow n).filter
        fun x => Function.update x i (!x i) ∉ hammingBallLow n) : ℝ) /
        (#(hammingBallLow n) : ℝ) ≤
        (Real.exp 40 * (2 : ℝ) ^ n / Real.sqrt n) / (Real.exp (-280) * (2 : ℝ) ^ n) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hXdens
    refine hdiv_le.trans_eq ?_
    have hexp_eq : Real.exp 320 = Real.exp 40 * (Real.exp (-280))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      norm_num
    rw [hexp_eq]
    field_simp

private theorem infSet_hammingBallHigh_le {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    infSet (hammingBallHigh n) i ≤ Real.exp 320 / Real.sqrt n := by
  classical
  have hXdens : Real.exp (-280) * (2 : ℝ) ^ n ≤ (#(hammingBallLow n) : ℝ) :=
    hamming_ball_density hn
  have hYdens : Real.exp (-280) * (2 : ℝ) ^ n ≤ (#(hammingBallHigh n) : ℝ) := by
    rw [card_hammingBallHigh_eq_low]
    exact hXdens
  have hXne : (hammingBallLow n).Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#(hammingBallLow n) : ℝ) := lt_of_lt_of_le (by positivity) hXdens
    exact_mod_cast h)
  have hYne : (hammingBallHigh n).Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#(hammingBallHigh n) : ℝ) := lt_of_lt_of_le (by positivity) hYdens
    exact_mod_cast h)
  have heq : infSet (hammingBallHigh n) i = infSet (hammingBallLow n) i := by
    rw [infSet_eq_of_nonempty hYne, infSet_eq_of_nonempty hXne]
    have hcard_eq : (#(hammingBallHigh n) : ℝ) = (#(hammingBallLow n) : ℝ) := by
      rw [card_hammingBallHigh_eq_low]
    have hw_eq : ∀ z : BitString n, (weight (fun j => !z j) : ℝ) =
        (n : ℝ) - (weight z : ℝ) := by
      intro z
      have h1 := weight_not_add z
      rw [Fintype.card_fin] at h1
      have h2 : ((weight (fun j => !z j) + weight z : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      linarith
    have hfilt_eq : #((hammingBallHigh n).filter
        fun y => Function.update y i (!y i) ∉ hammingBallHigh n) =
        #((hammingBallLow n).filter
        fun x => Function.update x i (!x i) ∉ hammingBallLow n) := by
      refine Finset.card_bij (fun y _ j => !y j) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyY, hfy⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simp only [hammingBallLow, Finset.mem_filter, Finset.mem_univ, true_and]
          have := (Finset.mem_filter.mp hyY).2
          rw [hw_eq y]
          linarith
        · intro hmem
          apply hfy
          simp only [hammingBallHigh, Finset.mem_filter, Finset.mem_univ, true_and]
          have hupd : Function.update (fun j => !y j) i (!(fun j => !y j) i) =
              fun j => !(Function.update y i (!y i) j) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          have := (Finset.mem_filter.mp hmem).2
          rw [hupd, hw_eq] at this
          linarith
      · intro y₁ _ y₂ _ h
        funext j
        have := congrFun h j
        simp only [Bool.not_inj_iff] at this
        exact this
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hfx⟩
        refine ⟨fun j => !x j, Finset.mem_filter.mpr ⟨?_, ?_⟩, by funext j; simp⟩
        · simp only [hammingBallHigh, Finset.mem_filter, Finset.mem_univ, true_and]
          have := (Finset.mem_filter.mp hxX).2
          rw [hw_eq x]
          linarith
        · intro hmem
          apply hfx
          simp only [hammingBallLow, Finset.mem_filter, Finset.mem_univ, true_and]
          have hupd : Function.update (fun j => !x j) i (!(fun j => !x j) i) =
              fun j => !(Function.update x i (!x i) j) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          have := (Finset.mem_filter.mp hmem).2
          rw [hupd, hw_eq] at this
          linarith
    rw [hfilt_eq, hcard_eq]
  rw [heq]
  exact infSet_hammingBallLow_le hn i

private theorem lInftyDistConv_zero_hammingBallHigh {n : ℕ} (hn : 4 ≤ n) :
    1 / 2 < lInftyDistConv (fun _ : Fin n => false) (hammingBallHigh n) := by
  classical
  have hYdens : Real.exp (-280) * (2 : ℝ) ^ n ≤ (#(hammingBallHigh n) : ℝ) := by
    rw [card_hammingBallHigh_eq_low]
    exact hamming_ball_density hn
  have hYne : (hammingBallHigh n).Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#(hammingBallHigh n) : ℝ) := lt_of_lt_of_le (by positivity) hYdens
    exact_mod_cast h)
  let K := convexHull ℝ (bitVec '' ((hammingBallHigh n) : Set (BitString n)))
  have hK : K.Nonempty := ⟨bitVec hYne.choose, subset_convexHull _ _ ⟨_, hYne.choose_spec, rfl⟩⟩
  have : Nonempty K := hK.to_subtype
  have hsum_ge : ∀ u ∈ K, (n : ℝ) / 2 + Real.sqrt n ≤ ∑ i : Fin n, u i := by
    have hsub : K ⊆ {u : Fin n → ℝ | (n : ℝ) / 2 + Real.sqrt n ≤ ∑ i : Fin n, u i} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        have hy' : (n : ℝ) / 2 + Real.sqrt n ≤ (weight y : ℝ) := (Finset.mem_filter.mp hy).2
        refine hy'.trans_eq ?_
        rw [weight_eq_sum_toNat]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hyi : y i <;> simp [bitVec_apply, hyi]
      · intro u hu v hv a b ha hb hab
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
        have hexp : ∑ i : Fin n, (a * u i + b * v i) =
            a * (∑ i : Fin n, u i) + b * (∑ i : Fin n, v i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have ha_le := mul_le_mul_of_nonneg_left hu ha
        have hb_le := mul_le_mul_of_nonneg_left hv hb
        rw [hexp]
        linarith [show a * ((n : ℝ) / 2 + Real.sqrt n) + b * ((n : ℝ) / 2 + Real.sqrt n) =
          (n : ℝ) / 2 + Real.sqrt n by rw [← add_mul, hab, one_mul]]
    exact fun u hu => hsub hu
  have hpt : 1 / 2 + Real.sqrt n / n ≤
      lInftyDistConv (fun _ => false) (hammingBallHigh n) := by
    refine le_ciInf fun ⟨u, hu⟩ => ?_
    have hs := hsum_ge u hu
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    by_contra hlt
    push Not at hlt
    have hcoord : ∀ i : Fin n, u i < 1 / 2 + Real.sqrt n / n := by
      intro i
      have hci := (norm_le_pi_norm (bitVec (fun _ : Fin n => false) - u) i).trans_lt hlt
      have h0 : bitVec (fun _ : Fin n => false) i = 0 := by simp [bitVec_apply]
      have habs : |u i| ≤ ‖(bitVec (fun _ : Fin n => false) - u) i‖ := by
        rw [Pi.sub_apply, h0, zero_sub, Real.norm_eq_abs, abs_neg]
      exact (le_abs_self _).trans_lt (habs.trans_lt hci)
    have hsum_lt : ∑ i : Fin n, u i < (n : ℝ) * (1 / 2 + Real.sqrt n / n) := by
      calc
        ∑ i : Fin n, u i < ∑ _i : Fin n, (1 / 2 + Real.sqrt n / n) :=
          Finset.sum_lt_sum (fun i _ => (hcoord i).le) ⟨⟨0, by omega⟩, Finset.mem_univ _,
            hcoord _⟩
        _ = (n : ℝ) * (1 / 2 + Real.sqrt n / n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : (n : ℝ) * (1 / 2 + Real.sqrt n / n) = (n : ℝ) / 2 + Real.sqrt n := by
      field_simp
    linarith
  have hn_pos : (0 : ℝ) < Real.sqrt n / n := by positivity
  linarith

private theorem card_filter_mem_powersetCard_mul {α : Type*} [DecidableEq α]
    (s : Finset α) {i : α} (hi : i ∈ s) {m : ℕ} (hm0 : 0 < m) (hms : m ≤ #s) :
    #((s.powersetCard m).filter fun S => i ∈ S) * #s = m * #(s.powersetCard m) := by
  have hbij : #((s.powersetCard m).filter fun S => i ∈ S) =
      #((s.erase i).powersetCard (m - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS
      rcases Finset.mem_powersetCard.mp hS.1 with ⟨hSsub, hScard⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i hSsub, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hScard]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi1 := (Finset.mem_filter.mp hS₁).2
      have hi2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
      refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.mem_insert_self i T⟩, Finset.erase_insert hiT⟩
      · exact Finset.insert_subset_iff.mpr ⟨hi, hTsub.trans (Finset.erase_subset _ _)⟩
      · rw [Finset.card_insert_of_notMem hiT, hTcard]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
  have hs_pos : 0 < #s := lt_of_lt_of_le hm0 hms
  have hsucc := Nat.add_one_mul_choose_eq (#s - 1) (m - 1)
  have h1 : #s - 1 + 1 = #s := Nat.sub_add_cancel hs_pos
  have h2 : m - 1 + 1 = m := Nat.sub_add_cancel hm0
  rw [h1, h2] at hsucc
  linarith

private theorem avg_mem_convexHull {α : Type*} {n : ℕ} (F : Finset α) (hF : F.Nonempty)
    (g : α → Fin n → ℝ) {s : Set (Fin n → ℝ)} (hg : ∀ a ∈ F, g a ∈ s) :
    (fun i => (∑ a ∈ F, g a i) / (#F : ℝ)) ∈ convexHull ℝ s := by
  have hmem := F.centerMass_mem_convexHull (w := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_pos.mpr hF) hg
  convert hmem using 1
  ext i
  simp only [Finset.centerMass, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_mul,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

private theorem boundary_flip_avg_coord_norm_le {n : ℕ} (hn : 4 ≤ n) (x : BitString n)
    (zeros : Finset (Fin n)) (m : ℕ)
    (hzeros : zeros = Finset.univ.filter fun j => x j = false)
    (hm_pos : 0 < m) (hm_le_zeros : m ≤ #zeros) (hm_ub : (m : ℝ) ≤ 2 * Real.sqrt n + 2)
    (hz_lb : (n : ℝ) / 2 ≤ (#zeros : ℝ)) (i : Fin n) :
    let F : Finset (Block n) := zeros.powersetCard m
    ‖(bitVec x - fun j => (∑ S ∈ F, bitVec (flipBlock S x) j) / (#F : ℝ)) i‖ ≤
      6 / Real.sqrt n := by
  classical
  dsimp only
  set F : Finset (Block n) := zeros.powersetCard m
  have hF_ne : F.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hm_le_zeros
  have hF_pos : (0 : ℝ) < (#F : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF_ne
  cases hxi : x i
  · have hzeros_ne : 0 < #zeros := Nat.lt_of_lt_of_le hm_pos hm_le_zeros
    have hi_zeros : i ∈ zeros := by
      rw [hzeros]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
    have hcount : #{S ∈ F | i ∈ S} * #zeros = m * #F :=
      card_filter_mem_powersetCard_mul zeros hi_zeros hm_pos hm_le_zeros
    have hu_val : (∑ S ∈ F, bitVec (flipBlock S x) i) / (#F : ℝ) = (m : ℝ) / (#zeros : ℝ) := by
      have hsum_val : ∑ S ∈ F, bitVec (flipBlock S x) i = (#{S ∈ F | i ∈ S} : ℝ) := by
        have hterm : ∀ S ∈ F, bitVec (flipBlock S x) i = if i ∈ S then (1 : ℝ) else 0 := by
          intro S _
          by_cases hiS : i ∈ S
          · rw [bitVec_apply, flipBlock_apply_of_mem hiS, hxi]; simp [hiS]
          · rw [bitVec_apply, flipBlock_apply_of_notMem hiS, hxi]; simp [hiS]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      rw [hsum_val]
      have hz_pos : (0 : ℝ) < (#zeros : ℝ) := by exact_mod_cast hzeros_ne
      have hcast : (#{S ∈ F | i ∈ S} : ℝ) * (#zeros : ℝ) = (m : ℝ) * (#F : ℝ) := by
        exact_mod_cast hcount
      rw [div_eq_div_iff hF_pos.ne' hz_pos.ne']
      exact hcast
    have hnorm :
        ‖(bitVec x - fun j => (∑ S ∈ F, bitVec (flipBlock S x) j) / (#F : ℝ)) i‖ =
          (m : ℝ) / (#zeros : ℝ) := by
      have h0 : bitVec x i = 0 := by simp [bitVec_apply, hxi]
      rw [Pi.sub_apply, h0, zero_sub, Real.norm_eq_abs, abs_neg, hu_val,
        abs_of_nonneg (by positivity)]
    rw [hnorm]
    have h4n : 2 ≤ Real.sqrt n := by
      have h : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt h
    have hnsqrt : (4 * Real.sqrt n + 4) ≤ 6 * Real.sqrt n := by linarith
    calc
      (m : ℝ) / (#zeros : ℝ) ≤ (2 * Real.sqrt n + 2) / ((n : ℝ) / 2) :=
          div_le_div₀ (by positivity) hm_ub (by positivity) hz_lb
      _ = (4 * Real.sqrt n + 4) / (n : ℝ) := by ring
      _ ≤ (6 * Real.sqrt n) / (n : ℝ) :=
          div_le_div_of_nonneg_right hnsqrt (Nat.cast_nonneg n)
      _ = 6 / Real.sqrt n := by
          have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg n)
          rw [eq_div_iff (by positivity)]
          calc
            (6 * Real.sqrt n) / (n : ℝ) * Real.sqrt n
                = 6 * (Real.sqrt n * Real.sqrt n) / (n : ℝ) := by ring
            _ = 6 * (n : ℝ) / (n : ℝ) := by rw [hsq]
            _ = 6 := mul_div_cancel_right₀ 6 (by positivity)
  · have hi_not : ∀ S ∈ F, i ∉ S := by
      intro S hS hiS
      have hsub := (Finset.mem_powersetCard.mp hS).1
      have hmem := hsub hiS
      rw [hzeros] at hmem
      have hxf : x i = false := (Finset.mem_filter.mp hmem).2
      rw [hxi] at hxf
      exact Bool.false_ne_true hxf.symm
    have hu_val : (∑ S ∈ F, bitVec (flipBlock S x) i) / (#F : ℝ) = 1 := by
      have hsum : ∑ S ∈ F, bitVec (flipBlock S x) i = (#F : ℝ) := by
        have hterm : ∀ S ∈ F, bitVec (flipBlock S x) i = 1 := fun S hS => by
          simp [bitVec_apply, flipBlock_apply_of_notMem (hi_not S hS), hxi]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum, div_self hF_pos.ne']
    have h1 : bitVec x i = 1 := by simp [bitVec_apply, hxi]
    rw [Pi.sub_apply, h1, hu_val, sub_self, norm_zero]
    positivity

private theorem flipBlock_mem_hammingBallHigh {n m : ℕ} (x : BitString n)
    (zeros : Finset (Fin n)) (hzeros : zeros = Finset.univ.filter fun i => x i = false)
    (hm_ge : (n : ℝ) / 2 + Real.sqrt n ≤ (weight x + m : ℕ))
    {S : Block n} (hSsub : S ⊆ zeros) (hScard : #S = m) :
    flipBlock S x ∈ hammingBallHigh n := by
  simp only [hammingBallHigh, Finset.mem_filter, Finset.mem_univ, true_and]
  have hw_eq : weight (flipBlock S x) = weight x + m := by
    have hpart : (Finset.univ.filter fun i => flipBlock S x i = true) =
        (Finset.univ.filter fun i => x i = true) ∪ S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hiS : i ∈ S
      · have hmem := hSsub hiS
        rw [hzeros] at hmem
        have hxi : x i = false := (Finset.mem_filter.mp hmem).2
        simp [hiS, hxi]
      · simp [hiS]
    have hdisj : Disjoint (Finset.univ.filter fun i => x i = true) S := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : x i = true := (Finset.mem_filter.mp hi1).2
      have hmem := hSsub hi2
      rw [hzeros] at hmem
      have h2 : x i = false := (Finset.mem_filter.mp hmem).2
      rw [h1] at h2
      exact Bool.false_ne_true h2.symm
    rw [weight, hpart, Finset.card_union_of_disjoint hdisj, ← weight, hScard]
  rw [hw_eq]
  exact hm_ge

private theorem lInftyDistConv_boundary_hammingBallHigh {n : ℕ} (hn : 4 ≤ n)
    {x : BitString n} (hxX : x ∈ hammingBallLow n)
    (hxlo : (n : ℝ) / 2 - Real.sqrt n - 1 ≤ (weight x : ℝ)) :
    lInftyDistConv x (hammingBallHigh n) ≤ 6 / Real.sqrt n := by
  classical
  have hxhi : (weight x : ℝ) ≤ (n : ℝ) / 2 - Real.sqrt n := (Finset.mem_filter.mp hxX).2
  have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  obtain ⟨zeros, hzeros⟩ : ∃ zeros : Finset (Fin n),
      zeros = Finset.univ.filter fun i => x i = false := ⟨_, rfl⟩
  have hzeros_card : #zeros = n - weight x := by
    rw [hzeros]
    simpa [Fintype.card_fin] using card_filter_eq_false_eq_card_sub_weight x
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) - weight x := ⟨_, rfl⟩
  have hm_pos : 0 < m := by
    have h1 : (weight x : ℝ) < (n : ℝ) / 2 + Real.sqrt n := by
      have hsqrt_pos : 0 < Real.sqrt n := by
        have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact Real.sqrt_pos.mpr this
      linarith
    have h2 : (n : ℝ) / 2 + Real.sqrt n ≤ (Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) : ℝ) :=
      Nat.le_ceil _
    have h3 : weight x < Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) := by exact_mod_cast h1.trans_le h2
    omega
  have hm_le_zeros : m ≤ #zeros := by
    have hle : (n : ℝ) / 2 + Real.sqrt n ≤ (n - weight x : ℝ) := by linarith
    have hnat_le : Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) ≤ n - weight x :=
      Nat.ceil_le.mpr (by
        have hw : weight x ≤ n := weight_le_length x
        rw [← Nat.cast_sub hw] at hle
        exact hle)
    rw [hzeros_card]
    omega
  have hm_ub : (m : ℝ) ≤ 2 * Real.sqrt n + 2 := by
    have h1 : (Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) : ℝ) < (n : ℝ) / 2 + Real.sqrt n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hle_ceil : weight x ≤ Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) := by
      have hwx : (weight x : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt n := by linarith
      exact_mod_cast hwx.trans (Nat.le_ceil _)
    rw [hm_eq, Nat.cast_sub hle_ceil]
    linarith
  have hz_lb : (n : ℝ) / 2 ≤ (#zeros : ℝ) := by
    have hw : weight x ≤ n := weight_le_length x
    rw [hzeros_card, Nat.cast_sub hw]
    linarith
  obtain ⟨F, hF_eq⟩ : ∃ F : Finset (Block n), F = zeros.powersetCard m := ⟨_, rfl⟩
  have hF_ne : F.Nonempty := by
    rw [hF_eq, ← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hm_le_zeros
  have hm_ge : (n : ℝ) / 2 + Real.sqrt n ≤ ((weight x + m : ℕ) : ℝ) := by
    have hwm : Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) ≤ weight x + m := by omega
    have h1 : (n : ℝ) / 2 + Real.sqrt n ≤ (Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((n : ℝ) / 2 + Real.sqrt n) : ℝ) ≤ ((weight x + m : ℕ) : ℝ) := by
      exact_mod_cast hwm
    exact h1.trans h2
  have hF_mem : ∀ S ∈ F, flipBlock S x ∈ hammingBallHigh n := by
    intro S hS
    rw [hF_eq] at hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
    exact flipBlock_mem_hammingBallHigh x zeros hzeros hm_ge hSsub hScard
  obtain ⟨u, hu_eq⟩ : ∃ u : Fin n → ℝ,
      u = fun i => (∑ S ∈ F, bitVec (flipBlock S x) i) / (#F : ℝ) := ⟨_, rfl⟩
  have hu_mem : u ∈ convexHull ℝ (bitVec '' ((hammingBallHigh n) : Set (BitString n))) := by
    rw [hu_eq]
    exact avg_mem_convexHull F hF_ne (fun S => bitVec (flipBlock S x))
      fun S hS => ⟨flipBlock S x, hF_mem S hS, rfl⟩
  let K := convexHull ℝ (bitVec '' ((hammingBallHigh n) : Set (BitString n)))
  have hK : K.Nonempty := ⟨u, hu_mem⟩
  have : Nonempty K := hK.to_subtype
  have hbdd : BddBelow (Set.range fun y : K => ‖bitVec x - y.1‖) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩
  have hdist_u : lInftyDistConv x (hammingBallHigh n) ≤ ‖bitVec x - u‖ :=
    ciInf_le hbdd ⟨u, hu_mem⟩
  refine hdist_u.trans ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hgoal := boundary_flip_avg_coord_norm_le hn x zeros m hzeros hm_pos hm_le_zeros hm_ub hz_lb i
  dsimp only at hgoal
  rw [← hF_eq, ← hu_eq] at hgoal
  exact hgoal

/-- **Example 35**: For `4 ≤ n`, the complementary Hamming balls `X = {|x| ≤ n/2 - √n}` and
`Y = {|y| ≥ n/2 + √n}` satisfy:
1. Both `X` and `Y` have density at least `exp(-280)`;
2. Every coordinate influence satisfies `infSet X i ≤ exp(320) / √n` and
   `infSet Y i ≤ exp(320) / √n`;
3. The interior point `0^n ∈ X` has `d_∞(0^n, conv(Y)) > 1/2`;
4. Any boundary point `x ∈ X` with `n/2 - √n - 1 ≤ weight x` satisfies
   `d_∞(x, conv(Y)) ≤ 6 / √n`. -/
theorem example35_hamming_balls {n : ℕ} (hn : 4 ≤ n) :
    let X := hammingBallLow n
    let Y := hammingBallHigh n
    X.Nonempty ∧ Y.Nonempty ∧
      Real.exp (-280) * (2 : ℝ) ^ n ≤ (#X : ℝ) ∧
      Real.exp (-280) * (2 : ℝ) ^ n ≤ (#Y : ℝ) ∧
      (∀ i : Fin n, infSet X i ≤ Real.exp 320 / Real.sqrt n) ∧
      (∀ i : Fin n, infSet Y i ≤ Real.exp 320 / Real.sqrt n) ∧
      ((fun _ => false) ∈ X ∧ 1 / 2 < lInftyDistConv (fun _ => false) Y) ∧
      ∀ x ∈ X, (n : ℝ) / 2 - Real.sqrt n - 1 ≤ (weight x : ℝ) →
        lInftyDistConv x Y ≤ 6 / Real.sqrt n := by
  dsimp only
  have hXdens : Real.exp (-280) * (2 : ℝ) ^ n ≤ (#(hammingBallLow n) : ℝ) :=
    hamming_ball_density hn
  have hYdens : Real.exp (-280) * (2 : ℝ) ^ n ≤ (#(hammingBallHigh n) : ℝ) := by
    rw [card_hammingBallHigh_eq_low]
    exact hXdens
  have hXne : (hammingBallLow n).Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#(hammingBallLow n) : ℝ) := lt_of_lt_of_le (by positivity) hXdens
    exact_mod_cast h)
  have hYne : (hammingBallHigh n).Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#(hammingBallHigh n) : ℝ) := lt_of_lt_of_le (by positivity) hYdens
    exact_mod_cast h)
  have hzero_X : (fun _ : Fin n => false) ∈ hammingBallLow n := by
    simp only [hammingBallLow, Finset.mem_filter, Finset.mem_univ, true_and, weight_eq_sum_toNat,
      Bool.toNat_false, Finset.sum_const_zero, Nat.cast_zero, sub_nonneg]
    have h4n : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n]
  exact ⟨hXne, hYne, hXdens, hYdens,
    fun i => infSet_hammingBallLow_le hn i,
    fun i => infSet_hammingBallHigh_le hn i,
    ⟨hzero_X, lInftyDistConv_zero_hammingBallHigh hn⟩,
    fun x hxX hxlo => lInftyDistConv_boundary_hammingBallHigh hn hxX hxlo⟩

end Papers.lipics_itcs_2023_84
