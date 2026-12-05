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
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority Lower Bound (Lemma 32)

This module formalizes Lemma 32 in Section 5.2.2 and Appendix A.2 of Iyer and Whitmeyer
(*Searching for Regularity in Bounded Functions*, LIPIcs ICALP 2023):

- **Lemma 32** (`lemma32_majority_lower`): for odd `n = 2 * m + 1` with `m ≥ 4096` (`n ≥ 8193`)
  and `δ ≤ 1 / (3 * √n)`, the majority function satisfies
  `r(signVal ∘ majority n, δ) ≥ (1 / 23) * √n`.
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators Nat

section MajorityLower

private theorem centralBinom_step (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
  rw [Nat.cast_choose ℝ (by omega : k + 1 ≤ 2 * (k + 1)),
    Nat.cast_choose ℝ (by omega : k ≤ 2 * k),
    show 2 * (k + 1) - (k + 1) = k + 1 by omega,
    show 2 * k - k = k by omega,
    show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem centralBinom_div_four_pow_lower (m : ℕ) :
    1 ≤ (4 * (m : ℝ) + 1) * (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hstep := centralBinom_step k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrat : ((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1) =
        ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) * (((2 * k).choose k : ℝ) / 4 ^ k) := by
      rw [pow_succ]
      have h1 : ((2 * (k + 1)).choose (k + 1) : ℝ) =
          2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hk_pos.ne', mul_comm _ ((k : ℝ) + 1)]
        push_cast at hstep ⊢
        exact hstep
      rw [h1]
      field_simp
      ring
    rw [hrat, mul_pow, ← mul_assoc]
    have hpoly : (4 * (k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) ^ 2 ≤
        (4 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 := by
      push_cast
      nlinarith
    have hfrac : (4 * (k : ℝ) + 1) ≤
        (4 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      exact hpoly
    calc
      1 ≤ (4 * (k : ℝ) + 1) * (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 := ih
      _ ≤ ((4 * ((k + 1 : ℕ) : ℝ) + 1) *
            ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2) *
            (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)

private theorem two_mul_fac_div_fac_le_pow (j : ℕ) :
    ((2 * j)! : ℝ) / (j ! : ℝ) ≤ (2 * (j : ℝ)) ^ j := by
  have hdesc : Nat.descFactorial (2 * j) j * j ! = (2 * j)! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
    rw [show 2 * j - j = j by omega] at hch
    nlinarith
  have hdesc_le : (Nat.descFactorial (2 * j) j : ℝ) ≤ (2 * (j : ℝ)) ^ j := by
    exact_mod_cast Nat.descFactorial_le_pow (2 * j) j
  rw [div_le_iff₀ (by positivity)]
  calc
    ((2 * j)! : ℝ) = (Nat.descFactorial (2 * j) j : ℝ) * (j ! : ℝ) := by exact_mod_cast hdesc.symm
    _ ≤ (2 * (j : ℝ)) ^ j * (j ! : ℝ) := mul_le_mul_of_nonneg_right hdesc_le (by positivity)

private theorem weight_single_add {n : ℕ} (i : Fin n) (x : BitString n) :
    weight (Pi.single i true + x) = if x i = true then weight x - 1 else weight x + 1 := by
  have hsupp : vecSupport (Pi.single i true + x) =
      if x i = true then (vecSupport x).erase i else insert i (vecSupport x) := by
    ext t
    rw [vecSupport_add, vecSupport_single, Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hxi : x i = true <;> by_cases hti : t = i
    · subst hti; simp [hxi]
    · simp [hxi, hti, mem_vecSupport]
    · subst hti; simp [hxi, mem_vecSupport]
    · simp [hxi, hti, mem_vecSupport]
  rw [← card_vecSupport, hsupp]
  cases hxi : x i
  · simp [Finset.card_insert_of_notMem (by simp [hxi] : i ∉ vecSupport x)]
  · simp [Finset.card_erase_of_mem (by simp [hxi] : i ∈ vecSupport x)]

private theorem choose_div_choose_le_factorial_pow {m j : ℕ} (hm : 1 ≤ m) (hjm : 2 * j ≤ m) :
    (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) ≤
      ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have ih' := ih (by omega)
    have hjm' : 2 * k + 2 ≤ m := hjm
    have hch1 : ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
        ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) := by
      exact_mod_cast (Nat.mul_comm _ _).trans (Nat.choose_succ_right_eq m k) |>.trans
        (Nat.mul_comm _ _)
    have hch2a : (2 * m).choose (2 * k + 1) * (2 * k + 1) =
        (2 * m).choose (2 * k) * (2 * m - 2 * k) := Nat.choose_succ_right_eq (2 * m) (2 * k)
    have hch2b : (2 * m).choose (2 * k + 2) * (2 * k + 2) =
        (2 * m).choose (2 * k + 1) * (2 * m - (2 * k + 1)) :=
      Nat.choose_succ_right_eq (2 * m) (2 * k + 1)
    have hch2 : ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) *
        ((2 * m).choose (2 * (k + 1)) : ℝ) =
        ((2 * m - 2 * k : ℕ) : ℝ) * ((2 * m - 2 * k - 1 : ℕ) : ℝ) *
          ((2 * m).choose (2 * k) : ℝ) := by
      have hnat : (2 * m).choose (2 * (k + 1)) * ((2 * k + 2) * (2 * k + 1)) =
          (2 * m).choose (2 * k) * ((2 * m - 2 * k) * (2 * m - 2 * k - 1)) := by
        calc
          (2 * m).choose (2 * (k + 1)) * ((2 * k + 2) * (2 * k + 1))
            = ((2 * m).choose (2 * k + 2) * (2 * k + 2)) * (2 * k + 1) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by ring]; ring
          _ = (2 * m).choose (2 * k + 1) * (2 * m - (2 * k + 1)) * (2 * k + 1) := by rw [hch2b]
          _ = ((2 * m).choose (2 * k + 1) * (2 * k + 1)) * (2 * m - 2 * k - 1) := by
              rw [show 2 * m - (2 * k + 1) = 2 * m - 2 * k - 1 by omega]; ring
          _ = (2 * m).choose (2 * k) * ((2 * m - 2 * k) * (2 * m - 2 * k - 1)) := by
              rw [hch2a]; ring
      have hnat2 : (2 * k + 2) * (2 * k + 1) * (2 * m).choose (2 * (k + 1)) =
          (2 * m - 2 * k) * (2 * m - 2 * k - 1) * (2 * m).choose (2 * k) := by
        calc
          (2 * k + 2) * (2 * k + 1) * (2 * m).choose (2 * (k + 1))
            = (2 * m).choose (2 * (k + 1)) * ((2 * k + 2) * (2 * k + 1)) := by ring
          _ = (2 * m).choose (2 * k) * ((2 * m - 2 * k) * (2 * m - 2 * k - 1)) := hnat
          _ = (2 * m - 2 * k) * (2 * m - 2 * k - 1) * (2 * m).choose (2 * k) := by ring
      exact_mod_cast hnat2
    have hpos_m : (0 : ℝ) < m := by exact_mod_cast hm
    have hpos_c1 : (0 : ℝ) < ((2 * m).choose (2 * k) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos_c2 : (0 : ℝ) < ((2 * m).choose (2 * (k + 1)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hm_sub : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := by
      rw [Nat.cast_sub (by omega)]
    have h2m_sub1 : ((2 * m - 2 * k : ℕ) : ℝ) = 2 * ((m : ℝ) - k) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2m_sub2 : (m : ℝ) ≤ ((2 * m - 2 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 2 * m - 2 * k - 1)
    have hmk_pos : (0 : ℝ) < (m : ℝ) - k := by
      have : k < m := by omega
      linarith [show (k : ℝ) < m from by exact_mod_cast this]
    have hstep_eq : (m.choose (k + 1) : ℝ) / ((2 * m).choose (2 * (k + 1)) : ℝ) =
        (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) /
          (((k + 1 : ℕ) : ℝ) * (2 * ((2 * m - 2 * k - 1 : ℕ) : ℝ)))) *
          ((m.choose k : ℝ) / ((2 * m).choose (2 * k) : ℝ)) := by
      have h1 : (m.choose (k + 1) : ℝ) =
          ((m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm _ ((k + 1 : ℕ) : ℝ)]
        exact hch1
      have h2 : ((2 * m).choose (2 * (k + 1)) : ℝ) =
          ((2 * m - 2 * k : ℕ) : ℝ) * ((2 * m - 2 * k - 1 : ℕ) : ℝ) /
            (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) *
            ((2 * m).choose (2 * k) : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff (by positivity),
          mul_comm _ (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))]
        exact hch2
      rw [h1, h2, hm_sub, h2m_sub1]
      have hne1 : (m : ℝ) - k ≠ 0 := hmk_pos.ne'
      have hne2 : ((2 * m - 2 * k - 1 : ℕ) : ℝ) ≠ 0 := (lt_of_lt_of_le hpos_m h2m_sub2).ne'
      field_simp
    have hfac_step : ((2 * (k + 1))! : ℝ) / (((k + 1)! : ℝ) * (2 * (m : ℝ)) ^ (k + 1)) =
        (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) /
          (((k + 1 : ℕ) : ℝ) * (2 * (m : ℝ)))) *
          (((2 * k)! : ℝ) / ((k ! : ℝ) * (2 * (m : ℝ)) ^ k)) := by
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [h2k, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ k, pow_succ']
      push_cast
      field_simp
      ring
    rw [hstep_eq, hfac_step]
    refine mul_le_mul ?_ ih' (by positivity) (by positivity)
    gcongr

private theorem choose_div_choose_le_half_pow {m j : ℕ} (hm : 1 ≤ m) (hjm : 2 * j ≤ m) :
    (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) ≤ (1 / 2 : ℝ) ^ j := by
  refine (choose_div_choose_le_factorial_pow hm hjm).trans ?_
  have h1 := two_mul_fac_div_fac_le_pow j
  have hpos_m : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j)
      = (((2 * j)! : ℝ) / (j ! : ℝ)) / (2 * (m : ℝ)) ^ j := by ring
    _ ≤ (2 * (j : ℝ)) ^ j / (2 * (m : ℝ)) ^ j := by gcongr
    _ = ((j : ℝ) / (m : ℝ)) ^ j := by
        rw [← div_pow, mul_div_mul_left _ _ two_ne_zero]
    _ ≤ (1 / 2 : ℝ) ^ j := by
        refine pow_le_pow_left₀ (by positivity) ?_ j
        rw [div_le_div_iff₀ hpos_m (by norm_num)]
        linarith [show (2 * (j : ℝ)) ≤ (m : ℝ) from by exact_mod_cast hjm]

private theorem card_coset_weight_le {n : ℕ} {V : Submodule Bool (BitString n)}
    {F_set : Finset (Fin n)} (hdisj : Disjoint (coordSubspace F_set) (orthogonal V))
    (c : BitString n) (K : ℕ) :
    (#((submoduleFinset (orthogonal V)).filter fun β => weight (c + β) ≤ K) : ℝ) ≤
      ∑ r ∈ Finset.range (K + 1), ((#F_setᶜ : ℕ).choose r : ℝ) := by
  classical
  let filt := (submoduleFinset (orthogonal V)).filter fun β => weight (c + β) ≤ K
  let tgt := (Finset.range (K + 1)).biUnion fun r => F_setᶜ.powersetCard r
  have hinj : ∀ β₁ ∈ filt, ∀ β₂ ∈ filt,
      vecSupport (c + β₁) ∩ F_setᶜ = vecSupport (c + β₂) ∩ F_setᶜ → β₁ = β₂ := by
    intro β₁ hβ₁ β₂ hβ₂ heq
    rw [Finset.mem_filter, mem_submoduleFinset] at hβ₁ hβ₂
    have hdiff_sub : β₁ + β₂ ∈ coordSubspace F_set := by
      intro i hiF
      have hiC : i ∈ F_setᶜ := Finset.mem_compl.mpr hiF
      have hiff : i ∈ vecSupport (c + β₁) ∩ F_setᶜ ↔ i ∈ vecSupport (c + β₂) ∩ F_setᶜ := by
        rw [heq]
      simp only [Finset.mem_inter, hiC, and_true, mem_vecSupport, Pi.add_apply,
        Bool.add_eq_xor] at hiff
      rw [Pi.add_apply, Bool.add_eq_xor]
      cases hc : c i <;> cases h1 : β₁ i <;> cases h2 : β₂ i <;> simp_all
    have hdiff_orth : β₁ + β₂ ∈ orthogonal V := (orthogonal V).add_mem hβ₁.1 hβ₂.1
    have hbot : β₁ + β₂ = 0 := Submodule.disjoint_def.mp hdisj _ hdiff_sub hdiff_orth
    have := congrArg (· + β₂) hbot
    simpa [add_assoc, BitString.add_self] using this
  have hmem_tgt : ∀ β ∈ filt, vecSupport (c + β) ∩ F_setᶜ ∈ tgt := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [Finset.mem_biUnion]
    refine ⟨#(vecSupport (c + β) ∩ F_setᶜ), Finset.mem_range.mpr ?_, Finset.mem_powersetCard.mpr ?_⟩
    · have hle : #(vecSupport (c + β) ∩ F_setᶜ) ≤ weight (c + β) := by
        rw [← card_vecSupport]
        exact Finset.card_le_card Finset.inter_subset_left
      omega
    · exact ⟨Finset.inter_subset_right, rfl⟩
  have hcard_le : #filt ≤ #tgt := Finset.card_le_card_of_injOn
    (fun β => vecSupport (c + β) ∩ F_setᶜ) hmem_tgt hinj
  have htgt_le : #tgt ≤ ∑ r ∈ Finset.range (K + 1), (#F_setᶜ).choose r := by
    refine (Finset.card_biUnion_le).trans ?_
    exact Finset.sum_le_sum fun r _ => by rw [Finset.card_powersetCard]
  exact_mod_cast hcard_le.trans htgt_le

private theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne, inv_eq_one_div]
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hsub : 1 - r ^ N ≤ 1 := by linarith
  have hdiv : (1 - r ^ N) / (1 - r) = (r ^ N - 1) / (r - 1) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [← hdiv]
  exact div_le_div_of_nonneg_right hsub (by linarith)

private theorem majority_abs_fourierCoeff_eq {m j : ℕ} {S : Finset (Fin (2 * m + 1))}
    (hS : #S = 2 * j + 1) :
    |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| =
      (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) *
        (((2 * m).choose m : ℝ) / 4 ^ m) := by
  rw [fourierCoeff_signVal_majority_of_card_eq m j hS, mul_div_assoc, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]

private def sumC (C K : ℕ) : ℝ := ∑ r ∈ Finset.range (K + 1), (C.choose r : ℝ)

private theorem sumC_mono {C K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) : sumC C K₁ ≤ sumC C K₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity

private theorem sumC_le_two_pow (C K : ℕ) : sumC C K ≤ (2 : ℝ) ^ C := by
  dsimp only [sumC]
  have hsplit : ∑ r ∈ Finset.range (K + 1), (C.choose r : ℝ) =
      ∑ r ∈ Finset.range (min (K + 1) (C + 1)), (C.choose r : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun r hr1 hr2 => ?_
    rw [Finset.mem_range] at hr1 hr2
    have hgt : C < r := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [hsplit]
  have hle : ∑ r ∈ Finset.range (min (K + 1) (C + 1)), (C.choose r : ℝ) ≤
      ∑ r ∈ Finset.range (C + 1), (C.choose r : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right _ _))
      fun _ _ _ => by positivity
  exact hle.trans_eq (by exact_mod_cast Nat.sum_range_choose C)

private theorem majority_low_part_bound {n C j : ℕ}
    (V : Submodule Bool (BitString n)) {F : Finset (Fin n)}
    (hdisj : Disjoint (coordSubspace F) (orthogonal V)) (hFc : #Fᶜ = C)
    (I : Finset (Fin n)) (orthoNz : Finset (BitString n))
    (hortho : ∀ β ∈ orthoNz, β ∈ orthogonal V) :
    ∑ i ∈ I, ∑ β ∈ orthoNz,
      (if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) ≤
    (#I : ℝ) * sumC C (2 * j) + (2 * (j : ℝ) + 2) * sumC C (2 * j + 2) := by
  classical
  have hpt : ∀ i ∈ I, ∀ β ∈ orthoNz,
      (if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) ≤
      (if weight β ≤ 2 * j ∧ β i = false then (1 : ℝ) else 0) +
      (if weight β ≤ 2 * j + 2 ∧ β i = true then (1 : ℝ) else 0) := by
    intro i _ β _
    have hwt_step := weight_single_add i β
    cases hbi : β i
    · rw [hbi] at hwt_step
      simp only [Bool.false_eq_true, ↓reduceIte] at hwt_step
      by_cases heq : weight (Pi.single i true + β) = 2 * j + 1
      · have hw2j : weight β ≤ 2 * j := by omega
        simp only [heq, ↓reduceIte, hw2j, and_self, Bool.false_eq_true, and_false, add_zero,
          le_refl]
      · simp only [heq, ↓reduceIte]
        positivity
    · rw [hbi] at hwt_step
      simp only [↓reduceIte] at hwt_step
      by_cases heq : weight (Pi.single i true + β) = 2 * j + 1
      · have hw2j2 : weight β ≤ 2 * j + 2 := by omega
        simp only [heq, ↓reduceIte, Bool.true_eq_false, and_false, zero_add, hw2j2,
          and_self, le_refl]
      · simp only [heq, ↓reduceIte]
        positivity
  have h1 : (∑ i ∈ I, ∑ β ∈ orthoNz,
        (if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0)) ≤
      (∑ i ∈ I, ∑ β ∈ orthoNz, if weight β ≤ 2 * j ∧ β i = false then (1 : ℝ) else 0) +
      (∑ β ∈ orthoNz, ∑ i ∈ I, if weight β ≤ 2 * j + 2 ∧ β i = true then (1 : ℝ) else 0) := by
    have hle : (∑ i ∈ I, ∑ β ∈ orthoNz,
          (if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0)) ≤
        ∑ i ∈ I, ∑ β ∈ orthoNz,
          ((if weight β ≤ 2 * j ∧ β i = false then (1 : ℝ) else 0) +
           (if weight β ≤ 2 * j + 2 ∧ β i = true then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun β hβ => hpt i hi β hβ
    refine hle.trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
    conv_lhs => rhs; rw [Finset.sum_comm]
  have hrow_sum :
      (∑ i ∈ I, ∑ β ∈ orthoNz, if weight β ≤ 2 * j ∧ β i = false then (1 : ℝ) else 0) ≤
      (#I : ℝ) * sumC C (2 * j) := by
    have hrow : ∀ i ∈ I,
        (∑ β ∈ orthoNz, if weight β ≤ 2 * j ∧ β i = false then (1 : ℝ) else 0) ≤
          sumC C (2 * j) := fun i _ => by
      have hle : (∑ β ∈ orthoNz, if weight β ≤ 2 * j ∧ β i = false then (1 : ℝ) else 0) ≤
          (#((submoduleFinset (orthogonal V)).filter fun β => weight (0 + β) ≤ 2 * j) : ℝ) := by
        rw [Finset.sum_boole]
        simp only [zero_add]
        exact_mod_cast Finset.card_le_card fun β hβ => by
          rw [Finset.mem_filter] at hβ ⊢
          exact ⟨mem_submoduleFinset.mpr (hortho β hβ.1), hβ.2.1⟩
      have hcb := card_coset_weight_le hdisj 0 (2 * j)
      rw [hFc] at hcb
      exact hle.trans hcb
    exact (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcol_sum :
      (∑ β ∈ orthoNz, ∑ i ∈ I, if weight β ≤ 2 * j + 2 ∧ β i = true then (1 : ℝ) else 0) ≤
      (2 * (j : ℝ) + 2) * sumC C (2 * j + 2) := by
    have hcol : ∀ β ∈ orthoNz,
        (∑ i ∈ I, if weight β ≤ 2 * j + 2 ∧ β i = true then (1 : ℝ) else 0) ≤
          if weight β ≤ 2 * j + 2 then (2 * (j : ℝ) + 2) else 0 := fun β _ => by
      by_cases hwt : weight β ≤ 2 * j + 2
      · have hif : ∑ i ∈ I, (if weight β ≤ 2 * j + 2 ∧ β i = true then (1 : ℝ) else 0) =
            ∑ i ∈ I, if β i = true then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ => by simp only [hwt, true_and]
        rw [hif, Finset.sum_boole]
        simp only [hwt, ↓reduceIte]
        have hsub : (I.filter fun i => β i = true) ⊆ vecSupport β := fun i hi => by
          rw [Finset.mem_filter] at hi
          exact mem_vecSupport.mpr hi.2
        have hcard : #(I.filter fun i => β i = true) ≤ 2 * j + 2 :=
          (Finset.card_le_card hsub).trans (by rw [card_vecSupport]; exact hwt)
        exact_mod_cast hcard
      · have hif : ∑ i ∈ I, (if weight β ≤ 2 * j + 2 ∧ β i = true then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp only [hwt, false_and, ↓reduceIte]
        rw [hif]
        simp only [hwt, ↓reduceIte, le_refl]
    have hc1 := Finset.sum_le_sum hcol
    have hc2 : (∑ β ∈ orthoNz, if weight β ≤ 2 * j + 2 then (2 * (j : ℝ) + 2) else 0) =
        (2 * (j : ℝ) + 2) * ∑ β ∈ orthoNz, if weight β ≤ 2 * j + 2 then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by
        by_cases h : weight β ≤ 2 * j + 2
        · simp only [h, ↓reduceIte, mul_one]
        · simp only [h, ↓reduceIte, mul_zero]
    have hc3 : (2 * (j : ℝ) + 2) *
        (∑ β ∈ orthoNz, if weight β ≤ 2 * j + 2 then (1 : ℝ) else 0) ≤
        (2 * (j : ℝ) + 2) * sumC C (2 * j + 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle : (∑ β ∈ orthoNz, if weight β ≤ 2 * j + 2 then (1 : ℝ) else 0) ≤
          (#((submoduleFinset (orthogonal V)).filter
            fun β => weight (0 + β) ≤ 2 * j + 2) : ℝ) := by
        rw [Finset.sum_boole]
        simp only [zero_add]
        exact_mod_cast Finset.card_le_card fun β hβ => by
          rw [Finset.mem_filter] at hβ ⊢
          exact ⟨mem_submoduleFinset.mpr (hortho β hβ.1), hβ.2⟩
      have hcb := card_coset_weight_le hdisj 0 (2 * j + 2)
      rw [hFc] at hcb
      exact hle.trans hcb
    exact (hc1.trans_eq hc2).trans hc3
  exact h1.trans (add_le_add hrow_sum hcol_sum)

private theorem majority_high_part_bound {m C j : ℕ}
    (V : Submodule Bool (BitString (2 * m + 1))) {F : Finset (Fin (2 * m + 1))}
    (hdisj : Disjoint (coordSubspace F) (orthogonal V)) (hFc : #Fᶜ = C)
    (I : Finset (Fin (2 * m + 1))) (orthoNz : Finset (BitString (2 * m + 1)))
    (hortho : ∀ β ∈ orthoNz, β ∈ orthogonal V) :
    ∑ i ∈ I, ∑ β ∈ orthoNz,
      (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0) ≤
    (#I : ℝ) * sumC C (2 * j) + (2 * (j : ℝ) + 1) * sumC C (2 * j + 1) := by
  classical
  let allOnes : BitString (2 * m + 1) := fun _ => true
  have hwt_all : ∀ x : BitString (2 * m + 1), weight (allOnes + x) + weight x = 2 * m + 1 :=
      fun x => by
    have hcomp : vecSupport (allOnes + x) = (vecSupport x)ᶜ := by
      ext t
      rw [vecSupport_add, Finset.mem_symmDiff, mem_vecSupport, mem_vecSupport,
        Finset.mem_compl, mem_vecSupport]
      have h1 : allOnes t = true := rfl
      cases x t <;> simp [h1]
    rw [← card_vecSupport, ← card_vecSupport, hcomp, Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_add_cancel (by rw [card_vecSupport]; exact weight_le_length x)
  have hpt : ∀ i ∈ I, ∀ β ∈ orthoNz,
      (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0) ≤
      (if weight (allOnes + β) ≤ 2 * j ∧ (allOnes + β) i = false then (1 : ℝ) else 0) +
      (if weight (allOnes + β) ≤ 2 * j + 1 ∧ (allOnes + β) i = true then (1 : ℝ) else 0) := by
    intro i _ β _
    have hcomp_eq : allOnes + (Pi.single i true + β) = Pi.single i true + (allOnes + β) := by abel
    have hwt_flip := weight_single_add i (allOnes + β)
    have hsum_n := hwt_all (Pi.single i true + β)
    rw [hcomp_eq, hwt_flip] at hsum_n
    cases hbi : (allOnes + β) i
    · rw [hbi] at hsum_n
      simp only [Bool.false_eq_true, ↓reduceIte] at hsum_n
      by_cases heq : weight (Pi.single i true + β) = 2 * m + 1 - 2 * j
      · have hw2j : weight (allOnes + β) ≤ 2 * j := by omega
        simp only [heq, ↓reduceIte, hw2j, and_self, Bool.false_eq_true, and_false, add_zero,
          le_refl]
      · simp only [heq, ↓reduceIte]
        positivity
    · rw [hbi] at hsum_n
      simp only [↓reduceIte] at hsum_n
      by_cases heq : weight (Pi.single i true + β) = 2 * m + 1 - 2 * j
      · have hw2j1 : weight (allOnes + β) ≤ 2 * j + 1 := by omega
        simp only [heq, ↓reduceIte, Bool.true_eq_false, and_false, zero_add, hw2j1,
          and_self, le_refl]
      · simp only [heq, ↓reduceIte]
        positivity
  have h1 : (∑ i ∈ I, ∑ β ∈ orthoNz,
        (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) ≤
      (∑ i ∈ I, ∑ β ∈ orthoNz,
        if weight (allOnes + β) ≤ 2 * j ∧ (allOnes + β) i = false then (1 : ℝ) else 0) +
      (∑ β ∈ orthoNz, ∑ i ∈ I,
        if weight (allOnes + β) ≤ 2 * j + 1 ∧ (allOnes + β) i = true then (1 : ℝ) else 0) := by
    have hle : (∑ i ∈ I, ∑ β ∈ orthoNz,
          (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) ≤
        ∑ i ∈ I, ∑ β ∈ orthoNz,
          ((if weight (allOnes + β) ≤ 2 * j ∧ (allOnes + β) i = false then (1 : ℝ) else 0) +
           (if weight (allOnes + β) ≤ 2 * j + 1 ∧ (allOnes + β) i = true then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun β hβ => hpt i hi β hβ
    refine hle.trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
    conv_lhs => rhs; rw [Finset.sum_comm]
  have hrow_sum :
      (∑ i ∈ I, ∑ β ∈ orthoNz,
        if weight (allOnes + β) ≤ 2 * j ∧ (allOnes + β) i = false then (1 : ℝ) else 0) ≤
      (#I : ℝ) * sumC C (2 * j) := by
    have hrow : ∀ i ∈ I,
        (∑ β ∈ orthoNz,
          if weight (allOnes + β) ≤ 2 * j ∧ (allOnes + β) i = false then (1 : ℝ) else 0) ≤
          sumC C (2 * j) := fun i _ => by
      have hle : (∑ β ∈ orthoNz,
          if weight (allOnes + β) ≤ 2 * j ∧ (allOnes + β) i = false then (1 : ℝ) else 0) ≤
          (#((submoduleFinset (orthogonal V)).filter fun β => weight (allOnes + β) ≤
            2 * j) : ℝ) := by
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card fun β hβ => by
          rw [Finset.mem_filter] at hβ ⊢
          exact ⟨mem_submoduleFinset.mpr (hortho β hβ.1), hβ.2.1⟩
      have hcb := card_coset_weight_le hdisj allOnes (2 * j)
      rw [hFc] at hcb
      exact hle.trans hcb
    exact (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcol_sum :
      (∑ β ∈ orthoNz, ∑ i ∈ I,
        if weight (allOnes + β) ≤ 2 * j + 1 ∧ (allOnes + β) i = true then (1 : ℝ) else 0) ≤
      (2 * (j : ℝ) + 1) * sumC C (2 * j + 1) := by
    have hcol : ∀ β ∈ orthoNz,
        (∑ i ∈ I,
          if weight (allOnes + β) ≤ 2 * j + 1 ∧ (allOnes + β) i = true then (1 : ℝ) else 0) ≤
          if weight (allOnes + β) ≤ 2 * j + 1 then (2 * (j : ℝ) + 1) else 0 := fun β _ => by
      by_cases hwt : weight (allOnes + β) ≤ 2 * j + 1
      · have hif : ∑ i ∈ I, (if weight (allOnes + β) ≤ 2 * j + 1 ∧
            (allOnes + β) i = true then (1 : ℝ) else 0) =
            ∑ i ∈ I, if (allOnes + β) i = true then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ => by simp only [hwt, true_and]
        rw [hif, Finset.sum_boole]
        simp only [hwt, ↓reduceIte]
        have hsub : (I.filter fun i => (allOnes + β) i = true) ⊆ vecSupport (allOnes + β) :=
          fun i hi => by
            rw [Finset.mem_filter] at hi
            exact mem_vecSupport.mpr hi.2
        have hcard : #(I.filter fun i => (allOnes + β) i = true) ≤ 2 * j + 1 :=
          (Finset.card_le_card hsub).trans (by rw [card_vecSupport]; exact hwt)
        exact_mod_cast hcard
      · have hif : ∑ i ∈ I, (if weight (allOnes + β) ≤ 2 * j + 1 ∧
            (allOnes + β) i = true then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp only [hwt, false_and, ↓reduceIte]
        rw [hif]
        simp only [hwt, ↓reduceIte, le_refl]
    have hc1 := Finset.sum_le_sum hcol
    have hc2 : (∑ β ∈ orthoNz, if weight (allOnes + β) ≤ 2 * j + 1 then (2 * (j : ℝ) + 1) else 0) =
        (2 * (j : ℝ) + 1) *
          ∑ β ∈ orthoNz, if weight (allOnes + β) ≤ 2 * j + 1 then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by
        by_cases h : weight (allOnes + β) ≤ 2 * j + 1
        · simp only [h, ↓reduceIte, mul_one]
        · simp only [h, ↓reduceIte, mul_zero]
    have hc3 : (2 * (j : ℝ) + 1) *
        (∑ β ∈ orthoNz, if weight (allOnes + β) ≤ 2 * j + 1 then (1 : ℝ) else 0) ≤
        (2 * (j : ℝ) + 1) * sumC C (2 * j + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle : (∑ β ∈ orthoNz, if weight (allOnes + β) ≤ 2 * j + 1 then (1 : ℝ) else 0) ≤
          (#((submoduleFinset (orthogonal V)).filter
            fun β => weight (allOnes + β) ≤ 2 * j + 1) : ℝ) := by
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card fun β hβ => by
          rw [Finset.mem_filter] at hβ ⊢
          exact ⟨mem_submoduleFinset.mpr (hortho β hβ.1), hβ.2⟩
      have hcb := card_coset_weight_le hdisj allOnes (2 * j + 1)
      rw [hFc] at hcb
      exact hle.trans hcb
    exact (hc1.trans_eq hc2).trans hc3
  exact h1.trans (add_le_add hrow_sum hcol_sum)

private theorem majority_count_j_bound {m C j : ℕ}
    (V : Submodule Bool (BitString (2 * m + 1))) {F : Finset (Fin (2 * m + 1))}
    (hdisj : Disjoint (coordSubspace F) (orthogonal V)) (hFc : #Fᶜ = C)
    (I : Finset (Fin (2 * m + 1))) (hI_pos : (0 : ℝ) < (#I : ℝ))
    (orthoNz : Finset (BitString (2 * m + 1))) (hortho : ∀ β ∈ orthoNz, β ∈ orthogonal V) :
    ∑ i ∈ I, ∑ β ∈ orthoNz,
      ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
       (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) ≤
    (#I : ℝ) * (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (#I : ℝ)) * sumC C (2 * j + 2)) := by
  have hdist : ∀ i ∈ I,
      ∑ β ∈ orthoNz,
        ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
         (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) =
      (∑ β ∈ orthoNz, if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
      (∑ β ∈ orthoNz, if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0) :=
    fun _ _ => Finset.sum_add_distrib
  rw [Finset.sum_congr rfl hdist, Finset.sum_add_distrib]
  have hlow := majority_low_part_bound (j := j) V hdisj hFc I orthoNz hortho
  have hhigh := majority_high_part_bound (m := m) (j := j) V hdisj hFc I orthoNz hortho
  have hmono : sumC C (2 * j + 1) ≤ sumC C (2 * j + 2) := sumC_mono (by omega)
  have hadd1 := add_le_add hlow hhigh
  have hmul : (2 * (j : ℝ) + 1) * sumC C (2 * j + 1) ≤ (2 * (j : ℝ) + 1) * sumC C (2 * j + 2) :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  have hadd2 :
      ((#I : ℝ) * sumC C (2 * j) + (2 * (j : ℝ) + 2) * sumC C (2 * j + 2)) +
        ((#I : ℝ) * sumC C (2 * j) + (2 * (j : ℝ) + 1) * sumC C (2 * j + 1)) ≤
      (#I : ℝ) * (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (#I : ℝ)) * sumC C (2 * j + 2)) := by
    have hcancel : (#I : ℝ) * (((4 * (j : ℝ) + 3) / (#I : ℝ)) * sumC C (2 * j + 2)) =
        (4 * (j : ℝ) + 3) * sumC C (2 * j + 2) := by
      field_simp [hI_pos.ne']
    rw [mul_add, hcancel]
    linarith
  exact hadd1.trans hadd2

private theorem nat_succ_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ']
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

private theorem majority_SA_bound {m C M cardI : ℕ}
    (hM_sq : 256 * M ^ 2 ≤ m) (hCM : C ≤ M) (h4M : 4 ≤ M) (hmI : m ≤ cardI) :
    ∑ j ∈ (Finset.Icc 1 (m / 2)).filter fun j => j ≤ 2 * M,
      ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
        (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2)) ≤
      7 / 30 := by
  have hm_pos : 1 ≤ m := by nlinarith
  have hI_pos : (0 : ℝ) < (cardI : ℝ) := by exact_mod_cast (by omega : 0 < cardI)
  have hsumC_nn : ∀ K : ℕ, 0 ≤ sumC C K := fun _ => Finset.sum_nonneg fun _ _ => by positivity
  let S_A := (Finset.Icc 1 (m / 2)).filter fun j => j ≤ 2 * M
  have hterm_A : ∀ j ∈ S_A,
      ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
        (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2)) ≤
      (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ (j - 1) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1.1
    have hjm : 2 * j ≤ m := by omega
    have hjM : 2 * j ≤ 4 * M := by omega
    have hchoose_j : (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) ≤
        ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) :=
      choose_div_choose_le_factorial_pow (by omega) hjm
    have hfac_r_le : ∀ r ≤ 2 * j, (C.choose r : ℝ) * ((2 * j)! : ℝ) /
        ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) ≤ (1 / 32 : ℝ) ^ j := fun r hr => by
      have hcr : (C.choose r : ℝ) ≤ (C : ℝ) ^ r / (r ! : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : C.choose r * r ! ≤ C ^ r := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow C r
        exact_mod_cast hnat
      have hpow_fac : ((2 * j)! : ℝ) / (r ! : ℝ) ≤ ((2 * j : ℝ)) ^ (2 * j - r) := by
        rw [div_le_iff₀ (by positivity)]
        have hdesc : Nat.descFactorial (2 * j) (2 * j - r) * r ! = (2 * j)! := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hr]
          have := Nat.choose_mul_factorial_mul_factorial hr
          nlinarith
        have hdesc_le : (Nat.descFactorial (2 * j) (2 * j - r) : ℝ) ≤
          (2 * (j : ℝ)) ^ (2 * j - r) := by
          exact_mod_cast Nat.descFactorial_le_pow (2 * j) (2 * j - r)
        calc
          ((2 * j)! : ℝ) = (Nat.descFactorial (2 * j) (2 * j - r) : ℝ) * (r ! : ℝ) := by
              exact_mod_cast hdesc.symm
          _ ≤ (2 * (j : ℝ)) ^ (2 * j - r) * (r ! : ℝ) :=
              mul_le_mul_of_nonneg_right hdesc_le (by positivity)
      have hM_comb : (C : ℝ) ^ r * (2 * (j : ℝ)) ^ (2 * j - r) ≤ (4 * (M : ℝ)) ^ (2 * j) := by
        have hC_le : (C : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast (by omega : C ≤ 4 * M)
        have h2j_le : 2 * (j : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hjM
        calc
          (C : ℝ) ^ r * (2 * (j : ℝ)) ^ (2 * j - r)
            ≤ (4 * (M : ℝ)) ^ r * (4 * (M : ℝ)) ^ (2 * j - r) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hC_le r)
                (pow_le_pow_left₀ (by positivity) h2j_le _) (by positivity) (by positivity)
          _ = (4 * (M : ℝ)) ^ (r + (2 * j - r)) := (pow_add _ _ _).symm
          _ = (4 * (M : ℝ)) ^ (2 * j) := by rw [Nat.add_sub_cancel' hr]
      have hM_div : (4 * (M : ℝ)) ^ (2 * j) / (2 * (m : ℝ)) ^ j ≤ (1 / 32 : ℝ) ^ j := by
        rw [pow_mul, ← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ j
        rw [div_le_iff₀ (by positivity)]
        have hM_real : 256 * (M : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hM_sq
        linarith
      have hj_fac : (1 : ℝ) ≤ (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
      calc
        (C.choose r : ℝ) * ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j)
          ≤ ((C : ℝ) ^ r / (r ! : ℝ)) * ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) := by
            gcongr
        _ = ((C : ℝ) ^ r * (((2 * j)! : ℝ) / (r ! : ℝ))) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) := by
            ring
        _ ≤ ((C : ℝ) ^ r * (2 * (j : ℝ)) ^ (2 * j - r)) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) := by
            gcongr
        _ ≤ (4 * (M : ℝ)) ^ (2 * j) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) := by gcongr
        _ ≤ (4 * (M : ℝ)) ^ (2 * j) / (1 * (2 * (m : ℝ)) ^ j) := by gcongr
        _ = (4 * (M : ℝ)) ^ (2 * j) / (2 * (m : ℝ)) ^ j := by rw [one_mul]
        _ ≤ (1 / 32 : ℝ) ^ j := hM_div
    have hsum0 : ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) * sumC C (2 * j) ≤
        (2 * (j : ℝ) + 1) * (1 / 32 : ℝ) ^ j := by
      dsimp only [sumC]
      rw [Finset.mul_sum]
      calc
        ∑ r ∈ Finset.range (2 * j + 1),
            ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) * (C.choose r : ℝ)
          ≤ ∑ _r ∈ Finset.range (2 * j + 1), (1 / 32 : ℝ) ^ j := by
            refine Finset.sum_le_sum fun r hr => ?_
            have := hfac_r_le r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
            linarith [show ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) * (C.choose r : ℝ) =
              (C.choose r : ℝ) * ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j) by ring]
        _ = (2 * (j : ℝ) + 1) * (1 / 32 : ℝ) ^ j := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hpart1 : ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) * (2 * sumC C (2 * j)) ≤
        (4 * (j : ℝ) + 2) * (1 / 32 : ℝ) ^ j := by
      have hmul := mul_le_mul_of_nonneg_right hchoose_j
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hsumC_nn (2 * j)))
      linarith
    have hpart2 : ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
        (((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2)) ≤ (1 : ℝ) * (1 / 32 : ℝ) ^ j := by
      have hsumC_split : sumC C (2 * j + 2) = sumC C (2 * j) +
          ((C.choose (2 * j + 1) : ℝ) + (C.choose (2 * j + 2) : ℝ)) := by
        dsimp only [sumC]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      have hC1_nat : (4 * j + 3) * C.choose (2 * j + 1) ≤ 3 * C * C.choose (2 * j) := by
        have h1 : (4 * j + 3) * C.choose (2 * j + 1) ≤
          3 * ((2 * j + 1) * C.choose (2 * j + 1)) := by
          nlinarith
        have h2 : (2 * j + 1) * C.choose (2 * j + 1) ≤ C * C.choose (2 * j) := by
          rw [mul_comm, Nat.choose_succ_right_eq, mul_comm C]
          exact Nat.mul_le_mul_left _ (Nat.sub_le C (2 * j))
        nlinarith
      have hC2_nat : (4 * j + 3) * C.choose (2 * j + 2) ≤ C ^ 2 * C.choose (2 * j) := by
        have hj4 : 4 * j + 3 ≤ (2 * j + 1) * (2 * j + 2) := by nlinarith
        have h1 : (4 * j + 3) * C.choose (2 * j + 2) ≤
            (2 * j + 1) * ((2 * j + 2) * C.choose (2 * j + 2)) := by
          nlinarith [Nat.zero_le (C.choose (2 * j + 2))]
        have h2 : (2 * j + 2) * C.choose (2 * j + 2) ≤ C * C.choose (2 * j + 1) := by
          rw [mul_comm, Nat.choose_succ_right_eq, mul_comm C]
          exact Nat.mul_le_mul_left _ (Nat.sub_le C (2 * j + 1))
        have h3 : (2 * j + 1) * C.choose (2 * j + 1) ≤ C * C.choose (2 * j) := by
          rw [mul_comm, Nat.choose_succ_right_eq, mul_comm C]
          exact Nat.mul_le_mul_left _ (Nat.sub_le C (2 * j))
        have h4 : (2 * j + 1) * ((2 * j + 2) * C.choose (2 * j + 2)) ≤
            C * ((2 * j + 1) * C.choose (2 * j + 1)) := by
          calc
            (2 * j + 1) * ((2 * j + 2) * C.choose (2 * j + 2))
              ≤ (2 * j + 1) * (C * C.choose (2 * j + 1)) := Nat.mul_le_mul_left _ h2
            _ = C * ((2 * j + 1) * C.choose (2 * j + 1)) := by ring
        calc
          (4 * j + 3) * C.choose (2 * j + 2)
            ≤ (2 * j + 1) * ((2 * j + 2) * C.choose (2 * j + 2)) := h1
          _ ≤ C * ((2 * j + 1) * C.choose (2 * j + 1)) := h4
          _ ≤ C * (C * C.choose (2 * j)) := Nat.mul_le_mul_left _ h3
          _ = C ^ 2 * C.choose (2 * j) := by ring
      let fac : ℝ := ((2 * j)! : ℝ) / ((j ! : ℝ) * (2 * (m : ℝ)) ^ j)
      have hfac_nn : 0 ≤ fac := by positivity
      have hC0_fac : (C.choose (2 * j) : ℝ) * fac ≤ (1 / 32 : ℝ) ^ j := by
        simpa [fac, mul_div_assoc'] using hfac_r_le (2 * j) le_rfl
      have hC1_real : (4 * (j : ℝ) + 3) * (C.choose (2 * j + 1) : ℝ) * fac ≤
          3 * (M : ℝ) * (1 / 32 : ℝ) ^ j := by
        have hr : (4 * (j : ℝ) + 3) * (C.choose (2 * j + 1) : ℝ) ≤
            3 * (C : ℝ) * (C.choose (2 * j) : ℝ) := by exact_mod_cast hC1_nat
        have hCM_r : (C : ℝ) ≤ (M : ℝ) := by exact_mod_cast hCM
        calc
          (4 * (j : ℝ) + 3) * (C.choose (2 * j + 1) : ℝ) * fac
            ≤ 3 * (C : ℝ) * ((C.choose (2 * j) : ℝ) * fac) := by
              nlinarith [mul_le_mul_of_nonneg_right hr hfac_nn]
          _ ≤ 3 * (M : ℝ) * (1 / 32 : ℝ) ^ j :=
              mul_le_mul (by nlinarith) hC0_fac (by positivity) (by positivity)
      have hC2_real : (4 * (j : ℝ) + 3) * (C.choose (2 * j + 2) : ℝ) * fac ≤
          (M : ℝ) ^ 2 * (1 / 32 : ℝ) ^ j := by
        have hr : (4 * (j : ℝ) + 3) * (C.choose (2 * j + 2) : ℝ) ≤
            (C : ℝ) ^ 2 * (C.choose (2 * j) : ℝ) := by exact_mod_cast hC2_nat
        have hCM_r : (C : ℝ) ≤ (M : ℝ) := by exact_mod_cast hCM
        have hCsq : (C : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hCM_r 2
        calc
          (4 * (j : ℝ) + 3) * (C.choose (2 * j + 2) : ℝ) * fac
            ≤ (C : ℝ) ^ 2 * ((C.choose (2 * j) : ℝ) * fac) := by
              nlinarith [mul_le_mul_of_nonneg_right hr hfac_nn]
          _ ≤ (M : ℝ) ^ 2 * (1 / 32 : ℝ) ^ j :=
              mul_le_mul hCsq hC0_fac (by positivity) (by positivity)
      have hsum_all : (4 * (j : ℝ) + 3) * sumC C (2 * j + 2) * fac ≤
          (cardI : ℝ) * (1 / 32 : ℝ) ^ j := by
        have hexp : (4 * (j : ℝ) + 3) * sumC C (2 * j + 2) * fac =
            (4 * (j : ℝ) + 3) * (fac * sumC C (2 * j)) +
            (4 * (j : ℝ) + 3) * (C.choose (2 * j + 1) : ℝ) * fac +
            (4 * (j : ℝ) + 3) * (C.choose (2 * j + 2) : ℝ) * fac := by
          rw [hsumC_split]; ring
        have h1 : (4 * (j : ℝ) + 3) * (fac * sumC C (2 * j)) ≤
            (4 * (j : ℝ) + 3) * ((2 * (j : ℝ) + 1) * (1 / 32 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hsum0 (by positivity)
        have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h4M
        have hj_le : (j : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hj.2
        have hpoly : (4 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1) + 3 * (M : ℝ) + (M : ℝ) ^ 2 ≤
            256 * (M : ℝ) ^ 2 := by nlinarith
        have hMm : 256 * (M : ℝ) ^ 2 ≤ (cardI : ℝ) := by
          have : 256 * M ^ 2 ≤ cardI := hM_sq.trans hmI
          exact_mod_cast this
        calc
          (4 * (j : ℝ) + 3) * sumC C (2 * j + 2) * fac
            ≤ (4 * (j : ℝ) + 3) * ((2 * (j : ℝ) + 1) * (1 / 32 : ℝ) ^ j) +
                3 * (M : ℝ) * (1 / 32 : ℝ) ^ j + (M : ℝ) ^ 2 * (1 / 32 : ℝ) ^ j := by
              rw [hexp]; linarith
          _ = ((4 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1) + 3 * (M : ℝ) + (M : ℝ) ^ 2) *
                (1 / 32 : ℝ) ^ j := by ring
          _ ≤ (cardI : ℝ) * (1 / 32 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right (hpoly.trans hMm) (by positivity)
      have hpos_rhs : 0 ≤ ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2) :=
        mul_nonneg (by positivity) (hsumC_nn (2 * j + 2))
      calc
        ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
            (((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2))
          ≤ fac * (((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2)) :=
            mul_le_mul_of_nonneg_right hchoose_j hpos_rhs
        _ = ((4 * (j : ℝ) + 3) * sumC C (2 * j + 2) * fac) / (cardI : ℝ) := by ring
        _ ≤ ((cardI : ℝ) * (1 / 32 : ℝ) ^ j) / (cardI : ℝ) :=
            div_le_div_of_nonneg_right hsum_all hI_pos.le
        _ = 1 * (1 / 32 : ℝ) ^ j := by field_simp [hI_pos.ne']
    have hj_le_pow : (j : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by
      rcases j with _ | j'
      · omega
      · simp only [Nat.add_sub_cancel]
        exact_mod_cast nat_succ_le_two_pow j'
    have hpow_split : (1 / 32 : ℝ) ^ j = (1 / 32 : ℝ) * (1 / 32 : ℝ) ^ (j - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hj1]
    have h7j : (4 * (j : ℝ) + 3) * (1 / 32 : ℝ) ^ j ≤ (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ (j - 1) := by
      have h4j3 : 4 * (j : ℝ) + 3 ≤ 7 * (j : ℝ) := by
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        linarith
      rw [hpow_split]
      calc
        (4 * (j : ℝ) + 3) * ((1 / 32 : ℝ) * (1 / 32 : ℝ) ^ (j - 1))
          ≤ (7 * (j : ℝ)) * ((1 / 32 : ℝ) * (1 / 32 : ℝ) ^ (j - 1)) := by gcongr
        _ ≤ (7 * (2 : ℝ) ^ (j - 1)) * ((1 / 32 : ℝ) * (1 / 32 : ℝ) ^ (j - 1)) := by gcongr
        _ = (7 / 32 : ℝ) * (2 * (1 / 32 : ℝ)) ^ (j - 1) := by rw [mul_pow]; ring
        _ = (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ (j - 1) := by norm_num
    linarith
  have hsum_sub : ∑ j ∈ S_A, (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ (j - 1) ≤
      ∑ t ∈ Finset.range (m / 2 + 1), (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ t := by
    have hinj : ∀ a ∈ (S_A : Set ℕ), ∀ b ∈ (S_A : Set ℕ), a - 1 = b - 1 → a = b :=
        fun a ha b hb heq => by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    have hEq : ∑ j ∈ S_A, (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ (j - 1) =
        ∑ t ∈ S_A.image (fun j => j - 1), (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ t :=
      (Finset.sum_image (f := fun t => (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ t) hinj).symm
    rw [hEq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun j hj => ?_)
      fun _ _ _ => by positivity
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  have hgeom : ∑ t ∈ Finset.range (m / 2 + 1), (7 / 32 : ℝ) * (1 / 16 : ℝ) ^ t ≤ 7 / 30 := by
    rw [← Finset.mul_sum]
    have h1 := geom_sum_le_inv_one_sub (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num) (m / 2 + 1)
    norm_num at h1
    linarith
  exact (Finset.sum_le_sum hterm_A).trans (hsum_sub.trans hgeom)

private theorem majority_SB_bound {m C M cardI : ℕ}
    (hm4096 : 4096 ≤ m) (hCM : C ≤ M) (h4M : 4 ≤ M) (hmI : m ≤ cardI) :
    ∑ j ∈ (Finset.Icc 1 (m / 2)).filter fun j => 2 * M < j,
      ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
        (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2)) ≤
      401 / 1600 := by
  have hm_pos : 1 ≤ m := by omega
  have hI_pos : (0 : ℝ) < (cardI : ℝ) := by exact_mod_cast (by omega : 0 < cardI)
  have hsumC_nn : ∀ K : ℕ, 0 ≤ sumC C K := fun _ => Finset.sum_nonneg fun _ _ => by positivity
  let S_B := (Finset.Icc 1 (m / 2)).filter fun j => 2 * M < j
  have hterm_B : ∀ j ∈ S_B,
      ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
        (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2)) ≤
      (401 / 3200 : ℝ) * (1 / 2 : ℝ) ^ (j - (2 * M + 1)) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hhalf := choose_div_choose_le_half_pow (m := m) (j := j) (by omega) (by omega)
    have h4j_le : (4 * (j : ℝ) + 3) / (cardI : ℝ) ≤ 201 / 100 := by
      rw [div_le_iff₀ hI_pos]
      have hnum : ((4 * j + 3 : ℕ) : ℝ) * 100 ≤ 201 * (cardI : ℝ) := by
        exact_mod_cast (by omega : (4 * j + 3) * 100 ≤ 201 * cardI)
      push_cast at hnum
      linarith
    have h2sum : 2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2) ≤
        (401 / 100 : ℝ) * (2 : ℝ) ^ C := by
      have hs1 := sumC_le_two_pow C (2 * j)
      have hs2 := sumC_le_two_pow C (2 * j + 2)
      have hprod : ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2) ≤
          (201 / 100 : ℝ) * (2 : ℝ) ^ C :=
        mul_le_mul h4j_le hs2 (hsumC_nn _) (by norm_num)
      linarith
    have hpow_ge : C + 5 ≤ j := by omega
    have hpow_eq : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ C = (1 / 2 : ℝ) ^ (j - C) := by
      have hjC : C ≤ j := by omega
      have hj_add : j = C + (j - C) := (Nat.add_sub_cancel' hjC).symm
      conv_lhs => rw [hj_add, pow_add]
      have hcancel : (1 / 2 : ℝ) ^ C * (2 : ℝ) ^ C = 1 := by
        rw [← mul_pow]; norm_num
      rw [mul_right_comm, hcancel, one_mul]
    have hpow_le : (1 / 2 : ℝ) ^ (j - C) ≤ (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (j - (2 * M + 1)) := by
      have hshift : 5 + (j - (2 * M + 1)) ≤ j - C := by omega
      calc
        (1 / 2 : ℝ) ^ (j - C) ≤ (1 / 2 : ℝ) ^ (5 + (j - (2 * M + 1))) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hshift
        _ = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ (j - (2 * M + 1)) := by rw [pow_add]; norm_num
    have hmul1 : ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
        (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2)) ≤
        (401 / 100 : ℝ) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ C) := by
      have hsum_nn : 0 ≤ 2 * sumC C (2 * j) +
          ((4 * (j : ℝ) + 3) / (cardI : ℝ)) * sumC C (2 * j + 2) :=
        add_nonneg (mul_nonneg (by norm_num) (hsumC_nn _))
          (mul_nonneg (by positivity) (hsumC_nn _))
      have h1 := mul_le_mul hhalf h2sum hsum_nn (by positivity)
      linarith
    rw [hpow_eq] at hmul1
    have hmul2 : (401 / 100 : ℝ) * (1 / 2 : ℝ) ^ (j - C) ≤
        (401 / 3200 : ℝ) * (1 / 2 : ℝ) ^ (j - (2 * M + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 401 / 100)
      linarith
    exact hmul1.trans hmul2
  have hsum_sub : ∑ j ∈ S_B, (401 / 3200 : ℝ) * (1 / 2 : ℝ) ^ (j - (2 * M + 1)) ≤
      ∑ t ∈ Finset.range (m / 2 + 1), (401 / 3200 : ℝ) * (1 / 2 : ℝ) ^ t := by
    have hinj : ∀ a ∈ (S_B : Set ℕ), ∀ b ∈ (S_B : Set ℕ),
        a - (2 * M + 1) = b - (2 * M + 1) → a = b := fun a ha b hb heq => by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    have hEq : ∑ j ∈ S_B, (401 / 3200 : ℝ) * (1 / 2 : ℝ) ^ (j - (2 * M + 1)) =
        ∑ t ∈ S_B.image (fun j => j - (2 * M + 1)), (401 / 3200 : ℝ) * (1 / 2 : ℝ) ^ t :=
      (Finset.sum_image (f := fun t => (401 / 3200 : ℝ) * (1 / 2 : ℝ) ^ t) hinj).symm
    rw [hEq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun j hj => ?_)
      fun _ _ _ => by positivity
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  have hgeom : ∑ t ∈ Finset.range (m / 2 + 1), (401 / 3200 : ℝ) * (1 / 2 : ℝ) ^ t ≤
      401 / 1600 := by
    rw [← Finset.mul_sum]
    have h1 := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (m / 2 + 1)
    norm_num at h1
    linarith
  exact (Finset.sum_le_sum hterm_B).trans (hsum_sub.trans hgeom)

private theorem majority_err_split_bound {m C M : ℕ}
    (V : Submodule Bool (BitString (2 * m + 1))) {F : Finset (Fin (2 * m + 1))}
    (hdisj : Disjoint (coordSubspace F) (orthogonal V)) (hFc : #Fᶜ = C)
    (I : Finset (Fin (2 * m + 1))) (hI_pos : (0 : ℝ) < (#I : ℝ))
    (orthoNz : Finset (BitString (2 * m + 1))) (hortho : ∀ β ∈ orthoNz, β ∈ orthogonal V)
    (f : BitString (2 * m + 1) → ℝ) (μ₀ : ℝ) (hμ₀_nn : 0 ≤ μ₀)
    (hcoeff_bd : ∀ i ∈ I, ∀ β ∈ orthoNz,
      |vecFourierCoeff f (Pi.single i true + β)| ≤
        ∑ j ∈ Finset.Icc 1 (m / 2),
          (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀ *
            ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
             (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0))) :
    (#I : ℝ)⁻¹ * ∑ i ∈ I, ∑ β ∈ orthoNz,
        |vecFourierCoeff f (Pi.single i true + β)| ≤
      μ₀ * (∑ j ∈ (Finset.Icc 1 (m / 2)).filter fun j => j ≤ 2 * M,
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
            (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (#I : ℝ)) * sumC C (2 * j + 2)) +
        ∑ j ∈ (Finset.Icc 1 (m / 2)).filter fun j => 2 * M < j,
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ)) *
            (2 * sumC C (2 * j) + ((4 * (j : ℝ) + 3) / (#I : ℝ)) * sumC C (2 * j + 2))) := by
  have h1 : ∑ i ∈ I, ∑ β ∈ orthoNz,
        |vecFourierCoeff f (Pi.single i true + β)| ≤
      ∑ j ∈ Finset.Icc 1 (m / 2),
        (((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
          ((#I : ℝ) * (2 * sumC C (2 * j) +
            ((4 * (j : ℝ) + 3) / (#I : ℝ)) * sumC C (2 * j + 2)))) := by
    have hstep1 : ∑ i ∈ I, ∑ β ∈ orthoNz, |vecFourierCoeff f (Pi.single i true + β)| ≤
        ∑ i ∈ I, ∑ β ∈ orthoNz, ∑ j ∈ Finset.Icc 1 (m / 2),
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
            ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
             (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun β hβ => hcoeff_bd i hi β hβ
    have hswap1 : ∀ i ∈ I,
        ∑ β ∈ orthoNz, ∑ j ∈ Finset.Icc 1 (m / 2),
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
            ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
             (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) =
        ∑ j ∈ Finset.Icc 1 (m / 2), ∑ β ∈ orthoNz,
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
            ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
             (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) :=
      fun _ _ => Finset.sum_comm
    have hpull : ∀ j ∈ Finset.Icc 1 (m / 2),
        ∑ i ∈ I, ∑ β ∈ orthoNz,
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
            ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
             (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) =
        ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
          ∑ i ∈ I, ∑ β ∈ orthoNz,
            ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
             (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) :=
      fun j _ => by simp_rw [← Finset.mul_sum]
    have hswap_eq :
        ∑ i ∈ I, ∑ β ∈ orthoNz, ∑ j ∈ Finset.Icc 1 (m / 2),
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
            ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
             (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) =
        ∑ j ∈ Finset.Icc 1 (m / 2),
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
            ∑ i ∈ I, ∑ β ∈ orthoNz,
              ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
               (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) := by
      rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
      exact Finset.sum_congr rfl hpull
    have hstep2 :
        ∑ j ∈ Finset.Icc 1 (m / 2),
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
            ∑ i ∈ I, ∑ β ∈ orthoNz,
              ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
               (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) ≤
        ∑ j ∈ Finset.Icc 1 (m / 2),
          (((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) * μ₀) *
            ((#I : ℝ) * (2 * sumC C (2 * j) +
              ((4 * (j : ℝ) + 3) / (#I : ℝ)) * sumC C (2 * j + 2)))) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (majority_count_j_bound (m := m) (j := j) V hdisj hFc I hI_pos orthoNz hortho)
        (by positivity)
    exact (hstep1.trans_eq hswap_eq).trans hstep2
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hI_pos.le)
  have hcancel : ∀ a b : ℝ, (#I : ℝ)⁻¹ * (a * μ₀ * ((#I : ℝ) * b)) = μ₀ * (a * b) := fun a b => by
    field_simp [hI_pos.ne']
  refine h2.trans_eq ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m / 2)) (fun j => j ≤ 2 * M)]
  simp_rw [not_le]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => hcancel _ _
  · refine Finset.sum_congr rfl fun j _ => hcancel _ _

private theorem sqrt_contr_helper (n : ℕ) (hn : 0 < n) :
    1 / (3 * Real.sqrt (n : ℝ)) < (1 / 2 : ℝ) / Real.sqrt (2 * (n : ℝ)) := by
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq2_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_lt_div_iff₀ (by positivity) (by positivity)]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

private theorem lemma32_coeff_bound {m : ℕ} (V : Submodule Bool (BitString (2 * m + 1)))
    (I : Finset (Fin (2 * m + 1)))
    (hI_uniq : ∀ i ∈ I, ∀ β ∈ orthogonal V, weight (Pi.single i true + β) = 1 → β = 0)
    (hI_notAll : ∀ i ∈ I, ∀ β ∈ orthogonal V,
      Pi.single i true + β ≠ (fun _ => true : BitString (2 * m + 1)))
    (i : Fin (2 * m + 1)) (hi : i ∈ I)
    (β : BitString (2 * m + 1)) (hβ_ne : β ≠ 0) (hβ_mem : β ∈ orthogonal V) :
    |vecFourierCoeff (fun x => signVal (majority (2 * m + 1) x)) (Pi.single i true + β)| ≤
      ∑ j ∈ Finset.Icc 1 (m / 2),
        ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) *
          (((2 * m).choose m : ℝ) / 4 ^ m)) *
          ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
           (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0)) := by
  have hμ₀_nn : (0 : ℝ) ≤ ((2 * m).choose m : ℝ) / 4 ^ m := by positivity
  let w := weight (Pi.single i true + β)
  rcases Nat.even_or_odd w with hw_even | hw_odd
  · have hf0 : vecFourierCoeff (fun x => signVal (majority (2 * m + 1) x))
        (Pi.single i true + β) = 0 := by
      rw [vecFourierCoeff_eq_fourierCoeff]
      exact fourierCoeff_signVal_majority_of_even m (by rwa [card_vecSupport])
    rw [hf0, abs_zero]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (by positivity)
  · have hw_ne1 : w ≠ 1 := fun h1 => hβ_ne (hI_uniq i hi β hβ_mem h1)
    have hw_lt_n : w < 2 * m + 1 := by
      have hle := weight_le_length (Pi.single i true + β)
      have hne := hI_notAll i hi β hβ_mem
      by_contra hge
      have heq_n : weight (Pi.single i true + β) = 2 * m + 1 := by omega
      apply hne
      funext t
      have hmem_t : t ∈ vecSupport (Pi.single i true + β) := by
        have huniv : vecSupport (Pi.single i true + β) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [card_vecSupport, heq_n, Fintype.card_fin])
        rw [huniv]
        exact Finset.mem_univ t
      exact mem_vecSupport.mp hmem_t
    obtain ⟨t, ht⟩ := hw_odd
    have ht_bd : 1 ≤ t ∧ t ≤ m - 1 := by omega
    by_cases ht_half : t ≤ m / 2
    · have hj_mem : t ∈ Finset.Icc 1 (m / 2) := Finset.mem_Icc.mpr ⟨ht_bd.1, ht_half⟩
      have hf_eq : |vecFourierCoeff (fun x => signVal (majority (2 * m + 1) x))
          (Pi.single i true + β)| =
          (m.choose t : ℝ) / ((2 * m).choose (2 * t) : ℝ) *
            (((2 * m).choose m : ℝ) / 4 ^ m) := by
        rw [vecFourierCoeff_eq_fourierCoeff]
        exact majority_abs_fourierCoeff_eq (by rw [card_vecSupport]; exact ht)
      rw [hf_eq]
      refine Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (by positivity)) hj_mem
        |>.trans' ?_
      have hif : (if weight (Pi.single i true + β) = 2 * t + 1 then (1 : ℝ) else 0) = 1 := by
        simp [w, ht]
      rw [hif]
      nlinarith [show (0 : ℝ) ≤ if weight (Pi.single i true + β) = 2 * m + 1 - 2 * t
          then 1 else 0 by positivity,
        show (0 : ℝ) ≤ (m.choose t : ℝ) / ((2 * m).choose (2 * t) : ℝ) *
          (((2 * m).choose m : ℝ) / 4 ^ m) by positivity]
    · let j := m - t
      have hj_mem : j ∈ Finset.Icc 1 (m / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hf_eq : |vecFourierCoeff (fun x => signVal (majority (2 * m + 1) x))
          (Pi.single i true + β)| =
          (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) *
            (((2 * m).choose m : ℝ) / 4 ^ m) := by
        rw [vecFourierCoeff_eq_fourierCoeff]
        obtain ⟨T, -, hT_card⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset (Fin (2 * m + 1))))
          (by rw [Finset.card_univ, Fintype.card_fin]; omega :
            2 * j + 1 ≤ #(Finset.univ : Finset (Fin (2 * m + 1))))
        have hsum_card : #(vecSupport (Pi.single i true + β)) + #T = 2 * m + 2 := by
          rw [card_vecSupport, hT_card]; omega
        have hrel := fourierCoeff_signVal_majority_of_card_add_card m hsum_card
        have hrev : fourierCoeff (fun x => signVal (majority (2 * m + 1) x))
            (vecSupport (Pi.single i true + β)) =
            (-1) ^ m * fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) T := by
          have := congrArg ((-1 : ℝ) ^ m * ·) hrel
          simpa [← mul_assoc, ← pow_add, show m + m = 2 * m by ring] using this.symm
        rw [hrev, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact majority_abs_fourierCoeff_eq hT_card
      rw [hf_eq]
      refine Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (by positivity)) hj_mem
        |>.trans' ?_
      have hif : (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0) =
        1 := by
        simp [w, ht, j]; omega
      rw [hif]
      nlinarith [show (0 : ℝ) ≤ if weight (Pi.single i true + β) = 2 * j + 1
          then 1 else 0 by positivity,
        show (0 : ℝ) ≤ (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) *
          (((2 * m).choose m : ℝ) / 4 ^ m) by positivity]

private theorem lemma32_contradiction_aux {m C : ℕ} (hm : 4096 ≤ m) (hC_bound : 256 * C ^ 2 ≤ m)
    {δ : ℝ} (hδ : δ ≤ 1 / (3 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)))
    (V : Submodule Bool (BitString (2 * m + 1))) {F : Finset (Fin (2 * m + 1))}
    (hdisj : Disjoint (coordSubspace F) (orthogonal V)) (hFc : #Fᶜ = C)
    (I : Finset (Fin (2 * m + 1))) (hI_ge_m : m ≤ #I)
    (orthoNz : Finset (BitString (2 * m + 1))) (hortho_mem : ∀ β ∈ orthoNz, β ∈ orthogonal V)
    (havg : ((2 * m).choose m : ℝ) / 4 ^ m ≤ δ + (#I : ℝ)⁻¹ * ∑ i ∈ I,
      ∑ β ∈ orthoNz,
        |vecFourierCoeff (fun x => signVal (majority (2 * m + 1) x)) (Pi.single i true + β)|)
    (hcoeff_bd : ∀ i ∈ I, ∀ β ∈ orthoNz,
      |vecFourierCoeff (fun x => signVal (majority (2 * m + 1) x)) (Pi.single i true + β)| ≤
        ∑ j ∈ Finset.Icc 1 (m / 2),
          ((m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) *
            (((2 * m).choose m : ℝ) / 4 ^ m)) *
            ((if weight (Pi.single i true + β) = 2 * j + 1 then (1 : ℝ) else 0) +
             (if weight (Pi.single i true + β) = 2 * m + 1 - 2 * j then (1 : ℝ) else 0))) :
    False := by
  let M : ℕ := max C 4
  have hCM : C ≤ M := le_max_left C 4
  have h4M : 4 ≤ M := le_max_right C 4
  have hM_sq : 256 * M ^ 2 ≤ m := by
    dsimp only [M]
    have : max C 4 = C ∨ max C 4 = 4 := max_choice C 4
    rcases this with h | h <;> rw [h]
    · exact hC_bound
    · omega
  have hI_pos : (0 : ℝ) < (#I : ℝ) := by exact_mod_cast (by omega : 0 < #I)
  let μ₀ : ℝ := ((2 * m).choose m : ℝ) / 4 ^ m
  have hμ₀_pos : 0 < μ₀ := by
    have := Nat.choose_pos (by omega : m ≤ 2 * m)
    positivity
  have herr_split := majority_err_split_bound (M := M) V hdisj hFc I hI_pos
    orthoNz hortho_mem (fun x => signVal (majority (2 * m + 1) x)) μ₀ hμ₀_pos.le hcoeff_bd
  have hSA_bd := majority_SA_bound hM_sq hCM h4M hI_ge_m (cardI := #I)
  have hSB_bd := majority_SB_bound hm hCM h4M hI_ge_m (cardI := #I)
  have hsum_le : (7 / 30 : ℝ) + 401 / 1600 ≤ 1 / 2 := by norm_num
  have herr_lt_half : (#I : ℝ)⁻¹ * ∑ i ∈ I, ∑ β ∈ orthoNz,
      |vecFourierCoeff (fun x => signVal (majority (2 * m + 1) x)) (Pi.single i true + β)| ≤
      (1 / 2 : ℝ) * μ₀ := by
    refine herr_split.trans ?_
    have hadd := mul_le_mul_of_nonneg_left ((add_le_add hSA_bd hSB_bd).trans hsum_le) hμ₀_pos.le
    linarith
  have hδ_gt : (1 / 2 : ℝ) * μ₀ ≤ δ := by linarith
  have hμ₀_lb : 1 / Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ)) ≤ μ₀ := by
    have h1 := centralBinom_div_four_pow_lower m
    have h2 : (4 * (m : ℝ) + 1) ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) := by
      have : (4 * m + 1 : ℕ) ≤ 2 * (2 * m + 1) := by omega
      exact_mod_cast this
    have h3 : 1 ≤ (2 * ((2 * m + 1 : ℕ) : ℝ)) * μ₀ ^ 2 := by
      have : (4 * (m : ℝ) + 1) * μ₀ ^ 2 ≤ (2 * ((2 * m + 1 : ℕ) : ℝ)) * μ₀ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg μ₀)
      exact h1.trans this
    have hsq_le : (1 / Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 ≤ μ₀ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity), div_le_iff₀' (by positivity)]
      exact h3
    nlinarith [Real.sqrt_nonneg (2 * ((2 * m + 1 : ℕ) : ℝ))]
  have hδ_lb : (1 / 2 : ℝ) / Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ)) ≤ δ := by
    have := mul_le_mul_of_nonneg_left hμ₀_lb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [mul_one_div] at this
    linarith
  have hcontr := sqrt_contr_helper (2 * m + 1) (by omega)
  linarith

/-- **Lemma 32**: For odd `n = 2 * m + 1` with `m ≥ 4096` (`n ≥ 8193`) and any `δ ≤ 1 / (3 * √n)`,
the majority function satisfies `r(signVal ∘ majority n, δ) ≥ (1 / 23) * √n`. -/
theorem lemma32_majority_lower {m : ℕ} (hm : 4096 ≤ m) {δ : ℝ}
    (hδ : δ ≤ 1 / (3 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ))) :
    (1 / 23 : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤
      (regularityCodim (fun x => signVal (majority (2 * m + 1) x)) δ : ℝ) := by
  classical
  let n : ℕ := 2 * m + 1
  let f : BitString n → ℝ := fun x => signVal (majority n x)
  obtain ⟨U, hUne, hcodim, hreg⟩ := exists_affineSubspace_regularityCodim f δ
  change (1 / 23 : ℝ) * Real.sqrt (n : ℝ) ≤ (regularityCodim f δ : ℝ)
  rw [← hcodim, Fintype.card_fin]
  have hreg' : IsSubspaceRegular f U δ := hreg
  obtain ⟨α, hα⟩ := hUne
  let V : Submodule Bool (BitString n) := U.direction
  let C : ℕ := n - finrank Bool V
  change (1 / 23 : ℝ) * Real.sqrt (n : ℝ) ≤ (C : ℝ)
  by_contra! hC_lt
  have hC_sq_lt : (C : ℝ) ^ 2 < (n : ℝ) / 529 := by
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h1 : (C : ℝ) ^ 2 < ((1 / 23 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hC_lt (Nat.cast_nonneg C) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
    linarith
  have hC_bound : 256 * C ^ 2 ≤ m := by
    have hnat : 529 * C ^ 2 < 2 * m + 1 := by
      have hreal : ((529 * C ^ 2 : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        linarith [hC_sq_lt]
      exact_mod_cast hreal
    omega
  have h2C_lt : 2 * C + 1 < n := by
    dsimp only [n]
    nlinarith
  -- Choose coordinate complement `F` of `orthogonal V`
  obtain ⟨F, hF_compl, hF_card⟩ := exists_subset_isCompl_coordSubspace n (orthogonal V)
  have hdim_V : finrank Bool V ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  have horth_dim : finrank Bool (orthogonal V) = C := by
    have h := finrank_orthogonal_add_finrank_bool V
    rw [Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq h
  have hFc_card : #Fᶜ = C := by
    rw [Finset.card_compl, Fintype.card_fin, hF_card, horth_dim]
    exact Nat.sub_sub_self (by omega)
  -- Observation 25 gives ≥ `n - 2C` unique weight-1 cosets
  have hobs := obs25_weightOne_cosets (V := V) (W := coordSubspace F) hF_compl
  dsimp only at hobs
  let S_wt := (submoduleFinset (coordSubspace F)).filter fun u => 1 ≤ wt1CosetCount V u
  let S₁ := S_wt.filter fun u => wt1CosetCount V u = 1
  have hS1_card : n - 2 * C ≤ #S₁ := hobs.2
  let I₀ : Finset (Fin n) := Finset.univ.filter fun i =>
    ∃ u ∈ S₁, u + Pi.single i true ∈ orthogonal V
  have hI0_ge : n - 2 * C ≤ #I₀ := by
    have hex : ∀ u ∈ S₁, ∃ i : Fin n, u + Pi.single i true ∈ orthogonal V := fun u hu =>
      exists_single_of_one_le_wt1CosetCount
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    let idx (u : BitString n) : Fin n :=
      if hu : u ∈ S₁ then (hex u hu).choose else ⟨0, by omega⟩
    have hidx : ∀ u (hu : u ∈ S₁), u + Pi.single (idx u) true ∈ orthogonal V := fun u hu => by
      simp only [idx, hu, ↓reduceDIte]
      exact (hex u hu).choose_spec
    have hidx_mem : ∀ u ∈ S₁, idx u ∈ I₀ := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hidx u hu⟩
    have hidx_inj : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₁, idx u₁ = idx u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ + Pi.single (idx u₁) true ∈ orthogonal V := hidx u₁ hu₁
      have h2 : u₂ + Pi.single (idx u₂) true ∈ orthogonal V := hidx u₂ hu₂
      rw [heq] at h1
      have hsum : u₁ + u₂ ∈ orthogonal V := by
        have hadd := (orthogonal V).add_mem h1 h2
        have heq2 : (u₁ + Pi.single (idx u₂) true) + (u₂ + Pi.single (idx u₂) true) = u₁ + u₂ := by
          calc
            (u₁ + Pi.single (idx u₂) true) + (u₂ + Pi.single (idx u₂) true)
              = (u₁ + u₂) + (Pi.single (idx u₂) true + Pi.single (idx u₂) true) := by abel
            _ = u₁ + u₂ := by simp [BitString.add_self]
        exact heq2 ▸ hadd
      have hF1 : u₁ ∈ coordSubspace F :=
        mem_submoduleFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
      have hF2 : u₂ ∈ coordSubspace F :=
        mem_submoduleFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1
      have hbot : u₁ + u₂ = 0 :=
        Submodule.disjoint_def.mp hF_compl.disjoint _ ((coordSubspace F).add_mem hF1 hF2) hsum
      have := congrArg (· + u₂) hbot
      simpa [add_assoc, BitString.add_self] using this
    exact hS1_card.trans (Finset.card_le_card_of_injOn idx hidx_mem hidx_inj)
  let allOnes : BitString n := fun _ => true
  let badOnes : Finset (Fin n) := I₀.filter fun i => allOnes + Pi.single i true ∈ orthogonal V
  let badZero : Finset (Fin n) := I₀.filter fun i => Pi.single i true ∈ orthogonal V
  have hbad_le : #badOnes ≤ 1 := by
    rw [Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    rw [Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
    obtain ⟨_, u₁, hu₁, hu₁_orth⟩ := hi₁.1
    obtain ⟨_, u₂, hu₂, hu₂_orth⟩ := hi₂.1
    have hdiff_all : Pi.single i₁ true + Pi.single i₂ true ∈ orthogonal V := by
      have hadd := (orthogonal V).add_mem hi₁.2 hi₂.2
      have heq : (allOnes + Pi.single i₁ true) + (allOnes + Pi.single i₂ true) =
          Pi.single i₁ true + Pi.single i₂ true := by
        calc
          (allOnes + Pi.single i₁ true) + (allOnes + Pi.single i₂ true)
            = (allOnes + allOnes) + (Pi.single i₁ true + Pi.single i₂ true) := by abel
          _ = Pi.single i₁ true + Pi.single i₂ true := by simp [BitString.add_self]
      exact heq ▸ hadd
    have hu_orth : u₁ + u₂ ∈ orthogonal V := by
      have hadd := (orthogonal V).add_mem ((orthogonal V).add_mem hu₁_orth hu₂_orth) hdiff_all
      have heq : ((u₁ + Pi.single i₁ true) + (u₂ + Pi.single i₂ true)) +
          (Pi.single i₁ true + Pi.single i₂ true) = u₁ + u₂ := by
        calc
          ((u₁ + Pi.single i₁ true) + (u₂ + Pi.single i₂ true)) +
              (Pi.single i₁ true + Pi.single i₂ true)
            = (u₁ + u₂) + ((Pi.single i₁ true + Pi.single i₁ true) +
                (Pi.single i₂ true + Pi.single i₂ true)) := by abel
          _ = u₁ + u₂ := by simp [BitString.add_self]
      exact heq ▸ hadd
    have hF1 : u₁ ∈ coordSubspace F :=
      mem_submoduleFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
    have hF2 : u₂ ∈ coordSubspace F :=
      mem_submoduleFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1
    have hbot : u₁ + u₂ = 0 :=
      Submodule.disjoint_def.mp hF_compl.disjoint _ ((coordSubspace F).add_mem hF1 hF2) hu_orth
    have hu_eq : u₁ = u₂ := by
      have := congrArg (· + u₂) hbot
      simpa [add_assoc, BitString.add_self] using this
    subst hu_eq
    have hu_both : u₁ + Pi.single i₂ true ∈ orthogonal V := hu₂_orth
    have hwt1 := (Finset.mem_filter.mp hu₁).2
    have hv1_mem : (Pi.single i₁ true : BitString n) ∈
        Finset.univ.filter fun v : BitString n => weight v = 1 ∧ u₁ + v ∈ orthogonal V :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (weight_eq_one_iff_exists_single _).mpr ⟨i₁, rfl⟩, hu₁_orth⟩
    have hv2_mem : (Pi.single i₂ true : BitString n) ∈
        Finset.univ.filter fun v : BitString n => weight v = 1 ∧ u₁ + v ∈ orthogonal V :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (weight_eq_one_iff_exists_single _).mpr ⟨i₂, rfl⟩, hu_both⟩
    have hsingle_eq := Finset.card_le_one.mp (hwt1.le) _ hv1_mem _ hv2_mem
    by_contra hne
    have := congrArg (fun x : BitString n => x i₁) hsingle_eq
    simp [hne] at this
  have hbadZ_le : #badZero ≤ 1 := by
    rw [Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    rw [Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
    obtain ⟨_, u₁, hu₁, hu₁_orth⟩ := hi₁.1
    obtain ⟨_, u₂, hu₂, hu₂_orth⟩ := hi₂.1
    have hu1_0 : u₁ = 0 := by
      have hu1_orth : u₁ ∈ orthogonal V := by
        have h := (orthogonal V).add_mem hu₁_orth hi₁.2
        simpa [add_assoc, BitString.add_self] using h
      exact Submodule.disjoint_def.mp hF_compl.disjoint _
        (mem_submoduleFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1) hu1_orth
    have hu2_0 : u₂ = 0 := by
      have hu2_orth : u₂ ∈ orthogonal V := by
        have h := (orthogonal V).add_mem hu₂_orth hi₂.2
        simpa [add_assoc, BitString.add_self] using h
      exact Submodule.disjoint_def.mp hF_compl.disjoint _
        (mem_submoduleFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1) hu2_orth
    subst hu1_0
    have hwt1 := (Finset.mem_filter.mp hu₁).2
    have hv1_mem : (Pi.single i₁ true : BitString n) ∈
        Finset.univ.filter fun v : BitString n => weight v = 1 ∧ 0 + v ∈ orthogonal V :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (weight_eq_one_iff_exists_single _).mpr ⟨i₁, rfl⟩, by simpa using hi₁.2⟩
    have hv2_mem : (Pi.single i₂ true : BitString n) ∈
        Finset.univ.filter fun v : BitString n => weight v = 1 ∧ 0 + v ∈ orthogonal V :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (weight_eq_one_iff_exists_single _).mpr ⟨i₂, rfl⟩, by simpa using hi₂.2⟩
    have hsingle_eq := Finset.card_le_one.mp (hwt1.le) _ hv1_mem _ hv2_mem
    by_contra hne
    have := congrArg (fun x : BitString n => x i₁) hsingle_eq
    simp [hne] at this
  let I : Finset (Fin n) := I₀ \ (badOnes ∪ badZero)
  have hI_ge : n - 2 * C - 2 ≤ #I := by
    have hsum := Finset.card_sdiff_add_card_inter I₀ (badOnes ∪ badZero)
    have hint : #(I₀ ∩ (badOnes ∪ badZero)) ≤ #(badOnes ∪ badZero) :=
      Finset.card_le_card Finset.inter_subset_right
    have hunion : #(badOnes ∪ badZero) ≤ #badOnes + #badZero := Finset.card_union_le _ _
    change #I + #(I₀ ∩ (badOnes ∪ badZero)) = #I₀ at hsum
    omega
  have hI_ge_m : m ≤ #I := by
    have hC16 : C ≤ m / 16 := by
      have : 16 * C ≤ m := by nlinarith
      omega
    omega
  have hI_pos : (0 : ℝ) < #I := Nat.cast_pos.mpr (by omega)
  have hI_uniq : ∀ i ∈ I, ∀ β ∈ orthogonal V, weight (Pi.single i true + β) = 1 → β = 0 := by
    intro i hi β hβ hwt
    obtain ⟨hi0, _⟩ := Finset.mem_sdiff.mp hi
    rw [Finset.mem_filter] at hi0
    obtain ⟨_, u, hu, hu_orth⟩ := hi0
    obtain ⟨j, hj⟩ := (weight_eq_one_iff_exists_single _).mp hwt
    have hj_orth : u + Pi.single j true ∈ orthogonal V := by
      rw [← hj]
      have hadd := (orthogonal V).add_mem hu_orth hβ
      rwa [add_assoc] at hadd
    have hv1_mem : (Pi.single i true : BitString n) ∈
        Finset.univ.filter fun v : BitString n => weight v = 1 ∧ u + v ∈ orthogonal V :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (weight_eq_one_iff_exists_single _).mpr ⟨i, rfl⟩, hu_orth⟩
    have hv2_mem : (Pi.single j true : BitString n) ∈
        Finset.univ.filter fun v : BitString n => weight v = 1 ∧ u + v ∈ orthogonal V :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (weight_eq_one_iff_exists_single _).mpr ⟨j, rfl⟩, hj_orth⟩
    have hwt1 := (Finset.mem_filter.mp hu).2
    have hij := Finset.card_le_one.mp hwt1.le _ hv1_mem _ hv2_mem
    rw [← hij] at hj
    have hadd_i := congrArg (Pi.single i true + ·) hj
    simpa [← add_assoc, BitString.add_self] using hadd_i
  have hI_notAll : ∀ i ∈ I, ∀ β ∈ orthogonal V, Pi.single i true + β ≠ allOnes := by
    intro i hi β hβ heq
    obtain ⟨hi0, hi_not⟩ := Finset.mem_sdiff.mp hi
    apply hi_not
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi0, ?_⟩)
    have hβeq : allOnes + Pi.single i true = β := by
      rw [← heq]
      calc
        (Pi.single i true + β) + Pi.single i true
          = (Pi.single i true + Pi.single i true) + β := by abel
        _ = β := by simp [BitString.add_self]
    exact hβeq ▸ hβ
  -- Proposition 13 lower bound for each `i ∈ I`
  let μ₀ : ℝ := ((2 * m).choose m : ℝ) / 4 ^ m
  have hμ₀_pos : 0 < μ₀ := by
    have := Nat.choose_pos (by omega : m ≤ 2 * m)
    positivity
  have hi_bd : ∀ i ∈ I,
      μ₀ ≤ δ + ∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
        |vecFourierCoeff f (Pi.single i true + β)| := by
    intro i hi
    have hnotin : (Pi.single i true : BitString n) ∉ orthogonal V := by
      intro hmem
      obtain ⟨hi0, hi_not⟩ := Finset.mem_sdiff.mp hi
      exact hi_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi0, hmem⟩))
    have hreg_i : |subspaceFourierCoeff f V α (Pi.single i true)| ≤ δ :=
      hreg' (Pi.single i true) hnotin α hα
    have hcoset := subspaceFourierCoeff_eq_sum_coset f V α (Pi.single i true)
    have h0_mem : (0 : BitString n) ∈ submoduleFinset (orthogonal V) :=
      mem_submoduleFinset.mpr (orthogonal V).zero_mem
    rw [← Finset.add_sum_erase _ _ h0_mem, add_zero] at hcoset
    have hmain : |vecFourierCoeff f (Pi.single i true) * vecChi (Pi.single i true) α| = μ₀ := by
      rw [abs_mul, abs_vecChi, mul_one, vecFourierCoeff_eq_fourierCoeff, vecSupport_single]
      rw [fourierCoeff_signVal_majority_singleton m i, abs_of_nonneg hμ₀_pos.le]
    have htri : |vecFourierCoeff f (Pi.single i true) * vecChi (Pi.single i true) α| -
        |∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
          vecFourierCoeff f (Pi.single i true + β) * vecChi (Pi.single i true + β) α| ≤
        |subspaceFourierCoeff f V α (Pi.single i true)| := by
      rw [hcoset]
      have h1 := abs_add_le
        (vecFourierCoeff f (Pi.single i true) * vecChi (Pi.single i true) α +
          ∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
            vecFourierCoeff f (Pi.single i true + β) * vecChi (Pi.single i true + β) α)
        (-(∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
          vecFourierCoeff f (Pi.single i true + β) * vecChi (Pi.single i true + β) α))
      simp only [add_neg_cancel_right, abs_neg] at h1
      linarith
    have hsum_le : |∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
        vecFourierCoeff f (Pi.single i true + β) * vecChi (Pi.single i true + β) α| ≤
        ∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
          |vecFourierCoeff f (Pi.single i true + β)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [abs_mul, abs_vecChi, mul_one]
    linarith
  have havg : μ₀ ≤ δ + (#I : ℝ)⁻¹ * ∑ i ∈ I,
      ∑ β ∈ (submoduleFinset (orthogonal V)).erase 0,
        |vecFourierCoeff f (Pi.single i true + β)| := by
    have hsum := Finset.sum_le_sum hi_bd
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      at hsum
    have hle := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hI_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hI_pos.ne', one_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hI_pos.ne', one_mul] at hle
    exact hle
  exact lemma32_contradiction_aux hm hC_bound hδ V hF_compl.disjoint hFc_card I hI_ge_m
    ((submoduleFinset (orthogonal V)).erase 0)
    (fun β hβ => mem_submoduleFinset.mp (Finset.erase_subset _ _ hβ)) havg
    (fun i hi β hβ =>
      let ⟨hβ_ne, hβ_mem⟩ := Finset.mem_erase.mp hβ
      lemma32_coeff_bound V I hI_uniq hI_notAll i hi β hβ_ne (mem_submoduleFinset.mp hβ_mem))

end MajorityLower

end Papers.lipics_icalp_2023_83
