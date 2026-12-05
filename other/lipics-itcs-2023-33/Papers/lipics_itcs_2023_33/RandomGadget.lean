module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Nikhil S. Mande,
   Swagato Sanyal, and Suhail Sherif, "Lifting to Parity Decision Trees via Stifling",
   lipics-itcs-2023-33, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_33.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Exponential

/-!
# Random Stifled Gadgets (`Claim 9`)

This module proves `Claim 9` of "Lifting to Parity Decision Trees via Stifling"
(`lipics-itcs-2023-33`, DOI: `10.4230/LIPIcs.ITCS.2023.33`): for `m ≥ 64`, a uniformly random
Boolean function `g : BitString m → Bool` fails to be `⌊log₂ m / 2⌋`-stifled with probability at
most `1 / 10` (and is therefore `⌊log₂ m / 2⌋`-stifled with probability at least `9 / 10`).
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib Cslib.BitString Finset
open scoped ENNReal

private def combineOnSubset {m : ℕ} (S : Finset (Fin m))
    (z₁ : ↥(Finset.univ \ S) → Bool) (z₂ : ↥S → Bool) : BitString m :=
  fun i => if hi : i ∈ S then z₂ ⟨i, hi⟩ else z₁ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩

private def equivFunSplitSubset {m : ℕ} (S : Finset (Fin m)) :
    (BitString m → Bool) ≃ ((↥(Finset.univ \ S) → Bool) → (↥S → Bool) → Bool) where
  toFun g z₁ z₂ := g (combineOnSubset S z₁ z₂)
  invFun H x := H (fun i => x i.1) (fun i => x i.1)
  left_inv g := by
    ext x
    dsimp only
    congr 1
    ext i
    by_cases hi : i ∈ S <;> simp [combineOnSubset, hi]
  right_inv H := by
    ext z₁ z₂
    dsimp only
    have h₁ : (fun i : ↥(Finset.univ \ S) => combineOnSubset S z₁ z₂ i.1) = z₁ := by
      ext ⟨i, hi⟩
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [combineOnSubset, hiS]
    have h₂ : (fun i : ↥S => combineOnSubset S z₁ z₂ i.1) = z₂ := by
      ext ⟨i, hi⟩
      simp [combineOnSubset, hi]
    rw [h₁, h₂]

private def badForSetBit {m : ℕ} (S : Finset (Fin m)) (b : Bool) : Set (BitString m → Bool) :=
  { g | ¬ ∃ z : BitString m, ∀ x : BitString m, (∀ i ∉ S, x i = z i) → g x = b }

private theorem mem_badForSetBit_iff {m : ℕ} (S : Finset (Fin m)) (b : Bool)
    (g : BitString m → Bool) :
    g ∈ badForSetBit S b ↔
      ∀ z₁ : ↥(Finset.univ \ S) → Bool,
        (fun z₂ : ↥S → Bool => g (combineOnSubset S z₁ z₂)) ≠ (fun _ => b) := by
  classical
  constructor
  · intro hg z₁ heq
    apply hg
    refine ⟨fun i => if hi : i ∈ S then false else
        z₁ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩, fun x hx => ?_⟩
    have hx_eq : x = combineOnSubset S z₁ (fun i => x i.1) := by
      ext i
      by_cases hi : i ∈ S
      · simp [combineOnSubset, hi]
      · simp [combineOnSubset, hi, hx i hi]
    rw [hx_eq]
    exact congrFun heq (fun i => x i.1)
  · intro h ⟨z, hz⟩
    let z₁ : ↥(Finset.univ \ S) → Bool := fun i => z i.1
    refine h z₁ ?_
    ext z₂
    refine hz (combineOnSubset S z₁ z₂) fun i hi => ?_
    simp [combineOnSubset, hi, z₁]

private theorem card_badForSetBit {m k : ℕ} {S : Finset (Fin m)} (hS : S.card = k) (b : Bool) :
    Nat.card { g : BitString m → Bool // g ∈ badForSetBit S b } =
      (2 ^ (2 ^ k) - 1) ^ (2 ^ (m - k)) := by
  classical
  let E := ↥(Finset.univ \ S) → Bool
  let A := ↥S → Bool
  let SubT := { h : A → Bool // h ≠ fun _ => b }
  let eqv : { g : BitString m → Bool // g ∈ badForSetBit S b } ≃ (E → SubT) :=
    { toFun := fun g z₁ =>
        ⟨equivFunSplitSubset S g.1 z₁, (mem_badForSetBit_iff S b g.1).mp g.2 z₁⟩
      invFun := fun H =>
        ⟨(equivFunSplitSubset S).symm (fun z₁ => (H z₁).1),
          (mem_badForSetBit_iff S b _).mpr fun z₁ => by
            change equivFunSplitSubset S ((equivFunSplitSubset S).symm (fun z₁ => (H z₁).1)) z₁ ≠
              fun _ => b
            rw [(equivFunSplitSubset S).apply_symm_apply]
            exact (H z₁).2⟩
      left_inv := fun ⟨g, _⟩ => by
        ext x
        exact congrFun ((equivFunSplitSubset S).symm_apply_apply g) x
      right_inv := fun H => by
        ext z₁ z₂
        have h1 := congrFun ((equivFunSplitSubset S).apply_symm_apply (fun z₁ => (H z₁).1)) z₁
        exact congrFun h1 z₂ }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_fun]
  have hE : Fintype.card E = 2 ^ (m - k) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
  have hSubT : Fintype.card SubT = 2 ^ (2 ^ k) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, hS]
    simp
  rw [hE, hSubT]

private theorem prob_badForSetBit_le {m k : ℕ} (hsub : k + 2 ^ k ≤ m) {S : Finset (Fin m)}
    (hS : S.card = k) (b : Bool) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString m →
      Bool)).toOuterMeasure (badForSetBit S b)).toReal ≤
      Real.exp (-((2 : ℝ) ^ (m - k - 2 ^ k))) := by
  classical
  have hkm : k ≤ m := le_trans (Nat.le_add_right _ _) hsub
  let μ := Cslib.Probability.PMF.uniformOfFintype (BitString m → Bool)
  have hprob : (μ.toOuterMeasure (badForSetBit S b)).toReal =
      (((2 ^ (2 ^ k) - 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) : ℕ) : ℝ)) ^ (2 ^ (m - k)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hsum : (∑ g : BitString m → Bool, if g ∈ badForSetBit S b then (μ g).toReal else 0) =
        ((Finset.univ.filter fun g : BitString m → Bool => g ∈ badForSetBit S b).card : ℝ) /
          (Fintype.card (BitString m → Bool) : ℝ) := by
      have hconst : ∀ g : BitString m → Bool,
          (μ g).toReal = 1 / (Fintype.card (BitString m → Bool) : ℝ) := fun g => by
        simp [μ, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      simp_rw [hconst, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_badForSetBit hS b]
    have hcard_fn : Fintype.card (BitString m → Bool) = (2 ^ (2 ^ k)) ^ (2 ^ (m - k)) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hkm]
    rw [hcard_fn, Nat.cast_pow, Nat.cast_pow, div_pow]
  rw [hprob]
  have hdiv : ((2 ^ (2 ^ k) - 1 : ℕ) : ℝ) / ((2 ^ (2 ^ k) : ℕ) : ℝ) =
      1 - 1 / ((2 : ℝ) ^ (2 ^ k)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k) := by positivity
    have hge1 : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
    rw [Nat.cast_sub hge1, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpos.ne']
  rw [hdiv]
  have h1 : 1 - 1 / (2 : ℝ) ^ (2 ^ k) ≤ Real.exp (-(1 / (2 : ℝ) ^ (2 ^ k))) := by
    have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ (2 ^ k)))
    linarith
  have h0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ (2 ^ k) := by
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast (Nat.one_le_two_pow (n := 2 ^ k))
    have : 1 / (2 : ℝ) ^ (2 ^ k) ≤ 1 := div_le_one_of_le₀ hge (by positivity)
    linarith
  have hpow : (1 - 1 / (2 : ℝ) ^ (2 ^ k)) ^ (2 ^ (m - k)) ≤
      (Real.exp (-(1 / (2 : ℝ) ^ (2 ^ k)))) ^ (2 ^ (m - k)) :=
    pow_le_pow_left₀ h0 h1 _
  refine hpow.trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hm : m - k = (m - k - 2 ^ k) + 2 ^ k := by omega
  conv_lhs => rw [hm, pow_add]
  have hne : (2 : ℝ) ^ (2 ^ k) ≠ 0 := by positivity
  push_cast
  have hmul : ((2 : ℝ) ^ (m - k - 2 ^ k) * (2 : ℝ) ^ (2 ^ k)) * -(1 / (2 : ℝ) ^ (2 ^ k)) =
      -((2 : ℝ) ^ (m - k - 2 ^ k)) := by
    field_simp [hne]
  rw [hmul]

/-- **Claim 9** (failure probability form): for `m ≥ 64`, a uniformly random Boolean function
`g : BitString m → Bool` fails to be `⌊(log₂ m) / 2⌋`-stifled with probability at most `1 / 10`. -/
theorem claim9_prob_not_stifled {m : ℕ} (hm : 64 ≤ m) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString m → Bool)).toOuterMeasure
      { g : BitString m → Bool | ¬ Stifled (Nat.floor (Real.logb 2 m / 2)) g }).toReal ≤
      1 / 10 := by
  classical
  let k : ℕ := Nat.floor (Real.logb 2 m / 2)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog6 : (6 : ℝ) ≤ Real.logb 2 m := by
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ m := by exact_mod_cast hm
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h64
    have hl6 : Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) = 6 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    linarith
  have hk3 : 3 ≤ k := Nat.le_floor (by linarith)
  have h2k_real : (2 * k : ℝ) ≤ Real.logb 2 m := by
    have hfl : (k : ℝ) ≤ Real.logb 2 m / 2 := Nat.floor_le (by linarith)
    linarith
  have hpow2k_le : 2 ^ (2 * k) ≤ m := by
    have hrpow : (2 : ℝ) ^ (2 * (k : ℝ)) ≤ (2 : ℝ) ^ Real.logb 2 m :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h2k_real
    rw [Real.rpow_logb (by norm_num) (by norm_num) hm_pos] at hrpow
    exact_mod_cast (by simpa [← Real.rpow_natCast] using hrpow : ((2 ^ (2 * k) : ℕ) : ℝ) ≤ m)
  have hk_le_pow : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have h8_le_pow : 8 ≤ 2 ^ k := by
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
  have h4_bound : 4 * (k + 2 ^ k) ≤ m := by
    calc
      4 * (k + 2 ^ k) ≤ 4 * (2 ^ k + 2 ^ k) := by omega
      _ = 8 * 2 ^ k := by ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h8_le_pow
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
      _ ≤ m := hpow2k_le
  have hsub : k + 2 ^ k ≤ m := by omega
  have hkm : k ≤ m := by omega
  let μ := Cslib.Probability.PMF.uniformOfFintype (BitString m → Bool)
  let subs : Finset (Finset (Fin m)) := Finset.univ.filter fun S : Finset (Fin m) => S.card = k
  have hcov : { g : BitString m → Bool | ¬ Stifled k g } ⊆
      ⋃ S ∈ subs, ⋃ b : Bool, badForSetBit S b := by
    intro g hg
    obtain ⟨S₀, hS₀, b, hbad⟩ := not_stifled_iff.mp hg
    obtain ⟨S, hS₀sub, hScard⟩ := Finset.exists_superset_card_eq hS₀
      (by simpa [Finset.card_univ, Fintype.card_fin] using hkm)
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard⟩,
      Set.mem_iUnion.mpr ⟨b, fun ⟨z, hz⟩ => ?_⟩⟩
    obtain ⟨x, hx, hne⟩ := hbad z
    exact hne (hz x fun i hiS => hx i fun hi₀ => hiS (hS₀sub hi₀))
  have hmono : (μ.toOuterMeasure { g | ¬ Stifled k g }).toReal ≤
      ∑ S ∈ subs, ∑ b : Bool, (μ.toOuterMeasure (badForSetBit S b)).toReal := by
    have h1 := μ.toOuterMeasure.mono hcov
    have h2 : μ.toOuterMeasure (⋃ S ∈ subs, ⋃ b : Bool, badForSetBit S b) ≤
        ∑ S ∈ subs, ∑ b : Bool, μ.toOuterMeasure (badForSetBit S b) := by
      refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
      refine Finset.sum_le_sum fun S _ => ?_
      exact (MeasureTheory.measure_iUnion_le _).trans (by
        simp [add_comm])
    have hfin : (∑ S ∈ subs, ∑ b : Bool, μ.toOuterMeasure (badForSetBit S b)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun S _ => ENNReal.sum_ne_top.mpr fun b _ =>
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have hreal := ENNReal.toReal_mono hfin (h1.trans h2)
    rw [ENNReal.toReal_sum] at hreal
    · refine hreal.trans_eq ?_
      refine Finset.sum_congr rfl fun S _ => ?_
      exact ENNReal.toReal_sum fun b _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    · intro S _
      exact ENNReal.sum_ne_top.mpr fun b _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hterm : ∀ S ∈ subs, ∀ b : Bool,
      (μ.toOuterMeasure (badForSetBit S b)).toReal ≤ Real.exp (-((2 : ℝ) ^ (m - k - 2 ^ k))) :=
    fun S hS b => prob_badForSetBit_le hsub (Finset.mem_filter.mp hS).2 b
  have hsum_bd : ∑ S ∈ subs, ∑ b : Bool, (μ.toOuterMeasure (badForSetBit S b)).toReal ≤
      (2 * 2 ^ m : ℝ) * Real.exp (-((2 : ℝ) ^ (m - k - 2 ^ k))) := by
    have hsubs_card : (subs.card : ℝ) ≤ 2 ^ m := by
      have hle : subs.card ≤ Fintype.card (Finset (Fin m)) := by
        simpa [subs] using Finset.card_filter_le (Finset.univ : Finset (Finset (Fin m)))
          (fun S : Finset (Fin m) => S.card = k)
      rw [Fintype.card_finset, Fintype.card_fin] at hle
      exact_mod_cast hle
    calc
      ∑ S ∈ subs, ∑ b : Bool, (μ.toOuterMeasure (badForSetBit S b)).toReal
          ≤ ∑ _S ∈ subs, ∑ _b : Bool, Real.exp (-((2 : ℝ) ^ (m - k - 2 ^ k))) :=
        Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun b _ => hterm S hS b
      _ = (subs.card : ℝ) * (2 * Real.exp (-((2 : ℝ) ^ (m - k - 2 ^ k)))) := by
        simp
      _ ≤ (2 ^ m : ℝ) * (2 * Real.exp (-((2 : ℝ) ^ (m - k - 2 ^ k)))) := by
        gcongr
      _ = (2 * 2 ^ m : ℝ) * Real.exp (-((2 : ℝ) ^ (m - k - 2 ^ k))) := by ring
  let u : ℝ := (2 : ℝ) ^ (m - k - 2 ^ k)
  have hu_pos : 0 < u := by positivity
  have hexp_sq : u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    have hpos_exp : 0 < Real.exp u := Real.exp_pos u
    have hmul : (Real.exp u)⁻¹ * u ^ 2 ≤ 2 ↔ u ^ 2 / 2 ≤ Real.exp u := by
      rw [inv_mul_le_iff₀ hpos_exp, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact hmul.mpr hexp_sq
  have hexp_arith : m + 6 ≤ 2 * (m - k - 2 ^ k) := by omega
  have hpow_cmp : (2 : ℝ) ^ (m + 6) ≤ u ^ 2 := by
    have hnat : 2 ^ (m + 6) ≤ 2 ^ (2 * (m - k - 2 ^ k)) :=
      Nat.pow_le_pow_right (by decide) hexp_arith
    have hreal : ((2 ^ (m + 6) : ℕ) : ℝ) ≤ ((2 ^ (2 * (m - k - 2 ^ k)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [u, ← pow_mul, mul_comm] using hreal
  have hfinal : (2 * 2 ^ m : ℝ) * Real.exp (-u) ≤ 1 / 10 := by
    calc
      (2 * 2 ^ m : ℝ) * Real.exp (-u)
          ≤ (2 * 2 ^ m : ℝ) * (2 / u ^ 2) := by gcongr
      _ = 4 * (2 : ℝ) ^ m / u ^ 2 := by ring
      _ ≤ 4 * (2 : ℝ) ^ m / (2 : ℝ) ^ (m + 6) := by gcongr
      _ = 1 / 16 := by rw [pow_add]; field_simp; norm_num
      _ ≤ 1 / 10 := by norm_num
  exact hmono.trans (hsum_bd.trans hfinal)

/-- **Claim 9**: for `m ≥ 64`, a uniformly random Boolean function `g : BitString m → Bool` is
`⌊(log₂ m) / 2⌋`-stifled with probability at least `9 / 10`. -/
theorem claim9_random_stifled {m : ℕ} (hm : 64 ≤ m) :
    (9 / 10 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (BitString m → Bool)).toOuterMeasure
        { g : BitString m → Bool | Stifled (Nat.floor (Real.logb 2 m / 2)) g }).toReal := by
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.uniformOfFintype (BitString m → Bool))
    { g : BitString m → Bool | Stifled (Nat.floor (Real.logb 2 m / 2)) g }
  have hbad := claim9_prob_not_stifled hm
  have hcompl : { g : BitString m → Bool | Stifled (Nat.floor (Real.logb 2 m / 2)) g }ᶜ =
      { g : BitString m → Bool | ¬ Stifled (Nat.floor (Real.logb 2 m / 2)) g } := rfl
  rw [hcompl] at hadd
  linarith

end Papers.lipics_itcs_2023_33
