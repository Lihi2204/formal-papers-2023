module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_32.Duality
public import Papers.lipics_itcs_2023_32.Measures
public import Papers.lipics_itcs_2023_32.UpperBounds
import CslibFrontier.Computability.QueryComplexity.YaoExpected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Private-Coin Characterization and Lower Bounds for Certificate Games

This module formalizes Section 5 (and Proposition 14 from Section 3) of *Certificate Games*
(Chakraborty, Gál, Laplante, Mittal, Sunny, ITCS 2023):

- **Proposition 21**: Equivalent weight formulation of `CG(f)`
  (`privateCG_eq_weight_formulation`).
- **Theorem 23**: Fractional certificate lower bound `FC(f) ≤ CG^ns(f)`
  (`fractionalCertificate_le_nonSignalingCG`).
- **Theorem 25**: Classical adversary lower bound `CMM(f) ≤ CG^ns(f)`
  (`classicalAdversary_le_nonSignalingCG`).
- **Theorem 22**: Relationships for the private-coin game `CG(f)`:
  1. `MM(f)² ≤ CG(f)` (`minimaxAdversary_sq_le_privateCG`).
  2. `R₀(f) ≤ CG(f) ≤ EC(f)²` (`zeroErrorComplexity_le_privateCG`,
     `privateCG_le_expectationalCertificate_sq`).
  3. `CG(f) ≤ 4 · (CG^pub(f))² · s(f)` (`privateCG_le_four_mul_publicCG_sq_mul_sensitivity`).
  4. `CG(f) ≤ C⁰(f) · C¹(f)` (`privateCG_le_certZero_mul_certOne`).
- **Proposition 14**: Chain `FC(f) ≤ EC(f) ≤ C(f) ≤ R₀(f) ≤ EC(f)²` (`proposition_14_chain`).
- **Corollary 26**: `CG^ns(f) ≤ CG^pub(f) ≤ 16 · (CG^ns(f))^(3/2)`
  (`publicCG_le_sixteen_mul_nonSignalingCG_rpow`).
- **Corollary 27**: `CG^ns(f) ≤ CG(f) ≤ 4 · (CG^ns(f))³`
  (`privateCG_le_four_mul_nonSignalingCG_cube`).
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Cslib.BitString Cslib.QueryComplexity Convexity Finset Function
open scoped BigOperators

/-! ## Proposition 21: Weight formulation of `CG(f)` -/

/-- Feasibility of a private-coin weight assignment `w` for `f` (Proposition 21). -/
@[expose] def IsPrivateWeights {n : ℕ} (f : PartialBooleanFunction n)
    (w : DefinedInputs f → Fin n → ℝ) : Prop :=
  (∀ z i, 0 ≤ w z i) ∧
  ∀ (x : ZeroInputs f) (y : OneInputs f),
    1 ≤ ∑ i : Fin n, if x.1 i ≠ y.1 i then w (zeroToDefined x) i * w (oneToDefined y) i else 0

/-- **Proposition 21**: `CG(f)` equals `(inf_w max_{z ∈ f⁻¹} ∑_i w_{z, i})²` over nonnegative
weights `w` with `∑_{i : x_i ≠ y_i} w_{x, i} w_{y, i} ≥ 1` for all `(x, y) ∈ f⁻¹(0) × f⁻¹(1)`. -/
private theorem one_le_sum_diff_ones {n : ℕ} {f : PartialBooleanFunction n}
    (x : ZeroInputs f) (y : OneInputs f) :
    (1 : ℝ) ≤ ∑ j : Fin n, if x.1 j ≠ y.1 j then (1 : ℝ) * 1 else 0 := by
  obtain ⟨i, hi⟩ := exists_ne_of_zero_one x y
  calc (1 : ℝ) = if x.1 i ≠ y.1 i then 1 * 1 else 0 := by simp [hi]
    _ ≤ ∑ j : Fin n, if x.1 j ≠ y.1 j then (1 : ℝ) * 1 else 0 :=
        Finset.single_le_sum (f := fun j => if x.1 j ≠ y.1 j then (1 : ℝ) * 1 else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)

theorem privateCG_eq_weight_formulation {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    privateCG f =
      (sInf {M : ℝ | ∃ w, IsPrivateWeights f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M}) ^ 2 := by
  have hn : 0 < n := pos_of_isNonconstant hf
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  set W := {M : ℝ | ∃ w, IsPrivateWeights f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M}
  have hW_ne : W.Nonempty := by
    refine ⟨n, fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun x y => ?_⟩, fun _ => by simp⟩
    exact one_le_sum_diff_ones x y
  have hW_bdd : BddBelow W := by
    refine ⟨1, ?_⟩
    rintro M ⟨w, hw, hM⟩
    have h1 := hw.2 x₀ y₀
    have hprod : 1 ≤ (∑ i : Fin n, w (zeroToDefined x₀) i) *
        (∑ j : Fin n, w (oneToDefined y₀) j) := by
      calc (1 : ℝ) ≤ ∑ i : Fin n,
            if x₀.1 i ≠ y₀.1 i then w (zeroToDefined x₀) i * w (oneToDefined y₀) i else 0 := h1
        _ ≤ ∑ i : Fin n, w (zeroToDefined x₀) i * w (oneToDefined y₀) i :=
            Finset.sum_le_sum fun i _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (hw.1 _ i) (hw.1 _ i)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, w (zeroToDefined x₀) i * w (oneToDefined y₀) j :=
            Finset.sum_le_sum fun i _ => Finset.single_le_sum
              (f := fun j => w (zeroToDefined x₀) i * w (oneToDefined y₀) j)
              (fun j _ => mul_nonneg (hw.1 _ i) (hw.1 _ j)) (Finset.mem_univ i)
        _ = (∑ i : Fin n, w (zeroToDefined x₀) i) * (∑ j : Fin n, w (oneToDefined y₀) j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hM_nn : 0 ≤ M := (Finset.sum_nonneg fun i _ => hw.1 (zeroToDefined x₀) i).trans (hM _)
    have hsq : 1 ≤ M * M := hprod.trans (mul_le_mul (hM _) (hM _)
      (Finset.sum_nonneg fun j _ => hw.1 _ j) hM_nn)
    nlinarith
  have hsInf_ge1 : 1 ≤ sInf W := le_csInf hW_ne (fun M hM => hW_bdd.choose_spec hM |> fun _ => by
    -- Directly use the lower bound `1` from `hW_bdd`.
    exact (by
      rintro M' ⟨w, hw, hM'⟩
      have h1 := hw.2 x₀ y₀
      have hprod : 1 ≤ (∑ i : Fin n, w (zeroToDefined x₀) i) *
          (∑ j : Fin n, w (oneToDefined y₀) j) := by
        calc (1 : ℝ) ≤ ∑ i : Fin n,
              if x₀.1 i ≠ y₀.1 i then w (zeroToDefined x₀) i * w (oneToDefined y₀) i else 0 := h1
          _ ≤ ∑ i : Fin n, w (zeroToDefined x₀) i * w (oneToDefined y₀) i :=
              Finset.sum_le_sum fun i _ => by
                split_ifs <;> [exact le_rfl; exact mul_nonneg (hw.1 _ i) (hw.1 _ i)]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, w (zeroToDefined x₀) i * w (oneToDefined y₀) j :=
              Finset.sum_le_sum fun i _ => Finset.single_le_sum
                (f := fun j => w (zeroToDefined x₀) i * w (oneToDefined y₀) j)
                (fun j _ => mul_nonneg (hw.1 _ i) (hw.1 _ j)) (Finset.mem_univ i)
          _ = (∑ i : Fin n, w (zeroToDefined x₀) i) * (∑ j : Fin n, w (oneToDefined y₀) j) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hM_nn : 0 ≤ M' := (Finset.sum_nonneg fun i _ => hw.1 (zeroToDefined x₀) i).trans (hM' _)
      have hsq : 1 ≤ M' * M' := hprod.trans (mul_le_mul (hM' _) (hM' _)
        (Finset.sum_nonneg fun j _ => hw.1 _ j) hM_nn)
      nlinarith : ∀ M' ∈ W, (1 : ℝ) ≤ M') M hM)
  have hω_pos : 0 < privateWinProb f := privateWinProb_pos hf
  have hP_bdd :
      BddAbove {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    calc ω ≤ privatePairWin p x₀ y₀ := hω x₀ y₀
      _ ≤ ∑ i : Fin n, p (zeroToDefined x₀) i * p (oneToDefined y₀) i :=
          Finset.sum_le_sum fun i _ => by
            split_ifs <;> [exact le_rfl; exact mul_nonneg (hp.1 _ i) (hp.1 _ i)]
      _ ≤ ∑ i : Fin n, p (zeroToDefined x₀) i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (f := fun j => p (oneToDefined y₀) j)
              (fun j _ => hp.1 _ j) (Finset.mem_univ i)).trans_eq (hp.2 _)) (hp.1 _ i)
      _ = 1 := by simp [hp.2]
  have hP_ne : {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y}.Nonempty := by
    by_contra hempty
    have h0 := hω_pos
    rw [privateWinProb_eq_sSup] at h0
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at h0
    exact lt_irrefl 0 h0
  apply le_antisymm
  · -- `CG(f) ≤ (sInf W)^2`, i.e., `(sInf W)^(-2) ≤ privateWinProb f`.
    have hsInf_pos : 0 < sInf W := lt_of_lt_of_le zero_lt_one hsInf_ge1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hstep : ∀ M ∈ W, privateCG f ≤ M ^ 2 := by
      rintro M ⟨w, hw, hM⟩
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (csInf_le hW_bdd ⟨w, hw, hM⟩ |> fun h =>
        hsInf_ge1.trans h)
      let p : DefinedInputs f → Fin n → ℝ := fun z i =>
        if h0 : ∑ j : Fin n, w z j = 0 then (n : ℝ)⁻¹ else w z i / ∑ j : Fin n, w z j
      have hp : IsPrivateStrategy f p := by
        refine ⟨fun z i => ?_, fun z => ?_⟩
        · dsimp only [p]
          split_ifs with h0
          · positivity
          · exact div_nonneg (hw.1 z i) (Finset.sum_nonneg fun j _ => hw.1 z j)
        · dsimp only [p]
          split_ifs with h0
          · simp [(Nat.cast_pos.2 hn).ne']
          · rw [← Finset.sum_div]; exact div_self h0
      have hsum_pos_x : ∀ x : ZeroInputs f, 0 < ∑ j : Fin n, w (zeroToDefined x) j := by
        intro x
        have h1 := hw.2 x y₀
        by_contra hle
        push Not at hle
        have h0 : ∑ j : Fin n, w (zeroToDefined x) j = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun j _ => hw.1 _ j)
        have hzero : ∀ j : Fin n, w (zeroToDefined x) j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hw.1 _ k).1 h0 j (Finset.mem_univ j)
        simp [hzero] at h1
        linarith
      have hsum_pos_y : ∀ y : OneInputs f, 0 < ∑ j : Fin n, w (oneToDefined y) j := by
        intro y
        have h1 := hw.2 x₀ y
        by_contra hle
        push Not at hle
        have h0 : ∑ j : Fin n, w (oneToDefined y) j = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun j _ => hw.1 _ j)
        have hzero : ∀ j : Fin n, w (oneToDefined y) j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hw.1 _ k).1 h0 j (Finset.mem_univ j)
        simp [hzero] at h1
        linarith
      have hwin : ∀ x y, (M ^ 2)⁻¹ ≤ privatePairWin p x y := by
        intro x y
        have hsx := hsum_pos_x x
        have hsy := hsum_pos_y y
        have hpx : ∀ i, p (zeroToDefined x) i =
            w (zeroToDefined x) i / ∑ j : Fin n, w (zeroToDefined x) j := fun i => by
          simp [p, hsx.ne']
        have hpy : ∀ i, p (oneToDefined y) i =
            w (oneToDefined y) i / ∑ j : Fin n, w (oneToDefined y) j := fun i => by
          simp [p, hsy.ne']
        calc (M ^ 2)⁻¹ = (M * M)⁻¹ := by ring
          _ ≤ ((∑ j, w (zeroToDefined x) j) * (∑ j, w (oneToDefined y) j))⁻¹ :=
              inv_anti₀ (mul_pos hsx hsy) (mul_le_mul (hM _) (hM _) hsy.le hM_pos.le)
          _ = 1 / ((∑ j, w (zeroToDefined x) j) * (∑ j, w (oneToDefined y) j)) := (one_div _).symm
          _ ≤ (∑ i : Fin n, if x.1 i ≠ y.1 i then
                w (zeroToDefined x) i * w (oneToDefined y) i else 0) /
              ((∑ j, w (zeroToDefined x) j) * (∑ j, w (oneToDefined y) j)) :=
              div_le_div_of_nonneg_right (hw.2 x y) (mul_pos hsx hsy).le
          _ = privatePairWin p x y := by
              rw [privatePairWin_eq_sum]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hpx i, hpy i]
              split_ifs <;> [ring; simp]
      have hle_wp : (M ^ 2)⁻¹ ≤ privateWinProb f := le_csSup hP_bdd ⟨p, hp, hwin⟩
      exact (inv_anti₀ (by positivity) hle_wp).trans_eq (inv_inv (M ^ 2))
    -- Pick `M ∈ W` close to `sInf W`.
    set δ := min 1 (ε / (2 * sInf W + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨M, hMW, hMlt⟩ := exists_lt_of_csInf_lt hW_ne (lt_add_of_pos_right (sInf W) hδ_pos)
    have hM_nn : 0 ≤ M := le_trans (by positivity) (csInf_le hW_bdd hMW)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ * (2 * sInf W + 1) ≤ ε := by
      have h1 : δ ≤ ε / (2 * sInf W + 1) := min_le_right _ _
      have hpos : 0 < 2 * sInf W + 1 := by positivity
      exact (mul_le_mul_of_nonneg_right h1 hpos.le).trans_eq (div_mul_cancel₀ ε hpos.ne')
    calc privateCG f ≤ M ^ 2 := hstep M hMW
      _ ≤ (sInf W + δ) ^ 2 := by gcongr
      _ = (sInf W) ^ 2 + δ * (2 * sInf W + δ) := by ring
      _ ≤ (sInf W) ^ 2 + δ * (2 * sInf W + 1) := by nlinarith
      _ ≤ (sInf W) ^ 2 + ε := by linarith
  · -- `(sInf W)^2 ≤ CG(f)`, i.e., `∀ ω, feasible → ω ≤ (sInf W)^(-2)`.
    have hCG_pos : 0 < privateCG f := inv_pos.2 hω_pos
    suffices h : sInf W ≤ Real.sqrt (privateCG f) by
      calc (sInf W) ^ 2 ≤ (Real.sqrt (privateCG f)) ^ 2 := by gcongr
        _ = privateCG f := Real.sq_sqrt hCG_pos.le
    rw [Real.le_sqrt (le_trans zero_le_one hsInf_ge1) hCG_pos.le]
    -- Show `privateWinProb f ≤ ((sInf W) ^ 2)⁻¹`.
    have hwp_le : privateWinProb f ≤ ((sInf W) ^ 2)⁻¹ := by
      refine csSup_le hP_ne ?_
      rintro ω ⟨p, hp, hω⟩
      rcases le_or_gt ω 0 with hω0 | hω0
      · exact hω0.trans (by positivity)
      · have hsqrt_pos : 0 < Real.sqrt ω := Real.sqrt_pos.2 hω0
        let w : DefinedInputs f → Fin n → ℝ := fun z i => p z i / Real.sqrt ω
        have hw : IsPrivateWeights f w := by
          refine ⟨fun z i => div_nonneg (hp.1 z i) hsqrt_pos.le, fun x y => ?_⟩
          calc (1 : ℝ) = ω / ω := (div_self hω0.ne').symm
            _ ≤ privatePairWin p x y / ω := div_le_div_of_nonneg_right (hω x y) hω0.le
            _ = ∑ i : Fin n, if x.1 i ≠ y.1 i then
                  w (zeroToDefined x) i * w (oneToDefined y) i else 0 := by
                rw [privatePairWin_eq_sum]
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [w]
                split_ifs
                · rw [div_mul_div_comm, Real.mul_self_sqrt hω0.le]
                · simp
        have hM_mem : (Real.sqrt ω)⁻¹ ∈ W := ⟨w, hw, fun z => by
          simp only [w, ← Finset.sum_div, hp.2 z, one_div, le_rfl]⟩
        have hle : sInf W ≤ (Real.sqrt ω)⁻¹ := csInf_le hW_bdd hM_mem
        have hsq : (sInf W) ^ 2 ≤ ω⁻¹ := by
          calc (sInf W) ^ 2 ≤ ((Real.sqrt ω)⁻¹) ^ 2 := by gcongr
            _ = ((Real.sqrt ω) ^ 2)⁻¹ := inv_pow _ 2
            _ = ω⁻¹ := by rw [Real.sq_sqrt hω0.le]
        calc ω = ω⁻¹⁻¹ := (inv_inv ω).symm
          _ ≤ ((sInf W) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
    calc (sInf W) ^ 2 = ((sInf W) ^ 2)⁻¹⁻¹ := (inv_inv _).symm
      _ ≤ (privateWinProb f)⁻¹ := inv_anti₀ hω_pos hwp_le

theorem privateCG_le_sq_of_weights {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) {w : DefinedInputs f → Fin n → ℝ} {M : ℝ}
    (hw : IsPrivateWeights f w) (hM : ∀ z, ∑ i : Fin n, w z i ≤ M) :
    privateCG f ≤ M ^ 2 := by
  rw [privateCG_eq_weight_formulation hf]
  have hW_bdd : BddBelow {c : ℝ | ∃ w, IsPrivateWeights f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ c} := by
    obtain ⟨x₀⟩ := nonempty_zeroInputs hf
    exact ⟨0, fun c ⟨u, hu, hc⟩ => (Finset.sum_nonneg fun i _ => hu.1 (zeroToDefined x₀) i).trans
      (hc _)⟩
  have h0 : 0 ≤ sInf {c : ℝ | ∃ w, IsPrivateWeights f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ c} := by
    refine le_csInf ⟨M, w, hw, hM⟩ ?_
    obtain ⟨x₀⟩ := nonempty_zeroInputs hf
    rintro c ⟨u, hu, hc⟩
    exact (Finset.sum_nonneg fun i _ => hu.1 (zeroToDefined x₀) i).trans (hc _)
  have hle : sInf {c : ℝ | ∃ w, IsPrivateWeights f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ c} ≤ M :=
    csInf_le hW_bdd ⟨w, hw, hM⟩
  gcongr

/-! ## Theorems 23 and 25: `FC(f) ≤ CG^ns(f)` and `CMM(f) ≤ CG^ns(f)` -/

/-- **Theorem 25 (Classical adversary lower bound)**: `CMM(f) ≤ CG^ns(f)` for every nonconstant
(possibly partial) Boolean function `f`. -/
theorem classicalAdversary_le_nonSignalingCG {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    classicalAdversary f ≤ nonSignalingCG f := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  have hns_pos : 0 < nonSignalingWinProb f := nonSignalingWinProb_pos hf
  have hne : {ω : ℝ | ∃ lam, IsNonSignalingAffine f lam ∧
      ∀ x y, ω ≤ nonSignalingPairWin lam x y}.Nonempty := by
    by_contra hempty
    have h0 := hns_pos
    rw [nonSignalingWinProb_eq_sSup] at h0
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at h0
    exact lt_irrefl 0 h0
  have hbdd_cmm : BddAbove
      {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ classicalAdversaryPairScore p x y} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    calc ω ≤ classicalAdversaryPairScore p x₀ y₀ := hω x₀ y₀
      _ ≤ ∑ i : Fin n, p (zeroToDefined x₀) i :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> [exact min_le_left _ _; exact hp.1 _ i]
      _ = 1 := hp.2 _
  have hle : nonSignalingWinProb f ≤ classicalAdversaryVal f := by
    refine csSup_le hne ?_
    rintro ω ⟨lam, hlam, hω⟩
    -- Extract the well-defined non-signaling marginals as a private strategy `p`.
    let p : DefinedInputs f → Fin n → ℝ := fun z i =>
      if h0 : f z.1 = some false then ∑ j : Fin n, affineCorr lam ⟨z.1, h0⟩ y₀ i j
      else if h1 : f z.1 = some true then ∑ j : Fin n, affineCorr lam x₀ ⟨z.1, h1⟩ j i
      else 0
    have hp_zero : ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
        p (zeroToDefined x) i = ∑ j : Fin n, affineCorr lam x y i j := by
      intro x y i
      have hx : f x.1 = some false := x.2
      simp only [p, zeroToDefined_val, hx, ↓reduceDIte]
      rw [sum_affineCorr_snd, sum_affineCorr_snd]
    have hp_one : ∀ (x : ZeroInputs f) (y : OneInputs f) (i : Fin n),
        p (oneToDefined y) i = ∑ j : Fin n, affineCorr lam x y j i := by
      intro x y i
      have hy : f y.1 = some true := y.2
      simp only [p, oneToDefined_val, hy, Option.some.injEq, Bool.true_eq_false, ↓reduceDIte]
      rw [sum_affineCorr_fst, sum_affineCorr_fst]
    have hp : IsPrivateStrategy f p := by
      refine ⟨fun z i => ?_, fun z => ?_⟩
      · dsimp only [p]
        split_ifs with h0 h1
        · exact Finset.sum_nonneg fun j _ => hlam.2 _ _ i j
        · exact Finset.sum_nonneg fun j _ => hlam.2 _ _ j i
        · exact le_rfl
      · cases hz : f z.1 with
        | none => exact absurd (by simp [hz] : (f z.1).isSome = false) (by simp [z.2])
        | some b =>
          cases b
          · have hsum : ∑ i : Fin n, p z i = ∑ i, ∑ j, affineCorr lam ⟨z.1, hz⟩ y₀ i j :=
              Finset.sum_congr rfl fun i _ => by simp only [p, hz, ↓reduceDIte]
            rw [hsum, sum_sum_affineCorr, hlam.1]
          · have hsum : ∑ i : Fin n, p z i = ∑ i, ∑ j, affineCorr lam x₀ ⟨z.1, hz⟩ j i :=
              Finset.sum_congr rfl fun i _ => by simp only [p, hz, Option.some.injEq,
                Bool.true_eq_false, ↓reduceDIte]
            rw [hsum, Finset.sum_comm, sum_sum_affineCorr, hlam.1]
    refine le_csSup hbdd_cmm ⟨p, hp, fun x y => ?_⟩
    calc ω ≤ nonSignalingPairWin lam x y := hω x y
      _ = ∑ i : Fin n, if x.1 i ≠ y.1 i then affineCorr lam x y i i else 0 :=
          nonSignalingPairWin_eq_sum_affineCorr lam x y
      _ ≤ classicalAdversaryPairScore p x y := by
          rw [classicalAdversaryPairScore_eq_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · refine le_min ?_ ?_
            · rw [hp_zero x y i]
              exact Finset.single_le_sum (f := fun j => affineCorr lam x y i j)
                (fun j _ => hlam.2 x y i j) (Finset.mem_univ i)
            · rw [hp_one x y i]
              exact Finset.single_le_sum (f := fun j => affineCorr lam x y j i)
                (fun j _ => hlam.2 x y j i) (Finset.mem_univ i)
          · exact le_rfl
  exact inv_anti₀ hns_pos hle

/-- `FC(f) ≤ CMM(f)` for every nonconstant (possibly partial) Boolean function `f`. -/
theorem fractionalCertificate_le_classicalAdversary {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    fractionalCertificate f ≤ classicalAdversary f := by
  rw [fractionalCertificate_eq_ratio hf]
  have hcmm_pos : 0 < classicalAdversaryVal f := classicalAdversaryVal_pos hf
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  have hne : {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
      ∀ x y, ω ≤ classicalAdversaryPairScore p x y}.Nonempty := by
    by_contra hempty
    have h0 := hcmm_pos
    rw [classicalAdversaryVal_eq_sSup] at h0
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at h0
    exact lt_irrefl 0 h0
  have hbdd_fc : BddAbove {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
      ∀ (z z' : DefinedInputs f), f z.1 ≠ f z'.1 →
        ω ≤ ∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i else 0} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    have hne01 : f (zeroToDefined x₀).1 ≠ f (oneToDefined y₀).1 := by
      simp [x₀.2, y₀.2]
    calc ω ≤ ∑ i : Fin n, if (zeroToDefined x₀).1 i ≠ (oneToDefined y₀).1 i then
          p (zeroToDefined x₀) i else 0 := hω _ _ hne01
      _ ≤ ∑ i : Fin n, p (zeroToDefined x₀) i :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact hp.1 _ i]
      _ = 1 := hp.2 _
  have hle : classicalAdversaryVal f ≤
      sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
        ∀ (z z' : DefinedInputs f), f z.1 ≠ f z'.1 →
          ω ≤ ∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i else 0} := by
    refine csSup_le hne ?_
    rintro ω ⟨p, hp, hω⟩
    refine le_csSup hbdd_fc ⟨p, hp, fun z z' hne_zz' => ?_⟩
    cases hz : f z.1 with
    | none => exact absurd (by simp [hz] : (f z.1).isSome = false) (by simp [z.2])
    | some b =>
      cases hz' : f z'.1 with
      | none => exact absurd (by simp [hz'] : (f z'.1).isSome = false) (by simp [z'.2])
      | some b' =>
        have hbb' : b ≠ b' := fun h => hne_zz' (by rw [hz, hz', h])
        cases b <;> cases b'
        · exact absurd rfl hbb'
        · calc ω ≤ classicalAdversaryPairScore p ⟨z.1, hz⟩ ⟨z'.1, hz'⟩ := hω _ _
            _ ≤ ∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i else 0 :=
                Finset.sum_le_sum fun i _ => by
                  split_ifs
                  · exact (min_le_left _ _).trans_eq (congrArg (fun u => p u i) (Subtype.ext rfl))
                  · exact le_rfl
        · calc ω ≤ classicalAdversaryPairScore p ⟨z'.1, hz'⟩ ⟨z.1, hz⟩ := hω _ _
            _ ≤ ∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i else 0 :=
                Finset.sum_le_sum fun i _ => by
                  by_cases hi : z.1 i ≠ z'.1 i
                  · have hi' : z'.1 i ≠ z.1 i := hi.symm
                    rw [ite_eq_left hi', ite_eq_left hi]
                    exact (min_le_right _ _).trans_eq (congrArg (fun u => p u i) (Subtype.ext rfl))
                  · have hi' : ¬ z'.1 i ≠ z.1 i := fun h => hi h.symm
                    simp [hi, hi']
        · exact absurd rfl hbb'
  exact inv_anti₀ hcmm_pos hle

/-- **Theorem 23 (Fractional certificate lower bound)**: `FC(f) ≤ CG^ns(f)` for every nonconstant
(possibly partial) Boolean function `f`. -/
theorem fractionalCertificate_le_nonSignalingCG {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    fractionalCertificate f ≤ nonSignalingCG f :=
  (fractionalCertificate_le_classicalAdversary hf).trans
    (classicalAdversary_le_nonSignalingCG hf)

/-! ## Theorem 22: Bounds for the private-coin certificate game `CG(f)` -/

/-- **Theorem 22(1)**: `MM(f)² ≤ CG(f)` for every nonconstant (possibly partial) Boolean function
`f`. -/
theorem minimaxAdversary_sq_le_privateCG {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    (minimaxAdversary f) ^ 2 ≤ privateCG f := by
  have hω_pos : 0 < privateWinProb f := privateWinProb_pos hf
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  have hne : {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ privatePairWin p x y}.Nonempty := by
    by_contra hempty
    have h0 := hω_pos
    rw [privateWinProb_eq_sSup] at h0
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty] at h0
    exact lt_irrefl 0 h0
  have hbdd_mm : BddAbove
      {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ minimaxPairScore p x y} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    calc ω ≤ minimaxPairScore p x₀ y₀ := hω x₀ y₀
      _ ≤ ∑ i : Fin n, Real.sqrt (p (zeroToDefined x₀) i * p (oneToDefined y₀) i) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact Real.sqrt_nonneg _]
      _ ≤ ∑ i : Fin n, (p (zeroToDefined x₀) i + p (oneToDefined y₀) i) / 2 :=
          Finset.sum_le_sum fun i _ => by
            have ha := hp.1 (zeroToDefined x₀) i
            have hb := hp.1 (oneToDefined y₀) i
            have hsq : Real.sqrt (p (zeroToDefined x₀) i * p (oneToDefined y₀) i) ^ 2 ≤
                ((p (zeroToDefined x₀) i + p (oneToDefined y₀) i) / 2) ^ 2 := by
              rw [Real.sq_sqrt (mul_nonneg ha hb)]
              nlinarith [sq_nonneg (p (zeroToDefined x₀) i - p (oneToDefined y₀) i)]
            nlinarith [Real.sqrt_nonneg (p (zeroToDefined x₀) i * p (oneToDefined y₀) i)]
      _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hp.2, hp.2]; norm_num
  -- Every private strategy `p` has `privatePairWin p x y ≤ (minimaxPairScore p x y)²`.
  have hwin_le : privateWinProb f ≤ (minimaxAdversaryVal f) ^ 2 := by
    refine csSup_le hne ?_
    rintro ω ⟨p, hp, hω⟩
    rcases le_or_gt ω 0 with hω0 | hω0
    · exact hω0.trans (sq_nonneg _)
    · have hmem : Real.sqrt ω ∈
          {v : ℝ | ∃ q, IsPrivateStrategy f q ∧ ∀ x y, v ≤ minimaxPairScore q x y} := by
        refine ⟨p, hp, fun x y => ?_⟩
        have hscore_nn : 0 ≤ minimaxPairScore p x y :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        rw [Real.sqrt_le_left hscore_nn]
        calc ω ≤ privatePairWin p x y := hω x y
          _ = ∑ i : Fin n, (if x.1 i ≠ y.1 i then
                Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i) else 0) ^ 2 := by
              rw [privatePairWin_eq_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs
              · exact (Real.sq_sqrt (mul_nonneg (hp.1 _ i) (hp.1 _ i))).symm
              · simp
          _ ≤ (∑ i : Fin n, if x.1 i ≠ y.1 i then
                Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i) else 0) ^ 2 := by
              have hsq_le : ∀ (s : Finset (Fin n)) (a : Fin n → ℝ), (∀ i ∈ s, 0 ≤ a i) →
                  ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
                intro s a ha
                calc ∑ i ∈ s, a i ^ 2 = ∑ i ∈ s, a i * a i := by
                      refine Finset.sum_congr rfl fun i _ => sq (a i)
                  _ ≤ ∑ i ∈ s, a i * ∑ j ∈ s, a j :=
                      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
                        (Finset.single_le_sum ha hi) (ha i hi)
                  _ = (∑ i ∈ s, a i) ^ 2 := by rw [← Finset.sum_mul, sq]
              exact hsq_le Finset.univ _ (fun i _ => by split_ifs <;> positivity)
          _ = (minimaxPairScore p x y) ^ 2 := rfl
      have hle : Real.sqrt ω ≤ minimaxAdversaryVal f := le_csSup hbdd_mm hmem
      calc ω = (Real.sqrt ω) ^ 2 := (Real.sq_sqrt hω0.le).symm
        _ ≤ (minimaxAdversaryVal f) ^ 2 := by gcongr
  calc (minimaxAdversary f) ^ 2 = ((minimaxAdversaryVal f) ^ 2)⁻¹ := by
        rw [minimaxAdversary_eq_inv]; exact inv_pow _ 2
    _ ≤ (privateWinProb f)⁻¹ := inv_anti₀ hω_pos hwin_le
    _ = privateCG f := rfl

/-- **Theorem 22(2), upper bound**: `CG(f) ≤ EC(f)²` for every nonconstant (possibly partial)
Boolean function `f`. -/
theorem privateCG_le_expectationalCertificate_sq {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    privateCG f ≤ (expectationalCertificate f) ^ 2 := by
  have hEC_pos : 0 < expectationalCertificate f :=
    lt_of_lt_of_le zero_lt_one (one_le_expectationalCertificate hf)
  have hne : {M : ℝ | ∃ w, IsExpectationalCert f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M}.Nonempty := by
    refine ⟨n, fun _ _ => 1, ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun x y => ?_⟩, fun _ => by simp⟩
    exact one_le_sum_diff_ones x y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min 1 (ε / (2 * expectationalCertificate f + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨M, ⟨w, hw, hM⟩, hMlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (expectationalCertificate f) hδ_pos)
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀⟩ := nonempty_zeroInputs hf
    exact (Finset.sum_nonneg fun i _ => (hw.1 (zeroToDefined x₀) i).1).trans (hM _)
  have hCG_le : privateCG f ≤ M ^ 2 :=
    privateCG_le_sq_of_weights hf ⟨fun z i => (hw.1 z i).1, hw.2⟩ hM
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ * (2 * expectationalCertificate f + 1) ≤ ε := by
    have h1 : δ ≤ ε / (2 * expectationalCertificate f + 1) := min_le_right _ _
    have hpos : 0 < 2 * expectationalCertificate f + 1 := by positivity
    exact (mul_le_mul_of_nonneg_right h1 hpos.le).trans_eq (div_mul_cancel₀ ε hpos.ne')
  calc privateCG f ≤ M ^ 2 := hCG_le
    _ ≤ (expectationalCertificate f + δ) ^ 2 := by gcongr
    _ = (expectationalCertificate f) ^ 2 + δ * (2 * expectationalCertificate f + δ) := by ring
    _ ≤ (expectationalCertificate f) ^ 2 + δ * (2 * expectationalCertificate f + 1) := by nlinarith
    _ ≤ (expectationalCertificate f) ^ 2 + ε := by linarith

/-- Subcube induction lemma for `R₀(f) ≤ CG(f)` (Theorem 22(2)): given feasible private weights
`w` of total weight `≤ M`, any subcube `C(Q, ρ)` admits a deterministic decision tree correct on
`C(Q, ρ)` whose `ν`-weighted cost is at most `M · ∑_{z ∈ C} ν(z) ∑_{j ∉ Q} w(z, j)`. -/
private theorem exists_tree_subcube_cost_le {n : ℕ} (f : BooleanFunction n)
    (w : BitString n → Fin n → ℝ) (M : ℝ) (hM_pos : 0 < M)
    (hw_nn : ∀ z i, 0 ≤ w z i)
    (hw_sum : ∀ z, ∑ i : Fin n, w z i ≤ M)
    (hw_pair : ∀ x y : BitString n, f x = false → f y = true →
      1 ≤ ∑ i : Fin n, if x i ≠ y i then w x i * w y i else 0)
    (ν : BitString n → ℝ) (hν : ∀ z, 0 ≤ ν z) :
    ∀ (k : ℕ) (Q : Finset (Fin n)) (ρ : BitString n),
      (Finset.univ \ Q).card = k →
      ∃ t : DecisionTree (Fin n) Bool,
        (∀ z : BitString n, (∀ j ∈ Q, z j = ρ j) → t.eval z = f z) ∧
        ∑ z ∈ Finset.univ.filter (fun z : BitString n => ∀ j ∈ Q, z j = ρ j),
          ν z * (t.cost z : ℝ) ≤
          M * ∑ z ∈ Finset.univ.filter (fun z : BitString n => ∀ j ∈ Q, z j = ρ j),
            ν z * ∑ j ∈ Finset.univ \ Q, w z j := by
  intro k
  induction k with
  | zero =>
    intro Q ρ hcard
    have hQ : Q = Finset.univ := by
      have hempty := Finset.card_eq_zero.1 hcard
      ext j
      simp only [Finset.mem_univ, iff_true]
      by_contra hj
      have : j ∈ Finset.univ \ Q := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩
      rw [hempty] at this
      exact Finset.notMem_empty j this
    refine ⟨.leaf (f ρ), fun z hz => ?_, ?_⟩
    · have hzeq : z = ρ := funext fun j => hz j (by rw [hQ]; exact Finset.mem_univ j)
      simp [DecisionTree.eval, hzeq]
    · simp only [DecisionTree.cost, DecisionTree.weightedCost, Nat.cast_zero, mul_zero,
        Finset.sum_const_zero]
      exact mul_nonneg hM_pos.le (Finset.sum_nonneg fun z _ =>
        mul_nonneg (hν z) (Finset.sum_nonneg fun j _ => hw_nn z j))
  | succ k ih =>
    intro Q ρ hcard
    set C : Finset (BitString n) := Finset.univ.filter (fun z : BitString n => ∀ j ∈ Q, z j = ρ j)
    set S : Finset (Fin n) := Finset.univ \ Q
    have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
    set C₀ : Finset (BitString n) := C.filter (fun z => f z = false)
    set C₁ : Finset (BitString n) := C.filter (fun z => f z = true)
    by_cases hconst : ¬ (C₀.Nonempty ∧ C₁.Nonempty)
    · -- `f` is constant on `C`.
      by_cases hC0 : C₀.Nonempty
      · have hC1_empty : C₁ = ∅ := by
          rw [← Finset.not_nonempty_iff_eq_empty]
          exact fun h1 => hconst ⟨hC0, h1⟩
        refine ⟨.leaf false, fun z hz => ?_, ?_⟩
        · have hzC : z ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ z, hz⟩
          cases hfz : f z
          · rfl
          · exfalso
            have : z ∈ C₁ := Finset.mem_filter.2 ⟨hzC, hfz⟩
            rw [hC1_empty] at this; exact Finset.notMem_empty z this
        · simp only [DecisionTree.cost, DecisionTree.weightedCost, Nat.cast_zero, mul_zero,
            Finset.sum_const_zero]
          exact mul_nonneg hM_pos.le (Finset.sum_nonneg fun z _ =>
            mul_nonneg (hν z) (Finset.sum_nonneg fun j _ => hw_nn z j))
      · have hC0_empty : C₀ = ∅ := Finset.not_nonempty_iff_eq_empty.1 hC0
        refine ⟨.leaf true, fun z hz => ?_, ?_⟩
        · have hzC : z ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ z, hz⟩
          cases hfz : f z
          · exfalso
            have : z ∈ C₀ := Finset.mem_filter.2 ⟨hzC, hfz⟩
            rw [hC0_empty] at this; exact Finset.notMem_empty z this
          · rfl
        · simp only [DecisionTree.cost, DecisionTree.weightedCost, Nat.cast_zero, mul_zero,
            Finset.sum_const_zero]
          exact mul_nonneg hM_pos.le (Finset.sum_nonneg fun z _ =>
            mul_nonneg (hν z) (Finset.sum_nonneg fun j _ => hw_nn z j))
    · -- Both `C₀` and `C₁` are nonempty.
      push Not at hconst
      rcases hconst with ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
      -- Any `x ∈ C₀, y ∈ C₁` satisfy `1 ≤ ∑ j ∈ S, w x j * w y j`.
      have hpair_S : ∀ x ∈ C₀, ∀ y ∈ C₁, 1 ≤ ∑ j ∈ S, w x j * w y j := by
        intro x hx y hy
        have hxC : x ∈ C := (Finset.mem_filter.1 hx).1
        have hyC : y ∈ C := (Finset.mem_filter.1 hy).1
        have hfx : f x = false := (Finset.mem_filter.1 hx).2
        have hfy : f y = true := (Finset.mem_filter.1 hy).2
        have h1 := hw_pair x y hfx hfy
        refine h1.trans ?_
        have hsub : (∑ j : Fin n, if x j ≠ y j then w x j * w y j else 0) ≤
            ∑ j ∈ S, w x j * w y j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
            (fun j _ _ => mul_nonneg (hw_nn x j) (hw_nn y j))
          have hne : x j ≠ y j := (Finset.mem_filter.1 hj).2
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ j, fun hjQ => hne ?_⟩
          rw [(Finset.mem_filter.1 hxC).2 j hjQ, (Finset.mem_filter.1 hyC).2 j hjQ]
        exact hsub
      -- Partition `C = C₀ ∪ C₁`.
      have hdisj : Disjoint C₀ C₁ := Finset.disjoint_left.2 fun z h0 h1 => by
        have := (Finset.mem_filter.1 h0).2
        have := (Finset.mem_filter.1 h1).2
        simp_all
      have hunion : C₀ ∪ C₁ = C := by
        ext z
        simp only [Finset.mem_union, C₀, C₁, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; cases f z <;> simp [h]
      have hsum_split : ∀ g : BitString n → ℝ,
          ∑ z ∈ C, g z = (∑ x ∈ C₀, g x) + (∑ y ∈ C₁, g y) := fun g => by
        rw [← hunion, Finset.sum_union hdisj]
      -- Find a heavy coordinate `i* ∈ S` with `∑ z ∈ C, ν z ≤ M * ∑ z ∈ C, ν z * w z i*`.
      have hheavy : ∃ i ∈ S, ∑ z ∈ C, ν z ≤ M * ∑ z ∈ C, ν z * w z i := by
        set P₀ := ∑ x ∈ C₀, ν x
        set P₁ := ∑ y ∈ C₁, ν y
        set P := ∑ z ∈ C, ν z
        have hP_eq : P = P₀ + P₁ := hsum_split ν
        have hP₀_nn : 0 ≤ P₀ := Finset.sum_nonneg fun x _ => hν x
        have hP₁_nn : 0 ≤ P₁ := Finset.sum_nonneg fun y _ => hν y
        rcases hP₀_nn.eq_or_lt with hP₀_zero | hP₀_pos
        · rcases hP₁_nn.eq_or_lt with hP₁_zero | hP₁_pos
          · obtain ⟨i, hi⟩ := hS_ne
            refine ⟨i, hi, ?_⟩
            have hP0 : P = 0 := by linarith
            rw [hP0]
            exact mul_nonneg hM_pos.le (Finset.sum_nonneg fun z _ => mul_nonneg (hν z) (hw_nn z i))
          · -- `P₀ = 0`, `P₁ > 0`: pair all `y ∈ C₁` with `x₀ ∈ C₀`.
            obtain ⟨i, hiS, himax⟩ :=
              Finset.exists_max_image S (fun j => ∑ y ∈ C₁, ν y * w y j) hS_ne
            refine ⟨i, hiS, ?_⟩
            have h1 : P₁ ≤ (∑ j ∈ S, w x₀ j) * (∑ y ∈ C₁, ν y * w y i) := by
              calc P₁ = ∑ y ∈ C₁, ν y * 1 := by simp [P₁]
                _ ≤ ∑ y ∈ C₁, ν y * ∑ j ∈ S, w x₀ j * w y j :=
                    Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
                      (hpair_S x₀ hx₀ y hy) (hν y)
                _ = ∑ j ∈ S, w x₀ j * ∑ y ∈ C₁, ν y * w y j := by
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
                _ ≤ ∑ j ∈ S, w x₀ j * ∑ y ∈ C₁, ν y * w y i :=
                    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                      (himax j hj) (hw_nn x₀ j)
                _ = (∑ j ∈ S, w x₀ j) * ∑ y ∈ C₁, ν y * w y i := (Finset.sum_mul _ _ _).symm
            have hwx_le : ∑ j ∈ S, w x₀ j ≤ M :=
              (Finset.sum_le_univ_sum_of_nonneg (hw_nn x₀)).trans (hw_sum x₀)
            have hsum_le : ∑ y ∈ C₁, ν y * w y i ≤ ∑ z ∈ C, ν z * w z i := by
              rw [hsum_split]
              linarith [Finset.sum_nonneg fun x (_ : x ∈ C₀) => mul_nonneg (hν x) (hw_nn x i)]
            have hg_nn : 0 ≤ ∑ y ∈ C₁, ν y * w y i :=
              Finset.sum_nonneg fun y _ => mul_nonneg (hν y) (hw_nn y i)
            calc P = P₁ := by linarith
              _ ≤ (∑ j ∈ S, w x₀ j) * ∑ y ∈ C₁, ν y * w y i := h1
              _ ≤ M * ∑ y ∈ C₁, ν y * w y i := mul_le_mul_of_nonneg_right hwx_le hg_nn
              _ ≤ M * ∑ z ∈ C, ν z * w z i := mul_le_mul_of_nonneg_left hsum_le hM_pos.le
        · rcases hP₁_nn.eq_or_lt with hP₁_zero | hP₁_pos
          · -- `P₁ = 0`, `P₀ > 0`: pair all `x ∈ C₀` with `y₀ ∈ C₁`.
            obtain ⟨i, hiS, himax⟩ :=
              Finset.exists_max_image S (fun j => ∑ x ∈ C₀, ν x * w x j) hS_ne
            refine ⟨i, hiS, ?_⟩
            have h1 : P₀ ≤ (∑ j ∈ S, w y₀ j) * (∑ x ∈ C₀, ν x * w x i) := by
              calc P₀ = ∑ x ∈ C₀, ν x * 1 := by simp [P₀]
                _ ≤ ∑ x ∈ C₀, ν x * ∑ j ∈ S, w x j * w y₀ j :=
                    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
                      (hpair_S x hx y₀ hy₀) (hν x)
                _ = ∑ j ∈ S, w y₀ j * ∑ x ∈ C₀, ν x * w x j := by
                    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
                _ ≤ ∑ j ∈ S, w y₀ j * ∑ x ∈ C₀, ν x * w x i :=
                    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                      (himax j hj) (hw_nn y₀ j)
                _ = (∑ j ∈ S, w y₀ j) * ∑ x ∈ C₀, ν x * w x i := (Finset.sum_mul _ _ _).symm
            have hwy_le : ∑ j ∈ S, w y₀ j ≤ M :=
              (Finset.sum_le_univ_sum_of_nonneg (hw_nn y₀)).trans (hw_sum y₀)
            have hsum_le : ∑ x ∈ C₀, ν x * w x i ≤ ∑ z ∈ C, ν z * w z i := by
              rw [hsum_split]
              linarith [Finset.sum_nonneg fun y (_ : y ∈ C₁) => mul_nonneg (hν y) (hw_nn y i)]
            have hg_nn : 0 ≤ ∑ x ∈ C₀, ν x * w x i :=
              Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (hw_nn x i)
            calc P = P₀ := by linarith
              _ ≤ (∑ j ∈ S, w y₀ j) * ∑ x ∈ C₀, ν x * w x i := h1
              _ ≤ M * ∑ x ∈ C₀, ν x * w x i := mul_le_mul_of_nonneg_right hwy_le hg_nn
              _ ≤ M * ∑ z ∈ C, ν z * w z i := mul_le_mul_of_nonneg_left hsum_le hM_pos.le
          · -- Main case: `P₀ > 0` and `P₁ > 0`. Use the miracle algebraic identity!
            have hP_pos : 0 < P := by linarith
            set α := P₀ / P
            set β := P₁ / P
            have hα_pos : 0 < α := div_pos hP₀_pos hP_pos
            have hβ_pos : 0 < β := div_pos hP₁_pos hP_pos
            have hαβ_sum : α + β = 1 := by
              simp only [α, β, ← add_div, ← hP_eq, div_self hP_pos.ne']
            let a : Fin n → ℝ := fun j => (∑ x ∈ C₀, ν x * w x j) / P
            let b : Fin n → ℝ := fun j => (∑ y ∈ C₁, ν y * w y j) / P
            have ha_nn : ∀ j, 0 ≤ a j := fun j =>
              div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (hw_nn x j)) hP_pos.le
            have hb_nn : ∀ j, 0 ≤ b j := fun j =>
              div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hν y) (hw_nn y j)) hP_pos.le
            have hsum_a : ∑ j ∈ S, a j ≤ M * α := by
              simp only [a, ← Finset.sum_div]
              rw [Finset.sum_comm]
              calc (∑ x ∈ C₀, ∑ j ∈ S, ν x * w x j) / P
                  = (∑ x ∈ C₀, ν x * ∑ j ∈ S, w x j) / P := by
                      congr 1; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
                _ ≤ (∑ x ∈ C₀, ν x * M) / P :=
                    div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
                      mul_le_mul_of_nonneg_left
                        ((Finset.sum_le_univ_sum_of_nonneg (hw_nn x)).trans (hw_sum x)) (hν x))
                      hP_pos.le
                _ = M * α := by rw [← Finset.sum_mul]; simp only [α, P₀]; ring
            have hsum_b : ∑ j ∈ S, b j ≤ M * β := by
              simp only [b, ← Finset.sum_div]
              rw [Finset.sum_comm]
              calc (∑ y ∈ C₁, ∑ j ∈ S, ν y * w y j) / P
                  = (∑ y ∈ C₁, ν y * ∑ j ∈ S, w y j) / P := by
                      congr 1; refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
                _ ≤ (∑ y ∈ C₁, ν y * M) / P :=
                    div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ =>
                      mul_le_mul_of_nonneg_left
                        ((Finset.sum_le_univ_sum_of_nonneg (hw_nn y)).trans (hw_sum y)) (hν y))
                      hP_pos.le
                _ = M * β := by rw [← Finset.sum_mul]; simp only [β, P₁]; ring
            have hsum_ab : α * β ≤ ∑ j ∈ S, a j * b j := by
              have hprod_ge : P₀ * P₁ ≤ ∑ j ∈ S,
                  (∑ x ∈ C₀, ν x * w x j) * (∑ y ∈ C₁, ν y * w y j) := by
                calc P₀ * P₁ = ∑ x ∈ C₀, ∑ y ∈ C₁, (ν x * ν y) * 1 := by
                      simp only [P₀, P₁, mul_one, Finset.sum_mul, Finset.mul_sum]
                      rw [Finset.sum_comm]
                  _ ≤ ∑ x ∈ C₀, ∑ y ∈ C₁, (ν x * ν y) * ∑ j ∈ S, w x j * w y j :=
                      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
                        mul_le_mul_of_nonneg_left (hpair_S x hx y hy) (mul_nonneg (hν x) (hν y))
                  _ = ∑ j ∈ S, (∑ x ∈ C₀, ν x * w x j) * (∑ y ∈ C₁, ν y * w y j) := by
                      simp_rw [Finset.mul_sum]
                      rw [Finset.sum_comm]
                      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      refine Finset.sum_congr rfl fun y _ => ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun x _ => by ring
              calc α * β = (P₀ * P₁) / (P * P) := by simp only [α, β]; ring
                _ ≤ (∑ j ∈ S, (∑ x ∈ C₀, ν x * w x j) * (∑ y ∈ C₁, ν y * w y j)) / (P * P) :=
                    div_le_div_of_nonneg_right hprod_ge (by positivity)
                _ = ∑ j ∈ S, a j * b j := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun j _ => by simp only [a, b]; ring
            obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (fun j => a j + b j) hS_ne
            have hmiracle : ∀ j, a j * b j ≤ (β ^ 2 * a j + α ^ 2 * b j) * (a j + b j) := by
              intro j
              have hdiff : (β ^ 2 * a j + α ^ 2 * b j) * (a j + b j) - a j * b j =
                  (β * a j - α * b j) ^ 2 + ((α + β) ^ 2 - 1) * (a j * b j) := by ring
              rw [hαβ_sum] at hdiff
              nlinarith [sq_nonneg (β * a j - α * b j)]
            have hbound : α * β ≤ (a i + b i) * (M * α * β) := by
              calc α * β ≤ ∑ j ∈ S, a j * b j := hsum_ab
                _ ≤ ∑ j ∈ S, (β ^ 2 * a j + α ^ 2 * b j) * (a j + b j) :=
                    Finset.sum_le_sum fun j _ => hmiracle j
                _ ≤ ∑ j ∈ S, (β ^ 2 * a j + α ^ 2 * b j) * (a i + b i) :=
                    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (himax j hj)
                      (by have := ha_nn j; have := hb_nn j; positivity)
                _ = (a i + b i) * (β ^ 2 * (∑ j ∈ S, a j) + α ^ 2 * (∑ j ∈ S, b j)) := by
                    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
                      ← Finset.mul_sum]; ring
                _ ≤ (a i + b i) * (β ^ 2 * (M * α) + α ^ 2 * (M * β)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (ha_nn i) (hb_nn i))
                    have h1 := mul_le_mul_of_nonneg_left hsum_a (sq_nonneg β)
                    have h2 := mul_le_mul_of_nonneg_left hsum_b (sq_nonneg α)
                    linarith
                _ = (a i + b i) * (M * α * β * (α + β)) := by ring
                _ = (a i + b i) * (M * α * β) := by rw [hαβ_sum, mul_one]
            have h1_le : 1 ≤ M * (a i + b i) := by
              have hαβ_pos : 0 < α * β := mul_pos hα_pos hβ_pos
              nlinarith
            refine ⟨i, hiS, ?_⟩
            have hab_eq : a i + b i = (∑ z ∈ C, ν z * w z i) / P := by
              simp only [a, b, ← add_div, hsum_split]
            rw [hab_eq] at h1_le
            have := mul_le_mul_of_nonneg_right h1_le hP_pos.le
            have hrew : M * ((∑ z ∈ C, ν z * w z i) / P) * P = M * ∑ z ∈ C, ν z * w z i := by
              field_simp [hP_pos.ne']
            linarith
      obtain ⟨i, hiS, hi_heavy⟩ := hheavy
      have hi_notQ : i ∉ Q := (Finset.mem_sdiff.1 hiS).2
      have hcard' : (Finset.univ \ insert i Q).card = k := by
        have hrew : Finset.univ \ insert i Q = S.erase i := by
          ext j; simp [S, Finset.mem_erase, Finset.mem_sdiff]
        rw [hrew, Finset.card_erase_of_mem hiS, hcard]; omega
      obtain ⟨t₀, ht₀_eval, ht₀_cost⟩ := ih (insert i Q) (Function.update ρ i false) hcard'
      obtain ⟨t₁, ht₁_eval, ht₁_cost⟩ := ih (insert i Q) (Function.update ρ i true) hcard'
      refine ⟨.node i t₀ t₁, fun z hz => ?_, ?_⟩
      · simp only [DecisionTree.eval]
        cases hzi : z i
        · simp only [Bool.cond_false]
          refine ht₀_eval z fun j hj => ?_
          rcases Finset.mem_insert.1 hj with rfl | hjQ
          · simp [hzi]
          · rw [Function.update_of_ne (fun h => hi_notQ (by rwa [← h]))]; exact hz j hjQ
        · simp only [Bool.cond_true]
          refine ht₁_eval z fun j hj => ?_
          rcases Finset.mem_insert.1 hj with rfl | hjQ
          · simp [hzi]
          · rw [Function.update_of_ne (fun h => hi_notQ (by rwa [← h]))]; exact hz j hjQ
      · -- Split `C` into `C_false` and `C_true` according to `z i`.
        set Cf := Finset.univ.filter
          (fun z : BitString n => ∀ j ∈ insert i Q, z j = Function.update ρ i false j)
        set Ct := Finset.univ.filter
          (fun z : BitString n => ∀ j ∈ insert i Q, z j = Function.update ρ i true j)
        have hdisj_ft : Disjoint Cf Ct := Finset.disjoint_left.2 fun z hf' ht' => by
          have h1 := (Finset.mem_filter.1 hf').2 i (Finset.mem_insert_self i Q)
          have h2 := (Finset.mem_filter.1 ht').2 i (Finset.mem_insert_self i Q)
          simp only [Function.update_self] at h1 h2
          exact Bool.false_ne_true (h1.symm.trans h2)
        have hunion_ft : Cf ∪ Ct = C := by
          ext z
          simp only [Finset.mem_union, Cf, Ct, C, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (h | h) j hjQ
            · have := h j (Finset.mem_insert_of_mem hjQ)
              rwa [Function.update_of_ne (fun h' => hi_notQ (by rwa [← h']))] at this
            · have := h j (Finset.mem_insert_of_mem hjQ)
              rwa [Function.update_of_ne (fun h' => hi_notQ (by rwa [← h']))] at this
          · intro h
            cases hzi : z i
            · left
              intro j hj
              rcases Finset.mem_insert.1 hj with rfl | hjQ
              · simp [hzi]
              · rw [Function.update_of_ne (fun h' => hi_notQ (by rwa [← h']))]; exact h j hjQ
            · right
              intro j hj
              rcases Finset.mem_insert.1 hj with rfl | hjQ
              · simp [hzi]
              · rw [Function.update_of_ne (fun h' => hi_notQ (by rwa [← h']))]; exact h j hjQ
        have hcost_eq : ∑ z ∈ C, ν z * ((DecisionTree.node i t₀ t₁).cost z : ℝ) =
            (∑ z ∈ C, ν z) + (∑ z ∈ Cf, ν z * (t₀.cost z : ℝ)) +
            (∑ z ∈ Ct, ν z * (t₁.cost z : ℝ)) := by
          rw [← hunion_ft, Finset.sum_union hdisj_ft, Finset.sum_union hdisj_ft]
          have h0 : ∑ z ∈ Cf, ν z * ((DecisionTree.node i t₀ t₁).cost z : ℝ) =
              (∑ z ∈ Cf, ν z) + ∑ z ∈ Cf, ν z * (t₀.cost z : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hzi : z i = false := by
              have := (Finset.mem_filter.1 hz).2 i (Finset.mem_insert_self i Q)
              simpa using this
            simp only [DecisionTree.cost, DecisionTree.weightedCost, hzi, Bool.cond_false,
              Nat.cast_add, Nat.cast_one]
            ring
          have h1 : ∑ z ∈ Ct, ν z * ((DecisionTree.node i t₀ t₁).cost z : ℝ) =
              (∑ z ∈ Ct, ν z) + ∑ z ∈ Ct, ν z * (t₁.cost z : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hzi : z i = true := by
              have := (Finset.mem_filter.1 hz).2 i (Finset.mem_insert_self i Q)
              simpa using this
            simp only [DecisionTree.cost, DecisionTree.weightedCost, hzi, Bool.cond_true,
              Nat.cast_add, Nat.cast_one]
            ring
          rw [h0, h1]; ring
        have hrewS : Finset.univ \ insert i Q = S.erase i := by
          ext j; simp [S, Finset.mem_erase, Finset.mem_sdiff]
        rw [hrewS] at ht₀_cost ht₁_cost
        have hsum_er : (∑ z ∈ Cf, ν z * ∑ j ∈ S.erase i, w z j) +
            (∑ z ∈ Ct, ν z * ∑ j ∈ S.erase i, w z j) =
            ∑ z ∈ C, ν z * ∑ j ∈ S.erase i, w z j := by
          rw [← hunion_ft, Finset.sum_union hdisj_ft]
        calc ∑ z ∈ C, ν z * ((DecisionTree.node i t₀ t₁).cost z : ℝ)
            = (∑ z ∈ C, ν z) + (∑ z ∈ Cf, ν z * (t₀.cost z : ℝ)) +
                (∑ z ∈ Ct, ν z * (t₁.cost z : ℝ)) := hcost_eq
          _ ≤ M * (∑ z ∈ C, ν z * w z i) +
              M * (∑ z ∈ Cf, ν z * ∑ j ∈ S.erase i, w z j) +
              M * (∑ z ∈ Ct, ν z * ∑ j ∈ S.erase i, w z j) := by linarith
          _ = M * ((∑ z ∈ C, ν z * w z i) + ∑ z ∈ C, ν z * ∑ j ∈ S.erase i, w z j) := by
              rw [← mul_add, ← mul_add, add_assoc, hsum_er]
          _ = M * ∑ z ∈ C, ν z * ∑ j ∈ S, w z j := by
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← mul_add, Finset.add_sum_erase _ _ hiS]

/-- **Theorem 22(2), lower bound**: `R₀(f) ≤ CG(f)` for every nonconstant total Boolean function
`f`, proved via expected-cost Yao minimax (`Cslib.QueryComplexity.exists_optimal_expectedCost`)
and Proposition 21. -/
theorem zeroErrorComplexity_le_privateCG {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    QueryComplexity.zeroErrorComplexity f ≤ privateCG (ofTotal f) := by
  have hnc := isNonconstant_ofTotal hf
  rw [privateCG_eq_weight_formulation hnc]
  obtain ⟨_, ν, _, _, hlower⟩ := QueryComplexity.exists_optimal_expectedCost f
  -- For any feasible weight assignment `w` of total weight `≤ M`, construct a tree with
  -- `ν`-distributional cost `≤ M²`.
  have hstep : ∀ M, (∃ w, IsPrivateWeights (ofTotal f) w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M) →
      QueryComplexity.zeroErrorComplexity f ≤ M ^ 2 := by
    rintro M ⟨w, hw, hM⟩
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    obtain ⟨y₀⟩ := nonempty_oneInputs hnc
    have hM_pos : 0 < M := by
      have h1 := hw.2 x₀ y₀
      have hprod : 1 ≤ (∑ i : Fin n, w (zeroToDefined x₀) i) *
          (∑ j : Fin n, w (oneToDefined y₀) j) := by
        calc (1 : ℝ) ≤ ∑ i : Fin n,
              if x₀.1 i ≠ y₀.1 i then w (zeroToDefined x₀) i * w (oneToDefined y₀) i else 0 := h1
          _ ≤ ∑ i : Fin n, w (zeroToDefined x₀) i * w (oneToDefined y₀) i :=
              Finset.sum_le_sum fun i _ => by
                split_ifs <;> [exact le_rfl; exact mul_nonneg (hw.1 _ i) (hw.1 _ i)]
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, w (zeroToDefined x₀) i * w (oneToDefined y₀) j :=
              Finset.sum_le_sum fun i _ => Finset.single_le_sum
                (f := fun j => w (zeroToDefined x₀) i * w (oneToDefined y₀) j)
                (fun j _ => mul_nonneg (hw.1 _ i) (hw.1 _ j)) (Finset.mem_univ i)
          _ = (∑ i : Fin n, w (zeroToDefined x₀) i) * (∑ j : Fin n, w (oneToDefined y₀) j) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hM_nn : 0 ≤ M := (Finset.sum_nonneg fun i _ => hw.1 (zeroToDefined x₀) i).trans (hM _)
      have hsq : 1 ≤ M * M := hprod.trans (mul_le_mul (hM _) (hM _)
        (Finset.sum_nonneg fun j _ => hw.1 _ j) hM_nn)
      nlinarith
    let w' : BitString n → Fin n → ℝ := fun z i => w ⟨z, by simp⟩ i
    have hcard : (Finset.univ \ (∅ : Finset (Fin n))).card = n := by simp
    obtain ⟨t, ht_eval, ht_cost⟩ := exists_tree_subcube_cost_le f w' M hM_pos
      (fun z i => hw.1 ⟨z, by simp⟩ i)
      (fun z => hM ⟨z, by simp⟩)
      (fun x y hfx hfy => hw.2 ⟨x, by simp [hfx]⟩ ⟨y, by simp [hfy]⟩)
      (fun z => ν.weights z) (fun z => ν.weights_nonneg z) n ∅ (fun _ => false) hcard
    have ht_comp : t.Computes f :=
      fun z => ht_eval z (fun _ hj => absurd hj (Finset.notMem_empty _))
    have hC_univ :
        Finset.univ.filter (fun z : BitString n => ∀ j ∈ (∅ : Finset (Fin n)), z j = false) =
        Finset.univ := by ext z; simp
    rw [hC_univ, Finset.sdiff_empty] at ht_cost
    have hdist : t.distributionalCost ν ≤ M ^ 2 := by
      rw [DecisionTree.distributionalCost_eq_sum, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
      calc ∑ z : BitString n, ν.weights z * (t.cost z : ℝ)
          ≤ M * ∑ z : BitString n, ν.weights z * ∑ j : Fin n, w' z j := ht_cost
        _ ≤ M * ∑ z : BitString n, ν.weights z * M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hM ⟨z, by simp⟩) (ν.weights_nonneg z)) hM_pos.le
        _ = M ^ 2 := by
            rw [← Finset.sum_mul, ν.total_of_fintype, one_mul]; ring
    exact (hlower t ht_comp).trans hdist
  set W := {M : ℝ | ∃ w, IsPrivateWeights (ofTotal f) w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M}
  have hW_ne : W.Nonempty := by
    refine ⟨n, fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun x y => ?_⟩, fun _ => by simp⟩
    exact one_le_sum_diff_ones x y
  have hW_bdd : BddBelow W := by
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    exact ⟨0, fun M ⟨w, hw, hM⟩ => (Finset.sum_nonneg fun i _ => hw.1 (zeroToDefined x₀) i).trans
      (hM _)⟩
  have hsInf_nn : 0 ≤ sInf W := le_csInf hW_ne fun M hM => hW_bdd.choose_spec hM |> fun _ => by
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    rcases hM with ⟨w, hw, hM'⟩
    exact (Finset.sum_nonneg fun i _ => hw.1 (zeroToDefined x₀) i).trans (hM' _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min 1 (ε / (2 * sInf W + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨M, hMW, hMlt⟩ := exists_lt_of_csInf_lt hW_ne (lt_add_of_pos_right (sInf W) hδ_pos)
  have hM_nn : 0 ≤ M := hsInf_nn.trans (csInf_le hW_bdd hMW)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ * (2 * sInf W + 1) ≤ ε := by
    have h1 : δ ≤ ε / (2 * sInf W + 1) := min_le_right _ _
    have hpos : 0 < 2 * sInf W + 1 := by positivity
    exact (mul_le_mul_of_nonneg_right h1 hpos.le).trans_eq (div_mul_cancel₀ ε hpos.ne')
  calc QueryComplexity.zeroErrorComplexity f ≤ M ^ 2 := hstep M hMW
    _ ≤ (sInf W + δ) ^ 2 := by gcongr
    _ = (sInf W) ^ 2 + δ * (2 * sInf W + δ) := by ring
    _ ≤ (sInf W) ^ 2 + δ * (2 * sInf W + 1) := by nlinarith
    _ ≤ (sInf W) ^ 2 + ε := by linarith

/-- **Theorem 22(3)**: `CG(f) ≤ 4 · (CG^pub(f))² · s(f)` for every nonconstant total Boolean
function `f`. -/
theorem privateCG_le_four_mul_publicCG_sq_mul_sensitivity {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    privateCG (ofTotal f) ≤
      4 * (publicCG (ofTotal f)) ^ 2 * (BitString.sensitivity f : ℝ) := by
  have hnc := isNonconstant_ofTotal hf
  have hEC_nn : 0 ≤ expectationalCertificate (ofTotal f) :=
    le_trans zero_le_one (one_le_expectationalCertificate hnc)
  have hFC_le : fractionalCertificate (ofTotal f) ≤ publicCG (ofTotal f) :=
    (fractionalCertificate_le_nonSignalingCG hnc).trans (nonSignalingCG_le_publicCG hnc)
  have hEC_le : expectationalCertificate (ofTotal f) ≤
      2 * publicCG (ofTotal f) * Real.sqrt (BitString.sensitivity f : ℝ) := by
    calc expectationalCertificate (ofTotal f)
        ≤ 2 * fractionalCertificate (ofTotal f) * Real.sqrt (BitString.sensitivity f : ℝ) :=
          expectationalCertificate_le_two_mul_fc_mul_sqrt_sensitivity f hf
      _ ≤ 2 * publicCG (ofTotal f) * Real.sqrt (BitString.sensitivity f : ℝ) := by gcongr
  calc privateCG (ofTotal f)
      ≤ (expectationalCertificate (ofTotal f)) ^ 2 :=
        privateCG_le_expectationalCertificate_sq hnc
    _ ≤ (2 * publicCG (ofTotal f) * Real.sqrt (BitString.sensitivity f : ℝ)) ^ 2 := by gcongr
    _ = 4 * (publicCG (ofTotal f)) ^ 2 * (Real.sqrt (BitString.sensitivity f : ℝ)) ^ 2 := by ring
    _ = 4 * (publicCG (ofTotal f)) ^ 2 * (BitString.sensitivity f : ℝ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Theorem 22(4)**: `CG(f) ≤ C⁰(f) · C¹(f)` for every nonconstant total Boolean function `f`. -/
theorem privateCG_le_certZero_mul_certOne {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    privateCG (ofTotal f) ≤
      (certificateComplexityZero f : ℝ) * (certificateComplexityOne f : ℝ) := by
  have hnc := isNonconstant_ofTotal hf
  have hcert0 : ∀ x : ZeroInputs (ofTotal f),
      ∃ S : Finset (Fin n), IsCertificate f x.1 S ∧ S.card ≤ certificateComplexityZero f := by
    intro x
    obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq f x.1
    exact ⟨S, hS,
      hSc.le.trans (certificateComplexityAt_le_certificateComplexityFor (Option.some.inj x.2))⟩
  have hcert1 : ∀ y : OneInputs (ofTotal f),
      ∃ T : Finset (Fin n), IsCertificate f y.1 T ∧ T.card ≤ certificateComplexityOne f := by
    intro y
    obtain ⟨T, hT, hTc⟩ := exists_isCertificate_card_eq f y.1
    exact ⟨T, hT,
      hTc.le.trans (certificateComplexityAt_le_certificateComplexityFor (Option.some.inj y.2))⟩
  choose S hScert hScard using hcert0
  choose T hTcert hTcard using hcert1
  -- Certificates of nonconstant functions are nonempty.
  have hS_pos : ∀ x, 0 < (S x).card := by
    intro x
    obtain ⟨y₀⟩ := nonempty_oneInputs hnc
    by_contra h0
    have hempty : S x = ∅ := Finset.card_eq_zero.1 (by omega)
    have heq := hScert x y₀.1 fun i hi => by
      rw [hempty] at hi; exact absurd hi (Finset.notMem_empty i)
    have hx0 : f x.1 = false := Option.some.inj x.2
    have hy1 : f y₀.1 = true := Option.some.inj y₀.2
    exact Bool.false_ne_true (hx0.symm.trans (heq.symm.trans hy1))
  have hT_pos : ∀ y, 0 < (T y).card := by
    intro y
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    by_contra h0
    have hempty : T y = ∅ := Finset.card_eq_zero.1 (by omega)
    have heq := hTcert y x₀.1 fun i hi => by
      rw [hempty] at hi; exact absurd hi (Finset.notMem_empty i)
    have hx0 : f x₀.1 = false := Option.some.inj x₀.2
    have hy1 : f y.1 = true := Option.some.inj y.2
    exact Bool.false_ne_true (hx0.symm.trans (heq.trans hy1))
  have hC0_pos : (0 : ℝ) < (certificateComplexityZero f : ℝ) := by
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    exact_mod_cast lt_of_lt_of_le (hS_pos x₀) (hScard x₀)
  have hC1_pos : (0 : ℝ) < (certificateComplexityOne f : ℝ) := by
    obtain ⟨y₀⟩ := nonempty_oneInputs hnc
    exact_mod_cast lt_of_lt_of_le (hT_pos y₀) (hTcard y₀)
  -- Private strategy: uniform on `S x` for 0-inputs, uniform on `T y` for 1-inputs.
  let p : DefinedInputs (ofTotal f) → Fin n → ℝ := fun z i =>
    if h0 : f z.1 = false then
      if i ∈ S ⟨z.1, by simp [h0]⟩ then
        ((S ⟨z.1, by simp [h0]⟩).card : ℝ)⁻¹
      else 0
    else if h1 : f z.1 = true then
      if i ∈ T ⟨z.1, by simp [h1]⟩ then
        ((T ⟨z.1, by simp [h1]⟩).card : ℝ)⁻¹
      else 0
    else 0
  have hp : IsPrivateStrategy (ofTotal f) p := by
    refine ⟨fun z i => ?_, fun z => ?_⟩
    · dsimp only [p]; split_ifs <;> positivity
    · cases hfz : f z.1
      · have hsum : ∑ i : Fin n, p z i = ∑ i : Fin n,
            if i ∈ S ⟨z.1, by simp [hfz]⟩ then
              ((S ⟨z.1, by simp [hfz]⟩).card : ℝ)⁻¹ else 0 :=
          Finset.sum_congr rfl fun i _ => by simp only [p, hfz, ↓reduceDIte]
        rw [hsum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_pos.2 (hS_pos _)).ne'
      · have hsum : ∑ i : Fin n, p z i = ∑ i : Fin n,
            if i ∈ T ⟨z.1, by simp [hfz]⟩ then
              ((T ⟨z.1, by simp [hfz]⟩).card : ℝ)⁻¹ else 0 :=
          Finset.sum_congr rfl fun i _ => by simp only [p, hfz, Bool.true_eq_false, ↓reduceDIte]
        rw [hsum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_pos.2 (hT_pos _)).ne'
  have hwin : ∀ (x : ZeroInputs (ofTotal f)) (y : OneInputs (ofTotal f)),
      ((certificateComplexityZero f : ℝ) * (certificateComplexityOne f : ℝ))⁻¹ ≤
        privatePairWin p x y := by
    intro x y
    -- There exists `i ∈ S x ∩ T y` with `x.1 i ≠ y.1 i`.
    have hex : ∃ i ∈ S x ∩ T y, x.1 i ≠ y.1 i := by
      by_contra h
      push Not at h
      let z : BitString n := fun i => if i ∈ S x then x.1 i else y.1 i
      have hzS : f z = f x.1 := hScert x z (fun i hi => by simp [z, hi])
      have hzT : f z = f y.1 := hTcert y z (fun i hi => by
        dsimp only [z]
        split_ifs with hiS
        · exact h i (Finset.mem_inter.2 ⟨hiS, hi⟩)
        · rfl)
      have hx0 : f x.1 = false := Option.some.inj x.2
      have hy1 : f y.1 = true := Option.some.inj y.2
      exact Bool.false_ne_true (hx0.symm.trans (hzS.symm.trans (hzT.trans hy1)))
    obtain ⟨i, hiST, hne_i⟩ := hex
    have hiS : i ∈ S x := (Finset.mem_inter.1 hiST).1
    have hiT : i ∈ T y := (Finset.mem_inter.1 hiST).2
    have hx0 : f x.1 = false := Option.some.inj x.2
    have hy1 : f y.1 = true := Option.some.inj y.2
    have hpx : p (zeroToDefined x) i = ((S x).card : ℝ)⁻¹ := by
      simp only [p, zeroToDefined_val, hx0, ↓reduceDIte, hiS, ↓reduceIte]
    have hpy : p (oneToDefined y) i = ((T y).card : ℝ)⁻¹ := by
      simp only [p, oneToDefined_val, hy1, Bool.true_eq_false, ↓reduceDIte, hiT, ↓reduceIte]
    calc ((certificateComplexityZero f : ℝ) * (certificateComplexityOne f : ℝ))⁻¹
        ≤ (((S x).card : ℝ) * ((T y).card : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos (Nat.cast_pos.2 (hS_pos x)) (Nat.cast_pos.2 (hT_pos y)))
            (mul_le_mul (Nat.cast_le.2 (hScard x)) (Nat.cast_le.2 (hTcard y))
              (Nat.cast_nonneg _) hC0_pos.le)
      _ = p (zeroToDefined x) i * p (oneToDefined y) i := by rw [hpx, hpy, mul_inv]
      _ = if x.1 i ≠ y.1 i then p (zeroToDefined x) i * p (oneToDefined y) i else 0 := by
          simp [hne_i]
      _ ≤ privatePairWin p x y :=
          Finset.single_le_sum (f := fun j =>
            if x.1 j ≠ y.1 j then p (zeroToDefined x) j * p (oneToDefined y) j else 0)
            (fun j _ => by split_ifs <;> [exact mul_nonneg (hp.1 _ j) (hp.1 _ j); exact le_rfl])
            (Finset.mem_univ i)
  have hbdd : BddAbove {ω : ℝ | ∃ q, IsPrivateStrategy (ofTotal f) q ∧
      ∀ x y, ω ≤ privatePairWin q x y} := by
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    obtain ⟨y₀⟩ := nonempty_oneInputs hnc
    refine ⟨1, ?_⟩
    rintro ω ⟨q, hq, hω⟩
    calc ω ≤ privatePairWin q x₀ y₀ := hω x₀ y₀
      _ ≤ ∑ i : Fin n, q (zeroToDefined x₀) i * q (oneToDefined y₀) i :=
          Finset.sum_le_sum fun i _ => by
            split_ifs <;> [exact le_rfl; exact mul_nonneg (hq.1 _ i) (hq.1 _ i)]
      _ ≤ ∑ i : Fin n, q (zeroToDefined x₀) i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (f := fun j => q (oneToDefined y₀) j)
              (fun j _ => hq.1 _ j) (Finset.mem_univ i)).trans_eq (hq.2 _)) (hq.1 _ i)
      _ = 1 := by simp [hq.2]
  have hwp_ge : ((certificateComplexityZero f : ℝ) * (certificateComplexityOne f : ℝ))⁻¹ ≤
      privateWinProb (ofTotal f) :=
    le_csSup hbdd ⟨p, hp, hwin⟩
  exact (inv_anti₀ (by positivity) hwp_ge).trans_eq (inv_inv _)

/-! ## Proposition 14 and Corollaries 26 and 27 -/

/-- **Proposition 14**: `FC(f) ≤ EC(f) ≤ C(f) ≤ R₀(f) ≤ EC(f)²` for every nonconstant total
Boolean function `f`. -/
theorem proposition_14_chain {n : ℕ} (f : BooleanFunction n) (hf : ∃ x y, f x ≠ f y) :
    fractionalCertificate (ofTotal f) ≤ expectationalCertificate (ofTotal f) ∧
    expectationalCertificate (ofTotal f) ≤ (certificateComplexity f : ℝ) ∧
    (certificateComplexity f : ℝ) ≤ QueryComplexity.zeroErrorComplexity f ∧
    QueryComplexity.zeroErrorComplexity f ≤ (expectationalCertificate (ofTotal f)) ^ 2 :=
  ⟨fractionalCertificate_le_expectationalCertificate (isNonconstant_ofTotal hf),
   expectationalCertificate_le_certificateComplexity f hf,
   certificateComplexity_le_zeroErrorComplexity f,
   (zeroErrorComplexity_le_privateCG f hf).trans
     (privateCG_le_expectationalCertificate_sq (isNonconstant_ofTotal hf))⟩

/-- **Corollary 26**: `CG^ns(f) ≤ CG^pub(f) ≤ 16 · (CG^ns(f))^(3/2)` for every nonconstant total
Boolean function `f`. -/
theorem publicCG_le_sixteen_mul_nonSignalingCG_rpow {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    nonSignalingCG (ofTotal f) ≤ publicCG (ofTotal f) ∧
    publicCG (ofTotal f) ≤ 16 * (nonSignalingCG (ofTotal f)) ^ (3 / 2 : ℝ) := by
  have hnc := isNonconstant_ofTotal hf
  refine ⟨nonSignalingCG_le_publicCG hnc, ?_⟩
  have hns_pos : 0 < nonSignalingCG (ofTotal f) :=
    lt_of_lt_of_le zero_lt_one (one_le_nonSignalingCG hnc)
  have hFC_le : fractionalCertificate (ofTotal f) ≤ nonSignalingCG (ofTotal f) :=
    fractionalCertificate_le_nonSignalingCG hnc
  have hs_le : (BitString.sensitivity f : ℝ) ≤ nonSignalingCG (ofTotal f) :=
    (sensitivity_le_fractionalCertificate f hf).trans hFC_le
  have hEC_le : expectationalCertificate (ofTotal f) ≤
      2 * nonSignalingCG (ofTotal f) * Real.sqrt (nonSignalingCG (ofTotal f)) := by
    calc expectationalCertificate (ofTotal f)
        ≤ 2 * fractionalCertificate (ofTotal f) * Real.sqrt (BitString.sensitivity f : ℝ) :=
          expectationalCertificate_le_two_mul_fc_mul_sqrt_sensitivity f hf
      _ ≤ 2 * nonSignalingCG (ofTotal f) * Real.sqrt (nonSignalingCG (ofTotal f)) := by
          gcongr
  calc publicCG (ofTotal f)
      ≤ 8 * expectationalCertificate (ofTotal f) :=
        publicCG_le_eight_mul_expectationalCertificate hnc
    _ ≤ 8 * (2 * nonSignalingCG (ofTotal f) * Real.sqrt (nonSignalingCG (ofTotal f))) := by gcongr
    _ = 16 * (nonSignalingCG (ofTotal f) * (nonSignalingCG (ofTotal f)) ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]; ring
    _ = 16 * (nonSignalingCG (ofTotal f)) ^ (3 / 2 : ℝ) := by
        congr 1
        calc nonSignalingCG (ofTotal f) * (nonSignalingCG (ofTotal f)) ^ (1 / 2 : ℝ)
            = (nonSignalingCG (ofTotal f)) ^ (1 : ℝ) *
                (nonSignalingCG (ofTotal f)) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (nonSignalingCG (ofTotal f)) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hns_pos _ _).symm
          _ = (nonSignalingCG (ofTotal f)) ^ (3 / 2 : ℝ) := by norm_num

/-- **Corollary 27**: `CG^ns(f) ≤ CG(f) ≤ 4 · (CG^ns(f))³` for every nonconstant total Boolean
function `f`. -/
theorem privateCG_le_four_mul_nonSignalingCG_cube {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    nonSignalingCG (ofTotal f) ≤ privateCG (ofTotal f) ∧
    privateCG (ofTotal f) ≤ 4 * (nonSignalingCG (ofTotal f)) ^ 3 := by
  have hnc := isNonconstant_ofTotal hf
  refine ⟨(nonSignalingCG_le_publicCG hnc).trans (publicCG_le_privateCG hnc), ?_⟩
  have hns_nn : 0 ≤ nonSignalingCG (ofTotal f) :=
    le_trans zero_le_one (one_le_nonSignalingCG hnc)
  have hEC_nn : 0 ≤ expectationalCertificate (ofTotal f) :=
    le_trans zero_le_one (one_le_expectationalCertificate hnc)
  have hFC_le : fractionalCertificate (ofTotal f) ≤ nonSignalingCG (ofTotal f) :=
    fractionalCertificate_le_nonSignalingCG hnc
  have hs_le : (BitString.sensitivity f : ℝ) ≤ nonSignalingCG (ofTotal f) :=
    (sensitivity_le_fractionalCertificate f hf).trans hFC_le
  have hEC_le : expectationalCertificate (ofTotal f) ≤
      2 * nonSignalingCG (ofTotal f) * Real.sqrt (nonSignalingCG (ofTotal f)) := by
    calc expectationalCertificate (ofTotal f)
        ≤ 2 * fractionalCertificate (ofTotal f) * Real.sqrt (BitString.sensitivity f : ℝ) :=
          expectationalCertificate_le_two_mul_fc_mul_sqrt_sensitivity f hf
      _ ≤ 2 * nonSignalingCG (ofTotal f) * Real.sqrt (nonSignalingCG (ofTotal f)) := by gcongr
  calc privateCG (ofTotal f)
      ≤ (expectationalCertificate (ofTotal f)) ^ 2 :=
        privateCG_le_expectationalCertificate_sq hnc
    _ ≤ (2 * nonSignalingCG (ofTotal f) * Real.sqrt (nonSignalingCG (ofTotal f))) ^ 2 := by gcongr
    _ = 4 * (nonSignalingCG (ofTotal f)) ^ 2 * (Real.sqrt (nonSignalingCG (ofTotal f))) ^ 2 := by
        ring
    _ = 4 * (nonSignalingCG (ofTotal f)) ^ 3 := by
        rw [Real.sq_sqrt (le_trans zero_le_one (one_le_nonSignalingCG hnc))]; ring

end Papers.lipics_itcs_2023_32
