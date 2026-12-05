module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import PaperLib.InformationTheory.Coding.JuntaInterpolation
public import Papers.arxiv_2305_04983.SmallDistanceJunta

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digraph Matching-or-Star Decomposition and Junta Interpolation (`arXiv:2305.04983`, Section 3.2)

This module formalizes Sections 3.2.1–3.2.2 of Prashanth Amireddy, Srikanth Srinivasan, and Madhu
Sudan, *"Low-Degree Testing Over Grids"* (`arXiv:2305.04983`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- explicit Section 3 parameter bounds (`juntaPsi`, `juntaEps0`, `juntaPsi_param_bounds`),
- the digraph matching-or-star decomposition (`exists_matching_or_star_of_card_gt`),
- Claim 3.9 (`claim_3_9_diff_junta`): unique difference-junta polynomial representation, and
- Claim 3.8 (`claim_3_8_low_deg_interpolation`): low-junta-degree interpolation and distance bound.
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.QueryComplexity
open scoped BigOperators

namespace Papers.arxiv_2305_04983

/-! ### 1. Explicit Section 3 Constants and Elementary Logarithm Inequalities -/

/-- Universal constant `ψ = 2^32` for Section 3 (`256 ≤ juntaPsi`, `4 ∣ juntaPsi`), chosen large
enough that both the small-distance and large-distance parameter inequalities hold for all
`s ≥ 2` and `d ≥ 0` (`main.tex` L384, L746, L767). -/
@[expose] def juntaPsi : ℕ :=
  4294967296

/-- Lower-distance threshold `ε₀(ψ, s, d) = 2 s ε₁ / k` (`main.tex` L745). -/
@[expose] def juntaEps0 (ψ s d : ℕ) : ℝ :=
  (2 * (s : ℝ) * juntaEps1 ψ s d) / (nobleK ψ s d : ℝ)

private lemma logb_two_sq_le_four_mul {s : ℕ} (hs : 2 ≤ s) :
    Real.logb 2 (s : ℝ) ≤ 4 * (s : ℝ) ∧ (Real.logb 2 (s : ℝ)) ^ 2 ≤ 4 * (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  let u := Real.sqrt (s : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hs_pos
  have hu_le_exp : u ≤ Real.exp (u / 2) := by
    have h1 : u ≤ (1 + u / 4) ^ 2 := by nlinarith [sq_nonneg (1 - u / 4)]
    have h2 : (1 + u / 4) ^ 2 ≤ (Real.exp (u / 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u / 4)]) 2
    have h3 : (Real.exp (u / 4)) ^ 2 = Real.exp (u / 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    exact h1.trans (h2.trans_eq h3)
  have hexp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at hneg
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : (-(1 / 2 : ℝ) + 1) * Real.exp (1 / 2 : ℝ) ≤
        (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hneg hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hu_le_2pow : u ≤ (2 : ℝ) ^ u := by
    calc u ≤ Real.exp (u / 2) := hu_le_exp
      _ = (Real.exp (1 / 2 : ℝ)) ^ u := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
      _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow (Real.exp_pos _).le hexp_half_le_two hu_pos.le
  have hlog_u : Real.logb 2 u ≤ u := by
    calc Real.logb 2 u ≤ Real.logb 2 ((2 : ℝ) ^ u) :=
          Real.logb_le_logb_of_le (by norm_num) hu_pos hu_le_2pow
      _ = u := Real.logb_rpow (by norm_num) (by norm_num)
  have hlog_s : Real.logb 2 (s : ℝ) = 2 * Real.logb 2 u := by
    have hsu : (s : ℝ) = u ^ (2 : ℕ) := (Real.sq_sqrt hs_pos.le).symm
    rw [hsu, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hu_pos]
    norm_num
  have hlog_ge1 : 1 ≤ Real.logb 2 (s : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (s : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hs)
  have hsq : (Real.logb 2 (s : ℝ)) ^ 2 ≤ 4 * (s : ℝ) := by
    rw [hlog_s]
    have hlog_u_nn : 0 ≤ Real.logb 2 u := by linarith
    calc (2 * Real.logb 2 u) ^ 2 = 4 * (Real.logb 2 u) ^ 2 := by ring
      _ ≤ 4 * u ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog_u_nn hlog_u 2) (by norm_num)
      _ = 4 * (s : ℝ) := by rw [Real.sq_sqrt hs_pos.le]
  exact ⟨by nlinarith, hsq⟩

/-- Key parameter inequalities at `ψ = juntaPsi`:
1. `4 ∣ nobleK juntaPsi s d` and `d < nobleK juntaPsi s d / 4`;
2. `0 < juntaEps0 juntaPsi s d ≤ juntaEps1 juntaPsi s d`;
3. `2 * s * juntaEps0 juntaPsi s d < 1 / s ^ d` (`main.tex` L767);
4. `(1 - 1 / s) ^ (nobleK juntaPsi s d / 4) + (nobleK juntaPsi s d / 4) * juntaEps0 / s ≤
    juntaEps1` (`main.tex` L745–746). -/
theorem juntaPsi_param_bounds {s d : ℕ} (hs : 2 ≤ s) :
    let k := nobleK juntaPsi s d
    let L := k / 4
    4 ∣ k ∧
    1 ≤ L ∧
    d < L ∧
    0 < juntaEps0 juntaPsi s d ∧
    juntaEps0 juntaPsi s d ≤ juntaEps1 juntaPsi s d ∧
    2 * (s : ℝ) * juntaEps0 juntaPsi s d < 1 / ((s : ℝ) ^ d) ∧
    ((1 - 1 / (s : ℝ)) ^ L) + ((L : ℝ) * juntaEps0 juntaPsi s d) / (s : ℝ) ≤
      juntaEps1 juntaPsi s d := by
  let ψ := juntaPsi
  have hψ256 : 256 ≤ ψ := by decide
  let d1 := nobleEffDeg d
  have hd1 : 1 ≤ d1 := le_max_right d 1
  have hd_le_d1 : d ≤ d1 := le_max_left d 1
  let k := nobleK ψ s d
  let L := k / 4
  let w := nobleW ψ s d
  obtain ⟨_, hw1, _, _, _⟩ := nobleW_bounds (d := d) hψ256 hs
  obtain ⟨hε1_pos, hε1_le1, _, _⟩ := juntaEps1_bounds (ψ := ψ) (d := d) hs
  have hk_def : k = juntaPsi * s ^ 2 * d1 := nobleK_eq juntaPsi s d
  have hdiv4 : 4 ∣ k := by
    rw [hk_def]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ juntaPsi) _) _
  have hL_eq : L = 1073741824 * s ^ 2 * d1 := by
    change k / 4 = _
    have hmul4 : 4294967296 * s ^ 2 * d1 = 4 * (1073741824 * s ^ 2 * d1) := by ring
    rw [hk_def]
    dsimp [juntaPsi]
    rw [hmul4, Nat.mul_div_right _ (by norm_num)]
  have hs2_ge4 : 4 ≤ s ^ 2 := by nlinarith
  have hL_ge1 : 1 ≤ L := by rw [hL_eq]; nlinarith
  have hd_lt_L : d < L := by
    calc d ≤ d1 := hd_le_d1
      _ < 1073741824 * 4 * d1 := by omega
      _ ≤ 1073741824 * s ^ 2 * d1 :=
          Nat.mul_le_mul_right d1 (Nat.mul_le_mul_left _ hs2_ge4)
      _ = L := hL_eq.symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hε0_pos : 0 < juntaEps0 ψ s d := by
    unfold juntaEps0; positivity
  have h2s_le_k : 2 * (s : ℝ) ≤ (k : ℝ) := by
    have hnat : 2 * s ≤ k := by
      rw [hk_def]
      calc 2 * s ≤ s * s := Nat.mul_le_mul_right s hs
        _ = 1 * s ^ 2 * 1 := by ring
        _ ≤ juntaPsi * s ^ 2 * d1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hd1
    exact_mod_cast hnat
  have hε0_le_ε1 : juntaEps0 ψ s d ≤ juntaEps1 ψ s d := by
    unfold juntaEps0
    rw [div_le_iff₀ hk_pos]
    nlinarith
  have h2sε0 : 2 * (s : ℝ) * juntaEps0 ψ s d < 1 / ((s : ℝ) ^ d) := by
    have hstep1 : 2 * (s : ℝ) * juntaEps0 ψ s d < juntaEps1 ψ s d := by
      unfold juntaEps0
      have h4s2_lt_k : 4 * (s : ℝ) ^ 2 < (k : ℝ) := by
        have hnat : 4 * s ^ 2 < k := by
          rw [hk_def]
          calc 4 * s ^ 2 < juntaPsi * s ^ 2 :=
                Nat.mul_lt_mul_of_pos_right (by decide : 4 < juntaPsi) (by positivity)
            _ = juntaPsi * s ^ 2 * 1 := (mul_one _).symm
            _ ≤ juntaPsi * s ^ 2 * d1 := Nat.mul_le_mul_left _ hd1
        exact_mod_cast hnat
      have hrew : 2 * (s : ℝ) * (2 * (s : ℝ) * juntaEps1 ψ s d / (k : ℝ)) =
          ((4 * (s : ℝ) ^ 2) / (k : ℝ)) * juntaEps1 ψ s d := by ring
      rw [hrew]
      have hlt1 : (4 * (s : ℝ) ^ 2) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr h4s2_lt_k
      nlinarith
    have hε1_le_sd : juntaEps1 ψ s d ≤ 1 / ((s : ℝ) ^ d) := by
      rw [juntaEps1_eq, sphericalLambda_eq]
      have hlog_pos : 0 < Real.logb 2 (s : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < s))
      have hw_ge_d : d ≤ w := by
        have h8_gt2 : (2 : ℝ) ≤ 8 * (ψ : ℝ) * (s : ℝ) ^ 2 := by
          have : (4 : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hs2_ge4
          dsimp [ψ, juntaPsi]; linarith
        have hlog1 : 1 ≤ Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) := by
          calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
            _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h8_gt2
        have hd_r : (d : ℝ) ≤ Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) * (d1 : ℝ) := by
          calc (d : ℝ) ≤ 1 * (d1 : ℝ) := by rw [one_mul]; exact_mod_cast hd_le_d1
            _ ≤ _ := mul_le_mul_of_nonneg_right hlog1 (by positivity)
        have hceil : (d : ℝ) ≤ (w : ℝ) := hd_r.trans (Nat.le_ceil _)
        exact_mod_cast hceil
      have hbase_le : 1 / (4 * ((2 : ℝ) ^ w)) ≤ ((2 : ℝ) ^ (-(d : ℝ))) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        calc (2 : ℝ) ^ d ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hw_ge_d
          _ ≤ 4 * (2 : ℝ) ^ w := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ w by positivity]
      have hexp_ge : Real.logb 2 (s : ℝ) ≤ 1 / (1 / (2097152 * Real.logb 2 (s : ℝ))) := by
        rw [one_div_one_div]; linarith
      have hbase_le1 : 1 / (4 * ((2 : ℝ) ^ w)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [one_le_pow₀ (a := (2 : ℝ)) (n := w) (by norm_num)]
      calc (1 / (4 * ((2 : ℝ) ^ w))) ^ (1 / (1 / (2097152 * Real.logb 2 (s : ℝ))))
        _ ≤ (1 / (4 * ((2 : ℝ) ^ w))) ^ (Real.logb 2 (s : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1 hexp_ge
        _ ≤ ((2 : ℝ) ^ (-(d : ℝ))) ^ (Real.logb 2 (s : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hbase_le hlog_pos.le
        _ = 1 / ((s : ℝ) ^ d) := by
            rw [← Real.rpow_mul (by norm_num), mul_comm (-(d : ℝ)), mul_neg,
              Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hs_pos, Real.rpow_natCast,
              inv_eq_one_div]
    exact hstep1.trans_le hε1_le_sd
  have hcomb : ((1 - 1 / (s : ℝ)) ^ L) + ((L : ℝ) * juntaEps0 ψ s d) / (s : ℝ) ≤
      juntaEps1 ψ s d := by
    have h2nd_eq : ((L : ℝ) * juntaEps0 ψ s d) / (s : ℝ) = juntaEps1 ψ s d / 2 := by
      unfold juntaEps0
      have hk4 : (k : ℝ) = 4 * (L : ℝ) := by
        have : k = 4 * L := (Nat.mul_div_cancel' hdiv4).symm
        exact_mod_cast this
      rw [hk4]
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
      field_simp
      ring
    rw [h2nd_eq]
    suffices h1st : (1 - 1 / (s : ℝ)) ^ L ≤ juntaEps1 ψ s d / 2 by linarith
    have hlhs_exp : (1 - 1 / (s : ℝ)) ^ L ≤ Real.exp (-(L : ℝ) / (s : ℝ)) := by
      have h1s_le1 : 0 ≤ 1 - 1 / (s : ℝ) := by
        rw [sub_nonneg, div_le_one hs_pos]
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        linarith
      calc (1 - 1 / (s : ℝ)) ^ L
        _ ≤ (Real.exp (-(1 / (s : ℝ)))) ^ L :=
            pow_le_pow_left₀ h1s_le1 (by linarith [Real.add_one_le_exp (-(1 / (s : ℝ)))]) L
        _ = Real.exp (-(L : ℝ) / (s : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hrhs_exp : Real.exp (-(1 + 2097152 * ((w : ℝ) + 2) * Real.logb 2 (s : ℝ))) ≤
        juntaEps1 ψ s d / 2 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hM_nn : 0 ≤ 1 + 2097152 * ((w : ℝ) + 2) * Real.logb 2 (s : ℝ) := by
        have hlog_pos : 0 < Real.logb 2 (s : ℝ) :=
          Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < s))
        positivity
      have he_le_2 : Real.exp (-(1 + 2097152 * ((w : ℝ) + 2) * Real.logb 2 (s : ℝ))) ≤
          (2 : ℝ) ^ (-(1 + 2097152 * ((w : ℝ) + 2) * Real.logb 2 (s : ℝ))) := by
        rw [Real.exp_neg, Real.rpow_neg (by norm_num)]
        refine inv_anti₀ (by positivity) ?_
        calc (2 : ℝ) ^ (1 + 2097152 * ((w : ℝ) + 2) * Real.logb 2 (s : ℝ))
          _ ≤ (Real.exp 1) ^ (1 + 2097152 * ((w : ℝ) + 2) * Real.logb 2 (s : ℝ)) :=
              Real.rpow_le_rpow (by norm_num) h2_le_e hM_nn
          _ = Real.exp (1 + 2097152 * ((w : ℝ) + 2) * Real.logb 2 (s : ℝ)) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      refine he_le_2.trans_eq ?_
      rw [juntaEps1_eq, sphericalLambda_eq, one_div_one_div]
      have h4_2w : (1 / (4 * ((2 : ℝ) ^ w))) = (2 : ℝ) ^ (-((w : ℝ) + 2)) := by
        have h4 : (4 : ℝ) * (2 : ℝ) ^ w = (2 : ℝ) ^ (w + 2) := by ring
        rw [h4, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        push_cast; rfl
      rw [h4_2w, ← Real.rpow_mul (by norm_num)]
      have hdiv2 : ((2 : ℝ) ^ (-((w : ℝ) + 2) * (2097152 * Real.logb 2 (s : ℝ)))) / 2 =
          ((2 : ℝ) ^ (-1 : ℝ)) *
            ((2 : ℝ) ^ (-((w : ℝ) + 2) * (2097152 * Real.logb 2 (s : ℝ)))) := by
        norm_num; ring
      rw [hdiv2, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    refine hlhs_exp.trans ((Real.exp_le_exp.mpr ?_).trans hrhs_exp)
    obtain ⟨hlog_le4s, hlog_sq_le4s⟩ := logb_two_sq_le_four_mul hs
    have hlog_8ψs2 : Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) =
        35 + 2 * Real.logb 2 (s : ℝ) := by
      have h8ψ : 8 * (ψ : ℝ) = (2 : ℝ) ^ (35 : ℕ) := by dsimp [ψ, juntaPsi]; norm_num
      rw [h8ψ, Real.logb_mul (by positivity) (by positivity)]
      have h1 : Real.logb 2 ((2 : ℝ) ^ (35 : ℕ)) = 35 := by
        rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
      have h2 : Real.logb 2 ((s : ℝ) ^ 2) = 2 * Real.logb 2 (s : ℝ) := by
        rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hs_pos]; norm_num
      rw [h1, h2]
    have hw_plus2 : (w : ℝ) + 2 ≤ (38 + 2 * Real.logb 2 (s : ℝ)) * (d1 : ℝ) := by
      have hpos_arg : 0 ≤ Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) * (d1 : ℝ) := by
        rw [hlog_8ψs2]
        have : 0 ≤ Real.logb 2 (s : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
        positivity
      have hc := (Nat.ceil_lt_add_one hpos_arg).le
      change (w : ℝ) ≤ _ at hc
      rw [hlog_8ψs2] at hc
      have hd1_r : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1
      nlinarith
    have hlog_nn : 0 ≤ Real.logb 2 (s : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
    have hd1_r : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1
    have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hprod_w : ((w : ℝ) + 2) * Real.logb 2 (s : ℝ) ≤ 160 * (s : ℝ) * (d1 : ℝ) := by
      calc ((w : ℝ) + 2) * Real.logb 2 (s : ℝ)
        _ ≤ ((38 + 2 * Real.logb 2 (s : ℝ)) * (d1 : ℝ)) * Real.logb 2 (s : ℝ) :=
            mul_le_mul_of_nonneg_right hw_plus2 hlog_nn
        _ = (38 * Real.logb 2 (s : ℝ) + 2 * (Real.logb 2 (s : ℝ)) ^ 2) * (d1 : ℝ) := by ring
        _ ≤ (38 * (4 * (s : ℝ)) + 2 * (4 * (s : ℝ))) * (d1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 160 * (s : ℝ) * (d1 : ℝ) := by ring
    have hLs : (L : ℝ) / (s : ℝ) = 1073741824 * (s : ℝ) * (d1 : ℝ) := by
      rw [hL_eq]; push_cast; field_simp
    have hneg_eq : -(L : ℝ) / (s : ℝ) = -((L : ℝ) / (s : ℝ)) := neg_div _ _
    rw [hneg_eq, hLs]
    nlinarith
  exact ⟨hdiv4, hL_ge1, hd_lt_L, hε0_pos, hε0_le_ε1, h2sε0, hcomb⟩

/-! ### 2. Digraph Matching-or-Star Lemma (`sec:two-cases`, L695) -/

/-- A subset of directed edges `M ⊆ Fin r × Fin r` is a vertex-disjoint loopless matching if every
edge is loopless and distinct edges share no endpoints. -/
private def IsDigraphMatching {r : ℕ} (M : Finset (Fin r × Fin r)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- **Digraph Matching-or-Star Decomposition (Section 3.2.1, L695)**: any loopless directed graph
`E ⊆ Fin r × Fin r` with `8 * L ^ 2 < E.card` (`1 ≤ L`) contains either:
1. a vertex-disjoint matching of size `L`, or
2. an out-star of size `L` (`(center, leaf h) ∈ E`), or
3. an in-star of size `L` (`(leaf h, center) ∈ E`). -/
theorem exists_matching_or_star_of_card_gt {r L : ℕ} (hL : 1 ≤ L)
    {E : Finset (Fin r × Fin r)} (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hcard : 8 * L ^ 2 < E.card) :
    (∃ u v : Fin L → Fin r,
      Function.Injective u ∧ Function.Injective v ∧
      (∀ a b : Fin L, u a ≠ v b) ∧ ∀ h : Fin L, (u h, v h) ∈ E) ∨
    (∃ (center : Fin r) (leaf : Fin L → Fin r),
      Function.Injective leaf ∧ ∀ h : Fin L, leaf h ≠ center ∧ (center, leaf h) ∈ E) ∨
    (∃ (center : Fin r) (leaf : Fin L → Fin r),
      Function.Injective leaf ∧ ∀ h : Fin L, leaf h ≠ center ∧ (leaf h, center) ∈ E) := by
  classical
  let Matchings := E.powerset.filter IsDigraphMatching
  have h0_mem : (∅ : Finset (Fin r × Fin r)) ∈ Matchings :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  let m_max := (Matchings.image Finset.card).max' (Finset.image_nonempty.mpr ⟨∅, h0_mem⟩)
  have hm_mem : m_max ∈ Matchings.image Finset.card := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hm_mem with ⟨M, hM_mem, hM_card⟩
  rcases Finset.mem_filter.mp hM_mem with ⟨hM_sub_pow, hM_loop, hM_disj⟩
  have hM_sub : M ⊆ E := Finset.mem_powerset.mp hM_sub_pow
  by_cases hML : L ≤ M.card
  · left
    let eM : Fin M.card ≃ M := Fintype.equivOfCardEq (by simp)
    let emb : Fin L → M := fun h ↦ eM (Fin.castLE hML h)
    have hemb_inj : Function.Injective emb := fun a b h ↦
      Fin.castLE_injective hML (eM.injective h)
    refine ⟨fun h ↦ (emb h).1.1, fun h ↦ (emb h).1.2, ?_, ?_, ?_,
      fun h ↦ hM_sub (emb h).2⟩
    · intro a b hEq
      by_contra hne
      have he_ne : (emb a).1 ≠ (emb b).1 := fun h ↦ hne (hemb_inj (Subtype.ext h))
      exact (hM_disj _ (emb a).2 _ (emb b).2 he_ne).1 hEq
    · intro a b hEq
      by_contra hne
      have he_ne : (emb a).1 ≠ (emb b).1 := fun h ↦ hne (hemb_inj (Subtype.ext h))
      exact (hM_disj _ (emb a).2 _ (emb b).2 he_ne).2.2.2 hEq
    · intro a b hEq
      by_cases hab : a = b
      · subst hab; exact hM_loop _ (emb a).2 hEq
      · have he_ne : (emb a).1 ≠ (emb b).1 := fun h ↦ hab (hemb_inj (Subtype.ext h))
        exact (hM_disj _ (emb a).2 _ (emb b).2 he_ne).2.1 hEq
  · right
    let V_M : Finset (Fin r) := M.image Prod.fst ∪ M.image Prod.snd
    have hVM_card : V_M.card ≤ 2 * (L - 1) := by
      calc V_M.card ≤ (M.image Prod.fst).card + (M.image Prod.snd).card :=
            Finset.card_union_le _ _
        _ ≤ M.card + M.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ (L - 1) + (L - 1) := by omega
        _ = 2 * (L - 1) := by omega
    have htouch : ∀ e ∈ E, e.1 ∈ V_M ∨ e.2 ∈ V_M := by
      intro e he
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hn1, hn2⟩
      have he_not_M : e ∉ M :=
        fun hm ↦ hn1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
      have hins_match : IsDigraphMatching (insert e M) := by
        refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩
        · rcases Finset.mem_insert.mp hx with hxe | hxM
          · exact hloop x (hxe ▸ he)
          · exact hM_loop x hxM
        · rcases Finset.mem_insert.mp hx₁ with hx₁e | hx₁M <;>
          rcases Finset.mem_insert.mp hx₂ with hx₂e | hx₂M
          · exact False.elim (hne (hx₁e.trans hx₂e.symm))
          · rw [hx₁e]
            exact ⟨fun h ↦ hn1 (h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx₂M)),
              fun h ↦ hn1 (h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₂M)),
              fun h ↦ hn2 (h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx₂M)),
              fun h ↦ hn2 (h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₂M))⟩
          · rw [hx₂e]
            exact ⟨fun h ↦ hn1 (h.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx₁M)),
              fun h ↦ hn2 (h.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx₁M)),
              fun h ↦ hn1 (h.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₁M)),
              fun h ↦ hn2 (h.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₁M))⟩
          · exact hM_disj x₁ hx₁M x₂ hx₂M hne
      have hins_mem : insert e M ∈ Matchings :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hM_sub),
          hins_match⟩
      have hle_max : (insert e M).card ≤ m_max :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem _ hins_mem)
      rw [Finset.card_insert_of_notMem he_not_M, ← hM_card] at hle_max
      omega
    by_cases hout : ∃ center ∈ V_M, L ≤ (E.filter fun e ↦ e.1 = center).card
    · left
      obtain ⟨center, _, hdeg⟩ := hout
      let OutE := E.filter fun e ↦ e.1 = center
      let eOut : Fin OutE.card ≃ OutE := Fintype.equivOfCardEq (by simp)
      let emb : Fin L → OutE := fun h ↦ eOut (Fin.castLE hdeg h)
      refine ⟨center, fun h ↦ (emb h).1.2, ?_, fun h ↦ ?_⟩
      · intro a b hEq
        have h1 := (Finset.mem_filter.mp (emb a).2).2
        have h2 := (Finset.mem_filter.mp (emb b).2).2
        have hp : (emb a).1 = (emb b).1 := Prod.ext (h1.trans h2.symm) hEq
        exact Fin.castLE_injective hdeg (eOut.injective (Subtype.ext hp))
      · rcases Finset.mem_filter.mp (emb h).2 with ⟨heE, hc⟩
        exact ⟨fun hEq ↦ hloop _ heE (hc.trans hEq.symm), hc ▸ heE⟩
    · by_cases hin : ∃ center ∈ V_M, L ≤ (E.filter fun e ↦ e.2 = center).card
      · right
        obtain ⟨center, _, hdeg⟩ := hin
        let InE := E.filter fun e ↦ e.2 = center
        let eIn : Fin InE.card ≃ InE := Fintype.equivOfCardEq (by simp)
        let emb : Fin L → InE := fun h ↦ eIn (Fin.castLE hdeg h)
        refine ⟨center, fun h ↦ (emb h).1.1, ?_, fun h ↦ ?_⟩
        · intro a b hEq
          have h1 := (Finset.mem_filter.mp (emb a).2).2
          have h2 := (Finset.mem_filter.mp (emb b).2).2
          have hp : (emb a).1 = (emb b).1 := Prod.ext hEq (h1.trans h2.symm)
          exact Fin.castLE_injective hdeg (eIn.injective (Subtype.ext hp))
        · rcases Finset.mem_filter.mp (emb h).2 with ⟨heE, hc⟩
          exact ⟨fun hEq ↦ hloop _ heE (hEq.trans hc.symm), hc ▸ heE⟩
      · exfalso
        push Not at hout hin
        have hcover : E ⊆ V_M.biUnion (fun x ↦ E.filter fun e ↦ e.1 = x) ∪
            V_M.biUnion (fun x ↦ E.filter fun e ↦ e.2 = x) := by
          intro e he
          rcases htouch e he with h1 | h2
          · exact Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨e.1, h1, Finset.mem_filter.mpr ⟨he, rfl⟩⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨e.2, h2, Finset.mem_filter.mpr ⟨he, rfl⟩⟩)
        have hc1 : (V_M.biUnion fun x ↦ E.filter fun e ↦ e.1 = x).card ≤ V_M.card * (L - 1) := by
          calc (V_M.biUnion fun x ↦ E.filter fun e ↦ e.1 = x).card
            _ ≤ ∑ x ∈ V_M, (E.filter fun e ↦ e.1 = x).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ V_M, (L - 1) := Finset.sum_le_sum fun x hx ↦ by
                have := hout x hx; omega
            _ = V_M.card * (L - 1) := by rw [Finset.sum_const, smul_eq_mul]
        have hc2 : (V_M.biUnion fun x ↦ E.filter fun e ↦ e.2 = x).card ≤ V_M.card * (L - 1) := by
          calc (V_M.biUnion fun x ↦ E.filter fun e ↦ e.2 = x).card
            _ ≤ ∑ x ∈ V_M, (E.filter fun e ↦ e.2 = x).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ V_M, (L - 1) := Finset.sum_le_sum fun x hx ↦ by
                have := hin x hx; omega
            _ = V_M.card * (L - 1) := by rw [Finset.sum_const, smul_eq_mul]
        have hE_le : E.card ≤ 4 * (L - 1) ^ 2 := by
          calc E.card
            _ ≤ (V_M.biUnion (fun x ↦ E.filter fun e ↦ e.1 = x) ∪
                  V_M.biUnion (fun x ↦ E.filter fun e ↦ e.2 = x)).card :=
                Finset.card_le_card hcover
            _ ≤ (V_M.biUnion fun x ↦ E.filter fun e ↦ e.1 = x).card +
                  (V_M.biUnion fun x ↦ E.filter fun e ↦ e.2 = x).card :=
                Finset.card_union_le _ _
            _ ≤ V_M.card * (L - 1) + V_M.card * (L - 1) := Nat.add_le_add hc1 hc2
            _ ≤ 2 * (L - 1) * (L - 1) + 2 * (L - 1) * (L - 1) := by
                have hm := Nat.mul_le_mul_right (L - 1) hVM_card
                omega
            _ = 4 * (L - 1) ^ 2 := by ring
        have hlt : 4 * (L - 1) ^ 2 < 8 * L ^ 2 := by
          have : (L - 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (Nat.sub_le L 1) 2
          nlinarith
        omega

/-! ### 3. Claims 3.9 & 3.8 (`clm:diff-junta`, `clm:low-deg-interpolation`) -/

/-- **Claim 3.9 (`clm:diff-junta`, Unique difference-junta polynomial representation, Section 3.2.2
L788)**: for any `L_set : Finset (Fin r)` and `τ : Fin r → Fin r` with `∀ i ∈ L_set, τ i ∉ L_set`,
every junta-degree-`d` function `Q : (Fin r → ZMod s) → G` can be uniquely expressed as a
degree-`≤ d` difference-junta polynomial `evalDiffJuntaPoly L_set τ d`. -/
theorem claim_3_9_diff_junta {s r : ℕ} {G : Type*} [NeZero s] [AddCommGroup G]
    {L_set : Finset (Fin r)} {τ : Fin r → Fin r} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    (d : ℕ) (Q : (Fin r → ZMod s) → G) :
    IsJuntaDegreeLE d Q ↔
      ∃! coeff : {a : Fin r → ZMod s // zmodWeight a ≤ d} → G,
        ∀ x : Fin r → ZMod s,
          Q x = ∑ a : {a : Fin r → ZMod s // zmodWeight a ≤ d},
            diffJuntaMonomial L_set τ a.1 x • coeff a := by
  classical
  let V_d := Finset.univ.filter fun a : Fin r → ZMod s ↦ zmodWeight a ≤ d
  have hsum_sub : ∀ (c : (Fin r → ZMod s) → G) (x : Fin r → ZMod s),
      evalDiffJuntaPoly L_set τ d c x =
        ∑ a : {a : Fin r → ZMod s // zmodWeight a ≤ d},
          diffJuntaMonomial L_set τ a.1 x • c a.1 := by
    intro c x
    rw [evalDiffJuntaPoly_eq_sum, ← Finset.sum_attach V_d]
    refine Fintype.sum_equiv
      { toFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        invFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      _ _ (fun _ ↦ rfl)
  constructor
  · intro hQ
    obtain ⟨c₀, hc₀⟩ := (hasJuntaDegreeLE_iff_exists_diffJuntaPoly hτ d Q).mp hQ
    refine ⟨fun a ↦ c₀ a.1, fun x ↦ by rw [← hc₀, hsum_sub], fun coeff' hcoeff' ↦ ?_⟩
    ext ⟨a, had⟩
    let c_ext : (Fin r → ZMod s) → G :=
      fun b ↦ if hb : zmodWeight b ≤ d then coeff' ⟨b, hb⟩ else 0
    have heval : evalDiffJuntaPoly L_set τ d c_ext = evalDiffJuntaPoly L_set τ d c₀ := by
      rw [hc₀]; ext x; rw [hsum_sub c_ext x, hcoeff' x]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [c_ext, b.2]
    have hca := (evalDiffJuntaPoly_eq_iff hτ d c_ext c₀).mp heval a had
    simpa [c_ext, had] using hca
  · rintro ⟨coeff, hcoeff, _⟩
    let c_ext : (Fin r → ZMod s) → G :=
      fun b ↦ if hb : zmodWeight b ≤ d then coeff ⟨b, hb⟩ else 0
    have hQ_eq : Q = evalDiffJuntaPoly L_set τ d c_ext := by
      ext x; rw [hcoeff x, hsum_sub c_ext x]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [c_ext, b.2]
    rw [hQ_eq]
    exact hasJuntaDegreeLE_evalDiffJuntaPoly hτ d c_ext

/-- **Claim 3.8 (`clm:low-deg-interpolation`, Low-junta-degree interpolation + distance bound,
Section 3.2 L732 & L745)**: let `L_set : Finset (Fin r)` have `d < L_set.card`, `τ : Fin r → Fin r`
satisfy `∀ i ∈ L_set, τ i ∉ L_set`, and `2 * s * ε₀ < 1 / s ^ d`. Suppose for each `h ∈ L_set`,
`P_h h : (Fin r → ZMod s) → G` has junta-degree at most `d`, is independent of coordinate `h`, and
satisfies `relDist (fun y ↦ f (Function.update y h (y (τ h)))) (P_h h) ≤ ε₀`. Then there exists a
junta-degree-`d` function `P : (Fin r → ZMod s) → G` agreeing with `P_h h` on
`R_h = {y | y h = y (τ h)}` for all `h ∈ L_set` and satisfying
`relDist f P ≤ (1 - 1 / s) ^ L_set.card + (L_set.card * ε₀) / s`. -/
theorem claim_3_8_low_deg_interpolation {s r d : ℕ} [NeZero s] (hs : 2 ≤ s)
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {L_set : Finset (Fin r)} {τ : Fin r → Fin r} (hτ : ∀ i ∈ L_set, τ i ∉ L_set)
    (hd : d < L_set.card)
    {ε₀ : ℝ} (hε₀_lt : 2 * (s : ℝ) * ε₀ < 1 / ((s : ℝ) ^ d))
    (f : (Fin r → ZMod s) → G)
    (P_h : Fin r → (Fin r → ZMod s) → G)
    (hdeg : ∀ h ∈ L_set, IsJuntaDegreeLE d (P_h h))
    (hindep : ∀ h ∈ L_set, DependsOn (P_h h) ({h}ᶜ : Set (Fin r)))
    (hclose : ∀ h ∈ L_set,
      relDist (fun y ↦ f (Function.update y h (y (τ h)))) (P_h h) ≤ ε₀) :
    ∃ P : (Fin r → ZMod s) → G,
      IsJuntaDegreeLE d P ∧
      (∀ h ∈ L_set, ∀ y : Fin r → ZMod s, y h = y (τ h) → P y = P_h h y) ∧
      relDist f P ≤
        ((1 - 1 / (s : ℝ)) ^ L_set.card) + ((L_set.card : ℝ) * ε₀) / (s : ℝ) := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hsr_pos : (0 : ℝ) < ((s : ℝ) ^ r) := pow_pos hs_pos r
  have hcard_R_err : ∀ h ∈ L_set, ∀ g : (Fin r → ZMod s) → G,
      DependsOn g ({h}ᶜ : Set (Fin r)) →
      (Finset.univ.filter fun y : Fin r → ZMod s ↦
        f (Function.update y h (y (τ h))) ≠ g y).card =
      s * (Finset.univ.filter fun y : Fin r → ZMod s ↦
        y h = y (τ h) ∧ f y ≠ g y).card := by
    intro h hh g hg_indep
    have hh_ne_τ : h ≠ τ h := fun hEq ↦ hτ h hh (hEq ▸ hh)
    let R_err := Finset.univ.filter fun y : Fin r → ZMod s ↦ y h = y (τ h) ∧ f y ≠ g y
    let Full_err := Finset.univ.filter fun y : Fin r → ZMod s ↦
      f (Function.update y h (y (τ h))) ≠ g y
    have hbij : Full_err.card = (R_err ×ˢ (Finset.univ : Finset (ZMod s))).card := by
      refine Finset.card_bij
        (fun y _ ↦ (Function.update y h (y (τ h)), y h))
        (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ hEq ↦ ?_)
        (fun ⟨y₀, z⟩ hprod ↦ ?_)
      · have hne := (Finset.mem_filter.mp hy).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_univ _⟩
        · dsimp only
          rw [Function.update_self, Function.update_of_ne hh_ne_τ.symm]
        · dsimp only
          have hg_eq : g (Function.update y h (y (τ h))) = g y :=
            hg_indep fun j hj ↦ Function.update_of_ne (Set.mem_compl_singleton_iff.mp hj) _ _
          rwa [hg_eq]
      · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        ext j
        by_cases hj : j = h
        · subst hj; exact h2
        · have := congrFun h1 j
          simpa [Function.update_of_ne hj] using this
      · rcases Finset.mem_filter.mp (Finset.mem_product.mp hprod).1 with ⟨_, hy₀_eq, hne₀⟩
        dsimp only at hy₀_eq hne₀
        let y := Function.update y₀ h z
        have hupd : Function.update y h (y (τ h)) = y₀ := by
          ext j
          by_cases hj : j = h
          · rw [hj]
            dsimp only [y]
            rw [Function.update_self, Function.update_of_ne hh_ne_τ.symm, hy₀_eq]
          · simp [y, Function.update_of_ne hj]
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hupd]
          have hg_eq : g y = g y₀ :=
            hg_indep fun j hj ↦ Function.update_of_ne (Set.mem_compl_singleton_iff.mp hj) _ _
          rwa [hg_eq]
        · ext1
          · exact hupd
          · simp [y]
    rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card, mul_comm]
  have hcompat : ∀ h ∈ L_set, ∀ h' ∈ L_set, h ≠ h' → ∀ x : Fin r → ZMod s,
      P_h h (Function.update x h' (x (τ h'))) = P_h h' (Function.update x h (x (τ h))) := by
    intro h hh h' hh' hne x
    let Q₁ : (Fin r → ZMod s) → G := fun y ↦ P_h h (Function.update y h' (y (τ h')))
    let Q₂ : (Fin r → ZMod s) → G := fun y ↦ P_h h' (Function.update y h (y (τ h)))
    suffices hQ_eq : Q₁ = Q₂ from congrFun hQ_eq x
    by_contra hQ_ne
    have hQ₁_deg : IsJuntaDegreeLE d Q₁ := by
      have hsub := (hdeg h hh).comp_subst (T := fun _ ↦ ZMod s)
        (fun j ↦ if j = h' then τ h' else j) (fun _ ↦ id)
      have heq : (fun y : Fin r → ZMod s ↦
          P_h h (fun i ↦ id (y (if i = h' then τ h' else i)))) = Q₁ := by
        funext y; dsimp [Q₁]; congr 1; ext i; by_cases hi : i = h' <;> simp [hi]
      rwa [heq] at hsub
    have hQ₂_deg : IsJuntaDegreeLE d Q₂ := by
      have hsub := (hdeg h' hh').comp_subst (T := fun _ ↦ ZMod s)
        (fun j ↦ if j = h then τ h else j) (fun _ ↦ id)
      have heq : (fun y : Fin r → ZMod s ↦
          P_h h' (fun i ↦ id (y (if i = h then τ h else i)))) = Q₂ := by
        funext y; dsimp [Q₂]; congr 1; ext i; by_cases hi : i = h <;> simp [hi]
      rwa [heq] at hsub
    have hdist_ge := relDist_ge_inv_pow_of_juntaDegreeLE_ne hQ₁_deg hQ₂_deg hQ_ne
    have hh_ne_τ : h ≠ τ h := fun hEq ↦ hτ h hh (hEq ▸ hh)
    have hh'_ne_τ : h' ≠ τ h' := fun hEq ↦ hτ h' hh' (hEq ▸ hh')
    have hh_ne_τ' : h ≠ τ h' := fun hEq ↦ hτ h' hh' (hEq ▸ hh)
    have hh'_ne_τh : h' ≠ τ h := fun hEq ↦ hτ h hh (hEq ▸ hh')
    let proj2 (y : Fin r → ZMod s) : Fin r → ZMod s :=
      Function.update (Function.update y h (y (τ h))) h' (y (τ h'))
    have hQ₁_proj : ∀ y : Fin r → ZMod s, Q₁ y = P_h h (proj2 y) := by
      intro y
      dsimp [Q₁, proj2]
      symm
      refine hindep h hh fun j hj ↦ ?_
      have hjh : j ≠ h := Set.mem_compl_singleton_iff.mp hj
      by_cases hjh' : j = h'
      · subst hjh'; simp
      · simp [Function.update_of_ne hjh', Function.update_of_ne hjh]
    have hQ₂_proj : ∀ y : Fin r → ZMod s, Q₂ y = P_h h' (proj2 y) := by
      intro y
      dsimp [Q₂, proj2]
      symm
      refine hindep h' hh' fun j hj ↦ ?_
      have hjh' : j ≠ h' := Set.mem_compl_singleton_iff.mp hj
      rw [Function.update_of_ne hjh']
    let Inter_err := Finset.univ.filter fun y : Fin r → ZMod s ↦
      y h = y (τ h) ∧ y h' = y (τ h') ∧ P_h h y ≠ P_h h' y
    have hham_Q : hammingDist Q₁ Q₂ = s ^ 2 * Inter_err.card := by
      have hbij : (Finset.univ.filter fun y : Fin r → ZMod s ↦ Q₁ y ≠ Q₂ y).card =
          (Inter_err ×ˢ
            ((Finset.univ : Finset (ZMod s)) ×ˢ (Finset.univ : Finset (ZMod s)))).card := by
        refine Finset.card_bij
          (fun y _ ↦ (proj2 y, (y h, y h')))
          (fun y hy ↦ ?_)
          (fun y₁ _ y₂ _ hEq ↦ ?_)
          (fun ⟨y₀, ⟨z₁, z₂⟩⟩ hp ↦ ?_)
        · have hne_y := (Finset.mem_filter.mp hy).2
          rw [hQ₁_proj y, hQ₂_proj y] at hne_y
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hne_y⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
          · dsimp [proj2]
            rw [Function.update_of_ne hne, Function.update_self,
              Function.update_of_ne hh'_ne_τh.symm, Function.update_of_ne hh_ne_τ.symm]
          · dsimp [proj2]
            rw [Function.update_self, Function.update_of_ne hh'_ne_τ.symm,
              Function.update_of_ne hh_ne_τ'.symm]
        · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
          rcases Prod.mk.inj h2 with ⟨hz1, hz2⟩
          ext j
          by_cases hjh' : j = h'
          · subst hjh'; exact hz2
          · by_cases hjh : j = h
            · subst hjh; exact hz1
            · have := congrFun h1 j
              simpa [proj2, Function.update_of_ne hjh', Function.update_of_ne hjh] using this
        · rcases Finset.mem_filter.mp (Finset.mem_product.mp hp).1 with ⟨_, hyh, hyh', hne₀⟩
          dsimp only at hyh hyh' hne₀
          let y := Function.update (Function.update y₀ h z₁) h' z₂
          have hproj_y : proj2 y = y₀ := by
            ext j
            dsimp [proj2, y]
            by_cases hjh' : j = h'
            · subst hjh'
              rw [Function.update_self, Function.update_of_ne hh'_ne_τ.symm,
                Function.update_of_ne hh_ne_τ'.symm, hyh'.symm]
            · rw [Function.update_of_ne hjh']
              by_cases hjh : j = h
              · subst hjh
                rw [Function.update_self, Function.update_of_ne hh'_ne_τh.symm,
                  Function.update_of_ne hh_ne_τ.symm, hyh.symm]
              · simp [Function.update_of_ne hjh, Function.update_of_ne hjh']
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hQ₁_proj, hQ₂_proj, hproj_y]; exact hne₀
          · ext1
            · exact hproj_y
            · ext1
              · dsimp [y]; rw [Function.update_of_ne hne, Function.update_self]
              · dsimp [y]; rw [Function.update_self]
      unfold hammingDist
      rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card]
      ring
    have hInter_le : Inter_err.card ≤
        (Finset.univ.filter fun y : Fin r → ZMod s ↦ y h = y (τ h) ∧ f y ≠ P_h h y).card +
        (Finset.univ.filter fun y : Fin r → ZMod s ↦ y h' = y (τ h') ∧ f y ≠ P_h h' y).card := by
      have hsub : Inter_err ⊆
          (Finset.univ.filter fun y : Fin r → ZMod s ↦ y h = y (τ h) ∧ f y ≠ P_h h y) ∪
          (Finset.univ.filter fun y : Fin r → ZMod s ↦ y h' = y (τ h') ∧ f y ≠ P_h h' y) := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨_, hyh, hyh', hne₀⟩
        by_cases hf1 : f y = P_h h y
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyh', hf1 ▸ hne₀⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyh, hf1⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have herr_h : (s : ℝ) *
        ((Finset.univ.filter fun y : Fin r → ZMod s ↦ y h = y (τ h) ∧ f y ≠ P_h h y).card : ℝ) ≤
        ε₀ * ((s : ℝ) ^ r) := by
      have hc := hclose h hh
      rw [relDist_eq_div] at hc
      unfold hammingDist at hc
      dsimp only at hc
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, div_le_iff₀ hsr_pos,
        hcard_R_err h hh (P_h h) (hindep h hh)] at hc
      exact_mod_cast hc
    have herr_h' : (s : ℝ) *
        ((Finset.univ.filter fun y : Fin r → ZMod s ↦
          y h' = y (τ h') ∧ f y ≠ P_h h' y).card : ℝ) ≤
        ε₀ * ((s : ℝ) ^ r) := by
      have hc := hclose h' hh'
      rw [relDist_eq_div] at hc
      unfold hammingDist at hc
      dsimp only at hc
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, div_le_iff₀ hsr_pos,
        hcard_R_err h' hh' (P_h h') (hindep h' hh')] at hc
      exact_mod_cast hc
    have hrel_Q : relDist Q₁ Q₂ ≤ 2 * (s : ℝ) * ε₀ := by
      rw [relDist_eq_div, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, hham_Q,
        div_le_iff₀ hsr_pos]
      have hInter_r : (Inter_err.card : ℝ) ≤
          ((Finset.univ.filter fun y : Fin r → ZMod s ↦
              y h = y (τ h) ∧ f y ≠ P_h h y).card : ℝ) +
            ((Finset.univ.filter fun y : Fin r → ZMod s ↦
              y h' = y (τ h') ∧ f y ≠ P_h h' y).card : ℝ) := by
        exact_mod_cast hInter_le
      push_cast
      nlinarith
    linarith
  obtain ⟨P, hP_deg, hP_interp⟩ :=
    exists_hasJuntaDegreeLE_interpolating hτ hd P_h hdeg hindep hcompat
  have hP_on_R : ∀ h ∈ L_set, ∀ y : Fin r → ZMod s, y h = y (τ h) → P y = P_h h y := by
    intro h hh y hy
    have hupd : Function.update y h (y (τ h)) = y := by
      ext j; by_cases hj : j = h <;> simp [hj, hy]
    rw [← hupd, hP_interp h hh y, hupd]
  refine ⟨P, hP_deg, hP_on_R, ?_⟩
  let NoneSet := Finset.univ.filter fun y : Fin r → ZMod s ↦ ∀ h ∈ L_set, y h ≠ y (τ h)
  have hNone_card : NoneSet.card = (s - 1) ^ L_set.card * s ^ (r - L_set.card) := by
    let Compl := (Finset.univ \ L_set : Finset (Fin r))
    have hCompl_card : Compl.card = r - L_set.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let S_neq (a : ZMod s) : Finset (ZMod s) := Finset.univ.erase a
    have hS_neq_card : ∀ a : ZMod s, (S_neq a).card = s - 1 := fun a ↦ by
      simp [S_neq, Finset.card_erase_of_mem (Finset.mem_univ a), ZMod.card]
    let Target := (Finset.univ : Finset (Compl → ZMod s)).sigma
      (fun u ↦ Fintype.piFinset fun h : L_set ↦ S_neq (u ⟨τ h.1, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, hτ h.1 h.2⟩⟩))
    have hbij : NoneSet.card = Target.card := by
      refine Finset.card_bij
        (fun y _ ↦ ⟨fun c ↦ y c.1, fun h ↦ y h.1⟩)
        (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ hEq ↦ ?_)
        (fun ⟨u, v⟩ hT ↦ ?_)
      · have hall := (Finset.mem_filter.mp hy).2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun h ↦ ?_⟩
        exact Finset.mem_erase.mpr ⟨hall h.1 h.2, Finset.mem_univ _⟩
      · rcases Sigma.mk.inj_iff.mp hEq with ⟨hu, hv⟩
        rw [heq_eq_eq] at hv
        ext j
        by_cases hj : j ∈ L_set
        · exact congrFun hv ⟨j, hj⟩
        · exact congrFun hu ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      · let y : Fin r → ZMod s := fun j ↦
          if hj : j ∈ L_set then v ⟨j, hj⟩
          else u ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
        have hv_mem := Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hT).2
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun h hh ↦ ?_⟩, ?_⟩
        · have hτ_not : τ h ∉ L_set := hτ h hh
          simp only [y, hh, hτ_not, ↓reduceDIte]
          exact (Finset.mem_erase.mp (hv_mem ⟨h, hh⟩)).1
        · refine Sigma.ext (funext fun c ↦ ?_) (heq_of_eq (funext fun h ↦ ?_))
          · simp [y, (Finset.mem_sdiff.mp c.2).2]
          · simp [y, h.2]
    rw [hbij, Finset.card_sigma]
    trans (∑ _u ∈ (Finset.univ : Finset (Compl → ZMod s)), (s - 1) ^ L_set.card)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Fintype.card_piFinset]
      simp_rw [hS_neq_card]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    · rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_coe, hCompl_card, mul_comm]
  have hcover_err : (Finset.univ.filter fun y : Fin r → ZMod s ↦ f y ≠ P y) ⊆
      NoneSet ∪ L_set.biUnion
        (fun h ↦ Finset.univ.filter fun y : Fin r → ZMod s ↦ y h = y (τ h) ∧ f y ≠ P_h h y) := by
    intro y hy
    have hne := (Finset.mem_filter.mp hy).2
    by_cases hall : ∀ h ∈ L_set, y h ≠ y (τ h)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hall⟩)
    · push Not at hall
      obtain ⟨h, hh, hyh⟩ := hall
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hh,
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyh, ?_⟩⟩)
      rwa [← hP_on_R h hh y hyh]
  have hham_le : (hammingDist f P : ℝ) ≤
      (NoneSet.card : ℝ) +
        ∑ h ∈ L_set,
          ((Finset.univ.filter fun y : Fin r → ZMod s ↦
            y h = y (τ h) ∧ f y ≠ P_h h y).card : ℝ) := by
    unfold hammingDist
    have h1 := (Finset.card_le_card hcover_err).trans (Finset.card_union_le _ _)
    have h2 : (L_set.biUnion (fun h ↦
        Finset.univ.filter fun y : Fin r → ZMod s ↦ y h = y (τ h) ∧ f y ≠ P_h h y)).card ≤
        ∑ h ∈ L_set,
          (Finset.univ.filter fun y : Fin r → ZMod s ↦ y h = y (τ h) ∧ f y ≠ P_h h y).card :=
      Finset.card_biUnion_le
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  rw [relDist_eq_div, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hdiv := (div_le_div_iff_of_pos_right hsr_pos).mpr hham_le
  rw [add_div] at hdiv
  refine hdiv.trans (add_le_add ?_ ?_)
  · rw [hNone_card]
    have hL_le_r : L_set.card ≤ r := by simpa using Finset.card_le_univ L_set
    have hsr_split : ((s : ℝ) ^ r) = ((s : ℝ) ^ L_set.card) * ((s : ℝ) ^ (r - L_set.card)) := by
      rw [← pow_add, Nat.add_sub_of_le hL_le_r]
    rw [hsr_split]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    have hpow_pos : (0 : ℝ) < (s : ℝ) ^ (r - L_set.card) := by positivity
    rw [mul_div_mul_right _ _ hpow_pos.ne', ← div_pow]
    have hbase : ((s : ℝ) - 1) / (s : ℝ) = 1 - 1 / (s : ℝ) := by field_simp
    rw [hbase]
  · rw [Finset.sum_div]
    calc ∑ h ∈ L_set,
          ((Finset.univ.filter fun y : Fin r → ZMod s ↦ y h = y (τ h) ∧ f y ≠ P_h h y).card : ℝ) /
            ((s : ℝ) ^ r)
      _ ≤ ∑ _h ∈ L_set, (ε₀ / (s : ℝ)) := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          have hc := hclose h hh
          rw [relDist_eq_div] at hc
          unfold hammingDist at hc
          dsimp only at hc
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, div_le_iff₀ hsr_pos,
            hcard_R_err h hh (P_h h) (hindep h hh)] at hc
          have hcr : (s : ℝ) *
              ((Finset.univ.filter fun y : Fin r → ZMod s ↦
                y h = y (τ h) ∧ f y ≠ P_h h y).card : ℝ) ≤ ε₀ * ((s : ℝ) ^ r) := by
            exact_mod_cast hc
          rw [div_le_div_iff₀ hsr_pos hs_pos]
          linarith
      _ = ((L_set.card : ℝ) * ε₀) / (s : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end Papers.arxiv_2305_04983
