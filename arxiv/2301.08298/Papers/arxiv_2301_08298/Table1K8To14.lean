module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.Table1AndLowerBounds
public import Papers.arxiv_2301_08298.Table1Extended

/-!
# Table 1 ($k = 8 \dots 14$) Candidate Evaluations, Upper Bounds, and Example 16 Product

This module formalizes the kernel-verified candidate-ball evaluations and upper bounds for
Table 1 ($k = 8 \dots 14$) and the Example 16 product estimate from Marta Llorente,
María Eugenia Mera, and Manuel Morán, *"On the Centred Hausdorff Measure of the Sierpinski
Gasket"* (`arXiv:2301.08298`):

1. **Minimizing candidate radii (`table1Radius8` .. `table1Radius14`)**:
   For $k \in \{8, \dots, 14\}$ at $x^* = f_{010}(z_2) = (5/16, \sqrt{3}/16)$ (`table1Point6`),
   each $(x^*, d_k) \in \mathrm{discreteCenteredCandidates}\,k$ is proved with exact
   `sierpinskiApproxMeasure k` values at $d_k$ and $d_k - 2^{-k}$.
2. **Table 1 ($k = 8 \dots 14$) inverse densities, $C_k^{\sup}$, and $K_k$-scaled values**:
   - Exact closed-form formulas and 6-decimal brackets for
     $\theta_{\mu_k}^s(x^*, d_k)^{-1}$ (`C_8 .. C_14` candidate values, unconditionally bounding
     `discreteCenteredApprox k` from above),
   - Exact closed-form formulas, 6-decimal brackets, and unconditional upper bounds
     $C^s(S) \le C_k^{\sup}$ for all $k = 8 \dots 14$ (including $C_{14}^{\sup} \in
     [1.005610, 1.005611]$),
   - Exact 6-decimal brackets for $K_k \cdot \theta_{\mu_k}^s(x^*, d_k)^{-1}$ (`C_k^{\inf}`
     formula at $(x^*, d_k)$, including $1.003109 \le K_{14} \theta_{\mu_{14}}^s(x^*, d_{14})^{-1}
     \le 1.003110$).
3. **Example 16 product estimate**:
   Exact product $\theta_{\mu_{14}}^s(x^*, d_{14})^{-1} \mu_{14}(B(x_b, D_{14})) \in
   [0.548969, 0.548970]$ (alongside the 6-digit rounded product $1.004903 \times 0.546290 \in
   [0.548968, 0.5489685]$).
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section Table1K8To14Infrastructure

private lemma table1Point6_mem_sierpinskiGasket : table1Point6 ∈ sierpinskiGasket := by
  have hx : table1Point6 ∈ sierpinskiCylinder [0, 1, 0] :=
    ⟨sierpinskiVertex 2, sierpinskiVertex_mem_sierpinskiGasket 2, rfl⟩
  exact sierpinskiCylinder_subset_sierpinskiGasket [0, 1, 0] hx

private lemma table1Point6_mem_cylinder01 : table1Point6 ∈ sierpinskiCylinder [0, 1] := by
  refine ⟨sierpinskiSim 0 (sierpinskiVertex 2), ?_, rfl⟩
  exact image_sierpinskiSim_sierpinskiGasket_subset 0
    ⟨sierpinskiVertex 2, sierpinskiVertex_mem_sierpinskiGasket 2, rfl⟩

private lemma two_pow_pred_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity

private lemma centeredHausdorffMeasure_le_discreteCenteredUpperBound {k : ℕ} (hk : 4 ≤ k)
    {x : EuclideanSpace ℝ (Fin 2)} (hxS : x ∈ sierpinskiGasket)
    {d : ℝ} (hd_lo : Real.sqrt 3 / 16 ≤ d)
    (hμ_pos : 0 < (sierpinskiApproxMeasure k (Metric.closedBall x (d - (1 / 2 : ℝ) ^ k))).toReal) :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      discreteCenteredUpperBound k x d := by
  have hk1 : 1 ≤ k := by omega
  have h1 : (1 / 2 : ℝ) ^ k < Real.sqrt 3 / 16 := by
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk
    have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
    linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
  have hd_gt : (1 / 2 : ℝ) ^ k < d := lt_of_lt_of_le h1 hd_lo
  have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
  have hle_approx := sierpinskiMeasure_closedBall_ge_approx hk1 x hd_gt
  have hμ_approx_pos :
      0 < sierpinskiApproxMeasure k (Metric.closedBall x (d - (1 / 2 : ℝ) ^ k)) := by
    by_contra h0
    have hz : sierpinskiApproxMeasure k (Metric.closedBall x (d - (1 / 2 : ℝ) ^ k)) = 0 :=
      le_antisymm (not_lt.mp h0) bot_le
    rw [hz, ENNReal.toReal_zero] at hμ_pos
    exact lt_irrefl 0 hμ_pos
  have hμ_meas_pos : 0 < sierpinskiMeasure (Metric.closedBall x d) :=
    lt_of_lt_of_le hμ_approx_pos hle_approx
  have hμ_meas_toReal :
      (sierpinskiApproxMeasure k (Metric.closedBall x (d - (1 / 2 : ℝ) ^ k))).toReal ≤
        (sierpinskiMeasure (Metric.closedBall x d)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) hle_approx
  have hCs_le : centeredHausdorffMeasure sierpinskiDim sierpinskiGasket ≤
      (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹ := by
    rw [centeredHausdorffMeasure_sierpinskiGasket_eq_iInf]
    exact (iInf₂_le d hd_pos).trans'
      (iInf_le (fun z : sierpinskiGasket ↦ ⨅ r > (0 : ℝ),
        (closedBallDensity sierpinskiMeasure sierpinskiDim z.1 r)⁻¹) ⟨x, hxS⟩)
  have hdens_ne_top : (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹ ≠ ⊤ := by
    rw [closedBallDensity_def, ENNReal.inv_div (Or.inr (measure_ne_top _ _))
      (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
        ENNReal.ofReal_ne_top).ne')]
    exact ENNReal.div_ne_top
      (ENNReal.rpow_ne_top_of_nonneg sierpinskiDim_pos.le ENNReal.ofReal_ne_top)
      hμ_meas_pos.ne'
  have hCs_toReal : (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal :=
    ENNReal.toReal_mono hdens_ne_top hCs_le
  have hinv_eq : ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal =
      (2 * d) ^ sierpinskiDim / (sierpinskiMeasure (Metric.closedBall x d)).toReal := by
    rw [closedBallDensity_def, ENNReal.inv_div (Or.inr (measure_ne_top _ _))
      (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
        ENNReal.ofReal_ne_top).ne'),
      ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  refine hCs_toReal.trans ?_
  rw [hinv_eq, discreteCenteredUpperBound_def]
  exact div_le_div_of_nonneg_left (by positivity) hμ_pos hμ_meas_toReal

private lemma table1Point6_mem_approxSet_of_ge {k : ℕ} (hk : 4 ≤ k) :
    table1Point6 ∈ sierpinskiApproxSet k := by
  have h4 : table1Point6 ∈ sierpinskiApproxSet 4 := by
    rw [sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 4), Set.mem_iUnion₂]
    refine ⟨[0, 1, 0], ?_, sierpinskiVertex 2, ⟨2, rfl⟩, rfl⟩
    rw [mem_sierpinskiWordsFinset_iff]; rfl
  exact sierpinskiApproxSet_mono (by norm_num : 1 ≤ 4) hk h4

private lemma rpow_24727_15601_bounds {q p2exp rq_lo rq_den r_lo r_hi : ℕ}
    (hq : 0 < q) (hrq_den : 0 < rq_den)
    (hsq_lo : rq_lo * rq_lo ≤ q * (rq_den * rq_den))
    (hpow_lo :
      natPowAux r_lo 15 15601 * (rq_den * 2 ^ p2exp) * natPowAux (2 ^ (2 * p2exp)) 15 12363 ≤
        natPowAux q 15 12363 * rq_lo * natPowAux 10000000000 15 15601)
    (hpow_hi :
      natPowAux q 16 25254 * natPowAux 10000000000 16 31867 ≤
        natPowAux r_hi 16 31867 * natPowAux (2 ^ (2 * p2exp)) 16 25254)
    (hx_lt1 : Real.sqrt q / (2 ^ p2exp : ℝ) ≤ 1) :
    (r_lo : ℝ) / 10000000000 ≤ (Real.sqrt q / (2 ^ p2exp : ℝ)) ^ sierpinskiDim ∧
      (Real.sqrt q / (2 ^ p2exp : ℝ)) ^ sierpinskiDim ≤ (r_hi : ℝ) / 10000000000 := by
  let x : ℝ := Real.sqrt q / (2 ^ p2exp : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_sq : x ^ 2 = (q : ℝ) / ((2 ^ (2 * p2exp) : ℕ) : ℝ) := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm p2exp 2]
    push_cast; rfl
  have hrq_le : (rq_lo : ℝ) / rq_den ≤ Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : ((rq_lo * rq_lo : ℕ) : ℝ) ≤ ((q * (rq_den * rq_den) : ℕ) : ℝ) := by exact_mod_cast hsq_lo
    push_cast at this; linarith
  have hx_lb : (rq_lo : ℝ) / ((rq_den : ℝ) * 2 ^ p2exp) ≤ x := by
    dsimp [x]
    rw [← div_div]
    exact div_le_div_of_nonneg_right hrq_le (by positivity)
  constructor
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt1 sierpinskiDim_lt_24727_15601.le
    rw [natPowAux_eq_pow _ 15 15601 (by decide), natPowAux_eq_pow _ 15 12363 (by decide),
      natPowAux_eq_pow _ 15 12363 (by decide), natPowAux_eq_pow _ 15 15601 (by decide)]
      at hpow_lo
    have hR : (r_lo : ℝ) ^ 15601 * ((rq_den : ℝ) * 2 ^ p2exp) *
        ((2 ^ (2 * p2exp) : ℕ) : ℝ) ^ 12363 ≤
        (q : ℝ) ^ 12363 * (rq_lo : ℝ) * (10000000000 : ℝ) ^ 15601 := by
      exact_mod_cast hpow_lo
    have hq_lb : ((r_lo : ℝ) / 10000000000) ^ (15601 : ℕ) ≤
        ((q : ℝ) / ((2 ^ (2 * p2exp) : ℕ) : ℝ)) ^ (12363 : ℕ) *
          ((rq_lo : ℝ) / ((rq_den : ℝ) * 2 ^ p2exp)) := by
      rw [div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (r_lo : ℝ) ^ 15601 *
            (((2 ^ (2 * p2exp) : ℕ) : ℝ) ^ 12363 * ((rq_den : ℝ) * 2 ^ p2exp))
          = (r_lo : ℝ) ^ 15601 * ((rq_den : ℝ) * 2 ^ p2exp) *
              ((2 ^ (2 * p2exp) : ℕ) : ℝ) ^ 12363 := by ring
        _ ≤ (q : ℝ) ^ 12363 * (rq_lo : ℝ) * (10000000000 : ℝ) ^ 15601 := hR
    have hev : x ^ (24727 : ℕ) = (x ^ 2) ^ (12363 : ℕ) * x := by
      rw [show (24727 : ℕ) = 2 * 12363 + 1 from rfl, pow_add, pow_mul, pow_one]
    have hpow : ((r_lo : ℝ) / 10000000000) ^ (15601 : ℕ) ≤ x ^ (24727 : ℕ) := by
      calc ((r_lo : ℝ) / 10000000000) ^ (15601 : ℕ)
          ≤ ((q : ℝ) / ((2 ^ (2 * p2exp) : ℕ) : ℝ)) ^ (12363 : ℕ) *
              ((rq_lo : ℝ) / ((rq_den : ℝ) * 2 ^ p2exp)) := hq_lb
        _ ≤ (x ^ 2) ^ (12363 : ℕ) * x := by rw [← hx_sq]; gcongr
        _ = x ^ (24727 : ℕ) := hev.symm
    exact (rat_le_rpow_of_nat (by decide : 0 < 15601) hx_pos hpow).trans h1
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt1 sierpinskiDim_gt_50508_31867.le
    rw [natPowAux_eq_pow _ 16 25254 (by decide), natPowAux_eq_pow _ 16 31867 (by decide),
      natPowAux_eq_pow _ 16 31867 (by decide), natPowAux_eq_pow _ 16 25254 (by decide)]
      at hpow_hi
    have hR : (q : ℝ) ^ 25254 * (10000000000 : ℝ) ^ 31867 ≤
        (r_hi : ℝ) ^ 31867 * ((2 ^ (2 * p2exp) : ℕ) : ℝ) ^ 25254 := by
      exact_mod_cast hpow_hi
    have hev : x ^ (50508 : ℕ) = (x ^ 2) ^ (25254 : ℕ) := by
      rw [show (50508 : ℕ) = 2 * 25254 from rfl, pow_mul]
    have hpow : x ^ (50508 : ℕ) ≤ ((r_hi : ℝ) / 10000000000) ^ (31867 : ℕ) := by
      rw [hev, hx_sq, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact h1.trans (rpow_le_rat_of_nat hx_pos (by decide : 0 < 31867) (by positivity) hpow)

private lemma scaleFactor_bounds {k K_lo K_hi : ℕ} (hk : 5 ≤ k)
    (hpow_lo :
      natPowAux K_lo 15 15601 * natPowAux (2 ^ (k - 5) * 17320508 + 10000000) 15 24727 ≤
        natPowAux (2 ^ (k - 5) * 17320508) 15 24727 * natPowAux 10000000 15 15601)
    (hpow_hi :
      natPowAux (2 ^ (k - 5) * 17320509) 16 50508 * natPowAux 10000000 16 31867 ≤
        natPowAux K_hi 16 31867 * natPowAux (2 ^ (k - 5) * 17320509 + 10000000) 16 50508) :
    (K_lo : ℝ) / 10000000 ≤ discreteCenteredScaleFactor k ∧
      discreteCenteredScaleFactor k ≤ (K_hi : ℝ) / 10000000 := by
  let p : ℝ := (2 : ℝ) ^ (k - 5)
  have hp_pos : 0 < p := by positivity
  have hpow_eq : (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3) = 1 / (p * Real.sqrt 3) := by
    have hk_eq : k - 1 = (k - 5) + 4 := by omega
    rw [hk_eq, pow_add, one_div_pow, one_div_pow]
    dsimp [p]
    have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
    rw [h16]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hp0 : (2 : ℝ) ^ (k - 5) ≠ 0 := by positivity
    field_simp
  rw [discreteCenteredScaleFactor_def, hpow_eq, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity)]
  have hinv_eq : (1 + 1 / (p * Real.sqrt 3))⁻¹ = (p * Real.sqrt 3) / (p * Real.sqrt 3 + 1) := by
    have : 0 < p * Real.sqrt 3 := by positivity
    field_simp
  rw [hinv_eq]
  let b : ℝ := (p * Real.sqrt 3) / (p * Real.sqrt 3 + 1)
  have hb_pos : 0 < b := by positivity
  have hb_lt1 : b < 1 := by dsimp [b]; rw [div_lt_one (by positivity)]; linarith
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hb_lo : ((2 ^ (k - 5) * 17320508 : ℕ) : ℝ) /
      ((2 ^ (k - 5) * 17320508 + 10000000 : ℕ) : ℝ) ≤ b := by
    dsimp [b, p]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hb_hi : b ≤ ((2 ^ (k - 5) * 17320509 : ℕ) : ℝ) /
      ((2 ^ (k - 5) * 17320509 + 10000000 : ℕ) : ℝ) := by
    dsimp [b, p]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  constructor
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hb_pos hb_lt1.le sierpinskiDim_lt_24727_15601.le
    have h2 : (((2 ^ (k - 5) * 17320508 : ℕ) : ℝ) /
          ((2 ^ (k - 5) * 17320508 + 10000000 : ℕ) : ℝ)) ^ (24727 / 15601 : ℝ) ≤
        b ^ (24727 / 15601 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hb_lo (by positivity)
    rw [natPowAux_eq_pow _ 15 15601 (by decide), natPowAux_eq_pow _ 15 24727 (by decide),
      natPowAux_eq_pow _ 15 24727 (by decide), natPowAux_eq_pow _ 15 15601 (by decide)]
      at hpow_lo
    have hR : (K_lo : ℝ) ^ 15601 * ((2 ^ (k - 5) * 17320508 + 10000000 : ℕ) : ℝ) ^ 24727 ≤
        ((2 ^ (k - 5) * 17320508 : ℕ) : ℝ) ^ 24727 * (10000000 : ℝ) ^ 15601 := by
      exact_mod_cast hpow_lo
    have hpow : ((K_lo : ℝ) / 10000000) ^ (15601 : ℕ) ≤
        (((2 ^ (k - 5) * 17320508 : ℕ) : ℝ) /
          ((2 ^ (k - 5) * 17320508 + 10000000 : ℕ) : ℝ)) ^ (24727 : ℕ) := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact (rat_le_rpow_of_nat (by decide : 0 < 15601) (by positivity) hpow).trans (h2.trans h1)
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hb_pos hb_lt1.le sierpinskiDim_gt_50508_31867.le
    have h2 : b ^ (50508 / 31867 : ℝ) ≤
        (((2 ^ (k - 5) * 17320509 : ℕ) : ℝ) /
          ((2 ^ (k - 5) * 17320509 + 10000000 : ℕ) : ℝ)) ^ (50508 / 31867 : ℝ) :=
      Real.rpow_le_rpow hb_pos.le hb_hi (by positivity)
    rw [natPowAux_eq_pow _ 16 50508 (by decide), natPowAux_eq_pow _ 16 31867 (by decide),
      natPowAux_eq_pow _ 16 31867 (by decide), natPowAux_eq_pow _ 16 50508 (by decide)]
      at hpow_hi
    have hR : ((2 ^ (k - 5) * 17320509 : ℕ) : ℝ) ^ 50508 * (10000000 : ℝ) ^ 31867 ≤
        (K_hi : ℝ) ^ 31867 * ((2 ^ (k - 5) * 17320509 + 10000000 : ℕ) : ℝ) ^ 50508 := by
      exact_mod_cast hpow_hi
    have hpow : (((2 ^ (k - 5) * 17320509 : ℕ) : ℝ) /
          ((2 ^ (k - 5) * 17320509 + 10000000 : ℕ) : ℝ)) ^ (50508 : ℕ) ≤
        ((K_hi : ℝ) / 10000000) ^ (31867 : ℕ) := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact h1.trans (h2.trans (rpow_le_rat_of_nat (by positivity) (by decide : 0 < 31867)
      (by positivity) hpow))

private lemma table1_candidate_spec
    {k M fuel q a b cnt cntSub rHi nLo nHi : ℕ}
    {d : ℝ} (hd : d = Real.sqrt q / (2 ^ (k - 1) : ℝ))
    (hk : 5 ≤ k) (hM : M = 2 ^ (k - 1)) (hfuel : fuel = k - 1)
    (hq : 0 < q) (hcnt : 0 < cnt) (hcntSub : 0 < cntSub)
    (w : Word (Fin 3)) (j : Fin 3)
    (hw_len : w.length = fuel)
    (hy_tri : wordMap sierpinskiSim w (sierpinskiVertex j) =
      triPt ((a : ℝ) / (2 : ℝ) ^ (k - 1)) ((b : ℝ) / (2 : ℝ) ^ (k - 1)))
    (hdiff : natTriSqDiff (2 ^ (k - 3)) (2 ^ (k - 4)) a b = q)
    (hr_ge_lo : 3 * M ^ 2 ≤ 256 * q)
    (hr_le_rHi : q ≤ rHi * rHi)
    (hd_le_hi : Real.sqrt q / (2 ^ (k - 1) : ℝ) ≤
      Real.sqrt 3 / 8 + (1 / 2 : ℝ) ^ (k - 1))
    (hsub_lo : (nLo : ℝ) / 10000000 ≤
      Real.sqrt q / (2 ^ (k - 1) : ℝ) - (1 / 2 : ℝ) ^ k)
    (hsub_hi : Real.sqrt q / (2 ^ (k - 1) : ℝ) - (1 / 2 : ℝ) ^ k ≤
      (nHi : ℝ) / 10000000)
    (hmeas_cnt : approxTipCountSq 2 1 8 q (M * M) rHi M fuel 0 0 1 = cnt)
    (hmeas_lo : approxTipCountSq 2 1 8 (nLo * nLo) (10000000 * 10000000)
      nLo 10000000 fuel 0 0 1 = cntSub)
    (hmeas_hi : approxTipCountSq 2 1 8 (nHi * nHi) (10000000 * 10000000)
      nHi 10000000 fuel 0 0 1 = cntSub) :
    (table1Point6, d) ∈ discreteCenteredCandidates k ∧
      sierpinskiApproxMeasure k (Metric.closedBall table1Point6 d) =
        ENNReal.ofReal ((cnt : ℝ) * (1 / 3 : ℝ) ^ k) ∧
      ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim table1Point6 d)⁻¹).toReal =
        ((3 : ℝ) ^ k / cnt) * (Real.sqrt q / (2 ^ (k - 2) : ℝ)) ^ sierpinskiDim ∧
      discreteCenteredApprox k ≤
        ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim table1Point6 d)⁻¹).toReal ∧
      discreteCenteredUpperBound k table1Point6 d =
        ((3 : ℝ) ^ k / cntSub) * (Real.sqrt q / (2 ^ (k - 2) : ℝ)) ^ sierpinskiDim ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound k table1Point6 d := by
  have hk4 : 4 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hd_pos : 0 < d := by rw [hd]; positivity
  have hd_sq : d ^ 2 = (q : ℝ) / ((M * M : ℕ) : ℝ) := by
    rw [hd, div_pow, Real.sq_sqrt (by positivity), hM]
    push_cast; ring
  have h2d : 2 * d = Real.sqrt q / (2 ^ (k - 2) : ℝ) := by
    rw [hd]
    have hpow : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow]; ring
  have hx_tri : table1Point6 = triPt (((2 : ℕ) : ℝ) / (8 : ℕ)) (((1 : ℕ) : ℝ) / (8 : ℕ)) := by
    rw [table1Point6_eq_triPt]; norm_num
  have hd_ge_lo : Real.sqrt 3 / 16 ≤ d := by
    rw [hd, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (Real.sqrt 3 * (2 : ℝ) ^ (k - 1)) ^ 2 ≤ (16 * Real.sqrt q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      have hR : (3 * (M ^ 2 : ℕ) : ℝ) ≤ 256 * q := by exact_mod_cast hr_ge_lo
      rw [hM] at hR
      push_cast at hR
      linarith
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg q, two_pow_pred_pos k]
  have hmem_cand : (table1Point6, d) ∈ discreteCenteredCandidates k := by
    let y : EuclideanSpace ℝ (Fin 2) := wordMap sierpinskiSim w (sierpinskiVertex j)
    have hy_approx : y ∈ sierpinskiApproxSet k := by
      rw [sierpinskiApproxSet_eq_iUnion_wordMap hk1, Set.mem_iUnion₂]
      refine ⟨w, ?_, sierpinskiVertex j, ⟨j, rfl⟩, rfl⟩
      rw [mem_sierpinskiWordsFinset_iff, hw_len, hfuel]
    have hx_tri_k : table1Point6 =
        triPt (((2 ^ (k - 3) : ℕ) : ℝ) / (2 : ℝ) ^ (k - 1))
          (((2 ^ (k - 4) : ℕ) : ℝ) / (2 : ℝ) ^ (k - 1)) := by
      rw [table1Point6_eq_triPt]
      have h1 : k - 1 = (k - 3) + 2 := by omega
      have h2 : k - 1 = (k - 4) + 3 := by omega
      have h2_2 : (2 : ℝ) ^ 2 = 4 := by norm_num
      have h2_3 : (2 : ℝ) ^ 3 = 8 := by norm_num
      push_cast; congr 1
      · rw [h1, pow_add, h2_2]; field_simp; ring
      · rw [h2, pow_add, h2_3]; field_simp; ring
    have hdist : dist y table1Point6 = d := by
      have hsq : dist y table1Point6 ^ 2 = d ^ 2 := by
        rw [hx_tri_k]
        dsimp [y]
        rw [hy_tri, dist_sq_triPt, hd_sq, hM]
        have hdiffR : ((q : ℕ) : ℝ) =
            ((a : ℝ) - (2 ^ (k - 3) : ℕ)) ^ 2 +
              ((a : ℝ) - (2 ^ (k - 3) : ℕ)) * ((b : ℝ) - (2 ^ (k - 4) : ℕ)) +
              ((b : ℝ) - (2 ^ (k - 4) : ℕ)) ^ 2 := by
          rw [← hdiff, natTriSqDiff_eq_real]
        push_cast at hdiffR ⊢
        rw [hdiffR]
        have hp : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        field_simp
      have hs := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hd_pos.le] at hs
    classical
    simp only [discreteCenteredCandidates_def, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product]
    refine ⟨⟨(table1Point6, y), ⟨⟨table1Point6_mem_approxSet_of_ge hk4,
      table1Point6_mem_cylinder01⟩, hy_approx⟩, Prod.ext rfl hdist⟩, hd_ge_lo,
      by rw [hd]; exact hd_le_hi⟩
  have hk_eq : k = fuel + 1 := by omega
  have hmeas_ball : sierpinskiApproxMeasure k (Metric.closedBall table1Point6 d) =
      ENNReal.ofReal ((cnt : ℝ) * (1 / 3 : ℝ) ^ k) := by
    conv_lhs => rw [hk_eq]
    rw [sierpinskiApproxMeasure_eq_wordTipSum fuel Metric.isClosed_closedBall.measurableSet]
    have hle : d ≤ ((rHi : ℕ) : ℝ) / (M : ℝ) := by
      rw [hd, hM]
      push_cast
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hr_le_rHi
    have hcnt_eq := approxTipCountSq_eq_wordTipSum (cu := 2) (cv := 1) (cd := 8)
      (r := d) (rSqN := q) (rSqD := M * M)
      (rHiN := rHi) (rHiD := M)
      (by decide) (by positivity) hM_pos hd_pos.le hd_sq hle fuel []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt_eq
    rw [hmeas_cnt, ← hx_tri] at hcnt_eq
    rw [← hcnt_eq, ← hk_eq]
  have hinv_eq :
      ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim table1Point6 d)⁻¹).toReal =
        ((3 : ℝ) ^ k / cnt) * (Real.sqrt q / (2 ^ (k - 2) : ℝ)) ^ sierpinskiDim := by
    rw [inv_closedBallDensity_approx_eq_div_local hk1 table1Point6 hd_pos,
      hmeas_ball, ENNReal.toReal_ofReal (by positivity), h2d]
    rw [one_div, inv_pow]
    field_simp
  have happrox_le : discreteCenteredApprox k ≤
      ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim table1Point6 d)⁻¹).toReal := by
    have hne := discreteCenteredCandidates_nonempty hk4
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.inf'_le _ hmem_cand
  have hmeas_sub_lo : sierpinskiApproxMeasure k
      (Metric.closedBall table1Point6 (((nLo : ℕ) : ℝ) / (10000000 : ℕ))) =
      ENNReal.ofReal ((cntSub : ℝ) * (1 / 3 : ℝ) ^ k) := by
    conv_lhs => rw [hk_eq]
    rw [sierpinskiApproxMeasure_eq_wordTipSum fuel Metric.isClosed_closedBall.measurableSet]
    have hcnt_eq := approxTipCountSq_eq_wordTipSum (cu := 2) (cv := 1) (cd := 8)
      (r := ((nLo : ℕ) : ℝ) / (10000000 : ℕ))
      (rSqN := nLo * nLo) (rSqD := 10000000 * 10000000)
      (rHiN := nLo) (rHiD := 10000000)
      (by decide) (by decide) (by decide) (by positivity)
      (by push_cast; ring) le_rfl fuel []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt_eq
    rw [hmeas_lo, ← hx_tri] at hcnt_eq
    rw [← hcnt_eq, ← hk_eq]
  have hmeas_sub_hi : sierpinskiApproxMeasure k
      (Metric.closedBall table1Point6 (((nHi : ℕ) : ℝ) / (10000000 : ℕ))) =
      ENNReal.ofReal ((cntSub : ℝ) * (1 / 3 : ℝ) ^ k) := by
    conv_lhs => rw [hk_eq]
    rw [sierpinskiApproxMeasure_eq_wordTipSum fuel Metric.isClosed_closedBall.measurableSet]
    have hcnt_eq := approxTipCountSq_eq_wordTipSum (cu := 2) (cv := 1) (cd := 8)
      (r := ((nHi : ℕ) : ℝ) / (10000000 : ℕ))
      (rSqN := nHi * nHi) (rSqD := 10000000 * 10000000)
      (rHiN := nHi) (rHiD := 10000000)
      (by decide) (by decide) (by decide) (by positivity)
      (by push_cast; ring) le_rfl fuel []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt_eq
    rw [hmeas_hi, ← hx_tri] at hcnt_eq
    rw [← hcnt_eq, ← hk_eq]
  have hmeas_sub : sierpinskiApproxMeasure k
      (Metric.closedBall table1Point6 (d - (1 / 2 : ℝ) ^ k)) =
      ENNReal.ofReal ((cntSub : ℝ) * (1 / 3 : ℝ) ^ k) := by
    refine le_antisymm
      ((measure_mono (Metric.closedBall_subset_closedBall (by simpa [hd] using hsub_hi))).trans_eq
        hmeas_sub_hi)
      (hmeas_sub_lo.symm.trans_le
        (measure_mono (Metric.closedBall_subset_closedBall (by simpa [hd] using hsub_lo))))
  have hsup_eq : discreteCenteredUpperBound k table1Point6 d =
      ((3 : ℝ) ^ k / cntSub) * (Real.sqrt q / (2 ^ (k - 2) : ℝ)) ^ sierpinskiDim := by
    rw [discreteCenteredUpperBound_def, hmeas_sub, ENNReal.toReal_ofReal (by positivity), h2d,
      one_div, inv_pow]
    field_simp
  have hμ_sub_pos :
      0 < (sierpinskiApproxMeasure k
        (Metric.closedBall table1Point6 (d - (1 / 2 : ℝ) ^ k))).toReal := by
    rw [hmeas_sub, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hCs_le := centeredHausdorffMeasure_le_discreteCenteredUpperBound hk4
    table1Point6_mem_sierpinskiGasket hd_ge_lo hμ_sub_pos
  exact ⟨hmem_cand, hmeas_ball, hinv_eq, happrox_le, hsup_eq, hCs_le⟩

end Table1K8To14Infrastructure

section SharedRadiusRpowBounds

private lemma rpow_two_d_8_9_bounds :
    (1401023817 / 10000000000 : ℝ) ≤ (Real.sqrt 343 / 64) ^ sierpinskiDim ∧
      (Real.sqrt 343 / 64) ^ sierpinskiDim ≤ (1401023843 / 10000000000 : ℝ) := by
  have h := rpow_24727_15601_bounds (q := 343) (p2exp := 6) (rq_lo := 18520259)
    (rq_den := 1000000) (r_lo := 1401023817) (r_hi := 1401023843)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      have : Real.sqrt 343 ≤ 19 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith)
  rw [show (2 : ℝ) ^ 6 = 64 by norm_num] at h
  exact h

private lemma rpow_two_d_10_bounds :
    (1442138508 / 10000000000 : ℝ) ≤ (Real.sqrt 5692 / 256) ^ sierpinskiDim ∧
      (Real.sqrt 5692 / 256) ^ sierpinskiDim ≤ (1442138527 / 10000000000 : ℝ) := by
  have h := rpow_24727_15601_bounds (q := 5692) (p2exp := 8) (rq_lo := 75445344)
    (rq_den := 1000000) (r_lo := 1442138508) (r_hi := 1442138527)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      have : Real.sqrt 5692 ≤ 76 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith)
  rw [show (2 : ℝ) ^ 8 = 256 by norm_num] at h
  exact h

private lemma rpow_two_d_11_bounds :
    (1414965200 / 10000000000 : ℝ) ≤ (Real.sqrt 22228 / 512) ^ sierpinskiDim ∧
      (Real.sqrt 22228 / 512) ^ sierpinskiDim ≤ (1414965212 / 10000000000 : ℝ) := by
  have h := rpow_24727_15601_bounds (q := 22228) (p2exp := 9) (rq_lo := 149090576)
    (rq_den := 1000000) (r_lo := 1414965200) (r_hi := 1414965212)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      have : Real.sqrt 22228 ≤ 150 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith)
  rw [show (2 : ℝ) ^ 9 = 512 by norm_num] at h
  exact h

private lemma rpow_two_d_12_bounds :
    (1418633968 / 10000000000 : ℝ) ≤ (Real.sqrt 89203 / 1024) ^ sierpinskiDim ∧
      (Real.sqrt 89203 / 1024) ^ sierpinskiDim ≤ (1418633979 / 10000000000 : ℝ) := by
  have h := rpow_24727_15601_bounds (q := 89203) (p2exp := 10) (rq_lo := 298668712)
    (rq_den := 1000000) (r_lo := 1418633968) (r_hi := 1418633979)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      have : Real.sqrt 89203 ≤ 300 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith)
  rw [show (2 : ℝ) ^ 10 = 1024 by norm_num] at h
  exact h

private lemma rpow_two_d_13_14_bounds :
    (1420520967 / 10000000000 : ℝ) ≤ (Real.sqrt 357411 / 2048) ^ sierpinskiDim ∧
      (Real.sqrt 357411 / 2048) ^ sierpinskiDim ≤ (1420520975 / 10000000000 : ℝ) := by
  have h := rpow_24727_15601_bounds (q := 357411) (p2exp := 11) (rq_lo := 597838606)
    (rq_den := 1000000) (r_lo := 1420520967) (r_hi := 1420520975)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by
      have : Real.sqrt 357411 ≤ 600 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith)
  rw [show (2 : ℝ) ^ 11 = 2048 by norm_num] at h
  exact h

end SharedRadiusRpowBounds

section Table1Rows8To14

/-! ### Row $k = 8$: $d_8 = \sqrt{343}/128 \approx 0.144690$ -/

/-- Minimizing radius $d_8 = \sqrt{343} / 128 \approx 0.144690$ for Table 1 ($k = 8$). -/
@[expose]
noncomputable def table1Radius8 : ℝ := Real.sqrt 343 / 128

private lemma approxTipCountSq_k8_val :
    approxTipCountSq 2 1 8 343 (128 * 128) 19 128 7 0 0 1 = 920 := rfl

private lemma approxTipCountSq_k8_sub_lo :
    approxTipCountSq 2 1 8 (1407832 * 1407832) (10000000 * 10000000)
      1407832 10000000 7 0 0 1 = 860 := rfl

private lemma approxTipCountSq_k8_sub_hi :
    approxTipCountSq 2 1 8 (1407833 * 1407833) (10000000 * 10000000)
      1407833 10000000 7 0 0 1 = 860 := rfl

private lemma k8_witness_tri :
    wordMap sierpinskiSim [0, 0, 2, 1, 1, 0, 2] (sierpinskiVertex 1) =
      triPt ((13 : ℝ) / (2 : ℝ) ^ (8 - 1)) ((17 : ℝ) / (2 : ℝ) ^ (8 - 1)) := by
  have hwc : wordCoord [0, 0, 2, 1, 1, 0, 2] = (12, 17) := rfl
  have hlen : ([0, 0, 2, 1, 1, 0, 2] : Word (Fin 3)).length = 7 := rfl
  rw [← triPt_one_zero, wordMap_triPt, hwc, hlen]; norm_num

private lemma k8_spec_raw :
    (table1Point6, table1Radius8) ∈ discreteCenteredCandidates 8 ∧
      sierpinskiApproxMeasure 8 (Metric.closedBall table1Point6 table1Radius8) =
        ENNReal.ofReal ((920 : ℝ) * (1 / 3 : ℝ) ^ 8) ∧
      ((closedBallDensity (sierpinskiApproxMeasure 8) sierpinskiDim
        table1Point6 table1Radius8)⁻¹).toReal =
        (6561 / 920 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim ∧
      discreteCenteredApprox 8 ≤
        ((closedBallDensity (sierpinskiApproxMeasure 8) sierpinskiDim
          table1Point6 table1Radius8)⁻¹).toReal ∧
      discreteCenteredUpperBound 8 table1Point6 table1Radius8 =
        (6561 / 860 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 8 table1Point6 table1Radius8 := by
  have hrt343_lo : (18520259 / 1000000 : ℝ) ≤ Real.sqrt 343 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hrt343_hi : Real.sqrt 343 ≤ (18520260 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := table1_candidate_spec
    (d := table1Radius8) (by dsimp [table1Radius8]; norm_num)
    (k := 8) (M := 128) (fuel := 7) (q := 343)
    (a := 13) (b := 17) (cnt := 920) (cntSub := 860) (rHi := 19)
    (nLo := 1407832) (nHi := 1407833)
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    [0, 0, 2, 1, 1, 0, 2] 1 rfl k8_witness_tri (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    approxTipCountSq_k8_val approxTipCountSq_k8_sub_lo approxTipCountSq_k8_sub_hi
  refine ⟨h1, ?_, ?_, h4, ?_, h6⟩
  · rw [h2]; norm_num
  · rw [h3, show (2 : ℝ) ^ (8 - 2) = 64 by norm_num, show (3 : ℝ) ^ 8 = 6561 by norm_num]
    push_cast; rfl
  · rw [h5, show (2 : ℝ) ^ (8 - 2) = 64 by norm_num, show (3 : ℝ) ^ 8 = 6561 by norm_num]
    push_cast; rfl

theorem table1Radius8_bounds :
    (144689 / 1000000 : ℝ) ≤ table1Radius8 ∧ table1Radius8 ≤ (144690 / 1000000 : ℝ) := by
  have h1 : (18520259 / 1000000 : ℝ) ≤ Real.sqrt 343 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 343 ≤ (18520260 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  dsimp [table1Radius8]; constructor <;> linarith

theorem table1_k8_candidate_mem :
    (table1Point6, table1Radius8) ∈ discreteCenteredCandidates 8 := k8_spec_raw.1

theorem table1_k8_invDensity_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 8) sierpinskiDim
      table1Point6 table1Radius8)⁻¹).toReal =
      (6561 / 920 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim := k8_spec_raw.2.2.1

theorem table1_k8_invDensity_bounds :
    (999143 / 1000000 : ℝ) ≤
        ((closedBallDensity (sierpinskiApproxMeasure 8) sierpinskiDim
          table1Point6 table1Radius8)⁻¹).toReal ∧
      ((closedBallDensity (sierpinskiApproxMeasure 8) sierpinskiDim
          table1Point6 table1Radius8)⁻¹).toReal ≤ (999144 / 1000000 : ℝ) := by
  rw [table1_k8_invDensity_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_8_9_bounds
  constructor <;> linarith

theorem discreteCenteredApprox_8_le :
    discreteCenteredApprox 8 ≤ (999144 / 1000000 : ℝ) :=
  k8_spec_raw.2.2.2.1.trans table1_k8_invDensity_bounds.2

theorem discreteCenteredUpperBound_8_eq :
    discreteCenteredUpperBound 8 table1Point6 table1Radius8 =
      (6561 / 860 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim := k8_spec_raw.2.2.2.2.1

theorem discreteCenteredUpperBound_8_bounds :
    (1068850 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 8 table1Point6 table1Radius8 ∧
      discreteCenteredUpperBound 8 table1Point6 table1Radius8 ≤ (1068851 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_8_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_8_9_bounds
  constructor <;> linarith

theorem centeredHausdorffMeasure_sierpinskiGasket_le_table1_k8 :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      discreteCenteredUpperBound 8 table1Point6 table1Radius8 := k8_spec_raw.2.2.2.2.2

theorem table1_k8_scaled_invDensity_bounds :
    (894667 / 1000000 : ℝ) ≤ discreteCenteredScaleFactor 8 *
        ((closedBallDensity (sierpinskiApproxMeasure 8) sierpinskiDim
          table1Point6 table1Radius8)⁻¹).toReal ∧
      discreteCenteredScaleFactor 8 *
        ((closedBallDensity (sierpinskiApproxMeasure 8) sierpinskiDim
          table1Point6 table1Radius8)⁻¹).toReal ≤ (894668 / 1000000 : ℝ) := by
  obtain ⟨hK_lo, hK_hi⟩ := scaleFactor_bounds (k := 8) (K_lo := 8954349) (K_hi := 8954350)
    (by decide) (by decide) (by decide)
  rw [table1_k8_invDensity_eq]
  obtain ⟨hr_lo, hr_hi⟩ := rpow_two_d_8_9_bounds
  have h1 : (9991431 / 10000000 : ℝ) ≤ (6561 / 920 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim := by
    linarith
  have h2 : (6561 / 920 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim ≤ (9991433 / 10000000 : ℝ) := by
    linarith
  constructor <;> nlinarith

/-! ### Row $k = 9$: $d_9 = \sqrt{1372}/256 = d_8 \approx 0.144690$ -/

/-- Minimizing radius $d_9 = \sqrt{1372} / 256 \approx 0.144690$ for Table 1 ($k = 9$). -/
@[expose]
noncomputable def table1Radius9 : ℝ := Real.sqrt 1372 / 256

private lemma approxTipCountSq_k9_val :
    approxTipCountSq 2 1 8 1372 (256 * 256) 38 256 8 0 0 1 = 2756 := rfl

private lemma approxTipCountSq_k9_sub_lo :
    approxTipCountSq 2 1 8 (1427363 * 1427363) (10000000 * 10000000)
      1427363 10000000 8 0 0 1 = 2664 := rfl

private lemma approxTipCountSq_k9_sub_hi :
    approxTipCountSq 2 1 8 (1427364 * 1427364) (10000000 * 10000000)
      1427364 10000000 8 0 0 1 = 2664 := rfl

private lemma k9_witness_tri :
    wordMap sierpinskiSim [0, 0, 2, 1, 1, 0, 2, 1] (sierpinskiVertex 1) =
      triPt ((26 : ℝ) / (2 : ℝ) ^ (9 - 1)) ((34 : ℝ) / (2 : ℝ) ^ (9 - 1)) := by
  have hwc : wordCoord [0, 0, 2, 1, 1, 0, 2, 1] = (25, 34) := rfl
  have hlen : ([0, 0, 2, 1, 1, 0, 2, 1] : Word (Fin 3)).length = 8 := rfl
  rw [← triPt_one_zero, wordMap_triPt, hwc, hlen]; norm_num

private lemma sqrt1372_div_128_eq :
    Real.sqrt 1372 / 128 = Real.sqrt 343 / 64 := by
  rw [show (1372 : ℝ) = 2 ^ 2 * 343 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

private lemma k9_spec_raw :
    (table1Point6, table1Radius9) ∈ discreteCenteredCandidates 9 ∧
      sierpinskiApproxMeasure 9 (Metric.closedBall table1Point6 table1Radius9) =
        ENNReal.ofReal ((2756 : ℝ) * (1 / 3 : ℝ) ^ 9) ∧
      ((closedBallDensity (sierpinskiApproxMeasure 9) sierpinskiDim
        table1Point6 table1Radius9)⁻¹).toReal =
        (19683 / 2756 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim ∧
      discreteCenteredApprox 9 ≤
        ((closedBallDensity (sierpinskiApproxMeasure 9) sierpinskiDim
          table1Point6 table1Radius9)⁻¹).toReal ∧
      discreteCenteredUpperBound 9 table1Point6 table1Radius9 =
        (19683 / 2664 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 9 table1Point6 table1Radius9 := by
  have hrt_lo : (3704051835 / 100000000 : ℝ) ≤ Real.sqrt 1372 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hrt_hi : Real.sqrt 1372 ≤ (3704051836 / 100000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := table1_candidate_spec
    (d := table1Radius9) (by dsimp [table1Radius9]; norm_num)
    (k := 9) (M := 256) (fuel := 8) (q := 1372)
    (a := 26) (b := 34) (cnt := 2756) (cntSub := 2664) (rHi := 38)
    (nLo := 1427363) (nHi := 1427364)
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    [0, 0, 2, 1, 1, 0, 2, 1] 1 rfl k9_witness_tri (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    approxTipCountSq_k9_val approxTipCountSq_k9_sub_lo approxTipCountSq_k9_sub_hi
  refine ⟨h1, ?_, ?_, h4, ?_, h6⟩
  · rw [h2]; norm_num
  · rw [h3, show (2 : ℝ) ^ (9 - 2) = 128 by norm_num, show (3 : ℝ) ^ 9 = 19683 by norm_num]
    push_cast; rw [sqrt1372_div_128_eq]
  · rw [h5, show (2 : ℝ) ^ (9 - 2) = 128 by norm_num, show (3 : ℝ) ^ 9 = 19683 by norm_num]
    push_cast; rw [sqrt1372_div_128_eq]

theorem table1_k9_candidate_mem :
    (table1Point6, table1Radius9) ∈ discreteCenteredCandidates 9 := k9_spec_raw.1

theorem table1_k9_invDensity_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 9) sierpinskiDim
      table1Point6 table1Radius9)⁻¹).toReal =
      (19683 / 2756 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim := k9_spec_raw.2.2.1

theorem table1_k9_invDensity_bounds :
    (1000593 / 1000000 : ℝ) ≤
        ((closedBallDensity (sierpinskiApproxMeasure 9) sierpinskiDim
          table1Point6 table1Radius9)⁻¹).toReal ∧
      ((closedBallDensity (sierpinskiApproxMeasure 9) sierpinskiDim
          table1Point6 table1Radius9)⁻¹).toReal ≤ (1000594 / 1000000 : ℝ) := by
  rw [table1_k9_invDensity_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_8_9_bounds
  constructor <;> linarith

theorem discreteCenteredApprox_9_le :
    discreteCenteredApprox 9 ≤ (1000594 / 1000000 : ℝ) :=
  k9_spec_raw.2.2.2.1.trans table1_k9_invDensity_bounds.2

theorem discreteCenteredUpperBound_9_eq :
    discreteCenteredUpperBound 9 table1Point6 table1Radius9 =
      (19683 / 2664 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim := k9_spec_raw.2.2.2.2.1

theorem discreteCenteredUpperBound_9_bounds :
    (1035148 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 9 table1Point6 table1Radius9 ∧
      discreteCenteredUpperBound 9 table1Point6 table1Radius9 ≤ (1035149 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_9_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_8_9_bounds
  constructor <;> linarith

theorem centeredHausdorffMeasure_sierpinskiGasket_le_table1_k9 :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      discreteCenteredUpperBound 9 table1Point6 table1Radius9 := k9_spec_raw.2.2.2.2.2

theorem table1_k9_scaled_invDensity_bounds :
    (945925 / 1000000 : ℝ) ≤ discreteCenteredScaleFactor 9 *
        ((closedBallDensity (sierpinskiApproxMeasure 9) sierpinskiDim
          table1Point6 table1Radius9)⁻¹).toReal ∧
      discreteCenteredScaleFactor 9 *
        ((closedBallDensity (sierpinskiApproxMeasure 9) sierpinskiDim
          table1Point6 table1Radius9)⁻¹).toReal ≤ (945926 / 1000000 : ℝ) := by
  obtain ⟨hK_lo, hK_hi⟩ := scaleFactor_bounds (k := 9) (K_lo := 9453645) (K_hi := 9453646)
    (by decide) (by decide) (by decide)
  rw [table1_k9_invDensity_eq]
  obtain ⟨hr_lo, hr_hi⟩ := rpow_two_d_8_9_bounds
  have h1 : (10005933 / 10000000 : ℝ) ≤
      (19683 / 2756 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim := by linarith
  have h2 : (19683 / 2756 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim ≤
      (10005935 / 10000000 : ℝ) := by linarith
  constructor <;> nlinarith

/-! ### Row $k = 10$: $d_{10} = \sqrt{5692}/512 \approx 0.147354$ -/

/-- Minimizing radius $d_{10} = \sqrt{5692} / 512 \approx 0.147354$ for Table 1 ($k = 10$). -/
@[expose]
noncomputable def table1Radius10 : ℝ := Real.sqrt 5692 / 512

private lemma approxTipCountSq_k10_val :
    approxTipCountSq 2 1 8 5692 (512 * 512) 76 512 9 0 0 1 = 8484 := rfl

private lemma approxTipCountSq_k10_sub_lo :
    approxTipCountSq 2 1 8 (1463776 * 1463776) (10000000 * 10000000)
      1463776 10000000 9 0 0 1 = 8376 := rfl

private lemma approxTipCountSq_k10_sub_hi :
    approxTipCountSq 2 1 8 (1463777 * 1463777) (10000000 * 10000000)
      1463777 10000000 9 0 0 1 = 8376 := rfl

private lemma k10_witness_tri :
    wordMap sierpinskiSim [0, 0, 1, 2, 0, 2, 0, 2, 1] (sierpinskiVertex 1) =
      triPt ((66 : ℝ) / (2 : ℝ) ^ (10 - 1)) ((42 : ℝ) / (2 : ℝ) ^ (10 - 1)) := by
  have hwc : wordCoord [0, 0, 1, 2, 0, 2, 0, 2, 1] = (65, 42) := rfl
  have hlen : ([0, 0, 1, 2, 0, 2, 0, 2, 1] : Word (Fin 3)).length = 9 := rfl
  rw [← triPt_one_zero, wordMap_triPt, hwc, hlen]; norm_num

private lemma k10_spec_raw :
    (table1Point6, table1Radius10) ∈ discreteCenteredCandidates 10 ∧
      sierpinskiApproxMeasure 10 (Metric.closedBall table1Point6 table1Radius10) =
        ENNReal.ofReal ((8484 : ℝ) * (1 / 3 : ℝ) ^ 10) ∧
      ((closedBallDensity (sierpinskiApproxMeasure 10) sierpinskiDim
        table1Point6 table1Radius10)⁻¹).toReal =
        (59049 / 8484 : ℝ) * (Real.sqrt 5692 / 256) ^ sierpinskiDim ∧
      discreteCenteredApprox 10 ≤
        ((closedBallDensity (sierpinskiApproxMeasure 10) sierpinskiDim
          table1Point6 table1Radius10)⁻¹).toReal ∧
      discreteCenteredUpperBound 10 table1Point6 table1Radius10 =
        (59049 / 8376 : ℝ) * (Real.sqrt 5692 / 256) ^ sierpinskiDim ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 10 table1Point6 table1Radius10 := by
  have hrt_lo : (75445344 / 1000000 : ℝ) ≤ Real.sqrt 5692 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hrt_hi : Real.sqrt 5692 ≤ (75445345 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := table1_candidate_spec
    (d := table1Radius10) (by dsimp [table1Radius10]; norm_num)
    (k := 10) (M := 512) (fuel := 9) (q := 5692)
    (a := 66) (b := 42) (cnt := 8484) (cntSub := 8376) (rHi := 76)
    (nLo := 1463776) (nHi := 1463777)
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    [0, 0, 1, 2, 0, 2, 0, 2, 1] 1 rfl k10_witness_tri (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    approxTipCountSq_k10_val approxTipCountSq_k10_sub_lo approxTipCountSq_k10_sub_hi
  refine ⟨h1, ?_, ?_, h4, ?_, h6⟩
  · rw [h2]; norm_num
  · rw [h3, show (2 : ℝ) ^ (10 - 2) = 256 by norm_num, show (3 : ℝ) ^ 10 = 59049 by norm_num]
    push_cast; rfl
  · rw [h5, show (2 : ℝ) ^ (10 - 2) = 256 by norm_num, show (3 : ℝ) ^ 10 = 59049 by norm_num]
    push_cast; rfl

theorem table1Radius10_bounds :
    (147354 / 1000000 : ℝ) ≤ table1Radius10 ∧ table1Radius10 ≤ (147355 / 1000000 : ℝ) := by
  have h1 : (75445344 / 1000000 : ℝ) ≤ Real.sqrt 5692 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 5692 ≤ (75445345 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  dsimp [table1Radius10]; constructor <;> linarith

theorem table1_k10_candidate_mem :
    (table1Point6, table1Radius10) ∈ discreteCenteredCandidates 10 := k10_spec_raw.1

theorem table1_k10_invDensity_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 10) sierpinskiDim
      table1Point6 table1Radius10)⁻¹).toReal =
      (59049 / 8484 : ℝ) * (Real.sqrt 5692 / 256) ^ sierpinskiDim := k10_spec_raw.2.2.1

theorem table1_k10_invDensity_bounds :
    (1003734 / 1000000 : ℝ) ≤
        ((closedBallDensity (sierpinskiApproxMeasure 10) sierpinskiDim
          table1Point6 table1Radius10)⁻¹).toReal ∧
      ((closedBallDensity (sierpinskiApproxMeasure 10) sierpinskiDim
          table1Point6 table1Radius10)⁻¹).toReal ≤ (1003735 / 1000000 : ℝ) := by
  rw [table1_k10_invDensity_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_10_bounds
  constructor <;> linarith

theorem discreteCenteredApprox_10_le :
    discreteCenteredApprox 10 ≤ (1003735 / 1000000 : ℝ) :=
  k10_spec_raw.2.2.2.1.trans table1_k10_invDensity_bounds.2

theorem discreteCenteredUpperBound_10_eq :
    discreteCenteredUpperBound 10 table1Point6 table1Radius10 =
      (59049 / 8376 : ℝ) * (Real.sqrt 5692 / 256) ^ sierpinskiDim := k10_spec_raw.2.2.2.2.1

theorem discreteCenteredUpperBound_10_bounds :
    (1016676 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 10 table1Point6 table1Radius10 ∧
      discreteCenteredUpperBound 10 table1Point6 table1Radius10 ≤ (1016677 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_10_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_10_bounds
  constructor <;> linarith

theorem centeredHausdorffMeasure_sierpinskiGasket_le_table1_k10 :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      discreteCenteredUpperBound 10 table1Point6 table1Radius10 := k10_spec_raw.2.2.2.2.2

theorem table1_k10_scaled_invDensity_bounds :
    (975686 / 1000000 : ℝ) ≤ discreteCenteredScaleFactor 10 *
        ((closedBallDensity (sierpinskiApproxMeasure 10) sierpinskiDim
          table1Point6 table1Radius10)⁻¹).toReal ∧
      discreteCenteredScaleFactor 10 *
        ((closedBallDensity (sierpinskiApproxMeasure 10) sierpinskiDim
          table1Point6 table1Radius10)⁻¹).toReal ≤ (975687 / 1000000 : ℝ) := by
  obtain ⟨hK_lo, hK_hi⟩ := scaleFactor_bounds (k := 10) (K_lo := 9720565) (K_hi := 9720566)
    (by decide) (by decide) (by decide)
  rw [table1_k10_invDensity_eq]
  obtain ⟨hr_lo, hr_hi⟩ := rpow_two_d_10_bounds
  have h1 : (10037345 / 10000000 : ℝ) ≤
      (59049 / 8484 : ℝ) * (Real.sqrt 5692 / 256) ^ sierpinskiDim := by linarith
  have h2 : (59049 / 8484 : ℝ) * (Real.sqrt 5692 / 256) ^ sierpinskiDim ≤
      (10037347 / 10000000 : ℝ) := by linarith
  constructor <;> nlinarith

/-! ### Row $k = 11$: $d_{11} = \sqrt{22228}/1024 \approx 0.145596$ -/

/-- Minimizing radius $d_{11} = \sqrt{22228} / 1024 \approx 0.145596$ for Table 1 ($k = 11$). -/
@[expose]
noncomputable def table1Radius11 : ℝ := Real.sqrt 22228 / 1024

private lemma approxTipCountSq_k11_val :
    approxTipCountSq 2 1 8 22228 (1024 * 1024) 150 1024 10 0 0 1 = 24952 := rfl

private lemma approxTipCountSq_k11_sub_lo :
    approxTipCountSq 2 1 8 (1451079 * 1451079) (10000000 * 10000000)
      1451079 10000000 10 0 0 1 = 24772 := rfl

private lemma approxTipCountSq_k11_sub_hi :
    approxTipCountSq 2 1 8 (1451080 * 1451080) (10000000 * 10000000)
      1451080 10000000 10 0 0 1 = 24772 := rfl

private lemma k11_witness_tri :
    wordMap sierpinskiSim [0, 0, 2, 1, 1, 0, 1, 2, 2, 0] (sierpinskiVertex 0) =
      triPt ((104 : ℝ) / (2 : ℝ) ^ (11 - 1)) ((134 : ℝ) / (2 : ℝ) ^ (11 - 1)) := by
  have hwc : wordCoord [0, 0, 2, 1, 1, 0, 1, 2, 2, 0] = (104, 134) := rfl
  have hlen : ([0, 0, 2, 1, 1, 0, 1, 2, 2, 0] : Word (Fin 3)).length = 10 := rfl
  rw [← triPt_zero_zero, wordMap_triPt, hwc, hlen]; norm_num

private lemma k11_spec_raw :
    (table1Point6, table1Radius11) ∈ discreteCenteredCandidates 11 ∧
      sierpinskiApproxMeasure 11 (Metric.closedBall table1Point6 table1Radius11) =
        ENNReal.ofReal ((24952 : ℝ) * (1 / 3 : ℝ) ^ 11) ∧
      ((closedBallDensity (sierpinskiApproxMeasure 11) sierpinskiDim
        table1Point6 table1Radius11)⁻¹).toReal =
        (177147 / 24952 : ℝ) * (Real.sqrt 22228 / 512) ^ sierpinskiDim ∧
      discreteCenteredApprox 11 ≤
        ((closedBallDensity (sierpinskiApproxMeasure 11) sierpinskiDim
          table1Point6 table1Radius11)⁻¹).toReal ∧
      discreteCenteredUpperBound 11 table1Point6 table1Radius11 =
        (177147 / 24772 : ℝ) * (Real.sqrt 22228 / 512) ^ sierpinskiDim ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 11 table1Point6 table1Radius11 := by
  have hrt_lo : (149090576 / 1000000 : ℝ) ≤ Real.sqrt 22228 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hrt_hi : Real.sqrt 22228 ≤ (149090577 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := table1_candidate_spec
    (d := table1Radius11) (by dsimp [table1Radius11]; norm_num)
    (k := 11) (M := 1024) (fuel := 10) (q := 22228)
    (a := 104) (b := 134) (cnt := 24952) (cntSub := 24772) (rHi := 150)
    (nLo := 1451079) (nHi := 1451080)
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    [0, 0, 2, 1, 1, 0, 1, 2, 2, 0] 0 rfl k11_witness_tri (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    approxTipCountSq_k11_val approxTipCountSq_k11_sub_lo approxTipCountSq_k11_sub_hi
  refine ⟨h1, ?_, ?_, h4, ?_, h6⟩
  · rw [h2]; norm_num
  · rw [h3, show (2 : ℝ) ^ (11 - 2) = 512 by norm_num, show (3 : ℝ) ^ 11 = 177147 by norm_num]
    push_cast; rfl
  · rw [h5, show (2 : ℝ) ^ (11 - 2) = 512 by norm_num, show (3 : ℝ) ^ 11 = 177147 by norm_num]
    push_cast; rfl

theorem table1Radius11_bounds :
    (145596 / 1000000 : ℝ) ≤ table1Radius11 ∧ table1Radius11 ≤ (145597 / 1000000 : ℝ) := by
  have h1 : (149090576 / 1000000 : ℝ) ≤ Real.sqrt 22228 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 22228 ≤ (149090577 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  dsimp [table1Radius11]; constructor <;> linarith

theorem table1_k11_candidate_mem :
    (table1Point6, table1Radius11) ∈ discreteCenteredCandidates 11 := k11_spec_raw.1

theorem table1_k11_invDensity_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 11) sierpinskiDim
      table1Point6 table1Radius11)⁻¹).toReal =
      (177147 / 24952 : ℝ) * (Real.sqrt 22228 / 512) ^ sierpinskiDim := k11_spec_raw.2.2.1

theorem table1_k11_invDensity_bounds :
    (1004556 / 1000000 : ℝ) ≤
        ((closedBallDensity (sierpinskiApproxMeasure 11) sierpinskiDim
          table1Point6 table1Radius11)⁻¹).toReal ∧
      ((closedBallDensity (sierpinskiApproxMeasure 11) sierpinskiDim
          table1Point6 table1Radius11)⁻¹).toReal ≤ (1004557 / 1000000 : ℝ) := by
  rw [table1_k11_invDensity_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_11_bounds
  constructor <;> linarith

theorem discreteCenteredApprox_11_le :
    discreteCenteredApprox 11 ≤ (1004557 / 1000000 : ℝ) :=
  k11_spec_raw.2.2.2.1.trans table1_k11_invDensity_bounds.2

theorem discreteCenteredUpperBound_11_eq :
    discreteCenteredUpperBound 11 table1Point6 table1Radius11 =
      (177147 / 24772 : ℝ) * (Real.sqrt 22228 / 512) ^ sierpinskiDim := k11_spec_raw.2.2.2.2.1

theorem discreteCenteredUpperBound_11_bounds :
    (1011855 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 11 table1Point6 table1Radius11 ∧
      discreteCenteredUpperBound 11 table1Point6 table1Radius11 ≤ (1011856 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_11_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_11_bounds
  constructor <;> linarith

theorem centeredHausdorffMeasure_sierpinskiGasket_le_table1_k11 :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      discreteCenteredUpperBound 11 table1Point6 table1Radius11 := k11_spec_raw.2.2.2.2.2

theorem table1_k11_scaled_invDensity_bounds :
    (990358 / 1000000 : ℝ) ≤ discreteCenteredScaleFactor 11 *
        ((closedBallDensity (sierpinskiApproxMeasure 11) sierpinskiDim
          table1Point6 table1Radius11)⁻¹).toReal ∧
      discreteCenteredScaleFactor 11 *
        ((closedBallDensity (sierpinskiApproxMeasure 11) sierpinskiDim
          table1Point6 table1Radius11)⁻¹).toReal ≤ (990359 / 1000000 : ℝ) := by
  obtain ⟨hK_lo, hK_hi⟩ := scaleFactor_bounds (k := 11) (K_lo := 9858668) (K_hi := 9858669)
    (by decide) (by decide) (by decide)
  rw [table1_k11_invDensity_eq]
  obtain ⟨hr_lo, hr_hi⟩ := rpow_two_d_11_bounds
  have h1 : (10045561 / 10000000 : ℝ) ≤
      (177147 / 24952 : ℝ) * (Real.sqrt 22228 / 512) ^ sierpinskiDim := by linarith
  have h2 : (177147 / 24952 : ℝ) * (Real.sqrt 22228 / 512) ^ sierpinskiDim ≤
      (10045563 / 10000000 : ℝ) := by linarith
  constructor <;> nlinarith

/-! ### Row $k = 12$: $d_{12} = \sqrt{89203}/2048 \approx 0.145834$ -/

/-- Minimizing radius $d_{12} = \sqrt{89203} / 2048 \approx 0.145834$ for Table 1 ($k = 12$). -/
@[expose]
noncomputable def table1Radius12 : ℝ := Real.sqrt 89203 / 2048

private lemma approxTipCountSq_k12_val :
    approxTipCountSq 2 1 8 89203 (2048 * 2048) 299 2048 11 0 0 1 = 75040 := rfl

private lemma approxTipCountSq_k12_sub_lo :
    approxTipCountSq 2 1 8 (1455901 * 1455901) (10000000 * 10000000)
      1455901 10000000 11 0 0 1 = 74812 := rfl

private lemma approxTipCountSq_k12_sub_hi :
    approxTipCountSq 2 1 8 (1455902 * 1455902) (10000000 * 10000000)
      1455902 10000000 11 0 0 1 = 74812 := rfl

private lemma k12_witness_tri :
    wordMap sierpinskiSim [0, 0, 2, 1, 1, 2, 0, 2, 2, 2, 1] (sierpinskiVertex 0) =
      triPt ((193 : ℝ) / (2 : ℝ) ^ (12 - 1)) ((302 : ℝ) / (2 : ℝ) ^ (12 - 1)) := by
  have hwc : wordCoord [0, 0, 2, 1, 1, 2, 0, 2, 2, 2, 1] = (193, 302) := rfl
  have hlen : ([0, 0, 2, 1, 1, 2, 0, 2, 2, 2, 1] : Word (Fin 3)).length = 11 := rfl
  rw [← triPt_zero_zero, wordMap_triPt, hwc, hlen]; norm_num

private lemma k12_spec_raw :
    (table1Point6, table1Radius12) ∈ discreteCenteredCandidates 12 ∧
      sierpinskiApproxMeasure 12 (Metric.closedBall table1Point6 table1Radius12) =
        ENNReal.ofReal ((75040 : ℝ) * (1 / 3 : ℝ) ^ 12) ∧
      ((closedBallDensity (sierpinskiApproxMeasure 12) sierpinskiDim
        table1Point6 table1Radius12)⁻¹).toReal =
        (531441 / 75040 : ℝ) * (Real.sqrt 89203 / 1024) ^ sierpinskiDim ∧
      discreteCenteredApprox 12 ≤
        ((closedBallDensity (sierpinskiApproxMeasure 12) sierpinskiDim
          table1Point6 table1Radius12)⁻¹).toReal ∧
      discreteCenteredUpperBound 12 table1Point6 table1Radius12 =
        (531441 / 74812 : ℝ) * (Real.sqrt 89203 / 1024) ^ sierpinskiDim ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 12 table1Point6 table1Radius12 := by
  have hrt_lo : (298668712 / 1000000 : ℝ) ≤ Real.sqrt 89203 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hrt_hi : Real.sqrt 89203 ≤ (298668713 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := table1_candidate_spec
    (d := table1Radius12) (by dsimp [table1Radius12]; norm_num)
    (k := 12) (M := 2048) (fuel := 11) (q := 89203)
    (a := 193) (b := 302) (cnt := 75040) (cntSub := 74812) (rHi := 299)
    (nLo := 1455901) (nHi := 1455902)
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    [0, 0, 2, 1, 1, 2, 0, 2, 2, 2, 1] 0 rfl k12_witness_tri (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    approxTipCountSq_k12_val approxTipCountSq_k12_sub_lo approxTipCountSq_k12_sub_hi
  refine ⟨h1, ?_, ?_, h4, ?_, h6⟩
  · rw [h2]; norm_num
  · rw [h3, show (2 : ℝ) ^ (12 - 2) = 1024 by norm_num, show (3 : ℝ) ^ 12 = 531441 by norm_num]
    push_cast; rfl
  · rw [h5, show (2 : ℝ) ^ (12 - 2) = 1024 by norm_num, show (3 : ℝ) ^ 12 = 531441 by norm_num]
    push_cast; rfl

theorem table1Radius12_bounds :
    (145834 / 1000000 : ℝ) ≤ table1Radius12 ∧ table1Radius12 ≤ (145835 / 1000000 : ℝ) := by
  have h1 : (298668712 / 1000000 : ℝ) ≤ Real.sqrt 89203 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 89203 ≤ (298668713 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  dsimp [table1Radius12]; constructor <;> linarith

theorem table1_k12_candidate_mem :
    (table1Point6, table1Radius12) ∈ discreteCenteredCandidates 12 := k12_spec_raw.1

theorem table1_k12_invDensity_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 12) sierpinskiDim
      table1Point6 table1Radius12)⁻¹).toReal =
      (531441 / 75040 : ℝ) * (Real.sqrt 89203 / 1024) ^ sierpinskiDim := k12_spec_raw.2.2.1

theorem table1_k12_invDensity_bounds :
    (1004691 / 1000000 : ℝ) ≤
        ((closedBallDensity (sierpinskiApproxMeasure 12) sierpinskiDim
          table1Point6 table1Radius12)⁻¹).toReal ∧
      ((closedBallDensity (sierpinskiApproxMeasure 12) sierpinskiDim
          table1Point6 table1Radius12)⁻¹).toReal ≤ (1004692 / 1000000 : ℝ) := by
  rw [table1_k12_invDensity_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_12_bounds
  constructor <;> linarith

theorem discreteCenteredApprox_12_le :
    discreteCenteredApprox 12 ≤ (1004692 / 1000000 : ℝ) :=
  k12_spec_raw.2.2.2.1.trans table1_k12_invDensity_bounds.2

theorem discreteCenteredUpperBound_12_eq :
    discreteCenteredUpperBound 12 table1Point6 table1Radius12 =
      (531441 / 74812 : ℝ) * (Real.sqrt 89203 / 1024) ^ sierpinskiDim := k12_spec_raw.2.2.2.2.1

theorem discreteCenteredUpperBound_12_bounds :
    (1007753 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 12 table1Point6 table1Radius12 ∧
      discreteCenteredUpperBound 12 table1Point6 table1Radius12 ≤ (1007754 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_12_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_12_bounds
  constructor <;> linarith

theorem centeredHausdorffMeasure_sierpinskiGasket_le_table1_k12 :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      discreteCenteredUpperBound 12 table1Point6 table1Radius12 := k12_spec_raw.2.2.2.2.2

theorem table1_k12_scaled_invDensity_bounds :
    (997550 / 1000000 : ℝ) ≤ discreteCenteredScaleFactor 12 *
        ((closedBallDensity (sierpinskiApproxMeasure 12) sierpinskiDim
          table1Point6 table1Radius12)⁻¹).toReal ∧
      discreteCenteredScaleFactor 12 *
        ((closedBallDensity (sierpinskiApproxMeasure 12) sierpinskiDim
          table1Point6 table1Radius12)⁻¹).toReal ≤ (997551 / 1000000 : ℝ) := by
  obtain ⟨hK_lo, hK_hi⟩ := scaleFactor_bounds (k := 12) (K_lo := 9928924) (K_hi := 9928925)
    (by decide) (by decide) (by decide)
  rw [table1_k12_invDensity_eq]
  obtain ⟨hr_lo, hr_hi⟩ := rpow_two_d_12_bounds
  have h1 : (10046911 / 10000000 : ℝ) ≤
      (531441 / 75040 : ℝ) * (Real.sqrt 89203 / 1024) ^ sierpinskiDim := by linarith
  have h2 : (531441 / 75040 : ℝ) * (Real.sqrt 89203 / 1024) ^ sierpinskiDim ≤
      (10046913 / 10000000 : ℝ) := by linarith
  constructor <;> nlinarith

/-! ### Row $k = 13$: $d_{13} = \sqrt{357411}/4096 \approx 0.145957$ -/

/-- Minimizing radius $d_{13} = \sqrt{357411} / 4096 \approx 0.145957$ for Table 1 ($k = 13$). -/
@[expose]
noncomputable def table1Radius13 : ℝ := Real.sqrt 357411 / 4096

private lemma approxTipCountSq_k13_val :
    approxTipCountSq 2 1 8 357411 (4096 * 4096) 598 4096 12 0 0 1 = 225380 := rfl

private lemma approxTipCountSq_k13_sub_lo :
    approxTipCountSq 2 1 8 (1458346 * 1458346) (10000000 * 10000000)
      1458346 10000000 12 0 0 1 = 225052 := rfl

private lemma approxTipCountSq_k13_sub_hi :
    approxTipCountSq 2 1 8 (1458347 * 1458347) (10000000 * 10000000)
      1458347 10000000 12 0 0 1 = 225052 := rfl

private lemma k13_witness_tri :
    wordMap sierpinskiSim [0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2] (sierpinskiVertex 1) =
      triPt ((545 : ℝ) / (2 : ℝ) ^ (13 - 1)) ((321 : ℝ) / (2 : ℝ) ^ (13 - 1)) := by
  have hwc : wordCoord [0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2] = (544, 321) := rfl
  have hlen : ([0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2] : Word (Fin 3)).length = 12 := rfl
  rw [← triPt_one_zero, wordMap_triPt, hwc, hlen]; norm_num

private lemma k13_spec_raw :
    (table1Point6, table1Radius13) ∈ discreteCenteredCandidates 13 ∧
      sierpinskiApproxMeasure 13 (Metric.closedBall table1Point6 table1Radius13) =
        ENNReal.ofReal ((225380 : ℝ) * (1 / 3 : ℝ) ^ 13) ∧
      ((closedBallDensity (sierpinskiApproxMeasure 13) sierpinskiDim
        table1Point6 table1Radius13)⁻¹).toReal =
        (1594323 / 225380 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim ∧
      discreteCenteredApprox 13 ≤
        ((closedBallDensity (sierpinskiApproxMeasure 13) sierpinskiDim
          table1Point6 table1Radius13)⁻¹).toReal ∧
      discreteCenteredUpperBound 13 table1Point6 table1Radius13 =
        (1594323 / 225052 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 13 table1Point6 table1Radius13 := by
  have hrt_lo : (597838606 / 1000000 : ℝ) ≤ Real.sqrt 357411 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hrt_hi : Real.sqrt 357411 ≤ (597838607 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := table1_candidate_spec
    (d := table1Radius13) (by dsimp [table1Radius13]; norm_num)
    (k := 13) (M := 4096) (fuel := 12) (q := 357411)
    (a := 545) (b := 321) (cnt := 225380) (cntSub := 225052) (rHi := 598)
    (nLo := 1458346) (nHi := 1458347)
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    [0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2] 1 rfl k13_witness_tri (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    approxTipCountSq_k13_val approxTipCountSq_k13_sub_lo approxTipCountSq_k13_sub_hi
  refine ⟨h1, ?_, ?_, h4, ?_, h6⟩
  · rw [h2]; norm_num
  · rw [h3, show (2 : ℝ) ^ (13 - 2) = 2048 by norm_num, show (3 : ℝ) ^ 13 = 1594323 by norm_num]
    push_cast; rfl
  · rw [h5, show (2 : ℝ) ^ (13 - 2) = 2048 by norm_num, show (3 : ℝ) ^ 13 = 1594323 by norm_num]
    push_cast; rfl

theorem table1Radius13_bounds :
    (145956 / 1000000 : ℝ) ≤ table1Radius13 ∧ table1Radius13 ≤ (145957 / 1000000 : ℝ) := by
  have h1 : (597838606 / 1000000 : ℝ) ≤ Real.sqrt 357411 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 357411 ≤ (597838607 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  dsimp [table1Radius13]; constructor <;> linarith

theorem table1_k13_candidate_mem :
    (table1Point6, table1Radius13) ∈ discreteCenteredCandidates 13 := k13_spec_raw.1

theorem table1_k13_invDensity_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 13) sierpinskiDim
      table1Point6 table1Radius13)⁻¹).toReal =
      (1594323 / 225380 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim := k13_spec_raw.2.2.1

theorem table1_k13_invDensity_bounds :
    (1004867 / 1000000 : ℝ) ≤
        ((closedBallDensity (sierpinskiApproxMeasure 13) sierpinskiDim
          table1Point6 table1Radius13)⁻¹).toReal ∧
      ((closedBallDensity (sierpinskiApproxMeasure 13) sierpinskiDim
          table1Point6 table1Radius13)⁻¹).toReal ≤ (1004868 / 1000000 : ℝ) := by
  rw [table1_k13_invDensity_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_13_14_bounds
  constructor <;> linarith

theorem discreteCenteredApprox_13_le :
    discreteCenteredApprox 13 ≤ (1004868 / 1000000 : ℝ) :=
  k13_spec_raw.2.2.2.1.trans table1_k13_invDensity_bounds.2

theorem discreteCenteredUpperBound_13_eq :
    discreteCenteredUpperBound 13 table1Point6 table1Radius13 =
      (1594323 / 225052 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim := k13_spec_raw.2.2.2.2.1

theorem discreteCenteredUpperBound_13_bounds :
    (1006331 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 13 table1Point6 table1Radius13 ∧
      discreteCenteredUpperBound 13 table1Point6 table1Radius13 ≤ (1006332 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_13_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_13_14_bounds
  constructor <;> linarith

theorem centeredHausdorffMeasure_sierpinskiGasket_le_table1_k13 :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      discreteCenteredUpperBound 13 table1Point6 table1Radius13 := k13_spec_raw.2.2.2.2.2

theorem table1_k13_scaled_invDensity_bounds :
    (1001285 / 1000000 : ℝ) ≤ discreteCenteredScaleFactor 13 *
        ((closedBallDensity (sierpinskiApproxMeasure 13) sierpinskiDim
          table1Point6 table1Radius13)⁻¹).toReal ∧
      discreteCenteredScaleFactor 13 *
        ((closedBallDensity (sierpinskiApproxMeasure 13) sierpinskiDim
          table1Point6 table1Radius13)⁻¹).toReal ≤ (1001286 / 1000000 : ℝ) := by
  obtain ⟨hK_lo, hK_hi⟩ := scaleFactor_bounds (k := 13) (K_lo := 9964358) (K_hi := 9964359)
    (by decide) (by decide) (by decide)
  rw [table1_k13_invDensity_eq]
  obtain ⟨hr_lo, hr_hi⟩ := rpow_two_d_13_14_bounds
  have h1 : (10048670 / 10000000 : ℝ) ≤
      (1594323 / 225380 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim := by linarith
  have h2 : (1594323 / 225380 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim ≤
      (10048671 / 10000000 : ℝ) := by linarith
  constructor <;> nlinarith

/-! ### Row $k = 14$ and Example 16 Product: $d_{14} = \sqrt{1429644}/8192 = d_{13}$ -/

/-- Minimizing radius $d_{14} = \sqrt{1429644} / 8192 \approx 0.145957$ for Table 1 ($k = 14$). -/
@[expose]
noncomputable def table1Radius14 : ℝ := Real.sqrt 1429644 / 8192

private lemma approxTipCountSq_k14_val :
    approxTipCountSq 2 1 8 1429644 (8192 * 8192) 1196 8192 13 0 0 1 = 676116 := rfl

private lemma approxTipCountSq_k14_sub_lo :
    approxTipCountSq 2 1 8 (1458956 * 1458956) (10000000 * 10000000)
      1458956 10000000 13 0 0 1 = 675640 := rfl

private lemma approxTipCountSq_k14_sub_hi :
    approxTipCountSq 2 1 8 (1458957 * 1458957) (10000000 * 10000000)
      1458957 10000000 13 0 0 1 = 675640 := rfl

private lemma k14_witness_tri :
    wordMap sierpinskiSim [0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2, 1] (sierpinskiVertex 1) =
      triPt ((1090 : ℝ) / (2 : ℝ) ^ (14 - 1)) ((642 : ℝ) / (2 : ℝ) ^ (14 - 1)) := by
  have hwc : wordCoord [0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2, 1] = (1089, 642) := rfl
  have hlen : ([0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2, 1] : Word (Fin 3)).length = 13 := rfl
  rw [← triPt_one_zero, wordMap_triPt, hwc, hlen]; norm_num

private lemma sqrt1429644_div_4096_eq :
    Real.sqrt 1429644 / 4096 = Real.sqrt 357411 / 2048 := by
  rw [show (1429644 : ℝ) = 2 ^ 2 * 357411 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

private lemma k14_spec_raw :
    (table1Point6, table1Radius14) ∈ discreteCenteredCandidates 14 ∧
      sierpinskiApproxMeasure 14 (Metric.closedBall table1Point6 table1Radius14) =
        ENNReal.ofReal ((676116 : ℝ) * (1 / 3 : ℝ) ^ 14) ∧
      ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
        table1Point6 table1Radius14)⁻¹).toReal =
        (4782969 / 676116 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim ∧
      discreteCenteredApprox 14 ≤
        ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          table1Point6 table1Radius14)⁻¹).toReal ∧
      discreteCenteredUpperBound 14 table1Point6 table1Radius14 =
        (4782969 / 675640 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 14 table1Point6 table1Radius14 := by
  have hrt_lo : (1195677213 / 1000000 : ℝ) ≤ Real.sqrt 1429644 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hrt_hi : Real.sqrt 1429644 ≤ (1195677214 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := table1_candidate_spec
    (d := table1Radius14) (by dsimp [table1Radius14]; norm_num)
    (k := 14) (M := 8192) (fuel := 13) (q := 1429644)
    (a := 1090) (b := 642) (cnt := 676116) (cntSub := 675640) (rHi := 1196)
    (nLo := 1458956) (nHi := 1458957)
    (by decide) rfl rfl (by decide) (by decide) (by decide)
    [0, 0, 1, 2, 0, 2, 1, 0, 0, 0, 0, 2, 1] 1 rfl k14_witness_tri
    (by decide) (by decide) (by decide)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    approxTipCountSq_k14_val approxTipCountSq_k14_sub_lo approxTipCountSq_k14_sub_hi
  refine ⟨h1, ?_, ?_, h4, ?_, h6⟩
  · rw [h2]; norm_num
  · rw [h3, show (2 : ℝ) ^ (14 - 2) = 4096 by norm_num, show (3 : ℝ) ^ 14 = 4782969 by norm_num]
    push_cast; rw [sqrt1429644_div_4096_eq]
  · rw [h5, show (2 : ℝ) ^ (14 - 2) = 4096 by norm_num, show (3 : ℝ) ^ 14 = 4782969 by norm_num]
    push_cast; rw [sqrt1429644_div_4096_eq]

theorem table1Radius14_bounds :
    (145956 / 1000000 : ℝ) ≤ table1Radius14 ∧ table1Radius14 ≤ (145957 / 1000000 : ℝ) := by
  have h1 : (1195677213 / 1000000 : ℝ) ≤ Real.sqrt 1429644 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 1429644 ≤ (1195677214 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  dsimp [table1Radius14]; constructor <;> linarith

theorem table1_k14_candidate_mem :
    (table1Point6, table1Radius14) ∈ discreteCenteredCandidates 14 := k14_spec_raw.1

theorem table1_k14_invDensity_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
      table1Point6 table1Radius14)⁻¹).toReal =
      (4782969 / 676116 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim := k14_spec_raw.2.2.1

theorem table1_k14_invDensity_bounds :
    (1004902 / 1000000 : ℝ) ≤
        ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          table1Point6 table1Radius14)⁻¹).toReal ∧
      ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          table1Point6 table1Radius14)⁻¹).toReal ≤ (1004903 / 1000000 : ℝ) := by
  rw [table1_k14_invDensity_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_13_14_bounds
  constructor <;> linarith

theorem discreteCenteredApprox_14_le :
    discreteCenteredApprox 14 ≤ (1004903 / 1000000 : ℝ) :=
  k14_spec_raw.2.2.2.1.trans table1_k14_invDensity_bounds.2

theorem discreteCenteredUpperBound_14_eq :
    discreteCenteredUpperBound 14 table1Point6 table1Radius14 =
      (4782969 / 675640 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim := k14_spec_raw.2.2.2.2.1

theorem discreteCenteredUpperBound_14_bounds :
    (1005610 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 14 table1Point6 table1Radius14 ∧
      discreteCenteredUpperBound 14 table1Point6 table1Radius14 ≤ (1005611 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_14_eq]
  obtain ⟨hlo, hhi⟩ := rpow_two_d_13_14_bounds
  constructor <;> linarith

theorem centeredHausdorffMeasure_sierpinskiGasket_le_table1_k14 :
    (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
      discreteCenteredUpperBound 14 table1Point6 table1Radius14 := k14_spec_raw.2.2.2.2.2

theorem table1_k14_scaled_invDensity_bounds :
    (1003109 / 1000000 : ℝ) ≤ discreteCenteredScaleFactor 14 *
        ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          table1Point6 table1Radius14)⁻¹).toReal ∧
      discreteCenteredScaleFactor 14 *
        ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          table1Point6 table1Radius14)⁻¹).toReal ≤ (1003110 / 1000000 : ℝ) := by
  obtain ⟨hK_lo, hK_hi⟩ := scaleFactor_bounds (k := 14) (K_lo := 9982153) (K_hi := 9982154)
    (by decide) (by decide) (by decide)
  rw [table1_k14_invDensity_eq]
  obtain ⟨hr_lo, hr_hi⟩ := rpow_two_d_13_14_bounds
  have h1 : (10049026 / 10000000 : ℝ) ≤
      (4782969 / 676116 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim := by linarith
  have h2 : (4782969 / 676116 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim ≤
      (10049028 / 10000000 : ℝ) := by linarith
  constructor <;> nlinarith

/-- Exact Example 16 product at $k = 14$ using the exact candidate inverse density
$\theta_{\mu_{14}}^s(x^*, d_{14})^{-1} \in [1.004902, 1.004903]$ and exact
$\mu_{14}(B(x_b, D_{14})) = 2612892 / 3^{14} \in [0.546290, 0.546291]$:
the unrounded product lies in $[0.548969, 0.548970]$ (while the paper's $0.548968$
is the product of the 6-digit rounded values $1.004903 \times 0.546290 = 0.54896845987$). -/
theorem example16_k14_candidate_product_bounds :
    (548969 / 1000000 : ℝ) ≤
        ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          table1Point6 table1Radius14)⁻¹).toReal *
          (sierpinskiApproxMeasure 14
            (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ∧
      ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
          table1Point6 table1Radius14)⁻¹).toReal *
          (sierpinskiApproxMeasure 14
            (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ≤
        (548970 / 1000000 : ℝ) := by
  rw [table1_k14_invDensity_eq, sierpinskiApproxMeasure_14_closedBall_D14,
    ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨hr_lo, hr_hi⟩ := rpow_two_d_13_14_bounds
  have h1 : (10049026 / 10000000 : ℝ) ≤
      (4782969 / 676116 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim := by linarith
  have h2 : (4782969 / 676116 : ℝ) * (Real.sqrt 357411 / 2048) ^ sierpinskiDim ≤
      (10049028 / 10000000 : ℝ) := by linarith
  have hmu_eq : (2612892 : ℝ) * (1 / 3 : ℝ) ^ 14 = 2612892 / 4782969 := by norm_num
  rw [hmu_eq]
  constructor <;> linarith

/-- Conditional Example 16 product: if `discreteCenteredApprox 14` is attained by the Table 1
candidate $(x^*, d_{14})$, then $C_{14} \mu_{14}(B(x_b, D_{14})) \in [0.548969, 0.548970]$. -/
theorem example16_k14_product_bounds_of_min
    (hmin : discreteCenteredApprox 14 =
      ((closedBallDensity (sierpinskiApproxMeasure 14) sierpinskiDim
        table1Point6 table1Radius14)⁻¹).toReal) :
    (548969 / 1000000 : ℝ) ≤ discreteCenteredApprox 14 *
        (sierpinskiApproxMeasure 14
          (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ∧
      discreteCenteredApprox 14 *
        (sierpinskiApproxMeasure 14
          (Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal ≤
        (548970 / 1000000 : ℝ) := by
  rw [hmin]
  exact example16_k14_candidate_product_bounds

/-- The paper's $0.548968$ (`manuscriptcentredarxiv.tex:1422`) is obtained by multiplying the
6-digit rounded values $1.004903 \times 0.546290 = 0.54896845987$. -/
theorem example16_rounded_six_digit_product_bounds :
    (548968 / 1000000 : ℝ) ≤ (1004903 / 1000000 : ℝ) * (546290 / 1000000) ∧
      (1004903 / 1000000 : ℝ) * (546290 / 1000000) ≤ (5489685 / 10000000 : ℝ) := by
  norm_num

end Table1Rows8To14

end Papers.arxiv_2301_08298
