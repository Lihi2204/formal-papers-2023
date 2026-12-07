module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.DiscreteNumericalBounds

/-!
# Table 1 ($k = 5$) Exact Outputs and Unconditional Lower Bounds for $C^s(S)$ and Example 16

This module completes the numerical formalization of Marta Llorente, María Eugenia Mera, and
Manuel Morán, *"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Table 1 ($k = 5$) exact algorithm outputs**:
   - `discreteCenteredApprox_5_eq`: $C_5 = 27 / 32 = 0.843750$.
   - `discreteCenteredLowerBound_5_bounds`:
     $0.409736 \le C_5^{\inf} \le 0.409737$.
   - `discreteCenteredUpperBound_5_eq`:
     $C_5^{\sup} = 27 / 10 = 2.700000$ at the minimizing ball $B(f_{012}(z_0), 1/8)$.
   - `table1_k5_theorem10`: Theorem 10 instantiated at $k = 5$.
2. **Unconditional quantitative lower bound on $C^s(S)$**:
   `centeredHausdorffMeasure_sierpinskiGasket_ge_090` ($0.90 \le C^s(S)$), proved via a certified
   branch-and-bound cover of the Theorem 7 compact domain
   $S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$ using `cylUpper` and `exists_isMinOn_...`.
3. **Unconditional Example 16 lower bounds**:
   - `centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_ge`:
     $0.491565 \le C^s\lfloor_S(B(x_b, D_{14}))$.
   - `centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge`:
     $0.491565 \le C^s\lfloor_S(B(x_b, 0.3108))$.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section Table1K5

lemma quarter_rpow_sierpinskiDim : (1 / 4 : ℝ) ^ sierpinskiDim = 1 / 9 := by
  have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
  rw [h14, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    two_rpow_sierpinskiDim]
  norm_num

lemma sierpinskiDim_lt_65_41 : sierpinskiDim < (65 / 41 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhiN : (3 : ℕ) ^ 41 < 2 ^ 65 := by decide
  have hhi : (3 : ℝ) ^ (41 : ℕ) < (2 : ℝ) ^ (65 : ℕ) := by exact_mod_cast hhiN
  rw [sierpinskiDim_def, div_lt_iff₀ hlog2]
  have hlog := Real.log_lt_log (by positivity) hhi
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma mem_sierpinskiApproxSet_triPt {m : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiApproxSet (m + 1)) :
    ∃ a b : ℕ, x = triPt ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m) := by
  rw [sierpinskiApproxSet_eq_iUnion_wordMap (by omega : 1 ≤ m + 1)] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨w, hw, _, ⟨j, rfl⟩, rfl⟩
  have hlen : w.length = m := mem_sierpinskiWordsFinset_iff.mp hw
  rcases fin3_eq_local j with rfl | rfl | rfl
  · refine ⟨(wordCoord w).1, (wordCoord w).2, ?_⟩
    rw [← triPt_zero_zero, wordMap_triPt, hlen]; simp
  · refine ⟨(wordCoord w).1 + 1, (wordCoord w).2, ?_⟩
    rw [← triPt_one_zero, wordMap_triPt, hlen]; simp
  · refine ⟨(wordCoord w).1, (wordCoord w).2 + 1, ?_⟩
    rw [← triPt_zero_one, wordMap_triPt, hlen]; simp

private lemma sierpinskiCylinder_zero_one_triPt_bounds {a b : ℕ}
    (hx : triPt ((a : ℝ) / 16) ((b : ℝ) / 16) ∈ sierpinskiCylinder [0, 1]) :
    4 ≤ a ∧ a + b ≤ 8 := by
  rcases hx with ⟨z, hzS, hzw⟩
  obtain ⟨u, v, hu0, hv0, huv, rfl⟩ :=
    mem_sierpinskiTriangle_triPt (sierpinskiGasket_subset_sierpinskiTriangle hzS)
  have hwc : wordCoord [0, 1] = (1, 0) := rfl
  have hlen : ([0, 1] : Word (Fin 3)).length = 2 := rfl
  rw [wordMap_triPt, hwc, hlen] at hzw
  obtain ⟨h1, h2⟩ := triPt_inj hzw
  norm_num at h1 h2
  have ha4 : (4 : ℝ) ≤ a := by linarith
  have hab8 : (a : ℝ) + b ≤ 8 := by linarith
  exact ⟨by exact_mod_cast ha4, by exact_mod_cast hab8⟩

private def natTriSqDiff (a b c e : ℕ) : ℕ :=
  let du : ℤ := (c : ℤ) - a
  let dv : ℤ := (e : ℤ) - b
  (du * du + du * dv + dv * dv).toNat

private lemma natTriSqDiff_eq_real (a b c e : ℕ) :
    ((natTriSqDiff a b c e : ℕ) : ℝ) =
      (((c : ℝ) - a) ^ 2 + ((c : ℝ) - a) * ((e : ℝ) - b) + ((e : ℝ) - b) ^ 2) := by
  let du : ℤ := (c : ℤ) - a
  let dv : ℤ := (e : ℤ) - b
  have hnn : 0 ≤ du * du + du * dv + dv * dv := by
    nlinarith [sq_nonneg (2 * du + dv), sq_nonneg dv]
  have hcast : ((natTriSqDiff a b c e : ℕ) : ℤ) = du * du + du * dv + dv * dv := by
    dsimp [natTriSqDiff]
    exact Int.toNat_of_nonneg hnn
  have hR : ((natTriSqDiff a b c e : ℕ) : ℝ) = ((du * du + du * dv + dv * dv : ℤ) : ℝ) := by
    exact_mod_cast hcast
  rw [hR]
  dsimp [du, dv]
  push_cast
  ring

private def k5PairOk (a b q : ℕ) : Bool :=
  let cnt := approxTipCountSq a b 16 q 256 1 1 4 0 0 1
  if q == 4 then cnt ≤ 32
  else cnt ^ 82 * 64 ^ 65 ≤ 288 ^ 82 * q ^ 65

private def k5AllOk : Bool :=
  (List.range 9).all fun a ↦
    (List.range 9).all fun b ↦
      if 4 ≤ a && a + b ≤ 8 then
        (List.range 17).all fun i ↦ k5PairOk a b (i + 3)
      else true

private lemma k5AllOk_valid : k5AllOk = true := rfl

private lemma k5AllOk_spec {a b q : ℕ} (ha : 4 ≤ a) (hab : a + b ≤ 8)
    (hq_lo : 3 ≤ q) (hq_hi : q ≤ 19) :
    k5PairOk a b q = true := by
  have hvalid := k5AllOk_valid
  simp only [k5AllOk, List.all_eq_true, List.mem_range] at hvalid
  have h1 := hvalid a (by omega) b (by omega)
  have hcond : (decide (4 ≤ a) && decide (a + b ≤ 8)) = true := by
    simp [ha, hab]
  simp only [hcond, ↓reduceIte, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 (q - 3) (by omega)
  rwa [show q - 3 + 3 = q by omega] at h2

private lemma approxTipCountSq_x5_val :
    approxTipCountSq 4 2 16 4 256 1 1 4 0 0 1 = 32 := rfl

private lemma approxTipCountSq_x5_sub_val :
    approxTipCountSq 4 2 16 9 1024 1 1 4 0 0 1 = 10 := rfl

/-- Minimizing vertex $x_5 = f_{012}(z_0) = \mathrm{triPt}(1/4, 1/8) \in A_5 \cap S_{01}$ for
Table 1 ($k = 5$). -/
@[expose]
noncomputable def table1Point5 : EuclideanSpace ℝ (Fin 2) :=
  wordMap sierpinskiSim [0, 1, 2] (sierpinskiVertex 0)

lemma table1Point5_eq_triPt :
    table1Point5 = triPt (((4 : ℕ) : ℝ) / (16 : ℕ)) (((2 : ℕ) : ℝ) / (16 : ℕ)) := by
  have hwc : wordCoord [0, 1, 2] = (2, 1) := rfl
  have hlen : ([0, 1, 2] : Word (Fin 3)).length = 3 := rfl
  rw [table1Point5, ← triPt_zero_zero, wordMap_triPt, hwc, hlen]
  norm_num

lemma table1Point5_mem_candidates :
    (table1Point5, (1 / 8 : ℝ)) ∈ discreteCenteredCandidates 5 := by
  let y5 : EuclideanSpace ℝ (Fin 2) := wordMap sierpinskiSim [0, 1] (sierpinskiVertex 0)
  have hx5_approx : table1Point5 ∈ sierpinskiApproxSet 5 := by
    rw [sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 5), Set.mem_iUnion₂]
    refine ⟨[0, 1, 2, 0], ?_, sierpinskiVertex 0, ⟨0, rfl⟩, ?_⟩
    · rw [mem_sierpinskiWordsFinset_iff]; rfl
    · rw [show ([0, 1, 2, 0] : Word (Fin 3)) = [0, 1, 2] ++ [0] from rfl,
        wordMap_append, Function.comp_apply, wordMap_singleton, sierpinskiSim_vertex_self]
      rfl
  have hx5_cyl : table1Point5 ∈ sierpinskiCylinder [0, 1] := by
    refine ⟨sierpinskiSim 2 (sierpinskiVertex 0), ?_, rfl⟩
    exact image_sierpinskiSim_sierpinskiGasket_subset 2
      ⟨sierpinskiVertex 0, sierpinskiVertex_mem_sierpinskiGasket 0, rfl⟩
  have hy5_approx : y5 ∈ sierpinskiApproxSet 5 := by
    rw [sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 5), Set.mem_iUnion₂]
    refine ⟨[0, 1, 0, 0], ?_, sierpinskiVertex 0, ⟨0, rfl⟩, ?_⟩
    · rw [mem_sierpinskiWordsFinset_iff]; rfl
    · rw [show ([0, 1, 0, 0] : Word (Fin 3)) = [0, 1] ++ [0, 0] from rfl,
        wordMap_append, Function.comp_apply]
      dsimp [y5]
      congr 1
      rw [sierpinskiSim_vertex_self, sierpinskiSim_vertex_self]
  have hy5_tri : y5 = triPt (4 / 16) 0 := by
    have hwc : wordCoord [0, 1] = (1, 0) := rfl
    have hlen : ([0, 1] : Word (Fin 3)).length = 2 := rfl
    change wordMap sierpinskiSim [0, 1] (sierpinskiVertex 0) = triPt (4 / 16) 0
    rw [← triPt_zero_zero, wordMap_triPt, hwc, hlen]
    norm_num
  have hx5_tri : table1Point5 = triPt (4 / 16) (2 / 16) := by
    simpa using table1Point5_eq_triPt
  have hdist : dist y5 table1Point5 = 1 / 8 := by
    have hsq : dist y5 table1Point5 ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      rw [hy5_tri, hx5_tri, dist_sq_triPt]; norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by norm_num)] at h1
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  classical
  simp only [discreteCenteredCandidates_def, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product]
  refine ⟨⟨(table1Point5, y5), ⟨⟨hx5_approx, hx5_cyl⟩, hy5_approx⟩,
    Prod.ext rfl hdist⟩, ?_, ?_⟩
  · linarith
  · norm_num; linarith

lemma sierpinskiApproxMeasure_5_x5_ball :
    sierpinskiApproxMeasure 5 (Metric.closedBall table1Point5 (1 / 8)) =
      ENNReal.ofReal ((32 : ℝ) * (1 / 3 : ℝ) ^ 5) := by
  rw [show (5 : ℕ) = 4 + 1 from rfl,
    sierpinskiApproxMeasure_eq_wordTipSum 4 Metric.isClosed_closedBall.measurableSet]
  have hcnt := approxTipCountSq_eq_wordTipSum (cu := 4) (cv := 2) (cd := 16)
    (r := (1 / 8 : ℝ)) (rSqN := 4) (rSqD := 256) (rHiN := 1) (rHiD := 1)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) 4 []
  simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
  rw [approxTipCountSq_x5_val, ← table1Point5_eq_triPt] at hcnt
  norm_num only at hcnt
  rw [← hcnt]
  norm_num

private lemma inv_closedBallDensity_approx_eq_div_local {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 < d) :
    ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim x d)⁻¹).toReal =
      (2 * d) ^ sierpinskiDim / (sierpinskiApproxMeasure k (Metric.closedBall x d)).toReal := by
  have h2d_pos : ENNReal.ofReal (2 * d) ^ sierpinskiDim ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hmeas_ne_top : sierpinskiApproxMeasure k (Metric.closedBall x d) ≠ ⊤ := by
    have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
      isProbabilityMeasure_sierpinskiApproxMeasure hk
    exact measure_ne_top _ _
  rw [closedBallDensity_def, ENNReal.inv_div (Or.inr hmeas_ne_top) (Or.inl h2d_pos),
    ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

lemma table1Point5_inv_density_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 5) sierpinskiDim
      table1Point5 (1 / 8))⁻¹).toReal = (27 / 32 : ℝ) := by
  rw [inv_closedBallDensity_approx_eq_div_local (by decide : 1 ≤ 5) table1Point5 (by norm_num),
    sierpinskiApproxMeasure_5_x5_ball, ENNReal.toReal_ofReal (by positivity),
    show (2 * (1 / 8 : ℝ)) = 1 / 4 by norm_num, quarter_rpow_sierpinskiDim]
  norm_num

/-- Table 1 ($k = 5$) exact discrete approximation: $C_5 = 27 / 32 = 0.843750$. -/
theorem discreteCenteredApprox_5_eq : discreteCenteredApprox 5 = (27 / 32 : ℝ) := by
  have hne := discreteCenteredCandidates_nonempty (k := 5) (by decide)
  have hub : discreteCenteredApprox 5 ≤ (27 / 32 : ℝ) := by
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne),
      ← table1Point5_inv_density_eq]
    exact Finset.inf'_le _ table1Point5_mem_candidates
  have hlb : (27 / 32 : ℝ) ≤ discreteCenteredApprox 5 := by
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne)]
    refine Finset.le_inf' hne _ fun cand hcand ↦ ?_
    classical
    simp only [discreteCenteredCandidates_def, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at hcand
    rcases hcand with ⟨⟨⟨x, y⟩, ⟨⟨hxA, hx01⟩, hyA⟩, rfl⟩, hd_lo, hd_hi⟩
    dsimp only at hxA hx01 hyA hd_lo hd_hi ⊢
    obtain ⟨a, b, rfl⟩ := mem_sierpinskiApproxSet_triPt hxA
    obtain ⟨c, e, rfl⟩ := mem_sierpinskiApproxSet_triPt hyA
    norm_num only at hxA hx01 ⊢
    obtain ⟨ha4, hab8⟩ := sierpinskiCylinder_zero_one_triPt_bounds hx01
    let q := natTriSqDiff a b c e
    have hq_sq : dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
        (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)) ^ 2 = (q : ℝ) / 256 := by
      rw [dist_sq_triPt]
      have heq := natTriSqDiff_eq_real a b c e
      dsimp [q]
      have hdiv : (((c : ℝ) / 16 - (a : ℝ) / 16) ^ 2 +
            ((c : ℝ) / 16 - (a : ℝ) / 16) * ((e : ℝ) / 16 - (b : ℝ) / 16) +
            ((e : ℝ) / 16 - (b : ℝ) / 16) ^ 2) =
          (((c : ℝ) - a) ^ 2 + ((c : ℝ) - a) * ((e : ℝ) - b) + ((e : ℝ) - b) ^ 2) / 256 := by
        ring
      rw [hdiv, ← heq]
    have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
    have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
    have hdist_lo : (17320508 / 160000000 : ℝ) <
        dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16)) (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)) := by
      linarith
    have hdist_hi : dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
        (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)) < (279007 / 1000000 : ℝ) := by
      norm_num at hd_hi; linarith
    have hsq_lo : (17320508 / 160000000 : ℝ) ^ 2 < (q : ℝ) / 256 := by
      rw [← hq_sq]
      exact pow_lt_pow_left₀ hdist_lo (by positivity) (by decide)
    have hsq_hi : (q : ℝ) / 256 < (279007 / 1000000 : ℝ) ^ 2 := by
      rw [← hq_sq]
      exact pow_lt_pow_left₀ hdist_hi dist_nonneg (by decide)
    have hq_lo_R : (2 : ℝ) < q := by linarith
    have hq_hi_R : (q : ℝ) < 20 := by linarith
    have hq_lo : 3 ≤ q := Nat.lt_of_lt_of_le (by decide) (by exact_mod_cast hq_lo_R : 2 < q)
    have hq_hi : q ≤ 19 := Nat.lt_succ_iff.mp (by exact_mod_cast hq_hi_R)
    have hok := k5AllOk_spec ha4 hab8 hq_lo hq_hi
    have hd_pos : 0 < dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
        (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)) := by linarith
    have hd_le1 : dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
        (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)) ≤ ((1 : ℕ) : ℝ) / (1 : ℕ) := by
      simpa using hdist_hi.le.trans (by norm_num)
    let cnt := approxTipCountSq a b 16 q 256 1 1 4 0 0 1
    have hcnt := approxTipCountSq_eq_wordTipSum (cu := a) (cv := b) (cd := 16)
      (r := dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
        (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)))
      (rSqN := q) (rSqD := 256) (rHiN := 1) (rHiD := 1)
      (by decide) (by decide) (by decide) dist_nonneg
      (by simpa using hq_sq) hd_le1 4 []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
    have hμ_eq : sierpinskiApproxMeasure 5
        (Metric.closedBall (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))
          (dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
            (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)))) =
        ENNReal.ofReal ((cnt : ℝ) * (1 / 3 : ℝ) ^ 5) := by
      rw [show (5 : ℕ) = 4 + 1 from rfl,
        sierpinskiApproxMeasure_eq_wordTipSum 4 Metric.isClosed_closedBall.measurableSet]
      have hcnt' : cnt = wordTipSum [] 4 (Metric.closedBall (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))
          (dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
            (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)))) := by
        simpa using hcnt
      rw [← hcnt']
    have hμ_pos : 0 < sierpinskiApproxMeasure 5
        (Metric.closedBall (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))
          (dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
            (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)))) :=
      sierpinskiApproxMeasure_pos_of_mem_approxSet (by decide : 1 ≤ 5) hxA
        (Metric.mem_closedBall_self dist_nonneg)
    have hcnt_pos : 0 < cnt := by
      by_contra h0
      have hc0 : cnt = 0 := by omega
      rw [hμ_eq, hc0] at hμ_pos
      simp at hμ_pos
    rw [inv_closedBallDensity_approx_eq_div_local (by decide : 1 ≤ 5) _ hd_pos, hμ_eq,
      ENNReal.toReal_ofReal (by positivity), le_div_iff₀ (by positivity)]
    have h2d_sq : (2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
        (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))) ^ 2 = (q : ℝ) / 64 := by
      rw [mul_pow, hq_sq]; ring
    by_cases hq4 : q = 4
    · dsimp only [k5PairOk] at hok
      rw [show (q == 4) = true from beq_iff_eq.mpr hq4] at hok
      simp only [↓reduceIte, decide_eq_true_eq] at hok
      have h2d_eq : 2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
          (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)) = 1 / 4 := by
        have hsq4 : (2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
            (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
          rw [h2d_sq, hq4]; norm_num
        have h1 := congrArg Real.sqrt hsq4
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h1
      rw [h2d_eq, quarter_rpow_sierpinskiDim]
      have hcntR : (cnt : ℝ) ≤ 32 := by exact_mod_cast hok
      nlinarith
    · simp only [k5PairOk, beq_iff_eq, hq4, ↓reduceIte, decide_eq_true_eq] at hok
      have h2d_lt : 2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
          (triPt ((a : ℝ) / 16) ((b : ℝ) / 16)) < 1 := by
        linarith
      have hrpow_ge : (2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
            (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))) ^ (65 / 41 : ℝ) ≤
          (2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
            (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))) ^ sierpinskiDim :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) h2d_lt.le sierpinskiDim_lt_65_41.le
      have hnatR : (cnt : ℝ) ^ 82 * (64 : ℝ) ^ 65 ≤ (q : ℝ) ^ 65 * (288 : ℝ) ^ 82 := by
        have h0 : (cnt : ℝ) ^ 82 * (64 : ℝ) ^ 65 ≤ (288 : ℝ) ^ 82 * (q : ℝ) ^ 65 := by
          exact_mod_cast hok
        rwa [mul_comm ((288 : ℝ) ^ 82) ((q : ℝ) ^ 65)] at h0
      have hpow_le : ((27 / 32 : ℝ) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ 5)) ^ (82 : ℕ) ≤
          (2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
            (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))) ^ (130 : ℕ) := by
        have hev : (2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
              (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))) ^ (130 : ℕ) =
            ((2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
              (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))) ^ 2) ^ (65 : ℕ) := by ring
        have hlhs : ((27 / 32 : ℝ) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ 5)) = (cnt : ℝ) / 288 := by ring
        rw [hev, h2d_sq, hlhs, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        exact hnatR
      have hrat : (27 / 32 : ℝ) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ 5) ≤
          (2 * dist (triPt ((c : ℝ) / 16) ((e : ℝ) / 16))
            (triPt ((a : ℝ) / 16) ((b : ℝ) / 16))) ^ ((130 : ℝ) / 82) := by
        have hp := rat_le_rpow_of_nat (by decide : 0 < 82) (by positivity) hpow_le
        simpa using hp
      rw [show (130 : ℝ) / 82 = 65 / 41 by norm_num] at hrat
      exact hrat.trans hrpow_ge
  exact le_antisymm hub hlb

/-- Table 1 ($k = 5$) exact upper bound at the minimizing ball $B(x_5, 1/8)$:
$C_5^{\sup} = 27 / 10 = 2.700000$. -/
theorem discreteCenteredUpperBound_5_eq :
    discreteCenteredUpperBound 5 table1Point5 (1 / 8) = (27 / 10 : ℝ) := by
  have hmeas : sierpinskiApproxMeasure 5
      (Metric.closedBall table1Point5 ((1 / 8 : ℝ) - (1 / 2 : ℝ) ^ 5)) =
      ENNReal.ofReal ((10 : ℝ) * (1 / 3 : ℝ) ^ 5) := by
    rw [show (5 : ℕ) = 4 + 1 from rfl,
      sierpinskiApproxMeasure_eq_wordTipSum 4 Metric.isClosed_closedBall.measurableSet]
    have hcnt := approxTipCountSq_eq_wordTipSum (cu := 4) (cv := 2) (cd := 16)
      (r := ((1 / 8 : ℝ) - (1 / 2 : ℝ) ^ 5)) (rSqN := 9) (rSqD := 1024)
      (rHiN := 1) (rHiD := 1)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) 4 []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
    rw [approxTipCountSq_x5_sub_val, ← table1Point5_eq_triPt] at hcnt
    norm_num only at hcnt
    rw [show (1 / 8 : ℝ) - (1 / 2 : ℝ) ^ (4 + 1) = 3 / 32 by norm_num, ← hcnt]
    norm_num
  rw [discreteCenteredUpperBound_def, hmeas, ENNReal.toReal_ofReal (by positivity),
    show (2 * (1 / 8 : ℝ)) = 1 / 4 by norm_num, quarter_rpow_sierpinskiDim]
  norm_num

/-- Table 1 ($k = 5$) certified bounds on $C_5^{\inf}$:
$0.409736 \le C_5^{\inf} \le 0.409737$. -/
theorem discreteCenteredLowerBound_5_bounds :
    (409736 / 1000000 : ℝ) ≤ discreteCenteredLowerBound 5 ∧
      discreteCenteredLowerBound 5 ≤ (409737 / 1000000 : ℝ) := by
  rw [discreteCenteredLowerBound_def, discreteCenteredScaleFactor_def, discreteCenteredApprox_5_eq,
    show (5 : ℕ) - 1 = 4 by rfl]
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hbase_eq : 1 + (1 / 2 : ℝ) ^ 4 * (16 / Real.sqrt 3) = 1 + 1 / Real.sqrt 3 := by ring
  rw [hbase_eq]
  have hbase_gt1 : 1 < 1 + 1 / Real.sqrt 3 := lt_add_of_pos_right 1 (by positivity)
  have hpow_ub : (1 + 1 / Real.sqrt 3) ^ sierpinskiDim ≤
      (27 / 32 : ℝ) / (409736 / 1000000 : ℝ) := by
    have h1 : (1 + 1 / Real.sqrt 3) ^ sierpinskiDim ≤
        (1 + 1 / Real.sqrt 3) ^ (485 / 306 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase_gt1.le sierpinskiDim_lt_485_306.le
    have h2 : (1 + 1 / Real.sqrt 3) ^ (485 / 306 : ℝ) ≤
        (27320508 / 17320508 : ℝ) ^ (485 / 306 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have : 1 / Real.sqrt 3 ≤ 10000000 / 17320508 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hnat : natPowAux 27320508 10 485 * natPowAux (409736 * 32) 10 306 ≤
        natPowAux (27 * 1000000) 10 306 * natPowAux 17320508 10 485 := by decide
    rw [natPowAux_eq_pow _ 10 485 (by decide), natPowAux_eq_pow _ 10 306 (by decide),
      natPowAux_eq_pow _ 10 306 (by decide), natPowAux_eq_pow _ 10 485 (by decide)] at hnat
    have hR : (27320508 : ℝ) ^ 485 * (409736 * 32 : ℝ) ^ 306 ≤
        (27 * 1000000 : ℝ) ^ 306 * (17320508 : ℝ) ^ 485 := by exact_mod_cast hnat
    have hpow : (27320508 / 17320508 : ℝ) ^ (485 : ℕ) ≤
        ((27 / 32 : ℝ) / (409736 / 1000000 : ℝ)) ^ (306 : ℕ) := by
      rw [show (27 / 32 : ℝ) / (409736 / 1000000 : ℝ) =
          (27 * 1000000 : ℝ) / (409736 * 32) by ring,
        div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact h1.trans (h2.trans (rpow_le_rat_of_nat (by positivity) (by decide) (by positivity) hpow))
  have hpow_lb : (27 / 32 : ℝ) / (409737 / 1000000 : ℝ) ≤
      (1 + 1 / Real.sqrt 3) ^ sierpinskiDim := by
    have h1 : (1 + 1 / Real.sqrt 3) ^ (1054 / 665 : ℝ) ≤
        (1 + 1 / Real.sqrt 3) ^ sierpinskiDim :=
      Real.rpow_le_rpow_of_exponent_le hbase_gt1.le sierpinskiDim_gt_1054_665.le
    have h2 : (27320509 / 17320509 : ℝ) ^ (1054 / 665 : ℝ) ≤
        (1 + 1 / Real.sqrt 3) ^ (1054 / 665 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have : 10000000 / 17320509 ≤ 1 / Real.sqrt 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    have hnat : natPowAux (27 * 1000000) 11 665 * natPowAux 17320509 11 1054 ≤
        natPowAux 27320509 11 1054 * natPowAux (409737 * 32) 11 665 := by decide
    rw [natPowAux_eq_pow _ 11 665 (by decide), natPowAux_eq_pow _ 11 1054 (by decide),
      natPowAux_eq_pow _ 11 1054 (by decide), natPowAux_eq_pow _ 11 665 (by decide)] at hnat
    have hR : (27 * 1000000 : ℝ) ^ 665 * (17320509 : ℝ) ^ 1054 ≤
        (27320509 : ℝ) ^ 1054 * (409737 * 32 : ℝ) ^ 665 := by exact_mod_cast hnat
    have hpow : ((27 / 32 : ℝ) / (409737 / 1000000 : ℝ)) ^ (665 : ℕ) ≤
        (27320509 / 17320509 : ℝ) ^ (1054 : ℕ) := by
      rw [show (27 / 32 : ℝ) / (409737 / 1000000 : ℝ) =
          (27 * 1000000 : ℝ) / (409737 * 32) by ring,
        div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact (rat_le_rpow_of_nat (by decide) (by positivity) hpow).trans (h2.trans h1)
  have hden_pos : 0 < (1 + 1 / Real.sqrt 3) ^ sierpinskiDim := by positivity
  rw [Real.rpow_neg (by positivity), inv_mul_eq_div]
  constructor
  · rw [le_div_iff₀ hden_pos]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 409736 / 1000000)] at hpow_ub
    linarith
  · rw [div_le_iff₀ hden_pos]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 409737 / 1000000)] at hpow_lb
    linarith

/-- Theorem 10 instantiated at Table 1's $k = 5$ minimizer $(x_5, 1/8)$:
$0.409736 \le C_5^{\inf} \le C^s(S) \le C_5^{\sup} = 2.700000$. -/
theorem table1_k5_theorem10 :
    discreteCenteredLowerBound 5 ≤
        (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 5 table1Point5 (1 / 8) :=
  discreteCentered_bounds (k := 5) (by decide) table1Point5_mem_candidates
    (table1Point5_inv_density_eq.trans discreteCenteredApprox_5_eq.symm)

end Table1K5

section UnconditionalLowerBounds

private lemma sierpinskiSubtriangle_barycenter_dist_le (w : Word (Fin 3))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sierpinskiSubtriangle w) :
    dist z (wordMap sierpinskiSim w sierpinskiBarycenter) ≤
      (1 / 2 : ℝ) ^ w.length * (Real.sqrt 3 / 3) := by
  have hsub : sierpinskiSubtriangle w ⊆
      Metric.closedBall (wordMap sierpinskiSim w sierpinskiBarycenter)
        ((1 / 2 : ℝ) ^ w.length * (Real.sqrt 3 / 3)) := by
    refine sierpinskiSubtriangle_subset_closedBall_of_vertices ?_ ?_ ?_ <;>
    · rw [dist_wordMap_sierpinskiSim, dist_sierpinskiVertex_sierpinskiBarycenter]
  exact Metric.mem_closedBall.mp (hsub hz)

private def bndErrN (L D : ℕ) : ℕ :=
  (D * 17320509 + (2 ^ L * 30000000 - 1)) / (2 ^ L * 30000000)

private lemma bndErrN_spec (L D : ℕ) (hD : 0 < D) :
    (1 / 2 : ℝ) ^ L * (Real.sqrt 3 / 3) ≤ (bndErrN L D : ℝ) / D := by
  have hm : 0 < 2 ^ L * 30000000 := by positivity
  have hdiv : D * 17320509 ≤ bndErrN L D * (2 ^ L * 30000000) := by
    have heq := Nat.div_add_mod (D * 17320509 + (2 ^ L * 30000000 - 1)) (2 ^ L * 30000000)
    have hlt := Nat.mod_lt (D * 17320509 + (2 ^ L * 30000000 - 1)) hm
    dsimp [bndErrN]
    rw [mul_comm] at heq
    omega
  have hdivR : (D : ℝ) * 17320509 ≤ (bndErrN L D : ℝ) * ((2 : ℝ) ^ L * 30000000) := by
    exact_mod_cast hdiv
  have hs3 : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hstep : (1 / 2 : ℝ) ^ L * (Real.sqrt 3 / 3) ≤
      (17320509 : ℝ) / ((2 : ℝ) ^ L * 30000000) := by
    rw [one_div, inv_pow, mul_comm ((2 ^ L : ℝ)⁻¹), div_eq_mul_inv, mul_assoc,
      ← mul_inv, mul_comm 3, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ L by positivity]
  refine hstep.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hD)]
  linarith

private def CsCert : Type := List ℕ

private def CsCert.leaf (fuel : ℕ) : CsCert := [0, fuel]
private def CsCert.rad (midL : ℕ) (l r : CsCert) : CsCert := 1 :: midL :: List.append l r
private def CsCert.spc (c0 c1 c2 : CsCert) : CsCert :=
  2 :: List.append c0 (List.append c1 c2)

private def checkCsLeaf (L a b loN hiN fuel : ℕ) : Bool :=
  let D := 10000
  let errN := bndErrN L D
  let cnt := cylUpper (3 * a + 1) (3 * b + 1) (3 * 2 ^ L) (hiN + errN) D fuel 0 0 1
  natPowAux (9 * cnt) 9 147 * natPowAux D 9 233 ≤
    natPowAux (10 * 3 ^ fuel) 9 147 * natPowAux (2 * loN) 9 233

private def checkCsCertGo : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | bound + 1, L, a, b, loN, hiN, c =>
    match c with
    | [] => none
    | tag :: rest =>
      if tag == 0 then
        match rest with
        | [] => none
        | fuel :: rest' =>
            if checkCsLeaf L a b loN hiN fuel then some rest' else none
      else if tag == 1 then
        match rest with
        | [] => none
        | midL :: rest' =>
            if loN < midL && midL < hiN then
              match checkCsCertGo bound L a b loN midL rest' with
              | some r1 => checkCsCertGo bound L a b midL hiN r1
              | none => none
            else none
      else if tag == 2 then
        match checkCsCertGo bound (L + 1) (2 * a) (2 * b) loN hiN rest with
        | some r1 =>
          match checkCsCertGo bound (L + 1) (2 * a + 1) (2 * b) loN hiN r1 with
          | some r2 => checkCsCertGo bound (L + 1) (2 * a) (2 * b + 1) loN hiN r2
          | none => none
        | none => none
      else none

private def checkCsCert (L a b loN hiN : ℕ) (c : CsCert) : Bool :=
  0 < loN && 2 * hiN < 10000 &&
    (checkCsCertGo (List.length c + 1) L a b loN hiN c == some [])

private def csCert090_00 : CsCert :=
  .rad 1353 (.spc (.rad 1217 (.leaf 7) (.leaf 6)) (.rad 1217 (.leaf 8) (.leaf 7)) (.rad 1217 (.spc
  (.leaf 7) (.leaf 8) (.leaf 8)) (.leaf 9))) (.spc (.leaf 8) (.rad 1488 (.leaf 7) (.leaf 6)) (.rad
  1488 (.leaf 8) (.leaf 8)))

private lemma csCert090_00_valid : checkCsCert 4 4 0 1082 1624 csCert090_00 = true := by decide

private def csCert090_01 : CsCert :=
  .rad 1217 (.leaf 9) (.leaf 8)

private lemma csCert090_01_valid : checkCsCert 5 10 0 1082 1353 csCert090_01 = true := by decide

private def csCert090_02 : CsCert :=
  .rad 1217 (.spc (.leaf 8) (.leaf 7) (.rad 1149 (.leaf 7) (.leaf 7))) (.leaf 8)

private lemma csCert090_02_valid : checkCsCert 5 11 0 1082 1353 csCert090_02 = true := by decide

private def csCert090_03 : CsCert :=
  .rad 1217 (.spc (.rad 1149 (.leaf 8) (.leaf 8)) (.rad 1149 (.leaf 9) (.leaf 8)) (.rad 1149 (.spc
  (.leaf 8) (.leaf 8) (.leaf 9)) (.leaf 9))) (.spc (.leaf 8) (.leaf 8) (.rad 1285 (.leaf 7) (.leaf
  6)))

private lemma csCert090_03_valid : checkCsCert 5 10 1 1082 1353 csCert090_03 = true := by decide

private def csCert090_04 : CsCert :=
  .spc (.rad 1488 (.leaf 7) (.leaf 6)) (.leaf 8) (.rad 1488 (.leaf 7) (.leaf 7))

private lemma csCert090_04_valid : checkCsCert 4 5 0 1353 1624 csCert090_04 = true := by decide

private def csCert090_05 : CsCert :=
  .spc (.leaf 9) (.rad 1149 (.leaf 8) (.leaf 8)) (.rad 1149 (.leaf 8) (.leaf 8))

private lemma csCert090_05_valid : checkCsCert 5 8 2 1082 1217 csCert090_05 = true := by decide

private def csCert090_06 : CsCert :=
  .spc (.leaf 9) (.rad 1285 (.leaf 8) (.leaf 8)) (.rad 1285 (.leaf 9) (.leaf 9))

private lemma csCert090_06_valid : checkCsCert 5 8 2 1217 1353 csCert090_06 = true := by decide

private def csCert090_07 : CsCert :=
  .rad 1149 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.leaf 9)

private lemma csCert090_07_valid : checkCsCert 6 18 4 1082 1217 csCert090_07 = true := by decide

private def csCert090_08 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_08_valid : checkCsCert 6 19 4 1082 1217 csCert090_08 = true := by decide

private def csCert090_09 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_09_valid : checkCsCert 6 18 5 1082 1217 csCert090_09 = true := by decide

private def csCert090_10 : CsCert :=
  .spc (.rad 1285 (.leaf 8) (.leaf 7)) (.rad 1285 (.leaf 8) (.leaf 7)) (.rad 1285 (.leaf 9) (.leaf
  8))

private lemma csCert090_10_valid : checkCsCert 5 9 2 1217 1353 csCert090_10 = true := by decide

private def csCert090_11 : CsCert :=
  .rad 1149 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 9))

private lemma csCert090_11_valid : checkCsCert 6 16 6 1082 1217 csCert090_11 = true := by decide

private def csCert090_12 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 9))

private lemma csCert090_12_valid : checkCsCert 6 17 6 1082 1217 csCert090_12 = true := by decide

private def csCert090_13 : CsCert :=
  .spc (.leaf 9) (.leaf 9) (.leaf 9)

private lemma csCert090_13_valid : checkCsCert 6 16 7 1082 1149 csCert090_13 = true := by decide

private def csCert090_14 : CsCert :=
  .spc (.leaf 9) (.leaf 9) (.rad 1183 (.leaf 8) (.leaf 9))

private lemma csCert090_14_valid : checkCsCert 6 16 7 1149 1217 csCert090_14 = true := by decide

private def csCert090_15 : CsCert :=
  .rad 1285 (.spc (.leaf 8) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.rad 1319 (.leaf 8)
  (.leaf 8)))

private lemma csCert090_15_valid : checkCsCert 6 16 6 1217 1353 csCert090_15 = true := by decide

private def csCert090_16 : CsCert :=
  .rad 1285 (.spc (.leaf 8) (.leaf 8) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_16_valid : checkCsCert 6 17 6 1217 1353 csCert090_16 = true := by decide

private def csCert090_17 : CsCert :=
  .spc (.rad 1251 (.leaf 8) (.leaf 8)) (.rad 1251 (.leaf 8) (.leaf 8)) (.rad 1251 (.leaf 8) (.leaf
  8))

private lemma csCert090_17_valid : checkCsCert 6 16 7 1217 1285 csCert090_17 = true := by decide

private def csCert090_18 : CsCert :=
  .spc (.rad 1319 (.leaf 9) (.leaf 9)) (.rad 1319 (.leaf 8) (.leaf 8)) (.rad 1319 (.leaf 9) (.leaf
  9))

private lemma csCert090_18_valid : checkCsCert 6 16 7 1285 1353 csCert090_18 = true := by decide

private def csCert090_19 : CsCert :=
  .spc (.leaf 9) (.leaf 9) (.rad 1420 (.leaf 9) (.leaf 9))

private lemma csCert090_19_valid : checkCsCert 5 8 2 1353 1488 csCert090_19 = true := by decide

private def csCert090_20 : CsCert :=
  .spc (.leaf 9) (.leaf 9) (.rad 1556 (.leaf 9) (.leaf 9))

private lemma csCert090_20_valid : checkCsCert 5 8 2 1488 1624 csCert090_20 = true := by decide

private def csCert090_21 : CsCert :=
  .rad 1488 (.spc (.leaf 9) (.leaf 7) (.rad 1420 (.leaf 8) (.leaf 7))) (.spc (.leaf 8) (.leaf 7)
  (.leaf 9))

private lemma csCert090_21_valid : checkCsCert 5 9 2 1353 1624 csCert090_21 = true := by decide

private def csCert090_22 : CsCert :=
  .rad 1420 (.spc (.leaf 9) (.leaf 8) (.rad 1386 (.leaf 8) (.leaf 8))) (.spc (.leaf 9) (.leaf 8)
  (.leaf 9))

private lemma csCert090_22_valid : checkCsCert 6 16 6 1353 1488 csCert090_22 = true := by decide

private def csCert090_23 : CsCert :=
  .rad 1420 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.leaf 9)

private lemma csCert090_23_valid : checkCsCert 6 17 6 1353 1488 csCert090_23 = true := by decide

private def csCert090_24 : CsCert :=
  .rad 1420 (.spc (.rad 1386 (.leaf 8) (.leaf 8)) (.leaf 9) (.rad 1386 (.leaf 9) (.leaf 9))) (.spc
  (.rad 1454 (.leaf 8) (.leaf 8)) (.leaf 9) (.rad 1454 (.leaf 8) (.leaf 8)))

private lemma csCert090_24_valid : checkCsCert 6 16 7 1353 1488 csCert090_24 = true := by decide

private def csCert090_25 : CsCert :=
  .rad 1556 (.spc (.leaf 9) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma csCert090_25_valid : checkCsCert 6 16 6 1488 1624 csCert090_25 = true := by decide

private def csCert090_26 : CsCert :=
  .rad 1556 (.leaf 9) (.leaf 8)

private lemma csCert090_26_valid : checkCsCert 6 17 6 1488 1624 csCert090_26 = true := by decide

private def csCert090_27 : CsCert :=
  .rad 1556 (.spc (.leaf 9) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma csCert090_27_valid : checkCsCert 6 16 7 1488 1624 csCert090_27 = true := by decide

private def csCert090_28 : CsCert :=
  .rad 1895 (.spc (.leaf 8) (.leaf 7) (.rad 1759 (.leaf 8) (.leaf 8))) (.spc (.rad 2030 (.leaf 7)
  (.leaf 6)) (.leaf 7) (.rad 2030 (.leaf 8) (.leaf 7)))

private lemma csCert090_28_valid : checkCsCert 4 4 0 1624 2166 csCert090_28 = true := by decide

private def csCert090_29 : CsCert :=
  .rad 1895 (.spc (.leaf 6) (.leaf 6) (.leaf 8)) (.leaf 9)

private lemma csCert090_29_valid : checkCsCert 4 5 0 1624 2166 csCert090_29 = true := by decide

private def csCert090_30 : CsCert :=
  .rad 1759 (.spc (.leaf 8) (.leaf 7) (.rad 1691 (.leaf 8) (.leaf 7))) (.spc (.leaf 8) (.leaf 7)
  (.leaf 9))

private lemma csCert090_30_valid : checkCsCert 5 8 2 1624 1895 csCert090_30 = true := by decide

private def csCert090_31 : CsCert :=
  .rad 1759 (.leaf 8) (.leaf 8)

private lemma csCert090_31_valid : checkCsCert 5 9 2 1624 1895 csCert090_31 = true := by decide

private def csCert090_32 : CsCert :=
  .spc (.rad 1691 (.leaf 9) (.leaf 8)) (.rad 1691 (.leaf 7) (.leaf 7)) (.rad 1691 (.spc (.leaf 9)
  (.leaf 8) (.leaf 9)) (.spc (.leaf 8) (.leaf 7) (.leaf 8)))

private lemma csCert090_32_valid : checkCsCert 5 8 3 1624 1759 csCert090_32 = true := by decide

private def csCert090_33 : CsCert :=
  .spc (.rad 1827 (.leaf 8) (.leaf 7)) (.leaf 7) (.rad 1827 (.leaf 8) (.leaf 7))

private lemma csCert090_33_valid : checkCsCert 5 8 3 1759 1895 csCert090_33 = true := by decide

private def csCert090_34 : CsCert :=
  .rad 2030 (.spc (.leaf 7) (.leaf 7) (.leaf 8)) (.spc (.leaf 7) (.leaf 7) (.leaf 8))

private lemma csCert090_34_valid : checkCsCert 5 8 2 1895 2166 csCert090_34 = true := by decide

private def csCert090_35 : CsCert :=
  .rad 2030 (.leaf 7) (.leaf 7)

private lemma csCert090_35_valid : checkCsCert 5 9 2 1895 2166 csCert090_35 = true := by decide

private def csCert090_36 : CsCert :=
  .rad 2030 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.spc (.leaf 8) (.leaf 7) (.leaf 8))

private lemma csCert090_36_valid : checkCsCert 5 8 3 1895 2166 csCert090_36 = true := by decide

private def csCert090_37 : CsCert :=
  .rad 1217 (.spc (.leaf 7) (.leaf 8) (.rad 1149 (.leaf 8) (.leaf 7))) (.leaf 8)

private lemma csCert090_37_valid : checkCsCert 5 12 0 1082 1353 csCert090_37 = true := by decide

private def csCert090_38 : CsCert :=
  .rad 1217 (.leaf 9) (.leaf 8)

private lemma csCert090_38_valid : checkCsCert 5 13 0 1082 1353 csCert090_38 = true := by decide

private def csCert090_39 : CsCert :=
  .rad 1217 (.spc (.rad 1149 (.leaf 8) (.leaf 8)) (.rad 1149 (.leaf 8) (.leaf 8)) (.rad 1149 (.spc
  (.leaf 8) (.leaf 8) (.leaf 9)) (.leaf 9))) (.spc (.leaf 8) (.leaf 8) (.rad 1285 (.leaf 8) (.leaf
  6)))

private lemma csCert090_39_valid : checkCsCert 5 12 1 1082 1353 csCert090_39 = true := by decide

private def csCert090_40 : CsCert :=
  .spc (.leaf 8) (.rad 1488 (.leaf 7) (.leaf 6)) (.rad 1488 (.leaf 7) (.leaf 6))

private lemma csCert090_40_valid : checkCsCert 4 6 0 1353 1624 csCert090_40 = true := by decide

private def csCert090_41 : CsCert :=
  .rad 1353 (.spc (.rad 1217 (.leaf 8) (.leaf 7)) (.rad 1217 (.leaf 7) (.leaf 6)) (.rad 1217 (.spc
  (.leaf 8) (.leaf 7) (.leaf 8)) (.leaf 8))) (.spc (.rad 1488 (.leaf 7) (.leaf 6)) (.leaf 8) (.rad
  1488 (.leaf 8) (.leaf 7)))

private lemma csCert090_41_valid : checkCsCert 4 7 0 1082 1624 csCert090_41 = true := by decide

private def csCert090_42 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 8) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_42_valid : checkCsCert 6 24 4 1082 1217 csCert090_42 = true := by decide

private def csCert090_43 : CsCert :=
  .rad 1149 (.leaf 9) (.leaf 9)

private lemma csCert090_43_valid : checkCsCert 6 25 4 1082 1217 csCert090_43 = true := by decide

private def csCert090_44 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_44_valid : checkCsCert 6 24 5 1082 1217 csCert090_44 = true := by decide

private def csCert090_45 : CsCert :=
  .spc (.rad 1285 (.leaf 8) (.leaf 7)) (.rad 1285 (.leaf 8) (.leaf 7)) (.rad 1285 (.leaf 8) (.leaf
  7))

private lemma csCert090_45_valid : checkCsCert 5 12 2 1217 1353 csCert090_45 = true := by decide

private def csCert090_46 : CsCert :=
  .rad 1217 (.spc (.rad 1149 (.leaf 8) (.leaf 8)) (.leaf 9) (.rad 1149 (.leaf 8) (.leaf 8))) (.spc
  (.rad 1285 (.leaf 8) (.leaf 7)) (.leaf 8) (.rad 1285 (.leaf 8) (.leaf 8)))

private lemma csCert090_46_valid : checkCsCert 5 13 2 1082 1353 csCert090_46 = true := by decide

private def csCert090_47 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_47_valid : checkCsCert 6 24 6 1082 1217 csCert090_47 = true := by decide

private def csCert090_48 : CsCert :=
  .rad 1149 (.leaf 9) (.spc (.leaf 8) (.leaf 7) (.leaf 8))

private lemma csCert090_48_valid : checkCsCert 6 25 6 1082 1217 csCert090_48 = true := by decide

private def csCert090_49 : CsCert :=
  .rad 1149 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.leaf 9)

private lemma csCert090_49_valid : checkCsCert 6 24 7 1082 1217 csCert090_49 = true := by decide

private def csCert090_50 : CsCert :=
  .spc (.rad 1285 (.leaf 8) (.leaf 7)) (.rad 1285 (.leaf 9) (.leaf 8)) (.rad 1285 (.leaf 8) (.leaf
  7))

private lemma csCert090_50_valid : checkCsCert 5 12 3 1217 1353 csCert090_50 = true := by decide

private def csCert090_51 : CsCert :=
  .spc (.rad 1488 (.spc (.leaf 7) (.leaf 8) (.leaf 8)) (.leaf 7)) (.rad 1488 (.spc (.leaf 8) (.leaf
  8) (.leaf 9)) (.leaf 8)) (.rad 1488 (.spc (.leaf 8) (.leaf 9) (.leaf 8)) (.spc (.leaf 7) (.leaf 7)
  (.leaf 7)))

private lemma csCert090_51_valid : checkCsCert 4 6 1 1353 1624 csCert090_51 = true := by decide

private def csCert090_52 : CsCert :=
  .spc (.rad 1895 (.leaf 9) (.leaf 7)) (.rad 1895 (.spc (.leaf 6) (.leaf 8) (.leaf 9)) (.leaf 7))
  (.rad 1895 (.spc (.leaf 8) (.leaf 9) (.rad 1759 (.leaf 7) (.leaf 7))) (.spc (.leaf 7) (.leaf 7)
  (.leaf 9)))

private lemma csCert090_52_valid : checkCsCert 3 3 0 1624 2166 csCert090_52 = true := by decide

private def csCert090_53 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 9) (.leaf 8)) (.spc (.rad 1183 (.leaf 8) (.leaf 8)) (.leaf 9)
  (.leaf 9))

private lemma csCert090_53_valid : checkCsCert 6 16 8 1082 1217 csCert090_53 = true := by decide

private def csCert090_54 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_54_valid : checkCsCert 6 17 8 1082 1217 csCert090_54 = true := by decide

private def csCert090_55 : CsCert :=
  .rad 1149 (.leaf 9) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_55_valid : checkCsCert 6 16 9 1082 1217 csCert090_55 = true := by decide

private def csCert090_56 : CsCert :=
  .spc (.rad 1251 (.leaf 8) (.leaf 9)) (.rad 1251 (.leaf 8) (.leaf 8)) (.rad 1251 (.leaf 8) (.leaf
  8))

private lemma csCert090_56_valid : checkCsCert 6 16 8 1217 1285 csCert090_56 = true := by decide

private def csCert090_57 : CsCert :=
  .spc (.rad 1319 (.leaf 9) (.leaf 9)) (.rad 1319 (.leaf 8) (.leaf 8)) (.rad 1319 (.leaf 8) (.leaf
  8))

private lemma csCert090_57_valid : checkCsCert 6 16 8 1285 1353 csCert090_57 = true := by decide

private def csCert090_58 : CsCert :=
  .rad 1285 (.spc (.leaf 8) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_58_valid : checkCsCert 6 17 8 1217 1353 csCert090_58 = true := by decide

private def csCert090_59 : CsCert :=
  .rad 1285 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 8))

private lemma csCert090_59_valid : checkCsCert 6 16 9 1217 1353 csCert090_59 = true := by decide

private def csCert090_60 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_60_valid : checkCsCert 6 18 8 1082 1217 csCert090_60 = true := by decide

private def csCert090_61 : CsCert :=
  .rad 1149 (.spc (.leaf 9) (.leaf 9) (.leaf 8)) (.spc (.leaf 8) (.leaf 8) (.leaf 8))

private lemma csCert090_61_valid : checkCsCert 6 19 8 1082 1217 csCert090_61 = true := by decide

private def csCert090_62 : CsCert :=
  .rad 1149 (.leaf 9) (.leaf 9)

private lemma csCert090_62_valid : checkCsCert 6 18 9 1082 1217 csCert090_62 = true := by decide

private def csCert090_63 : CsCert :=
  .spc (.rad 1285 (.leaf 8) (.leaf 8)) (.rad 1285 (.leaf 8) (.leaf 6)) (.rad 1285 (.leaf 8) (.leaf
  7))

private lemma csCert090_63_valid : checkCsCert 5 9 4 1217 1353 csCert090_63 = true := by decide

private def csCert090_64 : CsCert :=
  .rad 1217 (.spc (.rad 1149 (.leaf 8) (.leaf 8)) (.rad 1149 (.leaf 7) (.leaf 7)) (.leaf 9)) (.spc
  (.rad 1285 (.leaf 8) (.leaf 8)) (.rad 1285 (.leaf 8) (.leaf 7)) (.leaf 8))

private lemma csCert090_64_valid : checkCsCert 5 8 5 1082 1353 csCert090_64 = true := by decide

private def csCert090_65 : CsCert :=
  .rad 1420 (.spc (.rad 1386 (.leaf 9) (.leaf 9)) (.leaf 9) (.rad 1386 (.leaf 8) (.leaf 8))) (.spc
  (.rad 1454 (.leaf 8) (.leaf 8)) (.leaf 9) (.rad 1454 (.leaf 8) (.leaf 8)))

private lemma csCert090_65_valid : checkCsCert 6 16 8 1353 1488 csCert090_65 = true := by decide

private def csCert090_66 : CsCert :=
  .rad 1420 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.leaf 9)

private lemma csCert090_66_valid : checkCsCert 6 17 8 1353 1488 csCert090_66 = true := by decide

private def csCert090_67 : CsCert :=
  .rad 1420 (.spc (.rad 1386 (.leaf 8) (.leaf 8)) (.leaf 8) (.leaf 9)) (.spc (.leaf 9) (.leaf 8)
  (.leaf 8))

private lemma csCert090_67_valid : checkCsCert 6 16 9 1353 1488 csCert090_67 = true := by decide

private def csCert090_68 : CsCert :=
  .rad 1556 (.spc (.leaf 9) (.leaf 9) (.leaf 9)) (.spc (.leaf 9) (.leaf 8) (.leaf 9))

private lemma csCert090_68_valid : checkCsCert 6 16 8 1488 1624 csCert090_68 = true := by decide

private def csCert090_69 : CsCert :=
  .rad 1556 (.leaf 9) (.leaf 8)

private lemma csCert090_69_valid : checkCsCert 6 17 8 1488 1624 csCert090_69 = true := by decide

private def csCert090_70 : CsCert :=
  .rad 1556 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 9) (.leaf 8) (.leaf 8))

private lemma csCert090_70_valid : checkCsCert 6 16 9 1488 1624 csCert090_70 = true := by decide

private def csCert090_71 : CsCert :=
  .rad 1488 (.spc (.rad 1420 (.leaf 7) (.leaf 7)) (.leaf 7) (.leaf 8)) (.spc (.leaf 8) (.leaf 7)
  (.leaf 7))

private lemma csCert090_71_valid : checkCsCert 5 9 4 1353 1624 csCert090_71 = true := by decide

private def csCert090_72 : CsCert :=
  .rad 1488 (.spc (.rad 1420 (.leaf 8) (.leaf 8)) (.leaf 9) (.leaf 8)) (.spc (.rad 1556 (.leaf 9)
  (.leaf 8)) (.leaf 8) (.leaf 9))

private lemma csCert090_72_valid : checkCsCert 5 8 5 1353 1624 csCert090_72 = true := by decide

private def csCert090_73 : CsCert :=
  .rad 1217 (.spc (.rad 1149 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.leaf 8)) (.rad 1149 (.leaf 8)
  (.leaf 7)) (.rad 1149 (.leaf 8) (.leaf 7))) (.spc (.rad 1285 (.leaf 7) (.leaf 7)) (.leaf 9) (.leaf
  8))

private lemma csCert090_73_valid : checkCsCert 5 10 4 1082 1353 csCert090_73 = true := by decide

private def csCert090_74 : CsCert :=
  .rad 1217 (.spc (.rad 1149 (.leaf 8) (.leaf 7)) (.rad 1149 (.leaf 8) (.leaf 8)) (.leaf 8)) (.spc
  (.leaf 9) (.rad 1285 (.leaf 7) (.leaf 7)) (.leaf 8))

private lemma csCert090_74_valid : checkCsCert 5 11 4 1082 1353 csCert090_74 = true := by decide

private def csCert090_75 : CsCert :=
  .rad 1217 (.leaf 8) (.leaf 8)

private lemma csCert090_75_valid : checkCsCert 5 10 5 1082 1353 csCert090_75 = true := by decide

private def csCert090_76 : CsCert :=
  .spc (.rad 1488 (.spc (.leaf 7) (.leaf 7) (.leaf 7)) (.leaf 8)) (.rad 1488 (.spc (.leaf 8) (.leaf
  8) (.leaf 8)) (.leaf 9)) (.rad 1488 (.leaf 9) (.leaf 9))

private lemma csCert090_76_valid : checkCsCert 4 5 2 1353 1624 csCert090_76 = true := by decide

private def csCert090_77 : CsCert :=
  .rad 1353 (.spc (.rad 1217 (.spc (.leaf 8) (.leaf 7) (.leaf 7)) (.leaf 8)) (.rad 1217 (.leaf 7)
  (.leaf 6)) (.rad 1217 (.leaf 6) (.leaf 6))) (.spc (.rad 1488 (.leaf 8) (.leaf 7)) (.rad 1488
  (.leaf 7) (.leaf 7)) (.leaf 7))

private lemma csCert090_77_valid : checkCsCert 4 4 3 1082 1624 csCert090_77 = true := by decide

private def csCert090_78 : CsCert :=
  .spc (.rad 1691 (.spc (.leaf 9) (.leaf 8) (.leaf 8)) (.spc (.leaf 8) (.leaf 7) (.leaf 8))) (.rad
  1691 (.leaf 7) (.leaf 7)) (.rad 1691 (.leaf 9) (.leaf 8))

private lemma csCert090_78_valid : checkCsCert 5 8 4 1624 1759 csCert090_78 = true := by decide

private def csCert090_79 : CsCert :=
  .spc (.rad 1827 (.leaf 8) (.leaf 7)) (.leaf 8) (.rad 1827 (.leaf 7) (.leaf 7))

private lemma csCert090_79_valid : checkCsCert 5 8 4 1759 1895 csCert090_79 = true := by decide

private def csCert090_80 : CsCert :=
  .rad 1759 (.spc (.leaf 7) (.leaf 7) (.leaf 7)) (.leaf 9)

private lemma csCert090_80_valid : checkCsCert 5 9 4 1624 1895 csCert090_80 = true := by decide

private def csCert090_81 : CsCert :=
  .rad 1759 (.spc (.rad 1691 (.leaf 7) (.leaf 7)) (.leaf 7) (.leaf 8)) (.spc (.leaf 8) (.leaf 7)
  (.leaf 8))

private lemma csCert090_81_valid : checkCsCert 5 8 5 1624 1895 csCert090_81 = true := by decide

private def csCert090_82 : CsCert :=
  .rad 2030 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.spc (.leaf 8) (.leaf 7) (.leaf 9))

private lemma csCert090_82_valid : checkCsCert 5 8 4 1895 2166 csCert090_82 = true := by decide

private def csCert090_83 : CsCert :=
  .rad 2030 (.leaf 8) (.leaf 8)

private lemma csCert090_83_valid : checkCsCert 5 9 4 1895 2166 csCert090_83 = true := by decide

private def csCert090_84 : CsCert :=
  .rad 2030 (.spc (.leaf 8) (.leaf 7) (.leaf 8)) (.spc (.leaf 9) (.leaf 7) (.leaf 9))

private lemma csCert090_84_valid : checkCsCert 5 8 5 1895 2166 csCert090_84 = true := by decide

private def csCert090_85 : CsCert :=
  .rad 1895 (.spc (.rad 1759 (.leaf 8) (.leaf 8)) (.rad 1759 (.leaf 8) (.leaf 7)) (.rad 1759 (.leaf
  8) (.leaf 7))) (.spc (.rad 2030 (.leaf 7) (.leaf 7)) (.leaf 9) (.rad 2030 (.leaf 7) (.leaf 7)))

private lemma csCert090_85_valid : checkCsCert 4 5 2 1624 2166 csCert090_85 = true := by decide

private def csCert090_86 : CsCert :=
  .spc (.rad 1759 (.leaf 8) (.leaf 8)) (.rad 1759 (.leaf 7) (.leaf 7)) (.leaf 8)

private lemma csCert090_86_valid : checkCsCert 4 4 3 1624 1895 csCert090_86 = true := by decide

private def csCert090_87 : CsCert :=
  .rad 2030 (.spc (.leaf 8) (.leaf 7) (.leaf 7)) (.spc (.leaf 8) (.leaf 7) (.leaf 8))

private lemma csCert090_87_valid : checkCsCert 5 8 6 1895 2166 csCert090_87 = true := by decide

private def csCert090_88 : CsCert :=
  .rad 2030 (.leaf 7) (.leaf 7)

private lemma csCert090_88_valid : checkCsCert 5 9 6 1895 2166 csCert090_88 = true := by decide

private def csCert090_89 : CsCert :=
  .rad 2030 (.leaf 7) (.leaf 9)

private lemma csCert090_89_valid : checkCsCert 5 8 7 1895 2166 csCert090_89 = true := by decide

private lemma checkCsLeaf_sound {L a b loN hiN fuel : ℕ} (w : Word (Fin 3))
    {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hwL : w.length = L) (hwc : wordCoord w = (a, b))
    (hlo_pos : 0 < loN) (hhi_lt : 2 * hiN < 10000)
    (hx : x ∈ sierpinskiCylinder w) (hd_lo : (loN : ℝ) / 10000 ≤ d)
    (hd_hi : d ≤ (hiN : ℝ) / 10000)
    (hchk : checkCsLeaf L a b loN hiN fuel = true) :
    (9 / 10 : ℝ) ≤ ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal := by
  dsimp [checkCsLeaf] at hchk
  simp only [decide_eq_true_eq] at hchk
  rw [natPowAux_eq_pow _ 9 147 (by decide), natPowAux_eq_pow _ 9 233 (by decide),
    natPowAux_eq_pow _ 9 147 (by decide), natPowAux_eq_pow _ 9 233 (by decide)] at hchk
  let errN := bndErrN L 10000
  let cnt := cylUpper (3 * a + 1) (3 * b + 1) (3 * 2 ^ L) (hiN + errN) 10000 fuel 0 0 1
  let c := wordMap sierpinskiSim w sierpinskiBarycenter
  have hc_eq : c = triPt (((3 * a + 1 : ℕ) : ℝ) / (3 * 2 ^ L : ℕ))
      (((3 * b + 1 : ℕ) : ℝ) / (3 * 2 ^ L : ℕ)) := by
    dsimp [c]
    rw [sierpinskiBarycenter_eq_triPt, wordMap_triPt, hwc, hwL]
    congr 1 <;> push_cast <;> field_simp
  have hdist_xc : dist x c ≤ (errN : ℝ) / 10000 := by
    have hx_sub := sierpinskiCylinder_subset_sierpinskiSubtriangle w hx
    exact (sierpinskiSubtriangle_barycenter_dist_le w hx_sub).trans
      (hwL ▸ bndErrN_spec L 10000 (by decide))
  have hball_sub : Metric.closedBall x d ⊆
      Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / 10000) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have htri := dist_triangle z x c
    push_cast
    linarith
  have hcyl_ub := sierpinskiMeasure_le_cylUpper (cu := 3 * a + 1) (cv := 3 * b + 1)
    (cd := 3 * 2 ^ L) (rn := hiN + errN) (rd := 10000) (by positivity) (by decide) fuel []
  simp only [wordCoord_nil, List.length_nil, pow_zero, sierpinskiCylinder_nil,
    zero_add] at hcyl_ub
  rw [← hc_eq] at hcyl_ub
  have hmeas_inter : sierpinskiMeasure (Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / 10000)) =
      sierpinskiMeasure (sierpinskiGasket ∩
        Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / 10000)) := by
    rw [← measure_inter_add_sdiff (Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / 10000))
      isClosed_sierpinskiGasket.measurableSet]
    have h0 : sierpinskiMeasure (Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / 10000) \
        sierpinskiGasket) = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) sierpinskiMeasure_sierpinskiGasket_compl
    rw [h0, add_zero, Set.inter_comm]
  have hμ_le : sierpinskiMeasure (Metric.closedBall x d) ≤
      ENNReal.ofReal ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) := by
    calc sierpinskiMeasure (Metric.closedBall x d)
        ≤ sierpinskiMeasure (Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / 10000)) :=
          measure_mono hball_sub
      _ = sierpinskiMeasure (sierpinskiGasket ∩
            Metric.closedBall c (((hiN + errN : ℕ) : ℝ) / 10000)) := hmeas_inter
      _ ≤ ENNReal.ofReal ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) := hcyl_ub
  have hxS : x ∈ sierpinskiGasket := sierpinskiCylinder_subset_sierpinskiGasket w hx
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_lo
  have hμ_pos : 0 < (sierpinskiMeasure (Metric.closedBall x d)).toReal :=
    ENNReal.toReal_pos (sierpinskiMeasure_closedBall_pos hxS hd_pos).ne' (measure_ne_top _ _)
  have hμ_leR : (sierpinskiMeasure (Metric.closedBall x d)).toReal ≤
      (cnt : ℝ) * (1 / 3 : ℝ) ^ fuel := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hinv_eq : ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal =
      (2 * d) ^ sierpinskiDim / (sierpinskiMeasure (Metric.closedBall x d)).toReal := by
    rw [← ofReal_invClosedBallDensityReal hxS hd_pos,
      ENNReal.toReal_ofReal (by rw [invClosedBallDensityReal_eq_div hd_pos]; positivity),
      invClosedBallDensityReal_eq_div hd_pos]
  rw [hinv_eq, le_div_iff₀ hμ_pos]
  have h2lo_pos : 0 < 2 * ((loN : ℝ) / 10000) := by positivity
  have h2lo_lt : 2 * ((loN : ℝ) / 10000) < 1 := by
    have h1 : (loN : ℝ) / 10000 ≤ (hiN : ℝ) / 10000 := by linarith
    have h2 : 2 * ((hiN : ℝ) / 10000) < 1 := by
      have : (2 * hiN : ℝ) < 10000 := by exact_mod_cast hhi_lt
      linarith
    linarith
  have h2d_pow : (2 * ((loN : ℝ) / 10000)) ^ sierpinskiDim ≤ (2 * d) ^ sierpinskiDim :=
    Real.rpow_le_rpow h2lo_pos.le (by linarith) sierpinskiDim_pos.le
  have hrpow_s : (2 * ((loN : ℝ) / 10000)) ^ (233 / 147 : ℝ) ≤
      (2 * ((loN : ℝ) / 10000)) ^ sierpinskiDim :=
    Real.rpow_le_rpow_of_exponent_ge h2lo_pos h2lo_lt.le sierpinskiDim_rational_bounds.2.le
  have hnatR : (9 * (cnt : ℝ)) ^ 147 * (10000 : ℝ) ^ 233 ≤
      (2 * (loN : ℝ)) ^ 233 * (10 * (3 : ℝ) ^ fuel) ^ 147 := by
    have hnatR0 : (9 * (cnt : ℝ)) ^ 147 * (10000 : ℝ) ^ 233 ≤
        (10 * (3 : ℝ) ^ fuel) ^ 147 * (2 * (loN : ℝ)) ^ 233 := by
      exact_mod_cast hchk
    rwa [mul_comm ((10 * (3 : ℝ) ^ fuel) ^ 147) ((2 * (loN : ℝ)) ^ 233)] at hnatR0
  have hpow : ((9 / 10 : ℝ) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel)) ^ (147 : ℕ) ≤
      (2 * ((loN : ℝ) / 10000)) ^ (233 : ℕ) := by
    rw [show (9 / 10 : ℝ) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) =
        (9 * (cnt : ℝ)) / (10 * (3 : ℝ) ^ fuel) by
        rw [one_div, inv_pow]; ring,
      show 2 * ((loN : ℝ) / 10000) = (2 * (loN : ℝ)) / 10000 by ring,
      div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hnatR
  have hrat := rat_le_rpow_of_nat (by decide : 0 < 147) h2lo_pos hpow
  have hmain : (9 / 10 : ℝ) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) ≤ (2 * d) ^ sierpinskiDim :=
    hrat.trans (hrpow_s.trans h2d_pow)
  have hμ_mul : (9 / 10 : ℝ) * (sierpinskiMeasure (Metric.closedBall x d)).toReal ≤
      (9 / 10 : ℝ) * ((cnt : ℝ) * (1 / 3 : ℝ) ^ fuel) := by gcongr
  exact hμ_mul.trans hmain

private lemma checkCsCertGo_sound :
    ∀ (bound L a b loN hiN : ℕ) (w : Word (Fin 3))
      {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ} {c rest : List ℕ},
      w.length = L → wordCoord w = (a, b) → 0 < loN → 2 * hiN < 10000 →
      x ∈ sierpinskiCylinder w →
      (loN : ℝ) / 10000 ≤ d → d ≤ (hiN : ℝ) / 10000 →
      checkCsCertGo bound L a b loN hiN c = some rest →
      (9 / 10 : ℝ) ≤ ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    change none = some _ at h; cases h
  | bound + 1, L, a, b, loN, hiN, w, x, d, c, rest, hwL, hwc, hlo_pos, hhi_lt, hx, hd_lo,
      hd_hi, hchk => by
    cases c with
    | nil => change none = some rest at hchk; cases hchk
    | cons tag r =>
      dsimp [checkCsCertGo] at hchk
      split_ifs at hchk with h0 h1 h2
      · cases r with
        | nil => dsimp only at hchk; cases hchk
        | cons fuel rest' =>
          dsimp only at hchk
          split_ifs at hchk with hleaf
          exact checkCsLeaf_sound w hwL hwc hlo_pos hhi_lt hx hd_lo hd_hi hleaf
      · cases r with
        | nil => dsimp only at hchk; cases hchk
        | cons midL rest' =>
          dsimp only at hchk
          split_ifs at hchk with hif
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
          cases h1 : checkCsCertGo bound L a b loN midL rest' with
          | none => rw [h1] at hchk; cases hchk
          | some r1 =>
            rw [h1] at hchk
            dsimp only at hchk
            by_cases hle : d ≤ (midL : ℝ) / 10000
            · exact checkCsCertGo_sound bound L a b loN midL w hwL hwc hlo_pos
                (by omega) hx hd_lo hle h1
            · exact checkCsCertGo_sound bound L a b midL hiN w hwL hwc
                (by omega) hhi_lt hx (le_of_not_ge hle) hd_hi hchk
      · cases h1 : checkCsCertGo bound (L + 1) (2 * a) (2 * b) loN hiN r with
        | none => rw [h1] at hchk; cases hchk
        | some r1 =>
          rw [h1] at hchk
          dsimp only at hchk
          cases h2 : checkCsCertGo bound (L + 1) (2 * a + 1) (2 * b) loN hiN r1 with
          | none => rw [h2] at hchk; cases hchk
          | some r2 =>
            rw [h2] at hchk
            dsimp only at hchk
            rw [sierpinskiCylinder_eq_union_children w] at hx
            rcases hx with (hx0 | hx1) | hx2
            · exact checkCsCertGo_sound bound (L + 1) (2 * a) (2 * b) loN hiN (w ++ [0])
                (by simp [hwL]) (by rw [wordCoord_append_zero, hwc]) hlo_pos hhi_lt
                hx0 hd_lo hd_hi h1
            · exact checkCsCertGo_sound bound (L + 1) (2 * a + 1) (2 * b) loN hiN (w ++ [1])
                (by simp [hwL]) (by rw [wordCoord_append_one, hwc]) hlo_pos hhi_lt
                hx1 hd_lo hd_hi h2
            · exact checkCsCertGo_sound bound (L + 1) (2 * a) (2 * b + 1) loN hiN (w ++ [2])
                (by simp [hwL]) (by rw [wordCoord_append_two, hwc]) hlo_pos hhi_lt
                hx2 hd_lo hd_hi hchk

private def CsBound (L a b loN hiN : ℕ) : Prop :=
  ∀ (w : Word (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ),
    w.length = L → wordCoord w = (a, b) →
    x ∈ sierpinskiCylinder w →
    (loN : ℝ) / 10000 ≤ d → d ≤ (hiN : ℝ) / 10000 →
    (9 / 10 : ℝ) ≤ ((closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹).toReal

private lemma cs_leaf {L a b loN hiN : ℕ} {cert : CsCert}
    (hchk : checkCsCert L a b loN hiN cert = true) : CsBound L a b loN hiN := by
  intro w x d hwL hwc hx hd_lo hd_hi
  dsimp [checkCsCert] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  exact checkCsCertGo_sound (List.length cert + 1) L a b loN hiN w hwL hwc
    hchk.1.1 hchk.1.2 hx hd_lo hd_hi hchk.2

private lemma cs_rad {L a b loN hiN : ℕ} (midL : ℕ)
    (hl : CsBound L a b loN midL) (hr : CsBound L a b midL hiN) :
    CsBound L a b loN hiN := by
  intro w x d hwL hwc hx hd_lo hd_hi
  by_cases hle : d ≤ (midL : ℝ) / 10000
  · exact hl w x d hwL hwc hx hd_lo hle
  · exact hr w x d hwL hwc hx (le_of_not_ge hle) hd_hi

private lemma cs_spc {L a b loN hiN : ℕ}
    (h0 : CsBound (L + 1) (2 * a) (2 * b) loN hiN)
    (h1 : CsBound (L + 1) (2 * a + 1) (2 * b) loN hiN)
    (h2 : CsBound (L + 1) (2 * a) (2 * b + 1) loN hiN) :
    CsBound L a b loN hiN := by
  intro w x d hwL hwc hx hd_lo hd_hi
  rw [sierpinskiCylinder_eq_union_children w] at hx
  rcases hx with (hx0 | hx1) | hx2
  · exact h0 (w ++ [0]) x d (by simp [hwL]) (by rw [wordCoord_append_zero, hwc]) hx0 hd_lo hd_hi
  · exact h1 (w ++ [1]) x d (by simp [hwL]) (by rw [wordCoord_append_one, hwc]) hx1 hd_lo hd_hi
  · exact h2 (w ++ [2]) x d (by simp [hwL]) (by rw [wordCoord_append_two, hwc]) hx2 hd_lo hd_hi

private lemma csCert090_sound : CsBound 2 1 0 1082 2166 :=
  (cs_spc (cs_rad 1624 (cs_spc (cs_leaf csCert090_00_valid) (cs_rad 1353 (cs_spc (cs_leaf
  csCert090_01_valid) (cs_leaf csCert090_02_valid) (cs_leaf csCert090_03_valid)) (cs_leaf
  csCert090_04_valid)) (cs_rad 1353 (cs_spc (cs_rad 1217 (cs_leaf csCert090_05_valid) (cs_leaf
  csCert090_06_valid)) (cs_rad 1217 (cs_spc (cs_leaf csCert090_07_valid) (cs_leaf
  csCert090_08_valid) (cs_leaf csCert090_09_valid)) (cs_leaf csCert090_10_valid)) (cs_rad 1217
  (cs_spc (cs_leaf csCert090_11_valid) (cs_leaf csCert090_12_valid) (cs_rad 1149 (cs_leaf
  csCert090_13_valid) (cs_leaf csCert090_14_valid))) (cs_spc (cs_leaf csCert090_15_valid) (cs_leaf
  csCert090_16_valid) (cs_rad 1285 (cs_leaf csCert090_17_valid) (cs_leaf csCert090_18_valid)))))
  (cs_spc (cs_rad 1488 (cs_leaf csCert090_19_valid) (cs_leaf csCert090_20_valid)) (cs_leaf
  csCert090_21_valid) (cs_rad 1488 (cs_spc (cs_leaf csCert090_22_valid) (cs_leaf
  csCert090_23_valid) (cs_leaf csCert090_24_valid)) (cs_spc (cs_leaf csCert090_25_valid) (cs_leaf
  csCert090_26_valid) (cs_leaf csCert090_27_valid)))))) (cs_spc (cs_leaf csCert090_28_valid)
  (cs_leaf csCert090_29_valid) (cs_rad 1895 (cs_spc (cs_leaf csCert090_30_valid) (cs_leaf
  csCert090_31_valid) (cs_rad 1759 (cs_leaf csCert090_32_valid) (cs_leaf csCert090_33_valid)))
  (cs_spc (cs_leaf csCert090_34_valid) (cs_leaf csCert090_35_valid) (cs_leaf
  csCert090_36_valid))))) (cs_rad 1624 (cs_spc (cs_rad 1353 (cs_spc (cs_leaf csCert090_37_valid)
  (cs_leaf csCert090_38_valid) (cs_leaf csCert090_39_valid)) (cs_leaf csCert090_40_valid))
  (cs_leaf csCert090_41_valid) (cs_rad 1353 (cs_spc (cs_rad 1217 (cs_spc (cs_leaf
  csCert090_42_valid) (cs_leaf csCert090_43_valid) (cs_leaf csCert090_44_valid)) (cs_leaf
  csCert090_45_valid)) (cs_leaf csCert090_46_valid) (cs_rad 1217 (cs_spc (cs_leaf
  csCert090_47_valid) (cs_leaf csCert090_48_valid) (cs_leaf csCert090_49_valid)) (cs_leaf
  csCert090_50_valid))) (cs_leaf csCert090_51_valid))) (cs_leaf csCert090_52_valid)) (cs_rad 1624
  (cs_spc (cs_rad 1353 (cs_spc (cs_rad 1217 (cs_spc (cs_leaf csCert090_53_valid) (cs_leaf
  csCert090_54_valid) (cs_leaf csCert090_55_valid)) (cs_spc (cs_rad 1285 (cs_leaf
  csCert090_56_valid) (cs_leaf csCert090_57_valid)) (cs_leaf csCert090_58_valid) (cs_leaf
  csCert090_59_valid))) (cs_rad 1217 (cs_spc (cs_leaf csCert090_60_valid) (cs_leaf
  csCert090_61_valid) (cs_leaf csCert090_62_valid)) (cs_leaf csCert090_63_valid)) (cs_leaf
  csCert090_64_valid)) (cs_spc (cs_rad 1488 (cs_spc (cs_leaf csCert090_65_valid) (cs_leaf
  csCert090_66_valid) (cs_leaf csCert090_67_valid)) (cs_spc (cs_leaf csCert090_68_valid) (cs_leaf
  csCert090_69_valid) (cs_leaf csCert090_70_valid))) (cs_leaf csCert090_71_valid) (cs_leaf
  csCert090_72_valid))) (cs_rad 1353 (cs_spc (cs_leaf csCert090_73_valid) (cs_leaf
  csCert090_74_valid) (cs_leaf csCert090_75_valid)) (cs_leaf csCert090_76_valid)) (cs_leaf
  csCert090_77_valid)) (cs_spc (cs_rad 1895 (cs_spc (cs_rad 1759 (cs_leaf csCert090_78_valid)
  (cs_leaf csCert090_79_valid)) (cs_leaf csCert090_80_valid) (cs_leaf csCert090_81_valid)) (cs_spc
  (cs_leaf csCert090_82_valid) (cs_leaf csCert090_83_valid) (cs_leaf csCert090_84_valid)))
  (cs_leaf csCert090_85_valid) (cs_rad 1895 (cs_leaf csCert090_86_valid) (cs_spc (cs_leaf
  csCert090_87_valid) (cs_leaf csCert090_88_valid) (cs_leaf csCert090_89_valid))))))

/-- Unconditional certified lower bound on the centered Hausdorff measure of the Sierpinski gasket:
$0.90 \le C^s(S)$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_ge_090 :
    (90 / 100 : ℝ) ≤ (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal := by
  obtain ⟨x_star, d_star, hx_star, hd_star, _, hCs_eq⟩ :=
    exists_isMinOn_centeredHausdorffMeasure_sierpinskiGasket
  rw [hCs_eq]
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hd_lo : ((1082 : ℕ) : ℝ) / 10000 ≤ d_star := by
    have := hd_star.1; norm_num at this ⊢; linarith
  have hd_hi : d_star ≤ ((2166 : ℕ) : ℝ) / 10000 := by
    have := hd_star.2; norm_num at this ⊢; linarith
  have hwc : wordCoord [0, 1] = (1, 0) := rfl
  have hlen : ([0, 1] : Word (Fin 3)).length = 2 := rfl
  have h90 := csCert090_sound [0, 1] x_star d_star hlen hwc hx_star hd_lo hd_hi
  linarith

/-- `ENNReal` form of `centeredHausdorffMeasure_sierpinskiGasket_ge_090`:
$0.90 \le C^s(S)$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_ge_ofReal_090 :
    ENNReal.ofReal (90 / 100) ≤ centeredHausdorffMeasure sierpinskiDim sierpinskiGasket := by
  have hne_top : centeredHausdorffMeasure sierpinskiDim sierpinskiGasket ≠ ⊤ :=
    centeredHausdorffMeasure_sierpinskiGasket_pos_and_lt_top.2.ne
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal centeredHausdorffMeasure_sierpinskiGasket_ge_090

/-- Unconditional Example 16 lower bound at exact $D_{14}$:
$0.491565 \le C^s\lfloor_S(B(x_b, D_{14}))$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_ge :
    (491565 / 1000000 : ℝ) ≤
      (centeredHausdorffMeasure sierpinskiDim
        (sierpinskiGasket ∩
          Metric.closedBall sierpinskiBarycenter barySphericalRadius14)).toReal := by
  rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  have hCs := centeredHausdorffMeasure_sierpinskiGasket_ge_090
  have hμ := sierpinskiMeasure_closedBall_barycenter_D14_bounds.1
  calc (491565 / 1000000 : ℝ)
      ≤ (90 / 100 : ℝ) * (546184 / 1000000 : ℝ) := by norm_num
    _ ≤ (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
          (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter
            barySphericalRadius14)).toReal :=
        mul_le_mul hCs hμ (by positivity) ENNReal.toReal_nonneg

/-- Unconditional Example 16 lower bound at the rounded radius $0.3108$:
$0.491565 \le C^s\lfloor_S(B(x_b, 0.3108))$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge :
    (491565 / 1000000 : ℝ) ≤
      (centeredHausdorffMeasure sierpinskiDim
        (sierpinskiGasket ∩ Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal := by
  rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  have hCs := centeredHausdorffMeasure_sierpinskiGasket_ge_090
  have hμ := sierpinskiMeasure_closedBall_barycenter_03108_bounds.1
  calc (491565 / 1000000 : ℝ)
      ≤ (90 / 100 : ℝ) * (546184 / 1000000 : ℝ) := by norm_num
    _ ≤ (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
          (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (3108 / 10000))).toReal :=
        mul_le_mul hCs hμ (by positivity) ENNReal.toReal_nonneg

end UnconditionalLowerBounds

end Papers.arxiv_2301_08298
