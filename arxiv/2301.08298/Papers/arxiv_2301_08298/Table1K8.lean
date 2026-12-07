module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.Table1K8Part1
public import Papers.arxiv_2301_08298.Table1K8Part2
public import Papers.arxiv_2301_08298.Table1K8Part3
public import Papers.arxiv_2301_08298.Table1K8To14

/-!
# Table 1 ($k = 8$) Exhaustive Global Optimality

This module combines the certified branch-and-bound parts `Table1K8Part1`–`Table1K8Part3` with the
candidate evaluation in `Table1K8To14` to prove exhaustive global optimality of the Table 1
($k = 8$) entry from Marta Llorente, María Eugenia Mera, and Manuel Morán, *"On the Centred
Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. `discreteCenteredApprox_8_eq`:
   $C_8 = (6561 / 920)(\sqrt{343} / 64)^s \in [0.999143, 0.999144]$.
2. `discreteCenteredApprox_8_bounds`: $0.999143 \le C_8 \le 0.999144$.
3. `discreteCenteredLowerBound_8_bounds`: $0.894667 \le C_8^{\inf} \le 0.894668$.
4. `table1_k8_theorem10`: Theorem 10 instantiated at $(x_8, d_8)$.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section Table1K8

private noncomputable def dStar8 : ℝ := Real.sqrt 343 / 128

private lemma dStar8_pos : 0 < dStar8 := by
  dsimp [dStar8]; positivity

private lemma dStar8_sq :
    dStar8 ^ 2 = (343 : ℝ) / ((128 * 128 : ℕ) : ℝ) := by
  dsimp [dStar8]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma k8_checkQCert_all {a b : ℕ} (ha : 32 ≤ a) (hab : a + b ≤ 64)
    (hgrid : isApproxGrid 7 a b = true) :
    ∃ c, checkQCert 128 7 343 920 a b 192 824 c = true := by
  have hpart :
      ((32 ≤ a ∧ a < 34) ∨ (a = 34 ∧ b ≤ 13)) ∨
      ((a = 34 ∧ 14 ≤ b) ∨ (35 ≤ a ∧ a ≤ 41) ∨ (a = 42 ∧ b = 0)) ∨
      ((a = 42 ∧ 1 ≤ b) ∨ (43 ≤ a ∧ a ≤ 64)) := by omega
  rcases hpart with h1 | h2 | h3
  · exact k8Part1_checkQCert h1 hab hgrid
  · exact k8Part2_checkQCert h2 hab hgrid
  · exact k8Part3_checkQCert h3 hab hgrid

/-- Table 1 ($k = 8$) exact discrete approximation:
$C_8 = (6561 / 920)(\sqrt{343} / 64)^s \approx 0.999143$. -/
theorem discreteCenteredApprox_8_eq :
    discreteCenteredApprox 8 = (6561 / 920 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim := by
  have hne := discreteCenteredCandidates_nonempty (k := 8) (by decide)
  have hub : discreteCenteredApprox 8 ≤
      (6561 / 920 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim := by
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne),
      ← table1_k8_invDensity_eq]
    exact Finset.inf'_le _ table1_k8_candidate_mem
  have hlb : (6561 / 920 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim ≤
      discreteCenteredApprox 8 := by
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne)]
    refine Finset.le_inf' hne _ fun cand hcand ↦ ?_
    classical
    simp only [discreteCenteredCandidates_def, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at hcand
    rcases hcand with ⟨⟨⟨x, y⟩, ⟨⟨hxA, hx01⟩, hyA⟩, rfl⟩, hd_lo, hd_hi⟩
    dsimp only at hxA hx01 hyA hd_lo hd_hi ⊢
    obtain ⟨a, b, rfl, hgrid⟩ := mem_sierpinskiApproxSet_triPt_grid hxA
    obtain ⟨c, e, rfl, _⟩ := mem_sierpinskiApproxSet_triPt_grid hyA
    have hx01' : triPt ((a : ℝ) / 128) ((b : ℝ) / 128) ∈ sierpinskiCylinder [0, 1] := by
      simpa only [show (2 : ℝ) ^ (7 : ℕ) = 128 by norm_num] using hx01
    obtain ⟨ha32, hab64⟩ := sierpinskiCylinder_zero_one_triPt_bounds_m (m := 7) (by decide)
      (by simpa only [show (2 : ℝ) ^ (7 : ℕ) = 128 by norm_num] using hx01')
    norm_num only at ha32 hab64
    norm_num only at hxA hx01 ⊢
    let q := natTriSqDiff a b c e
    have hq_sq : dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
        (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)) ^ 2 = (q : ℝ) / ((128 * 128 : ℕ) : ℝ) := by
      rw [dist_sq_triPt]
      have heq := natTriSqDiff_eq_real a b c e
      dsimp [q]
      have hdiv : (((c : ℝ) / 128 - (a : ℝ) / 128) ^ 2 +
            ((c : ℝ) / 128 - (a : ℝ) / 128) * ((e : ℝ) / 128 - (b : ℝ) / 128) +
            ((e : ℝ) / 128 - (b : ℝ) / 128) ^ 2) =
          (((c : ℝ) - a) ^ 2 + ((c : ℝ) - a) * ((e : ℝ) - b) + ((e : ℝ) - b) ^ 2) /
            ((128 * 128 : ℕ) : ℝ) := by
        norm_num; ring
      rw [hdiv, ← heq]
      norm_num
    have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
    have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
    have hdist_lo : (17320508 / 160000000 : ℝ) <
        dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128)) (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)) := by
      linarith
    have hdist_hi : dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
        (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)) < (224319 / 1000000 : ℝ) := by
      norm_num at hd_hi; linarith
    have hsq_lo : (17320508 / 160000000 : ℝ) ^ 2 < (q : ℝ) / ((128 * 128 : ℕ) : ℝ) := by
      rw [← hq_sq]
      exact pow_lt_pow_left₀ hdist_lo (by positivity) (by decide)
    have hsq_hi : (q : ℝ) / ((128 * 128 : ℕ) : ℝ) < (224319 / 1000000 : ℝ) ^ 2 := by
      rw [← hq_sq]
      exact pow_lt_pow_left₀ hdist_hi dist_nonneg (by decide)
    have hq_lo_R : (191 : ℝ) < q := by norm_num at hsq_lo; linarith
    have hq_hi_R : (q : ℝ) < 825 := by norm_num at hsq_hi; linarith
    have hq_lo : 192 ≤ q := Nat.lt_of_lt_of_le (by decide) (by exact_mod_cast hq_lo_R : 191 < q)
    have hq_hi : q ≤ 824 := Nat.lt_succ_iff.mp (by exact_mod_cast hq_hi_R)
    obtain ⟨cert, hcert_ok⟩ := k8_checkQCert_all ha32 hab64 hgrid
    have hd_pos : 0 < dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
        (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)) := by linarith
    have hsound := checkQCert_sound (by decide : 0 < 128) (by decide : 0 < 343)
      (by decide : 0 < 920) cert (by decide : 0 < 192) hq_lo hq_hi hcert_ok
      hd_pos dStar8_pos hq_sq dStar8_sq
    have hμ_eq : sierpinskiApproxMeasure 8
        (Metric.closedBall (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))
          (dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
            (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)))) =
        ENNReal.ofReal ((wordTipSum [] 7 (Metric.closedBall (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))
          (dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
            (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)))) : ℝ) * (1 / 3 : ℝ) ^ 8) := by
      rw [show (8 : ℕ) = 7 + 1 from rfl,
        sierpinskiApproxMeasure_eq_wordTipSum 7 Metric.isClosed_closedBall.measurableSet]
    have hμ_pos : 0 < sierpinskiApproxMeasure 8
        (Metric.closedBall (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))
          (dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
            (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)))) :=
      sierpinskiApproxMeasure_pos_of_mem_approxSet (by decide : 1 ≤ 8) hxA
        (Metric.mem_closedBall_self dist_nonneg)
    have hsum_ne : wordTipSum [] 7 (Metric.closedBall (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))
        (dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
          (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)))) ≠ 0 := by
      intro hw0
      rw [hμ_eq, hw0, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at hμ_pos
      exact lt_irrefl 0 hμ_pos
    have hsum_pos : 0 < (wordTipSum [] 7 (Metric.closedBall (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))
        (dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
          (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)))) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsum_ne)
    rw [inv_closedBallDensity_approx_eq_div_local (by decide : 1 ≤ 8)
      (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)) hd_pos, hμ_eq]
    have hmul_pos : 0 < (wordTipSum [] 7 (Metric.closedBall (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))
        (dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
          (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)))) : ℝ) * (1 / 3 : ℝ) ^ 8 :=
      mul_pos hsum_pos (by positivity)
    rw [ENNReal.toReal_ofReal hmul_pos.le, le_div_iff₀ hmul_pos]
    have h2r : 2 * dStar8 = Real.sqrt 343 / 64 := by dsimp [dStar8]; ring
    rw [h2r] at hsound
    have hsound' : (wordTipSum [] 7 (Metric.closedBall (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))
        (dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
          (triPt ((a : ℝ) / 128) ((b : ℝ) / 128)))) : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim ≤
        (920 : ℝ) * (2 * dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
          (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))) ^ sierpinskiDim := by
      simpa only [Nat.cast_ofNat] using hsound
    calc ((6561 / 920 : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim) *
          ((wordTipSum [] 7 _ : ℝ) * (1 / 3 : ℝ) ^ 8)
        = (1 / 920 : ℝ) * ((wordTipSum [] 7 _ : ℝ) * (Real.sqrt 343 / 64) ^ sierpinskiDim) := by
          ring
      _ ≤ (1 / 920 : ℝ) * ((920 : ℝ) * (2 * dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
            (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))) ^ sierpinskiDim) :=
          mul_le_mul_of_nonneg_left hsound' (by norm_num)
      _ = (2 * dist (triPt ((c : ℝ) / 128) ((e : ℝ) / 128))
            (triPt ((a : ℝ) / 128) ((b : ℝ) / 128))) ^ sierpinskiDim := by ring
  exact le_antisymm hub hlb

/-- Table 1 ($k = 8$) certified bounds on $C_8$:
$0.999143 \le C_8 \le 0.999144$. -/
theorem discreteCenteredApprox_8_bounds :
    (999143 / 1000000 : ℝ) ≤ discreteCenteredApprox 8 ∧
      discreteCenteredApprox 8 ≤ (999144 / 1000000 : ℝ) := by
  rw [discreteCenteredApprox_8_eq, ← table1_k8_invDensity_eq]
  exact table1_k8_invDensity_bounds

/-- Table 1 ($k = 8$) certified bounds on $C_8^{\inf}$:
$0.894667 \le C_8^{\inf} \le 0.894668$. -/
theorem discreteCenteredLowerBound_8_bounds :
    (894667 / 1000000 : ℝ) ≤ discreteCenteredLowerBound 8 ∧
      discreteCenteredLowerBound 8 ≤ (894668 / 1000000 : ℝ) := by
  rw [discreteCenteredLowerBound_def, discreteCenteredApprox_8_eq, ← table1_k8_invDensity_eq]
  exact table1_k8_scaled_invDensity_bounds

/-- Theorem 10 instantiated at Table 1's $k = 8$ minimizer $(x_8, d_8)$:
$0.894667 \le C_8^{\inf} \le C^s(S) \le C_8^{\sup} \le 1.068851$. -/
theorem table1_k8_theorem10 :
    discreteCenteredLowerBound 8 ≤
        (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 8 table1Point6 table1Radius8 :=
  discreteCentered_bounds (k := 8) (by decide) table1_k8_candidate_mem
    (table1_k8_invDensity_eq.trans discreteCenteredApprox_8_eq.symm)

end Table1K8

end Papers.arxiv_2301_08298
