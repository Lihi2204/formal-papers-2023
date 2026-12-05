module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Han, Sanjeev Saxena, "Storage in
   Computational Geometry", arXiv:2302.11821, https://arxiv.org/abs/2302.11821. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11821.Section2Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Refutation: Non-Recoverability from the 5-Real, 2-Rational Code (`arXiv:2302.11821`)

This module proves a refutation of the core recovery claim in Section 2
(`main.tex:385-393`) of Yijie Han and Sanjeev Saxena, *Storage in Computational Geometry*
(`arXiv:2302.11821`).

Section 2 stores 5 real numbers and 2 rational numbers: `angleB1`, `angleB2`,
`dist a b / dist b c`, apex `B = (i, j)` (one rational, one real coordinate), and an auxiliary
point `(x₀, y₀)` on `L` (one rational, one real coordinate), and claims (`main.tex:391-393`)
that because `L₄, L₅, L₆` intersect at `(i, j)` and `L` passes through `(x₀, y₀)`, the lines
`L, L₄, L₅, L₆`, points `a, b, c`, and all six slopes are fixed.

In reality, knowing the relative angles between `L` and `L₄, L₅, L₆`, one point `B` of
`L₄ ∩ L₅ ∩ L₆`, and a single point `(x₀, y₀)` on `L` leaves a full 1-parameter continuous
rotational degree of freedom: rotating `L` about `(x₀, y₀)` by any small angle `θ` while
rotating `L₄, L₅, L₆` about `B` by the same angle `θ` preserves every stored quantity
identically while changing all six slopes.

## Main results

* `rotatedSixLineConfig` and `sixLineConfig_nonempty`: explicit 1-parameter family of valid,
  non-degenerate `SixLineConfig`s for `θ ∈ [0, π / 12]` and unconditional non-vacuity witness.
* `rotatedSixLineConfig_storedCode_eq`: every member of the continuum family shares the exact
  same `StoredSection2Code` (all 5 real numbers and both rational numbers).
* `rotatedSixLineConfig_slopes_ne`: distinct angles `θ₁ ≠ θ₂` in `[0, π / 12]` produce
  distinct slope 6-tuples (in fact strictly increasing `slopes 3`).
* `exists_distinct_configs_same_stored_code` and `no_recovery_function_from_section2_code`:
  no function `StoredSection2Code → (Fin 6 → ℝ)` can recover the six slopes from Section 2's
  stored code.
* `no_recovery_even_with_absolute_two_angles`: even if `(b₁, b₂)` were instead interpreted as
  the absolute slopes of `L₄` and `L₅`, the stored data still fails to determine `L₆` and the
  six slopes.
* `no_simultaneous_rational_scale_apex_and_intersection`: explains why `(x₀, y₀)` cannot be
  fixed to the distinguished intersection `a = L₁ ∩ L₄ ∩ L` simultaneously with `B` having a
  rational coordinate under scaling around `A = (0, 0)`.
-/

public section

namespace Papers.arxiv_2302_11821

/-! ### Explicit 1-parameter continuum of `SixLineConfig`s sharing the same stored code -/

/-- The fixed 5-real, 2-rational stored code shared by the entire rotational family
`rotatedSixLineConfig θ` (`θ ∈ [0, π / 12]`). -/
noncomputable def sharedRefutationCode : StoredSection2Code where
  angleB1 := Real.pi / 12
  angleB2 := Real.pi / 12
  lengthRatio := transversalRatio (Real.pi / 12) (Real.pi / 12) (Real.pi / 6)
  apexBCode := ⟨.xRational, 4, 0⟩
  transversalPtCode := ⟨.xRational, 0, 1⟩

private theorem rotated_offset_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 12) :
    0 < Real.cos θ + 4 * Real.sin θ := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  linarith

private theorem distinct_slopes_from_origin_of_line {P₀ p q : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ lineOfPointAngle P₀ θ)
    (hp : p ∈ lineOfPointAngle P₀ θ) (hq : q ∈ lineOfPointAngle P₀ θ)
    (hpx : p 0 ≠ 0) (hqx : q 0 ≠ 0) (hpq : p ≠ q) :
    p 1 / p 0 ≠ q 1 / q 0 := by
  intro hslope
  rw [mem_lineOfPointAngle_iff] at hp hq h0
  have h0_ne : -P₀ 1 * Real.cos θ ≠ -P₀ 0 * Real.sin θ := by
    simpa using h0
  have hcross : p 1 * q 0 = q 1 * p 0 :=
    (div_eq_div_iff hpx hqx).mp hslope
  have hdiff : (p 0 - q 0) * (P₀ 1 * Real.cos θ - P₀ 0 * Real.sin θ) = 0 := by
    have h1 : p 1 * Real.cos θ - p 0 * Real.sin θ = P₀ 1 * Real.cos θ - P₀ 0 * Real.sin θ := by
      linarith
    have h2 : q 1 * Real.cos θ - q 0 * Real.sin θ = P₀ 1 * Real.cos θ - P₀ 0 * Real.sin θ := by
      linarith
    calc
      (p 0 - q 0) * (P₀ 1 * Real.cos θ - P₀ 0 * Real.sin θ)
          = p 0 * (q 1 * Real.cos θ - q 0 * Real.sin θ) -
              q 0 * (p 1 * Real.cos θ - p 0 * Real.sin θ) := by
            rw [h1, h2]; ring
      _ = (q 1 * p 0 - p 1 * q 0) * Real.cos θ := by ring
      _ = 0 := by rw [hcross, sub_self, zero_mul]
  rcases mul_eq_zero.mp hdiff with hx_eq | hP0_eq
  · have hx : p 0 = q 0 := sub_eq_zero.mp hx_eq
    have hy : p 1 = q 1 := by
      rw [hx] at hslope
      exact (div_left_inj₀ hqx).mp hslope
    apply hpq
    ext i
    fin_cases i <;> assumption
  · exact h0_ne (by linarith)

/-- Construct a valid `SixLineConfig` for every rotation angle `θ ∈ [0, π / 12]`, keeping
`B = (4, 0)`, `P₀ = (0, 1)`, `b₁ = π / 12`, `b₂ = π / 12`, and relative angle `C = π / 6`
fixed while rotating `(L, L₄, L₅, L₆)` by `θ`. -/
noncomputable def rotatedSixLineConfig (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 12) :
    SixLineConfig :=
  let B : EuclideanSpace ℝ (Fin 2) := mkPt2 4 0
  let P₀ : EuclideanSpace ℝ (Fin 2) := mkPt2 0 1
  let h : ℝ := Real.cos θ + 4 * Real.sin θ
  let a := rayTransversalPt B θ h (Real.pi / 6)
  let b := rayTransversalPt B θ h (Real.pi / 4)
  let c := rayTransversalPt B θ h (Real.pi / 3)
  let m₁ := a 1 / a 0
  let m₂ := b 1 / b 0
  let m₃ := c 1 / c 0
  let m₄ := Real.tan (θ + Real.pi / 6)
  let m₅ := Real.tan (θ + Real.pi / 4)
  let m₆ := Real.tan (θ + Real.pi / 3)
  have hh_pos : 0 < h := rotated_offset_pos hθ0 hθ1
  have hcos_θ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos4 : 0 < Real.cos (θ + Real.pi / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos5 : 0 < Real.cos (θ + Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos6 : 0 < Real.cos (θ + Real.pi / 3) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs6 : 0 < Real.sin (Real.pi / 6) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs4 : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs3 : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hax : 0 < a 0 := by
    dsimp [a]
    rw [rayTransversalPt_zero]
    simp only [B, mkPt2_zero]
    have : 0 < h / Real.sin (Real.pi / 6) * Real.cos (θ + Real.pi / 6) := by positivity
    linarith
  have hbx : 0 < b 0 := by
    dsimp [b]
    rw [rayTransversalPt_zero]
    simp only [B, mkPt2_zero]
    have : 0 < h / Real.sin (Real.pi / 4) * Real.cos (θ + Real.pi / 4) := by positivity
    linarith
  have hcx : 0 < c 0 := by
    dsimp [c]
    rw [rayTransversalPt_zero]
    simp only [B, mkPt2_zero]
    have : 0 < h / Real.sin (Real.pi / 3) * Real.cos (θ + Real.pi / 3) := by positivity
    linarith
  have hP₀_off : (P₀ 1 - B 1) * Real.cos θ - (P₀ 0 - B 0) * Real.sin θ = h := by
    simp only [P₀, B, h, mkPt2_zero, mkPt2_one]; ring
  have haL : a ∈ lineOfPointAngle P₀ θ := rayTransversalPt_mem_transversal hP₀_off hs6.ne'
  have hbL : b ∈ lineOfPointAngle P₀ θ := rayTransversalPt_mem_transversal hP₀_off hs4.ne'
  have hcL : c ∈ lineOfPointAngle P₀ θ := rayTransversalPt_mem_transversal hP₀_off hs3.ne'
  have h0_not_L : (0 : EuclideanSpace ℝ (Fin 2)) ∉ lineOfPointAngle P₀ θ := by
    rw [mem_lineOfPointAngle_iff]
    simp only [P₀, PiLp.zero_apply, mkPt2_zero, mkPt2_one]
    linarith
  have hd12 :
      0 < Real.cos (Real.pi / 6) / Real.sin (Real.pi / 6) -
            Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) :=
    sub_pos.mpr (strictAntiOn_cot_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos]))
  have hd23 :
      0 < Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) -
            Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3) :=
    sub_pos.mpr (strictAntiOn_cot_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos]))
  have hab_ne : a ≠ b := by
    intro heq
    have hsub := rayTransversalPt_sub B θ h (Real.pi / 6) (Real.pi / 4) hs6.ne' hs4.ne'
    change a - b = _ at hsub
    rw [heq, sub_self] at hsub
    have hn := congrArg (fun v ↦ ‖v‖) hsub.symm
    rw [norm_smul, norm_unitDir, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn
    have : 0 < h * (Real.cos (Real.pi / 6) / Real.sin (Real.pi / 6) -
        Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)) := mul_pos hh_pos hd12
    linarith
  have hbc_ne : b ≠ c := by
    intro heq
    have hsub := rayTransversalPt_sub B θ h (Real.pi / 4) (Real.pi / 3) hs4.ne' hs3.ne'
    change b - c = _ at hsub
    rw [heq, sub_self] at hsub
    have hn := congrArg (fun v ↦ ‖v‖) hsub.symm
    rw [norm_smul, norm_unitDir, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn
    have : 0 < h * (Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) -
        Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3)) := mul_pos hh_pos hd23
    linarith
  have hac_ne : a ≠ c := by
    intro heq
    have hsub := rayTransversalPt_sub B θ h (Real.pi / 6) (Real.pi / 3) hs6.ne' hs3.ne'
    change a - c = _ at hsub
    rw [heq, sub_self] at hsub
    have hn := congrArg (fun v ↦ ‖v‖) hsub.symm
    rw [norm_smul, norm_unitDir, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn
    have hd13 :
        0 < Real.cos (Real.pi / 6) / Real.sin (Real.pi / 6) -
              Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3) := by linarith
    have : 0 < h * (Real.cos (Real.pi / 6) / Real.sin (Real.pi / 6) -
        Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3)) := mul_pos hh_pos hd13
    linarith
  { slopes := ![m₁, m₂, m₃, m₄, m₅, m₆]
    apexBCode := ⟨.xRational, 4, 0⟩
    transversalPtCode := ⟨.xRational, 0, 1⟩
    transversalAngle := θ
    ptA := a
    ptB := b
    ptC := c
    angleB1 := Real.pi / 12
    angleB2 := Real.pi / 12
    angleL4 := Real.pi / 6
    apexB_ne_zero := by
      intro h0
      have hx := congrFun (congrArg WithLp.ofLp h0) 0
      simp at hx
    origin_not_mem_transversal := by
      simpa [P₀] using h0_not_L
    apexB_not_mem_transversal := by
      rw [mem_lineOfPointAngle_iff]
      simp only [RationalCoordPoint.toPt_xRational, Rat.cast_ofNat, Rat.cast_zero,
        mkPt2_zero, mkPt2_one]
      linarith
    slopes_left_inj := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij
          (distinct_slopes_from_origin_of_line h0_not_L haL hbL hax.ne' hbx.ne' hab_ne)
      · exact absurd hij
          (distinct_slopes_from_origin_of_line h0_not_L haL hcL hax.ne' hcx.ne' hac_ne)
      · exact absurd hij.symm
          (distinct_slopes_from_origin_of_line h0_not_L haL hbL hax.ne' hbx.ne' hab_ne)
      · rfl
      · exact absurd hij
          (distinct_slopes_from_origin_of_line h0_not_L hbL hcL hbx.ne' hcx.ne' hbc_ne)
      · exact absurd hij.symm
          (distinct_slopes_from_origin_of_line h0_not_L haL hcL hax.ne' hcx.ne' hac_ne)
      · exact absurd hij.symm
          (distinct_slopes_from_origin_of_line h0_not_L hbL hcL hbx.ne' hcx.ne' hbc_ne)
      · rfl
    slopes_right_inj := by
      have hm45 : m₄ < m₅ := Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
      have hm56 : m₅ < m₆ := Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
      intro i j hij
      fin_cases i <;> fin_cases j <;> (try rfl) <;> (exfalso; dsimp at hij; linarith)
    ptA_mem_transversal := by simpa [P₀] using haL
    ptB_mem_transversal := by simpa [P₀] using hbL
    ptC_mem_transversal := by simpa [P₀] using hcL
    ptA_mem_L1 := by
      rw [mem_lineOfPointSlope_iff]
      simp only [Matrix.cons_val_zero, PiLp.zero_apply, sub_zero]
      dsimp [m₁]
      field_simp [hax.ne']
    ptB_mem_L2 := by
      rw [mem_lineOfPointSlope_iff]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply, sub_zero]
      dsimp [m₂]
      field_simp [hbx.ne']
    ptC_mem_L3 := by
      rw [mem_lineOfPointSlope_iff]
      simp only [Matrix.cons_val, PiLp.zero_apply, sub_zero]
      dsimp [m₃]
      field_simp [hcx.ne']
    ptA_mem_L4 := by
      have h1 := rayTransversalPt_mem_rayLine B θ h (Real.pi / 6)
      rw [lineOfPointAngle_eq_lineOfPointSlope hcos4.ne'] at h1
      simpa [B, m₄] using h1
    ptB_mem_L5 := by
      have h1 := rayTransversalPt_mem_rayLine B θ h (Real.pi / 4)
      rw [lineOfPointAngle_eq_lineOfPointSlope hcos5.ne'] at h1
      simpa [B, m₅] using h1
    ptC_mem_L6 := by
      have h1 := rayTransversalPt_mem_rayLine B θ h (Real.pi / 3)
      rw [lineOfPointAngle_eq_lineOfPointSlope hcos6.ne'] at h1
      simpa [B, m₆] using h1
    ptB_between := by
      set d12 := Real.cos (Real.pi / 6) / Real.sin (Real.pi / 6) -
        Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)
      set d23 := Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) -
        Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3)
      set t := d12 / (d12 + d23)
      refine ⟨t, div_pos hd12 (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
      have hAB : a - b = (h * d12) • unitDir θ :=
        rayTransversalPt_sub B θ h (Real.pi / 6) (Real.pi / 4) hs6.ne' hs4.ne'
      have hAC : a - c = (h * (d12 + d23)) • unitDir θ := by
        have h' := rayTransversalPt_sub B θ h (Real.pi / 6) (Real.pi / 3) hs6.ne' hs3.ne'
        have hsum : Real.cos (Real.pi / 6) / Real.sin (Real.pi / 6) -
            Real.cos (Real.pi / 3) / Real.sin (Real.pi / 3) = d12 + d23 := by
          dsimp [d12, d23]; ring
        rw [hsum] at h'
        exact h'
      have hstep : a - b = t • (a - c) := by
        rw [hAB, hAC, smul_smul]
        congr 1
        dsimp [t]
        field_simp [(by linarith : d12 + d23 ≠ 0)]
      have hb_eq : b = a - t • (a - c) := by
        rw [← hstep]; abel
      rw [hb_eq]
      module
    ptA_ne_ptC := hac_ne
    angleB1_pos := by linarith [Real.pi_pos]
    angleB2_pos := by linarith [Real.pi_pos]
    angleL4_pos := by linarith [Real.pi_pos]
    angle_sum_lt_pi := by linarith [Real.pi_pos]
    cos_L4_ne_zero := hcos4.ne'
    slope3_eq := rfl
    cos_L5_ne_zero := by
      have : θ + Real.pi / 6 + Real.pi / 12 = θ + Real.pi / 4 := by ring
      rw [this]; exact hcos5.ne'
    slope4_eq := by
      have : θ + Real.pi / 6 + Real.pi / 12 = θ + Real.pi / 4 := by ring
      rw [this]; rfl
    cos_L6_ne_zero := by
      have : θ + Real.pi / 6 + Real.pi / 12 + Real.pi / 12 = θ + Real.pi / 3 := by ring
      rw [this]; exact hcos6.ne'
    slope5_eq := by
      have : θ + Real.pi / 6 + Real.pi / 12 + Real.pi / 12 = θ + Real.pi / 3 := by ring
      rw [this]; rfl
    euclideanAngle_aBb := by
      have h1 := euclideanAngle_rayTransversalPt (α₁ := Real.pi / 6) (α₂ := Real.pi / 4)
        B θ hh_pos.ne'
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
      have hdiff : Real.pi / 4 - Real.pi / 6 = Real.pi / 12 := by ring
      rw [hdiff] at h1
      simpa [B, a, b] using h1
    euclideanAngle_bBc := by
      have h1 := euclideanAngle_rayTransversalPt (α₁ := Real.pi / 4) (α₂ := Real.pi / 3)
        B θ hh_pos.ne'
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
      have hdiff : Real.pi / 3 - Real.pi / 4 = Real.pi / 12 := by ring
      rw [hdiff] at h1
      simpa [B, b, c] using h1 }

/-- Standing-hypothesis non-vacuity witness for Section 2 (`main.tex:331-393`):
`SixLineConfig` is inhabited by a concrete non-degenerate configuration with six distinct
finite slopes. -/
theorem sixLineConfig_nonempty : Nonempty SixLineConfig :=
  ⟨rotatedSixLineConfig 0 le_rfl (by linarith [Real.pi_pos])⟩

/-- Every configuration in the rotational continuum `rotatedSixLineConfig θ` (`θ ∈ [0, π / 12]`)
has the exact same Section 2 stored 5-real, 2-rational code `sharedRefutationCode`. -/
theorem rotatedSixLineConfig_storedCode_eq (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 12) :
    (rotatedSixLineConfig θ hθ0 hθ1).storedCode = sharedRefutationCode := by
  have hrat := (rotatedSixLineConfig θ hθ0 hθ1).lengthRatio_eq_transversalRatio
  apply StoredSection2Code.ext
  · simp [rotatedSixLineConfig, sharedRefutationCode]
  · simp [rotatedSixLineConfig, sharedRefutationCode]
  · exact hrat
  · simp [rotatedSixLineConfig, sharedRefutationCode]
  · simp [rotatedSixLineConfig, sharedRefutationCode]

/-- Distinct rotation angles `θ₁ ≠ θ₂` in `[0, π / 12]` yield strictly distinct slope 6-tuples
(already differing on `slopes 3`, the slope of `L₄`). -/
theorem rotatedSixLineConfig_slopes_ne {θ₁ θ₂ : ℝ}
    (h10 : 0 ≤ θ₁) (h11 : θ₁ ≤ Real.pi / 12)
    (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ Real.pi / 12) (hne : θ₁ ≠ θ₂) :
    (rotatedSixLineConfig θ₁ h10 h11).slopes ≠ (rotatedSixLineConfig θ₂ h20 h21).slopes := by
  intro heq
  have h3 : Real.tan (θ₁ + Real.pi / 6) = Real.tan (θ₂ + Real.pi / 6) :=
    congrFun heq 3
  have hinj := Real.strictMonoOn_tan.injOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    h3
  exact hne (by linarith)

/-- Concrete two-configuration refutation of Section 2's recovery claim (`main.tex:388-393`):
there exist two valid `SixLineConfig`s with identical stored 5-real, 2-rational code
(identical `b₁`, `b₂`, `dist a b / dist b c`, `B`, and `(x₀, y₀)`) yet strictly different
transversal lines, lines `L₄..L₆`, and slope 6-tuples. -/
theorem exists_distinct_configs_same_stored_code :
    ∃ c₁ c₂ : SixLineConfig,
      c₁.storedCode = c₂.storedCode ∧
        c₁.slopes ≠ c₂.slopes ∧
        c₁.transversalAngle ≠ c₂.transversalAngle := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨rotatedSixLineConfig 0 le_rfl (by linarith),
    rotatedSixLineConfig (Real.pi / 12) (by linarith) le_rfl, ?_, ?_, ?_⟩
  · rw [rotatedSixLineConfig_storedCode_eq, rotatedSixLineConfig_storedCode_eq]
  · exact rotatedSixLineConfig_slopes_ne le_rfl (by linarith) (by linarith) le_rfl (by linarith)
  · change (0 : ℝ) ≠ Real.pi / 12
    linarith

/-- Continuum refutation of Section 2 (`main.tex:388-393`): the fiber of `SixLineConfig.storedCode`
over `sharedRefutationCode` contains an injection from the uncountable interval
`Set.Icc (0 : ℝ) (Real.pi / 12)` into distinct slope 6-tuples. -/
theorem exists_continuum_configs_same_stored_code :
    ∃ f : Set.Icc (0 : ℝ) (Real.pi / 12) → SixLineConfig,
      (∀ t, (f t).storedCode = sharedRefutationCode) ∧
        Function.Injective (fun t ↦ (f t).slopes) := by
  refine ⟨fun t ↦ rotatedSixLineConfig t.1 t.2.1 t.2.2,
    fun t ↦ rotatedSixLineConfig_storedCode_eq t.1 t.2.1 t.2.2, ?_⟩
  intro t₁ t₂ h
  by_contra hne
  exact rotatedSixLineConfig_slopes_ne t₁.2.1 t₁.2.2 t₂.2.1 t₂.2.2
    (fun hval ↦ hne (Subtype.ext hval)) h

/-- **Main Refutation of Section 2 (`main.tex:385-393`)**: no decoding function whatsoever
from the stored 5 real numbers and 2 rational numbers (`StoredSection2Code`) can recover the
six line slopes of a valid `SixLineConfig`. -/
theorem no_recovery_function_from_section2_code :
    ¬ ∃ recover : StoredSection2Code → (Fin 6 → ℝ),
      ∀ cfg : SixLineConfig, recover cfg.storedCode = cfg.slopes := by
  rintro ⟨recover, hrec⟩
  obtain ⟨c₁, c₂, hcode, hslopes, _⟩ := exists_distinct_configs_same_stored_code
  apply hslopes
  calc
    c₁.slopes = recover c₁.storedCode := (hrec c₁).symm
    _ = recover c₂.storedCode := by rw [hcode]
    _ = c₂.slopes := hrec c₂

/-! ### Ruling out alternative interpretations and attempted local repairs -/

/-- Even if `b₁, b₂` in `main.tex:385` were reinterpreted as the *absolute* slopes of `L₄` and
`L₅` (rather than the relative angles between `L₄, L₅` and `L₅, L₆`), fixing
`(slope L₄, slope L₅, dist a b / dist b c, B, P₀)` still leaves `L`, `L₆`, and `slopes`
underdetermined: two explicit configurations share `B = (4, 0)`, `P₀ = (0, 1)`, `m₄ = 1`,
`m₅ = 2`, and `dist a b / dist b c = 2`, yet have `m₆ = 4` versus `m₆ = 11 / 2`. -/
theorem no_recovery_even_with_absolute_two_angles :
    let B := mkPt2 4 0
    let P₀ := mkPt2 0 1
    let a₁ := mkPt2 5 1
    let b₁ := mkPt2 (9 / 2) 1
    let c₁ := mkPt2 (17 / 4) 1
    let a₂ := mkPt2 (20 / 3) (8 / 3)
    let b₂ := mkPt2 (36 / 7) (16 / 7)
    let c₂ := mkPt2 (92 / 21) (44 / 21)
    -- Config 1 incidences (horizontal `L₁: y = 1`, `m₄ = 1`, `m₅ = 2`, `m₆ = 4`)
    (a₁ ∈ lineOfPointSlope P₀ 0 ∧ b₁ ∈ lineOfPointSlope P₀ 0 ∧ c₁ ∈ lineOfPointSlope P₀ 0 ∧
      a₁ ∈ lineOfPointSlope B 1 ∧ b₁ ∈ lineOfPointSlope B 2 ∧ c₁ ∈ lineOfPointSlope B 4) ∧
    -- Config 2 incidences (tilted `L₂: y = (1/4) x + 1`, same `m₄ = 1`, `m₅ = 2`, different `m₆ =
    -- 11/2`)
    (a₂ ∈ lineOfPointSlope P₀ (1 / 4) ∧ b₂ ∈ lineOfPointSlope P₀ (1 / 4) ∧
      c₂ ∈ lineOfPointSlope P₀ (1 / 4) ∧
      a₂ ∈ lineOfPointSlope B 1 ∧ b₂ ∈ lineOfPointSlope B 2 ∧
      c₂ ∈ lineOfPointSlope B (11 / 2)) ∧
    -- Exact same segment length ratio `dist a b / dist b c = 2`, yet `4 ≠ 11 / 2`
    dist a₁ b₁ / dist b₁ c₁ = 2 ∧ dist a₂ b₂ / dist b₂ c₂ = 2 ∧ (4 : ℝ) ≠ 11 / 2 := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [mem_lineOfPointSlope_iff]
  · simp [mem_lineOfPointSlope_iff]
  · simp [mem_lineOfPointSlope_iff]
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · simp [mem_lineOfPointSlope_iff]; norm_num
  · rw [dist_mkPt2, dist_mkPt2]
    have h1 : Real.sqrt ((5 - 9 / 2 : ℝ) ^ 2 + (1 - 1) ^ 2) = 1 / 2 := by
      rw [show ((5 - 9 / 2 : ℝ) ^ 2 + (1 - 1) ^ 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt ((9 / 2 - 17 / 4 : ℝ) ^ 2 + (1 - 1) ^ 2) = 1 / 4 := by
      rw [show ((9 / 2 - 17 / 4 : ℝ) ^ 2 + (1 - 1) ^ 2) = (1 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h1, h2]; norm_num
  · rw [dist_mkPt2, dist_mkPt2]
    have h1 :
        (20 / 3 - 36 / 7 : ℝ) ^ 2 + (8 / 3 - 16 / 7) ^ 2 =
          4 * ((36 / 7 - 92 / 21 : ℝ) ^ 2 + (16 / 7 - 44 / 21) ^ 2) := by
      norm_num
    have hpos : 0 < (36 / 7 - 92 / 21 : ℝ) ^ 2 + (16 / 7 - 44 / 21) ^ 2 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq_ne : Real.sqrt ((36 / 7 - 92 / 21 : ℝ) ^ 2 + (16 / 7 - 44 / 21) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsq_ne]
  · norm_num

/-- Why Section 2 cannot be repaired by choosing the stored point `(x₀, y₀)` to be the
distinguished intersection `a = L₁ ∩ L₄ ∩ L`: there exists a valid unscaled combined six-line
configuration (`A = (0, 0)`, `B₀ = (√2, 2 - √2)`, `a₀ = (1, 2)`, `b₀ = (2, 2)`, `c₀ = (3, 2)`
on `L: y = 2`) for which **no** nonzero scaling `λ • ·` about `A = (0, 0)` simultaneously gives
both `λ • B₀` and `λ • a₀` a rational coordinate. -/
theorem no_simultaneous_rational_scale_apex_and_intersection :
    let B₀ := mkPt2 (Real.sqrt 2) (2 - Real.sqrt 2)
    let a₀ := mkPt2 1 2
    let b₀ := mkPt2 2 2
    let c₀ := mkPt2 3 2
    -- All three intersection points lie on `L: y = 2` and on six finite-slope concurrent lines
    (a₀ ∈ lineOfPointSlope (mkPt2 0 2) 0 ∧ b₀ ∈ lineOfPointSlope (mkPt2 0 2) 0 ∧
      c₀ ∈ lineOfPointSlope (mkPt2 0 2) 0 ∧
      a₀ ∈ lineOfPointSlope 0 2 ∧ b₀ ∈ lineOfPointSlope 0 1 ∧
      c₀ ∈ lineOfPointSlope 0 (2 / 3) ∧
      a₀ ∈ lineOfPointSlope B₀ (Real.sqrt 2 / (1 - Real.sqrt 2)) ∧
      b₀ ∈ lineOfPointSlope B₀ (Real.sqrt 2 / (2 - Real.sqrt 2)) ∧
      c₀ ∈ lineOfPointSlope B₀ (Real.sqrt 2 / (3 - Real.sqrt 2))) ∧
    -- Yet no nonzero homothety makes both `λ • B₀` and `λ • a₀` have a rational coordinate
    ¬ ∃ lam : ℝ, lam ≠ 0 ∧ HasRationalCoord (lam • B₀) ∧ HasRationalCoord (lam • a₀) := by
  dsimp only
  have h1s : (1 : ℝ) - Real.sqrt 2 ≠ 0 := by
    intro h
    have hsq : Real.sqrt 2 = 1 := by linarith
    have : (Real.sqrt 2) ^ 2 = 1 := by rw [hsq]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  have h2s : (2 : ℝ) - Real.sqrt 2 ≠ 0 := by
    intro h
    have hsq : Real.sqrt 2 = 2 := by linarith
    have : (Real.sqrt 2) ^ 2 = 4 := by rw [hsq]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  have h3s : (3 : ℝ) - Real.sqrt 2 ≠ 0 := by
    intro h
    have hsq : Real.sqrt 2 = 3 := by linarith
    have : (Real.sqrt 2) ^ 2 = 9 := by rw [hsq]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [mem_lineOfPointSlope_iff]
  · simp [mem_lineOfPointSlope_iff]
  · simp [mem_lineOfPointSlope_iff]
  · simp [mem_lineOfPointSlope_iff]
  · simp [mem_lineOfPointSlope_iff]
  · simp [mem_lineOfPointSlope_iff]
  · simp only [mem_lineOfPointSlope_iff, mkPt2_zero, mkPt2_one]
    field_simp [h1s]; ring
  · simp only [mem_lineOfPointSlope_iff, mkPt2_zero, mkPt2_one]
    field_simp [h2s]; ring
  · simp only [mem_lineOfPointSlope_iff, mkPt2_zero, mkPt2_one]
    field_simp [h3s]; ring
  · rintro ⟨lam, hlam, hB, ha⟩
    have hlam_rat : ∃ q : ℚ, lam = q := by
      rw [hasRationalCoord_iff] at ha
      rcases ha with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q, by simpa using hq⟩
      · refine ⟨q / 2, ?_⟩
        simp only [PiLp.smul_apply, smul_eq_mul, mkPt2_one] at hq
        push_cast
        linarith
    obtain ⟨q, rfl⟩ := hlam_rat
    have hq_ne : q ≠ 0 := fun h0 ↦ hlam (by simp [h0])
    have hsqrt_rat : ∃ r : ℚ, (r : ℝ) = Real.sqrt 2 := by
      rw [hasRationalCoord_iff] at hB
      rcases hB with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨r / q, ?_⟩
        simp only [PiLp.smul_apply, smul_eq_mul, mkPt2_zero] at hr
        push_cast
        have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
        field_simp [hqR]
        linarith
      · refine ⟨2 - r / q, ?_⟩
        simp only [PiLp.smul_apply, smul_eq_mul, mkPt2_one] at hr
        push_cast
        have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
        field_simp [hqR]
        linarith
    obtain ⟨r, hr⟩ := hsqrt_rat
    exact irrational_sqrt_two ⟨r, hr⟩

end Papers.arxiv_2302_11821
