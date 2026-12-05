module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.ApproxSchemes
public import Papers.arxiv_2303_13693.Convergence
public import Papers.arxiv_2303_13693.ExactSolutions

/-!
# Source-Text Errata Counterexamples and Discrepancy Proofs

This module proves compiling, standard-Lean-axioms counterexamples and discrepancy witnesses for
the typographical and sign-orientation discrepancies in `Conv1D-v2.tex` (`arXiv:2303.13693v2`),
documented under `## Formalization Notes` in `Papers/arxiv_2303_13693/README.md`:

1. **Kernel sign orientation mismatch (Section 1 `\eqref{E:SIE}`, `\eqref{E:DDD}`, Section 2.1
   `\eqref{E:Toep}` vs. Sections 2.2–3.4)**:
   - `section1_sie_sign_counterexample`: `(x - y)`-oriented SIE in `\eqref{E:SIE}` (`Conv1D-v2.tex`
     line 43) fails `exactRhs0` for `exactSol0` on `(0, 1)` at `x = 3/4`, `λ = 2`, whereas the
     `(y - x)`-oriented `finiteHilbertApply` satisfies it (`exactSol0_satisfies_sie`).
   - `section2_lpEigenfun_sie_sign_counterexample`: `(x - y)`-oriented SIE fails the homogeneous
     eigenvalue equation `lpEigenfun 0 1 (1 / 4)` for `λ = -i` at `x = 1/2`.
   - `section1_ddd_vs_dda1d_counterexample`: the `(x_m - x_n)` matrix in `\eqref{E:DDD}` (line 56)
     has opposite sign to `discreteHilbertMatrix` in `\eqref{E:DDA1D}` (line 310).
   - `section2_toep_vs_dda1d_sign_mismatch`: the `(m - n)` entry in `\eqref{E:Toep}` (line 147) is
     the negative of `discreteHilbertEntry m n = fourierCoeff toeplitzSymbolLp (n - m)`.
2. **Section 3.4 `$L^p$` remark quadratic Hölder norm typo (line 628)**:
   - `section3_4_counterexample_family_solves`: for every scaling parameter `t > 0` on
     `[0, 1]` with `N = M = 1` and `λ = 2`, the family `(t * exactSol1 0 1, t * exactSol1 0 1 (1/2),
     t * exactRhs1 2 0 1)` jointly satisfies `MidpointMesh 0 1 1 1`, `2 ∉ [-1, 1]`,
     `HolderOnWith (2t) (1/2) u [0, 1]`, the continuous SIE everywhere on `(0, 1)`, and the discrete
     system with `E^1 = 0`.
   - `section3_4_lp_quadratic_norm_counterexample`: this valid solution family violates the printed
     bound `‖e^N‖_{L^p} ≤ C (h^α ‖u‖_{C^α}^2 + h^{1/p} ‖E^N‖_{ℓ^p})` (with `‖u‖_{C^α}^2` at line
     628) as `t → 0⁺`, confirming the linear `K` factor proven in `approxError_eLpNorm_le`.
3. **Section 2.3 naive square-root branch cut (`exactCauchy1` at line 270)**:
   - `exactCauchy1_naive_not_bigO_inv`: the naive formula `((z - a) * (z - b)) ^ (1 / 2 : ℂ) - z +
     (a + b) / 2` diverges like `-2x` as `x → -∞` and is not `O(|z|⁻¹)`.
4. **Section 2.1 Toeplitz resolvent bound typo (`C_S^{-1}` vs. `C_S` at line 191)**:
   - `section2_resolvent_inv_cst_counterexample`: for `a = 0`, `b = 1`, `a0 = 1/2 ∈ (0, 1)`,
     `λ = 3/2`, and `C_S = 2`, the uniform discrete resolvent bound `‖(λ Id - T_N)⁻¹‖ ≤ 2` holds
     for every `N : ℕ`, so `λ Id - T` is invertible with `‖(λ Id - T)⁻¹‖ ≤ 2`, yet
     `¬ ‖(λ Id - T)⁻¹‖ ≤ 2⁻¹` since `1 ∈ spectrum ℂ toeplitzHilbertOp`.

## Main declarations

- `Papers.arxiv_2303_13693.section1_sie_sign_counterexample`,
  `Papers.arxiv_2303_13693.section2_lpEigenfun_sie_sign_counterexample`,
  `Papers.arxiv_2303_13693.section1_ddd_vs_dda1d_counterexample`,
  `Papers.arxiv_2303_13693.section2_toep_vs_dda1d_sign_mismatch`,
  `Papers.arxiv_2303_13693.section3_4_counterexample_family_solves`,
  `Papers.arxiv_2303_13693.section3_4_lp_quadratic_norm_counterexample`,
  `Papers.arxiv_2303_13693.exactCauchy1_naive_not_bigO_inv`,
  `Papers.arxiv_2303_13693.section2_resolvent_inv_cst_counterexample`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), lines 43, 56, 147, 191,
  270, and 628.

## Formalization Notes

- Disproves the literal sign typos at lines 43, 56, 147, the `C_S^{-1}` resolvent bound typo at
  line 191, the quadratic `‖u‖_{C^α}^2` typo at line 628, and the naive `w_1` branch-cut
  expression at line 270.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory Set Filter Topology Bornology

namespace Papers.arxiv_2303_13693

local instance instFactTwoPiPosErrata : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-! ### 1. Kernel Sign Orientation Mismatch (Section 1 / 2.1 vs. Sections 2.2–3.4) -/

private lemma pv_rev_eq_neg_pv (a b : ℝ) (u : ℝ → ℂ) (x : ℝ)
    (hlim : ∃ L : ℂ, Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), u y / ((y : ℂ) - x)) + (∫ y in (x + ε)..b, u y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 L)) :
    (1 / (Complex.I * Real.pi)) * limUnder (nhdsWithin 0 (Ioi 0)) (fun ε : ℝ ↦
      (∫ y in a..(x - ε), u y / ((x : ℂ) - y)) + (∫ y in (x + ε)..b, u y / ((x : ℂ) - y))) =
      -finiteHilbertApply a b u x := by
  obtain ⟨L, hL⟩ := hlim
  have heq : (fun ε : ℝ ↦
      (∫ y in a..(x - ε), u y / ((x : ℂ) - y)) + (∫ y in (x + ε)..b, u y / ((x : ℂ) - y))) =
      fun ε : ℝ ↦ -((∫ y in a..(x - ε), u y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, u y / ((y : ℂ) - x))) := by
    ext ε
    have hneg : ∀ y : ℝ, u y / ((x : ℂ) - y) = -(u y / ((y : ℂ) - x)) := fun y ↦ by
      by_cases hyx : (y : ℂ) - x = 0
      · have hxy : (x : ℂ) - y = 0 := by linear_combination -hyx
        simp [hyx, hxy]
      · have hxy : (x : ℂ) - y ≠ 0 := fun h ↦ hyx (by linear_combination -h)
        field_simp [hyx, hxy]
        ring
    simp_rw [hneg, intervalIntegral.integral_neg]
    ring
  rw [heq, hL.neg.limUnder_eq, finiteHilbertApply_def, cauchyPV_def, hL.limUnder_eq]
  ring

/-- Counterexample for Section 1 `\eqref{E:SIE}` (`Conv1D-v2.tex` line 43): using `(x - y)` in the
denominator fails to satisfy `exactRhs0 2 0 1` at `x = 3 / 4` for `exactSol0 0 1`, whereas the
`(y - x)` orientation `finiteHilbertApply` holds (`exactSol0_satisfies_sie`). -/
theorem section1_sie_sign_counterexample :
    (2 : ℂ) * exactSol0 0 1 (3 / 4) - finiteHilbertApply 0 1 (exactSol0 0 1) (3 / 4) =
      exactRhs0 2 0 1 (3 / 4) ∧
    (2 : ℂ) * exactSol0 0 1 (3 / 4) - (1 / (Complex.I * Real.pi)) *
      limUnder (nhdsWithin 0 (Ioi 0)) (fun ε : ℝ ↦
        (∫ y in (0 : ℝ)..((3 / 4 : ℝ) - ε), exactSol0 0 1 y / (((3 / 4 : ℝ) : ℂ) - y)) +
          (∫ y in ((3 / 4 : ℝ) + ε)..(1 : ℝ), exactSol0 0 1 y / (((3 / 4 : ℝ) : ℂ) - y))) ≠
      exactRhs0 2 0 1 (3 / 4) := by
  have hx : (3 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  refine ⟨exactSol0_satisfies_sie 2 hx, ?_⟩
  have hlim : ∃ L : ℂ, Tendsto (fun ε : ℝ ↦
      (∫ y in (0 : ℝ)..((3 / 4 : ℝ) - ε), exactSol0 0 1 y / (((y : ℝ) : ℂ) - (3 / 4 : ℝ))) +
        (∫ y in ((3 / 4 : ℝ) + ε)..(1 : ℝ), exactSol0 0 1 y / (((y : ℝ) : ℂ) - (3 / 4 : ℝ))))
      (nhdsWithin 0 (Ioi 0)) (𝓝 L) := by
    refine ⟨exactSol0 0 1 (3 / 4) * Real.log ((1 - 3 / 4) / (3 / 4 - 0)), ?_⟩
    have hsub : (fun ε : ℝ ↦
        (∫ y in (0 : ℝ)..((3 / 4 : ℝ) - ε), exactSol0 0 1 y / (((y : ℝ) : ℂ) - (3 / 4 : ℝ))) +
          (∫ y in ((3 / 4 : ℝ) + ε)..(1 : ℝ),
            exactSol0 0 1 y / (((y : ℝ) : ℂ) - (3 / 4 : ℝ)))) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun _ ↦ exactSol0 0 1 (3 / 4) * Real.log ((1 - 3 / 4) / (3 / 4 - 0)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      have hε1 : ε < 3 / 4 - 0 := by linarith [hε.2]
      have hε2 : ε < 1 - 3 / 4 := by linarith [hε.2]
      have hpv := pv_inv_integral_eq_log (a := 0) (b := 1) (x := 3 / 4)
        (by norm_num) (by norm_num) hε.1 hε1 hε2
      have hl : ∫ y in (0 : ℝ)..((3 / 4 : ℝ) - ε),
          exactSol0 0 1 y / (((y : ℝ) : ℂ) - (3 / 4 : ℝ)) =
          exactSol0 0 1 (3 / 4) * ∫ y in (0 : ℝ)..((3 / 4 : ℝ) - ε),
            (1 : ℂ) / (((y : ℝ) : ℂ) - (3 / 4 : ℝ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        simp [exactSol0_def, div_eq_mul_inv]
      have hr : ∫ y in ((3 / 4 : ℝ) + ε)..(1 : ℝ),
          exactSol0 0 1 y / (((y : ℝ) : ℂ) - (3 / 4 : ℝ)) =
          exactSol0 0 1 (3 / 4) * ∫ y in ((3 / 4 : ℝ) + ε)..(1 : ℝ),
            (1 : ℂ) / (((y : ℝ) : ℂ) - (3 / 4 : ℝ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        simp [exactSol0_def, div_eq_mul_inv]
      rw [hl, hr, ← mul_add, hpv]
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hsub)
  rw [pv_rev_eq_neg_pv 0 1 (exactSol0 0 1) (3 / 4) hlim,
    finiteHilbertApply_exactSol0 hx, exactSol0_def, exactRhs0_def]
  intro hEq
  have hlog : (Real.log ((3 / 4 - 0) / (1 - 3 / 4)) : ℂ) = 0 := by
    have hdiff : 4 * (Real.log ((3 / 4 - 0) / (1 - 3 / 4)) : ℂ) = 0 := by
      linear_combination hEq
    exact (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
  have hlogR : Real.log 3 = 0 := by
    have hre := congrArg Complex.re hlog
    rw [Complex.ofReal_re] at hre
    have h3 : (3 / 4 - 0 : ℝ) / (1 - 3 / 4) = 3 := by norm_num
    rwa [h3] at hre
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- Counterexample for Section 2.2 homogeneous SIE with `(x - y)` orientation: `lpEigenfun 0 1
(1 / 4)` belongs to `L¹(0, 1)` and satisfies `(-i I - A_Ω) u = 0` for the `(y - x)` operator,
but fails with `(x - y)` at `x = 1 / 2`. -/
theorem section2_lpEigenfun_sie_sign_counterexample :
    MemLp (lpEigenfun 0 1 (1 / 4 : ℂ)) 1 (volume.restrict (Ioo 0 1)) ∧
    (-Complex.I) * lpEigenfun 0 1 (1 / 4 : ℂ) (1 / 2) -
      finiteHilbertApply 0 1 (lpEigenfun 0 1 (1 / 4 : ℂ)) (1 / 2) = 0 ∧
    (-Complex.I) * lpEigenfun 0 1 (1 / 4 : ℂ) (1 / 2) - (1 / (Complex.I * Real.pi)) *
      limUnder (nhdsWithin 0 (Ioi 0)) (fun ε : ℝ ↦
        (∫ y in (0 : ℝ)..((1 / 2 : ℝ) - ε),
            lpEigenfun 0 1 (1 / 4 : ℂ) y / (((1 / 2 : ℝ) : ℂ) - y)) +
          (∫ y in ((1 / 2 : ℝ) + ε)..(1 : ℝ),
            lpEigenfun 0 1 (1 / 4 : ℂ) y / (((1 / 2 : ℝ) : ℂ) - y))) ≠ 0 := by
  have hx : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hmem : MemLp (lpEigenfun 0 1 (1 / 4 : ℂ)) 1 (volume.restrict (Ioo 0 1)) := by
    rw [memLp_lpEigenfun_iff (by norm_num) le_rfl ENNReal.one_ne_top]
    norm_num
  have hcot : (-Complex.I) = -Complex.I * Complex.cot (Real.pi * (1 / 4 : ℂ)) := by
    have hpi4 : (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    have hcot_val : Complex.cot ((Real.pi / 4 : ℝ) : ℂ) = 1 := by
      rw [Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four, ← Complex.ofReal_div,
        div_self (by positivity : Real.sqrt 2 / 2 ≠ 0), Complex.ofReal_one]
    rw [hpi4, hcot_val, mul_one]
  refine ⟨hmem, lpEigenfun_satisfies_sie (by norm_num) (by norm_num) (by norm_num) hcot hx, ?_⟩
  have hlim : ∃ L : ℂ, Tendsto (fun ε : ℝ ↦
      (∫ y in (0 : ℝ)..((1 / 2 : ℝ) - ε),
          lpEigenfun 0 1 (1 / 4 : ℂ) y / (((y : ℝ) : ℂ) - (1 / 2 : ℝ))) +
        (∫ y in ((1 / 2 : ℝ) + ε)..(1 : ℝ),
          lpEigenfun 0 1 (1 / 4 : ℂ) y / (((y : ℝ) : ℂ) - (1 / 2 : ℝ))))
      (nhdsWithin 0 (Ioi 0)) (𝓝 L) :=
    ⟨_, tendsto_cauchyPV_lpEigenfun (by norm_num) (by norm_num) (by norm_num) hx⟩
  rw [pv_rev_eq_neg_pv 0 1 (lpEigenfun 0 1 (1 / 4 : ℂ)) (1 / 2) hlim,
    finiteHilbertApply_lpEigenfun (by norm_num) (by norm_num) (by norm_num) hx, ← hcot]
  have hu_ne : lpEigenfun 0 1 (1 / 4 : ℂ) (1 / 2) ≠ 0 := by
    rw [lpEigenfun_def]
    refine mul_ne_zero ?_ ?_
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  intro h0
  have hval : (-Complex.I) * lpEigenfun 0 1 (1 / 4 : ℂ) (1 / 2) -
      -((-Complex.I) * lpEigenfun 0 1 (1 / 4 : ℂ) (1 / 2)) =
      (-2 * Complex.I) * lpEigenfun 0 1 (1 / 4 : ℂ) (1 / 2) := by ring
  rw [hval] at h0
  have hmul := (mul_eq_zero.mp h0).resolve_right hu_ne
  have hI : (-2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact hI hmul

/-- Counterexample for Section 1 `\eqref{E:DDD}` (`Conv1D-v2.tex` line 56) vs. Section 3.1
`\eqref{E:DDA1D}` (line 310): the `(x_m - x_n)` matrix entry at `(0, 1)` for `M = 2` is the
negative of `discreteHilbertMatrix 2 0 1`. -/
theorem section1_ddd_vs_dda1d_counterexample :
    (1 / (Complex.I * Real.pi * 1)) * (1 / (midpointNode 0 1 (0 : Fin 2) -
        midpointNode 0 1 (1 : Fin 2) : ℂ)) =
      -discreteHilbertMatrix 2 0 1 ∧
    (1 / (Complex.I * Real.pi * 1)) * (1 / (midpointNode 0 1 (0 : Fin 2) -
        midpointNode 0 1 (1 : Fin 2) : ℂ)) ≠
      discreteHilbertMatrix 2 0 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : (1 / (Complex.I * Real.pi * 1)) * (1 / (midpointNode 0 1 (0 : Fin 2) -
      midpointNode 0 1 (1 : Fin 2) : ℂ)) = -(1 / (Complex.I * Real.pi)) := by
    simp only [midpointNode_def, meshWidth_def]
    norm_num
  have hmat : discreteHilbertMatrix 2 0 1 = 1 / (Complex.I * Real.pi) := by
    rw [discreteHilbertMatrix_apply, discreteHilbertEntry_of_ne (by decide)]
    norm_num
  refine ⟨by rw [hval, hmat], fun h ↦ ?_⟩
  rw [hval, hmat] at h
  have h2 : (2 : ℂ) / (Complex.I * Real.pi) = 0 := by linear_combination -h
  have hne : (2 : ℂ) / (Complex.I * Real.pi) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hpi)
  exact hne h2

/-- Counterexample for Section 2.1 `\eqref{E:Toep}` (`Conv1D-v2.tex` line 147): the printed entry
`1 / (i π (m - n))` at `(m, n) = (0, 1)` is the negative of `discreteHilbertEntry 0 1 =
fourierCoeff toeplitzSymbolLp 1`. -/
theorem section2_toep_vs_dda1d_sign_mismatch :
    1 / (Complex.I * Real.pi * ((0 : ℤ) - (1 : ℤ))) = -discreteHilbertEntry 0 1 ∧
    fourierCoeff toeplitzSymbolLp 1 = discreteHilbertEntry 0 1 ∧
    1 / (Complex.I * Real.pi * ((0 : ℤ) - (1 : ℤ))) ≠ fourierCoeff toeplitzSymbolLp 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : 1 / (Complex.I * Real.pi * ((0 : ℤ) - (1 : ℤ))) = -(1 / (Complex.I * Real.pi)) := by
    push_cast
    field_simp [Complex.I_ne_zero, hpi]
    ring
  have h2 : discreteHilbertEntry 0 1 = 1 / (Complex.I * Real.pi) := by
    rw [discreteHilbertEntry_of_ne (by decide)]
    push_cast
    ring
  refine ⟨by rw [h1, h2], fourierCoeff_toeplitzSymbolLp 1, fun h ↦ ?_⟩
  rw [fourierCoeff_toeplitzSymbolLp 1, h1, h2] at h
  have hzero : (2 : ℂ) / (Complex.I * Real.pi) = 0 := by linear_combination -h
  exact (div_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hpi)) hzero

/-! ### 2. Section 3.4 `$L^p$` Remark Quadratic Hölder Norm Typo (`Conv1D-v2.tex` line 628) -/

private lemma holderOnWith_exactSol1_unit {t : ℝ} (ht : 0 ≤ t) :
    HolderOnWith (⟨2 * t, mul_nonneg zero_le_two ht⟩ : ℝ≥0) (1 / 2 : ℝ≥0)
      (fun x : ℝ ↦ (t : ℂ) * exactSol1 0 1 x) (Icc 0 1) := by
  intro x hx y hy
  have hdiff_sqrt : |Real.sqrt (x * (1 - x)) - Real.sqrt (y * (1 - y))| ≤
      Real.sqrt |x * (1 - x) - y * (1 - y)| := by
    set A := x * (1 - x)
    set B := y * (1 - y)
    have hA : 0 ≤ A := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have hB : 0 ≤ B := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
    rw [← Real.sqrt_sq (abs_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq_abs]
    rcases le_total (Real.sqrt A) (Real.sqrt B) with hle | hle
    · have hcross : A ≤ Real.sqrt A * Real.sqrt B := by
        nlinarith [Real.sq_sqrt hA, Real.sqrt_nonneg A]
      linarith [Real.sq_sqrt hA, Real.sq_sqrt hB, neg_le_abs (A - B)]
    · have hcross : B ≤ Real.sqrt A * Real.sqrt B := by
        nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg B]
      linarith [Real.sq_sqrt hA, Real.sq_sqrt hB, le_abs_self (A - B)]
  have hpoly : |x * (1 - x) - y * (1 - y)| ≤ |x - y| := by
    have hid : x * (1 - x) - y * (1 - y) = (1 - x - y) * (x - y) := by ring
    have hcoef : |1 - x - y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rw [hid, abs_mul]
    exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans_eq (one_mul _)
  have hnorm_sub : ‖(t : ℂ) * exactSol1 0 1 x - (t : ℂ) * exactSol1 0 1 y‖ ≤
      (2 * t) * |x - y| ^ (1 / 2 : ℝ) := by
    have hfac : (t : ℂ) * exactSol1 0 1 x - (t : ℂ) * exactSol1 0 1 y =
        (2 * Complex.I * (t : ℂ)) *
          ((Real.sqrt (x * (1 - x)) - Real.sqrt (y * (1 - y)) : ℝ) : ℂ) := by
      simp only [exactSol1_def, sub_zero, Complex.ofReal_sub]
      ring
    rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_real, Real.norm_eq_abs,
      ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (hdiff_sqrt.trans (Real.sqrt_le_sqrt hpoly))
      (mul_nonneg zero_le_two ht)
  rw [edist_dist, edist_dist, Real.dist_eq, Complex.dist_eq]
  let K0 : ℝ≥0 := ⟨2 * t, mul_nonneg zero_le_two ht⟩
  change ENNReal.ofReal ‖(t : ℂ) * exactSol1 0 1 x - (t : ℂ) * exactSol1 0 1 y‖ ≤
      (K0 : ℝ≥0∞) * (ENNReal.ofReal |x - y|) ^ ((1 / 2 : ℝ≥0) : ℝ)
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hK0_coe : (K0 : ℝ) = 2 * t := rfl
  rw [← ENNReal.ofReal_coe_nnreal (p := K0), hK0_coe, hhalf,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x - y)) (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg zero_le_two ht)]
  exact ENNReal.ofReal_le_ofReal hnorm_sub

private lemma finiteHilbertApply_const_smul_of_holder {a b x : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith K α u (Icc a b))
    (hx : x ∈ Ioo a b) (c : ℂ) :
    finiteHilbertApply a b (fun y : ℝ ↦ c * u y) x = c * finiteHilbertApply a b u x := by
  have hcu : HolderOnWith (‖c‖₊ * K) α (fun y : ℝ ↦ c * u y) (Icc a b) := by
    intro y hy z hz
    have hbase := hu.dist_le hy hz
    rw [Complex.dist_eq, Real.dist_eq] at hbase
    rw [edist_dist, edist_dist, Complex.dist_eq, Real.dist_eq]
    have hnorm : ‖c * u y - c * u z‖ ≤ (‖c‖ * (K : ℝ)) * |y - z| ^ (α : ℝ) := by
      calc ‖c * u y - c * u z‖ = ‖c‖ * ‖u y - u z‖ := by rw [← mul_sub, norm_mul]
        _ ≤ ‖c‖ * ((K : ℝ) * |y - z| ^ (α : ℝ)) := mul_le_mul_of_nonneg_left hbase (norm_nonneg _)
        _ = (‖c‖ * (K : ℝ)) * |y - z| ^ (α : ℝ) := by ring
    change ENNReal.ofReal ‖c * u y - c * u z‖ ≤
        ((‖c‖₊ * K : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal |y - z|) ^ (α : ℝ)
    have hKcoe : ((‖c‖₊ * K : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖c‖ * (K : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      simp
    rw [hKcoe, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (y - z)) (NNReal.coe_nonneg α),
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) K.coe_nonneg)]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hcau1 := cauchyPV_holder_eq hα0 hα1 hu hx
  have hcau2 := cauchyPV_holder_eq hα0 hα1 hcu hx
  have hint1 := holder_diff_div_intervalIntegrable hα0 hu (Ioo_subset_Icc_self hx)
  have heq_int : (∫ y in a..b, (c * u y - c * u x) / ((y : ℂ) - x)) =
      c * ∫ y in a..b, (u y - u x) / ((y : ℂ) - x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  rw [finiteHilbertApply_def, finiteHilbertApply_def, hcau2, hcau1, heq_int]
  ring

private lemma l2_norm_approxError_counterexample {t : ℝ} (ht : 0 < t) :
    t / 8 ≤ (eLpNorm (approxError 0 1 1 (fun x : ℝ ↦ (t : ℂ) * exactSol1 0 1 x)
        (fun _ : Fin 1 ↦ (t : ℂ) * exactSol1 0 1 (midpointNode 0 1 (0 : Fin 1))))
      (ENNReal.ofReal 2) (volume.restrict (Ioo 0 1))).toReal := by
  set u : ℝ → ℂ := fun x ↦ (t : ℂ) * exactSol1 0 1 x
  set U : Fin 1 → ℂ := fun _ ↦ (t : ℂ) * exactSol1 0 1 (midpointNode 0 1 (0 : Fin 1))
  have hp2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  rw [hp2]
  have hmid : midpointNode 0 1 (0 : Fin 1) = 1 / 2 := by
    simp [midpointNode_def, meshWidth_def]
  have hu_mid : exactSol1 0 1 (midpointNode 0 1 (0 : Fin 1)) = Complex.I := by
    rw [hmid, exactSol1_def]
    have hsqrt : Real.sqrt ((1 / 2 - 0) * (1 - 1 / 2)) = 1 / 2 := by
      have : (1 / 2 - 0 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    push_cast
    ring
  have hnorm_on : ∀ x ∈ Ioo (0 : ℝ) (1 / 16),
      t / 2 ≤ ‖approxError 0 1 1 u U x‖ := by
    intro x hx
    have hx_panel : x ∈ midpointPanel 0 1 (0 : Fin 1) := by
      rw [midpointPanel_def, hmid, meshWidth_def]
      constructor <;> linarith [hx.1, hx.2]
    have hpc : piecewiseConstApprox 0 1 U x = (t : ℂ) * Complex.I := by
      rw [piecewiseConstApprox_def, Fin.sum_univ_one]
      simp only [U, hu_mid, panelIndicator_def, indicator_of_mem hx_panel, Pi.one_apply, mul_one]
    have hprod_lt : x * (1 - x) < 1 / 16 := by nlinarith [hx.1, hx.2]
    have hsqrt_lt : Real.sqrt (x * (1 - x)) < 1 / 4 := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (mul_nonneg hx.1.le (by linarith [hx.2])) hprod_lt
    have herr_eq : approxError 0 1 1 u U x =
        (t : ℂ) * Complex.I * ((2 * Real.sqrt (x * (1 - x)) - 1 : ℝ) : ℂ) := by
      rw [approxError_def, hpc]
      simp only [u, exactSol1_def, sub_zero, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_one]
      ring
    rw [herr_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    nlinarith
  have hsub_ioo : Ioo (0 : ℝ) (1 / 16) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by norm_num)
  have hlin_ge : ENNReal.ofReal (t ^ 2 / 64) ≤
      ∫⁻ x : ℝ, ‖approxError 0 1 1 u U x‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Ioo 0 1)) := by
    have hconst_le :
        (Ioo (0 : ℝ) (1 / 16)).indicator (fun _ ↦ ENNReal.ofReal ((t / 2) ^ 2)) ≤
          fun x : ℝ ↦ ‖approxError 0 1 1 u U x‖ₑ ^ (2 : ℝ) := by
      intro x
      by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 16)
      · dsimp only
        rw [indicator_of_mem hx, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hnorm_on x hx) 2)
      · rw [indicator_of_notMem hx]
        exact bot_le
    calc ENNReal.ofReal (t ^ 2 / 64)
        = ENNReal.ofReal (1 / 16) * ENNReal.ofReal ((t / 2) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ = ∫⁻ x in Ioo (0 : ℝ) (1 / 16), ENNReal.ofReal ((t / 2) ^ 2)
            ∂(volume.restrict (Ioo 0 1)) := by
          rw [setLIntegral_const, Measure.restrict_apply measurableSet_Ioo,
            inter_eq_self_of_subset_left hsub_ioo, Real.volume_Ioo]
          norm_num [mul_comm]
      _ = ∫⁻ x : ℝ, (Ioo (0 : ℝ) (1 / 16)).indicator (fun _ ↦ ENNReal.ofReal ((t / 2) ^ 2)) x
            ∂(volume.restrict (Ioo 0 1)) := (lintegral_indicator measurableSet_Ioo _).symm
      _ ≤ ∫⁻ x : ℝ, ‖approxError 0 1 1 u U x‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Ioo 0 1)) :=
          lintegral_mono hconst_le
  have hmeas_u : Continuous u := by
    have hsol : exactSol1 0 1 =
        fun x : ℝ ↦ 2 * Complex.I * ((Real.sqrt (x * (1 - x)) : ℝ) : ℂ) := by
      ext x; simp [exactSol1_def]
    dsimp [u]
    rw [hsol]
    exact continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))))
  have hmeas_pc :
      AEStronglyMeasurable (piecewiseConstApprox 0 1 U) (volume.restrict (Ioo 0 1)) := by
    have heq_pc : piecewiseConstApprox 0 1 U =
        fun x ↦ U 0 * (midpointPanel 0 1 (0 : Fin 1)).indicator (fun _ ↦ (1 : ℂ)) x := by
      ext x
      simp only [piecewiseConstApprox_def, Fin.sum_univ_one, panelIndicator_def]
      rfl
    rw [heq_pc]
    exact (AEStronglyMeasurable.indicator aestronglyMeasurable_const measurableSet_Icc).const_mul _
  have hmeas : AEStronglyMeasurable (approxError 0 1 1 u U) (volume.restrict (Ioo 0 1)) := by
    have heq_err : approxError 0 1 1 u U = fun x ↦ u x - piecewiseConstApprox 0 1 U x := rfl
    rw [heq_err]
    exact hmeas_u.aestronglyMeasurable.sub hmeas_pc
  have hne_top : eLpNorm (approxError 0 1 1 u U) 2 (volume.restrict (Ioo 0 1)) ≠ ⊤ := by
    have hae_bd : ∀ᵐ x ∂(volume.restrict (Ioo 0 1)), ‖approxError 0 1 1 u U x‖ ≤ 3 * t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hu_bd : ‖u x‖ ≤ 2 * t := by
        have hmul_le : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
        have hsqrt_le : Real.sqrt (x * (1 - x)) ≤ 1 := Real.sqrt_le_one.mpr hmul_le
        have hu_eq : u x = (2 * t : ℝ) * Complex.I * ((Real.sqrt (x * (1 - x)) : ℝ) : ℂ) := by
          dsimp [u]; rw [exactSol1_def]; push_cast; ring_nf
        rw [hu_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith
      have hpc_bd : ‖piecewiseConstApprox 0 1 U x‖ ≤ t := by
        rw [piecewiseConstApprox_def, Fin.sum_univ_one]
        have hU0 : ‖U 0‖ = t := by
          dsimp [U]; rw [hu_mid, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
            Complex.norm_I, mul_one]
        by_cases hp : x ∈ midpointPanel 0 1 (0 : Fin 1)
        · simp [panelIndicator_def, hp, hU0]
        · simp [panelIndicator_def, hp, ht.le]
      rw [approxError_def]
      exact (norm_sub_le _ _).trans (by linarith)
    have hle := eLpNorm_le_of_ae_bound (p := 2) hmeas hae_bd
    have hmeas_univ : (volume.restrict (Ioo (0 : ℝ) 1)) Set.univ = 1 := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
      norm_num
    rw [hmeas_univ] at hle
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))
      ENNReal.ofReal_ne_top
  have heLp : eLpNorm (approxError 0 1 1 u U) 2 (volume.restrict (Ioo 0 1)) =
      (∫⁻ x : ℝ, ‖approxError 0 1 1 u U x‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Ioo 0 1))) ^
        (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    norm_num
  have hpow_ge : ENNReal.ofReal (t / 8) ≤
      eLpNorm (approxError 0 1 1 u U) 2 (volume.restrict (Ioo 0 1)) := by
    rw [heLp]
    calc ENNReal.ofReal (t / 8)
        = ENNReal.ofReal ((t ^ 2 / 64) ^ (1 / 2 : ℝ)) := by
          congr 1
          rw [← Real.sqrt_eq_rpow,
            show t ^ 2 / 64 = (t / 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      _ = (ENNReal.ofReal (t ^ 2 / 64)) ^ (1 / 2 : ℝ) :=
          (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)).symm
      _ ≤ (∫⁻ x : ℝ, ‖approxError 0 1 1 u U x‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Ioo 0 1))) ^
            (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hlin_ge (by norm_num)
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hpow_ge

/-- Valid solution family on `[0, 1]` with `N = M = 1` and `λ = 2`: for every `t > 0`,
`(u_t, U_t, f_t)` satisfies `MidpointMesh 0 1 1 1`, `2 ∉ [-1, 1]`, `C^{1/2}([0, 1])` Hölder
regularity, the continuous SIE everywhere on `(0, 1)`, the discrete system with `E^1 = 0`, and
`t / 8 ≤ ‖e^1‖_{L²(0, 1)}`. -/
theorem section3_4_counterexample_family_solves {t : ℝ} (ht : 0 < t) :
    let u : ℝ → ℂ := fun x ↦ (t : ℂ) * exactSol1 0 1 x
    let U : Fin 1 → ℂ := fun _ ↦ (t : ℂ) * exactSol1 0 1 (midpointNode 0 1 (0 : Fin 1))
    let f : ℝ → ℂ := fun x ↦ (t : ℂ) * exactRhs1 2 0 1 x
    MidpointMesh 0 1 1 1 ∧ (2 : ℂ) ∉ unitRealIntervalℂ ∧
    HolderOnWith (⟨2 * t, mul_nonneg zero_le_two ht.le⟩ : ℝ≥0) (1 / 2 : ℝ≥0) u (Icc 0 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, (2 : ℂ) * u x - finiteHilbertApply 0 1 u x = f x) ∧
    (∀ j : Fin 1, (2 : ℂ) * U j - (discreteHilbertMatrix 1).mulVec U j =
      f (midpointNode 0 1 j)) ∧
    (∀ j : Fin 1, discreteError 0 1 1 u U j = 0) ∧
    t / 8 ≤ (eLpNorm (approxError 0 1 1 u U) (ENNReal.ofReal 2)
      (volume.restrict (Ioo 0 1))).toReal := by
  intro u U f
  have hmesh : MidpointMesh 0 1 1 1 := ⟨by norm_num, le_rfl, le_rfl, by simp [meshWidth_def]⟩
  have hlam : (2 : ℂ) ∉ unitRealIntervalℂ := by
    rintro ⟨r, hr, h2⟩
    have hre := congrArg Complex.re h2
    simp at hre
    linarith [hr.2]
  have hholder1 : HolderOnWith ⟨2, by norm_num⟩ (1 / 2 : ℝ≥0) (exactSol1 0 1) (Icc 0 1) := by
    have h1 := holderOnWith_exactSol1_unit (t := 1) zero_le_one
    intro x hx y hy
    simpa using h1 (x := x) hx (y := y) hy
  have hcont : ∀ x ∈ Ioo (0 : ℝ) 1, (2 : ℂ) * u x - finiteHilbertApply 0 1 u x = f x := by
    intro x hx
    rw [show finiteHilbertApply 0 1 u x = (t : ℂ) * finiteHilbertApply 0 1 (exactSol1 0 1) x from
      finiteHilbertApply_const_smul_of_holder (by norm_num) (by norm_num) hholder1 hx (t : ℂ)]
    have hsie := exactSol1_satisfies_sie (2 : ℂ) hx
    dsimp [u, f]
    linear_combination (t : ℂ) * hsie
  have hdisc : ∀ j : Fin 1, (2 : ℂ) * U j - (discreteHilbertMatrix 1).mulVec U j =
      f (midpointNode 0 1 j) := by
    intro j
    rw [Fin.eq_zero j]
    have hmul0 : (discreteHilbertMatrix 1).mulVec U 0 = 0 := by
      simp [Matrix.mulVec, dotProduct, discreteHilbertMatrix_apply]
    have hmid_mem : midpointNode 0 1 (0 : Fin 1) ∈ Ioo (0 : ℝ) 1 :=
      midpointNode_mem_Ioo hmesh 0
    have hmid_val : midpointNode 0 1 (0 : Fin 1) = 1 / 2 := by
      simp [midpointNode_def, meshWidth_def]
    have hhilb0 : finiteHilbertApply 0 1 (exactSol1 0 1) (midpointNode 0 1 (0 : Fin 1)) = 0 := by
      rw [finiteHilbertApply_exactSol1 hmid_mem, hmid_val]
      norm_num
    have hhsie := exactSol1_satisfies_sie (2 : ℂ) hmid_mem
    rw [hhilb0, sub_zero] at hhsie
    rw [hmul0, sub_zero]
    dsimp [U, f]
    linear_combination (t : ℂ) * hhsie
  have herr0 : ∀ j : Fin 1, discreteError 0 1 1 u U j = 0 := fun j ↦ by
    rw [Fin.eq_zero j, discreteError_def]
    simp [u, U]
  exact ⟨hmesh, hlam, holderOnWith_exactSol1_unit ht.le, hcont, hdisc, herr0,
    l2_norm_approxError_counterexample ht⟩

/-- Counterexample refuting the quadratic `‖u‖_{C^α}^2` factor printed in Section 3.4 line 628
of `Conv1D-v2.tex` (`\|e^N\|_{L^p} ≤ C(h^α \|u\|_{C^α}^2 + h^{1/p} \|E^N\|_{\ell^p})`), even when
`(u, U, f)` solves the continuous SIE on `(0, 1)` and the discrete system with `E^1 = 0`. -/
theorem section3_4_lp_quadratic_norm_counterexample :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      (eLpNorm (approxError 0 1 1 (fun x : ℝ ↦ (t : ℂ) * exactSol1 0 1 x)
          (fun _ : Fin 1 ↦ (t : ℂ) * exactSol1 0 1 (midpointNode 0 1 (0 : Fin 1))))
        (ENNReal.ofReal 2) (volume.restrict (Ioo 0 1))).toReal ≤
      C * ((meshWidth 1) ^ (1 / 2 : ℝ) * (2 * t) ^ 2 +
        (meshWidth 1) ^ (1 / 2 : ℝ) *
          (∑ j : Fin 1, ‖discreteError 0 1 1 (fun x : ℝ ↦ (t : ℂ) * exactSol1 0 1 x)
            (fun _ : Fin 1 ↦ (t : ℂ) * exactSol1 0 1 (midpointNode 0 1 (0 : Fin 1))) j‖ ^
            (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
  rintro ⟨C, hC⟩
  set C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set t : ℝ := (64 * C₀)⁻¹
  have ht : 0 < t := inv_pos.mpr (by positivity)
  have hbound := hC t ht
  have hsolve := section3_4_counterexample_family_solves ht
  have herr_sum : (∑ j : Fin 1, ‖discreteError 0 1 1 (fun x : ℝ ↦ (t : ℂ) * exactSol1 0 1 x)
      (fun _ : Fin 1 ↦ (t : ℂ) * exactSol1 0 1 (midpointNode 0 1 (0 : Fin 1))) j‖ ^ (2 : ℝ)) =
      0 := by
    rw [Fin.sum_univ_one]
    have h0 := hsolve.2.2.2.2.2.1 0
    rw [h0, norm_zero, Real.zero_rpow (by norm_num)]
  have hmesh1 : (meshWidth 1) ^ (1 / 2 : ℝ) = 1 := by simp [meshWidth_def]
  rw [herr_sum, Real.zero_rpow (by norm_num), mul_zero, add_zero, hmesh1, one_mul] at hbound
  have hlow := hsolve.2.2.2.2.2.2
  have hle_rhs : C * (2 * t) ^ 2 ≤ C₀ * (4 * t ^ 2) := by
    have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hlt : C₀ * (4 * t ^ 2) < t / 8 := by
    have h4C : C₀ * (4 * t) = 1 / 16 := by
      dsimp [t]
      field_simp [hC₀_pos.ne']
      ring
    calc C₀ * (4 * t ^ 2) = (C₀ * (4 * t)) * t := by ring
      _ = (1 / 16) * t := by rw [h4C]
      _ < (1 / 8) * t := by linarith
      _ = t / 8 := by ring
  linarith

/-! ### 3. Section 2.3 Naive Square-Root Branch Cut (`Conv1D-v2.tex` line 270) -/

/-- Counterexample for the naive square-root expression `((z - a) * (z - b)) ^ (1 / 2 : ℂ) - z +
(a + b) / 2` written in Section 2.3 (`Conv1D-v2.tex` line 270): along the negative real axis it
grows linearly like `-2 x`, violating `O(|z|⁻¹)` decay at infinity (in contrast to
`isBigO_exactCauchy1_inv`). -/
theorem exactCauchy1_naive_not_bigO_inv (a b : ℝ) :
    ¬ (fun z : ℂ ↦ ((z - a) * (z - b)) ^ ((1 : ℂ) / 2) - z + ((a + b : ℝ) : ℂ) / 2)
        =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖⁻¹ := by
  intro hbig
  obtain ⟨C, hbound⟩ := Asymptotics.isBigO_iff.mp hbig
  have hbd : Bornology.IsBounded {z : ℂ |
      ¬ ‖((z - a) * (z - b)) ^ ((1 : ℂ) / 2) - z + ((a + b : ℝ) : ℂ) / 2‖ ≤
        C * ‖‖z‖⁻¹‖} := by
    rw [Bornology.isBounded_def]
    exact hbound.mono fun z hz ↦ not_not.mpr hz
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hbd
  set M : ℝ := max (max |a| |b| + 1) (max R (|a + b| / 2 + |C| + 1))
  have hM_ge_one : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ max |a| |b| + 1 := by linarith [abs_nonneg a, le_max_left |a| |b|]
    exact h1.trans (le_max_left _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  set z : ℂ := ((-M : ℝ) : ℂ)
  have hz_norm : ‖z‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hM_pos]
  have hz_mem : ‖((z - a) * (z - b)) ^ ((1 : ℂ) / 2) - z + ((a + b : ℝ) : ℂ) / 2‖ ≤
      C * ‖‖z‖⁻¹‖ := by
    by_contra hnot
    have hball : z ∈ Metric.ball (0 : ℂ) R := hR hnot
    rw [Metric.mem_ball, dist_zero_right, hz_norm] at hball
    have hMR : R ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hMa : 0 < M + a := by
    have ha : |a| + 1 ≤ M := by
      have : |a| ≤ max |a| |b| := le_max_left _ _
      linarith [le_max_left (max |a| |b| + 1) (max R (|a + b| / 2 + |C| + 1))]
    linarith [neg_abs_le a]
  have hMb : 0 < M + b := by
    have hb : |b| + 1 ≤ M := by
      have : |b| ≤ max |a| |b| := le_max_right _ _
      linarith [le_max_left (max |a| |b| + 1) (max R (|a + b| / 2 + |C| + 1))]
    linarith [neg_abs_le b]
  set r : ℝ := (M + a) * (M + b)
  have hr_pos : 0 < r := mul_pos hMa hMb
  have hprod : (z - a) * (z - b) = (r : ℂ) := by
    simp only [z, r]
    push_cast
    ring
  have hpow_eq : ((z - a) * (z - b)) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) := by
    rw [hprod, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hr_pos.le, Real.sqrt_eq_rpow]
  have hval_eq : ((z - a) * (z - b)) ^ ((1 : ℂ) / 2) - z + ((a + b : ℝ) : ℂ) / 2 =
      ((Real.sqrt r + M + (a + b) / 2 : ℝ) : ℂ) := by
    rw [hpow_eq]
    simp only [z]
    push_cast
    ring
  have hval_ge : |C| + 1 ≤ Real.sqrt r + M + (a + b) / 2 := by
    have hsqrt : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
    have hMab : |a + b| / 2 + |C| + 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hab_neg : -(|a + b| / 2) ≤ (a + b) / 2 := by linarith [neg_abs_le (a + b)]
    linarith
  have hval_pos : 0 ≤ Real.sqrt r + M + (a + b) / 2 := by
    linarith [abs_nonneg C]
  have hnorm_ge : |C| + 1 ≤
      ‖((z - a) * (z - b)) ^ ((1 : ℂ) / 2) - z + ((a + b : ℝ) : ℂ) / 2‖ := by
    rw [hval_eq, Complex.norm_real, Real.norm_of_nonneg hval_pos]
    exact hval_ge
  have hrhs_le : C * ‖‖z‖⁻¹‖ ≤ |C| := by
    rw [hz_norm, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    have hinv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM_ge_one
    calc C * M⁻¹ ≤ |C| * M⁻¹ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hM_pos.le)
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg C)
      _ = |C| := mul_one _
  linarith

/-! ### 4. Section 2.1 Toeplitz Resolvent Bound Typo (`Conv1D-v2.tex` line 191) -/

/-- Counterexample for the `C_S^{-1}` vs. `C_S` resolvent bound typo in Section 2.1
(`Conv1D-v2.tex` line 191): for `a = 0`, `b = 1`, `a0 = 1/2 ∈ (0, 1)`, `λ = 3/2`, and `C_S = 2`,
every finite discrete compression `discreteHilbertSubOp (gridIndexSet 0 1 (1 / 2) N)` satisfies
`‖((3/2) • 1 - T_N)⁻¹‖ ≤ 2`, so `((3/2) • 1 - toeplitzHilbertOp)` is invertible with inverse norm
`≤ 2`, yet `‖((3/2) • 1 - toeplitzHilbertOp)⁻¹‖` is not bounded by `C_S⁻¹ = 2⁻¹`. -/
theorem section2_resolvent_inv_cst_counterexample :
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (0 : ℝ) ≤ 2 ∧
    (∀ N : ℕ, ∃ hunit :
      IsUnit ((3 / 2 : ℂ) •
        (1 : l2Sub (gridIndexSet 0 1 (1 / 2) N) →L[ℂ] l2Sub (gridIndexSet 0 1 (1 / 2) N)) -
        discreteHilbertSubOp (gridIndexSet 0 1 (1 / 2) N)),
      ‖(hunit.unit.inv : l2Sub (gridIndexSet 0 1 (1 / 2) N) →L[ℂ] _)‖ ≤ 2) ∧
    (∃ hunit : IsUnit ((3 / 2 : ℂ) • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp),
      ‖(hunit.unit.inv : l2Int →L[ℂ] l2Int)‖ ≤ 2 ∧
        ¬ ‖(hunit.unit.inv : l2Int →L[ℂ] l2Int)‖ ≤ (2 : ℝ)⁻¹) := by
  have ha0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hCS : (0 : ℝ) ≤ 2 := by norm_num
  have hlam : (3 / 2 : ℂ) ∉ unitRealIntervalℂ := by
    rintro ⟨r, hr, hEq⟩
    have hre := congrArg Complex.re hEq
    simp at hre
    linarith [hr.2]
  have hdist : (1 / 2 : ℝ) ≤ Metric.infDist (3 / 2 : ℂ) unitRealIntervalℂ := by
    refine (Metric.le_infDist nonempty_unitRealIntervalℂ).mpr fun z hz ↦ ?_
    rcases hz with ⟨r, hr, rfl⟩
    rw [Complex.dist_eq, show (3 / 2 : ℂ) - (r : ℂ) = ((3 / 2 - r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2])]
    linarith [hr.2]
  have hinv_dist : (Metric.infDist (3 / 2 : ℂ) unitRealIntervalℂ)⁻¹ ≤ 2 := by
    have hle := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hdist
    linarith
  have hdisc : ∀ N : ℕ, ∃ hunit :
      IsUnit ((3 / 2 : ℂ) •
        (1 : l2Sub (gridIndexSet 0 1 (1 / 2) N) →L[ℂ] l2Sub (gridIndexSet 0 1 (1 / 2) N)) -
        discreteHilbertSubOp (gridIndexSet 0 1 (1 / 2) N)),
      ‖(hunit.unit.inv : l2Sub (gridIndexSet 0 1 (1 / 2) N) →L[ℂ] _)‖ ≤ 2 := fun N ↦ by
    refine ⟨isUnit_sub_discreteHilbertSubOp (gridIndexSet 0 1 (1 / 2) N) hlam, ?_⟩
    exact (norm_resolvent_discreteHilbertSubOp_le (gridIndexSet 0 1 (1 / 2) N) hlam).trans
      hinv_dist
  obtain ⟨hunit, hinv_le⟩ := isUnit_sub_toeplitzHilbertOp_of_uniform_resolvent_bound
    ha0 (3 / 2 : ℂ) 0 hCS (fun N _ ↦ hdisc N)
  refine ⟨ha0, hCS, hdisc, hunit, hinv_le, fun hbad ↦ ?_⟩
  have h1_mem : (1 : ℂ) ∈ unitRealIntervalℂ := ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  have h1_spec : (1 : ℂ) ∈ spectrum ℂ toeplitzHilbertOp := by
    rwa [spectrum_toeplitzHilbertOp]
  have hsub_spec : (3 / 2 : ℂ) - 1 ∈
      spectrum ℂ ((3 / 2 : ℂ) • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) := by
    intro hinv
    apply h1_spec
    rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hinv ⊢
    have heq : -((1 : ℂ) • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) =
        ((3 / 2 : ℂ) - 1) • (1 : l2Int →L[ℂ] l2Int) -
          ((3 / 2 : ℂ) • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) := by
      rw [sub_smul]
      abel
    have hneg : IsUnit (-((1 : ℂ) • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp)) := heq ▸ hinv
    simpa using hneg.neg
  have hinv_spec : ((3 / 2 : ℂ) - 1)⁻¹ ∈ spectrum ℂ (hunit.unit.inv : l2Int →L[ℂ] l2Int) :=
    spectrum.inv₀_mem_inv (a := hunit.unit) hsub_spec
  have h1_le : ‖(1 : l2Int →L[ℂ] l2Int)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; rfl
  have hnorm_le : ‖((3 / 2 : ℂ) - 1)⁻¹‖ ≤ ‖(hunit.unit.inv : l2Int →L[ℂ] l2Int)‖ :=
    (spectrum.norm_le_norm_mul_of_mem hinv_spec).trans
      ((mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)).trans_eq (mul_one _))
  have hnorm_eq : ‖((3 / 2 : ℂ) - 1)⁻¹‖ = 2 := by
    rw [show ((3 / 2 : ℂ) - 1)⁻¹ = (2 : ℂ) by norm_num, Complex.norm_ofNat]
  linarith

end Papers.arxiv_2303_13693
