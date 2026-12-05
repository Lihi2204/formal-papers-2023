module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.ClassicalHOActionAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Complete KC Canonical Darboux Charts and Section 6.1 / Table 1 Discrepancy Witnesses

This module establishes the 15-bracket Darboux canonicity and differential linear independence
for the Kepler–Coulomb (KC) Delaunay and shifted Goldstein/Hakobyan action–angle charts
(Section 6.1 of `arXiv:2305.10147v1`), provides shared `rPrLSqCLM` Fréchet derivative and
unimodular canonical-shift helpers reused for the harmonic oscillator charts, and proves
counterexample witnesses for printed discrepancies in Table 1 and Section 6.1.

## Main declarations

* `Papers.arxiv_2305_10147.rPrLSqCLM`, `Papers.arxiv_2305_10147.rPrLSqCLM_arccos_div_sqrt`,
  `Papers.arxiv_2305_10147.canonical_pb_unimodular_shift`: shared Fréchet-derivative and
  unimodular canonical-shift helpers.
* `Papers.arxiv_2305_10147.clKcDelaunayAngles`,
  `Papers.arxiv_2305_10147.clKcDelaunayActions`,
  `Papers.arxiv_2305_10147.clKcDelaunay_canonical_pb`,
  `Papers.arxiv_2305_10147.clKcDelaunay_linearIndependent_fderiv`: complete 15-bracket Darboux
  canonicity and differential linear independence for the KC Delaunay chart.
* `Papers.arxiv_2305_10147.clKcShiftedAngles`,
  `Papers.arxiv_2305_10147.clKcShiftedActions`,
  `Papers.arxiv_2305_10147.clKcShifted_canonical_pb`,
  `Papers.arxiv_2305_10147.clKcShifted_linearIndependent_fderiv`: complete 15-bracket Darboux
  canonicity and differential linear independence for the shifted Goldstein/Hakobyan KC chart.
* `Papers.arxiv_2305_10147.not_table1_thetaLadder_eq_line1138`,
  `Papers.arxiv_2305_10147.not_table1_thetaLadder_phase_eq_line1143`,
  `Papers.arxiv_2305_10147.not_clXiPhi_line1200_commutes_clLSq`,
  `Papers.arxiv_2305_10147.not_clKc_shifted_cross_pb_zero`: counterexample witnesses for
  printed discrepancies in Table 1 and Section 6.1.

## Source correspondence

Formalizes Section 6.1 and Table 1 of
`KC_HO_17may23.tex` (`arXiv:2305.10147v1`).

## Formalization Notes

* Table 1 (`\label{tabla}`, line 1138 col 2) writes `i p_θ + ℓ cos θ` omitting `sin θ`
  (`not_table1_thetaLadder_eq_line1138`), and line 1143 col 2 writes
  `arccos(ℓ / cos θ) √(ℓ² - m²)` instead of `arccos(ℓ cos θ / √(ℓ² - m²))`
  (`not_table1_thetaLadder_phase_eq_line1143`).
* Section 6.1 (line 1200) and Section 6.2 (line 1294) write `+` inside the `arccos` argument of
  `ξ_φ` rather than `-` (`not_clXiPhi_line1200_commutes_clLSq`).
* Section 6.1 (lines 1220–1230 and `\label{aakc}` line 1266) pairs shifted actions
  `(J_φ, J_θ, J_r)` with unshifted angles `(ξ_φ, ξ_θ, ξ_r)`, yielding nonvanishing cross
  brackets `{ξ_φ, J_θ} = -1` and `{ξ_θ, J_r} = -1` (`not_clKc_shifted_cross_pb_zero`); the
  unimodularly shifted angles `clKcShiftedAngles` restore all 15 Darboux brackets.
-/

namespace Papers.arxiv_2305_10147

open scoped Real Topology

public section

/-! ### Shared `(r, p_r, L²)` Fréchet-Derivative and Canonical-Shift Helpers -/

/-- Linear functional representing the Fréchet derivative of a smooth function of `(r, p_r, L²)`
at `x` with partial derivatives `(dr, dpr, dL)`. -/
noncomputable def rPrLSqCLM (dr dpr dL : ℝ) (x : PhaseSpace) : PhaseSpace →L[ℝ] ℝ :=
  gradCLM dr
    (dL * (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3)) 0
    dpr (dL * (2 * coordPtheta x)) (dL * (2 * coordPphi x / Real.sin (coordTheta x) ^ 2))

theorem rPrLSqCLM_def (dr dpr dL : ℝ) (x : PhaseSpace) :
    rPrLSqCLM dr dpr dL x = gradCLM dr
      (dL * (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3)) 0
      dpr (dL * (2 * coordPtheta x)) (dL * (2 * coordPphi x / Real.sin (coordTheta x) ^ 2)) :=
  (rfl)

@[simp]
theorem rPrLSqCLM_apply (dr dpr dL : ℝ) (x v : PhaseSpace) :
    rPrLSqCLM dr dpr dL x v =
      dr * v.1.ofLp 0 -
      dL * (2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) *
        v.1.ofLp 1 +
      dpr * v.2.ofLp 0 +
      dL * (2 * coordPtheta x) * v.2.ofLp 1 +
      dL * (2 * coordPphi x / Real.sin (coordTheta x) ^ 2) * v.2.ofLp 2 := by
  rw [rPrLSqCLM_def, gradCLM_apply]; ring

/-- Strictly positive lower bound `L² - p_φ² > 0` whenever `sin θ ≠ 0` and `p_θ > 0`. -/
theorem clLSq_sub_pphi_sq_pos {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x) :
    0 < clLSq x - coordPphi x ^ 2 := by
  have h1 : Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2) =
      coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 +
        coordPphi x ^ 2 * Real.cos (coordTheta x) ^ 2 := by
    rw [clLSq_def, mul_sub, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hsin),
      Real.cos_sq' (coordTheta x)]
    ring
  have h2 : 0 < Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2) := by
    rw [h1]; positivity
  exact pos_of_mul_pos_right h2 (sq_nonneg _)

/-- Any observable whose differential has the `(r, p_r, L²)` form Poisson-commutes with `ξ_φ`. -/
theorem pb_clKcXiPhi_of_r_pr_LSq {F : PhaseSpace → ℝ} {dr dpr dL : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x)
    (hF : HasFDerivAt F (rPrLSqCLM dr dpr dL x) x) :
    pb clKcXiPhi F x = 0 := by
  have hW_ne : clLSq x - coordPphi x ^ 2 ≠ 0 := (clLSq_sub_pphi_sq_pos hsin hpt).ne'
  rw [rPrLSqCLM_def] at hF
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcXiPhi hsin hpt) hF]
  field_simp
  rw [clLSq_def]
  field_simp
  rw [Real.cos_sq' (coordTheta x)]
  ring

/-- Any observable whose differential has the `(r, p_r, L²)` form Poisson-commutes with `L_z`. -/
theorem pb_clLz_of_r_pr_LSq {F : PhaseSpace → ℝ} {dr dpr dL : ℝ} {x : PhaseSpace}
    (hF : HasFDerivAt F (rPrLSqCLM dr dpr dL x) x) :
    pb clLz F x = 0 := by
  rw [rPrLSqCLM_def] at hF
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) hF]; ring

/-- Poisson bracket of `λ_θ` with an observable whose differential has the `(r, p_r, L²)` form. -/
theorem pb_clThetaLadderPhase_of_r_pr_LSq {F : PhaseSpace → ℝ} {dr dpr dL : ℝ}
    {x : PhaseSpace} (hsin : 0 < Real.sin (coordTheta x)) (hpt : 0 < coordPtheta x)
    (hF : HasFDerivAt F (rPrLSqCLM dr dpr dL x) x) :
    pb clThetaLadderPhase F x = 2 * Real.sqrt (clLSq x) * dL := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hL_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hW_ne : clLSq x - coordPphi x ^ 2 ≠ 0 := (clLSq_sub_pphi_sq_pos hsin.ne' hpt).ne'
  have hsin_ne : Real.sin (coordTheta x) ≠ 0 := hsin.ne'
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  rw [rPrLSqCLM_def] at hF
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clThetaLadderPhase hsin hpt) hF]
  field_simp
  rw [hsq, clLSq_def]
  field_simp
  rw [Real.cos_sq' (coordTheta x)]
  ring

/-- Poisson bracket of two observables whose differentials have the `(r, p_r, L²)` form. -/
theorem pb_of_r_pr_LSq {F G : PhaseSpace → ℝ} {dr₁ dpr₁ dL₁ dr₂ dpr₂ dL₂ : ℝ}
    {x : PhaseSpace} (hF : HasFDerivAt F (rPrLSqCLM dr₁ dpr₁ dL₁ x) x)
    (hG : HasFDerivAt G (rPrLSqCLM dr₂ dpr₂ dL₂ x) x) :
    pb F G x = dr₁ * dpr₂ - dpr₁ * dr₂ := by
  rw [rPrLSqCLM_def] at hF hG
  rw [pb_eq_of_hasFDerivAt hF hG]; ring

/-- Chain rule for `y ↦ arccos(num y / √(den y))` when `num` and `den` have `(r, p_r, L²)`
differentials and `den x - num x ^ 2 = rem ^ 2` with `rem > 0`. -/
theorem rPrLSqCLM_arccos_div_sqrt {num den : PhaseSpace → ℝ}
    {nr npr nL dr dpr dL rem : ℝ} {x : PhaseSpace}
    (hnum : HasFDerivAt num (rPrLSqCLM nr npr nL x) x)
    (hden : HasFDerivAt den (rPrLSqCLM dr dpr dL x) x)
    (hden_pos : 0 < den x) (hrem_pos : 0 < rem) (hrem_sq : den x - num x ^ 2 = rem ^ 2) :
    HasFDerivAt (fun y ↦ Real.arccos (num y / Real.sqrt (den y)))
      (rPrLSqCLM ((num x * dr - 2 * nr * den x) / (2 * rem * den x))
        ((num x * dpr - 2 * npr * den x) / (2 * rem * den x))
        ((num x * dL - 2 * nL * den x) / (2 * rem * den x)) x) x := by
  set S := Real.sqrt (den x)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hden_pos
  have hS_sq : S ^ 2 = den x := Real.sq_sqrt hden_pos.le
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hrem_ne : rem ≠ 0 := hrem_pos.ne'
  have hden_ne : den x ≠ 0 := hden_pos.ne'
  have hnum' : HasFDerivAt num (gradCLM nr
      (nL * (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3)) 0
      npr (nL * (2 * coordPtheta x)) (nL * (2 * coordPphi x / Real.sin (coordTheta x) ^ 2))) x := by
    rwa [rPrLSqCLM_def] at hnum
  have hden' : HasFDerivAt den (gradCLM dr
      (dL * (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3)) 0
      dpr (dL * (2 * coordPtheta x)) (dL * (2 * coordPphi x / Real.sin (coordTheta x) ^ 2))) x := by
    rwa [rPrLSqCLM_def] at hden
  have hS_f : HasFDerivAt (fun y ↦ Real.sqrt (den y))
      (gradCLM (dr / (2 * S))
        (dL / (2 * S) *
          (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3)) 0
        (dpr / (2 * S)) (dL / (2 * S) * (2 * coordPtheta x))
        (dL / (2 * S) * (2 * coordPphi x / Real.sin (coordTheta x) ^ 2))) x := by
    have hsd : HasDerivAt Real.sqrt (1 / (2 * S)) (den x) := by
      simpa [one_div] using Real.hasDerivAt_sqrt hden_ne
    refine (hasFDerivAt_gradCLM_comp_real hsd hden').congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [gradCLM_apply]; ring
  have hu_f := hasFDerivAt_gradCLM_div hnum' hS_f hS_ne
  set u := num x / S
  have hu_sq_lt : u ^ 2 < 1 := by
    dsimp [u]; rw [div_pow, hS_sq, div_lt_one hden_pos]
    nlinarith [sq_pos_of_pos hrem_pos]
  have hu_ne1 : u ≠ 1 := fun h ↦ by rw [h, one_pow] at hu_sq_lt; exact lt_irrefl 1 hu_sq_lt
  have hu_nem1 : u ≠ -1 := fun h ↦ by rw [h] at hu_sq_lt; norm_num at hu_sq_lt
  have hsqrt1 : Real.sqrt (1 - u ^ 2) = rem / S := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos hrem_pos hS_pos)]
    dsimp [u]
    field_simp; rw [hS_sq]; linear_combination -hrem_sq
  have harc : HasDerivAt Real.arccos (-(S / rem)) u := by
    have h := Real.hasDerivAt_arccos hu_nem1 hu_ne1
    rw [hsqrt1] at h
    have hval : -(1 / (rem / S)) = -(S / rem) := by field_simp
    rwa [hval] at h
  refine (hasFDerivAt_gradCLM_comp_real harc hu_f).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have h1 : Real.sqrt (den x) = S := rfl
  simp only [rPrLSqCLM_apply, gradCLM_apply]
  rw [h1]
  field_simp; rw [hS_sq]; ring

/-- Fréchet derivative of `√L²` in `(r, p_r, L²)` form. -/
theorem hasFDerivAt_sqrt_clLSq_rPrLSq {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    HasFDerivAt (fun y ↦ Real.sqrt (clLSq y))
      (rPrLSqCLM 0 0 (1 / (2 * Real.sqrt (clLSq x))) x) x := by
  refine (hasFDerivAt_sqrt_clLSq hsin hL).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [rPrLSqCLM_apply, gradCLM_apply]; ring

/-- Fréchet derivative of the HO Hamiltonian `H_{HO}` in `(r, p_r, L²)` form. -/
theorem hasFDerivAt_clHoH_rPrLSq (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (clHoH ω)
      (rPrLSqCLM (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)
        (2 * coordPr x) (1 / coordR x ^ 2) x) x := by
  refine (hasFDerivAt_clHoH ω hr hsin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [rPrLSqCLM_apply, gradCLM_apply]; ring

/-- Left congruence of the Poisson bracket under local equality on a neighborhood of `x`. -/
theorem pb_congr_left_nhds {F₁ F₂ G : PhaseSpace → ℝ} {x : PhaseSpace}
    (h : F₁ =ᶠ[nhds x] F₂) : pb F₁ G x = pb F₂ G x := by
  rw [pb_skew, pb_skew F₂, pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ h]

/-- Right congruence of the Poisson bracket under local equality on a neighborhood of `x`. -/
theorem pb_congr_right_nhds {F G₁ G₂ : PhaseSpace → ℝ} {x : PhaseSpace}
    (h : G₁ =ᶠ[nhds x] G₂) : pb F G₁ x = pb F G₂ x := by
  rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ h]

/-- Unimodular linear canonical shift sending a Darboux chart `(Q₀, Q₁, Q₂; P₀, P₁, P₂)` to
`(Q₀ + α (Q₁ + Q₂), Q₁ + Q₂, Q₂; P₀, P'₁, P₂ - P₁)` where `P'₁ = P₁ - α P₀` near `x`. -/
theorem canonical_pb_unimodular_shift
    {Q₀ Q₁ Q₂ P₀ P₁ P₂ P'₁ : PhaseSpace → ℝ} {α : ℝ} {x : PhaseSpace}
    (hQ₀ : DifferentiableAt ℝ Q₀ x) (hQ₁ : DifferentiableAt ℝ Q₁ x)
    (hQ₂ : DifferentiableAt ℝ Q₂ x) (hP₀ : DifferentiableAt ℝ P₀ x)
    (hP₁ : DifferentiableAt ℝ P₁ x) (hP₂ : DifferentiableAt ℝ P₂ x)
    (hP'₁ : P'₁ =ᶠ[nhds x] fun y ↦ P₁ y - α * P₀ y)
    (h00 : pb Q₀ P₀ x = 1) (h01 : pb Q₀ P₁ x = 0) (h02 : pb Q₀ P₂ x = 0)
    (h10 : pb Q₁ P₀ x = 0) (h11 : pb Q₁ P₁ x = 1) (h12 : pb Q₁ P₂ x = 0)
    (h20 : pb Q₂ P₀ x = 0) (h21 : pb Q₂ P₁ x = 0) (h22 : pb Q₂ P₂ x = 1)
    (hq01 : pb Q₀ Q₁ x = 0) (hq02 : pb Q₀ Q₂ x = 0) (hq12 : pb Q₁ Q₂ x = 0)
    (hp01 : pb P₀ P₁ x = 0) (hp02 : pb P₀ P₂ x = 0) (hp12 : pb P₁ P₂ x = 0) :
    let Q' : Fin 3 → PhaseSpace → ℝ :=
      ![fun y ↦ Q₀ y + α * (Q₁ y + Q₂ y), fun y ↦ Q₁ y + Q₂ y, Q₂]
    let P' : Fin 3 → PhaseSpace → ℝ := ![P₀, P'₁, fun y ↦ P₂ y - P₁ y]
    (∀ i j, pb (Q' i) (P' j) x = if i = j then 1 else 0) ∧
    (∀ i j, pb (Q' i) (Q' j) x = 0) ∧
    (∀ i j, pb (P' i) (P' j) x = 0) := by
  intro Q' P'
  have hQ₁₂ : DifferentiableAt ℝ (fun y ↦ Q₁ y + Q₂ y) x := hQ₁.add hQ₂
  have hQ'₁_l : ∀ G, pb (fun y ↦ Q₁ y + Q₂ y) G x = pb Q₁ G x + pb Q₂ G x := fun G ↦
    pb_add_left G hQ₁ hQ₂
  have hQ'₁_r : ∀ F, pb F (fun y ↦ Q₁ y + Q₂ y) x = pb F Q₁ x + pb F Q₂ x := fun F ↦
    pb_add_right F hQ₁ hQ₂
  have hQ'₀_l : ∀ G, pb (fun y ↦ Q₀ y + α * (Q₁ y + Q₂ y)) G x =
      pb Q₀ G x + α * (pb Q₁ G x + pb Q₂ G x) := fun G ↦ by
    rw [pb_add_left G hQ₀ (hQ₁₂.const_mul α), pb_const_mul_left, hQ'₁_l]
  have hQ'₀_r : ∀ F, pb F (fun y ↦ Q₀ y + α * (Q₁ y + Q₂ y)) x =
      pb F Q₀ x + α * (pb F Q₁ x + pb F Q₂ x) := fun F ↦ by
    rw [pb_add_right F hQ₀ (hQ₁₂.const_mul α), pb_const_mul_right, hQ'₁_r]
  have hP'₁_r : ∀ F, pb F P'₁ x = pb F P₁ x - α * pb F P₀ x := fun F ↦ by
    rw [pb_congr_right_nhds hP'₁, pb_sub_right F hP₁ (hP₀.const_mul α), pb_const_mul_right]
  have hP'₁_l : ∀ G, pb P'₁ G x = pb P₁ G x - α * pb P₀ G x := fun G ↦ by
    rw [pb_congr_left_nhds hP'₁, pb_sub_left G hP₁ (hP₀.const_mul α), pb_const_mul_left]
  have hP'₂_r : ∀ F, pb F (fun y ↦ P₂ y - P₁ y) x = pb F P₂ x - pb F P₁ x := fun F ↦
    pb_sub_right F hP₂ hP₁
  have hP'₂_l : ∀ G, pb (fun y ↦ P₂ y - P₁ y) G x = pb P₂ G x - pb P₁ G x := fun G ↦
    pb_sub_left G hP₂ hP₁
  have hq10 : pb Q₁ Q₀ x = 0 := by rw [pb_skew, hq01, neg_zero]
  have hq20 : pb Q₂ Q₀ x = 0 := by rw [pb_skew, hq02, neg_zero]
  have hq21 : pb Q₂ Q₁ x = 0 := by rw [pb_skew, hq12, neg_zero]
  have hp10 : pb P₁ P₀ x = 0 := by rw [pb_skew, hp01, neg_zero]
  have hp20 : pb P₂ P₀ x = 0 := by rw [pb_skew, hp02, neg_zero]
  have hp21 : pb P₂ P₁ x = 0 := by rw [pb_skew, hp12, neg_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp [Q', P']
    · rw [hQ'₀_l, h00, h10, h20]; ring
    · rw [hP'₁_r, hQ'₀_l, hQ'₀_l, h01, h11, h21, h00, h10, h20]; ring
    · rw [hP'₂_r, hQ'₀_l, hQ'₀_l, h02, h12, h22, h01, h11, h21]; ring
    · rw [hQ'₁_l, h10, h20]; ring
    · rw [hP'₁_r, hQ'₁_l, hQ'₁_l, h11, h21, h10, h20]; ring
    · rw [hP'₂_r, hQ'₁_l, hQ'₁_l, h12, h22, h11, h21]; ring
    · exact h20
    · rw [hP'₁_r, h21, h20]; ring
    · rw [hP'₂_r, h22, h21]; ring
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp [Q']
    · exact pb_self _ x
    · rw [hQ'₀_l, hQ'₁_r, hQ'₁_r, hQ'₁_r, hq01, hq02, pb_self, pb_self, hq12, hq21]; ring
    · rw [hQ'₀_l, hq02, hq12, pb_self]; ring
    · rw [hQ'₀_r, hQ'₁_l, hQ'₁_l, hQ'₁_l, hq10, hq20, pb_self, pb_self, hq12, hq21]; ring
    · exact pb_self _ x
    · rw [hQ'₁_l, hq12, pb_self]; ring
    · rw [hQ'₀_r, hq20, hq21, pb_self]; ring
    · rw [hQ'₁_r, hq21, pb_self]; ring
    · exact pb_self _ x
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp [P']
    · exact pb_self _ x
    · rw [hP'₁_r, pb_self, hp01]; ring
    · rw [hP'₂_r, hp02, hp01]; ring
    · rw [hP'₁_l, pb_self, hp10]; ring
    · exact pb_self _ x
    · rw [hP'₁_l, hP'₂_r, hP'₂_r, hp12, pb_self, hp02, hp01]; ring
    · rw [hP'₂_l, hp20, hp10]; ring
    · rw [hP'₂_l, hP'₁_r, hP'₁_r, hp21, hp20, pb_self, hp10]; ring
    · exact pb_self _ x

private theorem hasFDerivAt_clKcH_rPrLSq (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (clKcH k)
      (rPrLSqCLM (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)
        (2 * coordPr x) (1 / coordR x ^ 2) x) x := by
  refine (hasFDerivAt_clKcH k hr hsin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [rPrLSqCLM_apply, gradCLM_apply]; ring

private theorem hasFDerivAt_kcAction_rPrLSq {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    HasFDerivAt (fun y ↦ k / (2 * Real.sqrt (-clKcH k y)))
      (rPrLSqCLM ((1 / clKcFreq k (clKcH k x)) * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3))
        ((1 / clKcFreq k (clKcH k x)) * (2 * coordPr x))
        ((1 / clKcFreq k (clKcH k x)) * (1 / coordR x ^ 2)) x) x := by
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hu_pos : 0 < Real.sqrt (-clKcH k x) := Real.sqrt_pos.mpr hnegH
  have hu_sq : Real.sqrt (-clKcH k x) ^ 2 = -clKcH k x := Real.sq_sqrt hnegH.le
  have hrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t))
      (-1 / (2 * Real.sqrt (-clKcH k x))) (clKcH k x) := by
    have h1 := (Real.hasDerivAt_sqrt hnegH.ne').comp (clKcH k x) (hasDerivAt_neg (clKcH k x))
    rw [Function.comp_def] at h1
    have hval : 1 / (2 * Real.sqrt (-clKcH k x)) * -1 = -1 / (2 * Real.sqrt (-clKcH k x)) := by ring
    rwa [hval] at h1
  have hdiv : HasDerivAt (fun t : ℝ ↦ k / (2 * t))
      (-k / (2 * Real.sqrt (-clKcH k x) ^ 2)) (Real.sqrt (-clKcH k x)) := by
    have h := (hasDerivAt_inv hu_pos.ne').const_mul (k / 2)
    have hfn : (fun t : ℝ ↦ k / (2 * t)) = fun t ↦ (k / 2) * t⁻¹ := by ext t; ring
    rw [hfn]
    have hval : (k / 2) * -((Real.sqrt (-clKcH k x)) ^ 2)⁻¹ =
        -k / (2 * Real.sqrt (-clKcH k x) ^ 2) := by ring
    rwa [hval] at h
  have hd : HasDerivAt (fun t : ℝ ↦ k / (2 * Real.sqrt (-t)))
      (1 / clKcFreq k (clKcH k x)) (clKcH k x) := by
    have hcomp := hdiv.comp (clKcH k x) hrt
    rw [Function.comp_def] at hcomp
    have hval : -k / (2 * Real.sqrt (-clKcH k x) ^ 2) * (-1 / (2 * Real.sqrt (-clKcH k x))) =
        1 / clKcFreq k (clKcH k x) := by
      rw [clKcFreq_def]
      have hu_ne : Real.sqrt (-clKcH k x) ≠ 0 := hu_pos.ne'
      have hH_ne : clKcH k x ≠ 0 := hH.ne
      field_simp; rw [hu_sq]; ring
    rwa [hval] at hcomp
  have hfn : (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) =
      (fun t : ℝ ↦ k / (2 * Real.sqrt (-t))) ∘ clKcH k := rfl
  rw [hfn]
  have hH_f : HasFDerivAt (clKcH k) (gradCLM (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)
      (1 / coordR x ^ 2 *
        (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3)) 0
      (2 * coordPr x) (1 / coordR x ^ 2 * (2 * coordPtheta x))
      (1 / coordR x ^ 2 * (2 * coordPphi x / Real.sin (coordTheta x) ^ 2))) x := by
    have h := hasFDerivAt_clKcH_rPrLSq k hr hsin
    rwa [rPrLSqCLM_def] at h
  refine (hasFDerivAt_gradCLM_comp_real hd hH_f).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [rPrLSqCLM_apply, gradCLM_apply]; ring

private theorem hasFDerivAt_clKcShiftPhase_rPrLSq (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hpr : coordPr x < 0) :
    let num : PhaseSpace → ℝ := fun y ↦ 2 * clLSq y / coordR y - k
    let den : PhaseSpace → ℝ := fun y ↦ k ^ 2 + 4 * clKcH k y * clLSq y
    let rem : ℝ := -2 * Real.sqrt (clLSq x) * coordPr x
    HasFDerivAt (clKcShiftPhase k)
      (rPrLSqCLM
        ((num x * (4 * clLSq x * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)) -
          2 * (-2 * clLSq x / coordR x ^ 2) * den x) / (2 * rem * den x))
        ((num x * (8 * clLSq x * coordPr x)) / (2 * rem * den x))
        ((num x * (4 * clKcH k x + 4 * clLSq x / coordR x ^ 2) -
          2 * (2 / coordR x) * den x) / (2 * rem * den x)) x) x := by
  intro num den rem
  have hH_f := hasFDerivAt_clKcH_rPrLSq k hr.ne' hsin
  have hL_f := hasFDerivAt_clLSq hsin
  have hR_f := hasFDerivAt_coordR x
  have hnum_f : HasFDerivAt num
      (rPrLSqCLM (-2 * clLSq x / coordR x ^ 2) 0 (2 / coordR x) x) x := by
    have h1 := ((hasFDerivAt_gradCLM_div hL_f hR_f hr.ne').const_mul 2).sub_const k
    have hfn : num = fun y ↦ 2 * (clLSq y / coordR y) - k := by ext y; dsimp [num]; ring
    rw [hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, smul_apply, smul_eq_mul]
    have hr_ne : coordR x ≠ 0 := hr.ne'
    field_simp; ring
  have hden_f : HasFDerivAt den
      (rPrLSqCLM (4 * clLSq x * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3))
        (8 * clLSq x * coordPr x) (4 * clKcH k x + 4 * clLSq x / coordR x ^ 2) x) x := by
    have h1 := ((hH_f.const_mul 4).mul hL_f).const_add (k ^ 2)
    have hfn : den = fun y ↦ k ^ 2 + (4 * clKcH k y) * clLSq y := rfl
    rw [hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have hrem_pos : 0 < rem := by
    dsimp [rem]
    have h1 : 0 < Real.sqrt (clLSq x) * (-coordPr x) :=
      mul_pos (Real.sqrt_pos.mpr hL) (neg_pos.mpr hpr)
    linarith
  have hrem_sq : den x - num x ^ 2 = rem ^ 2 := by
    dsimp [num, den, rem]
    have hH_eq : clKcH k x = coordPr x ^ 2 - k / coordR x + clLSq x / coordR x ^ 2 := by
      rw [clKcH_def, clCentralH_def, clKcPotential_def]; ring
    have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
    have hr_ne : coordR x ≠ 0 := hr.ne'
    rw [hH_eq]; field_simp; rw [hsq]; ring
  have hden_pos : 0 < den x := by nlinarith [sq_nonneg (num x), sq_pos_of_pos hrem_pos]
  have hfun : clKcShiftPhase k = fun y ↦ Real.arccos (num y / Real.sqrt (den y)) := by
    ext y; rw [clKcShiftPhase_def]; dsimp [num, den]; ring_nf
  rw [hfun]
  refine (rPrLSqCLM_arccos_div_sqrt hnum_f hden_f hden_pos hrem_pos hrem_sq).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [rPrLSqCLM_apply]; ring

private theorem hasFDerivAt_clKcXiR_rPrLSq {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hH : clKcH k x < 0) (hpr : coordPr x < 0) :
    let u := Real.sqrt (-clKcH k x)
    let dr₁ := -2 * coordPr x * u / k +
      coordR x * coordPr x / (k * u) * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)
    let dpr₁ := -2 * coordR x * u / k + coordR x * coordPr x / (k * u) * (2 * coordPr x)
    let dL₁ := coordR x * coordPr x / (k * u) * (1 / coordR x ^ 2)
    let num : PhaseSpace → ℝ := fun y ↦ -k - 2 * clKcH k y * coordR y
    let den : PhaseSpace → ℝ := fun y ↦ k ^ 2 + 4 * clKcH k y * clLSq y
    let rem : ℝ := -2 * u * coordR x * coordPr x
    let dr₂ := (num x * (4 * clLSq x * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)) -
      2 * (-2 * (clKcH k x + coordR x * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3))) *
        den x) / (2 * rem * den x)
    let dpr₂ := (num x * (8 * clLSq x * coordPr x) -
      2 * (-4 * coordR x * coordPr x) * den x) / (2 * rem * den x)
    let dL₂ := (num x * (4 * clKcH k x + 4 * clLSq x / coordR x ^ 2) -
      2 * (-2 / coordR x) * den x) / (2 * rem * den x)
    HasFDerivAt (clKcXiR k) (rPrLSqCLM (dr₁ + dr₂) (dpr₁ + dpr₂) (dL₁ + dL₂) x) x := by
  intro u dr₁ dpr₁ dL₁ num den rem dr₂ dpr₂ dL₂
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hnegH
  have hu_sq : u ^ 2 = -clKcH k x := Real.sq_sqrt hnegH.le
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hH_f := hasFDerivAt_clKcH_rPrLSq k hr.ne' hsin
  have hL_f := hasFDerivAt_clLSq hsin
  have hR_f := hasFDerivAt_coordR x
  have hP_f := hasFDerivAt_coordPr x
  have hu_f : HasFDerivAt (fun y ↦ Real.sqrt (-clKcH k y))
      (rPrLSqCLM ((-1 / (2 * u)) * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3))
        ((-1 / (2 * u)) * (2 * coordPr x)) ((-1 / (2 * u)) * (1 / coordR x ^ 2)) x) x := by
    have hrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (-1 / (2 * u)) (clKcH k x) := by
      have h1 := (Real.hasDerivAt_sqrt hnegH.ne').comp (clKcH k x) (hasDerivAt_neg (clKcH k x))
      rw [Function.comp_def] at h1
      have hval : 1 / (2 * Real.sqrt (-clKcH k x)) * -1 = -1 / (2 * u) := by ring
      rwa [hval] at h1
    have hfn : (fun y ↦ Real.sqrt (-clKcH k y)) = (fun t : ℝ ↦ Real.sqrt (-t)) ∘ clKcH k := rfl
    rw [hfn]
    have hH_f' : HasFDerivAt (clKcH k) (gradCLM (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)
        (1 / coordR x ^ 2 *
          (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3)) 0
        (2 * coordPr x) (1 / coordR x ^ 2 * (2 * coordPtheta x))
        (1 / coordR x ^ 2 * (2 * coordPphi x / Real.sin (coordTheta x) ^ 2))) x := by
      rwa [rPrLSqCLM_def] at hH_f
    refine (hasFDerivAt_gradCLM_comp_real hrt hH_f').congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply]; ring
  have hterm1 : HasFDerivAt
      (fun y ↦ -2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)
      (rPrLSqCLM dr₁ dpr₁ dL₁ x) x := by
    have hfn : (fun y ↦ -2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k) =
        fun y ↦ (-2 / k) * ((coordR y * coordPr y) * Real.sqrt (-clKcH k y)) := by ext y; ring
    rw [hfn]
    have h1 := ((hR_f.mul hP_f).mul hu_f).const_mul (-2 / k)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, add_apply, smul_apply, smul_eq_mul]
    dsimp [dr₁, dpr₁, dL₁]; field_simp; ring
  have hnum_f : HasFDerivAt num
      (rPrLSqCLM (-2 * (clKcH k x + coordR x * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)))
        (-4 * coordR x * coordPr x) (-2 / coordR x) x) x := by
    have h1 := ((hH_f.const_mul 2).mul hR_f).const_sub (-k)
    have hfn : num = fun y ↦ -k - (2 * clKcH k y) * coordR y := rfl
    rw [hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, neg_apply, add_apply, smul_apply, smul_eq_mul]
    have hr_ne : coordR x ≠ 0 := hr.ne'
    field_simp; ring
  have hden_f : HasFDerivAt den
      (rPrLSqCLM (4 * clLSq x * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3))
        (8 * clLSq x * coordPr x) (4 * clKcH k x + 4 * clLSq x / coordR x ^ 2) x) x := by
    have h1 := ((hH_f.const_mul 4).mul hL_f).const_add (k ^ 2)
    have hfn : den = fun y ↦ k ^ 2 + (4 * clKcH k y) * clLSq y := rfl
    rw [hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have hrem_pos : 0 < rem := by
    dsimp [rem]
    have h1 : 0 < u * coordR x * (-coordPr x) :=
      mul_pos (mul_pos hu_pos hr) (neg_pos.mpr hpr)
    linarith
  have hrem_sq : den x - num x ^ 2 = rem ^ 2 := by
    dsimp [num, den, rem]
    have hH_eq : clKcH k x = coordPr x ^ 2 - k / coordR x + clLSq x / coordR x ^ 2 := by
      rw [clKcH_def, clCentralH_def, clKcPotential_def]; ring
    have hr_ne : coordR x ≠ 0 := hr.ne'
    calc k ^ 2 + 4 * clKcH k x * clLSq x - (-k - 2 * clKcH k x * coordR x) ^ 2
      _ = -4 * clKcH k x * (coordR x ^ 2 * clKcH k x + k * coordR x - clLSq x) := by ring
      _ = -4 * clKcH k x * (coordR x ^ 2 * coordPr x ^ 2) := by rw [hH_eq]; field_simp; ring
      _ = (-2 * u * coordR x * coordPr x) ^ 2 := by
        have h1 : -clKcH k x = u ^ 2 := hu_sq.symm
        linear_combination 4 * coordR x ^ 2 * coordPr x ^ 2 * h1
  have hden_pos : 0 < den x := by nlinarith [sq_nonneg (num x), sq_pos_of_pos hrem_pos]
  have hterm2 := rPrLSqCLM_arccos_div_sqrt hnum_f hden_f hden_pos hrem_pos hrem_sq
  have hfun : clKcXiR k =
      fun y ↦ (-2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k) +
        Real.arccos (num y / Real.sqrt (den y)) :=
    funext (clKcXiR_def k)
  rw [hfun]
  refine (hterm1.add hterm2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, rPrLSqCLM_apply]; ring

/-! ### Part 1: Complete 15-Bracket KC Darboux Canonicity and Independence (Section 6.1) -/

/-- `{ξ_φ, L²} = 0` away from `sin θ = 0` and `p_θ = 0`. -/
theorem pb_clKcXiPhi_clLSq {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x) :
    pb clKcXiPhi clLSq x = 0 := by
  have hL_f : HasFDerivAt clLSq (rPrLSqCLM 0 0 1 x) x := by
    simpa only [rPrLSqCLM, one_mul] using hasFDerivAt_clLSq hsin
  exact pb_clKcXiPhi_of_r_pr_LSq hsin hpt hL_f

/-- `{ξ_φ, H_{KC}} = 0` away from `r = 0`, `sin θ = 0`, and `p_θ = 0`. -/
theorem pb_clKcXiPhi_clKcH (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x) :
    pb clKcXiPhi (clKcH k) x = 0 :=
  pb_clKcXiPhi_of_r_pr_LSq hsin hpt (hasFDerivAt_clKcH_rPrLSq k hr hsin)

/-- `{ξ_φ, λ_θ} = 0` on `sin θ > 0` and `p_θ > 0`. -/
theorem pb_clKcXiPhi_clThetaLadderPhase {x : PhaseSpace}
    (hsin : 0 < Real.sin (coordTheta x)) (hpt : 0 < coordPtheta x) :
    pb clKcXiPhi clThetaLadderPhase x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hL_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hW_ne : clLSq x - coordPphi x ^ 2 ≠ 0 := (clLSq_sub_pphi_sq_pos hsin.ne' hpt).ne'
  have hsin_ne : Real.sin (coordTheta x) ≠ 0 := hsin.ne'
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcXiPhi hsin.ne' hpt)
    (hasFDerivAt_clThetaLadderPhase hsin hpt)]
  field_simp
  rw [clLSq_def]
  field_simp
  rw [Real.cos_sq' (coordTheta x)]
  ring

/-- `{ξ_φ, ξ_θ} = 0` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`. -/
theorem pb_clKcXiPhi_clKcXiTheta (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    pb clKcXiPhi (clKcXiTheta k) x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hsh_f := hasFDerivAt_clKcShiftPhase_rPrLSq k hr hsin.ne' hL hpr
  have hfun : clKcXiTheta k = fun y ↦ clThetaLadderPhase y + clKcShiftPhase k y :=
    funext (clKcXiTheta_def k)
  rw [hfun, pb_add_right clKcXiPhi (hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt
    hsh_f.differentiableAt, pb_clKcXiPhi_clThetaLadderPhase hsin hpt,
    pb_clKcXiPhi_of_r_pr_LSq hsin.ne' hpt hsh_f, add_zero]

/-- `{ξ_φ, ξ_r} = 0` on `k ≠ 0`, `r > 0`, `sin θ ≠ 0`, `p_θ > 0`, `H_{KC} < 0`, `p_r < 0`. -/
theorem pb_clKcXiPhi_clKcXiR {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hpt : 0 < coordPtheta x) (hH : clKcH k x < 0) (hpr : coordPr x < 0) :
    pb clKcXiPhi (clKcXiR k) x = 0 :=
  pb_clKcXiPhi_of_r_pr_LSq hsin hpt (hasFDerivAt_clKcXiR_rPrLSq hk hr hsin hH hpr)

/-- `{ξ_θ, L_z} = 0` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`. -/
theorem pb_clKcXiTheta_clLz (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    pb (clKcXiTheta k) clLz x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hsh_f := hasFDerivAt_clKcShiftPhase_rPrLSq k hr hsin.ne' hL hpr
  have hth_pb : pb clThetaLadderPhase clLz x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clThetaLadderPhase hsin hpt) (hasFDerivAt_clLz x)]; ring
  have hsh_pb : pb (clKcShiftPhase k) clLz x = 0 := by
    rw [pb_skew, pb_clLz_of_r_pr_LSq hsh_f, neg_zero]
  have hfun : clKcXiTheta k = fun y ↦ clThetaLadderPhase y + clKcShiftPhase k y :=
    funext (clKcXiTheta_def k)
  rw [hfun, pb_add_left clLz (hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt
    hsh_f.differentiableAt, hth_pb, hsh_pb, add_zero]

/-- `{ξ_θ, H_{KC}} = 0` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`. -/
theorem pb_clKcXiTheta_clKcH (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    pb (clKcXiTheta k) (clKcH k) x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hsh_f := hasFDerivAt_clKcShiftPhase_rPrLSq k hr hsin.ne' hL hpr
  have hH_f := hasFDerivAt_clKcH_rPrLSq k hr.ne' hsin.ne'
  have hth_pb := pb_clThetaLadderPhase_of_r_pr_LSq hsin hpt hH_f
  have hsh_pb := pb_of_r_pr_LSq hsh_f hH_f
  have hfun : clKcXiTheta k = fun y ↦ clThetaLadderPhase y + clKcShiftPhase k y :=
    funext (clKcXiTheta_def k)
  rw [hfun, pb_add_left (clKcH k) (hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt
    hsh_f.differentiableAt, hth_pb, hsh_pb]
  have hL_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hpr_ne : coordPr x ≠ 0 := hpr.ne
  have hr_ne : coordR x ≠ 0 := hr.ne'
  have hH_eq : clKcH k x = coordPr x ^ 2 - k / coordR x + clLSq x / coordR x ^ 2 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def]; ring
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  set D : ℝ := k ^ 2 + 4 * clKcH k x * clLSq x
  have hD_ne : D ≠ 0 := by
    have h1 : D - (2 * clLSq x / coordR x - k) ^ 2 = 4 * clLSq x * coordPr x ^ 2 := by
      dsimp [D]; rw [hH_eq]; field_simp; ring
    nlinarith [sq_nonneg (2 * clLSq x / coordR x - k), mul_pos hL (sq_pos_of_neg hpr)]
  change 2 * Real.sqrt (clLSq x) * (1 / coordR x ^ 2) +
    (((2 * clLSq x / coordR x - k) * (4 * clLSq x * (k / coordR x ^ 2 -
      2 * clLSq x / coordR x ^ 3)) -
      2 * (-2 * clLSq x / coordR x ^ 2) * D) / (2 * (-2 * Real.sqrt (clLSq x) * coordPr x) * D) *
      (2 * coordPr x) -
    ((2 * clLSq x / coordR x - k) * (8 * clLSq x * coordPr x)) /
      (2 * (-2 * Real.sqrt (clLSq x) * coordPr x) * D) *
      (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)) = 0
  field_simp
  dsimp [D]
  rw [hH_eq]
  field_simp
  rw [hsq]
  ring

/-- `{ξ_r, L_z} = 0` on `k ≠ 0`, `r > 0`, `sin θ ≠ 0`, `H_{KC} < 0`, `p_r < 0`. -/
theorem pb_clKcXiR_clLz {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hH : clKcH k x < 0) (hpr : coordPr x < 0) :
    pb (clKcXiR k) clLz x = 0 := by
  rw [pb_skew, pb_clLz_of_r_pr_LSq (hasFDerivAt_clKcXiR_rPrLSq hk hr hsin hH hpr), neg_zero]

/-- `{ξ_θ, ξ_r} = 0` on `k ≠ 0`, `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`, `H_{KC} < 0`. -/
theorem pb_clKcXiTheta_clKcXiR {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hH : clKcH k x < 0) :
    pb (clKcXiTheta k) (clKcXiR k) x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hsh_f := hasFDerivAt_clKcShiftPhase_rPrLSq k hr hsin.ne' hL hpr
  have hxi_f := hasFDerivAt_clKcXiR_rPrLSq hk hr hsin.ne' hH hpr
  have hth_pb := pb_clThetaLadderPhase_of_r_pr_LSq hsin hpt hxi_f
  have hsh_pb := pb_of_r_pr_LSq hsh_f hxi_f
  have hfun : clKcXiTheta k = fun y ↦ clThetaLadderPhase y + clKcShiftPhase k y :=
    funext (clKcXiTheta_def k)
  rw [hfun, pb_add_left (clKcXiR k) (hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt
    hsh_f.differentiableAt, hth_pb, hsh_pb]
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hu_ne : Real.sqrt (-clKcH k x) ≠ 0 := (Real.sqrt_pos.mpr hnegH).ne'
  have hL_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hpr_ne : coordPr x ≠ 0 := hpr.ne
  have hr_ne : coordR x ≠ 0 := hr.ne'
  have hH_eq : clKcH k x = coordPr x ^ 2 - k / coordR x + clLSq x / coordR x ^ 2 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def]; ring
  have hsq_L : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  have hsq_H : Real.sqrt (-clKcH k x) ^ 2 = -clKcH k x := Real.sq_sqrt hnegH.le
  set D : ℝ := k ^ 2 + 4 * clKcH k x * clLSq x
  have hD_ne : D ≠ 0 := by
    have h1 : D - (2 * clLSq x / coordR x - k) ^ 2 = 4 * clLSq x * coordPr x ^ 2 := by
      dsimp [D]; rw [hH_eq]; field_simp; ring
    nlinarith [sq_nonneg (2 * clLSq x / coordR x - k), mul_pos hL (sq_pos_of_neg hpr)]
  set u := Real.sqrt (-clKcH k x)
  set dr₁ := -2 * coordPr x * u / k +
    coordR x * coordPr x / (k * u) * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)
  set dpr₁ := -2 * coordR x * u / k + coordR x * coordPr x / (k * u) * (2 * coordPr x)
  set dL₁ := coordR x * coordPr x / (k * u) * (1 / coordR x ^ 2)
  set num2 := -k - 2 * clKcH k x * coordR x
  set rem2 := -2 * u * coordR x * coordPr x
  set dr₂ := (num2 * (4 * clLSq x * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)) -
    2 * (-2 * (clKcH k x + coordR x * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3))) * D) /
      (2 * rem2 * D)
  set dpr₂ := (num2 * (8 * clLSq x * coordPr x) - 2 * (-4 * coordR x * coordPr x) * D) /
    (2 * rem2 * D)
  set dL₂ := (num2 * (4 * clKcH k x + 4 * clLSq x / coordR x ^ 2) - 2 * (-2 / coordR x) * D) /
    (2 * rem2 * D)
  change 2 * Real.sqrt (clLSq x) * (dL₁ + dL₂) +
    (((2 * clLSq x / coordR x - k) * (4 * clLSq x * (k / coordR x ^ 2 -
      2 * clLSq x / coordR x ^ 3)) -
      2 * (-2 * clLSq x / coordR x ^ 2) * D) / (2 * (-2 * Real.sqrt (clLSq x) * coordPr x) * D) *
      (dpr₁ + dpr₂) -
    ((2 * clLSq x / coordR x - k) * (8 * clLSq x * coordPr x)) /
      (2 * (-2 * Real.sqrt (clLSq x) * coordPr x) * D) * (dr₁ + dr₂)) = 0
  dsimp [dr₁, dpr₁, dL₁, dr₂, dpr₂, dL₂, num2, rem2]
  field_simp
  dsimp [D, u]
  rw [hsq_L, hsq_H, hH_eq]
  field_simp
  ring

/-- `{J_θ, J_r} = 0` away from `r = 0`, `sin θ = 0`, `p_φ = 0`, on `L² > 0`, `H_{KC} < 0`. -/
theorem pb_clKcJTheta_clKcJR (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hpphi : coordPphi x ≠ 0) (hH : clKcH k x < 0) :
    pb clKcJTheta (clKcJR k) x = 0 := by
  have habs_d : DifferentiableAt ℝ (fun y ↦ |coordPphi y|) x :=
    (hasFDerivAt_coordPphi x).differentiableAt.norm (𝕜 := ℝ) hpphi
  have hL_f := hasFDerivAt_sqrt_clLSq_rPrLSq hsin hL
  have hfun : clKcJTheta = fun y ↦ Real.sqrt (clLSq y) - |coordPphi y| := funext clKcJTheta_def
  have hLz_eq : coordPphi = clLz := (funext clLz_def).symm
  by_cases hk : k = 0
  · subst hk
    have hjr : clKcJR 0 = fun y ↦ (-1 : ℝ) * Real.sqrt (clLSq y) := by
      ext y; simp [clKcJR_def]
    have habs_pb : pb (fun y ↦ |coordPphi y|) (fun y ↦ Real.sqrt (clLSq y)) x = 0 := by
      rcases lt_trichotomy (coordPphi x) 0 with hlt | heq | hgt
      · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] fun y ↦ -coordPphi y := by
          filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
            (isOpen_Iio.mem_nhds hlt)] with y hy
          exact abs_of_neg hy
        have hneg : (fun y ↦ -coordPphi y) = fun y ↦ (-1 : ℝ) * coordPphi y := by ext y; ring
        rw [pb_congr_left_nhds hev, hneg, pb_const_mul_left, hLz_eq,
          pb_clLz_of_r_pr_LSq hL_f, mul_zero]
      · exact absurd heq hpphi
      · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] coordPphi := by
          filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
            (isOpen_Ioi.mem_nhds hgt)] with y hy
          exact abs_of_pos hy
        rw [pb_congr_left_nhds hev, hLz_eq]
        exact pb_clLz_of_r_pr_LSq hL_f
    rw [hjr, pb_const_mul_right, hfun,
      pb_sub_left (fun y ↦ Real.sqrt (clLSq y)) hL_f.differentiableAt habs_d,
      pb_self, habs_pb, sub_zero, mul_zero]
  · have hact_f := hasFDerivAt_kcAction_rPrLSq hk hr hsin hH
    have h1 : pb (fun y ↦ Real.sqrt (clLSq y)) (clKcJR k) x = 0 := by
      have hjr_eq : clKcJR k = fun y ↦ k / (2 * Real.sqrt (-clKcH k y)) - Real.sqrt (clLSq y) :=
        funext (clKcJR_def k)
      rw [hjr_eq, pb_sub_right _ hact_f.differentiableAt hL_f.differentiableAt,
        pb_of_r_pr_LSq hL_f hact_f, pb_self]; ring
    have h2 : pb (fun y ↦ |coordPphi y|) (clKcJR k) x = 0 := by
      have h0 := pb_clKcJPhi_clKcJR k hr hsin hL hH
      have hJPhi : clKcJPhi = coordPphi := funext clKcJPhi_def
      rw [hJPhi] at h0
      rcases lt_trichotomy (coordPphi x) 0 with hlt | heq | hgt
      · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] fun y ↦ -coordPphi y := by
          filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
            (isOpen_Iio.mem_nhds hlt)] with y hy
          exact abs_of_neg hy
        have hneg : (fun y ↦ -coordPphi y) = fun y ↦ (-1 : ℝ) * coordPphi y := by ext y; ring
        rw [pb_congr_left_nhds hev, hneg, pb_const_mul_left, h0, mul_zero]
      · exact absurd heq hpphi
      · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] coordPphi := by
          filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
            (isOpen_Ioi.mem_nhds hgt)] with y hy
          exact abs_of_pos hy
        rw [pb_congr_left_nhds hev, h0]
    rw [hfun, pb_sub_left (clKcJR k) hL_f.differentiableAt habs_d, h1, h2, sub_zero]

/-- Delaunay angle coordinates `(ξ_φ, ξ_θ, ξ_r)` for the classical KC system. -/
noncomputable def clKcDelaunayAngles (k : ℝ) : Fin 3 → PhaseSpace → ℝ :=
  ![clKcXiPhi, clKcXiTheta k, clKcXiR k]

/-- Delaunay action coordinates `(p_φ, √L², k / (2 √(-H_{KC})))` for the classical KC system. -/
noncomputable def clKcDelaunayActions (k : ℝ) : Fin 3 → PhaseSpace → ℝ :=
  ![coordPphi, fun y ↦ Real.sqrt (clLSq y), fun y ↦ k / (2 * Real.sqrt (-clKcH k y))]

theorem clKcDelaunayAngles_def (k : ℝ) :
    clKcDelaunayAngles k = ![clKcXiPhi, clKcXiTheta k, clKcXiR k] := (rfl)

theorem clKcDelaunayActions_def (k : ℝ) :
    clKcDelaunayActions k =
      ![coordPphi, fun y ↦ Real.sqrt (clLSq y), fun y ↦ k / (2 * Real.sqrt (-clKcH k y))] :=
  (rfl)

@[simp] theorem clKcDelaunayAngles_zero (k : ℝ) : clKcDelaunayAngles k 0 = clKcXiPhi := (rfl)
@[simp] theorem clKcDelaunayAngles_one (k : ℝ) : clKcDelaunayAngles k 1 = clKcXiTheta k := (rfl)
@[simp] theorem clKcDelaunayAngles_two (k : ℝ) : clKcDelaunayAngles k 2 = clKcXiR k := (rfl)
@[simp] theorem clKcDelaunayActions_zero (k : ℝ) : clKcDelaunayActions k 0 = coordPphi := (rfl)
@[simp] theorem clKcDelaunayActions_one (k : ℝ) :
    clKcDelaunayActions k 1 = fun y ↦ Real.sqrt (clLSq y) := (rfl)
@[simp] theorem clKcDelaunayActions_two (k : ℝ) :
    clKcDelaunayActions k 2 = fun y ↦ k / (2 * Real.sqrt (-clKcH k y)) := (rfl)

/-- Complete 15-bracket Darboux canonicity of the KC Delaunay coordinates on the common open
domain. -/
theorem clKcDelaunay_canonical_pb {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hH : clKcH k x < 0) :
    (∀ i j, pb (clKcDelaunayAngles k i) (clKcDelaunayActions k j) x = if i = j then 1 else 0) ∧
    (∀ i j, pb (clKcDelaunayAngles k i) (clKcDelaunayAngles k j) x = 0) ∧
    (∀ i j, pb (clKcDelaunayActions k i) (clKcDelaunayActions k j) x = 0) := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hdiff : coordPphi x ^ 2 < clLSq x := sub_pos.mp (clLSq_sub_pphi_sq_pos hsin.ne' hpt)
  have hL_f := hasFDerivAt_sqrt_clLSq_rPrLSq hsin.ne' hL
  have hact_f := hasFDerivAt_kcAction_rPrLSq hk hr.ne' hsin.ne' hH
  have hxi_f := hasFDerivAt_clKcXiR_rPrLSq hk hr hsin.ne' hH hpr
  have hJPhi : coordPphi = clKcJPhi := (funext clKcJPhi_def).symm
  have hLz : coordPphi = clLz := (funext clLz_def).symm
  have h00 : pb clKcXiPhi coordPphi x = 1 := by
    rw [hJPhi]; exact pb_clKcXiPhi_clKcJPhi hsin.ne' hpt.ne' hdiff
  have h01 : pb clKcXiPhi (fun y ↦ Real.sqrt (clLSq y)) x = 0 :=
    pb_clKcXiPhi_of_r_pr_LSq hsin.ne' hpt hL_f
  have h02 : pb clKcXiPhi (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x = 0 :=
    pb_clKcXiPhi_of_r_pr_LSq hsin.ne' hpt hact_f
  have h10 : pb (clKcXiTheta k) coordPphi x = 0 := by
    rw [hLz]; exact pb_clKcXiTheta_clLz k hr hsin hpr hpt
  have h11 : pb (clKcXiTheta k) (fun y ↦ Real.sqrt (clLSq y)) x = 1 := by
    have hsh_f := hasFDerivAt_clKcShiftPhase_rPrLSq k hr hsin.ne' hL hpr
    have hfun : clKcXiTheta k = fun y ↦ clThetaLadderPhase y + clKcShiftPhase k y :=
      funext (clKcXiTheta_def k)
    rw [hfun, pb_add_left _ (hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt
      hsh_f.differentiableAt, pb_clThetaLadderPhase_of_r_pr_LSq hsin hpt hL_f,
      pb_of_r_pr_LSq hsh_f hL_f]
    have hL_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    field_simp; ring
  have h12 : pb (clKcXiTheta k) (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x = 0 := by
    have hsh_f := hasFDerivAt_clKcShiftPhase_rPrLSq k hr hsin.ne' hL hpr
    have hH_f := hasFDerivAt_clKcH_rPrLSq k hr.ne' hsin.ne'
    have hfun : clKcXiTheta k = fun y ↦ clThetaLadderPhase y + clKcShiftPhase k y :=
      funext (clKcXiTheta_def k)
    have h_eq : pb (clKcXiTheta k) (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x =
        (1 / clKcFreq k (clKcH k x)) * pb (clKcXiTheta k) (clKcH k) x := by
      rw [hfun, pb_add_left _ (hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt
        hsh_f.differentiableAt, pb_clThetaLadderPhase_of_r_pr_LSq hsin hpt hact_f,
        pb_of_r_pr_LSq hsh_f hact_f,
        pb_add_left (clKcH k) (hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt
          hsh_f.differentiableAt, pb_clThetaLadderPhase_of_r_pr_LSq hsin hpt hH_f,
        pb_of_r_pr_LSq hsh_f hH_f]
      ring
    rw [h_eq, pb_clKcXiTheta_clKcH k hr hsin hpr hpt, mul_zero]
  have h20 : pb (clKcXiR k) coordPphi x = 0 := by
    rw [hLz]; exact pb_clKcXiR_clLz hk hr hsin.ne' hH hpr
  have h21 : pb (clKcXiR k) (fun y ↦ Real.sqrt (clLSq y)) x = 0 := by
    rw [pb_of_r_pr_LSq hxi_f hL_f]; ring
  have h22 : pb (clKcXiR k) (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x = 1 := by
    have hjr : clKcJR k = fun y ↦ k / (2 * Real.sqrt (-clKcH k y)) - Real.sqrt (clLSq y) :=
      funext (clKcJR_def k)
    have h1 := pb_clKcXiR_clKcJR hk hr hsin.ne' hL hH hpr
    rw [hjr, pb_sub_right (clKcXiR k) hact_f.differentiableAt hL_f.differentiableAt, h21,
      sub_zero] at h1
    exact h1
  have hq01 : pb clKcXiPhi (clKcXiTheta k) x = 0 := pb_clKcXiPhi_clKcXiTheta k hr hsin hpr hpt
  have hq02 : pb clKcXiPhi (clKcXiR k) x = 0 := pb_clKcXiPhi_clKcXiR hk hr hsin.ne' hpt hH hpr
  have hq12 : pb (clKcXiTheta k) (clKcXiR k) x = 0 :=
    pb_clKcXiTheta_clKcXiR hk hr hsin hpr hpt hH
  have hp01 : pb coordPphi (fun y ↦ Real.sqrt (clLSq y)) x = 0 := by
    rw [hLz]; exact pb_clLz_of_r_pr_LSq hL_f
  have hp02 : pb coordPphi (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x = 0 := by
    rw [hLz]; exact pb_clLz_of_r_pr_LSq hact_f
  have hp12 : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x =
    0 := by
    rw [pb_of_r_pr_LSq hL_f hact_f]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hq01, hq02, hq12, pb_skew]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hp01, hp02, hp12, pb_skew]

/-- Linear independence of the six KC Delaunay differentials at `x`. -/
theorem clKcDelaunay_linearIndependent_fderiv {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hH : clKcH k x < 0) :
    LinearIndependent ℝ
      (Sum.elim (fun i ↦ fderiv ℝ (clKcDelaunayAngles k i) x)
        (fun j ↦ fderiv ℝ (clKcDelaunayActions k j) x)) := by
  have ⟨hQP, hQQ, hPP⟩ := clKcDelaunay_canonical_pb hk hr hsin hpr hpt hH
  exact linearIndependent_fderiv_of_canonical_pb hQP hQQ hPP

/-- Shifted Goldstein/Hakobyan angle coordinates `(ξ_φ + ξ_θ + ξ_r, ξ_θ + ξ_r, ξ_r)` for KC. -/
noncomputable def clKcShiftedAngles (k : ℝ) : Fin 3 → PhaseSpace → ℝ :=
  ![fun y ↦ clKcXiPhi y + clKcXiTheta k y + clKcXiR k y,
    fun y ↦ clKcXiTheta k y + clKcXiR k y, clKcXiR k]

/-- Shifted Goldstein/Hakobyan action coordinates `(J_φ, J_θ, J_r)` for KC. -/
noncomputable def clKcShiftedActions (k : ℝ) : Fin 3 → PhaseSpace → ℝ :=
  ![clKcJPhi, clKcJTheta, clKcJR k]

theorem clKcShiftedAngles_def (k : ℝ) :
    clKcShiftedAngles k = ![fun y ↦ clKcXiPhi y + clKcXiTheta k y + clKcXiR k y,
      fun y ↦ clKcXiTheta k y + clKcXiR k y, clKcXiR k] := (rfl)

theorem clKcShiftedActions_def (k : ℝ) :
    clKcShiftedActions k = ![clKcJPhi, clKcJTheta, clKcJR k] := (rfl)

/-- Complete 15-bracket Darboux canonicity of the shifted KC chart on `p_φ > 0`. -/
theorem clKcShifted_canonical_pb {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hpphi : 0 < coordPphi x)
    (hH : clKcH k x < 0) :
    (∀ i j, pb (clKcShiftedAngles k i) (clKcShiftedActions k j) x = if i = j then 1 else 0) ∧
    (∀ i j, pb (clKcShiftedAngles k i) (clKcShiftedAngles k j) x = 0) ∧
    (∀ i j, pb (clKcShiftedActions k i) (clKcShiftedActions k j) x = 0) := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have ⟨hQP, hQQ, hPP⟩ := clKcDelaunay_canonical_pb hk hr hsin hpr hpt hH
  have hP'₁ : clKcJTheta =ᶠ[nhds x] fun y ↦ Real.sqrt (clLSq y) - 1 * coordPphi y := by
    filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds hpphi)] with y hy
    rw [clKcJTheta_def, abs_of_pos hy, one_mul]
  have hsh := canonical_pb_unimodular_shift (α := 1)
    (hasFDerivAt_clKcXiPhi hsin.ne' hpt).differentiableAt
    (differentiableAt_clKcXiTheta k hr hsin hpr hpt)
    (differentiableAt_clKcXiR k hr hsin.ne' hH hpr)
    (hasFDerivAt_coordPphi x).differentiableAt
    (hasFDerivAt_sqrt_clLSq_rPrLSq hsin.ne' hL).differentiableAt
    (hasFDerivAt_kcAction_rPrLSq hk hr.ne' hsin.ne' hH).differentiableAt
    hP'₁
    (by simpa using hQP 0 0) (by simpa using hQP 0 1) (by simpa using hQP 0 2)
    (by simpa using hQP 1 0) (by simpa using hQP 1 1) (by simpa using hQP 1 2)
    (by simpa using hQP 2 0) (by simpa using hQP 2 1) (by simpa using hQP 2 2)
    (by simpa using hQQ 0 1) (by simpa using hQQ 0 2) (by simpa using hQQ 1 2)
    (by simpa using hPP 0 1) (by simpa using hPP 0 2) (by simpa using hPP 1 2)
  have hQ_eq : clKcShiftedAngles k =
      ![fun y ↦ clKcXiPhi y + 1 * (clKcXiTheta k y + clKcXiR k y),
        fun y ↦ clKcXiTheta k y + clKcXiR k y, clKcXiR k] := by
    ext i y
    fin_cases i
    · simp [clKcShiftedAngles_def]; ring
    · simp [clKcShiftedAngles_def]
    · simp [clKcShiftedAngles_def]
  have hP_eq : clKcShiftedActions k =
      ![coordPphi, clKcJTheta, fun y ↦ k / (2 * Real.sqrt (-clKcH k y)) - Real.sqrt (clLSq y)] := by
    ext i y; fin_cases i <;> simp [clKcShiftedActions_def, clKcJPhi_def, clKcJR_def]
  rwa [hQ_eq, hP_eq]

/-- Linear independence of the six shifted KC differentials at `x`. -/
theorem clKcShifted_linearIndependent_fderiv {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hpphi : 0 < coordPphi x)
    (hH : clKcH k x < 0) :
    LinearIndependent ℝ
      (Sum.elim (fun i ↦ fderiv ℝ (clKcShiftedAngles k i) x)
        (fun j ↦ fderiv ℝ (clKcShiftedActions k j) x)) := by
  have ⟨hQP, hQQ, hPP⟩ := clKcShifted_canonical_pb hk hr hsin hpr hpt hpphi hH
  exact linearIndependent_fderiv_of_canonical_pb hQP hQQ hPP

/-! ### Part 2: Section 6.1 and Table 1 Discrepancy Counterexamples -/

/-- Discrepancy witness for Table 1 (`\label{tabla}`, line 1138 col 2 of `KC_HO_17may23.tex`):
the printed expression `i p_θ + ℓ cos θ` omits the factor `sin θ` in `i sin θ p_θ + ℓ cos θ`. -/
theorem not_table1_thetaLadder_eq_line1138 :
    ∃ l : ℝ, ∃ x : PhaseSpace, 0 < l ∧ 0 < coordR x ∧ 0 < coordTheta x ∧
      coordTheta x < Real.pi ∧ 0 < coordPtheta x ∧ 0 < coordPphi x ∧ clLSq x = l ^ 2 ∧
      clThetaLadderParam 1 l x ≠
        Complex.I * (coordPtheta x : ℂ) + ((l * Real.cos (coordTheta x) : ℝ) : ℂ) := by
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 4) 0, phaseVec (-1) 1 1)
  refine ⟨Real.sqrt 3, x, Real.sqrt_pos.mpr (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x]
  · simp only [x, coordTheta_apply, phaseVec_apply_one]; linarith [Real.pi_pos]
  · simp only [x, coordTheta_apply, phaseVec_apply_one]; linarith [Real.pi_pos]
  · simp [x]
  · simp [x]
  · have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [x, clLSq_def, coordPtheta_apply, coordPphi_apply, coordTheta_apply,
      phaseVec_apply_one, phaseVec_apply_two, hsin]
    field_simp; rw [h2, h3]; norm_num
  · intro heq
    have him := congrArg Complex.im heq
    simp only [x, clThetaLadderParam_im, coordTheta_apply, coordPtheta_apply, phaseVec_apply_one,
      Real.sin_pi_div_four, one_mul, mul_one, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- Discrepancy witness for Table 1 (`\label{tabla}`, line 1143 col 2 of `KC_HO_17may23.tex`):
the printed phase factor `arccos(ℓ / cos θ) √(ℓ² - m²)` inverts `cos θ` and multiplies outside
`arccos` instead of `arccos(ℓ cos θ / √(ℓ² - m²))`. Evaluated at an interior point where
`|√L² / cos θ| < 1`, so both `Real.arccos` arguments lie strictly inside `(-1, 1)`. -/
theorem not_table1_thetaLadder_phase_eq_line1143 :
    ∃ x : PhaseSpace, 0 < coordR x ∧ 0 < coordTheta x ∧ coordTheta x < Real.pi ∧
      Real.cos (coordTheta x) ≠ 0 ∧ 0 < coordPtheta x ∧ 0 < coordPphi x ∧
      |Real.sqrt (clLSq x) / Real.cos (coordTheta x)| < 1 ∧
      clThetaLadderPhase x ≠
        Real.arccos (Real.sqrt (clLSq x) / Real.cos (coordTheta x)) *
          Real.sqrt (clLSq x - coordPphi x ^ 2) := by
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 4) 0, phaseVec (-1) (1 / 8) (1 / 8))
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hth : coordTheta x = Real.pi / 4 := by simp [x]
  have hL : clLSq x = 3 / 64 := by
    simp only [x, clLSq_def, coordTheta_apply, coordPtheta_apply, coordPphi_apply,
      phaseVec_apply_one, phaseVec_apply_two, hsin]
    field_simp; rw [h2]; norm_num
  have hsub : clLSq x - coordPphi x ^ 2 = 2 / 64 := by
    rw [hL]; simp only [x, coordPphi_apply, phaseVec_apply_two]; norm_num
  have hsqrtL : Real.sqrt (clLSq x) = Real.sqrt 3 / 8 := by
    rw [hL, Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrtSub : Real.sqrt (clLSq x - coordPphi x ^ 2) = Real.sqrt 2 / 8 := by
    rw [hsub, Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have harg2_eq : Real.sqrt (clLSq x) / Real.cos (coordTheta x) =
      Real.sqrt 3 / (4 * Real.sqrt 2) := by
    rw [hsqrtL, hth, hcos]; field_simp; ring
  have harg2_pos : 0 < Real.sqrt (clLSq x) / Real.cos (coordTheta x) := by
    rw [harg2_eq]; positivity
  have harg2_lt1 : Real.sqrt (clLSq x) / Real.cos (coordTheta x) < 1 := by
    rw [harg2_eq, div_lt_one (by positivity)]
    nlinarith [hrt2_pos, hrt3_pos]
  refine ⟨x, by simp [x], ?_, ?_, ?_, by simp [x], by simp [x], ?_, ?_⟩
  · rw [hth]; linarith [Real.pi_pos]
  · rw [hth]; linarith [Real.pi_pos]
  · rw [hth, hcos]; positivity
  · rw [abs_of_pos harg2_pos]; exact harg2_lt1
  · rw [clThetaLadderPhase_def, hsqrtL, hsqrtSub, hth, hcos]
    have harg1 : (Real.sqrt 3 / 8) * (Real.sqrt 2 / 2) / (Real.sqrt 2 / 8) = Real.sqrt 3 / 2 := by
      have hne : Real.sqrt 2 ≠ 0 := hrt2_pos.ne'
      field_simp
    have hpi6 : Real.arccos (Real.sqrt 3 / 2) = Real.pi / 6 := by
      rw [← Real.cos_pi_div_six, Real.arccos_cos (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
    rw [harg1, hpi6]
    have harg2_raw : (Real.sqrt 3 / 8) / (Real.sqrt 2 / 2) = Real.sqrt 3 / (4 * Real.sqrt 2) := by
      field_simp; ring
    rw [harg2_raw]
    have harc_lt : Real.arccos (Real.sqrt 3 / (4 * Real.sqrt 2)) < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (by positivity)
        (by rw [← harg2_eq]; exact harg2_lt1.le)
    have hmul_lt : Real.arccos (Real.sqrt 3 / (4 * Real.sqrt 2)) * (Real.sqrt 2 / 8) <
        Real.pi / 6 := by
      have h1 : Real.arccos (Real.sqrt 3 / (4 * Real.sqrt 2)) * (Real.sqrt 2 / 8) <
          (Real.pi / 2) * (Real.sqrt 2 / 8) :=
        mul_lt_mul_of_pos_right harc_lt (by positivity)
      have hrt2_lt : Real.sqrt 2 < 8 / 3 := by nlinarith [hrt2_pos]
      have h2' : (Real.pi / 2) * (Real.sqrt 2 / 8) < Real.pi / 6 := by
        nlinarith [Real.pi_pos]
      exact lt_trans h1 h2'
    exact ne_of_gt hmul_lt

/-- Discrepancy witness for Section 6.1 (line 1200) and Section 6.2 (line 1294): using `+` instead
of `-` in `φ + arccos(+(L_z / √(L² - L_z²)) cot θ)` produces `2 φ + π - ξ_φ`, which fails to
Poisson-commute with `L²`. -/
theorem not_clXiPhi_line1200_commutes_clLSq :
    ∃ x : PhaseSpace, 0 < coordR x ∧ 0 < Real.sin (coordTheta x) ∧ coordPr x < 0 ∧
      0 < coordPtheta x ∧ 0 < coordPphi x ∧
      pb (fun y ↦ coordPhi y +
        Real.arccos (coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
          Real.sqrt (clLSq y - coordPphi y ^ 2))) clLSq x ≠ 0 := by
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 4) 0, phaseVec (-1) 1 1)
  have hr : 0 < coordR x := by simp [x]
  have hsin : 0 < Real.sin (coordTheta x) := by
    simp only [x, coordTheta_apply, phaseVec_apply_one, Real.sin_pi_div_four]; positivity
  have hpr : coordPr x < 0 := by simp [x]
  have hpt : 0 < coordPtheta x := by simp [x]
  have hpphi : 0 < coordPphi x := by simp [x]
  refine ⟨x, hr, hsin, hpr, hpt, hpphi, ?_⟩
  have hfun : (fun y ↦ coordPhi y +
      Real.arccos (coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
        Real.sqrt (clLSq y - coordPphi y ^ 2))) =
      fun y ↦ (2 * coordPhi y + Real.pi) - clKcXiPhi y := by
    ext y
    rw [clKcXiPhi_def]
    have hneg : -coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
        Real.sqrt (clLSq y - coordPphi y ^ 2) =
        -(coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
          Real.sqrt (clLSq y - coordPphi y ^ 2)) := by ring
    rw [hneg, Real.arccos_neg]
    ring
  have hphi_d := (hasFDerivAt_coordPhi x).differentiableAt
  have hxi_d := (hasFDerivAt_clKcXiPhi hsin.ne' hpt).differentiableAt
  have hpb_phi : pb coordPhi clLSq x = 2 * coordPphi x / Real.sin (coordTheta x) ^ 2 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_coordPhi x) (hasFDerivAt_clLSq hsin.ne')]; ring
  rw [hfun, pb_sub_left clLSq ((hphi_d.const_mul 2).add_const Real.pi) hxi_d,
    pb_add_left clLSq (hphi_d.const_mul 2) (differentiableAt_const Real.pi),
    pb_const_mul_left, pb_const_left, pb_clKcXiPhi_clLSq hsin.ne' hpt, hpb_phi]
  have h1 : 0 < 2 * coordPphi x / Real.sin (coordTheta x) ^ 2 :=
    div_pos (mul_pos two_pos hpphi) (sq_pos_of_pos hsin)
  linarith

/-- Discrepancy witness for Section 6.1 (lines 1220–1230 and `\label{aakc}` line 1266): pairing
`(J_φ, J_θ, J_r)` with unshifted `(ξ_φ, ξ_θ, ξ_r)` yields `{ξ_φ, J_θ} = -1` and
`{ξ_θ, J_r} = -1`. -/
theorem not_clKc_shifted_cross_pb_zero :
    ∃ x : PhaseSpace, 0 < coordR x ∧ 0 < Real.sin (coordTheta x) ∧ coordPr x < 0 ∧
      0 < coordPtheta x ∧ 0 < coordPphi x ∧ clKcH 10 x < 0 ∧
      pb clKcXiPhi clKcJTheta x = -1 ∧ pb (clKcXiTheta 10) (clKcJR 10) x = -1 := by
  obtain ⟨x, hr, hsin, hpr, hpt, hpphi, hL, hH⟩ := clKc_witness
  refine ⟨x, hr, hsin, hpr, hpt, hpphi, hH, ?_, ?_⟩
  · have hP'₁ : clKcJTheta =ᶠ[nhds x] fun y ↦ Real.sqrt (clLSq y) - coordPphi y := by
      filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
        (isOpen_Ioi.mem_nhds hpphi)] with y hy
      rw [clKcJTheta_def, abs_of_pos hy]
    have hL_f := hasFDerivAt_sqrt_clLSq_rPrLSq hsin.ne' hL
    have hdiff : coordPphi x ^ 2 < clLSq x := sub_pos.mp (clLSq_sub_pphi_sq_pos hsin.ne' hpt)
    have hJPhi : coordPphi = clKcJPhi := (funext clKcJPhi_def).symm
    rw [pb_congr_right_nhds hP'₁,
      pb_sub_right clKcXiPhi hL_f.differentiableAt (hasFDerivAt_coordPphi x).differentiableAt,
      pb_clKcXiPhi_of_r_pr_LSq hsin.ne' hpt hL_f, hJPhi,
      pb_clKcXiPhi_clKcJPhi hsin.ne' hpt.ne' hdiff]
    ring
  · obtain ⟨hQP, _, _⟩ :=
      clKcDelaunay_canonical_pb (by norm_num : (10 : ℝ) ≠ 0) hr hsin hpr hpt hH
    have hL_f := hasFDerivAt_sqrt_clLSq_rPrLSq hsin.ne' hL
    have hact_f := hasFDerivAt_kcAction_rPrLSq (by norm_num : (10 : ℝ) ≠ 0) hr.ne' hsin.ne' hH
    have hjr : clKcJR 10 =
        fun y ↦ 10 / (2 * Real.sqrt (-clKcH 10 y)) - Real.sqrt (clLSq y) :=
      funext (clKcJR_def 10)
    have h12 : pb (clKcXiTheta 10) (fun y ↦ 10 / (2 * Real.sqrt (-clKcH 10 y))) x = 0 := by
      simpa using hQP 1 2
    have h11 : pb (clKcXiTheta 10) (fun y ↦ Real.sqrt (clLSq y)) x = 1 := by
      simpa using hQP 1 1
    rw [hjr, pb_sub_right (clKcXiTheta 10) hact_f.differentiableAt hL_f.differentiableAt, h12, h11]
    ring

end

end Papers.arxiv_2305_10147
