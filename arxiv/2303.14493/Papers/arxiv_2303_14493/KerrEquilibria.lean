module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I V Barashenkov, Frank Smuts, Alexander
   Chernyavsky, "Integrability and trajectory confinement in $\mathcal{PT}$-symmetric waveguide
   arrays", arXiv:2303.14493 (v1), https://arxiv.org/abs/2303.14493, DOI:
   https://doi.org/10.1088/1751-8121/acc3ce. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14493.KerrPotential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equilibria, Linearizations, and Barrier Threshold for the Kerr Dimer

Bloch-sphere fixed-point classification `\eqref{J1}`–`\eqref{J2}`, tangent-plane linearizations
(latitudinal foci, equatorial centre, and hyperbolic saddle), Newton's law relation
`Y + γ (X² + Y²) = -(1 / 2) U_ξ'(θ)`, polar correspondence for `θ^{(1)}(ξ)` and `θ^{(2)}(ξ)`,
and the inverse barrier threshold `ξ_d(R)` under standard Lean axioms.

## Main declarations

- `kerrPolar_Z_rhs_eq_neg_half_deriv`: Newton's law `Y + γ (X² + Y²) = -(1 / 2) U_ξ'(θ)`.
- `kerrSpinVF_equilibria_iff`, `kerrSpinVF_largeR_equilibria`, `kerrSpinVF_midR_equilibria`,
  `kerrSpinVF_smallR_equilibria`, `kerrSpinVF_critR_equilibria`: Bloch-sphere equilibria.
- `kerrSpinLinearCLM`, `hasFDerivAt_kerrSpinVF`, `fderiv_kerrSpinVF_latitudinal`,
  `fderiv_kerrSpinVF_equatorial`, `fderiv_kerrSpinVF_equatorial_neg_centre`,
  `fderiv_kerrSpinVF_equatorial_pos_saddle`, `fderiv_kerrSpinVF_equatorial_pos_centre`:
  tangent-plane linearizations and focus/saddle/centre regimes.
- `kerrPolarToSpin_kerrMaxTheta`, `kerrPolarToSpin_kerrMinTheta_neg`,
  `kerrPolarToSpin_kerrMinTheta_pos`, `exists_xi_kerrMinTheta_neg`,
  `exists_xi_kerrMinTheta_pos`: polar correspondence for equilibria.
- `kerrXiD`, `kerrCritXi_lt_kerrXiD`, `kerrMaxPotential_kerrXiD`,
  `sqrt_kerrMaxPotential_kerrXiD`, `eq_kerrXiD_of_kerrMaxPotential_eq`,
  `kerrPolarToSpin_eq_saddle_iff`, `strictAntiOn_kerrXiD`,
  `tendsto_kerrXiD_nhdsWithin_inv`, `tendsto_kerrXiD_nhdsWithin_inv_sqrt`: inverse barrier
  threshold `ξ_d(R)`.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

- Section 3.4 (L797–1013): latitudinal equilibria `\eqref{J1}` (L872–881), inverse barrier
  `ξ_d(R)` (L897–903), equatorial saddle-centre equilibria `\eqref{J2}` (L930–945), and collision
  at `R = (1 + γ²)^{-1/2}` (L975–980).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Newton's Law Polar Identity and Bloch-Sphere Fixed Points `\eqref{J1}`–`\eqref{J2}` -/

private lemma sin_add_two_kerrBeta_eq (γ θ : ℝ) :
    Real.sin (θ + 2 * kerrBeta γ) =
      ((1 - γ ^ 2) * Real.sin θ + 2 * γ * Real.cos θ) / (1 + γ ^ 2) := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [show θ + 2 * kerrBeta γ = θ + (kerrBeta γ + kerrBeta γ) by ring,
    Real.sin_add, Real.sin_add, Real.cos_add, cos_kerrBeta, sin_kerrBeta]
  field_simp [hpos.ne', hsq]
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Newton's law relation `Y + γ (X² + Y²) = -(1 / 2) U_ξ'(θ)` for `ξ = kerrConservedXi γ η θ`. -/
theorem kerrPolar_Z_rhs_eq_neg_half_deriv (γ η θ : ℝ) :
    let ξ := kerrConservedXi γ η θ
    (kerrPolarToSpin γ η θ).2 +
      γ * ((kerrPolarToSpin γ η θ).1 ^ 2 + (kerrPolarToSpin γ η θ).2 ^ 2) =
      -(1 / 2) * deriv (kerrPotential γ ξ) θ := by
  intro ξ
  have hpos : 1 + γ ^ 2 ≠ 0 := by positivity
  rw [deriv_kerrPotential, show kerrEta γ ξ θ = η from kerrEta_kerrConservedXi γ η θ]
  simp only [kerrPolarToSpin_apply]
  rw [sin_add_two_kerrBeta_eq]
  have hcs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith only [Real.cos_sq_add_sin_sq θ]
  field_simp [hpos]
  ring_nf
  rw [hcs]
  ring

private lemma kerrSpinVF_zero (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    kerrSpinVF γ R S 0 = -S 1 * S 2 - γ * S 0 * S 2 := by rw [kerrSpinVF_apply]; rfl

private lemma kerrSpinVF_one (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    kerrSpinVF γ R S 1 = -S 2 + S 0 * S 2 - γ * S 1 * S 2 := by rw [kerrSpinVF_apply]; rfl

private lemma kerrSpinVF_two (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    kerrSpinVF γ R S 2 = S 1 + γ * (R ^ 2 - S 2 ^ 2) := by rw [kerrSpinVF_apply]; rfl

private lemma vec3_eq_iff (S : EuclideanSpace ℝ (Fin 3)) (a b c : ℝ) :
    S = !₂[a, b, c] ↔ S 0 = a ∧ S 1 = b ∧ S 2 = c :=
  ⟨by rintro rfl; exact ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma norm_vec3_eq_iff {a b c R : ℝ} (hR : 0 ≤ R) :
    ‖!₂[a, b, c]‖ = R ↔ a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hR, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl

private lemma inner_vec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, Fin.isValue]
  ring

/-- Characterization of equilibria of `kerrSpinVF γ R` on the sphere `‖S‖ = R`. -/
theorem kerrSpinVF_equilibria_iff {γ R : ℝ} (_hγ : 0 < γ) (_hR : 0 < R)
    {S : EuclideanSpace ℝ (Fin 3)} (hS : ‖S‖ = R) :
    kerrSpinVF γ R S = 0 ↔
      ((S 2 ≠ 0 ∧ S 0 = 1 / (1 + γ ^ 2) ∧ S 1 = -γ / (1 + γ ^ 2) ∧
          S 2 ^ 2 = R ^ 2 - 1 / (1 + γ ^ 2)) ∨
        (S 2 = 0 ∧ S 1 = -γ * R ^ 2 ∧ S 0 ^ 2 = R ^ 2 * (1 - γ ^ 2 * R ^ 2))) := by
  have hpos : 1 + γ ^ 2 ≠ 0 := by positivity
  have hS_sq : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 = R ^ 2 := by
    have h := congrArg (· ^ 2) hS
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
  constructor
  · intro hvf
    have hc0 : -S 1 * S 2 - γ * S 0 * S 2 = 0 := by
      simpa [kerrSpinVF_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hvf
    have hc1 : -S 2 + S 0 * S 2 - γ * S 1 * S 2 = 0 := by
      simpa [kerrSpinVF_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hvf
    have hc2 : S 1 + γ * (R ^ 2 - S 2 ^ 2) = 0 := by
      simpa [kerrSpinVF_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hvf
    by_cases h2 : S 2 = 0
    · right
      have h1 : S 1 = -γ * R ^ 2 := by rw [h2] at hc2; linarith only [hc2]
      exact ⟨h2, h1, by rw [h2, h1] at hS_sq; linarith only [hS_sq]⟩
    · left
      have hlin0 : -S 1 - γ * S 0 = 0 :=
        (mul_eq_zero.mp (by linarith only [hc0] : (-S 1 - γ * S 0) * S 2 = 0)).resolve_right h2
      have hlin1 : -1 + S 0 - γ * S 1 = 0 :=
        (mul_eq_zero.mp (by linarith only [hc1] : (-1 + S 0 - γ * S 1) * S 2 = 0)).resolve_right h2
      have h0 : S 0 = 1 / (1 + γ ^ 2) :=
        eq_div_of_mul_eq hpos (by linear_combination -γ * hlin0 + hlin1 : S 0 * (1 + γ ^ 2) = 1)
      have h1 : S 1 = -γ / (1 + γ ^ 2) := by
        rw [h0] at hlin0; field_simp [hpos] at hlin0 ⊢; linarith only [hlin0]
      have h2sq : S 2 ^ 2 = R ^ 2 - 1 / (1 + γ ^ 2) := by
        rw [h0, h1] at hS_sq; field_simp [hpos] at hS_sq ⊢; linarith only [hS_sq]
      exact ⟨h2, h0, h1, h2sq⟩
  · rintro (⟨_, h0, h1, h2sq⟩ | ⟨h2, h1, _⟩)
    · ext i; fin_cases i
      · change kerrSpinVF γ R S 0 = 0; rw [kerrSpinVF_zero, h0, h1]; field_simp [hpos]; ring
      · change kerrSpinVF γ R S 1 = 0; rw [kerrSpinVF_one, h0, h1]; field_simp [hpos]; ring
      · change kerrSpinVF γ R S 2 = 0; rw [kerrSpinVF_two, h1, h2sq]; field_simp [hpos]; ring
    · ext i; fin_cases i
      · change kerrSpinVF γ R S 0 = 0; rw [kerrSpinVF_zero, h2]; ring
      · change kerrSpinVF γ R S 1 = 0; rw [kerrSpinVF_one, h2]; ring
      · change kerrSpinVF γ R S 2 = 0; rw [kerrSpinVF_two, h2, h1]; ring

private lemma mem_equilibria_latitudinal {γ R s : ℝ} (hγ : 0 < γ) (hR : 0 < R)
    (hs : s = 1 ∨ s = -1) (hdiff : 0 < R ^ 2 - 1 / (1 + γ ^ 2)) :
    let S : EuclideanSpace ℝ (Fin 3) :=
      !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), s * Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))]
    ‖S‖ = R ∧ kerrSpinVF γ R S = 0 := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm : ‖(!₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2),
      s * Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))] : EuclideanSpace ℝ (Fin 3))‖ = R := by
    rw [norm_vec3_eq_iff hR.le, mul_pow, hs_sq, one_mul, Real.sq_sqrt hdiff.le]
    field_simp [hpos.ne']; ring
  refine ⟨hnorm, (kerrSpinVF_equilibria_iff hγ hR hnorm).mpr (Or.inl ⟨?_, rfl, rfl, ?_⟩)⟩
  · exact mul_ne_zero hs_ne (Real.sqrt_pos.mpr hdiff).ne'
  · change (s * Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))) ^ 2 = _
    rw [mul_pow, hs_sq, one_mul, Real.sq_sqrt hdiff.le]

private lemma mem_equilibria_equatorial {γ R s : ℝ} (hγ : 0 < γ) (hR : 0 < R)
    (hs : s = 1 ∨ s = -1) (hγR : 0 ≤ 1 - γ ^ 2 * R ^ 2) :
    let S : EuclideanSpace ℝ (Fin 3) :=
      !₂[s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    ‖S‖ = R ∧ kerrSpinVF γ R S = 0 := by
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : (s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) ^ 2 = R ^ 2 * (1 - γ ^ 2 * R ^ 2) := by
    rw [mul_pow, mul_pow, hs_sq, one_mul, Real.sq_sqrt hγR]
  have hnorm : ‖(!₂[s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] :
      EuclideanSpace ℝ (Fin 3))‖ = R := by
    rw [norm_vec3_eq_iff hR.le, hsq]; ring
  exact ⟨hnorm, (kerrSpinVF_equilibria_iff hγ hR hnorm).mpr (Or.inr ⟨rfl, rfl, hsq⟩)⟩

/-- For `R > γ⁻¹` (`γ > 0`), the unique equilibria on `‖S‖ = R` are the two latitudinal points
`\eqref{J1}`. -/
theorem kerrSpinVF_largeR_equilibria {γ R : ℝ} (hγ : 0 < γ) (hR : γ⁻¹ < R)
    (S : EuclideanSpace ℝ (Fin 3)) :
    (‖S‖ = R ∧ kerrSpinVF γ R S = 0) ↔
      S = !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))] ∨
      S = !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), -Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))] := by
  have hR_pos : 0 < R := (inv_pos.mpr hγ).trans hR
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hγR : 1 < γ * R := by rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ hγ).mp hR
  have hdiff_pos : 0 < R ^ 2 - 1 / (1 + γ ^ 2) := by
    have h1 : 1 / (1 + γ ^ 2) < γ⁻¹ ^ 2 := by
      rw [inv_pow, one_div, inv_lt_inv₀ hpos (sq_pos_of_pos hγ)]; linarith only
    nlinarith only [h1, hR, inv_pos.mpr hγ]
  constructor
  · rintro ⟨hS, hvf⟩
    rcases (kerrSpinVF_equilibria_iff hγ hR_pos hS).mp hvf with ⟨_, h0, h1, h2sq⟩ | ⟨_, _, h0sq⟩
    · rw [← Real.sq_sqrt hdiff_pos.le] at h2sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2sq with h2 | h2
      · exact Or.inl ((vec3_eq_iff S _ _ _).mpr ⟨h0, h1, h2⟩)
      · exact Or.inr ((vec3_eq_iff S _ _ _).mpr ⟨h0, h1, h2⟩)
    · exfalso
      have hgt1 : 1 < γ ^ 2 * R ^ 2 := by nlinarith only [hγR]
      have hneg : R ^ 2 * (1 - γ ^ 2 * R ^ 2) < 0 := by nlinarith only [hgt1, sq_pos_of_pos hR_pos]
      nlinarith only [h0sq, hneg, sq_nonneg (S 0)]
  · rintro (rfl | rfl)
    · simpa using mem_equilibria_latitudinal hγ hR_pos (Or.inl rfl) hdiff_pos
    · simpa using mem_equilibria_latitudinal hγ hR_pos (Or.inr rfl) hdiff_pos

/-- For `1 / √(1 + γ²) < R < γ⁻¹` (`γ > 0`), the equilibria on `‖S‖ = R` are precisely the two
latitudinal points `\eqref{J1}` and the two equatorial points `\eqref{J2}`. -/
theorem kerrSpinVF_midR_equilibria {γ R : ℝ} (hγ : 0 < γ)
    (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹)
    (S : EuclideanSpace ℝ (Fin 3)) :
    (‖S‖ = R ∧ kerrSpinVF γ R S = 0) ↔
      S = !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))] ∨
      S = !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), -Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))] ∨
      S = !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] ∨
      S = !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr hpos)).trans hR_lo
  have hdiff_pos : 0 < R ^ 2 - 1 / (1 + γ ^ 2) := by
    have hsq : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    nlinarith only [hR_lo, hsq, div_pos one_pos (Real.sqrt_pos.mpr hpos)]
  have heq_pos : 0 < 1 - γ ^ 2 * R ^ 2 := by
    have hlt : γ * R < 1 := by
      simpa [mul_inv_cancel₀ hγ.ne'] using mul_lt_mul_of_pos_left hR_hi hγ
    nlinarith only [hlt, mul_pos hγ hR_pos]
  constructor
  · rintro ⟨hS, hvf⟩
    rcases (kerrSpinVF_equilibria_iff hγ hR_pos hS).mp hvf with ⟨_, h0, h1, h2sq⟩ | ⟨h2, h1, h0sq⟩
    · rw [← Real.sq_sqrt hdiff_pos.le] at h2sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2sq with h2 | h2
      · exact Or.inl ((vec3_eq_iff S _ _ _).mpr ⟨h0, h1, h2⟩)
      · exact Or.inr (Or.inl ((vec3_eq_iff S _ _ _).mpr ⟨h0, h1, h2⟩))
    · rw [show R ^ 2 * (1 - γ ^ 2 * R ^ 2) = (R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt heq_pos.le]] at h0sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0sq with h0 | h0
      · exact Or.inr (Or.inr (Or.inl ((vec3_eq_iff S _ _ _).mpr ⟨h0, h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr ((vec3_eq_iff S _ _ _).mpr
          ⟨by simpa [neg_mul] using h0, h1, h2⟩)))
  · rintro (rfl | rfl | rfl | rfl)
    · simpa using mem_equilibria_latitudinal hγ hR_pos (Or.inl rfl) hdiff_pos
    · simpa using mem_equilibria_latitudinal hγ hR_pos (Or.inr rfl) hdiff_pos
    · simpa using mem_equilibria_equatorial hγ hR_pos (Or.inl rfl) heq_pos.le
    · simpa using mem_equilibria_equatorial hγ hR_pos (Or.inr rfl) heq_pos.le

/-- For `0 < R < 1 / √(1 + γ²)` (`γ > 0`), the unique equilibria on `‖S‖ = R` are the two
equatorial points `\eqref{J2}`. -/
theorem kerrSpinVF_smallR_equilibria {γ R : ℝ} (hγ : 0 < γ) (hR_pos : 0 < R)
    (hR_lt : R < 1 / Real.sqrt (1 + γ ^ 2)) (S : EuclideanSpace ℝ (Fin 3)) :
    (‖S‖ = R ∧ kerrSpinVF γ R S = 0) ↔
      S = !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] ∨
      S = !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hdiff_neg : R ^ 2 - 1 / (1 + γ ^ 2) < 0 := by
    have hsq : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    nlinarith only [hR_pos, hR_lt, hsq]
  have heq_pos : 0 < 1 - γ ^ 2 * R ^ 2 := by
    have hlt : γ ^ 2 * R ^ 2 < γ ^ 2 / (1 + γ ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left (sub_neg.mp hdiff_neg) (sq_pos_of_pos hγ)
      rwa [mul_one_div] at hmul
    have hle : γ ^ 2 / (1 + γ ^ 2) < 1 := by rw [div_lt_one hpos]; linarith only
    linarith only [hlt, hle]
  constructor
  · rintro ⟨hS, hvf⟩
    rcases (kerrSpinVF_equilibria_iff hγ hR_pos hS).mp hvf with ⟨_, _, _, h2sq⟩ | ⟨h2, h1, h0sq⟩
    · exfalso; nlinarith only [h2sq, hdiff_neg, sq_nonneg (S 2)]
    · rw [show R ^ 2 * (1 - γ ^ 2 * R ^ 2) = (R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt heq_pos.le]] at h0sq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0sq with h0 | h0
      · exact Or.inl ((vec3_eq_iff S _ _ _).mpr ⟨h0, h1, h2⟩)
      · exact Or.inr ((vec3_eq_iff S _ _ _).mpr ⟨by simpa [neg_mul] using h0, h1, h2⟩)
  · rintro (rfl | rfl)
    · simpa using mem_equilibria_equatorial hγ hR_pos (Or.inl rfl) heq_pos.le
    · simpa using mem_equilibria_equatorial hγ hR_pos (Or.inr rfl) heq_pos.le

/-- At the critical radius `R = 1 / √(1 + γ²)` (`γ > 0`), the latitudinal pair `\eqref{J1}`
merges with the positive-`X` equatorial point `\eqref{J2}`, leaving exactly two equilibria. -/
theorem kerrSpinVF_critR_equilibria {γ R : ℝ} (hγ : 0 < γ)
    (hR : R = 1 / Real.sqrt (1 + γ ^ 2)) (S : EuclideanSpace ℝ (Fin 3)) :
    (‖S‖ = R ∧ kerrSpinVF γ R S = 0) ↔
      S = !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), 0] ∨
      S = !₂[-(1 / (1 + γ ^ 2)), -γ / (1 + γ ^ 2), 0] := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hR_pos : 0 < R := by rw [hR]; positivity
  have hR_sq : R ^ 2 = 1 / (1 + γ ^ 2) := by rw [hR, div_pow, one_pow, Real.sq_sqrt hpos.le]
  have hY : -γ * R ^ 2 = -γ / (1 + γ ^ 2) := by rw [hR_sq]; ring
  have hXsq : R ^ 2 * (1 - γ ^ 2 * R ^ 2) = (1 / (1 + γ ^ 2)) ^ 2 := by
    rw [hR_sq]; field_simp [hpos.ne']; ring
  constructor
  · rintro ⟨hS, hvf⟩
    rcases (kerrSpinVF_equilibria_iff hγ hR_pos hS).mp hvf with ⟨h2_ne, _, _, h2sq⟩ | ⟨h2, h1, h0sq⟩
    · exfalso; rw [hR_sq, sub_self] at h2sq; exact h2_ne (sq_eq_zero_iff.mp h2sq)
    · rw [hXsq] at h0sq; rw [hY] at h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0sq with h0 | h0
      · exact Or.inl ((vec3_eq_iff S _ _ _).mpr ⟨h0, h1, h2⟩)
      · exact Or.inr ((vec3_eq_iff S _ _ _).mpr ⟨h0, h1, h2⟩)
  · rintro (rfl | rfl)
    · have hnorm : ‖(!₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), 0] :
          EuclideanSpace ℝ (Fin 3))‖ = R := by
        rw [norm_vec3_eq_iff hR_pos.le, hR_sq]; field_simp [hpos.ne']; ring
      exact ⟨hnorm, (kerrSpinVF_equilibria_iff hγ hR_pos hnorm).mpr
        (Or.inr ⟨rfl, hY.symm, hXsq.symm⟩)⟩
    · have hnorm : ‖(!₂[-(1 / (1 + γ ^ 2)), -γ / (1 + γ ^ 2), 0] :
          EuclideanSpace ℝ (Fin 3))‖ = R := by
        rw [norm_vec3_eq_iff hR_pos.le, neg_sq, hR_sq]; field_simp [hpos.ne']; ring
      exact ⟨hnorm, (kerrSpinVF_equilibria_iff hγ hR_pos hnorm).mpr
        (Or.inr ⟨rfl, hY.symm, by change (-(1 / (1 + γ ^ 2))) ^ 2 = _; rw [neg_sq, hXsq]⟩)⟩

/-! ### 2. Tangent-Plane Linearizations at Equilibria -/

/-- Continuous linear map giving the Fréchet derivative of `kerrSpinVF γ R` at `S`. -/
noncomputable def kerrSpinLinearCLM (γ : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let p0 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0
  let p1 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1
  let p2 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![(-γ * S 2) • p0 - S 2 • p1 - (S 1 + γ * S 0) • p2,
        S 2 • p0 - (γ * S 2) • p1 + (-1 + S 0 - γ * S 1) • p2,
        p1 - (2 * γ * S 2) • p2])

theorem kerrSpinLinearCLM_def :
    kerrSpinLinearCLM = fun (γ : ℝ) (S : EuclideanSpace ℝ (Fin 3)) ↦
      let p0 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0
      let p1 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1
      let p2 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(-γ * S 2) • p0 - S 2 • p1 - (S 1 + γ * S 0) • p2,
            S 2 • p0 - (γ * S 2) • p1 + (-1 + S 0 - γ * S 1) • p2,
            p1 - (2 * γ * S 2) • p2]) := by rfl

@[simp]
theorem kerrSpinLinearCLM_apply (γ : ℝ) (S v : EuclideanSpace ℝ (Fin 3)) :
    kerrSpinLinearCLM γ S v =
      !₂[-γ * S 2 * v 0 - S 2 * v 1 - (S 1 + γ * S 0) * v 2,
        S 2 * v 0 - γ * S 2 * v 1 + (-1 + S 0 - γ * S 1) * v 2,
        v 1 - 2 * γ * S 2 * v 2] := by
  ext i; fin_cases i <;> simp [kerrSpinLinearCLM]

/-- Explicit Fréchet derivative of `kerrSpinVF γ R` at any `S : EuclideanSpace ℝ (Fin 3)`. -/
theorem hasFDerivAt_kerrSpinVF (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (kerrSpinVF γ R) (kerrSpinLinearCLM γ S) S := by
  let p0 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0
  let p1 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1
  let p2 := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) p0 S := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) p1 S := p1.hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) p2 S := p2.hasFDerivAt
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -x 1 * x 2 - γ * x 0 * x 2)
      ((-γ * S 2) • p0 - S 2 • p1 - (S 1 + γ * S 0) • p2) S := by
    convert (h1.neg.mul h2).sub ((h0.const_mul γ).mul h2) using 1; ext v; simp [p0, p1, p2]; ring
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -x 2 + x 0 * x 2 - γ * x 1 * x 2)
      (S 2 • p0 - (γ * S 2) • p1 + (-1 + S 0 - γ * S 1) • p2) S := by
    convert (h2.neg.add (h0.mul h2)).sub ((h1.const_mul γ).mul h2) using 1
    ext v; simp [p0, p1, p2]; ring
  have hc2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 + γ * (R ^ 2 - x 2 ^ 2))
      (p1 - (2 * γ * S 2) • p2) S := by
    have h2sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 ^ 2)
        ((2 * S 2) • p2) S := by
      convert h2.mul h2 using 1
      · funext x; simp [Pi.mul_apply, sq]
      · ext v; simp [p2]; ring
    convert h1.add (((hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) S).sub h2sq).const_mul γ) using 1
    ext v; simp [p1, p2]; ring
  have hpi : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ![-x 1 * x 2 - γ * x 0 * x 2, -x 2 + x 0 * x 2 - γ * x 1 * x 2,
          x 1 + γ * (R ^ 2 - x 2 ^ 2)])
      (ContinuousLinearMap.pi
        ![(-γ * S 2) • p0 - S 2 • p1 - (S 1 + γ * S 0) • p2,
          S 2 • p0 - (γ * S 2) • p1 + (-1 + S 0 - γ * S 1) • p2,
          p1 - (2 * γ * S 2) • p2]) S := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  have hcomp : HasFDerivAt (fun x ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![-x 1 * x 2 - γ * x 0 * x 2, -x 2 + x 0 * x 2 - γ * x 1 * x 2,
        x 1 + γ * (R ^ 2 - x 2 ^ 2)]) (kerrSpinLinearCLM γ S) S :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp S hpi
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  rw [kerrSpinVF_apply]; ext i; fin_cases i <;> rfl

/-- Linearization of `kerrSpinVF γ R` at a latitudinal equilibrium `\eqref{J1}`: tangent plane
invariance, horizontal focus block with rate `-γ Z₀` and complex eigenvalues `-γ Z₀ ± i Z₀`,
and horizontal squared-norm derivative identity. -/
theorem fderiv_kerrSpinVF_latitudinal (γ R Z₀ : ℝ) :
    let S_eq : EuclideanSpace ℝ (Fin 3) := !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), Z₀]
    let A := fderiv ℝ (kerrSpinVF γ R) S_eq
    ∀ v : EuclideanSpace ℝ (Fin 3),
      (A v) 0 = -γ * Z₀ * v 0 - Z₀ * v 1 ∧
      (A v) 1 = Z₀ * v 0 - γ * Z₀ * v 1 ∧
      (A v) 2 = v 1 - 2 * γ * Z₀ * v 2 ∧
      v 0 * (A v) 0 + v 1 * (A v) 1 = -γ * Z₀ * (v 0 ^ 2 + v 1 ^ 2) ∧
      (⟪S_eq, v⟫ = 0 → ⟪S_eq, A v⟫ = 0) := by
  intro S_eq A v
  have hpos : 1 + γ ^ 2 ≠ 0 := by positivity
  have hA : A = kerrSpinLinearCLM γ S_eq := (hasFDerivAt_kerrSpinVF γ R S_eq).fderiv
  have h0 : (A v) 0 = -γ * Z₀ * v 0 - Z₀ * v 1 := by
    rw [hA, kerrSpinLinearCLM_apply]
    change -γ * Z₀ * v 0 - Z₀ * v 1 -
      (-γ / (1 + γ ^ 2) + γ * (1 / (1 + γ ^ 2))) * v 2 = _
    field_simp [hpos]; ring
  have h1 : (A v) 1 = Z₀ * v 0 - γ * Z₀ * v 1 := by
    rw [hA, kerrSpinLinearCLM_apply]
    change Z₀ * v 0 - γ * Z₀ * v 1 +
      (-1 + 1 / (1 + γ ^ 2) - γ * (-γ / (1 + γ ^ 2))) * v 2 = _
    field_simp [hpos]; ring
  have h2 : (A v) 2 = v 1 - 2 * γ * Z₀ * v 2 := by rw [hA, kerrSpinLinearCLM_apply]; rfl
  refine ⟨h0, h1, h2, by rw [h0, h1]; ring, fun htan ↦ ?_⟩
  rw [inner_vec3] at htan ⊢
  rw [h0, h1, h2]
  change (1 / (1 + γ ^ 2)) * (-γ * Z₀ * v 0 - Z₀ * v 1) +
      (-γ / (1 + γ ^ 2)) * (Z₀ * v 0 - γ * Z₀ * v 1) + Z₀ * (v 1 - 2 * γ * Z₀ * v 2) = 0
  have htan' : (1 / (1 + γ ^ 2)) * v 0 + (-γ / (1 + γ ^ 2)) * v 1 + Z₀ * v 2 = 0 := htan
  field_simp [hpos] at htan' ⊢
  linear_combination -2 * γ * Z₀ * htan'

/-- Tangent-plane linearization of `kerrSpinVF γ R` at an equatorial equilibrium `\eqref{J2}`
(`Z_eq = 0`, `R > 0`). -/
theorem fderiv_kerrSpinVF_equatorial {γ R s : ℝ} (hR : 0 < R) (hs : s = 1 ∨ s = -1)
    (hγR : γ ^ 2 * R ^ 2 ≤ 1) :
    let S_eq : EuclideanSpace ℝ (Fin 3) := !₂[s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    let A := fderiv ℝ (kerrSpinVF γ R) S_eq
    let κ := s * Real.sqrt (1 - γ ^ 2 * R ^ 2) * (R - s * Real.sqrt (1 - γ ^ 2 * R ^ 2))
    ∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_eq, v⟫ = 0 →
      (A v) 2 = v 1 ∧ (A v) 1 = κ * v 2 ∧ ⟪S_eq, A v⟫ = 0 ∧ A (A v) = κ • v := by
  intro S_eq A κ v htan
  have hA : A = kerrSpinLinearCLM γ S_eq := (hasFDerivAt_kerrSpinVF γ R S_eq).fderiv
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : Real.sqrt (1 - γ ^ 2 * R ^ 2) ^ 2 = 1 - γ ^ 2 * R ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hγR)
  have h0_all (w : EuclideanSpace ℝ (Fin 3)) :
      (A w) 0 = -(S_eq 1 + γ * S_eq 0) * w 2 := by
    rw [hA, kerrSpinLinearCLM_apply]; simp only [S_eq]; simp; ring
  have hκ_eq : -1 + S_eq 0 - γ * S_eq 1 = κ := by
    change -1 + s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2) - γ * (-γ * R ^ 2) = κ
    dsimp only [κ]; linear_combination (1 - γ ^ 2 * R ^ 2) * hs_sq + s ^ 2 * hsq
  have h1_all (w : EuclideanSpace ℝ (Fin 3)) : (A w) 1 = κ * w 2 := by
    rw [hA, kerrSpinLinearCLM_apply, ← hκ_eq]; simp [S_eq]
  have h2_all (w : EuclideanSpace ℝ (Fin 3)) : (A w) 2 = w 1 := by
    rw [hA, kerrSpinLinearCLM_apply]; simp [S_eq]
  have htan' : S_eq 0 * v 0 + S_eq 1 * v 1 = 0 := by
    rw [inner_vec3] at htan; change S_eq 0 * v 0 + S_eq 1 * v 1 + 0 * v 2 = 0 at htan
    linarith only [htan]
  have hXsq : S_eq 0 ^ 2 = R ^ 2 * (1 - γ ^ 2 * R ^ 2) := by
    change (s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) ^ 2 = _
    rw [mul_pow, mul_pow, hs_sq, one_mul, hsq]
  have hS1 : S_eq 1 = -γ * R ^ 2 := rfl
  have hid : S_eq 0 * (S_eq 1 + γ * S_eq 0) = S_eq 1 * κ := by
    rw [← hκ_eq, hS1]
    ring_nf
    rw [hXsq]
    ring
  have htan_A : ⟪S_eq, A v⟫ = 0 := by
    rw [inner_vec3, h0_all, h1_all]
    change S_eq 0 * (-(S_eq 1 + γ * S_eq 0) * v 2) + S_eq 1 * (κ * v 2) + 0 * (A v) 2 = 0
    linear_combination -v 2 * hid
  have hAA0 : (A (A v)) 0 = κ * v 0 := by
    rw [h0_all, h2_all]
    by_cases hX0 : S_eq 0 = 0
    · have hprod : R * Real.sqrt (1 - γ ^ 2 * R ^ 2) = 0 := by
        have h0 : s * (R * Real.sqrt (1 - γ ^ 2 * R ^ 2)) = 0 := by
          simpa [S_eq, mul_assoc] using hX0
        exact (mul_eq_zero.mp h0).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
      have hrad0 : Real.sqrt (1 - γ ^ 2 * R ^ 2) = 0 :=
        (mul_eq_zero.mp hprod).resolve_left hR.ne'
      have h10 : 1 - γ ^ 2 * R ^ 2 = 0 := by nlinarith only [hsq, hrad0]
      have hκ0 : κ = 0 := by simp [κ, hrad0]
      have hv1 : v 1 = 0 := by
        have hS1_ne : S_eq 1 ≠ 0 := fun h1 ↦ by
          have h1' : γ * R ^ 2 = 0 := by simpa [S_eq] using h1
          have : γ ^ 2 * R ^ 2 = 0 := by
            calc γ ^ 2 * R ^ 2 = γ * (γ * R ^ 2) := by ring
              _ = 0 := by rw [h1', mul_zero]
          linarith only [h10, this]
        rw [hX0, zero_mul, zero_add] at htan'
        exact (mul_eq_zero.mp htan').resolve_left hS1_ne
      rw [hv1, hκ0, mul_zero, zero_mul]
    · apply mul_left_cancel₀ hX0
      linear_combination -v 1 * hid - κ * htan'
  refine ⟨h2_all v, h1_all v, htan_A, ?_⟩
  ext i; fin_cases i
  · exact hAA0
  · simp [h1_all (A v), h2_all v]
  · simp [h2_all (A v), h1_all v]

/-- For `0 < R < γ⁻¹`, the negative-`X` equatorial point `S_-` is a linear centre (`A² v = -λ² v`,
`λ > 0`) on the tangent plane. -/
theorem fderiv_kerrSpinVF_equatorial_neg_centre {γ R : ℝ} (hγ : 0 < γ) (hR_pos : 0 < R)
    (hR_lt : R < γ⁻¹) :
    let S_eq : EuclideanSpace ℝ (Fin 3) := !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    let A := fderiv ℝ (kerrSpinVF γ R) S_eq
    let lam := Real.sqrt (Real.sqrt (1 - γ ^ 2 * R ^ 2) * (R + Real.sqrt (1 - γ ^ 2 * R ^ 2)))
    0 < lam ∧ ∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_eq, v⟫ = 0 →
      (A v) 2 = v 1 ∧ (A v) 1 = -(lam ^ 2) * v 2 ∧ A (A v) = -(lam ^ 2) • v := by
  intro S_eq A lam
  have hγR : γ ^ 2 * R ^ 2 < 1 := by
    have hlt : γ * R < 1 := by
      simpa [mul_inv_cancel₀ hγ.ne'] using mul_lt_mul_of_pos_left hR_lt hγ
    nlinarith only [hlt, mul_pos hγ hR_pos]
  have hrad : 0 < Real.sqrt (1 - γ ^ 2 * R ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hγR)
  have hprod_pos := mul_pos hrad (add_pos hR_pos hrad)
  have hlam_sq : lam ^ 2 = Real.sqrt (1 - γ ^ 2 * R ^ 2) * (R + Real.sqrt (1 - γ ^ 2 * R ^ 2)) :=
    Real.sq_sqrt hprod_pos.le
  refine ⟨Real.sqrt_pos.mpr hprod_pos, fun v hv ↦ ?_⟩
  have hS_eq : !₂[(-1 : ℝ) * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] = S_eq := by
    ext i; fin_cases i <;> simp [S_eq]
  have hlin := fderiv_kerrSpinVF_equatorial hR_pos (Or.inr rfl) hγR.le v (by rw [hS_eq]; exact hv)
  rw [hS_eq] at hlin
  have hκ : (-1 : ℝ) * Real.sqrt (1 - γ ^ 2 * R ^ 2) *
      (R - (-1 : ℝ) * Real.sqrt (1 - γ ^ 2 * R ^ 2)) = -(lam ^ 2) := by rw [hlam_sq]; ring
  rw [hκ] at hlin
  exact ⟨hlin.1, hlin.2.1, hlin.2.2.2⟩

/-- For `1 / √(1 + γ²) < R < γ⁻¹`, the positive-`X` equatorial point `S_+` is a hyperbolic
saddle (`A² v = μ² v`, `μ > 0`) on the tangent plane with explicit real eigenvectors
`A v_± = ±μ v_±`. -/
theorem fderiv_kerrSpinVF_equatorial_pos_saddle {γ R : ℝ} (hγ : 0 < γ)
    (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹) :
    let S_eq : EuclideanSpace ℝ (Fin 3) := !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    let A := fderiv ℝ (kerrSpinVF γ R) S_eq
    let μ := Real.sqrt (Real.sqrt (1 - γ ^ 2 * R ^ 2) * (R - Real.sqrt (1 - γ ^ 2 * R ^ 2)))
    0 < μ ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_eq, v⟫ = 0 →
        (A v) 2 = v 1 ∧ (A v) 1 = μ ^ 2 * v 2 ∧ A (A v) = (μ ^ 2) • v) ∧
      (∃ v_pos ≠ 0, ⟪S_eq, v_pos⟫ = 0 ∧ A v_pos = μ • v_pos) ∧
      (∃ v_neg ≠ 0, ⟪S_eq, v_neg⟫ = 0 ∧ A v_neg = (-μ) • v_neg) := by
  intro S_eq A μ
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr hpos)).trans hR_lo
  have hγR : γ ^ 2 * R ^ 2 < 1 := by
    have hlt : γ * R < 1 := by
      simpa [mul_inv_cancel₀ hγ.ne'] using mul_lt_mul_of_pos_left hR_hi hγ
    nlinarith only [hlt, mul_pos hγ hR_pos]
  have hrad : 0 < Real.sqrt (1 - γ ^ 2 * R ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hγR)
  have hR_gt : Real.sqrt (1 - γ ^ 2 * R ^ 2) < R := by
    have h1 : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    have hRsq : 1 / (1 + γ ^ 2) < R ^ 2 := by
      nlinarith only [hR_lo, h1, div_pos one_pos (Real.sqrt_pos.mpr hpos)]
    have hmul : 1 < (1 + γ ^ 2) * R ^ 2 := (div_lt_iff₀ hpos).mp hRsq |>.trans_eq (by ring)
    exact (Real.sqrt_lt_sqrt (sub_pos.mpr hγR).le (by linarith only [hmul])).trans_eq
      (Real.sqrt_sq hR_pos.le)
  have hprod_pos := mul_pos hrad (sub_pos.mpr hR_gt)
  have hμ_sq : μ ^ 2 = Real.sqrt (1 - γ ^ 2 * R ^ 2) * (R - Real.sqrt (1 - γ ^ 2 * R ^ 2)) :=
    Real.sq_sqrt hprod_pos.le
  have hS_eq : !₂[(1 : ℝ) * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] = S_eq := by
    ext i; fin_cases i <;> simp [S_eq]
  have hκ : (1 : ℝ) * Real.sqrt (1 - γ ^ 2 * R ^ 2) *
      (R - (1 : ℝ) * Real.sqrt (1 - γ ^ 2 * R ^ 2)) = μ ^ 2 := by rw [hμ_sq]; ring
  have hlin_all : ∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_eq, v⟫ = 0 →
      (A v) 2 = v 1 ∧ (A v) 1 = μ ^ 2 * v 2 ∧ A (A v) = (μ ^ 2) • v := fun v hv ↦ by
    have hlin := fderiv_kerrSpinVF_equatorial hR_pos (Or.inl rfl) hγR.le v (by rw [hS_eq]; exact hv)
    rw [hS_eq, hκ] at hlin
    exact ⟨hlin.1, hlin.2.1, hlin.2.2.2⟩
  let X_eq := R * Real.sqrt (1 - γ ^ 2 * R ^ 2); let Y_eq := -γ * R ^ 2
  have hX_pos : 0 < X_eq := mul_pos hR_pos hrad
  have heig (ν : ℝ) (hν : ν ^ 2 = μ ^ 2) :
      ∃ v ≠ 0, ⟪S_eq, v⟫ = 0 ∧ A v = ν • v := by
    let v : EuclideanSpace ℝ (Fin 3) := !₂[-(Y_eq / X_eq) * ν, ν, 1]
    have hv_tan : ⟪S_eq, v⟫ = 0 := by
      rw [inner_vec3]; change X_eq * (-(Y_eq / X_eq) * ν) + Y_eq * ν + 0 * 1 = 0
      field_simp [hX_pos.ne']; ring
    have hlin := fderiv_kerrSpinVF_equatorial hR_pos (Or.inl rfl) hγR.le v
      (by rw [hS_eq]; exact hv_tan)
    rw [hS_eq] at hlin
    have hA_tan : ⟪S_eq, A v⟫ = 0 := hlin.2.2.1
    rw [inner_vec3] at hA_tan
    have h1 : (A v) 1 = ν ^ 2 := by simpa [v, hν] using (hlin_all v hv_tan).2.1
    have h2 : (A v) 2 = ν := by simpa [v] using (hlin_all v hv_tan).1
    have h0 : (A v) 0 = ν * (-(Y_eq / X_eq) * ν) := by
      change X_eq * (A v) 0 + Y_eq * (A v) 1 + 0 * (A v) 2 = 0 at hA_tan
      rw [h1, zero_mul, add_zero] at hA_tan
      apply mul_left_cancel₀ hX_pos.ne'
      calc X_eq * (A v) 0 = -Y_eq * ν ^ 2 := by linarith only [hA_tan]
        _ = X_eq * (ν * (-(Y_eq / X_eq) * ν)) := by field_simp [hX_pos.ne']
    refine ⟨v, fun h ↦ ?_, hv_tan, ?_⟩
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; simp [v] at this
    · ext i; fin_cases i
      · simpa [v] using h0
      · simpa [v, sq] using h1
      · simpa [v] using h2
  exact ⟨Real.sqrt_pos.mpr hprod_pos, hlin_all, heig μ rfl, heig (-μ) (neg_sq μ)⟩

/-- For `0 < R < 1 / √(1 + γ²)`, the positive-`X` equatorial point `S_+` is a linear centre
(`A² v = -λ² v`, `λ > 0`) on the tangent plane. -/
theorem fderiv_kerrSpinVF_equatorial_pos_centre {γ R : ℝ} (hγ : 0 < γ) (hR_pos : 0 < R)
    (hR_lt : R < 1 / Real.sqrt (1 + γ ^ 2)) :
    let S_eq : EuclideanSpace ℝ (Fin 3) := !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    let A := fderiv ℝ (kerrSpinVF γ R) S_eq
    let lam := Real.sqrt (Real.sqrt (1 - γ ^ 2 * R ^ 2) * (Real.sqrt (1 - γ ^ 2 * R ^ 2) - R))
    0 < lam ∧ ∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_eq, v⟫ = 0 →
      (A v) 2 = v 1 ∧ (A v) 1 = -(lam ^ 2) * v 2 ∧ A (A v) = -(lam ^ 2) • v := by
  intro S_eq A lam
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have h1 : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  have hRsq : R ^ 2 < 1 / (1 + γ ^ 2) := by nlinarith only [hR_pos, hR_lt, h1]
  have hγR : γ ^ 2 * R ^ 2 < 1 := by
    have hlt : γ ^ 2 * R ^ 2 < γ ^ 2 / (1 + γ ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left hRsq (sq_pos_of_pos hγ)
      rwa [mul_one_div] at hmul
    have hle : γ ^ 2 / (1 + γ ^ 2) < 1 := by rw [div_lt_one hpos]; linarith only
    linarith only [hlt, hle]
  have hrad : 0 < Real.sqrt (1 - γ ^ 2 * R ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hγR)
  have hR_lt_rad : R < Real.sqrt (1 - γ ^ 2 * R ^ 2) := by
    have hmul : (1 + γ ^ 2) * R ^ 2 < 1 := by
      have := (lt_div_iff₀ hpos).mp (by simpa [one_div] using hRsq : R ^ 2 < 1 / (1 + γ ^ 2))
      linarith only [this]
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR_pos.le).symm
      _ < Real.sqrt (1 - γ ^ 2 * R ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith only [hmul])
  have hprod_pos := mul_pos hrad (sub_pos.mpr hR_lt_rad)
  have hlam_sq : lam ^ 2 = Real.sqrt (1 - γ ^ 2 * R ^ 2) * (Real.sqrt (1 - γ ^ 2 * R ^ 2) - R) :=
    Real.sq_sqrt hprod_pos.le
  refine ⟨Real.sqrt_pos.mpr hprod_pos, fun v hv ↦ ?_⟩
  have hS_eq : !₂[(1 : ℝ) * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0] = S_eq := by
    ext i; fin_cases i <;> simp [S_eq]
  have hlin := fderiv_kerrSpinVF_equatorial hR_pos (Or.inl rfl) hγR.le v (by rw [hS_eq]; exact hv)
  rw [hS_eq] at hlin
  have hκ : (1 : ℝ) * Real.sqrt (1 - γ ^ 2 * R ^ 2) *
      (R - (1 : ℝ) * Real.sqrt (1 - γ ^ 2 * R ^ 2)) = -(lam ^ 2) := by rw [hlam_sq]; ring
  rw [hκ] at hlin
  exact ⟨hlin.1, hlin.2.1, hlin.2.2.2⟩

/-! ### 3. Polar Correspondence for Equilibria and Inverse Barrier `ξ_d(R)` -/

private lemma sin_add_two_beta_mul_cos_eq (γ θ : ℝ) :
    Real.sin (θ + 2 * kerrBeta γ) * Real.cos θ =
      Real.sin (θ + kerrBeta γ) * Real.cos (θ + kerrBeta γ) + γ / (1 + γ ^ 2) := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  set α := θ + kerrBeta γ
  have h1 : θ + 2 * kerrBeta γ = α + kerrBeta γ := by dsimp [α]; ring
  have h2 : θ = α - kerrBeta γ := by dsimp [α]; ring
  rw [h1, h2, Real.sin_add, Real.cos_sub, cos_kerrBeta, sin_kerrBeta]
  have hcs : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith only [Real.cos_sq_add_sin_sq α]
  field_simp [hpos.ne', hsq]
  rw [Real.sq_sqrt hpos.le]
  ring_nf
  rw [hcs]
  ring

private lemma kerrPolarToSpin_of_deriv_kerrPotential_eq_zero {γ ξ θ : ℝ} (hγ : 0 < γ)
    (hcrit : deriv (kerrPotential γ ξ) θ = 0) :
    kerrPolarToSpin γ (kerrEta γ ξ θ) θ =
      (-Real.sin (θ + kerrBeta γ) * Real.cos (θ + kerrBeta γ) / γ,
        -γ * kerrPotential γ ξ θ) := by
  have hpos : 1 + γ ^ 2 ≠ 0 := by positivity
  have hY : (kerrPolarToSpin γ (kerrEta γ ξ θ) θ).2 = -γ * kerrPotential γ ξ θ := by
    have hZ := kerrPolar_Z_rhs_eq_neg_half_deriv γ (kerrEta γ ξ θ) θ
    dsimp only at hZ
    rw [kerrConservedXi_kerrEta, hcrit, mul_zero, ← kerrPotential_eq_sum_sq_polar] at hZ
    linarith only [hZ]
  have hexp : Real.exp (-kerrEta γ ξ θ) = -Real.sin (θ + 2 * kerrBeta γ) / γ := by
    rw [(deriv_kerrPotential_eq_zero_iff γ ξ θ).mp hcrit]; field_simp [hγ.ne']
  have hX : (kerrPolarToSpin γ (kerrEta γ ξ θ) θ).1 =
      -Real.sin (θ + kerrBeta γ) * Real.cos (θ + kerrBeta γ) / γ := by
    rw [kerrPolarToSpin_apply]; dsimp only
    rw [hexp, div_mul_eq_mul_div, neg_mul, sin_add_two_beta_mul_cos_eq]
    field_simp [hγ.ne', hpos]; ring
  exact Prod.ext hX hY

/-- Polar correspondence at the local maximum `θ^{(2)}(ξ)`: `kerrPolarToSpin` maps
`(η(θ^{(2)}(ξ)), θ^{(2)}(ξ))` to the positive-`X` saddle `(R √(1 - γ² R²), -γ R²)`. -/
theorem kerrPolarToSpin_kerrMaxTheta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    let R := Real.sqrt (kerrMaxPotential γ ξ)
    1 / Real.sqrt (1 + γ ^ 2) < R ∧ R < γ⁻¹ ∧
      kerrPolarToSpin γ (kerrEta γ ξ (kerrMaxTheta γ ξ)) (kerrMaxTheta γ ξ) =
        (R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2) := by
  intro R
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hbounds := inv_one_add_sq_lt_kerrMaxPotential hγ hξ
  have hmax_nn : 0 ≤ kerrMaxPotential γ ξ := by
    rw [kerrMaxPotential_apply]; exact kerrPotential_nonneg _ _ _
  have hR_sq : R ^ 2 = kerrMaxPotential γ ξ := Real.sq_sqrt hmax_nn
  have hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt (1 + γ ^ 2))]
    exact Real.sqrt_lt_sqrt (by positivity)
      (by simpa [div_pow, Real.sq_sqrt hpos.le] using hbounds.1)
  have hR_hi : R < γ⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hγ.le)]
    exact Real.sqrt_lt_sqrt hmax_nn (by simpa [inv_pow, one_div] using hbounds.2)
  have hpot := kerrMaxPotential_eq_sin_sq_div hγ hξ
  have hR_val : R = -Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) / γ := by
    dsimp only [R]; rw [hpot, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_neg (sin_kerrMaxTheta_add_beta_neg hγ hξ), Real.sqrt_sq hγ.le]
  have hsq_val : Real.sqrt (1 - γ ^ 2 * R ^ 2) = Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) := by
    have htrig : 1 - γ ^ 2 * R ^ 2 = Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) ^ 2 := by
      rw [hR_sq, hpot]; field_simp [hγ.ne']
      linarith only [Real.cos_sq_add_sin_sq (kerrMaxTheta γ ξ + kerrBeta γ)]
    rw [htrig, Real.sqrt_sq (cos_kerrMaxTheta_add_beta_pos hγ hξ).le]
  refine ⟨hR_lo, hR_hi, ?_⟩
  rw [kerrPolarToSpin_of_deriv_kerrPotential_eq_zero hγ (deriv_kerrPotential_kerrMaxTheta hγ hξ),
    ← kerrMaxPotential_apply, ← hR_sq, hsq_val, hR_val, Prod.ext_iff]
  exact ⟨by dsimp only; ring, rfl⟩

private lemma kerrPolarToSpin_kerrMinTheta_aux {γ ξ s : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hs : s = 1 ∨ s = -1) (hsin : 0 ≤ s * Real.sin (kerrMinTheta γ ξ + kerrBeta γ)) :
    let R := Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ))
    kerrPolarToSpin γ (kerrEta γ ξ (kerrMinTheta γ ξ)) (kerrMinTheta γ ξ) =
      (s * R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2) := by
  intro R
  have hpot := kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMinTheta hγ hξ)
  have hR_sq : R ^ 2 = kerrPotential γ ξ (kerrMinTheta γ ξ) :=
    Real.sq_sqrt (kerrPotential_nonneg _ _ _)
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hR_val : R = s * Real.sin (kerrMinTheta γ ξ + kerrBeta γ) / γ := by
    dsimp only [R]; rw [hpot, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
      show |Real.sin (kerrMinTheta γ ξ + kerrBeta γ)| =
        |s * Real.sin (kerrMinTheta γ ξ + kerrBeta γ)| by
        rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul],
      abs_of_nonneg hsin, Real.sqrt_sq hγ.le]
  have hsq_val : Real.sqrt (1 - γ ^ 2 * R ^ 2) = -Real.cos (kerrMinTheta γ ξ + kerrBeta γ) := by
    have htrig : 1 - γ ^ 2 * R ^ 2 = (-Real.cos (kerrMinTheta γ ξ + kerrBeta γ)) ^ 2 := by
      rw [hR_sq, hpot]; field_simp [hγ.ne']
      linarith only [Real.cos_sq_add_sin_sq (kerrMinTheta γ ξ + kerrBeta γ)]
    rw [htrig, Real.sqrt_sq (neg_nonneg.mpr (cos_kerrMinTheta_add_beta_neg hγ hξ).le)]
  rw [kerrPolarToSpin_of_deriv_kerrPotential_eq_zero hγ (deriv_kerrPotential_kerrMinTheta hγ hξ),
    ← hR_sq, hsq_val, hR_val, Prod.ext_iff]
  exact ⟨by dsimp only; ring_nf; rw [hs_sq]; ring, rfl⟩

/-- Polar correspondence at the local minimum `θ^{(1)}(ξ)` when `sin(θ^{(1)}(ξ) + β) ≤ 0`:
`kerrPolarToSpin` gives the negative-`X` centre `S_-`. -/
theorem kerrPolarToSpin_kerrMinTheta_neg {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hsin : Real.sin (kerrMinTheta γ ξ + kerrBeta γ) ≤ 0) :
    let R := Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ))
    kerrPolarToSpin γ (kerrEta γ ξ (kerrMinTheta γ ξ)) (kerrMinTheta γ ξ) =
      (-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2) := by
  simpa using kerrPolarToSpin_kerrMinTheta_aux hγ hξ (Or.inr rfl) (by linarith only [hsin])

/-- Polar correspondence at the local minimum `θ^{(1)}(ξ)` when `0 ≤ sin(θ^{(1)}(ξ) + β)`:
`kerrPolarToSpin` gives the positive-`X` centre `S_+`. -/
theorem kerrPolarToSpin_kerrMinTheta_pos {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hsin : 0 ≤ Real.sin (kerrMinTheta γ ξ + kerrBeta γ)) :
    let R := Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ))
    kerrPolarToSpin γ (kerrEta γ ξ (kerrMinTheta γ ξ)) (kerrMinTheta γ ξ) =
      (R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2) := by
  simpa using kerrPolarToSpin_kerrMinTheta_aux hγ hξ (Or.inl rfl) (by linarith only [hsin])

private lemma exists_xi_kerrMinTheta_of_mem_Ioo {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ)) :
    ∃ ξ > kerrCritXi γ, kerrMinTheta γ ξ = θ := by
  have haux_neg : kerrCritAux γ θ < 0 := by
    rw [kerrCritAux_apply]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    rw [← Real.sin_add_int_mul_two_pi _ (-1)]
    refine Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;> push_cast <;>
      linarith [hθ.1, hθ.2, kerrBeta_lt_pi_div_two γ]
  let ξ := Real.log (-γ / kerrCritAux γ θ)
  have haux_eq : kerrCritAux γ θ = -γ * Real.exp (-ξ) := by
    have hpos : 0 < -γ / kerrCritAux γ θ := div_pos_of_neg_of_neg (neg_neg_of_pos hγ) haux_neg
    dsimp only [ξ]; rw [Real.exp_neg, Real.exp_log hpos]; field_simp [hγ.ne', haux_neg.ne]
  have hlt : kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) < kerrCritAux γ θ :=
    (kerrCritAux_strictAntiOn hγ) ⟨hθ.1.le, hθ.2.le⟩
      ⟨by linarith only [kerrBeta_pos hγ, Real.pi_pos], le_rfl⟩ hθ.2
  rw [kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ, haux_eq] at hlt
  have hξ_gt : kerrCritXi γ < ξ := by
    by_contra! hle
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hle)
    nlinarith only [hlt, hexp, hγ]
  exact ⟨ξ, hξ_gt, (eq_kerrMinTheta_of_mem_Ioo hγ hξ_gt hθ haux_eq).symm⟩

/-- For every `0 < R < γ⁻¹` (`γ > 0`), there exists `ξ > ξ_c` attaining the negative-`X`
equatorial centre `S_-` at `θ^{(1)}(ξ)`. -/
theorem exists_xi_kerrMinTheta_neg {γ R : ℝ} (hγ : 0 < γ) (hR_pos : 0 < R) (hR_lt : R < γ⁻¹) :
    ∃ ξ > kerrCritXi γ,
      Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ)) = R ∧
      kerrPolarToSpin γ (kerrEta γ ξ (kerrMinTheta γ ξ)) (kerrMinTheta γ ξ) =
        (-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2) := by
  have hγR_pos : 0 < γ * R := mul_pos hγ hR_pos
  have hγR_lt : γ * R < 1 := by
    simpa [mul_inv_cancel₀ hγ.ne'] using mul_lt_mul_of_pos_left hR_lt hγ
  let θ := Real.pi + Real.arcsin (γ * R) - kerrBeta γ
  obtain ⟨ξ, hξ, hmin⟩ := exists_xi_kerrMinTheta_of_mem_Ioo (θ := θ) hγ
    ⟨by dsimp only [θ]; linarith only [Real.arcsin_pos.mpr hγR_pos, kerrBeta_pos hγ],
     by dsimp only [θ]; linarith only [Real.arcsin_lt_pi_div_two.mpr hγR_lt]⟩
  have hsin : Real.sin (kerrMinTheta γ ξ + kerrBeta γ) = -(γ * R) := by
    rw [hmin, show θ + kerrBeta γ = Real.arcsin (γ * R) + Real.pi by dsimp [θ]; ring,
      Real.sin_add_pi, Real.sin_arcsin (by linarith only [hγR_pos]) hγR_lt.le]
  have hR_eq : Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ)) = R := by
    rw [kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMinTheta hγ hξ), hsin,
      neg_sq, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hγ.ne'), Real.sqrt_sq hR_pos.le]
  have hpol := kerrPolarToSpin_kerrMinTheta_neg hγ hξ (by rw [hsin]; linarith only [hγR_pos])
  rw [hR_eq] at hpol; exact ⟨ξ, hξ, hR_eq, hpol⟩

/-- For every `0 < R < 1 / √(1 + γ²)` (`γ > 0`), there exists `ξ > ξ_c` attaining the
positive-`X` equatorial centre `S_+` at `θ^{(1)}(ξ)`. -/
theorem exists_xi_kerrMinTheta_pos {γ R : ℝ} (hγ : 0 < γ) (hR_pos : 0 < R)
    (hR_lt : R < 1 / Real.sqrt (1 + γ ^ 2)) :
    ∃ ξ > kerrCritXi γ,
      Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ)) = R ∧
      kerrPolarToSpin γ (kerrEta γ ξ (kerrMinTheta γ ξ)) (kerrMinTheta γ ξ) =
        (R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2) := by
  have hγR_pos : 0 < γ * R := mul_pos hγ hR_pos
  have hγR_lt_sin : γ * R < Real.sin (kerrBeta γ) := by
    rw [sin_kerrBeta]
    calc γ * R < γ * (1 / Real.sqrt (1 + γ ^ 2)) := mul_lt_mul_of_pos_left hR_lt hγ
      _ = γ / Real.sqrt (1 + γ ^ 2) := by ring
  have has_lt_β : Real.arcsin (γ * R) < kerrBeta γ := by
    have hlt := Real.arcsin_lt_arcsin (by linarith only [hγR_pos]) hγR_lt_sin (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith only [kerrBeta_pos hγ, Real.pi_pos])
      (kerrBeta_lt_pi_div_two γ).le] at hlt
  let θ := Real.pi - Real.arcsin (γ * R) - kerrBeta γ
  obtain ⟨ξ, hξ, hmin⟩ := exists_xi_kerrMinTheta_of_mem_Ioo (θ := θ) hγ
    ⟨by dsimp only [θ]; linarith only [has_lt_β],
     by dsimp only [θ]; linarith only [Real.arcsin_pos.mpr hγR_pos, Real.pi_pos]⟩
  have hsin : Real.sin (kerrMinTheta γ ξ + kerrBeta γ) = γ * R := by
    rw [hmin, show θ + kerrBeta γ = Real.pi - Real.arcsin (γ * R) by dsimp [θ]; ring,
      Real.sin_pi_sub, Real.sin_arcsin (by linarith only [hγR_pos])
        (hγR_lt_sin.trans_le (Real.sin_le_one _)).le]
  have hR_eq : Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ)) = R := by
    rw [kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMinTheta hγ hξ), hsin,
      mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hγ.ne'), Real.sqrt_sq hR_pos.le]
  have hpol := kerrPolarToSpin_kerrMinTheta_pos hγ hξ (by rw [hsin]; exact hγR_pos.le)
  rw [hR_eq] at hpol; exact ⟨ξ, hξ, hR_eq, hpol⟩

/-- Inverse potential barrier threshold `ξ_d(R)` satisfying `U_{ξ_d(R)}(θ^{(2)}(ξ_d(R))) = R²`
for `1 / √(1 + γ²) < R < γ⁻¹`. -/
noncomputable def kerrXiD (γ R : ℝ) : ℝ :=
  sInf {ξ | kerrCritXi γ < ξ ∧ kerrMaxPotential γ ξ = R ^ 2}

theorem kerrXiD_def :
    kerrXiD = fun γ R ↦ sInf {ξ | kerrCritXi γ < ξ ∧ kerrMaxPotential γ ξ = R ^ 2} := by rfl

@[simp]
theorem kerrXiD_apply (γ R : ℝ) :
    kerrXiD γ R = sInf {ξ | kerrCritXi γ < ξ ∧ kerrMaxPotential γ ξ = R ^ 2} := by rfl

private lemma kerrXiD_spec {γ R : ℝ} (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R)
    (hR_hi : R < γ⁻¹) :
    kerrCritXi γ < kerrXiD γ R ∧ kerrMaxPotential γ (kerrXiD γ R) = R ^ 2 := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr hpos)).trans hR_lo
  have hR2_lo : 1 / (1 + γ ^ 2) < R ^ 2 := by
    have h1 : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    nlinarith only [hR_lo, h1, div_pos one_pos (Real.sqrt_pos.mpr hpos)]
  have hR2_hi : R ^ 2 < 1 / γ ^ 2 := by
    have h1 : (γ⁻¹) ^ 2 = 1 / γ ^ 2 := by rw [inv_pow, one_div]
    nlinarith only [hR_hi, hR_pos, inv_pos.mpr hγ, h1]
  have hev1 := (tendsto_kerrMaxPotential_nhdsWithin_critXi hγ).eventually (Ioi_mem_nhds hR2_hi)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  obtain ⟨δ, hδ_pos, hδ⟩ := hev1
  let ξ₁ := kerrCritXi γ + δ / 2
  have hξ₁_gt : kerrCritXi γ < ξ₁ := by dsimp [ξ₁]; linarith only [hδ_pos]
  have hval₁ : R ^ 2 < kerrMaxPotential γ ξ₁ := hδ (by
    rw [Real.dist_eq]; dsimp [ξ₁]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos) hξ₁_gt
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_kerrMaxPotential_atTop hγ).eventually (Iio_mem_nhds hR2_lo))
  let ξ₂ := max (ξ₁ + 1) M
  have hcont : ContinuousOn (kerrMaxPotential γ) (Icc ξ₁ ξ₂) := fun ξ hξ ↦
    (hasDerivAt_kerrMaxPotential hγ (hξ₁_gt.trans_le hξ.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := intermediate_value_Icc'
    ((by linarith only : ξ₁ ≤ ξ₁ + 1).trans (le_max_left _ _)) hcont
    ⟨(hM ξ₂ (le_max_right _ _)).le, hval₁.le⟩
  have hset : {ξ | kerrCritXi γ < ξ ∧ kerrMaxPotential γ ξ = R ^ 2} = {ξ₀} := by
    ext ξ; refine ⟨fun h ↦ (strictAntiOn_kerrMaxPotential hγ).injOn h.1
      (hξ₁_gt.trans_le hξ₀_mem.1) (h.2.trans hξ₀_eq.symm), fun h ↦ ?_⟩
    subst h; exact ⟨hξ₁_gt.trans_le hξ₀_mem.1, hξ₀_eq⟩
  rw [kerrXiD_apply, hset, csInf_singleton]; exact ⟨hξ₁_gt.trans_le hξ₀_mem.1, hξ₀_eq⟩

/-- For `0 < γ` and `1 / √(1 + γ²) < R < γ⁻¹`, `kerrCritXi γ < kerrXiD γ R`. -/
theorem kerrCritXi_lt_kerrXiD {γ R : ℝ} (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R)
    (hR_hi : R < γ⁻¹) : kerrCritXi γ < kerrXiD γ R := (kerrXiD_spec hγ hR_lo hR_hi).1

/-- For `0 < γ` and `1 / √(1 + γ²) < R < γ⁻¹`, `kerrMaxPotential γ (kerrXiD γ R) = R ^ 2`. -/
theorem kerrMaxPotential_kerrXiD {γ R : ℝ} (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R)
    (hR_hi : R < γ⁻¹) : kerrMaxPotential γ (kerrXiD γ R) = R ^ 2 := (kerrXiD_spec hγ hR_lo hR_hi).2

/-- For `0 < γ` and `1 / √(1 + γ²) < R < γ⁻¹`,
`Real.sqrt (kerrMaxPotential γ (kerrXiD γ R)) = R`. -/
theorem sqrt_kerrMaxPotential_kerrXiD {γ R : ℝ} (hγ : 0 < γ)
    (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹) :
    Real.sqrt (kerrMaxPotential γ (kerrXiD γ R)) = R := by
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  rw [kerrMaxPotential_kerrXiD hγ hR_lo hR_hi, Real.sqrt_sq hR_pos.le]

/-- Uniqueness of `kerrXiD γ R` on `Set.Ioi (kerrCritXi γ)`. -/
theorem eq_kerrXiD_of_kerrMaxPotential_eq {γ ξ R : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hpot : kerrMaxPotential γ ξ = R ^ 2) : ξ = kerrXiD γ R := by
  have hset : {ξ' | kerrCritXi γ < ξ' ∧ kerrMaxPotential γ ξ' = R ^ 2} = {ξ} := by
    ext ξ'; exact ⟨fun h' ↦ (strictAntiOn_kerrMaxPotential hγ).injOn h'.1 hξ
      (h'.2.trans hpot.symm), by rintro rfl; exact ⟨hξ, hpot⟩⟩
  rw [kerrXiD_apply, hset, csInf_singleton]

/-- Characterization of the saddle correspondence in terms of `kerrXiD`: for `γ > 0`,
`1 / √(1 + γ²) < R < γ⁻¹`, and `ξ > ξ_c`, `kerrPolarToSpin` at `θ^{(2)}(ξ)` equals the
positive-`X` saddle `(R √(1 - γ² R²), -γ R²)` if and only if `ξ = ξ_d(R)`. -/
theorem kerrPolarToSpin_eq_saddle_iff {γ ξ R : ℝ} (hγ : 0 < γ)
    (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹) (hξ : kerrCritXi γ < ξ) :
    kerrPolarToSpin γ (kerrEta γ ξ (kerrMaxTheta γ ξ)) (kerrMaxTheta γ ξ) =
      (R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2) ↔ ξ = kerrXiD γ R := by
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  constructor
  · intro heq
    have hpot : kerrMaxPotential γ ξ = R ^ 2 := by
      rw [kerrMaxPotential_apply, kerrPotential_eq_sum_sq_polar, heq]
      have hlt : γ * R < 1 := by
        simpa [mul_inv_cancel₀ hγ.ne'] using mul_lt_mul_of_pos_left hR_hi hγ
      have hγR : 0 ≤ 1 - γ ^ 2 * R ^ 2 := by nlinarith only [hlt, mul_pos hγ hR_pos]
      rw [mul_pow, Real.sq_sqrt hγR]; ring
    exact eq_kerrXiD_of_kerrMaxPotential_eq hγ hξ hpot
  · rintro rfl
    have hpol := kerrPolarToSpin_kerrMaxTheta hγ hξ
    rw [sqrt_kerrMaxPotential_kerrXiD hγ hR_lo hR_hi] at hpol; exact hpol.2.2

/-- Strict antitonicity of `kerrXiD γ` on `(1 / √(1 + γ²), γ⁻¹)`. -/
theorem strictAntiOn_kerrXiD {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (kerrXiD γ) (Set.Ioo (1 / Real.sqrt (1 + γ ^ 2)) γ⁻¹) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  have hR₁_pos : 0 < R₁ := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR₁.1
  have hpot : kerrMaxPotential γ (kerrXiD γ R₁) < kerrMaxPotential γ (kerrXiD γ R₂) := by
    rw [kerrMaxPotential_kerrXiD hγ hR₁.1 hR₁.2, kerrMaxPotential_kerrXiD hγ hR₂.1 hR₂.2]
    exact sq_lt_sq' (by linarith only [hR₁_pos, hlt]) hlt
  exact ((strictAntiOn_kerrMaxPotential hγ).lt_iff_gt
    (kerrCritXi_lt_kerrXiD hγ hR₁.1 hR₁.2) (kerrCritXi_lt_kerrXiD hγ hR₂.1 hR₂.2)).mp hpot

/-- Limit `ξ_d(R) → ξ_c` as `R → (γ⁻¹)⁻`. -/
theorem tendsto_kerrXiD_nhdsWithin_inv {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (kerrXiD γ) (𝓝[<] γ⁻¹) (𝓝 (kerrCritXi γ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let ξ₀ := kerrCritXi γ + ε / 2
  have hξ₀_gt : kerrCritXi γ < ξ₀ := by dsimp [ξ₀]; linarith only [hε]
  have hpol := kerrPolarToSpin_kerrMaxTheta hγ hξ₀_gt
  let R₀ := Real.sqrt (kerrMaxPotential γ ξ₀)
  have hmax_nn : 0 ≤ kerrMaxPotential γ ξ₀ := by
    rw [kerrMaxPotential_apply]; exact kerrPotential_nonneg _ _ _
  have hξ₀_eq : kerrXiD γ R₀ = ξ₀ :=
    (eq_kerrXiD_of_kerrMaxPotential_eq hγ hξ₀_gt (Real.sq_sqrt hmax_nn).symm).symm
  refine ⟨γ⁻¹ - R₀, sub_pos.mpr hpol.2.1, fun R hR_lt hdist ↦ ?_⟩
  have hR_lt' : R < γ⁻¹ := hR_lt
  have hR₀_lt : R₀ < R := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hR_lt')] at hdist; linarith only [hdist]
  have hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R := hpol.1.trans hR₀_lt
  have hxi_gt := kerrCritXi_lt_kerrXiD hγ hR_lo hR_lt'
  have hxi_lt : kerrXiD γ R < ξ₀ := by
    rw [← hξ₀_eq]; exact strictAntiOn_kerrXiD hγ ⟨hpol.1, hpol.2.1⟩ ⟨hR_lo, hR_lt'⟩ hR₀_lt
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxi_gt)]
  dsimp only [ξ₀] at hxi_lt; linarith only [hxi_lt, hε]

/-- Limit `ξ_d(R) → +∞` as `R → (1 / √(1 + γ²))⁺`. -/
theorem tendsto_kerrXiD_nhdsWithin_inv_sqrt {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (kerrXiD γ) (𝓝[>] (1 / Real.sqrt (1 + γ ^ 2))) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let ξ₀ := max (kerrCritXi γ + 1) M
  have hξ₀_gt : kerrCritXi γ < ξ₀ := by linarith only [le_max_left (kerrCritXi γ + 1) M]
  have hpol := kerrPolarToSpin_kerrMaxTheta hγ hξ₀_gt
  let R₀ := Real.sqrt (kerrMaxPotential γ ξ₀)
  have hmax_nn : 0 ≤ kerrMaxPotential γ ξ₀ := by
    rw [kerrMaxPotential_apply]; exact kerrPotential_nonneg _ _ _
  have hξ₀_eq : kerrXiD γ R₀ = ξ₀ :=
    (eq_kerrXiD_of_kerrMaxPotential_eq hγ hξ₀_gt (Real.sq_sqrt hmax_nn).symm).symm
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨R₀ - 1 / Real.sqrt (1 + γ ^ 2), sub_pos.mpr hpol.1, fun R hdist hR_gt ↦ ?_⟩
  have hR_gt' : 1 / Real.sqrt (1 + γ ^ 2) < R := hR_gt
  have hR_lt : R < R₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hR_gt')] at hdist; linarith only [hdist]
  have hxi_gt : ξ₀ < kerrXiD γ R := by
    rw [← hξ₀_eq]
    exact strictAntiOn_kerrXiD hγ ⟨hR_gt', hR_lt.trans hpol.2.1⟩ ⟨hpol.1, hpol.2.1⟩ hR_lt
  exact (le_max_right (kerrCritXi γ + 1) M).trans hxi_gt.le

end Papers.arxiv_2303_14493
