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

public import Papers.arxiv_2303_14493.KerrQuadrature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Escape Trajectories and Heteroclinic Spin Flows of the Kerr Dimer

WLOG `2πℤ` angular reduction for equatorial turning points, global energy conservation
`Z(τ)² + U_ξ(θ(τ)) = R²`, subcritical potential monotonicity on `(-∞, 2πm]` and shifted
higher-interval maxima, and the complete escape / heteroclinic-spin trajectory classifications for
Case (a) (`R > γ⁻¹`) and the escaping regimes of Case (b) (`1 / √(1 + γ²) < R < γ⁻¹`, namely
`ξ ≤ ξ_c`, `ξ > ξ_d(R)`, and `ξ_c < ξ < ξ_d(R)` with `θ₀ > θ^{(2)}(ξ)`) under standard Lean axioms.

## Main declarations

- `kerrPolarODE_shift_two_pi`, `kerrPolarODE_energy_of_turning`: WLOG `2πℤ` shift to `[0, 2π)` and
  turning-point energy conservation along polar ODE flows.
- `kerrPotential_strictAntiOn_Iic`, `kerrPotential_largeR_structure`: potential landscape across
  `(-∞, 2πm]` and `[2πℓ, 2π(ℓ+1))` for all `ξ : ℝ`.
- `kerrPolarSpinCurve`, `kerrLatitudinalFocus`, `KerrFocusToFocusFlow`: induced Bloch-sphere
  spin trajectories, latitudinal equilibria `\eqref{J1}`, and heteroclinic `S_- → S_+` flow.
- `kerrDimer_largeR_escape`: Case (a) (`R > γ⁻¹`) strictly lower-bounded escape speed
  `θ'(τ) > √(R² - γ⁻²)`, `θ(τ), η(τ) → +∞`, and focus-to-focus spin flow `S_- → S_+`.
- `kerrDimer_midR_escape_xi`, `kerrDimer_midR_escape_right`: Case (b) escaping and heteroclinic
  regimes (`ξ ≤ ξ_c`, `ξ > ξ_d(R)`, and `θ^{(2)}(ξ) < θ₀ < 2π` when `ξ > ξ_c`).
- `kerrDimer_largeR_escape_nonempty`, `kerrDimer_midR_escape_nonempty`,
  `kerrDimer_midR_escape_subcrit_nonempty`: joint non-vacuity witnesses for all escape regimes.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

- Section 3.4 (L797–961): WLOG `[0, 2π)` normalization (L820), Case (a) (`R > γ⁻¹`, L846–881),
  and Case (b) escape regimes (L906–911, L947–951).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. WLOG `2πℤ` Shift, Energy Conservation, and Shifted Potential Structure -/

/-- Shifting `θ` by `-2π k` (`k : ℤ`) preserves the Kerr polar ODE and the Bloch-sphere spin
trajectory `kerrPolarToSpin`, shifts the conserved integral `ξ` by `+2π k γ`, and allows
normalizing `θ 0` into `[0, 2π)`. -/
theorem kerrPolarODE_shift_two_pi {γ : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) :
    (∀ k : ℤ, let θ' := fun τ ↦ θ τ - 2 * Real.pi * k
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ' (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ' τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ' τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ' τ)).2 ^ 2)) τ) ∧
      (∀ τ : ℝ, kerrPolarToSpin γ (η τ) (θ' τ) = kerrPolarToSpin γ (η τ) (θ τ)) ∧
      kerrConservedXi γ (η 0) (θ' 0) = kerrConservedXi γ (η 0) (θ 0) + 2 * Real.pi * k * γ) ∧
    (∃ k : ℤ, θ 0 - 2 * Real.pi * k ∈ Set.Ico 0 (2 * Real.pi)) := by
  have hpol : ∀ k : ℤ, ∀ τ : ℝ,
      kerrPolarToSpin γ (η τ) (θ τ - 2 * Real.pi * k) = kerrPolarToSpin γ (η τ) (θ τ) := by
    intro k τ
    simp only [kerrPolarToSpin_apply]
    have hcos : Real.cos (θ τ - 2 * Real.pi * k) = Real.cos (θ τ) := by
      rw [show θ τ - 2 * Real.pi * k = θ τ + (-k : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]
    have hsin : Real.sin (θ τ - 2 * Real.pi * k) = Real.sin (θ τ) := by
      rw [show θ τ - 2 * Real.pi * k = θ τ + (-k : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    rw [hcos, hsin]
  refine ⟨fun k ↦ ⟨fun τ ↦ ⟨(hODE τ).1, ?_, ?_⟩, hpol k, ?_⟩, ?_⟩
  · simpa using (hODE τ).2.1.sub_const (2 * Real.pi * k)
  · simpa only [hpol k τ] using (hODE τ).2.2
  · simp only [kerrConservedXi_apply]; ring
  · let k : ℤ := ⌊θ 0 / (2 * Real.pi)⌋
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlo : 2 * Real.pi * k ≤ θ 0 := by
      rw [mul_comm]; exact (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hhi : θ 0 < 2 * Real.pi * (k + 1) := by
      rw [mul_comm]; exact (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    exact ⟨k, ⟨by linarith only [hlo], by linarith only [hhi]⟩⟩

/-- Global energy and radial conservation along any polar ODE solution starting at a turning
point `Z 0 = 0` with `θ 0 = θ₀`, `ξ = kerrConservedXi γ (η 0) θ₀`, and `U_ξ(θ₀) = R²`. -/
theorem kerrPolarODE_energy_of_turning {γ θ₀ R : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2) (τ : ℝ) :
    let ξ := kerrConservedXi γ (η 0) θ₀
    kerrConservedXi γ (η τ) (θ τ) = ξ ∧
    η τ = kerrEta γ ξ (θ τ) ∧
    (kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2 + Z τ ^ 2 =
      R ^ 2 ∧
    Z τ ^ 2 + kerrPotential γ ξ (θ τ) = R ^ 2 ∧
    kerrPotential γ ξ (θ τ) ≤ R ^ 2 := by
  intro ξ
  have hξ_eq : kerrConservedXi γ (η τ) (θ τ) = ξ := by
    dsimp only [ξ]; rw [← hθ0]
    exact kerrConservedXi_const isPreconnected_univ
      (fun t _ ↦ ⟨(hODE t).1.hasDerivWithinAt, (hODE t).2.1.hasDerivWithinAt⟩)
      (mem_univ 0) (mem_univ τ)
  have hη_eq : η τ = kerrEta γ ξ (θ τ) := by
    rw [← hξ_eq, kerrEta_kerrConservedXi]
  have hnorm0 : (kerrPolarToSpin γ (η 0) (θ 0)).1 ^ 2 + (kerrPolarToSpin γ (η 0) (θ 0)).2 ^ 2 +
      Z 0 ^ 2 = R ^ 2 := by
    have h := kerrPolar_radius_sq_eq_kerrPotential γ (η 0) (θ 0) (Z 0)
    simp only [hZ0, zero_pow two_ne_zero, add_zero, hθ0] at h ⊢
    exact h.trans hR0
  have hnorm : (kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2 +
      Z τ ^ 2 = R ^ 2 := by
    have hc := norm_sq_eq_of_kerrPolarODE hODE 0 τ
    dsimp only at hc
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc
    exact hc.trans hnorm0
  have hlaw : Z τ ^ 2 + kerrPotential γ ξ (θ τ) = R ^ 2 :=
    kerrPotential_energy_law hξ_eq hnorm
  exact ⟨hξ_eq, hη_eq, hnorm, hlaw, by linarith only [hlaw, sq_nonneg (Z τ)]⟩

private lemma two_pi_mul_le {a b : ℝ} (hab : a ≤ b) : 2 * Real.pi * a ≤ 2 * Real.pi * b :=
  mul_le_mul_of_nonneg_left hab (by positivity)

private lemma two_pi_mul_gamma_le {γ a b : ℝ} (hγ : 0 ≤ γ) (hab : a ≤ b) :
    2 * Real.pi * a * γ ≤ 2 * Real.pi * b * γ :=
  mul_le_mul_of_nonneg_right (two_pi_mul_le hab) hγ

/-- Strict decrease of `U_ξ` on the entire half-line `(-∞, 2π(m+1)]` whenever
`ξ + 2π m γ ≤ ξ_c` (`m : ℤ`). -/
theorem kerrPotential_strictAntiOn_Iic {γ ξ : ℝ} (hγ : 0 < γ) (m : ℤ)
    (hξ : ξ + 2 * Real.pi * m * γ ≤ kerrCritXi γ) :
    StrictAntiOn (kerrPotential γ ξ) (Set.Iic (2 * Real.pi * ((m + 1 : ℤ) : ℝ))) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hstep : ∀ (d : ℕ) (k : ℤ) (x y : ℝ), k + d ≤ m →
      2 * Real.pi * k ≤ x → x ≤ 2 * Real.pi * (k + 1) →
      2 * Real.pi * (k + d) ≤ y → y ≤ 2 * Real.pi * (k + d + 1) → x < y →
      kerrPotential γ ξ y < kerrPotential γ ξ x := by
    intro d
    induction d with
    | zero =>
      intro k x y hk hx₁ hx₂ hy₁ hy₂ hxy
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast (by linarith : k ≤ m)
      have hξk : ξ + 2 * Real.pi * k * γ ≤ kerrCritXi γ := by
        linarith only [hξ, two_pi_mul_gamma_le hγ.le hkm]
      have hanti := kerrPotential_strictAntiOn_Icc_int_of_le_critXi hγ k hξk
      push_cast at hy₁ hy₂
      exact hanti ⟨hx₁, hx₂⟩ ⟨by linarith only [hy₁], by linarith only [hy₂]⟩ hxy
    | succ d ih =>
      intro k x y hk hx₁ hx₂ hy₁ hy₂ hxy
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
      have hξk : ξ + 2 * Real.pi * k * γ ≤ kerrCritXi γ := by
        linarith only [hξ, two_pi_mul_gamma_le hγ.le hkm]
      have hanti := kerrPotential_strictAntiOn_Icc_int_of_le_critXi hγ k hξk
      set b : ℝ := 2 * Real.pi * (k + 1 : ℤ)
      have hb_mem : b ∈ Set.Icc (2 * Real.pi * k) (2 * Real.pi * (k + 1)) := by
        dsimp [b]; push_cast
        exact ⟨two_pi_mul_le (by linarith), le_rfl⟩
      have hx_le : kerrPotential γ ξ b ≤ kerrPotential γ ξ x := by
        rcases eq_or_lt_of_le hx₂ with rfl | hlt
        · exact le_of_eq (by dsimp [b]; push_cast; rfl)
        · exact (hanti ⟨hx₁, hx₂⟩ hb_mem (by dsimp [b]; push_cast; exact hlt)).le
      have hy_cast : 2 * Real.pi * (((k + 1 : ℤ) : ℝ) + (d : ℕ)) ≤ y := by
        push_cast at hy₁ ⊢; linarith only [hy₁]
      have hy_cast2 : y ≤ 2 * Real.pi * (((k + 1 : ℤ) : ℝ) + (d : ℕ) + 1) := by
        push_cast at hy₂ ⊢; linarith only [hy₂]
      have hb_le_y : b ≤ y := by
        have hle := two_pi_mul_le (show ((k + 1 : ℤ) : ℝ) ≤ ((k + 1 : ℤ) : ℝ) + (d : ℝ) from
          le_add_of_nonneg_right (Nat.cast_nonneg d))
        dsimp [b]; exact hle.trans hy_cast
      rcases eq_or_lt_of_le hb_le_y with rfl | hby
      · exact hanti ⟨hx₁, hx₂⟩ hb_mem (by dsimp [b] at hxy ⊢; push_cast at hxy ⊢; exact hxy)
      · have hy_lt := ih (k + 1) b y (by omega)
          (by dsimp [b]; push_cast; exact le_rfl)
          (by dsimp [b]; push_cast; exact two_pi_mul_le (by linarith))
          (by simpa only [Int.cast_add, Int.cast_one] using hy_cast)
          (by simpa only [Int.cast_add, Int.cast_one] using hy_cast2) hby
        exact hy_lt.trans_le hx_le
  intro x hx y hy hxy
  let k₁ : ℤ := ⌊x / (2 * Real.pi)⌋
  have hk₁_le : 2 * Real.pi * k₁ ≤ x ∧ x ≤ 2 * Real.pi * (k₁ + 1) :=
    ⟨by rw [mul_comm]; exact (le_div_iff₀ h2pi).mp (Int.floor_le _),
     by rw [mul_comm]; exact ((div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)).le⟩
  obtain ⟨k₂, hk₂_lo, hk₂_hi, hk₂_m⟩ :
      ∃ k₂ : ℤ, 2 * Real.pi * k₂ ≤ y ∧ y ≤ 2 * Real.pi * (k₂ + 1) ∧ k₂ ≤ m := by
    by_cases heq : y = 2 * Real.pi * ((m + 1 : ℤ) : ℝ)
    · rw [heq]
      refine ⟨m, two_pi_mul_le (by push_cast; linarith), by push_cast; exact le_rfl, le_rfl⟩
    · have hy_lt : y < 2 * Real.pi * ((m + 1 : ℤ) : ℝ) := lt_of_le_of_ne hy heq
      have hk₂_m : ⌊y / (2 * Real.pi)⌋ < m + 1 := Int.floor_lt.mpr (by
        rw [div_lt_iff₀ h2pi, mul_comm]; exact hy_lt)
      refine ⟨⌊y / (2 * Real.pi)⌋,
        by rw [mul_comm]; exact (le_div_iff₀ h2pi).mp (Int.floor_le _),
        by rw [mul_comm]; exact ((div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)).le,
        by omega⟩
  have hk_le : k₁ ≤ k₂ := by
    by_contra! hgt
    have hk_ge : (k₂ + 1 : ℝ) ≤ k₁ := by exact_mod_cast (by omega : k₂ + 1 ≤ k₁)
    have hmul := two_pi_mul_le hk_ge
    linarith only [hk₂_hi, hk₁_le.1, hmul, hxy]
  let d : ℕ := (k₂ - k₁).toNat
  have hd : k₁ + (d : ℤ) = k₂ := by omega
  refine hstep d k₁ x y (by omega) hk₁_le.1 hk₁_le.2 ?_ ?_ hxy
  · convert hk₂_lo using 2; push_cast [← hd]; ring
  · convert hk₂_hi using 2; push_cast [← hd]; ring

private lemma exists_minShift_critXi {γ : ℝ} (hγ : 0 < γ) (ξ : ℝ) :
    ∃ m : ℕ, kerrCritXi γ < ξ + 2 * Real.pi * m * γ ∧
      (0 < m → ξ + 2 * Real.pi * (m - 1 : ℕ) * γ ≤ kerrCritXi γ) := by
  classical
  have hstep_pos : 0 < 2 * Real.pi * γ := by positivity
  have hex : ∃ n : ℕ, kerrCritXi γ < ξ + 2 * Real.pi * n * γ := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((kerrCritXi γ - ξ) / (2 * Real.pi * γ))
    refine ⟨n, ?_⟩
    have := (div_lt_iff₀ hstep_pos).mp hn
    linarith only [this]
  let m := Nat.find hex
  refine ⟨m, Nat.find_spec hex, fun hm ↦ ?_⟩
  have hnot := Nat.find_min hex (Nat.sub_lt hm zero_lt_one)
  exact not_lt.mp hnot

/-- Higher-interval potential bound: if `ξ + 2π ℓ₁ γ > ξ_c`, `U_ξ(2π ℓ₁) ≤ M`, and every shifted
barrier height `kerrMaxPotential γ (ξ + 2πℓγ) ≤ M` for `ℓ ≥ ℓ₁`, then `U_ξ(θ) ≤ M` for all
`θ ≥ 2π ℓ₁`. -/
private lemma kerrPotential_le_of_ge_two_pi_mul {γ ξ M : ℝ} (hγ : 0 < γ) (ℓ₁ : ℕ)
    (hξ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ₁ * γ)
    (hinit : kerrPotential γ ξ (2 * Real.pi * ℓ₁) ≤ M)
    (hmax : ∀ ℓ : ℕ, ℓ₁ ≤ ℓ → kerrMaxPotential γ (ξ + 2 * Real.pi * ℓ * γ) ≤ M) :
    ∀ θ : ℝ, 2 * Real.pi * ℓ₁ ≤ θ → kerrPotential γ ξ θ ≤ M := by
  have hstep : ∀ d : ℕ,
      kerrPotential γ ξ (2 * Real.pi * ((ℓ₁ + d : ℕ) : ℝ)) ≤ M ∧
      ∀ θ ∈ Set.Icc (2 * Real.pi * ((ℓ₁ + d : ℕ) : ℝ))
          (2 * Real.pi * ((ℓ₁ + d + 1 : ℕ) : ℝ)),
        kerrPotential γ ξ θ ≤ M := by
    intro d
    induction d with
    | zero =>
      have hξ0 : kerrCritXi γ < ξ + 2 * Real.pi * ((ℓ₁ + 0 : ℕ) : ℝ) * γ := by simpa using hξ
      have hex := kerrExtremaN_on_Ico hγ ℓ₁ hξ0
      have hM0 : kerrPotential γ ξ (kerrMaxThetaN γ ξ ℓ₁) ≤ M := by
        rw [kerrMaxThetaN_apply, kerrPotential_add_two_pi_mul_nat, ← kerrMaxPotential_apply]
        exact hmax ℓ₁ le_rfl
      have hinit' : kerrPotential γ ξ (2 * Real.pi * ((ℓ₁ + 0 : ℕ) : ℝ)) ≤ M := by
        simpa using hinit
      refine ⟨hinit', fun θ hθ ↦ ?_⟩
      have hθ1 : 2 * Real.pi * ℓ₁ ≤ θ := by simpa using hθ.1
      have hθ2 : θ ≤ 2 * Real.pi * ((ℓ₁ + 1 : ℕ) : ℝ) := by simpa using hθ.2
      rcases le_total θ (kerrMinThetaN γ ξ ℓ₁) with hle1 | hge1
      · exact (hex.2.2.2.2.1.antitoneOn ⟨le_rfl, hex.1.le⟩ ⟨hθ1, hle1⟩ hθ1).trans hinit
      · rcases le_total θ (kerrMaxThetaN γ ξ ℓ₁) with hle2 | hge2
        · exact (hex.2.2.2.2.2.1.monotoneOn ⟨hge1, hle2⟩ ⟨hex.2.1.le, le_rfl⟩ hle2).trans hM0
        · exact (hex.2.2.2.2.2.2.1.antitoneOn ⟨le_rfl, hex.2.2.1.le⟩ ⟨hge2, hθ2⟩ hge2).trans hM0
    | succ d ih =>
      have hξd : kerrCritXi γ < ξ + 2 * Real.pi * ((ℓ₁ + (d + 1) : ℕ) : ℝ) * γ := by
        have hle : (ℓ₁ : ℝ) ≤ ((ℓ₁ + (d + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_right ℓ₁ (d + 1)
        linarith only [hξ, two_pi_mul_gamma_le hγ.le hle]
      have hex := kerrExtremaN_on_Ico hγ (ℓ₁ + (d + 1)) hξd
      have hbd_end : kerrPotential γ ξ (2 * Real.pi * ((ℓ₁ + (d + 1) : ℕ) : ℝ)) ≤ M := by
        have hmem : (2 * Real.pi * ((ℓ₁ + (d + 1) : ℕ) : ℝ)) ∈
            Set.Icc (2 * Real.pi * ((ℓ₁ + d : ℕ) : ℝ))
              (2 * Real.pi * ((ℓ₁ + d + 1 : ℕ) : ℝ)) :=
          ⟨two_pi_mul_le (by push_cast; linarith), le_rfl⟩
        exact ih.2 _ hmem
      have hMd : kerrPotential γ ξ (kerrMaxThetaN γ ξ (ℓ₁ + (d + 1))) ≤ M := by
        rw [kerrMaxThetaN_apply, kerrPotential_add_two_pi_mul_nat, ← kerrMaxPotential_apply]
        exact hmax (ℓ₁ + (d + 1)) (Nat.le_add_right _ _)
      refine ⟨hbd_end, fun θ hθ ↦ ?_⟩
      rcases le_total θ (kerrMinThetaN γ ξ (ℓ₁ + (d + 1))) with hle1 | hge1
      · have hle := hex.2.2.2.2.1.antitoneOn ⟨le_rfl, hex.1.le⟩ ⟨hθ.1, hle1⟩ hθ.1
        exact hle.trans hbd_end
      · rcases le_total θ (kerrMaxThetaN γ ξ (ℓ₁ + (d + 1))) with hle2 | hge2
        · have hle := hex.2.2.2.2.2.1.monotoneOn ⟨hge1, hle2⟩ ⟨hex.2.1.le, le_rfl⟩ hle2
          exact hle.trans hMd
        · have hle := hex.2.2.2.2.2.2.1.antitoneOn ⟨le_rfl, hex.2.2.1.le⟩ ⟨hge2, hθ.2⟩ hge2
          exact hle.trans hMd
  intro θ hθ
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℕ := Nat.floor (θ / (2 * Real.pi))
  have hk_ge : ℓ₁ ≤ k := Nat.le_floor ((le_div_iff₀ h2pi).mpr (by rw [mul_comm]; exact hθ))
  have hk_lo : 2 * Real.pi * (k : ℝ) ≤ θ := by
    have hθ_nn : 0 ≤ θ :=
      (mul_nonneg (by positivity) (Nat.cast_nonneg ℓ₁)).trans hθ
    rw [mul_comm]
    exact (le_div_iff₀ h2pi).mp (Nat.floor_le (div_nonneg hθ_nn h2pi.le))
  have hk_hi : θ ≤ 2 * Real.pi * ((k + 1 : ℕ) : ℝ) := by
    rw [mul_comm]; push_cast
    exact ((div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one (θ / (2 * Real.pi)))).le
  let d := k - ℓ₁
  have hd : ℓ₁ + d = k := Nat.add_sub_of_le hk_ge
  exact (hstep d).2 θ ⟨by rw [hd]; exact hk_lo, by rw [hd]; exact hk_hi⟩

/-- Potential structure for arbitrary `ξ : ℝ` (`0 < γ`, L847–857):
- If `ξ > ξ_c`, `U_ξ` has local extrema `(θ^{(2ℓ+1)}(ξ), θ^{(2ℓ+2)}(ξ))` in every `[2πℓ, 2π(ℓ+1))`
  with all maxima `< γ⁻²`.
- If `ξ ≤ ξ_c`, there exists `m ≥ 1` (`ξ_c - 2πγ m < ξ ≤ ξ_c - 2πγ(m - 1)`) such that `U_ξ` is
  strictly decreasing on `(-∞, 2π m]`, has local extrema in `[2πℓ, 2π(ℓ+1))` for all `ℓ ≥ m`,
  and every local maximum satisfies `U_ξ(θ^{(2ℓ+2)}(ξ)) < γ⁻²`. -/
theorem kerrPotential_largeR_structure {γ : ℝ} (hγ : 0 < γ) (ξ : ℝ) :
    (kerrCritXi γ < ξ → ∀ ℓ : ℕ,
      2 * Real.pi * ℓ < kerrMinThetaN γ ξ ℓ ∧
      kerrMinThetaN γ ξ ℓ < kerrMaxThetaN γ ξ ℓ ∧
      kerrMaxThetaN γ ξ ℓ < 2 * Real.pi * (ℓ + 1 : ℕ) ∧
      kerrPotential γ ξ (kerrMaxThetaN γ ξ ℓ) < 1 / γ ^ 2) ∧
    (ξ ≤ kerrCritXi γ → ∃ m : ℕ, 0 < m ∧
      kerrCritXi γ - 2 * Real.pi * m * γ < ξ ∧
      ξ ≤ kerrCritXi γ - 2 * Real.pi * (m - 1 : ℕ) * γ ∧
      StrictAntiOn (kerrPotential γ ξ) (Set.Iic (2 * Real.pi * m)) ∧
      ∀ ℓ : ℕ, m ≤ ℓ →
        2 * Real.pi * ℓ < kerrMinThetaN γ ξ ℓ ∧
        kerrMinThetaN γ ξ ℓ < kerrMaxThetaN γ ξ ℓ ∧
        kerrMaxThetaN γ ξ ℓ < 2 * Real.pi * (ℓ + 1 : ℕ) ∧
        kerrPotential γ ξ (kerrMaxThetaN γ ξ ℓ) < 1 / γ ^ 2) := by
  have hmax_lt : ∀ ℓ : ℕ, kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ →
      kerrPotential γ ξ (kerrMaxThetaN γ ξ ℓ) < 1 / γ ^ 2 := fun ℓ hξℓ ↦ by
    rw [kerrMaxThetaN_apply, kerrPotential_add_two_pi_mul_nat, ← kerrMaxPotential_apply]
    exact (inv_one_add_sq_lt_kerrMaxPotential hγ hξℓ).2
  refine ⟨fun hξ ℓ ↦ ?_, fun hξ_le ↦ ?_⟩
  · have hnn : 0 ≤ 2 * Real.pi * ℓ * γ := by positivity
    have hξℓ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ := by linarith only [hξ, hnn]
    have hex := kerrExtremaN_on_Ico hγ ℓ hξℓ
    exact ⟨hex.1, hex.2.1, hex.2.2.1, hmax_lt ℓ hξℓ⟩
  · obtain ⟨m, hm_gt, hm_le⟩ := exists_minShift_critXi hγ ξ
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hm_gt
      linarith only [hm_gt, hξ_le]
    have hanti := kerrPotential_strictAntiOn_Iic hγ ((m : ℤ) - 1) (by
      have h := hm_le hm_pos
      have hcast : (((m : ℤ) - 1 : ℤ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub hm_pos, Nat.cast_one]
      rwa [hcast])
    refine ⟨m, hm_pos, by linarith only [hm_gt], by linarith only [hm_le hm_pos], ?_, fun ℓ hℓ ↦ ?_⟩
    · convert hanti using 2
      congr 2; push_cast; ring
    · have hle : (m : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hξℓ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ := by
        linarith only [hm_gt, two_pi_mul_gamma_le hγ.le hle]
      have hex := kerrExtremaN_on_Ico hγ ℓ hξℓ
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hmax_lt ℓ hξℓ⟩

/-! ### 2. Unified Escape & Heteroclinic Spin Flow Engine -/

/-- Bloch-sphere spin trajectory induced by a polar trajectory `(η, θ, Z)`. -/
noncomputable def kerrPolarSpinCurve (γ : ℝ) (η θ Z : ℝ → ℝ) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(kerrPolarToSpin γ (η τ) (θ τ)).1, (kerrPolarToSpin γ (η τ) (θ τ)).2, Z τ]

theorem kerrPolarSpinCurve_def :
    kerrPolarSpinCurve = fun γ η θ Z τ ↦
      !₂[(kerrPolarToSpin γ (η τ) (θ τ)).1, (kerrPolarToSpin γ (η τ) (θ τ)).2, Z τ] := by rfl

@[simp]
theorem kerrPolarSpinCurve_apply (γ : ℝ) (η θ Z : ℝ → ℝ) (τ : ℝ) :
    kerrPolarSpinCurve γ η θ Z τ =
      !₂[(kerrPolarToSpin γ (η τ) (θ τ)).1, (kerrPolarToSpin γ (η τ) (θ τ)).2, Z τ] := by rfl

/-- Latitudinal fixed point `\eqref{J1}` on `‖S‖ = R` with vertical sign `s`. -/
noncomputable def kerrLatitudinalFocus (γ R s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), s * Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))]

theorem kerrLatitudinalFocus_def :
    kerrLatitudinalFocus = fun γ R s ↦
      !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), s * Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))] := by
  rfl

@[simp]
theorem kerrLatitudinalFocus_apply (γ R s : ℝ) :
    kerrLatitudinalFocus γ R s =
      !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), s * Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2))] := by
  rfl

/-- Focus-to-focus heteroclinic Bloch-sphere flow: `S = kerrPolarSpinCurve γ η θ Z` solves
`kerrSpinVF γ R` on `‖S‖ = R` and connects `S_-` (`τ → -∞`) to `S_+` (`τ → +∞`) of `\eqref{J1}`. -/
def KerrFocusToFocusFlow (γ R : ℝ) (η θ Z : ℝ → ℝ) : Prop :=
  let S := kerrPolarSpinCurve γ η θ Z
  IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧
  (∀ τ : ℝ, ‖S τ‖ = R) ∧
  Tendsto S atTop (𝓝 (kerrLatitudinalFocus γ R 1)) ∧
  Tendsto S atBot (𝓝 (kerrLatitudinalFocus γ R (-1)))

theorem kerrFocusToFocusFlow_def :
    KerrFocusToFocusFlow = fun γ R η θ Z ↦
      let S := kerrPolarSpinCurve γ η θ Z
      IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧
      (∀ τ : ℝ, ‖S τ‖ = R) ∧
      Tendsto S atTop (𝓝 (kerrLatitudinalFocus γ R 1)) ∧
      Tendsto S atBot (𝓝 (kerrLatitudinalFocus γ R (-1))) := by rfl

@[simp]
theorem kerrFocusToFocusFlow_iff (γ R : ℝ) (η θ Z : ℝ → ℝ) :
    KerrFocusToFocusFlow γ R η θ Z ↔
      let S := kerrPolarSpinCurve γ η θ Z
      IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧
      (∀ τ : ℝ, ‖S τ‖ = R) ∧
      Tendsto S atTop (𝓝 (kerrLatitudinalFocus γ R 1)) ∧
      Tendsto S atBot (𝓝 (kerrLatitudinalFocus γ R (-1))) := by rfl

private lemma kerrPolarODE_escape_of_potential_lt {γ θ₀ θ_thr M R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR : 0 < R)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2)
    (hderiv0 : deriv (kerrPotential γ (kerrConservedXi γ (η 0) θ₀)) θ₀ < 0)
    (hM_lt : M < R ^ 2)
    (hIoo : ∀ θ' ∈ Set.Ioo θ₀ θ_thr, kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ' < R ^ 2)
    (hGe : ∀ θ' : ℝ, θ_thr ≤ θ' → kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ' ≤ M) :
    (∀ τ : ℝ, 0 < τ → 0 < Z τ) ∧
    (∀ τ : ℝ, τ < 0 → Z τ < 0) ∧
    StrictMonoOn θ (Set.Ici 0) ∧
    (∃ τ_thr : ℝ, 0 ≤ τ_thr ∧
      ∀ τ : ℝ, τ_thr ≤ τ → θ_thr ≤ θ τ ∧ Real.sqrt (R ^ 2 - M) ≤ deriv θ τ) ∧
    Tendsto θ atTop atTop ∧ Tendsto η atTop atTop ∧
    Tendsto θ atBot atTop ∧ Tendsto η atBot atTop ∧
    KerrFocusToFocusFlow γ R η θ Z := by
  set ξ := kerrConservedXi γ (η 0) θ₀
  have hθ_lt_thr : θ₀ < θ_thr := by
    by_contra! hle
    have := hGe θ₀ hle
    linarith only [this, hR0, hM_lt]
  have hpot_all : ∀ θ' : ℝ, θ₀ < θ' → kerrPotential γ ξ θ' < R ^ 2 := fun θ' hθ' ↦ by
    rcases lt_or_ge θ' θ_thr with hlt | hge
    · exact hIoo θ' ⟨hθ', hlt⟩
    · exact (hGe θ' hge).trans_lt hM_lt
  have hZ_cont : Continuous Z := fun_cont_of_hasDerivAt (fun t ↦ (hODE t).2.2)
  have hθ_cont : Continuous θ := fun_cont_of_hasDerivAt (fun t ↦ (hODE t).2.1)
  have hZ_pos : ∀ τ : ℝ, 0 < τ → 0 < Z τ := by
    intro τ hτ
    by_contra! hle
    obtain ⟨δ, hδ_pos, hδ⟩ := (kerrPolarODE_emerge_hemisphere hODE hZ0 hθ0).1 hderiv0 |>.2
    let A := {t : ℝ | 0 < t ∧ Z t ≤ 0}
    have hA_ne : A.Nonempty := ⟨τ, hτ, hle⟩
    have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1.le⟩
    let τ₁ := sInf A
    have hτ₁_pos : 0 < τ₁ := by
      have hle_δ : min (δ / 2) τ ≤ τ₁ := le_csInf hA_ne fun t ht ↦ by
        by_contra! hlt
        have hmem : t ∈ Ioo 0 δ :=
          ⟨ht.1, hlt.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)⟩
        linarith only [(hδ t hmem).1, ht.2]
      exact (lt_min (half_pos hδ_pos) hτ).trans_le hle_δ
    have hZ_pos_lt : ∀ t ∈ Ioo 0 τ₁, 0 < Z t := fun t ht ↦ by
      by_contra! hzt
      exact (csInf_le hA_bdd ⟨ht.1, hzt⟩).not_gt ht.2
    have hZ_τ₁ : Z τ₁ = 0 := by
      have hle0 : Z τ₁ ≤ 0 := by
        by_contra! hgt
        obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hZ_cont.continuousAt (Z τ₁ / 2)
          (half_pos hgt)
        have hlt_sInf : ∃ t ∈ A, t < τ₁ + ε :=
          exists_lt_of_csInf_lt hA_ne (by linarith only [hε_pos])
        obtain ⟨t, htA, ht_lt⟩ := hlt_sInf
        have ht_ge : τ₁ ≤ t := csInf_le hA_bdd htA
        have hdist := hε (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith only [ht_lt])
        rw [Real.dist_eq, abs_lt] at hdist
        linarith only [hdist.1, htA.2, hgt]
      have hge0 : 0 ≤ Z τ₁ := ge_of_tendsto (hZ_cont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[<] τ₁ ≤ 𝓝 τ₁)) (by
          filter_upwards [Ioo_mem_nhdsLT hτ₁_pos] with t ht
          exact (hZ_pos_lt t ht).le)
      linarith only [hle0, hge0]
    have hθ_mono : StrictMonoOn θ (Icc 0 τ₁) := strictMonoOn_of_deriv_pos (convex_Icc 0 τ₁)
      hθ_cont.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hODE t).2.1.deriv]; exact hZ_pos_lt t ht
    have hθ_gt : θ₀ < θ τ₁ := hθ0 ▸ hθ_mono ⟨le_rfl, hτ₁_pos.le⟩ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos
    have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ₁).2.2.2.1
    rw [hZ_τ₁, zero_pow two_ne_zero, zero_add] at hlaw
    exact (hpot_all (θ τ₁) hθ_gt).ne hlaw
  have hZ_neg : ∀ τ : ℝ, τ < 0 → Z τ < 0 := fun τ hτ ↦ by
    have hrev := (kerrPolarODE_time_reversal hODE hZ0 (-τ)).2.2
    simp only [neg_neg] at hrev
    have hpos := hZ_pos (-τ) (neg_pos.mpr hτ)
    linarith only [hrev, hpos]
  have hθ_mono : StrictMonoOn θ (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    hθ_cont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hODE t).2.1.deriv]; exact hZ_pos t ht
  have hθ_reach : ∃ τ_thr : ℝ, 0 ≤ τ_thr ∧ θ_thr ≤ θ τ_thr := by
    by_contra! hlt_all
    have hbdd : BddAbove (θ '' Ici 0) := ⟨θ_thr, by rintro _ ⟨t, ht, rfl⟩; exact (hlt_all t ht).le⟩
    let L := sSup (θ '' Ici 0)
    have hθ0_le : θ 0 < θ 1 := hθ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
    have hθ1_le_L : θ 1 ≤ L := le_csSup hbdd ⟨1, zero_le_one, rfl⟩
    have hL_gt : θ₀ < L := hθ0 ▸ hθ0_le.trans_le hθ1_le_L
    have hL_le : L ≤ θ_thr := csSup_le ⟨θ 0, 0, le_rfl, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact (hlt_all t ht).le)
    have hpot_L : kerrPotential γ ξ L < R ^ 2 := hpot_all L hL_gt
    set c := Real.sqrt (R ^ 2 - kerrPotential γ ξ L)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr hpot_L)
    have hZ_cont_lim : ContinuousAt (fun x ↦ Real.sqrt (R ^ 2 - kerrPotential γ ξ x)) L :=
      (continuous_const.sub (contDiff_kerrPotential γ ξ).continuous).sqrt.continuousAt
    have hZ_ev := hZ_cont_lim.tendsto.eventually
      (Ioi_mem_nhds (by linarith only [hc_pos] : c / 2 < c))
    rw [Metric.eventually_nhds_iff] at hZ_ev
    obtain ⟨ε, hε_pos, hε⟩ := hZ_ev
    have hL_approx : ∃ t ∈ Ici (0 : ℝ), L - ε < θ t := by
      have hne_set : (θ '' Ici 0).Nonempty := ⟨θ 0, 0, le_rfl, rfl⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup hne_set (by linarith only [hε_pos] : L - ε < L)
      exact ⟨t, ht, hlt⟩
    obtain ⟨t₀, ht₀, ht₀_gt⟩ := hL_approx
    have hZ_ge : ∀ t ≥ t₀, c / 2 ≤ deriv θ t := fun t ht ↦ by
      have ht_ici : t ∈ Ici (0 : ℝ) := ht₀.trans ht
      have hle_L : θ t ≤ L := le_csSup hbdd ⟨t, ht_ici, rfl⟩
      have hge_t₀ : θ t₀ ≤ θ t := hθ_mono.monotoneOn ht₀ ht_ici ht
      have hdist : dist (θ t) L < ε := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_L)]; linarith only [ht₀_gt, hge_t₀]
      have hsqrt_gt := hε hdist
      have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 t).2.2.2.1
      have hpos_t : 0 ≤ Z t := by
        rcases eq_or_lt_of_le ht_ici with rfl | hpos
        · rw [hZ0]
        · exact (hZ_pos t hpos).le
      have hZ_eq : deriv θ t = Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t)) := by
        rw [(hODE t).2.1.deriv,
          show R ^ 2 - kerrPotential γ ξ (θ t) = Z t ^ 2 by linarith only [hlaw],
          Real.sqrt_sq hpos_t]
      rw [hZ_eq]; exact hsqrt_gt.le
    let t₁ := t₀ + 4 * (L - θ t₀ + 1) / c
    have hL_ge : θ t₀ ≤ L := le_csSup hbdd ⟨t₀, ht₀, rfl⟩
    have ht₁_gt : t₀ < t₁ := by
      dsimp [t₁]; linarith [div_pos (by linarith : 0 < 4 * (L - θ t₀ + 1)) hc_pos]
    obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope θ Z ht₁_gt
      hθ_cont.continuousOn (fun t _ ↦ (hODE t).2.1)
    have hZ_u : c / 2 ≤ deriv θ u := hZ_ge u hu.1.le
    rw [(hODE u).2.1.deriv] at hZ_u
    have hθ_gt_L : L < θ t₁ := by
      rw [eq_div_iff (sub_pos.mpr ht₁_gt).ne'] at hslope
      have hmul := mul_le_mul_of_nonneg_right hZ_u (sub_pos.mpr ht₁_gt).le
      have hcalc : (c / 2) * (t₁ - t₀) = 2 * (L - θ t₀ + 1) := by
        dsimp [t₁]; field_simp [hc_pos.ne']; ring
      linarith only [hslope, hmul, hcalc, hL_ge]
    exact absurd (le_csSup hbdd ⟨t₁, ht₀.trans ht₁_gt.le, rfl⟩) (not_le.mpr hθ_gt_L)
  obtain ⟨τ_thr, hτ_thr_nn, hτ_thr_ge⟩ := hθ_reach
  have hθ_vel : ∀ τ : ℝ, τ_thr ≤ τ → θ_thr ≤ θ τ ∧ Real.sqrt (R ^ 2 - M) ≤ deriv θ τ := by
    intro τ hτ
    have hθ_ge : θ_thr ≤ θ τ :=
      hτ_thr_ge.trans (hθ_mono.monotoneOn hτ_thr_nn (hτ_thr_nn.trans hτ) hτ)
    have hpot_le : kerrPotential γ ξ (θ τ) ≤ M := hGe (θ τ) hθ_ge
    have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ).2.2.2.1
    have hpos_τ : 0 ≤ Z τ := by
      rcases eq_or_lt_of_le (hτ_thr_nn.trans hτ) with rfl | hpos
      · rw [hZ0]
      · exact (hZ_pos τ hpos).le
    rw [(hODE τ).2.1.deriv]
    refine ⟨hθ_ge, ?_⟩
    rw [← Real.sqrt_sq hpos_τ]
    exact Real.sqrt_le_sqrt (by linarith only [hlaw, hpot_le])
  set c₀ := Real.sqrt (R ^ 2 - M)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (sub_pos.mpr hM_lt)
  have hθ_top : Tendsto θ atTop atTop := by
    have hmono_ev : ∀ᶠ τ in atTop, θ τ_thr + c₀ * (τ - τ_thr) ≤ θ τ := by
      filter_upwards [eventually_gt_atTop τ_thr] with τ hτ
      obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope θ Z hτ
        hθ_cont.continuousOn (fun t _ ↦ (hODE t).2.1)
      have hZ_u : c₀ ≤ deriv θ u := (hθ_vel u hu.1.le).2
      rw [(hODE u).2.1.deriv] at hZ_u
      rw [eq_div_iff (sub_pos.mpr hτ).ne'] at hslope
      have hmul := mul_le_mul_of_nonneg_right hZ_u (sub_pos.mpr hτ).le
      linarith only [hslope, hmul]
    have hlin : Tendsto (fun τ ↦ θ τ_thr + c₀ * (τ - τ_thr)) atTop atTop := by
      have hsub : Tendsto (fun τ ↦ τ - τ_thr) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + τ_thr, fun _ ha ↦ by linarith⟩
      have hmul : Tendsto (fun τ ↦ c₀ * (τ - τ_thr)) atTop atTop :=
        Tendsto.const_mul_atTop hc₀_pos hsub
      simpa only [add_comm (θ τ_thr)] using hmul.atTop_add (tendsto_const_nhds (x := θ τ_thr))
    exact tendsto_atTop_mono' atTop hmono_ev hlin
  have hη_top : Tendsto η atTop atTop := by
    have hη_eq : η = fun τ ↦ γ * (θ τ + kerrBeta γ) + ξ := funext fun τ ↦ by
      rw [(kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ).2.1, kerrEta_apply]
    rw [hη_eq]
    exact (Tendsto.const_mul_atTop hγ (hθ_top.atTop_add tendsto_const_nhds)).atTop_add
      tendsto_const_nhds
  have hθ_bot : Tendsto θ atBot atTop := by
    have heq : θ = fun τ ↦ θ (-τ) :=
      funext fun τ ↦ (kerrPolarODE_time_reversal hODE hZ0 τ).2.1.symm
    rw [heq]
    exact hθ_top.comp tendsto_neg_atBot_atTop
  have hη_bot : Tendsto η atBot atTop := by
    have heq : η = fun τ ↦ η (-τ) :=
      funext fun τ ↦ (kerrPolarODE_time_reversal hODE hZ0 τ).1.symm
    rw [heq]
    exact hη_top.comp tendsto_neg_atBot_atTop
  let S : ℝ → EuclideanSpace ℝ (Fin 3) := kerrPolarSpinCurve γ η θ Z
  have hS_curve : IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) := fun τ ↦ by
    change HasDerivAt (fun s ↦ !₂[(kerrPolarToSpin γ (η s) (θ s)).1,
      (kerrPolarToSpin γ (η s) (θ s)).2, Z s]) _ τ
    exact (hasDerivAt_kerrPolarToSpin (hODE τ).1 (hODE τ).2.1 (hODE τ).2.2).2
      (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ).2.2.1
  have hS_norm : ∀ τ : ℝ, ‖S τ‖ = R := fun τ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ).2.2.1
  have hX_top : Tendsto (fun τ ↦ S τ 0) atTop (𝓝 (1 / (1 + γ ^ 2))) := by
    have h0 : Tendsto (fun τ ↦ Real.exp (-η τ) * Real.cos (θ τ)) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_bounded hη_top fun τ ↦ Real.abs_cos_le_one _
    simpa [S, kerrPolarSpinCurve_apply, kerrPolarToSpin_apply] using tendsto_const_nhds.add h0
  have hY_top : Tendsto (fun τ ↦ S τ 1) atTop (𝓝 (-γ / (1 + γ ^ 2))) := by
    have h0 : Tendsto (fun τ ↦ Real.exp (-η τ) * Real.sin (θ τ)) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_bounded hη_top fun τ ↦ Real.abs_sin_le_one _
    simpa [S, kerrPolarSpinCurve_apply, kerrPolarToSpin_apply] using tendsto_const_nhds.add h0
  have hZ_top : Tendsto (fun τ ↦ S τ 2) atTop (𝓝 (Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2)))) := by
    have hU_top : Tendsto (fun τ ↦ kerrPotential γ ξ (θ τ)) atTop (𝓝 (1 / (1 + γ ^ 2))) := by
      have hrew : (fun τ ↦ kerrPotential γ ξ (θ τ)) = fun τ ↦ 1 / (1 + γ ^ 2) +
          Real.exp (-2 * η τ) +
          Real.exp (-η τ) * (2 * Real.cos (θ τ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2)) :=
        funext fun τ ↦ by
          have hη_τ := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ).2.1
          rw [kerrPotential_apply, ← hη_τ]; ring
      rw [hrew]
      have he2 : Tendsto (fun τ ↦ Real.exp (-2 * η τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) hη_top)
      have hterm : Tendsto (fun τ ↦ Real.exp (-η τ) *
          (2 * Real.cos (θ τ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2))) atTop (𝓝 0) := by
        refine tendsto_exp_neg_mul_bounded (C := 2 / Real.sqrt (1 + γ ^ 2)) hη_top fun τ ↦ ?_
        rw [abs_div, abs_mul, abs_two, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right zero_le_two (Real.abs_cos_le_one _)) (by positivity)
      simpa using (tendsto_const_nhds.add he2).add hterm
    have hZsq_top : Tendsto (fun τ ↦ Z τ ^ 2) atTop (𝓝 (R ^ 2 - 1 / (1 + γ ^ 2))) := by
      have hrew : (fun τ ↦ Z τ ^ 2) = fun τ ↦ R ^ 2 - kerrPotential γ ξ (θ τ) := funext fun τ ↦ by
        have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ).2.2.2.1
        linarith only [hlaw]
      rw [hrew]
      exact tendsto_const_nhds.sub hU_top
    have hsqrt_top := Real.continuous_sqrt.continuousAt.tendsto.comp hZsq_top
    refine hsqrt_top.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    change Real.sqrt (Z τ ^ 2) = S τ 2
    rw [Real.sqrt_sq (hZ_pos τ hτ).le]; rfl
  have hS_top : Tendsto S atTop (𝓝 (kerrLatitudinalFocus γ R 1)) := by
    rw [kerrLatitudinalFocus_apply, one_mul]
    exact tendsto_vec3 hX_top hY_top hZ_top
  have hS_bot : Tendsto S atBot (𝓝 (kerrLatitudinalFocus γ R (-1))) := by
    have h0 : Tendsto (fun τ ↦ S τ 0) atBot (𝓝 (1 / (1 + γ ^ 2))) := by
      have heq : (fun τ ↦ S τ 0) = fun τ ↦ S (-τ) 0 := funext fun τ ↦ by
        have hr := kerrPolarODE_time_reversal hODE hZ0 τ
        change (kerrPolarToSpin γ (η τ) (θ τ)).1 = (kerrPolarToSpin γ (η (-τ)) (θ (-τ))).1
        rw [hr.1, hr.2.1]
      rw [heq]; exact hX_top.comp tendsto_neg_atBot_atTop
    have h1 : Tendsto (fun τ ↦ S τ 1) atBot (𝓝 (-γ / (1 + γ ^ 2))) := by
      have heq : (fun τ ↦ S τ 1) = fun τ ↦ S (-τ) 1 := funext fun τ ↦ by
        have hr := kerrPolarODE_time_reversal hODE hZ0 τ
        change (kerrPolarToSpin γ (η τ) (θ τ)).2 = (kerrPolarToSpin γ (η (-τ)) (θ (-τ))).2
        rw [hr.1, hr.2.1]
      rw [heq]; exact hY_top.comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun τ ↦ S τ 2) atBot (𝓝 (-Real.sqrt (R ^ 2 - 1 / (1 + γ ^ 2)))) := by
      have heq : (fun τ ↦ S τ 2) = fun τ ↦ -S (-τ) 2 := funext fun τ ↦ by
        have hr := kerrPolarODE_time_reversal hODE hZ0 τ
        change Z τ = -Z (-τ)
        linarith only [hr.2.2]
      rw [heq]; exact (hZ_top.comp tendsto_neg_atBot_atTop).neg
    rw [kerrLatitudinalFocus_apply, neg_one_mul]
    exact tendsto_vec3 h0 h1 h2
  exact ⟨hZ_pos, hZ_neg, hθ_mono, ⟨τ_thr, hτ_thr_nn, hθ_vel⟩, hθ_top, hη_top, hθ_bot, hη_bot,
    hS_curve, hS_norm, hS_top, hS_bot⟩
where
  fun_cont_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) : Continuous f :=
    continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  tendsto_exp_neg_mul_bounded {η g : ℝ → ℝ} {C : ℝ}
      (hη : Tendsto η atTop atTop) (hg : ∀ τ, |g τ| ≤ C) :
      Tendsto (fun τ ↦ Real.exp (-η τ) * g τ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (g := fun τ ↦ Real.exp (-η τ) * C) (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hg τ) (Real.exp_pos _).le
    · simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hη)).mul_const C
  tendsto_vec3 {l : Filter ℝ} {S : ℝ → EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
      (h0 : Tendsto (fun τ ↦ S τ 0) l (𝓝 a)) (h1 : Tendsto (fun τ ↦ S τ 1) l (𝓝 b))
      (h2 : Tendsto (fun τ ↦ S τ 2) l (𝓝 c)) : Tendsto S l (𝓝 !₂[a, b, c]) := by
    have he : Continuous (EuclideanSpace.equiv (Fin 3) ℝ).symm :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
    have hpi : Tendsto (fun τ (i : Fin 3) ↦ S τ i) l (𝓝 ![a, b, c]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i <;> assumption
    exact (he.continuousAt.tendsto.comp hpi).congr fun τ ↦ by ext i; rfl

private lemma deriv_kerrPotential_neg_of_le_critXi_ne {γ ξ θ : ℝ} (hγ : 0 < γ)
    (hξ : ξ ≤ kerrCritXi γ) (hθ : θ ∈ Set.Icc 0 (2 * Real.pi))
    (hne : ξ = kerrCritXi γ → θ ≠ 3 * Real.pi / 2 - kerrBeta γ) :
    deriv (kerrPotential γ ξ) θ < 0 := by
  rcases lt_or_eq_of_le hξ with hlt | rfl
  · exact deriv_kerrPotential_neg_of_lt_critXi hγ hlt hθ
  · rw [deriv_kerrPotential_eq_kerrCritAux]
    refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
    have hlt : -γ * Real.exp (-kerrCritXi γ) < kerrCritAux γ θ := by
      rw [← kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ]
      exact kerrCritAux_min_on_Icc hγ hθ (hne rfl)
    have hexp : Real.exp (kerrCritXi γ) * Real.exp (-kerrCritXi γ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (kerrCritXi γ))
    linear_combination hmul + γ * hexp

private lemma deriv_kerrPotential_neg_of_lt_minTheta {γ ξ θ : ℝ} (hγ : 0 < γ)
    (hξ : kerrCritXi γ < ξ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < kerrMinTheta γ ξ) :
    deriv (kerrPotential γ ξ) θ < 0 := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have hlt : -γ * Real.exp (-ξ) < kerrCritAux γ θ := by
    rcases le_or_gt θ (Real.pi - 2 * kerrBeta γ) with hle | hgt
    · have hnn : 0 ≤ kerrCritAux γ θ := by
        rw [kerrCritAux_apply]
        exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith only [hθ₀, kerrBeta_pos hγ]) (by linarith only [hle]))
      have hneg : -γ * Real.exp (-ξ) < 0 :=
        mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.exp_pos _)
      linarith only [hnn, hneg]
    · have h1 := kerrMinTheta_mem_Ioo hγ hξ
      rw [← kerrCritAux_kerrMinTheta hγ hξ]
      exact kerrCritAux_strictAntiOn hγ ⟨hgt.le, (hθ₁.trans h1.2).le⟩ ⟨h1.1.le, h1.2.le⟩ hθ₁
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul + γ * hexp

private lemma deriv_kerrPotential_neg_of_maxTheta_lt {γ ξ θ : ℝ} (hγ : 0 < γ)
    (hξ : kerrCritXi γ < ξ) (hθ₀ : kerrMaxTheta γ ξ < θ) (hθ₁ : θ ≤ 2 * Real.pi) :
    deriv (kerrPotential γ ξ) θ < 0 := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have hlt : -γ * Real.exp (-ξ) < kerrCritAux γ θ := by
    rcases lt_or_ge θ (2 * Real.pi - 2 * kerrBeta γ) with hlt | hge
    · have h2 := kerrMaxTheta_mem_Ioo hγ hξ
      rw [← kerrCritAux_kerrMaxTheta hγ hξ]
      exact kerrCritAux_strictMonoOn hγ ⟨h2.1.le, h2.2.le⟩ ⟨(h2.1.trans hθ₀).le, hlt.le⟩ hθ₀
    · have hnn : 0 ≤ kerrCritAux γ θ := by
        rw [kerrCritAux_apply,
          show θ + 2 * kerrBeta γ = (θ + 2 * kerrBeta γ - 2 * Real.pi) +
            (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi]
        exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith only [hge]) (by linarith only [hθ₁, kerrBeta_lt_pi_div_two γ]))
      have hneg : -γ * Real.exp (-ξ) < 0 :=
        mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.exp_pos _)
      linarith only [hnn, hneg]
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul + γ * hexp

private lemma kerrDimer_largeR_escape_Ico {γ θ₀ R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR : γ⁻¹ < R) (hθ₀_mem : θ₀ ∈ Set.Ico 0 (2 * Real.pi))
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2) :
    (∀ τ : ℝ, 0 < τ → 0 < Z τ) ∧
    (∀ τ : ℝ, τ < 0 → Z τ < 0) ∧
    StrictMonoOn θ (Set.Ici 0) ∧
    (∃ τ_thr : ℝ, 0 ≤ τ_thr ∧
      ∀ τ : ℝ, τ_thr ≤ τ → Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) < deriv θ τ) ∧
    Tendsto θ atTop atTop ∧ Tendsto η atTop atTop ∧
    Tendsto θ atBot atTop ∧ Tendsto η atBot atTop ∧
    KerrFocusToFocusFlow γ R η θ Z := by
  set ξ := kerrConservedXi γ (η 0) θ₀
  have hR_pos : 0 < R := (inv_pos.mpr hγ).trans hR
  have hR2_gt : 1 / γ ^ 2 < R ^ 2 := by
    have h1 : (γ⁻¹) ^ 2 = 1 / γ ^ 2 := by rw [inv_pow, one_div]
    nlinarith only [hR, inv_pos.mpr hγ, h1]
  have hM_lt_self : ∀ {M : ℝ}, M < 1 / γ ^ 2 →
      M < R ^ 2 ∧ Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) < Real.sqrt (R ^ 2 - M) := fun {M} hM ↦ by
    have h1 : (γ⁻¹) ^ 2 = 1 / γ ^ 2 := by rw [inv_pow, one_div]
    exact ⟨hM.trans hR2_gt, Real.sqrt_lt_sqrt (by linarith only [hR2_gt, h1])
      (by linarith only [hM, h1])⟩
  rcases lt_or_ge (kerrCritXi γ) ξ with hξ_gt | hξ_le
  · set M := kerrMaxPotential γ ξ
    have hM_inv : M < 1 / γ ^ 2 := (inv_one_add_sq_lt_kerrMaxPotential hγ hξ_gt).2
    obtain ⟨hM_lt, hvel_strict⟩ := hM_lt_self hM_inv
    have hex := existsUnique_kerrExtrema hγ hξ_gt
    have hord := hex.2.2.1; have h12 := hex.2.2.2.1; have h2pi := hex.2.2.2.2.1
    have hanti1 := hex.2.2.2.2.2.2.1
    have hmono := hex.2.2.2.2.2.2.2.1
    have hanti2 := hex.2.2.2.2.2.2.2.2.1
    have hθ_ge_min : ∀ θ' ∈ Set.Icc (kerrMinTheta γ ξ) (2 * Real.pi),
        kerrPotential γ ξ θ' ≤ M := fun θ' hθ' ↦ by
      rcases le_total θ' (kerrMaxTheta γ ξ) with hle | hge
      · exact (hmono.monotoneOn ⟨hθ'.1, hle⟩ ⟨h12.le, le_rfl⟩ hle).trans
          (le_of_eq (kerrMaxPotential_apply γ ξ).symm)
      · exact (hanti2.antitoneOn ⟨le_rfl, h2pi.le⟩ ⟨hge, hθ'.2⟩ hge).trans
          (le_of_eq (kerrMaxPotential_apply γ ξ).symm)
    have hθ₀_lt : θ₀ < kerrMinTheta γ ξ := by
      by_contra! hle
      linarith only [hθ_ge_min θ₀ ⟨hle, hθ₀_mem.2.le⟩, hR0, hM_lt]
    have hderiv0 : deriv (kerrPotential γ ξ) θ₀ < 0 :=
      deriv_kerrPotential_neg_of_lt_minTheta hγ hξ_gt hθ₀_mem.1 hθ₀_lt
    have hIoo : ∀ θ' ∈ Set.Ioo θ₀ (2 * Real.pi), kerrPotential γ ξ θ' < R ^ 2 := fun θ' hθ' ↦ by
      rcases lt_or_ge θ' (kerrMinTheta γ ξ) with hlt | hge
      · exact hR0 ▸ hanti1 ⟨hθ₀_mem.1, hθ₀_lt.le⟩ ⟨hθ₀_mem.1.trans hθ'.1.le, hlt.le⟩ hθ'.1
      · exact (hθ_ge_min θ' ⟨hge, hθ'.2.le⟩).trans_lt hM_lt
    have hGe : ∀ θ' : ℝ, 2 * Real.pi ≤ θ' → kerrPotential γ ξ θ' ≤ M := fun θ' hθ' ↦ by
      have h0 : 0 ≤ 2 * Real.pi * ((1 : ℕ) : ℝ) * γ := by positivity
      refine kerrPotential_le_of_ge_two_pi_mul hγ 1 (by linarith only [hξ_gt, h0]) ?_ ?_ θ'
        (by simpa using hθ')
      · rw [Nat.cast_one, mul_one]
        exact (hanti2.antitoneOn ⟨le_rfl, h2pi.le⟩ ⟨h2pi.le, le_rfl⟩ h2pi.le).trans
          (le_of_eq (kerrMaxPotential_apply γ ξ).symm)
      · intro ℓ hℓ
        have hge_mul : 0 ≤ 2 * Real.pi * ℓ * γ := by positivity
        have hξℓ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ := by linarith only [hξ_gt, hge_mul]
        exact (strictAntiOn_kerrMaxPotential hγ).antitoneOn hξ_gt hξℓ (by linarith only [hge_mul])
    obtain ⟨hZp, hZn, hmono_θ, ⟨τ_thr, hτ_nn, hvel⟩, hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩ :=
      kerrPolarODE_escape_of_potential_lt hγ hR_pos hODE hZ0 hθ0 hR0 hderiv0 hM_lt hIoo hGe
    exact ⟨hZp, hZn, hmono_θ,
      ⟨τ_thr, hτ_nn, fun τ hτ ↦ hvel_strict.trans_le (hvel τ hτ).2⟩,
      hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩
  · obtain ⟨m, hm_pos, hm_gt, _, hanti, _⟩ := (kerrPotential_largeR_structure hγ ξ).2 hξ_le
    set M := kerrMaxPotential γ (ξ + 2 * Real.pi * m * γ)
    have hm_gt' : kerrCritXi γ < ξ + 2 * Real.pi * m * γ := by linarith only [hm_gt]
    have hM_inv : M < 1 / γ ^ 2 := (inv_one_add_sq_lt_kerrMaxPotential hγ hm_gt').2
    obtain ⟨hM_lt, hvel_strict⟩ := hM_lt_self hM_inv
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hθ₀_lt_2pim : θ₀ < 2 * Real.pi * m :=
      hθ₀_mem.2.trans_le (by simpa using two_pi_mul_le hm_ge1)
    have hderiv0 : deriv (kerrPotential γ ξ) θ₀ < 0 := by
      refine deriv_kerrPotential_neg_of_le_critXi_ne hγ hξ_le
        ⟨hθ₀_mem.1, hθ₀_mem.2.le⟩ fun heq hθc ↦ ?_
      have hval := (kerrPotential_at_critXi hγ).2.2.2.1
      rw [← heq, ← hθc, hR0] at hval
      linarith only [hval, hR2_gt]
    have hex_m := kerrExtremaN_on_Ico hγ m hm_gt'
    have hpot_m : kerrPotential γ ξ (2 * Real.pi * m) < R ^ 2 :=
      hR0 ▸ hanti hθ₀_lt_2pim.le le_rfl hθ₀_lt_2pim
    have hM_eq_m : kerrPotential γ ξ (kerrMaxThetaN γ ξ m) = M := by
      rw [kerrMaxThetaN_apply, kerrPotential_add_two_pi_mul_nat]
      exact (kerrMaxPotential_apply _ _).symm
    have hIoo : ∀ θ' ∈ Set.Ioo θ₀ (2 * Real.pi * ((m + 1 : ℕ) : ℝ)),
        kerrPotential γ ξ θ' < R ^ 2 := fun θ' hθ' ↦ by
      rcases le_or_gt θ' (2 * Real.pi * m) with hle | hgt
      · exact hR0 ▸ hanti hθ₀_lt_2pim.le hle hθ'.1
      · rcases le_total θ' (kerrMinThetaN γ ξ m) with hle1 | hge1
        · have hle_m := hex_m.2.2.2.2.1.antitoneOn
            ⟨le_rfl, hex_m.1.le⟩ ⟨hgt.le, hle1⟩ hgt.le
          exact hle_m.trans_lt hpot_m
        · rcases le_total θ' (kerrMaxThetaN γ ξ m) with hle2 | hge2
          · have hle_M := hex_m.2.2.2.2.2.1.monotoneOn
              ⟨hge1, hle2⟩ ⟨hex_m.2.1.le, le_rfl⟩ hle2
            exact (hle_M.trans hM_eq_m.le).trans_lt hM_lt
          · have hle_M := hex_m.2.2.2.2.2.2.1.antitoneOn
              ⟨le_rfl, hex_m.2.2.1.le⟩ ⟨hge2, hθ'.2.le⟩ hge2
            exact (hle_M.trans hM_eq_m.le).trans_lt hM_lt
    have hGe : ∀ θ' : ℝ, 2 * Real.pi * ((m + 1 : ℕ) : ℝ) ≤ θ' →
        kerrPotential γ ξ θ' ≤ M := by
      have hm1 : 2 * Real.pi * (m : ℝ) * γ ≤ 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * γ :=
        two_pi_mul_gamma_le hγ.le (by push_cast; linarith)
      refine kerrPotential_le_of_ge_two_pi_mul hγ (m + 1)
        (by linarith only [hm_gt', hm1]) ?_ ?_
      · have hle_M := hex_m.2.2.2.2.2.2.1.antitoneOn
          ⟨le_rfl, hex_m.2.2.1.le⟩ ⟨hex_m.2.2.1.le, le_rfl⟩ hex_m.2.2.1.le
        exact hle_M.trans hM_eq_m.le
      · intro ℓ hℓ
        have hml : (m : ℝ) ≤ ℓ := by exact_mod_cast (by omega : m ≤ ℓ)
        have hge_mul := two_pi_mul_gamma_le hγ.le hml
        have hξℓ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ := by linarith only [hm_gt', hge_mul]
        exact (strictAntiOn_kerrMaxPotential hγ).antitoneOn hm_gt' hξℓ
          (by linarith only [hge_mul])
    obtain ⟨hZp, hZn, hmono_θ, ⟨τ_thr, hτ_nn, hvel⟩, hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩ :=
      kerrPolarODE_escape_of_potential_lt hγ hR_pos hODE hZ0 hθ0 hR0 hderiv0 hM_lt hIoo hGe
    exact ⟨hZp, hZn, hmono_θ,
      ⟨τ_thr, hτ_nn, fun τ hτ ↦ hvel_strict.trans_le (hvel τ hτ).2⟩,
      hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩

/-- Case (a) (`R > γ⁻¹`, L846–881): regardless of `ξ : ℝ` and initial turning angle `θ₀ : ℝ`,
the particle accelerates past all local maxima (`< γ⁻²`), achieves `θ'(τ) > √(R² - γ⁻²)`
eventually, escapes to `+∞` (`θ, η → +∞` as `τ → ±∞`), and induces a focus-to-focus spin flow
`S(τ)` from the southern focus `S_-` (`τ → -∞`) to the northern focus `S_+` (`τ → +∞`) of
`\eqref{J1}`. -/
theorem kerrDimer_largeR_escape {γ θ₀ R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR : γ⁻¹ < R)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2) :
    (∀ τ : ℝ, 0 < τ → 0 < Z τ) ∧
    (∀ τ : ℝ, τ < 0 → Z τ < 0) ∧
    StrictMonoOn θ (Set.Ici 0) ∧
    (∃ τ_thr : ℝ, 0 ≤ τ_thr ∧
      ∀ τ : ℝ, τ_thr ≤ τ → Real.sqrt (R ^ 2 - γ⁻¹ ^ 2) < deriv θ τ) ∧
    Tendsto θ atTop atTop ∧ Tendsto η atTop atTop ∧
    Tendsto θ atBot atTop ∧ Tendsto η atBot atTop ∧
    KerrFocusToFocusFlow γ R η θ Z := by
  obtain ⟨hshift, ⟨k, hk_mem⟩⟩ := kerrPolarODE_shift_two_pi hODE
  obtain ⟨hODE', hpol, hxi_eq⟩ := hshift k
  let θ' : ℝ → ℝ := fun τ ↦ θ τ - 2 * Real.pi * k
  let θ₀' : ℝ := θ₀ - 2 * Real.pi * k
  have hθ'0 : θ' 0 = θ₀' := by simp [θ', θ₀', hθ0]
  have hk_mem' : θ₀' ∈ Set.Ico 0 (2 * Real.pi) := by
    simpa [θ₀', ← hθ0] using hk_mem
  have hxi_eq' : kerrConservedXi γ (η 0) θ₀' =
      kerrConservedXi γ (η 0) θ₀ + 2 * Real.pi * k * γ := by
    simpa [θ', θ₀', hθ0] using hxi_eq
  have hR0' : kerrPotential γ (kerrConservedXi γ (η 0) θ₀') θ₀' = R ^ 2 := by
    rw [hxi_eq', ← kerrPotential_add_two_pi_mul_int]
    simpa [θ₀'] using hR0
  obtain ⟨hZp, hZn, hmono', ⟨τ_thr, hτ_nn, hvel'⟩, hθ't, hηt, hθ'b, hηb, hflow'⟩ :=
    kerrDimer_largeR_escape_Ico hγ hR hk_mem' hODE' hZ0 hθ'0 hR0'
  have hderiv_eq : ∀ τ : ℝ, deriv θ τ = deriv θ' τ := fun τ ↦ by
    rw [(hODE τ).2.1.deriv, (hODE' τ).2.1.deriv]
  have hθ_rew : θ = fun τ ↦ θ' τ + 2 * Real.pi * k := funext fun τ ↦ by simp [θ']
  have hS_eq : kerrPolarSpinCurve γ η θ' Z = kerrPolarSpinCurve γ η θ Z :=
    funext fun τ ↦ by simp only [kerrPolarSpinCurve_apply, θ']; rw [hpol τ]
  refine ⟨hZp, hZn, fun a ha b hb hab ↦ ?_,
    ⟨τ_thr, hτ_nn, fun τ hτ ↦ by rw [hderiv_eq τ]; exact hvel' τ hτ⟩,
    ?_, hηt, ?_, hηb, ?_⟩
  · have := hmono' ha hb hab; dsimp [θ'] at this; linarith only [this]
  · rw [hθ_rew]; exact hθ't.atTop_add tendsto_const_nhds
  · rw [hθ_rew]; exact hθ'b.atTop_add tendsto_const_nhds
  · rwa [KerrFocusToFocusFlow, ← hS_eq]

/-- Case (b) escape regimes in `ξ` (`1 / √(1 + γ²) < R < γ⁻¹`, L906–911): when `θ₀ ∈ [0, 2π)`
with `ξ ≤ ξ_c` or `ξ > ξ_d(R)`, the total energy `R²` exceeds every barrier, so `θ, η → +∞` as
`τ → ±∞` and `S(τ)` flows heteroclinically from the southern focus to the northern focus
`\eqref{J1}`. -/
theorem kerrDimer_midR_escape_xi {γ θ₀ R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹)
    (hθ₀_mem : θ₀ ∈ Set.Ico 0 (2 * Real.pi))
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2)
    (hxi : kerrConservedXi γ (η 0) θ₀ ≤ kerrCritXi γ ∨
      kerrXiD γ R < kerrConservedXi γ (η 0) θ₀) :
    (∀ τ : ℝ, 0 < τ → 0 < Z τ) ∧
    (∀ τ : ℝ, τ < 0 → Z τ < 0) ∧
    StrictMonoOn θ (Set.Ici 0) ∧
    (∃ c > 0, ∃ τ_thr : ℝ, 0 ≤ τ_thr ∧ ∀ τ : ℝ, τ_thr ≤ τ → c ≤ deriv θ τ) ∧
    Tendsto θ atTop atTop ∧ Tendsto η atTop atTop ∧
    Tendsto θ atBot atTop ∧ Tendsto η atBot atTop ∧
    KerrFocusToFocusFlow γ R η θ Z := by
  set ξ := kerrConservedXi γ (η 0) θ₀
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  have hR2_lt : R ^ 2 < 1 / γ ^ 2 := by
    have h1 : (γ⁻¹) ^ 2 = 1 / γ ^ 2 := by rw [inv_pow, one_div]
    nlinarith only [hR_hi, hR_pos, inv_pos.mpr hγ, h1]
  rcases hxi with hξ_le | hξ_gt_d
  · obtain ⟨m, hm_pos, hm_gt, _, hanti, _⟩ := (kerrPotential_largeR_structure hγ ξ).2 hξ_le
    set M := kerrMaxPotential γ (ξ + 2 * Real.pi * m * γ)
    have hm_gt' : kerrCritXi γ < ξ + 2 * Real.pi * m * γ := by linarith only [hm_gt]
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    have hθ₀_lt_2pim : θ₀ < 2 * Real.pi * m :=
      hθ₀_mem.2.trans_le (by simpa using two_pi_mul_le hm_ge1)
    have hpot_m : kerrPotential γ ξ (2 * Real.pi * m) < R ^ 2 :=
      hR0 ▸ hanti hθ₀_lt_2pim.le le_rfl hθ₀_lt_2pim
    have hM_lt_m : M < kerrPotential γ ξ (2 * Real.pi * m) := by
      have hJ53 := kerrMaxPotential_lt_kerrPotential_zero hγ hm_gt'
      have hrew : kerrPotential γ ξ (2 * Real.pi * m) =
          kerrPotential γ (ξ + 2 * Real.pi * m * γ) 0 := by
        simpa using kerrPotential_add_two_pi_mul_nat γ ξ 0 m
      rwa [← hrew] at hJ53
    have hM_lt : M < R ^ 2 := hM_lt_m.trans hpot_m
    have hderiv0 : deriv (kerrPotential γ ξ) θ₀ < 0 := by
      refine deriv_kerrPotential_neg_of_le_critXi_ne hγ hξ_le
        ⟨hθ₀_mem.1, hθ₀_mem.2.le⟩ fun heq hθc ↦ ?_
      have hval := (kerrPotential_at_critXi hγ).2.2.2.1
      rw [← heq, ← hθc, hR0] at hval
      linarith only [hval, hR2_lt]
    have hex_m := kerrExtremaN_on_Ico hγ m hm_gt'
    have hM_eq_m : kerrPotential γ ξ (kerrMaxThetaN γ ξ m) = M := by
      rw [kerrMaxThetaN_apply, kerrPotential_add_two_pi_mul_nat]
      exact (kerrMaxPotential_apply _ _).symm
    have hIoo : ∀ θ' ∈ Set.Ioo θ₀ (2 * Real.pi * ((m + 1 : ℕ) : ℝ)),
        kerrPotential γ ξ θ' < R ^ 2 := fun θ' hθ' ↦ by
      rcases le_or_gt θ' (2 * Real.pi * m) with hle | hgt
      · exact hR0 ▸ hanti hθ₀_lt_2pim.le hle hθ'.1
      · rcases le_total θ' (kerrMinThetaN γ ξ m) with hle1 | hge1
        · exact (hex_m.2.2.2.2.1.antitoneOn ⟨le_rfl, hex_m.1.le⟩ ⟨hgt.le, hle1⟩ hgt.le).trans_lt
            hpot_m
        · rcases le_total θ' (kerrMaxThetaN γ ξ m) with hle2 | hge2
          · exact ((hex_m.2.2.2.2.2.1.monotoneOn
              ⟨hge1, hle2⟩ ⟨hex_m.2.1.le, le_rfl⟩ hle2).trans hM_eq_m.le).trans_lt hM_lt
          · exact ((hex_m.2.2.2.2.2.2.1.antitoneOn
              ⟨le_rfl, hex_m.2.2.1.le⟩ ⟨hge2, hθ'.2.le⟩ hge2).trans hM_eq_m.le).trans_lt hM_lt
    have hGe : ∀ θ' : ℝ, 2 * Real.pi * ((m + 1 : ℕ) : ℝ) ≤ θ' →
        kerrPotential γ ξ θ' ≤ M := by
      have hm1 : 2 * Real.pi * (m : ℝ) * γ ≤ 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * γ :=
        two_pi_mul_gamma_le hγ.le (by push_cast; linarith)
      refine kerrPotential_le_of_ge_two_pi_mul hγ (m + 1)
        (by linarith only [hm_gt', hm1]) ?_ ?_
      · exact (hex_m.2.2.2.2.2.2.1.antitoneOn
          ⟨le_rfl, hex_m.2.2.1.le⟩ ⟨hex_m.2.2.1.le, le_rfl⟩ hex_m.2.2.1.le).trans hM_eq_m.le
      · intro ℓ hℓ
        have hml : (m : ℝ) ≤ ℓ := by exact_mod_cast (by omega : m ≤ ℓ)
        have hge_mul := two_pi_mul_gamma_le hγ.le hml
        have hξℓ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ := by linarith only [hm_gt', hge_mul]
        exact (strictAntiOn_kerrMaxPotential hγ).antitoneOn hm_gt' hξℓ
          (by linarith only [hge_mul])
    obtain ⟨hZp, hZn, hmono_θ, ⟨τ_thr, hτ_nn, hvel⟩, hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩ :=
      kerrPolarODE_escape_of_potential_lt hγ hR_pos hODE hZ0 hθ0 hR0 hderiv0 hM_lt hIoo hGe
    exact ⟨hZp, hZn, hmono_θ,
      ⟨Real.sqrt (R ^ 2 - M), Real.sqrt_pos.mpr (sub_pos.mpr hM_lt),
        τ_thr, hτ_nn, fun τ hτ ↦ (hvel τ hτ).2⟩,
      hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩
  · have hxd_gt := kerrCritXi_lt_kerrXiD hγ hR_lo hR_hi
    have hξ_gt : kerrCritXi γ < ξ := hxd_gt.trans hξ_gt_d
    set M := kerrMaxPotential γ ξ
    have hM_lt : M < R ^ 2 := by
      rw [← kerrMaxPotential_kerrXiD hγ hR_lo hR_hi]
      exact strictAntiOn_kerrMaxPotential hγ hxd_gt hξ_gt hξ_gt_d
    have hex := existsUnique_kerrExtrema hγ hξ_gt
    have h12 := hex.2.2.2.1; have h2pi := hex.2.2.2.2.1
    have hanti1 := hex.2.2.2.2.2.2.1
    have hmono := hex.2.2.2.2.2.2.2.1
    have hanti2 := hex.2.2.2.2.2.2.2.2.1
    have hθ_ge_min : ∀ θ' ∈ Set.Icc (kerrMinTheta γ ξ) (2 * Real.pi),
        kerrPotential γ ξ θ' ≤ M := fun θ' hθ' ↦ by
      rcases le_total θ' (kerrMaxTheta γ ξ) with hle | hge
      · exact (hmono.monotoneOn ⟨hθ'.1, hle⟩ ⟨h12.le, le_rfl⟩ hle).trans
          (le_of_eq (kerrMaxPotential_apply γ ξ).symm)
      · exact (hanti2.antitoneOn ⟨le_rfl, h2pi.le⟩ ⟨hge, hθ'.2⟩ hge).trans
          (le_of_eq (kerrMaxPotential_apply γ ξ).symm)
    have hθ₀_lt : θ₀ < kerrMinTheta γ ξ := by
      by_contra! hle
      linarith only [hθ_ge_min θ₀ ⟨hle, hθ₀_mem.2.le⟩, hR0, hM_lt]
    have hderiv0 : deriv (kerrPotential γ ξ) θ₀ < 0 :=
      deriv_kerrPotential_neg_of_lt_minTheta hγ hξ_gt hθ₀_mem.1 hθ₀_lt
    have hIoo : ∀ θ' ∈ Set.Ioo θ₀ (2 * Real.pi), kerrPotential γ ξ θ' < R ^ 2 := fun θ' hθ' ↦ by
      rcases lt_or_ge θ' (kerrMinTheta γ ξ) with hlt | hge
      · exact hR0 ▸ hanti1 ⟨hθ₀_mem.1, hθ₀_lt.le⟩ ⟨hθ₀_mem.1.trans hθ'.1.le, hlt.le⟩ hθ'.1
      · exact (hθ_ge_min θ' ⟨hge, hθ'.2.le⟩).trans_lt hM_lt
    have hGe : ∀ θ' : ℝ, 2 * Real.pi ≤ θ' → kerrPotential γ ξ θ' ≤ M := fun θ' hθ' ↦ by
      have h2pi_γ_nn : 0 ≤ 2 * Real.pi * ((1 : ℕ) : ℝ) * γ := by positivity
      refine kerrPotential_le_of_ge_two_pi_mul hγ 1
        (by linarith only [hξ_gt, h2pi_γ_nn]) ?_ ?_ θ' (by simpa using hθ')
      · rw [Nat.cast_one, mul_one]
        exact (hanti2.antitoneOn ⟨le_rfl, h2pi.le⟩ ⟨h2pi.le, le_rfl⟩ h2pi.le).trans
          (le_of_eq (kerrMaxPotential_apply γ ξ).symm)
      · intro ℓ hℓ
        have hge_mul : 0 ≤ 2 * Real.pi * ℓ * γ := by positivity
        have hξℓ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ := by linarith only [hξ_gt, hge_mul]
        exact (strictAntiOn_kerrMaxPotential hγ).antitoneOn hξ_gt hξℓ (by linarith only [hge_mul])
    obtain ⟨hZp, hZn, hmono_θ, ⟨τ_thr, hτ_nn, hvel⟩, hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩ :=
      kerrPolarODE_escape_of_potential_lt hγ hR_pos hODE hZ0 hθ0 hR0 hderiv0 hM_lt hIoo hGe
    exact ⟨hZp, hZn, hmono_θ,
      ⟨Real.sqrt (R ^ 2 - M), Real.sqrt_pos.mpr (sub_pos.mpr hM_lt),
        τ_thr, hτ_nn, fun τ hτ ↦ (hvel τ hτ).2⟩,
      hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩

/-- Case (b) right-of-barrier escape (`1 / √(1 + γ²) < R < γ⁻¹`, L947–951): whenever `ξ > ξ_c` and
the turning point lies to the right of the local maximum (`θ^{(2)}(ξ) < θ₀ < 2π`), `U_ξ(2π) < R²`
and `\eqref{J54}` guarantees `U_ξ(θ^{(4)}(ξ)) < U_ξ(2π) < R²`, so the particle escapes to `+∞`
and `S(τ)` flows from `S_-` to `S_+` (`\eqref{J1}`). -/
theorem kerrDimer_midR_escape_right {γ θ₀ R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (_hR_hi : R < γ⁻¹)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2)
    (hxi : kerrCritXi γ < kerrConservedXi γ (η 0) θ₀)
    (hθ₀_lo : kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀) < θ₀)
    (hθ₀_hi : θ₀ < 2 * Real.pi) :
    (∀ τ : ℝ, 0 < τ → 0 < Z τ) ∧
    (∀ τ : ℝ, τ < 0 → Z τ < 0) ∧
    StrictMonoOn θ (Set.Ici 0) ∧
    (∃ c > 0, ∃ τ_thr : ℝ, 0 ≤ τ_thr ∧ ∀ τ : ℝ, τ_thr ≤ τ → c ≤ deriv θ τ) ∧
    Tendsto θ atTop atTop ∧ Tendsto η atTop atTop ∧
    Tendsto θ atBot atTop ∧ Tendsto η atBot atTop ∧
    KerrFocusToFocusFlow γ R η θ Z := by
  set ξ := kerrConservedXi γ (η 0) θ₀
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  have hderiv0 : deriv (kerrPotential γ ξ) θ₀ < 0 :=
    deriv_kerrPotential_neg_of_maxTheta_lt hγ hxi hθ₀_lo hθ₀_hi.le
  have hanti_r := kerrPotential_strictAntiOn_right hγ hxi
  have hpot_2pi : kerrPotential γ ξ (2 * Real.pi) < R ^ 2 :=
    hR0 ▸ hanti_r ⟨hθ₀_lo.le, hθ₀_hi.le⟩ ⟨(hθ₀_lo.trans hθ₀_hi).le, le_rfl⟩ hθ₀_hi
  set M := kerrMaxPotential γ (ξ + 2 * Real.pi * γ)
  have h0 : 0 ≤ 2 * Real.pi * γ := by positivity
  have hξ1 : kerrCritXi γ < ξ + 2 * Real.pi * γ := by linarith only [hxi, h0]
  have hJ54 : M < kerrPotential γ ξ (2 * Real.pi) := by
    have h := kerrMaxPotential_one_lt_kerrPotential_two_pi (ξ := ξ) hγ
      (by linarith only [hxi, h0])
    dsimp only [M]
    rwa [kerrMaxThetaN_apply, Nat.cast_one, mul_one, kerrPotential_add_two_pi,
      ← kerrMaxPotential_apply] at h
  have hM_lt : M < R ^ 2 := hJ54.trans hpot_2pi
  have hex1 := kerrExtremaN_on_Ico hγ 1 (by simpa using hξ1)
  simp only [Nat.cast_one, mul_one] at hex1
  have hM_eq_1 : kerrPotential γ ξ (kerrMaxThetaN γ ξ 1) = M := by
    rw [kerrMaxThetaN_apply, Nat.cast_one, mul_one, kerrPotential_add_two_pi]
    exact (kerrMaxPotential_apply _ _).symm
  have h4pi : 2 * Real.pi * ((2 : ℕ) : ℝ) = 2 * Real.pi * ((1 + 1 : ℕ) : ℝ) := by norm_num
  have hIoo : ∀ θ' ∈ Set.Ioo θ₀ (2 * Real.pi * ((2 : ℕ) : ℝ)),
      kerrPotential γ ξ θ' < R ^ 2 := fun θ' hθ' ↦ by
    rcases le_or_gt θ' (2 * Real.pi) with hle | hgt
    · exact hR0 ▸ hanti_r ⟨hθ₀_lo.le, hθ₀_hi.le⟩ ⟨(hθ₀_lo.trans hθ'.1).le, hle⟩ hθ'.1
    · rw [h4pi] at hθ'
      rcases le_total θ' (kerrMinThetaN γ ξ 1) with hle1 | hge1
      · exact (hex1.2.2.2.2.1.antitoneOn ⟨le_rfl, hex1.1.le⟩ ⟨hgt.le, hle1⟩ hgt.le).trans_lt
          hpot_2pi
      · rcases le_total θ' (kerrMaxThetaN γ ξ 1) with hle2 | hge2
        · exact ((hex1.2.2.2.2.2.1.monotoneOn
            ⟨hge1, hle2⟩ ⟨hex1.2.1.le, le_rfl⟩ hle2).trans hM_eq_1.le).trans_lt hM_lt
        · exact ((hex1.2.2.2.2.2.2.1.antitoneOn
            ⟨le_rfl, hex1.2.2.1.le⟩ ⟨hge2, hθ'.2.le⟩ hge2).trans hM_eq_1.le).trans_lt hM_lt
  have hGe : ∀ θ' : ℝ, 2 * Real.pi * ((2 : ℕ) : ℝ) ≤ θ' → kerrPotential γ ξ θ' ≤ M := by
    have h12_γ := two_pi_mul_gamma_le hγ.le (by norm_num : (1 : ℝ) ≤ (2 : ℕ))
    refine kerrPotential_le_of_ge_two_pi_mul hγ 2
      (by linarith only [hξ1, h12_γ]) ?_ ?_
    · rw [h4pi]
      exact (hex1.2.2.2.2.2.2.1.antitoneOn
        ⟨le_rfl, hex1.2.2.1.le⟩ ⟨hex1.2.2.1.le, le_rfl⟩ hex1.2.2.1.le).trans hM_eq_1.le
    · intro ℓ hℓ
      have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
      have hge_mul := two_pi_mul_gamma_le hγ.le h2
      have hξℓ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ := by linarith only [hξ1, hge_mul]
      exact (strictAntiOn_kerrMaxPotential hγ).antitoneOn (by simpa using hξ1) hξℓ
        (by simpa using hge_mul)
  obtain ⟨hZp, hZn, hmono_θ, ⟨τ_thr, hτ_nn, hvel⟩, hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩ :=
    kerrPolarODE_escape_of_potential_lt hγ hR_pos hODE hZ0 hθ0 hR0 hderiv0 hM_lt hIoo hGe
  exact ⟨hZp, hZn, hmono_θ,
    ⟨Real.sqrt (R ^ 2 - M), Real.sqrt_pos.mpr (sub_pos.mpr hM_lt),
      τ_thr, hτ_nn, fun τ hτ ↦ (hvel τ hτ).2⟩,
    hθt, hηt, hθb, hηb, hSc, hSn, hSt, hSb⟩

/-! ### 3. Joint Non-Vacuity Witnesses -/

private lemma exists_xi_of_inv_one_add_sq_lt {γ θ₀ R : ℝ} (hR_pos : 0 < R)
    (hR_lo : 1 / (1 + γ ^ 2) < R ^ 2) :
    ∃ ξ : ℝ, kerrPotential γ ξ θ₀ = R ^ 2 := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsq_ge : 1 ≤ Real.sqrt (1 + γ ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith only [sq_nonneg γ])
  set s := R + 3
  have hs_pos : 0 < s := by positivity
  let ξ₁ := -γ * (θ₀ + kerrBeta γ) - Real.log s
  have hexp₁ : Real.exp (-kerrEta γ ξ₁ θ₀) = s := by
    rw [kerrEta_apply]; simp only [ξ₁]; rw [show -(γ * (θ₀ + kerrBeta γ) +
      (-γ * (θ₀ + kerrBeta γ) - Real.log s)) = Real.log s by ring, Real.exp_log hs_pos]
  have hhi : R ^ 2 ≤ kerrPotential γ ξ₁ θ₀ := by
    have h2 : Real.exp (-2 * kerrEta γ ξ₁ θ₀) = s ^ 2 := by
      rw [show -2 * kerrEta γ ξ₁ θ₀ = -kerrEta γ ξ₁ θ₀ + -kerrEta γ ξ₁ θ₀ by ring,
        Real.exp_add, hexp₁, sq]
    have hcos : -s ≤ s * Real.cos (θ₀ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) := by
      have h1 : -1 ≤ Real.cos (θ₀ + kerrBeta γ) := Real.neg_one_le_cos _
      have h2' : -s ≤ s * Real.cos (θ₀ + kerrBeta γ) := by nlinarith only [h1, hs_pos]
      have hdiv : -s / Real.sqrt (1 + γ ^ 2) ≤
          s * Real.cos (θ₀ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) :=
        div_le_div_of_nonneg_right h2' (Real.sqrt_nonneg _)
      have hneg : -s ≤ -s / Real.sqrt (1 + γ ^ 2) := by
        rw [neg_div, neg_le_neg_iff]
        exact div_le_self hs_pos.le hsq_ge
      exact hneg.trans hdiv
    have h2cos : -2 * s ≤ 2 * s * Real.cos (θ₀ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) := by
      rw [mul_assoc, mul_div_assoc]; linarith only [hcos]
    rw [kerrPotential_apply, h2, hexp₁]
    have hnn : 0 ≤ 1 / (1 + γ ^ 2) := by positivity
    have hquad : R ^ 2 ≤ s ^ 2 - 2 * s := by dsimp [s]; nlinarith only [hR_pos]
    linarith only [hnn, h2cos, hquad]
  set t := min (1 / 2 : ℝ) ((R ^ 2 - 1 / (1 + γ ^ 2)) / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith only [hR_lo])
  let ξ₂ := -γ * (θ₀ + kerrBeta γ) - Real.log t
  have hexp₂ : Real.exp (-kerrEta γ ξ₂ θ₀) = t := by
    rw [kerrEta_apply]; simp only [ξ₂]; rw [show -(γ * (θ₀ + kerrBeta γ) +
      (-γ * (θ₀ + kerrBeta γ) - Real.log t)) = Real.log t by ring, Real.exp_log ht_pos]
  have hlo : kerrPotential γ ξ₂ θ₀ ≤ R ^ 2 := by
    have h2 : Real.exp (-2 * kerrEta γ ξ₂ θ₀) = t ^ 2 := by
      rw [show -2 * kerrEta γ ξ₂ θ₀ = -kerrEta γ ξ₂ θ₀ + -kerrEta γ ξ₂ θ₀ by ring,
        Real.exp_add, hexp₂, sq]
    have hcos : t * Real.cos (θ₀ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) ≤ t := by
      have h1 : Real.cos (θ₀ + kerrBeta γ) ≤ 1 := Real.cos_le_one _
      have h2' : t * Real.cos (θ₀ + kerrBeta γ) ≤ t := by nlinarith only [h1, ht_pos]
      exact (div_le_div_of_nonneg_right h2' (Real.sqrt_nonneg _)).trans
        (div_le_self ht_pos.le hsq_ge)
    have h2cos : 2 * t * Real.cos (θ₀ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) ≤ 2 * t := by
      rw [mul_assoc, mul_div_assoc]; linarith only [hcos]
    have ht_sq : t ^ 2 ≤ t := by
      have ht_half : t ≤ 1 / 2 := min_le_left _ _
      nlinarith only [ht_pos, ht_half]
    have ht_lt : 3 * t < R ^ 2 - 1 / (1 + γ ^ 2) := by
      have h4 := min_le_right (1 / 2 : ℝ) ((R ^ 2 - 1 / (1 + γ ^ 2)) / 4)
      change t ≤ (R ^ 2 - 1 / (1 + γ ^ 2)) / 4 at h4
      linarith only [ht_pos, h4]
    rw [kerrPotential_apply, h2, hexp₂]
    linarith only [h2cos, ht_sq, ht_lt]
  have hcont : Continuous (fun ξ ↦ kerrPotential γ ξ θ₀) := by
    have hrew : (fun ξ ↦ kerrPotential γ ξ θ₀) = fun ξ ↦
        1 / (1 + γ ^ 2) + Real.exp (-2 * (γ * (θ₀ + kerrBeta γ) + ξ)) +
          2 * Real.exp (-(γ * (θ₀ + kerrBeta γ) + ξ)) *
            Real.cos (θ₀ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) :=
      funext fun ξ ↦ by simp only [kerrPotential_apply, kerrEta_apply]
    rw [hrew]; fun_prop
  rcases le_total ξ₁ ξ₂ with h12 | h21
  · obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc' h12 hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨ξ, hξ⟩
  · obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc h21 hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨ξ, hξ⟩

/-- Joint non-vacuity witness for Case (a) `kerrDimer_largeR_escape`. -/
theorem kerrDimer_largeR_escape_nonempty {γ R : ℝ} (hγ : 0 < γ) (hR : γ⁻¹ < R) :
    ∃ ξ θ₀ : ℝ, ∃ η θ Z : ℝ → ℝ,
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ ∧
      kerrPotential γ ξ θ₀ = R ^ 2 := by
  have hR_pos : 0 < R := (inv_pos.mpr hγ).trans hR
  have h1 : 1 / (1 + γ ^ 2) < R ^ 2 := by
    have hinv : 1 / (1 + γ ^ 2) < 1 / γ ^ 2 :=
      one_div_lt_one_div_of_lt (sq_pos_of_pos hγ) (by linarith only)
    have hsq : (γ⁻¹) ^ 2 = 1 / γ ^ 2 := by rw [inv_pow, one_div]
    have hR2 : 1 / γ ^ 2 < R ^ 2 := by nlinarith only [hR, inv_pos.mpr hγ, hsq]
    exact hinv.trans hR2
  obtain ⟨ξ, hξ⟩ := exists_xi_of_inv_one_add_sq_lt hR_pos h1
  obtain ⟨η, θ, Z, hη0, hθ0, hZ0, hODE, _⟩ :=
    existsUnique_global_kerrPolarODE γ (kerrEta γ ξ 0) 0 0
  refine ⟨ξ, 0, η, θ, Z, hODE, hZ0, hθ0, ?_, hξ⟩
  rw [hη0, kerrConservedXi_kerrEta]

/-- Joint non-vacuity witness for Case (b) escape regimes (`ξ > ξ_d(R)` and `θ₀ > θ^{(2)}(ξ)`). -/
theorem kerrDimer_midR_escape_nonempty {γ R : ℝ} (hγ : 0 < γ)
    (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹) :
    (∃ ξ > kerrXiD γ R, ∃ θ₀ ∈ Set.Ico 0 (2 * Real.pi), ∃ η θ Z : ℝ → ℝ,
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ ∧
      kerrPotential γ ξ θ₀ = R ^ 2) ∧
    (∃ ξ ∈ Set.Ioo (kerrCritXi γ) (kerrXiD γ R),
      ∃ θ₀ ∈ Set.Ioo (kerrMaxTheta γ ξ) (2 * Real.pi), ∃ η θ Z : ℝ → ℝ,
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ ∧
      kerrPotential γ ξ θ₀ = R ^ 2) := by
  have hxd_gt := kerrCritXi_lt_kerrXiD hγ hR_lo hR_hi
  have hmax_xd := kerrMaxPotential_kerrXiD hγ hR_lo hR_hi
  have hcont_pot : ∀ θ_fix : ℝ, Continuous (fun ξ ↦ kerrPotential γ ξ θ_fix) := fun θ_fix ↦ by
    have hrew : (fun ξ ↦ kerrPotential γ ξ θ_fix) = fun ξ ↦
        1 / (1 + γ ^ 2) + Real.exp (-2 * (γ * (θ_fix + kerrBeta γ) + ξ)) +
          2 * Real.exp (-(γ * (θ_fix + kerrBeta γ) + ξ)) *
            Real.cos (θ_fix + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) :=
      funext fun ξ ↦ by simp only [kerrPotential_apply, kerrEta_apply]
    rw [hrew]; fun_prop
  constructor
  · have hJ53 := kerrMaxPotential_lt_kerrPotential_zero hγ hxd_gt
    rw [hmax_xd] at hJ53
    set θ_star := kerrMinTheta γ (kerrXiD γ R)
    have hmin_lt : kerrPotential γ (kerrXiD γ R) θ_star < R ^ 2 := by
      have hord := kerrMinTheta_lt_kerrMaxTheta hγ hxd_gt
      have hmono := kerrPotential_strictMonoOn_mid hγ hxd_gt
      calc kerrPotential γ (kerrXiD γ R) θ_star
          < kerrPotential γ (kerrXiD γ R) (kerrMaxTheta γ (kerrXiD γ R)) :=
            hmono ⟨le_rfl, hord.2.1.le⟩ ⟨hord.2.1.le, le_rfl⟩ hord.2.1
        _ = R ^ 2 := by rw [← kerrMaxPotential_apply, hmax_xd]
    have hev0 := ((hcont_pot 0).continuousAt (x := kerrXiD γ R)).tendsto.eventually
      (Ioi_mem_nhds hJ53)
    have hev1 := ((hcont_pot θ_star).continuousAt (x := kerrXiD γ R)).tendsto.eventually
      (Iio_mem_nhds hmin_lt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev0.and hev1)
    let ξ := kerrXiD γ R + δ / 2
    have hξ_gt : kerrXiD γ R < ξ := by dsimp [ξ]; linarith only [hδ_pos]
    have hξ_crit : kerrCritXi γ < ξ := hxd_gt.trans hξ_gt
    have hdist : dist ξ (kerrXiD γ R) < δ := by
      rw [Real.dist_eq]; dsimp [ξ]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    obtain ⟨h0_gt, hstar_lt⟩ := hδ hdist
    have hθ_star_mem : θ_star ∈ Set.Icc 0 (2 * Real.pi) := by
      have hord := kerrMinTheta_lt_kerrMaxTheta hγ hxd_gt
      exact ⟨hord.1.le, (hord.2.1.trans hord.2.2).le⟩
    have hmin_le : kerrPotential γ ξ (kerrMinTheta γ ξ) ≤ kerrPotential γ ξ θ_star := by
      have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit
      have hθ1_star : θ_star < 3 * Real.pi / 2 - kerrBeta γ :=
        (kerrMinTheta_mem_Ioo hγ hxd_gt).2
      have hθ_star_lt_max : θ_star < kerrMaxTheta γ ξ :=
        hθ1_star.trans (kerrMaxTheta_mem_Ioo hγ hξ_crit).1
      rcases le_total θ_star (kerrMinTheta γ ξ) with hle | hge
      · exact (kerrPotential_strictAntiOn_left hγ hξ_crit).antitoneOn
          ⟨hθ_star_mem.1, hle⟩ ⟨hord.1.le, le_rfl⟩ hle
      · exact (kerrPotential_strictMonoOn_mid hγ hξ_crit).monotoneOn
          ⟨le_rfl, hord.2.1.le⟩ ⟨hge, hθ_star_lt_max.le⟩ hge
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Icc'
      (kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit).1.le
      (contDiff_kerrPotential γ ξ).continuous.continuousOn
      ⟨(hmin_le.trans hstar_lt.le), h0_gt.le⟩
    obtain ⟨η, θ, Z, hη0, hθ0, hZ0, hODE, _⟩ :=
      existsUnique_global_kerrPolarODE γ (kerrEta γ ξ θ₀) θ₀ 0
    refine ⟨ξ, hξ_gt, θ₀, ⟨hθ₀_mem.1, lt_of_le_of_lt hθ₀_mem.2
        ((kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit).2.1.trans
          (kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit).2.2)⟩,
      η, θ, Z, hODE, hZ0, hθ0, ?_, hθ₀_eq⟩
    rw [hη0, kerrConservedXi_kerrEta]
  · have h2pi_lt : kerrPotential γ (kerrXiD γ R) (2 * Real.pi) < R ^ 2 := by
      have h2 := (kerrMinTheta_lt_kerrMaxTheta hγ hxd_gt).2.2
      rw [← hmax_xd, kerrMaxPotential_apply]
      exact kerrPotential_strictAntiOn_right hγ hxd_gt ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ h2
    have hev := ((hcont_pot (2 * Real.pi)).continuousAt (x := kerrXiD γ R)).tendsto.eventually
      (Iio_mem_nhds h2pi_lt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let ξ := max ((kerrCritXi γ + kerrXiD γ R) / 2) (kerrXiD γ R - δ / 2)
    have hξ_gt : kerrCritXi γ < ξ := lt_of_lt_of_le (by linarith only [hxd_gt]) (le_max_left _ _)
    have hξ_lt : ξ < kerrXiD γ R := max_lt (by linarith only [hxd_gt]) (by linarith only [hδ_pos])
    have hdist : dist ξ (kerrXiD γ R) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_lt)]
      have hge := le_max_right ((kerrCritXi γ + kerrXiD γ R) / 2) (kerrXiD γ R - δ / 2)
      change kerrXiD γ R - δ / 2 ≤ ξ at hge
      linarith only [hge, hδ_pos]
    have hpot_2pi : kerrPotential γ ξ (2 * Real.pi) < R ^ 2 := hδ hdist
    have hpot_max : R ^ 2 < kerrPotential γ ξ (kerrMaxTheta γ ξ) := by
      rw [← kerrMaxPotential_apply, ← hmax_xd]
      exact strictAntiOn_kerrMaxPotential hγ hξ_gt hxd_gt hξ_lt
    have hmax_lt_2pi : kerrMaxTheta γ ξ < 2 * Real.pi :=
      (kerrMinTheta_lt_kerrMaxTheta hγ hξ_gt).2.2
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Icc' hmax_lt_2pi.le
      (contDiff_kerrPotential γ ξ).continuous.continuousOn ⟨hpot_2pi.le, hpot_max.le⟩
    have hθ₀_ne1 : θ₀ ≠ kerrMaxTheta γ ξ := fun h ↦ by
      rw [h] at hθ₀_eq; linarith only [hθ₀_eq, hpot_max]
    have hθ₀_ne2 : θ₀ ≠ 2 * Real.pi := fun h ↦ by
      rw [h] at hθ₀_eq; linarith only [hθ₀_eq, hpot_2pi]
    obtain ⟨η, θ, Z, hη0, hθ0, hZ0, hODE, _⟩ :=
      existsUnique_global_kerrPolarODE γ (kerrEta γ ξ θ₀) θ₀ 0
    refine ⟨ξ, ⟨hξ_gt, hξ_lt⟩, θ₀,
      ⟨lt_of_le_of_ne hθ₀_mem.1 hθ₀_ne1.symm, lt_of_le_of_ne hθ₀_mem.2 hθ₀_ne2⟩,
      η, θ, Z, hODE, hZ0, hθ0, ?_, hθ₀_eq⟩
    rw [hη0, kerrConservedXi_kerrEta]

/-- Joint non-vacuity witness for the subcritical/critical Case (b) escape branch `ξ ≤ ξ_c`. -/
theorem kerrDimer_midR_escape_subcrit_nonempty {γ : ℝ} (hγ : 0 < γ) :
    ∃ R ∈ Set.Ioo (1 / Real.sqrt (1 + γ ^ 2)) γ⁻¹,
      ∃ ξ ≤ kerrCritXi γ, ∃ θ₀ ∈ Set.Ico 0 (2 * Real.pi), ∃ η θ Z : ℝ → ℝ,
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ ∧
      kerrPotential γ ξ θ₀ = R ^ 2 := by
  have hcrit := kerrPotential_at_critXi hγ
  set θ_c := 3 * Real.pi / 2 - kerrBeta γ
  have hθ_c_mem : θ_c ∈ Set.Ico 0 (2 * Real.pi) := hcrit.1
  have h2pi_lt : kerrPotential γ (kerrCritXi γ) (2 * Real.pi) < 1 / γ ^ 2 := by
    rw [← hcrit.2.2.2.1]
    exact hcrit.2.2.2.2 ⟨hθ_c_mem.1, hθ_c_mem.2.le⟩ ⟨by positivity, le_rfl⟩ hθ_c_mem.2
  have hlo_lt : 1 / Real.sqrt (1 + γ ^ 2) < γ⁻¹ := by
    rw [one_div, inv_lt_inv₀ (Real.sqrt_pos.mpr (by positivity)) hγ]
    calc γ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq hγ.le).symm
      _ < Real.sqrt (1 + γ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg γ) (by linarith only)
  have hsqrt_2pi_lt : Real.sqrt (kerrPotential γ (kerrCritXi γ) (2 * Real.pi)) < γ⁻¹ := by
    rw [← Real.sqrt_sq (inv_pos.mpr hγ).le]
    exact Real.sqrt_lt_sqrt (kerrPotential_nonneg _ _ _) (by simpa [inv_pow, one_div] using h2pi_lt)
  set a := max (1 / Real.sqrt (1 + γ ^ 2))
    (Real.sqrt (kerrPotential γ (kerrCritXi γ) (2 * Real.pi)))
  have ha_lt : a < γ⁻¹ := max_lt hlo_lt hsqrt_2pi_lt
  set R := (a + γ⁻¹) / 2
  have ha_le1 : 1 / Real.sqrt (1 + γ ^ 2) ≤ a := le_max_left _ _
  have hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R := by dsimp [R]; linarith only [ha_le1, ha_lt]
  have hR_hi : R < γ⁻¹ := by dsimp [R]; linarith only [ha_lt]
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  have h2pi_lt_R2 : kerrPotential γ (kerrCritXi γ) (2 * Real.pi) < R ^ 2 := by
    have ha_ge : Real.sqrt (kerrPotential γ (kerrCritXi γ) (2 * Real.pi)) ≤ a := le_max_right _ _
    have hlt : Real.sqrt (kerrPotential γ (kerrCritXi γ) (2 * Real.pi)) < R := by
      dsimp [R]; linarith only [ha_ge, ha_lt]
    rw [← Real.sq_sqrt (kerrPotential_nonneg _ _ _)]
    have hnn := Real.sqrt_nonneg (kerrPotential γ (kerrCritXi γ) (2 * Real.pi))
    exact sq_lt_sq' (by linarith only [hR_pos, hlt, hnn]) hlt
  have hR2_lt_c : R ^ 2 < kerrPotential γ (kerrCritXi γ) θ_c := by
    rw [hcrit.2.2.2.1]
    have hsq : (γ⁻¹) ^ 2 = 1 / γ ^ 2 := by rw [inv_pow, one_div]
    nlinarith only [hR_pos, hR_hi, hsq]
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Icc' hθ_c_mem.2.le
    (contDiff_kerrPotential γ (kerrCritXi γ)).continuous.continuousOn
    ⟨h2pi_lt_R2.le, hR2_lt_c.le⟩
  have hθ₀_ne : θ₀ ≠ 2 * Real.pi := fun h ↦ by rw [h] at hθ₀_eq; linarith only [hθ₀_eq, h2pi_lt_R2]
  obtain ⟨η, θ, Z, hη0, hθ0, hZ0, hODE, _⟩ :=
    existsUnique_global_kerrPolarODE γ (kerrEta γ (kerrCritXi γ) θ₀) θ₀ 0
  refine ⟨R, ⟨hR_lo, hR_hi⟩, kerrCritXi γ, le_rfl, θ₀,
    ⟨hθ_c_mem.1.trans hθ₀_mem.1, lt_of_le_of_ne hθ₀_mem.2 hθ₀_ne⟩,
    η, θ, Z, hODE, hZ0, hθ0, ?_, hθ₀_eq⟩
  rw [hη0, kerrConservedXi_kerrEta]

end Papers.arxiv_2303_14493
