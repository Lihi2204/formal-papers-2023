module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyondo Josephine, Henry Kasumba,
   "Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities",
   arXiv:2306.00692, https://arxiv.org/abs/2306.00692, DOI:
   https://doi.org/10.1016/j.physa.2023.129387. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00692.DispersionAnalysis
public import Papers.arxiv_2306_00692.EquilibriumVelocity

/-!
# Sharp Linear Stability Criterion and Instability Counterexample

Formalization of the sharp linear stability criteria, two-class dispersion root
characterizations, `tableOneGeometry` instability counterexample, and stable non-vacuity witness for
Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using
Proportional Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sharp linear stability and instability criteria**: necessary and sufficient criterion
   `re_stabilityRootPlus_neg_iff_prod` ($\mathrm{Re}(r_+) < 0 \iff \psi v_e'(\psi v_e' + p') < 0$),
   instability counterpart `re_stabilityRootPlus_pos_iff_prod`, and decreasing-velocity
   equivalences `re_stabilityRootPlus_neg_iff` and `re_stabilityRootPlus_pos_iff`.
2. **Two-class dispersion roots and Greenshields specializations**: `motoStabilityRootPlus`,
   `motoStabilityRootMinus`, `carStabilityRootPlus`, and `carStabilityRootMinus` with `_def` API
   lemmas, block-determinant characterizations `det_motoStabilityBlock_eq_zero_iff` and
   `det_carStabilityBlock_eq_zero_iff`, unconditional damping of the minus branches
   (`motoStabilityRootMinus_re_neg`, `carStabilityRootMinus_re_neg`), sharp criteria for the plus
   branches, and direct specializations to `motoEqSpeed` and `carEqSpeed`
   (`motoStabilityRootPlus_greenshields_re_neg_iff`,
   `carStabilityRootPlus_greenshields_re_neg_iff`).
3. **Instability counterexample and stable non-vacuity witness**: explicit refutation
   `motoStabilityRootPlus_re_pos_tableOne_fifth` and exponential growth witness
   `exists_exponential_growth_normalMode_tableOne_fifth` on `tableOneGeometry (1 / 5)` at
   $\rho_0 = 1 / 10$ with `motoEqSpeed` and `carEqSpeed`, together with the simultaneous stability
   witness `stableWitnessGeometry` and `stableWitness_stability`.

## Main declarations

- `Papers.arxiv_2306_00692.re_stabilityRootPlus_neg_iff_prod`,
  `Papers.arxiv_2306_00692.re_stabilityRootPlus_pos_iff_prod`,
  `Papers.arxiv_2306_00692.re_stabilityRootPlus_neg_iff`,
  `Papers.arxiv_2306_00692.re_stabilityRootPlus_pos_iff`.
- `Papers.arxiv_2306_00692.motoStabilityRootPlus`,
  `Papers.arxiv_2306_00692.motoStabilityRootMinus`,
  `Papers.arxiv_2306_00692.carStabilityRootPlus`,
  `Papers.arxiv_2306_00692.carStabilityRootMinus`,
  `Papers.arxiv_2306_00692.det_motoStabilityBlock_eq_zero_iff`,
  `Papers.arxiv_2306_00692.det_carStabilityBlock_eq_zero_iff`,
  `Papers.arxiv_2306_00692.motoStabilityRootMinus_re_neg`,
  `Papers.arxiv_2306_00692.carStabilityRootMinus_re_neg`,
  `Papers.arxiv_2306_00692.motoStabilityRootPlus_re_neg_iff`,
  `Papers.arxiv_2306_00692.motoStabilityRootPlus_re_pos_iff`,
  `Papers.arxiv_2306_00692.carStabilityRootPlus_re_neg_iff`,
  `Papers.arxiv_2306_00692.carStabilityRootPlus_re_pos_iff`,
  `Papers.arxiv_2306_00692.motoStabilityRootPlus_greenshields_re_neg_iff`,
  `Papers.arxiv_2306_00692.carStabilityRootPlus_greenshields_re_neg_iff`.
- `Papers.arxiv_2306_00692.motoStabilityRootPlus_re_pos_tableOne_fifth`,
  `Papers.arxiv_2306_00692.exists_exponential_growth_normalMode_tableOne_fifth`,
  `Papers.arxiv_2306_00692.stableWitnessGeometry`,
  `Papers.arxiv_2306_00692.isPhysical_stableWitnessGeometry`,
  `Papers.arxiv_2306_00692.stableWitness_stability`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 5
  (`\label{stabilitycondition1}`, lines 693–705) and Table
  `\label{ParameterValues}` (lines 710–735).

## Formalization Notes

- **Statement discrepancy (`\label{stabilitycondition1}`, lines
  698–704)**: simplifying $-1 + \sqrt{\frac{1}{2}(\sqrt{R_i^2 + I_i^2} + R_i)} < 0$ yields
  $\psi_i v_{ei}'(\psi_i v_{ei}' + p_i'(\rho_{i0})) < 0$; dividing by $\psi_i v_{ei}' < 0$ reverses
  the inequality to $-p_i'(\rho_{i0}) < \psi_i v_{ei}'$, whereas equations
  `\label{stabilitycondition1}` and `\label{stabilitycondition2}` print
  $\psi_m v_{em}' < -p_m'(\rho_{m0})$ and $\psi_c v_{em}' < -p_c'(\rho_{c0})$ (also writing
  $v_{em}'$ for $v_{ec}'$). Refuted on `tableOneGeometry (1 / 5)` at $\rho_0 = 1 / 10$ by
  `motoStabilityRootPlus_re_pos_tableOne_fifth` and
  `exists_exponential_growth_normalMode_tableOne_fifth`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open Complex
open scoped Matrix

/-! ### 1. Sharp Linear Stability Criterion -/

private lemma stabilityDisc_sq_diff (pDeriv ψ veDeriv ρ0 τ k : ℝ) :
    (2 - stabilityDiscRealPart pDeriv ρ0 τ k) ^ 2 -
      (stabilityDiscRealPart pDeriv ρ0 τ k ^ 2 +
        stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k ^ 2) =
      -(16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 * (ψ * veDeriv * (ψ * veDeriv + pDeriv))) := by
  rw [stabilityDiscRealPart_def, stabilityDiscImagCoeff_def]
  ring

private lemma two_sub_stabilityDiscRealPart_pos (pDeriv ρ0 τ k : ℝ) :
    0 < 2 - stabilityDiscRealPart pDeriv ρ0 τ k := by
  rw [stabilityDiscRealPart_def]
  have hsq : 0 ≤ pDeriv ^ 2 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 := by positivity
  linarith

/-- Sharp linear stability criterion for the plus branch $r_+$: for $k \ne 0$, $\rho_0 > 0$, and
$\tau > 0$, $\mathrm{Re}(r_+) < 0 \iff \psi v_e'(\psi v_e' + p') < 0$. -/
theorem re_stabilityRootPlus_neg_iff_prod {v0 ρ0 pDeriv ψ veDeriv τ k : ℝ}
    (hk : k ≠ 0) (hρ : 0 < ρ0) (hτ : 0 < τ) :
    (stabilityRootPlus v0 ρ0 pDeriv ψ veDeriv τ k).re < 0 ↔
      ψ * veDeriv * (ψ * veDeriv + pDeriv) < 0 := by
  let R := stabilityDiscRealPart pDeriv ρ0 τ k
  let I := stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k
  have h2R : 0 < 2 - R := two_sub_stabilityDiscRealPart_pos pDeriv ρ0 τ k
  have hcoef : 0 < 16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 := by
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    positivity
  rw [re_stabilityRootPlus]
  change (-1 + Real.sqrt ((Real.sqrt (R ^ 2 + I ^ 2) + R) / 2)) / (2 * τ) < 0 ↔ _
  rw [div_lt_iff₀ (by linarith : 0 < 2 * τ), zero_mul, neg_add_lt_iff_lt_add, add_zero,
    Real.sqrt_lt' one_pos, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  rw [show (1 : ℝ) ^ 2 * 2 = 2 by norm_num, ← lt_sub_iff_add_lt, Real.sqrt_lt' h2R]
  have hdiff : (2 - R) ^ 2 - (R ^ 2 + I ^ 2) =
      -(16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 * (ψ * veDeriv * (ψ * veDeriv + pDeriv))) :=
    stabilityDisc_sq_diff pDeriv ψ veDeriv ρ0 τ k
  constructor <;> intro h
  · have hneg :
        16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 * (ψ * veDeriv * (ψ * veDeriv + pDeriv)) < 0 := by
      linarith
    nlinarith
  · have hneg :
        16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 * (ψ * veDeriv * (ψ * veDeriv + pDeriv)) < 0 :=
      mul_neg_of_pos_of_neg hcoef h
    linarith

/-- Sharp linear instability criterion for the plus branch $r_+$: for $k \ne 0$, $\rho_0 > 0$,
and $\tau > 0$, $0 < \mathrm{Re}(r_+) \iff 0 < \psi v_e'(\psi v_e' + p')$. -/
theorem re_stabilityRootPlus_pos_iff_prod {v0 ρ0 pDeriv ψ veDeriv τ k : ℝ}
    (hk : k ≠ 0) (hρ : 0 < ρ0) (hτ : 0 < τ) :
    0 < (stabilityRootPlus v0 ρ0 pDeriv ψ veDeriv τ k).re ↔
      0 < ψ * veDeriv * (ψ * veDeriv + pDeriv) := by
  let R := stabilityDiscRealPart pDeriv ρ0 τ k
  let I := stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k
  have h2R : 0 < 2 - R := two_sub_stabilityDiscRealPart_pos pDeriv ρ0 τ k
  have hcoef : 0 < 16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 := by
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    positivity
  rw [re_stabilityRootPlus]
  change 0 < (-1 + Real.sqrt ((Real.sqrt (R ^ 2 + I ^ 2) + R) / 2)) / (2 * τ) ↔ _
  rw [lt_div_iff₀ (by linarith : 0 < 2 * τ), zero_mul, lt_neg_add_iff_add_lt, add_zero,
    Real.lt_sqrt zero_le_one, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  rw [show (1 : ℝ) ^ 2 * 2 = 2 by norm_num, ← sub_lt_iff_lt_add, Real.lt_sqrt h2R.le]
  have hdiff : (2 - R) ^ 2 - (R ^ 2 + I ^ 2) =
      -(16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 * (ψ * veDeriv * (ψ * veDeriv + pDeriv))) :=
    stabilityDisc_sq_diff pDeriv ψ veDeriv ρ0 τ k
  constructor <;> intro h
  · have hpos :
        0 < 16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 * (ψ * veDeriv * (ψ * veDeriv + pDeriv)) := by
      linarith
    exact (mul_pos_iff_of_pos_left hcoef).mp hpos
  · have hpos :
        0 < 16 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 * (ψ * veDeriv * (ψ * veDeriv + pDeriv)) :=
      mul_pos hcoef h
    linarith

/-- Sharp linear stability condition in the decreasing-velocity regime ($\psi > 0$, $v_e' < 0$):
$\mathrm{Re}(r_+) < 0 \iff -p' < \psi v_e'$. -/
theorem re_stabilityRootPlus_neg_iff {v0 ρ0 pDeriv ψ veDeriv τ k : ℝ}
    (hk : k ≠ 0) (hρ : 0 < ρ0) (hτ : 0 < τ) (hψ : 0 < ψ) (hve : veDeriv < 0) :
    (stabilityRootPlus v0 ρ0 pDeriv ψ veDeriv τ k).re < 0 ↔ -pDeriv < ψ * veDeriv := by
  rw [re_stabilityRootPlus_neg_iff_prod hk hρ hτ]
  have hneg : ψ * veDeriv < 0 := mul_neg_of_pos_of_neg hψ hve
  rw [mul_neg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro h
    right
    exact ⟨hneg, by linarith⟩

/-- Sharp linear instability condition in the decreasing-velocity regime ($\psi > 0$, $v_e' < 0$):
$0 < \mathrm{Re}(r_+) \iff \psi v_e' < -p'$. -/
theorem re_stabilityRootPlus_pos_iff {v0 ρ0 pDeriv ψ veDeriv τ k : ℝ}
    (hk : k ≠ 0) (hρ : 0 < ρ0) (hτ : 0 < τ) (hψ : 0 < ψ) (hve : veDeriv < 0) :
    0 < (stabilityRootPlus v0 ρ0 pDeriv ψ veDeriv τ k).re ↔ ψ * veDeriv < -pDeriv := by
  rw [re_stabilityRootPlus_pos_iff_prod hk hρ hτ]
  have hneg : ψ * veDeriv < 0 := mul_neg_of_pos_of_neg hψ hve
  rw [mul_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro h
    right
    exact ⟨hneg, by linarith⟩

/-! ### 2. Two-Class Dispersion Roots and Sharp Criteria -/

/-- Plus dispersion root $r_{m+}$ for the motorcycle class in the two-class Aw–Rascle model. -/
noncomputable def motoStabilityRootPlus (cfg : TrafficGeometry) (vEqMoto : ℝ → ℝ)
    (vEqMoto' ρm0 k : ℝ) : ℂ :=
  stabilityRootPlus (vEqMoto (psiMoto cfg * ρm0)) ρm0 (motoPressureDeriv cfg ρm0)
    (psiMoto cfg) vEqMoto' cfg.tauMoto k

/-- Minus dispersion root $r_{m-}$ for the motorcycle class in the two-class Aw–Rascle model. -/
noncomputable def motoStabilityRootMinus (cfg : TrafficGeometry) (vEqMoto : ℝ → ℝ)
    (vEqMoto' ρm0 k : ℝ) : ℂ :=
  stabilityRootMinus (vEqMoto (psiMoto cfg * ρm0)) ρm0 (motoPressureDeriv cfg ρm0)
    (psiMoto cfg) vEqMoto' cfg.tauMoto k

/-- Plus dispersion root $r_{c+}$ for the car class in the two-class Aw–Rascle model. -/
noncomputable def carStabilityRootPlus (cfg : TrafficGeometry) (vEqCar : ℝ → ℝ)
    (vEqCar' ρc0 k : ℝ) : ℂ :=
  stabilityRootPlus (vEqCar (psiCar cfg * ρc0)) ρc0 (carPressureDeriv cfg ρc0)
    (psiCar cfg) vEqCar' cfg.tauCar k

/-- Minus dispersion root $r_{c-}$ for the car class in the two-class Aw–Rascle model. -/
noncomputable def carStabilityRootMinus (cfg : TrafficGeometry) (vEqCar : ℝ → ℝ)
    (vEqCar' ρc0 k : ℝ) : ℂ :=
  stabilityRootMinus (vEqCar (psiCar cfg * ρc0)) ρc0 (carPressureDeriv cfg ρc0)
    (psiCar cfg) vEqCar' cfg.tauCar k

section TwoClassRootsAPI

variable (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ) (vEqMoto' vEqCar' ρm0 ρc0 k : ℝ)

/-- Defining formula for `motoStabilityRootPlus`. -/
theorem motoStabilityRootPlus_def :
    motoStabilityRootPlus cfg vEqMoto vEqMoto' ρm0 k =
      stabilityRootPlus (vEqMoto (psiMoto cfg * ρm0)) ρm0 (motoPressureDeriv cfg ρm0)
        (psiMoto cfg) vEqMoto' cfg.tauMoto k := rfl

/-- Defining formula for `motoStabilityRootMinus`. -/
theorem motoStabilityRootMinus_def :
    motoStabilityRootMinus cfg vEqMoto vEqMoto' ρm0 k =
      stabilityRootMinus (vEqMoto (psiMoto cfg * ρm0)) ρm0 (motoPressureDeriv cfg ρm0)
        (psiMoto cfg) vEqMoto' cfg.tauMoto k := rfl

/-- Defining formula for `carStabilityRootPlus`. -/
theorem carStabilityRootPlus_def :
    carStabilityRootPlus cfg vEqCar vEqCar' ρc0 k =
      stabilityRootPlus (vEqCar (psiCar cfg * ρc0)) ρc0 (carPressureDeriv cfg ρc0)
        (psiCar cfg) vEqCar' cfg.tauCar k := rfl

/-- Defining formula for `carStabilityRootMinus`. -/
theorem carStabilityRootMinus_def :
    carStabilityRootMinus cfg vEqCar vEqCar' ρc0 k =
      stabilityRootMinus (vEqCar (psiCar cfg * ρc0)) ρc0 (carPressureDeriv cfg ρc0)
        (psiCar cfg) vEqCar' cfg.tauCar k := rfl

end TwoClassRootsAPI

/-- Characterization of $\det J_m = 0$ via the motorcycle dispersion roots $r_{m\pm}$. -/
theorem det_motoStabilityBlock_eq_zero_iff {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    (vEqMoto : ℝ → ℝ) (vEqMoto' ρm0 k : ℝ) (r : ℂ) :
    (motoStabilityBlock cfg vEqMoto vEqMoto' ρm0 k r).det = 0 ↔
      r = motoStabilityRootPlus cfg vEqMoto vEqMoto' ρm0 k ∨
        r = motoStabilityRootMinus cfg vEqMoto vEqMoto' ρm0 k := by
  rw [motoStabilityBlock_def, motoStabilityRootPlus_def, motoStabilityRootMinus_def]
  exact det_stabilityClassBlock_eq_zero_iff hcfg.tauMoto_pos.ne' r

/-- Characterization of $\det J_c = 0$ via the car dispersion roots $r_{c\pm}$. -/
theorem det_carStabilityBlock_eq_zero_iff {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    (vEqCar : ℝ → ℝ) (vEqCar' ρc0 k : ℝ) (r : ℂ) :
    (carStabilityBlock cfg vEqCar vEqCar' ρc0 k r).det = 0 ↔
      r = carStabilityRootPlus cfg vEqCar vEqCar' ρc0 k ∨
        r = carStabilityRootMinus cfg vEqCar vEqCar' ρc0 k := by
  rw [carStabilityBlock_def, carStabilityRootPlus_def, carStabilityRootMinus_def]
  exact det_stabilityClassBlock_eq_zero_iff hcfg.tauCar_pos.ne' r

/-- Unconditional damping of the motorcycle minus root $r_{m-}$ for physically admissible
parameters. -/
theorem motoStabilityRootMinus_re_neg {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    (vEqMoto : ℝ → ℝ) (vEqMoto' ρm0 k : ℝ) :
    (motoStabilityRootMinus cfg vEqMoto vEqMoto' ρm0 k).re < 0 := by
  rw [motoStabilityRootMinus_def]
  exact re_stabilityRootMinus_neg hcfg.tauMoto_pos

/-- Unconditional damping of the car minus root $r_{c-}$ for physically admissible parameters. -/
theorem carStabilityRootMinus_re_neg {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    (vEqCar : ℝ → ℝ) (vEqCar' ρc0 k : ℝ) :
    (carStabilityRootMinus cfg vEqCar vEqCar' ρc0 k).re < 0 := by
  rw [carStabilityRootMinus_def]
  exact re_stabilityRootMinus_neg hcfg.tauCar_pos

/-- Sharp motorcycle linear stability equivalence: for physical parameters, $k \ne 0$,
$\rho_{m0} > 0$, and $v_{em}' < 0$,
$\mathrm{Re}(r_{m+}) < 0 \iff -p_m'(\rho_{m0}) < \psi_m v_{em}'$. -/
theorem motoStabilityRootPlus_re_neg_iff {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    (vEqMoto : ℝ → ℝ) {vEqMoto' ρm0 k : ℝ} (hm0 : 0 < ρm0) (hk : k ≠ 0) (hvem : vEqMoto' < 0) :
    (motoStabilityRootPlus cfg vEqMoto vEqMoto' ρm0 k).re < 0 ↔
      -motoPressureDeriv cfg ρm0 < psiMoto cfg * vEqMoto' := by
  rw [motoStabilityRootPlus_def]
  exact re_stabilityRootPlus_neg_iff hk hm0 hcfg.tauMoto_pos (psiMoto_pos hcfg) hvem

/-- Sharp motorcycle linear instability equivalence: for physical parameters, $k \ne 0$,
$\rho_{m0} > 0$, and $v_{em}' < 0$,
$0 < \mathrm{Re}(r_{m+}) \iff \psi_m v_{em}' < -p_m'(\rho_{m0})$. -/
theorem motoStabilityRootPlus_re_pos_iff {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    (vEqMoto : ℝ → ℝ) {vEqMoto' ρm0 k : ℝ} (hm0 : 0 < ρm0) (hk : k ≠ 0) (hvem : vEqMoto' < 0) :
    0 < (motoStabilityRootPlus cfg vEqMoto vEqMoto' ρm0 k).re ↔
      psiMoto cfg * vEqMoto' < -motoPressureDeriv cfg ρm0 := by
  rw [motoStabilityRootPlus_def]
  exact re_stabilityRootPlus_pos_iff hk hm0 hcfg.tauMoto_pos (psiMoto_pos hcfg) hvem

/-- Sharp car linear stability equivalence: for physical parameters, $k \ne 0$,
$\rho_{c0} > 0$, and $v_{ec}' < 0$,
$\mathrm{Re}(r_{c+}) < 0 \iff -p_c'(\rho_{c0}) < \psi_c v_{ec}'$. -/
theorem carStabilityRootPlus_re_neg_iff {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    (vEqCar : ℝ → ℝ) {vEqCar' ρc0 k : ℝ} (hc0 : 0 < ρc0) (hk : k ≠ 0) (hvec : vEqCar' < 0) :
    (carStabilityRootPlus cfg vEqCar vEqCar' ρc0 k).re < 0 ↔
      -carPressureDeriv cfg ρc0 < psiCar cfg * vEqCar' := by
  rw [carStabilityRootPlus_def]
  exact re_stabilityRootPlus_neg_iff hk hc0 hcfg.tauCar_pos (psiCar_pos hcfg) hvec

/-- Sharp car linear instability equivalence: for physical parameters, $k \ne 0$,
$\rho_{c0} > 0$, and $v_{ec}' < 0$,
$0 < \mathrm{Re}(r_{c+}) \iff \psi_c v_{ec}' < -p_c'(\rho_{c0})$. -/
theorem carStabilityRootPlus_re_pos_iff {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    (vEqCar : ℝ → ℝ) {vEqCar' ρc0 k : ℝ} (hc0 : 0 < ρc0) (hk : k ≠ 0) (hvec : vEqCar' < 0) :
    0 < (carStabilityRootPlus cfg vEqCar vEqCar' ρc0 k).re ↔
      psiCar cfg * vEqCar' < -carPressureDeriv cfg ρc0 := by
  rw [carStabilityRootPlus_def]
  exact re_stabilityRootPlus_pos_iff hk hc0 hcfg.tauCar_pos (psiCar_pos hcfg) hvec

/-- Specialization of `motoStabilityRootPlus_re_neg_iff` to the modified Greenshields equilibrium
velocity `motoEqSpeed cfg` with slope `motoEqSpeedAODeriv cfg`. -/
theorem motoStabilityRootPlus_greenshields_re_neg_iff {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {ρm0 k : ℝ} (hm0 : 0 < ρm0) (hk : k ≠ 0) :
    (motoStabilityRootPlus cfg (motoEqSpeed cfg) (motoEqSpeedAODeriv cfg) ρm0 k).re < 0 ↔
      -motoPressureDeriv cfg ρm0 < psiMoto cfg * motoEqSpeedAODeriv cfg :=
  motoStabilityRootPlus_re_neg_iff hcfg (motoEqSpeed cfg) hm0 hk (motoEqSpeedAODeriv_neg hcfg)

/-- Specialization of `carStabilityRootPlus_re_neg_iff` to the modified Greenshields equilibrium
velocity `carEqSpeed cfg` with slope `carEqSpeedAODeriv cfg`. -/
theorem carStabilityRootPlus_greenshields_re_neg_iff {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {ρc0 k : ℝ} (hc0 : 0 < ρc0) (hk : k ≠ 0) :
    (carStabilityRootPlus cfg (carEqSpeed cfg) (carEqSpeedAODeriv cfg) ρc0 k).re < 0 ↔
      -carPressureDeriv cfg ρc0 < psiCar cfg * carEqSpeedAODeriv cfg :=
  carStabilityRootPlus_re_neg_iff hcfg (carEqSpeed cfg) hc0 hk (carEqSpeedAODeriv_neg hcfg)

/-! ### 3. Instability Counterexample and Non-Vacuity Witness -/

/-- Instability witness on `tableOneGeometry (1 / 5)` at $\rho_0 = 1 / 10$
($\rho_{m0} = 1 / 50$, $k = 1$) with `motoEqSpeed cfg` and `motoEqSpeedAODeriv cfg`: the printed
inequality $\psi_m v_{em}' < -p_m'(\rho_{m0})$ holds below jam occupancy, yet the motorcycle plus
dispersion root satisfies $0 < \mathrm{Re}(r_{m+})$. -/
theorem motoStabilityRootPlus_re_pos_tableOne_fifth :
    let cfg := tableOneGeometry (1 / 5)
    let ρm0 := motoDensity cfg (1 / 10)
    let vEm' := motoEqSpeedAODeriv cfg
    cfg.IsPhysical ∧
    ρm0 = 1 / 50 ∧
    psiMoto cfg * ρm0 < cfg.maxAOMoto ∧
    HasDerivAt (motoEqSpeed cfg) vEm' (psiMoto cfg * ρm0) ∧
    psiMoto cfg * vEm' < -motoPressureDeriv cfg ρm0 ∧
    0 < (motoStabilityRootPlus cfg (motoEqSpeed cfg) vEm' ρm0 1).re := by
  intro cfg ρm0 vEm'
  have hphys : cfg.IsPhysical := isPhysical_tableOneGeometry_fifth
  have hρ : ρm0 = 1 / 50 := by
    dsimp only [ρm0, cfg]
    rw [motoDensity_def, tableOneGeometry_motoProp]
    norm_num
  have hψ : psiMoto cfg = 166 / 75 := psi_tableOne_fifth.2
  have hmax : cfg.maxAOMoto = 17 / 20 := by
    dsimp only [cfg]
    rw [tableOneGeometry_maxAOMoto]
    norm_num
  have hspd : cfg.maxSpeedMoto = 11 := tableOneGeometry_maxSpeedMoto (1 / 5)
  have hgam : cfg.gammaMoto = 223 / 100 := by
    dsimp only [cfg]
    rw [tableOneGeometry_gammaMoto]
    norm_num
  have hao : psiMoto cfg * ρm0 < cfg.maxAOMoto := by
    rw [hψ, hρ, hmax]
    norm_num
  have hvem_deriv : HasDerivAt (motoEqSpeed cfg) vEm' (psiMoto cfg * ρm0) :=
    hasDerivAt_motoEqSpeed_of_lt cfg hao
  have hvem_neg : vEm' < 0 := motoEqSpeedAODeriv_neg hphys
  have hp_upper : motoPressureDeriv cfg ρm0 < 1 := by
    rw [motoPressureDeriv_def, hρ, hψ, hgam]
    have hpow1 : (166 / 75 : ℝ) ^ (223 / 100 : ℝ) ≤ (166 / 75 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpow1' : (166 / 75 : ℝ) ^ (3 : ℝ) < 12 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hpow2 : (1 / 50 : ℝ) ^ ((223 / 100 : ℝ) - 1) ≤ (1 / 50 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hmul :
        (166 / 75 : ℝ) ^ (223 / 100 : ℝ) * (1 / 50 : ℝ) ^ ((223 / 100 : ℝ) - 1) ≤
          12 * (1 / 50) :=
      mul_le_mul (hpow1.trans hpow1'.le) (hpow2.trans_eq (Real.rpow_one _))
        (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  have hcond : psiMoto cfg * vEm' < -motoPressureDeriv cfg ρm0 := by
    have hlhs : psiMoto cfg * vEm' = -(7304 / 255) := by
      dsimp only [vEm']
      rw [motoEqSpeedAODeriv_def, hψ, hspd, hmax]
      norm_num
    linarith
  have hinstab : 0 < (motoStabilityRootPlus cfg (motoEqSpeed cfg) vEm' ρm0 1).re :=
    (motoStabilityRootPlus_re_pos_iff hphys (motoEqSpeed cfg)
      (by linarith) one_ne_zero hvem_neg).mpr hcond
  exact ⟨hphys, hρ, hao, hvem_deriv, hcond, hinstab⟩

/-- Exponential growth witness for `motoStabilityRootPlus_re_pos_tableOne_fifth`: there exists a
nontrivial real normal-mode solution to `SatisfiesLinearizedAR` on `tableOneGeometry (1 / 5)` at
$\rho_0 = 1 / 10$, $k = 1$ with `motoEqSpeed cfg` and `carEqSpeed cfg` whose motorcycle density
amplitude diverges exponentially as $t \to +\infty$. -/
theorem exists_exponential_growth_normalMode_tableOne_fifth :
    let cfg := tableOneGeometry (1 / 5)
    let ρm0 := motoDensity cfg (1 / 10)
    let ρc0 := carDensity cfg (1 / 10)
    let vEm' := motoEqSpeedAODeriv cfg
    let vEc' := carEqSpeedAODeriv cfg
    let r := motoStabilityRootPlus cfg (motoEqSpeed cfg) vEm' ρm0 1
    ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ (normalMode (u 2) 1 r 0 0).re ≠ 0 ∧
      SatisfiesLinearizedAR cfg (motoEqSpeed cfg) (carEqSpeed cfg) vEm' vEc' ρm0 ρc0
        (fun s y ↦ (normalMode (u 2) 1 r s y).re)
        (fun s y ↦ (normalMode (u 3) 1 r s y).re)
        (fun s y ↦ (normalMode (u 0) 1 r s y).re)
        (fun s y ↦ (normalMode (u 1) 1 r s y).re) Set.univ ∧
      (∀ t : ℝ, 0 < t → ‖normalMode (u 2) 1 r 0 0‖ < ‖normalMode (u 2) 1 r t 0‖) ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖normalMode (u 2) 1 r t 0‖)
        Filter.atTop Filter.atTop := by
  intro cfg ρm0 ρc0 vEm' vEc' r
  obtain ⟨hphys, hρ, _, _, _, hre_pos⟩ := motoStabilityRootPlus_re_pos_tableOne_fifth
  have hρval : ρm0 = 1 / 50 := hρ
  let u : Fin 4 → ℂ :=
    ![0, 0, (ρm0 : ℂ), Complex.I * (r + motoEqSpeed cfg (psiMoto cfg * ρm0) * Complex.I)]
  have hu2_ne : u 2 ≠ 0 := by
    dsimp only [u]
    change (ρm0 : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (by rw [hρval]; norm_num)
  have hu_ne : u ≠ 0 := fun h ↦ hu2_ne (congrFun h 2)
  have hdet : (motoStabilityBlock cfg (motoEqSpeed cfg) vEm' ρm0 1 r).det = 0 :=
    (det_motoStabilityBlock_eq_zero_iff hphys (motoEqSpeed cfg) vEm' ρm0 1 r).mpr (Or.inl rfl)
  have hJu :
      stabilityDispersionMatrix cfg (motoEqSpeed cfg) (carEqSpeed cfg) vEm' vEc' ρm0 ρc0 1 r *ᵥ u =
        0 := by
    ext i
    match i with
    | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stabilityDispersionMatrix_def, u]
    | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stabilityDispersionMatrix_def, u]
    | 2 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stabilityDispersionMatrix_def,
        motoStabilityBlock_def, stabilityClassBlock_def, Matrix.of_apply, Pi.zero_apply]
      change (0 * u 0 + 0 * u 1) +
        (r + ↑(motoEqSpeed cfg (psiMoto cfg * ρm0)) * Complex.I * ↑(1 : ℝ)) * (ρm0 : ℂ) +
        ↑ρm0 * Complex.I * ↑(1 : ℝ) *
          (Complex.I * (r + ↑(motoEqSpeed cfg (psiMoto cfg * ρm0)) * Complex.I)) = 0
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      simp only [Complex.ofReal_one, mul_one]
      ring_nf
      simp [Complex.I_sq, hI3]
    | 3 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stabilityDispersionMatrix_def,
        motoStabilityBlock_def, stabilityClassBlock_def, Matrix.of_apply, Pi.zero_apply]
      change (0 * u 0 + 0 * u 1) +
        ((r + ↑(motoEqSpeed cfg (psiMoto cfg * ρm0)) * Complex.I * ↑(1 : ℝ)) *
          ↑(motoPressureDeriv cfg ρm0) - ↑(psiMoto cfg * vEm' / cfg.tauMoto)) * (ρm0 : ℂ) +
        (r + ↑(motoEqSpeed cfg (psiMoto cfg * ρm0)) * Complex.I * ↑(1 : ℝ) + ↑(1 / cfg.tauMoto)) *
          (Complex.I * (r + ↑(motoEqSpeed cfg (psiMoto cfg * ρm0)) * Complex.I)) = 0
      have hdet_eq :
          (0 * u 0 + 0 * u 1) +
            ((r + ↑(motoEqSpeed cfg (psiMoto cfg * ρm0)) * Complex.I * ↑(1 : ℝ)) *
              ↑(motoPressureDeriv cfg ρm0) - ↑(psiMoto cfg * vEm' / cfg.tauMoto)) * (ρm0 : ℂ) +
            (r + ↑(motoEqSpeed cfg (psiMoto cfg * ρm0)) * Complex.I * ↑(1 : ℝ) +
              ↑(1 / cfg.tauMoto)) *
              (Complex.I * (r + ↑(motoEqSpeed cfg (psiMoto cfg * ρm0)) * Complex.I)) =
            Complex.I * (motoStabilityBlock cfg (motoEqSpeed cfg) vEm' ρm0 1 r).det := by
        rw [motoStabilityBlock_def, Matrix.det_fin_two, stabilityClassBlock_zero_zero,
          stabilityClassBlock_zero_one, stabilityClassBlock_one_zero, stabilityClassBlock_one_one]
        have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        simp only [Complex.ofReal_one, mul_one]
        ring_nf
        simp [Complex.I_sq, hI3]
        ring
      rw [hdet_eq, hdet, mul_zero]
  refine ⟨u, hu_ne, ?_, normalMode_re_satisfiesLinearizedAR_of_mulVec_eq_zero hJu, ?_, ?_⟩
  · change
      ((ρm0 : ℂ) * Complex.exp (Complex.I * ↑(1 : ℝ) * ↑(0 : ℝ) + r * ↑(0 : ℝ))).re ≠ 0
    simp [hρval]
  · intro t ht
    rw [norm_normalMode_eq, norm_normalMode_eq, mul_zero, Real.exp_zero]
    exact mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (mul_pos hre_pos ht))
      (norm_pos_iff.mpr hu2_ne)
  · have hexp : Filter.Tendsto (fun t : ℝ ↦ ‖u 2‖ * Real.exp (r.re * t))
        Filter.atTop Filter.atTop :=
      (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hre_pos)).const_mul_atTop
        (norm_pos_iff.mpr hu2_ne)
    simpa [norm_normalMode_eq] using hexp

/-- Concrete physically admissible two-class traffic configuration witnessing simultaneous linear
stability ($\mathrm{Re}(r_{m\pm}) < 0$ and $\mathrm{Re}(r_{c\pm}) < 0$) under `motoEqSpeed` and
`carEqSpeed`. -/
noncomputable def stableWitnessGeometry : TrafficGeometry where
  roadWidth := 2
  carWidth := 1
  carLength := 2
  motoLength := 3
  motoProp := 1 / 2
  maxSpeedMoto := 1
  maxSpeedCar := 1
  maxAOMoto := 1
  maxAOCar := 1
  tauMoto := 1
  tauCar := 1
  gammaMoto := 2
  gammaCar := 2

/-- Defining formula for `stableWitnessGeometry`. -/
theorem stableWitnessGeometry_def :
    stableWitnessGeometry =
      { roadWidth := 2, carWidth := 1, carLength := 2, motoLength := 3, motoProp := 1 / 2,
        maxSpeedMoto := 1, maxSpeedCar := 1, maxAOMoto := 1, maxAOCar := 1,
        tauMoto := 1, tauCar := 1, gammaMoto := 2, gammaCar := 2 } := rfl

/-- Physical admissibility of `stableWitnessGeometry`. -/
theorem isPhysical_stableWitnessGeometry : stableWitnessGeometry.IsPhysical := by
  rw [TrafficGeometry.isPhysical_iff, stableWitnessGeometry_def]
  norm_num

/-- Non-vacuity stability witness: on `stableWitnessGeometry` at total density $\rho_0 = 1$
($\rho_{m0} = 1 / 2$, $\rho_{c0} = 1 / 2$, $k = 1$) with `motoEqSpeed cfg` and `carEqSpeed cfg`
below jam occupancy, the stability criteria $-p_i'(\rho_{i0}) < \psi_i v_{ei}'$ hold and all four
dispersion roots have strictly negative real parts. -/
theorem stableWitness_stability :
    let cfg := stableWitnessGeometry
    let ρm0 := motoDensity cfg 1
    let ρc0 := carDensity cfg 1
    let vEm' := motoEqSpeedAODeriv cfg
    let vEc' := carEqSpeedAODeriv cfg
    cfg.IsPhysical ∧
    psiMoto cfg * ρm0 < cfg.maxAOMoto ∧
    psiCar cfg * ρc0 < cfg.maxAOCar ∧
    HasDerivAt (motoEqSpeed cfg) vEm' (psiMoto cfg * ρm0) ∧
    HasDerivAt (carEqSpeed cfg) vEc' (psiCar cfg * ρc0) ∧
    -motoPressureDeriv cfg ρm0 < psiMoto cfg * vEm' ∧
    -carPressureDeriv cfg ρc0 < psiCar cfg * vEc' ∧
    (motoStabilityRootPlus cfg (motoEqSpeed cfg) vEm' ρm0 1).re < 0 ∧
    (carStabilityRootPlus cfg (carEqSpeed cfg) vEc' ρc0 1).re < 0 ∧
    (motoStabilityRootMinus cfg (motoEqSpeed cfg) vEm' ρm0 1).re < 0 ∧
    (carStabilityRootMinus cfg (carEqSpeed cfg) vEc' ρc0 1).re < 0 := by
  intro cfg ρm0 ρc0 vEm' vEc'
  have hphys : cfg.IsPhysical := isPhysical_stableWitnessGeometry
  have hρm : ρm0 = 1 / 2 := by
    dsimp only [ρm0, cfg]
    rw [motoDensity_def, stableWitnessGeometry_def]
    norm_num
  have hρc : ρc0 = 1 / 2 := by
    dsimp only [ρc0, cfg]
    rw [carDensity_def, stableWitnessGeometry_def]
    norm_num
  have hψm : psiMoto cfg = 3 / 2 := by
    dsimp only [cfg]
    rw [psiMoto_def, stableWitnessGeometry_def]
    norm_num
  have hψc : psiCar cfg = 3 / 2 := by
    dsimp only [cfg]
    rw [psiCar_def, stableWitnessGeometry_def]
    norm_num
  have haom : psiMoto cfg * ρm0 < cfg.maxAOMoto := by
    rw [hψm, hρm]
    dsimp only [cfg]
    rw [stableWitnessGeometry_def]
    norm_num
  have haoc : psiCar cfg * ρc0 < cfg.maxAOCar := by
    rw [hψc, hρc]
    dsimp only [cfg]
    rw [stableWitnessGeometry_def]
    norm_num
  have hvEm : vEm' = -1 := by
    dsimp only [vEm', cfg]
    rw [motoEqSpeedAODeriv_def, stableWitnessGeometry_def]
    norm_num
  have hvEc : vEc' = -1 := by
    dsimp only [vEc', cfg]
    rw [carEqSpeedAODeriv_def, stableWitnessGeometry_def]
    norm_num
  have hpm' : motoPressureDeriv cfg ρm0 = 9 / 4 := by
    dsimp only [cfg] at hψm ⊢
    rw [hρm, motoPressureDeriv_def, hψm, stableWitnessGeometry_def]
    dsimp only
    rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    norm_num
  have hpc' : carPressureDeriv cfg ρc0 = 9 / 4 := by
    dsimp only [cfg] at hψc ⊢
    rw [hρc, carPressureDeriv_def, hψc, stableWitnessGeometry_def]
    dsimp only
    rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    norm_num
  have hcm : -motoPressureDeriv cfg ρm0 < psiMoto cfg * vEm' := by
    rw [hpm', hψm, hvEm]
    norm_num
  have hcc : -carPressureDeriv cfg ρc0 < psiCar cfg * vEc' := by
    rw [hpc', hψc, hvEc]
    norm_num
  have hm_plus : (motoStabilityRootPlus cfg (motoEqSpeed cfg) vEm' ρm0 1).re < 0 :=
    (motoStabilityRootPlus_greenshields_re_neg_iff hphys (by rw [hρm]; norm_num)
      one_ne_zero).mpr hcm
  have hc_plus : (carStabilityRootPlus cfg (carEqSpeed cfg) vEc' ρc0 1).re < 0 :=
    (carStabilityRootPlus_greenshields_re_neg_iff hphys (by rw [hρc]; norm_num)
      one_ne_zero).mpr hcc
  exact ⟨hphys, haom, haoc, hasDerivAt_motoEqSpeed_of_lt cfg haom,
    hasDerivAt_carEqSpeed_of_lt cfg haoc, hcm, hcc, hm_plus, hc_plus,
    motoStabilityRootMinus_re_neg hphys (motoEqSpeed cfg) vEm' ρm0 1,
    carStabilityRootMinus_re_neg hphys (carEqSpeed cfg) vEc' ρc0 1⟩

end Papers.arxiv_2306_00692
