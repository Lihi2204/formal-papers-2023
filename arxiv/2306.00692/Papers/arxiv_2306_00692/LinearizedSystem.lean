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

public import Papers.arxiv_2306_00692.ConservationSystems

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Linearized Two-Class Aw–Rascle System and Exact $\varepsilon$-Linearization

Formalization of the linearization step in Section 5 of Nanyondo Josephine and Henry
Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities*
(`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-conservative PDE residuals (`nonconsARResiduals`)**: vector residual map for the
   non-conservative two-class Aw–Rascle system, equivalence
   `satisfiesNonConservativeAR_iff_nonconsARResiduals` with `SatisfiesNonConservativeAR`, and
   exact vanishing `nonconsARResiduals_constEquilibrium` at every constant steady state.
2. **Linearized PDE residuals (`linearizedARResiduals`) and solution predicate
   (`SatisfiesLinearizedAR`)**: the linearized perturbation system around
   $(\rho_{m0}, v_{em}(\psi_m \rho_{m0}), \rho_{c0}, v_{ec}(\psi_c \rho_{c0}))$ with component
   API lemmas and iff characterization `satisfiesLinearizedAR_iff`.
3. **Exact $\varepsilon$-linearization (`hasDerivAt_nonconsARResiduals`)**: rigorous
   `HasDerivAt` linearization of `nonconsARResiduals` at $\varepsilon = 0$ around any positive
   equilibrium $(\rho_{m0}, \rho_{c0})$ without mixed-partial assumptions.

## Main declarations

- `Papers.arxiv_2306_00692.nonconsARResiduals`,
  `Papers.arxiv_2306_00692.nonconsARResiduals_def`,
  `Papers.arxiv_2306_00692.nonconsARResiduals_zero`,
  `Papers.arxiv_2306_00692.nonconsARResiduals_one`,
  `Papers.arxiv_2306_00692.nonconsARResiduals_two`,
  `Papers.arxiv_2306_00692.nonconsARResiduals_three`,
  `Papers.arxiv_2306_00692.satisfiesNonConservativeAR_iff_nonconsARResiduals`,
  `Papers.arxiv_2306_00692.nonconsARResiduals_constEquilibrium`.
- `Papers.arxiv_2306_00692.linearizedARResiduals`,
  `Papers.arxiv_2306_00692.linearizedARResiduals_def`,
  `Papers.arxiv_2306_00692.linearizedARResiduals_zero`,
  `Papers.arxiv_2306_00692.linearizedARResiduals_one`,
  `Papers.arxiv_2306_00692.linearizedARResiduals_two`,
  `Papers.arxiv_2306_00692.linearizedARResiduals_three`,
  `Papers.arxiv_2306_00692.SatisfiesLinearizedAR`,
  `Papers.arxiv_2306_00692.satisfiesLinearizedAR_iff`.
- `Papers.arxiv_2306_00692.hasDerivAt_nonconsARResiduals`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 5.

## Formalization Notes

None. (Line 643 of `Manu1ArXivSubmission.tex` prints $\tau_c$ in place of $\tau_m$ in the
motorcycle relaxation term $A_1$, whereas the momentum balance and subsequent dispersion matrix
use $\tau_m$.)
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

/-! ### 1. Non-Conservative PDE Residuals and Steady-State Vanishing -/

/-- The four PDE residuals of the non-conservative two-class Aw–Rascle system at
$(t, x) \in \mathbb{R} \times \mathbb{R}$: motorcycle mass, motorcycle momentum, car mass, and car
momentum. -/
noncomputable def nonconsARResiduals (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (ρm vm ρc vc : ℝ → ℝ → ℝ) (t x : ℝ) : Fin 4 → ℝ :=
  ![deriv (fun s ↦ ρm s x) t + deriv (fun y ↦ ρm t y * vm t y) x,
    deriv (fun s ↦ vm s x + motoPressure cfg (ρm s x)) t +
      vm t x * deriv (fun y ↦ vm t y + motoPressure cfg (ρm t y)) x -
      (1 / cfg.tauMoto) * (vEqMoto (psiMoto cfg * ρm t x) - vm t x),
    deriv (fun s ↦ ρc s x) t + deriv (fun y ↦ ρc t y * vc t y) x,
    deriv (fun s ↦ vc s x + carPressure cfg (ρc s x)) t +
      vc t x * deriv (fun y ↦ vc t y + carPressure cfg (ρc t y)) x -
      (1 / cfg.tauCar) * (vEqCar (psiCar cfg * ρc t x) - vc t x)]

section NonconsARResidualsAPI

variable (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
  (ρm vm ρc vc : ℝ → ℝ → ℝ) (t x : ℝ)

/-- Defining formula for `nonconsARResiduals`. -/
theorem nonconsARResiduals_def :
    nonconsARResiduals cfg vEqMoto vEqCar ρm vm ρc vc t x =
      ![deriv (fun s ↦ ρm s x) t + deriv (fun y ↦ ρm t y * vm t y) x,
        deriv (fun s ↦ vm s x + motoPressure cfg (ρm s x)) t +
          vm t x * deriv (fun y ↦ vm t y + motoPressure cfg (ρm t y)) x -
          (1 / cfg.tauMoto) * (vEqMoto (psiMoto cfg * ρm t x) - vm t x),
        deriv (fun s ↦ ρc s x) t + deriv (fun y ↦ ρc t y * vc t y) x,
        deriv (fun s ↦ vc s x + carPressure cfg (ρc s x)) t +
          vc t x * deriv (fun y ↦ vc t y + carPressure cfg (ρc t y)) x -
          (1 / cfg.tauCar) * (vEqCar (psiCar cfg * ρc t x) - vc t x)] := rfl

/-- Motorcycle mass residual component of `nonconsARResiduals`. -/
@[simp, grind =]
theorem nonconsARResiduals_zero :
    nonconsARResiduals cfg vEqMoto vEqCar ρm vm ρc vc t x 0 =
      deriv (fun s ↦ ρm s x) t + deriv (fun y ↦ ρm t y * vm t y) x := rfl

/-- Motorcycle momentum residual component of `nonconsARResiduals`. -/
@[simp, grind =]
theorem nonconsARResiduals_one :
    nonconsARResiduals cfg vEqMoto vEqCar ρm vm ρc vc t x 1 =
      deriv (fun s ↦ vm s x + motoPressure cfg (ρm s x)) t +
        vm t x * deriv (fun y ↦ vm t y + motoPressure cfg (ρm t y)) x -
        (1 / cfg.tauMoto) * (vEqMoto (psiMoto cfg * ρm t x) - vm t x) := rfl

/-- Car mass residual component of `nonconsARResiduals`. -/
@[simp, grind =]
theorem nonconsARResiduals_two :
    nonconsARResiduals cfg vEqMoto vEqCar ρm vm ρc vc t x 2 =
      deriv (fun s ↦ ρc s x) t + deriv (fun y ↦ ρc t y * vc t y) x := rfl

/-- Car momentum residual component of `nonconsARResiduals`. -/
@[simp, grind =]
theorem nonconsARResiduals_three :
    nonconsARResiduals cfg vEqMoto vEqCar ρm vm ρc vc t x 3 =
      deriv (fun s ↦ vc s x + carPressure cfg (ρc s x)) t +
        vc t x * deriv (fun y ↦ vc t y + carPressure cfg (ρc t y)) x -
        (1 / cfg.tauCar) * (vEqCar (psiCar cfg * ρc t x) - vc t x) := rfl

end NonconsARResidualsAPI

/-- Characterization of `SatisfiesNonConservativeAR` in terms of differentiability and vanishing of
`nonconsARResiduals`. -/
theorem satisfiesNonConservativeAR_iff_nonconsARResiduals {cfg : TrafficGeometry}
    {vEqMoto vEqCar : ℝ → ℝ} {ρm vm ρc vc : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    SatisfiesNonConservativeAR cfg vEqMoto vEqCar ρm vm ρc vc Ω ↔
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ ρm s p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ ρm p.1 y * vm p.1 y) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ vm s p.2 + motoPressure cfg (ρm s p.2)) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ vm p.1 y + motoPressure cfg (ρm p.1 y)) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ ρc s p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ ρc p.1 y * vc p.1 y) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ vc s p.2 + carPressure cfg (ρc s p.2)) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ vc p.1 y + carPressure cfg (ρc p.1 y)) p.2 ∧
        nonconsARResiduals cfg vEqMoto vEqCar ρm vm ρc vc p.1 p.2 = 0 := by
  rw [satisfiesNonConservativeAR_iff]
  constructor <;> intro h p hp
  · rcases h p hp with ⟨d1, d2, d3, d4, d5, d6, d7, d8, e0, e1, e2, e3⟩
    refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, ?_⟩
    ext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  · rcases h p hp with ⟨d1, d2, d3, d4, d5, d6, d7, d8, hres⟩
    refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, ?_, ?_, ?_, ?_⟩
    · simpa using congrFun hres 0
    · simpa [sub_eq_zero] using congrFun hres 1
    · simpa using congrFun hres 2
    · simpa [sub_eq_zero] using congrFun hres 3

/-- Every constant equilibrium state $(\rho_{m0}, v_{em}(\psi_m \rho_{m0}), \rho_{c0},
v_{ec}(\psi_c \rho_{c0}))$ has identically zero non-conservative Aw–Rascle PDE residual. -/
@[simp]
theorem nonconsARResiduals_constEquilibrium (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (ρm0 ρc0 t x : ℝ) :
    nonconsARResiduals cfg vEqMoto vEqCar
      (fun _ _ ↦ ρm0) (fun _ _ ↦ vEqMoto (psiMoto cfg * ρm0))
      (fun _ _ ↦ ρc0) (fun _ _ ↦ vEqCar (psiCar cfg * ρc0)) t x = 0 := by
  ext i
  fin_cases i <;> simp

/-! ### 2. Linearized PDE Residuals and Solution Predicate -/

/-- The four linearized Aw–Rascle PDE residuals for perturbations
$(\sigma_{\rho m}, \sigma_{vm}, \sigma_{\rho c}, \sigma_{vc})$ around the steady equilibrium
state $(\rho_{m0}, v_{em}(\psi_m \rho_{m0}), \rho_{c0}, v_{ec}(\psi_c \rho_{c0}))$ with
equilibrium-velocity derivatives `vEqMoto'`, `vEqCar'`. -/
noncomputable def linearizedARResiduals (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (vEqMoto' vEqCar' ρm0 ρc0 : ℝ) (σρm σvm σρc σvc : ℝ → ℝ → ℝ)
    (t x : ℝ) : Fin 4 → ℝ :=
  let vm0 := vEqMoto (psiMoto cfg * ρm0)
  let vc0 := vEqCar (psiCar cfg * ρc0)
  let pm' := motoPressureDeriv cfg ρm0
  let pc' := carPressureDeriv cfg ρc0
  ![deriv (fun s ↦ σρm s x) t + vm0 * deriv (fun y ↦ σρm t y) x +
      ρm0 * deriv (fun y ↦ σvm t y) x,
    deriv (fun s ↦ σvm s x) t + vm0 * deriv (fun y ↦ σvm t y) x +
      pm' * deriv (fun s ↦ σρm s x) t + vm0 * pm' * deriv (fun y ↦ σρm t y) x -
      (psiMoto cfg * vEqMoto' * σρm t x - σvm t x) / cfg.tauMoto,
    deriv (fun s ↦ σρc s x) t + vc0 * deriv (fun y ↦ σρc t y) x +
      ρc0 * deriv (fun y ↦ σvc t y) x,
    deriv (fun s ↦ σvc s x) t + vc0 * deriv (fun y ↦ σvc t y) x +
      pc' * deriv (fun s ↦ σρc s x) t + vc0 * pc' * deriv (fun y ↦ σρc t y) x -
      (psiCar cfg * vEqCar' * σρc t x - σvc t x) / cfg.tauCar]

section LinearizedARResidualsAPI

variable (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
  (vEqMoto' vEqCar' ρm0 ρc0 : ℝ) (σρm σvm σρc σvc : ℝ → ℝ → ℝ) (t x : ℝ)

/-- Defining formula for `linearizedARResiduals`. -/
theorem linearizedARResiduals_def :
    linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 σρm σvm σρc σvc t x =
      ![deriv (fun s ↦ σρm s x) t + vEqMoto (psiMoto cfg * ρm0) * deriv (fun y ↦ σρm t y) x +
          ρm0 * deriv (fun y ↦ σvm t y) x,
        deriv (fun s ↦ σvm s x) t + vEqMoto (psiMoto cfg * ρm0) * deriv (fun y ↦ σvm t y) x +
          motoPressureDeriv cfg ρm0 * deriv (fun s ↦ σρm s x) t +
          vEqMoto (psiMoto cfg * ρm0) * motoPressureDeriv cfg ρm0 *
            deriv (fun y ↦ σρm t y) x -
          (psiMoto cfg * vEqMoto' * σρm t x - σvm t x) / cfg.tauMoto,
        deriv (fun s ↦ σρc s x) t + vEqCar (psiCar cfg * ρc0) * deriv (fun y ↦ σρc t y) x +
          ρc0 * deriv (fun y ↦ σvc t y) x,
        deriv (fun s ↦ σvc s x) t + vEqCar (psiCar cfg * ρc0) * deriv (fun y ↦ σvc t y) x +
          carPressureDeriv cfg ρc0 * deriv (fun s ↦ σρc s x) t +
          vEqCar (psiCar cfg * ρc0) * carPressureDeriv cfg ρc0 *
            deriv (fun y ↦ σρc t y) x -
          (psiCar cfg * vEqCar' * σρc t x - σvc t x) / cfg.tauCar] := rfl

/-- Linearized motorcycle mass residual component of `linearizedARResiduals`. -/
@[simp, grind =]
theorem linearizedARResiduals_zero :
    linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 σρm σvm σρc σvc t x 0 =
      deriv (fun s ↦ σρm s x) t + vEqMoto (psiMoto cfg * ρm0) * deriv (fun y ↦ σρm t y) x +
        ρm0 * deriv (fun y ↦ σvm t y) x := rfl

/-- Linearized motorcycle momentum residual component of `linearizedARResiduals`. -/
@[simp, grind =]
theorem linearizedARResiduals_one :
    linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 σρm σvm σρc σvc t x 1 =
      deriv (fun s ↦ σvm s x) t + vEqMoto (psiMoto cfg * ρm0) * deriv (fun y ↦ σvm t y) x +
        motoPressureDeriv cfg ρm0 * deriv (fun s ↦ σρm s x) t +
        vEqMoto (psiMoto cfg * ρm0) * motoPressureDeriv cfg ρm0 * deriv (fun y ↦ σρm t y) x -
        (psiMoto cfg * vEqMoto' * σρm t x - σvm t x) / cfg.tauMoto := rfl

/-- Linearized car mass residual component of `linearizedARResiduals`. -/
@[simp, grind =]
theorem linearizedARResiduals_two :
    linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 σρm σvm σρc σvc t x 2 =
      deriv (fun s ↦ σρc s x) t + vEqCar (psiCar cfg * ρc0) * deriv (fun y ↦ σρc t y) x +
        ρc0 * deriv (fun y ↦ σvc t y) x := rfl

/-- Linearized car momentum residual component of `linearizedARResiduals`. -/
@[simp, grind =]
theorem linearizedARResiduals_three :
    linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 σρm σvm σρc σvc t x 3 =
      deriv (fun s ↦ σvc s x) t + vEqCar (psiCar cfg * ρc0) * deriv (fun y ↦ σvc t y) x +
        carPressureDeriv cfg ρc0 * deriv (fun s ↦ σρc s x) t +
        vEqCar (psiCar cfg * ρc0) * carPressureDeriv cfg ρc0 * deriv (fun y ↦ σρc t y) x -
        (psiCar cfg * vEqCar' * σρc t x - σvc t x) / cfg.tauCar := rfl

end LinearizedARResidualsAPI

/-- Classical solution predicate for the linearized two-class Aw–Rascle PDE system on
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$ around the constant equilibrium state
$(\rho_{m0}, v_{em}(\psi_m \rho_{m0}), \rho_{c0}, v_{ec}(\psi_c \rho_{c0}))$, using relaxation
time $\tau_m$ in the motorcycle relaxation term and $\tau_c$ in the car relaxation term. -/
def SatisfiesLinearizedAR (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (vEqMoto' vEqCar' ρm0 ρc0 : ℝ) (σρm σvm σρc σvc : ℝ → ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ σρm s p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ σρm p.1 y) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ σvm s p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ σvm p.1 y) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ σρc s p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ σρc p.1 y) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ σvc s p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ σvc p.1 y) p.2 ∧
    linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0
      σρm σvm σρc σvc p.1 p.2 = 0

/-- Simplification equivalence for `SatisfiesLinearizedAR`. -/
@[simp, grind =]
theorem satisfiesLinearizedAR_iff {cfg : TrafficGeometry} {vEqMoto vEqCar : ℝ → ℝ}
    {vEqMoto' vEqCar' ρm0 ρc0 : ℝ} {σρm σvm σρc σvc : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    SatisfiesLinearizedAR cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 σρm σvm σρc σvc Ω ↔
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ σρm s p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ σρm p.1 y) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ σvm s p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ σvm p.1 y) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ σρc s p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ σρc p.1 y) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ σvc s p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ σvc p.1 y) p.2 ∧
        linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0
          σρm σvm σρc σvc p.1 p.2 = 0 := Iff.rfl

/-! ### 3. Exact $\varepsilon$-Linearization Theorem -/

private lemma hasDerivAt_id_mul_continuousAt_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun ε : ℝ ↦ ε * f ε) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds (f 0)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  simp [ht0]

private lemma hasDerivAt_singleClass_massResidual {ρ0 v0 : ℝ} {ρt ρx vx : ℝ → ℝ} {t x : ℝ}
    (hρt : DifferentiableAt ℝ ρt t) (hρx : DifferentiableAt ℝ ρx x)
    (hvx : DifferentiableAt ℝ vx x) :
    HasDerivAt
      (fun ε : ℝ ↦
        deriv (fun s ↦ ρ0 + ε * ρt s) t +
          deriv (fun y ↦ (ρ0 + ε * ρx y) * (v0 + ε * vx y)) x)
      (deriv ρt t + v0 * deriv ρx x + ρ0 * deriv vx x) 0 := by
  have heq : ∀ ε : ℝ,
      deriv (fun s ↦ ρ0 + ε * ρt s) t +
        deriv (fun y ↦ (ρ0 + ε * ρx y) * (v0 + ε * vx y)) x =
      ε * (deriv ρt t + v0 * deriv ρx x + ρ0 * deriv vx x) +
        ε ^ 2 * (vx x * deriv ρx x + ρx x * deriv vx x) := by
    intro ε
    have hdt : HasDerivAt (fun s ↦ ρ0 + ε * ρt s) (ε * deriv ρt t) t :=
      (hρt.hasDerivAt.const_mul ε).const_add ρ0
    have hdρx : HasDerivAt (fun y ↦ ρ0 + ε * ρx y) (ε * deriv ρx x) x :=
      (hρx.hasDerivAt.const_mul ε).const_add ρ0
    have hdvx : HasDerivAt (fun y ↦ v0 + ε * vx y) (ε * deriv vx x) x :=
      (hvx.hasDerivAt.const_mul ε).const_add v0
    rw [hdt.deriv, (hdρx.fun_mul hdvx).deriv]
    ring
  simp_rw [heq]
  have hlin : HasDerivAt
      (fun ε : ℝ ↦ ε * (deriv ρt t + v0 * deriv ρx x + ρ0 * deriv vx x))
      (deriv ρt t + v0 * deriv ρx x + ρ0 * deriv vx x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const
      (deriv ρt t + v0 * deriv ρx x + ρ0 * deriv vx x)
  have hsq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2) 0 0 := by
    simpa [sq] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  have hquad : HasDerivAt
      (fun ε : ℝ ↦ ε ^ 2 * (vx x * deriv ρx x + ρx x * deriv vx x)) 0 0 := by
    simpa using hsq.mul_const (vx x * deriv ρx x + ρx x * deriv vx x)
  simpa using hlin.fun_add hquad

private lemma hasDerivAt_singleClass_momResidual {p p' ve : ℝ → ℝ}
    {ρ0 ψ ve' τ : ℝ} {ρt ρx vt vx : ℝ → ℝ} {t x : ℝ}
    (hp : ∀ {r : ℝ}, 0 < r → HasDerivAt p (p' r) r) (hp' : ContinuousAt p' ρ0)
    (hρ0 : 0 < ρ0) (hve : HasDerivAt ve ve' (ψ * ρ0))
    (hρt : DifferentiableAt ℝ ρt t) (hρx : DifferentiableAt ℝ ρx x)
    (hvt : DifferentiableAt ℝ vt t) (hvx : DifferentiableAt ℝ vx x) (hρeq : ρt t = ρx x) :
    HasDerivAt
      (fun ε : ℝ ↦
        deriv (fun s ↦ ve (ψ * ρ0) + ε * vt s + p (ρ0 + ε * ρt s)) t +
          (ve (ψ * ρ0) + ε * vt t) *
            deriv (fun y ↦ ve (ψ * ρ0) + ε * vx y + p (ρ0 + ε * ρx y)) x -
          (1 / τ) * (ve (ψ * (ρ0 + ε * ρt t)) - (ve (ψ * ρ0) + ε * vt t)))
      (deriv vt t + ve (ψ * ρ0) * deriv vx x + p' ρ0 * deriv ρt t +
        ve (ψ * ρ0) * p' ρ0 * deriv ρx x - (ψ * ve' * ρt t - vt t) / τ) 0 := by
  let v0 := ve (ψ * ρ0)
  have hpos_ev : ∀ᶠ ε in nhds (0 : ℝ), 0 < ρ0 + ε * ρt t := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ ρ0 + ε * ρt t) 0 := by fun_prop
    exact hcont.eventually (Ioi_mem_nhds (by simpa using hρ0))
  let g : ℝ → ℝ := fun ε ↦
    deriv vt t + p' (ρ0 + ε * ρt t) * deriv ρt t +
      (v0 + ε * vt t) * (deriv vx x + p' (ρ0 + ε * ρx x) * deriv ρx x)
  have hev : (fun ε : ℝ ↦
      deriv (fun s ↦ v0 + ε * vt s + p (ρ0 + ε * ρt s)) t +
        (v0 + ε * vt t) * deriv (fun y ↦ v0 + ε * vx y + p (ρ0 + ε * ρx y)) x) =ᶠ[nhds 0]
      fun ε ↦ ε * g ε := by
    filter_upwards [hpos_ev] with ε hε
    have hdt : HasDerivAt (fun s ↦ v0 + ε * vt s) (ε * deriv vt t) t :=
      (hvt.hasDerivAt.const_mul ε).const_add v0
    have hdρt : HasDerivAt (fun s ↦ ρ0 + ε * ρt s) (ε * deriv ρt t) t :=
      (hρt.hasDerivAt.const_mul ε).const_add ρ0
    have hdpt : HasDerivAt (fun s ↦ p (ρ0 + ε * ρt s))
        (p' (ρ0 + ε * ρt t) * (ε * deriv ρt t)) t :=
      (hp hε).comp t hdρt
    have hdx : HasDerivAt (fun y ↦ v0 + ε * vx y) (ε * deriv vx x) x :=
      (hvx.hasDerivAt.const_mul ε).const_add v0
    have hdρx : HasDerivAt (fun y ↦ ρ0 + ε * ρx y) (ε * deriv ρx x) x :=
      (hρx.hasDerivAt.const_mul ε).const_add ρ0
    have hεx : 0 < ρ0 + ε * ρx x := by rwa [← hρeq]
    have hdpx : HasDerivAt (fun y ↦ p (ρ0 + ε * ρx y))
        (p' (ρ0 + ε * ρx x) * (ε * deriv ρx x)) x :=
      (hp hεx).comp x hdρx
    rw [(hdt.fun_add hdpt).deriv, (hdx.fun_add hdpx).deriv]
    dsimp only [g]
    ring
  have hgcont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun ε : ℝ ↦ p' (ρ0 + ε * ρt t)) 0 := by
      refine ContinuousAt.comp (by simpa using hp') (by fun_prop)
    have h2 : ContinuousAt (fun ε : ℝ ↦ p' (ρ0 + ε * ρx x)) 0 := by
      refine ContinuousAt.comp (by simpa using hp') (by fun_prop)
    have h3 : ContinuousAt (fun ε : ℝ ↦ v0 + ε * vt t) 0 := by fun_prop
    exact (continuousAt_const.add (h1.mul continuousAt_const)).add
      (h3.mul (continuousAt_const.add (h2.mul continuousAt_const)))
  have hlin1 : HasDerivAt
      (fun ε : ℝ ↦
        deriv (fun s ↦ v0 + ε * vt s + p (ρ0 + ε * ρt s)) t +
          (v0 + ε * vt t) * deriv (fun y ↦ v0 + ε * vx y + p (ρ0 + ε * ρx y)) x)
      (g 0) 0 :=
    (hasDerivAt_id_mul_continuousAt_zero hgcont).congr_of_eventuallyEq hev
  have harg : HasDerivAt (fun ε : ℝ ↦ ψ * (ρ0 + ε * ρt t)) (ψ * ρt t) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (ρt t)).const_add ρ0).const_mul ψ).congr_deriv (by ring)
  have hve_comp : HasDerivAt (fun ε : ℝ ↦ ve (ψ * (ρ0 + ε * ρt t))) (ve' * (ψ * ρt t)) 0 :=
    hve.comp_of_eq (0 : ℝ) harg (by ring)
  have hv_eps : HasDerivAt (fun ε : ℝ ↦ v0 + ε * vt t) (vt t) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (vt t)).const_add v0).congr_deriv (by ring)
  have hsrc : HasDerivAt
      (fun ε : ℝ ↦ (1 / τ) * (ve (ψ * (ρ0 + ε * ρt t)) - (v0 + ε * vt t)))
      ((1 / τ) * (ve' * (ψ * ρt t) - vt t)) 0 :=
    (hve_comp.fun_sub hv_eps).const_mul (1 / τ)
  refine (hlin1.fun_sub hsrc).congr_deriv ?_
  dsimp only [g, v0]
  rw [zero_mul, add_zero, zero_mul, add_zero, zero_mul, add_zero]
  ring

/-- Exact $\varepsilon$-linearization theorem: at any point $(t, x)$ and any positive steady state
$(\rho_{m0}, \rho_{c0})$, the derivative at $\varepsilon = 0$ of `nonconsARResiduals` evaluated on
$(\rho_{m0} + \varepsilon \sigma_{\rho m}, v_{em}(\psi_m \rho_{m0}) + \varepsilon \sigma_{vm},
\rho_{c0} + \varepsilon \sigma_{\rho c}, v_{ec}(\psi_c \rho_{c0}) + \varepsilon \sigma_{vc})$
equals `linearizedARResiduals`. -/
theorem hasDerivAt_nonconsARResiduals {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {vEqMoto vEqCar : ℝ → ℝ} {vEqMoto' vEqCar' ρm0 ρc0 : ℝ}
    (hm0 : 0 < ρm0) (hc0 : 0 < ρc0)
    (hvem : HasDerivAt vEqMoto vEqMoto' (psiMoto cfg * ρm0))
    (hvec : HasDerivAt vEqCar vEqCar' (psiCar cfg * ρc0))
    {σρm σvm σρc σvc : ℝ → ℝ → ℝ} {t x : ℝ}
    (hσmt : DifferentiableAt ℝ (fun s ↦ σρm s x) t)
    (hσmx : DifferentiableAt ℝ (fun y ↦ σρm t y) x)
    (hvmt : DifferentiableAt ℝ (fun s ↦ σvm s x) t)
    (hvmx : DifferentiableAt ℝ (fun y ↦ σvm t y) x)
    (hσct : DifferentiableAt ℝ (fun s ↦ σρc s x) t)
    (hσcx : DifferentiableAt ℝ (fun y ↦ σρc t y) x)
    (hvct : DifferentiableAt ℝ (fun s ↦ σvc s x) t)
    (hvcx : DifferentiableAt ℝ (fun y ↦ σvc t y) x) :
    HasDerivAt
      (fun ε : ℝ ↦
        nonconsARResiduals cfg vEqMoto vEqCar
          (fun s y ↦ ρm0 + ε * σρm s y)
          (fun s y ↦ vEqMoto (psiMoto cfg * ρm0) + ε * σvm s y)
          (fun s y ↦ ρc0 + ε * σρc s y)
          (fun s y ↦ vEqCar (psiCar cfg * ρc0) + ε * σvc s y) t x)
      (linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0
        σρm σvm σρc σvc t x) 0 := by
  rw [hasDerivAt_pi]
  have hpm'_cont : ContinuousAt (motoPressureDeriv cfg) ρm0 := by
    have hpow : ContinuousAt (fun r : ℝ ↦ r ^ (cfg.gammaMoto - 1)) ρm0 :=
      Real.continuousAt_rpow_const ρm0 _ (Or.inl hm0.ne')
    rw [show motoPressureDeriv cfg =
      fun r : ℝ ↦ cfg.gammaMoto * psiMoto cfg ^ cfg.gammaMoto * r ^ (cfg.gammaMoto - 1) from
      funext (motoPressureDeriv_def cfg)]
    exact continuousAt_const.fun_mul hpow
  have hpc'_cont : ContinuousAt (carPressureDeriv cfg) ρc0 := by
    have hpow : ContinuousAt (fun r : ℝ ↦ r ^ (cfg.gammaCar - 1)) ρc0 :=
      Real.continuousAt_rpow_const ρc0 _ (Or.inl hc0.ne')
    rw [show carPressureDeriv cfg =
      fun r : ℝ ↦ cfg.gammaCar * psiCar cfg ^ cfg.gammaCar * r ^ (cfg.gammaCar - 1) from
      funext (carPressureDeriv_def cfg)]
    exact continuousAt_const.fun_mul hpow
  intro i
  fin_cases i
  · simpa [nonconsARResiduals_zero, linearizedARResiduals_zero] using
      hasDerivAt_singleClass_massResidual (ρ0 := ρm0)
        (v0 := vEqMoto (psiMoto cfg * ρm0)) hσmt hσmx hvmx
  · simpa [nonconsARResiduals_one, linearizedARResiduals_one] using
      hasDerivAt_singleClass_momResidual
        (hp := fun hr ↦ hasDerivAt_motoPressure hcfg hr) hpm'_cont hm0 hvem
        hσmt hσmx hvmt hvmx rfl
  · simpa [nonconsARResiduals_two, linearizedARResiduals_two] using
      hasDerivAt_singleClass_massResidual (ρ0 := ρc0)
        (v0 := vEqCar (psiCar cfg * ρc0)) hσct hσcx hvcx
  · simpa [nonconsARResiduals_three, linearizedARResiduals_three] using
      hasDerivAt_singleClass_momResidual
        (hp := fun hr ↦ hasDerivAt_carPressure hcfg hr) hpc'_cont hc0 hvec
        hσct hσcx hvct hvcx rfl

end Papers.arxiv_2306_00692
