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

public import Papers.arxiv_2306_00692.ModelFormulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Conservation Systems: Primitive/Conservative Variables and Two-Class Aw–Rascle PDEs

Formalization of the conservative reformulation and vector balance-law equivalence in the model
formulation of Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic:
Using Proportional Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Primitive and conservative state variables** (`primToCons`, `consToPrim`): bijection on
   positive densities $\rho_m \ne 0, \rho_c \ne 0$ using generalized momenta
   $X_i = \rho_i (v_i + p_i(\rho_i))$, together with exact algebraic mass and momentum flux
   factorizations for cars (`carMassFlux_eq`, `carMomFlux_eq`) and motorcycles (`motoMassFlux_eq`,
   `motoMomFlux_eq`).
2. **Vector flux and relaxation source** (`arFlux`, `arSource`): conservative flux $f(U)$ and
   relaxation source $S(U)$ parameterized by equilibrium velocity functions $(v_{em}, v_{ec})$
   evaluated at area occupancies $\psi_m \rho_m$ and $\psi_c \rho_c$.
3. **Classical PDE formulations and equivalences**: solution predicates
   `SatisfiesNonConservativeAR`, `SatisfiesConservativePrimAR`, and `SatisfiesBalanceLawSystem`,
   rigorous two-way equivalences on open positive-density domains for $C^1$ fields
   (`satisfiesNonConservativeAR_iff_conservativePrimAR`,
   `satisfiesConservativePrimAR_iff_balanceLawSystem`,
   `satisfiesNonConservativeAR_iff_balanceLawSystem`), and global steady-state equilibrium
   witnesses on `tableOneGeometry (1 / 5)`.

## Main declarations

- `Papers.arxiv_2306_00692.primToCons`, `Papers.arxiv_2306_00692.consToPrim`,
  `Papers.arxiv_2306_00692.consToPrim_primToCons`,
  `Papers.arxiv_2306_00692.primToCons_consToPrim`.
- `Papers.arxiv_2306_00692.carMassFlux_eq`, `Papers.arxiv_2306_00692.carMomFlux_eq`,
  `Papers.arxiv_2306_00692.motoMassFlux_eq`, `Papers.arxiv_2306_00692.motoMomFlux_eq`.
- `Papers.arxiv_2306_00692.arFlux`, `Papers.arxiv_2306_00692.arSource`,
  `Papers.arxiv_2306_00692.arFlux_primToCons`, `Papers.arxiv_2306_00692.arSource_primToCons`.
- `Papers.arxiv_2306_00692.SatisfiesNonConservativeAR`,
  `Papers.arxiv_2306_00692.SatisfiesConservativePrimAR`,
  `Papers.arxiv_2306_00692.SatisfiesBalanceLawSystem`,
  `Papers.arxiv_2306_00692.satisfiesNonConservativeAR_iff`,
  `Papers.arxiv_2306_00692.satisfiesConservativePrimAR_iff`,
  `Papers.arxiv_2306_00692.satisfiesBalanceLawSystem_iff`,
  `Papers.arxiv_2306_00692.satisfiesNonConservativeAR_iff_conservativePrimAR`,
  `Papers.arxiv_2306_00692.satisfiesConservativePrimAR_iff_balanceLawSystem`,
  `Papers.arxiv_2306_00692.satisfiesNonConservativeAR_iff_balanceLawSystem`.
- `Papers.arxiv_2306_00692.constEquilibrium_satisfiesNonConservativeAR`,
  `Papers.arxiv_2306_00692.constEquilibrium_satisfiesBalanceLawSystem`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

/-! ### 1. Primitive/Conservative Variables and Generalized Momentum Fluxes -/

/-- Conversion from primitive variables $V = (\rho_m, v_m, \rho_c, v_c)$ to conservative
variables $U = (\rho_m, X_m, \rho_c, X_c)$ with generalized momenta
$X_i = \rho_i (v_i + p_i(\rho_i))$. -/
noncomputable def primToCons (cfg : TrafficGeometry) (V : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![V 0, V 0 * (V 1 + motoPressure cfg (V 0)), V 2, V 2 * (V 3 + carPressure cfg (V 2))]

/-- Conversion from conservative variables $U = (\rho_m, X_m, \rho_c, X_c)$ to primitive
variables $V = (\rho_m, X_m / \rho_m - p_m(\rho_m), \rho_c, X_c / \rho_c - p_c(\rho_c))$. -/
noncomputable def consToPrim (cfg : TrafficGeometry) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 0, U 1 / U 0 - motoPressure cfg (U 0), U 2, U 3 / U 2 - carPressure cfg (U 2)]

section PrimConsAPI

variable (cfg : TrafficGeometry) (V U : Fin 4 → ℝ)

theorem primToCons_def :
    primToCons cfg V =
      ![V 0, V 0 * (V 1 + motoPressure cfg (V 0)), V 2, V 2 * (V 3 + carPressure cfg (V 2))] :=
  rfl

theorem consToPrim_def :
    consToPrim cfg U =
      ![U 0, U 1 / U 0 - motoPressure cfg (U 0), U 2, U 3 / U 2 - carPressure cfg (U 2)] :=
  rfl

@[simp, grind =] theorem primToCons_zero : primToCons cfg V 0 = V 0 := rfl

@[simp, grind =]
theorem primToCons_one : primToCons cfg V 1 = V 0 * (V 1 + motoPressure cfg (V 0)) := rfl

@[simp, grind =] theorem primToCons_two : primToCons cfg V 2 = V 2 := rfl

@[simp, grind =]
theorem primToCons_three : primToCons cfg V 3 = V 2 * (V 3 + carPressure cfg (V 2)) := rfl

@[simp, grind =] theorem consToPrim_zero : consToPrim cfg U 0 = U 0 := rfl

@[simp, grind =]
theorem consToPrim_one : consToPrim cfg U 1 = U 1 / U 0 - motoPressure cfg (U 0) := rfl

@[simp, grind =] theorem consToPrim_two : consToPrim cfg U 2 = U 2 := rfl

@[simp, grind =]
theorem consToPrim_three : consToPrim cfg U 3 = U 3 / U 2 - carPressure cfg (U 2) := rfl

end PrimConsAPI

/-- Right-inverse identity `consToPrim cfg (primToCons cfg V) = V` whenever $\rho_m \ne 0$ and
$\rho_c \ne 0$. -/
theorem consToPrim_primToCons {cfg : TrafficGeometry} {V : Fin 4 → ℝ}
    (hm : V 0 ≠ 0) (hc : V 2 ≠ 0) :
    consToPrim cfg (primToCons cfg V) = V := by
  ext i
  fin_cases i <;> simp [mul_div_cancel_left₀ _ hm, mul_div_cancel_left₀ _ hc]

/-- Left-inverse identity `primToCons cfg (consToPrim cfg U) = U` whenever $\rho_m \ne 0$ and
$\rho_c \ne 0$. -/
theorem primToCons_consToPrim {cfg : TrafficGeometry} {U : Fin 4 → ℝ}
    (hm : U 0 ≠ 0) (hc : U 2 ≠ 0) :
    primToCons cfg (consToPrim cfg U) = U := by
  ext i
  fin_cases i <;> simp
  · field_simp [hm]
  · field_simp [hc]

/-- Conservative car mass flux identity $\rho_c v_c = X_c - \rho_c p_c$, where
$X_c = \rho_c (v_c + p_c)$ is the generalized car momentum. -/
theorem carMassFlux_eq {cfg : TrafficGeometry} {ρc vc : ℝ} :
    ρc * vc = ρc * (vc + carPressure cfg ρc) - ρc * carPressure cfg ρc := by ring

/-- Conservative car momentum flux identity
$\rho_c v_c (v_c + p_c) = X_c^2 / \rho_c - p_c X_c$, where
$X_c = \rho_c (v_c + p_c)$ and $\rho_c \ne 0$. -/
theorem carMomFlux_eq {cfg : TrafficGeometry} {ρc vc : ℝ} (hρ : ρc ≠ 0) :
    let Xc := ρc * (vc + carPressure cfg ρc)
    ρc * vc * (vc + carPressure cfg ρc) = Xc ^ 2 / ρc - carPressure cfg ρc * Xc := by
  dsimp only
  field_simp [hρ]
  ring

/-- Conservative motorcycle mass flux identity $\rho_m v_m = X_m - \rho_m p_m$, where
$X_m = \rho_m (v_m + p_m)$ is the generalized motorcycle momentum. -/
theorem motoMassFlux_eq {cfg : TrafficGeometry} {ρm vm : ℝ} :
    ρm * vm = ρm * (vm + motoPressure cfg ρm) - ρm * motoPressure cfg ρm := by ring

/-- Conservative motorcycle momentum flux identity
$\rho_m v_m (v_m + p_m) = X_m^2 / \rho_m - p_m X_m$, where
$X_m = \rho_m (v_m + p_m)$ and $\rho_m \ne 0$. -/
theorem motoMomFlux_eq {cfg : TrafficGeometry} {ρm vm : ℝ} (hρ : ρm ≠ 0) :
    let Xm := ρm * (vm + motoPressure cfg ρm)
    ρm * vm * (vm + motoPressure cfg ρm) = Xm ^ 2 / ρm - motoPressure cfg ρm * Xm := by
  dsimp only
  field_simp [hρ]
  ring

/-! ### 2. Conservative Flux and Relaxation Source -/

/-- Conservative flux vector $f(U)$ for $U = (\rho_m, X_m, \rho_c, X_c)$, given by
$(X_m - \rho_m p_m,\; X_m^2/\rho_m - p_m X_m,\; X_c - \rho_c p_c,\; X_c^2/\rho_c - p_c X_c)$. -/
noncomputable def arFlux (cfg : TrafficGeometry) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let pm := motoPressure cfg (U 0)
  let pc := carPressure cfg (U 2)
  ![U 1 - U 0 * pm, U 1 ^ 2 / U 0 - pm * U 1, U 3 - U 2 * pc, U 3 ^ 2 / U 2 - pc * U 3]

/-- Relaxation source vector $S(U)$ parameterized by equilibrium velocity functions
$(v_{em}, v_{ec})$ evaluated on area occupancies $\psi_m \rho_m$ and $\psi_c \rho_c$. -/
noncomputable def arSource (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let vm := U 1 / U 0 - motoPressure cfg (U 0)
  let vc := U 3 / U 2 - carPressure cfg (U 2)
  ![0, U 0 / cfg.tauMoto * (vEqMoto (psiMoto cfg * U 0) - vm),
    0, U 2 / cfg.tauCar * (vEqCar (psiCar cfg * U 2) - vc)]

section FluxSourceAPI

variable (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ) (U : Fin 4 → ℝ)

theorem arFlux_def :
    arFlux cfg U =
      ![U 1 - U 0 * motoPressure cfg (U 0),
        U 1 ^ 2 / U 0 - motoPressure cfg (U 0) * U 1,
        U 3 - U 2 * carPressure cfg (U 2),
        U 3 ^ 2 / U 2 - carPressure cfg (U 2) * U 3] := rfl

theorem arSource_def :
    arSource cfg vEqMoto vEqCar U =
      ![0, U 0 / cfg.tauMoto *
          (vEqMoto (psiMoto cfg * U 0) - (U 1 / U 0 - motoPressure cfg (U 0))),
        0, U 2 / cfg.tauCar *
          (vEqCar (psiCar cfg * U 2) - (U 3 / U 2 - carPressure cfg (U 2)))] := rfl

@[simp, grind =] theorem arFlux_zero : arFlux cfg U 0 = U 1 - U 0 * motoPressure cfg (U 0) := rfl

@[simp, grind =]
theorem arFlux_one : arFlux cfg U 1 = U 1 ^ 2 / U 0 - motoPressure cfg (U 0) * U 1 := rfl

@[simp, grind =] theorem arFlux_two : arFlux cfg U 2 = U 3 - U 2 * carPressure cfg (U 2) := rfl

@[simp, grind =]
theorem arFlux_three : arFlux cfg U 3 = U 3 ^ 2 / U 2 - carPressure cfg (U 2) * U 3 := rfl

@[simp, grind =] theorem arSource_zero : arSource cfg vEqMoto vEqCar U 0 = 0 := rfl

@[simp, grind =]
theorem arSource_one :
    arSource cfg vEqMoto vEqCar U 1 =
      U 0 / cfg.tauMoto *
        (vEqMoto (psiMoto cfg * U 0) - (U 1 / U 0 - motoPressure cfg (U 0))) := rfl

@[simp, grind =] theorem arSource_two : arSource cfg vEqMoto vEqCar U 2 = 0 := rfl

@[simp, grind =]
theorem arSource_three :
    arSource cfg vEqMoto vEqCar U 3 =
      U 2 / cfg.tauCar *
        (vEqCar (psiCar cfg * U 2) - (U 3 / U 2 - carPressure cfg (U 2))) := rfl

end FluxSourceAPI

/-- Evaluation of `arFlux cfg` on `primToCons cfg V` for $\rho_m \ne 0, \rho_c \ne 0$. -/
theorem arFlux_primToCons {cfg : TrafficGeometry} {V : Fin 4 → ℝ} (hm : V 0 ≠ 0) (hc : V 2 ≠ 0) :
    arFlux cfg (primToCons cfg V) =
      ![V 0 * V 1, V 0 * V 1 * (V 1 + motoPressure cfg (V 0)),
        V 2 * V 3, V 2 * V 3 * (V 3 + carPressure cfg (V 2))] := by
  ext i
  fin_cases i <;> simp
  · ring
  · field_simp [hm]; ring
  · ring
  · field_simp [hc]; ring

/-- Evaluation of `arSource cfg` on `primToCons cfg V` for $\rho_m \ne 0, \rho_c \ne 0$. -/
theorem arSource_primToCons {cfg : TrafficGeometry} (vEqMoto vEqCar : ℝ → ℝ) {V : Fin 4 → ℝ}
    (hm : V 0 ≠ 0) (hc : V 2 ≠ 0) :
    arSource cfg vEqMoto vEqCar (primToCons cfg V) =
      ![0, V 0 / cfg.tauMoto * (vEqMoto (psiMoto cfg * V 0) - V 1),
        0, V 2 / cfg.tauCar * (vEqCar (psiCar cfg * V 2) - V 3)] := by
  ext i
  fin_cases i <;> simp [mul_div_cancel_left₀ _ hm, mul_div_cancel_left₀ _ hc]

/-! ### 3. Classical PDE Formulations and Equivalence -/

/-- Classical solution predicate for the non-conservative two-class Aw–Rascle PDE system on
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
def SatisfiesNonConservativeAR (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (ρm vm ρc vc : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρm s p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ ρm p.1 y * vm p.1 y) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ vm s p.2 + motoPressure cfg (ρm s p.2)) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ vm p.1 y + motoPressure cfg (ρm p.1 y)) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ ρc s p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ ρc p.1 y * vc p.1 y) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ vc s p.2 + carPressure cfg (ρc s p.2)) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ vc p.1 y + carPressure cfg (ρc p.1 y)) p.2 ∧
    deriv (fun s ↦ ρm s p.2) p.1 + deriv (fun y ↦ ρm p.1 y * vm p.1 y) p.2 = 0 ∧
    deriv (fun s ↦ vm s p.2 + motoPressure cfg (ρm s p.2)) p.1 +
      vm p.1 p.2 * deriv (fun y ↦ vm p.1 y + motoPressure cfg (ρm p.1 y)) p.2 =
      (1 / cfg.tauMoto) * (vEqMoto (psiMoto cfg * ρm p.1 p.2) - vm p.1 p.2) ∧
    deriv (fun s ↦ ρc s p.2) p.1 + deriv (fun y ↦ ρc p.1 y * vc p.1 y) p.2 = 0 ∧
    deriv (fun s ↦ vc s p.2 + carPressure cfg (ρc s p.2)) p.1 +
      vc p.1 p.2 * deriv (fun y ↦ vc p.1 y + carPressure cfg (ρc p.1 y)) p.2 =
      (1 / cfg.tauCar) * (vEqCar (psiCar cfg * ρc p.1 p.2) - vc p.1 p.2)

@[simp, grind =]
theorem satisfiesNonConservativeAR_iff {cfg : TrafficGeometry} {vEqMoto vEqCar : ℝ → ℝ}
    {ρm vm ρc vc : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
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
        deriv (fun s ↦ ρm s p.2) p.1 + deriv (fun y ↦ ρm p.1 y * vm p.1 y) p.2 = 0 ∧
        deriv (fun s ↦ vm s p.2 + motoPressure cfg (ρm s p.2)) p.1 +
          vm p.1 p.2 * deriv (fun y ↦ vm p.1 y + motoPressure cfg (ρm p.1 y)) p.2 =
          (1 / cfg.tauMoto) * (vEqMoto (psiMoto cfg * ρm p.1 p.2) - vm p.1 p.2) ∧
        deriv (fun s ↦ ρc s p.2) p.1 + deriv (fun y ↦ ρc p.1 y * vc p.1 y) p.2 = 0 ∧
        deriv (fun s ↦ vc s p.2 + carPressure cfg (ρc s p.2)) p.1 +
          vc p.1 p.2 * deriv (fun y ↦ vc p.1 y + carPressure cfg (ρc p.1 y)) p.2 =
          (1 / cfg.tauCar) * (vEqCar (psiCar cfg * ρc p.1 p.2) - vc p.1 p.2) := Iff.rfl

/-- Classical solution predicate for the conservative primitive two-class Aw–Rascle PDE system on
$\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
def SatisfiesConservativePrimAR (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (ρm vm ρc vc : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρm s p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ ρm p.1 y * vm p.1 y) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ ρm s p.2 * (vm s p.2 + motoPressure cfg (ρm s p.2))) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ ρm p.1 y * vm p.1 y * (vm p.1 y + motoPressure cfg (ρm p.1 y)))
      p.2 ∧
    DifferentiableAt ℝ (fun s ↦ ρc s p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ ρc p.1 y * vc p.1 y) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ ρc s p.2 * (vc s p.2 + carPressure cfg (ρc s p.2))) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ ρc p.1 y * vc p.1 y * (vc p.1 y + carPressure cfg (ρc p.1 y)))
      p.2 ∧
    deriv (fun s ↦ ρm s p.2) p.1 + deriv (fun y ↦ ρm p.1 y * vm p.1 y) p.2 = 0 ∧
    deriv (fun s ↦ ρm s p.2 * (vm s p.2 + motoPressure cfg (ρm s p.2))) p.1 +
      deriv (fun y ↦ ρm p.1 y * vm p.1 y * (vm p.1 y + motoPressure cfg (ρm p.1 y))) p.2 =
      (ρm p.1 p.2 / cfg.tauMoto) * (vEqMoto (psiMoto cfg * ρm p.1 p.2) - vm p.1 p.2) ∧
    deriv (fun s ↦ ρc s p.2) p.1 + deriv (fun y ↦ ρc p.1 y * vc p.1 y) p.2 = 0 ∧
    deriv (fun s ↦ ρc s p.2 * (vc s p.2 + carPressure cfg (ρc s p.2))) p.1 +
      deriv (fun y ↦ ρc p.1 y * vc p.1 y * (vc p.1 y + carPressure cfg (ρc p.1 y))) p.2 =
      (ρc p.1 p.2 / cfg.tauCar) * (vEqCar (psiCar cfg * ρc p.1 p.2) - vc p.1 p.2)

@[simp, grind =]
theorem satisfiesConservativePrimAR_iff {cfg : TrafficGeometry} {vEqMoto vEqCar : ℝ → ℝ}
    {ρm vm ρc vc : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    SatisfiesConservativePrimAR cfg vEqMoto vEqCar ρm vm ρc vc Ω ↔
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ ρm s p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ ρm p.1 y * vm p.1 y) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ ρm s p.2 * (vm s p.2 + motoPressure cfg (ρm s p.2))) p.1 ∧
        DifferentiableAt ℝ
          (fun y ↦ ρm p.1 y * vm p.1 y * (vm p.1 y + motoPressure cfg (ρm p.1 y))) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ ρc s p.2) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ ρc p.1 y * vc p.1 y) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ ρc s p.2 * (vc s p.2 + carPressure cfg (ρc s p.2))) p.1 ∧
        DifferentiableAt ℝ
          (fun y ↦ ρc p.1 y * vc p.1 y * (vc p.1 y + carPressure cfg (ρc p.1 y))) p.2 ∧
        deriv (fun s ↦ ρm s p.2) p.1 + deriv (fun y ↦ ρm p.1 y * vm p.1 y) p.2 = 0 ∧
        deriv (fun s ↦ ρm s p.2 * (vm s p.2 + motoPressure cfg (ρm s p.2))) p.1 +
          deriv (fun y ↦ ρm p.1 y * vm p.1 y * (vm p.1 y + motoPressure cfg (ρm p.1 y))) p.2 =
          (ρm p.1 p.2 / cfg.tauMoto) * (vEqMoto (psiMoto cfg * ρm p.1 p.2) - vm p.1 p.2) ∧
        deriv (fun s ↦ ρc s p.2) p.1 + deriv (fun y ↦ ρc p.1 y * vc p.1 y) p.2 = 0 ∧
        deriv (fun s ↦ ρc s p.2 * (vc s p.2 + carPressure cfg (ρc s p.2))) p.1 +
          deriv (fun y ↦ ρc p.1 y * vc p.1 y * (vc p.1 y + carPressure cfg (ρc p.1 y))) p.2 =
          (ρc p.1 p.2 / cfg.tauCar) * (vEqCar (psiCar cfg * ρc p.1 p.2) - vc p.1 p.2) :=
  Iff.rfl

/-- Classical solution predicate for the 1D vector balance-law system
$\partial_t U + \partial_x f(U) = S(U)$ on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$. -/
def SatisfiesBalanceLawSystem (f s : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (U : ℝ → ℝ → Fin 4 → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, ∀ i : Fin 4,
    DifferentiableAt ℝ (fun τ ↦ U τ p.2 i) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ f (U p.1 y) i) p.2 ∧
    deriv (fun τ ↦ U τ p.2 i) p.1 + deriv (fun y ↦ f (U p.1 y) i) p.2 = s (U p.1 p.2) i

@[simp, grind =]
theorem satisfiesBalanceLawSystem_iff {f s : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {U : ℝ → ℝ → Fin 4 → ℝ} {Ω : Set (ℝ × ℝ)} :
    SatisfiesBalanceLawSystem f s U Ω ↔
      ∀ p ∈ Ω, ∀ i : Fin 4,
        DifferentiableAt ℝ (fun τ ↦ U τ p.2 i) p.1 ∧
        DifferentiableAt ℝ (fun y ↦ f (U p.1 y) i) p.2 ∧
        deriv (fun τ ↦ U τ p.2 i) p.1 + deriv (fun y ↦ f (U p.1 y) i) p.2 =
          s (U p.1 p.2) i := Iff.rfl

private lemma single_class_noncons_iff_cons {ρ v p : ℝ → ℝ} {x τ rhs : ℝ}
    (hρpos : 0 < ρ x)
    (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x)
    (hp : DifferentiableAt ℝ p x)
    {ρt vt pt : ℝ → ℝ} {t : ℝ}
    (hρt : DifferentiableAt ℝ ρt t) (hvt : DifferentiableAt ℝ vt t)
    (hpt : DifferentiableAt ℝ pt t)
    (hρt0 : ρt t = ρ x) (hvt0 : vt t = v x) (hpt0 : pt t = p x)
    (hmass : deriv ρt t + deriv (fun y ↦ ρ y * v y) x = 0) :
    (deriv (fun s ↦ vt s + pt s) t + v x * deriv (fun y ↦ v y + p y) x = (1 / τ) * rhs) ↔
      (deriv (fun s ↦ ρt s * (vt s + pt s)) t +
          deriv (fun y ↦ ρ y * v y * (v y + p y)) x = (ρ x / τ) * rhs) := by
  have hwt : DifferentiableAt ℝ (fun s ↦ vt s + pt s) t := hvt.add hpt
  have hwx : DifferentiableAt ℝ (fun y ↦ v y + p y) x := hv.add hp
  have hflux : DifferentiableAt ℝ (fun y ↦ ρ y * v y) x := hρ.mul hv
  have hdt : deriv (fun s ↦ ρt s * (vt s + pt s)) t =
      deriv ρt t * (vt t + pt t) + ρt t * deriv (fun s ↦ vt s + pt s) t :=
    (hρt.hasDerivAt.mul hwt.hasDerivAt).deriv
  have hdx : deriv (fun y ↦ ρ y * v y * (v y + p y)) x =
      deriv (fun y ↦ ρ y * v y) x * (v x + p x) + (ρ x * v x) * deriv (fun y ↦ v y + p y) x :=
    (hflux.hasDerivAt.mul hwx.hasDerivAt).deriv
  rw [hdt, hdx, hρt0, hvt0, hpt0]
  have hcomb : deriv ρt t * (v x + p x) + ρ x * deriv (fun s ↦ vt s + pt s) t +
      (deriv (fun y ↦ ρ y * v y) x * (v x + p x) + ρ x * v x * deriv (fun y ↦ v y + p y) x) =
      ρ x * (deriv (fun s ↦ vt s + pt s) t + v x * deriv (fun y ↦ v y + p y) x) := by
    linear_combination (v x + p x) * hmass
  rw [hcomb]
  have hρne : ρ x ≠ 0 := hρpos.ne'
  constructor
  · intro heq
    rw [heq]; ring
  · intro heq
    apply mul_left_cancel₀ hρne
    rw [heq]; ring

/-- Equivalence between the non-conservative two-class Aw–Rascle PDE and the conservative
primitive form for $C^1$ positive-density fields. -/
theorem satisfiesNonConservativeAR_iff_conservativePrimAR {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) (vEqMoto vEqCar : ℝ → ℝ) {ρm vm ρc vc : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hρpos : ∀ p ∈ Ω, 0 < ρm p.1 p.2 ∧ 0 < ρc p.1 p.2)
    (hreg : ∀ p ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ ρm s p.2) p.1 ∧ DifferentiableAt ℝ (fun y ↦ ρm p.1 y) p.2 ∧
      DifferentiableAt ℝ (fun s ↦ vm s p.2) p.1 ∧ DifferentiableAt ℝ (fun y ↦ vm p.1 y) p.2 ∧
      DifferentiableAt ℝ (fun s ↦ ρc s p.2) p.1 ∧ DifferentiableAt ℝ (fun y ↦ ρc p.1 y) p.2 ∧
      DifferentiableAt ℝ (fun s ↦ vc s p.2) p.1 ∧ DifferentiableAt ℝ (fun y ↦ vc p.1 y) p.2) :
    SatisfiesNonConservativeAR cfg vEqMoto vEqCar ρm vm ρc vc Ω ↔
      SatisfiesConservativePrimAR cfg vEqMoto vEqCar ρm vm ρc vc Ω := by
  rw [satisfiesNonConservativeAR_iff, satisfiesConservativePrimAR_iff]
  constructor <;> intro h p hp
  · rcases hρpos p hp with ⟨hmpos, hcpos⟩
    rcases hreg p hp with ⟨hmt, hmx, hvmt, hvmx, hct, hcx, hvct, hvcx⟩
    rcases h p hp with ⟨_, _, _, _, _, _, _, _, hm1, hm2, hc1, hc2⟩
    have hpmt : DifferentiableAt ℝ (fun s ↦ motoPressure cfg (ρm s p.2)) p.1 :=
      (HasDerivAt.comp p.1 (hasDerivAt_motoPressure hcfg hmpos) hmt.hasDerivAt).differentiableAt
    have hpmx : DifferentiableAt ℝ (fun y ↦ motoPressure cfg (ρm p.1 y)) p.2 :=
      (HasDerivAt.comp p.2 (hasDerivAt_motoPressure hcfg hmpos) hmx.hasDerivAt).differentiableAt
    have hpct : DifferentiableAt ℝ (fun s ↦ carPressure cfg (ρc s p.2)) p.1 :=
      (HasDerivAt.comp p.1 (hasDerivAt_carPressure hcfg hcpos) hct.hasDerivAt).differentiableAt
    have hpcx : DifferentiableAt ℝ (fun y ↦ carPressure cfg (ρc p.1 y)) p.2 :=
      (HasDerivAt.comp p.2 (hasDerivAt_carPressure hcfg hcpos) hcx.hasDerivAt).differentiableAt
    have hm2' :=
      (single_class_noncons_iff_cons hmpos hmx hvmx hpmx hmt hvmt hpmt rfl rfl rfl hm1).mp hm2
    have hc2' :=
      (single_class_noncons_iff_cons hcpos hcx hvcx hpcx hct hvct hpct rfl rfl rfl hc1).mp hc2
    exact ⟨hmt, hmx.mul hvmx, hmt.mul (hvmt.add hpmt), (hmx.mul hvmx).mul (hvmx.add hpmx),
      hct, hcx.mul hvcx, hct.mul (hvct.add hpct), (hcx.mul hvcx).mul (hvcx.add hpcx),
      hm1, hm2', hc1, hc2'⟩
  · rcases hρpos p hp with ⟨hmpos, hcpos⟩
    rcases hreg p hp with ⟨hmt, hmx, hvmt, hvmx, hct, hcx, hvct, hvcx⟩
    rcases h p hp with ⟨_, _, _, _, _, _, _, _, hm1, hm2, hc1, hc2⟩
    have hpmt : DifferentiableAt ℝ (fun s ↦ motoPressure cfg (ρm s p.2)) p.1 :=
      (HasDerivAt.comp p.1 (hasDerivAt_motoPressure hcfg hmpos) hmt.hasDerivAt).differentiableAt
    have hpmx : DifferentiableAt ℝ (fun y ↦ motoPressure cfg (ρm p.1 y)) p.2 :=
      (HasDerivAt.comp p.2 (hasDerivAt_motoPressure hcfg hmpos) hmx.hasDerivAt).differentiableAt
    have hpct : DifferentiableAt ℝ (fun s ↦ carPressure cfg (ρc s p.2)) p.1 :=
      (HasDerivAt.comp p.1 (hasDerivAt_carPressure hcfg hcpos) hct.hasDerivAt).differentiableAt
    have hpcx : DifferentiableAt ℝ (fun y ↦ carPressure cfg (ρc p.1 y)) p.2 :=
      (HasDerivAt.comp p.2 (hasDerivAt_carPressure hcfg hcpos) hcx.hasDerivAt).differentiableAt
    have hm2' :=
      (single_class_noncons_iff_cons hmpos hmx hvmx hpmx hmt hvmt hpmt rfl rfl rfl hm1).mpr hm2
    have hc2' :=
      (single_class_noncons_iff_cons hcpos hcx hvcx hpcx hct hvct hpct rfl rfl rfl hc1).mpr hc2
    exact ⟨hmt, hmx.mul hvmx, hvmt.add hpmt, hvmx.add hpmx, hct, hcx.mul hvcx, hvct.add hpct,
      hvcx.add hpcx, hm1, hm2', hc1, hc2'⟩

private lemma eventuallyEq_spatial_arFlux_primToCons {cfg : TrafficGeometry}
    {ρm vm ρc vc : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hρpos : ∀ p ∈ Ω, 0 < ρm p.1 p.2 ∧ 0 < ρc p.1 p.2) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    (∀ᶠ y in nhds p.2,
      arFlux cfg (primToCons cfg ![ρm p.1 y, vm p.1 y, ρc p.1 y, vc p.1 y]) 1 =
        ρm p.1 y * vm p.1 y * (vm p.1 y + motoPressure cfg (ρm p.1 y))) ∧
    (∀ᶠ y in nhds p.2,
      arFlux cfg (primToCons cfg ![ρm p.1 y, vm p.1 y, ρc p.1 y, vc p.1 y]) 3 =
        ρc p.1 y * vc p.1 y * (vc p.1 y + carPressure cfg (ρc p.1 y))) := by
  have hmem : ∀ᶠ y in nhds p.2, (p.1, y) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  constructor
  · filter_upwards [hmem] with y hy
    have heq := congrFun (arFlux_primToCons (cfg := cfg)
      (V := ![ρm p.1 y, vm p.1 y, ρc p.1 y, vc p.1 y])
      (hρpos (p.1, y) hy).1.ne' (hρpos (p.1, y) hy).2.ne') 1
    simpa using heq
  · filter_upwards [hmem] with y hy
    have heq := congrFun (arFlux_primToCons (cfg := cfg)
      (V := ![ρm p.1 y, vm p.1 y, ρc p.1 y, vc p.1 y])
      (hρpos (p.1, y) hy).1.ne' (hρpos (p.1, y) hy).2.ne') 3
    simpa using heq

/-- Equivalence between the conservative primitive PDE system and the vector balance law
$\partial_t U + \partial_x f(U) = S(U)$ on every open positive-density domain $\Omega$. -/
theorem satisfiesConservativePrimAR_iff_balanceLawSystem {cfg : TrafficGeometry}
    (vEqMoto vEqCar : ℝ → ℝ) {ρm vm ρc vc : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hρpos : ∀ p ∈ Ω, 0 < ρm p.1 p.2 ∧ 0 < ρc p.1 p.2) :
    SatisfiesConservativePrimAR cfg vEqMoto vEqCar ρm vm ρc vc Ω ↔
      SatisfiesBalanceLawSystem (arFlux cfg) (arSource cfg vEqMoto vEqCar)
        (fun t x ↦ primToCons cfg ![ρm t x, vm t x, ρc t x, vc t x]) Ω := by
  rw [satisfiesConservativePrimAR_iff, satisfiesBalanceLawSystem_iff]
  have hfx0 : ∀ t x, arFlux cfg (primToCons cfg ![ρm t x, vm t x, ρc t x, vc t x]) 0 =
      ρm t x * vm t x := fun t x ↦ by simp; ring
  have hfx2 : ∀ t x, arFlux cfg (primToCons cfg ![ρm t x, vm t x, ρc t x, vc t x]) 2 =
      ρc t x * vc t x := fun t x ↦ by simp; ring
  constructor
  · intro h p hp i
    rcases hρpos p hp with ⟨hmpos, hcpos⟩
    rcases h p hp with ⟨hd0t, hd0x, hd1t, hd1x, hd2t, hd2x, hd3t, hd3x, he0, he1, he2, he3⟩
    obtain ⟨heq1, heq3⟩ := eventuallyEq_spatial_arFlux_primToCons
      (cfg := cfg) (vm := vm) (vc := vc) hΩ hρpos hp
    have hs := arSource_primToCons (cfg := cfg) vEqMoto vEqCar
      (V := ![ρm p.1 p.2, vm p.1 p.2, ρc p.1 p.2, vc p.1 p.2]) hmpos.ne' hcpos.ne'
    match i with
    | 0 => simpa [hfx0, hs] using And.intro hd0t (And.intro hd0x he0)
    | 1 =>
      have hd1x' : DifferentiableAt ℝ
          (fun y ↦ arFlux cfg (primToCons cfg ![ρm p.1 y, vm p.1 y, ρc p.1 y, vc p.1 y]) 1) p.2 :=
        (Filter.EventuallyEq.differentiableAt_iff heq1).mpr hd1x
      refine ⟨by simpa using hd1t, hd1x', ?_⟩
      rw [Filter.EventuallyEq.deriv_eq heq1, hs]
      simpa using he1
    | 2 => simpa [hfx2, hs] using And.intro hd2t (And.intro hd2x he2)
    | 3 =>
      have hd3x' : DifferentiableAt ℝ
          (fun y ↦ arFlux cfg (primToCons cfg ![ρm p.1 y, vm p.1 y, ρc p.1 y, vc p.1 y]) 3) p.2 :=
        (Filter.EventuallyEq.differentiableAt_iff heq3).mpr hd3x
      refine ⟨by simpa using hd3t, hd3x', ?_⟩
      rw [Filter.EventuallyEq.deriv_eq heq3, hs]
      simpa using he3
  · intro h p hp
    rcases hρpos p hp with ⟨hmpos, hcpos⟩
    obtain ⟨heq1, heq3⟩ := eventuallyEq_spatial_arFlux_primToCons
      (cfg := cfg) (vm := vm) (vc := vc) hΩ hρpos hp
    have hs := arSource_primToCons (cfg := cfg) vEqMoto vEqCar
      (V := ![ρm p.1 p.2, vm p.1 p.2, ρc p.1 p.2, vc p.1 p.2]) hmpos.ne' hcpos.ne'
    obtain ⟨hd0t, hd0x, he0⟩ := h p hp 0
    obtain ⟨hd1t, hd1x, he1⟩ := h p hp 1
    obtain ⟨hd2t, hd2x, he2⟩ := h p hp 2
    obtain ⟨hd3t, hd3x, he3⟩ := h p hp 3
    simp only [primToCons_zero, hfx0, hs] at hd0t hd0x he0
    simp only [primToCons_two, hfx2, hs] at hd2t hd2x he2
    have hd1x' := (Filter.EventuallyEq.differentiableAt_iff heq1).mp hd1x
    have hd3x' := (Filter.EventuallyEq.differentiableAt_iff heq3).mp hd3x
    rw [Filter.EventuallyEq.deriv_eq heq1, hs] at he1
    rw [Filter.EventuallyEq.deriv_eq heq3, hs] at he3
    simp only [primToCons_one] at hd1t he1
    simp only [primToCons_three] at hd3t he3
    exact ⟨hd0t, hd0x, hd1t, hd1x', hd2t, hd2x, hd3t, hd3x',
      by simpa using he0, by simpa using he1, by simpa using he2, by simpa using he3⟩

/-- Full equivalence between the non-conservative PDE system and the conservative vector balance
law $\partial_t U + \partial_x f(U) = S(U)$ on open positive-density domains for $C^1$ fields. -/
theorem satisfiesNonConservativeAR_iff_balanceLawSystem {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) (vEqMoto vEqCar : ℝ → ℝ) {ρm vm ρc vc : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hρpos : ∀ p ∈ Ω, 0 < ρm p.1 p.2 ∧ 0 < ρc p.1 p.2)
    (hreg : ∀ p ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ ρm s p.2) p.1 ∧ DifferentiableAt ℝ (fun y ↦ ρm p.1 y) p.2 ∧
      DifferentiableAt ℝ (fun s ↦ vm s p.2) p.1 ∧ DifferentiableAt ℝ (fun y ↦ vm p.1 y) p.2 ∧
      DifferentiableAt ℝ (fun s ↦ ρc s p.2) p.1 ∧ DifferentiableAt ℝ (fun y ↦ ρc p.1 y) p.2 ∧
      DifferentiableAt ℝ (fun s ↦ vc s p.2) p.1 ∧ DifferentiableAt ℝ (fun y ↦ vc p.1 y) p.2) :
    SatisfiesNonConservativeAR cfg vEqMoto vEqCar ρm vm ρc vc Ω ↔
      SatisfiesBalanceLawSystem (arFlux cfg) (arSource cfg vEqMoto vEqCar)
        (fun t x ↦ primToCons cfg ![ρm t x, vm t x, ρc t x, vc t x]) Ω :=
  (satisfiesNonConservativeAR_iff_conservativePrimAR hcfg vEqMoto vEqCar hρpos hreg).trans
    (satisfiesConservativePrimAR_iff_balanceLawSystem vEqMoto vEqCar hΩ hρpos)

/-! ### 4. Equilibrium Steady-State Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `tableOneGeometry (1 / 5)`: every constant equilibrium state
$(\rho_{m0}, v_{em}(\psi_m \rho_{m0}), \rho_{c0}, v_{ec}(\psi_c \rho_{c0}))$ solves the
non-conservative two-class Aw–Rascle PDE globally on $\mathbb{R} \times \mathbb{R}$. -/
theorem constEquilibrium_satisfiesNonConservativeAR (vEqMoto vEqCar : ℝ → ℝ)
    (ρm0 ρc0 : ℝ) :
    let cfg := tableOneGeometry (1 / 5)
    SatisfiesNonConservativeAR cfg vEqMoto vEqCar
      (fun _ _ ↦ ρm0) (fun _ _ ↦ vEqMoto (psiMoto cfg * ρm0))
      (fun _ _ ↦ ρc0) (fun _ _ ↦ vEqCar (psiCar cfg * ρc0)) Set.univ := by
  intro cfg
  rw [satisfiesNonConservativeAR_iff]
  intro p _
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Non-vacuity witness on `tableOneGeometry (1 / 5)`: every positive constant equilibrium state
solves the vector balance law `SatisfiesBalanceLawSystem` globally on
$\mathbb{R} \times \mathbb{R}$. -/
theorem constEquilibrium_satisfiesBalanceLawSystem (vEqMoto vEqCar : ℝ → ℝ)
    {ρm0 ρc0 : ℝ} (hm : 0 < ρm0) (hc : 0 < ρc0) :
    let cfg := tableOneGeometry (1 / 5)
    SatisfiesBalanceLawSystem (arFlux cfg) (arSource cfg vEqMoto vEqCar)
      (fun _ _ ↦ primToCons cfg
        ![ρm0, vEqMoto (psiMoto cfg * ρm0), ρc0, vEqCar (psiCar cfg * ρc0)]) Set.univ := by
  intro cfg
  refine (satisfiesNonConservativeAR_iff_balanceLawSystem
    isPhysical_tableOneGeometry_fifth vEqMoto vEqCar isOpen_univ
    (fun _ _ ↦ ⟨hm, hc⟩)
    (fun _ _ ↦ ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _⟩)).mp
    (constEquilibrium_satisfiesNonConservativeAR vEqMoto vEqCar ρm0 ρc0)

end Papers.arxiv_2306_00692
