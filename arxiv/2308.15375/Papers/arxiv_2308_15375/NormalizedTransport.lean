/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15375.ContinuumBasics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Multigroup Thermal Radiative Transfer and Normalized Boltzmann Transport Equation

Formalization under standard Lean axioms of the continuous multigroup thermal radiative transfer
and normalized Boltzmann transport equation (NBTE) theory from Joseph M. Coale and Dmitriy Y.
Anistratov, *A Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment
Equations and POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation*
(`arXiv:2308.15375v1`, Sections 2, 3, 4, and 5):

1. **Multigroup BTE & Material Energy Balance**: classical PDE, inflow boundary condition, and
   initial condition predicates `SatisfiesMultigroupBTE`, `SatisfiesBTEInflowBC`, `SatisfiesBTEIC`,
   `SatisfiesMEB`, `SatisfiesMEBIC`, and the zeroth-moment reformulation
   `satisfiesMEB_deriv_eq_sum_zerothMoment`.
2. **Normalized Angular Intensity & NBTE**: `zerothMoment`, `normalizedIntensity`, unit spherical
   normalization `integral_normalizedIntensity_eq_one`, `modifiedOpacity`, `scaledPlanckGroup`,
   operator-form components `nbteTransportOp` and `nbteSource`, `SatisfiesMultigroupNBTE`,
   `SatisfiesConservativeNBTE`, `SatisfiesNBTEInflowBC`, `SatisfiesNBTEIC`, and exact two-way
   equivalence theorems connecting BTE, conservative NBTE, and non-conservative NBTE.
3. **Non-degenerate space-time-angle solution witness**: explicit two-group (`G = 2`) positive
   anisotropic solution `(I, T, ϰ, B, ε)` satisfying `SatisfiesMultigroupBTE`, `SatisfiesMEB`,
   `SatisfiesMultigroupNBTE`, strict positivity, and unit spherical normalization simultaneously.

## Main declarations

- BTE & MEB: `Papers.arxiv_2308_15375.SatisfiesMultigroupBTE`,
  `Papers.arxiv_2308_15375.SatisfiesBTEInflowBC`,
  `Papers.arxiv_2308_15375.SatisfiesBTEIC`, `Papers.arxiv_2308_15375.SatisfiesMEB`,
  `Papers.arxiv_2308_15375.SatisfiesMEBIC`,
  `Papers.arxiv_2308_15375.satisfiesMEB_deriv_eq_sum_zerothMoment`.
- Normalization & NBTE: `Papers.arxiv_2308_15375.zerothMoment`,
  `Papers.arxiv_2308_15375.normalizedIntensity`,
  `Papers.arxiv_2308_15375.zerothMoment_mul_normalizedIntensity`,
  `Papers.arxiv_2308_15375.integral_normalizedIntensity_eq_one`,
  `Papers.arxiv_2308_15375.modifiedOpacity`,
  `Papers.arxiv_2308_15375.scaledPlanckGroup`, `Papers.arxiv_2308_15375.nbteTransportOp`,
  `Papers.arxiv_2308_15375.nbteSource`, `Papers.arxiv_2308_15375.SatisfiesMultigroupNBTE`,
  `Papers.arxiv_2308_15375.SatisfiesConservativeNBTE`,
  `Papers.arxiv_2308_15375.SatisfiesNBTEInflowBC`,
  `Papers.arxiv_2308_15375.SatisfiesNBTEIC`.
- Equivalences & Witness: `Papers.arxiv_2308_15375.satisfiesMultigroupNBTE_iff_operator_form`,
  `Papers.arxiv_2308_15375.conservativeNBTE_iff_nbte_at`,
  `Papers.arxiv_2308_15375.bte_iff_nbte_normalizedIntensity_at`,
  `Papers.arxiv_2308_15375.satisfiesMultigroupBTE_mul_iff_conservativeNBTE`,
  `Papers.arxiv_2308_15375.satisfiesConservativeNBTE_iff_multigroupNBTE`,
  `Papers.arxiv_2308_15375.satisfiesMultigroupBTE_iff_multigroupNBTE_normalizedIntensity`,
  `Papers.arxiv_2308_15375.satisfiesBTEInflowBC_iff_nbteInflowBC_normalizedIntensity`,
  `Papers.arxiv_2308_15375.satisfiesBTEIC_iff_nbteIC_normalizedIntensity`,
  `Papers.arxiv_2308_15375.exists_nontrivial_multigroupBTE_nbte_solution`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 2 (lines 283–328): Eq. (1) (`SatisfiesMultigroupBTE`),
    Eq. (2) (`SatisfiesBTEInflowBC`), Eq. (3) (`SatisfiesBTEIC`),
    Eq. (4) (`SatisfiesMEB`, `satisfiesMEB_deriv_eq_sum_zerothMoment`),
    Eq. (5) (`SatisfiesMEBIC`).
  - Section 3 (lines 334–375), Section 4 (Eq. (35), lines
    535–542), and Section 5 (Eq. (63), lines 831–836): Eq. (7) (`zerothMoment`),
    Eq. (8) (`normalizedIntensity`, `integral_normalizedIntensity_eq_one`),
    Eq. (9) (`modifiedOpacity`, `scaledPlanckGroup`, `SatisfiesMultigroupNBTE`,
    `conservativeNBTE_iff_nbte_at`,
    `satisfiesMultigroupBTE_iff_multigroupNBTE_normalizedIntensity`),
    Eq. (12) (`SatisfiesNBTEInflowBC`,
    `satisfiesBTEInflowBC_iff_nbteInflowBC_normalizedIntensity`),
    Eq. (14) (`SatisfiesNBTEIC`, `satisfiesBTEIC_iff_nbteIC_normalizedIntensity`),
    Eq. (35) (`nbteTransportOp`, `nbteSource`,
    `satisfiesMultigroupNBTE_iff_operator_form`), Eq. (63) (`SatisfiesConservativeNBTE`,
    `satisfiesConservativeNBTE_iff_multigroupNBTE`).

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Interval

/-! ### 1. Multigroup BTE, MEB, and Normalized Boltzmann Transport Equation (NBTE) -/

section MultigroupTransport

/-- Classical PDE predicate for the continuous multigroup Boltzmann transport equation:
`(1/c) ∂_t I_g + Ω · ∇I_g + ϰ_g(T) I_g = ϰ_g(T) B_g(T)` at `(r, Ω, t)` for all groups
`g : Fin G`. -/
def SatisfiesMultigroupBTE {G : ℕ} (c : ℝ)
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ : Fin G → ℝ → ℝ) (B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) : Prop :=
  ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    (1 / c) * deriv (fun s ↦ I g r Ω s) t +
      advectiveDeriv (fun x ↦ I g x Ω t) r Ω +
      ϰ g (T r t) * I g r Ω t =
    ϰ g (T r t) * B g (T r t)

/-- Unfolding lemma for `SatisfiesMultigroupBTE`. -/
theorem satisfiesMultigroupBTE_def {G : ℕ} (c : ℝ)
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ : Fin G → ℝ → ℝ) (B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMultigroupBTE c I T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        (1 / c) * deriv (fun s ↦ I g r Ω s) t +
          advectiveDeriv (fun x ↦ I g x Ω t) r Ω +
          ϰ g (T r t) * I g r Ω t =
        ϰ g (T r t) * B g (T r t) := Iff.rfl

@[simp, grind =]
theorem satisfiesMultigroupBTE_iff {G : ℕ} (c : ℝ)
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ : Fin G → ℝ → ℝ) (B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMultigroupBTE c I T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        (1 / c) * deriv (fun s ↦ I g r Ω s) t +
          advectiveDeriv (fun x ↦ I g x Ω t) r Ω +
          ϰ g (T r t) * I g r Ω t =
        ϰ g (T r t) * B g (T r t) := Iff.rfl

/-- Inflow boundary condition for the multigroup BTE: on `∂Γ` for incoming
directions `⟪Ω.1, n_Γ(r)⟫_ℝ < 0` and `t ∈ [0, tEnd]`, `I_g(r, Ω, t) = I_g^{in}(r, Ω, t)`. -/
def SatisfiesBTEInflowBC {G : ℕ}
    (I Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) : Prop :=
  ∀ g : Fin G, ∀ r ∈ dGamma, ∀ Ω : KineticTransport.UnitSphere 3,
    ⟪Ω.1, nGamma r⟫_ℝ < 0 → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, I g r Ω t = Iin g r Ω t

/-- Unfolding lemma for `SatisfiesBTEInflowBC`. -/
theorem satisfiesBTEInflowBC_def {G : ℕ}
    (I Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) :
    SatisfiesBTEInflowBC I Iin dGamma nGamma tEnd ↔
      ∀ g : Fin G, ∀ r ∈ dGamma, ∀ Ω : KineticTransport.UnitSphere 3,
        ⟪Ω.1, nGamma r⟫_ℝ < 0 → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, I g r Ω t = Iin g r Ω t := Iff.rfl

@[simp, grind =]
theorem satisfiesBTEInflowBC_iff {G : ℕ}
    (I Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) :
    SatisfiesBTEInflowBC I Iin dGamma nGamma tEnd ↔
      ∀ g : Fin G, ∀ r ∈ dGamma, ∀ Ω : KineticTransport.UnitSphere 3,
        ⟪Ω.1, nGamma r⟫_ℝ < 0 → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, I g r Ω t = Iin g r Ω t := Iff.rfl

/-- Initial condition for the multigroup BTE: `I_g(r, Ω, 0) = I_g⁰(r, Ω)`. -/
def SatisfiesBTEIC {G : ℕ}
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (I0 : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, I g r Ω 0 = I0 g r Ω

/-- Unfolding lemma for `SatisfiesBTEIC`. -/
theorem satisfiesBTEIC_def {G : ℕ}
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (I0 : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesBTEIC I I0 D ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, I g r Ω 0 = I0 g r Ω := Iff.rfl

@[simp, grind =]
theorem satisfiesBTEIC_iff {G : ℕ}
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (I0 : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesBTEIC I I0 D ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, I g r Ω 0 = I0 g r Ω := Iff.rfl

/-- Material energy balance (MEB) equation:
`∂_t ε(T(r, t)) = ∑_g ∫_{S²} ϰ_g(T(r, t)) (I_g(r, Ω, t) - B_g(T(r, t))) dΩ`. -/
def SatisfiesMEB {G : ℕ}
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ε : ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) : Prop :=
  ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    deriv (fun s ↦ ε (T r s)) t =
      ∑ g : Fin G, ∫ Ω, ϰ g (T r t) * (I g r Ω t - B g (T r t))
        ∂(KineticTransport.sphereMeasure 3)

/-- Unfolding lemma for `SatisfiesMEB`. -/
theorem satisfiesMEB_def {G : ℕ}
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ε : ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMEB I T ε ϰ B D tEnd ↔
      ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ ε (T r s)) t =
          ∑ g : Fin G, ∫ Ω, ϰ g (T r t) * (I g r Ω t - B g (T r t))
            ∂(KineticTransport.sphereMeasure 3) := Iff.rfl

@[simp, grind =]
theorem satisfiesMEB_iff {G : ℕ}
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ε : ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMEB I T ε ϰ B D tEnd ↔
      ∀ r ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        deriv (fun s ↦ ε (T r s)) t =
          ∑ g : Fin G, ∫ Ω, ϰ g (T r t) * (I g r Ω t - B g (T r t))
            ∂(KineticTransport.sphereMeasure 3) := Iff.rfl

/-- Initial condition for the material temperature in the MEB equation:
`T(r, 0) = T⁰(r)`. -/
def SatisfiesMEBIC (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ r ∈ D, T r 0 = T0 r

/-- Unfolding lemma for `SatisfiesMEBIC`. -/
theorem satisfiesMEBIC_def (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesMEBIC T T0 D ↔ ∀ r ∈ D, T r 0 = T0 r := Iff.rfl

@[simp, grind =]
theorem satisfiesMEBIC_iff (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesMEBIC T T0 D ↔ ∀ r ∈ D, T r 0 = T0 r := Iff.rfl

/-- Zeroth angular moment: `ϕ_g(r, t) = ∫_{S²} I_g(r, Ω, t) dΩ`. -/
def zerothMoment (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ Ω, I_g r Ω t ∂(KineticTransport.sphereMeasure 3)

/-- Unfolding lemma for `zerothMoment`. -/
theorem zerothMoment_def (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    zerothMoment I_g r t = ∫ Ω, I_g r Ω t ∂(KineticTransport.sphereMeasure 3) := by rfl

private lemma sphereMeasure_univ_real :
    (KineticTransport.sphereMeasure 3).real Set.univ = 4 * Real.pi := by
  rw [← KineticTransport.sphereArea_def, KineticTransport.sphereArea_three]

theorem zerothMoment_const (a : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    zerothMoment (fun _ _ _ ↦ a) r t = 4 * Real.pi * a := by
  rw [zerothMoment_def, integral_const, smul_eq_mul, sphereMeasure_univ_real]

/-- MEB identity expressed in terms of `zerothMoment` and `4π`:
if `I` satisfies the MEB and each `Ω ↦ I g r Ω t` is integrable on `S²`, then
`∂_t ε(T(r, t)) = ∑_g ϰ_g(T(r, t)) (ϕ_g(r, t) - 4π B_g(T(r, t)))`. -/
theorem satisfiesMEB_deriv_eq_sum_zerothMoment {G : ℕ}
    {I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {ε : ℝ → ℝ} {ϰ B : Fin G → ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {tEnd : ℝ}
    (hmeb : SatisfiesMEB I T ε ϰ B D tEnd)
    (hint : ∀ g r, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      Integrable (fun Ω ↦ I g r Ω t) (KineticTransport.sphereMeasure 3))
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ D) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) tEnd) :
    deriv (fun s ↦ ε (T r s)) t =
      ∑ g : Fin G, ϰ g (T r t) * (zerothMoment (I g) r t - 4 * Real.pi * B g (T r t)) := by
  rw [(satisfiesMEB_iff I T ε ϰ B D tEnd).mp hmeb r hr t ht]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hg : Integrable (fun Ω ↦ I g r Ω t) (KineticTransport.sphereMeasure 3) := hint g r hr t ht
  have hconst : Integrable (fun _ : KineticTransport.UnitSphere 3 ↦ B g (T r t))
      (KineticTransport.sphereMeasure 3) := integrable_const _
  rw [integral_const_mul, integral_sub hg hconst, integral_const, smul_eq_mul,
    sphereMeasure_univ_real, ← zerothMoment_def]

/-- Normalized angular intensity:
`Ī_g(r, Ω, t) = I_g(r, Ω, t) / ϕ_g(r, t)`. -/
def normalizedIntensity (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (Ω : KineticTransport.UnitSphere 3) (t : ℝ) : ℝ :=
  I_g r Ω t / zerothMoment I_g r t

/-- Unfolding lemma for `normalizedIntensity`. -/
theorem normalizedIntensity_def
    (I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    normalizedIntensity I_g r Ω t = I_g r Ω t / zerothMoment I_g r t := by rfl

/-- Reconstruction `ϕ_g(r, t) * Ī_g(r, Ω, t) = I_g(r, Ω, t)` whenever `ϕ_g(r, t) ≠ 0`. -/
theorem zerothMoment_mul_normalizedIntensity
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hφ : zerothMoment I_g r t ≠ 0)
    (Ω : KineticTransport.UnitSphere 3) :
    zerothMoment I_g r t * normalizedIntensity I_g r Ω t = I_g r Ω t := by
  rw [normalizedIntensity_def, mul_div_cancel₀ _ hφ]

/-- Unit angular normalization (Section 3, line 373): `∫_{S²} Ī_g(r, Ω, t) dΩ = 1` whenever
`ϕ_g(r, t) ≠ 0` (which already implies integrability of `I_g(r, ·, t)` on `S²`). -/
theorem integral_normalizedIntensity_eq_one
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hφ : zerothMoment I_g r t ≠ 0) :
    ∫ Ω, normalizedIntensity I_g r Ω t ∂(KineticTransport.sphereMeasure 3) = 1 := by
  simp_rw [normalizedIntensity_def, div_eq_mul_inv, integral_mul_const, ← zerothMoment_def]
  exact mul_inv_cancel₀ hφ

/-- Nonnegativity preservation for `normalizedIntensity` when `I_g ≥ 0` and `0 ≤ ϕ_g`. -/
theorem normalizedIntensity_nonneg
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} {Ω : KineticTransport.UnitSphere 3}
    (hI : 0 ≤ I_g r Ω t) (hφ : 0 ≤ zerothMoment I_g r t) :
    0 ≤ normalizedIntensity I_g r Ω t :=
  div_nonneg hI hφ

/-- Strict positivity preservation for `normalizedIntensity` when `I_g > 0` and `0 < ϕ_g`. -/
theorem normalizedIntensity_pos
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} {Ω : KineticTransport.UnitSphere 3}
    (hI : 0 < I_g r Ω t) (hφ : 0 < zerothMoment I_g r t) :
    0 < normalizedIntensity I_g r Ω t :=
  div_pos hI hφ

/-- Modified opacity in the NBTE:
`ϰ̂_g = ϰ_g(T) + (1/c) ∂_t ln(ϕ_g) + Ω · ∇ ln(ϕ_g)`. -/
def modifiedOpacity (c : ℝ) (ϰ_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (Ω : KineticTransport.UnitSphere 3) (t : ℝ) : ℝ :=
  ϰ_g (T r t) + (1 / c) * deriv (fun s ↦ Real.log (φ_g r s)) t +
    advectiveDeriv (fun x ↦ Real.log (φ_g x t)) r Ω

/-- Unfolding lemma for `modifiedOpacity`. -/
theorem modifiedOpacity_def (c : ℝ) (ϰ_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    modifiedOpacity c ϰ_g T φ_g r Ω t =
      ϰ_g (T r t) + (1 / c) * deriv (fun s ↦ Real.log (φ_g r s)) t +
        advectiveDeriv (fun x ↦ Real.log (φ_g x t)) r Ω := by rfl

/-- Scaled Planckian function in the NBTE:
`B̄_g(T, ϕ_g) = B_g(T(r, t)) / ϕ_g(r, t)`. -/
def scaledPlanckGroup (B_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  B_g (T r t) / φ_g r t

/-- Unfolding lemma for `scaledPlanckGroup`. -/
theorem scaledPlanckGroup_def (B_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    scaledPlanckGroup B_g T φ_g r t = B_g (T r t) / φ_g r t := by rfl

/-- Spatial streaming + modified-absorption operator `L̄_g[T, ϕ_g]` in the operator form of the
NBTE: `(L̄_g Ī_g)(r, Ω, t) = Ω · ∇Ī_g + ϰ̂_g Ī_g`. -/
def nbteTransportOp (c : ℝ) (ϰ_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (Ibar_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (Ω : KineticTransport.UnitSphere 3) (t : ℝ) : ℝ :=
  advectiveDeriv (fun x ↦ Ibar_g x Ω t) r Ω +
    modifiedOpacity c ϰ_g T φ_g r Ω t * Ibar_g r Ω t

/-- Unfolding lemma for `nbteTransportOp`. -/
theorem nbteTransportOp_def (c : ℝ) (ϰ_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (Ibar_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    nbteTransportOp c ϰ_g T φ_g Ibar_g r Ω t =
      advectiveDeriv (fun x ↦ Ibar_g x Ω t) r Ω +
        modifiedOpacity c ϰ_g T φ_g r Ω t * Ibar_g r Ω t := by rfl

/-- Scaled Planckian emission source `q̄_g(T, ϕ_g) = ϰ_g(T) B̄_g(T, ϕ_g)`. -/
def nbteSource (ϰ_g B_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ϰ_g (T r t) * scaledPlanckGroup B_g T φ_g r t

/-- Unfolding lemma for `nbteSource`. -/
theorem nbteSource_def (ϰ_g B_g : ℝ → ℝ) (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (φ_g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    nbteSource ϰ_g B_g T φ_g r t = ϰ_g (T r t) * scaledPlanckGroup B_g T φ_g r t := by rfl

/-- Classical PDE predicate for the continuous multigroup NBTE:
`(1/c) ∂_t Ī_g + Ω · ∇Ī_g + ϰ̂_g Ī_g = ϰ_g B̄_g`. -/
def SatisfiesMultigroupNBTE {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) : Prop :=
  ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    (1 / c) * deriv (fun s ↦ Ibar g r Ω s) t +
      advectiveDeriv (fun x ↦ Ibar g x Ω t) r Ω +
      modifiedOpacity c (ϰ g) T (φ g) r Ω t * Ibar g r Ω t =
    ϰ g (T r t) * scaledPlanckGroup (B g) T (φ g) r t

/-- Unfolding lemma for `SatisfiesMultigroupNBTE`. -/
theorem satisfiesMultigroupNBTE_def {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMultigroupNBTE c Ibar φ T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        (1 / c) * deriv (fun s ↦ Ibar g r Ω s) t +
          advectiveDeriv (fun x ↦ Ibar g x Ω t) r Ω +
          modifiedOpacity c (ϰ g) T (φ g) r Ω t * Ibar g r Ω t =
        ϰ g (T r t) * scaledPlanckGroup (B g) T (φ g) r t := Iff.rfl

@[simp, grind =]
theorem satisfiesMultigroupNBTE_iff {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMultigroupNBTE c Ibar φ T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        (1 / c) * deriv (fun s ↦ Ibar g r Ω s) t +
          advectiveDeriv (fun x ↦ Ibar g x Ω t) r Ω +
          modifiedOpacity c (ϰ g) T (φ g) r Ω t * Ibar g r Ω t =
        ϰ g (T r t) * scaledPlanckGroup (B g) T (φ g) r t := Iff.rfl

/-- Operator-form equivalence for the multigroup NBTE:
`(1/c) ∂_t Ī_g + L̄_g[T, ϕ_g] Ī_g = q̄_g(T, ϕ_g)`. -/
theorem satisfiesMultigroupNBTE_iff_operator_form {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMultigroupNBTE c Ibar φ T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        (1 / c) * deriv (fun s ↦ Ibar g r Ω s) t +
          nbteTransportOp c (ϰ g) T (φ g) (Ibar g) r Ω t =
        nbteSource (ϰ g) (B g) T (φ g) r t := by
  simp only [satisfiesMultigroupNBTE_iff, nbteTransportOp_def, nbteSource_def, add_assoc]

/-- Alternative conservative product form of the multigroup NBTE:
`(1/c) ∂_t (ϕ_g Ī_g) + Ω · ∇(ϕ_g Ī_g) + ϰ_g ϕ_g Ī_g = ϰ_g B_g`. -/
def SatisfiesConservativeNBTE {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) : Prop :=
  ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
    (1 / c) * deriv (fun s ↦ φ g r s * Ibar g r Ω s) t +
      advectiveDeriv (fun x ↦ φ g x t * Ibar g x Ω t) r Ω +
      ϰ g (T r t) * (φ g r t * Ibar g r Ω t) =
    ϰ g (T r t) * B g (T r t)

/-- Unfolding lemma for `SatisfiesConservativeNBTE`. -/
theorem satisfiesConservativeNBTE_def {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesConservativeNBTE c Ibar φ T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        (1 / c) * deriv (fun s ↦ φ g r s * Ibar g r Ω s) t +
          advectiveDeriv (fun x ↦ φ g x t * Ibar g x Ω t) r Ω +
          ϰ g (T r t) * (φ g r t * Ibar g r Ω t) =
        ϰ g (T r t) * B g (T r t) := Iff.rfl

@[simp, grind =]
theorem satisfiesConservativeNBTE_iff {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesConservativeNBTE c Ibar φ T ϰ B D tEnd ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3, ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
        (1 / c) * deriv (fun s ↦ φ g r s * Ibar g r Ω s) t +
          advectiveDeriv (fun x ↦ φ g x t * Ibar g x Ω t) r Ω +
          ϰ g (T r t) * (φ g r t * Ibar g r Ω t) =
        ϰ g (T r t) * B g (T r t) := Iff.rfl

/-- Inflow boundary condition for the multigroup NBTE: on `∂Γ` for incoming
directions `⟪Ω.1, n_Γ(r)⟫_ℝ < 0`, `Ī_g(r, Ω, t) = I_g^{in}(r, Ω, t) / ϕ_g(r, t)`. -/
def SatisfiesNBTEInflowBC {G : ℕ}
    (Ibar Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) : Prop :=
  ∀ g : Fin G, ∀ r ∈ dGamma, ∀ Ω : KineticTransport.UnitSphere 3,
    ⟪Ω.1, nGamma r⟫_ℝ < 0 → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      Ibar g r Ω t = Iin g r Ω t / φ g r t

/-- Unfolding lemma for `SatisfiesNBTEInflowBC`. -/
theorem satisfiesNBTEInflowBC_def {G : ℕ}
    (Ibar Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) :
    SatisfiesNBTEInflowBC Ibar Iin φ dGamma nGamma tEnd ↔
      ∀ g : Fin G, ∀ r ∈ dGamma, ∀ Ω : KineticTransport.UnitSphere 3,
        ⟪Ω.1, nGamma r⟫_ℝ < 0 → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
          Ibar g r Ω t = Iin g r Ω t / φ g r t := Iff.rfl

@[simp, grind =]
theorem satisfiesNBTEInflowBC_iff {G : ℕ}
    (Ibar Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ) :
    SatisfiesNBTEInflowBC Ibar Iin φ dGamma nGamma tEnd ↔
      ∀ g : Fin G, ∀ r ∈ dGamma, ∀ Ω : KineticTransport.UnitSphere 3,
        ⟪Ω.1, nGamma r⟫_ℝ < 0 → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
          Ibar g r Ω t = Iin g r Ω t / φ g r t := Iff.rfl

/-- Initial condition for the multigroup NBTE:
`Ī_g(r, Ω, 0) = I_g⁰(r, Ω) / ϕ_g(r, 0)`. -/
def SatisfiesNBTEIC {G : ℕ}
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (I0 : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3,
    Ibar g r Ω 0 = I0 g r Ω / φ g r 0

/-- Unfolding lemma for `SatisfiesNBTEIC`. -/
theorem satisfiesNBTEIC_def {G : ℕ}
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (I0 : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesNBTEIC Ibar I0 φ D ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3,
        Ibar g r Ω 0 = I0 g r Ω / φ g r 0 := Iff.rfl

@[simp, grind =]
theorem satisfiesNBTEIC_iff {G : ℕ}
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (I0 : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesNBTEIC Ibar I0 φ D ↔
      ∀ g : Fin G, ∀ r ∈ D, ∀ Ω : KineticTransport.UnitSphere 3,
        Ibar g r Ω 0 = I0 g r Ω / φ g r 0 := Iff.rfl

private lemma deriv_log_comp_at {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hf0 : f t ≠ 0) :
    deriv (fun s ↦ Real.log (f s)) t = deriv f t / f t := by
  have h : HasDerivAt (fun s ↦ Real.log (f s)) (deriv f t / f t) t := by
    rw [div_eq_mul_inv, mul_comm]
    exact (Real.hasDerivAt_log hf0).comp t hf.hasDerivAt
  exact h.deriv

/-- Pointwise equivalence between the conservative product form Eq. (63) and the
normalized NBTE Eq. (9) at `(r, Ω, t)` whenever `φ_g r t ≠ 0` and all factors are
differentiable at `(r, t)`. -/
theorem conservativeNBTE_iff_nbte_at {c : ℝ}
    {Ibar_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {φ_g T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {ϰ_g B_g : ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {Ω : KineticTransport.UnitSphere 3} {t : ℝ}
    (hφ_ne : φ_g r t ≠ 0)
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ_g r s) t)
    (hI_t : DifferentiableAt ℝ (fun s ↦ Ibar_g r Ω s) t)
    (hφ_r : DifferentiableAt ℝ (fun x ↦ φ_g x t) r)
    (hI_r : DifferentiableAt ℝ (fun x ↦ Ibar_g x Ω t) r) :
    ((1 / c) * deriv (fun s ↦ φ_g r s * Ibar_g r Ω s) t +
        advectiveDeriv (fun x ↦ φ_g x t * Ibar_g x Ω t) r Ω +
        ϰ_g (T r t) * (φ_g r t * Ibar_g r Ω t) =
      ϰ_g (T r t) * B_g (T r t)) ↔
    ((1 / c) * deriv (fun s ↦ Ibar_g r Ω s) t +
        advectiveDeriv (fun x ↦ Ibar_g x Ω t) r Ω +
        modifiedOpacity c ϰ_g T φ_g r Ω t * Ibar_g r Ω t =
      ϰ_g (T r t) * scaledPlanckGroup B_g T φ_g r t) := by
  have hdt : deriv (fun s ↦ φ_g r s * Ibar_g r Ω s) t =
      deriv (fun s ↦ φ_g r s) t * Ibar_g r Ω t + φ_g r t * deriv (fun s ↦ Ibar_g r Ω s) t :=
    deriv_fun_mul hφ_t hI_t
  have hdr : advectiveDeriv (fun x ↦ φ_g x t * Ibar_g x Ω t) r Ω =
      advectiveDeriv (fun x ↦ φ_g x t) r Ω * Ibar_g r Ω t +
        φ_g r t * advectiveDeriv (fun x ↦ Ibar_g x Ω t) r Ω :=
    advectiveDeriv_mul hφ_r hI_r Ω
  have hlogt : deriv (fun s ↦ Real.log (φ_g r s)) t = deriv (fun s ↦ φ_g r s) t / φ_g r t :=
    deriv_log_comp_at hφ_t hφ_ne
  have hlogr : advectiveDeriv (fun x ↦ Real.log (φ_g x t)) r Ω =
      advectiveDeriv (fun x ↦ φ_g x t) r Ω / φ_g r t :=
    advectiveDeriv_log hφ_r hφ_ne Ω
  have hscale :
      (1 / c) * deriv (fun s ↦ φ_g r s * Ibar_g r Ω s) t +
        advectiveDeriv (fun x ↦ φ_g x t * Ibar_g x Ω t) r Ω +
        ϰ_g (T r t) * (φ_g r t * Ibar_g r Ω t) - ϰ_g (T r t) * B_g (T r t) =
      φ_g r t * ((1 / c) * deriv (fun s ↦ Ibar_g r Ω s) t +
        advectiveDeriv (fun x ↦ Ibar_g x Ω t) r Ω +
        modifiedOpacity c ϰ_g T φ_g r Ω t * Ibar_g r Ω t -
        ϰ_g (T r t) * scaledPlanckGroup B_g T φ_g r t) := by
    rw [hdt, hdr, modifiedOpacity_def, scaledPlanckGroup_def, hlogt, hlogr]
    field_simp
    ring
  rw [← sub_eq_zero, hscale, mul_eq_zero, or_iff_right hφ_ne, sub_eq_zero]

/-- Pointwise equivalence between the BTE for `I_g` and the NBTE for `normalizedIntensity I_g`
at `(r, Ω, t)` whenever `zerothMoment I_g r t ≠ 0` and both `I_g` and `zerothMoment I_g` are
differentiable at `(r, t)`. -/
theorem bte_iff_nbte_normalizedIntensity_at {c : ℝ}
    {I_g : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {ϰ_g B_g : ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {Ω : KineticTransport.UnitSphere 3} {t : ℝ}
    (hφ_ne : zerothMoment I_g r t ≠ 0)
    (hI_t : DifferentiableAt ℝ (fun s ↦ I_g r Ω s) t)
    (hφ_t : DifferentiableAt ℝ (fun s ↦ zerothMoment I_g r s) t)
    (hI_r : DifferentiableAt ℝ (fun x ↦ I_g x Ω t) r)
    (hφ_r : DifferentiableAt ℝ (fun x ↦ zerothMoment I_g x t) r) :
    ((1 / c) * deriv (fun s ↦ I_g r Ω s) t +
        advectiveDeriv (fun x ↦ I_g x Ω t) r Ω +
        ϰ_g (T r t) * I_g r Ω t =
      ϰ_g (T r t) * B_g (T r t)) ↔
    ((1 / c) * deriv (fun s ↦ normalizedIntensity I_g r Ω s) t +
        advectiveDeriv (fun x ↦ normalizedIntensity I_g x Ω t) r Ω +
        modifiedOpacity c ϰ_g T (zerothMoment I_g) r Ω t * normalizedIntensity I_g r Ω t =
      ϰ_g (T r t) * scaledPlanckGroup B_g T (zerothMoment I_g) r t) := by
  have hIbar_t : DifferentiableAt ℝ (fun s ↦ normalizedIntensity I_g r Ω s) t :=
    hI_t.fun_div hφ_t hφ_ne
  have hIbar_r : DifferentiableAt ℝ (fun x ↦ normalizedIntensity I_g x Ω t) r := by
    have hinv : DifferentiableAt ℝ (fun x ↦ (zerothMoment I_g x t)⁻¹) r :=
      ((hasDerivAt_inv hφ_ne).comp_hasFDerivAt r hφ_r.hasFDerivAt).differentiableAt
    simpa only [normalizedIntensity_def, div_eq_mul_inv] using hI_r.fun_mul hinv
  have heq_t : deriv (fun s ↦ zerothMoment I_g r s * normalizedIntensity I_g r Ω s) t =
      deriv (fun s ↦ I_g r Ω s) t := by
    have hmul : deriv (fun s ↦ zerothMoment I_g r s * normalizedIntensity I_g r Ω s) t =
        deriv (fun s ↦ zerothMoment I_g r s) t * normalizedIntensity I_g r Ω t +
          zerothMoment I_g r t * deriv (fun s ↦ normalizedIntensity I_g r Ω s) t :=
      deriv_fun_mul hφ_t hIbar_t
    have hdiv : deriv (fun s ↦ normalizedIntensity I_g r Ω s) t =
        (deriv (fun s ↦ I_g r Ω s) t * zerothMoment I_g r t -
          I_g r Ω t * deriv (fun s ↦ zerothMoment I_g r s) t) / (zerothMoment I_g r t) ^ 2 :=
      deriv_fun_div hI_t hφ_t hφ_ne
    rw [hmul, hdiv, normalizedIntensity_def]
    field_simp
    ring
  have heq_r : advectiveDeriv (fun x ↦ zerothMoment I_g x t * normalizedIntensity I_g x Ω t) r Ω =
      advectiveDeriv (fun x ↦ I_g x Ω t) r Ω := by
    rw [advectiveDeriv_mul hφ_r hIbar_r Ω]
    have hdiv_r : advectiveDeriv (fun x ↦ normalizedIntensity I_g x Ω t) r Ω =
        (advectiveDeriv (fun x ↦ I_g x Ω t) r Ω * zerothMoment I_g r t -
          I_g r Ω t * advectiveDeriv (fun x ↦ zerothMoment I_g x t) r Ω) /
          (zerothMoment I_g r t) ^ 2 :=
      advectiveDeriv_div hI_r hφ_r hφ_ne Ω
    rw [hdiv_r, normalizedIntensity_def]
    field_simp
    ring
  have heq_val : zerothMoment I_g r t * normalizedIntensity I_g r Ω t = I_g r Ω t :=
    zerothMoment_mul_normalizedIntensity hφ_ne Ω
  rw [← conservativeNBTE_iff_nbte_at hφ_ne hφ_t hIbar_t hφ_r hIbar_r, heq_t, heq_r, heq_val]

/-- Global equivalence: `(g, r, Ω, t) ↦ φ_g r t * Ibar_g r Ω t` solves `SatisfiesMultigroupBTE`
on `D × [0, tEnd]` iff `(Ibar, φ)` solves `SatisfiesConservativeNBTE` on `D × [0, tEnd]`. -/
theorem satisfiesMultigroupBTE_mul_iff_conservativeNBTE {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ) :
    SatisfiesMultigroupBTE c (fun g r Ω t ↦ φ g r t * Ibar g r Ω t) T ϰ B D tEnd ↔
      SatisfiesConservativeNBTE c Ibar φ T ϰ B D tEnd := by
  rfl

/-- Global equivalence: under positive `φ_g` and differentiability on `D × [0, tEnd]`,
`SatisfiesConservativeNBTE` is equivalent to `SatisfiesMultigroupNBTE`. -/
theorem satisfiesConservativeNBTE_iff_multigroupNBTE {G : ℕ} (c : ℝ)
    (Ibar : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (φ : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ)
    (hφ_pos : ∀ g r, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, 0 < φ g r t)
    (hφ_t : ∀ g r, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun s ↦ φ g r s) t)
    (hI_t : ∀ g r Ω, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      DifferentiableAt ℝ (fun s ↦ Ibar g r Ω s) t)
    (hφ_r : ∀ g r, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun x ↦ φ g x t) r)
    (hI_r : ∀ g r Ω, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      DifferentiableAt ℝ (fun x ↦ Ibar g x Ω t) r) :
    SatisfiesConservativeNBTE c Ibar φ T ϰ B D tEnd ↔
      SatisfiesMultigroupNBTE c Ibar φ T ϰ B D tEnd := by
  simp only [satisfiesConservativeNBTE_iff, satisfiesMultigroupNBTE_iff]
  constructor
  · intro h g r hr Ω t ht
    exact (conservativeNBTE_iff_nbte_at (hφ_pos g r hr t ht).ne' (hφ_t g r hr t ht)
      (hI_t g r Ω hr t ht) (hφ_r g r hr t ht) (hI_r g r Ω hr t ht)).mp (h g r hr Ω t ht)
  · intro h g r hr Ω t ht
    exact (conservativeNBTE_iff_nbte_at (hφ_pos g r hr t ht).ne' (hφ_t g r hr t ht)
      (hI_t g r Ω hr t ht) (hφ_r g r hr t ht) (hI_r g r Ω hr t ht)).mpr (h g r hr Ω t ht)

/-- Global equivalence between the multigroup BTE for `I` and the multigroup NBTE for
`fun g ↦ normalizedIntensity (I g)` when `0 < zerothMoment (I g)` and both `I` and
`zerothMoment (I g)` are differentiable on `D × [0, tEnd]`. -/
theorem satisfiesMultigroupBTE_iff_multigroupNBTE_normalizedIntensity {G : ℕ} (c : ℝ)
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ϰ B : Fin G → ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (tEnd : ℝ)
    (hφ_pos : ∀ g r, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, 0 < zerothMoment (I g) r t)
    (hI_t : ∀ g r Ω, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, DifferentiableAt ℝ (fun s ↦ I g r Ω s) t)
    (hφ_t : ∀ g r, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      DifferentiableAt ℝ (fun s ↦ zerothMoment (I g) r s) t)
    (hI_r : ∀ g r Ω, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      DifferentiableAt ℝ (fun x ↦ I g x Ω t) r)
    (hφ_r : ∀ g r, r ∈ D → ∀ t ∈ Set.Icc (0 : ℝ) tEnd,
      DifferentiableAt ℝ (fun x ↦ zerothMoment (I g) x t) r) :
    SatisfiesMultigroupBTE c I T ϰ B D tEnd ↔
      SatisfiesMultigroupNBTE c (fun g ↦ normalizedIntensity (I g))
        (fun g ↦ zerothMoment (I g)) T ϰ B D tEnd := by
  simp only [satisfiesMultigroupBTE_iff, satisfiesMultigroupNBTE_iff]
  constructor
  · intro h g r hr Ω t ht
    exact (bte_iff_nbte_normalizedIntensity_at (hφ_pos g r hr t ht).ne' (hI_t g r Ω hr t ht)
      (hφ_t g r hr t ht) (hI_r g r Ω hr t ht) (hφ_r g r hr t ht)).mp (h g r hr Ω t ht)
  · intro h g r hr Ω t ht
    exact (bte_iff_nbte_normalizedIntensity_at (hφ_pos g r hr t ht).ne' (hI_t g r Ω hr t ht)
      (hφ_t g r hr t ht) (hI_r g r Ω hr t ht) (hφ_r g r hr t ht)).mpr (h g r hr Ω t ht)

/-- Boundary-condition equivalence between BTE inflow BC for `I` and NBTE inflow BC for
`normalizedIntensity I` whenever `zerothMoment (I g) r t ≠ 0` on `∂Γ × [0, tEnd]`. -/
theorem satisfiesBTEInflowBC_iff_nbteInflowBC_normalizedIntensity {G : ℕ}
    (I Iin : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
    (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (tEnd : ℝ)
    (hφ : ∀ g r, r ∈ dGamma → ∀ t ∈ Set.Icc (0 : ℝ) tEnd, zerothMoment (I g) r t ≠ 0) :
    SatisfiesBTEInflowBC I Iin dGamma nGamma tEnd ↔
      SatisfiesNBTEInflowBC (fun g ↦ normalizedIntensity (I g)) Iin
        (fun g ↦ zerothMoment (I g)) dGamma nGamma tEnd := by
  simp only [satisfiesBTEInflowBC_iff, satisfiesNBTEInflowBC_iff, normalizedIntensity_def]
  constructor
  · intro h g r hr Ω hΩ t ht
    rw [h g r hr Ω hΩ t ht]
  · intro h g r hr Ω hΩ t ht
    exact (div_eq_div_iff (hφ g r hr t ht) (hφ g r hr t ht)).mp (h g r hr Ω hΩ t ht)
      |> fun hmul ↦ mul_right_cancel₀ (hφ g r hr t ht) hmul

/-- Initial-condition equivalence between BTE IC for `I` and NBTE IC for `normalizedIntensity I`
whenever `zerothMoment (I g) r 0 ≠ 0` on `D`. -/
theorem satisfiesBTEIC_iff_nbteIC_normalizedIntensity {G : ℕ}
    (I : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (I0 : Fin G → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin 3)))
    (hφ : ∀ g r, r ∈ D → zerothMoment (I g) r 0 ≠ 0) :
    SatisfiesBTEIC I I0 D ↔
      SatisfiesNBTEIC (fun g ↦ normalizedIntensity (I g)) I0 (fun g ↦ zerothMoment (I g)) D := by
  simp only [satisfiesBTEIC_iff, satisfiesNBTEIC_iff, normalizedIntensity_def]
  constructor
  · intro h g r hr Ω
    rw [h g r hr Ω]
  · intro h g r hr Ω
    exact mul_right_cancel₀ (hφ g r hr)
      ((div_eq_div_iff (hφ g r hr) (hφ g r hr)).mp (h g r hr Ω))

end MultigroupTransport

/-! ### 2. Non-degenerate space-time-angle multigroup BTE/MEB/NBTE solution witness -/

section NontrivialWitness

private lemma witness_hasDerivAt_time (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * s)) +
          (if g = 0 then (1 : ℝ) else -1) *
            (Real.exp (-s) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s)))
      (((g : ℝ) + 1) * (-8 * Real.exp (-2 * t)) +
        (if g = 0 then (1 : ℝ) else -1) *
          (-Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t) -
            Real.exp (-t) * Ω.1.ofLp 0 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t))) t := by
  have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    convert hlin.exp using 1
    ring
  have hbg : HasDerivAt (fun s : ℝ ↦ ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * s)))
      (((g : ℝ) + 1) * (-8 * Real.exp (-2 * t))) t := by
    have hinner : HasDerivAt (fun s : ℝ ↦ 12 + 4 * Real.exp (-2 * s))
        (-8 * Real.exp (-2 * t)) t := by
      have h1 := (hasDerivAt_const t (12 : ℝ)).fun_add (hexp2.const_mul (4 : ℝ))
      convert h1 using 1
      ring
    exact hinner.const_mul ((g : ℝ) + 1)
  have hexp1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    convert hexp using 1
    ring
  have harg : HasDerivAt (fun s : ℝ ↦ r.ofLp 0 - Ω.1.ofLp 0 * s) (-Ω.1.ofLp 0) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ Ω.1.ofLp 0 * s) (Ω.1.ofLp 0) t := by
      simpa using (hasDerivAt_id t).const_mul (Ω.1.ofLp 0)
    have hsub := (hasDerivAt_const t (r.ofLp 0)).fun_sub hmul
    convert hsub using 1
    ring
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s))
      (Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t) * (-Ω.1.ofLp 0)) t :=
    (Real.hasDerivAt_sin _).comp t harg
  have hosc := (hexp1.fun_mul hsin).const_mul (if g = 0 then (1 : ℝ) else -1)
  have hsum := hbg.fun_add hosc
  convert hsum using 1
  ring

private lemma witness_hasFDerivAt_space (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * t)) +
          (if g = 0 then (1 : ℝ) else -1) *
            (Real.exp (-t) * Real.sin (x.ofLp 0 - Ω.1.ofLp 0 * t)))
      (((if g = 0 then (1 : ℝ) else -1) *
          Real.exp (-t) * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)) •
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) r := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  have harg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0 - Ω.1.ofLp 0 * t) L r :=
    L.hasFDerivAt.sub_const (Ω.1.ofLp 0 * t)
  have hsin : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (x.ofLp 0 - Ω.1.ofLp 0 * t))
      (Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t) • L) r := by
    have hcomp := (Real.hasDerivAt_sin (r.ofLp 0 - Ω.1.ofLp 0 * t)).comp_hasFDerivAt r harg
    exact hcomp
  have hscaled := (hsin.const_smul (Real.exp (-t))).const_smul (if g = 0 then (1 : ℝ) else -1)
  have hconst := (hasFDerivAt_const (((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * t))) r).fun_add
    hscaled
  convert hconst using 1
  simp [L, smul_smul]

private lemma continuous_witness_sphere (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Continuous (fun Ω : KineticTransport.UnitSphere 3 ↦
      ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * t)) +
        (if g = 0 then (1 : ℝ) else -1) *
          (Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t))) := by
  have h0 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
  exact continuous_const.add (continuous_const.mul (continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.sub (h0.mul continuous_const)))))

private lemma witness_hasDerivAt_zerothMoment (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ zerothMoment (fun x Ω s' ↦
        ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * s')) +
          (if g = 0 then (1 : ℝ) else -1) *
            (Real.exp (-s') * Real.sin (x.ofLp 0 - Ω.1.ofLp 0 * s'))) r s)
      (∫ Ω : KineticTransport.UnitSphere 3,
        (((g : ℝ) + 1) * (-8 * Real.exp (-2 * t)) +
          (if g = 0 then (1 : ℝ) else -1) *
            (-Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t) -
              Real.exp (-t) * Ω.1.ofLp 0 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)))
        ∂(KineticTransport.sphereMeasure 3)) t := by
  let F : ℝ → KineticTransport.UnitSphere 3 → ℝ := fun s Ω ↦
    ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * s)) +
      (if g = 0 then (1 : ℝ) else -1) *
        (Real.exp (-s) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s))
  let F' : ℝ → KineticTransport.UnitSphere 3 → ℝ := fun s Ω ↦
    ((g : ℝ) + 1) * (-8 * Real.exp (-2 * s)) +
      (if g = 0 then (1 : ℝ) else -1) *
        (-Real.exp (-s) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s) -
          Real.exp (-s) * Ω.1.ofLp 0 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * s))
  let R : ℝ := max (|t| + 1) 2
  let bound : KineticTransport.UnitSphere 3 → ℝ := fun _ ↦ 16 * Real.exp (2 * R) + 2 * Real.exp R
  have hcont_F' : ∀ s, Continuous (F' s) := fun s ↦ by
    have h0 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
    refine continuous_const.add (continuous_const.mul ?_)
    exact (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.sub (h0.mul continuous_const)))).sub
      ((continuous_const.mul h0).mul (Real.continuous_cos.comp
        (continuous_const.sub (h0.mul continuous_const))))
  have hmeas_F : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (KineticTransport.sphereMeasure 3) :=
    Eventually.of_forall fun s ↦ (continuous_witness_sphere g r s).aestronglyMeasurable
  have hint_F : Integrable (F t) (KineticTransport.sphereMeasure 3) :=
    (continuous_witness_sphere g r t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound : ∀ᵐ Ω ∂(KineticTransport.sphereMeasure 3), ∀ s ∈ Metric.ball t 1,
      ‖F' s Ω‖ ≤ bound Ω := by
    refine ae_of_all _ fun Ω s hs ↦ ?_
    have hcg_le : ((g : ℝ) + 1) ≤ 2 := by fin_cases g <;> norm_num
    have hcg_nn : 0 ≤ ((g : ℝ) + 1) := by positivity
    have hs_abs : |s| ≤ R := by
      have hst : |s - t| < 1 := Metric.mem_ball.mp hs
      have h1 : |s| ≤ |t| + 1 := by
        calc |s| = |(s - t) + t| := by ring_nf
          _ ≤ |s - t| + |t| := abs_add_le _ _
          _ ≤ 1 + |t| := by linarith
          _ = |t| + 1 := add_comm _ _
      exact h1.trans (le_max_left _ _)
    have hexp1_le : Real.exp (-s) ≤ Real.exp R := Real.exp_le_exp.mpr ((neg_le_abs s).trans hs_abs)
    have hexp2_le : Real.exp (-2 * s) ≤ Real.exp (2 * R) :=
      Real.exp_le_exp.mpr (by linarith [neg_le_abs s])
    have hΩ_le : |Ω.1.ofLp 0| ≤ 1 := by
      have h1 : ‖Ω.1‖ = 1 := mem_sphere_zero_iff_norm.mp Ω.2
      exact (PiLp.norm_apply_le Ω.1 0).trans_eq h1
    have hsin_le : |Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s)| ≤ 1 := Real.abs_sin_le_one _
    have hcos_le : |Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * s)| ≤ 1 := Real.abs_cos_le_one _
    have hsgn : |if g = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    have h1 : |((g : ℝ) + 1) * (-8 * Real.exp (-2 * s))| ≤ 16 * Real.exp (2 * R) := by
      rw [abs_mul, abs_of_nonneg hcg_nn, abs_mul, abs_neg, abs_of_nonneg (by norm_num),
        abs_of_pos (Real.exp_pos (-2 * s))]
      have : ((g : ℝ) + 1) * (8 * Real.exp (-2 * s)) ≤ 2 * (8 * Real.exp (2 * R)) :=
        mul_le_mul hcg_le (by linarith) (by positivity) (by norm_num)
      linarith
    have h2 : |-Real.exp (-s) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s) -
          Real.exp (-s) * Ω.1.ofLp 0 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * s)| ≤ 2 * Real.exp R := by
      have ha : |-Real.exp (-s) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s)| ≤ Real.exp (-s) := by
        rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos (-s))]
        simpa using mul_le_mul_of_nonneg_left hsin_le (Real.exp_pos (-s)).le
      have hb : |Real.exp (-s) * Ω.1.ofLp 0 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * s)| ≤
          Real.exp (-s) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-s))]
        have hp : |Ω.1.ofLp 0| * |Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * s)| ≤ 1 * 1 :=
          mul_le_mul hΩ_le hcos_le (abs_nonneg _) zero_le_one
        nlinarith [Real.exp_pos (-s)]
      have htr := abs_sub_le (-Real.exp (-s) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s)) 0
        (Real.exp (-s) * Ω.1.ofLp 0 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * s))
      simp only [sub_zero, zero_sub, abs_neg] at htr
      linarith
    rw [Real.norm_eq_abs]
    calc |F' s Ω|
        ≤ |((g : ℝ) + 1) * (-8 * Real.exp (-2 * s))| +
            |(if g = 0 then (1 : ℝ) else -1) *
              (-Real.exp (-s) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * s) -
                Real.exp (-s) * Ω.1.ofLp 0 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * s))| :=
          abs_add_le _ _
      _ ≤ 16 * Real.exp (2 * R) + 1 * (2 * Real.exp R) := by
          refine add_le_add h1 ?_
          rw [abs_mul, hsgn, one_mul, one_mul]
          exact h2
      _ ≤ bound Ω := by simp [bound]
  have hderiv : ∀ᵐ Ω ∂(KineticTransport.sphereMeasure 3), ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun s' ↦ F s' Ω) (F' s Ω) s :=
    ae_of_all _ fun Ω s _ ↦ witness_hasDerivAt_time g r Ω s
  have hres :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
      hmeas_F hint_F (hcont_F' t).aestronglyMeasurable hbound (integrable_const _) hderiv).2
  simpa [F, F', zerothMoment_def] using hres

private lemma witness_hasFDerivAt_zerothMoment (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ zerothMoment (fun x' Ω s' ↦
        ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * s')) +
          (if g = 0 then (1 : ℝ) else -1) *
            (Real.exp (-s') * Real.sin (x'.ofLp 0 - Ω.1.ofLp 0 * s'))) x t)
      (∫ Ω : KineticTransport.UnitSphere 3,
        (((if g = 0 then (1 : ℝ) else -1) *
            Real.exp (-t) * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)) •
          (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
        ∂(KineticTransport.sphereMeasure 3)) r := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let F : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ := fun x Ω ↦
    ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * t)) +
      (if g = 0 then (1 : ℝ) else -1) *
        (Real.exp (-t) * Real.sin (x.ofLp 0 - Ω.1.ofLp 0 * t))
  let F' : EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun x Ω ↦
    (((if g = 0 then (1 : ℝ) else -1) *
        Real.exp (-t) * Real.cos (x.ofLp 0 - Ω.1.ofLp 0 * t)) • L)
  let bound : KineticTransport.UnitSphere 3 → ℝ := fun _ ↦ Real.exp (-t)
  have hmeas_F : ∀ᶠ x in 𝓝 r, AEStronglyMeasurable (F x) (KineticTransport.sphereMeasure 3) :=
    Eventually.of_forall fun x ↦ (continuous_witness_sphere g x t).aestronglyMeasurable
  have hint_F : Integrable (F r) (KineticTransport.sphereMeasure 3) :=
    (continuous_witness_sphere g r t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcont_F' : Continuous (F' r) := by
    have h0 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.sub (h0.mul continuous_const)))).smul continuous_const
  have hbound : ∀ᵐ Ω ∂(KineticTransport.sphereMeasure 3), ∀ x ∈ Metric.ball r 1,
      ‖F' x Ω‖ ≤ bound Ω := by
    refine ae_of_all _ fun Ω x _ ↦ ?_
    have hsgn : |if g = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    have hproj : ‖L‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact PiLp.norm_apply_le v 0
    dsimp only [F']
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hsgn, one_mul,
      abs_of_pos (Real.exp_pos (-t))]
    have hcos := Real.abs_cos_le_one (x.ofLp 0 - Ω.1.ofLp 0 * t)
    calc Real.exp (-t) * |Real.cos (x.ofLp 0 - Ω.1.ofLp 0 * t)| * ‖L‖
        ≤ Real.exp (-t) * 1 * 1 := by
          gcongr
      _ = bound Ω := by simp [bound]
  have hderiv : ∀ᵐ Ω ∂(KineticTransport.sphereMeasure 3), ∀ x ∈ Metric.ball r 1,
      HasFDerivAt (fun x' ↦ F x' Ω) (F' x Ω) x :=
    ae_of_all _ fun Ω x _ ↦ witness_hasFDerivAt_space g x Ω t
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds r zero_lt_one)
    hmeas_F hint_F hcont_F'.aestronglyMeasurable hbound (integrable_const _) hderiv
  simpa [F, F', zerothMoment_def] using hres

private lemma integral_sphere_sin_neg_coord_eq_zero :
    ∫ Ω : KineticTransport.UnitSphere 3, Real.sin (-Ω.1.ofLp 0)
      ∂(KineticTransport.sphereMeasure 3) = 0 := by
  let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
  have hmp : MeasurePreserving negE.unitSphereEquiv
      (KineticTransport.sphereMeasure 3) (KineticTransport.sphereMeasure 3) :=
    KineticTransport.measurePreserving_unitSphereEquiv negE
  let me : KineticTransport.UnitSphere 3 ≃ᵐ KineticTransport.UnitSphere 3 :=
    negE.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcoe : (me : KineticTransport.UnitSphere 3 → KineticTransport.UnitSphere 3) =
      negE.unitSphereEquiv := funext fun _ ↦ Subtype.ext (by simp [me])
  have hch := (hcoe ▸ hmp : MeasurePreserving me
    (KineticTransport.sphereMeasure 3) (KineticTransport.sphereMeasure 3)).integral_comp'
    (fun Ω : KineticTransport.UnitSphere 3 ↦ Real.sin (-Ω.1.ofLp 0))
  have hneg : ∀ Ω : KineticTransport.UnitSphere 3,
      Real.sin (-(me Ω).1.ofLp 0) = -Real.sin (-Ω.1.ofLp 0) := fun Ω ↦ by
    have hval : (me Ω).1.ofLp 0 = -Ω.1.ofLp 0 := by
      simp [me, negE]
    rw [hval, Real.sin_neg, Real.sin_neg, neg_neg]
  simp_rw [hneg, integral_neg] at hch
  linarith

/-- Concrete non-constant positive space-time-angle multigroup witness (`G = 2`):
an explicit speed of light `c = 1`, linear material energy `ε(T) = 48π T`, unit opacities `ϰ_g = 1`,
Planckians `B_g(T) = 4 (g + 1) T`, temperature `T(r, t) = 3 - exp(-2t)`, and non-constant
anisotropic intensities
`I_g(r, Ω, t) = (g + 1) * (12 + 4 exp(-2t)) + s_g * exp(-t) * sin(r₀ - Ω₀ t)`
(with `s_0 = 1`, `s_1 = -1`) satisfying `SatisfiesMultigroupBTE`, `SatisfiesMEB`,
`SatisfiesMultigroupNBTE`, strictly positive `zerothMoment`, and unit angular normalization
`∫_{S²} Ī_g dΩ = 1` simultaneously on `D = Set.univ` and `[0, 1]`. -/
theorem exists_nontrivial_multigroupBTE_nbte_solution :
    ∃ (I : Fin 2 → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
      (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (ϰ B : Fin 2 → ℝ → ℝ)
      (ε : ℝ → ℝ),
      SatisfiesMultigroupBTE 1 I T ϰ B Set.univ 1 ∧
      SatisfiesMEB I T ε ϰ B Set.univ 1 ∧
      SatisfiesMultigroupNBTE 1 (fun g ↦ normalizedIntensity (I g))
        (fun g ↦ zerothMoment (I g)) T ϰ B Set.univ 1 ∧
      (∀ g r Ω t, t ∈ Set.Icc (0 : ℝ) 1 → 0 < I g r Ω t) ∧
      (∀ g r t, t ∈ Set.Icc (0 : ℝ) 1 → 0 < zerothMoment (I g) r t) ∧
      (∀ g r t, t ∈ Set.Icc (0 : ℝ) 1 →
        ∫ Ω, normalizedIntensity (I g) r Ω t ∂(KineticTransport.sphereMeasure 3) = 1) ∧
      (∃ r₁ r₂ Ω₁ Ω₂ t₁ t₂,
        I 0 r₁ Ω₁ t₁ ≠ I 0 r₂ Ω₂ t₂ ∧ T r₁ t₁ ≠ T r₂ t₂ ∧
        normalizedIntensity (I 0) r₁ Ω₁ t₁ ≠ normalizedIntensity (I 0) r₂ Ω₂ t₂) := by
  let I : Fin 2 → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ :=
    fun g r Ω t ↦ ((g : ℝ) + 1) * (12 + 4 * Real.exp (-2 * t)) +
      (if g = 0 then (1 : ℝ) else -1) *
        (Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t))
  let T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ t ↦ 3 - Real.exp (-2 * t)
  let ϰ : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  let B : Fin 2 → ℝ → ℝ := fun g θ ↦ 4 * ((g : ℝ) + 1) * θ
  let ε : ℝ → ℝ := fun θ ↦ (48 * Real.pi : ℝ) * θ
  have hI_pos : ∀ g r Ω t, t ∈ Set.Icc (0 : ℝ) 1 → 0 < I g r Ω t := by
    intro g r Ω t ht
    have hcg : (1 : ℝ) ≤ (g : ℝ) + 1 := by fin_cases g <;> norm_num
    have hexp2 : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hsin : |Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t)| ≤ 1 := Real.abs_sin_le_one _
    have hsgn : |(if g = 0 then (1 : ℝ) else -1) *
        (Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t))| ≤ 1 := by
      have hs : |if g = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [abs_mul, hs, one_mul, abs_mul, abs_of_pos (Real.exp_pos (-t))]
      calc Real.exp (-t) * |Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t)|
          ≤ 1 * 1 := mul_le_mul hexp1 hsin (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hlow := (abs_le.mp hsgn).1
    dsimp [I]
    nlinarith
  have hI_int : ∀ g r t, Integrable (fun Ω ↦ I g r Ω t) (KineticTransport.sphereMeasure 3) :=
    fun g r t ↦ (continuous_witness_sphere g r t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hφ_pos : ∀ g r t, t ∈ Set.Icc (0 : ℝ) 1 → 0 < zerothMoment (I g) r t := by
    intro g r t ht
    rw [zerothMoment_def]
    let Ω₀ : KineticTransport.UnitSphere 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
    exact (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun Ω ↦ (hI_pos g r Ω t ht).le) (hI_int g r t)).mpr
      ((continuous_witness_sphere g r t).isOpen_support.measure_pos
        (KineticTransport.sphereMeasure 3) ⟨Ω₀, (hI_pos g r Ω₀ t ht).ne'⟩)
  have hBTE : SatisfiesMultigroupBTE 1 I T ϰ B Set.univ 1 := by
    rw [satisfiesMultigroupBTE_iff]
    intro g r _ Ω t _
    have hdt : deriv (fun s ↦ I g r Ω s) t =
        ((g : ℝ) + 1) * (-8 * Real.exp (-2 * t)) +
          (if g = 0 then (1 : ℝ) else -1) *
            (-Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t) -
              Real.exp (-t) * Ω.1.ofLp 0 * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)) :=
      (witness_hasDerivAt_time g r Ω t).deriv
    have hdr : advectiveDeriv (fun x ↦ I g x Ω t) r Ω =
        ((if g = 0 then (1 : ℝ) else -1) *
          Real.exp (-t) * Real.cos (r.ofLp 0 - Ω.1.ofLp 0 * t)) * Ω.1.ofLp 0 := by
      rw [advectiveDeriv_def, (witness_hasFDerivAt_space g r Ω t).fderiv,
        smul_apply, smul_eq_mul]
      rfl
    rw [hdt, hdr]
    dsimp [I, T, ϰ, B]
    ring
  have hMEB : SatisfiesMEB I T ε ϰ B Set.univ 1 := by
    rw [satisfiesMEB_iff]
    intro r _ t _
    have hε : deriv (fun s ↦ ε (T r s)) t = 96 * Real.pi * Real.exp (-2 * t) := by
      have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        convert hlin.exp using 1
        ring
      have hfull : HasDerivAt (fun s : ℝ ↦ (48 * Real.pi : ℝ) * (3 - Real.exp (-2 * s)))
          (96 * Real.pi * Real.exp (-2 * t)) t := by
        convert ((hasDerivAt_const t (3 : ℝ)).fun_sub hexp2).const_mul (48 * Real.pi) using 1
        ring
      exact hfull.deriv
    have hint_sin : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦
        Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t))
        (KineticTransport.sphereMeasure 3) := by
      have h0 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
      have hcont : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦
          Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t) :=
        continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.sub (h0.mul continuous_const)))
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg0 : ∫ Ω : KineticTransport.UnitSphere 3,
        ϰ 0 (T r t) * (I 0 r Ω t - B 0 (T r t)) ∂(KineticTransport.sphereMeasure 3) =
        32 * Real.pi * Real.exp (-2 * t) +
          ∫ Ω : KineticTransport.UnitSphere 3,
            Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t)
            ∂(KineticTransport.sphereMeasure 3) := by
      have hfun : (fun Ω : KineticTransport.UnitSphere 3 ↦
          ϰ 0 (T r t) * (I 0 r Ω t - B 0 (T r t))) =
          fun Ω ↦ 8 * Real.exp (-2 * t) +
            Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t) := by
        ext Ω; dsimp [I, T, ϰ, B]; ring
      rw [hfun, integral_add (integrable_const _) hint_sin, integral_const, smul_eq_mul,
        sphereMeasure_univ_real]
      ring
    have hg1 : ∫ Ω : KineticTransport.UnitSphere 3,
        ϰ 1 (T r t) * (I 1 r Ω t - B 1 (T r t)) ∂(KineticTransport.sphereMeasure 3) =
        64 * Real.pi * Real.exp (-2 * t) -
          ∫ Ω : KineticTransport.UnitSphere 3,
            Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t)
            ∂(KineticTransport.sphereMeasure 3) := by
      have hfun : (fun Ω : KineticTransport.UnitSphere 3 ↦
          ϰ 1 (T r t) * (I 1 r Ω t - B 1 (T r t))) =
          fun Ω ↦ 16 * Real.exp (-2 * t) -
            Real.exp (-t) * Real.sin (r.ofLp 0 - Ω.1.ofLp 0 * t) := by
        ext Ω; dsimp [I, T, ϰ, B]; norm_num; ring
      rw [hfun, integral_sub (integrable_const _) hint_sin, integral_const, smul_eq_mul,
        sphereMeasure_univ_real]
      ring
    rw [hε, Fin.sum_univ_two, hg0, hg1]
    ring
  have hNBTE : SatisfiesMultigroupNBTE 1 (fun g ↦ normalizedIntensity (I g))
      (fun g ↦ zerothMoment (I g)) T ϰ B Set.univ 1 := by
    refine (satisfiesMultigroupBTE_iff_multigroupNBTE_normalizedIntensity 1 I T ϰ B Set.univ 1
      (fun g r _ t ht ↦ hφ_pos g r t ht) ?_ ?_ ?_ ?_).mp hBTE
    · intro g r Ω _ t _
      exact (witness_hasDerivAt_time g r Ω t).differentiableAt
    · intro g r _ t _
      exact (witness_hasDerivAt_zerothMoment g r t).differentiableAt
    · intro g r Ω _ t _
      exact (witness_hasFDerivAt_space g r Ω t).differentiableAt
    · intro g r _ t _
      exact (witness_hasFDerivAt_zerothMoment g r t).differentiableAt
  have hunit : ∀ g r t, t ∈ Set.Icc (0 : ℝ) 1 →
      ∫ Ω, normalizedIntensity (I g) r Ω t ∂(KineticTransport.sphereMeasure 3) = 1 :=
    fun g r t ht ↦ integral_normalizedIntensity_eq_one (hφ_pos g r t ht).ne'
  refine ⟨I, T, ϰ, B, ε, hBTE, hMEB, hNBTE, hI_pos, hφ_pos, hunit, ?_⟩
  let r₀ : EuclideanSpace ℝ (Fin 3) := 0
  let Ω₀ : KineticTransport.UnitSphere 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hI0_0 : I 0 r₀ Ω₀ 0 = 16 := by
    dsimp [I, r₀]; norm_num
  have hI0_1 : I 0 r₀ Ω₀ 1 = 12 + 4 * Real.exp (-2) - Real.exp (-1) * Real.sin 1 := by
    dsimp [I, r₀, Ω₀]; norm_num [Real.sin_neg]; ring
  refine ⟨r₀, r₀, Ω₀, Ω₀, 0, 1, ?_, ?_, ?_⟩
  · have hexp2_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp1_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    rw [hI0_0, hI0_1]
    linarith [mul_pos hexp1_pos hsin1_pos]
  · have h0 : T r₀ 0 = 2 := by simp [T]; norm_num
    have h1 : T r₀ 1 = 3 - Real.exp (-2) := by simp [T]
    have hexp2_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [h0, h1]
    linarith
  · have hφ0 : zerothMoment (I 0) r₀ 0 = 64 * Real.pi := by
      have hfun : (fun Ω : KineticTransport.UnitSphere 3 ↦ I 0 r₀ Ω 0) = fun _ ↦ 16 := by
        ext Ω; dsimp [I, r₀]; norm_num
      rw [zerothMoment_def, hfun, integral_const, smul_eq_mul, sphereMeasure_univ_real]
      ring
    have hφ1 : zerothMoment (I 0) r₀ 1 = 4 * Real.pi * (12 + 4 * Real.exp (-2)) := by
      have hfun : (fun Ω : KineticTransport.UnitSphere 3 ↦ I 0 r₀ Ω 1) =
          fun Ω ↦ (12 + 4 * Real.exp (-2)) + Real.exp (-1) * Real.sin (-Ω.1.ofLp 0) := by
        ext Ω; dsimp [I, r₀]; norm_num
      have hcont_sin : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦
          Real.exp (-1) * Real.sin (-Ω.1.ofLp 0) :=
        continuous_const.mul (Real.continuous_sin.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val).neg)
      rw [zerothMoment_def, hfun, integral_add (integrable_const _)
        (hcont_sin.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        integral_const, smul_eq_mul, sphereMeasure_univ_real, integral_const_mul,
        integral_sphere_sin_neg_coord_eq_zero, mul_zero, add_zero]
    have hnorm0 : normalizedIntensity (I 0) r₀ Ω₀ 0 = (4 * Real.pi)⁻¹ := by
      rw [normalizedIntensity_def, hφ0, hI0_0]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      norm_num
    have hnorm1 : normalizedIntensity (I 0) r₀ Ω₀ 1 < (4 * Real.pi)⁻¹ := by
      rw [normalizedIntensity_def, hφ1, hI0_1]
      have hden_pos : 0 < 4 * Real.pi * (12 + 4 * Real.exp (-2)) := by positivity
      have hnum_lt : (12 + 4 * Real.exp (-2)) - Real.exp (-1) * Real.sin 1 <
          12 + 4 * Real.exp (-2) := by
        linarith [mul_pos (Real.exp_pos (-1 : ℝ)) hsin1_pos]
      have h12_pos : 0 < 12 + 4 * Real.exp (-2 : ℝ) := by positivity
      calc ((12 + 4 * Real.exp (-2)) - Real.exp (-1) * Real.sin 1) /
            (4 * Real.pi * (12 + 4 * Real.exp (-2)))
          < (12 + 4 * Real.exp (-2)) / (4 * Real.pi * (12 + 4 * Real.exp (-2))) :=
            div_lt_div_of_pos_right hnum_lt hden_pos
        _ = (4 * Real.pi)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (12 + 4 * Real.exp (-2 : ℝ)),
              mul_assoc, mul_inv_cancel₀ h12_pos.ne', mul_one]
    rw [hnorm0]
    exact hnorm1.ne'

end NontrivialWitness

attribute [nolint defsWithUnderscore] SatisfiesMultigroupBTE SatisfiesBTEInflowBC SatisfiesBTEIC
  SatisfiesMEB SatisfiesMEBIC zerothMoment normalizedIntensity modifiedOpacity scaledPlanckGroup
  nbteTransportOp nbteSource SatisfiesMultigroupNBTE SatisfiesConservativeNBTE SatisfiesNBTEInflowBC
  SatisfiesNBTEIC

end Papers.arxiv_2308_15375
