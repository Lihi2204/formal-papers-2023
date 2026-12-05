module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manabendra Sharma, Gustavo S. Vicente,
   Leila L. Graef, Rudnei O. Ramos, Anzhong Wang, "Quantum geometric formulation of Brans-Dicke
   theory for Bianchi I spacetime", arXiv:2309.01080 (v1), https://arxiv.org/abs/2309.01080v1,
   DOI: https://doi.org/10.1103/PhysRevD.111.043501. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2309_01080.BianchiISpacetime
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Loop Quantum Bianchi I Brans-Dicke Dynamics in the `\bar{\mu}_B` Scheme

Formalization of Section 4.2 of Sharma, Vicente, Graef, Ramos, and Wang (`arXiv:2309.01080v1`):
`\bar{\mu}_B` polymerization (`muBarB`, `polyTermB`, `effectiveHamiltonianB`, `Δ → 0⁺` classical
limit), exact partial derivatives and all five quantum Hamilton EOMs under
`bianchiIMatterSymplecticForm` with integral-curve conservation, `effectiveEnergyDensityB ≤ ρ_c`
and positive volume lower bound (`Eqs. 4.18–4.22`), modified Friedmann equations (`Eqs. 4.23–4.25`)
with quadrant guard, signed generalization, Section V counterexample, and isotropic BD / LQC limits.

## Formalization Notes

* `BDT_v4.tex` Eq. (`\ref{Friedmann_attemptv2}`) replaces `\sin θ_I, \cos θ_I` by positive square
  roots, which requires `0 ≤ sin θ_I`, `0 ≤ cos θ_I`, `0 < γ`. Outside that quadrant (e.g.
  Section V's `c₁ = -0.13, c₂ = -0.12`), the unsigned formula strictly disagrees with
  Eq. (`\ref{Friedmann_attempt}`), proved in `modifiedFriedmannB_unsigned_counterexample`.
-/

public section

namespace Papers.arxiv_2309_01080

open Filter TauCeti
open scoped Topology

/-! ### 1. Polymerization in the `\bar{\mu}_B` Scheme and Classical Limit -/

/-- The `\bar{\mu}_B` polymerization parameters (`Eq. 4.18`, `\ref{alternative}`):
`\bar{\mu}_I = \sqrt{\Delta p_I / (p_J p_K)}` for cyclic nonrepeated indices `I, J, K`. -/
noncomputable def muBarB (Δ p0 p1 p2 : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (Δ * p0 / (p1 * p2)), Real.sqrt (Δ * p1 / (p0 * p2)),
    Real.sqrt (Δ * p2 / (p0 * p1))]

theorem muBarB_def (Δ p0 p1 p2 : ℝ) : muBarB Δ p0 p1 p2 =
    ![Real.sqrt (Δ * p0 / (p1 * p2)), Real.sqrt (Δ * p1 / (p0 * p2)),
      Real.sqrt (Δ * p2 / (p0 * p1))] := by rfl

@[simp] theorem muBarB_zero (Δ p0 p1 p2 : ℝ) :
    muBarB Δ p0 p1 p2 0 = Real.sqrt (Δ * p0 / (p1 * p2)) := by rfl

@[simp] theorem muBarB_one (Δ p0 p1 p2 : ℝ) :
    muBarB Δ p0 p1 p2 1 = Real.sqrt (Δ * p1 / (p0 * p2)) := by rfl

@[simp] theorem muBarB_two (Δ p0 p1 p2 : ℝ) :
    muBarB Δ p0 p1 p2 2 = Real.sqrt (Δ * p2 / (p0 * p1)) := by rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Positivity of `\bar{\mu}_I` for `Δ > 0` and positive triad areas `p_m > 0`. -/
theorem muBarB_pos {Δ : ℝ} {p : Fin 3 → ℝ} (hΔ : 0 < Δ) (hp : ∀ m, 0 < p m) (i : Fin 3) :
    0 < muBarB Δ (p 0) (p 1) (p 2) i := by
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [muBarB_zero, muBarB_one, muBarB_two] <;> positivity

/-- Simplification `p_I / \bar{\mu}_I = \sqrt{p_0 p_1 p_2 / \Delta}` for `Δ > 0`, `p_m > 0`. -/
theorem div_muBarB_eq_sqrt {Δ : ℝ} {p : Fin 3 → ℝ} (hΔ : 0 < Δ) (hp : ∀ m, 0 < p m)
    (i : Fin 3) : p i / muBarB Δ (p 0) (p 1) (p 2) i = Real.sqrt (p 0 * p 1 * p 2 / Δ) := by
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  have hP := div_pos (mul_pos (mul_pos hp0 hp1) hp2) hΔ
  refine (sq_eq_sq₀ (div_pos (hp i) (muBarB_pos hΔ hp i)).le (Real.sqrt_pos.mpr hP).le).mp ?_
  rw [div_pow, Real.sq_sqrt hP.le]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    (simp only [muBarB_zero, muBarB_one, muBarB_two]; rw [Real.sq_sqrt (by positivity)];
     field_simp [hΔ.ne', hp0.ne', hp1.ne', hp2.ne'])

/-- Exact product identity `\bar{\mu}_I \bar{\mu}_J p_K = \Delta` for distinct `I, J, K`. -/
theorem muBarB_mul_muBarB_mul_eq {Δ : ℝ} {p : Fin 3 → ℝ} (hΔ : 0 ≤ Δ) (hp : ∀ m, 0 < p m)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    muBarB Δ (p 0) (p 1) (p 2) i * muBarB Δ (p 0) (p 1) (p 2) j * p k = Δ := by
  have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    (try exact absurd rfl hij) <;> (try exact absurd rfl hik) <;> (try exact absurd rfl hjk) <;>
    (simp only [muBarB_zero, muBarB_one, muBarB_two]
     refine (sq_eq_sq₀ (by positivity) hΔ).mp ?_
     rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
     field_simp [hp0.ne', hp1.ne', hp2.ne'])

/-- Polymerized connection variable `p_I \sin(\bar{\mu}_I \tilde{c}_I) / \bar{\mu}_I`
(`Eqs. 4.3, 4.18`). -/
noncomputable def polyTermB (Δ : ℝ) (c p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  p i * (Real.sin (muBarB Δ (p 0) (p 1) (p 2) i * c i) / muBarB Δ (p 0) (p 1) (p 2) i)

theorem polyTermB_def (Δ : ℝ) (c p : Fin 3 → ℝ) (i : Fin 3) : polyTermB Δ c p i =
    p i * (Real.sin (muBarB Δ (p 0) (p 1) (p 2) i * c i) / muBarB Δ (p 0) (p 1) (p 2) i) := by
  rfl

/-- Factorization `polyTermB = \sqrt{p_0 p_1 p_2 / \Delta} \sin(\bar{\mu}_I \tilde{c}_I)`. -/
theorem polyTermB_eq_sqrt_mul_sin {Δ : ℝ} {c p : Fin 3 → ℝ} (hΔ : 0 < Δ) (hp : ∀ m, 0 < p m)
    (i : Fin 3) : polyTermB Δ c p i =
    Real.sqrt (p 0 * p 1 * p 2 / Δ) * Real.sin (muBarB Δ (p 0) (p 1) (p 2) i * c i) := by
  rw [polyTermB_def, ← div_muBarB_eq_sqrt hΔ hp i]; ring

/-- Magnitude bound `|polyTermB Δ c p i| ≤ \sqrt{p_0 p_1 p_2 / \Delta}`. -/
theorem abs_polyTermB_le {Δ : ℝ} {c p : Fin 3 → ℝ} (hΔ : 0 < Δ) (hp : ∀ m, 0 < p m)
    (i : Fin 3) : |polyTermB Δ c p i| ≤ Real.sqrt (p 0 * p 1 * p 2 / Δ) := by
  rw [polyTermB_eq_sqrt_mul_sin hΔ hp i, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-- Effective loop quantum Bianchi I Brans-Dicke Hamiltonian constraint in the `\bar{\mu}_B`
scheme (`Eq. 4.3` with `Eq. 4.18`, `\ref{Ceff_final}`) with massless scalar `(Φ, P_Φ)`. -/
noncomputable def effectiveHamiltonianB (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace) : ℝ :=
  let G := fun i ↦ polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) i;
  -(1 / (γ ^ 2 * coordPhi z.1)) * (G 0 * G 1 + G 1 * G 2 + G 0 * G 2) +
    (1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1)) *
      (G 0 + G 1 + G 2 + γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 + coordPiMatterPhi z ^ 2 / 2

theorem effectiveHamiltonianB_def (ωBD γ Δ : ℝ) (z : BianchiIMatterPhaseSpace) :
    effectiveHamiltonianB ωBD γ Δ z =
      -(1 / (γ ^ 2 * coordPhi z.1)) *
          (polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 0 *
              polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 1 +
            polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 1 *
              polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 2 +
            polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 0 *
              polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 2) +
        (1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1)) *
          (polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 0 +
            polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 1 +
            polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 2 +
            γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 + coordPiMatterPhi z ^ 2 / 2 := by rfl

/-- As `Δ → 0⁺`, `\bar{\mu}_I → 0` within `ℝ \ {0}` for positive triad areas `p_m > 0`. -/
theorem tendsto_muBarB_nhdsGT {p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m) (i : Fin 3) :
    Tendsto (fun Δ ↦ muBarB Δ (p 0) (p 1) (p 2) i) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : ∀ a b c : ℝ, Tendsto (fun Δ ↦ Real.sqrt (Δ * a / (b * c))) (𝓝[>] 0) (𝓝 0) :=
      fun a b c ↦ by simpa using ((by fun_prop : Continuous fun Δ : ℝ ↦
        Real.sqrt (Δ * a / (b * c))).tendsto 0).mono_left nhdsWithin_le_nhds
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simpa only [muBarB_zero, muBarB_one, muBarB_two] using hc _ _ _
  · filter_upwards [self_mem_nhdsWithin] with Δ hΔ; exact (muBarB_pos hΔ hp i).ne'

/-- Classical limit `Δ → 0⁺` of `polyTermB Δ c p i`, recovering `c_i p_i`. -/
theorem tendsto_polyTermB_nhdsGT {p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m) (c : Fin 3 → ℝ)
    (i : Fin 3) : Tendsto (fun Δ ↦ polyTermB Δ c p i) (𝓝[>] 0) (𝓝 (c i * p i)) := by
  by_cases hc : c i = 0
  · simp only [polyTermB_def, hc, mul_zero, Real.sin_zero, zero_div, zero_mul]
    exact tendsto_const_nhds
  · have hArg : Tendsto (fun Δ ↦ muBarB Δ (p 0) (p 1) (p 2) i * c i) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((tendsto_muBarB_nhdsGT hp i).mono_right nhdsWithin_le_nhds).mul_const _)
        (by filter_upwards [self_mem_nhdsWithin] with Δ hΔ
            exact mul_ne_zero (muBarB_pos hΔ hp i).ne' hc)
    have hLim : Tendsto (fun Δ ↦ (p i * c i) *
        (Real.sin (muBarB Δ (p 0) (p 1) (p 2) i * c i) /
          (muBarB Δ (p 0) (p 1) (p 2) i * c i))) (𝓝[>] 0) (𝓝 (c i * p i)) := by
      simpa [mul_comm] using (Real.tendsto_sin_div_nhdsNE_zero.comp hArg).const_mul (p i * c i)
    refine hLim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    have hμ := (muBarB_pos hΔ hp i).ne'; rw [polyTermB_def]; field_simp [hμ, hc]

/-- Classical limit `Δ → 0⁺` of `effectiveHamiltonianB`. -/
theorem tendsto_effectiveHamiltonianB_nhdsGT (ωBD γ : ℝ) {z : BianchiIMatterPhaseSpace}
    (hp : ∀ m, 0 < coordArea m z.1) :
    let c := fun i ↦ coordConn i z.1; let p := fun i ↦ coordArea i z.1;
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1; let PΦ := coordPiMatterPhi z;
    Tendsto (fun Δ ↦ effectiveHamiltonianB ωBD γ Δ z) (𝓝[>] 0)
      (𝓝 (-(1 / (γ ^ 2 * φ)) * ((c 0 * p 0) * (c 1 * p 1) + (c 1 * p 1) * (c 2 * p 2) +
            (c 0 * p 0) * (c 2 * p 2)) + (1 / ((3 + 2 * ωBD) * γ ^ 2 * φ)) *
          (c 0 * p 0 + c 1 * p 1 + c 2 * p 2 + γ * πφ * φ) ^ 2 + PΦ ^ 2 / 2)) := by
  intro c p φ πφ PΦ
  have h0 := tendsto_polyTermB_nhdsGT hp c 0; have h1 := tendsto_polyTermB_nhdsGT hp c 1
  have h2 := tendsto_polyTermB_nhdsGT hp c 2; simp only [effectiveHamiltonianB_def]
  exact (((((h0.mul h1).add (h1.mul h2)).add (h0.mul h2)).const_mul _).add
    (((((h0.add h1).add h2).add_const _).pow 2).const_mul _)).add_const _

/-- Equality of the `Δ → 0⁺` limit of `effectiveHamiltonianB` with `bianchiISmearedHamiltonian`
at lapse `N = √(p₀ p₁ p₂)` plus `P_Φ² / 2`. -/
theorem tendsto_effectiveHamiltonianB_eq_bianchiISmeared {ωBD γ : ℝ} (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    let c := fun i ↦ coordConn i z.1; let p := fun i ↦ coordArea i z.1;
    Tendsto (fun Δ ↦ effectiveHamiltonianB ωBD γ Δ z) (𝓝[>] 0)
      (𝓝 (bianchiISmearedHamiltonian ωBD γ (Real.sqrt (p 0 * p 1 * p 2))
          (coordPhi z.1) (coordPiPhi z.1) c p + coordPiMatterPhi z ^ 2 / 2)) := by
  intro c p; have hT := tendsto_effectiveHamiltonianB_nhdsGT ωBD γ hp; dsimp only at hT
  have hsqrt : Real.sqrt (p 0 * p 1 * p 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))).ne'
  have hEq : -(1 / (γ ^ 2 * coordPhi z.1)) * ((c 0 * p 0) * (c 1 * p 1) +
        (c 1 * p 1) * (c 2 * p 2) + (c 0 * p 0) * (c 2 * p 2)) +
      (1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1)) *
        (c 0 * p 0 + c 1 * p 1 + c 2 * p 2 + γ * coordPiPhi z.1 * coordPhi z.1) ^ 2 +
      coordPiMatterPhi z ^ 2 / 2 = bianchiISmearedHamiltonian ωBD γ (Real.sqrt (p 0 * p 1 * p 2))
        (coordPhi z.1) (coordPiPhi z.1) c p + coordPiMatterPhi z ^ 2 / 2 := by
    rw [bianchiISmearedHamiltonian_def]; field_simp [hγ, hβ, hφ, hsqrt]; ring
  rwa [← hEq]

/-! ### 2. Derivatives of `polyTermB`, Quantum Hamilton EOMs, and Integral Curves -/

private def otherIdx (i : Fin 3) : Fin 3 × Fin 3 :=
  match i with | 0 => (1, 2) | 1 => (0, 2) | 2 => (0, 1)

private lemma muBarB_eq_sqrt_otherIdx (Δ : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    muBarB Δ (p 0) (p 1) (p 2) i =
      Real.sqrt (Δ * p i / (p (otherIdx i).1 * p (otherIdx i).2)) := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rfl

private noncomputable def polyTermBGrad (Δ : ℝ) (c p : Fin 3 → ℝ) (i : Fin 3) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let μ := muBarB Δ (p 0) (p 1) (p 2) i
  (p i * Real.cos (μ * c i)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
    ∑ m : Fin 3, ((if m = i then (1 / 2 : ℝ) * (Real.sin (μ * c i) / μ + c i * Real.cos (μ * c i))
        else (p i / (2 * p m)) * (Real.sin (μ * c i) / μ - c i * Real.cos (μ * c i))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) m).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))

private lemma polyTermBGrad_apply (Δ : ℝ) (c p : Fin 3 → ℝ) (i : Fin 3)
    (v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : polyTermBGrad Δ c p i v =
      let μ := muBarB Δ (p 0) (p 1) (p 2) i
      p i * Real.cos (μ * c i) * v.1 i + ∑ m : Fin 3,
        (if m = i then (1 / 2 : ℝ) * (Real.sin (μ * c i) / μ + c i * Real.cos (μ * c i))
         else (p i / (2 * p m)) * (Real.sin (μ * c i) / μ - c i * Real.cos (μ * c i))) *
        v.2 m := by
  simp only [polyTermBGrad, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]

private lemma hasFDerivAt_polyTermB {Δ : ℝ} (hΔ : 0 < Δ) {c p : Fin 3 → ℝ}
    (hp : ∀ m, 0 < p m) (i : Fin 3) :
    HasFDerivAt (fun cp : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ polyTermB Δ cp.1 cp.2 i)
      (polyTermBGrad Δ c p i) (c, p) := by
  let j := (otherIdx i).1; let k := (otherIdx i).2
  let πc := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)
  let πp := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)
  let pr (m : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) m).comp πp
  let cr := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp πc
  have hnum := ((pr i).hasFDerivAt (x := (c, p))).const_mul Δ
  have hden : HasFDerivAt (fun cp : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ cp.2 j * cp.2 k)
      (p k • pr j + p j • pr k) (c, p) :=
    (((pr j).hasFDerivAt (x := (c, p))).mul ((pr k).hasFDerivAt (x := (c, p)))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [pr, πp]; ring)
  have hq := hnum.mul ((hasFDerivAt_inv (mul_ne_zero (hp j).ne' (hp k).ne')).comp (c, p) hden)
  have hqPos : Δ * p i * (p j * p k)⁻¹ ≠ 0 := by
    rw [← div_eq_mul_inv]; exact (div_pos (mul_pos hΔ (hp i)) (mul_pos (hp j) (hp k))).ne'
  have hμ₀ := (Real.hasDerivAt_sqrt hqPos).comp_hasFDerivAt (c, p) hq
  have hμ := hμ₀.congr_of_eventuallyEq (Filter.Eventually.of_forall fun cp ↦
    show muBarB Δ (cp.2 0) (cp.2 1) (cp.2 2) i = _ by
      rw [muBarB_eq_sqrt_otherIdx]
      simp only [Function.comp_apply, Pi.mul_apply, pr, πp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd', div_eq_mul_inv]
      rfl)
  have hμPos := muBarB_pos hΔ hp i
  have hSin := (Real.hasDerivAt_sin _).comp_hasFDerivAt (c, p)
    (hμ.mul (cr.hasFDerivAt (x := (c, p))))
  have hPoly₀ := ((pr i).hasFDerivAt (x := (c, p))).mul
    (hSin.mul ((hasFDerivAt_inv hμPos.ne').comp (c, p) hμ))
  have hPoly := hPoly₀.congr_of_eventuallyEq (Filter.Eventually.of_forall fun cp ↦
    show polyTermB Δ cp.1 cp.2 i = _ by
      simp [polyTermB_def, div_eq_mul_inv, cr, pr, πc, πp])
  refine hPoly.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [polyTermBGrad_apply]
  have hμSq : muBarB Δ (p 0) (p 1) (p 2) i ^ 2 = Δ * p i / (p j * p k) := by
    rw [muBarB_eq_sqrt_otherIdx]
    exact Real.sq_sqrt (div_pos (mul_pos hΔ (hp i)) (mul_pos (hp j) (hp k))).le
  simp only [add_apply, smul_apply, Function.comp_apply, Pi.mul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    pr, cr, πc, πp]
  rw [show Real.sqrt (Δ * p i * (p j * p k)⁻¹) = muBarB Δ (p 0) (p 1) (p 2) i by
    rw [muBarB_eq_sqrt_otherIdx, ← div_eq_mul_inv]]
  have hdμ : (1 / (2 * muBarB Δ (p 0) (p 1) (p 2) i)) *
      (Δ * p i * ((p k * v.2 j + p j * v.2 k) * -((p j * p k) ^ 2)⁻¹) +
        (p j * p k)⁻¹ * (Δ * v.2 i)) =
      muBarB Δ (p 0) (p 1) (p 2) i *
        ((1 / 2 : ℝ) * (v.2 i / p i - v.2 j / p j - v.2 k / p k)) := by
    field_simp [(hp i).ne', (hp j).ne', (hp k).ne', hμPos.ne']
    rw [hμSq]; field_simp [(hp j).ne', (hp k).ne']; ring
  rw [hdμ]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    ( simp only [j, k, otherIdx, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
      field_simp [(hp 0).ne', (hp 1).ne', (hp 2).ne', hμPos.ne']; ring )

private lemma hasDerivAt_update_left (c p : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ (Function.update c i s, p)) (Pi.single i 1, 0) (c i) := by
  have hEq : (fun s : ℝ ↦ (Function.update c i s, p)) =
      fun s ↦ (c, p) + (s - c i) • (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ)) := by
    ext s m <;> [by_cases hm : m = i <;> simp [hm]; simp]
  rw [hEq]; simpa using (((hasDerivAt_id (c i)).sub_const (c i)).smul_const
    (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ))).const_add (c, p)

private lemma hasDerivAt_update_right (c p : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ (c, Function.update p i s)) (0, Pi.single i 1) (p i) := by
  have hEq : (fun s : ℝ ↦ (c, Function.update p i s)) =
      fun s ↦ (c, p) + (s - p i) • ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ)) := by
    ext s m <;> [simp; by_cases hm : m = i <;> simp [hm]]
  rw [hEq]; simpa using (((hasDerivAt_id (p i)).sub_const (p i)).smul_const
    ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ))).const_add (c, p)

/-- Exact derivative of `polyTermB` wrt the connection component `\tilde{c}_i`. -/
theorem hasDerivAt_polyTermB_conn {Δ : ℝ} (hΔ : 0 < Δ) {c p : Fin 3 → ℝ}
    (hp : ∀ m, 0 < p m) (i : Fin 3) :
    HasDerivAt (fun s ↦ polyTermB Δ (Function.update c i s) p i)
      (p i * Real.cos (muBarB Δ (p 0) (p 1) (p 2) i * c i)) (c i) := by
  have hF : HasFDerivAt (fun cp : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ polyTermB Δ cp.1 cp.2 i)
      (polyTermBGrad Δ c p i) (Function.update c i (c i), p) := by
    simpa using hasFDerivAt_polyTermB hΔ hp i
  have h := hF.comp_hasDerivAt (c i) (hasDerivAt_update_left c p i)
  rw [polyTermBGrad_apply] at h; simpa [Function.comp_def] using h

/-- Exact derivative of `polyTermB ... i` wrt `p_i`. -/
theorem hasDerivAt_polyTermB_area_same {Δ : ℝ} (hΔ : 0 < Δ) {c p : Fin 3 → ℝ}
    (hp : ∀ m, 0 < p m) (i : Fin 3) :
    let μ := muBarB Δ (p 0) (p 1) (p 2) i;
    HasDerivAt (fun s ↦ polyTermB Δ c (Function.update p i s) i)
      ((1 / 2 : ℝ) * (Real.sin (μ * c i) / μ + c i * Real.cos (μ * c i))) (p i) := by
  have hF : HasFDerivAt (fun cp : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ polyTermB Δ cp.1 cp.2 i)
      (polyTermBGrad Δ c p i) (c, Function.update p i (p i)) := by
    simpa using hasFDerivAt_polyTermB hΔ hp i
  have h := hF.comp_hasDerivAt (p i) (hasDerivAt_update_right c p i)
  rw [polyTermBGrad_apply] at h
  simpa [Function.comp_def, Pi.single_apply] using h

/-- Exact derivative of `polyTermB ... j` wrt `p_i` (`j ≠ i`). -/
theorem hasDerivAt_polyTermB_area_ne {Δ : ℝ} (hΔ : 0 < Δ) {c p : Fin 3 → ℝ}
    (hp : ∀ m, 0 < p m) {i j : Fin 3} (hji : j ≠ i) :
    let μ := muBarB Δ (p 0) (p 1) (p 2) j;
    HasDerivAt (fun s ↦ polyTermB Δ c (Function.update p i s) j)
      ((p j / (2 * p i)) * (Real.sin (μ * c j) / μ - c j * Real.cos (μ * c j))) (p i) := by
  have hF : HasFDerivAt (fun cp : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ polyTermB Δ cp.1 cp.2 j)
      (polyTermBGrad Δ c p j) (c, Function.update p i (p i)) := by
    simpa using hasFDerivAt_polyTermB hΔ hp j
  have h := hF.comp_hasDerivAt (p i) (hasDerivAt_update_right c p i)
  rw [polyTermBGrad_apply] at h
  simpa [Function.comp_def, Pi.single_apply, hji.symm] using h

private lemma hvf_conn {γ : ℝ} (hγ : γ ≠ 0) (i : Fin 3) (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (fun w : BianchiIMatterPhaseSpace ↦ coordConn i w.1) z =
      (((0, (-γ) • EuclideanSpace.proj i), (0, 0)), (0, 0)) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  have hD : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordConn i w.1) _ z :=
    (differentiableAt_coordConn i z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)).hasFDerivAt
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', fderiv_coordConn_apply,
    bianchiIMatterSymplecticForm_apply, bianchiISymplecticForm_apply, map_zero, zero_apply,
    sub_zero, zero_sub, smul_apply, smul_eq_mul, neg_mul, neg_neg, add_zero]
  change γ⁻¹ * (γ * v.1.1.1 i) = v.1.1.1 i; field_simp [hγ]

private lemma hvf_area {γ : ℝ} (hγ : γ ≠ 0) (i : Fin 3) (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (fun w : BianchiIMatterPhaseSpace ↦ coordArea i w.1) z =
      (((γ • EuclideanSpace.basisFun (Fin 3) ℝ i, 0), (0, 0)), (0, 0)) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  have hD : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordArea i w.1) _ z :=
    (differentiableAt_coordArea i z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)).hasFDerivAt
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', fderiv_coordArea_apply,
    bianchiIMatterSymplecticForm_apply, bianchiISymplecticForm_apply, map_zero, zero_apply,
    map_smul, smul_eq_mul, sub_zero, add_zero]
  field_simp [hγ]

private lemma hvf_phi {γ : ℝ} (hγ : γ ≠ 0) (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) z =
      (((0, 0), (0, -ContinuousLinearMap.id ℝ ℝ)), (0, 0)) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  have hD : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) _ z :=
    (differentiableAt_coordPhi z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)).hasFDerivAt
  rw [hD.fderiv]; simp

private lemma hvf_piPhi {γ : ℝ} (hγ : γ ≠ 0) (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (fun w : BianchiIMatterPhaseSpace ↦ coordPiPhi w.1) z =
      (((0, 0), ((1 : ℝ), 0)), (0, 0)) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  have hD : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordPiPhi w.1) _ z :=
    (differentiableAt_coordPiPhi z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)).hasFDerivAt
  rw [hD.fderiv]; simp

private lemma hvf_matterPhi {γ : ℝ} (hγ : γ ≠ 0) (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField coordMatterPhi z =
      (((0, 0), (0, 0)), (0, -ContinuousLinearMap.id ℝ ℝ)) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  rw [(differentiableAt_coordMatterPhi z).hasFDerivAt.fderiv]; simp

private lemma hvf_piMatterPhi {γ : ℝ} (hγ : γ ≠ 0) (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField coordPiMatterPhi z =
      (((0, 0), (0, 0)), ((1 : ℝ), 0)) := by
  symm; rw [SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  rw [(differentiableAt_coordPiMatterPhi z).hasFDerivAt.fderiv]; simp

private lemma hasFDerivAt_effectiveHamiltonianB_aux {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    ∃ D : BianchiIMatterPhaseSpace →L[ℝ] ℝ,
      HasFDerivAt (effectiveHamiltonianB ωBD γ Δ) D z ∧
      ∀ v : BianchiIMatterPhaseSpace,
        let c := fun i ↦ coordConn i z.1; let p := fun i ↦ coordArea i z.1;
        let φ := coordPhi z.1; let πφ := coordPiPhi z.1; let PΦ := coordPiMatterPhi z;
        let G := fun i ↦ polyTermB Δ c p i;
        let dG := fun i ↦ polyTermBGrad Δ c p i
          (fun k ↦ v.1.1.1 k, fun k ↦ v.1.1.2 (EuclideanSpace.basisFun (Fin 3) ℝ k));
        D v = ((G 0 * G 1 + G 1 * G 2 + G 0 * G 2) / (γ ^ 2 * φ ^ 2) +
          ((γ * πφ * φ) ^ 2 - (G 0 + G 1 + G 2) ^ 2) / ((3 + 2 * ωBD) * γ ^ 2 * φ ^ 2)) *
            v.1.2.1 - (dG 0 * (G 1 + G 2) + dG 1 * (G 0 + G 2) + dG 2 * (G 0 + G 1)) /
            (γ ^ 2 * φ) + (2 * (G 0 + G 1 + G 2 + γ * πφ * φ) / ((3 + 2 * ωBD) * γ ^ 2 * φ)) *
            (dG 0 + dG 1 + dG 2 + γ * (v.1.2.2 1 * φ)) + PΦ * v.2.2 1 := by
  let fst := ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)
  have hcF (i : Fin 3) :=
    (differentiableAt_coordConn i z.1).hasFDerivAt.comp z fst.hasFDerivAt
  have hpF (i : Fin 3) :=
    (differentiableAt_coordArea i z.1).hasFDerivAt.comp z fst.hasFDerivAt
  have hPhiF := (differentiableAt_coordPhi z.1).hasFDerivAt.comp z fst.hasFDerivAt
  have hPiPhiF := (differentiableAt_coordPiPhi z.1).hasFDerivAt.comp z fst.hasFDerivAt
  have hPMF := (differentiableAt_coordPiMatterPhi z).hasFDerivAt
  have hG (i : Fin 3) := (hasFDerivAt_polyTermB hΔ hp i).comp z
    ((hasFDerivAt_pi.mpr hcF).prodMk (hasFDerivAt_pi.mpr hpF))
  have hPhiInv := (hasFDerivAt_inv (mul_ne_zero (pow_ne_zero 2 hγ) hφ)).comp z
    (hPhiF.const_mul (γ ^ 2))
  have hPhiInvB := (hasFDerivAt_inv (mul_ne_zero (mul_ne_zero hβ (pow_ne_zero 2 hγ)) hφ)).comp z
    (hPhiF.const_mul ((3 + 2 * ωBD) * γ ^ 2))
  have hA := (((hG 0).mul (hG 1)).add ((hG 1).mul (hG 2))).add ((hG 0).mul (hG 2))
  have hS := (((hG 0).add (hG 1)).add (hG 2)).add ((hPiPhiF.const_mul γ).mul hPhiF)
  have hTot := ((hPhiInv.neg.mul hA).add (hPhiInvB.mul (hS.pow 2))).add
    ((hPMF.pow 2).const_mul (1 / 2 : ℝ))
  have hD : HasFDerivAt (effectiveHamiltonianB ωBD γ Δ) _ z :=
    hTot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      dsimp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
      rw [effectiveHamiltonianB_def]; ring)
  refine ⟨_, hD, fun v ↦ ?_⟩
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_pi', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, Pi.add_apply, Pi.mul_apply,
    Pi.neg_apply, fst, fderiv_coordConn_apply, fderiv_coordArea_apply,
    fderiv_coordPhi_apply, fderiv_coordPiPhi_apply, fderiv_coordPiMatterPhi_apply, smul_eq_mul,
    ← coordConn_apply, ← coordArea_apply, ← coordPhi_apply, ← coordPiPhi_apply,
    ← coordPiMatterPhi_apply]
  rw [coordPhi_apply, coordPiPhi_apply, coordPiMatterPhi_apply]
  field_simp [hγ, hβ, hφ]; ring

/-- Differentiability of `effectiveHamiltonianB` on the positive-triad, nonvanishing-scalar
region `∀ m, 0 < coordArea m z.1` and `coordPhi z.1 ≠ 0` (`Δ > 0, γ ≠ 0, β ≠ 0`). -/
theorem differentiableAt_effectiveHamiltonianB {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    DifferentiableAt ℝ (effectiveHamiltonianB ωBD γ Δ) z :=
  (hasFDerivAt_effectiveHamiltonianB_aux hΔ hγ hβ hφ hp).choose_spec.1.differentiableAt

/-- **Matter momentum conservation (`Eq. 4.5`, `\ref{rhoB}`)**: `P_Φ' = {P_Φ, C_eff^B} = 0`. -/
theorem poissonBracket_piMatterPhi_effectiveHamiltonianB {γ : ℝ} (hγ : γ ≠ 0)
    (ωBD Δ : ℝ) (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).poissonBracket
      coordPiMatterPhi (effectiveHamiltonianB ωBD γ Δ) z = 0 := by
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hvf_piMatterPhi hγ z]
  by_cases hd : DifferentiableAt ℝ (effectiveHamiltonianB ωBD γ Δ) z
  · let v : BianchiIMatterPhaseSpace := (((0, 0), (0, 0)), ((1 : ℝ), 0))
    have hconst : (fun t : ℝ ↦ effectiveHamiltonianB ωBD γ Δ (z + t • v)) =
        fun _ ↦ effectiveHamiltonianB ωBD γ Δ z := by
      ext t; simp [effectiveHamiltonianB_def, v]
    have hD : HasDerivAt ((effectiveHamiltonianB ωBD γ Δ) ∘ fun t : ℝ ↦ z + t • v)
        (fderiv ℝ (effectiveHamiltonianB ωBD γ Δ) z v) 0 := by
      have hz0 : z + (0 : ℝ) • v = z := by simp
      have hLine : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have hF : HasFDerivAt (effectiveHamiltonianB ωBD γ Δ)
          (fderiv ℝ (effectiveHamiltonianB ωBD γ Δ) z) (z + (0 : ℝ) • v) := by
        simpa [hz0] using hd.hasFDerivAt
      exact hF.comp_hasDerivAt 0 hLine
    change HasDerivAt (fun t : ℝ ↦ effectiveHamiltonianB ωBD γ Δ (z + t • v)) _ 0 at hD
    rw [hconst] at hD; have hEq := hD.unique (hasDerivAt_const 0 _)
    change -(fderiv ℝ (effectiveHamiltonianB ωBD γ Δ) z v) = 0; rw [hEq, neg_zero]
  · rw [fderiv_zero_of_not_differentiableAt hd]; simp

/-- **Connection EOM in `\bar{\mu}_B`** (`Eq. 4.6` analogue):
`\tilde{c}_I' = \{\tilde{c}_I, C_{\rm eff}^B\}`. -/
theorem poissonBracket_conn_effectiveHamiltonianB {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) (i : Fin 3) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1;
    let μ := fun m ↦ muBarB Δ (p 0) (p 1) (p 2) m; let G := fun m ↦ polyTermB Δ c p m;
    let S := G 0 + G 1 + G 2 + γ * πφ * φ;
    (bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w : BianchiIMatterPhaseSpace ↦ coordConn i w.1) (effectiveHamiltonianB ωBD γ Δ) z =
      -(1 / (γ * φ)) * ∑ m : Fin 3,
        (if m = i then (1 / 2 : ℝ) * (Real.sin (μ m * c m) / μ m + c m * Real.cos (μ m * c m))
         else (p m / (2 * p i)) * (Real.sin (μ m * c m) / μ m - c m * Real.cos (μ m * c m))) *
        (G 0 + G 1 + G 2 - G m - (2 / (3 + 2 * ωBD)) * S) := by
  intro c p φ πφ μ G S
  obtain ⟨D, hD, hSpec⟩ := hasFDerivAt_effectiveHamiltonianB_aux hΔ hγ hβ hφ hp
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hvf_conn hγ i z, hD.fderiv, hSpec]
  dsimp only [c, p, φ, πφ, μ, G, S]
  have hdG (m : Fin 3) : polyTermBGrad Δ c p m (fun _ ↦ 0, fun k ↦
      ((-γ) • EuclideanSpace.proj i) (EuclideanSpace.basisFun (Fin 3) ℝ k)) =
      -γ * (if m = i then (1 / 2 : ℝ) * (Real.sin (μ m * c m) / μ m + c m * Real.cos (μ m * c m))
        else (p m / (2 * p i)) * (Real.sin (μ m * c m) / μ m - c m * Real.cos (μ m * c m))) := by
    rw [polyTermBGrad_apply]; simp only [mul_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · have hval : ((-γ) • EuclideanSpace.proj i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = -γ := by
        simp [EuclideanSpace.basisFun_apply]
      rw [hval]
      by_cases hm : m = i
      · subst hm; simp [μ, c, p]; ring
      · simp [hm, Ne.symm hm, μ, c, p]; ring
    · intro k _ hki; simp [EuclideanSpace.basisFun_apply, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change -( _ ) = _; simp only [PiLp.zero_apply, zero_apply]
  rw [hdG 0, hdG 1, hdG 2]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    (simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ite_true, ite_false];
     field_simp [hγ, hβ, hφ]; ring)

/-- **Triad area EOM (`Eq. 4.7`, `\ref{pQuantum}`)**: `p_I' = \{p_I, C_{\rm eff}^B\}`. -/
theorem poissonBracket_area_effectiveHamiltonianB {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) (i : Fin 3) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1;
    let μ := fun m ↦ muBarB Δ (p 0) (p 1) (p 2) m; let G := fun m ↦ polyTermB Δ c p m;
    (bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w : BianchiIMatterPhaseSpace ↦ coordArea i w.1) (effectiveHamiltonianB ωBD γ Δ) z =
      (p i / (φ * γ)) * Real.cos (μ i * c i) *
        (G 0 + G 1 + G 2 - G i - (2 / (3 + 2 * ωBD)) * (G 0 + G 1 + G 2 + γ * πφ * φ)) := by
  intro c p φ πφ μ G
  obtain ⟨D, hD, hSpec⟩ := hasFDerivAt_effectiveHamiltonianB_aux hΔ hγ hβ hφ hp
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hvf_area hγ i z, hD.fderiv, hSpec]
  dsimp only [c, p, φ, πφ, μ, G]
  have hdG (m : Fin 3) : polyTermBGrad Δ c p m (fun k ↦
      (γ • EuclideanSpace.basisFun (Fin 3) ℝ i) k, fun _ ↦ 0) =
      if m = i then γ * p i * Real.cos (μ i * c i) else 0 := by
    rw [polyTermBGrad_apply]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply]
    by_cases hm : m = i
    · subst hm; simp [μ, c, p]; ring
    · simp [hm, c, p]
  change -( _ ) = _; simp only [zero_apply]
  rw [hdG 0, hdG 1, hdG 2]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    (simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]; field_simp [hγ, hβ, hφ]; ring)

/-- **Brans-Dicke scalar EOM (`Eq. 4.8`, `\ref{dphidt_final}`)**:
`\phi' = \{\phi, C_{\rm eff}^B\}`. -/
theorem poissonBracket_phi_effectiveHamiltonianB {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1; let G := fun m ↦ polyTermB Δ c p m;
    (bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z =
      (2 / (γ * (3 + 2 * ωBD))) * (G 0 + G 1 + G 2 + γ * πφ * φ) := by
  intro c p φ πφ G
  obtain ⟨D, hD, hSpec⟩ := hasFDerivAt_effectiveHamiltonianB_aux hΔ hγ hβ hφ hp
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hvf_phi hγ z, hD.fderiv, hSpec]
  dsimp only [c, p, φ, πφ, G]
  simp only [polyTermBGrad_apply, PiLp.zero_apply, zero_apply, neg_apply,
    ContinuousLinearMap.id_apply, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
  field_simp [hγ, hβ, hφ]; ring

/-- **Brans-Dicke momentum EOM (`Eq. 4.9`, `\ref{dpiphidt_final}`)**:
`\pi_\phi' = \{\pi_\phi, C_{\rm eff}^B\}`. -/
theorem poissonBracket_piPhi_effectiveHamiltonianB {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1; let G := fun m ↦ polyTermB Δ c p m;
    (bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w : BianchiIMatterPhaseSpace ↦ coordPiPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z =
      -(1 / (γ ^ 2 * φ ^ 2)) * (G 0 * G 1 + G 1 * G 2 + G 0 * G 2 +
        (γ * πφ * φ) ^ 2 / (3 + 2 * ωBD) - (G 0 + G 1 + G 2) ^ 2 / (3 + 2 * ωBD)) := by
  intro c p φ πφ G
  obtain ⟨D, hD, hSpec⟩ := hasFDerivAt_effectiveHamiltonianB_aux hΔ hγ hβ hφ hp
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hvf_piPhi hγ z, hD.fderiv, hSpec]
  dsimp only [c, p, φ, πφ, G]
  simp only [polyTermBGrad_apply, PiLp.zero_apply, zero_apply, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero, mul_one]
  field_simp [hγ, hβ, hφ]; ring

/-- Component characterization of `X_{C_{\rm eff}^B}` including `\Phi' = P_\Phi`. -/
theorem hamiltonianVectorField_effectiveHamiltonianB_components {ωBD γ Δ : ℝ} (hΔ : 0 < Δ)
    (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    let X := (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
      (effectiveHamiltonianB ωBD γ Δ) z;
    (∀ i, coordConn i X.1 = (bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w ↦ coordConn i w.1) (effectiveHamiltonianB ωBD γ Δ) z) ∧
    (∀ i, coordArea i X.1 = (bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w ↦ coordArea i w.1) (effectiveHamiltonianB ωBD γ Δ) z) ∧
    coordPhi X.1 = (bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z ∧
    coordPiPhi X.1 = (bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w ↦ coordPiPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z ∧
    coordMatterPhi X = coordPiMatterPhi z ∧ coordPiMatterPhi X = 0 := by
  intro X; let fst := ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have h : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordConn i w.1) _ z :=
      (differentiableAt_coordConn i z.1).hasFDerivAt.comp z fst.hasFDerivAt
    rw [SymplecticForm.poissonBracket_eq_fderiv, h.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', fderiv_coordConn_apply, ← coordConn_apply]
  · have h : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordArea i w.1) _ z :=
      (differentiableAt_coordArea i z.1).hasFDerivAt.comp z fst.hasFDerivAt
    rw [SymplecticForm.poissonBracket_eq_fderiv, h.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', fderiv_coordArea_apply, ← coordArea_apply]
  · have h : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) _ z :=
      (differentiableAt_coordPhi z.1).hasFDerivAt.comp z fst.hasFDerivAt
    rw [SymplecticForm.poissonBracket_eq_fderiv, h.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', fderiv_coordPhi_apply, ← coordPhi_apply]
  · have h : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordPiPhi w.1) _ z :=
      (differentiableAt_coordPiPhi z.1).hasFDerivAt.comp z fst.hasFDerivAt
    rw [SymplecticForm.poissonBracket_eq_fderiv, h.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', fderiv_coordPiPhi_apply, ← coordPiPhi_apply]
  · obtain ⟨D, hD, hSpec⟩ := hasFDerivAt_effectiveHamiltonianB_aux hΔ hγ hβ hφ hp
    have hbr : (bianchiIMatterSymplecticForm hγ).poissonBracket coordMatterPhi
        (effectiveHamiltonianB ωBD γ Δ) z = coordPiMatterPhi z := by
      rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hvf_matterPhi hγ z, hD.fderiv, hSpec]
      simp [polyTermBGrad_apply]
    rw [← hbr, SymplecticForm.poissonBracket_eq_fderiv,
      (differentiableAt_coordMatterPhi z).hasFDerivAt.fderiv, fderiv_coordMatterPhi_apply,
      ← coordMatterPhi_apply]
  · rw [← poissonBracket_piMatterPhi_effectiveHamiltonianB hγ ωBD Δ z,
      SymplecticForm.poissonBracket_eq_fderiv,
      (differentiableAt_coordPiMatterPhi z).hasFDerivAt.fderiv, fderiv_coordPiMatterPhi_apply,
      ← coordPiMatterPhi_apply]

/-- Conservation of `effectiveHamiltonianB` and `P_Φ` along integral curves on `s`. -/
theorem integralCurve_effectiveHamiltonianB_conserved {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : ℝ → BianchiIMatterPhaseSpace} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianB ωBD γ Δ) (z τ)) s τ)
    (hφ : ∀ τ ∈ s, coordPhi (z τ).1 ≠ 0) (hp : ∀ τ ∈ s, ∀ m, 0 < coordArea m (z τ).1)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) :
    effectiveHamiltonianB ωBD γ Δ (z τ) = effectiveHamiltonianB ωBD γ Δ (z τ₀) ∧
      coordPiMatterPhi (z τ) = coordPiMatterPhi (z τ₀) := by
  refine ⟨(bianchiIMatterSymplecticForm hγ).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs
    hz (fun t ht ↦ differentiableAt_effectiveHamiltonianB hΔ hγ hβ (hφ t ht) (hp t ht)) hτ₀ hτ, ?_⟩
  have hd (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt (fun u ↦ coordPiMatterPhi (z u)) 0 s t := by
    have h0 := (hamiltonianVectorField_effectiveHamiltonianB_components hΔ hγ hβ
      (hφ t ht) (hp t ht)).2.2.2.2.2
    have hD := (differentiableAt_coordPiMatterPhi (z t)).hasFDerivAt.comp_hasDerivWithinAt t
      (hz t ht)
    rw [fderiv_coordPiMatterPhi_apply, ← coordPiMatterPhi_apply, h0] at hD; exact hD
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ coordPiMatterPhi (z u)) (f' := fun _ ↦ 0) (C := 0) hd
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex hτ₀ hτ

/-- Along any integral curve of `X_{C_{\rm eff}^B}`, every coordinate satisfies its Hamilton ODE. -/
theorem integralCurve_effectiveHamiltonianB_eoms {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : ℝ → BianchiIMatterPhaseSpace} {s : Set ℝ}
    (hz : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianB ωBD γ Δ) (z τ)) s τ)
    (hφ : ∀ τ ∈ s, coordPhi (z τ).1 ≠ 0) (hp : ∀ τ ∈ s, ∀ m, 0 < coordArea m (z τ).1)
    {τ : ℝ} (hτ : τ ∈ s) :
    (∀ i, HasDerivWithinAt (fun u ↦ coordConn i (z u).1)
        ((bianchiIMatterSymplecticForm hγ).poissonBracket
          (fun w ↦ coordConn i w.1) (effectiveHamiltonianB ωBD γ Δ) (z τ)) s τ) ∧
    (∀ i, HasDerivWithinAt (fun u ↦ coordArea i (z u).1)
        ((bianchiIMatterSymplecticForm hγ).poissonBracket
          (fun w ↦ coordArea i w.1) (effectiveHamiltonianB ωBD γ Δ) (z τ)) s τ) ∧
    HasDerivWithinAt (fun u ↦ coordPhi (z u).1)
        ((bianchiIMatterSymplecticForm hγ).poissonBracket
          (fun w ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) (z τ)) s τ ∧
    HasDerivWithinAt (fun u ↦ coordPiPhi (z u).1)
        ((bianchiIMatterSymplecticForm hγ).poissonBracket
          (fun w ↦ coordPiPhi w.1) (effectiveHamiltonianB ωBD γ Δ) (z τ)) s τ ∧
    HasDerivWithinAt (fun u ↦ coordPiMatterPhi (z u)) 0 s τ := by
  have hComp := hamiltonianVectorField_effectiveHamiltonianB_components hΔ hγ hβ (hφ τ hτ) (hp τ hτ)
  let fst := ContinuousLinearMap.fst ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
  · have h : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordConn i w.1) _ (z τ) :=
      (differentiableAt_coordConn i (z τ).1).hasFDerivAt.comp (z τ) fst.hasFDerivAt
    have hd := h.comp_hasDerivWithinAt τ (hz τ hτ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', fderiv_coordConn_apply,
      ← coordConn_apply, hComp.1 i] at hd; exact hd
  · have h : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordArea i w.1) _ (z τ) :=
      (differentiableAt_coordArea i (z τ).1).hasFDerivAt.comp (z τ) fst.hasFDerivAt
    have hd := h.comp_hasDerivWithinAt τ (hz τ hτ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', fderiv_coordArea_apply,
      ← coordArea_apply, hComp.2.1 i] at hd; exact hd
  · have h : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) _ (z τ) :=
      (differentiableAt_coordPhi (z τ).1).hasFDerivAt.comp (z τ) fst.hasFDerivAt
    have hd := h.comp_hasDerivWithinAt τ (hz τ hτ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', fderiv_coordPhi_apply,
      ← coordPhi_apply, hComp.2.2.1] at hd; exact hd
  · have h : HasFDerivAt (fun w : BianchiIMatterPhaseSpace ↦ coordPiPhi w.1) _ (z τ) :=
      (differentiableAt_coordPiPhi (z τ).1).hasFDerivAt.comp (z τ) fst.hasFDerivAt
    have hd := h.comp_hasDerivWithinAt τ (hz τ hτ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', fderiv_coordPiPhi_apply,
      ← coordPiPhi_apply, hComp.2.2.2.1] at hd; exact hd
  · have hd := (differentiableAt_coordPiMatterPhi (z τ)).hasFDerivAt.comp_hasDerivWithinAt τ
      (hz τ hτ)
    rw [fderiv_coordPiMatterPhi_apply, ← coordPiMatterPhi_apply, hComp.2.2.2.2.2] at hd; exact hd

/-! ### 3. Critical Energy Density, Effective Density Bound, and Volume Lower Bound -/

/-- Critical energy density `\rho_c = 3 / (\gamma^2 \Delta)` (`Eq. 4.22`, `\ref{rhoeffrhoc}`). -/
noncomputable def criticalDensity (γ Δ : ℝ) : ℝ := 3 / (γ ^ 2 * Δ)

theorem criticalDensity_def (γ Δ : ℝ) : criticalDensity γ Δ = 3 / (γ ^ 2 * Δ) := by rfl

theorem criticalDensity_pos {γ Δ : ℝ} (hγ : γ ≠ 0) (hΔ : 0 < Δ) : 0 < criticalDensity γ Δ :=
  div_pos (by norm_num) (mul_pos (sq_pos_of_ne_zero hγ) hΔ)

/-- Effective Brans-Dicke energy density (`Eq. 4.22`, `\ref{rhoeffrhoc}`):
`\rho_{\rm eff} = (3 + 2\omega) \dot{\phi}^2 / 4 + (P_\Phi^2 / (2 p_0 p_1 p_2)) \phi`. -/
noncomputable def effectiveEnergyDensityB (ωBD φ φdot PPhi : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (3 + 2 * ωBD) * φdot ^ 2 / 4 + (PPhi ^ 2 / (2 * p 0 * p 1 * p 2)) * φ

theorem effectiveEnergyDensityB_def (ωBD φ φdot PPhi : ℝ) (p : Fin 3 → ℝ) :
    effectiveEnergyDensityB ωBD φ φdot PPhi p =
      (3 + 2 * ωBD) * φdot ^ 2 / 4 + (PPhi ^ 2 / (2 * p 0 * p 1 * p 2)) * φ := by rfl

/-- **Scalar velocity squared (`Eq. 4.19`)**: `\dot{\phi} = \phi' / \sqrt{p_0 p_1 p_2}`. -/
theorem cosmicPhiDotSq_eq {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0)
    {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0) (hp : ∀ m, 0 < coordArea m z.1) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let φ := coordPhi z.1; let πφ := coordPiPhi z.1;
    let φ' := (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z;
    let φdot := φ' / Real.sqrt (p 0 * p 1 * p 2);
    φdot ^ 2 = 4 / (γ ^ 2 * (3 + 2 * ωBD) ^ 2 * (p 0 * p 1 * p 2)) *
      (polyTermB Δ c p 0 + polyTermB Δ c p 1 + polyTermB Δ c p 2 + γ * πφ * φ) ^ 2 := by
  intro c p φ πφ φ' φdot
  have hPhi' := poissonBracket_phi_effectiveHamiltonianB hΔ hγ hβ hφ hp; dsimp only at hPhi'
  have hProdPos := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  dsimp only [φdot, φ', c, p, φ, πφ]; rw [hPhi', div_pow, mul_pow, Real.sq_sqrt hProdPos.le]
  field_simp [hγ, hβ, hProdPos.ne']; ring

/-- **On-shell trigonometric constraint identity (`Eq. 4.21`, `\ref{sin_rhoeff}`)**. -/
theorem onShell_sin_rhoEff_eq {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hβ : 3 + 2 * ωBD ≠ 0)
    {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0) (hp : ∀ m, 0 < coordArea m z.1)
    (hH : effectiveHamiltonianB ωBD γ Δ z = 0) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let φ := coordPhi z.1; let PΦ := coordPiMatterPhi z;
    let μ := fun m ↦ muBarB Δ (p 0) (p 1) (p 2) m; let θ := fun m ↦ μ m * c m;
    let φ' := (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z;
    let φdot := φ' / Real.sqrt (p 0 * p 1 * p 2); let ρ := PΦ ^ 2 / (2 * p 0 * p 1 * p 2);
    (3 + 2 * ωBD) * φdot ^ 2 / (4 * φ) + ρ = (1 / (γ ^ 2 * φ)) *
      (Real.sin (θ 0) * Real.sin (θ 1) / (μ 0 * μ 1 * p 2) +
        Real.sin (θ 1) * Real.sin (θ 2) / (μ 1 * μ 2 * p 0) +
        Real.sin (θ 2) * Real.sin (θ 0) / (μ 0 * μ 2 * p 1)) := by
  intro c p φ PΦ μ θ φ' φdot ρ
  have hPhiSq := cosmicPhiDotSq_eq hΔ hγ hβ hφ hp; dsimp only at hPhiSq
  rw [effectiveHamiltonianB_def] at hH
  have hp0 := (hp 0).ne'; have hp1 := (hp 1).ne'; have hp2 := (hp 2).ne'
  have hProdPos := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  have hμ0 := (muBarB_pos hΔ hp 0).ne'; have hμ1 := (muBarB_pos hΔ hp 1).ne'
  have hμ2 := (muBarB_pos hΔ hp 2).ne'
  set Vp := coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1
  set G0 := polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 0
  set G1 := polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 1
  set G2 := polyTermB Δ (fun m ↦ coordConn m z.1) (fun m ↦ coordArea m z.1) 2
  set S := G0 + G1 + G2 + γ * coordPiPhi z.1 * coordPhi z.1
  have hKin : (3 + 2 * ωBD) * φdot ^ 2 / (4 * φ) = S ^ 2 / ((3 + 2 * ωBD) * γ ^ 2 * φ * Vp) := by
    dsimp only [φdot, φ', φ, p]; rw [hPhiSq]
    dsimp only [G0, G1, G2, S, Vp, c, p, φ]; field_simp [hγ, hβ, hφ, hProdPos.ne']
  have hBal : S ^ 2 / ((3 + 2 * ωBD) * γ ^ 2 * φ * Vp) + PΦ ^ 2 / (2 * Vp) =
      (G0 * G1 + G1 * G2 + G0 * G2) / (γ ^ 2 * φ * Vp) := by
    have hZ : (-(1 / (γ ^ 2 * coordPhi z.1)) * (G0 * G1 + G1 * G2 + G0 * G2) +
        (1 / ((3 + 2 * ωBD) * γ ^ 2 * coordPhi z.1)) * S ^ 2 +
        coordPiMatterPhi z ^ 2 / 2) / Vp = 0 := by rw [hH, zero_div]
    rw [← sub_eq_zero, ← hZ]; dsimp only [φ, PΦ, Vp]
    field_simp [hγ, hβ, hφ, hProdPos.ne']; ring
  have hRHS : (G0 * G1 + G1 * G2 + G0 * G2) / (γ ^ 2 * φ * Vp) = (1 / (γ ^ 2 * φ)) *
      (Real.sin (θ 0) * Real.sin (θ 1) / (μ 0 * μ 1 * p 2) +
        Real.sin (θ 1) * Real.sin (θ 2) / (μ 1 * μ 2 * p 0) +
        Real.sin (θ 2) * Real.sin (θ 0) / (μ 0 * μ 2 * p 1)) := by
    dsimp only [G0, G1, G2, θ, μ, c, p, φ, Vp]
    simp_rw [polyTermB_def]
    field_simp [hγ, hφ, hp0, hp1, hp2, hμ0, hμ1, hμ2]
  rw [hKin]; dsimp only [ρ]; rw [show 2 * p 0 * p 1 * p 2 = 2 * Vp by dsimp only [p, Vp]; ring]
  exact hBal.trans hRHS

/-- **Effective energy density ratio (`Eq. 4.22`, `\ref{rhoeffrhoc}`)**:
`\rho_{\rm eff} / \rho_c = (1/3)\sum_{I < J}\sin\theta_I\sin\theta_J`. -/
theorem effectiveEnergyDensityB_div_criticalDensity_eq {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) (hH : effectiveHamiltonianB ωBD γ Δ z = 0) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let φ := coordPhi z.1; let PΦ := coordPiMatterPhi z;
    let μ := fun m ↦ muBarB Δ (p 0) (p 1) (p 2) m; let θ := fun m ↦ μ m * c m;
    let φ' := (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z;
    let φdot := φ' / Real.sqrt (p 0 * p 1 * p 2);
    effectiveEnergyDensityB ωBD φ φdot PΦ p / criticalDensity γ Δ = (1 / 3 : ℝ) *
      (Real.sin (θ 0) * Real.sin (θ 1) + Real.sin (θ 1) * Real.sin (θ 2) +
        Real.sin (θ 0) * Real.sin (θ 2)) := by
  intro c p φ PΦ μ θ φ' φdot
  have hOn := onShell_sin_rhoEff_eq hΔ hγ hβ hφ hp hH; dsimp only at hOn
  rw [muBarB_mul_muBarB_mul_eq (i := 0) (j := 1) (k := 2) hΔ.le hp
      (by decide) (by decide) (by decide),
    muBarB_mul_muBarB_mul_eq (i := 1) (j := 2) (k := 0) hΔ.le hp
      (by decide) (by decide) (by decide),
    muBarB_mul_muBarB_mul_eq (i := 0) (j := 2) (k := 1) hΔ.le hp
      (by decide) (by decide) (by decide)] at hOn
  rw [effectiveEnergyDensityB_def, criticalDensity_def]
  have hφ0 : φ ≠ 0 := hφ
  have hMul : ((3 + 2 * ωBD) * φdot ^ 2 / 4 + PΦ ^ 2 / (2 * p 0 * p 1 * p 2) * φ) =
      φ * ((3 + 2 * ωBD) * φdot ^ 2 / (4 * φ) + PΦ ^ 2 / (2 * p 0 * p 1 * p 2)) := by
    field_simp [hφ0]
  rw [hMul]; change φ * _ / _ = _; rw [hOn]; field_simp [hΔ.ne', hγ, hφ0]; ring

/-- **Universal energy density bounds**: `-(1/3) \rho_c \le \rho_{\rm eff} \le \rho_c`. -/
theorem effectiveEnergyDensityB_le_criticalDensity {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) (hH : effectiveHamiltonianB ωBD γ Δ z = 0) :
    let p := fun m ↦ coordArea m z.1; let φ := coordPhi z.1; let PΦ := coordPiMatterPhi z;
    let φ' := (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z;
    let φdot := φ' / Real.sqrt (p 0 * p 1 * p 2);
    -(1 / 3 : ℝ) * criticalDensity γ Δ ≤ effectiveEnergyDensityB ωBD φ φdot PΦ p ∧
      effectiveEnergyDensityB ωBD φ φdot PΦ p ≤ criticalDensity γ Δ := by
  intro p φ PΦ φ' φdot
  have hRatio := effectiveEnergyDensityB_div_criticalDensity_eq hΔ hγ hβ hφ hp hH
  dsimp only at hRatio; have hρc := criticalDensity_pos hγ hΔ
  let s := fun i ↦ Real.sin (muBarB Δ (p 0) (p 1) (p 2) i * coordConn i z.1)
  have hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1 := fun i ↦ abs_le.mp (Real.abs_sin_le_one _)
  have hP1 : 0 ≤ (1 - s 0) * (1 - s 1) * (1 - s 2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hs 0).2) (sub_nonneg.mpr (hs 1).2))
      (sub_nonneg.mpr (hs 2).2)
  have hP2 : 0 ≤ (1 + s 0) * (1 + s 1) * (1 + s 2) :=
    mul_nonneg (mul_nonneg (by linarith [(hs 0).1]) (by linarith [(hs 1).1]))
      (by linarith [(hs 2).1])
  have hLo : -1 ≤ s 0 * s 1 + s 1 * s 2 + s 0 * s 2 := by linarith
  have hHi : s 0 * s 1 + s 1 * s 2 + s 0 * s 2 ≤ 3 := by
    have h01 := (hs 0).1; have h02 := (hs 0).2; have h11 := (hs 1).1
    have h12 := (hs 1).2; have h21 := (hs 2).1; have h22 := (hs 2).2; nlinarith
  have hEq : effectiveEnergyDensityB ωBD φ φdot PΦ p =
      (effectiveEnergyDensityB ωBD φ φdot PΦ p / criticalDensity γ Δ) * criticalDensity γ Δ :=
    (div_mul_cancel₀ _ hρc.ne').symm
  rw [hEq, hRatio]; exact ⟨by nlinarith, by nlinarith⟩

/-- For `3 + 2\omega > 0` and `\phi > 0`, `0 ≤ \rho_{\rm eff} ≤ \rho_c`. -/
theorem effectiveEnergyDensityB_mem_Icc {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 0 < 3 + 2 * ωBD) {z : BianchiIMatterPhaseSpace} (hφ : 0 < coordPhi z.1)
    (hp : ∀ m, 0 < coordArea m z.1) (hH : effectiveHamiltonianB ωBD γ Δ z = 0) :
    let p := fun m ↦ coordArea m z.1; let φ := coordPhi z.1; let PΦ := coordPiMatterPhi z;
    let φ' := (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z;
    let φdot := φ' / Real.sqrt (p 0 * p 1 * p 2);
    0 ≤ effectiveEnergyDensityB ωBD φ φdot PΦ p ∧
      effectiveEnergyDensityB ωBD φ φdot PΦ p ≤ criticalDensity γ Δ := by
  intro p φ PΦ φ' φdot
  refine ⟨?_, (effectiveEnergyDensityB_le_criticalDensity hΔ hγ hβ.ne' hφ.ne' hp hH).2⟩
  rw [effectiveEnergyDensityB_def]; have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; positivity

/-- **Minimal spatial volume theorem (`Eq. 4.22`)**: on-shell with `3 + 2\omega > 0` and
`\phi > 0`, `\gamma^2 \Delta \phi P_\Phi^2 / 6 \le p_0 p_1 p_2`. -/
theorem volume_lower_bound_onShell {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 0 < 3 + 2 * ωBD) {z : BianchiIMatterPhaseSpace} (hφ : 0 < coordPhi z.1)
    (hp : ∀ m, 0 < coordArea m z.1) (hH : effectiveHamiltonianB ωBD γ Δ z = 0) :
    γ ^ 2 * Δ * coordPhi z.1 * coordPiMatterPhi z ^ 2 / 6 ≤
      coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1 := by
  have hBound := (effectiveEnergyDensityB_le_criticalDensity hΔ hγ hβ.ne' hφ.ne' hp hH).2
  dsimp only at hBound; rw [effectiveEnergyDensityB_def, criticalDensity_def] at hBound
  let V := coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1
  have hProdPos : 0 < V := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  have hKin : 0 ≤ (3 + 2 * ωBD) * (((bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z) /
      Real.sqrt V) ^ 2 / 4 := by positivity
  have hMatter : (coordPiMatterPhi z ^ 2 / (2 * V)) * coordPhi z.1 ≤ 3 / (γ ^ 2 * Δ) := by
    have hB : (3 + 2 * ωBD) * (((bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z) /
        Real.sqrt V) ^ 2 / 4 + (coordPiMatterPhi z ^ 2 / (2 * V)) * coordPhi z.1 ≤
        3 / (γ ^ 2 * Δ) := by
      simpa only [show 2 * coordArea 0 z.1 * coordArea 1 z.1 * coordArea 2 z.1 = 2 * V by ring]
        using hBound
    linarith
  have hMul := mul_le_mul_of_nonneg_right hMatter
    (mul_pos (mul_pos (sq_pos_of_ne_zero hγ) hΔ) hProdPos).le
  have hL : (coordPiMatterPhi z ^ 2 / (2 * V) * coordPhi z.1) * (γ ^ 2 * Δ * V) =
      γ ^ 2 * Δ * coordPhi z.1 * coordPiMatterPhi z ^ 2 / 2 := by
    field_simp [hProdPos.ne']
  have hR : 3 / (γ ^ 2 * Δ) * (γ ^ 2 * Δ * V) = 3 * V := by field_simp [hγ, hΔ.ne']
  rw [hL, hR] at hMul; change _ ≤ V; linarith

/-- **Singularity resolution along integral curves**: if `\phi(\tau) \ge \phi_0 > 0`, then
`p_0(\tau) p_1(\tau) p_2(\tau) \ge \gamma^2 \Delta \phi_0 P_\Phi(\tau_0)^2 / 6` uniformly. -/
theorem integralCurve_volume_lower_bound {ωBD γ Δ φ₀ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 0 < 3 + 2 * ωBD) (hφ₀ : 0 < φ₀) {z : ℝ → BianchiIMatterPhaseSpace} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hz : ∀ τ ∈ s, HasDerivWithinAt z
      ((bianchiIMatterSymplecticForm hγ).hamiltonianVectorField
        (effectiveHamiltonianB ωBD γ Δ) (z τ)) s τ)
    (hφ : ∀ τ ∈ s, φ₀ ≤ coordPhi (z τ).1) (hp : ∀ τ ∈ s, ∀ m, 0 < coordArea m (z τ).1)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ s) (hτ : τ ∈ s) (hH₀ : effectiveHamiltonianB ωBD γ Δ (z τ₀) = 0) :
    γ ^ 2 * Δ * φ₀ * coordPiMatterPhi (z τ₀) ^ 2 / 6 ≤
      coordArea 0 (z τ).1 * coordArea 1 (z τ).1 * coordArea 2 (z τ).1 := by
  have hCons := integralCurve_effectiveHamiltonianB_conserved hΔ hγ hβ.ne' hs hz
    (fun t ht ↦ (hφ₀.trans_le (hφ t ht)).ne') hp hτ₀ hτ
  have hVol := volume_lower_bound_onShell hΔ hγ hβ (hφ₀.trans_le (hφ τ hτ)) (hp τ hτ)
    (hCons.1.trans hH₀)
  rw [hCons.2] at hVol
  have h2 : 0 ≤ γ ^ 2 * Δ * coordPiMatterPhi (z τ₀) ^ 2 := by positivity
  exact (by linarith [mul_le_mul_of_nonneg_right (hφ τ hτ) h2] :
    γ ^ 2 * Δ * φ₀ * coordPiMatterPhi (z τ₀) ^ 2 / 6 ≤ _).trans hVol

/-! ### 4. Modified Friedmann Equations (`Eqs. 4.23–4.25`), Counterexample, and Limits -/

/-- Average Hubble parameter `H = (ṗ₀/p₀ + ṗ₁/p₁ + ṗ₂/p₂) / 6` in `\bar{\mu}_B`. -/
noncomputable def avgHubbleB (γ Δ φ φdot : ℝ) (c p : Fin 3 → ℝ) : ℝ :=
  let G := fun i ↦ polyTermB Δ c p i; let θ := fun i ↦ muBarB Δ (p 0) (p 1) (p 2) i * c i
  (1 / (6 * γ * φ * Real.sqrt (p 0 * p 1 * p 2))) *
      ((G 1 + G 2) * Real.cos (θ 0) + (G 0 + G 2) * Real.cos (θ 1) +
        (G 0 + G 1) * Real.cos (θ 2)) -
    (φdot / (6 * φ)) * (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 2))

theorem avgHubbleB_def (γ Δ φ φdot : ℝ) (c p : Fin 3 → ℝ) : avgHubbleB γ Δ φ φdot c p =
    (1 / (6 * γ * φ * Real.sqrt (p 0 * p 1 * p 2))) *
        ((polyTermB Δ c p 1 + polyTermB Δ c p 2) * Real.cos (muBarB Δ (p 0) (p 1) (p 2) 0 * c 0) +
          (polyTermB Δ c p 0 + polyTermB Δ c p 2) * Real.cos (muBarB Δ (p 0) (p 1) (p 2) 1 * c 1) +
          (polyTermB Δ c p 0 + polyTermB Δ c p 1) * Real.cos (muBarB Δ (p 0) (p 1) (p 2) 2 * c 2)) -
      (φdot / (6 * φ)) * (Real.cos (muBarB Δ (p 0) (p 1) (p 2) 0 * c 0) +
        Real.cos (muBarB Δ (p 0) (p 1) (p 2) 1 * c 1) +
        Real.cos (muBarB Δ (p 0) (p 1) (p 2) 2 * c 2)) := by rfl

/-- `avgHubbleB` equals `(ṗ₀/p₀ + ṗ₁/p₁ + ṗ₂/p₂) / 6` from the quantum Hamilton EOMs. -/
theorem avgHubbleB_eq_sum_area_rate {ωBD γ Δ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let φ := coordPhi z.1; let V := Real.sqrt (p 0 * p 1 * p 2);
    let pDot := fun m ↦ ((bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordArea m w.1) (effectiveHamiltonianB ωBD γ Δ) z) / V;
    let φdot := ((bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z) / V;
    (pDot 0 / p 0 + pDot 1 / p 1 + pDot 2 / p 2) / 6 = avgHubbleB γ Δ φ φdot c p := by
  intro c p φ V pDot φdot
  have hp0' := poissonBracket_area_effectiveHamiltonianB hΔ hγ hβ hφ hp 0
  have hp1' := poissonBracket_area_effectiveHamiltonianB hΔ hγ hβ hφ hp 1
  have hp2' := poissonBracket_area_effectiveHamiltonianB hΔ hγ hβ hφ hp 2
  have hφ' := poissonBracket_phi_effectiveHamiltonianB hΔ hγ hβ hφ hp
  dsimp only at hp0' hp1' hp2' hφ'
  have hp0 := (hp 0).ne'; have hp1 := (hp 1).ne'; have hp2 := (hp 2).ne'
  have hV : V ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))).ne'
  have cancel : ∀ {a b c d e : ℝ}, a ≠ 0 → a / b * c * d / e / a = c * d / b / e := fun ha ↦ by
    field_simp [ha]
  dsimp only [pDot, φdot]; rw [hp0', hp1', hp2', hφ', avgHubbleB_def]; dsimp only [c, p, φ, V] at *
  rw [cancel hp0, cancel hp1, cancel hp2]
  field_simp [hγ, hβ, hφ, hV]; ring

/-- **Scale-factor Hubble identity (`Eq. 4.10`)**:
`(H_0 + H_1 + H_2) / 3 = (ṗ_0 / p_0 + ṗ_1 / p_1 + ṗ_2 / p_2) / 6`. -/
theorem avgHubble_eq_of_scaleFactors {l₀ t : ℝ} (hl₀ : l₀ ≠ 0) {a adot : Fin 3 → ℝ → ℝ}
    (ha : ∀ i, HasDerivAt (a i) (adot i t) t) (ha0 : ∀ i, a i t ≠ 0) :
    let p : Fin 3 → ℝ → ℝ := ![fun s ↦ a 1 s * a 2 s * l₀ ^ 2,
      fun s ↦ a 0 s * a 2 s * l₀ ^ 2, fun s ↦ a 0 s * a 1 s * l₀ ^ 2];
    let pdot : Fin 3 → ℝ :=
      ![(adot 1 t * a 2 t + a 1 t * adot 2 t) * l₀ ^ 2,
        (adot 0 t * a 2 t + a 0 t * adot 2 t) * l₀ ^ 2,
        (adot 0 t * a 1 t + a 0 t * adot 1 t) * l₀ ^ 2];
    (∀ i, HasDerivAt (p i) (pdot i) t) ∧
      (adot 0 t / a 0 t + adot 1 t / a 1 t + adot 2 t / a 2 t) / 3 =
        (pdot 0 / p 0 t + pdot 1 / p 1 t + pdot 2 / p 2 t) / 6 := by
  intro p pdot; refine ⟨fun i ↦ ?_, ?_⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · simpa [p, pdot] using ((ha 1).mul (ha 2)).mul_const (l₀ ^ 2)
    · simpa [p, pdot] using ((ha 0).mul (ha 2)).mul_const (l₀ ^ 2)
    · simpa [p, pdot] using ((ha 0).mul (ha 1)).mul_const (l₀ ^ 2)
  · have hp0 : p 0 t = a 1 t * a 2 t * l₀ ^ 2 := rfl
    have hp1 : p 1 t = a 0 t * a 2 t * l₀ ^ 2 := rfl
    have hp2 : p 2 t = a 0 t * a 1 t * l₀ ^ 2 := rfl
    have hd0 : pdot 0 = (adot 1 t * a 2 t + a 1 t * adot 2 t) * l₀ ^ 2 := rfl
    have hd1 : pdot 1 = (adot 0 t * a 2 t + a 0 t * adot 2 t) * l₀ ^ 2 := rfl
    have hd2 : pdot 2 = (adot 0 t * a 1 t + a 0 t * adot 1 t) * l₀ ^ 2 := rfl
    rw [hp0, hp1, hp2, hd0, hd1, hd2]; field_simp [hl₀, ha0 0, ha0 1, ha0 2]; ring

/-- Unsquared trigonometric form of **Eq. 4.23** (`\ref{Friedmann_attempt}`). -/
theorem modifiedFriedmannB_unsquared_eq {γ Δ φ φdot : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hφ : φ ≠ 0)
    {c p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m) :
    let θ := fun i ↦ muBarB Δ (p 0) (p 1) (p 2) i * c i;
    avgHubbleB γ Δ φ φdot c p + φdot / (2 * φ) = (1 / (6 * γ * Real.sqrt Δ * φ)) *
        (Real.sin (θ 0) * Real.cos (θ 1) + Real.sin (θ 1) * Real.cos (θ 0) +
         Real.sin (θ 0) * Real.cos (θ 2) + Real.sin (θ 2) * Real.cos (θ 0) +
         Real.sin (θ 1) * Real.cos (θ 2) + Real.sin (θ 2) * Real.cos (θ 1)) +
      (φdot / (2 * φ)) * (1 - (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 2)) / 3) := by
  intro θ
  rw [avgHubbleB_def, polyTermB_eq_sqrt_mul_sin hΔ hp 0, polyTermB_eq_sqrt_mul_sin hΔ hp 1,
    polyTermB_eq_sqrt_mul_sin hΔ hp 2]
  have hProdPos := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  have hV := (Real.sqrt_pos.mpr hProdPos).ne'
  rw [Real.sqrt_div hProdPos.le]; dsimp only [θ]
  field_simp [hγ, hφ, hV, (Real.sqrt_pos.mpr hΔ).ne']; ring

/-- **Modified Friedmann equation (`Eq. 4.23`, `\ref{Friedmann_attempt}`)** (all signs). -/
theorem modifiedFriedmannB_eq {γ Δ φ φdot : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0) (hφ : φ ≠ 0)
    {c p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m) :
    let θ := fun i ↦ muBarB Δ (p 0) (p 1) (p 2) i * c i;
    (avgHubbleB γ Δ φ φdot c p + φdot / (2 * φ)) ^ 2 = ((1 / (6 * γ * Real.sqrt Δ * φ)) *
        (Real.sin (θ 0) * Real.cos (θ 1) + Real.sin (θ 1) * Real.cos (θ 0) +
         Real.sin (θ 0) * Real.cos (θ 2) + Real.sin (θ 2) * Real.cos (θ 0) +
         Real.sin (θ 1) * Real.cos (θ 2) + Real.sin (θ 2) * Real.cos (θ 1)) +
      (φdot / (2 * φ)) * (1 - (Real.cos (θ 0) + Real.cos (θ 1) + Real.cos (θ 2)) / 3)) ^ 2 :=
  congrArg (· ^ 2) (modifiedFriedmannB_unsquared_eq hΔ hγ hφ hp)

/-- Directional effective energy density (`Eq. 4.24`): `3 \sin^2 \theta / (\gamma^2 \Delta)`. -/
noncomputable def dirEnergyDensityB (γ Δ θ : ℝ) : ℝ := 3 * Real.sin θ ^ 2 / (γ ^ 2 * Δ)

theorem dirEnergyDensityB_def (γ Δ θ : ℝ) :
    dirEnergyDensityB γ Δ θ = 3 * Real.sin θ ^ 2 / (γ ^ 2 * Δ) := by rfl

theorem dirEnergyDensityB_div_criticalDensity {γ Δ : ℝ} (hγ : γ ≠ 0) (hΔ : Δ ≠ 0) (θ : ℝ) :
    dirEnergyDensityB γ Δ θ / criticalDensity γ Δ = Real.sin θ ^ 2 := by
  rw [dirEnergyDensityB_def, criticalDensity_def]; field_simp [hγ, hΔ]

theorem sin_eq_sign_sqrt_dirEnergyDensityB {γ Δ : ℝ} (hγ : γ ≠ 0) (hΔ : 0 < Δ) (θ : ℝ) :
    Real.sin θ = (if 0 ≤ Real.sin θ then (1 : ℝ) else -1) *
      Real.sqrt (dirEnergyDensityB γ Δ θ / criticalDensity γ Δ) := by
  rw [dirEnergyDensityB_div_criticalDensity hγ hΔ.ne', Real.sqrt_sq_eq_abs]
  split_ifs with h <;> [rw [one_mul, abs_of_nonneg h]; (rw [abs_of_neg (not_le.mp h)]; ring)]

theorem cos_eq_sign_sqrt_dirEnergyDensityB {γ Δ : ℝ} (hγ : γ ≠ 0) (hΔ : 0 < Δ) (θ : ℝ) :
    Real.cos θ = (if 0 ≤ Real.cos θ then (1 : ℝ) else -1) *
      Real.sqrt (1 - dirEnergyDensityB γ Δ θ / criticalDensity γ Δ) := by
  rw [dirEnergyDensityB_div_criticalDensity hγ hΔ.ne',
    show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    Real.sqrt_sq_eq_abs]
  split_ifs with h <;> [rw [one_mul, abs_of_nonneg h]; (rw [abs_of_neg (not_le.mp h)]; ring)]

private lemma dirCross_eq_abs_trig {γ Δ : ℝ} (hγ : 0 < γ) (hΔ : 0 < Δ) (θi θj : ℝ) :
    Real.sqrt ((1 / 3 : ℝ) * dirEnergyDensityB γ Δ θi *
        (1 - dirEnergyDensityB γ Δ θj / criticalDensity γ Δ)) =
      |Real.sin θi| * |Real.cos θj| / (γ * Real.sqrt Δ) := by
  rw [dirEnergyDensityB_div_criticalDensity hγ.ne' hΔ.ne', dirEnergyDensityB_def,
    show 1 - Real.sin θj ^ 2 = Real.cos θj ^ 2 by linarith [Real.sin_sq_add_cos_sq θj]]
  have hEq : (1 / 3 : ℝ) * (3 * Real.sin θi ^ 2 / (γ ^ 2 * Δ)) * Real.cos θj ^ 2 =
      (|Real.sin θi| * |Real.cos θj| / (γ * Real.sqrt Δ)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hΔ.le]; field_simp [hγ.ne', hΔ.ne']
  rw [hEq, Real.sqrt_sq (by positivity)]

/-- **Exact signed modified Friedmann equation (`Eq. 4.25` for all quadrants)**. -/
theorem modifiedFriedmannB_signed_eq {γ Δ φ φdot : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ) (hφ : φ ≠ 0)
    {c p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m) :
    let θ := fun i ↦ muBarB Δ (p 0) (p 1) (p 2) i * c i;
    let ρd := fun i ↦ dirEnergyDensityB γ Δ (θ i); let ρc := criticalDensity γ Δ;
    let s := fun i ↦ if 0 ≤ Real.sin (θ i) then (1 : ℝ) else -1;
    let q := fun i ↦ if 0 ≤ Real.cos (θ i) then (1 : ℝ) else -1;
    let term := fun i j ↦ s i * q j * Real.sqrt ((1 / 3 : ℝ) * ρd i * (1 - ρd j / ρc));
    (avgHubbleB γ Δ φ φdot c p + φdot / (2 * φ)) ^ 2 =
      ((1 / (6 * φ)) * (term 0 1 + term 1 0 + term 0 2 + term 2 0 + term 1 2 + term 2 1) +
        (φdot / (2 * φ)) * (1 - (q 0 * Real.sqrt (1 - ρd 0 / ρc) +
          q 1 * Real.sqrt (1 - ρd 1 / ρc) + q 2 * Real.sqrt (1 - ρd 2 / ρc)) / 3)) ^ 2 := by
  intro θ ρd ρc s q term; rw [modifiedFriedmannB_eq hΔ hγ.ne' hφ hp]
  have hPair (i j : Fin 3) : Real.sin (θ i) * Real.cos (θ j) / (γ * Real.sqrt Δ) = term i j := by
    dsimp only [term]; rw [dirCross_eq_abs_trig hγ hΔ (θ i) (θ j)]
    have hs : s i * |Real.sin (θ i)| = Real.sin (θ i) := by
      dsimp only [s]; split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
        (rw [abs_of_neg (not_le.mp h)]; ring)]
    have hq : q j * |Real.cos (θ j)| = Real.cos (θ j) := by
      dsimp only [q]; split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
        (rw [abs_of_neg (not_le.mp h)]; ring)]
    calc Real.sin (θ i) * Real.cos (θ j) / (γ * Real.sqrt Δ)
        = (s i * |Real.sin (θ i)|) * (q j * |Real.cos (θ j)|) / (γ * Real.sqrt Δ) := by rw [hs, hq]
      _ = _ := by ring
  rw [← cos_eq_sign_sqrt_dirEnergyDensityB hγ.ne' hΔ (θ 0),
    ← cos_eq_sign_sqrt_dirEnergyDensityB hγ.ne' hΔ (θ 1),
    ← cos_eq_sign_sqrt_dirEnergyDensityB hγ.ne' hΔ (θ 2)]
  congr 1; rw [← hPair 0 1, ← hPair 1 0, ← hPair 0 2, ← hPair 2 0, ← hPair 1 2, ← hPair 2 1]
  field_simp [hγ.ne', (Real.sqrt_pos.mpr hΔ).ne', hφ]; ring

/-- **Modified Friedmann equation (`Eq. 4.25`, `\ref{Friedmann_attemptv2}`)** under first-quadrant
hypotheses `0 ≤ \sin(\theta_I)` and `0 ≤ \cos(\theta_I)` (`0 < \gamma`). -/
theorem modifiedFriedmannB_firstQuadrant_eq {γ Δ φ φdot : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hφ : φ ≠ 0) {c p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m)
    (hQuad : ∀ i, 0 ≤ Real.sin (muBarB Δ (p 0) (p 1) (p 2) i * c i) ∧
      0 ≤ Real.cos (muBarB Δ (p 0) (p 1) (p 2) i * c i)) :
    let θ := fun i ↦ muBarB Δ (p 0) (p 1) (p 2) i * c i;
    let ρd := fun i ↦ dirEnergyDensityB γ Δ (θ i); let ρc := criticalDensity γ Δ;
    (avgHubbleB γ Δ φ φdot c p + φdot / (2 * φ)) ^ 2 = ((1 / (6 * φ)) *
        (Real.sqrt ((1 / 3 : ℝ) * ρd 0 * (1 - ρd 1 / ρc)) +
         Real.sqrt ((1 / 3 : ℝ) * ρd 1 * (1 - ρd 0 / ρc)) +
         Real.sqrt ((1 / 3 : ℝ) * ρd 0 * (1 - ρd 2 / ρc)) +
         Real.sqrt ((1 / 3 : ℝ) * ρd 2 * (1 - ρd 0 / ρc)) +
         Real.sqrt ((1 / 3 : ℝ) * ρd 1 * (1 - ρd 2 / ρc)) +
         Real.sqrt ((1 / 3 : ℝ) * ρd 2 * (1 - ρd 1 / ρc))) +
      (φdot / (2 * φ)) * (1 - (Real.sqrt (1 - ρd 0 / ρc) + Real.sqrt (1 - ρd 1 / ρc) +
        Real.sqrt (1 - ρd 2 / ρc)) / 3)) ^ 2 := by
  intro θ ρd ρc
  have hs : ∀ i, (if 0 ≤ Real.sin (θ i) then (1 : ℝ) else -1) = 1 :=
    fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hQuad i).1 h
  have hq : ∀ i, (if 0 ≤ Real.cos (θ i) then (1 : ℝ) else -1) = 1 :=
    fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hQuad i).2 h
  dsimp only [θ] at hs hq
  simpa only [hs, hq, one_mul] using
    modifiedFriedmannB_signed_eq (c := c) (φ := φ) (φdot := φdot) hΔ hγ hφ hp

/-- Failure mechanism for unsigned `Eq. 4.25`: when `\dot{\phi} = 0`, `\cos\theta_I > 0`, and
`\sin\theta_0, \sin\theta_1 < 0 < \sin\theta_2`, the LHS is strictly smaller than the RHS. -/
theorem modifiedFriedmannB_unsigned_ne_of_mixed_signs {γ Δ φ : ℝ} (hΔ : 0 < Δ) (hγ : 0 < γ)
    (hφ : φ ≠ 0) {c p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m)
    (hCos : ∀ i, 0 < Real.cos (muBarB Δ (p 0) (p 1) (p 2) i * c i))
    (hs0 : Real.sin (muBarB Δ (p 0) (p 1) (p 2) 0 * c 0) < 0)
    (hs1 : Real.sin (muBarB Δ (p 0) (p 1) (p 2) 1 * c 1) < 0)
    (hs2 : 0 < Real.sin (muBarB Δ (p 0) (p 1) (p 2) 2 * c 2)) :
    let θ := fun i ↦ muBarB Δ (p 0) (p 1) (p 2) i * c i;
    let ρd := fun i ↦ dirEnergyDensityB γ Δ (θ i); let ρc := criticalDensity γ Δ;
    (avgHubbleB γ Δ φ 0 c p + 0 / (2 * φ)) ^ 2 < ((1 / (6 * φ)) *
      (Real.sqrt ((1 / 3 : ℝ) * ρd 0 * (1 - ρd 1 / ρc)) +
       Real.sqrt ((1 / 3 : ℝ) * ρd 1 * (1 - ρd 0 / ρc)) +
       Real.sqrt ((1 / 3 : ℝ) * ρd 0 * (1 - ρd 2 / ρc)) +
       Real.sqrt ((1 / 3 : ℝ) * ρd 2 * (1 - ρd 0 / ρc)) +
       Real.sqrt ((1 / 3 : ℝ) * ρd 1 * (1 - ρd 2 / ρc)) +
       Real.sqrt ((1 / 3 : ℝ) * ρd 2 * (1 - ρd 1 / ρc)))) ^ 2 := by
  intro θ ρd ρc
  rw [modifiedFriedmannB_eq hΔ hγ.ne' hφ hp]; dsimp only [ρd, ρc]
  simp_rw [dirCross_eq_abs_trig hγ hΔ]; simp only [zero_div, zero_mul, add_zero]
  rw [abs_of_neg hs0, abs_of_neg hs1, abs_of_pos hs2,
    abs_of_pos (hCos 0), abs_of_pos (hCos 1), abs_of_pos (hCos 2)]
  let A := Real.sin (θ 0) * (Real.cos (θ 1) + Real.cos (θ 2)) +
    Real.sin (θ 1) * (Real.cos (θ 0) + Real.cos (θ 2))
  let B := Real.sin (θ 2) * (Real.cos (θ 0) + Real.cos (θ 1))
  have hA : A < 0 := add_neg (mul_neg_of_neg_of_pos hs0 (add_pos (hCos 1) (hCos 2)))
    (mul_neg_of_neg_of_pos hs1 (add_pos (hCos 0) (hCos 2)))
  have hB : 0 < B := mul_pos hs2 (add_pos (hCos 0) (hCos 1))
  have hPref : 0 < (1 / (6 * γ * Real.sqrt Δ * φ)) ^ 2 := sq_pos_of_ne_zero (one_div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ.ne') (Real.sqrt_pos.mpr hΔ).ne') hφ))
  have hSq : (A + B) ^ 2 < (-A + B) ^ 2 := by nlinarith
  have hL : (1 / (6 * γ * Real.sqrt Δ * φ)) * (Real.sin (θ 0) * Real.cos (θ 1) +
      Real.sin (θ 1) * Real.cos (θ 0) + Real.sin (θ 0) * Real.cos (θ 2) +
      Real.sin (θ 2) * Real.cos (θ 0) + Real.sin (θ 1) * Real.cos (θ 2) +
      Real.sin (θ 2) * Real.cos (θ 1)) = (1 / (6 * γ * Real.sqrt Δ * φ)) * (A + B) := by
    dsimp only [A, B, θ]; ring
  have hR : (1 / (6 * φ)) * (-Real.sin (θ 0) * Real.cos (θ 1) / (γ * Real.sqrt Δ) +
      -Real.sin (θ 1) * Real.cos (θ 0) / (γ * Real.sqrt Δ) +
      -Real.sin (θ 0) * Real.cos (θ 2) / (γ * Real.sqrt Δ) +
      Real.sin (θ 2) * Real.cos (θ 0) / (γ * Real.sqrt Δ) +
      -Real.sin (θ 1) * Real.cos (θ 2) / (γ * Real.sqrt Δ) +
      Real.sin (θ 2) * Real.cos (θ 1) / (γ * Real.sqrt Δ)) =
      (1 / (6 * γ * Real.sqrt Δ * φ)) * (-A + B) := by
    dsimp only [A, B, θ]; field_simp [hγ.ne', (Real.sqrt_pos.mpr hΔ).ne', hφ]; ring
  dsimp only [θ] at hL hR; rw [hL, hR, mul_pow, mul_pow]; exact mul_lt_mul_of_pos_left hSq hPref

/-- **Section V on-shell counterexample outside the first quadrant**: with Section V data
`c₀ = -0.13`, `c₁ = -0.12`, `p = ![1000, 2000, 3000]`, `\phi = 1`, `\dot{\phi} = 0`, `P_\Phi = 0`,
and `c₂` solving `C_{\rm eff}^B = 0`, unsigned `Eq. 4.25` strictly disagrees with `Eq. 4.23`. -/
theorem modifiedFriedmannB_unsigned_counterexample {ωBD : ℝ} (hβ : 3 + 2 * ωBD ≠ 0) :
    ∃ z : BianchiIMatterPhaseSpace,
      coordArea 0 z.1 = 1000 ∧ coordArea 1 z.1 = 2000 ∧ coordArea 2 z.1 = 3000 ∧
      coordConn 0 z.1 = -(13 / 100 : ℝ) ∧ coordConn 1 z.1 = -(12 / 100 : ℝ) ∧
      coordPhi z.1 = 1 ∧ coordPiMatterPhi z = 0 ∧
      (bianchiIMatterSymplecticForm one_ne_zero).poissonBracket
        (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD 1 1) z = 0 ∧
      effectiveHamiltonianB ωBD 1 1 z = 0 ∧
      let p := fun i ↦ coordArea i z.1;
      let θ := fun i ↦ muBarB 1 (p 0) (p 1) (p 2) i * coordConn i z.1;
      let ρd := fun i ↦ dirEnergyDensityB 1 1 (θ i); let ρc := criticalDensity 1 1;
      (avgHubbleB 1 1 1 0 (fun i ↦ coordConn i z.1) p + 0 / (2 * 1)) ^ 2 ≠
        ((1 / (6 * 1)) * (Real.sqrt ((1 / 3 : ℝ) * ρd 0 * (1 - ρd 1 / ρc)) +
           Real.sqrt ((1 / 3 : ℝ) * ρd 1 * (1 - ρd 0 / ρc)) +
           Real.sqrt ((1 / 3 : ℝ) * ρd 0 * (1 - ρd 2 / ρc)) +
           Real.sqrt ((1 / 3 : ℝ) * ρd 2 * (1 - ρd 0 / ρc)) +
           Real.sqrt ((1 / 3 : ℝ) * ρd 1 * (1 - ρd 2 / ρc)) +
           Real.sqrt ((1 / 3 : ℝ) * ρd 2 * (1 - ρd 1 / ρc)))) ^ 2 := by
  let p : Fin 3 → ℝ := ![1000, 2000, 3000]
  have hp : ∀ m, 0 < p m := fun m ↦ by fin_cases m <;> norm_num [p]
  let μ := muBarB 1 (p 0) (p 1) (p 2)
  have hμ0_lt : μ 0 < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num [p])
  have hμ1_lt : μ 1 < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num [p])
  have hμ0_pos := muBarB_pos one_pos hp 0; have hμ1_pos := muBarB_pos one_pos hp 1
  have hμ2_pos := muBarB_pos one_pos hp 2
  let θ0 := μ 0 * -(13 / 100 : ℝ); let θ1 := μ 1 * -(12 / 100 : ℝ)
  have hθ0_neg : θ0 < 0 := mul_neg_of_pos_of_neg hμ0_pos (by norm_num)
  have hθ1_neg : θ1 < 0 := mul_neg_of_pos_of_neg hμ1_pos (by norm_num)
  have hθ0_gt : -(1 / 4 : ℝ) < θ0 := by dsimp only [θ0]; nlinarith
  have hθ1_gt : -(1 / 4 : ℝ) < θ1 := by dsimp only [θ1]; nlinarith
  have hPi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hs0 : Real.sin θ0 < 0 := by
    simpa [Real.sin_neg] using neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (neg_pos.mpr hθ0_neg) (by linarith))
  have hs1 : Real.sin θ1 < 0 := by
    simpa [Real.sin_neg] using neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (neg_pos.mpr hθ1_neg) (by linarith))
  have hs0_gt : -(1 / 4 : ℝ) < Real.sin θ0 := by
    have h := Real.abs_sin_le_abs (x := θ0); rw [abs_of_neg hs0, abs_of_neg hθ0_neg] at h; linarith
  have hs1_gt : -(1 / 4 : ℝ) < Real.sin θ1 := by
    have h := Real.abs_sin_le_abs (x := θ1); rw [abs_of_neg hs1, abs_of_neg hθ1_neg] at h; linarith
  let target : ℝ := -(Real.sin θ0 * Real.sin θ1) / (Real.sin θ0 + Real.sin θ1)
  have hT_pos : 0 < target :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos_of_neg_of_neg hs0 hs1)) (add_neg hs0 hs1)
  have hT_lt : target < 1 := by rw [div_lt_iff_of_neg (add_neg hs0 hs1)]; nlinarith
  obtain ⟨θ2, hθ2_mem, hSin2⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    Real.continuous_sin.continuousOn
    (by rw [Real.sin_zero, Real.sin_pi_div_two]; exact ⟨hT_pos.le, hT_lt.le⟩)
  have hθ2_lt : θ2 < Real.pi / 2 := lt_of_le_of_ne hθ2_mem.2 fun h ↦ by
    rw [h, Real.sin_pi_div_two] at hSin2; linarith
  let c : Fin 3 → ℝ := ![-(13 / 100 : ℝ), -(12 / 100 : ℝ), θ2 / μ 2]
  let πφ : ℝ := -(polyTermB 1 c p 0 + polyTermB 1 c p 1 + polyTermB 1 c p 2)
  let pDual : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := ∑ i : Fin 3, p i • EuclideanSpace.proj i
  let z : BianchiIMatterPhaseSpace :=
    (((WithLp.toLp 2 c, pDual), (1, πφ • ContinuousLinearMap.id ℝ ℝ)), (0, 0))
  have hcEq : ∀ i, coordConn i z.1 = c i := fun _ ↦ by simp [z]
  have hpEq : ∀ i, coordArea i z.1 = p i := fun i ↦ by
    simp [z, pDual, EuclideanSpace.basisFun_apply]
  have hφEq : coordPhi z.1 = 1 := by simp [z]
  have hπφEq : coordPiPhi z.1 = πφ := by simp [z]
  have hPΦEq : coordPiMatterPhi z = 0 := by simp [z]
  have hS0 : polyTermB 1 c p 0 + polyTermB 1 c p 1 + polyTermB 1 c p 2 + 1 * πφ * 1 = 0 := by
    dsimp only [πφ]; ring
  refine ⟨z, by simpa [p] using hpEq 0, by simpa [p] using hpEq 1, by simpa [p] using hpEq 2,
    by simpa [c] using hcEq 0, by simpa [c] using hcEq 1, hφEq, hPΦEq, ?_, ?_, ?_⟩
  · have hPhi' := poissonBracket_phi_effectiveHamiltonianB one_pos one_ne_zero hβ
      (by rw [hφEq]; exact one_ne_zero) (fun m ↦ by rw [hpEq]; exact hp m)
    dsimp only at hPhi'; simp only [funext hcEq, funext hpEq, hφEq, hπφEq] at hPhi'
    rw [hPhi', hS0, mul_zero]
  · rw [effectiveHamiltonianB_def]
    simp only [funext hcEq, funext hpEq, hφEq, hπφEq, hPΦEq, one_pow, mul_one,
      zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
    rw [show polyTermB 1 c p 0 + polyTermB 1 c p 1 + polyTermB 1 c p 2 + 1 * πφ = 0 by
      dsimp only [πφ]; ring]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [polyTermB_eq_sqrt_mul_sin one_pos hp 0, polyTermB_eq_sqrt_mul_sin one_pos hp 1,
      polyTermB_eq_sqrt_mul_sin one_pos hp 2]
    have hθ2_c : muBarB 1 (p 0) (p 1) (p 2) 2 * c 2 = θ2 := by
      change μ 2 * (θ2 / μ 2) = θ2; exact mul_div_cancel₀ θ2 hμ2_pos.ne'
    rw [show muBarB 1 (p 0) (p 1) (p 2) 0 * c 0 = θ0 from rfl,
      show muBarB 1 (p 0) (p 1) (p 2) 1 * c 1 = θ1 from rfl, hθ2_c, hSin2]
    have hTri : Real.sin θ0 * Real.sin θ1 + Real.sin θ1 * target + Real.sin θ0 * target = 0 := by
      calc Real.sin θ0 * Real.sin θ1 + Real.sin θ1 * target + Real.sin θ0 * target
          = Real.sin θ0 * Real.sin θ1 -
              Real.sin θ0 * Real.sin θ1 * ((Real.sin θ0 + Real.sin θ1) /
                (Real.sin θ0 + Real.sin θ1)) := by dsimp only [target]; ring
        _ = 0 := by rw [div_self (add_neg hs0 hs1).ne, mul_one, sub_self]
    calc -(1 / 1) * _ = -(Real.sqrt (p 0 * p 1 * p 2 / 1) ^ 2 *
          (Real.sin θ0 * Real.sin θ1 + Real.sin θ1 * target + Real.sin θ0 * target)) := by ring
      _ = 0 := by rw [hTri, mul_zero, neg_zero]
  · intro p' θ ρd ρc
    have hp'Eq : p' = p := funext hpEq; have hc'Eq : (fun i ↦ coordConn i z.1) = c := funext hcEq
    have hθ2_c : μ 2 * c 2 = θ2 := mul_div_cancel₀ θ2 hμ2_pos.ne'
    have hθ0 : θ 0 = θ0 := by dsimp only [θ]; rw [hp'Eq, hcEq 0]; rfl
    have hθ1 : θ 1 = θ1 := by dsimp only [θ]; rw [hp'Eq, hcEq 1]; rfl
    have hθ2 : θ 2 = θ2 := by dsimp only [θ]; rw [hp'Eq, hcEq 2]; exact hθ2_c
    have hCos : ∀ i, 0 < Real.cos (θ i) := fun i ↦ by
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [hθ0]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      · rw [hθ1]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      · rw [hθ2]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2_mem.1], hθ2_lt⟩
    have hMixed := modifiedFriedmannB_unsigned_ne_of_mixed_signs (c := c) one_pos one_pos
      one_ne_zero hp (fun i ↦ by have hi := hCos i; dsimp only [θ] at hi; rwa [hp'Eq, hcEq i] at hi)
      hs0 hs1 (by change 0 < Real.sin (μ 2 * c 2); rw [hθ2_c, hSin2]; exact hT_pos)
    dsimp only at hMixed; dsimp only [ρd, ρc, θ]
    rw [show (fun i ↦ coordConn i z.1) = c from hc'Eq, hp'Eq]
    simpa only [hcEq, hpEq] using hMixed.ne

/-- **Isotropic BD energy density limit**: `\rho_{\rm eff} / \rho_c = \sin^2\theta`. -/
theorem effectiveEnergyDensityB_isotropic_eq {ωBD γ Δ θ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hφ : coordPhi z.1 ≠ 0)
    (hp : ∀ m, 0 < coordArea m z.1) (hH : effectiveHamiltonianB ωBD γ Δ z = 0)
    (hIso : ∀ i, muBarB Δ (coordArea 0 z.1) (coordArea 1 z.1) (coordArea 2 z.1) i *
      coordConn i z.1 = θ) :
    let p := fun m ↦ coordArea m z.1; let φ := coordPhi z.1; let PΦ := coordPiMatterPhi z;
    let φ' := (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z;
    let φdot := φ' / Real.sqrt (p 0 * p 1 * p 2);
    effectiveEnergyDensityB ωBD φ φdot PΦ p / criticalDensity γ Δ = Real.sin θ ^ 2 ∧
      effectiveEnergyDensityB ωBD φ φdot PΦ p = dirEnergyDensityB γ Δ θ := by
  intro p φ PΦ φ' φdot
  have hRatio := effectiveEnergyDensityB_div_criticalDensity_eq hΔ hγ hβ hφ hp hH
  dsimp only at hRatio; rw [hIso 0, hIso 1, hIso 2] at hRatio
  have hSinSq : effectiveEnergyDensityB ωBD φ φdot PΦ p / criticalDensity γ Δ =
      Real.sin θ ^ 2 := by rw [hRatio]; ring
  have hρc := (criticalDensity_pos hγ hΔ).ne'
  refine ⟨hSinSq, ?_⟩
  rw [← div_mul_cancel₀ (effectiveEnergyDensityB ωBD φ φdot PΦ p) hρc, hSinSq,
    ← dirEnergyDensityB_div_criticalDensity hγ hΔ.ne' θ, div_mul_cancel₀ _ hρc]

/-- **Isotropic BD modified Friedmann limit** in trigonometric form. -/
theorem modifiedFriedmannB_isotropic_eq {γ Δ φ φdot θ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hφ : φ ≠ 0) {c p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m)
    (hIso : ∀ i, muBarB Δ (p 0) (p 1) (p 2) i * c i = θ) :
    avgHubbleB γ Δ φ φdot c p + φdot / (2 * φ) =
      1 / (γ * Real.sqrt Δ * φ) * Real.sin θ * Real.cos θ +
        (φdot / (2 * φ)) * (1 - Real.cos θ) ∧
      (avgHubbleB γ Δ φ φdot c p + φdot / (2 * φ)) ^ 2 =
        (1 / (γ * Real.sqrt Δ * φ) * Real.sin θ * Real.cos θ +
          (φdot / (2 * φ)) * (1 - Real.cos θ)) ^ 2 := by
  have hUnsq := modifiedFriedmannB_unsquared_eq (c := c) (φ := φ) (φdot := φdot) hΔ hγ hφ hp
  dsimp only at hUnsq; rw [hIso 0, hIso 1, hIso 2] at hUnsq
  have hId : avgHubbleB γ Δ φ φdot c p + φdot / (2 * φ) =
      1 / (γ * Real.sqrt Δ * φ) * Real.sin θ * Real.cos θ +
        (φdot / (2 * φ)) * (1 - Real.cos θ) := by rw [hUnsq]; ring
  exact ⟨hId, congrArg (· ^ 2) hId⟩

/-- Isotropic BD modified Friedmann equation in terms of `dirEnergyDensityB`
(`0 ≤ sin θ, cos θ`). -/
theorem modifiedFriedmannB_isotropic_firstQuadrant_eq {γ Δ φ φdot θ : ℝ} (hΔ : 0 < Δ)
    (hγ : 0 < γ) (hφ : φ ≠ 0) {c p : Fin 3 → ℝ} (hp : ∀ m, 0 < p m)
    (hIso : ∀ i, muBarB Δ (p 0) (p 1) (p 2) i * c i = θ)
    (hSin : 0 ≤ Real.sin θ) (hCos : 0 ≤ Real.cos θ) :
    let ρeff := dirEnergyDensityB γ Δ θ; let ρc := criticalDensity γ Δ;
    (avgHubbleB γ Δ φ φdot c p + φdot / (2 * φ)) ^ 2 = ((1 / φ) *
      Real.sqrt ((1 / 3 : ℝ) * ρeff * (1 - ρeff / ρc)) +
      (φdot / (2 * φ)) * (1 - Real.sqrt (1 - ρeff / ρc))) ^ 2 := by
  intro ρeff ρc
  have hFQ := modifiedFriedmannB_firstQuadrant_eq (c := c) (p := p) (φ := φ) (φdot := φdot)
    hΔ hγ hφ hp (fun i ↦ by simpa only [hIso i] using And.intro hSin hCos)
  dsimp only at hFQ; rw [hIso 0, hIso 1, hIso 2] at hFQ; rw [hFQ]; congr 1; ring

/-- **Standard isotropic LQC Friedmann limit (`\phi = 1`, `\dot{\phi} = 0`)**:
`H^2 = (1 / 3) \rho (1 - \rho / \rho_c)` across all quadrants (`8\pi G = 1`). -/
theorem modifiedFriedmannB_lqc_isotropic_eq {ωBD γ Δ θ : ℝ} (hΔ : 0 < Δ) (hγ : γ ≠ 0)
    (hβ : 3 + 2 * ωBD ≠ 0) {z : BianchiIMatterPhaseSpace} (hp : ∀ m, 0 < coordArea m z.1)
    (hφ : coordPhi z.1 = 1)
    (hφdot : (bianchiIMatterSymplecticForm hγ).poissonBracket
      (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z = 0)
    (hH : effectiveHamiltonianB ωBD γ Δ z = 0)
    (hIso : ∀ i, muBarB Δ (coordArea 0 z.1) (coordArea 1 z.1) (coordArea 2 z.1) i *
      coordConn i z.1 = θ) :
    let c := fun m ↦ coordConn m z.1; let p := fun m ↦ coordArea m z.1;
    let ρ := coordPiMatterPhi z ^ 2 / (2 * p 0 * p 1 * p 2);
    avgHubbleB γ Δ 1 0 c p ^ 2 = (1 / 3 : ℝ) * ρ * (1 - ρ / criticalDensity γ Δ) := by
  intro c p ρ
  have hFr := (modifiedFriedmannB_isotropic_eq (φ := 1) (φdot := 0) hΔ hγ one_ne_zero hp hIso).2
  have hDens := effectiveEnergyDensityB_isotropic_eq hΔ hγ hβ (by rw [hφ]; exact one_ne_zero)
    hp hH hIso
  dsimp only at hDens
  have hEff : effectiveEnergyDensityB ωBD (coordPhi z.1)
      ((bianchiIMatterSymplecticForm hγ).poissonBracket
        (fun w : BianchiIMatterPhaseSpace ↦ coordPhi w.1) (effectiveHamiltonianB ωBD γ Δ) z /
        Real.sqrt (p 0 * p 1 * p 2)) (coordPiMatterPhi z) p = ρ := by
    rw [effectiveEnergyDensityB_def, hφ, hφdot, zero_div]; ring
  rw [hEff] at hDens
  have hCosSq : Real.cos θ ^ 2 = 1 - ρ / criticalDensity γ Δ := by
    rw [hDens.1]; linarith [Real.sin_sq_add_cos_sq θ]
  have hρc := (criticalDensity_pos hγ hΔ).ne'
  have hρ : ρ = Real.sin θ ^ 2 * criticalDensity γ Δ := by rw [← div_mul_cancel₀ ρ hρc, hDens.1]
  calc avgHubbleB γ Δ 1 0 c p ^ 2 = (avgHubbleB γ Δ 1 0 c p + 0 / (2 * 1)) ^ 2 := by ring
    _ = (1 / (γ * Real.sqrt Δ * 1) * Real.sin θ * Real.cos θ +
          (0 / (2 * 1)) * (1 - Real.cos θ)) ^ 2 := hFr
    _ = Real.sin θ ^ 2 * Real.cos θ ^ 2 / (γ ^ 2 * Δ) := by
          simp only [zero_div, zero_mul, add_zero, mul_one]
          rw [mul_pow, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hΔ.le]; ring
    _ = (1 / 3 : ℝ) * (Real.sin θ ^ 2 * criticalDensity γ Δ) * (1 - ρ / criticalDensity γ Δ) := by
          rw [hCosSq, criticalDensity_def]; field_simp [hγ, hΔ.ne']
    _ = (1 / 3 : ℝ) * ρ * (1 - ρ / criticalDensity γ Δ) := by rw [← hρ]

end Papers.arxiv_2309_01080
