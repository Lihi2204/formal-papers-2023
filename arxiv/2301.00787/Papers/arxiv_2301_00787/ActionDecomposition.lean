module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import Papers.arxiv_2301_00787.Action4D

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# 3+1 Decomposition of the Linearized Einstein-Chern-Simons Action and Gateaux Variation

Formalizes the 3+1 decomposition of the covariant linearized Einstein-Chern-Simons action `S[h]`
into `ehLagDensity4`, `csLagDensity4`, `lagDensity4`, and `action3Plus1`, proves exact equivalence
`2 * action4D Ω h = action3Plus1 (muOf Ω) h`, and derives the Gateaux variation
`hasDerivAt_action3Plus1` yielding `eomTensor4D` under standard Lean axioms.

## Main declarations

- `spatialTrace4`, `trace4S_eq_neg_add_spatialTrace4`: spatial trace `∑ i, h_{ii}` and 3+1 trace
  decomposition `h^μ{}_μ = -h_{00} + ∑ i, h_{ii}`.
- `ehLagDensity4`, `csLagDensity4`, `lagDensity4`, `action3Plus1`: 3+1 Lagrangian density
  `L_{(4)}` and action `∫ L_{(4)} d⁴x`.
- `ehLagDensity4_eq_ip4_and_integrable`, `csLagDensity4_eq_ip4_and_integrable`: integrability and
  spacetime `L²` inner-product reductions of `ehLagDensity4` and `csLagDensity4`.
- `integral_einstein4_eq_neg_ehLagDensity4`, `integral_cotton4_eq_neg_csLagDensity4`,
  `two_mul_action4D_eq_action3Plus1`: exact equivalence `2 * S[h] = ∫ L_{(4)} d⁴x`.
- `hasDerivAt_action3Plus1`: Gateaux variation of `action3Plus1 μ`.

## Source correspondence

- `arXiv:2301.00787v1`, Section II, eqs. (4)-(5) and eq. (66).
- In `arXiv:2301.00787v1`, eq. (66) omits the `(μ ↔ ν)` symmetrization of the linearized Cotton
  term with prefactor `1/μ` (dropping a factor of `2` relative to `2 • (G^{lin} + C^{lin})`) and
  writes `ε^{0μλγ}` for `ε_0{}^{μλγ}` (`eps04`). `hasDerivAt_action3Plus1` expresses the exact
  Gateaux variation via `eomTensor4D`.
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section Decomposition3Plus1

/-- Spatial trace `∑ i, h_{ii}` of a 4D Schwartz tensor field. -/
def spatialTrace4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : 𝓢(Spacetime4, ℝ) :=
  ∑ i : Fin 3, h i.succ i.succ

theorem spatialTrace4_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    spatialTrace4 h = ∑ i : Fin 3, h i.succ i.succ := by rw [spatialTrace4]

@[simp] theorem spatialTrace4_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    spatialTrace4 h x = ∑ i : Fin 3, h i.succ i.succ x := by
  rw [spatialTrace4_def]; simp

/-- Decomposition `h^μ{}_μ = -h_{00} + ∑ i, h_{ii}` of the 4D Minkowski trace. -/
theorem trace4S_eq_neg_add_spatialTrace4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    trace4S h = -h 0 0 + spatialTrace4 h := by
  rw [trace4S_def, spatialTrace4_def]; exact sum_etaSign_smul fun μ ↦ h μ μ

/-- Einstein-Hilbert part of the 3+1 Lagrangian density `L_{(4)}`. -/
def ehLagDensity4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      sd4 0 (h i.succ j.succ) x * sd4 0 (h i.succ j.succ) x -
    ∑ i : Fin 3, ∑ j : Fin 3, sd4 j.succ (h 0 i.succ) x * sd4 j.succ (-h 0 i.succ) x -
    (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      sd4 k.succ (h i.succ j.succ) x * sd4 k.succ (h i.succ j.succ) x -
    (1 / 2 : ℝ) * (∑ i : Fin 3, sd4 0 (h i.succ i.succ) x) *
      (∑ j : Fin 3, sd4 0 (h j.succ j.succ) x) +
    ∑ j : Fin 3, sd4 j.succ (-h 0 0) x * (∑ i : Fin 3, sd4 j.succ (h i.succ i.succ) x) +
    (1 / 2 : ℝ) * ∑ k : Fin 3, (∑ i : Fin 3, sd4 k.succ (h i.succ i.succ) x) *
      (∑ j : Fin 3, sd4 k.succ (h j.succ j.succ) x) -
    2 * ∑ i : Fin 3, sd4 i.succ (-h 0 i.succ) x * (∑ j : Fin 3, sd4 0 (h j.succ j.succ) x) -
    ∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (-h 0 0) x * sd4 j.succ (h i.succ j.succ) x -
    ∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (h i.succ j.succ) x *
      (∑ k : Fin 3, sd4 j.succ (h k.succ k.succ) x) +
    2 * ∑ i : Fin 3, ∑ j : Fin 3, sd4 j.succ (-h 0 i.succ) x * sd4 0 (h i.succ j.succ) x +
    (∑ i : Fin 3, sd4 i.succ (h i.succ 0) x) * (∑ j : Fin 3, sd4 j.succ (-h 0 j.succ) x) +
    ∑ i : Fin 3, (∑ k : Fin 3, sd4 k.succ (h k.succ i.succ) x) *
      (∑ j : Fin 3, sd4 j.succ (h i.succ j.succ) x)

theorem ehLagDensity4_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    ehLagDensity4 h x =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          sd4 0 (h i.succ j.succ) x * sd4 0 (h i.succ j.succ) x -
        ∑ i : Fin 3, ∑ j : Fin 3, sd4 j.succ (h 0 i.succ) x * sd4 j.succ (-h 0 i.succ) x -
        (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          sd4 k.succ (h i.succ j.succ) x * sd4 k.succ (h i.succ j.succ) x -
        (1 / 2 : ℝ) * (∑ i : Fin 3, sd4 0 (h i.succ i.succ) x) *
          (∑ j : Fin 3, sd4 0 (h j.succ j.succ) x) +
        ∑ j : Fin 3, sd4 j.succ (-h 0 0) x * (∑ i : Fin 3, sd4 j.succ (h i.succ i.succ) x) +
        (1 / 2 : ℝ) * ∑ k : Fin 3, (∑ i : Fin 3, sd4 k.succ (h i.succ i.succ) x) *
          (∑ j : Fin 3, sd4 k.succ (h j.succ j.succ) x) -
        2 * ∑ i : Fin 3, sd4 i.succ (-h 0 i.succ) x * (∑ j : Fin 3, sd4 0 (h j.succ j.succ) x) -
        ∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (-h 0 0) x * sd4 j.succ (h i.succ j.succ) x -
        ∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (h i.succ j.succ) x *
          (∑ k : Fin 3, sd4 j.succ (h k.succ k.succ) x) +
        2 * ∑ i : Fin 3, ∑ j : Fin 3, sd4 j.succ (-h 0 i.succ) x * sd4 0 (h i.succ j.succ) x +
        (∑ i : Fin 3, sd4 i.succ (h i.succ 0) x) * (∑ j : Fin 3, sd4 j.succ (-h 0 j.succ) x) +
        ∑ i : Fin 3, (∑ k : Fin 3, sd4 k.succ (h k.succ i.succ) x) *
          (∑ j : Fin 3, sd4 j.succ (h i.succ j.succ) x) := by
  rw [ehLagDensity4]

/-- Chern-Simons bracket in the 3+1 Lagrangian density `L_{(4)}` (coefficient of `1/μ`). -/
def csLagDensity4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
    (-(∑ l : Fin 3, sd4 0 (sd4 0 (h l.succ i.succ)) x * sd4 j.succ (h l.succ k.succ) x) +
      2 * ∑ l : Fin 3, sd4 0 (h l.succ i.succ) x * sd4 j.succ (sd4 l.succ (-h 0 k.succ)) x +
      ∑ l : Fin 3, ∑ m : Fin 3, sd4 l.succ (h m.succ i.succ) x *
        sd4 m.succ (sd4 j.succ (h l.succ k.succ)) x +
      slap4Spatial (-h 0 i.succ) x * sd4 j.succ (h 0 k.succ) x +
      ∑ m : Fin 3, slap4Spatial (h m.succ i.succ) x * sd4 j.succ (h m.succ k.succ) x)

theorem csLagDensity4_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    csLagDensity4 h x =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        (-(∑ l : Fin 3, sd4 0 (sd4 0 (h l.succ i.succ)) x * sd4 j.succ (h l.succ k.succ) x) +
          2 * ∑ l : Fin 3, sd4 0 (h l.succ i.succ) x * sd4 j.succ (sd4 l.succ (-h 0 k.succ)) x +
          ∑ l : Fin 3, ∑ m : Fin 3, sd4 l.succ (h m.succ i.succ) x *
            sd4 m.succ (sd4 j.succ (h l.succ k.succ)) x +
          slap4Spatial (-h 0 i.succ) x * sd4 j.succ (h 0 k.succ) x +
          ∑ m : Fin 3, slap4Spatial (h m.succ i.succ) x * sd4 j.succ (h m.succ k.succ) x) := by
  rw [csLagDensity4]

/-- 3+1 Lagrangian density `L_{(4)}` of the linearized Einstein-Chern-Simons theory. -/
def lagDensity4 (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) : ℝ :=
  ehLagDensity4 h x + (1 / μ) * csLagDensity4 h x

theorem lagDensity4_def (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    lagDensity4 μ h x = ehLagDensity4 h x + (1 / μ) * csLagDensity4 h x := by rw [lagDensity4]

/-- 3+1 action functional `∫ L_{(4)} d⁴x`. -/
def action3Plus1 (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : ℝ :=
  ∫ x : Spacetime4, lagDensity4 μ h x

theorem action3Plus1_def (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    action3Plus1 μ h = ∫ x : Spacetime4, lagDensity4 μ h x := by rw [action3Plus1]

/-- Integrability of `ehLagDensity4 h` and its reduction to spacetime `L²` pairings `ip4`. -/
theorem ehLagDensity4_eq_ip4_and_integrable (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hsymm : ∀ μ ν, h μ ν = h ν μ) :
    MeasureTheory.Integrable (ehLagDensity4 h) ∧
    ∫ x : Spacetime4, ehLagDensity4 h x =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 0 (h i.succ j.succ)) (sd4 0 (h i.succ j.succ)) +
      ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 j.succ (h 0 i.succ)) (sd4 j.succ (h 0 i.succ)) -
      (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 k.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ j.succ)) -
      (1 / 2 : ℝ) * ip4 (sd4 0 (spatialTrace4 h)) (sd4 0 (spatialTrace4 h)) -
      ∑ j : Fin 3, ip4 (sd4 j.succ (h 0 0)) (sd4 j.succ (spatialTrace4 h)) +
      (1 / 2 : ℝ) * ∑ k : Fin 3,
        ip4 (sd4 k.succ (spatialTrace4 h)) (sd4 k.succ (spatialTrace4 h)) +
      2 * ∑ i : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 0 (spatialTrace4 h)) +
      ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h 0 0)) (sd4 j.succ (h i.succ j.succ)) -
      ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 i.succ (h i.succ j.succ)) (sd4 j.succ (spatialTrace4 h)) -
      2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 j.succ (h 0 i.succ)) (sd4 0 (h i.succ j.succ)) -
      ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 j.succ (h 0 j.succ)) +
      ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 k.succ (h k.succ i.succ)) (sd4 j.succ (h i.succ j.succ)) := by
  let f1 x := (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
    sd4 0 (h i.succ j.succ) x * sd4 0 (h i.succ j.succ) x
  let f2 x := ∑ i : Fin 3, ∑ j : Fin 3, sd4 j.succ (h 0 i.succ) x * sd4 j.succ (h 0 i.succ) x
  let f3 x := (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
    sd4 k.succ (h i.succ j.succ) x * sd4 k.succ (h i.succ j.succ) x
  let f4 x := (1 / 2 : ℝ) * (sd4 0 (spatialTrace4 h) x * sd4 0 (spatialTrace4 h) x)
  let f5 x := ∑ j : Fin 3, sd4 j.succ (h 0 0) x * sd4 j.succ (spatialTrace4 h) x
  let f6 x :=
    (1 / 2 : ℝ) * ∑ k : Fin 3, sd4 k.succ (spatialTrace4 h) x * sd4 k.succ (spatialTrace4 h) x
  let f7 x := 2 * ∑ i : Fin 3, sd4 i.succ (h 0 i.succ) x * sd4 0 (spatialTrace4 h) x
  let f8 x := ∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (h 0 0) x * sd4 j.succ (h i.succ j.succ) x
  let f9 x :=
    ∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (h i.succ j.succ) x * sd4 j.succ (spatialTrace4 h) x
  let f10 x := 2 * ∑ i : Fin 3, ∑ j : Fin 3, sd4 j.succ (h 0 i.succ) x * sd4 0 (h i.succ j.succ) x
  let f11 x := ∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (h 0 i.succ) x * sd4 j.succ (h 0 j.succ) x
  let f12 x := ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
    sd4 k.succ (h k.succ i.succ) x * sd4 j.succ (h i.succ j.succ) x
  have hst (μ : Fin 4) (x : Spacetime4) :
      ∑ i : Fin 3, sd4 μ (h i.succ i.succ) x = sd4 μ (spatialTrace4 h) x := by
    rw [spatialTrace4_def]; simp
  have hprod (a b : Fin 3 → ℝ) : (∑ i : Fin 3, a i) * (∑ j : Fin 3, b j) =
      ∑ i : Fin 3, ∑ j : Fin 3, a i * b j := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have heq : ehLagDensity4 h = fun x ↦
      f1 x + f2 x - f3 x - f4 x - f5 x + f6 x + f7 x + f8 x - f9 x - f10 x - f11 x + f12 x := by
    ext x
    simp only [ehLagDensity4_def, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, hst,
      map_neg, neg_apply, hsymm _ 0, hprod, mul_neg, neg_mul, sub_neg_eq_add,
      Finset.sum_neg_distrib]
    ring
  have i1 := (integrable_ip4_sum₂ (fun i j : Fin 3 ↦ sd4 0 (h i.succ j.succ))
    (fun i j ↦ sd4 0 (h i.succ j.succ))).const_mul (1 / 2 : ℝ)
  have i2 := integrable_ip4_sum₂ (fun i j : Fin 3 ↦ sd4 j.succ (h 0 i.succ))
    (fun i j ↦ sd4 j.succ (h 0 i.succ))
  have i3 := (integrable_ip4_sum₃ (fun k i j : Fin 3 ↦ sd4 k.succ (h i.succ j.succ))
    (fun k i j ↦ sd4 k.succ (h i.succ j.succ))).const_mul (1 / 2 : ℝ)
  have i4 := (integrable_schwartz4_mul (sd4 0 (spatialTrace4 h))
    (sd4 0 (spatialTrace4 h))).const_mul (1 / 2 : ℝ)
  have i5 := integrable_ip4_sum₁ (fun j : Fin 3 ↦ sd4 j.succ (h 0 0))
    (fun j ↦ sd4 j.succ (spatialTrace4 h))
  have i6 := (integrable_ip4_sum₁ (fun k : Fin 3 ↦ sd4 k.succ (spatialTrace4 h))
    (fun k ↦ sd4 k.succ (spatialTrace4 h))).const_mul (1 / 2 : ℝ)
  have i7 := (integrable_ip4_sum₁ (fun i : Fin 3 ↦ sd4 i.succ (h 0 i.succ))
    (fun _ ↦ sd4 0 (spatialTrace4 h))).const_mul 2
  have i8 := integrable_ip4_sum₂ (fun i _ : Fin 3 ↦ sd4 i.succ (h 0 0))
    (fun i j ↦ sd4 j.succ (h i.succ j.succ))
  have i9 := integrable_ip4_sum₂ (fun i j : Fin 3 ↦ sd4 i.succ (h i.succ j.succ))
    (fun _ j ↦ sd4 j.succ (spatialTrace4 h))
  have i10 := (integrable_ip4_sum₂ (fun i j : Fin 3 ↦ sd4 j.succ (h 0 i.succ))
    (fun i j ↦ sd4 0 (h i.succ j.succ))).const_mul 2
  have i11 := integrable_ip4_sum₂ (fun i _ : Fin 3 ↦ sd4 i.succ (h 0 i.succ))
    (fun _ j ↦ sd4 j.succ (h 0 j.succ))
  have i12 := integrable_ip4_sum₃ (fun i k _ : Fin 3 ↦ sd4 k.succ (h k.succ i.succ))
    (fun i _ j ↦ sd4 j.succ (h i.succ j.succ))
  have h2 := int_add_pt i1 i2; have h3 := int_sub_pt h2 i3; have h4 := int_sub_pt h3 i4
  have h5 := int_sub_pt h4 i5; have h6 := int_add_pt h5 i6; have h7 := int_add_pt h6 i7
  have h8 := int_add_pt h7 i8; have h9 := int_sub_pt h8 i9; have h10 := int_sub_pt h9 i10
  have h11 := int_sub_pt h10 i11; have h12 := int_add_pt h11 i12
  refine ⟨heq ▸ h12, ?_⟩
  rw [heq, integral_add_fun h11 i12, integral_sub_fun h10 i11, integral_sub_fun h9 i10,
    integral_sub_fun h8 i9, integral_add_fun h7 i8, integral_add_fun h6 i7,
    integral_add_fun h5 i6, integral_sub_fun h4 i5, integral_sub_fun h3 i4,
    integral_sub_fun h2 i3, integral_add_fun i1 i2]
  simp only [MeasureTheory.integral_const_mul, integral_ip4_sum₁, integral_ip4_sum₂,
    integral_ip4_sum₃, ← ip4_def]

/-- Integrability of `csLagDensity4 h` and its reduction to spacetime `L²` pairings `ip4`. -/
theorem csLagDensity4_eq_ip4_and_integrable (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    MeasureTheory.Integrable (csLagDensity4 h) ∧
    ∫ x : Spacetime4, csLagDensity4 h x =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        (-(∑ l : Fin 3,
            ip4 (sd4 0 (sd4 0 (h l.succ i.succ))) (sd4 j.succ (h l.succ k.succ))) -
          2 * (∑ l : Fin 3,
            ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ)))) +
          (∑ l : Fin 3, ∑ m : Fin 3,
            ip4 (sd4 l.succ (h m.succ i.succ)) (sd4 m.succ (sd4 j.succ (h l.succ k.succ)))) -
          ip4 (slap4Spatial (h 0 i.succ)) (sd4 j.succ (h 0 k.succ)) +
          (∑ m : Fin 3,
            ip4 (slap4Spatial (h m.succ i.succ)) (sd4 j.succ (h m.succ k.succ)))) := by
  let t (i j k : Fin 3) (x : Spacetime4) : ℝ := eps3 i j k *
    (-(∑ l : Fin 3, sd4 0 (sd4 0 (h l.succ i.succ)) x * sd4 j.succ (h l.succ k.succ) x) -
      2 * ∑ l : Fin 3, sd4 0 (h l.succ i.succ) x * sd4 j.succ (sd4 l.succ (h 0 k.succ)) x +
      ∑ l : Fin 3, ∑ m : Fin 3,
        sd4 l.succ (h m.succ i.succ) x * sd4 m.succ (sd4 j.succ (h l.succ k.succ)) x -
      slap4Spatial (h 0 i.succ) x * sd4 j.succ (h 0 k.succ) x +
      ∑ m : Fin 3, slap4Spatial (h m.succ i.succ) x * sd4 j.succ (h m.succ k.succ) x)
  have heq : csLagDensity4 h = fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, t i j k x := by
    ext x; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [t, map_neg, neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have j1 (i j k : Fin 3) : MeasureTheory.Integrable (fun x ↦
      -(∑ l : Fin 3, sd4 0 (sd4 0 (h l.succ i.succ)) x * sd4 j.succ (h l.succ k.succ) x)) :=
    (integrable_ip4_sum₁ (fun l : Fin 3 ↦ sd4 0 (sd4 0 (h l.succ i.succ)))
      (fun l ↦ sd4 j.succ (h l.succ k.succ))).neg
  have j2 (i j k : Fin 3) := (integrable_ip4_sum₁ (fun l : Fin 3 ↦ sd4 0 (h l.succ i.succ))
    (fun l ↦ sd4 j.succ (sd4 l.succ (h 0 k.succ)))).const_mul 2
  have j3 (i j k : Fin 3) := integrable_ip4_sum₂
    (fun l m : Fin 3 ↦ sd4 l.succ (h m.succ i.succ))
    (fun l m ↦ sd4 m.succ (sd4 j.succ (h l.succ k.succ)))
  have j4 (i j k : Fin 3) :=
    integrable_schwartz4_mul (slap4Spatial (h 0 i.succ)) (sd4 j.succ (h 0 k.succ))
  have j5 (i j k : Fin 3) := integrable_ip4_sum₁
    (fun m : Fin 3 ↦ slap4Spatial (h m.succ i.succ)) (fun m ↦ sd4 j.succ (h m.succ k.succ))
  have it (i j k : Fin 3) : MeasureTheory.Integrable (t i j k) :=
    ((((j1 i j k).sub (j2 i j k)).add (j3 i j k)).sub (j4 i j k)).add (j5 i j k) |>.const_mul _
  refine ⟨heq ▸ integrable_sum3 it, ?_⟩
  rw [heq, integral_sum3 it]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have k2 := int_sub_pt (j1 i j k) (j2 i j k)
  have k3 := int_add_pt k2 (j3 i j k); have k4 := int_sub_pt k3 (j4 i j k)
  simp only [t, MeasureTheory.integral_const_mul]; congr 1
  rw [integral_add_fun k4 (j5 i j k), integral_sub_fun k3 (j4 i j k),
    integral_add_fun k2 (j3 i j k), integral_sub_fun (j1 i j k) (j2 i j k)]
  simp only [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul, integral_ip4_sum₁,
    integral_ip4_sum₂, ← ip4_def]

/-- Equivalence between the negated 4D Einstein pairing and `∫ ehLagDensity4 h d⁴x`. -/
theorem integral_einstein4_eq_neg_ehLagDensity4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hsymm : ∀ μ ν, h μ ν = h ν μ) :
    -∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * ip4 (h μ ν) (linEinstein4 h μ ν) =
      ∫ x : Spacetime4, ehLagDensity4 h x := by
  rw [sum_ip4_linEinstein4_eq_einsteinBilin h h hsymm,
    (ehLagDensity4_eq_ip4_and_integrable h hsymm).2, einsteinBilin_def]
  have hA : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
      etaSign μ * etaSign ν * etaSign α * ip4 (sd4 α (h μ ν)) (sd4 α (h μ ν)) =
      (-ip4 (sd4 0 (h 0 0)) (sd4 0 (h 0 0)) +
        ∑ k : Fin 3, ip4 (sd4 k.succ (h 0 0)) (sd4 k.succ (h 0 0))) -
      2 * (-∑ i : Fin 3, ip4 (sd4 0 (h 0 i.succ)) (sd4 0 (h 0 i.succ)) +
        ∑ k : Fin 3, ∑ i : Fin 3, ip4 (sd4 k.succ (h 0 i.succ)) (sd4 k.succ (h 0 i.succ))) +
      (-∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 0 (h i.succ j.succ)) (sd4 0 (h i.succ j.succ)) +
        ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          ip4 (sd4 k.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ j.succ))) := by
    have hf (μ ν : Fin 4) : ∑ α : Fin 4,
        etaSign μ * etaSign ν * etaSign α * ip4 (sd4 α (h μ ν)) (sd4 α (h μ ν)) =
        etaSign μ * etaSign ν * (-ip4 (sd4 0 (h μ ν)) (sd4 0 (h μ ν)) +
          ∑ k : Fin 3, ip4 (sd4 k.succ (h μ ν)) (sd4 k.succ (h μ ν))) := by
      rw [← sum_etaSign_mul fun α ↦ ip4 (sd4 α (h μ ν)) (sd4 α (h μ ν)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    simp_rw [hf]
    simp only [Fin.sum_univ_succ (n := 3), etaSign_zero, etaSign_succ, neg_one_mul, neg_neg,
      one_mul, mul_neg, mul_add, fun i : Fin 3 ↦ hsymm i.succ 0,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun (i k : Fin 3) ↦
      ip4 (sd4 k.succ (h 0 i.succ)) (sd4 k.succ (h 0 i.succ)))]
    simp_rw [Finset.sum_comm (f := fun (j k : Fin 3) ↦
      ip4 (sd4 k.succ (h _ j.succ)) (sd4 k.succ (h _ j.succ)))]
    rw [Finset.sum_comm (f := fun (i k : Fin 3) ↦
      ∑ j : Fin 3, ip4 (sd4 k.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ j.succ)))]
    ring
  have htr : ∑ α : Fin 4, etaSign α * ip4 (sd4 α (trace4S h)) (sd4 α (trace4S h)) =
      -(ip4 (sd4 0 (h 0 0)) (sd4 0 (h 0 0)) -
        2 * ip4 (sd4 0 (h 0 0)) (sd4 0 (spatialTrace4 h)) +
        ip4 (sd4 0 (spatialTrace4 h)) (sd4 0 (spatialTrace4 h))) +
      (∑ k : Fin 3, ip4 (sd4 k.succ (h 0 0)) (sd4 k.succ (h 0 0)) -
        2 * ∑ k : Fin 3, ip4 (sd4 k.succ (h 0 0)) (sd4 k.succ (spatialTrace4 h)) +
        ∑ k : Fin 3, ip4 (sd4 k.succ (spatialTrace4 h)) (sd4 k.succ (spatialTrace4 h))) := by
    rw [sum_etaSign_mul]
    simp only [trace4S_eq_neg_add_spatialTrace4, map_add, map_neg, ip4_add_left, ip4_add_right,
      ip4_neg_left, ip4_neg_right, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [ip4_comm (sd4 0 (spatialTrace4 h))]
    simp_rw [ip4_comm (sd4 _ (spatialTrace4 h)) (sd4 _ (h 0 0))]; ring
  have hC : ∑ ν : Fin 4, etaSign ν * ip4 (div4S h ν) (div4S h ν) =
      -(ip4 (sd4 0 (h 0 0)) (sd4 0 (h 0 0)) -
        2 * ∑ i : Fin 3, ip4 (sd4 0 (h 0 0)) (sd4 i.succ (h 0 i.succ)) +
        ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 j.succ (h 0 j.succ))) +
      (∑ i : Fin 3, ip4 (sd4 0 (h 0 i.succ)) (sd4 0 (h 0 i.succ)) -
        2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 0 (h 0 i.succ)) (sd4 j.succ (h i.succ j.succ)) +
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
          ip4 (sd4 k.succ (h k.succ i.succ)) (sd4 j.succ (h i.succ j.succ))) := by
    rw [sum_etaSign_mul, div4S_zero hsymm]; simp_rw [div4S_succ hsymm]
    simp only [ip4_add_left, ip4_add_right, ip4_neg_left, ip4_neg_right, ip4_sum_left,
      ip4_sum_right, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    simp_rw [fun i : Fin 3 ↦ ip4_comm (sd4 i.succ (h 0 i.succ)) (sd4 0 (h 0 0)),
      fun i j : Fin 3 ↦ ip4_comm (sd4 j.succ (h i.succ j.succ)) (sd4 0 (h 0 i.succ))]
    have hc3 : ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 j.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ k.succ)) =
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
          ip4 (sd4 k.succ (h k.succ i.succ)) (sd4 j.succ (h i.succ j.succ)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [ip4_comm, hsymm i.succ k.succ]
    rw [hc3, Finset.sum_comm (f := fun (j i : Fin 3) ↦
      ip4 (sd4 i.succ (h 0 i.succ)) (sd4 j.succ (h 0 j.succ)))]; ring
  have hD : ∑ α : Fin 4, etaSign α *
      (ip4 (div4S h α) (sd4 α (trace4S h)) + ip4 (sd4 α (trace4S h)) (div4S h α)) =
      2 * (-(ip4 (sd4 0 (h 0 0)) (sd4 0 (h 0 0)) -
        ip4 (sd4 0 (h 0 0)) (sd4 0 (spatialTrace4 h)) -
        ∑ i : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 0 (h 0 0)) +
        ∑ i : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 0 (spatialTrace4 h))) +
      (∑ i : Fin 3, ip4 (sd4 0 (h 0 i.succ)) (sd4 i.succ (h 0 0)) -
        ∑ i : Fin 3, ip4 (sd4 0 (h 0 i.succ)) (sd4 i.succ (spatialTrace4 h)) -
        ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 j.succ (h i.succ j.succ)) (sd4 i.succ (h 0 0)) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ip4 (sd4 j.succ (h i.succ j.succ)) (sd4 i.succ (spatialTrace4 h)))) := by
    have hcm (α : Fin 4) : etaSign α * (ip4 (div4S h α) (sd4 α (trace4S h)) +
        ip4 (sd4 α (trace4S h)) (div4S h α)) =
        2 * (etaSign α * ip4 (div4S h α) (sd4 α (trace4S h))) := by
      rw [ip4_comm (sd4 α (trace4S h))]; ring
    simp_rw [hcm, ← Finset.mul_sum]; congr 1
    rw [sum_etaSign_mul, div4S_zero hsymm]; simp_rw [div4S_succ hsymm]
    simp only [trace4S_eq_neg_add_spatialTrace4, map_add, map_neg, ip4_add_left, ip4_add_right,
      ip4_neg_left, ip4_neg_right, ip4_sum_left, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  rw [hA, htr, hC, hD]
  simp_rw [fun i : Fin 3 ↦ ip4_comm (sd4 i.succ (h 0 i.succ)) (sd4 0 (h 0 0)),
    fun i j : Fin 3 ↦ ip4_comm (sd4 j.succ (h i.succ j.succ)) (sd4 i.succ (h 0 0)),
    fun i : Fin 3 ↦ (ip4_sd4_sd4_swap 0 i.succ (h 0 0) (h 0 i.succ)).trans (ip4_comm _ _),
    fun i : Fin 3 ↦ ip4_sd4_sd4_swap 0 i.succ (h 0 i.succ) (spatialTrace4 h),
    fun i j : Fin 3 ↦ ip4_sd4_sd4_swap 0 j.succ (h 0 i.succ) (h i.succ j.succ)]
  have htr3 : ∑ i : Fin 3, ∑ j : Fin 3,
      ip4 (sd4 j.succ (h i.succ j.succ)) (sd4 i.succ (spatialTrace4 h)) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 i.succ (h i.succ j.succ)) (sd4 j.succ (spatialTrace4 h)) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hsymm j.succ i.succ])
  rw [htr3, Finset.sum_comm (f := fun (k i : Fin 3) ↦
    ip4 (sd4 k.succ (h 0 i.succ)) (sd4 k.succ (h 0 i.succ)))]; ring

/-- Equivalence between the negated 4D Cotton pairing and `(1 / muOf Ω) * ∫ csLagDensity4 h`. -/
theorem integral_cotton4_eq_neg_csLagDensity4 (Ω : ℝ)
    (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (hsymm : ∀ μ ν, h μ ν = h ν μ) :
    -∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * ip4 (h μ ν) (linCotton4 Ω h μ ν) =
      (1 / muOf Ω) * ∫ x : Spacetime4, csLagDensity4 h x := by
  rw [sum_ip4_linCotton4_eq Ω h h hsymm, (csLagDensity4_eq_ip4_and_integrable h).2, muOf_apply]
  have hcoef : -(-(1 / (2 * Ω))) = 1 / (2 * Ω) := by ring
  rw [← neg_mul, hcoef]; congr 1
  have hsplit (i j k : Fin 3) : ∑ ν : Fin 4, etaSign ν *
      ip4 (h i.succ ν) (sd4 j.succ (sbox4 (h k.succ ν) - sd4 ν (div4S h k.succ))) =
      (-ip4 (h 0 i.succ) (sd4 j.succ (sbox4 (h 0 k.succ) - sd4 0 (div4S h k.succ)))) +
      ∑ l : Fin 3, ip4 (h l.succ i.succ)
        (sd4 j.succ (sbox4 (h l.succ k.succ) - sd4 l.succ (div4S h k.succ))) := by
    rw [sum_etaSign_mul]; simp only [hsymm i.succ 0, hsymm k.succ 0]
    refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [hsymm i.succ l.succ, hsymm k.succ l.succ]
  have hdiv_s (k : Fin 3) :
      div4S h k.succ = -sd4 0 (h 0 k.succ) + ∑ l : Fin 3, sd4 l.succ (h l.succ k.succ) := by
    rw [div4S_def]; exact sum_etaSign_smul fun μ ↦ sd4 μ (h μ k.succ)
  have ht0_eq (i j k : Fin 3) :
      -ip4 (h 0 i.succ) (sd4 j.succ (sbox4 (h 0 k.succ) - sd4 0 (div4S h k.succ))) =
      -ip4 (slap4Spatial (h 0 i.succ)) (sd4 j.succ (h 0 k.succ)) +
        ∑ l : Fin 3, ip4 (sd4 0 (h l.succ k.succ)) (sd4 j.succ (sd4 l.succ (h 0 i.succ))) := by
    have hcancel : sbox4 (h 0 k.succ) - sd4 0 (div4S h k.succ) =
        slap4Spatial (h 0 k.succ) - ∑ l : Fin 3, sd4 0 (sd4 l.succ (h l.succ k.succ)) := by
      rw [sbox4_eq_neg_sd4_add_slap4Spatial, hdiv_s k]; simp only [map_add, map_neg, map_sum]; abel
    rw [hcancel, map_sub, map_sum, ip4_sub_right, ip4_sum_right, sd4_slap4Spatial,
      ip4_slap4Spatial_right]
    have hs1 (l : Fin 3) : ip4 (h 0 i.succ) (sd4 j.succ (sd4 0 (sd4 l.succ (h l.succ k.succ)))) =
        ip4 (sd4 0 (h l.succ k.succ)) (sd4 j.succ (sd4 l.succ (h 0 i.succ))) := by
      rw [sd4_comm 0 l.succ, ip4_sd4_right, ip4_sd4_right, neg_neg, sd4_comm l.succ j.succ,
        ip4_comm]
    simp_rw [hs1]; ring
  have hts (i j k : Fin 3) : ∑ l : Fin 3,
      ip4 (h l.succ i.succ) (sd4 j.succ (sbox4 (h l.succ k.succ) - sd4 l.succ (div4S h k.succ))) =
      (∑ l : Fin 3, ip4 (sd4 0 (sd4 0 (h l.succ k.succ))) (sd4 j.succ (h l.succ i.succ))) +
        (∑ m : Fin 3, ip4 (slap4Spatial (h m.succ i.succ)) (sd4 j.succ (h m.succ k.succ))) -
        (∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ)))) +
        (∑ l : Fin 3, ∑ m : Fin 3,
          ip4 (sd4 l.succ (h m.succ i.succ)) (sd4 m.succ (sd4 j.succ (h l.succ k.succ)))) := by
    have hpt (l : Fin 3) : ip4 (h l.succ i.succ)
        (sd4 j.succ (sbox4 (h l.succ k.succ) - sd4 l.succ (div4S h k.succ))) =
        ip4 (sd4 0 (sd4 0 (h l.succ k.succ))) (sd4 j.succ (h l.succ i.succ)) +
          ip4 (slap4Spatial (h l.succ i.succ)) (sd4 j.succ (h l.succ k.succ)) -
          ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ))) +
          ∑ m : Fin 3,
            ip4 (sd4 m.succ (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h m.succ k.succ))) := by
      rw [sbox4_eq_neg_sd4_add_slap4Spatial, hdiv_s k]
      simp only [map_add, map_neg, map_sub, map_sum, ip4_sub_right, ip4_add_right, ip4_neg_right,
        ip4_sum_right, sd4_slap4Spatial, ip4_slap4Spatial_right]
      have ha : ip4 (h l.succ i.succ) (sd4 j.succ (sd4 0 (sd4 0 (h l.succ k.succ)))) =
          -ip4 (sd4 0 (sd4 0 (h l.succ k.succ))) (sd4 j.succ (h l.succ i.succ)) := by
        rw [ip4_sd4_right, ip4_comm]
      have hc : ip4 (h l.succ i.succ) (sd4 j.succ (sd4 l.succ (sd4 0 (h 0 k.succ)))) =
          -ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ))) := by
        rw [sd4_comm l.succ 0, sd4_comm j.succ 0, ip4_sd4_right]
      have hd (m : Fin 3) :
          ip4 (h l.succ i.succ) (sd4 j.succ (sd4 l.succ (sd4 m.succ (h m.succ k.succ)))) =
          -ip4 (sd4 m.succ (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h m.succ k.succ))) := by
        rw [sd4_comm l.succ m.succ, sd4_comm j.succ m.succ, ip4_sd4_right]
      simp_rw [hd]; rw [ha, hc, Finset.sum_neg_distrib]; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun (l m : Fin 3) ↦
      ip4 (sd4 m.succ (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h m.succ k.succ))))]
    simp_rw [sd4_comm j.succ]
  have ht0_full : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      (-ip4 (h 0 i.succ) (sd4 j.succ (sbox4 (h 0 k.succ) - sd4 0 (div4S h k.succ)))) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        eps3 i j k * (-ip4 (slap4Spatial (h 0 i.succ)) (sd4 j.succ (h 0 k.succ)))) -
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        ∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ))) := by
    simp_rw [ht0_eq]; rw [sum3_eps3_add, sum_eps3_swap_fst_trd (fun i j k ↦
      ∑ l : Fin 3, ip4 (sd4 0 (h l.succ k.succ)) (sd4 j.succ (sd4 l.succ (h 0 i.succ)))),
      sub_eq_add_neg]
  have hdd : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      ∑ l : Fin 3, ip4 (sd4 0 (sd4 0 (h l.succ k.succ))) (sd4 j.succ (h l.succ i.succ)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        (-∑ l : Fin 3, ip4 (sd4 0 (sd4 0 (h l.succ i.succ))) (sd4 j.succ (h l.succ k.succ))) := by
    rw [sum_eps3_swap_fst_trd (fun i j k ↦
      ∑ l : Fin 3, ip4 (sd4 0 (sd4 0 (h l.succ k.succ))) (sd4 j.succ (h l.succ i.succ)))]
    simp only [mul_neg, Finset.sum_neg_distrib]
  simp_rw [hsplit]; rw [sum3_eps3_add]; simp_rw [hts]
  rw [ht0_full, sum3_eps3_add, sum3_eps3_sub, sum3_eps3_add, hdd,
    sum3_eps3_add, sum3_eps3_sub, sum3_eps3_add, sum3_eps3_sub]
  simp only [mul_neg, Finset.sum_neg_distrib]
  have h2 (A : Fin 3 → Fin 3 → Fin 3 → ℝ) :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * (2 * A i j k)) =
      2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * A i j k) := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
      fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2]; ring

/-- Equivalence between `2 * S[h]` and the 3+1 action `∫ L_{(4)} d⁴x`. -/
theorem two_mul_action4D_eq_action3Plus1 (Ω : ℝ) (_hΩ : Ω ≠ 0)
    (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (hsymm : ∀ μ ν, h μ ν = h ν μ) :
    2 * action4D Ω h = action3Plus1 (muOf Ω) h := by
  rw [action4D_eq_ip4, action3Plus1_def]
  have hadd : (fun x : Spacetime4 ↦ lagDensity4 (muOf Ω) h x) =
      fun x ↦ ehLagDensity4 h x + (1 / muOf Ω) * csLagDensity4 h x := by
    ext x; rw [lagDensity4_def]
  rw [hadd, MeasureTheory.integral_add (ehLagDensity4_eq_ip4_and_integrable h hsymm).1
    ((csLagDensity4_eq_ip4_and_integrable h).1.const_mul _), MeasureTheory.integral_const_mul,
    ← integral_einstein4_eq_neg_ehLagDensity4 h hsymm,
    ← integral_cotton4_eq_neg_csLagDensity4 Ω h hsymm]
  simp only [mul_add, Finset.sum_add_distrib]; ring

/-- Gateaux variation of `action3Plus1 μ` in symmetric direction `δh` at symmetric `h`. -/
theorem hasDerivAt_action3Plus1 (μ : ℝ) (hμ : μ ≠ 0)
    (h δh : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hsymm : ∀ α β, h α β = h β α) (hδsymm : ∀ α β, δh α β = δh β α) :
    HasDerivAt (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ h α β + ε • δh α β))
      (-∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * eomTensor4D μ h α β x * δh α β x) 0 := by
  have hhalf : μ / 2 ≠ 0 := div_ne_zero hμ two_ne_zero
  have hmu : muOf (μ / 2) = μ := by rw [muOf_apply]; ring
  have hfun : (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ h α β + ε • δh α β)) =
      fun ε : ℝ ↦ 2 * action4D (μ / 2) (fun α β ↦ h α β + ε • δh α β) := by
    ext ε
    have hsymm_eps : ∀ α β, (h α β + ε • δh α β) = (h β α + ε • δh β α) := fun α β ↦ by
      rw [hsymm α β, hδsymm α β]
    rw [two_mul_action4D_eq_action3Plus1 (μ / 2) hhalf _ hsymm_eps, hmu]
  have hd : HasDerivAt (fun ε : ℝ ↦ action3Plus1 μ (fun α β ↦ h α β + ε • δh α β))
      (2 * (-(1 / 2 : ℝ) * ∫ x : Spacetime4, ∑ α : Fin 4, ∑ β : Fin 4,
        etaSign α * etaSign β * eomTensor4D (muOf (μ / 2)) h α β x * δh α β x)) 0 := by
    rw [hfun]; exact (hasDerivAt_action4D_eom (μ / 2) hhalf h δh hsymm hδsymm).const_mul 2
  convert hd using 1
  rw [hmu]; ring

end Decomposition3Plus1

end

end Papers.arxiv_2301_00787

end
