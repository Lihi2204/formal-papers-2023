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

public import Papers.arxiv_2301_00787.ActionDecomposition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First-Order 3+1 Lagrangian and Canonical Momenta

Formalizes the order-reduction of the 3+1 linearized Einstein-Chern-Simons Lagrangian via
extrinsic-curvature variables `K_{ij}` and Lagrange multipliers `ψ^{ij}`, proves exact
equivalence `firstOrderAction μ h (extrinsicKExpr h) ψ = action3Plus1 μ h`, and derives the five
canonical momenta (`π^{00} = 0`, `π^{0i} = 0`, `π^{ij} = ψ^{ij}`, `P^{ij} = 0`, `Λ^{ij} = 0`)
and Lagrange-multiplier EOM (`K = extrinsicKExpr h`) under standard Lean axioms.

## Source correspondence & errata

`arXiv:2301.00787v1`, Section II, eqs. (6)-(14) (lines 76-119). Eq. (9) prints
`\partial^i \partial^j h^k{}_k` for `\partial_i \partial_j h^k{}_k` (identical in spatial
Euclidean indices), and eq. (14) writes `\Lambda^{ij}` with `\label{Gammaij}`.
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

section FirstOrderLagrangian

/-- Auxiliary extrinsic-curvature expression
`K_{ij} = (1/2)(∂_0 h_{ij} - ∂_i h_{0j} - ∂_j h_{0i})`. -/
def extrinsicKExpr (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3) : 𝓢(Spacetime4, ℝ) :=
  (1 / 2 : ℝ) • (sd4 0 (h i.succ j.succ) - sd4 i.succ (h 0 j.succ) - sd4 j.succ (h 0 i.succ))
theorem extrinsicKExpr_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3) :
    extrinsicKExpr h i j = (1 / 2 : ℝ) •
      (sd4 0 (h i.succ j.succ) - sd4 i.succ (h 0 j.succ) - sd4 j.succ (h 0 i.succ)) := by
  rw [extrinsicKExpr]
@[simp] theorem extrinsicKExpr_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3)
    (x : Spacetime4) :
    extrinsicKExpr h i j x = (1 / 2 : ℝ) *
      (sd4 0 (h i.succ j.succ) x - sd4 i.succ (h 0 j.succ) x - sd4 j.succ (h 0 i.succ) x) := by
  rw [extrinsicKExpr_def]; simp only [smul_apply, smul_eq_mul, sub_apply]
/-- Symmetry of `extrinsicKExpr h` when `h` is symmetric. -/
theorem extrinsicKExpr_symm {h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ μ ν, h μ ν = h ν μ) (i j : Fin 3) :
    extrinsicKExpr h i j = extrinsicKExpr h j i := by
  simp only [extrinsicKExpr_def, hsymm i.succ j.succ]; congr 1; abel

/-- Spatial `3 × 3` metric perturbation block `h_{ij}` on `Spacetime4`. -/
def spatialBlock (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ) :=
  fun i j ↦ h i.succ j.succ
theorem spatialBlock_def (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) :
    spatialBlock h = fun i j ↦ h i.succ j.succ := by ext i j; rw [spatialBlock]
@[simp] theorem spatialBlock_apply (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3) :
    spatialBlock h i j = h i.succ j.succ := by rw [spatialBlock]

/-- Spatial linearized Ricci scalar
`R_{ij}{}^{ij} = ∂^i ∂^j h_{ij} - ∇² h^i{}_i` on `Spacetime4`. -/
def spatialRicciScalar4 (h : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) : 𝓢(Spacetime4, ℝ) :=
  (∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (sd4 j.succ (h i j))) - ∑ i : Fin 3, slap4Spatial (h i i)
theorem spatialRicciScalar4_def (h : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    spatialRicciScalar4 h = (∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (sd4 j.succ (h i j))) -
      ∑ i : Fin 3, slap4Spatial (h i i) := by rw [spatialRicciScalar4]
@[simp] theorem spatialRicciScalar4_apply (h : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ))
    (x : Spacetime4) :
    spatialRicciScalar4 h x = (∑ i : Fin 3, ∑ j : Fin 3, sd4 i.succ (sd4 j.succ (h i j)) x) -
      ∑ i : Fin 3, slap4Spatial (h i i) x := by
  rw [spatialRicciScalar4_def]; simp only [sub_apply, sum_apply]

/-- Spatial linearized Ricci tensor
`R_{ij} = (1/2)(∂_i ∂^k h_{jk} + ∂_j ∂^k h_{ik} - ∂_i ∂_j h^k{}_k - ∇² h_{ij})`
on `Spacetime4`. -/
def spatialRicci4 (h : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3) : 𝓢(Spacetime4, ℝ) :=
  (1 / 2 : ℝ) • ((∑ k : Fin 3, sd4 i.succ (sd4 k.succ (h j k))) +
    (∑ k : Fin 3, sd4 j.succ (sd4 k.succ (h i k))) -
    (∑ k : Fin 3, sd4 i.succ (sd4 j.succ (h k k))) - slap4Spatial (h i j))
theorem spatialRicci4_def (h : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3) :
    spatialRicci4 h i j = (1 / 2 : ℝ) • ((∑ k : Fin 3, sd4 i.succ (sd4 k.succ (h j k))) +
      (∑ k : Fin 3, sd4 j.succ (sd4 k.succ (h i k))) -
      (∑ k : Fin 3, sd4 i.succ (sd4 j.succ (h k k))) - slap4Spatial (h i j)) := by
  rw [spatialRicci4]
@[simp] theorem spatialRicci4_apply (h : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (i j : Fin 3)
    (x : Spacetime4) :
    spatialRicci4 h i j x = (1 / 2 : ℝ) *
      ((∑ k : Fin 3, sd4 i.succ (sd4 k.succ (h j k)) x) +
        (∑ k : Fin 3, sd4 j.succ (sd4 k.succ (h i k)) x) -
        (∑ k : Fin 3, sd4 i.succ (sd4 j.succ (h k k)) x) - slap4Spatial (h i j) x) := by
  rw [spatialRicci4_def]; simp only [smul_apply, smul_eq_mul, sub_apply, add_apply, sum_apply]
/-- Symmetry of `spatialRicci4 h` when `h` is symmetric. -/
theorem spatialRicci4_symm {h : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)}
    (hsymm : ∀ i j, h i j = h j i) (i j : Fin 3) :
    spatialRicci4 h i j = spatialRicci4 h j i := by
  simp only [spatialRicci4_def]; congr 1; rw [hsymm i j]
  have htr : ∑ k : Fin 3, sd4 i.succ (sd4 j.succ (h k k)) =
      ∑ k : Fin 3, sd4 j.succ (sd4 i.succ (h k k)) :=
    Finset.sum_congr rfl fun k _ ↦ sd4_comm i.succ j.succ (h k k)
  rw [htr]; abel
/-- The trace of `spatialRicci4 h` equals `spatialRicciScalar4 h`. -/
theorem trace_spatialRicci4_eq_spatialRicciScalar4 (h : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    ∑ i : Fin 3, spatialRicci4 h i i = spatialRicciScalar4 h := by
  simp only [spatialRicci4_def, spatialRicciScalar4_def, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h2 : ∑ i : Fin 3, ∑ k : Fin 3, sd4 i.succ (sd4 i.succ (h k k)) =
      ∑ k : Fin 3, slap4Spatial (h k k) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext x; simp [coe_slap4Spatial_apply]
  rw [h2]; ext x; simp only [smul_apply, smul_eq_mul, sub_apply, add_apply]; ring

/-- First-order 3+1 Lagrangian density `L` in configuration variables `(h, K, ψ)`. -/
def firstOrderLagDensity (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K ψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) : ℝ :=
  2 * ∑ i : Fin 3, ∑ j : Fin 3, K i j x * K i j x -
    2 * (∑ i : Fin 3, K i i x) * (∑ j : Fin 3, K j j x) -
    h 0 0 x * spatialRicciScalar4 (spatialBlock h) x -
    ∑ i : Fin 3, ∑ j : Fin 3, h i.succ j.succ x * spatialRicci4 (spatialBlock h) i j x +
    (1 / 2 : ℝ) * (∑ i : Fin 3, h i.succ i.succ x) * spatialRicciScalar4 (spatialBlock h) x +
    (1 / μ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      (4 * ∑ l : Fin 3, K i l x * sd4 j.succ (K k l) x +
        ∑ m : Fin 3, ∑ l : Fin 3,
          sd4 m.succ (h i.succ m.succ) x * sd4 j.succ (sd4 l.succ (h k.succ l.succ)) x +
        ∑ m : Fin 3, slap4Spatial (h i.succ m.succ) x * sd4 j.succ (h k.succ m.succ) x) +
    ∑ i : Fin 3, ∑ j : Fin 3, ψ i j x * (sd4 0 (h i.succ j.succ) x -
      sd4 i.succ (h 0 j.succ) x - sd4 j.succ (h 0 i.succ) x - 2 * K i j x)
theorem firstOrderLagDensity_def (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K ψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    firstOrderLagDensity μ h K ψ x =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, K i j x * K i j x -
        2 * (∑ i : Fin 3, K i i x) * (∑ j : Fin 3, K j j x) -
        h 0 0 x * spatialRicciScalar4 (spatialBlock h) x -
        ∑ i : Fin 3, ∑ j : Fin 3, h i.succ j.succ x * spatialRicci4 (spatialBlock h) i j x +
        (1 / 2 : ℝ) * (∑ i : Fin 3, h i.succ i.succ x) * spatialRicciScalar4 (spatialBlock h) x +
        (1 / μ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
          (4 * ∑ l : Fin 3, K i l x * sd4 j.succ (K k l) x +
            ∑ m : Fin 3, ∑ l : Fin 3,
              sd4 m.succ (h i.succ m.succ) x * sd4 j.succ (sd4 l.succ (h k.succ l.succ)) x +
            ∑ m : Fin 3, slap4Spatial (h i.succ m.succ) x * sd4 j.succ (h k.succ m.succ) x) +
        ∑ i : Fin 3, ∑ j : Fin 3, ψ i j x * (sd4 0 (h i.succ j.succ) x -
          sd4 i.succ (h 0 j.succ) x - sd4 j.succ (h 0 i.succ) x - 2 * K i j x) := by
  rw [firstOrderLagDensity]

/-- First-order 3+1 action `∫ firstOrderLagDensity μ h K ψ d⁴x`. -/
def firstOrderAction (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K ψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) : ℝ :=
  ∫ x : Spacetime4, firstOrderLagDensity μ h K ψ x
theorem firstOrderAction_def (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K ψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    firstOrderAction μ h K ψ = ∫ x : Spacetime4, firstOrderLagDensity μ h K ψ x := by
  rw [firstOrderAction]

private theorem firstOrder_eh_eq_ehLagDensity4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hsymm : ∀ μ ν, h μ ν = h ν μ) :
    2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (extrinsicKExpr h i j) (extrinsicKExpr h i j) -
      2 * ip4 (∑ i : Fin 3, extrinsicKExpr h i i) (∑ j : Fin 3, extrinsicKExpr h j j) -
      ip4 (h 0 0) (spatialRicciScalar4 (spatialBlock h)) -
      ∑ i : Fin 3, ∑ j : Fin 3, ip4 (h i.succ j.succ) (spatialRicci4 (spatialBlock h) i j) +
      (1 / 2 : ℝ) * ip4 (spatialTrace4 h) (spatialRicciScalar4 (spatialBlock h)) =
      ∫ x : Spacetime4, ehLagDensity4 h x := by
  rw [(ehLagDensity4_eq_ip4_and_integrable h hsymm).2]
  have hk_term (i j : Fin 3) : ip4 (extrinsicKExpr h i j) (extrinsicKExpr h i j) = (1 / 4 : ℝ) *
      (ip4 (sd4 0 (h i.succ j.succ)) (sd4 0 (h i.succ j.succ)) -
        2 * ip4 (sd4 0 (h i.succ j.succ)) (sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ)) +
        ip4 (sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ))
          (sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ))) := by
    have hrw : extrinsicKExpr h i j = (1 / 2 : ℝ) •
        (sd4 0 (h i.succ j.succ) - (sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ))) := by
      rw [extrinsicKExpr_def]; congr 1; abel
    rw [hrw, ip4_smul_left, ip4_smul_right, ip4_sub_left, ip4_sub_right, ip4_sub_right,
      ip4_comm (sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ)) (sd4 0 (h i.succ j.succ))]
    ring
  have hK1 : 2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (extrinsicKExpr h i j) (extrinsicKExpr h i j) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 0 (h i.succ j.succ)) (sd4 0 (h i.succ j.succ)) -
      2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 j.succ (h 0 i.succ)) (sd4 0 (h i.succ j.succ)) +
      ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 j.succ (h 0 i.succ)) (sd4 j.succ (h 0 i.succ)) +
      ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 j.succ (h 0 j.succ)) := by
    simp_rw [hk_term, ← Finset.mul_sum]
    have hcross : ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 0 (h i.succ j.succ)) (sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ)) =
        2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 j.succ (h 0 i.succ)) (sd4 0 (h i.succ j.succ)) := by
      simp_rw [ip4_add_right, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 0 (h i.succ j.succ)) (sd4 i.succ (h 0 j.succ)) =
          ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 j.succ (h 0 i.succ)) (sd4 0 (h i.succ j.succ)) :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ by rw [ip4_comm, hsymm j.succ i.succ])
      simp_rw [h1, ip4_comm (sd4 0 (h _ _)) (sd4 _ (h 0 _))]; ring
    have hsq : ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ))
          (sd4 i.succ (h 0 j.succ) + sd4 j.succ (h 0 i.succ)) =
        2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 j.succ (h 0 i.succ)) (sd4 j.succ (h 0 i.succ)) +
        2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 j.succ (h 0 j.succ)) := by
      simp_rw [ip4_add_left, ip4_add_right, Finset.sum_add_distrib]
      have hb (i j : Fin 3) : ip4 (sd4 j.succ (h 0 i.succ)) (sd4 i.succ (h 0 j.succ)) =
          ip4 (sd4 i.succ (h 0 i.succ)) (sd4 j.succ (h 0 j.succ)) := by
        rw [ip4_sd4_sd4_swap, ip4_comm]
      have hc : ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h 0 j.succ)) (sd4 j.succ (h 0 i.succ)) =
          ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 j.succ (h 0 j.succ)) :=
        (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          ip4_sd4_sd4_swap i.succ j.succ (h 0 j.succ) (h 0 i.succ)).trans Finset.sum_comm
      rw [Finset.sum_comm (f := fun (i j : Fin 3) ↦
        ip4 (sd4 i.succ (h 0 j.succ)) (sd4 i.succ (h 0 j.succ))), hc]; simp_rw [hb]; ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcross, hsq]; ring
  have htrK : ∑ i : Fin 3, extrinsicKExpr h i i =
      (1 / 2 : ℝ) • sd4 0 (spatialTrace4 h) - ∑ i : Fin 3, sd4 i.succ (h 0 i.succ) := by
    ext x; simp only [sum_apply, extrinsicKExpr_apply, sub_apply, smul_apply, smul_eq_mul,
      spatialTrace4_def, map_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hK2 : 2 * ip4 (∑ i : Fin 3, extrinsicKExpr h i i) (∑ j : Fin 3, extrinsicKExpr h j j) =
      (1 / 2 : ℝ) * ip4 (sd4 0 (spatialTrace4 h)) (sd4 0 (spatialTrace4 h)) -
      2 * ∑ i : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 0 (spatialTrace4 h)) +
      2 * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h 0 i.succ)) (sd4 j.succ (h 0 j.succ)) := by
    rw [htrK, ip4_sub_left, ip4_sub_right, ip4_sub_right,
      ip4_comm ((1 / 2 : ℝ) • sd4 0 (spatialTrace4 h)) (∑ i : Fin 3, sd4 i.succ (h 0 i.succ))]
    simp_rw [ip4_smul_left, ip4_smul_right, ip4_sum_left, ip4_sum_right]; ring
  have hRscal (f : 𝓢(Spacetime4, ℝ)) : ip4 f (spatialRicciScalar4 (spatialBlock h)) =
      -(∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ f) (sd4 j.succ (h i.succ j.succ))) +
      ∑ k : Fin 3, ip4 (sd4 k.succ f) (sd4 k.succ (spatialTrace4 h)) := by
    rw [spatialRicciScalar4_def, ip4_sub_right]; simp_rw [ip4_sum_right]
    have ha : ∑ i : Fin 3, ∑ j : Fin 3, ip4 f (sd4 i.succ (sd4 j.succ (spatialBlock h i j))) =
        -∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ f) (sd4 j.succ (h i.succ j.succ)) := by
      simp only [spatialBlock_apply, ip4_sd4_right, Finset.sum_neg_distrib]
    have hb : ∑ i : Fin 3, ip4 f (slap4Spatial (spatialBlock h i i)) =
        -∑ k : Fin 3, ip4 (sd4 k.succ f) (sd4 k.succ (spatialTrace4 h)) := by
      simp only [spatialBlock_apply, ip4_slap4Spatial_eq_neg_sum, Finset.sum_neg_distrib]
      rw [Finset.sum_comm, spatialTrace4_def]; simp only [map_sum, ip4_sum_right]
    rw [ha, hb, sub_neg_eq_add, add_comm]
  have hRic : ∑ i : Fin 3, ∑ j : Fin 3, ip4 (h i.succ j.succ) (spatialRicci4 (spatialBlock h) i j) =
      -∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 k.succ (h k.succ i.succ)) (sd4 j.succ (h i.succ j.succ)) +
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 i.succ (h i.succ j.succ)) (sd4 j.succ (spatialTrace4 h)) +
      (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        ip4 (sd4 k.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ j.succ)) := by
    have hterm (i j : Fin 3) : ip4 (h i.succ j.succ) (spatialRicci4 (spatialBlock h) i j) =
        (1 / 2 : ℝ) *
          ((-∑ k : Fin 3, ip4 (sd4 i.succ (h i.succ j.succ)) (sd4 k.succ (h j.succ k.succ))) -
          (∑ k : Fin 3, ip4 (sd4 j.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ k.succ))) +
          ip4 (sd4 i.succ (h i.succ j.succ)) (sd4 j.succ (spatialTrace4 h)) +
          ∑ k : Fin 3, ip4 (sd4 k.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ j.succ))) := by
      simp only [spatialRicci4_def, spatialBlock_apply, ip4_smul_right, ip4_sub_right,
        ip4_add_right, ip4_sum_right, ip4_sd4_right, ip4_slap4Spatial_eq_neg_sum,
        Finset.sum_neg_distrib, spatialTrace4_def, map_sum]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    have ha : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ip4 (sd4 i.succ (h i.succ j.succ)) (sd4 k.succ (h j.succ k.succ)) =
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
          ip4 (sd4 k.succ (h k.succ i.succ)) (sd4 j.succ (h i.succ j.succ)) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [ip4_comm, hsymm j.succ k.succ, hsymm i.succ j.succ]))
    have hb : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ip4 (sd4 j.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ k.succ)) =
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
          ip4 (sd4 k.succ (h k.succ i.succ)) (sd4 j.succ (h i.succ j.succ)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [ip4_comm, hsymm i.succ k.succ])
    rw [ha, hb]; simp_rw [Finset.sum_comm (f := fun (j k : Fin 3) ↦
      ip4 (sd4 k.succ (h _ j.succ)) (sd4 k.succ (h _ j.succ)))]
    rw [Finset.sum_comm (f := fun (i k : Fin 3) ↦
      ∑ j : Fin 3, ip4 (sd4 k.succ (h i.succ j.succ)) (sd4 k.succ (h i.succ j.succ)))]; ring
  have htr_sym : ∑ i : Fin 3, ∑ j : Fin 3,
      ip4 (sd4 i.succ (spatialTrace4 h)) (sd4 j.succ (h i.succ j.succ)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ip4 (sd4 i.succ (h i.succ j.succ)) (sd4 j.succ (spatialTrace4 h)) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [ip4_comm, hsymm j.succ i.succ])
  rw [hK1, hK2, hRscal (h 0 0), hRscal (spatialTrace4 h), hRic, htr_sym]; ring

private theorem firstOrder_cs_eq_csLagDensity4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (hsymm : ∀ μ ν, h μ ν = h ν μ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      (4 * ∑ l : Fin 3, ip4 (extrinsicKExpr h i l) (sd4 j.succ (extrinsicKExpr h k l)) +
        ∑ m : Fin 3, ∑ l : Fin 3,
          ip4 (sd4 m.succ (h i.succ m.succ)) (sd4 j.succ (sd4 l.succ (h k.succ l.succ))) +
        ∑ m : Fin 3, ip4 (slap4Spatial (h i.succ m.succ)) (sd4 j.succ (h k.succ m.succ))) =
      ∫ x : Spacetime4, csLagDensity4 h x := by
  rw [(csLagDensity4_eq_ip4_and_integrable h).2]
  let A (i l : Fin 3) : 𝓢(Spacetime4, ℝ) := sd4 0 (h l.succ i.succ) - sd4 l.succ (h 0 i.succ)
  let B (i l : Fin 3) : 𝓢(Spacetime4, ℝ) := -sd4 i.succ (h 0 l.succ)
  have h2K (i l : Fin 3) : (2 : ℝ) • extrinsicKExpr h i l = A i l + B i l := by
    simp only [extrinsicKExpr_def, A, B, hsymm i.succ l.succ, smul_smul]; norm_num; abel
  have h4K (i j k l : Fin 3) :
      4 * ip4 (extrinsicKExpr h i l) (sd4 j.succ (extrinsicKExpr h k l)) =
      ip4 (A i l + B i l) (sd4 j.succ (A k l + B k l)) := by
    rw [← h2K i l, ← h2K k l, map_smul, ip4_smul_left, ip4_smul_right]; ring
  have hBA : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      ∑ l : Fin 3, ip4 (B i l) (sd4 j.succ (A k l + B k l)) = 0 := by
    simp_rw [Finset.mul_sum]; simp only [B, ip4_neg_left, ip4_sd4_left, neg_neg]
    rw [sum3_pull_last]
    exact Finset.sum_eq_zero fun l _ ↦ sum_ijk_eps3_symm_fst_snd
      (fun i j k ↦ ip4 (h 0 l.succ) (sd4 i.succ (sd4 j.succ (A k l + B k l))))
      (fun i j k ↦ by rw [sd4_comm i.succ j.succ])
  have hAB : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      ∑ l : Fin 3, ip4 (A i l) (sd4 j.succ (B k l)) = 0 := by
    simp_rw [Finset.mul_sum]; simp only [B, map_neg, ip4_neg_right]; rw [sum3_pull_last]
    exact Finset.sum_eq_zero fun l _ ↦ sum_ijk_eps3_symm_snd_trd
      (fun i j k ↦ -ip4 (A i l) (sd4 j.succ (sd4 k.succ (h 0 l.succ))))
      (fun i j k ↦ by rw [sd4_comm j.succ k.succ])
  have hKsplit : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      (4 * ∑ l : Fin 3, ip4 (extrinsicKExpr h i l) (sd4 j.succ (extrinsicKExpr h k l))) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        ∑ l : Fin 3, ip4 (A i l) (sd4 j.succ (A k l)) := by
    have hrw (i j k : Fin 3) :
        4 * ∑ l : Fin 3, ip4 (extrinsicKExpr h i l) (sd4 j.succ (extrinsicKExpr h k l)) =
        (∑ l : Fin 3, ip4 (A i l) (sd4 j.succ (A k l))) +
          (∑ l : Fin 3, ip4 (A i l) (sd4 j.succ (B k l))) +
          (∑ l : Fin 3, ip4 (B i l) (sd4 j.succ (A k l + B k l))) := by
      rw [Finset.mul_sum]; simp_rw [h4K, ip4_add_left, map_add, ip4_add_right]
      simp only [Finset.sum_add_distrib]
    simp_rw [hrw]; rw [sum3_eps3_add, sum3_eps3_add, hAB, hBA, add_zero, add_zero]
  have hAA : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      ∑ l : Fin 3, ip4 (A i l) (sd4 j.succ (A k l)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        (-(∑ l : Fin 3, ip4 (sd4 0 (sd4 0 (h l.succ i.succ))) (sd4 j.succ (h l.succ k.succ))) -
          2 * ∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ))) -
          ip4 (slap4Spatial (h 0 i.succ)) (sd4 j.succ (h 0 k.succ))) := by
    have hexp (i j k : Fin 3) : ∑ l : Fin 3, ip4 (A i l) (sd4 j.succ (A k l)) =
        (∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 0 (h l.succ k.succ)))) -
        (∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ)))) -
        (∑ l : Fin 3, ip4 (sd4 l.succ (h 0 i.succ)) (sd4 j.succ (sd4 0 (h l.succ k.succ)))) +
        (∑ l : Fin 3, ip4 (sd4 l.succ (h 0 i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ)))) := by
      simp only [A, map_sub, ip4_sub_left, ip4_sub_right, Finset.sum_sub_distrib]; ring
    simp_rw [hexp]; rw [sum3_eps3_add, sum3_eps3_sub, sum3_eps3_sub]
    have h1a (i j k l : Fin 3) :
        ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 0 (h l.succ k.succ))) =
        ip4 (sd4 0 (sd4 0 (h l.succ k.succ))) (sd4 j.succ (h l.succ i.succ)) := by
      rw [ip4_sd4_left, sd4_comm 0 j.succ, ip4_sd4_right, neg_neg, ip4_comm]
    have h1 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        ∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 0 (h l.succ k.succ))) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
          (-∑ l : Fin 3, ip4 (sd4 0 (sd4 0 (h l.succ i.succ))) (sd4 j.succ (h l.succ k.succ))) := by
      simp_rw [h1a, sum_eps3_swap_fst_trd (fun i j k ↦
        ∑ l : Fin 3, ip4 (sd4 0 (sd4 0 (h l.succ k.succ))) (sd4 j.succ (h l.succ i.succ))),
        mul_neg, Finset.sum_neg_distrib]
    have h2a (i j k l : Fin 3) :
        ip4 (sd4 l.succ (h 0 i.succ)) (sd4 j.succ (sd4 0 (h l.succ k.succ))) =
        -ip4 (sd4 0 (h l.succ k.succ)) (sd4 j.succ (sd4 l.succ (h 0 i.succ))) := by
      rw [ip4_sd4_right, ip4_comm]
    have h2 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        ∑ l : Fin 3, ip4 (sd4 l.succ (h 0 i.succ)) (sd4 j.succ (sd4 0 (h l.succ k.succ))) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
          ∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ))) := by
      simp_rw [h2a, Finset.sum_neg_distrib, mul_neg, Finset.sum_neg_distrib,
        sum_eps3_swap_fst_trd (fun i j k ↦
          ∑ l : Fin 3, ip4 (sd4 0 (h l.succ k.succ)) (sd4 j.succ (sd4 l.succ (h 0 i.succ)))),
        neg_neg]
    have h3 (i j k : Fin 3) :
        ∑ l : Fin 3, ip4 (sd4 l.succ (h 0 i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ))) =
        -ip4 (slap4Spatial (h 0 i.succ)) (sd4 j.succ (h 0 k.succ)) := by
      have ha (l : Fin 3) :
          ip4 (sd4 l.succ (h 0 i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ))) =
          -ip4 (sd4 l.succ (sd4 l.succ (h 0 i.succ))) (sd4 j.succ (h 0 k.succ)) := by
        rw [sd4_comm j.succ l.succ, ip4_sd4_right]
      simp_rw [ha, Finset.sum_neg_distrib, ← ip4_sum_left]
      congr 2; ext x; simp [coe_slap4Spatial_apply]
    simp_rw [h3]; rw [h1, h2, sum3_eps3_sub, sum3_eps3_sub]
    simp only [mul_neg, Finset.sum_neg_distrib]
    have hmul2 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        (2 * ∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ)))) =
        2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
          ∑ l : Fin 3, ip4 (sd4 0 (h l.succ i.succ)) (sd4 j.succ (sd4 l.succ (h 0 k.succ))) := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
        fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_left_comm]
    rw [hmul2]; ring
  have hrem1 (i j k : Fin 3) :
      ∑ m : Fin 3, ∑ l : Fin 3,
        ip4 (sd4 m.succ (h i.succ m.succ)) (sd4 j.succ (sd4 l.succ (h k.succ l.succ))) =
      ∑ l : Fin 3, ∑ m : Fin 3,
        ip4 (sd4 l.succ (h m.succ i.succ)) (sd4 m.succ (sd4 j.succ (h l.succ k.succ))) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [hsymm i.succ m.succ, hsymm k.succ l.succ, sd4_comm j.succ l.succ, ip4_sd4_left,
        sd4_comm m.succ l.succ, ip4_sd4_right, neg_neg])
  have hrem2 (i j k : Fin 3) :
      ∑ m : Fin 3, ip4 (slap4Spatial (h i.succ m.succ)) (sd4 j.succ (h k.succ m.succ)) =
      ∑ m : Fin 3, ip4 (slap4Spatial (h m.succ i.succ)) (sd4 j.succ (h m.succ k.succ)) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [hsymm i.succ m.succ, hsymm k.succ m.succ]
  simp_rw [hrem1, hrem2]
  rw [sum3_eps3_add, sum3_eps3_add, hKsplit, hAA, sum3_eps3_sub, sum3_eps3_sub,
    sum3_eps3_add, sum3_eps3_sub, sum3_eps3_add, sum3_eps3_sub]; ring

private def csTerm4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (i j k : Fin 3) (x : Spacetime4) : ℝ :=
  eps3 i j k * (4 * ∑ l : Fin 3, K i l x * sd4 j.succ (K k l) x +
    ∑ m : Fin 3, ∑ l : Fin 3,
      sd4 m.succ (h i.succ m.succ) x * sd4 j.succ (sd4 l.succ (h k.succ l.succ)) x +
    ∑ m : Fin 3, slap4Spatial (h i.succ m.succ) x * sd4 j.succ (h k.succ m.succ) x)

private lemma integrable_csTerm4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (i j k : Fin 3) :
    MeasureTheory.Integrable (csTerm4 h K i j k) := by
  have j1 := (integrable_ip4_sum₁ (fun l : Fin 3 ↦ K i l)
    (fun l ↦ sd4 j.succ (K k l))).const_mul 4
  have j2 := integrable_ip4_sum₂ (fun m _ : Fin 3 ↦ sd4 m.succ (h i.succ m.succ))
    (fun _ l ↦ sd4 j.succ (sd4 l.succ (h k.succ l.succ)))
  have j3 := integrable_ip4_sum₁
    (fun m : Fin 3 ↦ slap4Spatial (h i.succ m.succ)) (fun m ↦ sd4 j.succ (h k.succ m.succ))
  exact (((j1.add j2).add j3).const_mul _)

private lemma integral_csTerm4 (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (i j k : Fin 3) :
    (∫ x : Spacetime4, csTerm4 h K i j k x) = eps3 i j k *
      (4 * ∑ l : Fin 3, ip4 (K i l) (sd4 j.succ (K k l)) +
        ∑ m : Fin 3, ∑ l : Fin 3,
          ip4 (sd4 m.succ (h i.succ m.succ)) (sd4 j.succ (sd4 l.succ (h k.succ l.succ))) +
        ∑ m : Fin 3, ip4 (slap4Spatial (h i.succ m.succ)) (sd4 j.succ (h k.succ m.succ))) := by
  have j1 := (integrable_ip4_sum₁ (fun l : Fin 3 ↦ K i l)
    (fun l ↦ sd4 j.succ (K k l))).const_mul 4
  have j2 := integrable_ip4_sum₂ (fun m _ : Fin 3 ↦ sd4 m.succ (h i.succ m.succ))
    (fun _ l ↦ sd4 j.succ (sd4 l.succ (h k.succ l.succ)))
  have j3 := integrable_ip4_sum₁
    (fun m : Fin 3 ↦ slap4Spatial (h i.succ m.succ)) (fun m ↦ sd4 j.succ (h k.succ m.succ))
  simp only [csTerm4, MeasureTheory.integral_const_mul]; congr 1
  rw [integral_add_fun (int_add_pt j1 j2) j3, integral_add_fun j1 j2]
  simp only [MeasureTheory.integral_const_mul, integral_ip4_sum₁, integral_ip4_sum₂]

/-- Equivalence between the first-order action on `K = extrinsicKExpr h` and `action3Plus1`. -/
theorem firstOrderAction_eq_action3Plus1_on_K (μ : ℝ)
    (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ)) (hsymm : ∀ α β, h α β = h β α)
    (ψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    firstOrderAction μ h (extrinsicKExpr h) ψ = action3Plus1 μ h := by
  rw [firstOrderAction_def, action3Plus1_def]
  let K := extrinsicKExpr h
  have hlag_K : firstOrderLagDensity μ h K ψ = fun x ↦
      (2 * ∑ i : Fin 3, ∑ j : Fin 3, K i j x * K i j x) -
      (2 * ((∑ i : Fin 3, K i i) x * (∑ j : Fin 3, K j j) x)) -
      (h 0 0 x * spatialRicciScalar4 (spatialBlock h) x) -
      (∑ i : Fin 3, ∑ j : Fin 3, h i.succ j.succ x * spatialRicci4 (spatialBlock h) i j x) +
      ((1 / 2 : ℝ) * (spatialTrace4 h x * spatialRicciScalar4 (spatialBlock h) x)) +
      (1 / μ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, csTerm4 h K i j k x := by
    ext x
    have hmult : ∑ i : Fin 3, ∑ j : Fin 3, ψ i j x * (sd4 0 (h i.succ j.succ) x -
        sd4 i.succ (h 0 j.succ) x - sd4 j.succ (h 0 i.succ) x - 2 * K i j x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp only [K, extrinsicKExpr_apply]; ring
    simp only [firstOrderLagDensity_def, csTerm4, hmult, add_zero, spatialTrace4_apply, sum_apply]
    ring
  have it := integrable_csTerm4 h K
  have i1 := (integrable_ip4_sum₂ K K).const_mul 2
  have i2 := (integrable_schwartz4_mul (∑ i : Fin 3, K i i) (∑ j : Fin 3, K j j)).const_mul 2
  have i3 := integrable_schwartz4_mul (h 0 0) (spatialRicciScalar4 (spatialBlock h))
  have i4 :=
    integrable_ip4_sum₂ (fun i j : Fin 3 ↦ h i.succ j.succ) (spatialRicci4 (spatialBlock h))
  have i5 := (integrable_schwartz4_mul (spatialTrace4 h)
    (spatialRicciScalar4 (spatialBlock h))).const_mul (1 / 2 : ℝ)
  have i6 := (integrable_sum3 it).const_mul (1 / μ)
  have m2 := int_sub_pt i1 i2; have m3 := int_sub_pt m2 i3
  have m4 := int_sub_pt m3 i4; have m5 := int_add_pt m4 i5
  have hlag3 : (fun x : Spacetime4 ↦ lagDensity4 μ h x) =
      fun x ↦ ehLagDensity4 h x + (1 / μ) * csLagDensity4 h x := by ext x; rw [lagDensity4_def]
  rw [hlag3, integral_add_fun (ehLagDensity4_eq_ip4_and_integrable h hsymm).1
    ((csLagDensity4_eq_ip4_and_integrable h).1.const_mul _), MeasureTheory.integral_const_mul,
    hlag_K, integral_add_fun m5 i6, integral_add_fun m4 i5, integral_sub_fun m3 i4,
    integral_sub_fun m2 i3, integral_sub_fun i1 i2]
  congr 1
  · simp only [MeasureTheory.integral_const_mul, integral_ip4_sum₂, ← ip4_def]
    exact firstOrder_eh_eq_ehLagDensity4 h hsymm
  · rw [MeasureTheory.integral_const_mul, integral_sum3 it]
    simp_rw [integral_csTerm4]; exact congrArg _ (firstOrder_cs_eq_csLagDensity4 h hsymm)

end FirstOrderLagrangian

section VelocityLagrangianAndMomenta

/-- Velocity-explicit first-order 3+1 Lagrangian density obtained by replacing the sole time
derivative `∂_0 h_{ij}` with `vh i j` and exposing all configuration velocity slots
`(vh00, vh0, vh, vK, vψ)`. -/
def firstOrderLagVel (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (_vh00 : 𝓢(Spacetime4, ℝ)) (_vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ))
    (K _vK ψ _vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) : ℝ :=
  2 * ∑ i : Fin 3, ∑ j : Fin 3, K i j x * K i j x -
    2 * (∑ i : Fin 3, K i i x) * (∑ j : Fin 3, K j j x) -
    h 0 0 x * spatialRicciScalar4 (spatialBlock h) x -
    ∑ i : Fin 3, ∑ j : Fin 3, h i.succ j.succ x * spatialRicci4 (spatialBlock h) i j x +
    (1 / 2 : ℝ) * (∑ i : Fin 3, h i.succ i.succ x) * spatialRicciScalar4 (spatialBlock h) x +
    (1 / μ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      (4 * ∑ l : Fin 3, K i l x * sd4 j.succ (K k l) x +
        ∑ m : Fin 3, ∑ l : Fin 3,
          sd4 m.succ (h i.succ m.succ) x * sd4 j.succ (sd4 l.succ (h k.succ l.succ)) x +
        ∑ m : Fin 3, slap4Spatial (h i.succ m.succ) x * sd4 j.succ (h k.succ m.succ) x) +
    ∑ i : Fin 3, ∑ j : Fin 3, ψ i j x *
      (vh i j x - sd4 i.succ (h 0 j.succ) x - sd4 j.succ (h 0 i.succ) x - 2 * K i j x)
theorem firstOrderLagVel_def (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 : 𝓢(Spacetime4, ℝ)) (vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ))
    (K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    firstOrderLagVel μ h vh00 vh0 vh K vK ψ vψ x =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, K i j x * K i j x -
        2 * (∑ i : Fin 3, K i i x) * (∑ j : Fin 3, K j j x) -
        h 0 0 x * spatialRicciScalar4 (spatialBlock h) x -
        ∑ i : Fin 3, ∑ j : Fin 3, h i.succ j.succ x * spatialRicci4 (spatialBlock h) i j x +
        (1 / 2 : ℝ) * (∑ i : Fin 3, h i.succ i.succ x) * spatialRicciScalar4 (spatialBlock h) x +
        (1 / μ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
          (4 * ∑ l : Fin 3, K i l x * sd4 j.succ (K k l) x +
            ∑ m : Fin 3, ∑ l : Fin 3,
              sd4 m.succ (h i.succ m.succ) x * sd4 j.succ (sd4 l.succ (h k.succ l.succ)) x +
            ∑ m : Fin 3, slap4Spatial (h i.succ m.succ) x * sd4 j.succ (h k.succ m.succ) x) +
        ∑ i : Fin 3, ∑ j : Fin 3, ψ i j x *
          (vh i j x - sd4 i.succ (h 0 j.succ) x - sd4 j.succ (h 0 i.succ) x - 2 * K i j x) := by
  rw [firstOrderLagVel]

/-- Velocity-explicit first-order 3+1 action `∫ firstOrderLagVel d⁴x`. -/
def firstOrderActionVel (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 : 𝓢(Spacetime4, ℝ)) (vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ))
    (K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) : ℝ :=
  ∫ x : Spacetime4, firstOrderLagVel μ h vh00 vh0 vh K vK ψ vψ x
theorem firstOrderActionVel_def (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 : 𝓢(Spacetime4, ℝ)) (vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ))
    (K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    firstOrderActionVel μ h vh00 vh0 vh K vK ψ vψ =
      ∫ x : Spacetime4, firstOrderLagVel μ h vh00 vh0 vh K vK ψ vψ x := by
  rw [firstOrderActionVel]

/-- Evaluating `firstOrderLagVel` on the actual time derivatives of `h` equals
`firstOrderLagDensity`. -/
theorem firstOrderLagVel_eq_firstOrderLagDensity (μ : ℝ)
    (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) (x : Spacetime4) :
    firstOrderLagVel μ h (sd4 0 (h 0 0)) (fun i ↦ sd4 0 (h 0 i.succ))
      (fun i j ↦ sd4 0 (h i.succ j.succ)) K vK ψ vψ x =
      firstOrderLagDensity μ h K ψ x := by
  rw [firstOrderLagVel_def, firstOrderLagDensity_def]

/-- Evaluating `firstOrderActionVel` on the actual time derivatives of `h` equals
`firstOrderAction`. -/
theorem firstOrderActionVel_eq_firstOrderAction (μ : ℝ)
    (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    firstOrderActionVel μ h (sd4 0 (h 0 0)) (fun i ↦ sd4 0 (h 0 i.succ))
      (fun i j ↦ sd4 0 (h i.succ j.succ)) K vK ψ vψ =
      firstOrderAction μ h K ψ := by
  rw [firstOrderActionVel_def, firstOrderAction_def]
  simp_rw [firstOrderLagVel_eq_firstOrderLagDensity]

/-- Integrability of `firstOrderLagVel` for arbitrary Schwartz field and velocity inputs. -/
theorem integrable_firstOrderLagVel (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 : 𝓢(Spacetime4, ℝ)) (vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ))
    (K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    MeasureTheory.Integrable (firstOrderLagVel μ h vh00 vh0 vh K vK ψ vψ) := by
  have i1 := (integrable_ip4_sum₂ K K).const_mul 2
  have i2 := (integrable_schwartz4_mul (∑ i : Fin 3, K i i) (∑ j : Fin 3, K j j)).const_mul 2
  have i3 := integrable_schwartz4_mul (h 0 0) (spatialRicciScalar4 (spatialBlock h))
  have i4 :=
    integrable_ip4_sum₂ (fun i j : Fin 3 ↦ h i.succ j.succ) (spatialRicci4 (spatialBlock h))
  have i5 := (integrable_schwartz4_mul (spatialTrace4 h)
    (spatialRicciScalar4 (spatialBlock h))).const_mul (1 / 2 : ℝ)
  have i6 := (integrable_sum3 (integrable_csTerm4 h K)).const_mul (1 / μ)
  have i7 := integrable_ip4_sum₂ ψ fun i j ↦
    vh i j - sd4 i.succ (h 0 j.succ) - sd4 j.succ (h 0 i.succ) - (2 : ℝ) • K i j
  have heq : firstOrderLagVel μ h vh00 vh0 vh K vK ψ vψ = fun x ↦
      (2 * ∑ i : Fin 3, ∑ j : Fin 3, K i j x * K i j x -
        2 * ((∑ i : Fin 3, K i i) x * (∑ j : Fin 3, K j j) x) -
        h 0 0 x * spatialRicciScalar4 (spatialBlock h) x -
        ∑ i : Fin 3, ∑ j : Fin 3, h i.succ j.succ x * spatialRicci4 (spatialBlock h) i j x +
        (1 / 2 : ℝ) * (spatialTrace4 h x * spatialRicciScalar4 (spatialBlock h) x)) +
        (1 / μ) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, csTerm4 h K i j k x) +
        ∑ i : Fin 3, ∑ j : Fin 3, ψ i j x *
          (vh i j - sd4 i.succ (h 0 j.succ) - sd4 j.succ (h 0 i.succ) - (2 : ℝ) • K i j) x := by
    ext x; simp only [firstOrderLagVel_def, csTerm4, spatialTrace4_apply, sum_apply, sub_apply,
      smul_apply, smul_eq_mul]; ring
  rw [heq]
  exact (int_add_pt (int_add_pt (int_sub_pt (int_sub_pt (int_sub_pt i1 i2) i3) i4) i5) i6).add i7

/-- Integrability of `firstOrderLagDensity` for arbitrary Schwartz fields `(h, K, ψ)`. -/
theorem integrable_firstOrderLagDensity (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K ψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    MeasureTheory.Integrable (firstOrderLagDensity μ h K ψ) := by
  have heq : firstOrderLagDensity μ h K ψ =
      firstOrderLagVel μ h (sd4 0 (h 0 0)) (fun i ↦ sd4 0 (h 0 i.succ))
        (fun i j ↦ sd4 0 (h i.succ j.succ)) K K ψ ψ := by
    ext x; exact (firstOrderLagVel_eq_firstOrderLagDensity μ h K K ψ ψ x).symm
  exact heq ▸ integrable_firstOrderLagVel μ h _ _ _ K K ψ ψ

private lemma hasDerivAt_affine_zero (a b : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
  have hd := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a; rwa [one_mul] at hd

/-- Canonical momentum `π^{00} = 0` from varying `firstOrderActionVel` with respect to `vh00`. -/
theorem hasDerivAt_firstOrderActionVel_h00 (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 δvh00 : 𝓢(Spacetime4, ℝ)) (vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    HasDerivAt
      (fun ε : ℝ ↦ firstOrderActionVel μ h (vh00 + ε • δvh00) vh0 vh K vK ψ vψ) 0 0 := by
  have hconst : (fun ε : ℝ ↦ firstOrderActionVel μ h (vh00 + ε • δvh00) vh0 vh K vK ψ vψ) =
      fun _ ↦ firstOrderActionVel μ h vh00 vh0 vh K vK ψ vψ := by
    ext ε; simp only [firstOrderActionVel_def, firstOrderLagVel_def]
  rw [hconst]; exact hasDerivAt_const 0 _

/-- Canonical momentum `π^{0i} = 0` from varying `firstOrderActionVel` with respect to `vh0`. -/
theorem hasDerivAt_firstOrderActionVel_h0 (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 : 𝓢(Spacetime4, ℝ)) (vh0 δvh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    HasDerivAt (fun ε : ℝ ↦
      firstOrderActionVel μ h vh00 (fun i ↦ vh0 i + ε • δvh0 i) vh K vK ψ vψ) 0 0 := by
  have hconst : (fun ε : ℝ ↦
      firstOrderActionVel μ h vh00 (fun i ↦ vh0 i + ε • δvh0 i) vh K vK ψ vψ) =
      fun _ ↦ firstOrderActionVel μ h vh00 vh0 vh K vK ψ vψ := by
    ext ε; simp only [firstOrderActionVel_def, firstOrderLagVel_def]
  rw [hconst]; exact hasDerivAt_const 0 _

/-- Canonical momentum `π^{ij} = ψ^{ij}` from varying `firstOrderActionVel` with respect to
`vh`. -/
theorem hasDerivAt_firstOrderActionVel_h (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 : 𝓢(Spacetime4, ℝ)) (vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh δvh K vK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    HasDerivAt (fun ε : ℝ ↦
      firstOrderActionVel μ h vh00 vh0 (fun i j ↦ vh i j + ε • δvh i j) K vK ψ vψ)
      (∑ i : Fin 3, ∑ j : Fin 3, ip4 (ψ i j) (δvh i j)) 0 := by
  have hlin (ε : ℝ) :
      firstOrderActionVel μ h vh00 vh0 (fun i j ↦ vh i j + ε • δvh i j) K vK ψ vψ =
        firstOrderActionVel μ h vh00 vh0 vh K vK ψ vψ +
          ε * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (ψ i j) (δvh i j) := by
    rw [firstOrderActionVel_def, firstOrderActionVel_def]
    have hterm (i j : Fin 3) (x : Spacetime4) :
        ψ i j x * ((vh i j + ε • δvh i j) x - sd4 i.succ (h 0 j.succ) x -
          sd4 j.succ (h 0 i.succ) x - 2 * K i j x) =
        ψ i j x * (vh i j x - sd4 i.succ (h 0 j.succ) x - sd4 j.succ (h 0 i.succ) x -
          2 * K i j x) + ε * (ψ i j x * δvh i j x) := by
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hpt : firstOrderLagVel μ h vh00 vh0 (fun i j ↦ vh i j + ε • δvh i j) K vK ψ vψ =
        fun x ↦ firstOrderLagVel μ h vh00 vh0 vh K vK ψ vψ x +
          ε * ∑ i : Fin 3, ∑ j : Fin 3, ψ i j x * δvh i j x := by
      ext x; simp only [firstOrderLagVel_def, hterm, Finset.sum_add_distrib, Finset.mul_sum]; ring
    rw [hpt, MeasureTheory.integral_add (integrable_firstOrderLagVel μ h vh00 vh0 vh K vK ψ vψ)
      ((integrable_ip4_sum₂ ψ δvh).const_mul ε), MeasureTheory.integral_const_mul,
      integral_ip4_sum₂]
  simp_rw [hlin]; exact hasDerivAt_affine_zero _ _

/-- Canonical momentum `P^{ij} = 0` from varying `firstOrderActionVel` with respect to `vK`. -/
theorem hasDerivAt_firstOrderActionVel_K (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 : 𝓢(Spacetime4, ℝ)) (vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh K vK δvK ψ vψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    HasDerivAt (fun ε : ℝ ↦
      firstOrderActionVel μ h vh00 vh0 vh K (fun i j ↦ vK i j + ε • δvK i j) ψ vψ) 0 0 := by
  have hconst : (fun ε : ℝ ↦
      firstOrderActionVel μ h vh00 vh0 vh K (fun i j ↦ vK i j + ε • δvK i j) ψ vψ) =
      fun _ ↦ firstOrderActionVel μ h vh00 vh0 vh K vK ψ vψ := by
    ext ε; simp only [firstOrderActionVel_def, firstOrderLagVel_def]
  rw [hconst]; exact hasDerivAt_const 0 _

/-- Canonical momentum `Λ^{ij} = 0` from varying `firstOrderActionVel` with respect to `vψ`. -/
theorem hasDerivAt_firstOrderActionVel_psi (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (vh00 : 𝓢(Spacetime4, ℝ)) (vh0 : Fin 3 → 𝓢(Spacetime4, ℝ))
    (vh K vK ψ vψ δvψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    HasDerivAt (fun ε : ℝ ↦
      firstOrderActionVel μ h vh00 vh0 vh K vK ψ (fun i j ↦ vψ i j + ε • δvψ i j)) 0 0 := by
  have hconst : (fun ε : ℝ ↦
      firstOrderActionVel μ h vh00 vh0 vh K vK ψ (fun i j ↦ vψ i j + ε • δvψ i j)) =
      fun _ ↦ firstOrderActionVel μ h vh00 vh0 vh K vK ψ vψ := by
    ext ε; simp only [firstOrderActionVel_def, firstOrderLagVel_def]
  rw [hconst]; exact hasDerivAt_const 0 _

/-- Gateaux variation of `firstOrderAction` with respect to the Lagrange multiplier `ψ`,
yielding the constraint residual `∂_0 h_{ij} - ∂_i h_{0j} - ∂_j h_{0i} - 2 K_{ij}`. -/
theorem hasDerivAt_firstOrderAction_psi (μ : ℝ) (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K ψ δψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ)) :
    HasDerivAt (fun ε : ℝ ↦ firstOrderAction μ h K (fun i j ↦ ψ i j + ε • δψ i j))
      (∑ i : Fin 3, ∑ j : Fin 3, ip4 (δψ i j)
        (sd4 0 (h i.succ j.succ) - sd4 i.succ (h 0 j.succ) -
          sd4 j.succ (h 0 i.succ) - (2 : ℝ) • K i j)) 0 := by
  let res (i j : Fin 3) : 𝓢(Spacetime4, ℝ) :=
    sd4 0 (h i.succ j.succ) - sd4 i.succ (h 0 j.succ) -
      sd4 j.succ (h 0 i.succ) - (2 : ℝ) • K i j
  have hlin (ε : ℝ) : firstOrderAction μ h K (fun i j ↦ ψ i j + ε • δψ i j) =
      firstOrderAction μ h K ψ + ε * ∑ i : Fin 3, ∑ j : Fin 3, ip4 (δψ i j) (res i j) := by
    rw [firstOrderAction_def, firstOrderAction_def]
    have hterm (i j : Fin 3) (x : Spacetime4) :
        (ψ i j + ε • δψ i j) x * (sd4 0 (h i.succ j.succ) x - sd4 i.succ (h 0 j.succ) x -
          sd4 j.succ (h 0 i.succ) x - 2 * K i j x) =
        ψ i j x * (sd4 0 (h i.succ j.succ) x - sd4 i.succ (h 0 j.succ) x -
          sd4 j.succ (h 0 i.succ) x - 2 * K i j x) + ε * (δψ i j x * res i j x) := by
      simp only [res, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
    have hpt : firstOrderLagDensity μ h K (fun i j ↦ ψ i j + ε • δψ i j) = fun x ↦
        firstOrderLagDensity μ h K ψ x + ε * ∑ i : Fin 3, ∑ j : Fin 3, δψ i j x * res i j x := by
      ext x; simp only [firstOrderLagDensity_def, hterm, Finset.sum_add_distrib, Finset.mul_sum]
      ring
    rw [hpt, MeasureTheory.integral_add (integrable_firstOrderLagDensity μ h K ψ)
      ((integrable_ip4_sum₂ δψ res).const_mul ε), MeasureTheory.integral_const_mul,
      integral_ip4_sum₂]
  simp_rw [hlin]; exact hasDerivAt_affine_zero _ _

private lemma eq_zero_of_ip4_self_eq_zero {f : 𝓢(Spacetime4, ℝ)} (h : ip4 f f = 0) :
    f = 0 := by
  have hae : (fun x : Spacetime4 ↦ f x * f x) =ᵐ[MeasureTheory.volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (f x))
      (integrable_schwartz4_mul f f)).mp (ip4_def f f ▸ h)
  have hfun : (fun x : Spacetime4 ↦ f x * f x) = 0 :=
    (Continuous.ae_eq_iff_eq (μ := MeasureTheory.volume)
      (f.continuous.mul f.continuous) continuous_zero).mp hae
  ext x; exact mul_self_eq_zero.mp (congr_fun hfun x)

/-- Vanishing of the Gateaux variation with respect to `ψ` for all Schwartz test tensors `δψ`
recovers `K = extrinsicKExpr h`. -/
theorem eq_extrinsicKExpr_of_psi_variation_zero (h : Fin 4 → Fin 4 → 𝓢(Spacetime4, ℝ))
    (K : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ))
    (hvar : ∀ δψ : Fin 3 → Fin 3 → 𝓢(Spacetime4, ℝ),
      ∑ i : Fin 3, ∑ j : Fin 3, ip4 (δψ i j)
        (sd4 0 (h i.succ j.succ) - sd4 i.succ (h 0 j.succ) -
          sd4 j.succ (h 0 i.succ) - (2 : ℝ) • K i j) = 0) :
    K = extrinsicKExpr h := by
  ext i j x
  let res (a b : Fin 3) : 𝓢(Spacetime4, ℝ) :=
    sd4 0 (h a.succ b.succ) - sd4 a.succ (h 0 b.succ) -
      sd4 b.succ (h 0 a.succ) - (2 : ℝ) • K a b
  have hspec := hvar fun a b ↦ if a = i ∧ b = j then res i j else 0
  have hzero : ip4 (res i j) (res i j) = 0 := by
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp only [ha, false_and, ↓reduceIte, ip4_zero_left])
      (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)] at hspec
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by
      simp only [hb, and_false, ↓reduceIte, ip4_zero_left])
      (fun hmem ↦ (hmem (Finset.mem_univ j)).elim)] at hspec
    simpa only [and_self, ↓reduceIte] using hspec
  have hres0 := congr_arg (fun g : 𝓢(Spacetime4, ℝ) ↦ g x) (eq_zero_of_ip4_self_eq_zero hzero)
  simp only [res, sub_apply, smul_apply, smul_eq_mul, zero_apply] at hres0
  rw [extrinsicKExpr_apply]; linarith

end VelocityLagrangianAndMomenta

end

end Papers.arxiv_2301_00787

end
