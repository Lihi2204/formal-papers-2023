module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On solutions of an
   ill-posed Stefan problem", arXiv:2308.07055, https://arxiv.org/abs/2308.07055. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07055.StefanProblem
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Variational Energy Functional and Equivalence to the Stefan Free-Boundary System

This module formalizes the variational formulation from Section 1 of Evgeny Yu. Panov,
*"On solutions of an ill-posed Stefan problem"* (`arXiv:2308.07055`):

1. **Nonlinear free-boundary algebraic system**: `StefanFreeBoundaryEq` and its
   coordinate functional `stefanEnergyGradCoord`.
2. **Variational energy functional**: `stefanEnergy`, phase terms
   `stefanEnergyTerm`, infinite smoothness `contDiffOn_stefanEnergy` (`E ∈ C^∞(Ω)`), and explicit
   Fréchet/gradient formula `hasGradientAt_stefanEnergy` (`∇E(ξ) = 0 ↔ (4)`).
3. **Self-similar classical solution characterization**:
   `isClassicalStefanSolution_selfSimilar_iff` establishing that for any `ξ ∈ stefanDomain n`,
   `u(t, x) = v(x / √t)` with `x_j(t) = ξ_j √t` is a classical increasing solution of,, if and
   only if `StefanFreeBoundaryEq P ξ`, equivalently
   `gradient (stefanEnergy P) ξ = 0`.

## Main declarations

* `Papers.arxiv_2308_07055.StefanFreeBoundaryEq`: nonlinear system.
* `Papers.arxiv_2308_07055.stefanEnergyGradCoord`: coordinate partial derivatives `∂E/∂ξ_j`.
* `Papers.arxiv_2308_07055.stefanEnergy`, `stefanEnergyTerm`: variational energy.
* `Papers.arxiv_2308_07055.contDiffOn_cdfDiff`, `contDiffOn_stefanEnergy`: smoothness
  `E ∈ C^∞(Ω)`.
* `Papers.arxiv_2308_07055.hasGradientAt_stefanEnergy`, `gradient_stefanEnergy`,
  `gradient_stefanEnergy_eq_zero_iff`: gradient computation and equivalence `∇E(ξ) = 0 ↔ (4)`.
* `Papers.arxiv_2308_07055.isClassicalStefanSolution_selfSimilar_iff`: equivalence between
  self-similar increasing classical solutions and.

## Source correspondence (`main.tex`, `arXiv:2308.07055`)

* Section 1: `StefanFreeBoundaryEq`, `stefanEnergy`,
  `contDiffOn_stefanEnergy`, `gradient_stefanEnergy_eq_zero_iff`,
  `isClassicalStefanSolution_selfSimilar_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_07055

open Filter Set
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### Free-boundary system (4) and variational energy functional (5) -/

/-- Nonlinear free-boundary algebraic system for `ξ ∈ Ω`:
`d_j * ξ_j / 2 + k_{j+1} * (u_{j+2} - u_{j+1}) * F'(ξ_j / a_{j+1}) / (a_{j+1} * Δ_{j+1}(ξ))`
`- k_j * (u_{j+1} - u_j) * F'(ξ_j / a_j) / (a_j * Δ_j(ξ)) = 0` for all `j : Fin n`. -/
def StefanFreeBoundaryEq {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ j : Fin n,
    P.d j * ξ.ofLp j / 2 +
      P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
        deriv stefanCDF (ξ.ofLp j / P.a j.succ) /
          (P.a j.succ * cdfDiff P ξ j.succ) -
      P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
        deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
          (P.a j.castSucc * cdfDiff P ξ j.castSucc) = 0

/-- Partial derivative `∂E/∂ξ_j` of `stefanEnergy P` with respect to coordinate `j : Fin n`. -/
def stefanEnergyGradCoord {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : ℝ :=
  P.d j * ξ.ofLp j / 2 +
    P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
      deriv stefanCDF (ξ.ofLp j / P.a j.succ) /
        (P.a j.succ * cdfDiff P ξ j.succ) -
    P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
      deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
        (P.a j.castSucc * cdfDiff P ξ j.castSucc)

/-- Unfolding formula for `stefanEnergyGradCoord`. -/
theorem stefanEnergyGradCoord_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    stefanEnergyGradCoord P ξ j =
      P.d j * ξ.ofLp j / 2 +
        P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.succ) /
            (P.a j.succ * cdfDiff P ξ j.succ) -
        P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
          deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
            (P.a j.castSucc * cdfDiff P ξ j.castSucc) := rfl

@[simp, grind =]
theorem stefanFreeBoundaryEq_iff_gradCoord {n : ℕ} (P : StefanParams n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    StefanFreeBoundaryEq P ξ ↔ ∀ j : Fin n, stefanEnergyGradCoord P ξ j = 0 := Iff.rfl

/-- Variational energy functional in 0-based indexing:
`E(ξ) = -∑_{i=0}^n k_i (u_{i+1} - u_i) log Δ_i(ξ) + ∑_{j=0}^{n-1} d_j ξ_j^2 / 4`, where
`Δ_i(ξ) = F(ξ_i / a_i) - F(ξ_{i-1} / a_i)` (`ξ_{-1} = -∞, ξ_n = +∞`). -/
def stefanEnergy {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i : Fin (n + 1), P.k i * (P.u i.succ - P.u i.castSucc) * Real.log (cdfDiff P ξ i)) +
    ∑ j : Fin n, P.d j * ξ.ofLp j ^ 2 / 4

/-- Unfolding formula for `stefanEnergy`. -/
theorem stefanEnergy_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    stefanEnergy P ξ =
      -(∑ i : Fin (n + 1), P.k i * (P.u i.succ - P.u i.castSucc) * Real.log (cdfDiff P ξ i)) +
        ∑ j : Fin n, P.d j * ξ.ofLp j ^ 2 / 4 := rfl

/-- Individual phase logarithmic term `E_i(ξ) = -k_i (u_{i+1} - u_i) log Δ_i(ξ)`. -/
def stefanEnergyTerm {n : ℕ} (P : StefanParams n) (i : Fin (n + 1))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(P.k i * (P.u i.succ - P.u i.castSucc) * Real.log (cdfDiff P ξ i))

/-- Unfolding formula for `stefanEnergyTerm`. -/
theorem stefanEnergyTerm_def {n : ℕ} (P : StefanParams n) (i : Fin (n + 1))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    stefanEnergyTerm P i ξ =
      -(P.k i * (P.u i.succ - P.u i.castSucc) * Real.log (cdfDiff P ξ i)) := rfl

/-- Decomposition of `stefanEnergy` into phase logarithmic terms `stefanEnergyTerm` plus the
quadratic latent-heat sum. -/
theorem stefanEnergy_eq_sum_terms {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n)) :
    stefanEnergy P ξ =
      (∑ i : Fin (n + 1), stefanEnergyTerm P i ξ) + ∑ j : Fin n, P.d j * ξ.ofLp j ^ 2 / 4 := by
  rw [stefanEnergy_def, ← Finset.sum_neg_distrib]
  rfl

/-- Smoothness (`C^∞`) of `cdfDiff P · i` on `Ω` (`E ∈ C^∞(Ω)`). -/
@[fun_prop]
theorem contDiffOn_cdfDiff {n : ℕ} (P : StefanParams n) (i : Fin (n + 1)) {m : ℕ∞} :
    ContDiffOn ℝ m (fun ξ ↦ cdfDiff P ξ i) (stefanDomain n) := by
  by_cases h0 : i.val = 0
  · have hi0 : i = 0 := Fin.ext h0; subst hi0
    rw [show (fun ξ ↦ cdfDiff P ξ 0) =
        fun ξ ↦ stefanCDF (ξ.ofLp ⟨0, P.hn⟩ / P.a 0) from
      funext fun ξ ↦ cdfDiff_zero P ξ]
    let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨0, P.hn⟩
    exact (contDiff_stefanCDF.comp (p.contDiff.div_const (P.a 0))).contDiffOn
  · by_cases hn : i.val = n
    · have hin : i = Fin.last n := Fin.ext hn; subst hin
      rw [show (fun ξ ↦ cdfDiff P ξ (Fin.last n)) =
          fun ξ ↦ 1 - stefanCDF (ξ.ofLp ⟨n - 1, by have := P.hn; omega⟩ / P.a (Fin.last n)) from
        funext fun ξ ↦ cdfDiff_last P ξ]
      let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨n - 1, by have := P.hn; omega⟩
      exact (contDiff_const.sub (contDiff_stefanCDF.comp
        (p.contDiff.div_const (P.a (Fin.last n))))).contDiffOn
    · have h0' : 0 < i.val := Nat.pos_of_ne_zero h0
      have hn' : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn
      rw [show (fun ξ ↦ cdfDiff P ξ i) =
          fun ξ ↦ stefanCDF (ξ.ofLp ⟨i.val, hn'⟩ / P.a i) -
            stefanCDF (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i) from
        funext fun ξ ↦ cdfDiff_interior P ξ h0' hn']
      let p1 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, hn'⟩
      let p2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩
      exact ((contDiff_stefanCDF.comp (p1.contDiff.div_const (P.a i))).sub
        (contDiff_stefanCDF.comp (p2.contDiff.div_const (P.a i)))).contDiffOn

/-- Smoothness (`E ∈ C^∞(Ω)`) of `stefanEnergy P` on `stefanDomain n`. -/
@[fun_prop]
theorem contDiffOn_stefanEnergy {n : ℕ} (P : StefanParams n) {m : ℕ∞} :
    ContDiffOn ℝ m (stefanEnergy P) (stefanDomain n) := by
  rw [funext (stefanEnergy_def P)]
  refine (ContDiffOn.neg (ContDiffOn.sum fun i _ ↦ ?_)).add ?_
  · refine contDiffOn_const.mul ?_
    intro ξ hξ
    exact (contDiffOn_cdfDiff P i ξ hξ).log (cdfDiff_pos P hξ i).ne'
  · refine ContDiff.contDiffOn (ContDiff.sum fun j _ ↦ ?_)
    exact (contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).contDiff).pow 2)).div_const 4

/-- Continuity of `stefanEnergy P` on `stefanDomain n`. -/
theorem continuousOn_stefanEnergy {n : ℕ} (P : StefanParams n) :
    ContinuousOn (stefanEnergy P) (stefanDomain n) :=
  (contDiffOn_stefanEnergy P (m := 0)).continuousOn

/-- Fréchet derivative of `cdfDiff P · i` at any `ξ`. -/
theorem hasFDerivAt_cdfDiff {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    HasFDerivAt (fun η ↦ cdfDiff P η i)
      ((if h1 : i.val < n then
          (deriv stefanCDF (ξ.ofLp ⟨i.val, h1⟩ / P.a i) / P.a i) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, h1⟩ :
              EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        else 0) -
       (if h0 : 0 < i.val then
          (deriv stefanCDF (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i) / P.a i) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩ :
              EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        else 0)) ξ := by
  have hn_pos : 0 < n := P.hn
  by_cases h0 : i.val = 0
  · have hi0 : i = 0 := Fin.ext h0; subst hi0
    rw [show (fun η ↦ cdfDiff P η 0) = fun η ↦ stefanCDF (η.ofLp ⟨0, P.hn⟩ / P.a 0) from
      funext fun η ↦ cdfDiff_zero P η]
    have hlt0 : (0 : Fin (n + 1)).val < n := by rw [Fin.val_zero]; exact hn_pos
    have hgt0 : ¬ 0 < (0 : Fin (n + 1)).val := by simp
    rw [dite_eq_left hlt0, dite_eq_right hgt0, sub_zero]
    let p0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨0, P.hn⟩
    have hproj : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ η.ofLp ⟨0, P.hn⟩ / P.a 0)
        ((P.a 0)⁻¹ • p0) ξ := by
      simpa [div_eq_mul_inv, mul_comm, p0] using (p0.hasFDerivAt.const_mul (P.a 0)⁻¹)
    have hcomp := (hasDerivAt_stefanCDF (ξ.ofLp ⟨0, P.hn⟩ / P.a 0)).comp_hasFDerivAt ξ hproj
    refine hcomp.congr_fderiv ?_
    ext v
    have hfin : (⟨(0 : Fin (n + 1)).val, hlt0⟩ : Fin n) = ⟨0, P.hn⟩ := by ext; simp
    rw [deriv_stefanCDF, hfin]
    simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, p0, smul_eq_mul]
    ring
  · by_cases hn : i.val = n
    · have hin : i = Fin.last n := Fin.ext hn; subst hin
      rw [show (fun η ↦ cdfDiff P η (Fin.last n)) =
          fun η ↦ 1 - stefanCDF (η.ofLp ⟨n - 1, by omega⟩ / P.a (Fin.last n)) from
        funext fun η ↦ cdfDiff_last P η]
      have hn_not : ¬ (Fin.last n : Fin (n + 1)).val < n := by simp
      have h0_pos : 0 < (Fin.last n : Fin (n + 1)).val := by rw [Fin.val_last]; exact hn_pos
      rw [dite_eq_right hn_not, dite_eq_left h0_pos, zero_sub]
      let pL : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨n - 1, by omega⟩
      have hproj : HasFDerivAt
          (fun η : EuclideanSpace ℝ (Fin n) ↦ η.ofLp ⟨n - 1, by omega⟩ / P.a (Fin.last n))
          ((P.a (Fin.last n))⁻¹ • pL) ξ := by
        simpa [div_eq_mul_inv, mul_comm, pL] using (pL.hasFDerivAt.const_mul (P.a (Fin.last n))⁻¹)
      have hcomp := ((hasDerivAt_stefanCDF _).comp_hasFDerivAt ξ hproj).const_sub 1
      refine hcomp.congr_fderiv ?_
      ext v
      have hfin : (⟨(Fin.last n : Fin (n + 1)).val - 1, by omega⟩ : Fin n) =
          ⟨n - 1, by omega⟩ := by
        ext; simp [Fin.val_last]
      rw [deriv_stefanCDF, hfin]
      simp only [FunLike.coe_neg, Pi.neg_apply, FunLike.coe_smul,
        Pi.smul_apply, PiLp.proj_apply, pL, smul_eq_mul]
      ring
    · have h0' : 0 < i.val := Nat.pos_of_ne_zero h0
      have hn' : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn
      rw [show (fun η ↦ cdfDiff P η i) =
          fun η ↦ stefanCDF (η.ofLp ⟨i.val, hn'⟩ / P.a i) -
            stefanCDF (η.ofLp ⟨i.val - 1, by omega⟩ / P.a i) from
        funext fun η ↦ cdfDiff_interior P η h0' hn', dite_eq_left hn', dite_eq_left h0']
      let p1 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, hn'⟩
      let p2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩
      have hp1 : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ η.ofLp ⟨i.val, hn'⟩ / P.a i)
          ((P.a i)⁻¹ • p1) ξ := by
        simpa [div_eq_mul_inv, mul_comm, p1] using (p1.hasFDerivAt.const_mul (P.a i)⁻¹)
      have hp2 : HasFDerivAt
          (fun η : EuclideanSpace ℝ (Fin n) ↦ η.ofLp ⟨i.val - 1, by omega⟩ / P.a i)
          ((P.a i)⁻¹ • p2) ξ := by
        simpa [div_eq_mul_inv, mul_comm, p2] using (p2.hasFDerivAt.const_mul (P.a i)⁻¹)
      have h1 := (hasDerivAt_stefanCDF _).comp_hasFDerivAt ξ hp1
      have h2 := (hasDerivAt_stefanCDF _).comp_hasFDerivAt ξ hp2
      refine (h1.sub h2).congr_fderiv ?_
      ext v
      rw [deriv_stefanCDF, deriv_stefanCDF]
      simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
        Pi.smul_apply, PiLp.proj_apply, p1, p2, smul_eq_mul]
      ring

private def cdfLogFDerivRight {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if h1 : i.val < n then
    (P.k i * (P.u i.succ - P.u i.castSucc) * deriv stefanCDF (ξ.ofLp ⟨i.val, h1⟩ / P.a i) /
        (P.a i * cdfDiff P ξ i)) •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val, h1⟩ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  else 0

private def cdfLogFDerivLeft {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if h0 : 0 < i.val then
    (P.k i * (P.u i.succ - P.u i.castSucc) *
        deriv stefanCDF (ξ.ofLp ⟨i.val - 1, by omega⟩ / P.a i) /
        (P.a i * cdfDiff P ξ i)) •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨i.val - 1, by omega⟩ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  else 0

private lemma hasFDerivAt_stefanLogTerm {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) :
    HasFDerivAt (fun η ↦ P.k i * (P.u i.succ - P.u i.castSucc) * Real.log (cdfDiff P η i))
      (cdfLogFDerivRight P ξ i - cdfLogFDerivLeft P ξ i) ξ := by
  have hlog := ((hasFDerivAt_cdfDiff P ξ i).log (cdfDiff_pos P hξ i).ne').const_mul
    (P.k i * (P.u i.succ - P.u i.castSucc))
  refine hlog.congr_fderiv ?_
  ext v
  simp only [cdfLogFDerivRight, cdfLogFDerivLeft, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
  by_cases h1 : i.val < n <;> by_cases h0 : 0 < i.val <;>
    simp [h1, h0] <;> ring

private lemma hasFDerivAt_stefanQuadTerm {n : ℕ} (P : StefanParams n)
    (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ P.d j * η.ofLp j ^ 2 / 4)
      ((P.d j * ξ.ofLp j / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ξ := by
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j
  have hp : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ η.ofLp j ^ 2)
      ((2 * ξ.ofLp j) • pj) ξ := by
    simpa [pj] using (pj.hasFDerivAt.pow 2)
  have hdiv : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin n) ↦ P.d j * η.ofLp j ^ 2 / 4)
      ((P.d j * 4⁻¹) • ((2 * ξ.ofLp j) • pj)) ξ :=
    (hp.const_mul (P.d j * (4 : ℝ)⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun η ↦ by ring)
  refine hdiv.congr_fderiv ?_
  ext v
  simp only [pj, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul]
  ring

/-- Explicit gradient witness `HasGradientAt (stefanEnergy P) _ ξ` at any `ξ ∈ stefanDomain n`. -/
theorem hasGradientAt_stefanEnergy {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) :
    HasGradientAt (stefanEnergy P)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (stefanEnergyGradCoord P ξ)) ξ := by
  have hsum1_aux := HasFDerivAt.sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
    hasFDerivAt_stefanLogTerm P hξ i
  have hsum1 : HasFDerivAt
      (fun η ↦ ∑ i : Fin (n + 1), P.k i * (P.u i.succ - P.u i.castSucc) * Real.log (cdfDiff P η i))
      (∑ i : Fin (n + 1), (cdfLogFDerivRight P ξ i - cdfLogFDerivLeft P ξ i)) ξ :=
    hsum1_aux.congr_of_eventuallyEq (Eventually.of_forall fun η ↦ by simp)
  have hsum2_aux := HasFDerivAt.sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
    hasFDerivAt_stefanQuadTerm P ξ j
  have hsum2 : HasFDerivAt
      (fun η : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, P.d j * η.ofLp j ^ 2 / 4)
      (∑ j : Fin n, (P.d j * ξ.ofLp j / 2) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ξ :=
    hsum2_aux.congr_of_eventuallyEq (Eventually.of_forall fun η ↦ by simp)
  have hf : HasFDerivAt (stefanEnergy P)
      (-(∑ i : Fin (n + 1), (cdfLogFDerivRight P ξ i - cdfLogFDerivLeft P ξ i)) +
        ∑ j : Fin n, (P.d j * ξ.ofLp j / 2) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j :
            EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ξ := by
    rw [funext (stefanEnergy_def P)]
    exact hsum1.neg.add hsum2
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  have hR : (∑ i : Fin (n + 1), cdfLogFDerivRight P ξ i v) =
      ∑ j : Fin n, P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
        deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
          (P.a j.castSucc * cdfDiff P ξ j.castSucc) * v.ofLp j := by
    rw [Fin.sum_univ_castSucc (n := n) (f := fun i ↦ cdfLogFDerivRight P ξ i v)]
    have hlast : cdfLogFDerivRight P ξ (Fin.last n) v = 0 := by
      simp [cdfLogFDerivRight]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjlt : j.castSucc.val < n := by simp
    have hjeq : (⟨j.castSucc.val, hjlt⟩ : Fin n) = j := by ext; simp
    have hsucc : j.castSucc.succ = j.succ.castSucc := by ext; simp
    rw [cdfLogFDerivRight, dite_eq_left hjlt]
    simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, hjeq, hsucc]
  have hL : (∑ i : Fin (n + 1), cdfLogFDerivLeft P ξ i v) =
      ∑ j : Fin n, P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
        deriv stefanCDF (ξ.ofLp j / P.a j.succ) /
          (P.a j.succ * cdfDiff P ξ j.succ) * v.ofLp j := by
    rw [Fin.sum_univ_succ (n := n) (f := fun i ↦ cdfLogFDerivLeft P ξ i v)]
    have hzero : cdfLogFDerivLeft P ξ 0 v = 0 := by
      simp [cdfLogFDerivLeft]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjpos : 0 < j.succ.val := by simp
    have hjeq : (⟨j.succ.val - 1, by omega⟩ : Fin n) = j := by ext; simp [Fin.val_succ]
    rw [cdfLogFDerivLeft, dite_eq_left hjpos]
    simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, hjeq]
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, PiLp.continuousLinearEquiv_symm_apply, FunLike.coe_add,
    FunLike.coe_neg, FunLike.coe_sum, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
    FunLike.coe_sub, Pi.sub_apply]
  rw [Finset.sum_sub_distrib, hR, hL]
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul]
  rw [neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [stefanEnergyGradCoord]; ring

/-- Explicit formula for `gradient (stefanEnergy P) ξ` on `stefanDomain n`. -/
theorem gradient_stefanEnergy {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) :
    gradient (stefanEnergy P) ξ =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (stefanEnergyGradCoord P ξ) :=
  (hasGradientAt_stefanEnergy P hξ).gradient

/-- Equivalence between critical points `∇E(ξ) = 0` and the free-boundary algebraic system. -/
theorem gradient_stefanEnergy_eq_zero_iff {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) :
    gradient (stefanEnergy P) ξ = 0 ↔ StefanFreeBoundaryEq P ξ := by
  rw [gradient_stefanEnergy P hξ, stefanFreeBoundaryEq_iff_gradCoord]
  constructor
  · intro h j
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j) h
    simpa using h0
  · intro h; ext j; simpa using h j

private lemma tendsto_div_sqrt_atBot {x₀ : ℝ} (hx₀ : x₀ < 0) :
    Tendsto (fun p : ℝ × ℝ ↦ p.2 / Real.sqrt p.1) (𝓝[>] 0 ×ˢ 𝓝 x₀) atBot := by
  rw [tendsto_atBot]
  intro B
  let M : ℝ := min B (-1)
  have hM_neg : M < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hx₀_half : x₀ / 2 < 0 := by linarith
  let δ : ℝ := ((x₀ / 2) / M) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos_of_neg_of_neg hx₀_half hM_neg)
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hδ_pos)
    (Iio_mem_nhds (by linarith : x₀ < x₀ / 2))] with p hp
  have hp1_pos : 0 < Real.sqrt p.1 := Real.sqrt_pos.mpr hp.1.1
  have hp1_lt : Real.sqrt p.1 < -(x₀ / 2) / (-M) := by
    have hsq : Real.sqrt p.1 < Real.sqrt δ := Real.sqrt_lt_sqrt hp.1.1.le hp.1.2
    rw [show δ = ((x₀ / 2) / M) ^ 2 from rfl,
      Real.sqrt_sq (div_pos_of_neg_of_neg hx₀_half hM_neg).le] at hsq
    calc Real.sqrt p.1 < (x₀ / 2) / M := hsq
      _ = -(x₀ / 2) / (-M) := by ring
  have hquot : p.2 / Real.sqrt p.1 ≤ M := by
    rw [div_le_iff₀ hp1_pos]
    have hnegM : x₀ / 2 < M * Real.sqrt p.1 := by
      have := mul_lt_mul_of_pos_left hp1_lt (neg_pos.mpr hM_neg)
      rw [mul_div_cancel₀ _ (neg_pos.mpr hM_neg).ne'] at this; linarith
    have hp2 : p.2 < x₀ / 2 := hp.2
    linarith
  exact hquot.trans (min_le_left _ _)

private lemma tendsto_div_sqrt_atTop {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ p.2 / Real.sqrt p.1) (𝓝[>] 0 ×ˢ 𝓝 x₀) atTop := by
  rw [tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hx₀_half : 0 < x₀ / 2 := by linarith
  let δ : ℝ := ((x₀ / 2) / M) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hx₀_half hM_pos)
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hδ_pos)
    (Ioi_mem_nhds (by linarith : x₀ / 2 < x₀))] with p hp
  have hp1_pos : 0 < Real.sqrt p.1 := Real.sqrt_pos.mpr hp.1.1
  have hp1_lt : Real.sqrt p.1 < (x₀ / 2) / M := by
    have hsq : Real.sqrt p.1 < Real.sqrt δ := Real.sqrt_lt_sqrt hp.1.1.le hp.1.2
    rwa [show δ = ((x₀ / 2) / M) ^ 2 from rfl,
      Real.sqrt_sq (div_pos hx₀_half hM_pos).le] at hsq
  have hquot : M ≤ p.2 / Real.sqrt p.1 := by
    rw [le_div_iff₀ hp1_pos]
    have hposM : M * Real.sqrt p.1 < x₀ / 2 := by
      have := mul_lt_mul_of_pos_left hp1_lt hM_pos
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
    have hp2 : x₀ / 2 < p.2 := hp.2
    linarith
  exact (le_max_left _ _).trans hquot

private lemma selfSimilar_heatPDE_diff {n : ℕ} (P : StefanParams n) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ stefanDomain n) (i : Fin (n + 1)) {t x : ℝ} (ht : 0 < t)
    (hx1 : ∀ (h0 : 0 < i.val), ξ.ofLp ⟨i.val - 1, by omega⟩ < x / Real.sqrt t)
    (hx2 : ∀ (hn : i.val < n), x / Real.sqrt t < ξ.ofLp ⟨i.val, hn⟩) :
    let u := stefanSelfSimilar P ξ
    DifferentiableAt ℝ (fun z ↦ u t z) x ∧ DifferentiableAt ℝ (deriv (fun z ↦ u t z)) x :=
  let hd := selfSimilar_heatPDE P hξ i ht hx1 hx2
  ⟨hd.1, hd.2.1⟩

/-- Exact equivalence ↔:
for any `ξ ∈ Ω`, the self-similar profile `u(t, x) = v(x / √t)` with free boundaries
`x_j(t) = ξ_j √t` is a classical increasing solution of the multi-phase Stefan–Riemann problem
if and only if `ξ` satisfies the free-boundary system, equivalently `∇E(ξ) = 0`. -/
theorem isClassicalStefanSolution_selfSimilar_iff {n : ℕ} (P : StefanParams n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) :
    IsClassicalStefanSolution P (stefanSelfSimilar P ξ)
        (fun j t ↦ ξ.ofLp j * Real.sqrt t) ↔
      StefanFreeBoundaryEq P ξ := by
  have hmono := stefanDomain_strictMono hξ
  constructor
  · intro hsol j
    obtain ⟨dx, uxPlus, uxMinus, hdx, hplus, hminus, hst⟩ :=
      ((isClassicalStefanSolution_iff P _ _).mp hsol).2.2.1 j 1 one_pos
    have hdx_val : dx = ξ.ofLp j / 2 := by
      have hsq : HasDerivAt (fun t : ℝ ↦ ξ.ofLp j * Real.sqrt t) (ξ.ofLp j / 2) 1 := by
        refine ((Real.hasDerivAt_sqrt one_ne_zero).const_mul (ξ.ofLp j)).congr_deriv ?_
        rw [Real.sqrt_one]; ring
      exact hdx.unique hsq
    obtain ⟨hplus', hminus'⟩ := selfSimilar_oneSided_derivs P hξ j one_pos
    have hplus_val : uxPlus = phaseBranchDeriv P ξ j.succ (ξ.ofLp j) := by
      have h := (uniqueDiffWithinAt_Ioi (ξ.ofLp j * Real.sqrt 1)).eq_deriv _ hplus hplus'
      simpa [Real.sqrt_one] using h
    have hminus_val : uxMinus = phaseBranchDeriv P ξ j.castSucc (ξ.ofLp j) := by
      have h := (uniqueDiffWithinAt_Iio (ξ.ofLp j * Real.sqrt 1)).eq_deriv _ hminus hminus'
      simpa [Real.sqrt_one] using h
    rw [hdx_val, hplus_val, hminus_val, phaseBranchDeriv_def, phaseBranchDeriv_def] at hst
    have hsucc : j.castSucc.succ = j.succ.castSucc := by ext; simp
    rw [hsucc] at hst
    have halg : P.d j * ξ.ofLp j / 2 +
          P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.succ) / (P.a j.succ * cdfDiff P ξ j.succ) -
          P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
            deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
              (P.a j.castSucc * cdfDiff P ξ j.castSucc) =
        P.d j * (ξ.ofLp j / 2) +
          P.k j.succ * ((P.u j.succ.succ - P.u j.succ.castSucc) /
            (P.a j.succ * cdfDiff P ξ j.succ) * deriv stefanCDF (ξ.ofLp j / P.a j.succ)) -
          P.k j.castSucc * ((P.u j.succ.castSucc - P.u j.castSucc.castSucc) /
            (P.a j.castSucc * cdfDiff P ξ j.castSucc) *
              deriv stefanCDF (ξ.ofLp j / P.a j.castSucc)) := by ring
    exact halg.trans hst
  · intro hfb
    rw [isClassicalStefanSolution_iff]
    refine ⟨fun t ht ↦ ?_, fun i t ht y hy1 hy2 ↦ ?_, fun j t ht ↦ ?_, ?_, ?_⟩
    · have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      refine ⟨(continuous_stefanProfile P hξ).comp (continuous_id.div_const _),
        (stefanProfile_strictMono P hξ).comp (fun _ _ hab ↦ div_lt_div_of_pos_right hab hsqrt),
        fun _ _ hab ↦ mul_lt_mul_of_pos_right (hmono hab) hsqrt, fun j ↦ ?_⟩
      rw [stefanSelfSimilar_def, mul_div_cancel_right₀ _ hsqrt.ne']
      exact stefanProfile_at_interface P hξ j
    · have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have h1 : ∀ (h0 : 0 < i.val), ξ.ofLp ⟨i.val - 1, by omega⟩ < y / Real.sqrt t :=
        fun h0 ↦ (lt_div_iff₀ hsqrt).mpr (hy1 h0)
      have h2 : ∀ (hn : i.val < n), y / Real.sqrt t < ξ.ofLp ⟨i.val, hn⟩ :=
        fun hn ↦ (div_lt_iff₀ hsqrt).mpr (hy2 hn)
      have hd := selfSimilar_heatPDE P hξ i ht h1 h2
      exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
    · have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      obtain ⟨hplus, hminus⟩ := selfSimilar_oneSided_derivs P hξ j ht
      have hdx : HasDerivAt (fun τ : ℝ ↦ ξ.ofLp j * Real.sqrt τ)
          (ξ.ofLp j / (2 * Real.sqrt t)) t :=
        ((Real.hasDerivAt_sqrt ht.ne').const_mul (ξ.ofLp j)).congr_deriv (by ring)
      refine ⟨ξ.ofLp j / (2 * Real.sqrt t),
        phaseBranchDeriv P ξ j.succ (ξ.ofLp j) / Real.sqrt t,
        phaseBranchDeriv P ξ j.castSucc (ξ.ofLp j) / Real.sqrt t,
        hdx, hplus, hminus, ?_⟩
      rw [phaseBranchDeriv_def, phaseBranchDeriv_def]
      have hsucc : j.castSucc.succ = j.succ.castSucc := by ext; simp
      rw [hsucc]
      have heq_num : P.d j * (ξ.ofLp j / (2 * Real.sqrt t)) +
          P.k j.succ * ((P.u j.succ.succ - P.u j.succ.castSucc) /
            (P.a j.succ * cdfDiff P ξ j.succ) *
              deriv stefanCDF (ξ.ofLp j / P.a j.succ) / Real.sqrt t) -
          P.k j.castSucc * ((P.u j.succ.castSucc - P.u j.castSucc.castSucc) /
            (P.a j.castSucc * cdfDiff P ξ j.castSucc) *
              deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) / Real.sqrt t) =
          (P.d j * ξ.ofLp j / 2 +
            P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
              deriv stefanCDF (ξ.ofLp j / P.a j.succ) / (P.a j.succ * cdfDiff P ξ j.succ) -
            P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
              deriv stefanCDF (ξ.ofLp j / P.a j.castSucc) /
                (P.a j.castSucc * cdfDiff P ξ j.castSucc)) / Real.sqrt t := by ring
      rw [heq_num, hfb j, zero_div]
    · exact fun _ hx₀ ↦ (tendsto_stefanProfile_atBot P ξ).comp (tendsto_div_sqrt_atBot hx₀)
    · exact fun _ hx₀ ↦ (tendsto_stefanProfile_atTop P hξ).comp (tendsto_div_sqrt_atTop hx₀)

end Papers.arxiv_2308_07055

end
