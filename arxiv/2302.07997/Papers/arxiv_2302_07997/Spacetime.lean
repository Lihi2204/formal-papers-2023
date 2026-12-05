module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# 4D Spacetime, 3D Space, and Mostly-Positive Minkowski Metric

This module provides the lightweight 4-dimensional spacetime and 3-dimensional spatial Euclidean
carriers together with the mostly-positive Minkowski metric `η = diag(-1, 1, 1, 1)` used across
the formalization of Escalante and Zavala-Pérez (`arXiv:2302.07997v1`).

## Main declarations

- `Papers.arxiv_2302_07997.Spacetime`, `Space3`: canonical Euclidean models `ℝ⁴` and `ℝ³`.
- `Papers.arxiv_2302_07997.spacetimeBasis`, `space3Basis`: standard coordinate bases.
- `Papers.arxiv_2302_07997.minkowskiEta`: metric tensor components `η_{μν} = diag(-1, 1, 1, 1)`.
- `Papers.arxiv_2302_07997.minkowskiBilin4CLM`, `minkowskiBilin4`: continuous and algebraic
  mostly-positive Minkowski bilinear forms on `Spacetime`, with symmetry and nondegeneracy.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 1:
- Mostly-positive convention `(-,+,+,+)` (line 36): `minkowskiEta`, `minkowskiBilin4CLM`,
  `minkowskiBilin4`, `minkowskiBilin4_isSymm`, `minkowskiBilin4_nondegenerate`.

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

/-- Four-dimensional spacetime `ℝ⁴` (coordinate `0` is time, `1, 2, 3` are spatial). -/
public abbrev Spacetime := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional spatial slice `ℝ³`. -/
public abbrev Space3 := EuclideanSpace ℝ (Fin 3)

public section

/-- Standard coordinate basis vectors of 4D spacetime. -/
def spacetimeBasis (μ : Fin 4) : Spacetime :=
  EuclideanSpace.basisFun (Fin 4) ℝ μ

lemma spacetimeBasis_def (μ : Fin 4) :
    spacetimeBasis μ = EuclideanSpace.basisFun (Fin 4) ℝ μ := by rfl

@[simp]
theorem spacetimeBasis_apply (μ ν : Fin 4) :
    spacetimeBasis μ ν = if ν = μ then 1 else 0 := by
  simp [spacetimeBasis_def, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Standard coordinate basis vectors of 3D space. -/
def space3Basis (i : Fin 3) : Space3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

lemma space3Basis_def (i : Fin 3) :
    space3Basis i = EuclideanSpace.basisFun (Fin 3) ℝ i := by rfl

@[simp]
theorem space3Basis_apply (i j : Fin 3) :
    space3Basis i j = if j = i then 1 else 0 := by
  simp [space3Basis_def, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Mostly-positive Minkowski metric entries `η_{μν} = η^{μν} = diag(-1, 1, 1, 1)`. -/
def minkowskiEta (μ ν : Fin 4) : ℝ :=
  if μ = ν then (if μ = 0 then -1 else 1) else 0

lemma minkowskiEta_def (μ ν : Fin 4) :
    minkowskiEta μ ν = if μ = ν then (if μ = 0 then -1 else 1) else 0 := by rfl

@[simp]
theorem minkowskiEta_zero_zero : minkowskiEta 0 0 = -1 := by
  simp [minkowskiEta_def]

@[simp]
theorem minkowskiEta_succ_succ (i j : Fin 3) :
    minkowskiEta i.succ j.succ = if i = j then 1 else 0 := by
  simp [minkowskiEta_def, Fin.succ_inj, Fin.succ_ne_zero]

@[simp]
theorem minkowskiEta_zero_succ (i : Fin 3) : minkowskiEta 0 i.succ = 0 := by
  simp [minkowskiEta_def, (Fin.succ_ne_zero i).symm]

@[simp]
theorem minkowskiEta_succ_zero (i : Fin 3) : minkowskiEta i.succ 0 = 0 := by
  simp [minkowskiEta_def, Fin.succ_ne_zero]

theorem minkowskiEta_comm (μ ν : Fin 4) : minkowskiEta μ ν = minkowskiEta ν μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · simp [minkowskiEta_def, h, Ne.symm h]

@[simp]
theorem minkowskiEta_mul_self_sum (μ ρ : Fin 4) :
    ∑ ν : Fin 4, minkowskiEta μ ν * minkowskiEta ν ρ = if μ = ρ then 1 else 0 := by
  fin_cases μ <;> fin_cases ρ <;> simp [minkowskiEta_def]

@[simp]
theorem minkowskiEta_trace : ∑ μ : Fin 4, minkowskiEta μ μ = 2 := by
  simp [Fin.sum_univ_four, minkowskiEta_def]
  norm_num

private def projS4 (μ : Fin 4) : Spacetime →L[ℝ] ℝ :=
  EuclideanSpace.proj μ

/-- Continuous Minkowski bilinear form `g(u, v) = -u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` on
`Spacetime`. -/
def minkowskiBilin4CLM : Spacetime →L[ℝ] Spacetime →L[ℝ] ℝ :=
  -((projS4 0).smulRight (projS4 0)) + (projS4 1).smulRight (projS4 1) +
    (projS4 2).smulRight (projS4 2) + (projS4 3).smulRight (projS4 3)

@[simp]
theorem minkowskiBilin4CLM_apply (u v : Spacetime) :
    minkowskiBilin4CLM u v =
      -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [minkowskiBilin4CLM, _root_.add_apply, _root_.neg_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, projS4, EuclideanSpace.proj]
  rfl

theorem minkowskiBilin4CLM_eq_sum (u v : Spacetime) :
    minkowskiBilin4CLM u v = ∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiEta μ ν * u μ * v ν := by
  simp only [Fin.sum_univ_four, minkowskiEta_def, minkowskiBilin4CLM_apply]
  norm_num

/-- Algebraic Minkowski bilinear form on `Spacetime`. -/
def minkowskiBilin4 : LinearMap.BilinForm ℝ Spacetime :=
  minkowskiBilin4CLM.toBilinForm

theorem minkowskiBilin4_def : minkowskiBilin4 = minkowskiBilin4CLM.toBilinForm := by rfl

@[simp]
theorem minkowskiBilin4_apply (u v : Spacetime) :
    minkowskiBilin4 u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 :=
  minkowskiBilin4CLM_apply u v

theorem minkowskiBilin4_isSymm : minkowskiBilin4.IsSymm :=
  ⟨fun u v ↦ by simp only [minkowskiBilin4_apply]; ring⟩

theorem minkowskiBilin4_nondegenerate : minkowskiBilin4.Nondegenerate := by
  have hsep : ∀ u : Spacetime, (∀ v, minkowskiBilin4 u v = 0) → u = 0 := by
    intro u hu
    ext μ
    have hμ := hu (spacetimeBasis μ)
    fin_cases μ
    · have h0 : -(u 0) = 0 := by
        simpa [minkowskiBilin4_apply, spacetimeBasis_apply] using hμ
      exact neg_eq_zero.mp h0
    · simpa [minkowskiBilin4_apply, spacetimeBasis_apply] using hμ
    · simpa [minkowskiBilin4_apply, spacetimeBasis_apply] using hμ
    · simpa [minkowskiBilin4_apply, spacetimeBasis_apply] using hμ
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [minkowskiBilin4_isSymm.eq]; exact hv u⟩

theorem minkowskiBilin4CLM_isSymm : minkowskiBilin4CLM.toBilinForm.IsSymm :=
  minkowskiBilin4_isSymm

theorem minkowskiBilin4CLM_nondegenerate : minkowskiBilin4CLM.toBilinForm.Nondegenerate :=
  minkowskiBilin4_nondegenerate

end

end Papers.arxiv_2302_07997

end
