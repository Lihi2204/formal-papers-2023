module

/- Source paper attribution (adapted work):
   Adapted from: V. A. Goloveshkin, A. G. Kudryavtsev, N. N. Myagkov,
   "Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean,
   Part I: case of ``separation'' of variables", arXiv:2305.11893 (v1),
   https://arxiv.org/abs/2305.11893v1. Copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_11893.Defs
public import Papers.arxiv_2305_11893.PlanarHelmholtz
public import Papers.arxiv_2305_11893.TravelingWaveHelmholtz
public import Papers.arxiv_2305_11893.SeparationOfVariables
public import Papers.arxiv_2305_11893.TrigSolutions
public import Papers.arxiv_2305_11893.MixedSinhSolutions
public import Papers.arxiv_2305_11893.MixedCoshSolutions
public import Papers.arxiv_2305_11893.DegenerateSolutions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Concrete Intended-Domain and Non-Tautology Witnesses for the Charney–Obukhov Equation

Explicit non-degenerate witnesses on both the global spacetime domain `ℝ × ℝ³` and bounded
ocean-slab domains for all nine separated-variable solution families of the (3 + 1)-dimensional
nonlinear Charney–Obukhov equation with rigid-lid and flat-bottom boundary conditions, together
with general 3D traveling-wave Helmholtz and superposition witnesses, separated superposition,
non-constant zonal-flow, pure-wave non-solution, and negative non-tautology witnesses, from
V. A. Goloveshkin, A. G. Kudryavtsev, and N. N. Myagkov, *Solutions of the (3 + 1) dimensional
Charney-Obukhov equation for the ocean, Part I: case of ``separation'' of variables*
(`arXiv:2305.11893v1`).

## Main declarations

- `Papers.arxiv_2305_11893.sol2Denom_witness`, `Papers.arxiv_2305_11893.sol3Denom_witness`,
  `Papers.arxiv_2305_11893.sol4Denom_witness`, `Papers.arxiv_2305_11893.sol7Denom_witness`:
  explicit nonvanishing evaluations of the boundary-condition denominators at the witness
  parameters.
- `Papers.arxiv_2305_11893.sol1_witness` through `Papers.arxiv_2305_11893.sol9_witness`:
  concrete global witnesses for all nine separated-variable solution families, establishing
  positive depth `0 < H`, nonvanishing denominators, nonzero wave derivative `∂₀ F(0) ≠ 0`, PDE
  satisfaction, boundary satisfaction, and (for Solution 1) nonzero interior boundary-operator
  value at `z = π / 2`.
- `Papers.arxiv_2305_11893.sol1_oceanSlab_witness`: concrete physical ocean-slab witness for
  Solution 1 on a nontrivial bounded open disk `Metric.ball 0 2`, time interval `Set.Icc 0 1`,
  and horizontal disk `Metric.ball 0 1` with `H = π`.
- `Papers.arxiv_2305_11893.travelingWave_witness`,
  `Papers.arxiv_2305_11893.travelingWave_superposition_witness`: concrete non-separated 3D
  traveling-wave Helmholtz and superposition witnesses with non-constant vertical shear flow.
- `Papers.arxiv_2305_11893.superposition_witness`: concrete superposition of two distinct nonzero
  planar Helmholtz modes solving both the Charney–Obukhov equation and the boundary conditions via
  Solution 1.
- `Papers.arxiv_2305_11893.zonal_flow_witness`: non-constant pure zonal shear flow
  `zonalStreamFun Real.cos` solving both the Charney–Obukhov equation and the boundary conditions.
- `Papers.arxiv_2305_11893.pure_wave_failure_witness`: concrete failure witness showing that a
  pure separated wave `separatedStreamFun Real.sin 0 1 (planarHelmholtzSinCos 1)` with zero zonal
  flow fails to solve the Charney–Obukhov equation.
- `Papers.arxiv_2305_11893.not_isCharneyObukhovSolOn_coord_zero`,
  `Papers.arxiv_2305_11893.not_satisfiesCharneyObukhovBCOn_half_height`: negative non-tautology
  witnesses showing that `IsCharneyObukhovSolOn` rejects `p(t, x, y, z) = x` when `β ≠ 0` and
  that `SatisfiesCharneyObukhovBCOn` rejects a Solution 1 streamfunction at the mismatched lid
  height `π / 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.11893v1`):
- Introduction (lines 52–53), `\eqref{eq1}`–`\eqref{eq2}` (lines 57–93), `\eqref{eq32}`
  (lines 376–380): `Papers.arxiv_2305_11893.travelingWave_witness`,
  `Papers.arxiv_2305_11893.travelingWave_superposition_witness`,
  `Papers.arxiv_2305_11893.superposition_witness`, `Papers.arxiv_2305_11893.zonal_flow_witness`,
  `Papers.arxiv_2305_11893.pure_wave_failure_witness`,
  `Papers.arxiv_2305_11893.not_isCharneyObukhovSolOn_coord_zero`,
  `Papers.arxiv_2305_11893.not_satisfiesCharneyObukhovBCOn_half_height`.
- Solutions 1–9 (`\eqref{eq3}`–`\eqref{eq31}`, lines 95–375):
  `Papers.arxiv_2305_11893.sol1_witness`, `Papers.arxiv_2305_11893.sol1_oceanSlab_witness`,
  `Papers.arxiv_2305_11893.sol2Denom_witness`, `Papers.arxiv_2305_11893.sol2_witness`,
  `Papers.arxiv_2305_11893.sol3Denom_witness`, `Papers.arxiv_2305_11893.sol3_witness`,
  `Papers.arxiv_2305_11893.sol4Denom_witness`, `Papers.arxiv_2305_11893.sol4_witness`,
  `Papers.arxiv_2305_11893.sol5_witness`, `Papers.arxiv_2305_11893.sol6_witness`,
  `Papers.arxiv_2305_11893.sol7Denom_witness`, `Papers.arxiv_2305_11893.sol7_witness`,
  `Papers.arxiv_2305_11893.sol8_witness`, `Papers.arxiv_2305_11893.sol9_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open Set TauCeti.PDE

/-! ### 1. Private Trigonometric Derivative Helpers -/

section Helpers

private lemma contDiff_sin_clm {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w ↦ Real.sin (L w)) :=
  Real.contDiff_sin.comp L.contDiff

private lemma contDiff_cos_clm {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w ↦ Real.cos (L w)) :=
  Real.contDiff_cos.comp L.contDiff

private lemma coordinateDeriv_sin_clm {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (i : Fin d) :
    TauCeti.coordinateDeriv [i] (fun w ↦ Real.sin (L w)) =
      fun w ↦ L (EuclideanSpace.single i 1) * Real.cos (L w) := by
  ext w
  have hd := ((Real.hasDerivAt_sin (L w)).comp_hasFDerivAt w L.hasFDerivAt).fderiv
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  simp [mul_comm]

private lemma coordinateDeriv_cos_clm {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (i : Fin d) :
    TauCeti.coordinateDeriv [i] (fun w ↦ Real.cos (L w)) =
      fun w ↦ -L (EuclideanSpace.single i 1) * Real.sin (L w) := by
  ext w
  have hd := ((Real.hasDerivAt_cos (L w)).comp_hasFDerivAt w L.hasFDerivAt).fderiv
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  simp [mul_comm, neg_mul]

private lemma coordinateDeriv_two_sin_clm {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.coordinateDeriv [i, i] (fun x ↦ Real.sin (L x)) w =
      -(L (EuclideanSpace.single i 1) ^ 2) * Real.sin (L w) := by
  rw [TauCeti.coordinateDeriv_cons, coordinateDeriv_sin_clm]
  have hd := (((Real.hasDerivAt_cos (L w)).const_mul
    (L (EuclideanSpace.single i 1))).comp_hasFDerivAt w L.hasFDerivAt).fderiv
  have h0 := congrArg (fun M : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ M (EuclideanSpace.single i 1)) hd
  simp only [Function.comp_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
  rw [h0]
  ring

private lemma coordinateDeriv_two_cos_clm {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.coordinateDeriv [i, i] (fun x ↦ Real.cos (L x)) w =
      -(L (EuclideanSpace.single i 1) ^ 2) * Real.cos (L w) := by
  rw [TauCeti.coordinateDeriv_cons, coordinateDeriv_cos_clm]
  have hd := (((Real.hasDerivAt_sin (L w)).const_mul
    (-L (EuclideanSpace.single i 1))).comp_hasFDerivAt w L.hasFDerivAt).fderiv
  have h0 := congrArg (fun M : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ M (EuclideanSpace.single i 1)) hd
  simp only [Function.comp_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
  rw [h0]
  ring

end Helpers

/-! ### 2. Concrete Global and Ocean-Slab Witnesses for Solutions 1–9 -/

section SolutionWitnesses

private lemma sol1_witness_interior_bc_eq :
    charneyObukhovBCOp (sol1StreamFun 1 1 Real.pi 1 1 (planarHelmholtzSinCos 1)) 0
        (slabJoin 0 (Real.pi / 2)) = -1 := by
  have hF2 : ContDiff ℝ 2 (planarHelmholtzSinCos 1) :=
    (isPlanarHelmholtz_planarHelmholtzSinCos 1).contDiff_top.of_le le_top
  rw [sol1_charneyObukhovBCOp_eq (β := 1) Real.pi_ne_zero one_ne_zero hF2.contDiffAt,
    sol1BCFormula_apply]
  have hpt : WithLp.toLp 2 ![slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 0 - 1 * 0,
      slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 1] = 0 := by
    ext i
    fin_cases i <;> simp
  rw [hpt, coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  simp only [slabJoin_apply_two, Nat.cast_one, mul_one]
  rw [show Real.pi * (Real.pi / 2) / Real.pi = Real.pi / 2 by field_simp [Real.pi_ne_zero],
    Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]

/-- Concrete non-degenerate global witness for Solution 1 with `β = 1`, `V = 1`, `H = π`,
`P = 1`, `n = 1`, and `F = planarHelmholtzSinCos 1`, including nonzero interior boundary-operator
value at `z = π / 2`. -/
theorem sol1_witness :
    (0 : ℝ) < Real.pi ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 1) 0 ≠ 0 ∧
      charneyObukhovBCOp (sol1StreamFun 1 1 Real.pi 1 1 (planarHelmholtzSinCos 1)) 0
        (slabJoin 0 (Real.pi / 2)) ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol1StreamFun 1 1 Real.pi 1 1 (planarHelmholtzSinCos 1)) ∧
      SatisfiesCharneyObukhovBCOn Real.pi Set.univ Set.univ
        (sol1StreamFun 1 1 Real.pi 1 1 (planarHelmholtzSinCos 1)) := by
  have hF : IsPlanarHelmholtz (Real.pi ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2)
      (planarHelmholtzSinCos 1) := by
    simpa [show Real.pi ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 = (1 : ℝ) ^ 2 by
      simp [Real.pi_ne_zero]] using isPlanarHelmholtz_planarHelmholtzSinCos 1
  have hsol := sol1_solution (β := 1) (V := 1) (P := 1) Real.pi_ne_zero one_ne_zero hF
  refine ⟨Real.pi_pos, ?_, ?_, hsol.1, hsol.2⟩
  · rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
    exact one_ne_zero
  · rw [sol1_witness_interior_bc_eq]
    norm_num

/-- Concrete non-degenerate ocean-slab witness for Solution 1 on the nontrivial bounded open disk
`Metric.ball 0 2`, time interval `Set.Icc (0 : ℝ) 1`, and horizontal disk `Metric.ball 0 1`
with depth `H = π`. -/
theorem sol1_oceanSlab_witness :
    (0 : ℝ) < Real.pi ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1 ∧
      ((0 : ℝ), slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2)) ∈
        oceanSlabDomain 1 Real.pi (Metric.ball 0 2) ∧
      IsCharneyObukhovSolOn 1 (oceanSlabDomain 1 Real.pi (Metric.ball 0 2))
        (sol1StreamFun 1 1 Real.pi 1 1 (planarHelmholtzSinCos 1)) ∧
      SatisfiesCharneyObukhovBCOn Real.pi (Set.Icc (0 : ℝ) 1)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (sol1StreamFun 1 1 Real.pi 1 1 (planarHelmholtzSinCos 1)) := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  have hF : IsPlanarHelmholtzOn (Real.pi ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2) Ω
      (planarHelmholtzSinCos 1) := by
    have hglob : IsPlanarHelmholtz (Real.pi ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2)
        (planarHelmholtzSinCos 1) := by
      simpa [show Real.pi ^ 2 * ((1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2 = (1 : ℝ) ^ 2 by
        simp [Real.pi_ne_zero]] using isPlanarHelmholtz_planarHelmholtzSinCos 1
    exact hglob.isPlanarHelmholtzOn Ω
  have hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ xh ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      WithLp.toLp 2 ![xh 0 - 1 * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro t ht xh hxh
    rw [Metric.mem_ball, dist_zero_right] at hxh
    change WithLp.toLp 2 ![xh 0 - 1 * t, xh 1] ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
    rw [Metric.mem_ball, dist_zero_right]
    have heq : WithLp.toLp 2 ![xh 0 - 1 * t, xh 1] =
        xh - t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [heq]
    have hnorm : ‖t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 := by
      rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
        abs_of_nonneg ht.1]
      exact ht.2
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hsol := sol1_solution_oceanSlab (β := 1) (V := 1) (P := 1) Real.pi_pos one_ne_zero hF hdom
  have hmem : ((0 : ℝ), slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2)) ∈
      oceanSlabDomain 1 Real.pi (Metric.ball 0 2) := by
    rw [mem_oceanSlabDomain]
    refine ⟨?_, ?_, ?_⟩
    · have h0 : WithLp.toLp 2 ![slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 0 - 1 * 0,
          slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 1] = 0 := by
        ext i
        fin_cases i <;> simp
      rw [h0]
      simp
    · simp only [slabJoin_apply_two]
      positivity
    · simp only [slabJoin_apply_two]
      linarith [Real.pi_pos]
  refine ⟨Real.pi_pos, by simp, by simp, by simp, hmem, hsol.1, hsol.2⟩

private lemma sin_three_pi_div_four :
    Real.sin (3 * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
  rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]

private lemma cos_three_pi_div_four :
    Real.cos (3 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
  rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]

private lemma sin_five_pi_div_four :
    Real.sin (5 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
  rw [show 5 * (Real.pi / 4) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_four]

private lemma cos_five_pi_div_four :
    Real.cos (5 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
  rw [show 5 * (Real.pi / 4) = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_four]

/-- Explicit denominator evaluation `sol2Denom 3 5 (π / 4) = -4`. -/
theorem sol2Denom_witness : sol2Denom 3 5 (Real.pi / 4) = -4 := by
  rw [sol2Denom_apply, sin_three_pi_div_four, cos_three_pi_div_four,
    sin_five_pi_div_four, cos_five_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Concrete non-degenerate global witness for Solution 2 with `β = 1`, `V = 1`, `kz = 3`,
`Kr = 4`, `K = 5`, `H = π / 4`, and `F = planarHelmholtzSinCos 4`. -/
theorem sol2_witness :
    (0 : ℝ) < Real.pi / 4 ∧
      sol2Denom 3 5 (Real.pi / 4) ≠ 0 ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 4) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol2StreamFun 1 1 (Real.pi / 4) 3 5 (planarHelmholtzSinCos 4)) ∧
      SatisfiesCharneyObukhovBCOn (Real.pi / 4) Set.univ Set.univ
        (sol2StreamFun 1 1 (Real.pi / 4) 3 5 (planarHelmholtzSinCos 4)) := by
  have hden : sol2Denom 3 5 (Real.pi / 4) ≠ 0 := by
    rw [sol2Denom_witness]
    norm_num
  have hsol := sol2_solution (β := 1) (V := 1) (by norm_num : (5 : ℝ) ^ 2 = 3 ^ 2 + 4 ^ 2)
    (by norm_num) hden (isPlanarHelmholtz_planarHelmholtzSinCos 4)
  refine ⟨div_pos Real.pi_pos (by norm_num), hden, ?_, hsol.1, hsol.2⟩
  rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  norm_num

/-- Explicit denominator evaluation `sol3Denom 3 5 (π / 4) = -4`. -/
theorem sol3Denom_witness : sol3Denom 3 5 (Real.pi / 4) = -4 := by
  rw [sol3Denom_apply, sin_three_pi_div_four, cos_three_pi_div_four,
    sin_five_pi_div_four, cos_five_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Concrete non-degenerate global witness for Solution 3 with `β = 1`, `V = 1`, `kz = 3`,
`Kr = 4`, `K = 5`, `H = π / 4`, and `F = planarHelmholtzSinCos 4`. -/
theorem sol3_witness :
    (0 : ℝ) < Real.pi / 4 ∧
      sol3Denom 3 5 (Real.pi / 4) ≠ 0 ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 4) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol3StreamFun 1 1 (Real.pi / 4) 3 5 (planarHelmholtzSinCos 4)) ∧
      SatisfiesCharneyObukhovBCOn (Real.pi / 4) Set.univ Set.univ
        (sol3StreamFun 1 1 (Real.pi / 4) 3 5 (planarHelmholtzSinCos 4)) := by
  have hden : sol3Denom 3 5 (Real.pi / 4) ≠ 0 := by
    rw [sol3Denom_witness]
    norm_num
  have hsol := sol3_solution (β := 1) (V := 1) (by norm_num : (5 : ℝ) ^ 2 = 3 ^ 2 + 4 ^ 2)
    (by norm_num) hden (isPlanarHelmholtz_planarHelmholtzSinCos 4)
  refine ⟨div_pos Real.pi_pos (by norm_num), hden, ?_, hsol.1, hsol.2⟩
  rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  norm_num

/-- Explicit denominator evaluation and nonvanishing for Solution 4 at `kz = 3`, `K = 4`,
`H = π / 2`. -/
theorem sol4Denom_witness :
    sol4Denom 3 4 (Real.pi / 2) = 4 * Real.sinh (3 * Real.pi / 2) ∧
      sol4Denom 3 4 (Real.pi / 2) ≠ 0 := by
  have heq : sol4Denom 3 4 (Real.pi / 2) = 4 * Real.sinh (3 * Real.pi / 2) := by
    rw [sol4Denom_apply, show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
      show 3 * (Real.pi / 2) = 3 * Real.pi / 2 by ring, Real.sin_two_pi, Real.cos_two_pi]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < Real.sinh (3 * Real.pi / 2) :=
    Real.sinh_pos_iff.mpr (by linarith [Real.pi_pos])
  linarith

/-- Concrete non-degenerate global witness for Solution 4 with `β = 1`, `V = 1`, `kz = 3`,
`Kr = 5`, `K = 4`, `H = π / 2`, and `F = planarHelmholtzSinCos 5`. -/
theorem sol4_witness :
    (0 : ℝ) < Real.pi / 2 ∧
      sol4Denom 3 4 (Real.pi / 2) ≠ 0 ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 5) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol4StreamFun 1 1 3 4 (Real.pi / 2) (planarHelmholtzSinCos 5)) ∧
      SatisfiesCharneyObukhovBCOn (Real.pi / 2) Set.univ Set.univ
        (sol4StreamFun 1 1 3 4 (Real.pi / 2) (planarHelmholtzSinCos 5)) := by
  have hsol := sol4_solution_univ (β := 1) (V := 1) (isPlanarHelmholtz_planarHelmholtzSinCos 5)
    (by norm_num : (4 : ℝ) ^ 2 = -(3 : ℝ) ^ 2 + 5 ^ 2) (by norm_num) sol4Denom_witness.2
  refine ⟨div_pos Real.pi_pos (by norm_num), sol4Denom_witness.2, ?_, hsol.1, hsol.2⟩
  rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  norm_num

/-- Concrete non-degenerate global witness for Solution 5 with `β = 1`, `V = 1`, `kz = 5`,
`Kr = 3`, `K = 4`, `H = 1`, and `F = planarHelmholtzSinCos 3`. -/
theorem sol5_witness :
    (0 : ℝ) < 1 ∧
      sol5Denom 5 4 1 ≠ 0 ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 3) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol5StreamFun 1 1 5 4 1 (planarHelmholtzSinCos 3)) ∧
      SatisfiesCharneyObukhovBCOn 1 Set.univ Set.univ
        (sol5StreamFun 1 1 5 4 1 (planarHelmholtzSinCos 3)) := by
  have hden : sol5Denom 5 4 1 ≠ 0 :=
    sol5Denom_ne_zero one_ne_zero (by norm_num : (4 : ℝ) ^ 2 = 5 ^ 2 - 3 ^ 2)
      (by norm_num) (by norm_num)
  have hsol := sol5_solution_univ (β := 1) (V := 1) (isPlanarHelmholtz_planarHelmholtzSinCos 3)
    one_ne_zero (by norm_num) (by norm_num : (4 : ℝ) ^ 2 = 5 ^ 2 - 3 ^ 2) (by norm_num)
  refine ⟨zero_lt_one, hden, ?_, hsol.1, hsol.2⟩
  rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  norm_num

/-- Concrete non-degenerate global witness for Solution 6 with `β = 1`, `V = 1`, `kz = 5`,
`H = 1`, and `F = planarHelmholtzSinCos 5`. -/
theorem sol6_witness :
    (0 : ℝ) < 1 ∧
      sol6Denom 5 1 ≠ 0 ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 5) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol6StreamFun 1 5 1 1 (planarHelmholtzSinCos 5)) ∧
      SatisfiesCharneyObukhovBCOn 1 Set.univ Set.univ
        (sol6StreamFun 1 5 1 1 (planarHelmholtzSinCos 5)) := by
  have hden : sol6Denom 5 1 ≠ 0 := sol6Denom_ne_zero (by norm_num) one_ne_zero
  have hsol := sol6_solution 1 (by norm_num : (5 : ℝ) ≠ 0) one_ne_zero 1
    (isPlanarHelmholtz_planarHelmholtzSinCos 5)
  refine ⟨zero_lt_one, hden, ?_, hsol.1, hsol.2⟩
  rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  norm_num

/-- Explicit denominator evaluation and nonvanishing for Solution 7 at `kz = 3`, `K = 4`,
`H = π / 2`. -/
theorem sol7Denom_witness :
    sol7Denom 3 4 (Real.pi / 2) = 3 * Real.sinh (3 * Real.pi / 2) ∧
      sol7Denom 3 4 (Real.pi / 2) ≠ 0 := by
  have heq : sol7Denom 3 4 (Real.pi / 2) = 3 * Real.sinh (3 * Real.pi / 2) := by
    rw [sol7Denom_apply, show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
      show 3 * (Real.pi / 2) = 3 * Real.pi / 2 by ring, Real.sin_two_pi, Real.cos_two_pi]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < Real.sinh (3 * Real.pi / 2) :=
    Real.sinh_pos_iff.mpr (by linarith [Real.pi_pos])
  linarith

/-- Concrete non-degenerate global witness for Solution 7 with `β = 1`, `V = 1`, `kz = 3`,
`Kr = 5`, `K = 4`, `H = π / 2`, and `F = planarHelmholtzSinCos 5`. -/
theorem sol7_witness :
    (0 : ℝ) < Real.pi / 2 ∧
      sol7Denom 3 4 (Real.pi / 2) ≠ 0 ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 5) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol7StreamFun 1 1 3 4 (Real.pi / 2) (planarHelmholtzSinCos 5)) ∧
      SatisfiesCharneyObukhovBCOn (Real.pi / 2) Set.univ Set.univ
        (sol7StreamFun 1 1 3 4 (Real.pi / 2) (planarHelmholtzSinCos 5)) := by
  have hsol := sol7_solution_univ (β := 1) (V := 1) (isPlanarHelmholtz_planarHelmholtzSinCos 5)
    (by norm_num : (4 : ℝ) ^ 2 = -(3 : ℝ) ^ 2 + 5 ^ 2) (by norm_num) sol7Denom_witness.2
  refine ⟨div_pos Real.pi_pos (by norm_num), sol7Denom_witness.2, ?_, hsol.1, hsol.2⟩
  rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  norm_num

/-- Concrete non-degenerate global witness for Solution 8 with `β = 1`, `V = 1`, `kz = 5`,
`Kr = 3`, `K = 4`, `H = 1`, and `F = planarHelmholtzSinCos 3`. -/
theorem sol8_witness :
    (0 : ℝ) < 1 ∧
      sol8Denom 5 4 1 ≠ 0 ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 3) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol8StreamFun 1 1 5 4 1 (planarHelmholtzSinCos 3)) ∧
      SatisfiesCharneyObukhovBCOn 1 Set.univ Set.univ
        (sol8StreamFun 1 1 5 4 1 (planarHelmholtzSinCos 3)) := by
  have hden : sol8Denom 5 4 1 ≠ 0 :=
    sol8Denom_ne_zero one_ne_zero (by norm_num : (4 : ℝ) ^ 2 = 5 ^ 2 - 3 ^ 2)
      (by norm_num) (by norm_num)
  have hsol := sol8_solution_univ (β := 1) (V := 1) (isPlanarHelmholtz_planarHelmholtzSinCos 3)
    one_ne_zero (by norm_num) (by norm_num : (4 : ℝ) ^ 2 = 5 ^ 2 - 3 ^ 2) (by norm_num)
  refine ⟨zero_lt_one, hden, ?_, hsol.1, hsol.2⟩
  rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  norm_num

/-- Concrete non-degenerate global witness for Solution 9 with `β = 1`, `V = 1`, `kz = 5`,
`H = 1`, and `F = planarHelmholtzSinCos 5`. -/
theorem sol9_witness :
    (0 : ℝ) < 1 ∧
      sol9Denom 5 1 ≠ 0 ∧
      TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 5) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol9StreamFun 1 5 1 1 (planarHelmholtzSinCos 5)) ∧
      SatisfiesCharneyObukhovBCOn 1 Set.univ Set.univ
        (sol9StreamFun 1 5 1 1 (planarHelmholtzSinCos 5)) := by
  have hden : sol9Denom 5 1 ≠ 0 := sol9Denom_ne_zero (by norm_num) one_ne_zero
  have hsol := sol9_solution 1 (by norm_num : (5 : ℝ) ≠ 0) one_ne_zero 1
    (isPlanarHelmholtz_planarHelmholtzSinCos 5)
  refine ⟨zero_lt_one, hden, ?_, hsol.1, hsol.2⟩
  rw [coordinateDeriv_zero_planarHelmholtzSinCos_zero]
  norm_num

end SolutionWitnesses

/-! ### 3. Traveling-Wave 3D Helmholtz, Superposition, and Zonal-Flow Witnesses -/

section StructuralWitnesses

private def mode1L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
    (4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

private def mode2L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) -
    (4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

private lemma mode1_eq :
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) =
      fun w ↦ Real.sin (mode1L w) := by
  ext w
  simp [mode1L]

private lemma mode2_eq :
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (3 * w 1 - 4 * w 2)) =
      fun w ↦ Real.cos (mode2L w) := by
  ext w
  simp [mode2L]

private lemma isSpatialHelmholtz_mode1 :
    IsSpatialHelmholtz 25 (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) := by
  rw [mode1_eq, isSpatialHelmholtz_iff, isSpatialHelmholtzOn_iff]
  refine ⟨(contDiff_sin_clm mode1L).contDiffOn, fun w _ ↦ ?_⟩
  rw [laplacian_eq_sum_coordinateDeriv (contDiff_sin_clm mode1L).contDiffAt]
  simp_rw [coordinateDeriv_two_sin_clm, ← Finset.sum_mul, Fin.sum_univ_three]
  simp [mode1L]
  ring

private lemma isSpatialHelmholtz_mode2 :
    IsSpatialHelmholtz 25 (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (3 * w 1 - 4 * w 2)) := by
  rw [mode2_eq, isSpatialHelmholtz_iff, isSpatialHelmholtzOn_iff]
  refine ⟨(contDiff_cos_clm mode2L).contDiffOn, fun w _ ↦ ?_⟩
  rw [laplacian_eq_sum_coordinateDeriv (contDiff_cos_clm mode2L).contDiffAt]
  simp_rw [coordinateDeriv_two_cos_clm, ← Finset.sum_mul, Fin.sum_univ_three]
  simp [mode2L]
  ring

private lemma travelingWave_U_contDiff :
    ContDiff ℝ 3 (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) :=
  ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).sub
    contDiff_const

private lemma travelingWave_U_ode (z : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.cos (5 * s) - 1 / 25 - 1)) z +
      25 * ((Real.cos (5 * z) - 1 / 25 - 1) + 1) + 1 = 0 := by
  have hd1 : deriv (fun s : ℝ ↦ Real.cos (5 * s) - 1 / 25 - 1) =
      fun s ↦ -5 * Real.sin (5 * s) := by
    ext s
    have h := ((((hasDerivAt_id s).const_mul (5 : ℝ)).cos).sub_const ((1 : ℝ) / 25)).sub_const
      (1 : ℝ)
    simp [mul_comm, neg_mul]
  have hd2 : deriv (deriv (fun s : ℝ ↦ Real.cos (5 * s) - 1 / 25 - 1)) z =
      -25 * Real.cos (5 * z) := by
    rw [hd1]
    have h := (((hasDerivAt_id' z).const_mul (5 : ℝ)).sin).const_mul (-5 : ℝ)
    rw [h.deriv]
    ring
  rw [hd2]
  ring

private lemma mode1_ne_zero :
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) ≠ 0 := by
  intro h0
  have hval := congrFun h0 (WithLp.toLp 2 ![Real.pi / 6, 0, 0])
  change Real.sin (3 * (Real.pi / 6) + 4 * 0) = 0 at hval
  rw [show (3 : ℝ) * (Real.pi / 6) + 4 * 0 = Real.pi / 2 by ring, Real.sin_pi_div_two] at hval
  norm_num at hval

private lemma mode2_ne_zero :
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (3 * w 1 - 4 * w 2)) ≠ 0 := by
  intro h0
  have hval := congrFun h0 0
  simp at hval

private lemma mode1_ne_mode2 :
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) ≠
      fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (3 * w 1 - 4 * w 2) := by
  intro heq
  have hval := congrFun heq 0
  simp at hval

private lemma travelingWave_U_nonconst :
    (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) 0 ≠
      (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) (Real.pi / 5) := by
  simp only [mul_zero, Real.cos_zero]
  rw [show (5 : ℝ) * (Real.pi / 5) = Real.pi by ring, Real.cos_pi]
  norm_num

/-- Concrete non-separated 3D traveling-wave Helmholtz witness with `ψ₁(x, y, z) = sin(3x + 4z)`,
non-constant background flow `U(z) = cos(5z) - 1/25 - 1`, `β = 1`, `V = 1`, and `μ = 25`. -/
theorem travelingWave_witness :
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) ≠ 0 ∧
      TauCeti.coordinateDeriv [0]
          (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) 0 ≠ 0 ∧
      (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) 0 ≠
        (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) (Real.pi / 5) ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (travelingWaveStreamFun
          (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2))
          (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) 1) := by
  refine ⟨mode1_ne_zero, ?_, travelingWave_U_nonconst,
    isCharneyObukhovSolOn_univ_travelingWaveStreamFun isSpatialHelmholtz_mode1
      travelingWave_U_contDiff travelingWave_U_ode⟩
  rw [mode1_eq, coordinateDeriv_sin_clm]
  simp [mode1L]

/-- Concrete 3D traveling-wave superposition witness combining two genuinely non-separated 3D
Helmholtz modes `ψ₁(x, y, z) = sin(3x + 4z)` and `ψ₂(x, y, z) = cos(3y - 4z)` of eigenvalue `25`
over the non-constant background flow `U(z) = cos(5z) - 1/25 - 1`. -/
theorem travelingWave_superposition_witness :
    (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) ≠ 0 ∧
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (3 * w 1 - 4 * w 2)) ≠ 0 ∧
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) ≠
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (3 * w 1 - 4 * w 2)) ∧
      TauCeti.coordinateDeriv [0]
          ((1 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) +
            (2 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (3 * w 1 - 4 * w 2))) 0 ≠ 0 ∧
      (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) 0 ≠
        (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) (Real.pi / 5) ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (travelingWaveStreamFun
          ((1 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (3 * w 0 + 4 * w 2)) +
            (2 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (3 * w 1 - 4 * w 2)))
          (fun z : ℝ ↦ Real.cos (5 * z) - 1 / 25 - 1) 1) := by
  let ψ₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ Real.sin (3 * w 0 + 4 * w 2)
  let ψ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ Real.cos (3 * w 1 - 4 * w 2)
  have hsum := isCharneyObukhovSolOn_travelingWaveStreamFun_sum (β := 1) (V := 1) (μ := 25)
    (Ω := ⊤) (s := (Finset.univ : Finset (Fin 2))) (a := ![(1 : ℝ), 2]) (ψ := ![ψ₁, ψ₂])
    (fun i _ ↦ by
      fin_cases i
      · exact isSpatialHelmholtz_mode1
      · exact isSpatialHelmholtz_mode2)
    travelingWave_U_contDiff travelingWave_U_ode
  simp only [TopologicalSpace.Opens.coe_top, travelingWaveDomain3D_univ, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  refine ⟨mode1_ne_zero, mode2_ne_zero, mode1_ne_mode2, ?_, travelingWave_U_nonconst, hsum⟩
  have hcd1 : ContDiff ℝ 1 ((1 : ℝ) • fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (mode1L w)) :=
    (contDiff_sin_clm mode1L).const_smul (1 : ℝ)
  have hcd2 : ContDiff ℝ 1 ((2 : ℝ) • fun w : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (mode2L w)) :=
    (contDiff_cos_clm mode2L).const_smul (2 : ℝ)
  change TauCeti.coordinateDeriv [0]
    (((1 : ℝ) • fun w ↦ Real.sin (mode1L w)) + ((2 : ℝ) • fun w ↦ Real.cos (mode2L w))) 0 ≠ 0
  rw [TauCeti.coordinateDeriv_add [0] hcd1 hcd2, Pi.add_apply,
    TauCeti.coordinateDeriv_const_smul, TauCeti.coordinateDeriv_const_smul,
    coordinateDeriv_sin_clm, coordinateDeriv_cos_clm]
  simp [mode1L, mode2L]

/-- Concrete superposition witness: two distinct nonzero Helmholtz modes `F₁(x, y) = sin x` and
`F₂(x, y) = cos y` combined as `(1 : ℝ) • F₁ + (2 : ℝ) • F₂` solve both the Charney–Obukhov
equation and the flat-bottom / rigid-lid boundary conditions via Solution 1 and superposition. -/
theorem superposition_witness :
    (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) ≠ 0 ∧
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1)) ≠ 0 ∧
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) ≠
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1)) ∧
      TauCeti.coordinateDeriv [0]
          ((1 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) +
            (2 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1))) 0 ≠ 0 ∧
      IsCharneyObukhovSolOn 1 Set.univ
        (sol1StreamFun 1 1 Real.pi 1 1
          ((1 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) +
            (2 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1)))) ∧
      SatisfiesCharneyObukhovBCOn Real.pi Set.univ Set.univ
        (sol1StreamFun 1 1 Real.pi 1 1
          ((1 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) +
            (2 : ℝ) • (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1)))) := by
  have h1_eq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) =
      fun w ↦ Real.sin (1 * w 0) := by
    ext w; simp
  have h2_eq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1)) =
      fun w ↦ Real.cos (1 * w 1) := by
    ext w; simp
  have hF₁ : IsPlanarHelmholtzOn 1 ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) := by
    simpa [h1_eq] using isPlanarHelmholtz_iff.mp (isPlanarHelmholtz_sin_coord_zero 1)
  have hF₂ : IsPlanarHelmholtzOn 1 ⊤ (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1)) := by
    simpa [h2_eq] using isPlanarHelmholtz_iff.mp (isPlanarHelmholtz_cos_coord_one 1)
  have hcd1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) :=
    contDiff_sin_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hcd2 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1)) :=
    contDiff_cos_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hU_pt : ∀ z : ℝ,
      Real.cos (Real.pi * ↑(1 : ℕ) * z / Real.pi) * 1 -
        1 * Real.pi ^ 2 / (Real.pi ^ 2 * (↑(1 : ℕ) : ℝ) ^ 2) - 1 = Real.cos z - 2 := fun z ↦ by
    simp only [Nat.cast_one]
    field_simp [Real.pi_ne_zero]
    ring
  have hU_eq : (fun z : ℝ ↦
      Real.cos (Real.pi * ↑(1 : ℕ) * z / Real.pi) * 1 -
        1 * Real.pi ^ 2 / (Real.pi ^ 2 * (↑(1 : ℕ) : ℝ) ^ 2) - 1) =
      fun z ↦ Real.cos z - 2 := funext hU_pt
  have hU : ContDiff ℝ 3 (fun z : ℝ ↦
      Real.cos (Real.pi * ↑(1 : ℕ) * z / Real.pi) * 1 -
        1 * Real.pi ^ 2 / (Real.pi ^ 2 * (↑(1 : ℕ) : ℝ) ^ 2) - 1) := by
    rw [hU_eq]
    exact Real.contDiff_cos.sub contDiff_const
  have hode : ∀ z : ℝ,
      -(1 + (Real.cos (Real.pi * ↑(1 : ℕ) * z / Real.pi) * 1 -
          1 * Real.pi ^ 2 / (Real.pi ^ 2 * (↑(1 : ℕ) : ℝ) ^ 2) - 1)) *
        (deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z - 1 * 1) +
        1 * (deriv (deriv (fun s : ℝ ↦
          Real.cos (Real.pi * ↑(1 : ℕ) * s / Real.pi) * 1 -
            1 * Real.pi ^ 2 / (Real.pi ^ 2 * (↑(1 : ℕ) : ℝ) ^ 2) - 1)) z + 1) = 0 := by
    intro z
    have hdu : deriv (fun s : ℝ ↦ Real.cos s - 2) = fun s ↦ -Real.sin s := by
      ext s
      exact ((Real.hasDerivAt_cos s).sub_const 2).deriv
    have hddu : deriv (deriv (fun s : ℝ ↦ Real.cos s - 2)) z = -Real.cos z := by
      rw [hdu]
      exact (Real.hasDerivAt_sin z).neg.deriv
    have hd1 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z = 0 := by simp
    rw [hU_pt z, hU_eq, hddu, hd1]
    ring
  have hpde := isCharneyObukhovSolOn_separatedStreamFun_superposition hF₁ hF₂ (1 : ℝ) (2 : ℝ)
    contDiff_const hU hode
  simp only [TopologicalSpace.Opens.coe_top, travelingWaveDomain_univ] at hpde
  rw [← sol1StreamFun_eq_separated] at hpde
  have hbc := sol1_satisfiesCharneyObukhovBCOn (β := 1) (V := 1) (P := 1) (n := 1)
    Real.pi_ne_zero one_ne_zero ((hcd1.const_smul (1 : ℝ)).add (hcd2.const_smul (2 : ℝ)))
  refine ⟨?_, ?_, ?_, ?_, hpde, hbc⟩
  · intro h0
    have hval := congrFun h0 (WithLp.toLp 2 ![Real.pi / 2, 0])
    simp at hval
  · intro h0
    have hval := congrFun h0 0
    simp at hval
  · intro heq
    have hval := congrFun heq 0
    simp at hval
  · have hcd1_smul : ContDiff ℝ 1
        ((1 : ℝ) • fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (w 0)) :=
      (hcd1.of_le one_le_two).const_smul (1 : ℝ)
    have hcd2_smul : ContDiff ℝ 1
        ((2 : ℝ) • fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (w 1)) :=
      (hcd2.of_le one_le_two).const_smul (2 : ℝ)
    rw [TauCeti.coordinateDeriv_add [0] hcd1_smul hcd2_smul,
      TauCeti.coordinateDeriv_const_smul, TauCeti.coordinateDeriv_const_smul]
    change (1 : ℝ) * TauCeti.coordinateDeriv [0]
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) w)) 0 +
      (2 : ℝ) * TauCeti.coordinateDeriv [0]
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w)) 0 ≠ 0
    rw [coordinateDeriv_sin_clm, coordinateDeriv_cos_clm]
    simp

/-- Concrete witness of a non-constant zonal shear flow `zonalStreamFun Real.cos` solving both
the (3 + 1)-dimensional Charney–Obukhov equation and the boundary conditions. -/
theorem zonal_flow_witness :
    IsCharneyObukhovSolOn 1 Set.univ (zonalStreamFun Real.cos) ∧
      SatisfiesCharneyObukhovBCOn 1 Set.univ Set.univ (zonalStreamFun Real.cos) ∧
      zonalStreamFun Real.cos (0, slabJoin (WithLp.toLp 2 ![0, 1]) 0) ≠
        zonalStreamFun Real.cos (0, slabJoin (WithLp.toLp 2 ![0, 1]) Real.pi) := by
  refine ⟨isCharneyObukhovSolOn_zonalStreamFun 1 Real.contDiff_cos,
    satisfiesCharneyObukhovBCOn_zonalStreamFun 1 Set.univ Set.univ Real.contDiff_cos, ?_⟩
  simp only [zonalStreamFun_apply, slabJoin_apply_one, slabJoin_apply_two, Real.cos_zero,
    Real.cos_pi]
  norm_num

end StructuralWitnesses

/-! ### 4. Negative and Pure-Wave Failure Witnesses -/

section NegativeWitnesses

/-- Concrete pure-wave failure witness: `separatedStreamFun Real.sin 0 1 (planarHelmholtzSinCos 1)`
with zero background zonal flow is not a solution of the Charney–Obukhov equation. -/
theorem pure_wave_failure_witness :
    ¬ IsCharneyObukhovSolOn 1 Set.univ
        (separatedStreamFun Real.sin 0 1 (planarHelmholtzSinCos 1)) := by
  have hF : IsPlanarHelmholtzOn 1 ⊤ (planarHelmholtzSinCos 1) := by
    simpa using isPlanarHelmholtz_planarHelmholtzSinCos 1
  have hFx : TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos 1)
      (WithLp.toLp 2 ![slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 0 - 1 * (0 : ℝ),
        slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 1]) ≠ 0 := by
    have h0 : WithLp.toLp 2 ![slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 0 -
        1 * (0 : ℝ), slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 1] = 0 := by
      ext i
      fin_cases i <;> simp
    rw [h0, coordinateDeriv_zero_planarHelmholtzSinCos_zero]
    exact one_ne_zero
  have hode : -(1 : ℝ) *
      (deriv (deriv Real.sin) (slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 2) -
        1 * Real.sin (slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 2)) +
      1 * Real.sin (slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) 2) ≠ 0 := by
    have hd : deriv (deriv Real.sin) = fun s ↦ -Real.sin s := by
      ext s
      rw [show deriv Real.sin = Real.cos from funext fun t ↦ (Real.hasDerivAt_sin t).deriv]
      exact (Real.hasDerivAt_cos s).deriv
    rw [hd]
    simp only [slabJoin_apply_two, Real.sin_pi_div_two]
    norm_num
  exact not_isCharneyObukhovSolOn_separatedStreamFun_zero_zonal
    (q := ((0 : ℝ), slabJoin (0 : EuclideanSpace ℝ (Fin 2)) (Real.pi / 2)))
    hF (Set.mem_univ _) (by simp) hFx hode

/-- Non-tautology witness for the PDE predicate: the pure coordinate function
`p(t, x, y, z) = x` is not a solution of the Charney–Obukhov equation when `β ≠ 0`. -/
theorem not_isCharneyObukhovSolOn_coord_zero {β : ℝ} (hβ : β ≠ 0) :
    ¬ IsCharneyObukhovSolOn β Set.univ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ q.2 0) := by
  intro hsol
  have hop := (isCharneyObukhovSolOn_iff.mp hsol).2 (0, 0) (Set.mem_univ _)
  rw [charneyObukhovOp_apply] at hop
  have hdt : (fun q : EuclideanSpace ℝ (Fin 3) ↦
      deriv (fun s : ℝ ↦ (s, q).2 0) (0 : ℝ)) = 0 := by
    ext q
    simp
  have hspace1 : ∀ j : Fin 3,
      TauCeti.coordinateDeriv [j] (fun q : EuclideanSpace ℝ (Fin 3) ↦ (0, q).2 0) =
        fun _ ↦ EuclideanSpace.single j (1 : ℝ) 0 := fun j ↦ by
    ext q
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) q
      (EuclideanSpace.single j 1) = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  have hspace3 : ∀ a b j : Fin 3,
      TauCeti.coordinateDeriv [a, b, j] (fun q : EuclideanSpace ℝ (Fin 3) ↦ (0, q).2 0) 0 = 0 :=
    fun a b j ↦ by
      rw [show ([a, b, j] : List (Fin 3)) = [a, b] ++ [j] by rfl,
        TauCeti.coordinateDeriv_append, hspace1 j,
        TauCeti.coordinateDeriv_const _ (by simp), Pi.zero_apply]
  have hd0 : TauCeti.coordinateDeriv [0] (fun q : EuclideanSpace ℝ (Fin 3) ↦ (0, q).2 0) 0 = 1 := by
    rw [hspace1 0]
    simp
  have hd1 : TauCeti.coordinateDeriv [1] (fun q : EuclideanSpace ℝ (Fin 3) ↦ (0, q).2 0) 0 = 0 := by
    rw [hspace1 1]
    simp
  simp only [hdt, TauCeti.coordinateDeriv_zero, Pi.zero_apply, hspace3, hd0, hd1] at hop
  apply hβ
  linarith

/-- Non-tautology witness for the boundary-condition predicate: the Solution 1 streamfunction
tuned to lid height `π` fails `SatisfiesCharneyObukhovBCOn` at the mismatched height `π / 2`. -/
theorem not_satisfiesCharneyObukhovBCOn_half_height :
    ¬ SatisfiesCharneyObukhovBCOn (Real.pi / 2) Set.univ Set.univ
        (sol1StreamFun 1 1 Real.pi 1 1 (planarHelmholtzSinCos 1)) := by
  intro hbc
  have htop := ((satisfiesCharneyObukhovBCOn_iff.mp hbc) 0 (Set.mem_univ _) 0 (Set.mem_univ _)).2
  rw [sol1_witness_interior_bc_eq] at htop
  norm_num at htop

end NegativeWitnesses

end Papers.arxiv_2305_11893
