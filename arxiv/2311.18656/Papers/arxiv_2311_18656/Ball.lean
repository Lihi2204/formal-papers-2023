module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bialas-Ciez, D. J. Kenne, A. Sommariva,
   M. Vianello, "Evaluating Lebesgue constants by Chebyshev polynomial meshes on cube, simplex
   and ball", arXiv:2311.18656, https://arxiv.org/abs/2311.18656v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.Basic
public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.ChebyshevCube
public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.Videnskii
public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.SubperiodicTrig
public import Papers.arxiv_2311_18656.Cube

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Evaluating Lebesgue Constants by Chebyshev Polynomial Meshes on the Euclidean Ball

Formalization of Section 2.3 of Bialas-Ciez, Kenne, Sommariva, and Vianello,
"Evaluating Lebesgue constants by Chebyshev polynomial meshes on cube, simplex and ball"
(`arXiv:2311.18656v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
subperiodic trigonometric Chebyshev norming (`sigmaTrigMap`, `subperiodicTrigMesh_bound`,
`sigmaTrigMap_equispaced_periodic`), generalized spherical coordinates (`sphericalMap`,
`sphericalCoordBox`, `sphericalMap_surjOn`), the composed cube-to-ball map (`ballAngleLift`,
`ballSphereChebMap`, `ballSphereChebMap_image_unitCube`), product Chebyshev ball grids
(`ballChebyshevGrid`, `ballChebyshevLobattoGrid`), admissible polynomial meshes on the unit ball,
general Euclidean balls, and finite unions of balls (`isPolyNormingSet_ballGrid`,
`admissiblePolyMesh_ballChebyshevGrid`, `admissiblePolyMesh_ballChebyshevLobattoGrid`,
`admissiblePolyMesh_closedBall`, `isAdmissiblePolyMesh_biUnion_balls`,
`lebesgueConstant_bounds_biUnion_balls`), Lebesgue constant bounds and error asymptotics
(`lebesgueConstant_eq_norm_ball`, `lebesgueConstant_bounds_ball*`,
`weightedLeastSquares_bounds_ball*`, `hyperinterpolation_bounds_ball*`,
`tendsto_lebesgueMeshNorm_ball*`, `relError_lebesgue_ball*`, `relError_lebesgue_ball_le_sum`,
`asymptotic_chebyshevConstant_pow_sub_one`, `absError_lebesgue_ball*`, `midpointApprox_ball*`,
`midpointRelError_lebesgue_ball*`), and non-vacuity witnesses on `unitBall 2`.

## Main declarations

* `Papers.arxiv_2311_18656.sigmaTrigMap`,
  `Papers.arxiv_2311_18656.subperiodicTrigMesh_bound`,
  `Papers.arxiv_2311_18656.subperiodicTrigMesh_lobatto_bound`,
  `Papers.arxiv_2311_18656.sigmaTrigMap_equispaced_periodic`,
  `Papers.arxiv_2311_18656.sigmaTrigMap_subperiodic_endpoint_clustering`.
* `Papers.arxiv_2311_18656.sphericalMap`, `Papers.arxiv_2311_18656.sphericalCoordBox`,
  `Papers.arxiv_2311_18656.sphericalMap_surjOn`,
  `Papers.arxiv_2311_18656.ballAngleLift`, `Papers.arxiv_2311_18656.ballSphereChebMap`,
  `Papers.arxiv_2311_18656.ballSphereChebMap_image_unitCube`.
* `Papers.arxiv_2311_18656.ballChebyshevGrid`,
  `Papers.arxiv_2311_18656.ballChebyshevLobattoGrid`,
  `Papers.arxiv_2311_18656.card_ballChebyshevGrid`,
  `Papers.arxiv_2311_18656.isPolyNormingSet_ballGrid`,
  `Papers.arxiv_2311_18656.admissiblePolyMesh_ballChebyshevGrid`,
  `Papers.arxiv_2311_18656.admissiblePolyMesh_ballChebyshevLobattoGrid`,
  `Papers.arxiv_2311_18656.admissiblePolyMesh_closedBall`,
  `Papers.arxiv_2311_18656.isAdmissiblePolyMesh_biUnion_balls`,
  `Papers.arxiv_2311_18656.lebesgueConstant_bounds_biUnion_balls`.
* `Papers.arxiv_2311_18656.lebesgueConstant_eq_norm_ball`,
  `Papers.arxiv_2311_18656.lebesgueConstant_bounds_ball`,
  `Papers.arxiv_2311_18656.lebesgueConstant_bounds_ball_lobatto`,
  `Papers.arxiv_2311_18656.weightedLeastSquares_bounds_ball`,
  `Papers.arxiv_2311_18656.hyperinterpolation_bounds_ball`,
  `Papers.arxiv_2311_18656.tendsto_lebesgueMeshNorm_ball`,
  `Papers.arxiv_2311_18656.relError_lebesgue_ball`,
  `Papers.arxiv_2311_18656.relError_lebesgue_ball_le_sum`,
  `Papers.arxiv_2311_18656.asymptotic_chebyshevConstant_pow_sub_one`,
  `Papers.arxiv_2311_18656.absError_lebesgue_ball`,
  `Papers.arxiv_2311_18656.midpointApprox_ball`,
  `Papers.arxiv_2311_18656.midpointRelError_lebesgue_ball`.

## Source correspondence

* `main.tex` (Section 2.3): generalized spherical coordinates
  Eq. `sphcoord` (`sphericalMap`, `sphericalCoordBox`, `sphericalMap_surjOn`), Lemma 3 and
  Eqs. `sigmatrig` / `trigmesh` (`sigmaTrigMap`, `subperiodicTrigMesh_bound`,
  `subperiodicTrigMesh_lobatto_bound`), Remark 5 (`sigmaTrigMap_equispaced_periodic`,
  `sigmaTrigMap_equispaced_periodic_zero`, `sigmaTrigMap_subperiodic_endpoint_clustering`),
  Eq. `comptrasf` and Lemma 4 (`ballAngleLift`, `ballSphereChebMap`, `isPolyNormingSet_ballGrid`,
  `admissiblePolyMesh_ballChebyshevGrid`, `admissiblePolyMesh_ballChebyshevLobattoGrid`),
  affine ball transfer and finite unions of balls (`admissiblePolyMesh_closedBall`,
  `isAdmissiblePolyMesh_biUnion_balls`, `lebesgueConstant_bounds_biUnion_balls`), Proposition 3
  (`lebesgueConstant_eq_norm_ball`, `lebesgueConstant_bounds_ball*`,
  `weightedLeastSquares_bounds_ball`, `hyperinterpolation_bounds_ball`), and Remark 3 ball error
  asymptotics (`tendsto_lebesgueMeshNorm_ball*`, `relError_lebesgue_ball*`,
  `relError_lebesgue_ball_le_sum`, `asymptotic_chebyshevConstant_pow_sub_one`,
  `absError_lebesgue_ball`, `midpointApprox_ball`, `midpointRelError_lebesgue_ball`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric MvPolynomial NumericalAnalysis Set Topology
open scoped BigOperators Finset Polynomial

namespace Papers.arxiv_2311_18656

/-! ### 1. Subperiodic Trigonometric Mesh and Angular Map -/

section SubperiodicTrigonometric
/-- Subperiodic Chebyshev angular transformation `σ_{a, b}` mapping `[-1, 1]` onto `[a, b]`. -/
noncomputable def sigmaTrigMap (a b u : ℝ) : ℝ := sigmaMap a b u
/-- Explicit trigonometric-inverse formula for `sigmaTrigMap`. -/
theorem sigmaTrigMap_formula (a b u : ℝ) :
    sigmaTrigMap a b u = 2 * Real.arcsin (Real.sin ((b - a) / 4) * u) + (b + a) / 2 := rfl
/-- Subperiodic trigonometric Chebyshev mesh norming inequality on `chebyshevPoints`. -/
theorem subperiodicTrigMesh_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b)
    (hba : b - a ≤ 2 * Real.pi) {φ : ℝ → ℝ} (hφ : Real.IsTrigPolyDegLE n φ) :
    FiniteElement.supNormOn (Set.Icc a b) φ ≤ chebyshevConstant m *
      FiniteElement.supNormOn ((chebyshevPoints (2 * m * n)).image (sigmaTrigMap a b)) φ :=
  PaperLib.NumericalAnalysis.supNormOn_Icc_le_of_isTrigPolyDegLE hm hn hab hba hφ
    (chebyshevZeroFinset_isChebyshevAngleNet (Nat.mul_pos (by omega) hn))
/-- Subperiodic trigonometric Chebyshev mesh norming inequality on Chebyshev–Lobatto nodes. -/
theorem subperiodicTrigMesh_lobatto_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) {a b : ℝ}
    (hab : a ≤ b) (hba : b - a ≤ 2 * Real.pi) {φ : ℝ → ℝ} (hφ : Real.IsTrigPolyDegLE n φ) :
    FiniteElement.supNormOn (Set.Icc a b) φ ≤ chebyshevConstant m *
      FiniteElement.supNormOn ((chebyshevLobattoPoints (2 * m * n)).image (sigmaTrigMap a b)) φ :=
  PaperLib.NumericalAnalysis.supNormOn_Icc_le_of_isTrigPolyDegLE hm hn hab hba hφ
    (chebyshevLobattoFinset_isChebyshevAngleNet (Nat.mul_pos (by omega) hn))
/-- In the periodic case `b - a = 2π`, `sigmaTrigMap a b u = 2 arcsin u + (a + b) / 2`. -/
theorem sigmaTrigMap_periodic {a b u : ℝ} (hba : b - a = 2 * Real.pi) :
    sigmaTrigMap a b u = 2 * Real.arcsin u + (a + b) / 2 := by
  rw [sigmaTrigMap_formula, show (b - a) / 4 = Real.pi / 2 by linarith, Real.sin_pi_div_two,
    one_mul]; ring
private lemma arcsin_cos_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    Real.arcsin (Real.cos θ) = Real.pi / 2 - θ := by
  rw [← Real.sin_pi_div_two_sub θ]; exact Real.arcsin_sin (by linarith) (by linarith)
/-- In the periodic case `b - a = 2π`, Chebyshev–Lobatto nodes map to equispaced angles. -/
theorem sigmaTrigMap_equispaced_periodic {a b : ℝ} (hba : b - a = 2 * Real.pi) {M : ℕ} (k : ℕ)
    (hk : k ≤ M) :
    sigmaTrigMap a b (Real.cos ((k : ℝ) * Real.pi / (M : ℝ))) =
      a + 2 * Real.pi - 2 * (k : ℝ) * Real.pi / (M : ℝ) := by
  rw [sigmaTrigMap_periodic hba]; rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain rfl : k = 0 := by omega
    simp; linarith
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hkM : (k : ℝ) ≤ M := Nat.cast_le.mpr hk; rw [arcsin_cos_of_mem_Icc (by positivity)
      ((div_le_iff₀ hM_pos).mpr (by nlinarith [Real.pi_pos]))]
    have : 2 * ((k : ℝ) * Real.pi / (M : ℝ)) = 2 * (k : ℝ) * Real.pi / (M : ℝ) := by ring
    linarith [hba]
/-- In the periodic case `b - a = 2π`, Chebyshev zero nodes map to shifted equispaced angles. -/
theorem sigmaTrigMap_equispaced_periodic_zero {a b : ℝ} (hba : b - a = 2 * Real.pi) {M j : ℕ}
    (hj : j < M) :
    sigmaTrigMap a b (Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))) =
      a + 2 * Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (M : ℝ) := by
  rw [sigmaTrigMap_periodic hba]; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hjM : 2 * (j : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * M)
  rw [arcsin_cos_of_mem_Icc (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))]
  have : 2 * ((2 * (j : ℝ) + 1) * Real.pi / (2 * (M : ℝ))) =
      (2 * (j : ℝ) + 1) * Real.pi / (M : ℝ) := by field_simp [hM_pos.ne']
  linarith
/-- Endpoint clustering in the subperiodic regime versus equispacing in the periodic case. -/
theorem sigmaTrigMap_subperiodic_endpoint_clustering {a b : ℝ} (hab : a < b)
    (hba : b - a ≤ 2 * Real.pi) :
    (b - a = 2 * Real.pi → ∀ ω ∈ Set.Ioo (0 : ℝ) Real.pi,
      |deriv (fun t : ℝ ↦ sigmaTrigMap a b (Real.cos t)) ω| = 2) ∧
    (b - a < 2 * Real.pi →
      Filter.Tendsto (fun t : ℝ ↦ |deriv (fun ω : ℝ ↦ sigmaTrigMap a b (Real.cos ω)) t|)
        (𝓝[>] 0) (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ ↦ |deriv (fun ω : ℝ ↦ sigmaTrigMap a b (Real.cos ω)) t|)
        (𝓝[<] Real.pi) (nhds 0)) := by
  have hderiv : ∀ ω ∈ Set.Ioo (0 : ℝ) Real.pi,
      deriv (fun t : ℝ ↦ sigmaTrigMap a b (Real.cos t)) ω =
        -2 * Real.sin ((b - a) / 4) * Real.sin ω /
          Real.sqrt (1 - (Real.sin ((b - a) / 4) * Real.cos ω) ^ 2) := fun ω hω ↦ by
    simpa [sigmaTrigMap] using (hasDerivAt_sigmaMap_comp_cos hab hba hω).deriv
  refine ⟨fun hper ω hω ↦ ?_, fun hlt ↦ ?_⟩
  · have hsin_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
    have hsq : Real.sqrt (1 - Real.cos ω ^ 2) = Real.sin ω := by
      rw [show 1 - Real.cos ω ^ 2 = Real.sin ω ^ 2 by linarith [Real.sin_sq_add_cos_sq ω],
        Real.sqrt_sq hsin_pos.le]
    rw [hderiv ω hω, show (b - a) / 4 = Real.pi / 2 by linarith, Real.sin_pi_div_two,
      mul_one, one_mul, hsq, show (-2 : ℝ) * Real.sin ω / Real.sin ω = -2 by
        field_simp [hsin_pos.ne']]; norm_num
  · have hcos_pos : 0 < Real.cos ((b - a) / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsin_nn : 0 ≤ Real.sin ((b - a) / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    set C : ℝ := 2 * Real.sin ((b - a) / 4) / Real.cos ((b - a) / 4)
    have hbound : ∀ ω ∈ Set.Ioo (0 : ℝ) Real.pi,
        |deriv (fun t : ℝ ↦ sigmaTrigMap a b (Real.cos t)) ω| ≤ C * |Real.sin ω| := by
      intro ω hω; rw [hderiv ω hω, abs_div]
      have hden_ge : Real.cos ((b - a) / 4) ≤
          Real.sqrt (1 - (Real.sin ((b - a) / 4) * Real.cos ω) ^ 2) := by
        rw [← Real.sqrt_sq hcos_pos.le]; apply Real.sqrt_le_sqrt
        have hcos1 := Real.cos_sq_le_one ω
        have hsin1 : 1 - Real.sin ((b - a) / 4) ^ 2 = Real.cos ((b - a) / 4) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq ((b - a) / 4)]
        nlinarith [sq_nonneg (Real.sin ((b - a) / 4))]
      rw [abs_of_pos (hcos_pos.trans_le hden_ge), show |-2 * Real.sin ((b - a) / 4) * Real.sin ω| =
          2 * Real.sin ((b - a) / 4) * |Real.sin ω| by
        rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hsin_nn]]
      exact (div_le_div_of_nonneg_left (by positivity) hcos_pos hden_ge).trans_eq
        (by dsimp [C]; ring)
    have ht_of : ∀ {x₀ : ℝ} {F : Filter ℝ}, Real.sin x₀ = 0 → F ≤ 𝓝 x₀ →
        Filter.Tendsto (fun t : ℝ ↦ C * |Real.sin t|) F (nhds 0) := fun {x₀} {F} hx hF ↦ by
      simpa [hx] using (tendsto_const_nhds.mul
        (Real.continuous_sin.abs.continuousAt (x := x₀)).tendsto).mono_left hF
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (ht_of Real.sin_zero nhdsWithin_le_nhds) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (eventually_nhdsWithin_iff.mpr (by
          filter_upwards [Iio_mem_nhds Real.pi_pos] with t ht ht0; exact hbound t ⟨ht0, ht⟩)),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (ht_of Real.sin_pi nhdsWithin_le_nhds) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (eventually_nhdsWithin_iff.mpr (by
          filter_upwards [Ioi_mem_nhds Real.pi_pos] with t ht htpi; exact hbound t ⟨ht, htpi⟩))⟩

end SubperiodicTrigonometric

/-! ### 2. Generalized Spherical Coordinates and Cube-to-Ball Transformation -/

section SphericalCoordinates
/-- In dimension `d = 1`, `unitBall 1 = unitCube 1` (`[-1, 1]`). -/
theorem unitBall_one_eq_unitCube_one : unitBall 1 = unitCube 1 := by
  ext x; simp only [mem_unitBall_iff, mem_unitCube_iff, Fin.sum_univ_one, Fin.forall_fin_one,
    Set.mem_Icc, sq_le_one_iff_abs_le_one, abs_le]
/-- Generalized spherical coordinates `G(r, θ) ∈ ℝ^d` mapping radius and angles into `ℝ^d`. -/
noncomputable def sphericalMap (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if h : i.1 < d - 1 then
      r * Real.cos (θ ⟨i.1, h⟩) * ∏ k : Fin i.1, Real.sin (θ ⟨k.1, by omega⟩)
    else r * ∏ k : Fin (d - 1), Real.sin (θ k)
/-- Definitional equation for `sphericalMap`. -/
theorem sphericalMap_def (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) : sphericalMap d r θ =
    WithLp.toLp 2 fun i : Fin d ↦ if h : i.1 < d - 1 then
        r * Real.cos (θ ⟨i.1, h⟩) * ∏ k : Fin i.1, Real.sin (θ ⟨k.1, by omega⟩)
      else r * ∏ k : Fin (d - 1), Real.sin (θ k) := rfl
/-- Coordinatewise evaluation of `sphericalMap`. -/
@[simp, grind =]
theorem sphericalMap_apply (d : ℕ) (r : ℝ) (θ : Fin (d - 1) → ℝ) (i : Fin d) :
    sphericalMap d r θ i = if h : i.1 < d - 1 then
      r * Real.cos (θ ⟨i.1, h⟩) * ∏ k : Fin i.1, Real.sin (θ ⟨k.1, by omega⟩)
    else r * ∏ k : Fin (d - 1), Real.sin (θ k) := rfl
/-- Radial scaling homogeneity `sphericalMap d (s * r) θ = s • sphericalMap d r θ`. -/
theorem sphericalMap_smul (d : ℕ) (s r : ℝ) (θ : Fin (d - 1) → ℝ) :
    sphericalMap d (s * r) θ = s • sphericalMap d r θ := by
  ext i; simp only [sphericalMap_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring
/-- At `r = 0`, `sphericalMap d 0 θ = 0`. -/
@[simp]
theorem sphericalMap_zero_radius (d : ℕ) (θ : Fin (d - 1) → ℝ) : sphericalMap d 0 θ = 0 := by
  rw [show (0 : ℝ) = 0 * 1 by ring, sphericalMap_smul, zero_smul]
/-- Leading coordinate of `sphericalMap (d + 1)` when `1 ≤ d`: `r * cos (θ ⟨0, hd⟩)`. -/
theorem sphericalMap_zero_coord {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (θ : Fin d → ℝ) :
    sphericalMap (d + 1) r θ 0 = r * Real.cos (θ ⟨0, hd⟩) := by
  rw [sphericalMap_apply]; split_ifs with h
  · rw [Finset.prod_eq_one fun k _ ↦ False.elim (Nat.not_lt_zero _ k.isLt), mul_one]; rfl
  · exact False.elim (h hd)
/-- Tail coordinates of `sphericalMap (d + 1)` when `1 ≤ d`. -/
theorem sphericalMap_succ_coord {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (θ : Fin d → ℝ) (j : Fin d) :
    sphericalMap (d + 1) r θ j.succ = Real.sin (θ ⟨0, hd⟩) *
        sphericalMap d r (fun k : Fin (d - 1) ↦ θ ⟨k.1 + 1, by omega⟩) j := by
  obtain ⟨d', hd_eq⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩; subst hd_eq
  simp only [sphericalMap_apply, Fin.val_succ, Nat.add_sub_cancel]
  by_cases hj : j.1 < d'
  · simp only [show j.1 + 1 < d' + 1 by omega, ↓reduceDIte, hj]
    rw [Fin.prod_univ_succ fun k : Fin (j.1 + 1) ↦ Real.sin (θ ⟨k.1, by omega⟩)]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_comm _ 1]; ring
  · simp only [show ¬ (j.1 + 1 < d' + 1) by omega, ↓reduceDIte, hj]
    have hprod : (∏ k : Fin (d' + 1), Real.sin (θ k)) =
        Real.sin (θ 0) * ∏ k : Fin d', Real.sin (θ k.succ) := Fin.prod_univ_succ _
    calc r * ∏ k : Fin (d' + 1), Real.sin (θ k)
        = r * (Real.sin (θ 0) * ∏ k : Fin d', Real.sin (θ k.succ)) := congr_arg (r * ·) hprod
      _ = Real.sin (θ ⟨0, hd⟩) * (r * ∏ k : Fin d', Real.sin (θ ⟨k.1 + 1, by omega⟩)) := by
          change r * (Real.sin (θ 0) * ∏ k : Fin d', Real.sin (θ k.succ)) =
            Real.sin (θ 0) * (r * ∏ k : Fin d', Real.sin (θ k.succ)); ring
/-- The parameter domain `J = [0, 1] × [0, π]^{d - 2} × [0, 2π]`. -/
def sphericalCoordBox (d : ℕ) : Set (ℝ × (Fin (d - 1) → ℝ)) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ k : Fin (d - 1),
    if k.1 + 1 < d - 1 then p.2 k ∈ Set.Icc (0 : ℝ) Real.pi
    else p.2 k ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}
/-- Definitional equation for `sphericalCoordBox`. -/
theorem sphericalCoordBox_def (d : ℕ) : sphericalCoordBox d =
    {p : ℝ × (Fin (d - 1) → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ k : Fin (d - 1),
      if k.1 + 1 < d - 1 then p.2 k ∈ Set.Icc (0 : ℝ) Real.pi
      else p.2 k ∈ Set.Icc (0 : ℝ) (2 * Real.pi)} := rfl
/-- Membership characterization for `sphericalCoordBox`. -/
theorem mem_sphericalCoordBox_iff {d : ℕ} {p : ℝ × (Fin (d - 1) → ℝ)} :
    p ∈ sphericalCoordBox d ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ k : Fin (d - 1),
      if k.1 + 1 < d - 1 then p.2 k ∈ Set.Icc (0 : ℝ) Real.pi
      else p.2 k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Iff.rfl
/-- Exact Euclidean norm squared of `sphericalMap d r θ` for `1 ≤ d`. -/
theorem sphericalMap_norm_sq {d : ℕ} (hd : 1 ≤ d) (r : ℝ) (θ : Fin (d - 1) → ℝ) :
    ∑ i : Fin d, (sphericalMap d r θ i) ^ 2 = r ^ 2 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp
    · rw [Fin.sum_univ_succ, sphericalMap_zero_coord hd_pos]
      have htail : ∑ j : Fin d, (sphericalMap (d + 1) r θ j.succ) ^ 2 =
          Real.sin (θ ⟨0, hd_pos⟩) ^ 2 * r ^ 2 := by
        simp_rw [sphericalMap_succ_coord hd_pos, mul_pow, ← Finset.mul_sum, ih hd_pos]
      rw [htail]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (θ ⟨0, hd_pos⟩)
/-- Whenever `r ∈ [-1, 1]`, `sphericalMap d r θ` lies in `unitBall d`. -/
theorem sphericalMap_mem_unitBall (d : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (θ : Fin (d - 1) → ℝ) : sphericalMap d r θ ∈ unitBall d := by
  rw [mem_unitBall_iff]; rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · rw [sphericalMap_norm_sq hd_pos]; nlinarith [hr.1, hr.2]
private lemma ite_prop_congr {P Q A B : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q)
    (h : if P then A else B) : if Q then A else B := by
  by_cases hp : P <;> [simp only [hp, ↓reduceIte] at h; simp only [hp, ↓reduceIte] at h] <;>
    simp [hPQ.mp, mt hPQ.mpr, hp, h]
private def prependAngle {d : ℕ} (θ₀ : ℝ) (θ' : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  fun k ↦ if hk : k.1 = 0 then θ₀ else θ' ⟨k.1 - 1, by omega⟩
private lemma prependAngle_zero {d : ℕ} (hd : 1 ≤ d) (θ₀ : ℝ) (θ' : Fin (d - 1) → ℝ) :
    prependAngle θ₀ θ' ⟨0, hd⟩ = θ₀ := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
private lemma prependAngle_succ {d : ℕ} (θ₀ : ℝ) (θ' : Fin (d - 1) → ℝ) (k : Fin (d - 1)) :
    prependAngle θ₀ θ' ⟨k.1 + 1, by omega⟩ = θ' k :=
  dite_eq_right_iff.mpr fun hk ↦ absurd hk (Nat.succ_ne_zero k.1)
private lemma prependAngle_mem_sphericalCoordBox {d : ℕ} (hd : 2 ≤ d) {r θ₀ : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi)
    {θ' : Fin (d - 1) → ℝ}
    (hθ' : ∀ k : Fin (d - 1), if k.1 + 1 < d - 1 then θ' k ∈ Set.Icc (0 : ℝ) Real.pi
      else θ' k ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (r, prependAngle θ₀ θ') ∈ sphericalCoordBox (d + 1) := by
  refine ⟨hr, fun k ↦ ?_⟩; dsimp only; rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
  · have hlt0 : (⟨0, by omega⟩ : Fin (d + 1 - 1)).1 + 1 < d + 1 - 1 := by
      change 0 + 1 < d + 1 - 1; omega
    rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, prependAngle_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt0 h]; exact hθ₀
  · let j : Fin (d - 1) := ⟨k.1 - 1, by have := k.isLt; omega⟩
    rw [show k = ⟨j.1 + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega), prependAngle_succ]
    exact ite_prop_congr (by dsimp [j]; change (k.1 - 1) + 1 < d - 1 ↔ _; omega) (hθ' j)
/-- Generalized spherical coordinates `G : J → B_d` are surjective onto `unitBall d` (`2 ≤ d`). -/
theorem sphericalMap_surjOn {d : ℕ} (hd : 2 ≤ d) :
    Set.SurjOn (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ sphericalMap d p.1 p.2)
      (sphericalCoordBox d) (unitBall d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    intro x hx; rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · omega
    · rw [mem_unitBall_iff, Fin.sum_univ_two] at hx
      set r : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2); have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
      have hr_le : r ≤ 1 := (Real.sqrt_le_sqrt hx).trans_eq Real.sqrt_one
      rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
      · have hx0 : x 0 = 0 := by nlinarith [hr_sq, hr0]
        have hx1 : x 1 = 0 := by nlinarith [hr_sq, hr0]
        refine ⟨(0, fun _ ↦ 0), ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [Real.pi_pos.le]⟩, ?_⟩
        ext i; fin_cases i <;> simp [hx0, hx1]
      · set z : ℂ := ⟨x 0 / r, x 1 / r⟩
        have hz_norm : ‖z‖ = 1 := by
          have hz_sq : ‖z‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            change (x 0 / r) * (x 0 / r) + (x 1 / r) * (x 1 / r) = 1
            field_simp [hr_pos.ne']; linarith [hr_sq]
          nlinarith [norm_nonneg z]
        set θ₀ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
        have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          have := Complex.neg_pi_lt_arg z; have := Complex.arg_le_pi z
          dsimp [θ₀]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
        have hcos_θ₀ : Real.cos θ₀ = x 0 / r := by
          have h := Complex.norm_mul_cos_arg z; rw [hz_norm, one_mul] at h
          dsimp [θ₀]; split_ifs <;> [simpa [z] using h; skip]
          rw [Real.cos_add_two_pi]; simpa [z] using h
        have hsin_θ₀ : Real.sin θ₀ = x 1 / r := by
          have h := Complex.norm_mul_sin_arg z; rw [hz_norm, one_mul] at h
          dsimp [θ₀]; split_ifs <;> [simpa [z] using h; skip]
          rw [Real.sin_add_two_pi]; simpa [z] using h
        refine ⟨(r, fun _ ↦ θ₀), ⟨⟨hr_nn, hr_le⟩, fun _ ↦ by simpa using hθ₀_mem⟩, ?_⟩
        dsimp only; ext i; fin_cases i
        · simp [hcos_θ₀, mul_div_cancel₀ _ hr_pos.ne']
        · change sphericalMap 2 r (fun _ ↦ θ₀) 1 = x 1
          rw [show sphericalMap 2 r (fun _ ↦ θ₀) 1 = r * Real.sin θ₀ by simp [sphericalMap_apply],
            hsin_θ₀, mul_div_cancel₀ _ hr_pos.ne']
    · have hd1 : 1 ≤ d := by omega
      rw [mem_unitBall_iff, Fin.sum_univ_succ] at hx
      have hs_nn_sum : 0 ≤ ∑ j : Fin d, x j.succ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      set s : ℝ := Real.sqrt (∑ j : Fin d, x j.succ ^ 2); have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = ∑ j : Fin d, x j.succ ^ 2 := Real.sq_sqrt hs_nn_sum
      set r : ℝ := Real.sqrt (x 0 ^ 2 + s ^ 2); have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = x 0 ^ 2 + ∑ j : Fin d, x j.succ ^ 2 := by
        rw [Real.sq_sqrt (by positivity), hs_sq]
      have hr_le : r ≤ 1 := (Real.sqrt_le_sqrt (by rw [hs_sq]; exact hx)).trans_eq Real.sqrt_one
      rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
      · have hx_zero : x = 0 := by
          ext i; have hsum0 : ∑ k : Fin (d + 1), x k ^ 2 = 0 := by
            rw [Fin.sum_univ_succ, ← hr_sq, ← hr0, zero_pow two_ne_zero]
          exact sq_eq_zero_iff.mp (le_antisymm
            ((Finset.single_le_sum (f := fun k : Fin (d + 1) ↦ x k ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq hsum0) (sq_nonneg _))
        refine ⟨(0, fun _ ↦ 0), ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ by
          split_ifs <;> exact ⟨le_rfl, by positivity⟩⟩, ?_⟩
        dsimp only; rw [sphericalMap_zero_radius, hx_zero]
      · have hx0_abs : |x 0| ≤ r := by
          rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [hr_sq, hs_nn_sum])
        have hx0_mem : x 0 / r ∈ Set.Icc (-1 : ℝ) 1 :=
          abs_le.mp (by rwa [abs_div, abs_of_pos hr_pos, div_le_one hr_pos])
        set θ₀ : ℝ := Real.arccos (x 0 / r)
        have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hcos_θ₀ : Real.cos θ₀ = x 0 / r := Real.cos_arccos hx0_mem.1 hx0_mem.2
        have hsin_nn : 0 ≤ Real.sin θ₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀_mem.1 hθ₀_mem.2
        have hrsin_eq : r * Real.sin θ₀ = s := by
          have hrsin_sq : (r * Real.sin θ₀) ^ 2 = s ^ 2 := calc
            (r * Real.sin θ₀) ^ 2 = r ^ 2 * (1 - Real.cos θ₀ ^ 2) := by
              linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ₀
            _ = r ^ 2 - x 0 ^ 2 := by rw [hcos_θ₀]; field_simp [hr_pos.ne']
            _ = s ^ 2 := by linarith [hr_sq, hs_sq]
          nlinarith [mul_nonneg hr_pos.le hsin_nn, hs_nn]
        rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
        · have hsin0 : Real.sin θ₀ = 0 := by nlinarith [hr_pos, hrsin_eq, hs0]
          have hsum0 : ∑ j : Fin d, x j.succ ^ 2 = 0 := by
            rw [← hs0, zero_pow two_ne_zero] at hs_sq; exact hs_sq.symm
          have htail0 : ∀ j : Fin d, x j.succ = 0 := fun j ↦ sq_eq_zero_iff.mp (le_antisymm
            ((Finset.single_le_sum (f := fun k : Fin d ↦ x k.succ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq hsum0) (sq_nonneg _))
          refine ⟨(r, prependAngle θ₀ 0), prependAngle_mem_sphericalCoordBox hd2 ⟨hr_nn, hr_le⟩
            hθ₀_mem (fun _ ↦ by split_ifs <;> exact ⟨le_rfl, by positivity [Real.pi_pos]⟩), ?_⟩
          dsimp only; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
          · rw [sphericalMap_zero_coord hd1, prependAngle_zero, hcos_θ₀,
              mul_div_cancel₀ _ hr_pos.ne']
          · rw [sphericalMap_succ_coord hd1, prependAngle_zero, hsin0, zero_mul, htail0 j]
        · let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ x j.succ / s
          have hy_sum : ∑ j : Fin d, (y j) ^ 2 = 1 := by
            change ∑ j : Fin d, (x j.succ / s) ^ 2 = 1
            simp_rw [div_pow, ← Finset.sum_div, ← hs_sq]; exact div_self (pow_ne_zero 2 hs_pos.ne')
          obtain ⟨⟨ρ, θ'⟩, ⟨hρ_mem, hθ'_mem⟩, hmap_y⟩ := ih hd2 (by rw [mem_unitBall_iff, hy_sum])
          dsimp only at hmap_y; have hρ1 : ρ = 1 := by
            have : ρ ^ 2 = 1 := by rw [← sphericalMap_norm_sq hd1 ρ θ', hmap_y, hy_sum]
            nlinarith [hρ_mem.1]
          rw [hρ1] at hmap_y
          have hθ_tail : (fun k : Fin (d - 1) ↦ prependAngle θ₀ θ' ⟨k.1 + 1, by omega⟩) = θ' :=
            funext fun k ↦ prependAngle_succ θ₀ θ' k
          refine ⟨(r, prependAngle θ₀ θ'),
            prependAngle_mem_sphericalCoordBox hd2 ⟨hr_nn, hr_le⟩ hθ₀_mem hθ'_mem, ?_⟩
          dsimp only; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
          · rw [sphericalMap_zero_coord hd1, prependAngle_zero, hcos_θ₀,
              mul_div_cancel₀ _ hr_pos.ne']
          · rw [sphericalMap_succ_coord hd1, hθ_tail, prependAngle_zero]
            have hscale : sphericalMap d r θ' j = r * sphericalMap d 1 θ' j := by
              simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
                (sphericalMap_smul d r 1 θ')
            rw [hscale, hmap_y]; change Real.sin θ₀ * (r * (x j.succ / s)) = x j.succ
            rw [← mul_assoc, mul_comm (Real.sin θ₀) r, hrsin_eq, mul_div_cancel₀ _ hs_pos.ne']
/-- Image of `sphericalCoordBox d` under `sphericalMap d` equals `unitBall d` for `2 ≤ d`. -/
theorem sphericalMap_image_sphericalCoordBox {d : ℕ} (hd : 2 ≤ d) :
    (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ sphericalMap d p.1 p.2) '' sphericalCoordBox d = unitBall d :=
  Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hp ↦
    sphericalMap_mem_unitBall d ⟨hp.1.1.trans' (by norm_num), hp.1.2⟩ _) (sphericalMap_surjOn hd)
private theorem sphericalMap_injOn_angles {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    {θ₁ θ₂ : Fin (d - 1) → ℝ}
    (hθ₁ : ∀ k : Fin (d - 1), if k.1 + 1 < d - 1 then θ₁ k ∈ Set.Ioo (0 : ℝ) Real.pi
      else θ₁ k ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hθ₂ : ∀ k : Fin (d - 1), if k.1 + 1 < d - 1 then θ₂ k ∈ Set.Ioo (0 : ℝ) Real.pi
      else θ₂ k ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (heq : sphericalMap d r θ₁ = sphericalMap d r θ₂) : θ₁ = θ₂ := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
    · omega
    · have h0 : Real.cos (θ₁ 0) = Real.cos (θ₂ 0) := by
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        simp only [sphericalMap_zero_coord le_rfl] at h; exact mul_left_cancel₀ hr.ne' h
      have h1 : Real.sin (θ₁ 0) = Real.sin (θ₂ 0) := by
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
        have h1' : sphericalMap 2 r θ₁ 1 = r * Real.sin (θ₁ 0) := by simp [sphericalMap_apply]
        have h2' : sphericalMap 2 r θ₂ 1 = r * Real.sin (θ₂ 0) := by simp [sphericalMap_apply]
        rw [h1', h2'] at h; exact mul_left_cancel₀ hr.ne' h
      have hexp : Complex.exp (Complex.I * (θ₁ 0 : ℂ)) = Complex.exp (Complex.I * (θ₂ 0 : ℂ)) := by
        rw [mul_comm Complex.I (θ₁ 0 : ℂ), mul_comm Complex.I (θ₂ 0 : ℂ),
          Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, h0, h1]
      rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨m, hm⟩
      have hdiff : θ₁ 0 - θ₂ 0 = 2 * (m : ℝ) * Real.pi := by
        apply Complex.ofReal_injective; apply mul_left_cancel₀ Complex.I_ne_zero
        push_cast; linear_combination hm
      have h1m : θ₁ 0 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by simpa using hθ₁ 0
      have h2m : θ₂ 0 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by simpa using hθ₂ 0
      have hm_lo : (-1 : ℤ) < m := by
        exact_mod_cast (by nlinarith [Real.pi_pos, h1m.1, h2m.2] : (-1 : ℝ) < m)
      have hm_hi : m < 1 := by
        exact_mod_cast (by nlinarith [Real.pi_pos, h1m.2, h2m.1] : (m : ℝ) < 1)
      obtain rfl : m = 0 := by omega
      simp only [Int.cast_zero, mul_zero, zero_mul] at hdiff; ext k; rw [Fin.eq_zero k]; linarith
    · have hd1 : 1 ≤ d := by omega
      have hcos : Real.cos (θ₁ ⟨0, hd1⟩) = Real.cos (θ₂ ⟨0, hd1⟩) := by
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) heq
        simp only [sphericalMap_zero_coord hd1] at h; exact mul_left_cancel₀ hr.ne' h
      have h0_oo : ∀ θ : Fin d → ℝ,
          (∀ k : Fin (d + 1 - 1), if k.1 + 1 < d + 1 - 1 then θ k ∈ Set.Ioo (0 : ℝ) Real.pi
            else θ k ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) →
          θ ⟨0, hd1⟩ ∈ Set.Ioo (0 : ℝ) Real.pi := fun θ hθ ↦ by
        have hlt0 : (⟨0, hd1⟩ : Fin (d + 1 - 1)).1 + 1 < d + 1 - 1 := by
          change 0 + 1 < d + 1 - 1; omega
        have h := hθ ⟨0, hd1⟩; rwa [ite_eq_left_iff.mpr fun hlt ↦ absurd hlt0 hlt] at h
      have h0_oo1 := h0_oo θ₁ hθ₁; have hθ0_eq : θ₁ ⟨0, hd1⟩ = θ₂ ⟨0, hd1⟩ := Real.injOn_cos
        (Set.Ioo_subset_Icc_self h0_oo1) (Set.Ioo_subset_Icc_self (h0_oo θ₂ hθ₂)) hcos
      have hsin_pos : 0 < Real.sin (θ₁ ⟨0, hd1⟩) := Real.sin_pos_of_pos_of_lt_pi h0_oo1.1 h0_oo1.2
      let θ₁' : Fin (d - 1) → ℝ := fun k ↦ θ₁ ⟨k.1 + 1, by omega⟩
      let θ₂' : Fin (d - 1) → ℝ := fun k ↦ θ₂ ⟨k.1 + 1, by omega⟩
      have heq_tail : sphericalMap d r θ₁' = sphericalMap d r θ₂' := by
        ext j; have h := congr_arg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v j.succ) heq
        rw [sphericalMap_succ_coord hd1, sphericalMap_succ_coord hd1, hθ0_eq] at h
        exact mul_left_cancel₀ (hθ0_eq ▸ hsin_pos).ne' h
      have h_tail_oo : ∀ θ : Fin d → ℝ,
          (∀ k : Fin (d + 1 - 1), if k.1 + 1 < d + 1 - 1 then θ k ∈ Set.Ioo (0 : ℝ) Real.pi
            else θ k ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) → ∀ k : Fin (d - 1),
            if k.1 + 1 < d - 1 then θ ⟨k.1 + 1, by omega⟩ ∈ Set.Ioo (0 : ℝ) Real.pi
            else θ ⟨k.1 + 1, by omega⟩ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun θ hθ k ↦
        ite_prop_congr (by change k.1 + 1 + 1 < d + 1 - 1 ↔ _; omega) (hθ ⟨k.1 + 1, by omega⟩)
      have htail_eq := ih hd2 (h_tail_oo θ₁ hθ₁) (h_tail_oo θ₂ hθ₂) heq_tail
      ext k; have hk_lt : k.1 < d := by simp
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
      · rw [show k = ⟨0, hd1⟩ from Fin.ext hk0, hθ0_eq]
      · have hk_eq : k = ⟨(k.1 - 1) + 1,
            Nat.lt_of_lt_of_eq (by omega) (Nat.add_sub_cancel d 1).symm⟩ :=
          Fin.ext (Nat.sub_add_cancel hk_pos).symm
        have h := congr_fun htail_eq ⟨k.1 - 1, by omega⟩; dsimp [θ₁', θ₂'] at h; rwa [hk_eq]
/-- Interior injectivity of `sphericalMap d` on `(0, ∞) × (0, π)^{d - 2} × (0, 2π)` (`2 ≤ d`). -/
theorem sphericalMap_injOn_Ioo {d : ℕ} (hd : 2 ≤ d) :
    Set.InjOn (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ sphericalMap d p.1 p.2)
      {p | 0 < p.1 ∧ ∀ k : Fin (d - 1), if k.1 + 1 < d - 1 then p.2 k ∈ Set.Ioo (0 : ℝ) Real.pi
        else p.2 k ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)} := by
  rintro ⟨r₁, θ₁⟩ ⟨hr₁, hθ₁⟩ ⟨r₂, θ₂⟩ ⟨hr₂, hθ₂⟩ heq; dsimp only at hr₁ hθ₁ hr₂ hθ₂ heq
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
    rw [← sphericalMap_norm_sq (by omega : 1 ≤ d) r₁ θ₁,
      ← sphericalMap_norm_sq (by omega : 1 ≤ d) r₂ θ₂, heq]
  have hr_eq : r₁ = r₂ := by nlinarith
  subst hr_eq; exact Prod.ext rfl (sphericalMap_injOn_angles hd hr₁ hθ₁ hθ₂ heq)
/-- Angular lift `U : [-1, 1]^d → J` mapping cube coordinates to spherical box parameters. -/
noncomputable def ballAngleLift (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ × (Fin (d - 1) → ℝ) :=
  (if h : 0 < d then u ⟨0, h⟩ / 2 + 1 / 2 else 0, fun k : Fin (d - 1) ↦
     if k.1 + 1 < d - 1 then sigmaMap 0 Real.pi (u ⟨k.1 + 1, by omega⟩)
     else sigmaMap 0 (2 * Real.pi) (u ⟨k.1 + 1, by omega⟩))
/-- Angular coordinate evaluation of `ballAngleLift`. -/
@[simp, grind =]
theorem ballAngleLift_snd_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (k : Fin (d - 1)) :
    (ballAngleLift d u).2 k = if k.1 + 1 < d - 1 then sigmaMap 0 Real.pi (u ⟨k.1 + 1, by omega⟩)
      else sigmaMap 0 (2 * Real.pi) (u ⟨k.1 + 1, by omega⟩) := rfl
private lemma ballAngleLift_fst_of_pos {d : ℕ} (hd : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d)) :
    (ballAngleLift d u).1 = u ⟨0, hd⟩ / 2 + 1 / 2 := by
  dsimp [ballAngleLift]; by_cases h : 0 < d <;> [simp [h]; omega]
private lemma ballAngleLift_prepend {d : ℕ} (hd : 1 ≤ d) {u₀ r₀ : ℝ} {v θ' : Fin (d - 1) → ℝ}
    (hr : u₀ / 2 + 1 / 2 = r₀)
    (hθ : ∀ k : Fin (d - 1), (if k.1 + 1 < d - 1 then sigmaMap 0 Real.pi (v k)
        else sigmaMap 0 (2 * Real.pi) (v k)) = θ' k) :
    ballAngleLift d (WithLp.toLp 2 (prependAngle u₀ v)) = (r₀, θ') := by
  ext1
  · rw [ballAngleLift_fst_of_pos hd]; change prependAngle u₀ v ⟨0, hd⟩ / 2 + 1 / 2 = r₀
    rw [prependAngle_zero, hr]
  · ext k; rw [ballAngleLift_snd_apply]
    change (if k.1 + 1 < d - 1 then sigmaMap 0 Real.pi (prependAngle u₀ v ⟨k.1 + 1, by omega⟩)
      else sigmaMap 0 (2 * Real.pi) (prependAngle u₀ v ⟨k.1 + 1, by omega⟩)) = θ' k
    rw [prependAngle_succ]; exact hθ k
/-- For `u ∈ unitCube d` and `1 ≤ d`, `ballAngleLift d u ∈ sphericalCoordBox d`. -/
theorem ballAngleLift_mem_sphericalCoordBox {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitCube d) :
    ballAngleLift d u ∈ sphericalCoordBox d := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [ballAngleLift_fst_of_pos hd]; have h0 := hu ⟨0, hd⟩
    exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  · simp only [ballAngleLift_snd_apply]; split_ifs
    · exact sigmaMap_mem_Icc Real.pi_pos.le (by linarith [Real.pi_pos]) (hu _)
    · exact sigmaMap_mem_Icc (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos]) (hu _)
/-- For `1 ≤ d`, `ballAngleLift d` maps `unitCube d` surjectively onto `sphericalCoordBox d`. -/
theorem ballAngleLift_surjOn {d : ℕ} (hd : 1 ≤ d) :
    Set.SurjOn (ballAngleLift d) (unitCube d) (sphericalCoordBox d) := by
  rintro ⟨r, θ⟩ ⟨hr, hθ⟩
  have hθ_pre : ∀ k : Fin (d - 1), ∃ v ∈ Set.Icc (-1 : ℝ) 1,
      (if k.1 + 1 < d - 1 then sigmaMap 0 Real.pi v else sigmaMap 0 (2 * Real.pi) v) = θ k := by
    intro k; have hk := hθ k; dsimp only at hk; split_ifs at hk ⊢
    · exact sigmaMap_surjOn Real.pi_pos.le (by linarith [Real.pi_pos]) hk
    · exact sigmaMap_surjOn (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos]) hk
  choose v hv_mem hv_eq using hθ_pre
  refine ⟨WithLp.toLp 2 (prependAngle (2 * r - 1) v), fun j ↦ ?_,
    ballAngleLift_prepend hd (by ring) hv_eq⟩
  change prependAngle (2 * r - 1) v j ∈ Set.Icc (-1 : ℝ) 1; dsimp [prependAngle]; split_ifs
  · exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · exact hv_mem _
/-- Composed cube-to-ball transformation `S = G ∘ U : [-1, 1]^d → unitBall d`. -/
noncomputable def ballSphereChebMap (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  sphericalMap d (ballAngleLift d u).1 (ballAngleLift d u).2
/-- Whenever `u ∈ unitCube d`, `ballSphereChebMap d u ∈ unitBall d`. -/
theorem ballSphereChebMap_mem_unitBall (d : ℕ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitCube d) : ballSphereChebMap d u ∈ unitBall d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [mem_unitBall_iff]
  · have hbox := ballAngleLift_mem_sphericalCoordBox hd hu
    exact sphericalMap_mem_unitBall d ⟨hbox.1.1.trans' (by norm_num), hbox.1.2⟩ _
/-- For `2 ≤ d`, `ballSphereChebMap d` maps `unitCube d` surjectively onto `unitBall d`. -/
theorem ballSphereChebMap_surjOn {d : ℕ} (hd : 2 ≤ d) :
    Set.SurjOn (ballSphereChebMap d) (unitCube d) (unitBall d) := fun _ hx ↦ by
  obtain ⟨⟨r, θ⟩, hp_box, hp_eq⟩ := sphericalMap_surjOn hd hx
  obtain ⟨u, hu_cube, hu_eq⟩ := ballAngleLift_surjOn (by omega : 1 ≤ d) hp_box
  exact ⟨u, hu_cube, by rw [ballSphereChebMap, hu_eq]; exact hp_eq⟩
/-- Exact image identity `ballSphereChebMap d '' unitCube d = unitBall d` for `2 ≤ d`. -/
theorem ballSphereChebMap_image_unitCube {d : ℕ} (hd : 2 ≤ d) :
    ballSphereChebMap d '' unitCube d = unitBall d :=
  Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hu ↦ ballSphereChebMap_mem_unitBall d hu)
    (ballSphereChebMap_surjOn hd)
private lemma sigmaMap_mem_Ioo {a b u : ℝ} (hab : a < b) (hba : b - a ≤ 2 * Real.pi)
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) : sigmaMap a b u ∈ Set.Ioo a b := by
  have h1 :=
    sigmaMap_strictMonoOn hab hba ⟨by norm_num, by norm_num⟩ (Set.Ioo_subset_Icc_self hu) hu.1
  have h2 :=
    sigmaMap_strictMonoOn hab hba (Set.Ioo_subset_Icc_self hu) ⟨by norm_num, by norm_num⟩ hu.2
  rw [sigmaMap_neg_one hab.le hba] at h1; rw [sigmaMap_one hab.le hba] at h2; exact ⟨h1, h2⟩
/-- For `2 ≤ d`, `ballSphereChebMap d` is injective on the open cube `(-1, 1)^d`. -/
theorem ballSphereChebMap_injOn_Ioo {d : ℕ} (hd : 2 ≤ d) : Set.InjOn (ballSphereChebMap d)
      {u : EuclideanSpace ℝ (Fin d) | ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1} := by
  have hd1 : 1 ≤ d := by omega
  have hlift_oo : ∀ u, (∀ i : Fin d, u i ∈ Set.Ioo (-1 : ℝ) 1) →
      0 < (ballAngleLift d u).1 ∧ ∀ k : Fin (d - 1),
        if k.1 + 1 < d - 1 then (ballAngleLift d u).2 k ∈ Set.Ioo (0 : ℝ) Real.pi
        else (ballAngleLift d u).2 k ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun u hu ↦ by
    refine ⟨by rw [ballAngleLift_fst_of_pos hd1]; linarith [(hu ⟨0, hd1⟩).1], fun k ↦ ?_⟩
    simp only [ballAngleLift_snd_apply]; split_ifs
    · exact sigmaMap_mem_Ioo Real.pi_pos (by linarith [Real.pi_pos]) (hu _)
    · exact sigmaMap_mem_Ioo (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos]) (hu _)
  intro u₁ hu₁ u₂ hu₂ heq
  have hbox := sphericalMap_injOn_Ioo hd (hlift_oo u₁ hu₁) (hlift_oo u₂ hu₂) heq
  have hr_eq := congr_arg Prod.fst hbox
  rw [ballAngleLift_fst_of_pos hd1, ballAngleLift_fst_of_pos hd1] at hr_eq
  have hθ_eq := congr_arg Prod.snd hbox
  ext i; rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · rw [show i = ⟨0, hd1⟩ from Fin.ext hi0]; linarith
  · have hk_eq := congr_fun hθ_eq ⟨i.1 - 1, by omega⟩; simp only [ballAngleLift_snd_apply] at hk_eq
    have hi_idx : (⟨i.1 - 1 + 1, by omega⟩ : Fin d) = i := Fin.ext (Nat.sub_add_cancel hi_pos)
    rw [hi_idx] at hk_eq; split_ifs at hk_eq
    · exact sigmaMap_injOn Real.pi_pos (by linarith [Real.pi_pos])
        (Set.Ioo_subset_Icc_self (hu₁ i)) (Set.Ioo_subset_Icc_self (hu₂ i)) hk_eq
    · exact sigmaMap_injOn (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
        (Set.Ioo_subset_Icc_self (hu₁ i)) (Set.Ioo_subset_Icc_self (hu₂ i)) hk_eq
/-- Whenever `1 ≤ d` and `u ∈ (-1, 1)^d`, `ballSphereChebMap d u` lies in `Metric.ball 0 1`. -/
theorem ballSphereChebMap_mem_openBall_of_Ioo {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) :
    ballSphereChebMap d u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_ball, dist_zero_right]; have h0 := hu ⟨0, hd⟩
  have hr_nn : 0 ≤ (ballAngleLift d u).1 := by rw [ballAngleLift_fst_of_pos hd]; linarith [h0.1]
  have hr_lt : (ballAngleLift d u).1 < 1 := by rw [ballAngleLift_fst_of_pos hd]; linarith [h0.2]
  have hnorm_sq : ‖ballSphereChebMap d u‖ ^ 2 < 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ballSphereChebMap, sphericalMap_norm_sq hd]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hnorm_sq

end SphericalCoordinates

/-! ### 3. Product Chebyshev Ball Grids and Admissible Polynomial Meshes -/

section BallGridsAndMeshes
/-- Mixed 1D product grid `S₁ × S₂^{d - 1}` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ballParamBoxGrid (d : ℕ) (S₁ S₂ : Finset ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset fun i : Fin d ↦ if i.1 = 0 then S₁ else S₂).image (WithLp.toLp 2)
/-- Definitional equation for `ballParamBoxGrid`. -/
theorem ballParamBoxGrid_def (d : ℕ) (S₁ S₂ : Finset ℝ) : ballParamBoxGrid d S₁ S₂ =
    (Fintype.piFinset fun i : Fin d ↦ if i.1 = 0 then S₁ else S₂).image (WithLp.toLp 2) := rfl
/-- Membership characterization for `ballParamBoxGrid`. -/
@[simp, grind =]
theorem mem_ballParamBoxGrid {d : ℕ} {S₁ S₂ : Finset ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ ballParamBoxGrid d S₁ S₂ ↔ ∀ i : Fin d, u i ∈ if i.1 = 0 then S₁ else S₂ := by
  rw [ballParamBoxGrid_def, Finset.mem_image]
  exact ⟨fun ⟨f, hf, h⟩ i ↦ h ▸ Fintype.mem_piFinset.mp hf i,
    fun hu ↦ ⟨fun i ↦ u i, Fintype.mem_piFinset.mpr hu, rfl⟩⟩
/-- Exact cardinality `(ballParamBoxGrid d S₁ S₂).card = S₁.card * S₂.card ^ (d - 1)`. -/
theorem card_ballParamBoxGrid {d : ℕ} (hd : 1 ≤ d) (S₁ S₂ : Finset ℝ) :
    (ballParamBoxGrid d S₁ S₂).card = S₁.card * S₂.card ^ (d - 1) := by
  rw [ballParamBoxGrid_def, Finset.card_image_of_injective _ (WithLp.toLp_injective 2),
    Fintype.card_piFinset]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); simp [Fin.prod_univ_succ]
/-- Inclusion of `ballParamBoxGrid d S₁ S₂` in `unitCube d`. -/
theorem ballParamBoxGrid_subset_unitCube {d : ℕ} {S₁ S₂ : Finset ℝ}
    (hS₁ : (S₁ : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1) (hS₂ : (S₂ : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1) :
    (ballParamBoxGrid d S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d := fun _ hu i ↦ by
  have hi := mem_ballParamBoxGrid.mp (Finset.mem_coe.mp hu) i
  split_ifs at hi <;> [exact hS₁ hi; exact hS₂ hi]
/-- Parameter grid `C_{m n} × (C_{2 m n})^{d - 1}` of Chebyshev zero nodes on `[-1, 1]^d`. -/
noncomputable def ballCubeParamGrid (d m n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ballParamBoxGrid d (chebyshevPoints (m * n)) (chebyshevPoints (2 * m * n))
/-- Membership characterization for `ballCubeParamGrid`. -/
@[simp, grind =]
theorem mem_ballCubeParamGrid {d m n : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ ballCubeParamGrid d m n ↔ ∀ i : Fin d,
      u i ∈ if i.1 = 0 then chebyshevPoints (m * n) else chebyshevPoints (2 * m * n) :=
  mem_ballParamBoxGrid
/-- Exact cardinality `(ballCubeParamGrid d m n).card = 2 ^ (d - 1) * (m * n) ^ d`. -/
theorem card_ballCubeParamGrid {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) :
    (ballCubeParamGrid d m n).card = 2 ^ (d - 1) * (m * n) ^ d := by
  rw [ballCubeParamGrid, card_ballParamBoxGrid hd, card_chebyshevPoints, card_chebyshevPoints]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [Nat.succ_sub_one, mul_assoc]; rw [mul_pow, pow_succ']; ring
/-- Inclusion of `ballCubeParamGrid d m n` in `unitCube d`. -/
theorem ballCubeParamGrid_subset_unitCube (d m n : ℕ) :
    (ballCubeParamGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d :=
  ballParamBoxGrid_subset_unitCube (chebyshevPoints_subset_Icc _) (chebyshevPoints_subset_Icc _)
/-- Parameter grid `C_{m n} × (C_{2 m n})^{d - 1}` of Chebyshev–Lobatto nodes on `[-1, 1]^d`. -/
noncomputable def ballCubeParamLobattoGrid (d m n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ballParamBoxGrid d (chebyshevLobattoPoints (m * n)) (chebyshevLobattoPoints (2 * m * n))
/-- Membership characterization for `ballCubeParamLobattoGrid`. -/
@[simp, grind =]
theorem mem_ballCubeParamLobattoGrid {d m n : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ ballCubeParamLobattoGrid d m n ↔ ∀ i : Fin d, u i ∈
      if i.1 = 0 then chebyshevLobattoPoints (m * n) else chebyshevLobattoPoints (2 * m * n) :=
  mem_ballParamBoxGrid
/-- Exact cardinality of `ballCubeParamLobattoGrid d m n`. -/
theorem card_ballCubeParamLobattoGrid {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) :
    (ballCubeParamLobattoGrid d m n).card = (m * n + 1) * (2 * m * n + 1) ^ (d - 1) := by
  rw [ballCubeParamLobattoGrid, card_ballParamBoxGrid hd, card_chebyshevLobattoPoints,
    card_chebyshevLobattoPoints]
/-- Inclusion of `ballCubeParamLobattoGrid d m n` in `unitCube d`. -/
theorem ballCubeParamLobattoGrid_subset_unitCube (d m n : ℕ) :
    (ballCubeParamLobattoGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d :=
  ballParamBoxGrid_subset_unitCube (chebyshevLobattoPoints_subset_Icc _)
    (chebyshevLobattoPoints_subset_Icc _)
/-- Product Chebyshev zero mesh `X_n^m = S(C_{m n} × (C_{2 m n})^{d - 1})` on `unitBall d`. -/
noncomputable def ballChebyshevGrid (d m n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (ballCubeParamGrid d m n).image (ballSphereChebMap d)
/-- Membership characterization for `ballChebyshevGrid`. -/
theorem mem_ballChebyshevGrid {d m n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ ballChebyshevGrid d m n ↔ ∃ u ∈ ballCubeParamGrid d m n, ballSphereChebMap d u = x :=
  Finset.mem_image
/-- Inclusion of `ballChebyshevGrid d m n` in `unitBall d`. -/
theorem ballChebyshevGrid_subset_unitBall (d m n : ℕ) :
    (ballChebyshevGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d := by
  rintro x hx; obtain ⟨u, hu, rfl⟩ := mem_ballChebyshevGrid.mp (Finset.mem_coe.mp hx)
  exact ballSphereChebMap_mem_unitBall d (ballCubeParamGrid_subset_unitCube d m n hu)
private lemma ballCubeParamGrid_mem_Ioo {d m n : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ ballCubeParamGrid d m n) (i : Fin d) : u i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hi := mem_ballCubeParamGrid.mp hu i
  split_ifs at hi <;> exact chebyshevPoints_subset_Ioo _ hi
/-- Interior inclusion: `ballChebyshevGrid d m n` lies strictly inside `Metric.ball 0 1`. -/
theorem ballChebyshevGrid_subset_openBall {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) :
    (ballChebyshevGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rintro x hx; obtain ⟨u, hu, rfl⟩ := mem_ballChebyshevGrid.mp (Finset.mem_coe.mp hx)
  exact ballSphereChebMap_mem_openBall_of_Ioo hd (ballCubeParamGrid_mem_Ioo hu)
/-- Cardinality upper bound `(ballChebyshevGrid d m n).card ≤ 2 ^ (d - 1) * (m * n) ^ d`. -/
theorem card_ballChebyshevGrid_le {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) :
    (ballChebyshevGrid d m n).card ≤ 2 ^ (d - 1) * (m * n) ^ d :=
  Finset.card_image_le.trans (card_ballCubeParamGrid hd m n).le
/-- Exact cardinality `(ballChebyshevGrid d m n).card = 2 ^ (d - 1) * (m * n) ^ d` (`2 ≤ d`). -/
theorem card_ballChebyshevGrid {d : ℕ} (hd : 2 ≤ d) (m n : ℕ) :
    (ballChebyshevGrid d m n).card = 2 ^ (d - 1) * (m * n) ^ d := by
  rw [ballChebyshevGrid, Finset.card_image_of_injOn, card_ballCubeParamGrid (by omega) m n]
  exact fun _ hu₁ _ hu₂ ↦ ballSphereChebMap_injOn_Ioo hd
    (ballCubeParamGrid_mem_Ioo (Finset.mem_coe.mp hu₁))
    (ballCubeParamGrid_mem_Ioo (Finset.mem_coe.mp hu₂))
/-- Product Chebyshev–Lobatto mesh `X_n^m = S(C_{m n} × (C_{2 m n})^{d - 1})` on `unitBall d`. -/
noncomputable def ballChebyshevLobattoGrid (d m n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (ballCubeParamLobattoGrid d m n).image (ballSphereChebMap d)
/-- Membership characterization for `ballChebyshevLobattoGrid`. -/
theorem mem_ballChebyshevLobattoGrid {d m n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ ballChebyshevLobattoGrid d m n ↔
      ∃ u ∈ ballCubeParamLobattoGrid d m n, ballSphereChebMap d u = x := Finset.mem_image
/-- Inclusion of `ballChebyshevLobattoGrid d m n` in `unitBall d`. -/
theorem ballChebyshevLobattoGrid_subset_unitBall (d m n : ℕ) :
    (ballChebyshevLobattoGrid d m n : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d := by
  rintro x hx; obtain ⟨u, hu, rfl⟩ := mem_ballChebyshevLobattoGrid.mp (Finset.mem_coe.mp hx)
  exact ballSphereChebMap_mem_unitBall d (ballCubeParamLobattoGrid_subset_unitCube d m n hu)
/-- Cardinality upper bound `(ballChebyshevLobattoGrid d m n).card`. -/
theorem card_ballChebyshevLobattoGrid_le {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) :
    (ballChebyshevLobattoGrid d m n).card ≤ (m * n + 1) * (2 * m * n + 1) ^ (d - 1) :=
  Finset.card_image_le.trans (card_ballCubeParamLobattoGrid hd m n).le
private lemma eval_mvPoly_smul {d : ℕ} (c : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) (r : ℝ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (c i) * Polynomial.X) p).eval r =
      MvPolynomial.eval (fun i ↦ r * c i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, mul_comm r (c i)]
private lemma exists_univariate_poly_sphericalMap_radial {d n : ℕ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ n) (θ : Fin (d - 1) → ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ r : ℝ,
      q.eval r = TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r θ) := by
  classical
  let f : Fin d → ℝ[X] := fun i ↦ Polynomial.C (sphericalMap d 1 θ i) * Polynomial.X
  refine ⟨MvPolynomial.aeval f p, ?_, fun r ↦ ?_⟩
  · have hq_eq : MvPolynomial.aeval f p =
        ∑ s ∈ p.support, Polynomial.C (p.coeff s) * ∏ i ∈ s.support, (f i) ^ s i := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, Finsupp.prod,
        map_prod]; simp [map_pow]
    rw [hq_eq]; refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ s.support, ((f i) ^ s i).natDegree ≤ ∑ i ∈ s.support, s i * (f i).natDegree :=
          Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
      _ ≤ ∑ i ∈ s.support, s i * 1 := Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul_left _ (by dsimp [f]; exact Polynomial.natDegree_mul_le.trans (by simp))
      _ = s.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
      _ ≤ n := (le_totalDegree hs).trans hp
  · rw [TauCeti.polynomialEvalₗ_apply, eval_mvPoly_smul]
    refine congr_arg (fun g ↦ MvPolynomial.eval g p) (funext fun i ↦ ?_)
    simpa using (congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (sphericalMap_smul d r 1 θ)).symm
private lemma supNormOn_Icc_zero_one_le_of_isChebyshevAngleNet {m n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) {S₁ : Finset ℝ} (hS₁ : IsChebyshevAngleNet S₁ (m * n)) {q : ℝ[X]}
    (hq : q.natDegree ≤ n) :
    FiniteElement.supNormOn (Set.Icc (0 : ℝ) 1) (fun r ↦ q.eval r) ≤ chebyshevConstant m *
      FiniteElement.supNormOn (S₁.image (fun u ↦ u / 2 + 1 / 2) : Set ℝ) (fun r ↦ q.eval r) := by
  classical
  let L : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)
  let qtilde : ℝ[X] := q.comp L
  have hL_deg : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  have hqtilde_deg : qtilde.natDegree ≤ n := (Polynomial.natDegree_comp_le).trans
    ((Nat.mul_le_mul_left q.natDegree hL_deg).trans (by simpa using hq))
  let P₁ : MvPolynomial (Fin 1) ℝ := qtilde.eval₂ MvPolynomial.C (MvPolynomial.X 0)
  have hP₁_deg : P₁.totalDegree ≤ n := by
    rw [show P₁ = ∑ j ∈ qtilde.support,
        MvPolynomial.C (qtilde.coeff j) * (MvPolynomial.X 0) ^ j from Polynomial.eval₂_eq_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa using (Polynomial.le_natDegree_of_mem_supp j hj).trans hqtilde_deg)
  have hP₁_eval : ∀ x : EuclideanSpace ℝ (Fin 1),
      TauCeti.polynomialEvalₗ (Fin 1) P₁ x = q.eval (x 0 / 2 + 1 / 2) := fun x ↦ by
    rw [TauCeti.polynomialEvalₗ_apply]
    let ev : MvPolynomial (Fin 1) ℝ →+* ℝ := MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun i ↦ x i)
    have h1 : ev (qtilde.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = qtilde.eval (x 0) := by
      rw [Polynomial.hom_eval₂, show ev.comp MvPolynomial.C = RingHom.id ℝ by ext r; simp [ev],
        show ev (MvPolynomial.X 0) = x 0 by simp [ev]]; rfl
    change ev P₁ = _; rw [h1, Polynomial.eval_comp]; congr 1
    simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 / 2 + 1 / 2
  have himg_Icc : g '' {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} =
      Set.Icc (0 : ℝ) 1 := by
    ext r; refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun hr ↦
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * r - 1), fun _ ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        by dsimp [g]; ring⟩⟩
    have h0 := hx 0; dsimp [g] at h; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have himg_grid : g '' (cubeGrid 1 S₁ : Set (EuclideanSpace ℝ (Fin 1))) =
      (S₁.image (fun u ↦ u / 2 + 1 / 2) : Set ℝ) := by
    ext r; refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨x 0, mem_cubeGrid.mp hx 0, rfl⟩), fun hr ↦ ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hr) with ⟨u, hu, rfl⟩
    exact ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ u),
      Finset.mem_coe.mpr (mem_cubeGrid.mpr fun _ ↦ hu), by dsimp [g]⟩
  have hfun_eq : TauCeti.polynomialEvalₗ (Fin 1) P₁ = (fun r ↦ q.eval r) ∘ g := funext hP₁_eval
  rw [← himg_Icc, FiniteElement.supNormOn_image_comp, ← hfun_eq,
    ← himg_grid, FiniteElement.supNormOn_image_comp, ← hfun_eq]
  exact supNormOn_unitCube_le_of_isChebyshevAngleNet (hd := le_rfl) hm hn hS₁ hP₁_deg
private lemma isTrigPolyDegLE_sphericalMap_coord {d : ℕ} (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (j : Fin (d - 1)) (i : Fin d) :
    Real.IsTrigPolyDegLE 1 (fun t : ℝ ↦ sphericalMap d r (Function.update θ j t) i) := by
  simp only [sphericalMap_apply]
  have hupd_fin : ∀ (m : ℕ) (hm : m ≤ d - 1) (hmj : m ≤ j.1) (t : ℝ),
      ∏ k : Fin m, Real.sin (Function.update θ j t ⟨k.1, by omega⟩) =
        ∏ k : Fin m, Real.sin (θ ⟨k.1, by omega⟩) := fun m hm hmj t ↦
    Finset.prod_congr rfl fun k _ ↦ by
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by have := k.isLt; dsimp; omega))]
  by_cases hi : i.1 < d - 1
  · simp only [hi, ↓reduceDIte]
    rcases lt_trichotomy i.1 j.1 with hij | hij | hji
    · exact (Real.isTrigPolyDegLE_const (r * Real.cos (θ ⟨i.1, hi⟩) *
          ∏ k : Fin i.1, Real.sin (θ ⟨k.1, by omega⟩)) 1).congr fun t ↦ by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), hupd_fin i.1 hi.le hij.le t]
    · let C : ℝ := r * ∏ k : Fin i.1, Real.sin (θ ⟨k.1, by omega⟩)
      exact ((Real.isTrigPolyDegLE_cos (k := 1) (n := 1) le_rfl).smul C).congr fun t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul]
        rw [show (⟨i.1, hi⟩ : Fin (d - 1)) = j from Fin.ext hij, Function.update_self,
          hupd_fin i.1 hi.le hij.le t]; dsimp [C]; ring
    · let k₀ : Fin i.1 := ⟨j.1, hji⟩
      let C : ℝ :=
        r * Real.cos (θ ⟨i.1, hi⟩) * ∏ k ∈ Finset.univ.erase k₀, Real.sin (θ ⟨k.1, by omega⟩)
      exact ((Real.isTrigPolyDegLE_sin (k := 1) (n := 1) le_rfl).smul C).congr fun t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul]
        have hprod :
            (∏ x ∈ Finset.univ.erase k₀, Real.sin (Function.update θ j t ⟨x.1, by omega⟩)) =
              ∏ x ∈ Finset.univ.erase k₀, Real.sin (θ ⟨x.1, by omega⟩) :=
          Finset.prod_congr rfl fun k hk ↦ by
            have hne : (⟨k.1, by omega⟩ : Fin (d - 1)) ≠ j :=
              Fin.ne_of_val_ne fun hval ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hval)
            exact congr_arg Real.sin (Function.update_of_ne hne t θ)
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
          show (⟨k₀.1, by omega⟩ : Fin (d - 1)) = j from Fin.ext rfl, Function.update_self, hprod]
        dsimp [C]; ring
  · simp only [hi, ↓reduceDIte]; let C : ℝ := r * ∏ k ∈ Finset.univ.erase j, Real.sin (θ k)
    exact ((Real.isTrigPolyDegLE_sin (k := 1) (n := 1) le_rfl).smul C).congr fun t ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
        Finset.prod_congr rfl fun k hk ↦
          congr_arg Real.sin (Function.update_of_ne (Finset.mem_erase.mp hk).1 t θ)]
      dsimp [C]; ring
private lemma isTrigPolyDegLE_mvPolynomial_sphericalMap {d n : ℕ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ n) (r : ℝ) (θ : Fin (d - 1) → ℝ)
    (j : Fin (d - 1)) : Real.IsTrigPolyDegLE n (fun t : ℝ ↦
      TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r (Function.update θ j t))) := by
  classical
  have hev : ∀ t : ℝ,
      TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r (Function.update θ j t)) =
        ∑ s ∈ p.support, p.coeff s *
          ∏ i : Fin d, (sphericalMap d r (Function.update θ j t) i) ^ (s i) := fun t ↦ by
    rw [TauCeti.polynomialEvalₗ_apply]; nth_rw 1 [p.as_sum]; rw [map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  refine (Real.isTrigPolyDegLE_finsetSum p.support fun s hs ↦ ?_).congr fun t ↦ (hev t).symm
  have hdeg_le : ∑ i : Fin d, s i * 1 ≤ n := by
    have hsum : ∑ i : Fin d, s i = s.sum (fun _ e ↦ e) :=
      (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm
    simpa [hsum] using (le_totalDegree hs).trans hp
  exact ((Real.isTrigPolyDegLE_finsetProd Finset.univ (fun i : Fin d ↦ s i * 1)
    fun i _ ↦ (isTrigPolyDegLE_sphericalMap_coord r θ j i).pow (s i)).mono hdeg_le).smul (p.coeff s)
private lemma exists_mem_finset_abs_ge_of_supNormOn_le {S : Finset ℝ} (hS : S.Nonempty)
    {φ : ℝ → ℝ} {c t : ℝ} (hle : |φ t| ≤ c * FiniteElement.supNormOn (S : Set ℝ) φ) :
    ∃ s ∈ S, |φ t| ≤ c * |φ s| := by
  obtain ⟨s, hs, hsup⟩ := S.exists_mem_eq_sup' hS (fun y ↦ |φ y|)
  have hsup_eq : FiniteElement.supNormOn (S : Set ℝ) φ = |φ s| := by
    rw [FiniteElement.supNormOn_def]; exact le_antisymm
      (csSup_le ((Finset.coe_nonempty.mpr hS).image _) (Set.forall_mem_image.mpr fun y hy ↦
        hsup ▸ Finset.le_sup' (fun z ↦ |φ z|) hy))
      (le_csSup (S.finite_toSet.image _).bddAbove ⟨s, Finset.mem_coe.mpr hs, rfl⟩)
  rw [hsup_eq] at hle; exact ⟨s, hs, hle⟩
/-- **Norming inequality for Chebyshev angle nets on `unitBall d`**: for `2 ≤ d`, `2 ≤ m`, and
`1 ≤ n`, the image of `ballParamBoxGrid d S₁ S₂` under `ballSphereChebMap d` is a degree-`n`
polynomial norming set on `unitBall d` with constant `(chebyshevConstant m) ^ d`. -/
theorem isPolyNormingSet_ballGrid {d m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    {S₁ S₂ : Finset ℝ} (hS₁ : IsChebyshevAngleNet S₁ (m * n))
    (hS₂ : IsChebyshevAngleNet S₂ (2 * m * n)) : IsPolyNormingSet d n (unitBall d)
      ((ballParamBoxGrid d S₁ S₂).image (ballSphereChebMap d)) (chebyshevConstant m ^ d) := by
  have hS₁_sub := ((isChebyshevAngleNet_def S₁ (m * n)).mp hS₁).1
  have hS₁_ne := ((isChebyshevAngleNet_def S₁ (m * n)).mp hS₁).2.1
  have hS₂_sub := ((isChebyshevAngleNet_def S₂ (2 * m * n)).mp hS₂).1
  have hS₂_ne := ((isChebyshevAngleNet_def S₂ (2 * m * n)).mp hS₂).2.1
  have hsub : (((ballParamBoxGrid d S₁ S₂).image (ballSphereChebMap d) :
      Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d := by
    rintro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ballSphereChebMap_mem_unitBall d (ballParamBoxGrid_subset_unitCube hS₁_sub hS₂_sub hu)
  refine ⟨hsub, fun p hp ↦ ?_⟩
  set c : ℝ := chebyshevConstant m; have hc_pos : 0 < c := chebyshevConstant_pos hm
  let I_k : ℕ → Set ℝ :=
    fun k ↦ if k + 1 < d - 1 then Set.Icc 0 Real.pi else Set.Icc 0 (2 * Real.pi)
  let G_k : ℕ → Finset ℝ := fun k ↦
    if k + 1 < d - 1 then S₂.image (sigmaMap 0 Real.pi) else S₂.image (sigmaMap 0 (2 * Real.pi))
  have hG_ne : ∀ k, (G_k k).Nonempty := fun k ↦ by dsimp [G_k]; split_ifs <;> exact hS₂_ne.image _
  have h_ang_step : ∀ (r : ℝ) (θ : Fin (d - 1) → ℝ) (k : Fin (d - 1)), θ k ∈ I_k k.1 →
      ∃ t₀ ∈ G_k k.1, |TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r θ)| ≤
        c * |TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r (Function.update θ k t₀))| := by
    intro r θ k hk_mem
    let φ : ℝ → ℝ := fun t ↦
      TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r (Function.update θ k t))
    have hφ_trig := isTrigPolyDegLE_mvPolynomial_sphericalMap hp r θ k
    have hpt_le : |φ (θ k)| ≤ FiniteElement.supNormOn (I_k k.1) φ := by
      refine FiniteElement.abs_apply_le_supNormOn ?_ hk_mem; dsimp [I_k]; split_ifs <;>
        exact (isCompact_Icc.image (Real.continuous_of_isTrigPolyDegLE hφ_trig).abs).bddAbove
    have hnorm_le : FiniteElement.supNormOn (I_k k.1) φ ≤
        c * FiniteElement.supNormOn (G_k k.1 : Set ℝ) φ := by
      dsimp [I_k, G_k]; split_ifs
      · exact PaperLib.NumericalAnalysis.supNormOn_Icc_le_of_isTrigPolyDegLE hm hn Real.pi_pos.le
          (by linarith [Real.pi_pos]) hφ_trig hS₂
      · exact PaperLib.NumericalAnalysis.supNormOn_Icc_le_of_isTrigPolyDegLE hm hn
          (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos]) hφ_trig hS₂
    obtain ⟨t₀, ht₀_mem, ht₀_le⟩ :=
      exists_mem_finset_abs_ge_of_supNormOn_le (hG_ne k.1) (hpt_le.trans hnorm_le)
    exact ⟨t₀, ht₀_mem, by simpa [φ, Function.update_eq_self] using ht₀_le⟩
  have h_ang_ind : ∀ (m₀ : ℕ), m₀ ≤ d - 1 → ∀ (r : ℝ) (θ : Fin (d - 1) → ℝ),
      (∀ k : Fin (d - 1), θ k ∈ I_k k.1) →
      ∃ θ' : Fin (d - 1) → ℝ, (∀ k : Fin (d - 1), k.1 < m₀ → θ' k ∈ G_k k.1) ∧
        (∀ k : Fin (d - 1), m₀ ≤ k.1 → θ' k = θ k) ∧
        |TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r θ)| ≤
          c ^ m₀ * |TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r θ')| := by
    intro m₀ hm₀ r θ hθ_mem; induction m₀ with
    | zero => exact ⟨θ, fun _ hk ↦ by omega, fun _ _ ↦ rfl, by simp⟩
    | succ m₀ ih =>
      obtain ⟨θ', hθ'_G, hθ'_eq, hθ'_bd⟩ := ih (by omega)
      let k₀ : Fin (d - 1) := ⟨m₀, by omega⟩
      obtain ⟨t₀, ht₀_mem, ht₀_bd⟩ := h_ang_step r θ' k₀ (hθ'_eq k₀ le_rfl ▸ hθ_mem k₀)
      refine ⟨Function.update θ' k₀ t₀, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · rw [Function.update_of_ne (Fin.ne_of_val_ne (show k.1 ≠ m₀ by omega))]; exact hθ'_G k hlt
        · rw [show k = k₀ from Fin.ext heq, Function.update_self]; simpa [k₀] using ht₀_mem
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (show k.1 ≠ m₀ by omega))]
        exact hθ'_eq k (by omega)
      · exact hθ'_bd.trans ((mul_le_mul_of_nonneg_left ht₀_bd (pow_nonneg hc_pos.le m₀)).trans_eq
          (by rw [← mul_assoc, pow_succ]))
  let X_mesh : Set (EuclideanSpace ℝ (Fin d)) :=
    ((ballParamBoxGrid d S₁ S₂).image (ballSphereChebMap d) : Finset (EuclideanSpace ℝ (Fin d)))
  have hbdd_X : BddAbove ((fun x ↦ |TauCeti.polynomialEvalₗ (Fin d) p x|) '' X_mesh) :=
    (((ballParamBoxGrid d S₁ S₂).image (ballSphereChebMap d)).finite_toSet.image _).bddAbove
  refine FiniteElement.supNormOn_le_of_forall (nonempty_unitBall d) fun x hx ↦ ?_
  obtain ⟨⟨r, θ⟩, ⟨hr_mem, hθ_mem⟩, rfl⟩ := sphericalMap_surjOn hd hx; dsimp only at hr_mem hθ_mem
  obtain ⟨θ', hθ'_G, -, hθ'_bd⟩ := h_ang_ind (d - 1) le_rfl r θ fun k ↦ by
    dsimp [I_k]; have hk := hθ_mem k; split_ifs at hk ⊢ <;> exact hk
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_univariate_poly_sphericalMap_radial hp θ'
  have hpt_r : |q.eval r| ≤ FiniteElement.supNormOn (Set.Icc (0 : ℝ) 1) (fun ρ ↦ q.eval ρ) :=
    FiniteElement.abs_apply_le_supNormOn (isCompact_Icc.image q.continuous.abs).bddAbove hr_mem
  obtain ⟨r₀, hr₀_mem, hr₀_bd⟩ := exists_mem_finset_abs_ge_of_supNormOn_le (φ := fun ρ ↦ q.eval ρ)
    (hS₁_ne.image (fun u ↦ u / 2 + 1 / 2))
    (hpt_r.trans (supNormOn_Icc_zero_one_le_of_isChebyshevAngleNet hm hn hS₁ hq_deg))
  rw [hq_eval r, hq_eval r₀] at hr₀_bd
  rcases Finset.mem_image.mp hr₀_mem with ⟨u₀, hu₀_mem, hu₀_eq⟩
  have hθ'_pre : ∀ k : Fin (d - 1), ∃ v ∈ S₂,
      (if k.1 + 1 < d - 1 then sigmaMap 0 Real.pi v else sigmaMap 0 (2 * Real.pi) v) = θ' k := by
    intro k; have hk := hθ'_G k k.isLt; dsimp [G_k] at hk
    split_ifs at hk ⊢ <;> exact Finset.mem_image.mp hk
  choose v hv_mem hv_eq using hθ'_pre
  let u_mesh : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (prependAngle u₀ v)
  have hu_mesh_mem : u_mesh ∈ ballParamBoxGrid d S₁ S₂ := by
    rw [mem_ballParamBoxGrid]; intro j; by_cases hj : j.1 = 0 <;>
      simp [u_mesh, prependAngle, hj, hu₀_mem, hv_mem]
  have hx_mesh_mem : ballSphereChebMap d u_mesh ∈ X_mesh :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u_mesh, hu_mesh_mem, rfl⟩)
  calc |TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r θ)|
      ≤ c ^ (d - 1) * |TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r θ')| := hθ'_bd
    _ ≤ c ^ (d - 1) * (c * |TauCeti.polynomialEvalₗ (Fin d) p (sphericalMap d r₀ θ')|) :=
        mul_le_mul_of_nonneg_left hr₀_bd (pow_nonneg hc_pos.le (d - 1))
    _ = c ^ d * |TauCeti.polynomialEvalₗ (Fin d) p (ballSphereChebMap d u_mesh)| := by
        rw [ballSphereChebMap, ballAngleLift_prepend (by omega : 1 ≤ d) hu₀_eq hv_eq,
          ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    _ ≤ c ^ d * FiniteElement.supNormOn X_mesh (TauCeti.polynomialEvalₗ (Fin d) p) :=
        mul_le_mul_of_nonneg_left (FiniteElement.abs_apply_le_supNormOn hbdd_X hx_mesh_mem)
          (pow_nonneg hc_pos.le d)
/-- Product Chebyshev zero grids form an admissible polynomial mesh on `unitBall d`. -/
theorem admissiblePolyMesh_ballChebyshevGrid {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    IsAdmissiblePolyMesh d (unitBall d) (ballChebyshevGrid d m) (chebyshevConstant m ^ d) d := by
  refine ⟨fun n _ ↦ ballChebyshevGrid_subset_unitBall d m n, fun n hn ↦ ?_,
    ⟨(2 : ℝ) ^ (d - 1) * (m : ℝ) ^ d, by positivity, fun n _ ↦ ?_⟩⟩
  · rw [ballChebyshevGrid, ballCubeParamGrid, chebyshevPoints_def]
    exact isPolyNormingSet_ballGrid hd hm hn
      (chebyshevZeroFinset_isChebyshevAngleNet (Nat.mul_pos (by omega) hn))
      (chebyshevZeroFinset_isChebyshevAngleNet
        (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hn))
  · simpa [Nat.cast_mul, Nat.cast_pow, Real.rpow_natCast, mul_pow, mul_assoc] using
      (Nat.cast_le (α := ℝ)).mpr (card_ballChebyshevGrid_le (by omega) m n)
/-- Product Chebyshev–Lobatto grids form an admissible polynomial mesh on `unitBall d`. -/
theorem admissiblePolyMesh_ballChebyshevLobattoGrid {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    IsAdmissiblePolyMesh d (unitBall d) (ballChebyshevLobattoGrid d m)
      (chebyshevConstant m ^ d) d := by
  refine ⟨fun n _ ↦ ballChebyshevLobattoGrid_subset_unitBall d m n, fun n hn ↦ ?_,
    ⟨((m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ (d - 1), by positivity, fun n hn ↦ ?_⟩⟩
  · rw [ballChebyshevLobattoGrid, ballCubeParamLobattoGrid, chebyshevLobattoPoints_def]
    exact isPolyNormingSet_ballGrid hd hm hn
      (chebyshevLobattoFinset_isChebyshevAngleNet (Nat.mul_pos (by omega) hn))
      (chebyshevLobattoFinset_isChebyshevAngleNet
        (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hn))
  · have hprod_nat : (ballChebyshevLobattoGrid d m n).card ≤
        ((m + 1) * (2 * m + 1) ^ (d - 1)) * n ^ d := by
      refine (card_ballChebyshevLobattoGrid_le (by omega) m n).trans ?_
      have hmul := Nat.mul_le_mul (by nlinarith : m * n + 1 ≤ (m + 1) * n)
        (Nat.pow_le_pow_left (by nlinarith : 2 * m * n + 1 ≤ (2 * m + 1) * n) (d - 1))
      rw [mul_pow] at hmul; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simpa [Nat.succ_sub_one, pow_succ', mul_assoc, mul_left_comm, mul_comm] using hmul
    simpa [Real.rpow_natCast, mul_assoc] using (Nat.cast_le (α := ℝ)).mpr hprod_nat
/-- Any closed ball `Metric.closedBall c R` (`0 < R`) is an affine homothety of `unitBall d`. -/
theorem closedBall_eq_image_homothety {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) :
    Metric.closedBall c R = FiniteElement.homothetyAffineEquiv c hR.ne' '' unitBall d := by
  ext y; rw [Set.mem_image]; constructor
  · intro hy; refine ⟨R⁻¹ • (y - c), ?_, by simp [FiniteElement.homothetyAffineEquiv_apply,
        smul_smul, hR.ne']⟩
    rw [unitBall_eq_closedBall, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le, ← dist_eq_norm]
    calc R⁻¹ * dist y c ≤ R⁻¹ * R :=
          mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) (inv_pos.mpr hR).le
      _ = 1 := inv_mul_cancel₀ hR.ne'
  · rintro ⟨x, hx, rfl⟩; rw [unitBall_eq_closedBall, mem_closedBall_zero_iff] at hx
    rw [FiniteElement.homothetyAffineEquiv_apply, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hR.le]; nlinarith
/-- Admissible polynomial mesh on any closed Euclidean ball `Metric.closedBall c R`. -/
theorem admissiblePolyMesh_closedBall {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    IsAdmissiblePolyMesh d (Metric.closedBall c R) (fun n ↦ (ballChebyshevGrid d m n).map
        (FiniteElement.homothetyAffineEquiv c hR.ne').toEquiv.toEmbedding)
      (chebyshevConstant m ^ d) d :=
  (closedBall_eq_image_homothety c hR).symm ▸
    (admissiblePolyMesh_ballChebyshevGrid hd hm).image_affineEquiv
      (FiniteElement.homothetyAffineEquiv c hR.ne')
/-- Admissible polynomial mesh on a finite nonempty union of closed Euclidean balls. -/
theorem isAdmissiblePolyMesh_biUnion_balls {d m : ℕ} {ι : Type*} (hd : 2 ≤ d) (hm : 2 ≤ m)
    (R : Finset ι) (hR : R.Nonempty) (c : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) :
    IsAdmissiblePolyMesh d (⋃ i ∈ R, Metric.closedBall (c i) (r i))
      (fun n ↦ R.biUnion fun i ↦ (ballChebyshevGrid d m n).map
        (FiniteElement.homothetyAffineEquiv (c i) (hr i).ne').toEquiv.toEmbedding)
      (chebyshevConstant m ^ d) d := by
  classical
  simpa [Finset.sup'_const hR _] using IsAdmissiblePolyMesh.biUnion_const_exp R hR
    (fun i ↦ Metric.closedBall (c i) (r i)) (fun i _ ↦ isCompact_closedBall (c i) (r i))
    (fun i n ↦ (ballChebyshevGrid d m n).map
      (FiniteElement.homothetyAffineEquiv (c i) (hr i).ne').toEquiv.toEmbedding)
    (fun _ ↦ chebyshevConstant m ^ d) d fun i _ ↦ admissiblePolyMesh_closedBall hd hm (c i) (hr i)
/-- Two-sided Lebesgue constant estimate on a finite nonempty union of closed Euclidean balls
using `isAdmissiblePolyMesh_biUnion_balls`. -/
theorem lebesgueConstant_bounds_biUnion_balls {d M m n : ℕ} {ι : Type*}
    (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (R : Finset ι) (hR : R.Nonempty) (c : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) [CompactSpace (⋃ i ∈ R, Metric.closedBall (c i) (r i))]
    (ξ : Fin M → ⋃ i ∈ R, Metric.closedBall (c i) (r i)) (hξ : Function.Injective ξ)
    (φ : Fin M → C(⋃ i ∈ R, Metric.closedBall (c i) (r i), ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (⋃ i ∈ R, Metric.closedBall (c i) (r i)) n) :
    lebesgueMeshNorm (⋃ i ∈ R, Metric.closedBall (c i) (r i)) φ
        (R.biUnion fun i ↦ (ballChebyshevGrid d m n).map
          (FiniteElement.homothetyAffineEquiv (c i) (hr i).ne').toEquiv.toEmbedding) ≤
      ‖samplingOperator (⋃ i ∈ R, Metric.closedBall (c i) (r i)) ξ φ‖ ∧
    ‖samplingOperator (⋃ i ∈ R, Metric.closedBall (c i) (r i)) ξ φ‖ ≤ chebyshevConstant m ^ d *
      lebesgueMeshNorm (⋃ i ∈ R, Metric.closedBall (c i) (r i)) φ
        (R.biUnion fun i ↦ (ballChebyshevGrid d m n).map
          (FiniteElement.homothetyAffineEquiv (c i) (hr i).ne').toEquiv.toEmbedding) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (⋃ i ∈ R, Metric.closedBall (c i) (r i)) ξ φ
    (R.biUnion fun i ↦ (ballChebyshevGrid d m n).map
      (FiniteElement.homothetyAffineEquiv (c i) (hr i).ne').toEquiv.toEmbedding)
    (chebyshevConstant m ^ d) hξ hφ
    ((isAdmissiblePolyMesh_biUnion_balls hd hm R hR c r hr).isPolyNormingSet hn)
    (pow_nonneg (chebyshevConstant_pos hm).le d)

end BallGridsAndMeshes

/-! ### 4. Lebesgue Constant Bounds, Convergence, and Error Estimates on the Ball -/

section LebesgueBoundsAndErrors
/-- Operator norm identity on `unitBall d`: `lebesgueConstant (unitBall d) φ = ‖L_n‖`. -/
theorem lebesgueConstant_eq_norm_ball {d M : ℕ} (ξ : Fin M → unitBall d)
    (φ : Fin M → C(unitBall d, ℝ)) (hξ : Function.Injective ξ) :
    lebesgueConstant (unitBall d) φ = ‖samplingOperator (unitBall d) ξ φ‖ :=
  (norm_samplingOperator_eq_lebesgueConstant (unitBall d) ξ φ hξ).symm
/-- Two-sided Lebesgue constant estimate on `unitBall d` using `ballChebyshevGrid`. -/
theorem lebesgueConstant_bounds_ball {d M m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n) ≤
      ‖samplingOperator (unitBall d) ξ φ‖ ∧ ‖samplingOperator (unitBall d) ξ φ‖ ≤
      chebyshevConstant m ^ d * lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (unitBall d) ξ φ (ballChebyshevGrid d m n)
    (chebyshevConstant m ^ d) hξ hφ
    ((admissiblePolyMesh_ballChebyshevGrid hd hm).isPolyNormingSet hn)
    (pow_nonneg (chebyshevConstant_pos hm).le d)
/-- Two-sided Lebesgue constant estimate on `unitBall d` using `ballChebyshevLobattoGrid`. -/
theorem lebesgueConstant_bounds_ball_lobatto {d M m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    lebesgueMeshNorm (unitBall d) φ (ballChebyshevLobattoGrid d m n) ≤
      ‖samplingOperator (unitBall d) ξ φ‖ ∧ ‖samplingOperator (unitBall d) ξ φ‖ ≤
      chebyshevConstant m ^ d * lebesgueMeshNorm (unitBall d) φ (ballChebyshevLobattoGrid d m n) :=
  lebesgueConstant_bounds_of_isPolyNormingSet (unitBall d) ξ φ (ballChebyshevLobattoGrid d m n)
    (chebyshevConstant m ^ d) hξ hφ
    ((admissiblePolyMesh_ballChebyshevLobattoGrid hd hm).isPolyNormingSet hn)
    (pow_nonneg (chebyshevConstant_pos hm).le d)
/-- Two-sided Lebesgue constant estimate on `ballChebyshevGrid` from spanning `φ`. -/
theorem lebesgueConstant_bounds_ball_of_span {d M m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : Submodule.span ℝ (Set.range φ) = polyRestrictionSubmodule (unitBall d) n) :
    lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n) ≤
      ‖samplingOperator (unitBall d) ξ φ‖ ∧ ‖samplingOperator (unitBall d) ξ φ‖ ≤
      chebyshevConstant m ^ d * lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n) :=
  lebesgueConstant_bounds_ball hd hm hn ξ hξ φ fun i ↦ hφ ▸ Submodule.subset_span ⟨i, rfl⟩
/-- Any sampling projection onto `polyRestrictionSubmodule (unitBall d) n` has norm `≥ 1`. -/
theorem one_le_norm_samplingOperator_of_proj_ball {d M n : ℕ} (ξ : Fin M → unitBall d)
    (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hproj : ∀ f ∈ polyRestrictionSubmodule (unitBall d) n,
      samplingOperator (unitBall d) ξ φ f = f) : 1 ≤ ‖samplingOperator (unitBall d) ξ φ‖ :=
  (lebesgueConstant_eq_norm_ball ξ φ hξ).symm ▸ one_le_lebesgueConstant_of_proj (unitBall d)
    (nonempty_unitBall d) ξ φ (hproj _ (const_mem_polyRestrictionSubmodule (unitBall d) n 1))
/-- Two-sided Lebesgue constant estimate for Lagrange interpolation on `unitBall d`. -/
theorem lebesgueConstant_bounds_lagrange_ball {d N m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin N → unitBall d) (p : Fin N → MvPolynomial (Fin d) ℝ)
    (hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet (unitBall d) (p k)) =
      polyRestrictionSubmodule (unitBall d) n)
    (hξ : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det) :
    lebesgueMeshNorm (unitBall d) (lagrangeCardinal (unitBall d) ξ p) (ballChebyshevGrid d m n) ≤
      ‖samplingOperator (unitBall d) ξ (lagrangeCardinal (unitBall d) ξ p)‖ ∧
    ‖samplingOperator (unitBall d) ξ (lagrangeCardinal (unitBall d) ξ p)‖ ≤
      chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitBall d) (lagrangeCardinal (unitBall d) ξ p)
          (ballChebyshevGrid d m n) :=
  lebesgueConstant_bounds_ball_of_span hd hm hn ξ
    (injective_of_isUnit_vandermondeMatrix (unitBall d) ξ p hξ) (lagrangeCardinal (unitBall d) ξ p)
    (lagrangeCardinals_eq_vandermonde_ratio (unitBall d) ξ p hp_span hξ).2.2.1.2
private lemma exists_injective_unitBall {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ∃ ξ' : Fin M → unitBall d, Function.Injective ξ' := by
  refine ⟨fun i ↦ ⟨WithLp.toLp 2 fun j : Fin d ↦
      if j.1 = 0 then (i.1 : ℝ) / ((M : ℝ) + 1) else 0, by
    rw [mem_unitBall_iff, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)
      (fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have h01 : 0 ≤ (i.1 : ℝ) / ((M : ℝ) + 1) := by positivity
    have h11 : (i.1 : ℝ) / ((M : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : i.1 ≤ M + 1))
    change ((i.1 : ℝ) / ((M : ℝ) + 1)) ^ 2 ≤ 1; nlinarith⟩, fun i₁ i₂ h ↦ ?_⟩
  have h0 : (i₁.1 : ℝ) / ((M : ℝ) + 1) = (i₂.1 : ℝ) / ((M : ℝ) + 1) :=
    congr_arg (fun x : unitBall d ↦ x.1 ⟨0, hd⟩) h
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ (by positivity : (M : ℝ) + 1 ≠ 0)).mp h0))
/-- Discrete weighted least-squares on `unitBall d` satisfies the two-sided Lebesgue bounds. -/
theorem weightedLeastSquares_bounds_ball {d M N m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j) (π : Fin N → C(unitBall d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitBall d) n)
    (hπ_orth : ∀ k l : Fin N, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitBall d) n,
        weightedLeastSquaresCLM (unitBall d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitBall d) (weightedLeastSquaresWeights (unitBall d) ξ w π)
          (ballChebyshevGrid d m n) ≤ ‖weightedLeastSquaresCLM (unitBall d) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitBall d) ξ w π‖ ≤ chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitBall d) (weightedLeastSquaresWeights (unitBall d) ξ w π)
          (ballChebyshevGrid d m n) := by
  have hWLS := weightedLeastSquares_eq_reproducingKernel (unitBall d) ξ w hw π hπ_span hπ_orth
  obtain ⟨ξ', hξ'⟩ := exists_injective_unitBall (by omega : 1 ≤ d) M
  have hb := lebesgueConstant_bounds_ball hd hm hn ξ' hξ'
    (weightedLeastSquaresWeights (unitBall d) ξ w π) hWLS.2.2.2.1
  rw [← lebesgueConstant_eq_norm_ball ξ' _ hξ', ← hWLS.2.2.2.2.2.2] at hb
  exact ⟨hWLS.2.2.1, hb.1, hb.2⟩
/-- Sloan's hyperinterpolation on `unitBall d` satisfies the two-sided Lebesgue bounds. -/
theorem hyperinterpolation_bounds_ball {d M N m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (μ : MeasureTheory.Measure (unitBall d)) [MeasureTheory.IsFiniteMeasure μ]
    (ξ : Fin M → unitBall d) (w : Fin M → ℝ) (hw : ∀ j, 0 < w j)
    (hquad : ∀ q ∈ polyRestrictionSubmodule (unitBall d) (2 * n),
      ∫ x : unitBall d, q x ∂μ = ∑ j : Fin M, w j * q (ξ j))
    (π : Fin N → C(unitBall d, ℝ))
    (hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitBall d) n)
    (hL2 : ∀ k l : Fin N, ∫ x : unitBall d, π k x * π l x ∂μ = if k = l then 1 else 0) :
    (∀ f ∈ polyRestrictionSubmodule (unitBall d) n,
        hyperinterpolationCLM (unitBall d) ξ w π f = f) ∧
      lebesgueMeshNorm (unitBall d) (weightedLeastSquaresWeights (unitBall d) ξ w π)
          (ballChebyshevGrid d m n) ≤ ‖hyperinterpolationCLM (unitBall d) ξ w π‖ ∧
      ‖hyperinterpolationCLM (unitBall d) ξ w π‖ ≤ chebyshevConstant m ^ d *
        lebesgueMeshNorm (unitBall d) (weightedLeastSquaresWeights (unitBall d) ξ w π)
          (ballChebyshevGrid d m n) := by
  have hhyp := hyperinterpolation_eq_weightedLeastSquares (unitBall d) μ ξ w hw hquad π hπ_span
  rw [hhyp.2.1]; exact weightedLeastSquares_bounds_ball hd hm hn ξ w hw π hπ_span (hhyp.1.mp hL2)
private lemma tendsto_lebesgueMeshNorm_pow_of_bounds {d : ℕ} {L : ℝ} {A : ℕ → ℝ}
    (hbounds : ∀ m ≥ 2, A m ≤ L ∧ L ≤ chebyshevConstant m ^ d * A m) :
    Filter.Tendsto A Filter.atTop (nhds L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_chebyshevConstant_atTop.pow d).sub_const 1).mul_const L)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩)
  obtain ⟨hAL, hLA⟩ := hbounds m hm
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAL)]
  have hc1 : 0 ≤ chebyshevConstant m ^ d - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (one_lt_chebyshevConstant hm).le)
  nlinarith
private lemma relError_le_of_bounds_ball {c A L : ℝ} (hc : 1 ≤ c) (hL0 : 0 ≤ L)
    (hAL : A ≤ L) (hLA : L ≤ c * A) : 0 ≤ (L - A) / L ∧ (L - A) / L ≤ c - 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr hAL) hL0, ?_⟩
  rcases eq_or_lt_of_le hL0 with rfl | _
  · simp [hc]
  · have hrel := lebesgue_relError_le hc hAL hLA
    rw [abs_of_nonneg (sub_nonneg.mpr hAL)] at hrel; exact hrel.trans (div_le_self (by linarith) hc)
/-- Convergence of `‖λ_n‖_{X_n^m}` on `ballChebyshevGrid d m n` to `‖L_n‖` as `m → ∞`. -/
theorem tendsto_lebesgueMeshNorm_ball {d M n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    Filter.Tendsto (fun m : ℕ ↦ lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n))
      Filter.atTop (nhds ‖samplingOperator (unitBall d) ξ φ‖) :=
  tendsto_lebesgueMeshNorm_pow_of_bounds fun _ hm ↦ lebesgueConstant_bounds_ball hd hm hn ξ hξ φ hφ
/-- Convergence of `‖λ_n‖_{X_n^m}` on `ballChebyshevLobattoGrid d m n` to `‖L_n‖` as `m → ∞`. -/
theorem tendsto_lebesgueMeshNorm_ball_lobatto {d M n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    Filter.Tendsto (fun m : ℕ ↦ lebesgueMeshNorm (unitBall d) φ (ballChebyshevLobattoGrid d m n))
      Filter.atTop (nhds ‖samplingOperator (unitBall d) ξ φ‖) :=
  tendsto_lebesgueMeshNorm_pow_of_bounds
    fun _ hm ↦ lebesgueConstant_bounds_ball_lobatto hd hm hn ξ hξ φ hφ
/-- Relative error estimate `0 ≤ (‖L_n‖ - ‖λ_n‖_{X_n^m}) / ‖L_n‖ ≤ c_m^d - 1` on
`ballChebyshevGrid d m n`. -/
theorem relError_lebesgue_ball {d M m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    0 ≤ (‖samplingOperator (unitBall d) ξ φ‖ -
          lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n)) /
        ‖samplingOperator (unitBall d) ξ φ‖ ∧
      (‖samplingOperator (unitBall d) ξ φ‖ -
          lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n)) /
        ‖samplingOperator (unitBall d) ξ φ‖ ≤ chebyshevConstant m ^ d - 1 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_ball hd hm hn ξ hξ φ hφ
  relError_le_of_bounds_ball (one_le_pow₀ (one_lt_chebyshevConstant hm).le)
    (norm_nonneg (samplingOperator (unitBall d) ξ φ)) hAL hLA
/-- Relative error estimate on `ballChebyshevLobattoGrid d m n`. -/
theorem relError_lebesgue_ball_lobatto {d M m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    0 ≤ (‖samplingOperator (unitBall d) ξ φ‖ -
          lebesgueMeshNorm (unitBall d) φ (ballChebyshevLobattoGrid d m n)) /
        ‖samplingOperator (unitBall d) ξ φ‖ ∧
      (‖samplingOperator (unitBall d) ξ φ‖ -
          lebesgueMeshNorm (unitBall d) φ (ballChebyshevLobattoGrid d m n)) /
        ‖samplingOperator (unitBall d) ξ φ‖ ≤ chebyshevConstant m ^ d - 1 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_ball_lobatto hd hm hn ξ hξ φ hφ
  relError_le_of_bounds_ball (one_le_pow₀ (one_lt_chebyshevConstant hm).le)
    (norm_nonneg (samplingOperator (unitBall d) ξ φ)) hAL hLA
/-- Finite geometric-sum relative error estimate on `ballChebyshevGrid d m n`. -/
theorem relError_lebesgue_ball_le_sum {d M m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    (‖samplingOperator (unitBall d) ξ φ‖ -
        lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n)) /
      ‖samplingOperator (unitBall d) ξ φ‖ ≤
      (∑ k ∈ Finset.range d, ((m : ℝ) / ((m : ℝ) - 1)) ^ k) * (chebyshevConstant m - 1) := by
  have hgeom : chebyshevConstant m ^ d - 1 ≤
      (∑ k ∈ Finset.range d, ((m : ℝ) / ((m : ℝ) - 1)) ^ k) * (chebyshevConstant m - 1) := by
    rw [← geom_sum_mul (chebyshevConstant m) d]
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (chebyshevConstant_pos hm).le (chebyshevConstant_le_div hm) k)
      (sub_nonneg.mpr (one_lt_chebyshevConstant hm).le)
  exact (relError_lebesgue_ball hd hm hn ξ hξ φ hφ).2.trans hgeom
/-- Second-order asymptotic equivalence `(c_m^d - 1) / (d π^2 / (8 m^2)) → 1` as `m → ∞`. -/
theorem asymptotic_chebyshevConstant_pow_sub_one {d : ℕ} (hd : 1 ≤ d) : Filter.Tendsto
      (fun m : ℕ ↦ (chebyshevConstant m ^ d - 1) / ((d : ℝ) * Real.pi ^ 2 / (8 * (m : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  have hsum : ∀ n : ℕ, Filter.Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range n, chebyshevConstant m ^ k)
      Filter.atTop (nhds (n : ℝ)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa [Finset.sum_range_succ] using ih.add (tendsto_chebyshevConstant_atTop.pow n)
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hgeom : Filter.Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.range d, chebyshevConstant m ^ k) / (d : ℝ))
      Filter.atTop (nhds 1) := by simpa [div_self hd_ne] using (hsum d).div_const (d : ℝ)
  refine (by simpa using hgeom.mul asymptotic_chebyshevConstant_sub_one : Filter.Tendsto
      (fun m : ℕ ↦ ((∑ k ∈ Finset.range d, chebyshevConstant m ^ k) / (d : ℝ)) *
        ((chebyshevConstant m - 1) / (Real.pi ^ 2 / (8 * (m : ℝ) ^ 2))))
      Filter.atTop (nhds 1)).congr fun m ↦ ?_
  rw [← geom_sum_mul (chebyshevConstant m) d]; ring
/-- Absolute error estimate on `ballChebyshevGrid d m n`. -/
theorem absError_lebesgue_ball {d M m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    0 ≤ ‖samplingOperator (unitBall d) ξ φ‖ -
          lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n) ∧
      ‖samplingOperator (unitBall d) ξ φ‖ -
          lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n) ≤
        (chebyshevConstant m ^ d - 1) * lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n) :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_ball hd hm hn ξ hξ φ hφ
  ⟨sub_nonneg.mpr hAL, by linarith⟩
/-- Midpoint approximation `(1 + c_m^d) / 2 * ‖λ_n‖_{X_n^m}` on `ballChebyshevGrid d m n`. -/
noncomputable def midpointApprox_ball {d M : ℕ} (m n : ℕ) (φ : Fin M → C(unitBall d, ℝ)) : ℝ :=
  (1 + chebyshevConstant m ^ d) / 2 * lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n)
/-- Definitional equation for `midpointApprox_ball`. -/
theorem midpointApprox_ball_def {d M : ℕ} (m n : ℕ) (φ : Fin M → C(unitBall d, ℝ)) :
    midpointApprox_ball m n φ = (1 + chebyshevConstant m ^ d) / 2 *
      lebesgueMeshNorm (unitBall d) φ (ballChebyshevGrid d m n) := rfl
/-- Midpoint relative error bound on `ballChebyshevGrid d m n`. -/
theorem midpointRelError_lebesgue_ball {d M m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ξ : Fin M → unitBall d) (hξ : Function.Injective ξ) (φ : Fin M → C(unitBall d, ℝ))
    (hφ : ∀ i, φ i ∈ polyRestrictionSubmodule (unitBall d) n) :
    |‖samplingOperator (unitBall d) ξ φ‖ - midpointApprox_ball m n φ| /
      ‖samplingOperator (unitBall d) ξ φ‖ ≤ (chebyshevConstant m ^ d - 1) / 2 :=
  have ⟨hAL, hLA⟩ := lebesgueConstant_bounds_ball hd hm hn ξ hξ φ hφ
  lebesgue_midpoint_relError_true_le (one_le_pow₀ (one_lt_chebyshevConstant hm).le) hAL hLA

end LebesgueBoundsAndErrors

/-! ### 5. Non-Vacuity Witnesses on the Unit Disk -/

section Witnesses
private lemma eval_mvPoly2_deg_le_one {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) : MvPolynomial.eval (fun r ↦ x r) p =
      p.coeff 0 + p.coeff (Finsupp.single 0 1) * x 0 + p.coeff (Finsupp.single 1 1) * x 1 := by
  classical
  have hsub : p.support ⊆ {0, Finsupp.single 0 1, Finsupp.single 1 1} := fun s hs ↦ by
    have hdeg : s 0 + s 1 ≤ 1 := by
      have hle := (le_totalDegree hs).trans hp
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> [left; (right; left); (right; right)] <;>
      ext i <;> fin_cases i <;> simp [h0, h1]
  have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 0
  have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 1
  have hne12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 0
  rw [p.as_sum, map_sum, Finset.sum_subset hsub (fun s _ hns ↦ by simp [notMem_support_iff.mp hns]),
    Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton]
  simp [eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]; ring
private lemma span_ball2_deg1_scaled {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Submodule.span ℝ (Set.range ![evalOnSet (unitBall 2) (1 : MvPolynomial (Fin 2) ℝ),
        evalOnSet (unitBall 2) (C a * X 0), evalOnSet (unitBall 2) (C b * X 1)]) =
      polyRestrictionSubmodule (unitBall 2) 1 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro _ ⟨k, rfl⟩; fin_cases k <;> refine mem_polyRestrictionSubmodule_iff.mpr ?_
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨C a * X 0, (totalDegree_mul _ _).trans (by simp), rfl⟩
    · exact ⟨C b * X 1, (totalDegree_mul _ _).trans (by simp), rfl⟩
  · obtain ⟨q, hq_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hf
    have hq_eq : evalOnSet (unitBall 2) q = q.coeff 0 • evalOnSet (unitBall 2) 1 +
        (q.coeff (Finsupp.single 0 1) / a) • evalOnSet (unitBall 2) (C a * X 0) +
        (q.coeff (Finsupp.single 1 1) / b) • evalOnSet (unitBall 2) (C b * X 1) := by
      ext x; simp only [evalOnSet_apply, ContinuousMap.coe_add, ContinuousMap.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_one, ContinuousMap.one_apply,
        eval_mul, eval_C, eval_X]
      rw [eval_mvPoly2_deg_le_one hq_deg x.1]; field_simp [ha, hb]
    rw [hq_eq]; refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
/-- Non-degenerate 2D degree-1 Lagrange interpolation witness on `unitBall 2` (the unit disk). -/
theorem exists_lagrange_ball_witness :
    ∃ (ξ : Fin 3 → unitBall 2) (p : Fin 3 → MvPolynomial (Fin 2) ℝ),
      IsPolyNormingSet 2 1 (unitBall 2) (ballChebyshevGrid 2 2 1) (chebyshevConstant 2 ^ 2) ∧
      (ballChebyshevGrid 2 2 1).card = 8 ∧
      Submodule.span ℝ (Set.range fun k ↦ evalOnSet (unitBall 2) (p k)) =
        polyRestrictionSubmodule (unitBall 2) 1 ∧
      IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det ∧
      lebesgueMeshNorm (unitBall 2) (lagrangeCardinal (unitBall 2) ξ p) (ballChebyshevGrid 2 2 1) ≤
        ‖samplingOperator (unitBall 2) ξ (lagrangeCardinal (unitBall 2) ξ p)‖ ∧
      ‖samplingOperator (unitBall 2) ξ (lagrangeCardinal (unitBall 2) ξ p)‖ ≤
        chebyshevConstant 2 ^ 2 *
          lebesgueMeshNorm (unitBall 2) (lagrangeCardinal (unitBall 2) ξ p)
            (ballChebyshevGrid 2 2 1) := by
  let K := unitBall 2
  let ξ : Fin 3 → K := ![⟨vec2 0 0, by rw [mem_unitBall_iff, Fin.sum_univ_two]; norm_num⟩,
      ⟨vec2 1 0, by rw [mem_unitBall_iff, Fin.sum_univ_two]; norm_num⟩,
      ⟨vec2 0 1, by rw [mem_unitBall_iff, Fin.sum_univ_two]; norm_num⟩]
  let p : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, X 0, X 1]
  have hp_span : Submodule.span ℝ (Set.range fun k ↦ evalOnSet K (p k)) =
      polyRestrictionSubmodule K 1 := by
    have hr : (fun k : Fin 3 ↦ evalOnSet K (p k)) = ![evalOnSet K (1 : MvPolynomial (Fin 2) ℝ),
          evalOnSet K (C 1 * X 0), evalOnSet K (C 1 * X 1)] := by
      ext k x; fin_cases k <;> simp [p]
    rw [hr]; exact span_ball2_deg1_scaled one_ne_zero one_ne_zero
  have hunit : IsUnit (vandermondeMatrix (fun i ↦ (ξ i).1) p).det := by
    rw [Matrix.det_fin_three]; simp [vandermondeMatrix_apply, ξ, p]
  have hbounds := lebesgueConstant_bounds_lagrange_ball (by omega : 2 ≤ 2) (by omega : 2 ≤ 2)
    (by omega : 1 ≤ 1) ξ p hp_span hunit
  exact ⟨ξ, p,
    (admissiblePolyMesh_ballChebyshevGrid (by omega : 2 ≤ 2) (by omega : 2 ≤ 2)).isPolyNormingSet
      (by omega : 1 ≤ 1),
    by rw [card_ballChebyshevGrid (by omega : 2 ≤ 2) 2 1]; norm_num,
    hp_span, hunit, hbounds.1, hbounds.2⟩
/-- Non-degenerate 2D degree-1 discrete weighted least-squares witness on `unitBall 2`. -/
theorem exists_weightedLeastSquares_ball_witness :
    ∃ (ξ : Fin 4 → unitBall 2) (w : Fin 4 → ℝ) (π : Fin 3 → C(unitBall 2, ℝ)), (∀ j, 0 < w j) ∧
      Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule (unitBall 2) 1 ∧
      (∀ k l : Fin 3, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0) ∧
      lebesgueMeshNorm (unitBall 2) (weightedLeastSquaresWeights (unitBall 2) ξ w π)
          (ballChebyshevGrid 2 2 1) ≤ ‖weightedLeastSquaresCLM (unitBall 2) ξ w π‖ ∧
      ‖weightedLeastSquaresCLM (unitBall 2) ξ w π‖ ≤ chebyshevConstant 2 ^ 2 *
        lebesgueMeshNorm (unitBall 2) (weightedLeastSquaresWeights (unitBall 2) ξ w π)
          (ballChebyshevGrid 2 2 1) := by
  let K := unitBall 2
  let ξ : Fin 4 → K := ![⟨vec2 1 0, by rw [mem_unitBall_iff, Fin.sum_univ_two]; norm_num⟩,
      ⟨vec2 (-1) 0, by rw [mem_unitBall_iff, Fin.sum_univ_two]; norm_num⟩,
      ⟨vec2 0 1, by rw [mem_unitBall_iff, Fin.sum_univ_two]; norm_num⟩,
      ⟨vec2 0 (-1), by rw [mem_unitBall_iff, Fin.sum_univ_two]; norm_num⟩]
  let w : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let π : Fin 3 → C(K, ℝ) :=
    ![evalOnSet K 1, evalOnSet K (C (Real.sqrt 2) * X 0), evalOnSet K (C (Real.sqrt 2) * X 1)]
  have hw_pos : ∀ j : Fin 4, 0 < w j := fun _ ↦ by norm_num [w]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hπ_span : Submodule.span ℝ (Set.range π) = polyRestrictionSubmodule K 1 :=
    span_ball2_deg1_scaled hsq2 hsq2
  have hπ_orth : ∀ k l : Fin 3, discreteWeightedInner ξ w (π k) (π l) = if k = l then 1 else 0 := by
    intro k l; have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases k <;> fin_cases l <;>
      simp [discreteWeightedInner_apply, Fin.sum_univ_four, π, ξ, w, vec2_apply] <;> linarith [hsq]
  have hbounds := weightedLeastSquares_bounds_ball (by omega : 2 ≤ 2) (by omega : 2 ≤ 2)
    (by omega : 1 ≤ 1) ξ w hw_pos π hπ_span hπ_orth
  exact ⟨ξ, w, π, hw_pos, hπ_span, hπ_orth, hbounds.2.1, hbounds.2.2⟩

end Witnesses

end Papers.arxiv_2311_18656

end
