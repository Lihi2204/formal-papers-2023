module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Guthrie, "A Differentiable Signed
   Distance Representation for Continuous Collision Avoidance in Optimization-Based Motion
   Planning", arXiv:2302.09704 (v1), https://arxiv.org/abs/2302.09704, DOI:
   https://doi.org/10.1109/CDC51059.2022.9992439. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09704.ContinuousCollisionAvoidance
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-!
# Section V Autonomous Car Model and Collision Avoidance Witnesses

Formalizes the Section V autonomous car kinematic bicycle model, its 4th-order Runge–Kutta
discrete-time transition model, and concrete discrete and continuous collision avoidance witnesses
of James Guthrie, "A Differentiable Signed Distance Representation for Continuous Collision
Avoidance in Optimization-Based Motion Planning" (`arXiv:2302.09704v1`, Section V):

- Section V 2D kinematic bicycle model (`carWheelbase`, `carDynamics`, `planarRotMatrix`,
  `carPosition`, `rectVertices`, `carVertices`, `carBody`), squared-norm control objective
  (`carControlObjective`), and obstacles (`wideObstacle`, `thinWall`).
- Classical 4-stage explicit 4th-order Runge–Kutta Butcher tableau (`rk4Tableau`), its
  node-consistency, explicitness, and order-3 properties, and the discrete car dynamics
  `carRK4Step` with straight-line and $N = 13$, $\Delta T = 10 / 13$ horizon exactness
  (`carRK4Step_straight`, `carRK4Step_iterate_straight`, `carRK4Step_sectionV_exact_horizon`).
- Analytic witnesses: discrete avoidance (`car_discrete_collision_avoidance_witness`),
  straight-line continuous avoidance with $r = 0$ (`car_continuous_collision_avoidance_witness`),
  curved turning continuous avoidance with $r > 0$
  (`car_turning_continuous_collision_avoidance_witness`), thin-wall tunneling across 14
  discrete steps (`car_thinWall_discrete_vs_continuous_tunneling`), and discrete-vs-continuous
  trajectory optimization feasibility separation (`car_thinWall_discrete_trajOpt_feasible`).
-/

public section

namespace Papers.arxiv_2302_09704

open Set Metric
open scoped Matrix Pointwise RealInnerProductSpace

/-! ### Section V autonomous car model and concrete collision-avoidance witnesses -/

section AutonomousCarExamples

private def ofLpCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
  ⟨{ toFun := fun x ↦ x.ofLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    LinearMap.continuous_of_finiteDimensional _⟩

private def toLpCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ⟨{ toFun := fun x ↦ WithLp.toLp 2 x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    LinearMap.continuous_of_finiteDimensional _⟩

private def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (ofLpCLM n)

private lemma inner_euclidean_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ i : Fin n, u.ofLp i * v.ofLp i := by simp [PiLp.inner_apply, mul_comm]

/-- Wheelbase parameter $L = 2.7\,\mathrm{m}$ for the Section V autonomous car. -/
def carWheelbase : ℝ := 2.7

/-- Continuous-time kinematic bicycle dynamics $\dot{x} = f(x, u)$ (Section V, Eqs. 33–37). -/
noncomputable def carDynamics (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![x.ofLp 3 * Real.cos (x.ofLp 2), x.ofLp 3 * Real.sin (x.ofLp 2),
    x.ofLp 3 * Real.tan (x.ofLp 4) / carWheelbase, u.ofLp 0, u.ofLp 1]

/-- Planar rotation matrix $R(\psi) \in SO(2)$ (Section V, Eq. 39). -/
noncomputable def planarRotMatrix (ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ]

private lemma planarRotMatrix_zero : planarRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRotMatrix]

/-- Each entry of `planarRotMatrix` is $\mathcal{C}^2$ in the heading angle $\psi$. -/
theorem contDiff_planarRotMatrix (i j : Fin 2) :
    ContDiff ℝ 2 (fun ψ ↦ planarRotMatrix ψ i j) := by
  fin_cases i <;> fin_cases j <;> simp only [planarRotMatrix, Matrix.of_apply]
  · exact Real.contDiff_cos.of_le le_top
  · exact Real.contDiff_sin.neg.of_le le_top
  · exact Real.contDiff_sin.of_le le_top
  · exact Real.contDiff_cos.of_le le_top

/-- `planarRotMatrix ψ` belongs to `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem planarRotMatrix_mem_specialOrthogonalGroup (ψ : ℝ) :
    planarRotMatrix ψ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Matrix.one_apply_ne, star_trivial] <;>
      dsimp [planarRotMatrix] <;>
      first | linear_combination Real.cos_sq_add_sin_sq ψ | ring
  · simp only [planarRotMatrix, Matrix.det_fin_two_of]; linear_combination Real.cos_sq_add_sin_sq ψ

/-- `planarRotMatrix ψ` preserves the Euclidean norm of vectors in `ℝ²`. -/
theorem norm_toEuclideanLin_planarRotMatrix (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin (planarRotMatrix ψ) v‖ = ‖v‖ := by
  have horth : (planarRotMatrix ψ)ᵀ * planarRotMatrix ψ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Matrix.one_apply_ne] <;>
      dsimp [planarRotMatrix] <;>
      first | linear_combination Real.cos_sq_add_sin_sq ψ | ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, ← mul_toEuclideanLin_apply, horth,
    one_toEuclideanLin_apply]

/-- Planar position projection $p(x) = [p_x, p_y]^T \in \mathbb{R}^2$. -/
noncomputable def carPosition (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1]

/-- `carPosition` is $\mathcal{C}^2$ on the 5-dimensional car state space. -/
theorem contDiff_carPosition : ContDiff ℝ 2 carPosition :=
  (toLpCLM 2).contDiff.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> [exact (coordCLM 0).contDiff; exact (coordCLM 1).contDiff])

/-- Axis-aligned rectangle vertices $[a_1, a_2] \times [b_1, b_2] \subseteq \mathbb{R}^2$. -/
noncomputable def rectVertices (a₁ a₂ b₁ b₂ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![a₁, b₁]
  | 1 => WithLp.toLp 2 ![a₂, b₁]
  | 2 => WithLp.toLp 2 ![a₂, b₂]
  | 3 => WithLp.toLp 2 ![a₁, b₂]

private lemma exists_affine_Icc {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ (1 - u) * a + u * b = x := by
  rcases hx with ⟨hx1, hx2⟩
  refine ⟨if a = b then 0 else (x - a) / (b - a), ?_, ?_, ?_⟩
  · split_ifs with h <;> [exact le_rfl; exact div_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hab)]
  · split_ifs with h <;> [exact zero_le_one;
      exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hab h))).mpr (sub_le_sub_right hx2 a)]
  · split_ifs with h <;> [subst h; have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)] <;>
      [linarith; (field_simp [hne]; ring)]

private lemma mem_convexHull_rectVertices_iff {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ convexHull ℝ (Set.range (rectVertices a₁ a₂ b₁ b₂)) ↔
      y.ofLp 0 ∈ Set.Icc a₁ a₂ ∧ y.ofLp 1 ∈ Set.Icc b₁ b₂ := by
  constructor
  · have hconv : Convex ℝ { z : EuclideanSpace ℝ (Fin 2) |
        z.ofLp 0 ∈ Set.Icc a₁ a₂ ∧ z.ofLp 1 ∈ Set.Icc b₁ b₂ } := by
      intro x hx z hz u v hu0 hv0 huv
      exact ⟨convex_Icc a₁ a₂ hx.1 hz.1 hu0 hv0 huv, convex_Icc b₁ b₂ hx.2 hz.2 hu0 hv0 huv⟩
    exact fun hy ↦ convexHull_min (t := { z : EuclideanSpace ℝ (Fin 2) |
        z.ofLp 0 ∈ Set.Icc a₁ a₂ ∧ z.ofLp 1 ∈ Set.Icc b₁ b₂ }) (by
      rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [rectVertices, ha, hb]) hconv hy
  · rintro ⟨hx, hz⟩
    obtain ⟨u, hu0, hu1, hux⟩ := exists_affine_Icc ha hx
    obtain ⟨v, hv0, hv1, hvz⟩ := exists_affine_Icc hb hz
    let w : Fin 4 → ℝ
      | 0 => (1 - u) * (1 - v)
      | 1 => u * (1 - v)
      | 2 => u * v
      | 3 => (1 - u) * v
    have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := fun k _ ↦ by
      fin_cases k <;> dsimp [w] <;> nlinarith [sub_nonneg.mpr hu1, sub_nonneg.mpr hv1]
    have hw_sum : ∑ k ∈ (Finset.univ : Finset (Fin 4)), w k = 1 := by
      rw [Fin.sum_univ_four]; dsimp [w]; ring
    have hcomb : (Finset.univ : Finset (Fin 4)).centerMass w (rectVertices a₁ a₂ b₁ b₂) = y := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, PiLp.ext_iff, Fin.forall_fin_two]
      simp only [Fin.sum_univ_four, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, w, rectVertices, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linear_combination (1 - v) * hux + v * hux,
             by linear_combination (1 - u) * hvz + u * hvz⟩
    rw [← hcomb]
    exact Finset.univ.centerMass_mem_convexHull hw_nn (by rw [hw_sum]; exact zero_lt_one)
      fun k _ ↦ ⟨k, rfl⟩

private lemma mem_interior_convexHull_rectVertices {a₁ a₂ b₁ b₂ x y r : ℝ}
    (hr : 0 < r) (hx1 : a₁ + r ≤ x) (hx2 : x + r ≤ a₂) (hy1 : b₁ + r ≤ y) (hy2 : y + r ≤ b₂) :
    WithLp.toLp 2 ![x, y] ∈ interior (convexHull ℝ (Set.range (rectVertices a₁ a₂ b₁ b₂))) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hz
  rw [mem_convexHull_rectVertices_iff (by linarith) (by linarith)]
  simp only [Set.mem_Icc]
  have h0 := abs_le.mp (by simpa [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (z - WithLp.toLp 2 ![x, y]) 0).trans hz.le)
  have h1 := abs_le.mp (by simpa [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (z - WithLp.toLp 2 ![x, y]) 1).trans hz.le)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Four corner vertices $(\pm 2.5, \pm 1)$ of the Section V vehicle body $\mathcal{A}$. -/
noncomputable def carVertices : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  rectVertices (-2.5) 2.5 (-1) 1

/-- Vehicle body polytope
$\mathcal{A} = \mathrm{co}(\{(\pm 2.5, \pm 1)\}) \subseteq \mathbb{R}^2$. -/
noncomputable def carBody : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range carVertices)

/-- `carBody` is nonempty, compact, and convex. -/
theorem carBody_props : carBody.Nonempty ∧ IsCompact carBody ∧ Convex ℝ carBody :=
  ⟨(Set.range_nonempty carVertices).convexHull,
    (Set.finite_range carVertices).isCompact_convexHull (𝕜 := ℝ), convex_convexHull ℝ _⟩

/-- `carBody` has nonempty interior (`0 ∈ interior carBody`). -/
theorem nonempty_interior_carBody : (interior carBody).Nonempty :=
  ⟨0, by
    rw [show (0 : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![0, 0] from by ext i; fin_cases i <;> rfl, carBody, carVertices]
    exact mem_interior_convexHull_rectVertices zero_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma norm_le_three_of_mem_carBody {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ carBody) :
    ‖a‖ ≤ 3 := by
  rw [carBody, carVertices, mem_convexHull_rectVertices_iff (by norm_num) (by norm_num)] at ha
  rcases ha with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
  have hsq : ‖a‖ ^ 2 ≤ 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclidean_eq_sum, Fin.sum_univ_two]; nlinarith
  nlinarith [norm_nonneg a]

/-- Wide rectangular obstacle vertices $[40, 60] \times [0, 40]$ (Section V-B.2, Fig. 2). -/
noncomputable def wideObstacleVertices : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  rectVertices 40 60 0 40

/-- Wide rectangular obstacle $\mathcal{O}_{\mathrm{wide}} = [40, 60] \times [0, 40]$. -/
noncomputable def wideObstacle : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range wideObstacleVertices)

/-- Thin vertical wall vertices $[49.9, 50.1] \times [0, 40]$ (Section V-B.1, Fig. 2). -/
noncomputable def thinWallVertices : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  rectVertices 49.9 50.1 0 40

/-- Thin vertical wall obstacle $\mathcal{O}_{\mathrm{wall}} = [49.9, 50.1] \times [0, 40]$. -/
noncomputable def thinWall : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range thinWallVertices)

private lemma inner_neg_e0_carVertices (i : Fin 4) :
    (-2.5 : ℝ) ≤ inner ℝ (WithLp.toLp 2 ![-1, 0]) (carVertices i) := by
  fin_cases i <;>
    simp [carVertices, rectVertices, inner_euclidean_eq_sum, Fin.sum_univ_two] <;> norm_num

private lemma inner_neg_e0_wideObstacleVertices (j : Fin 4) :
    inner ℝ (WithLp.toLp 2 ![-1, 0]) (wideObstacleVertices j) ≤ -40 := by
  fin_cases j <;>
    simp [wideObstacleVertices, rectVertices, inner_euclidean_eq_sum, Fin.sum_univ_two] <;> norm_num

private lemma hasDerivWithinAt_toLp5 {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} {d₀ d₁ d₂ d₃ d₄ : ℝ}
    {s : Set ℝ} {t : ℝ} (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) (h₄ : HasDerivAt f₄ d₄ t) :
    HasDerivWithinAt (fun u ↦ WithLp.toLp 2 ![f₀ u, f₁ u, f₂ u, f₃ u, f₄ u])
      (WithLp.toLp 2 ![d₀, d₁, d₂, d₃, d₄]) s t := by
  let e : Fin 5 → EuclideanSpace ℝ (Fin 5) := fun i ↦ EuclideanSpace.single i 1
  have hfun : (fun u ↦ WithLp.toLp 2 ![f₀ u, f₁ u, f₂ u, f₃ u, f₄ u]) =
      fun u ↦ f₀ u • e 0 + f₁ u • e 1 + f₂ u • e 2 + f₃ u • e 3 + f₄ u • e 4 := by
    ext u i; fin_cases i <;> simp [e]
  have hval : WithLp.toLp 2 ![d₀, d₁, d₂, d₃, d₄] =
      d₀ • e 0 + d₁ • e 1 + d₂ • e 2 + d₃ • e 3 + d₄ • e 4 := by
    ext i; fin_cases i <;> simp [e]
  rw [hfun, hval]
  exact ((((h₀.smul_const (e 0)).add (h₁.smul_const (e 1))).add
    (h₂.smul_const (e 2))).add (h₃.smul_const (e 3))).add (h₄.smul_const (e 4))
    |>.hasDerivWithinAt

private lemma straightTrajectory_isTrajectory (t₀ tf : ℝ) :
    IsTrajectory carDynamics (WithLp.toLp 2 ![10 * t₀, 25, 0, 10, 0]) 0 t₀ tf
      (fun t ↦ WithLp.toLp 2 ![10 * t, 25, 0, 10, 0]) := by
  refine ⟨rfl, fun t _ ↦ ?_⟩
  rw [show carDynamics (WithLp.toLp 2 ![10 * t, 25, 0, 10, 0]) 0 = WithLp.toLp 2 ![10, 0, 0, 0, 0]
    from by ext i; fin_cases i <;> simp [carDynamics]]
  exact hasDerivWithinAt_toLp5 (by simpa using (hasDerivAt_id t).const_mul 10)
    (hasDerivAt_const t _) (hasDerivAt_const t _) (hasDerivAt_const t _) (hasDerivAt_const t _)

private lemma wideObstacle_swept_cert_le
    (R : EuclideanSpace ℝ (Fin 5) → Matrix (Fin 2) (Fin 2) ℝ)
    (p : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 2))
    (φ : ℝ → EuclideanSpace ℝ (Fin 5)) (t₀ t₁ r α γ : ℝ) (ht : t₀ ≤ t₁)
    (hVeh : VehSweptOuterApprox R p carBody φ t₀ t₁ r)
    (h0 : ∀ i, α ≤ inner ℝ (WithLp.toLp 2 ![-1, 0])
      (Matrix.toEuclideanLin (R (φ t₀)) (carVertices i)))
    (h1 : ∀ i, α ≤ inner ℝ (WithLp.toLp 2 ![-1, 0])
      (Matrix.toEuclideanLin (R (φ t₁)) (carVertices i)) +
      inner ℝ (WithLp.toLp 2 ![-1, 0]) (p (φ t₁) - p (φ t₀)))
    (hsep : γ ≤ α + 40 + inner ℝ (WithLp.toLp 2 ![-1, 0]) (p (φ t₀)) - r) :
    γ ≤ signedDist (vehSweptVolume R p carBody φ t₀ t₁)
      (obsSweptVolume (fun _ ↦ 1) (fun _ ↦ 0) wideObstacle t₀ t₁) := by
  have hObs : ObsSweptOuterApprox (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0)
      wideObstacle t₀ t₁ 0 := ⟨le_rfl, fun y hy ↦ by
    obtain ⟨_, _, hyPose⟩ := mem_iUnion₂.mp hy
    obtain ⟨y', hy', rfl⟩ := mem_poseSet_iff.mp hyPose
    have hy'' : Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) y' + 0 ∈
        poseSet (1 : Matrix (Fin 2) (Fin 2) ℝ) wideObstacle 0 :=
      mem_poseSet_iff.mpr ⟨y', hy', rfl⟩
    simpa [Metric.closedBall_zero] using subset_convexHull ℝ
      (poseSet (1 : Matrix (Fin 2) (Fin 2) ℝ) wideObstacle 0 ∪ poseSet 1 wideObstacle 0)
      (Or.inl hy'')⟩
  have hrA : carBody = convexHull ℝ (⋃ i : Fin 4, ({carVertices i} :
      Set (EuclideanSpace ℝ (Fin 2)))) := by rw [carBody]; congr 1; ext z; simp [eq_comm]
  have hrB : wideObstacle = convexHull ℝ (⋃ j : Fin 4, ({wideObstacleVertices j} :
      Set (EuclideanSpace ℝ (Fin 2)))) := by rw [wideObstacle]; congr 1; ext z; simp [eq_comm]
  rw [hrA] at hVeh ⊢; rw [hrB] at hObs ⊢
  refine le_signedDist_sweptVolume_of_exists_cert
    (fun _ ↦ isCompact_singleton) (fun _ ↦ singleton_nonempty _)
    (fun _ ↦ isCompact_singleton) (fun _ ↦ singleton_nonempty _) ht hVeh hObs
    ⟨WithLp.toLp 2 ![-1, 0], α, -40, by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two],
      fun i ↦ by rw [costFun_singleton, ← inner_toEuclideanLin_left]; exact h0 i,
      fun i ↦ by rw [costFun_singleton, ← inner_toEuclideanLin_left]; exact h1 i,
      fun j ↦ by
        rw [supportFun_singleton, ← inner_toEuclideanLin_left, one_toEuclideanLin_apply]
        exact inner_neg_e0_wideObstacleVertices j,
      fun j ↦ by
        rw [supportFun_singleton, ← inner_toEuclideanLin_left, one_toEuclideanLin_apply]
        simpa using inner_neg_e0_wideObstacleVertices j,
      by simpa using hsep⟩

/-- Concrete discrete collision avoidance witness on the Section V car and wide obstacle:
at initial state $x_0 = (0, 25, 0, 10, 0)$, $\mathrm{sd}(\mathcal{V}(x_0),
\mathcal{O}_{\mathrm{wide}}) \ge 37.5$. -/
theorem car_discrete_collision_avoidance_witness :
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 25, 0, 10, 0]
    (75 / 2 : ℝ) ≤ signedDist (poseSet (planarRotMatrix (x₀.ofLp 2)) carBody (carPosition x₀))
      (poseSet (1 : Matrix (Fin 2) (Fin 2) ℝ) wideObstacle 0) := by
  intro x₀
  have hint : WithLp.toLp 2 ![50, 20] ∈ interior (poseSet (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (convexHull ℝ (Set.range wideObstacleVertices)) 0) :=
    interior_mono (fun y hy ↦ mem_poseSet_iff.mpr ⟨y, hy, by simp⟩)
      (mem_interior_convexHull_rectVertices zero_lt_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [carBody, wideObstacle, le_signedDist_polytope_iff carVertices wideObstacleVertices
    (Or.inl ⟨_, hint⟩), show (x₀.ofLp 2 : ℝ) = 0 from rfl, planarRotMatrix_zero]
  refine ⟨WithLp.toLp 2 ![-1, 0], -2.5, -40,
    by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two],
    fun i ↦ by rw [one_toEuclideanLin_apply]; exact inner_neg_e0_carVertices i,
    fun j ↦ by rw [one_toEuclideanLin_apply]; exact inner_neg_e0_wideObstacleVertices j,
    by simp [carPosition, inner_euclidean_eq_sum, x₀]; norm_num⟩

/-- Concrete straight-line continuous collision avoidance witness on the Section V car over
$t \in [0, 10/13]$ with $r = 0$: $\mathrm{sd}(\mathrm{sv}_{\mathcal{V}, f},
\mathrm{sv}_{\mathcal{O}_{\mathrm{wide}}}) \ge 29$. -/
theorem car_continuous_collision_avoidance_witness :
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 25, 0, 10, 0]
    let u₀ : EuclideanSpace ℝ (Fin 2) := 0
    let φ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ WithLp.toLp 2 ![10 * t, 25, 0, 10, 0]
    IsTrajectory carDynamics x₀ u₀ 0 (10 / 13) φ ∧
    (29 : ℝ) ≤ signedDist
      (vehSweptVolume (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody φ 0 (10 / 13))
      (obsSweptVolume (fun _ ↦ 1) (fun _ ↦ 0) wideObstacle 0 (10 / 13)) := by
  intro x₀ u₀ φ
  have ht : (0 : ℝ) ≤ 10 / 13 := by norm_num
  have htraj : IsTrajectory carDynamics x₀ u₀ 0 (10 / 13) φ := by
    simpa [x₀, u₀, φ] using straightTrajectory_isTrajectory 0 (10 / 13)
  refine ⟨htraj, ?_⟩
  have hVeh_eq := vehSweptVolume_eq_convexHull_of_linear_translation ht htraj
    (convex_convexHull ℝ (Set.range carVertices))
    (R := fun x ↦ planarRotMatrix (x.ofLp 2)) (p := carPosition)
    (fun t _ ↦ rfl) (ξ := fun t ↦ (13 / 10) * t)
    ((continuous_const.mul continuous_id).continuousOn (s := Set.Icc 0 (10 / 13)))
    (by norm_num) (by norm_num)
    (fun t hmem ↦ ⟨mul_nonneg (by norm_num) hmem.1, by nlinarith [hmem.2]⟩)
    (fun t _ ↦ by ext i; fin_cases i <;> simp [carPosition, φ, x₀] <;> ring)
  rw [← carBody] at hVeh_eq
  have hVeh : VehSweptOuterApprox (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody φ
      0 (10 / 13) 0 := ⟨le_rfl, by rw [hVeh_eq, Metric.closedBall_zero]; simp [x₀, φ]⟩
  refine wideObstacle_swept_cert_le (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition φ
    0 (10 / 13) 0 (-10.5) 29 ht hVeh
    (fun i ↦ by
      have h0 : (φ 0).ofLp 2 = 0 := rfl
      rw [h0, planarRotMatrix_zero, one_toEuclideanLin_apply]
      exact (inner_neg_e0_carVertices i).trans' (by norm_num))
    (fun i ↦ by
      have h1_rot : (φ (10 / 13)).ofLp 2 = 0 := rfl
      rw [h1_rot, planarRotMatrix_zero, one_toEuclideanLin_apply]
      have h1 := inner_neg_e0_carVertices i
      rw [show inner ℝ (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))
        (carPosition (φ (10 / 13)) - carPosition (φ 0)) = -(100 / 13)
        from by simp [carPosition, φ, inner_euclidean_eq_sum, Fin.sum_univ_two]; norm_num]
      linarith)
    (by simp [carPosition, inner_euclidean_eq_sum, φ]; norm_num)

private lemma one_sub_cos_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 1 - Real.cos t ≤ t := by
  have hd : ∀ u, HasDerivAt (fun x : ℝ ↦ x + Real.cos x) (1 + -Real.sin u) u :=
    fun u ↦ (hasDerivAt_id u).add (Real.hasDerivAt_cos u)
  have hmono : Monotone (fun x : ℝ ↦ x + Real.cos x) :=
    monotone_of_deriv_nonneg (fun u ↦ (hd u).differentiableAt) fun u ↦ by
      rw [(hd u).deriv]; linarith [Real.sin_le_one u]
  simpa using hmono ht

private lemma turning_car_outerApprox (δ₀ : ℝ) :
    let φ : ℝ → EuclideanSpace ℝ (Fin 5) :=
      fun t ↦ WithLp.toLp 2 ![10 * Real.sin t, 25 + 10 * (1 - Real.cos t), t, 10, δ₀]
    VehSweptOuterApprox (fun x ↦ planarRotMatrix (x.ofLp 2))
      carPosition carBody φ 0 (1 / 4) 11 := by
  intro φ; refine ⟨by norm_num, fun y hyV ↦ ?_⟩
  obtain ⟨t, htIcc, hyPose⟩ := mem_iUnion₂.mp hyV
  obtain ⟨a, ha, hy⟩ := mem_poseSet_iff.mp hyPose
  let y₀ := Matrix.toEuclideanLin (planarRotMatrix ((φ 0).ofLp 2)) a + carPosition (φ 0)
  refine ⟨y₀, subset_convexHull ℝ _ (Or.inl (mem_poseSet_iff.mpr ⟨a, ha, rfl⟩)),
    y - y₀, ?_, add_sub_cancel y₀ y⟩
  rw [mem_closedBall_zero_iff]
  have ha3 := norm_le_three_of_mem_carBody ha
  have hrot : ‖Matrix.toEuclideanLin (planarRotMatrix ((φ t).ofLp 2)) a -
      Matrix.toEuclideanLin (planarRotMatrix ((φ 0).ofLp 2)) a‖ ≤ 6 := (norm_sub_le _ _).trans (by
    rw [norm_toEuclideanLin_planarRotMatrix, norm_toEuclideanLin_planarRotMatrix]; linarith)
  have hpos : ‖carPosition (φ t) - carPosition (φ 0)‖ ≤ 5 := by
    have hsin1 : |Real.sin t| ≤ 1 / 4 :=
      (Real.abs_sin_le_abs (x := t)).trans (by rw [abs_of_nonneg htIcc.1]; exact htIcc.2)
    have hsin : (Real.sin t) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [← sq_abs (Real.sin t)]; nlinarith [abs_nonneg (Real.sin t)]
    have hcos : (1 - Real.cos t) ^ 2 ≤ (1 / 4) ^ 2 := by
      nlinarith [sub_nonneg.mpr (Real.cos_le_one t),
        (one_sub_cos_le_of_nonneg htIcc.1).trans htIcc.2]
    have hsq : ‖carPosition (φ t) - carPosition (φ 0)‖ ^ 2 ≤ 5 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_euclidean_eq_sum, Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, carPosition, φ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.sin_zero, mul_zero, sub_zero, Real.cos_zero, sub_self, add_zero]
      nlinarith
    nlinarith [norm_nonneg (carPosition (φ t) - carPosition (φ 0))]
  rw [show y - y₀ = (Matrix.toEuclideanLin (planarRotMatrix ((φ t).ofLp 2)) a -
      Matrix.toEuclideanLin (planarRotMatrix ((φ 0).ofLp 2)) a) +
      (carPosition (φ t) - carPosition (φ 0)) from by rw [← hy]; dsimp only [y₀]; abel]
  exact (norm_add_le _ _).trans (by linarith)

/-- Curved turning continuous collision avoidance witness with nonzero steering angle
$\delta_0 = \arctan(0.27)$, non-constant orientation $R(\varphi(t))$, and strictly positive outer
approximation radius $r = 11 > 0$, certifying $\mathrm{sd}(\mathrm{sv}_{\mathcal{V}, f},
\mathrm{sv}_{\mathcal{O}_{\mathrm{wide}}}) \ge 20$. -/
theorem car_turning_continuous_collision_avoidance_witness :
    let δ₀ : ℝ := Real.arctan (27 / 100)
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 25, 0, 10, δ₀]
    let u₀ : EuclideanSpace ℝ (Fin 2) := 0
    let φ : ℝ → EuclideanSpace ℝ (Fin 5) :=
      fun t ↦ WithLp.toLp 2 ![10 * Real.sin t, 25 + 10 * (1 - Real.cos t), t, 10, δ₀]
    IsTrajectory carDynamics x₀ u₀ 0 (1 / 4) φ ∧
    VehSweptOuterApprox (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody φ 0 (1 / 4) 11 ∧
    (20 : ℝ) ≤ signedDist
      (vehSweptVolume (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody φ 0 (1 / 4))
      (obsSweptVolume (fun _ ↦ 1) (fun _ ↦ 0) wideObstacle 0 (1 / 4)) := by
  intro δ₀ x₀ u₀ φ
  have ht : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have htraj : IsTrajectory carDynamics x₀ u₀ 0 (1 / 4) φ := by
    refine ⟨by ext i; fin_cases i <;> simp [φ, x₀], fun t _ ↦ ?_⟩
    have htan : (10 : ℝ) * Real.tan δ₀ / carWheelbase = 1 := by
      dsimp only [δ₀]; rw [Real.tan_arctan, carWheelbase]; norm_num
    rw [show carDynamics (φ t) u₀ = WithLp.toLp 2 ![10 * Real.cos t, 10 * Real.sin t, 1, 0, 0]
      from by ext i; fin_cases i <;> simp [carDynamics, φ, u₀, htan]]
    have h1 : HasDerivAt (fun u : ℝ ↦ 25 + 10 * (1 - Real.cos u)) (10 * Real.sin t) t := by
      convert (hasDerivAt_const t (25 : ℝ)).add
        (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul 10) using 1
      ring
    exact hasDerivWithinAt_toLp5 (by simpa using (Real.hasDerivAt_sin t).const_mul 10)
      h1 (hasDerivAt_id t) (hasDerivAt_const t _) (hasDerivAt_const t _)
  have hVeh := turning_car_outerApprox δ₀
  refine ⟨htraj, hVeh, ?_⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hc : ‖c‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [c, Fin.sum_univ_two]
  refine wideObstacle_swept_cert_le (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition φ
    0 (1 / 4) 11 (-5.5) 20 ht hVeh
    (fun i ↦ by
      have h0 : (φ 0).ofLp 2 = 0 := rfl
      rw [h0, planarRotMatrix_zero, one_toEuclideanLin_apply]
      exact (inner_neg_e0_carVertices i).trans' (by norm_num))
    (fun i ↦ by
      have hrot : -3 ≤ inner ℝ c (Matrix.toEuclideanLin (planarRotMatrix ((φ (1 / 4)).ofLp 2))
          (carVertices i)) := (abs_le.mp ((abs_real_inner_le_norm _ _).trans (by
        rw [hc, one_mul, norm_toEuclideanLin_planarRotMatrix]
        exact norm_le_three_of_mem_carBody (subset_convexHull ℝ _ ⟨i, rfl⟩)))).1
      have hsin : Real.sin (1 / 4) ≤ 1 / 4 := (abs_le.mp
        ((Real.abs_sin_le_abs (x := 1 / 4)).trans (by rw [abs_of_pos (by norm_num)]))).2
      change -5.5 ≤ inner ℝ c (Matrix.toEuclideanLin (planarRotMatrix ((φ (1 / 4)).ofLp 2))
        (carVertices i)) + inner ℝ c (carPosition (φ (1 / 4)) - carPosition (φ 0))
      rw [show inner ℝ c (carPosition (φ (1 / 4)) - carPosition (φ 0)) = -10 * Real.sin (1 / 4)
        from by simp [c, carPosition, φ, inner_euclidean_eq_sum, Fin.sum_univ_two]]
      linarith)
    (by simp [carPosition, inner_euclidean_eq_sum, φ]; norm_num)

private lemma thinWall_discrete_lower_bound {s px : ℝ} (hs : s = -1 ∨ s = 1)
    (hgap : 0 < s * px - 2.5 - (if s = -1 then (-49.9 : ℝ) else 50.1)) :
    (0 : ℝ) < signedDist (poseSet (planarRotMatrix 0) carBody (WithLp.toLp 2 ![px, 25]))
      thinWall := by
  have hobs : thinWall = poseSet (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (convexHull ℝ (Set.range thinWallVertices)) 0 := by ext y; simp [thinWall]
  rw [hobs, carBody]
  refine lt_of_lt_of_le hgap (le_signedDist_poseSet_of_exists_unit
    (Set.range_nonempty carVertices).convexHull
    ((Set.finite_range carVertices).isCompact_convexHull (𝕜 := ℝ)).isBounded
    (Set.range_nonempty thinWallVertices).convexHull
    ((Set.finite_range thinWallVertices).isCompact_convexHull (𝕜 := ℝ)).isBounded
    ⟨WithLp.toLp 2 ![s, 0], by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rcases hs with rfl | rfl <;>
        simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num, ?_⟩)
  rw [costFun_convexHull (Set.range_nonempty _) (Set.finite_range carVertices).isBounded,
    supportFun_convexHull (Set.range_nonempty _) (Set.finite_range thinWallVertices).isBounded,
    planarRotMatrix_zero, Matrix.transpose_one, one_toEuclideanLin_apply]
  have hcost : (-2.5 : ℝ) ≤ costFun (Set.range carVertices) (WithLp.toLp 2 ![s, 0]) := by
    rw [le_costFun_iff (Set.range_nonempty _) (Set.finite_range carVertices).isBounded]
    rintro _ ⟨i, rfl⟩; rcases hs with rfl | rfl <;> fin_cases i <;>
      simp [carVertices, rectVertices, inner_euclidean_eq_sum, Fin.sum_univ_two] <;> norm_num
  have hsupp : supportFun (Set.range thinWallVertices) (WithLp.toLp 2 ![s, 0]) ≤
      (if s = -1 then (-49.9 : ℝ) else 50.1) := by
    rw [supportFun_le_iff (Set.range_nonempty _) (Set.finite_range thinWallVertices).isBounded]
    rintro _ ⟨j, rfl⟩; rcases hs with rfl | rfl <;> fin_cases j <;>
      simp [thinWallVertices, rectVertices, inner_euclidean_eq_sum, Fin.sum_univ_two] <;> norm_num
  simp only [inner_euclidean_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, zero_mul, add_zero]
  linarith

private lemma thinWall_swept_signedDist_neg {a b : ℝ} (ha : a ≤ 5) (hb5 : 5 ≤ b) (hb10 : b ≤ 10) :
    let φ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ WithLp.toLp 2 ![10 * t, 25, 0, 10, 0]
    signedDist
      (vehSweptVolume (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody φ a b)
      (obsSweptVolume (fun _ ↦ 1) (fun _ ↦ 0) thinWall a b) < 0 := by
  intro φ
  let V := vehSweptVolume (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody φ a b
  let O := obsSweptVolume (fun _ ↦ 1) (fun _ ↦ 0) thinWall a b
  have hO_eq : O = thinWall := by
    ext y
    dsimp only [O]
    rw [obsSweptVolume_def]
    simp only [mem_iUnion, exists_prop, mem_poseSet_iff,
      one_toEuclideanLin_apply, add_zero, exists_eq_right]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨5, ⟨ha, hb5⟩, hy⟩⟩
  have h0_car : (0 : EuclideanSpace ℝ (Fin 2)) ∈ carBody := by
    rw [carBody, carVertices, mem_convexHull_rectVertices_iff (by norm_num) (by norm_num)]
    norm_num
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![50, 25]
  have hzV : z ∈ V := mem_iUnion₂.mpr ⟨5, ⟨ha, hb5⟩, mem_poseSet_iff.mpr
    ⟨0, h0_car, by rw [PiLp.ext_iff, Fin.forall_fin_two]; simp [z, carPosition, φ]; norm_num⟩⟩
  have hzO_int : z ∈ interior O := by
    rw [hO_eq, thinWall, thinWallVertices]
    exact mem_interior_convexHull_rectVertices (by norm_num : (0 : ℝ) < 1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsep : ∃ v : EuclideanSpace ℝ (Fin 2), Disjoint (V + {v}) (interior O) := by
    refine ⟨WithLp.toLp 2 ![-200, 0], disjoint_left.mpr fun _ hx hyO ↦ ?_⟩
    rcases hx with ⟨w, hw, _, rfl, rfl⟩
    obtain ⟨t, ht, hyPose⟩ := mem_iUnion₂.mp hw
    obtain ⟨a₀, ha₀, rfl⟩ := mem_poseSet_iff.mp hyPose
    rw [hO_eq, thinWall, thinWallVertices] at hyO
    have hyO' := (mem_convexHull_rectVertices_iff (by norm_num) (by norm_num) _).mp
      (interior_subset hyO)
    rw [carBody, carVertices] at ha₀
    have ha' := (mem_convexHull_rectVertices_iff (by norm_num) (by norm_num) _).mp ha₀
    have hrot0 :
        (Matrix.toEuclideanLin (planarRotMatrix ((φ t).ofLp 2)) a₀).ofLp 0 = a₀.ofLp 0 := by
      rw [show (φ t).ofLp 2 = 0 from rfl, planarRotMatrix_zero, one_toEuclideanLin_apply]
    have hx_le : ((Matrix.toEuclideanLin (planarRotMatrix ((φ t).ofLp 2)) a₀ +
        carPosition (φ t)) + WithLp.toLp 2 ![-200, 0]).ofLp 0 ≤ -97.5 := by
      simp only [WithLp.ofLp_add, Pi.add_apply, hrot0, carPosition, φ, Matrix.cons_val_zero]
      linarith [ha'.1.2, ht.2, hb10]
    linarith [hyO'.1.1]
  have hpen := penetrationDepth_pos_of_inter_interior hsep ⟨z, hzV, hzO_int⟩
  rw [signedDist_def, setDist_eq_zero_of_inter_nonempty ⟨z, hzV, interior_subset hzO_int⟩,
    zero_sub]
  linarith

/-- **Section V-B.1 (Thin-wall tunneling witness)**: Along the straight-line trajectory
$\varphi(t) = (10t, 25, 0, 10, 0)$ over $t \in [0, 10]$ with $N = 13$ steps ($\Delta T = 10/13$),
every discrete vehicle pose $\mathcal{V}(\varphi(t_k))$ ($k = 0, \dots, 13$) has signed distance
$> 0$ from `thinWall`, whereas the continuous swept volume has signed distance $< 0$ (tunneling
through the wall at $t = 5 \in [t_6, t_7]$). -/
theorem car_thinWall_discrete_vs_continuous_tunneling :
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 25, 0, 10, 0]
    let u₀ : EuclideanSpace ℝ (Fin 2) := 0
    let φ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ WithLp.toLp 2 ![10 * t, 25, 0, 10, 0]
    IsTrajectory carDynamics x₀ u₀ 0 10 φ ∧
    (∀ k : Fin 14, (0 : ℝ) < signedDist
      (poseSet (planarRotMatrix ((φ ((k : ℝ) * (10 / 13))).ofLp 2))
        carBody (carPosition (φ ((k : ℝ) * (10 / 13))))) thinWall) ∧
    signedDist
      (vehSweptVolume (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody φ 0 10)
      (obsSweptVolume (fun _ ↦ 1) (fun _ ↦ 0) thinWall 0 10) < 0 := by
  intro x₀ u₀ φ
  refine ⟨by simpa [x₀, u₀, φ] using straightTrajectory_isTrajectory 0 10, fun k ↦ ?_,
    thinWall_swept_signedDist_neg (by norm_num) (by norm_num) le_rfl⟩
  have hpos : carPosition (φ ((k : ℝ) * (10 / 13))) =
      WithLp.toLp 2 ![10 * ((k : ℝ) * (10 / 13)), 25] := by
    ext i; fin_cases i <;> simp [carPosition, φ]
  rw [show (φ ((k : ℝ) * (10 / 13))).ofLp 2 = 0 from rfl, hpos]
  rcases le_or_gt (k : ℕ) 6 with hk6 | hk7
  · exact thinWall_discrete_lower_bound (Or.inl rfl)
      (by have : (k : ℝ) ≤ 6 := Nat.cast_le.mpr hk6; norm_num; linarith)
  · exact thinWall_discrete_lower_bound (Or.inr rfl)
      (by have : (7 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk7; norm_num; linarith)

end AutonomousCarExamples

/-! ### Section V 4th-order Runge–Kutta discrete-time car model -/

section AutonomousCarRK4

/-- Classical 4-stage explicit 4th-order Runge–Kutta Butcher tableau used in Section V
(`sections/examples.tex:27`) to discretize the kinematic bicycle dynamics. -/
@[expose] noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

/-- Definitional unfolding of `rk4Tableau`. -/
lemma rk4Tableau_def : rk4Tableau =
    ⟨Matrix.of fun i j ↦
      match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

/-- Entrywise matrix formula for `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_matrix_apply (i j : Fin 4) :
    rk4Tableau.matrix i j =
      match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0 := rfl

/-- Entrywise quadrature weight formula for `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_weights_apply (i : Fin 4) :
    rk4Tableau.weights i =
      match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6 := rfl

/-- Entrywise node formula for `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_nodes_apply (i : Fin 4) :
    rk4Tableau.nodes i =
      match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1 := rfl

/-- The classical 4-stage Runge–Kutta tableau `rk4Tableau` is node-consistent. -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := fun i ↦ by
  rw [Fin.sum_univ_four]; fin_cases i <;> norm_num

/-- The classical 4-stage Runge–Kutta tableau `rk4Tableau` is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The classical 4-stage Runge–Kutta tableau `rk4Tableau` satisfies the classical order-3
Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Fin.sum_univ_four] <;> norm_num

/-- For any real module `E` and autonomous vector field `f : E → E`, the explicit Butcher-tableau
step `rk4Tableau.explicitStep f h y₀` coincides with `rk4Step (fun _ ↦ f) h 0 y₀`. -/
theorem rk4Tableau_explicitStep_eq_rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y₀ : E) :
    rk4Tableau.explicitStep f h y₀ = rk4Step (fun _ ↦ f) h 0 y₀ := by
  have hY0 : rk4Tableau.explicitStages f h y₀ 0 = y₀ := rk4Tableau.explicitStages_zero f h y₀
  have hY1 : rk4Tableau.explicitStages f h y₀ 1 = y₀ + (h / 2) • f y₀ := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [hY0, smul_smul, div_eq_mul_inv]
  have hY2 : rk4Tableau.explicitStages f h y₀ 2 = y₀ + (h / 2) • f (y₀ + (h / 2) • f y₀) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [hY1, smul_smul, div_eq_mul_inv]
  have hY3 : rk4Tableau.explicitStages f h y₀ 3 =
      y₀ + h • f (y₀ + (h / 2) • f (y₀ + (h / 2) • f y₀)) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]; simp [hY2]
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_four, rk4Step_apply,
    rk4Increment_apply, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply]
  have hw : rk4Tableau.weights 0 = 1 / 6 ∧ rk4Tableau.weights 1 = 1 / 3 ∧
      rk4Tableau.weights 2 = 1 / 3 ∧ rk4Tableau.weights 3 = 1 / 6 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hY0, hY1, hY2, hY3]; module

/-- Discrete-time 4th-order Runge–Kutta step $x_{k+1} = f_{DT}(x_k, u_k)$ for the Section V
autonomous car model (`sections/examples.tex:27`). -/
@[expose] noncomputable def carRK4Step (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 5) :=
  rk4Tableau.explicitStep (fun y ↦ carDynamics y u) ΔT x

/-- Definitional unfolding of `carRK4Step`. -/
theorem carRK4Step_def (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 2)) :
    carRK4Step ΔT x u = rk4Tableau.explicitStep (fun y ↦ carDynamics y u) ΔT x := rfl

/-- Evaluation of `carRK4Step` via the canonical 4-stage `rk4Step` operator. -/
theorem carRK4Step_eq_rk4Step (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) :
    carRK4Step ΔT x u = rk4Step (fun _ y ↦ carDynamics y u) ΔT 0 x :=
  rk4Tableau_explicitStep_eq_rk4Step (fun y ↦ carDynamics y u) ΔT x

/-- At zero step size $\Delta T = 0$, `carRK4Step` fixes every state. -/
@[simp] theorem carRK4Step_zero (x : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 2)) :
    carRK4Step 0 x u = x := rk4Tableau.explicitStep_zero_step (fun y ↦ carDynamics y u) x

/-- The explicit RK4 stages for `carDynamics` solve the Butcher stage equation of `rk4Tableau`. -/
theorem carRK4_isStageSolution (ΔT : ℝ) (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 2)) :
    rk4Tableau.IsStageSolution (fun y ↦ carDynamics y u) ΔT x
      (rk4Tableau.explicitStages (fun y ↦ carDynamics y u) ΔT x) :=
  rk4Tableau.isStageSolution_explicitStages rk4Tableau_isExplicit _ ΔT x

private lemma carDynamics_straight (px py v : ℝ) :
    carDynamics (WithLp.toLp 2 ![px, py, 0, v, 0]) 0 = WithLp.toLp 2 ![v, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [carDynamics]

private lemma straight_add_smul (px py v s : ℝ) :
    (WithLp.toLp 2 ![px, py, 0, v, 0] : EuclideanSpace ℝ (Fin 5)) +
      s • WithLp.toLp 2 ![v, 0, 0, 0, 0] =
    WithLp.toLp 2 ![px + s * v, py, 0, v, 0] := by ext i; fin_cases i <;> simp

/-- **Straight-line exactness of `carRK4Step`**: on any straight-line state
$x = (p_x, p_y, 0, v, 0)$ with zero control input $u = 0$, one RK4 step equals the exact
constant-velocity update $x + \Delta T \cdot f(x, 0) = (p_x + \Delta T v, p_y, 0, v, 0)$. -/
theorem carRK4Step_straight (ΔT px py v : ℝ) :
    let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![px, py, 0, v, 0]
    carRK4Step ΔT x 0 = x + ΔT • carDynamics x 0 ∧
      carRK4Step ΔT x 0 = WithLp.toLp 2 ![px + ΔT * v, py, 0, v, 0] := by
  intro x
  let vel : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![v, 0, 0, 0, 0]
  have hshift : ∀ s : ℝ, carDynamics (x + s • vel) 0 = vel := fun s ↦ by
    dsimp only [x, vel]; rw [straight_add_smul]; exact carDynamics_straight (px + s * v) py v
  have h1 : rk4Stage1 (fun _ y ↦ carDynamics y 0) 0 x = vel := carDynamics_straight px py v
  have h2 : rk4Stage2 (fun _ y ↦ carDynamics y 0) ΔT 0 x = vel := by
    rw [rk4Stage2_apply, h1]; exact hshift (ΔT / 2)
  have h3 : rk4Stage3 (fun _ y ↦ carDynamics y 0) ΔT 0 x = vel := by
    rw [rk4Stage3_apply, h2]; exact hshift (ΔT / 2)
  have h4 : rk4Stage4 (fun _ y ↦ carDynamics y 0) ΔT 0 x = vel := by
    rw [rk4Stage4_apply, h3]; exact hshift ΔT
  have hstep : carRK4Step ΔT x 0 = x + ΔT • vel := by
    rw [carRK4Step_eq_rk4Step, rk4Step_apply, rk4Increment_apply, h1, h2, h3, h4]; module
  exact ⟨by rw [hstep, carDynamics_straight], hstep.trans (straight_add_smul px py v ΔT)⟩

/-- Multi-step straight-line exactness: iterating `carRK4Step ΔT · 0` for $k$ steps advances
$(p_x, p_y, 0, v, 0)$ to $(p_x + k \Delta T v, p_y, 0, v, 0)$. -/
theorem carRK4Step_iterate_straight (ΔT px py v : ℝ) (k : ℕ) :
    (fun x ↦ carRK4Step ΔT x 0)^[k] (WithLp.toLp 2 ![px, py, 0, v, 0]) =
      WithLp.toLp 2 ![px + (k : ℝ) * ΔT * v, py, 0, v, 0] := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, (carRK4Step_straight ΔT _ py v).2]
    ext i; fin_cases i <;> simp; ring

/-- **Section V horizon exactness (`sections/examples.tex:27`)**: over $N = 13$ steps of size
$\Delta T = 10 / 13$ with zero control input $u = 0$, the RK4 discrete model starting at
$x_S = (0, 25, 0, 10, 0)$ matches the exact straight-line trajectory
$\varphi(t) = (10 t, 25, 0, 10, 0)$ at every knot $k \in \{0, \dots, 13\}$ and arrives at
$x_F = (100, 25, 0, 10, 0)$. -/
theorem carRK4Step_sectionV_exact_horizon :
    let xS : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 25, 0, 10, 0]
    let xF : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![100, 25, 0, 10, 0]
    let φ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ WithLp.toLp 2 ![10 * t, 25, 0, 10, 0]
    (∀ k : Fin 14,
      (fun x ↦ carRK4Step (10 / 13) x 0)^[k.val] xS = φ ((k.val : ℝ) * (10 / 13))) ∧
      (fun x ↦ carRK4Step (10 / 13) x 0)^[13] xS = xF := by
  intro xS xF φ
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [carRK4Step_iterate_straight]; ext i; fin_cases i <;> simp [φ]; ring
  · rw [carRK4Step_iterate_straight]; ext i; fin_cases i <;> simp [xF]; norm_num

/-- Squared-norm control effort objective $l(X, U) = \|U\|_2^2 = \sum_{k=0}^{N-1} \|u_k\|_2^2$
for the Section V optimal control problem (`sections/examples.tex:27`). -/
@[expose] noncomputable def carControlObjective {N : ℕ}
    (_X : Fin (N + 1) → EuclideanSpace ℝ (Fin 5))
    (U : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin N, ‖U k‖ ^ 2

/-- Evaluation formula for `carControlObjective`. -/
@[simp, grind =] theorem carControlObjective_apply {N : ℕ}
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin 5))
    (U : Fin N → EuclideanSpace ℝ (Fin 2)) :
    carControlObjective X U = ∑ k : Fin N, ‖U k‖ ^ 2 := rfl

/-- The Section V control effort objective `carControlObjective` is nonnegative. -/
theorem carControlObjective_nonneg {N : ℕ}
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin 5))
    (U : Fin N → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ carControlObjective X U :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero control input achieves the global minimum `0` of `carControlObjective`. -/
theorem carControlObjective_zero {N : ℕ}
    (X : Fin (N + 1) → EuclideanSpace ℝ (Fin 5)) :
    carControlObjective X 0 = 0 := by
  simp [carControlObjective_apply]

/-- **Section V-B.1 discrete-vs-continuous trajectory-optimization separation**: Over the Section V
horizon $N = 13$, $\Delta T = 10/13$ from $x_S = (0, 25, 0, 10, 0)$ to
$x_F = (100, 25, 0, 10, 0)$ with RK4 discrete dynamics `carRK4Step (10 / 13)` and obstacle
`thinWall` ($\gamma = 0$), the zero-control straight-line plan `(X, U)` attains minimal control
effort `carControlObjective X U = 0`, matches the continuous-time kinematic bicycle dynamics on
every step, and is discretely feasible (`DiscreteTrajOptFeasible`), yet is continuously infeasible
(`¬ TrajOptFeasible`) because step $k = 6$ tunnels through `thinWall` at
$t = 5 \in [60/13, 70/13]$. -/
theorem car_thinWall_discrete_trajOpt_feasible :
    let xS : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 25, 0, 10, 0]
    let xF : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![100, 25, 0, 10, 0]
    let X : Fin 14 → EuclideanSpace ℝ (Fin 5) :=
      fun k ↦ WithLp.toLp 2 ![10 * ((k.val : ℝ) * (10 / 13)), 25, 0, 10, 0]
    let U : Fin 13 → EuclideanSpace ℝ (Fin 2) := 0
    let φ : Fin 13 → ℝ → EuclideanSpace ℝ (Fin 5) :=
      fun _ t ↦ WithLp.toLp 2 ![10 * t, 25, 0, 10, 0]
    let h : (Fin 14 → EuclideanSpace ℝ (Fin 5)) → (Fin 13 → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    carControlObjective X U = 0 ∧
    (∀ k : Fin 13,
      IsTrajectory carDynamics (X k.castSucc) (U k)
        ((k.val : ℝ) * (10 / 13)) (((k.val : ℝ) + 1) * (10 / 13)) (φ k) ∧
      φ k (((k.val : ℝ) + 1) * (10 / 13)) = X k.succ) ∧
    DiscreteTrajOptFeasible (10 / 13) xS xF (carRK4Step (10 / 13)) h
      (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody
      (fun _ ↦ 1) (fun _ ↦ 0) thinWall 0 X U ∧
    ¬ TrajOptFeasible carDynamics (10 / 13) xS xF (carRK4Step (10 / 13)) h
      (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody
      (fun _ ↦ 1) (fun _ ↦ 0) thinWall 0 X U φ := by
  intro xS xF X U φ h
  refine ⟨carControlObjective_zero X, fun k ↦ ?_, ?_, ?_⟩
  · refine ⟨straightTrajectory_isTrajectory ((k.val : ℝ) * (10 / 13)) (((k.val : ℝ) +
    1) * (10 / 13)),
      ?_⟩
    ext i; fin_cases i <;> simp [φ, X]
  · have hobs : poseSet (1 : Matrix (Fin 2) (Fin 2) ℝ) thinWall 0 = thinWall := by ext y; simp
    refine ⟨by ext i; fin_cases i <;> simp [X, xS],
      by ext i; fin_cases i <;> simp [X, xF]; norm_num, fun k ↦ ?_, fun _ ↦ le_rfl, fun k ↦ ?_⟩
    · dsimp only [X, U]
      rw [Pi.zero_apply, (carRK4Step_straight (10 / 13) _ 25 10).2]
      ext i; fin_cases i <;> simp; ring
    · rw [hobs]; exact (car_thinWall_discrete_vs_continuous_tunneling.2.1 k).le
  · intro hfeas
    have h6 := hfeas.2.2.2.2.2 ⟨6, by omega⟩
    have hneg : signedDist
        (vehSweptVolume (fun x ↦ planarRotMatrix (x.ofLp 2)) carPosition carBody
          (φ ⟨6, by omega⟩) ((6 : ℝ) * (10 / 13)) (((6 : ℝ) + 1) * (10 / 13)))
        (obsSweptVolume (fun _ ↦ 1) (fun _ ↦ 0) thinWall
          ((6 : ℝ) * (10 / 13)) (((6 : ℝ) + 1) * (10 / 13))) < 0 :=
      thinWall_swept_signedDist_neg (by norm_num) (by norm_num) (by norm_num)
    simp only [Nat.cast_ofNat] at h6
    linarith

end AutonomousCarRK4

end Papers.arxiv_2302_09704
