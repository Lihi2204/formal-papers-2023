module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Slit Geometry, Divergence-Free Test Fields, and Polar Coordinates

Reusable planar geometry, differential identities on the slit complement
$\mathbb{R}^2 \setminus \Sigma$, divergence-free test vector field constructors
$\nabla^\perp \chi$, convective momentum flux tensor fields, and polar coordinate transformations
for the steady vortex-sheet analysis of Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`).

## Main declarations

* `Papers.arxiv_2305_15356.perpGrad2DTestField`: smooth compactly supported divergence-free test
  vector field $\nabla^\perp \chi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$ generated from
  $\chi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R})$.
* `Papers.arxiv_2305_15356.convectiveMomentumFluxField`: the symmetric momentum flux field
  $F(x) = \langle v(x), \phi(x) \rangle v(x) - \frac{1}{2}\|v(x)\|^2 \phi(x)$ and its divergence
  identity `pointwiseDiv_convectiveMomentumFluxField`.
* `Papers.arxiv_2305_15356.polarPoint`, `Papers.arxiv_2305_15356.polarFormS`,
  `Papers.arxiv_2305_15356.polarFormTheta`: polar parametrization
  $(r, \theta) \mapsto r e^{i\theta}$, boundary 1-form components, and the Green-type identity
  `fderiv_polarFormTheta_sub_polarFormS`.
* `Papers.arxiv_2305_15356.setIntegral_annulus_eq_polarRect`: change-of-variables formula from
  planar annuli $B(0, R) \setminus \overline{B(0, r)}$ to polar rectangles
  $[r, R] \times [-\pi, \pi]$.

## Source correspondence

* Section 2: planar slit complement geometry, divergence-free test fields
  $\phi = \nabla^\perp \chi$, convective momentum flux divergence identity, and polar Green
  coordinate formulas used in `\label{lemat}` and `\label{Euler}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Interval MeasureTheory Real ENNReal

/-! ### Planar and slit complement geometry helpers -/

/-- Extensionality for vectors in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) from their two
Cartesian coordinates. -/
theorem euclideanFinTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Each Cartesian coordinate of $x \in \mathbb{R}^2$ is bounded in absolute value by $\|x\|$. -/
theorem abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [sq_nonneg]
  nlinarith [norm_nonneg x, abs_nonneg (x i)]

/-- Coordinatewise convergence implies convergence in $\mathbb{R}^2$. -/
theorem tendsto_euclideanFinTwo {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin 2)} {a : EuclideanSpace ℝ (Fin 2)}
    (h0 : Tendsto (fun n ↦ f n 0) l (𝓝 (a 0)))
    (h1 : Tendsto (fun n ↦ f n 1) l (𝓝 (a 1))) :
    Tendsto f l (𝓝 a) := by
  have hpi : Tendsto (fun n ↦ (EuclideanSpace.equiv (Fin 2) ℝ) (f n)) l
      (𝓝 ((EuclideanSpace.equiv (Fin 2) ℝ) a)) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i <;> [exact h0; exact h1]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp hpi

/-- Express $(s, 0) \in \mathbb{R}^2$ as the scalar multiple $s e_0$. -/
theorem finTwo_fst_eq_smul (s : ℝ) :
    (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) = s • EuclideanSpace.single 0 1 :=
  euclideanFinTwo_ext (by simp) (by simp)

/-- Euclidean norm of a point $(s, 0)$ on the horizontal axis. -/
theorem norm_finTwo_fst (s : ℝ) :
    ‖(!₂[s, 0] : EuclideanSpace ℝ (Fin 2))‖ = |s| := by
  rw [finTwo_fst_eq_smul, norm_smul, Real.norm_eq_abs]
  simp

/-- The slit complement $\mathbb{R}^2 \setminus \Sigma$ is open. -/
theorem isOpen_halfLineSlit_compl : IsOpen (halfLineSlitᶜ) := by
  have hclosed : IsClosed halfLineSlit := by
    rw [halfLineSlit_def]
    have h0 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
      isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const
    exact h0.inter h1
  exact hclosed.isOpen_compl

/-- The half-line slit $\Sigma$ has Lebesgue measure zero in $\mathbb{R}^2$. -/
theorem halfLineSlit_ae_eq_empty :
    (halfLineSlit : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
      (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [ae_eq_empty]
  have hsub : halfLineSlit ⊆ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
    fun _ hx ↦ (mem_halfLineSlit_iff.mp hx).2
  refine measure_mono_null hsub ?_
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow).symm.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have hemp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans
      (PiLp.volume_preserving_toLp (ι := Fin 2))
  have hpre : e ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} = univ ×ˢ ({0} : Set ℝ) := by
    ext p
    simp [e]
  have hmeas_set : MeasurableSet ({x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    (MeasurableSet.singleton _).preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable
  rw [← hemp.measure_preimage hmeas_set.nullMeasurableSet, hpre,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp [measure_singleton]

/-- Almost every point of $\mathbb{R}^2$ lies in the slit complement
$\mathbb{R}^2 \setminus \Sigma$. -/
theorem ae_mem_halfLineSlit_compl :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x ∈ halfLineSlitᶜ := by
  have hset : {x : EuclideanSpace ℝ (Fin 2) | x ∉ halfLineSlitᶜ} = halfLineSlit := by
    ext x; simp
  rw [ae_iff, hset]
  exact ae_eq_empty.mp halfLineSlit_ae_eq_empty

/-- Any function continuous on $\mathbb{R}^2 \setminus \Sigma$ is a.e.-strongly measurable with
respect to Lebesgue measure on $\mathbb{R}^2$. -/
theorem aestronglyMeasurable_of_continuousOn_halfLineSlit_compl
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : ContinuousOn v halfLineSlitᶜ) :
    AEStronglyMeasurable v volume := by
  have hae : (halfLineSlitᶜ : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] univ := by
    rw [ae_eq_univ]
    exact ae_mem_halfLineSlit_compl
  have hm : AEStronglyMeasurable v (volume.restrict halfLineSlitᶜ) :=
    hv.aestronglyMeasurable isOpen_halfLineSlit_compl.measurableSet
  rw [Measure.restrict_congr_set hae, Measure.restrict_univ] at hm
  exact hm

/-- Open and closed Euclidean balls of radius $r$ in $\mathbb{R}^2$ agree a.e. -/
theorem ball_ae_eq_closedBall_euc (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Metric.ball x r =ᵐ[volume] Metric.closedBall x r := by
  have hsphere : volume (Metric.sphere x r) = 0 :=
    MeasureTheory.Measure.addHaar_sphere volume x r
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty],
    by rw [Metric.closedBall_sdiff_ball]; exact hsphere⟩

/-- A point with nonzero second coordinate lies in $\mathbb{R}^2 \setminus \Sigma$. -/
theorem mem_halfLineSlit_compl_of_snd_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ≠ 0) : x ∈ halfLineSlitᶜ :=
  fun h ↦ hx (mem_halfLineSlit_iff.mp h).2

/-- A point with negative first coordinate lies in $\mathbb{R}^2 \setminus \Sigma$. -/
theorem mem_halfLineSlit_compl_of_fst_lt_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 < 0) : x ∈ halfLineSlitᶜ :=
  fun h ↦ not_le_of_gt hx (mem_halfLineSlit_iff.mp h).1

/-- Directional derivative of a coordinate projection of a differentiable $\mathbb{R}^2$-valued
map. -/
theorem fderiv_coord_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → EuclideanSpace ℝ (Fin 2)} {x : E} (hu : DifferentiableAt ℝ u x)
    (v : E) (j : Fin 2) :
    fderiv ℝ (fun y ↦ u y j) x v = fderiv ℝ u x v j := by
  have hcomp : (fun y ↦ u y j) = (EuclideanSpace.proj (𝕜 := ℝ) j) ∘ u := rfl
  rw [hcomp, ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hu.hasFDerivAt).fderiv]
  rfl

/-- First coordinate of the Euclidean gradient $\nabla f(x)$ on $\mathbb{R}^2$. -/
theorem gradient_apply_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ f x 0 = fderiv ℝ f x (EuclideanSpace.single 0 1) := by
  have h : ⟪∇ f x, EuclideanSpace.single 0 1⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single 0 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]; simp

/-- Second coordinate of the Euclidean gradient $\nabla f(x)$ on $\mathbb{R}^2$. -/
theorem gradient_apply_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ f x 1 = fderiv ℝ f x (EuclideanSpace.single 1 1) := by
  have h : ⟪∇ f x, EuclideanSpace.single 1 1⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single 1 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]; simp

/-- The Fréchet derivative of a function vanishes outside its topological support. -/
theorem fderiv_eq_zero_of_notMem_tsupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 :=
    Filter.eventuallyEq_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)
      (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy)
  rw [hev.fderiv_eq]; simp

/-- Every closed coordinate rectangle $[a, b] \times [c, d]$ in $\mathbb{R}^2$ is compact. -/
theorem isCompact_box (a b c d : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have heq : {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d} =
        (({x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0} ∩ {x | x 0 ≤ b}) ∩
          {x | c ≤ x 1}) ∩ {x | x 1 ≤ d} := by
      ext x; simp [and_assoc]
    rw [heq]
    exact (((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
      (isClosed_le continuous_const hc1)).inter (isClosed_le hc1 continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    let M : ℝ := max |a| |b| + max |c| |d| + 1
    refine ⟨2 * M, fun x hx ↦ ?_⟩
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha_le : |a| ≤ M := by
      have : |a| ≤ max |a| |b| := le_max_left _ _
      linarith [abs_nonneg c, abs_nonneg d, le_max_left |c| |d|]
    have hb_le : |b| ≤ M := by
      have : |b| ≤ max |a| |b| := le_max_right _ _
      linarith [abs_nonneg c, abs_nonneg d, le_max_left |c| |d|]
    have hc_le : |c| ≤ M := by
      have : |c| ≤ max |c| |d| := le_max_left _ _
      linarith [abs_nonneg a, abs_nonneg b, le_max_left |a| |b|]
    have hd_le : |d| ≤ M := by
      have : |d| ≤ max |c| |d| := le_max_right _ _
      linarith [abs_nonneg a, abs_nonneg b, le_max_left |a| |b|]
    have hx0 : |x 0| ≤ M := by
      have h1 : -M ≤ x 0 := by linarith [(abs_le.mp ha_le).1]
      have h2 : x 0 ≤ M := by linarith [(abs_le.mp hb_le).2]
      exact abs_le.mpr ⟨h1, h2⟩
    have hx1' : |x 1| ≤ M := by
      have h1 : -M ≤ x 1 := by linarith [(abs_le.mp hc_le).1]
      have h2 : x 1 ≤ M := by linarith [(abs_le.mp hd_le).2]
      exact abs_le.mpr ⟨h1, h2⟩
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hsq : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : x 0 ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
      have h1 : x 1 ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
      nlinarith [sq_nonneg M]
    nlinarith [norm_nonneg x, hM_pos]

/-! ### Divergence-free test vector field constructor $\nabla^\perp \chi$ -/

/-- Smoothness of the perpendicular gradient $\nabla^\perp f$ for $f \in C^\infty(\mathbb{R}^2)$. -/
theorem contDiff_perpGrad2D {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (TauCeti.PDE.perpGrad2D f) := by
  have hgrad : ContDiff ℝ ∞ (∇ f) := by
    have heq : ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (fderiv ℝ f x) := rfl
    rw [heq]
    let toDualSymm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
    exact toDualSymm.contDiff.comp (hf.fderiv_right (m := ∞) (by simp))
  have hperp : TauCeti.PDE.perpGrad2D f =
      fun x ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ (∇ f x) :=
    funext fun x ↦ TauCeti.PDE.perpGrad2D_def f x
  rw [hperp]
  exact EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.contDiff.comp hgrad

/-- Smoothness of $\nabla^\perp \chi$ for a scalar test function
$\chi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R})$. -/
theorem contDiff_perpGrad2D_testFunction
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ContDiff ℝ ∞ (TauCeti.PDE.perpGrad2D (χ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
  contDiff_perpGrad2D χ.contDiff

/-- The support of $\nabla^\perp f$ is contained in $\mathrm{tsupport}(f)$. -/
theorem support_perpGrad2D_subset (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Function.support (TauCeti.PDE.perpGrad2D f) ⊆ tsupport f := by
  intro x hx
  by_contra hx_not
  apply hx
  have hfd : fderiv ℝ f x = 0 := fderiv_eq_zero_of_notMem_tsupport hx_not
  have hgrad : ∇ f x = 0 := by simp [gradient, hfd]
  rw [TauCeti.PDE.perpGrad2D_def, hgrad, map_zero]

/-- Pointwise divergence of $\nabla^\perp f$ vanishes for $f \in C^2(\mathbb{R}^2)$. -/
theorem pointwiseDiv_perpGrad2D_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (TauCeti.PDE.perpGrad2D f) x = 0 := by
  have h0 : (fun y ↦ TauCeti.PDE.perpGrad2D f y 0) =
      -(fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) := by
    ext y; simp [TauCeti.PDE.perpGrad2D_apply_zero, gradient_apply_one]
  have h1 : (fun y ↦ TauCeti.PDE.perpGrad2D f y 1) =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1) := by
    ext y; rw [TauCeti.PDE.perpGrad2D_apply_one, gradient_apply_zero]
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hsymm : fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) :=
    hf.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
  have hdiff_p : DifferentiableAt ℝ (TauCeti.PDE.perpGrad2D f) x :=
    (contDiff_perpGrad2D_aux (hf.of_le (by simp)) x)
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq,
    ← fderiv_coord_apply hdiff_p (EuclideanSpace.single 0 1) 0,
    ← fderiv_coord_apply hdiff_p (EuclideanSpace.single 1 1) 1,
    h0, h1, fderiv_neg, neg_apply]
  let L0 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)
  let L1 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)
  have hd0 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) x
      (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    change fderiv ℝ (L1 ∘ fderiv ℝ f) x (EuclideanSpace.single 0 1) = _
    rw [(L1.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]; rfl
  have hd1 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1)) x
      (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
    change fderiv ℝ (L0 ∘ fderiv ℝ f) x (EuclideanSpace.single 1 1) = _
    rw [(L0.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]; rfl
  rw [hd0, hd1, hsymm]
  ring
where
  contDiff_perpGrad2D_aux {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 g)
      (y : EuclideanSpace ℝ (Fin 2)) :
      DifferentiableAt ℝ (TauCeti.PDE.perpGrad2D g) y := by
    let toDualSymm :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
    have hgrad_diff : DifferentiableAt ℝ (∇ g) y := by
      have heq : ∇ g = fun z ↦ toDualSymm (fderiv ℝ g z) := rfl
      rw [heq]
      exact toDualSymm.differentiableAt.comp y
        ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
    have hperp : TauCeti.PDE.perpGrad2D g =
        fun z ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ (∇ g z) :=
      funext fun z ↦ TauCeti.PDE.perpGrad2D_def g z
    rw [hperp]
    exact EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.differentiableAt.comp y hgrad_diff

/-- Divergence-free test vector field
$\nabla^\perp \chi = J(\nabla \chi) \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$ associated to a
scalar test function $\chi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R})$. -/
def perpGrad2DTestField
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun x ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ (∇ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) x),
    contDiff_perpGrad2D_testFunction χ,
    HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport
      (support_perpGrad2D_subset (χ : EuclideanSpace ℝ (Fin 2) → ℝ)),
    fun _ _ ↦ trivial⟩

/-- Unapplied function identity for `perpGrad2DTestField`. -/
theorem perpGrad2DTestField_def
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    (perpGrad2DTestField χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      TauCeti.PDE.perpGrad2D (χ : EuclideanSpace ℝ (Fin 2) → ℝ) := by rfl

/-- Pointwise evaluation of `perpGrad2DTestField χ`. -/
@[simp]
theorem perpGrad2DTestField_apply
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2DTestField χ x =
      TauCeti.PDE.perpGrad2D (χ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by rfl

/-- Every perpendicular-gradient test vector field $\nabla^\perp \chi$ is divergence-free. -/
theorem pointwiseDiv_perpGrad2DTestField_eq_zero
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv
      (perpGrad2DTestField χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 :=
  pointwiseDiv_perpGrad2D_eq_zero (χ.contDiff.of_le (by simp)) x

/-! ### Convective momentum flux vector field and divergence identities -/

/-- The momentum flux vector field
$F(x) = \langle v(x), \phi(x) \rangle v(x) - \frac{1}{2} \|v(x)\|^2 \phi(x)$ associated to a
velocity field $v$ and test vector field $\phi$. -/
def convectiveMomentumFluxField
    (v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ⟪v x, φ x⟫_ℝ • v x - ((1 / 2 : ℝ) * ‖v x‖ ^ 2) • φ x

/-- Pointwise definition of `convectiveMomentumFluxField`. -/
theorem convectiveMomentumFluxField_def
    (v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    convectiveMomentumFluxField v φ x =
      ⟪v x, φ x⟫_ℝ • v x - ((1 / 2 : ℝ) * ‖v x‖ ^ 2) • φ x := by rfl

/-- Continuous differentiability of `convectiveMomentumFluxField v φ` on
$\mathbb{R}^2 \setminus \Sigma$ when $v$ is smooth off $\Sigma$. -/
theorem contDiffOn_convectiveMomentumFluxField
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffOn ℝ ⊤ v halfLineSlitᶜ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2))) :
    ContDiffOn ℝ 1 (convectiveMomentumFluxField v φ) halfLineSlitᶜ := by
  have hv1 : ContDiffOn ℝ 1 v halfLineSlitᶜ := hv.of_le (by simp)
  have hφ1 : ContDiffOn ℝ 1 (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      halfLineSlitᶜ := (φ.contDiff.of_le (by simp)).contDiffOn
  have heq : convectiveMomentumFluxField v φ =
      fun x ↦ ⟪v x, φ x⟫_ℝ • v x - ((1 / 2 : ℝ) * ‖v x‖ ^ 2) • φ x :=
    funext fun x ↦ convectiveMomentumFluxField_def v φ x
  rw [heq]
  exact ((hv1.inner ℝ hφ1).smul hv1).sub
    ((contDiffOn_const.mul (hv1.norm_sq ℝ)).smul hφ1)

/-- Divergence identity for `convectiveMomentumFluxField v φ`: when $v$ is divergence-free and
irrotational at $x \in \mathbb{R}^2 \setminus \Sigma$ and $\mathrm{div}\,\phi = 0$,
$\mathrm{div}\,F(x) = \sum_{i,j=1}^2 v_i(x) v_j(x) \partial_i \phi_j(x)$. -/
theorem pointwiseDiv_convectiveMomentumFluxField
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffOn ℝ ⊤ v halfLineSlitᶜ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)))
    (hφdiv : ∀ x, TauCeti.PDE.pointwiseDiv
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfLineSlitᶜ)
    (hvdiv : TauCeti.PDE.pointwiseDiv v x = 0) (hvcurl : planarCurl2D v x = 0) :
    TauCeti.PDE.pointwiseDiv (convectiveMomentumFluxField v φ) x =
      ∑ i : Fin 2, ∑ j : Fin 2,
        v x i * v x j * fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i 1) := by
  have hv_diff : DifferentiableAt ℝ v x :=
    (hv.differentiableOn (by simp)).differentiableAt (isOpen_halfLineSlit_compl.mem_nhds hx)
  have hφ_diff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x :=
    φ.contDiff.differentiable (by simp) x
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖v y‖ ^ 2) x :=
    hv_diff.hasFDerivAt.norm_sq.differentiableAt
  have hinn_diff : DifferentiableAt ℝ (fun y ↦ ⟪v y, φ y⟫_ℝ) x :=
    hv_diff.inner ℝ hφ_diff
  have hF_hd1 : HasFDerivAt (fun y ↦ ⟪v y, φ y⟫_ℝ • v y) _ x :=
    hinn_diff.hasFDerivAt.smul hv_diff.hasFDerivAt
  have hF_hd2 : HasFDerivAt (fun y ↦ ((1 / 2 : ℝ) • ‖v y‖ ^ 2) • φ y) _ x :=
    (hnorm_diff.hasFDerivAt.const_smul (1 / 2 : ℝ)).smul hφ_diff.hasFDerivAt
  have hF_eq : convectiveMomentumFluxField v φ =
      (fun y ↦ ⟪v y, φ y⟫_ℝ • v y) - (fun y ↦ ((1 / 2 : ℝ) • ‖v y‖ ^ 2) • φ y) :=
    funext fun y ↦ by rw [convectiveMomentumFluxField_def]; simp [smul_eq_mul]
  have hdivF : TauCeti.PDE.pointwiseDiv (convectiveMomentumFluxField v φ) x =
      (fderiv ℝ (fun y ↦ ⟪v y, φ y⟫_ℝ) x (EuclideanSpace.single 0 1) * v x 0 +
        fderiv ℝ (fun y ↦ ⟪v y, φ y⟫_ℝ) x (EuclideanSpace.single 1 1) * v x 1) +
      ⟪v x, φ x⟫_ℝ * TauCeti.PDE.pointwiseDiv v x -
      (1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ ‖v y‖ ^ 2) x (EuclideanSpace.single 0 1) * φ x 0 +
        fderiv ℝ (fun y ↦ ‖v y‖ ^ 2) x (EuclideanSpace.single 1 1) * φ x 1) -
      ((1 / 2 : ℝ) * ‖v x‖ ^ 2) *
        TauCeti.PDE.pointwiseDiv (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x := by
    rw [hF_eq]
    simp_rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq]
    rw [(hF_hd1.sub hF_hd2).fderiv]
    simp only [sub_apply, add_apply, smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      ContinuousLinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdivF, hvdiv, hφdiv x]
  have hlamb :=
    TauCeti.PDE.directionalConvection_self_eq_half_gradient_norm_sq_add_scalarCurl2D hv_diff
  have hvcurl' : TauCeti.PDE.scalarCurl2D v x = 0 := hvcurl
  rw [hvcurl', zero_smul, add_zero] at hlamb
  have hgrad_inn : (1 / 2 : ℝ) *
      (fderiv ℝ (fun y ↦ ‖v y‖ ^ 2) x (EuclideanSpace.single 0 1) * φ x 0 +
        fderiv ℝ (fun y ↦ ‖v y‖ ^ 2) x (EuclideanSpace.single 1 1) * φ x 1) =
      ⟪(1 / 2 : ℝ) • gradient (fun y ↦ ‖v y‖ ^ 2) x, φ x⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      gradient_apply_zero, gradient_apply_one]
    ring
  have hconv_inn : ⟪TauCeti.PDE.directionalConvection v v x, φ x⟫_ℝ =
      (fderiv ℝ v x (EuclideanSpace.single 0 1) 0 * v x 0 +
        fderiv ℝ v x (EuclideanSpace.single 1 1) 0 * v x 1) * φ x 0 +
      (fderiv ℝ v x (EuclideanSpace.single 0 1) 1 * v x 0 +
        fderiv ℝ v x (EuclideanSpace.single 1 1) 1 * v x 1) * φ x 1 := by
    have hv_decomp : v x = v x 0 • EuclideanSpace.single 0 1 + v x 1 • EuclideanSpace.single 1 1 :=
      euclideanFinTwo_ext (by simp) (by simp)
    rw [TauCeti.PDE.directionalConvection_apply]
    conv_lhs => rw [hv_decomp]
    rw [map_add, map_smul, map_smul, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  rw [hgrad_inn, ← hlamb, hconv_inn]
  have hinn_deriv : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ ⟪v y, φ y⟫_ℝ) x (EuclideanSpace.single i 1) =
        (fderiv ℝ v x (EuclideanSpace.single i 1) 0 * φ x 0 +
          fderiv ℝ v x (EuclideanSpace.single i 1) 1 * φ x 1) +
        (v x 0 * fderiv ℝ (φ : _ → _) x (EuclideanSpace.single i 1) 0 +
          v x 1 * fderiv ℝ (φ : _ → _) x (EuclideanSpace.single i 1) 1) := by
    intro i
    rw [(hv_diff.hasFDerivAt.inner ℝ hφ_diff.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [hinn_deriv 0, hinn_deriv 1]
  simp only [Fin.sum_univ_two, fderiv_coord_apply hφ_diff]
  ring

/-- Product rule for the divergence of $\psi v$: if $\mathrm{div}\,v(x) = 0$, then
$\mathrm{div}(\psi v)(x) = \langle v(x), \nabla \psi(x) \rangle$. -/
theorem pointwiseDiv_smul_testFunction
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hv_diff : DifferentiableAt ℝ v x)
    (hvdiv : TauCeti.PDE.pointwiseDiv v x = 0) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ ψ y • v y) x =
      ⟪v x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
  have hψ_diff : DifferentiableAt ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
    ψ.contDiff.differentiable (by simp) x
  simp_rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq] at *
  have hterm : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ ψ y • v y) x (EuclideanSpace.single i 1) i =
        fderiv ℝ (ψ : _ → _) x (EuclideanSpace.single i 1) * v x i +
          ψ x * fderiv ℝ v x (EuclideanSpace.single i 1) i := by
    intro i
    change fderiv ℝ ((ψ : EuclideanSpace ℝ (Fin 2) → ℝ) • v) x (EuclideanSpace.single i 1) i = _
    rw [(hψ_diff.hasFDerivAt.smul hv_diff.hasFDerivAt).fderiv]
    simp [smul_eq_mul]
    ring
  rw [hterm 0, hterm 1, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, gradient_apply_zero, gradient_apply_one]
  linear_combination ψ x * hvdiv

/-! ### Polar coordinate map and Green's theorem 1-form components -/

/-- Planar polar coordinate map $(s, \theta) \mapsto (s \cos\theta, s \sin\theta)$ in
$\mathbb{R}^2$. -/
def polarPoint (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ofComplex (circleMap 0 p.1 p.2)

/-- Definition of `polarPoint`. -/
theorem polarPoint_def (p : ℝ × ℝ) :
    polarPoint p = ofComplex (circleMap 0 p.1 p.2) := by rfl

/-- First Cartesian coordinate of `polarPoint (s, θ)`. -/
@[simp]
theorem polarPoint_apply_zero (p : ℝ × ℝ) :
    polarPoint p 0 = p.1 * Real.cos p.2 := by
  rw [polarPoint_def, ofComplex_apply_zero]
  simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Second Cartesian coordinate of `polarPoint (s, θ)`. -/
@[simp]
theorem polarPoint_apply_one (p : ℝ × ℝ) :
    polarPoint p 1 = p.1 * Real.sin p.2 := by
  rw [polarPoint_def, ofComplex_apply_one]
  simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
    Complex.sin_ofReal_re, Complex.cos_ofReal_re]

/-- Euclidean norm of `polarPoint (s, θ)` equals $|s|$. -/
theorem norm_polarPoint (p : ℝ × ℝ) : ‖polarPoint p‖ = |p.1| := by
  rw [polarPoint_def, norm_ofComplex, circleMap, zero_add, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_comm (p.2 : ℂ), Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Smoothness of `polarPoint` on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_polarPoint : ContDiff ℝ ⊤ polarPoint := by
  have h : polarPoint = fun p : ℝ × ℝ ↦
      (p.1 * Real.cos p.2) • EuclideanSpace.single 0 1 +
        (p.1 * Real.sin p.2) • EuclideanSpace.single 1 1 := by
    ext p i
    fin_cases i <;> simp [polarPoint_apply_zero, polarPoint_apply_one]
  rw [h]
  fun_prop

private lemma hasFDerivAt_polarPoint (p : ℝ × ℝ) :
    HasFDerivAt polarPoint
      ((Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single 0 1) +
        (Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single 1 1)) p := by
  have h0 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * Real.cos q.2)
      (Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul
      ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    have hL : Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (p.1 * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        p.1 • (-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (Real.cos ∘ Prod.snd) p • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
      simp [Function.comp_apply]; ring
    rw [hL]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * Real.sin q.2)
      (Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul
      ((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    have hL : Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        p.1 • Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (Real.sin ∘ Prod.snd) p • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
      simp [Function.comp_apply]; ring
    rw [hL]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have heq : polarPoint = fun q : ℝ × ℝ ↦
      (q.1 * Real.cos q.2) • EuclideanSpace.single 0 1 +
        (q.1 * Real.sin q.2) • EuclideanSpace.single 1 1 := by
    ext q i
    fin_cases i <;> simp [polarPoint_apply_zero, polarPoint_apply_one]
  rw [heq]
  exact (h0.smul_const _).add (h1.smul_const _)

/-- Radial partial derivative
$\partial_s (\mathrm{polarPoint})(s, \theta) = (\cos\theta, \sin\theta)$. -/
theorem fderiv_polarPoint_one_zero (p : ℝ × ℝ) :
    fderiv ℝ polarPoint p (1, 0) =
      Real.cos p.2 • EuclideanSpace.single 0 1 + Real.sin p.2 • EuclideanSpace.single 1 1 := by
  rw [(hasFDerivAt_polarPoint p).fderiv]
  simp

/-- Angular partial derivative
$\partial_\theta (\mathrm{polarPoint})(s, \theta) = (-s \sin\theta, s \cos\theta)$. -/
theorem fderiv_polarPoint_zero_one (p : ℝ × ℝ) :
    fderiv ℝ polarPoint p (0, 1) =
      (-p.1 * Real.sin p.2) • EuclideanSpace.single 0 1 +
        (p.1 * Real.cos p.2) • EuclideanSpace.single 1 1 := by
  rw [(hasFDerivAt_polarPoint p).fderiv]
  simp [neg_mul]

/-- Radial 1-form component
$P(s, \theta) = F_1(s e^{i\theta}) \sin\theta - F_2(s e^{i\theta}) \cos\theta$
in the polar divergence-theorem identity. -/
def polarFormS (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × ℝ) : ℝ :=
  F (polarPoint p) 0 * Real.sin p.2 - F (polarPoint p) 1 * Real.cos p.2

/-- Definition of `polarFormS`. -/
theorem polarFormS_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × ℝ) :
    polarFormS F p =
      F (polarPoint p) 0 * Real.sin p.2 - F (polarPoint p) 1 * Real.cos p.2 := by rfl

/-- Angular 1-form component
$Q(s, \theta) = s (F_1(s e^{i\theta}) \cos\theta + F_2(s e^{i\theta}) \sin\theta)$
in the polar divergence-theorem identity. -/
def polarFormTheta (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × ℝ) : ℝ :=
  p.1 * (F (polarPoint p) 0 * Real.cos p.2 + F (polarPoint p) 1 * Real.sin p.2)

/-- Definition of `polarFormTheta`. -/
theorem polarFormTheta_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × ℝ) :
    polarFormTheta F p =
      p.1 * (F (polarPoint p) 0 * Real.cos p.2 + F (polarPoint p) 1 * Real.sin p.2) := by rfl

/-- Relating $-Q(r, \theta)$ to the inward normal flux
$r \langle F(r e^{i\theta}), -e^{i\theta} \rangle$ along the circle of radius $r$. -/
theorem polarFormTheta_eq_neg_inner (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (r θ : ℝ) :
    -polarFormTheta F (r, θ) =
      r * ⟪F (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ := by
  have hc0 : (ofComplex (circleMap 0 1 θ)) 0 = Real.cos θ := by
    rw [ofComplex_apply_zero]
    simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hc1 : (ofComplex (circleMap 0 1 θ)) 1 = Real.sin θ := by
    rw [ofComplex_apply_one]
    simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.sin_ofReal_re]
  rw [polarFormTheta_def, polarPoint_def, inner_neg_right, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, hc0, hc1]
  ring

/-- $2\pi$-periodicity of $\theta \mapsto -Q(r, \theta)$. -/
theorem polarFormTheta_periodic (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (r : ℝ) :
    Function.Periodic (fun θ ↦ -polarFormTheta F (r, θ)) (2 * Real.pi) := by
  intro θ
  have hp : polarPoint (r, θ + 2 * Real.pi) = polarPoint (r, θ) :=
    euclideanFinTwo_ext (by simp [polarPoint_apply_zero, Real.cos_add_two_pi])
      (by simp [polarPoint_apply_one, Real.sin_add_two_pi])
  simp [polarFormTheta_def, hp, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Agreement of $P(s, -\pi)$ and $P(s, \pi)$ along the branch cut $\theta = \pm\pi$. -/
theorem polarFormS_periodic (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : ℝ) :
    polarFormS F (s, -Real.pi) = polarFormS F (s, Real.pi) := by
  have hp : polarPoint (s, -Real.pi) = polarPoint (s, Real.pi) :=
    euclideanFinTwo_ext (by simp [polarPoint_apply_zero]) (by simp [polarPoint_apply_one])
  simp [polarFormS_def, hp]

/-- $C^1$ regularity of `polarFormS F` on any domain where
$F \circ \mathrm{polarPoint}$ is $C^1$. -/
theorem contDiffOn_polarFormS {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (ℝ × ℝ)} (hF : ContDiffOn ℝ 1 (F ∘ polarPoint) U) :
    ContDiffOn ℝ 1 (polarFormS F) U := by
  have h0 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (F ∘ polarPoint) p 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hF
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (F ∘ polarPoint) p 1) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hF
  have heq : polarFormS F = fun p : ℝ × ℝ ↦
      (F ∘ polarPoint) p 0 * Real.sin p.2 - (F ∘ polarPoint) p 1 * Real.cos p.2 :=
    funext fun p ↦ polarFormS_def F p
  rw [heq]
  exact (h0.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn).sub
    (h1.mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn)

/-- $C^1$ regularity of `polarFormTheta F` on any domain where
$F \circ \mathrm{polarPoint}$ is $C^1$. -/
theorem contDiffOn_polarFormTheta {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (ℝ × ℝ)} (hF : ContDiffOn ℝ 1 (F ∘ polarPoint) U) :
    ContDiffOn ℝ 1 (polarFormTheta F) U := by
  have h0 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (F ∘ polarPoint) p 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hF
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (F ∘ polarPoint) p 1) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hF
  have heq : polarFormTheta F = fun p : ℝ × ℝ ↦
      p.1 * ((F ∘ polarPoint) p 0 * Real.cos p.2 + (F ∘ polarPoint) p 1 * Real.sin p.2) :=
    funext fun p ↦ polarFormTheta_def F p
  rw [heq]
  exact contDiff_fst.contDiffOn.mul
    ((h0.mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn).add
      (h1.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn))

/-- Polar Green curl identity $\partial_s Q(s, \theta) - \partial_\theta P(s, \theta) =
s \, \mathrm{div}\,F(s e^{i\theta})$. -/
theorem fderiv_polarFormTheta_sub_polarFormS
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (polarPoint p)) :
    fderiv ℝ (polarFormTheta F) p (1, 0) - fderiv ℝ (polarFormS F) p (0, 1) =
      p.1 * TauCeti.PDE.pointwiseDiv F (polarPoint p) := by
  have hP : DifferentiableAt ℝ polarPoint p := contDiff_polarPoint.differentiable (by simp) p
  have hFP : DifferentiableAt ℝ (F ∘ polarPoint) p := hF.comp p hP
  have hF0 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ F (polarPoint q) 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp p hFP
  have hF1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ F (polarPoint q) 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp p hFP
  have hsin : DifferentiableAt ℝ (Real.sin ∘ Prod.snd) p :=
    Real.differentiable_sin.differentiableAt.comp p differentiableAt_snd
  have hcos : DifferentiableAt ℝ (Real.cos ∘ Prod.snd) p :=
    Real.differentiable_cos.differentiableAt.comp p differentiableAt_snd
  have hd_sin0 : fderiv ℝ (Real.sin ∘ Prod.snd) p (1, 0) = 0 := by
    have h := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    rw [h.fderiv]; simp
  have hd_sin1 : fderiv ℝ (Real.sin ∘ Prod.snd) p (0, 1) = Real.cos p.2 := by
    have h := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    rw [h.fderiv]; simp
  have hd_cos0 : fderiv ℝ (Real.cos ∘ Prod.snd) p (1, 0) = 0 := by
    have h := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    rw [h.fderiv]; simp
  have hd_cos1 : fderiv ℝ (Real.cos ∘ Prod.snd) p (0, 1) = -Real.sin p.2 := by
    have h := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    rw [h.fderiv]; simp
  have hdF0_10 : fderiv ℝ (fun q : ℝ × ℝ ↦ F (polarPoint q) 0) p (1, 0) =
      Real.cos p.2 * fderiv ℝ F (polarPoint p) (EuclideanSpace.single 0 1) 0 +
        Real.sin p.2 * fderiv ℝ F (polarPoint p) (EuclideanSpace.single 1 1) 0 := by
    change fderiv ℝ (fun y ↦ (F ∘ polarPoint) y 0) p (1, 0) = _
    rw [fderiv_coord_apply hFP (1, 0) 0, (hF.hasFDerivAt.comp p hP.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_polarPoint_one_zero, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  have hdF1_10 : fderiv ℝ (fun q : ℝ × ℝ ↦ F (polarPoint q) 1) p (1, 0) =
      Real.cos p.2 * fderiv ℝ F (polarPoint p) (EuclideanSpace.single 0 1) 1 +
        Real.sin p.2 * fderiv ℝ F (polarPoint p) (EuclideanSpace.single 1 1) 1 := by
    change fderiv ℝ (fun y ↦ (F ∘ polarPoint) y 1) p (1, 0) = _
    rw [fderiv_coord_apply hFP (1, 0) 1, (hF.hasFDerivAt.comp p hP.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_polarPoint_one_zero, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  have hdF0_01 : fderiv ℝ (fun q : ℝ × ℝ ↦ F (polarPoint q) 0) p (0, 1) =
      (-p.1 * Real.sin p.2) * fderiv ℝ F (polarPoint p) (EuclideanSpace.single 0 1) 0 +
        (p.1 * Real.cos p.2) * fderiv ℝ F (polarPoint p) (EuclideanSpace.single 1 1) 0 := by
    change fderiv ℝ (fun y ↦ (F ∘ polarPoint) y 0) p (0, 1) = _
    rw [fderiv_coord_apply hFP (0, 1) 0, (hF.hasFDerivAt.comp p hP.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_polarPoint_zero_one, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  have hdF1_01 : fderiv ℝ (fun q : ℝ × ℝ ↦ F (polarPoint q) 1) p (0, 1) =
      (-p.1 * Real.sin p.2) * fderiv ℝ F (polarPoint p) (EuclideanSpace.single 0 1) 1 +
        (p.1 * Real.cos p.2) * fderiv ℝ F (polarPoint p) (EuclideanSpace.single 1 1) 1 := by
    change fderiv ℝ (fun y ↦ (F ∘ polarPoint) y 1) p (0, 1) = _
    rw [fderiv_coord_apply hFP (0, 1) 1, (hF.hasFDerivAt.comp p hP.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_polarPoint_zero_one, map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  have hdTheta : fderiv ℝ (polarFormTheta F) p (1, 0) =
      1 * (F (polarPoint p) 0 * Real.cos p.2 + F (polarPoint p) 1 * Real.sin p.2) +
        p.1 * ((fderiv ℝ (fun q ↦ F (polarPoint q) 0) p (1, 0) * Real.cos p.2 +
            F (polarPoint p) 0 * 0) +
          (fderiv ℝ (fun q ↦ F (polarPoint q) 1) p (1, 0) * Real.sin p.2 +
            F (polarPoint p) 1 * 0)) := by
    have heq : polarFormTheta F =
        Prod.fst * ((fun q : ℝ × ℝ ↦ F (polarPoint q) 0) * (Real.cos ∘ Prod.snd) +
          (fun q : ℝ × ℝ ↦ F (polarPoint q) 1) * (Real.sin ∘ Prod.snd)) :=
      funext fun q ↦ polarFormTheta_def F q
    rw [heq, (differentiableAt_fst.hasFDerivAt.mul ((hF0.hasFDerivAt.mul hcos.hasFDerivAt).add
      (hF1.hasFDerivAt.mul hsin.hasFDerivAt))).fderiv]
    simp only [add_apply, smul_apply, Function.comp_apply, Pi.mul_apply, Pi.add_apply,
      fderiv_fst, ContinuousLinearMap.coe_fst', smul_eq_mul, hd_cos0, hd_sin0]
    ring
  have hdS : fderiv ℝ (polarFormS F) p (0, 1) =
      (fderiv ℝ (fun q ↦ F (polarPoint q) 0) p (0, 1) * Real.sin p.2 +
          F (polarPoint p) 0 * Real.cos p.2) -
        (fderiv ℝ (fun q ↦ F (polarPoint q) 1) p (0, 1) * Real.cos p.2 +
          F (polarPoint p) 1 * (-Real.sin p.2)) := by
    have heq : polarFormS F =
        (fun q : ℝ × ℝ ↦ F (polarPoint q) 0) * (Real.sin ∘ Prod.snd) -
          (fun q : ℝ × ℝ ↦ F (polarPoint q) 1) * (Real.cos ∘ Prod.snd) :=
      funext fun q ↦ polarFormS_def F q
    rw [heq,
      ((hF0.hasFDerivAt.mul hsin.hasFDerivAt).sub (hF1.hasFDerivAt.mul hcos.hasFDerivAt)).fderiv]
    simp only [sub_apply, add_apply, smul_apply, Function.comp_apply,
      smul_eq_mul, hd_sin1, hd_cos1]
    ring
  rw [hdTheta, hdS,
    hdF0_10, hdF1_10, hdF0_01, hdF1_01, TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq]
  set d00 := fderiv ℝ F (polarPoint p) (EuclideanSpace.single 0 1) 0
  set d11 := fderiv ℝ F (polarPoint p) (EuclideanSpace.single 1 1) 1
  have hsc := Real.sin_sq_add_cos_sq p.2
  linear_combination p.1 * (d00 + d11) * hsc

/-- For $s > 0$ and $\theta \in [-\pi, \pi] \setminus \{0\}$, `polarPoint (s, θ)` lies in the
slit complement $\mathbb{R}^2 \setminus \Sigma$. -/
theorem polarPoint_mem_halfLineSlit_compl {s θ : ℝ} (hs : 0 < s)
    (hθ1 : -Real.pi ≤ θ) (hθ2 : θ ≤ Real.pi) (hθ0 : θ ≠ 0) :
    polarPoint (s, θ) ∈ halfLineSlitᶜ := by
  by_cases hpi : θ = Real.pi ∨ θ = -Real.pi
  · apply mem_halfLineSlit_compl_of_fst_lt_zero
    rw [polarPoint_apply_zero]
    rcases hpi with rfl | rfl <;> simp [hs]
  · push Not at hpi
    apply mem_halfLineSlit_compl_of_snd_ne_zero
    rw [polarPoint_apply_one]
    have hsin : Real.sin θ ≠ 0 := by
      rcases lt_or_gt_of_ne hθ0 with hlt | hgt
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt (lt_of_le_of_ne hθ1 hpi.2.symm)).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt (lt_of_le_of_ne hθ2 hpi.1)).ne'
    exact mul_ne_zero hs.ne' hsin

/-! ### Polar change of variables on planar annuli -/

/-- Measurable equivalence between $\mathbb{C}$ and $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`). -/
def complexToEuclideanMeasurableEquiv : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.trans
    (MeasurableEquiv.trans Complex.measurableEquivRealProd (MeasurableEquiv.finTwoArrow).symm)
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv

/-- Definition of `complexToEuclideanMeasurableEquiv`. -/
theorem complexToEuclideanMeasurableEquiv_def :
    complexToEuclideanMeasurableEquiv =
      MeasurableEquiv.trans
        (MeasurableEquiv.trans Complex.measurableEquivRealProd (MeasurableEquiv.finTwoArrow).symm)
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv := by rfl

/-- Applying `complexToEuclideanMeasurableEquiv` agrees pointwise with `ofComplex`. -/
@[simp]
theorem complexToEuclideanMeasurableEquiv_apply (z : ℂ) :
    complexToEuclideanMeasurableEquiv z = ofComplex z := by
  rw [ofComplex_def]
  ext i
  fin_cases i <;> rfl

/-- `complexToEuclideanMeasurableEquiv` preserves Lebesgue volume between $\mathbb{C}$ and
$\mathbb{R}^2$. -/
theorem measurePreserving_complexToEuclidean :
    MeasurePreserving complexToEuclideanMeasurableEquiv volume volume :=
  (Complex.volume_preserving_equiv_real_prod.trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm).trans
      (PiLp.volume_preserving_toLp (ι := Fin 2))

/-- Open and closed disks centered at $0 \in \mathbb{C}$ agree a.e. under Lebesgue measure. -/
theorem ball_ae_eq_closedBall_complex (r : ℝ) :
    Metric.ball (0 : ℂ) r =ᵐ[volume] Metric.closedBall (0 : ℂ) r := by
  have hsphere : volume (Metric.sphere (0 : ℂ) r) = 0 :=
    MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) r
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty],
    by rw [Metric.closedBall_sdiff_ball]; exact hsphere⟩

/-- Polar change-of-variables formula for integrals over a planar annulus
$B(0, R) \setminus \overline{B(0, r)}$ ($r > 0$). -/
theorem setIntegral_annulus_eq_polarRect (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    {r R : ℝ} (hr : 0 < r) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, g x) =
      ∫ p in Icc (r, -Real.pi) (R, Real.pi), p.1 * g (polarPoint p) := by
  let e := complexToEuclideanMeasurableEquiv
  let S_E : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r
  let S_C : Set ℂ := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hpre : e ⁻¹' S_E = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    ext z
    simp only [S_E, e, mem_preimage, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right, complexToEuclideanMeasurableEquiv_apply, norm_ofComplex,
      mem_ofPred_eq, not_le, and_comm]
  have hae_set : ({z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} : Set ℂ) =ᵐ[volume] S_C := by
    have hdiff : (Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) r : Set ℂ) =ᵐ[volume]
        (Metric.closedBall (0 : ℂ) R \ Metric.ball (0 : ℂ) r : Set ℂ) :=
      (ball_ae_eq_closedBall_complex R).diff (ball_ae_eq_closedBall_complex r).symm
    have hsub1 : ({z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} : Set ℂ) =
        Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) r := by
      ext z; simp [dist_zero_right, not_le, and_comm]
    have hsub2 : S_C = Metric.closedBall (0 : ℂ) R \ Metric.ball (0 : ℂ) r := by
      ext z; simp [S_C, dist_zero_right, not_lt, and_comm]
    rw [hsub1, hsub2]
    exact hdiff
  calc ∫ x in S_E, g x
      = ∫ z in e ⁻¹' S_E, g (e z) :=
          (measurePreserving_complexToEuclidean.setIntegral_preimage_emb
            e.measurableEmbedding g S_E).symm
    _ = ∫ z in {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}, g (ofComplex z) := by
          rw [hpre]
          simp only [e, complexToEuclideanMeasurableEquiv_apply]
    _ = ∫ z in S_C, g (ofComplex z) := setIntegral_congr_set hae_set
    _ = ∫ p in Icc (r, -Real.pi) (R, Real.pi),
          p.1 • g (ofComplex ((0 : ℂ) + Complex.polarCoord.symm p)) := by
          have h := Complex.integral_comp_polarCoord_symm_Icc (fun z ↦ g (ofComplex z))
            (0 : ℂ) (b := R) hr.le
          simpa [S_C] using h.symm
    _ = ∫ p in Icc (r, -Real.pi) (R, Real.pi), p.1 * g (polarPoint p) := by
          refine setIntegral_congr_fun measurableSet_Icc fun p _ ↦ ?_
          rw [TauCeti.add_polarCoord_symm_eq_circleMap, ← polarPoint_def]
          rfl

/-- Transfer of integrability from an annulus
$B(0, R) \setminus \overline{B(0, r)}$ ($r > 0$) to the weighted integrand
$(s, \theta) \mapsto s \, g(s e^{i\theta})$ on $[r, R] \times [-\pi, \pi]$. -/
theorem integrableOn_polarRect_of_annulus
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {r R : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * g (polarPoint p)) (Icc (r, -Real.pi) (R, Real.pi)) := by
  let e := complexToEuclideanMeasurableEquiv
  let S_E : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r
  have hgC : IntegrableOn (fun z : ℂ ↦ g (ofComplex z)) (e ⁻¹' S_E) := by
    have h := (measurePreserving_complexToEuclidean.integrableOn_comp_preimage
      e.measurableEmbedding (s := S_E)).mpr hg
    simpa only [Function.comp_def, complexToEuclideanMeasurableEquiv_apply] using h
  have hpre : e ⁻¹' S_E = Metric.ball (0 : ℂ) R \ Metric.closedBall 0 r := by
    ext z
    simp [S_E, e, complexToEuclideanMeasurableEquiv_apply, dist_zero_right]
  rw [hpre] at hgC
  have hS_C : MeasurableSet (Metric.ball (0 : ℂ) R \ Metric.closedBall 0 r) :=
    measurableSet_ball.diff measurableSet_closedBall
  have h_ind : Integrable ((Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) r).indicator
      (fun z : ℂ ↦ g (ofComplex z))) volume :=
    hgC.integrable_indicator hS_C
  have h_polar := h_ind.comp_complexPolarCoord_symm
  have hae_sub : (Icc (r, -Real.pi) (R, Real.pi) : Set (ℝ × ℝ)) ≤ᵐ[volume]
      _root_.polarCoord.target := by
    rw [ae_subset, _root_.polarCoord_target, Icc_prod_eq, Measure.volume_eq_prod]
    have hdiff : (Icc r R ×ˢ Icc (-Real.pi) Real.pi) \ (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) ⊆
        (Icc r R ×ˢ {-Real.pi, Real.pi}) := by
      rintro ⟨s, θ⟩ ⟨⟨hs, hθ⟩, hnot⟩
      refine ⟨hs, ?_⟩
      by_contra hne
      apply hnot
      refine ⟨hr.trans_le hs.1, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact ⟨lt_of_le_of_ne hθ.1 (Ne.symm hne.1), lt_of_le_of_ne hθ.2 hne.2⟩
    refine measure_mono_null hdiff ?_
    rw [Measure.prod_prod]
    simp [(Set.toFinite ({-Real.pi, Real.pi} : Set ℝ)).measure_zero volume]
  have h_on_rect : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) r).indicator
        (fun z : ℂ ↦ g (ofComplex z)) (Complex.polarCoord.symm p))
      (Icc (r, -Real.pi) (R, Real.pi)) :=
    h_polar.mono_set_ae hae_sub
  refine h_on_rect.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  have hnull : volume ({r, R} ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [(Set.toFinite ({r, R} : Set ℝ)).measure_zero volume]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hpnot hp
  simp only [mem_compl_iff, mem_prod, mem_insert_iff, mem_singleton_iff, mem_univ, and_true,
    not_or] at hpnot
  have hr' : r < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hpnot.1)
  have hR' : p.1 < R := lt_of_le_of_ne hp.2.1 hpnot.2
  have hmem : (Complex.polarCoord.symm p : ℂ) ∈
      Metric.ball (0 : ℂ) R \ Metric.closedBall 0 r := by
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
      Complex.norm_polarCoord_symm, abs_of_pos (hr.trans hr'), hR', not_le.mpr hr',
      not_false_eq_true, and_self]
  simp only [Set.indicator_of_mem hmem, smul_eq_mul]
  rw [← zero_add (Complex.polarCoord.symm p : ℂ), TauCeti.add_polarCoord_symm_eq_circleMap,
    ← polarPoint_def]

end Papers.arxiv_2305_15356
