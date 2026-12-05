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
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Helmholtz Regularity, Superposition, and Explicit Modes

Petrowsky interior real-analyticity and $C^\infty$ regularity upgrades, linear superposition
(`smul`, `add`, and finite `Finset.sum`), and explicit trigonometric modes for the planar
Helmholtz equation `∂₀² F + ∂₁² F + c F = 0` from `arXiv:2305.11893v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open Filter InnerProductSpace Laplacian Set TauCeti Topology
open scoped ContDiff

/-! ### 1. Petrowsky Regularity Upgrade and Linear Superposition -/

section PlanarHelmholtz

private lemma laplacian_eq_sum_coordinateDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f w) :
    Δ f w = ∑ i : Fin d, TauCeti.coordinateDeriv [i, i] f w := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin d) ℝ i = EuclideanSpace.single i 1 := by
    ext j
    simp [EuclideanSpace.basisFun_apply]
  have h1 : TauCeti.coordinateDeriv [i] f =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [TauCeti.coordinateDeriv_cons, h1, hb]

/-- Pointwise bridge from `IsPlanarHelmholtzOn` to the Euclidean Laplacian `Δ F + c * F = 0`. -/
theorem IsPlanarHelmholtzOn.laplacian_add_eq_zero {c : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn c Ω F)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Δ F w + c * F w = 0 := by
  have hF' := isPlanarHelmholtzOn_iff.mp hF
  have hcw : ContDiffAt ℝ 2 F w := hF'.1.contDiffAt (Ω.isOpen.mem_nhds hw)
  rw [laplacian_eq_sum_coordinateDeriv hcw, Fin.sum_univ_two]
  exact hF'.2 w hw

/-- Every classical $C^2$ planar Helmholtz solution is a weak Helmholtz solution in the sense of
`Elasticity.IsWeakHelmholtzOn`. -/
theorem IsPlanarHelmholtzOn.isWeakHelmholtzOn {c : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn c Ω F) :
    Elasticity.IsWeakHelmholtzOn c Ω F :=
  Elasticity.IsWeakHelmholtzOn.of_contDiffOn (isPlanarHelmholtzOn_iff.mp hF).1
    fun _ hw ↦ hF.laplacian_add_eq_zero hw

/-- **Petrowsky interior real-analyticity** for classical $C^2$ solutions of
`∂₀² F + ∂₁² F + c F = 0` on an open set `Ω ⊆ ℝ²`. -/
theorem IsPlanarHelmholtzOn.analyticOnNhd {c : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn c Ω F) :
    AnalyticOnNhd ℝ F Ω :=
  hF.isWeakHelmholtzOn.analyticOnNhd (isPlanarHelmholtzOn_iff.mp hF).1.continuousOn

/-- Every classical $C^2$ planar Helmholtz solution upgrades automatically to `ContDiffOn ℝ ⊤ F Ω`
(real-analytic, hence $C^\infty$ and $C^k$ for all $k$). -/
theorem IsPlanarHelmholtzOn.contDiffOn_top {c : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn c Ω F) :
    ContDiffOn ℝ ⊤ F Ω :=
  hF.analyticOnNhd.contDiffOn Ω.isOpen.uniqueDiffOn

/-- Every global classical $C^2$ planar Helmholtz solution upgrades automatically to
`ContDiff ℝ ⊤ F`. -/
theorem IsPlanarHelmholtz.contDiff_top {c : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz c F) :
    ContDiff ℝ ⊤ F :=
  contDiffOn_univ.mp (isPlanarHelmholtz_iff.mp hF).contDiffOn_top

private lemma isPlanarHelmholtzOn_zero (c : ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarHelmholtzOn c Ω (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  rw [isPlanarHelmholtzOn_iff]
  refine ⟨contDiffOn_const, fun w _ ↦ ?_⟩
  simp [TauCeti.coordinateDeriv_zero]

/-- Scalar multiples preserve `IsPlanarHelmholtzOn`. -/
theorem IsPlanarHelmholtzOn.smul {c : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn c Ω F) (a : ℝ) :
    IsPlanarHelmholtzOn c Ω (a • F) := by
  have hF' := isPlanarHelmholtzOn_iff.mp hF
  rw [isPlanarHelmholtzOn_iff]
  refine ⟨contDiffOn_const.smul hF'.1, fun w hw ↦ ?_⟩
  simp only [TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul]
  calc a * TauCeti.coordinateDeriv [0, 0] F w + a * TauCeti.coordinateDeriv [1, 1] F w +
        c * (a * F w)
      = a * (TauCeti.coordinateDeriv [0, 0] F w + TauCeti.coordinateDeriv [1, 1] F w +
          c * F w) := by ring
    _ = 0 := by rw [hF'.2 w hw, mul_zero]

private lemma coordinateDeriv_two_add_at {d : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hF₁ : ContDiffAt ℝ 2 F₁ w) (hF₂ : ContDiffAt ℝ 2 F₂ w)
    (i j : Fin d) :
    TauCeti.coordinateDeriv [i, j] (F₁ + F₂) w =
      TauCeti.coordinateDeriv [i, j] F₁ w + TauCeti.coordinateDeriv [i, j] F₂ w := by
  have hev1 : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ F₁ y :=
    (hF₁.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mono fun _ hy ↦
      hy.differentiableAt (by norm_num)
  have hev2 : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ F₂ y :=
    (hF₂.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mono fun _ hy ↦
      hy.differentiableAt (by norm_num)
  have hev : TauCeti.coordinateDeriv [j] (F₁ + F₂) =ᶠ[𝓝 w]
      TauCeti.coordinateDeriv [j] F₁ + TauCeti.coordinateDeriv [j] F₂ := by
    filter_upwards [hev1, hev2] with y hy1 hy2
    rw [Pi.add_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      fderiv_add hy1 hy2, add_apply]
  have h1_eq : TauCeti.coordinateDeriv [j] F₁ =
      fun y ↦ fderiv ℝ F₁ y (EuclideanSpace.single j 1) :=
    funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have h2_eq : TauCeti.coordinateDeriv [j] F₂ =
      fun y ↦ fderiv ℝ F₂ y (EuclideanSpace.single j 1) :=
    funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hd1 : DifferentiableAt ℝ (TauCeti.coordinateDeriv [j] F₁) w := by
    rw [h1_eq]
    exact ((hF₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))
  have hd2 : DifferentiableAt ℝ (TauCeti.coordinateDeriv [j] F₂) w := by
    rw [h2_eq]
    exact ((hF₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))
  rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq, fderiv_add hd1 hd2,
    add_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons]

/-- Sums preserve `IsPlanarHelmholtzOn` at fixed parameter `c`. -/
theorem IsPlanarHelmholtzOn.add {c : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F₁ F₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF₁ : IsPlanarHelmholtzOn c Ω F₁) (hF₂ : IsPlanarHelmholtzOn c Ω F₂) :
    IsPlanarHelmholtzOn c Ω (F₁ + F₂) := by
  have h1' := isPlanarHelmholtzOn_iff.mp hF₁
  have h2' := isPlanarHelmholtzOn_iff.mp hF₂
  rw [isPlanarHelmholtzOn_iff]
  refine ⟨h1'.1.add h2'.1, fun w hw ↦ ?_⟩
  have h1 := h1'.1.contDiffAt (Ω.isOpen.mem_nhds hw)
  have h2 := h2'.1.contDiffAt (Ω.isOpen.mem_nhds hw)
  rw [coordinateDeriv_two_add_at h1 h2 0 0, coordinateDeriv_two_add_at h1 h2 1 1]
  simp only [Pi.add_apply]
  calc TauCeti.coordinateDeriv [0, 0] F₁ w + TauCeti.coordinateDeriv [0, 0] F₂ w +
        (TauCeti.coordinateDeriv [1, 1] F₁ w + TauCeti.coordinateDeriv [1, 1] F₂ w) +
        c * (F₁ w + F₂ w)
      = (TauCeti.coordinateDeriv [0, 0] F₁ w + TauCeti.coordinateDeriv [1, 1] F₁ w + c * F₁ w) +
          (TauCeti.coordinateDeriv [0, 0] F₂ w + TauCeti.coordinateDeriv [1, 1] F₂ w +
            c * F₂ w) := by ring
    _ = 0 := by rw [h1'.2 w hw, h2'.2 w hw, add_zero]

/-- Finite superpositions preserve `IsPlanarHelmholtzOn` at fixed parameter `c`. -/
theorem IsPlanarHelmholtzOn.sum {ι : Type*} {c : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {s : Finset ι} {F : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ∀ i ∈ s, IsPlanarHelmholtzOn c Ω (F i)) :
    IsPlanarHelmholtzOn c Ω (∑ i ∈ s, F i) :=
  Finset.sum_induction F (fun G ↦ IsPlanarHelmholtzOn c Ω G)
    (fun _ _ ha hb ↦ ha.add hb) (isPlanarHelmholtzOn_zero c Ω) hF

end PlanarHelmholtz

/-! ### 2. Explicit Planar Helmholtz Modes -/

section PlanarHelmholtzModes

/-- Explicit planar Helmholtz mode `F(x, y) = sin(c x) + cos(c y)` on `ℝ²` with eigenvalue `c²`. -/
@[expose] def planarHelmholtzSinCos (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (c * w 0) + Real.cos (c * w 1)

/-- Definitional unfolding of `planarHelmholtzSinCos`. -/
theorem planarHelmholtzSinCos_def (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarHelmholtzSinCos c w = Real.sin (c * w 0) + Real.cos (c * w 1) := rfl

/-- Evaluation formula for `planarHelmholtzSinCos`. -/
@[simp, grind =]
theorem planarHelmholtzSinCos_apply (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarHelmholtzSinCos c w = Real.sin (c * w 0) + Real.cos (c * w 1) := rfl

private lemma contDiff_sin_coord (c : ℝ) (j : Fin 2) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * w j)) :=
  Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)

private lemma contDiff_cos_coord (c : ℝ) (j : Fin 2) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * w j)) :=
  Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)

private lemma hasFDerivAt_sin_coord (c : ℝ) (j : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * x j))
      ((c * Real.cos (c * w j)) • EuclideanSpace.proj (𝕜 := ℝ) j) w := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x j)
      (c • EuclideanSpace.proj (𝕜 := ℝ) j) w := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul c
  simpa only [Function.comp_def, smul_smul, mul_comm] using
    (Real.hasDerivAt_sin (c * w j)).comp_hasFDerivAt w h1

private lemma hasFDerivAt_cos_coord (c : ℝ) (j : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * x j))
      ((-(c * Real.sin (c * w j))) • EuclideanSpace.proj (𝕜 := ℝ) j) w := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x j)
      (c • EuclideanSpace.proj (𝕜 := ℝ) j) w := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul c
  simpa only [Function.comp_def, smul_smul, mul_neg, mul_comm] using
    (Real.hasDerivAt_cos (c * w j)).comp_hasFDerivAt w h1

private lemma coordinateDeriv_sin_coord_eq (c : ℝ) (i j : Fin 2) :
    TauCeti.coordinateDeriv [i] (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * w j)) =
      if i = j then fun w ↦ c * Real.cos (c * w j) else fun _ ↦ 0 := by
  ext w
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_sin_coord c j w).fderiv]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

private lemma coordinateDeriv_cos_coord_eq (c : ℝ) (i j : Fin 2) :
    TauCeti.coordinateDeriv [i] (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * w j)) =
      if i = j then fun w ↦ -c * Real.sin (c * w j) else fun _ ↦ 0 := by
  ext w
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_cos_coord c j w).fderiv]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

private lemma coordinateDeriv_two_sin_coord_zero (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.coordinateDeriv [0, 0]
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * x 0)) w =
      -(c ^ 2) * Real.sin (c * w 0) := by
  rw [TauCeti.coordinateDeriv_cons, coordinateDeriv_sin_coord_eq]
  simp only [↓reduceIte]
  have hd : HasDerivAt (fun s ↦ c * Real.cos s) (-c * Real.sin (c * w 0)) (c * w 0) := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos (c * w 0)).const_mul c
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 0)
      (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul c
  have hfd := (hd.comp_hasFDerivAt w hlin).fderiv
  dsimp only [Function.comp_def] at hfd
  rw [hfd, smul_apply, smul_apply, PiLp.proj_apply]
  have hs : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  rw [hs]
  simp only [smul_eq_mul]
  ring

private lemma coordinateDeriv_two_cos_coord_one (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.coordinateDeriv [1, 1]
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * x 1)) w =
      -(c ^ 2) * Real.cos (c * w 1) := by
  rw [TauCeti.coordinateDeriv_cons, coordinateDeriv_cos_coord_eq]
  simp only [↓reduceIte]
  have hd : HasDerivAt (fun s ↦ -c * Real.sin s) (-c * Real.cos (c * w 1)) (c * w 1) :=
    (Real.hasDerivAt_sin (c * w 1)).const_mul (-c)
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 1)
      (c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul c
  have hfd := (hd.comp_hasFDerivAt w hlin).fderiv
  dsimp only [Function.comp_def] at hfd
  rw [hfd, smul_apply, smul_apply, PiLp.proj_apply]
  have hs : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  rw [hs]
  simp only [smul_eq_mul]
  ring

/-- The zonal sine mode `w ↦ sin (c * w 0)` solves the global planar Helmholtz equation
with eigenvalue `c ^ 2`. -/
theorem isPlanarHelmholtz_sin_coord_zero (c : ℝ) :
    IsPlanarHelmholtz (c ^ 2) (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * w 0)) := by
  rw [isPlanarHelmholtz_iff, isPlanarHelmholtzOn_iff]
  refine ⟨(contDiff_sin_coord c 0).contDiffOn, fun w _ ↦ ?_⟩
  have h11 : TauCeti.coordinateDeriv [1, 1]
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * x 0)) w = 0 := by
    rw [TauCeti.coordinateDeriv_cons, coordinateDeriv_sin_coord_eq]
    simp
  rw [coordinateDeriv_two_sin_coord_zero, h11]
  ring

/-- The meridional cosine mode `w ↦ cos (c * w 1)` solves the global planar Helmholtz equation
with eigenvalue `c ^ 2`. -/
theorem isPlanarHelmholtz_cos_coord_one (c : ℝ) :
    IsPlanarHelmholtz (c ^ 2) (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * w 1)) := by
  rw [isPlanarHelmholtz_iff, isPlanarHelmholtzOn_iff]
  refine ⟨(contDiff_cos_coord c 1).contDiffOn, fun w _ ↦ ?_⟩
  have h00 : TauCeti.coordinateDeriv [0, 0]
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * x 1)) w = 0 := by
    rw [TauCeti.coordinateDeriv_cons, coordinateDeriv_cos_coord_eq]
    simp
  rw [h00, coordinateDeriv_two_cos_coord_one]
  ring

/-- The explicit profile `planarHelmholtzSinCos c` solves the global planar Helmholtz equation
with eigenvalue `c ^ 2`. -/
theorem isPlanarHelmholtz_planarHelmholtzSinCos (c : ℝ) :
    IsPlanarHelmholtz (c ^ 2) (planarHelmholtzSinCos c) := by
  have heq : planarHelmholtzSinCos c =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * w 0)) +
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * w 1)) := by
    ext w
    simp [planarHelmholtzSinCos_apply]
  rw [heq, isPlanarHelmholtz_iff]
  exact (isPlanarHelmholtz_iff.mp (isPlanarHelmholtz_sin_coord_zero c)).add
    (isPlanarHelmholtz_iff.mp (isPlanarHelmholtz_cos_coord_one c))

/-- The first zonal coordinate derivative of `planarHelmholtzSinCos c` at `0` equals `c`. -/
theorem coordinateDeriv_zero_planarHelmholtzSinCos_zero (c : ℝ) :
    TauCeti.coordinateDeriv [0] (planarHelmholtzSinCos c) 0 = c := by
  have heq : planarHelmholtzSinCos c =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * w 0)) +
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * w 1)) := by
    ext w
    simp [planarHelmholtzSinCos_apply]
  rw [heq, TauCeti.coordinateDeriv_add [0] (contDiff_sin_coord c 0) (contDiff_cos_coord c 1)]
  simp [coordinateDeriv_sin_coord_eq, coordinateDeriv_cos_coord_eq]

end PlanarHelmholtzModes

end Papers.arxiv_2305_11893
