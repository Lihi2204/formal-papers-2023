module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# Parametric Reduced-Order Models, Pullback Dynamics, and Tangent Gram Equations

Foundational definitions, calculus, tangent spaces, rank-dropping, pullback dynamics, and normal
equations for neural control of parametric solutions to evolution partial differential equations
(`arXiv:2302.00045`, Sections 3.1, 3.2, 3.3.1, and 4.1).

## Main declarations

- **Parametric ROMs, tangent spaces, and FFN rank-dropping**: `paramDirectionalDeriv`,
  `paramSubmanifold`, `paramSubmanifoldLp`, `paramTangentBasisLp`, `paramTangentSpace`,
  `finrank_paramTangentSpace_le`, `splitHiddenParam`, `splitOutputWeight`, `splitOutputBias`,
  `mkSplitParam`, `splitOutputROM`, `partialDeriv_splitOutputROM_hidden_eq_zero`,
  `finrank_paramTangentSpace_splitOutputROM_le`, `finrank_paramTangentSpace_splitOutputROM_lt`,
  `affineLayerOfParams`, `annChainOfParams`, `annChainFeatures`, `ffnROM`,
  `finrank_paramTangentSpace_ffnROM_le`.
- **Evolution IVPs and neural-control pullback**: `IsEvolutionIVPSolution`,
  `IsSolutionOperatorFor`, `IsSolutionOperatorOn`, `hasDerivAt_paramPullback`,
  `isEvolutionIVPSolution_paramPullback`, `isEvolutionIVPSolution_of_exactControlField`.
- **Tangent Gram matrix, load vector, and normal equations**: `gramMatrix`, `loadVector`,
  `rhsEnergy`, `tangentLoss`, `isSymm_gramMatrix`, `posSemidef_gramMatrix`,
  `inner_gramMatrix_toEuclideanLin_self`, `tangentLoss_eq_quadratic`, `hasGradientAt_tangentLoss`,
  `convexOn_tangentLoss`, `hasLipschitzGrad_tangentLoss`,
  `exists_gramMatrix_mulVec_eq_loadVector`, `isMinOn_tangentLoss_univ_iff`,
  `gramMatrix_toEuclideanLin_eq_loadVector_iff_norm_sq_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Section 3.1 (`\label{subsec:model}`, `\eqref{eq:h}`, `\eqref{eq:u_param}`, `\eqref{eq:theta}`,
  `\eqref{eq:M}`) & Remark 3.4: `paramDirectionalDeriv`, `paramSubmanifold`, `paramSubmanifoldLp`,
  `paramTangentBasisLp`, `paramTangentSpace`, `finrank_paramTangentSpace_le`, `splitOutputROM`,
  `partialDeriv_splitOutputROM_hidden_eq_zero`, `finrank_paramTangentSpace_splitOutputROM_le`,
  `finrank_paramTangentSpace_splitOutputROM_lt`, `ffnROM`, `finrank_paramTangentSpace_ffnROM_le`.
- Section 3.2 (`\label{subsec:method}`, `\eqref{eq:pde}`–`\eqref{eq:ode}`):
  `IsEvolutionIVPSolution`, `IsSolutionOperatorFor`, `IsSolutionOperatorOn`,
  `hasDerivAt_paramPullback`, `isEvolutionIVPSolution_paramPullback`,
  `isEvolutionIVPSolution_of_exactControlField`.
- Section 3.3.1 (`\eqref{eq:def-G}`, `\eqref{eq:psi_theta_star}`) & Section 4.1: `gramMatrix`,
  `loadVector`, `rhsEnergy`, `tangentLoss`,
  `tangentLoss_eq_quadratic`, `hasGradientAt_tangentLoss`, `convexOn_tangentLoss`,
  `hasLipschitzGrad_tangentLoss`, `exists_gramMatrix_mulVec_eq_loadVector`,
  `isMinOn_tangentLoss_univ_iff`, `gramMatrix_toEuclideanLin_eq_loadVector_iff_norm_sq_eq_zero`.

## Formalization Notes

In `main.tex` lines 373 and 576, the prose writes
`u(x, t) = 0` for all `x \in \bar{\Omega}` for the homogeneous Dirichlet boundary condition,
whereas lines 577, 1058, 1325, 1447, and 1509 specify that the boundary condition holds on
`\partial \Omega`, formalized here via `frontier Ω` (see `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology


section ParametricROM
variable {m : ℕ} {X : Type*} (u : EuclideanSpace ℝ (Fin m) → X → ℝ)

/-- Parameter directional derivative `∇_θ u(x; θ) · v` of a parametric reduced-order model `u` at
parameter `θ` along direction `v`, evaluated at `x`. -/
def paramDirectionalDeriv (θ v : EuclideanSpace ℝ (Fin m)) (x : X) : ℝ :=
  ⟪spatialGrad (fun θ' ↦ u θ' x) θ, v⟫_ℝ

theorem paramDirectionalDeriv_def (θ v : EuclideanSpace ℝ (Fin m)) :
    paramDirectionalDeriv u θ v = fun x ↦ ⟪spatialGrad (fun θ' ↦ u θ' x) θ, v⟫_ℝ := rfl

@[simp, grind =] theorem paramDirectionalDeriv_apply (θ v : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv u θ v x = ⟪spatialGrad (fun θ' ↦ u θ' x) θ, v⟫_ℝ := rfl

/-- Coordinate expansion `∇_θ u(x; θ) · v = ∑ i, v_i ∂_{θ_i} u(x; θ)`. -/
theorem paramDirectionalDeriv_eq_sum (θ v : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv u θ v x = ∑ i : Fin m, v i * partialDeriv i (fun θ' ↦ u θ' x) θ := by
  rw [paramDirectionalDeriv_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, spatialGrad_apply]

/-- Identification of `paramDirectionalDeriv` with the Fréchet derivative in parameter space. -/
theorem paramDirectionalDeriv_eq_fderiv (θ v : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv u θ v x = fderiv ℝ (fun θ' ↦ u θ' x) θ v := by
  rw [paramDirectionalDeriv_apply, spatialGrad_eq_gradient, inner_gradient_left]

theorem paramDirectionalDeriv_zero_right (θ : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv u θ 0 x = 0 := by rw [paramDirectionalDeriv_apply, inner_zero_right]

theorem paramDirectionalDeriv_add_right (θ v₁ v₂ : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv u θ (v₁ + v₂) x =
      paramDirectionalDeriv u θ v₁ x + paramDirectionalDeriv u θ v₂ x := by
  simp only [paramDirectionalDeriv_apply, inner_add_right]

theorem paramDirectionalDeriv_sub_right (θ v₁ v₂ : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv u θ (v₁ - v₂) x =
      paramDirectionalDeriv u θ v₁ x - paramDirectionalDeriv u θ v₂ x := by
  simp only [paramDirectionalDeriv_apply, inner_sub_right]

theorem paramDirectionalDeriv_neg_right (θ v : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv u θ (-v) x = -paramDirectionalDeriv u θ v x := by
  simp only [paramDirectionalDeriv_apply, inner_neg_right]

theorem paramDirectionalDeriv_smul_right (θ : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (x : X) :
    paramDirectionalDeriv u θ (c • v) x = c * paramDirectionalDeriv u θ v x := by
  simp only [paramDirectionalDeriv_apply, real_inner_smul_right]

/-- Parameter submanifold `{u_θ : X → ℝ | θ ∈ Θ}` induced by `u` over `Θ`. -/
def paramSubmanifold (Θ : Set (EuclideanSpace ℝ (Fin m))) : Set (X → ℝ) := u '' Θ

theorem paramSubmanifold_def (Θ : Set (EuclideanSpace ℝ (Fin m))) :
    paramSubmanifold u Θ = u '' Θ := rfl

@[simp, grind =] theorem mem_paramSubmanifold_iff (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (f : X → ℝ) : f ∈ paramSubmanifold u Θ ↔ ∃ θ ∈ Θ, u θ = f := Iff.rfl
end ParametricROM

section TangentSpaceLp
variable {m : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

section SubmanifoldLp
variable (μ : Measure X) (u : EuclideanSpace ℝ (Fin m) → X → ℝ)
  (Θ : Set (EuclideanSpace ℝ (Fin m))) (hu : ∀ θ ∈ Θ, MemLp (u θ) 2 μ)

/-- Realization of the parameter submanifold in `Lp ℝ 2 μ`. -/
def paramSubmanifoldLp : Set (Lp ℝ 2 μ) :=
  {f : Lp ℝ 2 μ | ∃ θ : EuclideanSpace ℝ (Fin m), ∃ hθ : θ ∈ Θ, (hu θ hθ).toLp (u θ) = f}

theorem paramSubmanifoldLp_def : paramSubmanifoldLp μ u Θ hu =
    {f : Lp ℝ 2 μ | ∃ θ, ∃ hθ : θ ∈ Θ, (hu θ hθ).toLp (u θ) = f} := rfl

@[simp, grind =]
theorem mem_paramSubmanifoldLp_iff (f : Lp ℝ 2 μ) : f ∈ paramSubmanifoldLp μ u Θ hu ↔
    ∃ θ : EuclideanSpace ℝ (Fin m), ∃ hθ : θ ∈ Θ, (hu θ hθ).toLp (u θ) = f := Iff.rfl
end SubmanifoldLp

section TangentBasis
variable (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (θ : EuclideanSpace ℝ (Fin m))
  (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)

/-- The `i`-th parameter partial derivative `∂_{θ_i} u_θ` lifted to `Lp ℝ 2 μ`. -/
def paramTangentBasisLp (i : Fin m) : Lp ℝ 2 μ :=
  (hgrad i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ)

theorem paramTangentBasisLp_def (i : Fin m) : paramTangentBasisLp u θ hgrad i =
    (hgrad i).toLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) := rfl

theorem coeFn_paramTangentBasisLp (i : Fin m) :
    ⇑(paramTangentBasisLp u θ hgrad i) =ᵐ[μ] fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ :=
  MemLp.coeFn_toLp (hgrad i)

/-- Tangent subspace `T_{u_θ} 𝓜 = span {∂_{θ_1} u_θ, ..., ∂_{θ_m} u_θ}` in `Lp ℝ 2 μ`. -/
def paramTangentSpace : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (Set.range (paramTangentBasisLp u θ hgrad))

theorem paramTangentSpace_def : paramTangentSpace u θ hgrad =
    Submodule.span ℝ (Set.range (paramTangentBasisLp u θ hgrad)) := rfl

instance instFiniteDimensionalParamTangentSpace :
    FiniteDimensional ℝ (paramTangentSpace u θ hgrad) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range _)

/-- Dimension bound `dim(T_{u_θ} 𝓜) ≤ m` on the `L^2(μ)` tangent space at `θ`. -/
theorem finrank_paramTangentSpace_le : Module.finrank ℝ (paramTangentSpace u θ hgrad) ≤ m := by
  classical
  rw [paramTangentSpace_def]
  exact (finrank_span_le_card (R := ℝ) (Set.range (paramTangentBasisLp u θ hgrad))).trans
    (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
end TangentBasis

section TangentDerivLp
variable {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {θ : EuclideanSpace ℝ (Fin m)}

/-- If every coordinate parameter derivative lies in `L^2(μ)`, then `paramDirectionalDeriv u θ v`
lies in `L^2(μ)` for every direction `v`. -/
theorem memLp_paramDirectionalDeriv
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (v : EuclideanSpace ℝ (Fin m)) : MemLp (paramDirectionalDeriv u θ v) 2 μ := by
  rw [funext (paramDirectionalDeriv_eq_sum u θ v)]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (hgrad i).const_mul (v i)

/-- In `Lp ℝ 2 μ`, `paramDirectionalDeriv u θ v` equals
`∑ i, v i • paramTangentBasisLp u θ hgrad i`. -/
theorem toLp_paramDirectionalDeriv_eq_sum
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (memLp_paramDirectionalDeriv hgrad v).toLp (paramDirectionalDeriv u θ v) =
      ∑ i : Fin m, v i • paramTangentBasisLp u θ hgrad i := by
  rw [Lp.ext_iff]
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin m,
      ⇑(v i • paramTangentBasisLp u θ hgrad i) x = v i * partialDeriv i (fun θ' ↦ u θ' x) θ := by
    rw [ae_all_iff]; intro i
    filter_upwards [Lp.coeFn_smul (v i) (paramTangentBasisLp u θ hgrad i),
      coeFn_paramTangentBasisLp u θ hgrad i] with x hx1 hx2
    simp only [Pi.smul_apply, smul_eq_mul] at hx1; rw [hx1, hx2]
  filter_upwards [MemLp.coeFn_toLp (memLp_paramDirectionalDeriv hgrad v),
    Lp.coeFn_finsetSum Finset.univ (fun i ↦ v i • paramTangentBasisLp u θ hgrad i), hall] with
    x hx1 hx2 hx3
  simp only [hx1, hx2, Finset.sum_apply, hx3, paramDirectionalDeriv_eq_sum]

/-- Every directional derivative `paramDirectionalDeriv u θ v` belongs to `paramTangentSpace`. -/
theorem toLp_paramDirectionalDeriv_mem_paramTangentSpace
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (memLp_paramDirectionalDeriv hgrad v).toLp (paramDirectionalDeriv u θ v) ∈
      paramTangentSpace u θ hgrad := by
  rw [toLp_paramDirectionalDeriv_eq_sum hgrad v, paramTangentSpace_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Exact vector-representation characterization of `paramTangentSpace`. -/
theorem mem_paramTangentSpace_iff_exists_vec
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (f : Lp ℝ 2 μ) :
    f ∈ paramTangentSpace u θ hgrad ↔ ∃ v : EuclideanSpace ℝ (Fin m),
      (memLp_paramDirectionalDeriv hgrad v).toLp (paramDirectionalDeriv u θ v) = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ toLp_paramDirectionalDeriv_mem_paramTangentSpace hgrad v⟩
  rw [paramTangentSpace_def, Submodule.mem_span_range_iff_exists_fun ℝ] at hf
  obtain ⟨c, rfl⟩ := hf
  exact ⟨(WithLp.equiv 2 (Fin m → ℝ)).symm c, toLp_paramDirectionalDeriv_eq_sum hgrad _⟩
end TangentDerivLp
end TangentSpaceLp

/-! #### Split-Output Reduced-Order Models and Feedforward Rank-Dropping -/

section SplitOutputRankDropping
variable {m_hid d_L : ℕ} {X : Type*}

section SplitCoords
variable (θ : EuclideanSpace ℝ (Fin (m_hid + d_L + 1)))

/-- Hidden-layer parameter slice `η ∈ ℝ^{m_hid}` from the first `m_hid` coordinates of `θ`. -/
def splitHiddenParam : EuclideanSpace ℝ (Fin m_hid) :=
  (WithLp.equiv 2 (Fin m_hid → ℝ)).symm fun i ↦ θ (Fin.castAdd (d_L + 1) i)

theorem splitHiddenParam_def : splitHiddenParam θ =
    (WithLp.equiv 2 (Fin m_hid → ℝ)).symm fun i ↦ θ (Fin.castAdd (d_L + 1) i) := rfl

@[simp, grind =]
theorem splitHiddenParam_apply (i : Fin m_hid) :
    splitHiddenParam θ i = θ (Fin.castAdd (d_L + 1) i) := rfl

/-- Linear output weight slice `w ∈ ℝ^{d_L}` from coordinates `m_hid .. m_hid + d_L - 1` of `θ`. -/
def splitOutputWeight : EuclideanSpace ℝ (Fin d_L) :=
  (WithLp.equiv 2 (Fin d_L → ℝ)).symm fun j ↦ θ (Fin.castAdd 1 (Fin.natAdd m_hid j))

theorem splitOutputWeight_def : splitOutputWeight θ =
    (WithLp.equiv 2 (Fin d_L → ℝ)).symm fun j ↦ θ (Fin.castAdd 1 (Fin.natAdd m_hid j)) := rfl

@[simp, grind =]
theorem splitOutputWeight_apply (j : Fin d_L) :
    splitOutputWeight θ j = θ (Fin.castAdd 1 (Fin.natAdd m_hid j)) := rfl

/-- Scalar output bias `b ∈ ℝ` from the last coordinate of `θ ∈ ℝ^{m_hid + d_L + 1}`. -/
def splitOutputBias : ℝ := θ (Fin.last (m_hid + d_L))

theorem splitOutputBias_def : splitOutputBias θ = θ (Fin.last (m_hid + d_L)) := rfl
end SplitCoords

section SplitMk
variable (η : EuclideanSpace ℝ (Fin m_hid)) (w : EuclideanSpace ℝ (Fin d_L)) (b : ℝ)

/-- Assemble hidden parameters `η`, linear output weights `w`, and scalar bias `b` into `θ`. -/
def mkSplitParam : EuclideanSpace ℝ (Fin (m_hid + d_L + 1)) :=
  (WithLp.equiv 2 (Fin (m_hid + d_L + 1) → ℝ)).symm fun k ↦
    if hk : k.1 < m_hid then η ⟨k.1, hk⟩
    else if hk' : k.1 < m_hid + d_L then w ⟨k.1 - m_hid, by omega⟩ else b

theorem mkSplitParam_def : mkSplitParam η w b = (WithLp.equiv 2 (Fin (m_hid + d_L + 1) → ℝ)).symm
    fun k ↦ if hk : k.1 < m_hid then η ⟨k.1, hk⟩
      else if hk' : k.1 < m_hid + d_L then w ⟨k.1 - m_hid, by omega⟩ else b := rfl

@[simp, grind =] theorem splitHiddenParam_mkSplitParam :
    splitHiddenParam (mkSplitParam η w b) = η := by
  ext i; simp [splitHiddenParam_apply, mkSplitParam_def, i.2]

@[simp, grind =] theorem splitOutputWeight_mkSplitParam :
    splitOutputWeight (mkSplitParam η w b) = w := by
  ext j; simp [splitOutputWeight_apply, mkSplitParam_def]

@[simp, grind =] theorem splitOutputBias_mkSplitParam :
    splitOutputBias (mkSplitParam η w b) = b := by
  simp [splitOutputBias_def, mkSplitParam_def]
end SplitMk

/-- Split-output neural reduced-order model `u_θ(x) = ⟪w, h(η)(x)⟫_ℝ + b`. -/
def splitOutputROM (h : EuclideanSpace ℝ (Fin m_hid) → X → EuclideanSpace ℝ (Fin d_L))
    (θ : EuclideanSpace ℝ (Fin (m_hid + d_L + 1))) (x : X) : ℝ :=
  ⟪splitOutputWeight θ, h (splitHiddenParam θ) x⟫_ℝ + splitOutputBias θ

theorem splitOutputROM_def (h : EuclideanSpace ℝ (Fin m_hid) → X → EuclideanSpace ℝ (Fin d_L)) :
    splitOutputROM h =
      fun θ x ↦ ⟪splitOutputWeight θ, h (splitHiddenParam θ) x⟫_ℝ + splitOutputBias θ := rfl

@[simp, grind =]
theorem splitOutputROM_apply (h : EuclideanSpace ℝ (Fin m_hid) → X → EuclideanSpace ℝ (Fin d_L))
    (θ : EuclideanSpace ℝ (Fin (m_hid + d_L + 1))) (x : X) : splitOutputROM h θ x =
      ⟪splitOutputWeight θ, h (splitHiddenParam θ) x⟫_ℝ + splitOutputBias θ := rfl

/-- Smoothness of `splitOutputROM` in `θ` when `η ↦ h η x` is `ContDiff ℝ k`. -/
theorem contDiff_splitOutputROM_param {k : WithTop ℕ∞}
    {h : EuclideanSpace ℝ (Fin m_hid) → X → EuclideanSpace ℝ (Fin d_L)} {x : X}
    (hh : ContDiff ℝ k (fun η ↦ h η x)) : ContDiff ℝ k (fun θ ↦ splitOutputROM h θ x) := by
  have hhid : ContDiff ℝ k (splitHiddenParam (m_hid := m_hid) (d_L := d_L)) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd (d_L + 1) i)).contDiff)
  have hw : ContDiff ℝ k (splitOutputWeight (m_hid := m_hid) (d_L := d_L)) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.contDiff.comp (contDiff_pi.mpr fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 1 (Fin.natAdd m_hid j))).contDiff)
  have hb : ContDiff ℝ k (splitOutputBias (m_hid := m_hid) (d_L := d_L)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (m_hid + d_L))).contDiff
  exact (hw.inner ℝ (hh.comp hhid)).add hb

/-- **Feedforward hidden-derivative vanishing at `w = 0`**: when `splitOutputWeight θ = 0`, all
`m_hid` hidden-parameter partial derivatives of `splitOutputROM h` vanish identically across `X`. -/
theorem partialDeriv_splitOutputROM_hidden_eq_zero
    (h : EuclideanSpace ℝ (Fin m_hid) → X → EuclideanSpace ℝ (Fin d_L))
    {θ : EuclideanSpace ℝ (Fin (m_hid + d_L + 1))} (hw : splitOutputWeight θ = 0)
    (i : Fin m_hid) (x : X) :
    partialDeriv (Fin.castAdd (d_L + 1) i) (fun θ' ↦ splitOutputROM h θ' x) θ = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (fun θ' ↦ splitOutputROM h θ' x) θ
  · let e : EuclideanSpace ℝ (Fin (m_hid + d_L + 1)) :=
      EuclideanSpace.single (Fin.castAdd (d_L + 1) i) 1
    have hline : HasDerivAt (fun t : ℝ ↦ θ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
    have hf0 : HasFDerivAt (fun θ' ↦ splitOutputROM h θ' x)
        (fderiv ℝ (fun θ' ↦ splitOutputROM h θ' x) θ) (θ + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ splitOutputROM h (θ + t • e) x)
        (partialDeriv (Fin.castAdd (d_L + 1) i) (fun θ' ↦ splitOutputROM h θ' x) θ) 0 := by
      rw [partialDeriv_apply]; exact hf0.comp_hasDerivAt (0 : ℝ) hline
    have hconst_eq : (fun t : ℝ ↦ splitOutputROM h (θ + t • e) x) =
        fun _ : ℝ ↦ splitOutputBias θ := by
      ext t
      have hw_t : splitOutputWeight (θ + t • e) = 0 := by
        ext j
        have hne : Fin.castAdd 1 (Fin.natAdd m_hid j) ≠ Fin.castAdd (d_L + 1) i := by
          intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
        have hj0 : θ (Fin.castAdd 1 (Fin.natAdd m_hid j)) = 0 := by
          simpa [splitOutputWeight_apply] using congrFun (congrArg WithLp.ofLp hw) j
        simp [splitOutputWeight_apply, e, EuclideanSpace.single, hne, hj0]
      have hb_t : splitOutputBias (θ + t • e) = splitOutputBias θ := by
        have hne : Fin.last (m_hid + d_L) ≠ Fin.castAdd (d_L + 1) i := by
          intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
        simp [splitOutputBias_def, e, EuclideanSpace.single, hne]
      rw [splitOutputROM_apply, hw_t, inner_zero_left, zero_add, hb_t]
    rw [hconst_eq] at hcomp; exact hcomp.unique (hasDerivAt_const (0 : ℝ) (splitOutputBias θ))
  · rw [partialDeriv_apply]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (m_hid + d_L + 1)) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single (Fin.castAdd (d_L + 1) i) 1))
      (fderiv_zero_of_not_differentiableAt hdiff)

/-- **Feedforward tangent rank-dropping bound**: when `splitOutputWeight θ = 0`, the `L^2(μ)`
tangent space of `splitOutputROM h` at `θ` has dimension at most `d_L + 1`. -/
theorem finrank_paramTangentSpace_splitOutputROM_le [MeasurableSpace X] {μ : Measure X}
    (h : EuclideanSpace ℝ (Fin m_hid) → X → EuclideanSpace ℝ (Fin d_L))
    {θ : EuclideanSpace ℝ (Fin (m_hid + d_L + 1))} (hw : splitOutputWeight θ = 0)
    (hgrad : ∀ k : Fin (m_hid + d_L + 1),
      MemLp (fun x ↦ partialDeriv k (fun θ' ↦ splitOutputROM h θ' x) θ) 2 μ) :
    Module.finrank ℝ (paramTangentSpace (splitOutputROM h) θ hgrad) ≤ d_L + 1 := by
  classical
  let tailBasis : Fin (d_L + 1) → Lp ℝ 2 μ := fun j ↦
    paramTangentBasisLp (splitOutputROM h) θ hgrad (Fin.natAdd m_hid j)
  have hle : paramTangentSpace (splitOutputROM h) θ hgrad ≤
      Submodule.span ℝ (Set.range tailBasis) := by
    rw [paramTangentSpace_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩
    by_cases hk : k.1 < m_hid
    · have hk_eq : k = Fin.castAdd (d_L + 1) ⟨k.1, hk⟩ := by ext; rfl
      have hzero : paramTangentBasisLp (splitOutputROM h) θ hgrad k = 0 := by
        rw [hk_eq, Lp.ext_iff]
        filter_upwards [coeFn_paramTangentBasisLp (splitOutputROM h) θ hgrad
          (Fin.castAdd (d_L + 1) ⟨k.1, hk⟩), Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2
        rw [hx1, hx2, Pi.zero_apply]
        exact partialDeriv_splitOutputROM_hidden_eq_zero h hw ⟨k.1, hk⟩ x
      rw [hzero]; exact Submodule.zero_mem _
    · push Not at hk; let j : Fin (d_L + 1) := ⟨k.1 - m_hid, by omega⟩
      have hk_eq : k = Fin.natAdd m_hid j := by ext; simp [j]; omega
      rw [hk_eq]; exact Submodule.subset_span ⟨j, rfl⟩
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range tailBasis)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range tailBasis)
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_le_card (R := ℝ) (Set.range tailBasis)).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)))

/-- **Strict feedforward rank-dropping**: when `0 < m_hid` and `splitOutputWeight θ = 0`, the
tangent space has dimension strictly smaller than `m_hid + d_L + 1`. -/
theorem finrank_paramTangentSpace_splitOutputROM_lt [MeasurableSpace X] {μ : Measure X}
    (h : EuclideanSpace ℝ (Fin m_hid) → X → EuclideanSpace ℝ (Fin d_L)) (hm : 0 < m_hid)
    {θ : EuclideanSpace ℝ (Fin (m_hid + d_L + 1))} (hw : splitOutputWeight θ = 0)
    (hgrad : ∀ k : Fin (m_hid + d_L + 1),
      MemLp (fun x ↦ partialDeriv k (fun θ' ↦ splitOutputROM h θ' x) θ) 2 μ) :
    Module.finrank ℝ (paramTangentSpace (splitOutputROM h) θ hgrad) < m_hid + d_L + 1 :=
  (finrank_paramTangentSpace_splitOutputROM_le h hw hgrad).trans_lt (by omega)
end SplitOutputRankDropping

section ANNChainROM
/-- Unpack a flat parameter vector in `Fin (n * (m + 1)) → ℝ` into `NeuralNetwork.AffineLayer`. -/
def affineLayerOfParams (m n : ℕ) (η : Fin (n * (m + 1)) → ℝ) :
    NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ η ⟨(finProdFinEquiv (i, j)).1, (finProdFinEquiv (i, j)).2.trans_le
    (by rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_add_right _ _)⟩
  bias := fun i ↦ η ⟨n * m + i.1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

theorem affineLayerOfParams_def (m n : ℕ) (η : Fin (n * (m + 1)) → ℝ) :
    affineLayerOfParams m n η =
      { weight := Matrix.of fun i j ↦
          η ⟨(finProdFinEquiv (i, j)).1, (finProdFinEquiv (i, j)).2.trans_le
            (by rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_add_right _ _)⟩
        bias := fun i ↦ η ⟨n * m + i.1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩ } := rfl

/-- Populate an `ANNChain` architecture template `arch` with flat parameters `η`. -/
def annChainOfParams : {m n : ℕ} → (arch : NeuralNetwork.ANNChain m n) →
    (Fin arch.paramCount → ℝ) → NeuralNetwork.ANNChain m n
  | m, n, .single _, η => .single (affineLayerOfParams m n η)
  | m, _, .cons (k := k) head tail, η =>
    .cons (affineLayerOfParams m k fun i ↦ η (Fin.castAdd tail.paramCount i))
      (annChainOfParams tail fun j ↦ η (Fin.natAdd head.paramCount j))

@[simp, grind =] theorem annChainOfParams_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (η : Fin (NeuralNetwork.ANNChain.single L).paramCount → ℝ) :
    annChainOfParams (.single L) η = .single (affineLayerOfParams m n η) := rfl

@[simp, grind =] theorem annChainOfParams_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n)
    (η : Fin (NeuralNetwork.ANNChain.cons head tail).paramCount → ℝ) :
    annChainOfParams (.cons head tail) η =
      .cons (affineLayerOfParams m k fun i ↦ η (Fin.castAdd tail.paramCount i))
        (annChainOfParams tail fun j ↦ η (Fin.natAdd head.paramCount j)) := rfl

section ANNFeatures
variable {d d_L : ℕ} (arch : NeuralNetwork.ANNChain d d_L) (σ : ℝ → ℝ)

/-- Hidden-layer feature map `z_L(x; η)` realized by `annChainOfParams arch η` and `σ`. -/
def annChainFeatures (η : EuclideanSpace ℝ (Fin arch.paramCount)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d_L) :=
  (WithLp.equiv 2 (Fin d_L → ℝ)).symm (NeuralNetwork.multidimAct σ
    ((annChainOfParams arch (WithLp.ofLp η)).realize σ (WithLp.ofLp x)))

theorem annChainFeatures_def : annChainFeatures arch σ = fun η x ↦
    (WithLp.equiv 2 (Fin d_L → ℝ)).symm (NeuralNetwork.multidimAct σ
      ((annChainOfParams arch (WithLp.ofLp η)).realize σ (WithLp.ofLp x))) := rfl

/-- Feedforward neural reduced-order model `u_θ(x) = w^⊤ z_L(x; η) + b` on an `ANNChain`. -/
def ffnROM : EuclideanSpace ℝ (Fin (arch.paramCount + d_L + 1)) → EuclideanSpace ℝ (Fin d) → ℝ :=
  splitOutputROM (annChainFeatures arch σ)

theorem ffnROM_def : ffnROM arch σ = splitOutputROM (annChainFeatures arch σ) := rfl

@[simp, grind =] theorem ffnROM_apply
    (θ : EuclideanSpace ℝ (Fin (arch.paramCount + d_L + 1))) (x : EuclideanSpace ℝ (Fin d)) :
    ffnROM arch σ θ x = ⟪splitOutputWeight θ, annChainFeatures arch σ (splitHiddenParam θ) x⟫_ℝ +
      splitOutputBias θ := rfl

/-- Rank-dropping theorem instantiated on a genuine `NeuralNetwork.ANNChain`. -/
theorem finrank_paramTangentSpace_ffnROM_le {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin (arch.paramCount + d_L + 1))} (hw : splitOutputWeight θ = 0)
    (hgrad : ∀ k : Fin (arch.paramCount + d_L + 1),
      MemLp (fun x ↦ partialDeriv k (fun θ' ↦ ffnROM arch σ θ' x) θ) 2 μ) :
    (∀ i : Fin arch.paramCount, ∀ x : EuclideanSpace ℝ (Fin d),
        partialDeriv (Fin.castAdd (d_L + 1) i) (fun θ' ↦ ffnROM arch σ θ' x) θ = 0) ∧
      Module.finrank ℝ (paramTangentSpace (ffnROM arch σ) θ hgrad) ≤ d_L + 1 ∧
      (0 < arch.paramCount →
        Module.finrank ℝ (paramTangentSpace (ffnROM arch σ) θ hgrad) <
          arch.paramCount + d_L + 1) :=
  ⟨partialDeriv_splitOutputROM_hidden_eq_zero (annChainFeatures arch σ) hw,
    finrank_paramTangentSpace_splitOutputROM_le (annChainFeatures arch σ) hw hgrad,
    fun hpos ↦ finrank_paramTangentSpace_splitOutputROM_lt (annChainFeatures arch σ) hpos hw hgrad⟩
end ANNFeatures
end ANNChainROM

/-! ### 2. Evolution PDE Initial Value Problem and Exact Neural-Control Pullback -/

section EvolutionPullback
variable {X : Type*} [TopologicalSpace X]

section EvolutionPreds
variable (F : (X → ℝ) → X → ℝ) (Ω : Set X) (T : ℝ) (g : X → ℝ)

/-- Classical solution predicate for `∂_t u = F(u)` on `(0, T) × Ω` with initial datum `g` on
`closure Ω` and homogeneous Dirichlet boundary condition on `[0, T] × frontier Ω`. -/
def IsEvolutionIVPSolution (u_sol : ℝ → X → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ u_sol s x) (F (u_sol t) x) t) ∧
    (∀ x ∈ closure Ω, u_sol 0 x = g x) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier Ω, u_sol t x = 0

theorem isEvolutionIVPSolution_def (u_sol : ℝ → X → ℝ) :
    IsEvolutionIVPSolution F Ω T g u_sol =
      ((∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ u_sol s x) (F (u_sol t) x) t) ∧
        (∀ x ∈ closure Ω, u_sol 0 x = g x) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier Ω, u_sol t x = 0) := rfl

@[simp, grind =]
theorem isEvolutionIVPSolution_iff {F : (X → ℝ) → X → ℝ} {Ω : Set X} {T : ℝ} {g : X → ℝ}
    {u_sol : ℝ → X → ℝ} : IsEvolutionIVPSolution F Ω T g u_sol ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ u_sol s x) (F (u_sol t) x) t) ∧
        (∀ x ∈ closure Ω, u_sol 0 x = g x) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier Ω, u_sol t x = 0 := Iff.rfl

/-- Boundary trace compatibility: for `0 ≤ T`, `g` vanishes on `frontier Ω`. -/
theorem IsEvolutionIVPSolution.init_eq_zero_on_frontier {F : (X → ℝ) → X → ℝ} {Ω : Set X}
    {T : ℝ} {g : X → ℝ} {u_sol : ℝ → X → ℝ} (hsol : IsEvolutionIVPSolution F Ω T g u_sol)
    (hT : 0 ≤ T) {x : X} (hx : x ∈ frontier Ω) : g x = 0 := by
  rw [← hsol.2.1 x hx.1]; exact hsol.2.2 0 ⟨le_rfl, hT⟩ x hx

/-- Solution-operator relation `S_F(g) = u^g` at initial datum `g`. -/
def IsSolutionOperatorFor (S_F : (X → ℝ) → ℝ → X → ℝ) : Prop :=
  IsEvolutionIVPSolution F Ω T g (S_F g)

theorem isSolutionOperatorFor_def (S_F : (X → ℝ) → ℝ → X → ℝ) :
    IsSolutionOperatorFor F Ω T g S_F = IsEvolutionIVPSolution F Ω T g (S_F g) := rfl

@[simp, grind =]
theorem isSolutionOperatorFor_iff {F : (X → ℝ) → X → ℝ} {Ω : Set X} {T : ℝ} {g : X → ℝ}
    {S_F : (X → ℝ) → ℝ → X → ℝ} : IsSolutionOperatorFor F Ω T g S_F ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ S_F g s x) (F (S_F g t) x) t) ∧
        (∀ x ∈ closure Ω, S_F g 0 x = g x) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x ∈ frontier Ω, S_F g t x = 0 := Iff.rfl

/-- Solution-operator relation across a family `𝒢` of initial conditions. -/
def IsSolutionOperatorOn (𝒢 : Set (X → ℝ)) (S_F : (X → ℝ) → ℝ → X → ℝ) : Prop :=
  ∀ g ∈ 𝒢, IsSolutionOperatorFor F Ω T g S_F

theorem isSolutionOperatorOn_def (𝒢 : Set (X → ℝ)) (S_F : (X → ℝ) → ℝ → X → ℝ) :
    IsSolutionOperatorOn F Ω T 𝒢 S_F = ∀ g ∈ 𝒢, IsSolutionOperatorFor F Ω T g S_F := rfl

@[simp, grind =]
theorem isSolutionOperatorOn_iff {F : (X → ℝ) → X → ℝ} {Ω : Set X} {T : ℝ} {𝒢 : Set (X → ℝ)}
    {S_F : (X → ℝ) → ℝ → X → ℝ} :
    IsSolutionOperatorOn F Ω T 𝒢 S_F ↔ ∀ g ∈ 𝒢, IsEvolutionIVPSolution F Ω T g (S_F g) := Iff.rfl
end EvolutionPreds

/-- Parameter-trajectory chain rule `∂_t (u_{θ(t)}(x)) = ∇_θ u(x; θ(t)) · θ'(t)`. -/
theorem hasDerivAt_paramPullback {m : ℕ} {Y : Type*}
    {u : EuclideanSpace ℝ (Fin m) → Y → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {t : ℝ} {x : Y}
    (hθ : HasDerivAt θ v t) (hu : DifferentiableAt ℝ (fun θ' ↦ u θ' x) (θ t)) :
    HasDerivAt (fun s ↦ u (θ s) x) (paramDirectionalDeriv u (θ t) v x) t := by
  rw [paramDirectionalDeriv_eq_fderiv]; exact hu.hasFDerivAt.comp_hasDerivAt t hθ

/-- **Exact neural-control pullback theorem**: an ODE trajectory `θ'(t) = V(θ(t))` satisfying the
tangent PDE identity `∇_θ u_{θ(t)} · V(θ(t)) = F(u_{θ(t)})` pulls back to an exact evolution IVP
solution `(t, x) ↦ u (θ t) x`. -/
theorem isEvolutionIVPSolution_paramPullback {m : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ → EuclideanSpace ℝ (Fin m)} {Ω : Set X} {T : ℝ} {g : X → ℝ}
    (hθ_mem : ∀ t ∈ Set.Icc 0 T, θ t ∈ Θ) (hθ_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt θ (V (θ t)) t)
    (hu_pde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun θ' ↦ u θ' x) (θ t) ∧
      paramDirectionalDeriv u (θ t) (V (θ t)) x = F (u (θ t)) x)
    (hinit : ∀ x ∈ closure Ω, u (θ 0) x = g x) (hbdy : ∀ θ' ∈ Θ, ∀ x ∈ frontier Ω, u θ' x = 0) :
    IsEvolutionIVPSolution F Ω T g (fun t x ↦ u (θ t) x) := by
  refine ⟨fun t ht x hx ↦ ?_, hinit, fun t ht x hx ↦ hbdy (θ t) (hθ_mem t ht) x hx⟩
  obtain ⟨hdiff, htan⟩ := hu_pde t ht x hx
  exact htan ▸ hasDerivAt_paramPullback (hθ_ode t ht) hdiff

/-- Pullback corollary when `V` satisfies `∇_θ u_{θ'} · V(θ') = F(u_{θ'})` globally on `Θ`. -/
theorem isEvolutionIVPSolution_of_exactControlField {m : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))} {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {θ : ℝ → EuclideanSpace ℝ (Fin m)} {Ω : Set X} {T : ℝ} {g : X → ℝ}
    (hV : ∀ θ' ∈ Θ, ∀ x ∈ Ω, DifferentiableAt ℝ (fun ζ ↦ u ζ x) θ' ∧
      paramDirectionalDeriv u θ' (V θ') x = F (u θ') x)
    (hθ_mem : ∀ t ∈ Set.Icc 0 T, θ t ∈ Θ) (hθ_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt θ (V (θ t)) t)
    (hinit : ∀ x ∈ closure Ω, u (θ 0) x = g x) (hbdy : ∀ θ' ∈ Θ, ∀ x ∈ frontier Ω, u θ' x = 0) :
    IsEvolutionIVPSolution F Ω T g (fun t x ↦ u (θ t) x) :=
  isEvolutionIVPSolution_paramPullback hθ_mem hθ_ode
    (fun t ht x hx ↦ hV (θ t) (hθ_mem t ⟨ht.1.le, ht.2.le⟩) x hx) hinit hbdy
end EvolutionPullback

/-! ### 3. Tangent Gram Matrix, Load Vector, Quadratic Loss, Normal Equations, and Losses -/

section GramAndQuadraticLoss
variable {m : ℕ} {X : Type*} [MeasurableSpace X]

section GramDefs
variable (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (μ : Measure X)
  (θ : EuclideanSpace ℝ (Fin m))

/-- Parameter-tangent Gram matrix `G_{ij}(θ) = ∫ ∂_{θ_i} u_θ(x) ∂_{θ_j} u_θ(x) dμ(x)`. -/
def gramMatrix : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, partialDeriv i (fun θ' ↦ u θ' x) θ * partialDeriv j (fun θ' ↦ u θ' x) θ ∂μ

theorem gramMatrix_def : gramMatrix u μ θ = Matrix.of fun i j ↦
    ∫ x, partialDeriv i (fun θ' ↦ u θ' x) θ * partialDeriv j (fun θ' ↦ u θ' x) θ ∂μ := rfl

@[simp, grind =]
theorem gramMatrix_apply (i j : Fin m) : gramMatrix u μ θ i j =
    ∫ x, partialDeriv i (fun θ' ↦ u θ' x) θ * partialDeriv j (fun θ' ↦ u θ' x) θ ∂μ := rfl

/-- Parameter-tangent load vector `p_i(θ) = ∫ ∂_{θ_i} u_θ(x) F(u_θ)(x) dμ(x)`. -/
def loadVector : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ ∫ x, partialDeriv i (fun θ' ↦ u θ' x) θ * F (u θ) x ∂μ

theorem loadVector_def : loadVector u F μ θ = (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦
    ∫ x, partialDeriv i (fun θ' ↦ u θ' x) θ * F (u θ) x ∂μ := rfl

@[simp, grind =]
theorem loadVector_apply (i : Fin m) :
    loadVector u F μ θ i = ∫ x, partialDeriv i (fun θ' ↦ u θ' x) θ * F (u θ) x ∂μ := rfl

/-- Squared `L^2(μ)` energy `q(θ) = ∫ (F(u_θ)(x))^2 dμ(x)` of the PDE right-hand side. -/
def rhsEnergy : ℝ := ∫ x, (F (u θ) x) ^ 2 ∂μ

theorem rhsEnergy_def : rhsEnergy u F μ θ = ∫ x, (F (u θ) x) ^ 2 ∂μ := rfl

theorem rhsEnergy_nonneg : 0 ≤ rhsEnergy u F μ θ := integral_nonneg fun _ ↦ sq_nonneg _

/-- Local tangent projection loss `ψ_θ(w) = ∫ (∇_θ u_θ(x) · w - F(u_θ)(x))^2 dμ(x)`. -/
def tangentLoss (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, (paramDirectionalDeriv u θ w x - F (u θ) x) ^ 2 ∂μ

theorem tangentLoss_def (w : EuclideanSpace ℝ (Fin m)) :
    tangentLoss u F μ θ w = ∫ x, (paramDirectionalDeriv u θ w x - F (u θ) x) ^ 2 ∂μ := rfl

theorem tangentLoss_nonneg (w : EuclideanSpace ℝ (Fin m)) : 0 ≤ tangentLoss u F μ θ w :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem tangentLoss_zero_right : tangentLoss u F μ θ 0 = rhsEnergy u F μ θ := by
  simp [tangentLoss_def, rhsEnergy_def]

/-- `gramMatrix u μ θ` is unconditionally symmetric. -/
theorem isSymm_gramMatrix : (gramMatrix u μ θ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gramMatrix_apply]; congr 1 with x; exact mul_comm _ _

/-- Self-adjointness of `(gramMatrix u μ θ).toEuclideanLin` on `EuclideanSpace ℝ (Fin m)`. -/
theorem inner_gramMatrix_toEuclideanLin_comm (v w : EuclideanSpace ℝ (Fin m)) :
    ⟪(gramMatrix u μ θ).toEuclideanLin v, w⟫_ℝ = ⟪v, (gramMatrix u μ θ).toEuclideanLin w⟫_ℝ := by
  have hsymm := isSymm_gramMatrix u μ θ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change w.ofLp ⬝ᵥ (gramMatrix u μ θ *ᵥ v.ofLp) = (gramMatrix u μ θ *ᵥ w.ofLp) ⬝ᵥ v.ofLp
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : gramMatrix u μ θ i j = gramMatrix u μ θ j i := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) i
  rw [hij]; ring
end GramDefs

section GramTheory
variable {u : EuclideanSpace ℝ (Fin m) → X → ℝ} {F : (X → ℝ) → X → ℝ} {μ : Measure X}
  {θ : EuclideanSpace ℝ (Fin m)}

/-- Bilinear integral identity `⟪v, G(θ) w⟫ = ∫ (∇_θ u_θ · v) (∇_θ u_θ · w) dμ`. -/
theorem inner_gramMatrix_toEuclideanLin
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (v w : EuclideanSpace ℝ (Fin m)) :
    ⟪v, (gramMatrix u μ θ).toEuclideanLin w⟫_ℝ =
      ∫ x, paramDirectionalDeriv u θ v x * paramDirectionalDeriv u θ w x ∂μ := by
  have hint : ∀ i j : Fin m, Integrable (fun x ↦ v i * (w j *
      (partialDeriv i (fun θ' ↦ u θ' x) θ * partialDeriv j (fun θ' ↦ u θ' x) θ))) μ := fun i j ↦
    (((hgrad i).integrable_mul (hgrad j)).const_mul (w j)).const_mul (v i)
  have hexp : (fun x ↦ paramDirectionalDeriv u θ v x * paramDirectionalDeriv u θ w x) =
      fun x ↦ ∑ i : Fin m, ∑ j : Fin m, v i * (w j *
        (partialDeriv i (fun θ' ↦ u θ' x) θ * partialDeriv j (fun θ' ↦ u θ' x) θ)) := by
    ext x; rw [paramDirectionalDeriv_eq_sum, paramDirectionalDeriv_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j),
    EuclideanSpace.inner_eq_star_dotProduct]
  change (gramMatrix u μ θ *ᵥ w.ofLp) ⬝ᵥ v.ofLp = _
  simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hint i j), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, gramMatrix_apply]; ring

/-- Quadratic form identity `⟪w, G(θ) w⟫ = ∫ (∇_θ u_θ(x) · w)^2 dμ(x)`. -/
theorem inner_gramMatrix_toEuclideanLin_self
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (w : EuclideanSpace ℝ (Fin m)) :
    ⟪w, (gramMatrix u μ θ).toEuclideanLin w⟫_ℝ = ∫ x, (paramDirectionalDeriv u θ w x) ^ 2 ∂μ := by
  simpa only [sq] using inner_gramMatrix_toEuclideanLin hgrad w w

/-- `gramMatrix u μ θ` is positive semidefinite when coordinate sensitivities lie in `L^2(μ)`. -/
theorem posSemidef_gramMatrix
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ) :
    (gramMatrix u μ θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_gramMatrix u μ θ), fun w ↦ ?_⟩
  let wL : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm w
  have hinner : star w ⬝ᵥ (gramMatrix u μ θ).mulVec w =
      ⟪wL, (gramMatrix u μ θ).toEuclideanLin wL⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
    exact dotProduct_comm w ((gramMatrix u μ θ).mulVec w)
  rw [hinner, inner_gramMatrix_toEuclideanLin_self hgrad wL]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Linear pairing identity `⟪w, p(θ)⟫ = ∫ (∇_θ u_θ(x) · w) F(u_θ)(x) dμ(x)`. -/
theorem inner_loadVector
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) (w : EuclideanSpace ℝ (Fin m)) :
    ⟪w, loadVector u F μ θ⟫_ℝ = ∫ x, paramDirectionalDeriv u θ w x * F (u θ) x ∂μ := by
  have hint : ∀ i : Fin m,
      Integrable (fun x ↦ w i * (partialDeriv i (fun θ' ↦ u θ' x) θ * F (u θ) x)) μ :=
    fun i ↦ ((hgrad i).integrable_mul hF).const_mul (w i)
  have hexp : (fun x ↦ paramDirectionalDeriv u θ w x * F (u θ) x) =
      fun x ↦ ∑ i : Fin m, w i * (partialDeriv i (fun θ' ↦ u θ' x) θ * F (u θ) x) := by
    ext x; rw [paramDirectionalDeriv_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hexp, integral_finsetSum Finset.univ (fun i _ ↦ hint i),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, loadVector_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_const_mul, mul_comm]

/-- **Quadratic expansion of the tangent loss**: `ψ_θ(w) = ⟪w, G(θ) w⟫ - 2 ⟪w, p(θ)⟫ + q(θ)`. -/
theorem tangentLoss_eq_quadratic
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) (w : EuclideanSpace ℝ (Fin m)) :
    tangentLoss u F μ θ w = ⟪w, (gramMatrix u μ θ).toEuclideanLin w⟫_ℝ -
      2 * ⟪w, loadVector u F μ θ⟫_ℝ + rhsEnergy u F μ θ := by
  have hDw := memLp_paramDirectionalDeriv hgrad w
  have hint1 : Integrable (fun x ↦ (paramDirectionalDeriv u θ w x) ^ 2) μ := hDw.integrable_sq
  have hint2 : Integrable (fun x ↦ paramDirectionalDeriv u θ w x * F (u θ) x) μ :=
    hDw.integrable_mul hF
  have hint3 : Integrable (fun x ↦ (F (u θ) x) ^ 2) μ := hF.integrable_sq
  have hexp : (fun x ↦ (paramDirectionalDeriv u θ w x - F (u θ) x) ^ 2) =
      fun x ↦ ((paramDirectionalDeriv u θ w x) ^ 2 -
        2 * (paramDirectionalDeriv u θ w x * F (u θ) x)) + (F (u θ) x) ^ 2 := by ext x; ring
  rw [tangentLoss_def, hexp]
  have h1 := integral_add (f := fun x ↦ (paramDirectionalDeriv u θ w x) ^ 2 -
    2 * (paramDirectionalDeriv u θ w x * F (u θ) x)) (hint1.sub (hint2.const_mul 2)) hint3
  have h2 := integral_sub hint1 (hint2.const_mul 2)
  rw [h1, h2, integral_const_mul, ← inner_gramMatrix_toEuclideanLin_self hgrad w,
    ← inner_loadVector hgrad hF w, rhsEnergy_def]

private lemma tangentLoss_sub_eq
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) (w y : EuclideanSpace ℝ (Fin m)) :
    tangentLoss u F μ θ y - tangentLoss u F μ θ w =
      ⟪y - w, (gramMatrix u μ θ).toEuclideanLin (y - w)⟫_ℝ +
        2 * ⟪(gramMatrix u μ θ).toEuclideanLin w - loadVector u F μ θ, y - w⟫_ℝ := by
  let T := (gramMatrix u μ θ).toEuclideanLin
  have hcomm : ⟪y, T w⟫_ℝ = ⟪T w, y⟫_ℝ := real_inner_comm _ _
  have hsym : ⟪w, T y⟫_ℝ = ⟪T w, y⟫_ℝ := (inner_gramMatrix_toEuclideanLin_comm u μ θ w y).symm
  rw [tangentLoss_eq_quadratic hgrad hF y, tangentLoss_eq_quadratic hgrad hF w]
  change (⟪y, T y⟫_ℝ - 2 * ⟪y, loadVector u F μ θ⟫_ℝ + rhsEnergy u F μ θ) -
      (⟪w, T w⟫_ℝ - 2 * ⟪w, loadVector u F μ θ⟫_ℝ + rhsEnergy u F μ θ) =
    ⟪y - w, T (y - w)⟫_ℝ + 2 * ⟪T w - loadVector u F μ θ, y - w⟫_ℝ
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right,
    inner_sub_right, hsym, hcomm, real_inner_comm y (loadVector u F μ θ),
    real_inner_comm w (loadVector u F μ θ), real_inner_comm (T w) w]
  ring

private lemma hasFDerivAt_tangentLoss
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) (w : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (tangentLoss u F μ θ)
      (innerSL ℝ (2 • ((gramMatrix u μ θ).toEuclideanLin w - loadVector u F μ θ))) w := by
  let T := (gramMatrix u μ θ).toEuclideanLin; let Tclm := T.toContinuousLinearMap
  have hquad_eq : tangentLoss u F μ θ =
      fun y ↦ ⟪y, Tclm y⟫_ℝ - 2 * ⟪loadVector u F μ θ, y⟫_ℝ + rhsEnergy u F μ θ := by
    ext y; rw [tangentLoss_eq_quadratic hgrad hF y, real_inner_comm y (loadVector u F μ θ)]; rfl
  rw [hquad_eq]
  have hd1 := (hasFDerivAt_id w).inner ℝ (Tclm.hasFDerivAt (x := w))
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ 2 * ⟪loadVector u F μ θ, y⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (loadVector u F μ θ)) w := by
    simpa [smul_eq_mul] using ((innerSL ℝ (loadVector u F μ θ)).hasFDerivAt (x := w)).const_mul 2
  refine ((hd1.sub hd2).add_const (rhsEnergy u F μ θ)).congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, sub_apply,
    smul_apply]
  have hsym : ⟪w, Tclm v⟫_ℝ = ⟪T w, v⟫_ℝ := (inner_gramMatrix_toEuclideanLin_comm u μ θ w v).symm
  have hcomm : ⟪v, Tclm w⟫_ℝ = ⟪T w, v⟫_ℝ := real_inner_comm _ _
  change ⟪w, Tclm v⟫_ℝ + ⟪v, Tclm w⟫_ℝ - 2 * ⟪loadVector u F μ θ, v⟫_ℝ =
    ⟪2 • (T w - loadVector u F μ θ), v⟫_ℝ
  rw [hsym, hcomm, two_nsmul, inner_add_left, inner_sub_left]; ring

/-- Gradient formula `∇ ψ_θ(w) = 2 (G(θ) w - p(θ))` for the quadratic tangent loss. -/
theorem hasGradientAt_tangentLoss
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) (w : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (tangentLoss u F μ θ)
      (2 • ((gramMatrix u μ θ).toEuclideanLin w - loadVector u F μ θ)) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : toDual ℝ (EuclideanSpace ℝ (Fin m))
      (2 • ((gramMatrix u μ θ).toEuclideanLin w - loadVector u F μ θ)) =
      innerSL ℝ (2 • ((gramMatrix u μ θ).toEuclideanLin w - loadVector u F μ θ)) := by
    ext v; simp
  rw [hdual]; exact hasFDerivAt_tangentLoss hgrad hF w

/-- `tangentLoss u F μ θ` is globally convex on `EuclideanSpace ℝ (Fin m)`. -/
theorem convexOn_tangentLoss
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) : ConvexOn ℝ Set.univ (tangentLoss u F μ θ) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  let z := a • w₁ + b • w₂
  have h1 := tangentLoss_sub_eq hgrad hF z w₁; have h2 := tangentLoss_sub_eq hgrad hF z w₂
  have hz1 : a • (w₁ - z) + b • (w₂ - z) = 0 := by
    calc a • (w₁ - z) + b • (w₂ - z) = (a • w₁ + b • w₂) - (a + b) • z := by
          rw [smul_sub, smul_sub, add_smul]; abel
      _ = z - z := by rw [hab, one_smul]
      _ = 0 := sub_self z
  have hlin : a * ⟪(gramMatrix u μ θ).toEuclideanLin z - loadVector u F μ θ, w₁ - z⟫_ℝ +
      b * ⟪(gramMatrix u μ θ).toEuclideanLin z - loadVector u F μ θ, w₂ - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hz1, inner_zero_right]
  have hq1 : 0 ≤ ⟪w₁ - z, (gramMatrix u μ θ).toEuclideanLin (w₁ - z)⟫_ℝ := by
    rw [inner_gramMatrix_toEuclideanLin_self hgrad]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hq2 : 0 ≤ ⟪w₂ - z, (gramMatrix u μ θ).toEuclideanLin (w₂ - z)⟫_ℝ := by
    rw [inner_gramMatrix_toEuclideanLin_self hgrad]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hnonneg := add_nonneg (mul_nonneg ha hq1) (mul_nonneg hb hq2)
  have hsub : a * tangentLoss u F μ θ w₁ + b * tangentLoss u F μ θ w₂ - tangentLoss u F μ θ z =
      a * (tangentLoss u F μ θ w₁ - tangentLoss u F μ θ z) +
        b * (tangentLoss u F μ θ w₂ - tangentLoss u F μ θ z) := by
    calc a * tangentLoss u F μ θ w₁ + b * tangentLoss u F μ θ w₂ - tangentLoss u F μ θ z
        = a * tangentLoss u F μ θ w₁ + b * tangentLoss u F μ θ w₂ -
            (a + b) * tangentLoss u F μ θ z := by rw [hab, one_mul]
      _ = _ := by ring
  change tangentLoss u F μ θ z ≤ a * tangentLoss u F μ θ w₁ + b * tangentLoss u F μ θ w₂
  nlinarith [h1, h2, hlin, hnonneg, hsub]

/-- Coordinate-free `(2 ‖G(θ)‖)`-smoothness (`TauCeti.HasLipschitzGrad`) of `tangentLoss`. -/
theorem hasLipschitzGrad_tangentLoss
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) :
    TauCeti.HasLipschitzGrad
      (2 * ‖(gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap‖)
      (tangentLoss u F μ θ)
      (fun w ↦ 2 • ((gramMatrix u μ θ).toEuclideanLin w - loadVector u F μ θ)) := by
  let Tclm := (gramMatrix u μ θ).toEuclideanLin.toContinuousLinearMap
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, hasFDerivAt_tangentLoss hgrad hF, fun w₁ w₂ ↦ ?_⟩
  have hdiff : 2 • ((gramMatrix u μ θ).toEuclideanLin w₁ - loadVector u F μ θ) -
      2 • ((gramMatrix u μ θ).toEuclideanLin w₂ - loadVector u F μ θ) =
      (2 : ℝ) • Tclm (w₁ - w₂) := by
    change 2 • (Tclm w₁ - loadVector u F μ θ) - 2 • (Tclm w₂ - loadVector u F μ θ) =
      (2 : ℝ) • Tclm (w₁ - w₂)
    rw [two_nsmul, two_nsmul, two_smul, map_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Tclm.le_opNorm (w₁ - w₂)) zero_le_two

/-- **Unconditional solvability of the normal equations**: even when `gramMatrix u μ θ` is
rank-deficient, `G(θ) w⋆ = p(θ)` always admits a solution `w⋆ ∈ EuclideanSpace ℝ (Fin m)`. -/
theorem exists_gramMatrix_mulVec_eq_loadVector
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) :
    ∃ wStar : EuclideanSpace ℝ (Fin m),
      (gramMatrix u μ θ).toEuclideanLin wStar = loadVector u F μ θ := by
  let T := (gramMatrix u μ θ).toEuclideanLin
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range T
  change loadVector u F μ θ ∈ R
  rw [← R.orthogonal_orthogonal, Submodule.mem_orthogonal]; intro z hz
  have hzTz : ⟪z, T z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal R z).mp hz (T z) (LinearMap.mem_range_self T z)
  rw [inner_gramMatrix_toEuclideanLin_self hgrad z] at hzTz
  have hae_sq : (fun x ↦ (paramDirectionalDeriv u θ z x) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (memLp_paramDirectionalDeriv hgrad z).integrable_sq).mp hzTz
  rw [inner_loadVector hgrad hF z]
  have hae_prod : (fun x ↦ paramDirectionalDeriv u θ z x * F (u θ) x) =ᵐ[μ] 0 := by
    filter_upwards [hae_sq] with x hx; rw [sq_eq_zero_iff.mp hx, zero_mul, Pi.zero_apply]
  rw [integral_congr_ae hae_prod, Pi.zero_def, integral_zero]

/-- **Normal-equation optimality equivalence**: `w` globally minimizes `tangentLoss u F μ θ` if
and only if `G(θ) w = p(θ)`. -/
theorem isMinOn_tangentLoss_univ_iff
    (hgrad : ∀ i : Fin m, MemLp (fun x ↦ partialDeriv i (fun θ' ↦ u θ' x) θ) 2 μ)
    (hF : MemLp (F (u θ)) 2 μ) (w : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (tangentLoss u F μ θ) Set.univ w ↔
      (gramMatrix u μ θ).toEuclideanLin w = loadVector u F μ θ := by
  constructor
  · intro hmin
    have hgrad0 := (hasLipschitzGrad_tangentLoss hgrad hF).grad_eq_zero_of_isMin hmin
    have hsmul : (2 : ℝ) • ((gramMatrix u μ θ).toEuclideanLin w - loadVector u F μ θ) = 0 := by
      rwa [two_smul, ← two_nsmul]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left two_ne_zero)
  · intro heq y _
    have hdiff := tangentLoss_sub_eq hgrad hF w y
    rw [heq, sub_self, inner_zero_left, mul_zero, add_zero,
      inner_gramMatrix_toEuclideanLin_self hgrad (y - w)] at hdiff
    have hnonneg : 0 ≤ ∫ x, (paramDirectionalDeriv u θ (y - w) x) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    change tangentLoss u F μ θ w ≤ tangentLoss u F μ θ y; linarith
end GramTheory

/-- Squared-residual characterization of the normal equations `G(θ) w = p(θ)`. -/
theorem gramMatrix_toEuclideanLin_eq_loadVector_iff_norm_sq_eq_zero
    (u : EuclideanSpace ℝ (Fin m) → X → ℝ) (F : (X → ℝ) → X → ℝ) (μ : Measure X)
    (θ w : EuclideanSpace ℝ (Fin m)) :
    (gramMatrix u μ θ).toEuclideanLin w = loadVector u F μ θ ↔
      ‖(gramMatrix u μ θ).toEuclideanLin w - loadVector u F μ θ‖ ^ 2 = 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
end GramAndQuadraticLoss

end Papers.arxiv_2302_00045

end
