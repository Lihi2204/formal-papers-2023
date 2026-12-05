module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob C. Vandenberg, Mark B. Flegg, "Turing
   pattern or system heterogeneity? A numerical continuation approach to assessing the role of
   Turing instabilities in heterogeneous reaction-diffusion systems", arXiv:2301.08373 (v1),
   https://arxiv.org/abs/2301.08373v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NeumannBVP.Basic
public import Papers.arxiv_2301_08373.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One-Dimensional Interval Bridges and Section 2 Sharpness Witnesses

Exact equivalence bridges between Euclidean reaction-diffusion systems on
`TauCeti.PDE.intervalDomain 0 1`, scalar one-dimensional systems on `(0, 1)`, and the Banach space
`ODE.C2Interval 0 1 (Fin Ns → ℝ)`, together with the Section 2 counterexample showing that
pointwise reaction roots fail to be heterogeneous steady states in general and non-vacuity and
sharpness witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08373.lineEquiv1D`, `outwardNormal1D`, `frontier_intervalDomain_zero_one`,
  `neumannBC_intervalDomain_iff`.
* `Papers.arxiv_2301_08373.satisfiesHomogeneousRDE_intervalDomain_iff`,
  `isParameterizedSteadyState_intervalDomain_iff`, `c2IntervalExtend1D`,
  `isParameterizedSteadyState_c2IntervalExtend1D_of_eq`.
* `Papers.arxiv_2301_08373.setIntegral_intervalDomain_zero_one`,
  `integrableOn_intervalDomain_zero_one_of_continuousOn`.
* `Papers.arxiv_2301_08373.exists_pointwise_zero_not_steady_state`,
  `satisfiesHomogeneousRDE_twoSpecies_witness`, `not_satisfiesHomogeneousRDE_linear_bc`,
  `not_satisfiesHomogeneousRDE_const_of_nonzero`, `satisfiesParameterizedRDE_cosine_witness`,
  `not_isParameterizedSteadyState_one_of_zero`, `avgReaction_affineCosine_intervalDomain`,
  `exists_infinite_volume_integral_hetFluctuation_ne_zero`.

## Source correspondence

* – (`main.tex:156–203`) and Section 2.2
  one-dimensional domain specialization (`main.tex:420`): `lineEquiv1D`, `outwardNormal1D`,
  `satisfiesHomogeneousRDE_intervalDomain_iff`, `isParameterizedSteadyState_intervalDomain_iff`,
  `c2IntervalExtend1D`, `isParameterizedSteadyState_c2IntervalExtend1D_of_eq`.
* Pointwise reaction root discussion (`main.tex:172–175`):
  `exists_pointwise_zero_not_steady_state`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08373

open InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Real Topology

/-! ### Exact 1D correspondence on `intervalDomain 0 1` -/

section OneDimBridge

/-- Canonical linear isometry equivalence identifying $\mathbb{R}$ with
`EuclideanSpace ℝ (Fin 1)`. -/
def lineEquiv1D : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

theorem lineEquiv1D_def :
    lineEquiv1D = (OrthonormalBasis.singleton (Fin 1) ℝ).repr := by rfl

@[simp, grind =]
theorem lineEquiv1D_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv1D.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

@[simp, grind =]
theorem lineEquiv1D_apply_zero (t : ℝ) : lineEquiv1D t 0 = t := by
  rw [← lineEquiv1D_symm_apply, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem lineEquiv1D_apply_symm_eq (x : EuclideanSpace ℝ (Fin 1)) :
    lineEquiv1D (x 0) = x := by
  rw [← lineEquiv1D_symm_apply, lineEquiv1D.apply_symm_apply]

/-- Outward unit normal vector field on `(0, 1)`: equals `-1` at `x 0 = 0` and `+1` at
`x 0 = 1`. -/
def outwardNormal1D (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if x 0 ≤ 1 / 2 then lineEquiv1D (-1) else lineEquiv1D 1

theorem outwardNormal1D_def (x : EuclideanSpace ℝ (Fin 1)) :
    outwardNormal1D x = if x 0 ≤ 1 / 2 then lineEquiv1D (-1) else lineEquiv1D 1 := by rfl

@[simp]
theorem outwardNormal1D_of_zero {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = 0) :
    outwardNormal1D x = lineEquiv1D (-1) := by rw [outwardNormal1D_def, hx]; norm_num

@[simp]
theorem outwardNormal1D_of_one {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = 1) :
    outwardNormal1D x = lineEquiv1D 1 := by rw [outwardNormal1D_def, hx]; norm_num

theorem norm_outwardNormal1D (x : EuclideanSpace ℝ (Fin 1)) : ‖outwardNormal1D x‖ = 1 := by
  rw [outwardNormal1D_def]; split_ifs <;> simp

theorem coe_intervalDomain_zero_one :
    (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) =
      lineEquiv1D.symm ⁻¹' Ioo (0 : ℝ) 1 := by ext x; simp [TauCeti.PDE.mem_intervalDomain]

/-- Exact frontier of `TauCeti.PDE.intervalDomain 0 1`. -/
theorem frontier_intervalDomain_zero_one :
    frontier (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) =
      {lineEquiv1D 0, lineEquiv1D 1} := by
  rw [coe_intervalDomain_zero_one]
  change frontier (lineEquiv1D.symm.toHomeomorph ⁻¹' Ioo (0 : ℝ) 1) =
    {lineEquiv1D 0, lineEquiv1D 1}
  rw [← Homeomorph.preimage_frontier, frontier_Ioo zero_lt_one]; ext x
  simp only [LinearIsometryEquiv.coe_toHomeomorph, mem_preimage, mem_insert_iff,
    mem_singleton_iff, lineEquiv1D_symm_apply]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (by rw [← h0, lineEquiv1D_apply_symm_eq]))
    (fun h1 ↦ Or.inr (by rw [← h1, lineEquiv1D_apply_symm_eq])),
    fun h ↦ by rcases h with rfl | rfl <;> simp⟩

@[simp]
theorem laplacian_comp_lineEquiv1D_symm (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (f ∘ lineEquiv1D.symm) x = iteratedDeriv 2 f (x 0) := by
  rw [TauCeti.laplacian_comp_linearIsometryEquiv_right lineEquiv1D.symm f, Function.comp_apply,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real, lineEquiv1D_symm_apply]

@[simp]
theorem gradient_comp_lineEquiv1D_symm (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (f ∘ lineEquiv1D.symm) x = lineEquiv1D (deriv f (x 0)) := by
  rw [TauCeti.gradient_comp_linearIsometryEquiv_right lineEquiv1D.symm f x,
    LinearIsometryEquiv.symm_symm, lineEquiv1D_symm_apply, gradient_eq_deriv']

/-- The 1D spatial divergence of `y ↦ lineEquiv1D (g (y 0))` equals `deriv g (x 0)`. -/
theorem spatialDiv_one_dim (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    PaperLib.Analysis.PDE.spatialDiv (fun y ↦ lineEquiv1D (g (y 0))) x = deriv g (x 0) := by
  let e := lineEquiv1D.symm.toContinuousLinearEquiv
  rw [PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_one,
    PaperLib.Analysis.PDE.partialDeriv_apply]
  simp only [lineEquiv1D_apply_zero]
  change fderiv ℝ (g ∘ e) x (EuclideanSpace.single (0 : Fin 1) 1) = deriv g (x 0)
  rw [e.comp_right_fderiv]
  simp [e, fderiv_eq_smul_deriv]

/-- Directional Fréchet derivative of `f ∘ lineEquiv1D.symm` along `v`. -/
theorem fderiv_comp_lineEquiv1D_symm_apply (f : ℝ → ℝ) (x v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (f ∘ lineEquiv1D.symm) x v = v 0 * deriv f (x 0) := by
  let e := lineEquiv1D.symm.toContinuousLinearEquiv
  change fderiv ℝ (f ∘ e) x v = _; rw [e.comp_right_fderiv]; simp [e, fderiv_eq_smul_deriv]

/-- Outward normal derivative on `intervalDomain 0 1` at `x 0 = 0` equals `-deriv f 0`. -/
theorem fderiv_comp_lineEquiv1D_symm_outwardNormal_left (f : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = 0) :
    fderiv ℝ (f ∘ lineEquiv1D.symm) x (outwardNormal1D x) = -deriv f 0 := by
  rw [fderiv_comp_lineEquiv1D_symm_apply, outwardNormal1D_of_zero hx, hx,
    lineEquiv1D_apply_zero, neg_one_mul]

/-- Outward normal derivative on `intervalDomain 0 1` at `x 0 = 1` equals `deriv f 1`. -/
theorem fderiv_comp_lineEquiv1D_symm_outwardNormal_right (f : ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 = 1) :
    fderiv ℝ (f ∘ lineEquiv1D.symm) x (outwardNormal1D x) = deriv f 1 := by
  rw [fderiv_comp_lineEquiv1D_symm_apply, outwardNormal1D_of_one hx, hx,
    lineEquiv1D_apply_zero, one_mul]

/-- Equivalence between the Euclidean Neumann BC on `frontier (intervalDomain 0 1)` and
`deriv f 0 = 0` and `deriv f 1 = 0`. -/
theorem neumannBC_intervalDomain_iff (f : ℝ → ℝ) :
    (∀ x ∈ frontier (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      DifferentiableAt ℝ (f ∘ lineEquiv1D.symm) x ∧
      fderiv ℝ (f ∘ lineEquiv1D.symm) x (outwardNormal1D x) = 0) ↔
      DifferentiableAt ℝ f 0 ∧ deriv f 0 = 0 ∧ DifferentiableAt ℝ f 1 ∧ deriv f 1 = 0 := by
  rw [frontier_intervalDomain_zero_one]
  let e := lineEquiv1D.symm.toContinuousLinearEquiv
  have hd (t : ℝ) : DifferentiableAt ℝ (f ∘ lineEquiv1D.symm) (lineEquiv1D t) ↔
      DifferentiableAt ℝ f t := by
    simpa [e, lineEquiv1D_symm_apply] using e.comp_right_differentiableAt_iff (f := f)
      (x := lineEquiv1D t)
  refine ⟨fun h ↦ ?_, fun ⟨hd0, h0, hd1, h1⟩ x hx ↦ ?_⟩
  · have h0 := h (lineEquiv1D 0) (by simp); have h1 := h (lineEquiv1D 1) (by simp)
    rw [hd 0, fderiv_comp_lineEquiv1D_symm_outwardNormal_left f (lineEquiv1D_apply_zero 0),
      neg_eq_zero] at h0
    rw [hd 1, fderiv_comp_lineEquiv1D_symm_outwardNormal_right f (lineEquiv1D_apply_zero 1)] at h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  · rcases hx with rfl | rfl
    · rw [hd 0, fderiv_comp_lineEquiv1D_symm_outwardNormal_left f (lineEquiv1D_apply_zero 0),
        neg_eq_zero]; exact ⟨hd0, h0⟩
    · rw [hd 1, fderiv_comp_lineEquiv1D_symm_outwardNormal_right f (lineEquiv1D_apply_zero 1)]
      exact ⟨hd1, h1⟩

private lemma contDiffOn_intervalDomain_iff (g : ℝ → ℝ) :
    ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (TauCeti.PDE.intervalDomain 0 1 : Set _) ↔ ContDiffOn ℝ 2 g (Ioo 0 1) := by
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) = g ∘ lineEquiv1D.symm :=
    funext fun _ ↦ by simp
  rw [hcomp, coe_intervalDomain_zero_one]
  exact ⟨fun h ↦ by
      have h1 : ContDiffOn ℝ 2 ((g ∘ lineEquiv1D.symm) ∘ lineEquiv1D) (Ioo 0 1) :=
        h.comp ((lineEquiv1D.contDiff.of_le le_top).contDiffOn (s := Ioo 0 1))
          (fun s hs ↦ by simpa using hs)
      simpa [Function.comp_def] using h1,
    fun h ↦ h.comp (lineEquiv1D.symm.contDiff.of_le le_top).contDiffOn fun _ hy ↦ hy⟩

/-- Exact equivalence between `SatisfiesHomogeneousRDE` on `intervalDomain 0 1` for `u1D t (x 0)`
and the classical 1D scalar PDE with `iteratedDeriv 2` and zero-derivative endpoints. -/
theorem satisfiesHomogeneousRDE_intervalDomain_iff {Ns : ℕ} (T : Set ℝ)
    (D : Fin Ns → ℝ) (γ : ℝ) (F : (Fin Ns → ℝ) → (Fin Ns → ℝ)) (u1D : ℝ → ℝ → (Fin Ns → ℝ)) :
    SatisfiesHomogeneousRDE (TauCeti.PDE.intervalDomain 0 1) T outwardNormal1D D γ F
        (fun t x ↦ u1D t (x 0)) ↔
      (∀ t ∈ T, ∀ i : Fin Ns, ContDiffOn ℝ 2 (fun s ↦ u1D t s i) (Ioo 0 1)) ∧
      (∀ t ∈ T, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i : Fin Ns, HasDerivAt (fun τ ↦ u1D τ s i)
        (D i * iteratedDeriv 2 (fun y ↦ u1D t y i) s + γ * F (u1D t s) i) t) ∧
      (∀ t ∈ T, ∀ i : Fin Ns,
        DifferentiableAt ℝ (fun y ↦ u1D t y i) 0 ∧ deriv (fun y ↦ u1D t y i) 0 = 0 ∧
        DifferentiableAt ℝ (fun y ↦ u1D t y i) 1 ∧ deriv (fun y ↦ u1D t y i) 1 = 0) := by
  have hcomp (t i) : (fun y : EuclideanSpace ℝ (Fin 1) ↦ u1D t (y 0) i) =
      (fun s ↦ u1D t s i) ∘ lineEquiv1D.symm := funext fun _ ↦ by simp
  have hreg (t i) := contDiffOn_intervalDomain_iff (fun s ↦ u1D t s i)
  rw [satisfiesHomogeneousRDE_iff]
  simp_rw [hreg]
  refine and_congr Iff.rfl (and_congr ⟨fun h t ht s hs i ↦ ?_, fun h t ht x hx i ↦ ?_⟩
    ⟨fun h t ht i ↦ (neumannBC_intervalDomain_iff (fun y ↦ u1D t y i)).mp fun x hx ↦
      by simpa only [← hcomp t i] using h t ht x hx i,
     fun h t ht x hx i ↦ by simpa only [← hcomp t i] using
      (neumannBC_intervalDomain_iff (fun y ↦ u1D t y i)).mpr (h t ht i) x hx⟩)
  · have hx := h t ht (lineEquiv1D s) (by simpa [TauCeti.PDE.mem_intervalDomain] using hs) i
    rw [hcomp t i, laplacian_comp_lineEquiv1D_symm] at hx; simpa using hx
  · rw [hcomp t i, laplacian_comp_lineEquiv1D_symm]
    exact h t ht (x 0) (TauCeti.PDE.mem_intervalDomain.mp hx) i

/-- Exact equivalence between `IsParameterizedSteadyState` on `intervalDomain 0 1` for `u1D (x 0)`
and the 1D scalar ODE system with `iteratedDeriv 2` and zero-derivative endpoints. -/
theorem isParameterizedSteadyState_intervalDomain_iff {Ns : ℕ}
    (D : Fin Ns → ℝ) (γ : ℝ) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ))
    (G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ)) (θ : ℝ)
    (u1D : ℝ → (Fin Ns → ℝ)) :
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D D γ Fhat G θ
        (fun x ↦ u1D (x 0)) ↔
      (∀ i : Fin Ns, ContDiffOn ℝ 2 (fun s ↦ u1D s i) (Ioo 0 1)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ i : Fin Ns,
        D i * iteratedDeriv 2 (fun y ↦ u1D y i) s +
          γ * (Fhat (u1D s) i + θ * G (u1D s) (lineEquiv1D s) i) = 0) ∧
      (∀ i : Fin Ns,
        DifferentiableAt ℝ (fun y ↦ u1D y i) 0 ∧ deriv (fun y ↦ u1D y i) 0 = 0 ∧
        DifferentiableAt ℝ (fun y ↦ u1D y i) 1 ∧ deriv (fun y ↦ u1D y i) 1 = 0) := by
  have hcomp (i) : (fun y : EuclideanSpace ℝ (Fin 1) ↦ u1D (y 0) i) =
      (fun s ↦ u1D s i) ∘ lineEquiv1D.symm := funext fun _ ↦ by simp
  have hreg (i) := contDiffOn_intervalDomain_iff (fun s ↦ u1D s i)
  rw [isParameterizedSteadyState_iff]
  simp_rw [hreg]
  refine and_congr Iff.rfl (and_congr ⟨fun h s hs i ↦ ?_, fun h x hx i ↦ ?_⟩
    ⟨fun h i ↦ (neumannBC_intervalDomain_iff (fun y ↦ u1D y i)).mp fun x hx ↦
      by simpa only [← hcomp i] using h x hx i,
     fun h x hx i ↦ by simpa only [← hcomp i] using
      (neumannBC_intervalDomain_iff (fun y ↦ u1D y i)).mpr (h i) x hx⟩)
  · have hx := h (lineEquiv1D s) (by simpa [TauCeti.PDE.mem_intervalDomain] using hs) i
    rw [hcomp i, laplacian_comp_lineEquiv1D_symm] at hx
    simpa using hx
  · rw [hcomp i, laplacian_comp_lineEquiv1D_symm, ← lineEquiv1D_apply_symm_eq x]
    simpa using h (x 0) (TauCeti.PDE.mem_intervalDomain.mp hx) i

/-- Nearest-point extension of `u : ODE.C2Interval 0 1 (Fin Ns → ℝ)` to a Euclidean profile on
`EuclideanSpace ℝ (Fin 1)`. -/
def c2IntervalExtend1D {Ns : ℕ} (u : ODE.C2Interval 0 1 (Fin Ns → ℝ))
    (x : EuclideanSpace ℝ (Fin 1)) : Fin Ns → ℝ :=
  u (Set.projIcc 0 1 zero_le_one (x 0))

theorem c2IntervalExtend1D_def {Ns : ℕ} (u : ODE.C2Interval 0 1 (Fin Ns → ℝ))
    (x : EuclideanSpace ℝ (Fin 1)) :
    c2IntervalExtend1D u x = u (Set.projIcc 0 1 zero_le_one (x 0)) := by rfl

@[simp, grind =]
theorem c2IntervalExtend1D_apply {Ns : ℕ} (u : ODE.C2Interval 0 1 (Fin Ns → ℝ))
    (x : EuclideanSpace ℝ (Fin 1)) (i : Fin Ns) :
    c2IntervalExtend1D u x i = u (Set.projIcc 0 1 zero_le_one (x 0)) i := by rfl

private lemma hasDerivAt_projIcc_zero_of_derivMap_zero {Ns : ℕ}
    (u : ODE.C2Interval 0 1 (Fin Ns → ℝ)) (i : Fin Ns)
    (h0 : u.derivMap ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ i = 0) :
    HasDerivAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i) 0 0 := by
  have hleft : HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i) 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ))
      (u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ i)).congr
      (fun s hs ↦ ?_) (by simp [Set.projIcc_left])
    rw [Set.projIcc_of_le_left zero_le_one hs]
  have hIcc : HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i) 0
      (Icc 0 1) 0 := by
    have hvec := u.hasDerivWithinAt zero_lt_one (Set.left_mem_Icc.mpr zero_le_one)
    have hcoord := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Ns ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt 0 hvec)
    change HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i)
      (u.derivMap ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ i) (Icc 0 1) 0 at hcoord
    rwa [h0] at hcoord
  have hright : HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i) 0 (Ici 0) 0 :=
    hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma hasDerivAt_projIcc_one_of_derivMap_zero {Ns : ℕ}
    (u : ODE.C2Interval 0 1 (Fin Ns → ℝ)) (i : Fin Ns)
    (h1 : u.derivMap ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ i = 0) :
    HasDerivAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i) 0 1 := by
  have hIcc : HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i) 0
      (Icc 0 1) 1 := by
    have hvec := u.hasDerivWithinAt zero_lt_one (Set.right_mem_Icc.mpr zero_le_one)
    have hcoord := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Ns ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt 1 hvec)
    change HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i)
      (u.derivMap ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ i) (Icc 0 1) 1 at hcoord
    rwa [h1] at hcoord
  have hleft : HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i) 0 (Iic 1) 1 :=
    hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
  have hright : HasDerivWithinAt (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) i) 0
      (Ici 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ))
      (u ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ i)).congr
      (fun s hs ↦ ?_) (by simp [Set.projIcc_right])
    rw [Set.projIcc_of_right_le zero_le_one hs]
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- Any `u : ODE.C2Interval 0 1 (Fin Ns → ℝ)` solving the second-order reaction-diffusion ODE on
`[0, 1]` with `ODE.C2Interval.neumannBCL zero_le_one u = (0, 0)` extends via `c2IntervalExtend1D`
to a genuine `IsParameterizedSteadyState` on `TauCeti.PDE.intervalDomain 0 1`. -/
theorem isParameterizedSteadyState_c2IntervalExtend1D_of_eq {Ns : ℕ}
    (D : Fin Ns → ℝ) (γ : ℝ) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ))
    (G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ)) (θ : ℝ)
    (u : ODE.C2Interval 0 1 (Fin Ns → ℝ))
    (hpde : ∀ s : Set.Icc (0 : ℝ) 1, ∀ i : Fin Ns,
      D i * u.secondDerivMap s i + γ * (Fhat (u s) i + θ * G (u s) (lineEquiv1D (s : ℝ)) i) = 0)
    (hbc : ODE.C2Interval.neumannBCL zero_le_one u = (0, 0)) :
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D D γ Fhat G θ
      (c2IntervalExtend1D u) := by
  have hbc_pair : u.derivMap ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      u.derivMap ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 := by
    simpa only [ODE.C2Interval.neumannBCL_apply, Prod.mk.injEq] using hbc
  rw [show c2IntervalExtend1D u = fun x ↦ u (Set.projIcc 0 1 zero_le_one (x 0)) from
    funext (c2IntervalExtend1D_def u)]
  refine (isParameterizedSteadyState_intervalDomain_iff D γ Fhat G θ
    (fun s ↦ u (Set.projIcc 0 1 zero_le_one s))).mpr ⟨fun i ↦ ?_, fun s hs i ↦ ?_, fun i ↦ ?_⟩
  · have hcd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Ns ↦ ℝ) i).contDiff.of_le
      le_top).comp_contDiffOn (u.contDiffOn zero_lt_one)
    exact hcd.mono Ioo_subset_Icc_self
  · have hmem : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have hd1 : deriv (fun y ↦ u (Set.projIcc 0 1 zero_le_one y) i) =ᶠ[𝓝 s]
        fun y ↦ u.derivMap (Set.projIcc 0 1 zero_le_one y) i := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      have hvec := u.hasDerivAt zero_lt_one hy
      have hcoord := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Ns ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt y hvec)
      change HasDerivAt (fun z ↦ u (Set.projIcc 0 1 zero_le_one z) i)
        (u.derivMap ⟨y, Ioo_subset_Icc_self hy⟩ i) y at hcoord
      rw [hcoord.deriv, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
    have hd2 : iteratedDeriv 2 (fun y ↦ u (Set.projIcc 0 1 zero_le_one y) i) s =
        u.secondDerivMap ⟨s, hmem⟩ i := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
      have hvec := u.hasDerivAt_deriv zero_lt_one hs
      have hcoord := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Ns ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt s hvec)
      change HasDerivAt (fun y ↦ u.derivMap (Set.projIcc 0 1 zero_le_one y) i)
        (u.secondDerivMap ⟨s, hmem⟩ i) s at hcoord
      exact hcoord.deriv
    rw [hd2, Set.projIcc_of_mem zero_le_one hmem]
    exact hpde ⟨s, hmem⟩ i
  · have h0 := hasDerivAt_projIcc_zero_of_derivMap_zero u i (congrFun hbc_pair.1 i)
    have h1 := hasDerivAt_projIcc_one_of_derivMap_zero u i (congrFun hbc_pair.2 i)
    exact ⟨h0.differentiableAt, h0.deriv, h1.differentiableAt, h1.deriv⟩

theorem volume_intervalDomain_zero_one :
    volume (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  have hmp := (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
  change MeasurePreserving lineEquiv1D.symm volume volume at hmp
  rw [coe_intervalDomain_zero_one, hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]; simp

theorem toReal_volume_intervalDomain_zero_one :
    (volume (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))).toReal = 1 := by
  rw [volume_intervalDomain_zero_one, ENNReal.toReal_one]

/-- Set integral over `TauCeti.PDE.intervalDomain 0 1` equals the interval integral on `(0, 1)`. -/
theorem setIntegral_intervalDomain_zero_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) :
    ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))), g (x 0) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hmp := (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  change MeasurePreserving lineEquiv1D volume volume at hmp
  have hpre : lineEquiv1D ⁻¹' (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) =
      Ioo (0 : ℝ) 1 := by ext t; simp [TauCeti.PDE.mem_intervalDomain]
  have hemb := hmp.setIntegral_preimage_emb lineEquiv1D.toHomeomorph.measurableEmbedding
    (fun x ↦ g (x 0)) (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))
  rw [hpre] at hemb; simp only [lineEquiv1D_apply_zero] at hemb
  rw [← hemb, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Any function continuous on `[0, 1]` pulls back to an integrable function on
`TauCeti.PDE.intervalDomain 0 1`. -/
theorem integrableOn_intervalDomain_zero_one_of_continuousOn {G : Type*} [NormedAddCommGroup G]
    {g : ℝ → G} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))
      (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) volume := by
  have hmp := (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
  change MeasurePreserving lineEquiv1D.symm volume volume at hmp
  rw [coe_intervalDomain_zero_one, show (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) =
      g ∘ lineEquiv1D.symm from funext fun _ ↦ by simp,
    hmp.integrableOn_comp_preimage lineEquiv1D.symm.toHomeomorph.measurableEmbedding]
  exact hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self

end OneDimBridge

/-! ### Counterexamples, non-vacuity, and sharpness witnesses -/

section Witnesses

private lemma cos_pi_mul_scaled_spec (c : ℝ) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ c * Real.cos (π * s)) ∧
    (DifferentiableAt ℝ (fun s : ℝ ↦ c * Real.cos (π * s)) 0 ∧
      deriv (fun s : ℝ ↦ c * Real.cos (π * s)) 0 = 0 ∧
      DifferentiableAt ℝ (fun s : ℝ ↦ c * Real.cos (π * s)) 1 ∧
      deriv (fun s : ℝ ↦ c * Real.cos (π * s)) 1 = 0) ∧
    ∀ s : ℝ, iteratedDeriv 2 (fun y : ℝ ↦ c * Real.cos (π * y)) s =
      -(π ^ 2) * (c * Real.cos (π * s)) := by
  have hcos : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.cos (π * s)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hd1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.cos (π * s)) (-π * Real.sin (π * t)) t := by
    have h := ((hasDerivAt_id' t).const_mul π).cos; convert h using 1; ring
  have hd2 (s : ℝ) : iteratedDeriv 2 (fun y : ℝ ↦ Real.cos (π * y)) s =
      -(π ^ 2) * Real.cos (π * s) := by
    have h := (((hasDerivAt_id' s).const_mul π).sin).const_mul (-π)
    have h' : HasDerivAt (fun y : ℝ ↦ -π * Real.sin (π * y)) (-(π ^ 2) * Real.cos (π * s)) s := by
      convert h using 1; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun y : ℝ ↦ Real.cos (π * y)) =
      fun y ↦ -π * Real.sin (π * y) from funext fun y ↦ (hd1 y).deriv, h'.deriv]
  refine ⟨contDiff_const.mul hcos, ⟨(hcos.differentiable (by simp) 0).const_mul c, ?_,
    (hcos.differentiable (by simp) 1).const_mul c, ?_⟩, fun s ↦ ?_⟩
  · simp [deriv_const_mul _ (hcos.differentiable (by simp) 0), (hd1 0).deriv]
  · simp [deriv_const_mul _ (hcos.differentiable (by simp) 1), (hd1 1).deriv]
  · change iteratedDeriv 2 (c • fun y ↦ Real.cos (π * y)) s = _
    rw [iteratedDeriv_const_smul (by fun_prop), hd2, smul_eq_mul]; ring

private lemma exp_cos_mode_spec (a d r : ℝ) (hrel : a = d * -(π ^ 2) + r) :
    let w : ℝ → ℝ → ℝ := fun t s ↦ Real.exp (a * t) * Real.cos (π * s)
    (∀ t, ContDiffOn ℝ 2 (fun s ↦ w t s) (Ioo 0 1)) ∧
    (∀ t s, HasDerivAt (fun τ ↦ w τ s) (d * iteratedDeriv 2 (fun y ↦ w t y) s + r * w t s) t) ∧
    (∀ t, DifferentiableAt ℝ (fun y ↦ w t y) 0 ∧ deriv (fun y ↦ w t y) 0 = 0 ∧
      DifferentiableAt ℝ (fun y ↦ w t y) 1 ∧ deriv (fun y ↦ w t y) 1 = 0) := by
  intro w
  refine ⟨fun t ↦ (cos_pi_mul_scaled_spec (Real.exp (a * t))).1.contDiffOn.of_le le_top,
    fun t s ↦ ?_, fun t ↦ (cos_pi_mul_scaled_spec (Real.exp (a * t))).2.1⟩
  have hd : HasDerivAt (fun τ ↦ Real.exp (a * τ) * Real.cos (π * s)) (a * w t s) t := by
    have h := (((hasDerivAt_id' t).const_mul a).exp).mul_const (Real.cos (π * s))
    convert h using 1; simp only [w]; ring
  refine hd.congr_deriv ?_
  change a * w t s =
    d * iteratedDeriv 2 (fun y ↦ Real.exp (a * t) * Real.cos (π * y)) s + r * w t s
  rw [(cos_pi_mul_scaled_spec (Real.exp (a * t))).2.2 s]; simp only [w]; rw [hrel]; ring

private lemma integrableOn_cos_pi_intervalDomain (c : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ ![c * Real.cos (π * x 0)])
      (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) volume :=
  integrableOn_intervalDomain_zero_one_of_continuousOn
    (continuous_pi fun i ↦ by fin_cases i; dsimp; fun_prop :
      Continuous (fun t : ℝ ↦ (![c * Real.cos (π * t)] : Fin 1 → ℝ))).continuousOn

private lemma integral_cos_pi_intervalDomain (c : ℝ) :
    ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      (![c * Real.cos (π * x 0)] : Fin 1 → ℝ) = 0 := by
  ext i; fin_cases i; dsimp
  rw [eval_integral (integrable_pi_iff.mp (integrableOn_cos_pi_intervalDomain c))]
  change ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      c * Real.cos (π * x 0) = 0
  rw [setIntegral_intervalDomain_zero_one (fun t ↦ c * Real.cos (π * t)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := Real.cos) Real.pi_ne_zero, integral_cos]
  simp

/-- Counterexample to pointwise reaction roots being heterogeneous steady states: on `(0, 1)`,
$u^\star(x) = \cos(\pi x)$ satisfies $F(u^\star(x), x) = 0$, $C^\infty$ regularity, and Neumann
boundary conditions, yet fails to be a heterogeneous steady state for every
$\gamma \in \mathbb{R}$. -/
theorem exists_pointwise_zero_not_steady_state (γ : ℝ) :
    ∃ (D : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ)
      (F : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ))
      (uStar : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ)),
      (∀ i, ContDiff ℝ ⊤ (fun y ↦ uStar y i)) ∧
      (∀ x ∈ (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        F (uStar x) x = 0) ∧
      (∀ x ∈ frontier (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ∀ i, fderiv ℝ (fun y ↦ uStar y i) x (outwardNormal1D x) = 0) ∧
      ¬ IsHeterogeneousSteadyState (TauCeti.PDE.intervalDomain 0 1)
          outwardNormal1D D γ F uStar := by
  let D : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun _ _ ↦ 1
  let F : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) :=
    fun v x _ ↦ -v 0 + Real.cos (π * x 0)
  let uStar : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := fun x _ ↦ Real.cos (π * x 0)
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (π * y 0)) =
      (fun s : ℝ ↦ Real.cos (π * s)) ∘ lineEquiv1D.symm := by ext y; simp
  have hspec := cos_pi_mul_scaled_spec 1
  have hcd_all : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (π * y 0)) := by
    rw [hcomp]; exact (by simpa using hspec.1 : ContDiff ℝ ⊤ _).comp lineEquiv1D.symm.contDiff
  refine ⟨D, F, uStar, fun i ↦ by fin_cases i; exact hcd_all,
    fun x _ ↦ by ext i; fin_cases i; simp [F, uStar], fun x hx i ↦ ?_, fun hss ↦ ?_⟩
  · fin_cases i; change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (π * y 0)) x
      (outwardNormal1D x) = 0
    rw [hcomp]; exact ((neumannBC_intervalDomain_iff _).mpr (by simpa using hspec.2.1) x hx).2
  · rw [isHeterogeneousSteadyState_iff] at hss
    let x₀ : EuclideanSpace ℝ (Fin 1) := lineEquiv1D (1 / 3)
    have hx₀ : x₀ ∈ (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, lineEquiv1D_apply_zero]; norm_num
    have heq := hss.2.2.1 x₀ hx₀ 0
    rw [show (fun y ↦ D y 0 • ∇ (fun z ↦ uStar z 0) y) =
          PaperLib.Analysis.PDE.spatialGrad (fun z ↦ Real.cos (π * z 0)) from funext fun y ↦ by
            simp only [D, uStar, one_smul, PaperLib.Analysis.PDE.spatialGrad_eq_gradient],
      PaperLib.Analysis.PDE.spatialDiv_spatialGrad (hcd_all.contDiffAt.of_le le_top),
      show F (uStar x₀) x₀ 0 = 0 by simp [F, uStar], mul_zero, add_zero] at heq
    change Δ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (π * z 0)) x₀ = 0 at heq
    rw [hcomp, laplacian_comp_lineEquiv1D_symm,
      show iteratedDeriv 2 (fun s : ℝ ↦ Real.cos (π * s)) (x₀ 0) =
        -(π ^ 2) * Real.cos (π * x₀ 0) by simpa using hspec.2.2 (x₀ 0)] at heq
    simp only [x₀, lineEquiv1D_apply_zero] at heq
    rw [show π * (1 / 3) = π / 3 by ring, Real.cos_pi_div_three] at heq
    have hpi : 0 < π ^ 2 := pow_pos Real.pi_pos 2; linarith

/-- Explicit two-species time-and-space-varying solution on `(0, 1)` for
`SatisfiesHomogeneousRDE` with diffusion `![1, 1 / 2]` and linear reaction `![v 0, -2 * v 1]`. -/
def homRDETwoSpeciesSol (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![Real.exp ((1 - π ^ 2) * t) * Real.cos (π * x 0),
    Real.exp ((-2 - π ^ 2 / 2) * t) * Real.cos (π * x 0)]

theorem homRDETwoSpeciesSol_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    homRDETwoSpeciesSol t x = ![Real.exp ((1 - π ^ 2) * t) * Real.cos (π * x 0),
      Real.exp ((-2 - π ^ 2 / 2) * t) * Real.cos (π * x 0)] := by rfl

@[simp, grind =]
theorem homRDETwoSpeciesSol_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    homRDETwoSpeciesSol t x 0 = Real.exp ((1 - π ^ 2) * t) * Real.cos (π * x 0) := by rfl

@[simp, grind =]
theorem homRDETwoSpeciesSol_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    homRDETwoSpeciesSol t x 1 = Real.exp ((-2 - π ^ 2 / 2) * t) * Real.cos (π * x 0) := by rfl

/-- Non-vacuity witness for `SatisfiesHomogeneousRDE`: `homRDETwoSpeciesSol` is a non-constant
two-species solution on `intervalDomain 0 1`. -/
theorem satisfiesHomogeneousRDE_twoSpecies_witness :
    SatisfiesHomogeneousRDE (TauCeti.PDE.intervalDomain 0 1) univ outwardNormal1D
      ![1, 1 / 2] 1 (fun v ↦ ![v 0, -2 * v 1]) homRDETwoSpeciesSol ∧
    homRDETwoSpeciesSol 0 (lineEquiv1D 0) 0 ≠ homRDETwoSpeciesSol 0 (lineEquiv1D 1) 0 := by
  have heq : (fun t (x : EuclideanSpace ℝ (Fin 1)) ↦ homRDETwoSpeciesSol t (lineEquiv1D (x 0))) =
      homRDETwoSpeciesSol := by ext t x i; fin_cases i <;> simp
  have h0 := exp_cos_mode_spec (1 - π ^ 2) 1 1 (by ring)
  have h1 := exp_cos_mode_spec (-2 - π ^ 2 / 2) (1 / 2) (-2) (by ring)
  refine ⟨?_, by simp [homRDETwoSpeciesSol_zero]; norm_num⟩
  rw [← heq]
  refine (satisfiesHomogeneousRDE_intervalDomain_iff univ ![1, 1 / 2] 1
    (fun v ↦ ![v 0, -2 * v 1]) (fun t s ↦ homRDETwoSpeciesSol t (lineEquiv1D s))).mpr ?_
  refine ⟨fun t _ i ↦ ?_, fun t _ s _ i ↦ ?_, fun t _ i ↦ ?_⟩
  · fin_cases i; exacts [by simpa using h0.1 t, by simpa using h1.1 t]
  · fin_cases i; exacts [by simpa using h0.2.1 t s, by simpa using h1.2.1 t s]
  · fin_cases i; exacts [by simpa using h0.2.2 t, by simpa using h1.2.2 t]

/-- Sharpness witness for Neumann BCs in `SatisfiesHomogeneousRDE`: $u(t, x) = x$ solves
$\partial_t u = \Delta u$ on $(0, 1)$ with $F = 0$, yet fails `SatisfiesHomogeneousRDE`. -/
theorem not_satisfiesHomogeneousRDE_linear_bc :
    (∀ t : ℝ, ∀ x ∈ (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      HasDerivAt (fun _ ↦ x 0) (1 * Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x + 1 * 0) t) ∧
    ¬ SatisfiesHomogeneousRDE (TauCeti.PDE.intervalDomain 0 1) univ outwardNormal1D
        ![1] 1 (fun _ ↦ 0) (fun _ x _ ↦ x 0) := by
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = id ∘ lineEquiv1D.symm := by ext y; simp
  refine ⟨fun t x _ ↦ ?_, fun h ↦ ?_⟩
  · rw [hcomp, laplacian_comp_lineEquiv1D_symm,
      show iteratedDeriv 2 (id : ℝ → ℝ) (x 0) = 0 by
        rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from
          funext fun _ ↦ deriv_id _, deriv_const' ]]
    simpa using hasDerivAt_const t (x 0)
  · have hbc := ((satisfiesHomogeneousRDE_intervalDomain_iff univ ![1] 1 (fun _ ↦ 0)
      (fun _ s _ ↦ s)).mp h).2.2 0 trivial 0
    simp at hbc

/-- Sharpness witness for `satisfiesHomogeneousRDE_const_iff`: the constant profile `1` fails
`SatisfiesHomogeneousRDE` on `intervalDomain 0 1` when $F(1) \ne 0$. -/
theorem not_satisfiesHomogeneousRDE_const_of_nonzero :
    ¬ SatisfiesHomogeneousRDE (TauCeti.PDE.intervalDomain 0 1) univ outwardNormal1D
        ![1] 1 (fun v ↦ ![v 0 + 1]) (fun _ _ ↦ ![1]) := by
  rw [satisfiesHomogeneousRDE_const_iff univ_nonempty
    (TauCeti.PDE.nonempty_intervalDomain_iff.mpr zero_lt_one) one_ne_zero,
    isHomogeneousSteadyState_iff]
  intro h; have h0 := congrFun h 0; norm_num at h0

/-- Explicit steady-state continuation family $u^\star_\theta(x) = \theta \cos(\pi x)$ on
`(0, 1)` for $\hat{F}(u) = -u$ and $G(u, x) = (1 + \pi^2)\cos(\pi x)$. -/
def paramRDECosineBase (θ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin 1 → ℝ :=
  ![θ * Real.cos (π * x 0)]

theorem paramRDECosineBase_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    paramRDECosineBase θ x = ![θ * Real.cos (π * x 0)] := by rfl

@[simp, grind =]
theorem paramRDECosineBase_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    paramRDECosineBase θ x 0 = θ * Real.cos (π * x 0) := by rfl

private lemma toReal_volume_intervalDomain_pos :
    0 < (volume (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))).toReal := by
  rw [toReal_volume_intervalDomain_zero_one]; norm_num

/-- Non-vacuity witness for `IsParameterizedSteadyState` and `SatisfiesParameterizedRDE`:
`paramRDECosineBase θ` solves the parameterized system on `intervalDomain 0 1` for every
$\theta \in \mathbb{R}$ and matches the canonical spatial-average decomposition. -/
theorem satisfiesParameterizedRDE_cosine_witness (θ : ℝ) :
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D ![1] 1
      (fun v ↦ ![-v 0]) (fun _ x ↦ ![(1 + π ^ 2) * Real.cos (π * x 0)]) θ
      (paramRDECosineBase θ) ∧
    SatisfiesParameterizedRDE (TauCeti.PDE.intervalDomain 0 1) univ outwardNormal1D ![1] 1
      (fun v ↦ ![-v 0]) (fun _ x ↦ ![(1 + π ^ 2) * Real.cos (π * x 0)]) θ
      (fun _ ↦ paramRDECosineBase θ) ∧
    avgReaction (TauCeti.PDE.intervalDomain 0 1)
      (fun v x ↦ ![-v 0 + (1 + π ^ 2) * Real.cos (π * x 0)]) = (fun v ↦ ![-v 0]) := by
  have hspec := cos_pi_mul_scaled_spec θ
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ θ * Real.cos (π * y 0)) =
      (fun s : ℝ ↦ θ * Real.cos (π * s)) ∘ lineEquiv1D.symm := by ext y; simp
  have hss : IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D ![1] 1
      (fun v ↦ ![-v 0]) (fun _ x ↦ ![(1 + π ^ 2) * Real.cos (π * x 0)]) θ
      (paramRDECosineBase θ) := by
    rw [isParameterizedSteadyState_iff]
    refine ⟨fun i ↦ ?_, fun x _ i ↦ ?_, fun x hx i ↦ ?_⟩
    · rw [Fin.eq_zero i]
      change ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ θ * Real.cos (π * y 0)) _
      rw [hcomp]; exact (hspec.1.comp lineEquiv1D.symm.contDiff).contDiffOn.of_le le_top
    · rw [Fin.eq_zero i]
      change (1 : ℝ) * Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ θ * Real.cos (π * y 0)) x +
        1 * (-(θ * Real.cos (π * x 0)) + θ * ((1 + π ^ 2) * Real.cos (π * x 0))) = 0
      rw [hcomp, laplacian_comp_lineEquiv1D_symm, hspec.2.2 (x 0)]; ring
    · rw [Fin.eq_zero i]
      change DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ θ * Real.cos (π * y 0)) x ∧
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ θ * Real.cos (π * y 0)) x
          (outwardNormal1D x) = 0
      rw [hcomp]; exact (neumannBC_intervalDomain_iff _).mpr hspec.2.1 x hx
  exact ⟨hss, hss.satisfiesParameterizedRDE, funext fun v ↦ avgReaction_of_additive
    toReal_volume_intervalDomain_pos (integrableOn_cos_pi_intervalDomain (1 + π ^ 2))
    (integral_cos_pi_intervalDomain (1 + π ^ 2))
    (F := fun v x ↦ ![-v 0 + (1 + π ^ 2) * Real.cos (π * x 0)])
    (F0 := fun v ↦ ![-v 0]) (u := v) fun x _ ↦ by ext i; fin_cases i; simp⟩

/-- Sharpness witness: the uniform $\theta = 0$ steady state `0` fails `IsParameterizedSteadyState`
at $\theta = 1$. -/
theorem not_isParameterizedSteadyState_one_of_zero :
    ¬ IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D ![1] 1
      (fun v ↦ ![-v 0]) (fun _ x ↦ ![(1 + π ^ 2) * Real.cos (π * x 0)]) 1 0 := by
  rw [isParameterizedSteadyState_iff]
  intro h
  have hmem : lineEquiv1D (1 / 3) ∈
      (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, lineEquiv1D_apply_zero]; norm_num
  have heq := h.2.1 (lineEquiv1D (1 / 3)) hmem 0
  simp only [Pi.zero_apply, laplacian_const, mul_zero, Matrix.cons_val_zero, neg_zero, zero_add,
    one_mul, lineEquiv1D_apply_zero] at heq
  rw [show π * (1 / 3) = π / 3 by ring, Real.cos_pi_div_three] at heq
  have hpos : 0 < (1 + π ^ 2) * (1 / 2) := by positivity
  linarith

/-- Non-vacuity witness for `avgReaction` and `hetFluctuation` on `intervalDomain 0 1` for
$F(u, x) = -u + a + b\cos(\pi x)$. -/
theorem avgReaction_affineCosine_intervalDomain (a b : ℝ) (u : Fin 1 → ℝ) :
    let F : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) :=
      fun v x ↦ ![-v 0 + a + b * Real.cos (π * x 0)]
    avgReaction (TauCeti.PDE.intervalDomain 0 1) F u = ![-u 0 + a] ∧
    (∀ x ∈ (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      hetFluctuation (TauCeti.PDE.intervalDomain 0 1) F u x = ![b * Real.cos (π * x 0)]) ∧
    ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      hetFluctuation (TauCeti.PDE.intervalDomain 0 1) F u x = 0 := by
  intro F
  have hadd : ∀ x ∈ (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      F u x = (![-u 0 + a] : Fin 1 → ℝ) + ![b * Real.cos (π * x 0)] := fun x _ ↦ by
    ext i; fin_cases i; simp [F, add_assoc]
  have hF_cont : Continuous (fun t : ℝ ↦ (![-u 0 + a + b * Real.cos (π * t)] : Fin 1 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i; dsimp; fun_prop
  exact ⟨avgReaction_of_additive toReal_volume_intervalDomain_pos
      (integrableOn_cos_pi_intervalDomain b) (integral_cos_pi_intervalDomain b)
      (F0 := fun _ ↦ ![-u 0 + a]) hadd,
    fun x hx ↦ hetFluctuation_of_additive toReal_volume_intervalDomain_pos
      (integrableOn_cos_pi_intervalDomain b) (integral_cos_pi_intervalDomain b)
      (F0 := fun _ ↦ ![-u 0 + a]) hadd hx,
    integral_hetFluctuation_eq_zero toReal_volume_intervalDomain_pos
      (integrableOn_intervalDomain_zero_one_of_continuousOn hF_cont.continuousOn)⟩

/-- Sharpness of the finite nonzero volume guard in `integral_hetFluctuation_eq_zero`: on `⊤`,
$F(u, x) = \exp(-x^2)$ is integrable over `⊤`, yet `avgReaction ⊤ F u = 0` and
$\int_\top \mathrm{hetFluctuation} \ne 0$. -/
theorem exists_infinite_volume_integral_hetFluctuation_ne_zero :
    ∃ (F : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ)) (u : Fin 1 → ℝ),
      IntegrableOn (F u) ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :
        Set (EuclideanSpace ℝ (Fin 1))) volume ∧
      avgReaction (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) F u = 0 ∧
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))),
        hetFluctuation (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) F u x ≠ 0 := by
  let F : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) :=
    fun _ x ↦ ![Real.exp (-(x 0 ^ 2))]
  have hmp : MeasurePreserving lineEquiv1D.symm volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
  have hF_univ : Integrable (F 0) volume := by
    have hg : Integrable (fun t : ℝ ↦ (![Real.exp (-(t ^ 2))] : Fin 1 → ℝ)) volume := by
      rw [integrable_pi_iff]
      intro i; fin_cases i; simpa using integrable_exp_neg_mul_sq zero_lt_one
    rw [show F 0 = (fun t : ℝ ↦ (![Real.exp (-(t ^ 2))] : Fin 1 → ℝ)) ∘ lineEquiv1D.symm from
      funext fun x ↦ funext fun i ↦ by fin_cases i; simp [F] ]
    exact (hmp.integrable_comp_emb lineEquiv1D.symm.toHomeomorph.measurableEmbedding).mpr hg
  have havg : avgReaction (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) F 0 = 0 := by
    rw [avgReaction_def, show (volume ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :
      Set (EuclideanSpace ℝ (Fin 1)))).toReal = 0 by simp, inv_zero, zero_smul]
  refine ⟨F, 0, by rw [Opens.coe_top, integrableOn_univ]; exact hF_univ, havg, fun hzero ↦ ?_⟩
  rw [show hetFluctuation (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) F 0 = F 0 from
      funext fun x ↦ by rw [hetFluctuation_def, havg, sub_zero],
    Opens.coe_top, Measure.restrict_univ] at hzero
  have heval := congrFun hzero 0
  rw [eval_integral (integrable_pi_iff.mp hF_univ),
    show (fun x : EuclideanSpace ℝ (Fin 1) ↦ F 0 x 0) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(lineEquiv1D.symm x ^ 2)) from
      funext fun x ↦ by simp [F],
    hmp.integral_comp lineEquiv1D.symm.toHomeomorph.measurableEmbedding
      (fun t : ℝ ↦ Real.exp (-(t ^ 2))),
    show ∫ t : ℝ, Real.exp (-(t ^ 2)) = √π by simpa using integral_gaussian (1 : ℝ)] at heval
  have hpos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  simp only [Pi.zero_apply] at heval; linarith

end Witnesses

end Papers.arxiv_2301_08373
