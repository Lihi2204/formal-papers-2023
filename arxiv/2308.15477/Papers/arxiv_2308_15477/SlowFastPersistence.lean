module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Amakhin, Anton Chizhov, Guillaume
   Girier, Mathieu Desroches, Jan Sieber, Serafim Rodrigues, "Observing hidden neuronal states
   in experiments", arXiv:2308.15477 (v3), https://arxiv.org/abs/2308.15477. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Fenichel.Defs
public import PaperLib.Dynamics.Flow.Fenichel.Persistence
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2308_15477.Models

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Normal Hyperbolicity and Fenichel Slow-Fast Persistence of the VC Critical Curve

This module formalizes the multiple-timescale geometric singular perturbation theory (GSPT)
analysis in the Main Text of Amakhin et al. (`arXiv:2308.15477v3`, lines 181–239 and
`\cite{fenichel1979}`):

1. **Critical equilibrium manifold `S^0`**: for the voltage-clamp (VC) fast-slow vector field
   `ConductanceMembrane.vcSlowFastField M g_c \varepsilon \Delta_V` at `\varepsilon = 0`, any
   `C^r` (`1 \le r`) equilibrium branch `V_{\mathrm{h}} \mapsto y_{\mathrm{eq}}(V_{\mathrm{h}})`
   gives a one-dimensional `C^r` critical submanifold `vcCriticalGraph y_eq` (in `(V_h, y)`
   coordinates) and `vcCriticalCurve y_eq` (in `(y, V_h)` coordinates).
2. **Normal hyperbolicity (`Dynamics.IsNormallyHyperbolicEquilSet`)**: whenever the fast-subsystem
   Jacobian `D_y (M.\mathrm{vcVectorField}\,g_{\mathrm{c}}\,V_{\mathrm{h}})` at
   `y_{\mathrm{eq}}(V_{\mathrm{h}})` has complexified spectrum disjoint from the imaginary axis
   (in particular, when its eigenvalues satisfy `\mathrm{Re}(\mu) < 0` under the SI Section S5
   Gershgorin Hurwitz criterion), `vcCriticalGraph y_eq` and `vcCriticalCurve y_eq` are normally
   hyperbolic equilibrium manifolds of dimension `1`.
3. **Fenichel persistence with uniform `C^1`-proximity
   (`Dynamics.fenichel_criticalManifold_localPersistence`)**: on any compact
   `V_{\mathrm{h}}`-interval `[c, d]` whose critical segment `K^0 \subseteq S^0` lies in `\Omega`,
   for every proximity tolerance `\delta > 0` there exists `\varepsilon_0 > 0` such that for all
   `|\varepsilon| \le \varepsilon_0`, the perturbed VC slow-fast vector field
   `M.\mathrm{vcSlowFastField}\,g_{\mathrm{c}}\,\varepsilon\,\Delta_V` admits a `C^r` locally
   flow-invariant slow manifold `S^\varepsilon` contained in the `\delta`-neighborhood of `K^0`
   and containing a compact segment `K^\varepsilon` related to `K^0` by a subspace
   `C^r`-diffeomorphism `\Phi` that is `\delta`-close to the identity in `C^1(K^0)`
   (`Φ.IsC1CloseToId δ`).
4. **Non-vacuous domain witness**: `passiveLeak_vcSlowFast_localPersistence` verifies all
   regularity, normal hyperbolicity, and `C^1`-close Fenichel persistence hypotheses jointly on a
   passive-leak `ConductanceMembrane Unit`.

## Main declarations

- `Papers.arxiv_2308_15477.vcSlowFastSwappedField`: VC slow-fast vector field in
  `(V_{\mathrm{h}}, y) \in \mathbb{R} \times (\mathrm{Option}\,\iota \to \mathbb{R})` coordinates.
- `Papers.arxiv_2308_15477.vcCriticalGraph`, `Papers.arxiv_2308_15477.vcCriticalCurve`:
  one-dimensional critical equilibrium manifolds of the `\varepsilon = 0` VC system.
- `Papers.arxiv_2308_15477.vcCriticalGraph_isCkSubmanifold`,
  `Papers.arxiv_2308_15477.vcCriticalCurve_isCkSubmanifold`: `C^r` submanifold structure.
- `Papers.arxiv_2308_15477.vcCriticalGraph_isNormallyHyperbolic`,
  `Papers.arxiv_2308_15477.vcCriticalCurve_isNormallyHyperbolic`: normal hyperbolicity from
  transversal hyperbolicity of the fast VC Jacobian.
- `Papers.arxiv_2308_15477.vcSlowFastField_localPersistence`: local Fenichel persistence of
  `S^\varepsilon` with uniform `C^1`-proximity for
  `M.\mathrm{vcSlowFastField}\,g_{\mathrm{c}}\,\varepsilon\,\Delta_V`.
- `Papers.arxiv_2308_15477.passiveLeakMembrane`, `Papers.arxiv_2308_15477.passiveLeakEqCurve`,
  `Papers.arxiv_2308_15477.passiveLeak_vcSlowFast_localPersistence`: concrete domain witness.

## Source correspondence

- `ACGDSR_main_and_SI.tex`:
  - Eqs. `\eqref{eq:VCSR}`, `\eqref{eq:VCSRfast1eq}` (lines 181–187, 202–213):
    `vcSlowFastSwappedField`, `vcCriticalGraph`, `vcCriticalCurve`,
    `vcCriticalGraph_isCkSubmanifold`, `vcCriticalCurve_isCkSubmanifold`.
  - Lines 212–213 (normal hyperbolicity of `S^0` at `\varepsilon = 0`):
    `vcCriticalGraph_isNormallyHyperbolic`, `vcCriticalCurve_isNormallyHyperbolic`.
  - Lines 230–239 (`\cite{fenichel1979}`, persistence of slow manifold `S^\varepsilon` up to
    `O(\varepsilon)`): `vcSlowFastField_localPersistence`,
    `passiveLeak_vcSlowFast_localPersistence`.
-/

public section

namespace Papers.arxiv_2308_15477

noncomputable section

section PhaseDefinitions

variable {ι : Type*} [Fintype ι]

/-- Coordinate-swapped VC slow-fast vector field
`(V_{\mathrm{h}}, y) \mapsto (\varepsilon \Delta_V, M.\mathrm{vcVectorField}\,g_{\mathrm{c}})`
on `\mathbb{R} \times (\mathrm{Option}\,\iota \to \mathbb{R})`. -/
def vcSlowFastSwappedField (M : ConductanceMembrane ι) (g_c ε Δ_V : ℝ)
    (p : ℝ × (Option ι → ℝ)) : ℝ × (Option ι → ℝ) :=
  (ε * Δ_V, M.vcVectorField g_c p.1 p.2)

@[simp] theorem vcSlowFastSwappedField_fst (M : ConductanceMembrane ι) (g_c ε Δ_V : ℝ)
    (p : ℝ × (Option ι → ℝ)) :
    (vcSlowFastSwappedField M g_c ε Δ_V p).1 = ε * Δ_V := by
  unfold vcSlowFastSwappedField; rfl

@[simp] theorem vcSlowFastSwappedField_snd (M : ConductanceMembrane ι) (g_c ε Δ_V : ℝ)
    (p : ℝ × (Option ι → ℝ)) :
    (vcSlowFastSwappedField M g_c ε Δ_V p).2 = M.vcVectorField g_c p.1 p.2 := by
  unfold vcSlowFastSwappedField; rfl

end PhaseDefinitions

section CriticalManifoldGeometry

variable {ι : Type*}

/-- Critical manifold `S^0` in `(V_{\mathrm{h}}, y)` coordinates as the graph
`\{(V_{\mathrm{h}}, y_{\mathrm{eq}}(V_{\mathrm{h}}))\}` of a smooth equilibrium curve
`y_{\mathrm{eq}} : \mathbb{R} \to (\mathrm{Option}\,\iota \to \mathbb{R})`. -/
def vcCriticalGraph (y_eq : ℝ → (Option ι → ℝ)) : Set (ℝ × (Option ι → ℝ)) :=
  Dynamics.graphSet y_eq

/-- Critical manifold `S^0` in `(y, V_{\mathrm{h}})` phase-space coordinates
`\{(y_{\mathrm{eq}}(V_{\mathrm{h}}), V_{\mathrm{h}}) \mid V_{\mathrm{h}} \in \mathbb{R}\}`. -/
def vcCriticalCurve (y_eq : ℝ → (Option ι → ℝ)) : Set ((Option ι → ℝ) × ℝ) :=
  Set.range fun V_h : ℝ ↦ (y_eq V_h, V_h)

private def swapPhaseCLE (ι : Type*) :
    ((Option ι → ℝ) × ℝ) ≃L[ℝ] (ℝ × (Option ι → ℝ)) :=
  ContinuousLinearEquiv.prodComm ℝ (Option ι → ℝ) ℝ

private lemma vcCriticalCurve_eq_preimage (y_eq : ℝ → (Option ι → ℝ)) :
    vcCriticalCurve y_eq = (swapPhaseCLE ι) ⁻¹' vcCriticalGraph y_eq := by
  ext ⟨y, V_h⟩
  simp [vcCriticalCurve, vcCriticalGraph, swapPhaseCLE, eq_comm]

/-- `vcCriticalGraph y_eq` is a `1`-dimensional `C^r` submanifold of
`\mathbb{R} \times (\mathrm{Option}\,\iota \to \mathbb{R})` whenever `y_{\mathrm{eq}}` is `C^r`
(`1 \le r`). -/
theorem vcCriticalGraph_isCkSubmanifold [Fintype ι] {r : ℕ∞} (hr : 1 ≤ r)
    {y_eq : ℝ → (Option ι → ℝ)} (hy : ContDiff ℝ r y_eq) :
    Dynamics.IsCkSubmanifold r Set.univ (vcCriticalGraph y_eq) 1 := by
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [← hfin]
  exact Dynamics.isCkSubmanifold_graphSet hr hy

/-- `vcCriticalCurve y_eq` is a `1`-dimensional `C^r` submanifold of
`(\mathrm{Option}\,\iota \to \mathbb{R}) \times \mathbb{R}` whenever `y_{\mathrm{eq}}` is
`C^r` (`1 \le r`). -/
theorem vcCriticalCurve_isCkSubmanifold [Fintype ι] {r : ℕ∞} (hr : 1 ≤ r)
    {y_eq : ℝ → (Option ι → ℝ)} (hy : ContDiff ℝ r y_eq) :
    Dynamics.IsCkSubmanifold r Set.univ (vcCriticalCurve y_eq) 1 := by
  have hbase := vcCriticalGraph_isCkSubmanifold hr hy
  refine ⟨hr, Set.subset_univ _, ?_⟩
  rintro ⟨y, V_h⟩ ⟨V₀, hpt⟩
  injection hpt with hy_eq hV_eq
  subst hy_eq hV_eq
  obtain ⟨c⟩ := hbase.2.2 (V₀, y_eq V₀) rfl
  let e := swapPhaseCLE ι
  refine ⟨{
    U := c.U
    W := e ⁻¹' c.W
    φ := fun u ↦ e.symm (c.φ u)
    ψ := fun z ↦ c.ψ (e z)
    isOpen_U := c.isOpen_U
    zero_mem_U := c.zero_mem_U
    isOpen_W := c.isOpen_W.preimage e.continuous
    center_mem_W := by simpa [e, swapPhaseCLE] using c.center_mem_W
    W_subset := Set.subset_univ _
    contDiffOn_φ := e.symm.contDiff.comp_contDiffOn c.contDiffOn_φ
    φ_zero := by simp [c.φ_zero, e, swapPhaseCLE]
    contDiffOn_ψ := c.contDiffOn_ψ.comp e.contDiff.contDiffOn (fun _ hz ↦ hz)
    ψ_center := by simpa [e, swapPhaseCLE] using c.ψ_center
    image_φ := by
      ext z
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, vcCriticalCurve_eq_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmem : c.φ u ∈ vcCriticalGraph y_eq ∩ c.W := c.image_φ ▸ ⟨u, hu, rfl⟩
        exact ⟨by simpa [e] using hmem.1, by simpa [e] using hmem.2⟩
      · rintro ⟨hzG, hzW⟩
        have hmem : e z ∈ c.φ '' c.U := c.image_φ.symm ▸ ⟨hzG, hzW⟩
        rcases hmem with ⟨u, hu, hφu⟩
        exact ⟨u, hu, by simp [hφu]⟩
    left_inv := fun u hu ↦ c.left_inv u hu
    right_inv := fun z hz ↦ by
      have hz' : e z ∈ vcCriticalGraph y_eq ∩ c.W := by
        rw [vcCriticalCurve_eq_preimage] at hz
        exact ⟨hz.1, hz.2⟩
      have hr' := c.right_inv (e z) hz'
      exact e.injective (by simpa using hr') }⟩

/-! ### Normal Hyperbolicity of the VC Critical Manifold -/

private noncomputable def normalSubspaceSwapped (ι : Type*) :
    Submodule ℝ (ℝ × (Option ι → ℝ)) :=
  LinearMap.range (LinearMap.inr ℝ ℝ (Option ι → ℝ))

private lemma isCompl_graphRange_normalSubspace (dy : ℝ →L[ℝ] (Option ι → ℝ)) :
    IsCompl
      (LinearMap.range ((ContinuousLinearMap.id ℝ ℝ).prod dy).toLinearMap)
      (normalSubspaceSwapped ι) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro ⟨u, w⟩ ⟨a, ha⟩ ⟨b, hb⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, Prod.mk.injEq, LinearMap.inr_apply] at ha hb
    rcases ha with ⟨rfl, rfl⟩
    rcases hb with ⟨ha0, rfl⟩
    subst ha0
    simp
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨u, w⟩ _
    have hsplit : (u, w) = (u, dy u) + (0, w - dy u) := by ext <;> simp
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨w - dy u, rfl⟩

private noncomputable def normalSubspaceEquiv (ι : Type*) :
    (Option ι → ℝ) ≃ₗ[ℝ] ↥(normalSubspaceSwapped ι) where
  toFun w := ⟨(0, w), ⟨w, rfl⟩⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨u, w⟩, ⟨w', hw'⟩⟩
    injection hw' with hu hw
    subst hu hw
    rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

end CriticalManifoldGeometry

section NormalHyperbolicityAndPersistence

variable {ι : Type*} [Fintype ι]

private lemma vcSlowFastField_eq_conj_swapped (M : ConductanceMembrane ι) (g_c ε Δ_V : ℝ)
    (z : (Option ι → ℝ) × ℝ) :
    M.vcSlowFastField g_c ε Δ_V z =
      (swapPhaseCLE ι).symm (vcSlowFastSwappedField M g_c ε Δ_V (swapPhaseCLE ι z)) := by
  ext <;> simp [swapPhaseCLE]

/-- Normal hyperbolicity of `vcCriticalGraph y_eq` for `vcSlowFastSwappedField M g_c 0 Δ_V`
whenever `y_{\mathrm{eq}}` is `C^1` and solves
`M.\mathrm{vcVectorField}\,g_{\mathrm{c}}\,V_{\mathrm{h}}\,(y_{\mathrm{eq}}(V_{\mathrm{h}})) = 0`,
`vcSlowFastSwappedField M g_c 0 Δ_V` is differentiable along `vcCriticalGraph y_eq`, and at each
`V_{\mathrm{h}}` the fast-subsystem derivative `w \mapsto \mathrm{d}F_0(0, w)_2` has complexified
spectrum disjoint from `i\mathbb{R}`. -/
theorem vcCriticalGraph_isNormallyHyperbolic (M : ConductanceMembrane ι) (g_c Δ_V : ℝ)
    {y_eq : ℝ → (Option ι → ℝ)} (hy : ContDiff ℝ 1 y_eq)
    (heq : ∀ V_h : ℝ, M.vcVectorField g_c V_h (y_eq V_h) = 0)
    (hdiff : ∀ V_h : ℝ,
      DifferentiableAt ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V_h, y_eq V_h))
    (hspec : ∀ V_h : ℝ,
      ∀ z ∈ Dynamics.complexifiedSpectrum
        (LinearMap.snd ℝ ℝ (Option ι → ℝ) ∘ₗ
          ((fderiv ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V_h, y_eq V_h)).toLinearMap ∘ₗ
            LinearMap.inr ℝ ℝ (Option ι → ℝ))),
        z.re ≠ 0) :
    Dynamics.IsNormallyHyperbolicEquilSet
      (vcSlowFastSwappedField M g_c 0 Δ_V) (vcCriticalGraph y_eq) 1 := by
  refine ⟨vcCriticalGraph_isCkSubmanifold le_rfl hy, ?_, ?_⟩
  · rintro ⟨V_h, y⟩ hy_mem
    have hy' : y = y_eq V_h := hy_mem
    subst hy'
    refine ⟨?_, hdiff V_h⟩
    ext <;> simp [heq V_h]
  · rintro ⟨V_h, y⟩ hy_mem
    have hy' : y = y_eq V_h := hy_mem
    subst hy'
    have htan :
        Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (vcCriticalGraph y_eq) (V_h, y_eq V_h) =
          LinearMap.range ((ContinuousLinearMap.id ℝ ℝ).prod (fderiv ℝ y_eq V_h)).toLinearMap := by
      have hg := Dynamics.geomTangentSubspace_graphSet (le_rfl : (1 : ℕ∞) ≤ 1) hy V_h
      change Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (Dynamics.graphSet y_eq)
        (V_h, y_eq V_h) = _
      exact hg
    let L : (ℝ × (Option ι → ℝ)) →ₗ[ℝ] (ℝ × (Option ι → ℝ)) :=
      (fderiv ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V_h, y_eq V_h)).toLinearMap
    have hL_fst : ∀ p : ℝ × (Option ι → ℝ), (L p).1 = 0 := by
      intro p
      have hd1 : HasFDerivAt
          (fun q : ℝ × (Option ι → ℝ) ↦ (vcSlowFastSwappedField M g_c 0 Δ_V q).1)
          ((ContinuousLinearMap.fst ℝ ℝ (Option ι → ℝ)).comp
            (fderiv ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V_h, y_eq V_h)))
          (V_h, y_eq V_h) :=
        (ContinuousLinearMap.fst ℝ ℝ (Option ι → ℝ)).hasFDerivAt.comp
          (V_h, y_eq V_h) (hdiff V_h).hasFDerivAt
      have hd0 : HasFDerivAt
          (fun q : ℝ × (Option ι → ℝ) ↦ (vcSlowFastSwappedField M g_c 0 Δ_V q).1)
          (0 : (ℝ × (Option ι → ℝ)) →L[ℝ] ℝ) (V_h, y_eq V_h) := by
        have hfn : (fun q : ℝ × (Option ι → ℝ) ↦ (vcSlowFastSwappedField M g_c 0 Δ_V q).1) =
            fun _ ↦ (0 : ℝ) := by
          ext q; simp
        rw [hfn]
        exact hasFDerivAt_const (0 : ℝ) (V_h, y_eq V_h)
      have heq0 := hd1.unique hd0
      exact DFunLike.congr_fun heq0 p
    have hN_inv : ∀ v ∈ normalSubspaceSwapped ι, L v ∈ normalSubspaceSwapped ι := by
      rintro _ ⟨w, rfl⟩
      refine ⟨(L (0, w)).2, ?_⟩
      ext
      · exact (hL_fst (0, w)).symm
      · rfl
    refine ⟨normalSubspaceSwapped ι, ?_, hN_inv, fun z hz ↦ ?_⟩
    · rw [htan]
      exact isCompl_graphRange_normalSubspace (fderiv ℝ y_eq V_h)
    · let e := normalSubspaceEquiv ι
      have hconj : e.symm.conj (L.restrict hN_inv) =
          LinearMap.snd ℝ ℝ (Option ι → ℝ) ∘ₗ (L ∘ₗ LinearMap.inr ℝ ℝ (Option ι → ℝ)) := by
        apply LinearMap.ext
        intro w
        rfl
      have hz' : z ∈ Dynamics.complexifiedSpectrum (L.restrict hN_inv) := hz
      rw [← Dynamics.complexifiedSpectrum_conj e.symm (L.restrict hN_inv), hconj] at hz'
      exact hspec V_h z hz'

/-- Normal hyperbolicity of `vcCriticalCurve y_eq` for `M.vcSlowFastField g_c 0 Δ_V`
in `(y, V_{\mathrm{h}})` phase-space coordinates. -/
theorem vcCriticalCurve_isNormallyHyperbolic (M : ConductanceMembrane ι) (g_c Δ_V : ℝ)
    {y_eq : ℝ → (Option ι → ℝ)} (hy : ContDiff ℝ 1 y_eq)
    (heq : ∀ V_h : ℝ, M.vcVectorField g_c V_h (y_eq V_h) = 0)
    (hdiff : ∀ V_h : ℝ,
      DifferentiableAt ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V_h, y_eq V_h))
    (hspec : ∀ V_h : ℝ,
      ∀ z ∈ Dynamics.complexifiedSpectrum
        (LinearMap.snd ℝ ℝ (Option ι → ℝ) ∘ₗ
          ((fderiv ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V_h, y_eq V_h)).toLinearMap ∘ₗ
            LinearMap.inr ℝ ℝ (Option ι → ℝ))),
        z.re ≠ 0) :
    Dynamics.IsNormallyHyperbolicEquilSet
      (M.vcSlowFastField g_c 0 Δ_V) (vcCriticalCurve y_eq) 1 := by
  have hnh := vcCriticalGraph_isNormallyHyperbolic M g_c Δ_V hy heq hdiff hspec
  let e := swapPhaseCLE ι
  have hconj : ∀ z, M.vcSlowFastField g_c 0 Δ_V z =
      e.symm (vcSlowFastSwappedField M g_c 0 Δ_V (e z)) :=
    vcSlowFastField_eq_conj_swapped M g_c 0 Δ_V
  refine ⟨vcCriticalCurve_isCkSubmanifold le_rfl hy, ?_, ?_⟩
  · rintro ⟨y, V_h⟩ ⟨V₀, hpt⟩
    injection hpt with hy_eq hV_eq
    subst hy_eq hV_eq
    refine ⟨?_, ?_⟩
    · ext <;> simp [heq V₀]
    · have hpt_e : e (y_eq V₀, V₀) = (V₀, y_eq V₀) := by ext <;> simp [e, swapPhaseCLE]
      have hd_sw : DifferentiableAt ℝ (vcSlowFastSwappedField M g_c 0 Δ_V)
          (e (y_eq V₀, V₀)) := by
        rw [hpt_e]
        exact hdiff V₀
      have hcomp : DifferentiableAt ℝ
          (fun z ↦ e.symm (vcSlowFastSwappedField M g_c 0 Δ_V (e z))) (y_eq V₀, V₀) :=
        e.symm.differentiableAt.comp (y_eq V₀, V₀) (hd_sw.comp (y_eq V₀, V₀) e.differentiableAt)
      have hfn : M.vcSlowFastField g_c 0 Δ_V =
          fun z ↦ e.symm (vcSlowFastSwappedField M g_c 0 Δ_V (e z)) := funext hconj
      rw [hfn]
      exact hcomp
  · rintro ⟨y, V_h⟩ ⟨V₀, hpt⟩
    injection hpt with hy_eq hV_eq
    subst hy_eq hV_eq
    obtain ⟨N, hc, hN_inv, hN_spec⟩ := hnh.2.2 (V₀, y_eq V₀) rfl
    let L₀ : (ℝ × (Option ι → ℝ)) →ₗ[ℝ] (ℝ × (Option ι → ℝ)) :=
      (fderiv ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V₀, y_eq V₀)).toLinearMap
    let L : ((Option ι → ℝ) × ℝ) →ₗ[ℝ] ((Option ι → ℝ) × ℝ) :=
      (fderiv ℝ (M.vcSlowFastField g_c 0 Δ_V) (y_eq V₀, V₀)).toLinearMap
    have hL_eq : L = e.symm.toLinearEquiv.conj L₀ := by
      have hpt_e : e (y_eq V₀, V₀) = (V₀, y_eq V₀) := by ext <;> simp [e, swapPhaseCLE]
      have hf0 : HasFDerivAt (vcSlowFastSwappedField M g_c 0 Δ_V)
          (fderiv ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V₀, y_eq V₀))
          (e (y_eq V₀, V₀)) := by
        rw [hpt_e]
        exact (hdiff V₀).hasFDerivAt
      have hf : HasFDerivAt (M.vcSlowFastField g_c 0 Δ_V)
          ((e.symm : (ℝ × (Option ι → ℝ)) →L[ℝ] ((Option ι → ℝ) × ℝ)).comp
            ((fderiv ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V₀, y_eq V₀)).comp
              (e : ((Option ι → ℝ) × ℝ) →L[ℝ] (ℝ × (Option ι → ℝ)))))
          (y_eq V₀, V₀) := by
        have hfn : M.vcSlowFastField g_c 0 Δ_V =
            fun z ↦ e.symm (vcSlowFastSwappedField M g_c 0 Δ_V (e z)) := funext hconj
        rw [hfn]
        exact e.symm.hasFDerivAt.comp (y_eq V₀, V₀) (hf0.comp (y_eq V₀, V₀) e.hasFDerivAt)
      dsimp only [L]
      rw [hf.fderiv]
      apply LinearMap.ext
      intro w
      rfl
    let N' : Submodule ℝ ((Option ι → ℝ) × ℝ) := N.comap e.toLinearMap
    have hN'_inv : ∀ w ∈ N', L w ∈ N' := by
      intro w hw
      rw [Submodule.mem_comap] at hw ⊢
      rw [hL_eq]
      change e (e.symm (L₀ (e w))) ∈ N
      rw [e.apply_symm_apply]
      exact hN_inv (e w) hw
    have htan_eq :
        Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (vcCriticalCurve y_eq) (y_eq V₀, V₀) =
          (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (vcCriticalGraph y_eq)
            (V₀, y_eq V₀)).comap e.toLinearMap := by
      rw [Dynamics.geomTangentSubspace_def, Dynamics.geomTangentSubspace_def]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro w ⟨γ, hγc, hγ0, hγM, hγd⟩
        change e w ∈ Submodule.span ℝ
          (Dynamics.curveVelocitySet (1 : WithTop ℕ∞) (vcCriticalGraph y_eq) (V₀, y_eq V₀))
        refine Submodule.subset_span ⟨fun t ↦ e (γ t),
          e.contDiff.comp (hγc.of_le le_rfl), by simp [hγ0, e, swapPhaseCLE], ?_, ?_⟩
        · filter_upwards [hγM] with t ht
          rw [vcCriticalCurve_eq_preimage] at ht
          exact ht
        · exact e.hasFDerivAt.comp_hasDerivAt 0 hγd
      · intro w hw
        have hw' : e w ∈ Submodule.span ℝ
            (Dynamics.curveVelocitySet (1 : WithTop ℕ∞) (vcCriticalGraph y_eq) (V₀, y_eq V₀)) :=
          hw
        have himg : w ∈ (Submodule.span ℝ
            (Dynamics.curveVelocitySet (1 : WithTop ℕ∞) (vcCriticalGraph y_eq)
              (V₀, y_eq V₀))).map e.symm.toLinearMap :=
          ⟨e w, hw', e.symm_apply_apply w⟩
        rw [Submodule.map_span] at himg
        refine Submodule.span_mono ?_ himg
        rintro _ ⟨v, ⟨γ, hγc, hγ0, hγM, hγd⟩, rfl⟩
        refine ⟨fun t ↦ e.symm (γ t), e.symm.contDiff.comp (hγc.of_le le_rfl), ?_, ?_,
          e.symm.hasFDerivAt.comp_hasDerivAt 0 hγd⟩
        · simp [hγ0, e, swapPhaseCLE]
        · filter_upwards [hγM] with t ht
          rw [vcCriticalCurve_eq_preimage, Set.mem_preimage, e.apply_symm_apply]
          exact ht
    have hcompl_N' : IsCompl
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) (vcCriticalCurve y_eq) (y_eq V₀, V₀))
        N' := by
      rw [htan_eq]
      constructor
      · rw [Submodule.disjoint_def]
        intro w hw1 hw2
        have he0 : e w = 0 := Submodule.disjoint_def.mp hc.disjoint (e w) hw1 hw2
        exact e.injective (he0.trans e.map_zero.symm)
      · rw [codisjoint_iff, eq_top_iff]
        intro w _
        have hmem : e w ∈ Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
            (vcCriticalGraph y_eq) (V₀, y_eq V₀) ⊔ N := by
          rw [hc.codisjoint.eq_top]
          trivial
        rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
        have hsplit : w = e.symm a + e.symm b := by
          apply e.injective
          simp [hab]
        rw [hsplit]
        refine Submodule.add_mem_sup ?_ ?_
        · change e (e.symm a) ∈ Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
            (vcCriticalGraph y_eq) (V₀, y_eq V₀)
          simpa using ha
        · change e (e.symm b) ∈ N
          simpa using hb
    refine ⟨N', hcompl_N', fun w hw ↦ hN'_inv w hw, fun z hz ↦ ?_⟩
    let φN : ↥N' ≃ₗ[ℝ] ↥N :=
      { toFun := fun p ↦ ⟨e p.1, p.2⟩
        invFun := fun q ↦ ⟨e.symm q.1, by simp [N', q.2]⟩
        left_inv := fun p ↦ Subtype.ext (e.symm_apply_apply p.1)
        right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.1)
        map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _) }
    have hconj_N : φN.conj (L.restrict hN'_inv) = L₀.restrict hN_inv := by
      apply LinearMap.ext
      rintro ⟨q, hq⟩
      apply Subtype.ext
      change e (L (e.symm q)) = L₀ q
      rw [hL_eq]
      change e (e.symm (L₀ (e (e.symm q)))) = L₀ q
      simp
    have hz' : z ∈ Dynamics.complexifiedSpectrum (L.restrict hN'_inv) := hz
    rw [← Dynamics.complexifiedSpectrum_conj φN (L.restrict hN'_inv), hconj_N] at hz'
    exact hN_spec z hz'

/-! ### Fenichel Local Persistence of the Slow VC Manifold `S^\varepsilon` -/

private lemma isC1CloseOn_vcSlowFastField (M : ConductanceMembrane ι) (g_c ε Δ_V : ℝ)
    (Λ : Set ((Option ι → ℝ) × ℝ)) :
    Dynamics.IsC1CloseOn (M.vcSlowFastField g_c 0 Δ_V) (M.vcSlowFastField g_c ε Δ_V) Λ
      |ε * Δ_V| := by
  rw [Dynamics.isC1CloseOn_iff]
  refine ⟨abs_nonneg _, fun z _ ↦ ⟨?_, ?_⟩⟩
  · have hdiff : M.vcSlowFastField g_c 0 Δ_V z - M.vcSlowFastField g_c ε Δ_V z =
        (0, -(ε * Δ_V)) := by
      ext <;> simp
    rw [hdiff, Prod.norm_def]
    simp only [norm_zero, norm_neg, norm_mul, Real.norm_eq_abs, abs_mul, sup_le_iff, le_refl,
      and_true]
    positivity
  · have hrel : M.vcSlowFastField g_c ε Δ_V =
        fun w ↦ M.vcSlowFastField g_c 0 Δ_V w + ((0 : Option ι → ℝ), ε * Δ_V) := by
      ext w <;> simp
    have hfd : fderiv ℝ (M.vcSlowFastField g_c ε Δ_V) z =
        fderiv ℝ (M.vcSlowFastField g_c 0 Δ_V) z := by
      rw [hrel]
      exact fderiv_add_const _
    rw [hfd, sub_self, norm_zero]
    exact abs_nonneg _

/-- **Fenichel slow-fast persistence of the VC critical curve (`\cite{fenichel1979}`, lines
230–239)**: let `y_{\mathrm{eq}} : \mathbb{R} \to (\mathrm{Option}\,\iota \to \mathbb{R})` be a
`C^r` (`1 \le r`) equilibrium branch of `M.\mathrm{vcVectorField}\,g_{\mathrm{c}}\,V_{\mathrm{h}}`
such that `vcCriticalCurve y_eq` is normally hyperbolic for
`M.\mathrm{vcSlowFastField}\,g_{\mathrm{c}}\,0\,\Delta_V`, and let
`M.\mathrm{vcSlowFastField}\,g_{\mathrm{c}}\,\varepsilon\,\Delta_V` be `C^r` on an open domain
`\Omega` containing the compact critical segment
`K = \{(y_{\mathrm{eq}}(V_{\mathrm{h}}), V_{\mathrm{h}}) \mid V_{\mathrm{h}} \in [c, d]\}`.
Then for every proximity tolerance `\delta > 0` there exists `\varepsilon_0 > 0` such that for
every `|\varepsilon| \le \varepsilon_0`, the perturbed VC slow-fast system admits a
`1`-dimensional `C^r` locally flow-invariant slow manifold `S^\varepsilon \subseteq \Omega`
contained in the closed `\delta`-neighborhood of `K`, together with a compact subset
`K^\varepsilon \subseteq S^\varepsilon` and a subspace `C^r`-diffeomorphism
`\Phi \colon K \to K^\varepsilon` that is `\delta`-close to the identity in `C^1(K)`
(`Φ.IsC1CloseToId δ`, implying pointwise displacement `\mathrm{dist}(\Phi(x), x) \le \delta` and
Hausdorff distance `\mathrm{hausdorffDist}(K, K^\varepsilon) \le \delta`). -/
theorem vcSlowFastField_localPersistence (M : ConductanceMembrane ι) (g_c Δ_V : ℝ)
    {r : ℕ} (hr : 1 ≤ r)
    {y_eq : ℝ → (Option ι → ℝ)} (hy : ContDiff ℝ r y_eq)
    (heq : ∀ V_h : ℝ, M.vcVectorField g_c V_h (y_eq V_h) = 0)
    (hdiff0 : ∀ V_h : ℝ,
      DifferentiableAt ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V_h, y_eq V_h))
    (hspec : ∀ V_h : ℝ,
      ∀ z ∈ Dynamics.complexifiedSpectrum
        (LinearMap.snd ℝ ℝ (Option ι → ℝ) ∘ₗ
          ((fderiv ℝ (vcSlowFastSwappedField M g_c 0 Δ_V) (V_h, y_eq V_h)).toLinearMap ∘ₗ
            LinearMap.inr ℝ ℝ (Option ι → ℝ))),
        z.re ≠ 0)
    {Ω : Set ((Option ι → ℝ) × ℝ)} (hΩ_open : IsOpen Ω)
    (hF_smooth : ∀ ε : ℝ, ContDiffOn ℝ r (M.vcSlowFastField g_c ε Δ_V) Ω)
    {c d : ℝ}
    (hK_sub : ((fun V_h : ℝ ↦ (y_eq V_h, V_h)) '' Set.Icc c d) ⊆ Ω) :
    ∀ δ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ M' K' : Set ((Option ι → ℝ) × ℝ),
        ∃ Φ : Dynamics.SubspaceCkDiffeomorph r
          ((fun V_h : ℝ ↦ (y_eq V_h, V_h)) '' Set.Icc c d) K',
          K' ⊆ M' ∧
          M' ⊆ Ω ∧
          Dynamics.IsCkInvariantSubmanifold r Ω M' 1 (M.vcSlowFastField g_c ε Δ_V) ∧
          Dynamics.IsLocallyFlowInvariantSet (M.vcSlowFastField g_c ε Δ_V) M' ∧
          IsCompact K' ∧
          (∀ z ∈ M', ∃ x ∈ ((fun V_h : ℝ ↦ (y_eq V_h, V_h)) '' Set.Icc c d), dist z x ≤ δ) ∧
          Φ.IsC1CloseToId δ := by
  intro δ hδ
  let K : Set ((Option ι → ℝ) × ℝ) := (fun V_h : ℝ ↦ (y_eq V_h, V_h)) '' Set.Icc c d
  have hK_comp : IsCompact K :=
    isCompact_Icc.image (hy.continuous.prodMk continuous_id)
  have hK_M₀ : K ⊆ vcCriticalCurve y_eq := by
    rintro _ ⟨V_h, _, rfl⟩
    exact ⟨V_h, rfl⟩
  obtain ⟨Λ, hΛ_comp, hK_int, hΛ_sub⟩ :=
    exists_compact_between hK_comp hΩ_open hK_sub
  have hr_enat : (1 : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hr
  have hy1 : ContDiff ℝ 1 y_eq := hy.of_le (by exact_mod_cast hr)
  have hnh : Dynamics.IsNormallyHyperbolicEquilSet
      (M.vcSlowFastField g_c 0 Δ_V) (vcCriticalCurve y_eq) 1 :=
    vcCriticalCurve_isNormallyHyperbolic M g_c Δ_V hy1 heq hdiff0 hspec
  obtain ⟨θ, hθ, hpers⟩ :=
    Dynamics.fenichel_criticalManifold_localPersistence
      hr hΩ_open hΛ_comp hΛ_sub (hF_smooth 0)
      (vcCriticalCurve_isCkSubmanifold hr_enat hy)
      hnh hK_M₀ hK_comp hK_int δ hδ
  refine ⟨θ / (|Δ_V| + 1), div_pos hθ (by positivity), fun ε hε ↦ ?_⟩
  have hclose : Dynamics.IsC1CloseOn (M.vcSlowFastField g_c 0 Δ_V)
      (M.vcSlowFastField g_c ε Δ_V) Λ θ := by
    refine (isC1CloseOn_vcSlowFastField M g_c ε Δ_V Λ).mono_radius ?_
    rw [abs_mul]
    calc
      |ε| * |Δ_V| ≤ (θ / (|Δ_V| + 1)) * |Δ_V| :=
          mul_le_mul_of_nonneg_right hε (abs_nonneg _)
      _ ≤ (θ / (|Δ_V| + 1)) * (|Δ_V| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hθ.le (by positivity))
      _ = θ := div_mul_cancel₀ θ (by positivity)
  obtain ⟨M', K', Φ, hK'M', hM'_int, hM'_sub, hM'_loc, hM'_near, hΦ_close⟩ :=
    hpers (M.vcSlowFastField g_c ε Δ_V) (hF_smooth ε) hclose
  have hM'_Ω : M' ⊆ Ω := hM'_int.trans (interior_subset.trans hΛ_sub)
  have hM'_inv : Dynamics.IsCkInvariantSubmanifold r Ω M' 1 (M.vcSlowFastField g_c ε Δ_V) :=
    hM'_loc.isCkInvariantSubmanifold_of_contDiffOn hM'_Ω
      ((hF_smooth ε).of_le (by exact_mod_cast hr))
      (hM'_sub.of_subset_isOpen hΩ_open hM'_Ω)
  exact ⟨M', K', Φ, hK'M', hM'_Ω, hM'_inv, hM'_loc, Φ.isCompact_right hK_comp, hM'_near, hΦ_close⟩

end NormalHyperbolicityAndPersistence

/-! ### Non-Vacuous Domain Witness (`ConductanceMembrane Unit`) -/

section PassiveLeakPersistenceWitness

/-- Passive-leak `ConductanceMembrane Unit` (`C = 20`, `g_{\mathrm{L}} = 2`,
`V_{\mathrm{L}} = -60` mV, unit gate relaxation rate) used to verify joint satisfiability of the
Fenichel slow-fast persistence hypotheses. -/
def passiveLeakMembrane : ConductanceMembrane Unit where
  capacitance := 20
  channelCurrent _ _ V := 2 * (V - (-60))
  steadyStateGate _ _ := 0
  relaxationRate _ _ := 1
  capacitance_pos := by norm_num
  relaxationRate_pos _ _ := by norm_num

/-- Exact closed-form equilibrium curve `y_{\mathrm{eq}}(V_{\mathrm{h}}) = ((4 V_{\mathrm{h}} -
120)/6, 0)` of `passiveLeakMembrane` at voltage-clamp gain `g_{\mathrm{c}} = 4`. -/
def passiveLeakEqCurve (V_h : ℝ) : Option Unit → ℝ
  | none => (4 * V_h - 120) / 6
  | some _ => 0

private lemma contDiff_passiveLeakEqCurve : ContDiff ℝ 1 passiveLeakEqCurve := by
  rw [contDiff_pi]
  intro u
  cases u with
  | none =>
      have hfn : (fun V_h : ℝ ↦ passiveLeakEqCurve V_h none) =
          fun V_h : ℝ ↦ (4 * V_h - 120) / 6 := rfl
      rw [hfn]
      exact ((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 6
  | some _ =>
      have hfn : (fun V_h : ℝ ↦ passiveLeakEqCurve V_h (some ())) = fun _ ↦ (0 : ℝ) := rfl
      rw [hfn]
      exact contDiff_const

private lemma contDiff_passiveLeakSlowFast (ε Δ_V : ℝ) :
    ContDiff ℝ 1 (passiveLeakMembrane.vcSlowFastField 4 ε Δ_V) := by
  have hfn_tot : passiveLeakMembrane.vcSlowFastField 4 ε Δ_V =
      fun z : (Option Unit → ℝ) × ℝ ↦
        (passiveLeakMembrane.vcVectorField 4 z.2 z.1, ε * Δ_V) := by
    ext z <;> simp
  rw [hfn_tot]
  refine ContDiff.prodMk ?_ contDiff_const
  rw [contDiff_pi]
  intro u
  cases u with
  | none =>
      have hfn : (fun z : (Option Unit → ℝ) × ℝ ↦
          passiveLeakMembrane.vcVectorField 4 z.2 z.1 none) =
          fun z ↦ (-(2 * (z.1 none - (-60))) + 4 * (z.2 - z.1 none)) / 20 := by
        ext z
        simp [passiveLeakMembrane]
      rw [hfn]
      have h1 : ContDiff ℝ 1 (fun z : (Option Unit → ℝ) × ℝ ↦ z.1 none) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option Unit ↦ ℝ) none).contDiff.comp
          contDiff_fst
      have h2 : ContDiff ℝ 1 (fun z : (Option Unit → ℝ) × ℝ ↦ z.2) := contDiff_snd
      exact (((contDiff_const.mul (h1.sub contDiff_const)).neg).add
        (contDiff_const.mul (h2.sub h1))).div_const 20
  | some _ =>
      have hfn : (fun z : (Option Unit → ℝ) × ℝ ↦
          passiveLeakMembrane.vcVectorField 4 z.2 z.1 (some ())) =
          fun z ↦ (0 - z.1 (some ())) * 1 := by
        ext z
        simp [passiveLeakMembrane]
      rw [hfn]
      have hs : ContDiff ℝ 1 (fun z : (Option Unit → ℝ) × ℝ ↦ z.1 (some ())) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option Unit ↦ ℝ) (some ())).contDiff.comp
          contDiff_fst
      exact (contDiff_const.sub hs).mul contDiff_const

private noncomputable def passiveLeakSwappedDeriv :
    (ℝ × (Option Unit → ℝ)) →L[ℝ] (ℝ × (Option Unit → ℝ)) :=
  (0 : (ℝ × (Option Unit → ℝ)) →L[ℝ] ℝ).prod
    (ContinuousLinearMap.pi fun u : Option Unit ↦
      match u with
      | none =>
          ((-6 / 20 : ℝ) • ContinuousLinearMap.proj (R := ℝ) none).comp
            (ContinuousLinearMap.snd ℝ ℝ (Option Unit → ℝ)) +
          ((4 / 20 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (Option Unit → ℝ))
      | some _ =>
          (-ContinuousLinearMap.proj (R := ℝ) (some ())).comp
            (ContinuousLinearMap.snd ℝ ℝ (Option Unit → ℝ)))

private lemma hasFDerivAt_passiveLeakSwapped (V_h : ℝ) :
    HasFDerivAt (vcSlowFastSwappedField passiveLeakMembrane 4 0 (183 / 1000))
      passiveLeakSwappedDeriv (V_h, passiveLeakEqCurve V_h) := by
  refine (hasFDerivAt_const ((0 : ℝ) * (183 / 1000)) (V_h, passiveLeakEqCurve V_h)).prodMk ?_
  rw [hasFDerivAt_pi']
  intro u
  have hfst : HasFDerivAt (fun p : ℝ × (Option Unit → ℝ) ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ (Option Unit → ℝ)) (V_h, passiveLeakEqCurve V_h) :=
    (ContinuousLinearMap.fst ℝ ℝ (Option Unit → ℝ)).hasFDerivAt
  cases u with
  | none =>
      have hnone : HasFDerivAt (fun p : ℝ × (Option Unit → ℝ) ↦ p.2 none)
          ((ContinuousLinearMap.proj (R := ℝ) none).comp
            (ContinuousLinearMap.snd ℝ ℝ (Option Unit → ℝ)))
          (V_h, passiveLeakEqCurve V_h) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option Unit ↦ ℝ) none).hasFDerivAt.comp
          (V_h, passiveLeakEqCurve V_h)
          (ContinuousLinearMap.snd ℝ ℝ (Option Unit → ℝ)).hasFDerivAt
      have hfn : (fun p : ℝ × (Option Unit → ℝ) ↦
          passiveLeakMembrane.vcVectorField 4 p.1 p.2 none) =
          fun p ↦ (-6 / 20 : ℝ) * p.2 none + (4 / 20 : ℝ) * p.1 - 6 := by
        ext p
        simp only [ConductanceMembrane.vcVectorField_none, passiveLeakMembrane,
          Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        ring
      rw [hfn]
      have hd := ((hnone.const_mul (-6 / 20 : ℝ)).add (hfst.const_mul (4 / 20 : ℝ))).sub
        (hasFDerivAt_const (6 : ℝ) _)
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun dp ↦ ?_)
      simp
  | some _ =>
      have hsome : HasFDerivAt (fun p : ℝ × (Option Unit → ℝ) ↦ p.2 (some ()))
          ((ContinuousLinearMap.proj (R := ℝ) (some ())).comp
            (ContinuousLinearMap.snd ℝ ℝ (Option Unit → ℝ)))
          (V_h, passiveLeakEqCurve V_h) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option Unit ↦ ℝ)
          (some ())).hasFDerivAt.comp
          (V_h, passiveLeakEqCurve V_h)
          (ContinuousLinearMap.snd ℝ ℝ (Option Unit → ℝ)).hasFDerivAt
      have hfn : (fun p : ℝ × (Option Unit → ℝ) ↦
          passiveLeakMembrane.vcVectorField 4 p.1 p.2 (some ())) =
          fun p ↦ -(p.2 (some ())) := by
        ext p
        simp [passiveLeakMembrane]
      rw [hfn]
      refine hsome.neg.congr_fderiv (ContinuousLinearMap.ext fun dp ↦ ?_)
      simp

/-- **Concrete joint witness for Fenichel slow-fast persistence**: on `passiveLeakMembrane`
(`C = 20`, `g_{\mathrm{L}} = 2`, `V_{\mathrm{L}} = -60` mV, `g_{\mathrm{c}} = 4`,
`\Delta_V = 0.183` mV/ms), over the physiological hold-voltage interval `[-80, 30]` mV, for every
proximity tolerance `\delta > 0` there exists `\varepsilon_0 > 0` such that for all
`|\varepsilon| \le \varepsilon_0` the VC slow-fast system admits a `C^1` locally flow-invariant
slow manifold contained in the `\delta`-neighborhood of the unperturbed critical segment
`K = \{(y_{\mathrm{eq}}(V_{\mathrm{h}}), V_{\mathrm{h}}) \mid V_{\mathrm{h}} \in [-80, 30]\}`,
together with a compact subset `K^\varepsilon` and a subspace `C^1`-diffeomorphism
`\Phi \colon K \to K^\varepsilon` satisfying `Φ.IsC1CloseToId δ`. -/
theorem passiveLeak_vcSlowFast_localPersistence :
    ∀ δ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ M' K' : Set ((Option Unit → ℝ) × ℝ),
        ∃ Φ : Dynamics.SubspaceCkDiffeomorph 1
          ((fun V_h : ℝ ↦ (passiveLeakEqCurve V_h, V_h)) '' Set.Icc (-80) 30) K',
          K' ⊆ M' ∧
          Dynamics.IsCkInvariantSubmanifold 1 Set.univ M' 1
            (passiveLeakMembrane.vcSlowFastField 4 ε (183 / 1000)) ∧
          Dynamics.IsLocallyFlowInvariantSet
            (passiveLeakMembrane.vcSlowFastField 4 ε (183 / 1000)) M' ∧
          IsCompact K' ∧
          (∀ z ∈ M',
            ∃ x ∈ ((fun V_h : ℝ ↦ (passiveLeakEqCurve V_h, V_h)) '' Set.Icc (-80) 30),
              dist z x ≤ δ) ∧
          Φ.IsC1CloseToId δ := by
  intro δ hδ
  have heq : ∀ V_h : ℝ, passiveLeakMembrane.vcVectorField 4 V_h (passiveLeakEqCurve V_h) = 0 := by
    intro V_h
    rw [passiveLeakMembrane.isVCEquilibrium_iff]
    refine ⟨fun _ ↦ rfl, ?_⟩
    rw [ConductanceMembrane.eqCurrent_def, vcCurrent_def]
    simp only [passiveLeakMembrane, passiveLeakEqCurve, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  have hspec : ∀ V_h : ℝ,
      ∀ z ∈ Dynamics.complexifiedSpectrum
        (LinearMap.snd ℝ ℝ (Option Unit → ℝ) ∘ₗ
          ((fderiv ℝ (vcSlowFastSwappedField passiveLeakMembrane 4 0 (183 / 1000))
            (V_h, passiveLeakEqCurve V_h)).toLinearMap ∘ₗ
            LinearMap.inr ℝ ℝ (Option Unit → ℝ))),
        z.re ≠ 0 := by
    intro V_h z hz
    rw [(hasFDerivAt_passiveLeakSwapped V_h).fderiv] at hz
    rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly] at hz
    let A : (Option Unit → ℝ) →ₗ[ℝ] (Option Unit → ℝ) :=
      LinearMap.snd ℝ ℝ (Option Unit → ℝ) ∘ₗ
        (passiveLeakSwappedDeriv.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ (Option Unit → ℝ))
    have hA_char : A.charpoly =
        (Polynomial.X - Polynomial.C (-6 / 20 : ℝ)) *
          (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
      let M_mat : Matrix (Option Unit) (Option Unit) ℝ :=
        Matrix.diagonal (fun u : Option Unit ↦ Option.elim u (-6 / 20 : ℝ) (fun _ ↦ -1))
      have hA_eq : A = Matrix.toLin' M_mat := by
        ext x u
        cases u <;> cases x <;>
          simp [A, M_mat, passiveLeakSwappedDeriv, Matrix.toLin'_apply, Matrix.diagonal]
      rw [hA_eq, Matrix.charpoly_toLin', Matrix.charpoly_diagonal, Fintype.prod_option]
      simp
    change Polynomial.aeval z A.charpoly = 0 at hz
    rw [hA_char, map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> norm_num
  obtain ⟨ε₀, hε₀, hpers⟩ :=
    vcSlowFastField_localPersistence passiveLeakMembrane 4 (183 / 1000) le_rfl
      contDiff_passiveLeakEqCurve heq
      (fun V_h ↦ (hasFDerivAt_passiveLeakSwapped V_h).differentiableAt)
      hspec isOpen_univ
      (fun ε ↦ (contDiff_passiveLeakSlowFast ε (183 / 1000)).contDiffOn)
      (Set.subset_univ _) δ hδ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨M', K', Φ, h1, _, h3, h4, h5, h6, h7⟩ := hpers ε hε
  exact ⟨M', K', Φ, h1, h3, h4, h5, h6, h7⟩

end PassiveLeakPersistenceWitness

end

end Papers.arxiv_2308_15477
