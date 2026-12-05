module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.UnboundedFredholm
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2305_06612.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.MeasureTheory.Function.Lp.CastMeasure

/-!
# Linearized Shakhov Mode Operators, Dissipativity, and Homogeneous Spectrum

This module develops the unbounded free-streaming operator, the Fourier-mode two-timescale
linearized Shakhov operator on `VelHilbert`, dissipativity and two-regime decay bounds, and the
spatially homogeneous `k = 0` spectrum and eigenspace dimensions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.streamRealSymbol`, `Papers.arxiv_2305_06612.streamSymbol`,
  `Papers.arxiv_2305_06612.streamOp`, `Papers.arxiv_2305_06612.collisionShiftCLM`,
  `Papers.arxiv_2305_06612.shakhovModeOp`, `Papers.arxiv_2305_06612.auxStreamCollOp`:
  free-streaming multiplier, Fourier-mode Shakhov operator, rescaled auxiliary operator, closedness,
  and spectral affine scaling.
- `Papers.arxiv_2305_06612.re_inner_shakhovModeOp`,
  `Papers.arxiv_2305_06612.re_inner_shakhovModeOp_nonpos`,
  `Papers.arxiv_2305_06612.re_le_zero_of_mem_spectrum_shakhovModeOp`,
  `Papers.arxiv_2305_06612.re_inner_shakhovModeOp_ge_neg_inv_tau`,
  `Papers.arxiv_2305_06612.re_inner_shakhovModeOp_ge_sub_one_div_tau`: exact dissipativity
  identity, half-plane spectrum containment, and sharp two-regime decay rate lower bounds.
- `Papers.arxiv_2305_06612.shakhovModeOp_zero_spectrum`,
  `Papers.arxiv_2305_06612.shakhovModeOp_zero_essentialSpectrum`,
  `Papers.arxiv_2305_06612.finrank_ker_shakhovModeOp_zero_at_zero`,
  `Papers.arxiv_2305_06612.finrank_ker_shakhovModeOp_zero_at_slow`,
  `Papers.arxiv_2305_06612.finrank_coker_ker_shakhovModeOp_zero_at_fast`: spatially homogeneous
  `k = 0` spectrum and exact eigenspace dimensions and codimension.

## Source correspondence

Formalizes the mode-operator, dissipativity, and `k = 0` parts of Subsection 4.1 of Florian
Kogelbauer and Ilya Karlin, *Spectral Analysis and
Hydrodynamic Manifolds for the Linearized Shakhov Model*, `arXiv:2305.06612v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open ComplexConjugate Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal InnerProductSpace LinearPMap Nat NNReal Topology

/-! ### 1. Unbounded Streaming and Fourier-Mode Shakhov Operators on `VelHilbert` -/

/-- Real free-streaming multiplier $\mathbf{k} \cdot \mathbf{v} = \sum_{i=0}^2 k_i v_i$ on
`VelSpace`. -/
def streamRealSymbol (k : WaveVec) (v : VelSpace) : ℝ :=
  ∑ i : Fin 3, (k i : ℝ) * v i

/-- Defining formula for `streamRealSymbol`. -/
theorem streamRealSymbol_def (k : WaveVec) :
    streamRealSymbol k = fun v ↦ ∑ i : Fin 3, (k i : ℝ) * v i := by
  unfold streamRealSymbol; rfl

@[simp]
theorem streamRealSymbol_apply (k : WaveVec) (v : VelSpace) :
    streamRealSymbol k v = ∑ i : Fin 3, (k i : ℝ) * v i := by
  unfold streamRealSymbol; rfl

/-- Zero wave-vector evaluation of `streamRealSymbol`. -/
theorem streamRealSymbol_zero (v : VelSpace) : streamRealSymbol 0 v = 0 := by
  simp [streamRealSymbol]

/-- Negation identity for `streamRealSymbol`. -/
theorem streamRealSymbol_neg (k : WaveVec) (v : VelSpace) :
    streamRealSymbol (-k) v = -streamRealSymbol k v := by
  simp [streamRealSymbol, ← Finset.sum_neg_distrib]

/-- Euclidean inner-product representation of `streamRealSymbol`. -/
theorem streamRealSymbol_eq_inner (k : WaveVec) (v : VelSpace) :
    streamRealSymbol k v = ⟪waveVecToVel k, v⟫_ℝ := by
  rw [PiLp.inner_apply, streamRealSymbol_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, waveVecToVel_apply, mul_comm]

/-- `streamRealSymbol k` is continuous on `VelSpace`. -/
theorem continuous_streamRealSymbol (k : WaveVec) : Continuous (streamRealSymbol k) := by
  rw [streamRealSymbol_def]
  fun_prop

/-- Complex free-streaming multiplier $\sum_{i=0}^2 k_i v_i$ on `VelSpace`. -/
def streamSymbol (k : WaveVec) (v : VelSpace) : ℂ :=
  ∑ i : Fin 3, (k i : ℂ) * (v i : ℂ)

/-- Defining formula for `streamSymbol`. -/
theorem streamSymbol_def (k : WaveVec) :
    streamSymbol k = fun v ↦ ∑ i : Fin 3, (k i : ℂ) * (v i : ℂ) := by
  unfold streamSymbol; rfl

@[simp]
theorem streamSymbol_apply (k : WaveVec) (v : VelSpace) :
    streamSymbol k v = ∑ i : Fin 3, (k i : ℂ) * (v i : ℂ) := by
  unfold streamSymbol; rfl

/-- `streamSymbol k` is the complexification of `streamRealSymbol k`. -/
theorem streamSymbol_eq_ofReal (k : WaveVec) (v : VelSpace) :
    streamSymbol k v = (streamRealSymbol k v : ℂ) := by
  simp [streamSymbol, streamRealSymbol]

/-- Zero wave-vector evaluation of `streamSymbol`. -/
theorem streamSymbol_zero (v : VelSpace) : streamSymbol 0 v = 0 := by
  simp [streamSymbol]

/-- Negation identity for `streamSymbol`. -/
theorem streamSymbol_neg (k : WaveVec) (v : VelSpace) :
    streamSymbol (-k) v = -streamSymbol k v := by
  simp [streamSymbol, ← Finset.sum_neg_distrib]

/-- `streamSymbol k` is continuous on `VelSpace`. -/
theorem continuous_streamSymbol (k : WaveVec) : Continuous (streamSymbol k) := by
  have heq : streamSymbol k = fun v ↦ (streamRealSymbol k v : ℂ) :=
    funext (streamSymbol_eq_ofReal k)
  rw [heq]
  exact Complex.continuous_ofReal.comp (continuous_streamRealSymbol k)

/-- Unbounded maximal free-streaming operator $\mathcal{S}_{\mathbf{k}} f(\mathbf{v}) =
(\mathbf{k} \cdot \mathbf{v}) f(\mathbf{v})$ on `VelHilbert`. -/
def streamOp (k : WaveVec) : VelHilbert →ₗ.[ℂ] VelHilbert :=
  MeasureTheory.l2MultOp velMeasure (streamSymbol k)

/-- Defining formula for `streamOp`. -/
theorem streamOp_def (k : WaveVec) :
    streamOp k = MeasureTheory.l2MultOp velMeasure (streamSymbol k) := by
  unfold streamOp; rfl

/-- Almost-everywhere evaluation of `streamOp k`. -/
theorem streamOp_apply_ae (k : WaveVec) (f : (streamOp k).domain) :
    ⇑(streamOp k f) =ᵐ[velMeasure] fun v ↦ streamSymbol k v * (f : VelHilbert) v := by
  unfold streamOp
  exact MeasureTheory.l2MultOp_apply_ae velMeasure (streamSymbol k) f

/-- Identification of `streamOp k` with `MeasureTheory.mulRealLp velMeasure (streamRealSymbol k)`.
-/
theorem streamOp_eq_mulRealLp (k : WaveVec) :
    streamOp k = MeasureTheory.mulRealLp velMeasure (streamRealSymbol k) := by
  have hdom : (streamOp k).domain =
      (MeasureTheory.mulRealLp velMeasure (streamRealSymbol k)).domain := by
    ext f
    simp [streamOp_def, MeasureTheory.mem_l2MultOpDomain_iff,
      MeasureTheory.mem_mulRealLp_domain_iff]
  refine LinearPMap.ext hdom fun f hf hf' ↦ Lp.ext ?_
  filter_upwards [streamOp_apply_ae k ⟨f, hf⟩,
    MeasureTheory.coeFn_mulRealLp_apply velMeasure (streamRealSymbol k) ⟨f, hf'⟩] with v h1 h2
  rw [h1, h2, streamSymbol_eq_ofReal]

/-- `streamOp k` is a closed operator on `VelHilbert`. -/
theorem streamOp_isClosed (k : WaveVec) : (streamOp k).IsClosed := by
  rw [streamOp_def]
  exact MeasureTheory.l2MultOp_isClosed (continuous_streamSymbol k).measurable.aemeasurable

/-- `streamOp k` is densely defined on `VelHilbert`. -/
theorem streamOp_denseDomain (k : WaveVec) : Dense ((streamOp k).domain : Set VelHilbert) := by
  rw [streamOp_def]
  exact MeasureTheory.l2MultOp_denseDomain (continuous_streamSymbol k).measurable.aemeasurable

/-- `streamOp k` is self-adjoint on `VelHilbert`. -/
theorem isSelfAdjoint_streamOp (k : WaveVec) : IsSelfAdjoint (streamOp k) := by
  rw [streamOp_def]
  have heq : streamSymbol k = fun v ↦ (streamRealSymbol k v : ℂ) :=
    funext (streamSymbol_eq_ofReal k)
  rw [heq]
  exact MeasureTheory.isSelfAdjoint_l2MultOp_ofReal
    (continuous_streamRealSymbol k).measurable.aemeasurable

/-- At $\mathbf{k} = 0$, `streamOp 0` is defined on all of `VelHilbert`. -/
@[simp]
theorem streamOp_zero_domain : (streamOp 0).domain = ⊤ := by
  ext f
  simp only [Submodule.mem_top, iff_true, streamOp_def, MeasureTheory.l2MultOp_domain,
    MeasureTheory.mem_l2MultOpDomain_iff, streamSymbol_zero, zero_mul]
  exact MemLp.zero

/-- At $\mathbf{k} = 0$, `streamOp 0` vanishes identically. -/
@[simp]
theorem streamOp_zero_apply (f : (streamOp 0).domain) : streamOp 0 f = 0 := by
  apply Lp.ext
  filter_upwards [streamOp_apply_ae 0 f, Lp.coeFn_zero ℂ 2 velMeasure] with v h1 h0
  rw [h1, h0, streamSymbol_zero, zero_mul, Pi.zero_apply]

private lemma velMeasure_open_ne_zero {U : Set VelSpace} (hU : IsOpen U) (hne : U.Nonempty) :
    velMeasure U ≠ 0 := by
  intro h0
  rw [velMeasure_def, withDensity_apply _ hU.measurableSet,
    lintegral_eq_zero_iff continuous_gaussDensity3D.measurable.ennreal_ofReal] at h0
  have hcontra : ∀ᵐ v ∂volume.restrict U, False := by
    filter_upwards [h0] with v hv
    exact (ENNReal.ofReal_pos.mpr (gaussDensity3D_pos v)).ne' hv
  have hvol0 : (volume.restrict U) Set.univ = 0 := by simpa [ae_iff] using hcontra
  rw [Measure.restrict_apply_univ] at hvol0
  exact (hU.measure_pos volume hne).ne' hvol0

private lemma velMeasure_hyperplane_eq_zero {k : WaveVec} (hk : k ≠ 0) (c : ℝ) :
    velMeasure {v : VelSpace | streamRealSymbol k v = c} = 0 := by
  have hwn : 0 < waveNumber k := (waveNumber_pos_iff k).mpr hk
  have hwv : waveVecToVel k ≠ 0 := by
    rw [← norm_pos_iff, ← waveNumber_eq_norm]; exact hwn
  let L : VelSpace →ₗ[ℝ] ℝ := (innerSL ℝ (waveVecToVel k)).toLinearMap
  let v₀ : VelSpace := (c / waveNumber k ^ 2) • waveVecToVel k
  have hv₀ : L v₀ = c := by
    change ⟪waveVecToVel k, (c / waveNumber k ^ 2) • waveVecToVel k⟫_ℝ = c
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← waveNumber_eq_norm]
    field_simp [hwn.ne']
  let S : AffineSubspace ℝ VelSpace := AffineSubspace.mk' v₀ (LinearMap.ker L)
  have hsub : {v : VelSpace | streamRealSymbol k v = c} ⊆ (S : Set VelSpace) := by
    intro v hv
    change v ∈ AffineSubspace.mk' v₀ (LinearMap.ker L)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hv₀]
    change ⟪waveVecToVel k, v⟫_ℝ - c = 0
    have hvc : streamRealSymbol k v = c := hv
    rw [← streamRealSymbol_eq_inner, hvc, sub_self]
  have hne_top : S ≠ ⊤ := by
    intro htop
    have hker : LinearMap.ker L = ⊤ := by
      have := congrArg AffineSubspace.direction htop
      rwa [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
    have hzero : L (waveVecToVel k) = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
    change ⟪waveVecToVel k, waveVecToVel k⟫_ℝ = 0 at hzero
    exact hwv (inner_self_eq_zero.mp hzero)
  have hvol : volume (S : Set VelSpace) = 0 := Measure.addHaar_affineSubspace volume S hne_top
  rw [velMeasure_def]
  exact measure_mono_null hsub (withDensity_absolutelyContinuous volume _ hvol)

/-- For $\mathbf{k} \neq 0$, the spectrum of `streamOp k` is the entire real axis embedded in
$\mathbb{C}$. -/
theorem streamOp_spectrum {k : WaveVec} (hk : k ≠ 0) :
    (streamOp k).spectrum = Set.range Complex.ofReal := by
  rw [streamOp_eq_mulRealLp, MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange velMeasure
    (streamRealSymbol k) (continuous_streamRealSymbol k).measurable.aemeasurable]
  have hess : MeasureTheory.essentialRange velMeasure (streamRealSymbol k) = Set.univ := by
    rw [MeasureTheory.essentialRange_eq_closure_image_of_continuousOn velMeasure isOpen_univ
      (by simp) (fun U hU _ hne ↦ velMeasure_open_ne_zero hU hne)
      (continuous_streamRealSymbol k).continuousOn]
    have himg : streamRealSymbol k '' Set.univ = Set.univ := by
      ext c
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      have hwn : 0 < waveNumber k := (waveNumber_pos_iff k).mpr hk
      refine ⟨(c / waveNumber k ^ 2) • waveVecToVel k, ?_⟩
      rw [streamRealSymbol_eq_inner, real_inner_smul_right, real_inner_self_eq_norm_sq,
        ← waveNumber_eq_norm]
      field_simp [hwn.ne']
    rw [himg, closure_univ]
  rw [hess, Set.image_univ]

/-- For $\mathbf{k} \neq 0$, `streamOp k` has empty point spectrum. -/
theorem streamOp_pointSpectrum {k : WaveVec} (hk : k ≠ 0) :
    (streamOp k).pointSpectrum = ∅ := by
  ext z
  simp only [LinearPMap.mem_pointSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro g hg0 hzg
  have hg' : (g : VelHilbert) ∈ (MeasureTheory.mulRealLp velMeasure (streamRealSymbol k)).domain :=
    (MeasureTheory.mem_mulRealLp_domain_iff velMeasure (streamRealSymbol k) g.1).mpr
      (by simpa only [← streamSymbol_eq_ofReal] using
        (MeasureTheory.mem_l2MultOpDomain_iff velMeasure (streamSymbol k) g.1).mp g.2)
  have hmul : MeasureTheory.mulRealLp velMeasure (streamRealSymbol k) ⟨(g : VelHilbert), hg'⟩ =
      z • (g : VelHilbert) := by
    rw [← hzg]
    apply Lp.ext
    filter_upwards [MeasureTheory.coeFn_mulRealLp_apply velMeasure (streamRealSymbol k) ⟨g.1, hg'⟩,
      streamOp_apply_ae k g] with v h1 h2
    rw [h1, h2, streamSymbol_eq_ofReal]
  have hae := (MeasureTheory.mulRealLp_apply_eq_smul_iff velMeasure (streamRealSymbol k) _ z).mp
    hmul
  by_cases him : z.im = 0
  · have hzre : z = (z.re : ℂ) := Complex.ext rfl him
    have hnull : ∀ᵐ v ∂velMeasure, streamRealSymbol k v ≠ z.re := by
      rw [ae_iff]
      simpa [not_not] using velMeasure_hyperplane_eq_zero hk z.re
    have hg_zero : (g : VelHilbert) = 0 := by
      apply Lp.ext
      filter_upwards [hae, hnull, Lp.coeFn_zero ℂ 2 velMeasure] with v hv hne h0
      rw [h0, Pi.zero_apply]
      by_contra hgv
      have heq := hv hgv
      rw [hzre] at heq
      exact hne (Complex.ofReal_injective heq)
    exact absurd hg_zero hg0
  · have hg_zero : (g : VelHilbert) = 0 := by
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_zero ℂ 2 velMeasure] with v hv h0
      rw [h0, Pi.zero_apply]
      by_contra hgv
      have heq := congrArg Complex.im (hv hgv)
      simp only [Complex.ofReal_im] at heq
      exact him heq.symm
    exact absurd hg_zero hg0

/-- For $\mathbf{k} \neq 0$, the essential spectrum of `streamOp k` is the entire real axis
embedded in $\mathbb{C}$. -/
theorem streamOp_essentialSpectrum {k : WaveVec} (hk : k ≠ 0) :
    (streamOp k).essentialSpectrum = Set.range Complex.ofReal := by
  refine Subset.antisymm
    ((LinearPMap.essentialSpectrum_subset_spectrum _).trans (streamOp_spectrum hk).le) ?_
  rintro _ ⟨x, rfl⟩
  rw [LinearPMap.mem_essentialSpectrum_iff]
  intro hfred
  have hinj : Function.Injective ((streamOp k).shiftLinearMap (x : ℂ)) := by
    have hpt : (x : ℂ) ∉ (streamOp k).pointSpectrum := by simp [streamOp_pointSpectrum hk]
    exact not_not.mp
      ((LinearPMap.mem_pointSpectrum_iff_not_injective_shiftLinearMap (streamOp k) (x : ℂ)).not.mp
        hpt)
  let S := LinearMap.range ((streamOp k).shiftLinearMap (x : ℂ))
  have horth : S.topologicalClosureᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun g hg ↦ (Submodule.mem_bot ℂ).mpr ?_
    have hadj_eq : ∀ f : (streamOp k).domain, ⟪(x : ℂ) • g, (f : VelHilbert)⟫_ℂ =
        ⟪g, streamOp k f⟫_ℂ := fun f ↦ by
      have hmem : (streamOp k).shiftLinearMap (x : ℂ) f ∈ S.topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨f, rfl⟩
      have h0 : ⟪(x : ℂ) • (f : VelHilbert) - streamOp k f, g⟫_ℂ = 0 := by
        rw [← LinearPMap.shiftLinearMap_apply]
        exact (S.topologicalClosure.mem_orthogonal g).mp hg _ hmem
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_eq_zero] at h0
      have hc := congrArg (starRingEnd ℂ) h0
      simpa only [map_mul, Complex.conj_ofReal, inner_conj_symm, inner_smul_left] using hc
    have hg_dom : g ∈ (streamOp k)†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists g ⟨(x : ℂ) • g, hadj_eq⟩
    have hTadj : (streamOp k)† ⟨g, hg_dom⟩ = (x : ℂ) • g :=
      LinearPMap.adjoint_apply_eq (streamOp_denseDomain k) ⟨g, hg_dom⟩ hadj_eq
    have hgraph : (g, (x : ℂ) • g) ∈ (streamOp k).graph := by
      rw [← LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_streamOp k), LinearPMap.mem_graph_iff]
      exact ⟨⟨g, hg_dom⟩, rfl, hTadj⟩
    obtain ⟨u, rfl, hSu⟩ := (LinearPMap.mem_graph_iff _).mp hgraph
    dsimp only at hSu
    refine congrArg Subtype.val (hinj (a₁ := u) (a₂ := 0) ?_)
    rw [map_zero, LinearPMap.shiftLinearMap_apply, hSu, sub_self]
  have htop : S = ⊤ := by
    have hcl : S.topologicalClosure = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth
    have hfred_cl := ((LinearPMap.isFredholmShift_iff _ _).mp hfred).1
    rw [← SetLike.coe_set_eq, ← hfred_cl.closure_eq, ← Submodule.topologicalClosure_coe, hcl,
      Submodule.top_coe]
  have hres : (x : ℂ) ∈ (streamOp k).resolventSet :=
    (streamOp_isClosed k).mem_resolventSet_iff_bijective.mpr
      ⟨fun u v huv ↦ hinj (by simpa only [LinearPMap.shiftLinearMap_apply] using huv),
        fun y ↦ by
          obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp htop y
          exact ⟨u, by simpa only [LinearPMap.shiftLinearMap_apply] using hu⟩⟩
  exact ((streamOp k).mem_spectrum_iff (x : ℂ)).mp ((streamOp_spectrum hk).symm ▸ ⟨x, rfl⟩) hres

/-- Bounded relaxation plus Shakhov collision operator
$-\frac{1}{\tau} I + \frac{1}{\tau} \mathbb{B}_{8,r}$ on `VelHilbert`. -/
def collisionShiftCLM (τ r : ℝ) : VelHilbert →L[ℂ] VelHilbert :=
  (-(1 / τ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ VelHilbert + ((1 / τ : ℝ) : ℂ) • shakhovB r

/-- Defining formula for `collisionShiftCLM`. -/
theorem collisionShiftCLM_def (τ r : ℝ) :
    collisionShiftCLM τ r =
      (-(1 / τ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ VelHilbert +
        ((1 / τ : ℝ) : ℂ) • shakhovB r := by
  unfold collisionShiftCLM; rfl

@[simp]
theorem collisionShiftCLM_apply (τ r : ℝ) (f : VelHilbert) :
    collisionShiftCLM τ r f =
      (-(1 / τ : ℝ) : ℂ) • f + ((1 / τ : ℝ) : ℂ) • shakhovB r f := by
  unfold collisionShiftCLM; rfl

/-- `collisionShiftCLM τ r` is self-adjoint on `VelHilbert`. -/
theorem isSelfAdjoint_collisionShiftCLM (τ r : ℝ) : IsSelfAdjoint (collisionShiftCLM τ r) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_
  change ⟪collisionShiftCLM τ r f, g⟫_ℂ = ⟪f, collisionShiftCLM τ r g⟫_ℂ
  simp only [collisionShiftCLM_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, map_neg, Complex.conj_ofReal, inner_shakhovB_left]

/-- Fourier-mode linearized Shakhov operator
$\hat{\mathcal{L}}_{\mathbf{k}} = -\mathrm{i} \mathcal{S}_{\mathbf{k}} - \frac{1}{\tau} +
\frac{1}{\tau} \mathbb{B}_{8,r}$ on `VelHilbert`. -/
def shakhovModeOp (τ r : ℝ) (k : WaveVec) : VelHilbert →ₗ.[ℂ] VelHilbert :=
  (collisionShiftCLM τ r).toLinearMap +ᵥ ((-Complex.I) • streamOp k)

/-- Defining formula for `shakhovModeOp`. -/
theorem shakhovModeOp_def (τ r : ℝ) (k : WaveVec) :
    shakhovModeOp τ r k =
      (collisionShiftCLM τ r).toLinearMap +ᵥ ((-Complex.I) • streamOp k) := by
  unfold shakhovModeOp; rfl

@[simp]
theorem shakhovModeOp_domain (τ r : ℝ) (k : WaveVec) :
    (shakhovModeOp τ r k).domain = (streamOp k).domain := by
  unfold shakhovModeOp; rfl

/-- Evaluation of `shakhovModeOp τ r k` on its domain. -/
theorem shakhovModeOp_apply (τ r : ℝ) (k : WaveVec) (f : (shakhovModeOp τ r k).domain) :
    shakhovModeOp τ r k f =
      collisionShiftCLM τ r (f : VelHilbert) -
        Complex.I • streamOp k ⟨(f : VelHilbert), le_of_eq (shakhovModeOp_domain τ r k) f.2⟩ := by
  unfold shakhovModeOp
  change collisionShiftCLM τ r (f : VelHilbert) +
    (-Complex.I) • streamOp k ⟨f.1, le_of_eq (shakhovModeOp_domain τ r k) f.2⟩ = _
  rw [neg_smul, sub_eq_add_neg]

/-- Rescaled auxiliary streaming-collision operator
$\mathrm{i}\tau \mathcal{S}_{\mathbf{k}} - \mathbb{B}_{8,r}$ on `VelHilbert`. -/
def auxStreamCollOp (τ r : ℝ) (k : WaveVec) : VelHilbert →ₗ.[ℂ] VelHilbert :=
  (-shakhovB r).toLinearMap +ᵥ ((Complex.I * (τ : ℂ)) • streamOp k)

/-- Defining formula for `auxStreamCollOp`. -/
theorem auxStreamCollOp_def (τ r : ℝ) (k : WaveVec) :
    auxStreamCollOp τ r k =
      (-shakhovB r).toLinearMap +ᵥ ((Complex.I * (τ : ℂ)) • streamOp k) := by
  unfold auxStreamCollOp; rfl

@[simp]
theorem auxStreamCollOp_domain (τ r : ℝ) (k : WaveVec) :
    (auxStreamCollOp τ r k).domain = (streamOp k).domain := by
  unfold auxStreamCollOp; rfl

/-- Evaluation of `auxStreamCollOp τ r k` on its domain. -/
theorem auxStreamCollOp_apply (τ r : ℝ) (k : WaveVec) (f : (auxStreamCollOp τ r k).domain) :
    auxStreamCollOp τ r k f =
      (Complex.I * (τ : ℂ)) •
          streamOp k ⟨(f : VelHilbert), le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩ -
        shakhovB r (f : VelHilbert) := by
  unfold auxStreamCollOp
  change -(shakhovB r (f : VelHilbert)) +
    (Complex.I * (τ : ℂ)) • streamOp k ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k) f.2⟩ = _
  abel

private lemma isClosed_vadd_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →ₗ.[ℂ] X} (hA : A.IsClosed) (B : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) :
    (B.toLinearMap +ᵥ (c • A)).IsClosed := by
  have hgraph : ((B.toLinearMap +ᵥ (c • A)).graph : Set (X × X)) =
      (fun p : X × X ↦ (p.1, c⁻¹ • (p.2 - B p.1))) ⁻¹' (A.graph : Set (X × X)) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, Set.mem_preimage, LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨u, rfl, rfl⟩
      refine ⟨⟨u.1, u.2⟩, rfl, ?_⟩
      change A ⟨u.1, u.2⟩ = c⁻¹ • ((B u.1 + c • A ⟨u.1, u.2⟩) - B u.1)
      rw [add_sub_cancel_left, inv_smul_smul₀ hc]
    · rintro ⟨u, hx, hy⟩
      have hx' : u.1 = x := hx
      subst hx'
      refine ⟨⟨u.1, u.2⟩, rfl, ?_⟩
      change B u.1 + c • A u = y
      rw [hy, smul_inv_smul₀ hc, add_sub_cancel]
  rw [LinearPMap.IsClosed, hgraph]
  exact hA.preimage (continuous_fst.prodMk
    ((continuous_snd.sub (B.continuous.comp continuous_fst)).const_smul c⁻¹))

/-- `shakhovModeOp τ r k` is closed on `VelHilbert` for all parameters. -/
theorem shakhovModeOp_isClosed (τ r : ℝ) (k : WaveVec) : (shakhovModeOp τ r k).IsClosed := by
  rw [shakhovModeOp_def]
  exact isClosed_vadd_smul (streamOp_isClosed k) (collisionShiftCLM τ r)
    (neg_ne_zero.mpr Complex.I_ne_zero)

/-- `shakhovModeOp τ r k` is densely defined on `VelHilbert`. -/
theorem shakhovModeOp_denseDomain (τ r : ℝ) (k : WaveVec) :
    Dense ((shakhovModeOp τ r k).domain : Set VelHilbert) := by
  rw [shakhovModeOp_domain]
  exact streamOp_denseDomain k

/-- For $\tau \neq 0$, `auxStreamCollOp τ r k` is closed on `VelHilbert`. -/
theorem auxStreamCollOp_isClosed {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) :
    (auxStreamCollOp τ r k).IsClosed := by
  rw [auxStreamCollOp_def]
  exact isClosed_vadd_smul (streamOp_isClosed k) (-shakhovB r)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ))

/-- Exact affine scaling identity between the shifted operators of `auxStreamCollOp` and
`shakhovModeOp` when $\tau \neq 0$. -/
theorem auxStreamCollOp_shiftLinearMap_eq {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) (lam : ℂ)
    (f : (streamOp k).domain) :
    (auxStreamCollOp τ r k).shiftLinearMap (-(τ : ℂ) * lam - 1)
        ⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k).symm f.2⟩ =
      (-(τ : ℂ)) • (shakhovModeOp τ r k).shiftLinearMap lam
        ⟨f.1, le_of_eq (shakhovModeOp_domain τ r k).symm f.2⟩ := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [LinearPMap.shiftLinearMap_apply, LinearPMap.shiftLinearMap_apply, auxStreamCollOp_apply,
    shakhovModeOp_apply, collisionShiftCLM_apply]
  have ha : (⟨(f : VelHilbert), le_of_eq (auxStreamCollOp_domain τ r k)
      (le_of_eq (auxStreamCollOp_domain τ r k).symm f.2)⟩ : (streamOp k).domain) = f :=
    Subtype.ext rfl
  rw [ha]
  dsimp only
  simp only [smul_sub, smul_add, smul_smul, sub_smul, one_smul]
  have h1 : -(τ : ℂ) * (-(1 / τ : ℝ) : ℂ) = 1 := by push_cast; field_simp
  have h2 : -(τ : ℂ) * ((1 / τ : ℝ) : ℂ) = -1 := by push_cast; field_simp
  have h3 : -(τ : ℂ) * Complex.I = -(Complex.I * (τ : ℂ)) := by ring
  rw [h1, h2, h3, one_smul, neg_one_smul, neg_smul]
  abel

private lemma isResolventAt_shakhovModeOp_of_aux {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec)
    {lam : ℂ} {R : VelHilbert →L[ℂ] VelHilbert}
    (hR : LinearPMap.IsResolventAt (auxStreamCollOp τ r k) (-(τ : ℂ) * lam - 1) R) :
    LinearPMap.IsResolventAt (shakhovModeOp τ r k) lam ((-(τ : ℂ)) • R) := by
  have hτC : -(τ : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hτ)
  have hmem : ∀ y : VelHilbert, ((-(τ : ℂ)) • R) y ∈ (shakhovModeOp τ r k).domain := fun y ↦ by
    rw [shakhovModeOp_domain]
    exact Submodule.smul_mem _ _ (le_of_eq (auxStreamCollOp_domain τ r k) (hR.mem_domain y))
  refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
  · have heq : ((-(τ : ℂ)) • R) y = R ((-(τ : ℂ)) • y) := by rw [_root_.smul_apply, map_smul]
    have hy_stream : ((-(τ : ℂ)) • R) y ∈ (streamOp k).domain :=
      le_of_eq (shakhovModeOp_domain τ r k) (hmem y)
    have h := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨((-(τ : ℂ)) • R) y, hy_stream⟩
    have hsub : (⟨((-(τ : ℂ)) • R) y, le_of_eq (auxStreamCollOp_domain τ r k).symm hy_stream⟩ :
        (auxStreamCollOp τ r k).domain) =
        ⟨R ((-(τ : ℂ)) • y), hR.mem_domain ((-(τ : ℂ)) • y)⟩ := Subtype.ext heq
    have hsub2 : (⟨((-(τ : ℂ)) • R) y, le_of_eq (shakhovModeOp_domain τ r k).symm hy_stream⟩ :
        (shakhovModeOp τ r k).domain) = ⟨((-(τ : ℂ)) • R) y, hmem y⟩ := Subtype.ext rfl
    rw [hsub, hsub2, LinearPMap.shiftLinearMap_apply, hR.smul_sub_apply] at h
    have h2 := congrArg ((-(τ : ℂ))⁻¹ • ·) h.symm
    rw [inv_smul_smul₀ hτC, inv_smul_smul₀ hτC, LinearPMap.shiftLinearMap_apply] at h2
    exact h2
  · have hx_stream : (x : VelHilbert) ∈ (streamOp k).domain :=
      le_of_eq (shakhovModeOp_domain τ r k) x.2
    have h := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨x.1, hx_stream⟩
    dsimp only at h
    have hx_eq : (⟨x.1, le_of_eq (shakhovModeOp_domain τ r k).symm hx_stream⟩ :
        (shakhovModeOp τ r k).domain) = x := Subtype.ext rfl
    rw [← LinearPMap.shiftLinearMap_apply, ← hx_eq, _root_.smul_apply, ← map_smul, ← h,
      LinearPMap.shiftLinearMap_apply]
    exact hR.apply_smul_sub ⟨x.1, le_of_eq (auxStreamCollOp_domain τ r k).symm hx_stream⟩

/-- Resolvent-set affine scaling between `shakhovModeOp τ r k` and `auxStreamCollOp τ r k`. -/
theorem mem_resolventSet_shakhovModeOp_iff_auxStreamCollOp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (k : WaveVec) (lam : ℂ) :
    lam ∈ (shakhovModeOp τ r k).resolventSet ↔
      (-(τ : ℂ) * lam - 1) ∈ (auxStreamCollOp τ r k).resolventSet := by
  have hτC : -(τ : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hτ)
  rw [(shakhovModeOp_isClosed τ r k).mem_resolventSet_iff_bijective,
    (auxStreamCollOp_isClosed hτ r k).mem_resolventSet_iff_bijective]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · have hx_stream : (x : VelHilbert) ∈ (streamOp k).domain :=
        le_of_eq (auxStreamCollOp_domain τ r k) x.2
      have hy_stream : (y : VelHilbert) ∈ (streamOp k).domain :=
        le_of_eq (auxStreamCollOp_domain τ r k) y.2
      have h1 := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨x.1, hx_stream⟩
      have h2 := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨y.1, hy_stream⟩
      have hx_eq : (⟨x.1, le_of_eq (auxStreamCollOp_domain τ r k).symm hx_stream⟩ :
          (auxStreamCollOp τ r k).domain) = x := Subtype.ext rfl
      have hy_eq : (⟨y.1, le_of_eq (auxStreamCollOp_domain τ r k).symm hy_stream⟩ :
          (auxStreamCollOp τ r k).domain) = y := Subtype.ext rfl
      rw [hx_eq, LinearPMap.shiftLinearMap_apply] at h1
      rw [hy_eq, LinearPMap.shiftLinearMap_apply] at h2
      change (-(τ : ℂ) * lam - 1) • x.1 - auxStreamCollOp τ r k x =
        (-(τ : ℂ) * lam - 1) • y.1 - auxStreamCollOp τ r k y at hxy
      rw [h1, h2] at hxy
      have hxy' := smul_right_injective _ hτC hxy
      rw [LinearPMap.shiftLinearMap_apply, LinearPMap.shiftLinearMap_apply] at hxy'
      exact Subtype.ext (congrArg Subtype.val (hinj hxy'))
    · obtain ⟨x, hx⟩ := hsurj ((-(τ : ℂ))⁻¹ • z)
      dsimp only at hx
      have hx_stream : (x : VelHilbert) ∈ (streamOp k).domain :=
        le_of_eq (shakhovModeOp_domain τ r k) x.2
      have hx_aux : (x : VelHilbert) ∈ (auxStreamCollOp τ r k).domain :=
        le_of_eq (auxStreamCollOp_domain τ r k).symm hx_stream
      refine ⟨⟨x.1, hx_aux⟩, ?_⟩
      have h1 := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨x.1, hx_stream⟩
      have hx_eq : (⟨x.1, le_of_eq (shakhovModeOp_domain τ r k).symm hx_stream⟩ :
          (shakhovModeOp τ r k).domain) = x := Subtype.ext rfl
      rw [hx_eq, LinearPMap.shiftLinearMap_apply, LinearPMap.shiftLinearMap_apply] at h1
      change (-(τ : ℂ) * lam - 1) • x.1 - auxStreamCollOp τ r k ⟨x.1, hx_aux⟩ = z
      rw [h1]
      change (-(τ : ℂ)) • (lam • x.1 - shakhovModeOp τ r k x) = z
      rw [hx, smul_inv_smul₀ hτC]
  · intro hbij
    have hz := (auxStreamCollOp_isClosed hτ r k).mem_resolventSet_iff_bijective.mpr hbij
    exact (isResolventAt_shakhovModeOp_of_aux hτ r k
      (LinearPMap.isResolventAt_resolvent hz)).smul_sub_bijective

/-- Resolvent scaling formula relating `(shakhovModeOp τ r k).resolvent lam` and
`(auxStreamCollOp τ r k).resolvent (-τ * lam - 1)`. -/
theorem resolvent_shakhovModeOp_eq_smul_auxStreamCollOp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (k : WaveVec) {lam : ℂ} (hz : (-(τ : ℂ) * lam - 1) ∈ (auxStreamCollOp τ r k).resolventSet) :
    (shakhovModeOp τ r k).resolvent lam =
      (-(τ : ℂ)) • (auxStreamCollOp τ r k).resolvent (-(τ : ℂ) * lam - 1) :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_shakhovModeOp_of_aux hτ r k (LinearPMap.isResolventAt_resolvent hz))

/-- Exact spectral affine scaling between `shakhovModeOp` and `auxStreamCollOp` when $\tau \neq 0$:
$\lambda \in \sigma(\hat{\mathcal{L}}_{\mathbf{k}}) \iff
-\tau\lambda - 1 \in \sigma(\mathrm{i}\tau\mathcal{S}_{\mathbf{k}} - \mathbb{B}_{8,r})$. -/
theorem mem_spectrum_shakhovModeOp_iff_auxStreamCollOp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (k : WaveVec) (lam : ℂ) :
    lam ∈ (shakhovModeOp τ r k).spectrum ↔
      (-(τ : ℂ) * lam - 1) ∈ (auxStreamCollOp τ r k).spectrum := by
  rw [LinearPMap.mem_spectrum_iff, LinearPMap.mem_spectrum_iff,
    mem_resolventSet_shakhovModeOp_iff_auxStreamCollOp hτ r k lam]

private def auxToShakhovKerEquiv {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) (lam : ℂ) :
    LinearMap.ker ((auxStreamCollOp τ r k).shiftLinearMap (-(τ : ℂ) * lam - 1)) ≃ₗ[ℂ]
      LinearMap.ker ((shakhovModeOp τ r k).shiftLinearMap lam) := by
  have hτC : -(τ : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hτ)
  let domEq : (auxStreamCollOp τ r k).domain ≃ₗ[ℂ] (shakhovModeOp τ r k).domain :=
    LinearEquiv.ofEq _ _ ((auxStreamCollOp_domain τ r k).trans (shakhovModeOp_domain τ r k).symm)
  have hrel : ∀ x : (auxStreamCollOp τ r k).domain,
      (auxStreamCollOp τ r k).shiftLinearMap (-(τ : ℂ) * lam - 1) x =
        (-(τ : ℂ)) • (shakhovModeOp τ r k).shiftLinearMap lam (domEq x) := fun x ↦ by
    have hx_stream : (x : VelHilbert) ∈ (streamOp k).domain :=
      le_of_eq (auxStreamCollOp_domain τ r k) x.2
    have h := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨x.1, hx_stream⟩
    have hx1 : (⟨x.1, le_of_eq (auxStreamCollOp_domain τ r k).symm hx_stream⟩ :
        (auxStreamCollOp τ r k).domain) = x := Subtype.ext rfl
    have hx2 : (⟨x.1, le_of_eq (shakhovModeOp_domain τ r k).symm hx_stream⟩ :
        (shakhovModeOp τ r k).domain) = domEq x := Subtype.ext rfl
    rwa [hx1, hx2] at h
  exact
    { toFun := fun x ↦ ⟨domEq x.1, by
        have hx0 : (auxStreamCollOp τ r k).shiftLinearMap (-(τ : ℂ) * lam - 1) x.1 = 0 := x.2
        rw [hrel x.1] at hx0
        exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hx0).resolve_left hτC)⟩
      invFun := fun y ↦ ⟨domEq.symm y.1, by
        have hy0 : (shakhovModeOp τ r k).shiftLinearMap lam y.1 = 0 := y.2
        rw [LinearMap.mem_ker, hrel (domEq.symm y.1), domEq.apply_symm_apply, hy0, smul_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add domEq x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul domEq c x.1)
      left_inv := fun x ↦ Subtype.ext (domEq.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (domEq.apply_symm_apply y.1) }

/-- Point-spectrum affine scaling between `shakhovModeOp` and `auxStreamCollOp` when
$\tau \neq 0$. -/
theorem mem_pointSpectrum_shakhovModeOp_iff_auxStreamCollOp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (k : WaveVec) (lam : ℂ) :
    lam ∈ (shakhovModeOp τ r k).pointSpectrum ↔
      (-(τ : ℂ) * lam - 1) ∈ (auxStreamCollOp τ r k).pointSpectrum := by
  let eker := auxToShakhovKerEquiv hτ r k lam
  rw [LinearPMap.mem_pointSpectrum_iff_not_injective_shiftLinearMap,
    LinearPMap.mem_pointSpectrum_iff_not_injective_shiftLinearMap, not_iff_not,
    ← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot]
  exact ⟨fun h0 ↦ eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr <| by
      have he : (eker ⟨x, hx⟩).1 = 0 := (Submodule.mem_bot ℂ).mp (h0 ▸ (eker ⟨x, hx⟩).2)
      exact congrArg Subtype.val (eker.injective ((Subtype.ext he).trans eker.map_zero.symm)),
    fun h0 ↦ eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot ℂ).mpr <| by
      have he : (eker.symm ⟨y, hy⟩).1 = 0 := (Submodule.mem_bot ℂ).mp (h0 ▸ (eker.symm ⟨y, hy⟩).2)
      exact congrArg Subtype.val
        (eker.symm.injective ((Subtype.ext he).trans eker.symm.map_zero.symm))⟩

/-- Essential-spectrum affine scaling between `shakhovModeOp` and `auxStreamCollOp` when
$\tau \neq 0$. -/
theorem mem_essentialSpectrum_shakhovModeOp_iff_auxStreamCollOp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (k : WaveVec) (lam : ℂ) :
    lam ∈ (shakhovModeOp τ r k).essentialSpectrum ↔
      (-(τ : ℂ) * lam - 1) ∈ (auxStreamCollOp τ r k).essentialSpectrum := by
  have hτC : -(τ : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hτ)
  let domEq : (auxStreamCollOp τ r k).domain ≃ₗ[ℂ] (shakhovModeOp τ r k).domain :=
    LinearEquiv.ofEq _ _ ((auxStreamCollOp_domain τ r k).trans (shakhovModeOp_domain τ r k).symm)
  have hlin : (auxStreamCollOp τ r k).shiftLinearMap (-(τ : ℂ) * lam - 1) =
      ((-(τ : ℂ)) • (shakhovModeOp τ r k).shiftLinearMap lam).comp domEq.toLinearMap :=
    LinearMap.ext fun f ↦ by
      have hf_stream : (f : VelHilbert) ∈ (streamOp k).domain :=
        le_of_eq (auxStreamCollOp_domain τ r k) f.2
      have h := auxStreamCollOp_shiftLinearMap_eq hτ r k lam ⟨f.1, hf_stream⟩
      have hf1 : (⟨f.1, le_of_eq (auxStreamCollOp_domain τ r k).symm hf_stream⟩ :
          (auxStreamCollOp τ r k).domain) = f := Subtype.ext rfl
      have hf2 : (⟨f.1, le_of_eq (shakhovModeOp_domain τ r k).symm hf_stream⟩ :
          (shakhovModeOp τ r k).domain) = domEq f := Subtype.ext rfl
      rwa [hf1, hf2] at h
  have hrange : LinearMap.range ((auxStreamCollOp τ r k).shiftLinearMap (-(τ : ℂ) * lam - 1)) =
      LinearMap.range ((shakhovModeOp τ r k).shiftLinearMap lam) := by
    rw [hlin, LinearMap.range_comp_of_range_eq_top _ domEq.range,
      LinearMap.range_smul _ _ hτC]
  let eker := auxToShakhovKerEquiv hτ r k lam
  rw [LinearPMap.mem_essentialSpectrum_iff, LinearPMap.mem_essentialSpectrum_iff, not_iff_not,
    LinearPMap.isFredholmShift_iff, LinearPMap.isFredholmShift_iff, hrange]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, eker.symm.finiteDimensional, h3⟩,
    fun ⟨h1, _, h3⟩ ↦ ⟨h1, eker.finiteDimensional, h3⟩⟩

/-! ### 2. Dissipativity and Decay Rate Estimates on `VelHilbert` -/

private lemma im_inner_streamOp_self (k : WaveVec) (f : (streamOp k).domain) :
    (⟪(f : VelHilbert), streamOp k f⟫_ℂ).im = 0 := by
  have hsym := (isSelfAdjoint_streamOp k).isFormalAdjoint f f
  exact Complex.conj_eq_iff_im.mp ((inner_conj_symm (streamOp k f) (f : VelHilbert)).trans hsym)

private lemma inner_projRem_self (f : VelHilbert) :
    ⟪f, (ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) f⟫_ℂ =
      ((‖(ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) f‖ ^ 2 : ℝ) : ℂ) := by
  set w := (ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) f
  have hf : f = projP5 f + projP8 f + w := by
    simp only [w, _root_.sub_apply, ContinuousLinearMap.id_apply]; abel
  have huw : ⟪projP5 f, w⟫_ℂ = 0 := by
    have hw : w = (f - projP5 f) - projP8 f := by
      simp only [w, _root_.sub_apply, ContinuousLinearMap.id_apply]
    rw [hw, inner_sub_right, inner_projP5_sub_self, inner_projP5_projP8, sub_zero]
  have hvw : ⟪projP8 f, w⟫_ℂ = 0 := by
    have hw : w = (f - projP8 f) - projP5 f := by
      simp only [w, _root_.sub_apply, ContinuousLinearMap.id_apply]; abel
    have h85 : ⟪projP8 f, projP5 f⟫_ℂ = 0 := by
      rw [← inner_conj_symm (projP8 f) (projP5 f), inner_projP5_projP8, map_zero]
    rw [hw, inner_sub_right, inner_projP8_sub_self, h85, sub_zero]
  conv_lhs => rw [hf]
  rw [inner_add_left, inner_add_left, huw, hvw, zero_add, zero_add, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

private lemma inner_projP8_self_eq_norm_sq (f : VelHilbert) :
    ⟪f, projP8 f⟫_ℂ = ((‖projP8 f‖ ^ 2 : ℝ) : ℂ) := by
  calc ⟪f, projP8 f⟫_ℂ = ⟪f, projP8 (projP8 f)⟫_ℂ := by rw [projP8_projP8]
    _ = ⟪projP8 f, projP8 f⟫_ℂ := (inner_projP8_left f (projP8 f)).symm
    _ = ((‖projP8 f‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Exact dissipativity identity for `shakhovModeOp τ r k` on `VelHilbert`:
$\mathrm{Re} \langle f, \hat{\mathcal{L}}_{\mathbf{k}} f \rangle =
-\frac{1}{\tau} \|(I - \mathbb{P}_5 - \mathbb{P}_8) f\|^2 -
\frac{1 - r}{\tau} \|\mathbb{P}_8 f\|^2$. -/
theorem re_inner_shakhovModeOp (τ r : ℝ) (k : WaveVec) (f : (shakhovModeOp τ r k).domain) :
    (⟪(f : VelHilbert), shakhovModeOp τ r k f⟫_ℂ).re =
      -(1 / τ) * ‖(ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) (f : VelHilbert)‖ ^ 2 -
        ((1 - r) / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2 := by
  rw [shakhovModeOp_apply, inner_sub_right, inner_smul_right]
  have hstream : (Complex.I * ⟪(f : VelHilbert),
      streamOp k ⟨f.1, le_of_eq (shakhovModeOp_domain τ r k) f.2⟩⟫_ℂ).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    exact neg_eq_zero.mpr (im_inner_streamOp_self k
      ⟨f.1, le_of_eq (shakhovModeOp_domain τ r k) f.2⟩)
  have hcoll : collisionShiftCLM τ r (f : VelHilbert) =
      (-(1 / τ : ℝ) : ℂ) •
        ((ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) (f : VelHilbert)) +
      (-((1 - r) / τ : ℝ) : ℂ) • projP8 (f : VelHilbert) := by
    rw [collisionShiftCLM_apply, shakhovB_apply]
    simp only [_root_.sub_apply, ContinuousLinearMap.id_apply]
    have hcoeff : (-((1 - r) / τ : ℝ) : ℂ) = -((1 / τ : ℝ) : ℂ) + (r : ℂ) * ((1 / τ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoeff]
    push_cast
    module
  rw [Complex.sub_re, hstream, sub_zero, hcoll, inner_add_right, inner_smul_right, inner_smul_right,
    inner_projRem_self, inner_projP8_self_eq_norm_sq]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

/-- For $0 < \tau$ and $0 \le r \le 1$, `shakhovModeOp τ r k` is dissipative on `VelHilbert`. -/
theorem re_inner_shakhovModeOp_nonpos {τ r : ℝ} (hτ : 0 < τ) (hr : r ∈ Set.Icc 0 1)
    (k : WaveVec) (f : (shakhovModeOp τ r k).domain) :
    (⟪(f : VelHilbert), shakhovModeOp τ r k f⟫_ℂ).re ≤ 0 := by
  rw [re_inner_shakhovModeOp]
  have h1 : 0 ≤ (1 / τ) *
      ‖(ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) (f : VelHilbert)‖ ^ 2 := by
    positivity
  have h2 : 0 ≤ ((1 - r) / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hr.2) hτ.le) (sq_nonneg _)
  linarith

/-- Uniform upper numerical-range bound valid for every $r \in \mathbb{R}$ and $0 < \tau$. -/
theorem re_inner_shakhovModeOp_le_max {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (k : WaveVec)
    (f : (shakhovModeOp τ r k).domain) :
    (⟪(f : VelHilbert), shakhovModeOp τ r k f⟫_ℂ).re ≤
      max 0 ((r - 1) / τ) * ‖(f : VelHilbert)‖ ^ 2 := by
  rw [re_inner_shakhovModeOp]
  have hrem : 0 ≤ (1 / τ) *
      ‖(ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) (f : VelHilbert)‖ ^ 2 := by
    positivity
  have hp8_le : ‖projP8 (f : VelHilbert)‖ ^ 2 ≤ ‖(f : VelHilbert)‖ ^ 2 := by
    have hpyth := norm_sq_eq_projP5_add_projP8_add_rem (f : VelHilbert)
    have hp5 : 0 ≤ ‖projP5 (f : VelHilbert)‖ ^ 2 := sq_nonneg _
    have hr' : 0 ≤ ‖(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) (f : VelHilbert)‖ ^ 2 :=
      sq_nonneg _
    linarith
  have hterm : -((1 - r) / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2 ≤
      max 0 ((r - 1) / τ) * ‖(f : VelHilbert)‖ ^ 2 := by
    rw [show -((1 - r) / τ) = (r - 1) / τ from by ring]
    calc ((r - 1) / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2
        ≤ max 0 ((r - 1) / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ ≤ max 0 ((r - 1) / τ) * ‖(f : VelHilbert)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hp8_le (le_max_left _ _)
  linarith

private lemma streamOp_neg (k : WaveVec) : streamOp (-k) = -(streamOp k) := by
  have hdom : (streamOp (-k)).domain = (-(streamOp k)).domain := by
    ext f
    simp only [streamOp_def, LinearPMap.neg_domain, MeasureTheory.l2MultOp_domain,
      MeasureTheory.mem_l2MultOpDomain_iff, streamSymbol_neg, neg_mul]
    exact ⟨fun h ↦ by simpa only [Pi.neg_def, neg_neg] using h.neg,
      fun h ↦ by simpa only [Pi.neg_def] using h.neg⟩
  refine LinearPMap.ext hdom fun f hf hf' ↦ Lp.ext ?_
  filter_upwards [streamOp_apply_ae (-k) ⟨f, hf⟩, Lp.coeFn_neg (streamOp k ⟨f, hf'⟩),
    streamOp_apply_ae k ⟨f, hf'⟩] with v h1 hneg h2
  rw [h1, LinearPMap.neg_apply, hneg, Pi.neg_apply, h2, streamSymbol_neg, neg_mul]

private lemma norm_shift_shakhovModeOp_ge {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (k : WaveVec) (lam : ℂ)
    (f : (shakhovModeOp τ r k).domain) :
    (lam.re - max 0 ((r - 1) / τ)) * ‖(f : VelHilbert)‖ ≤
      ‖lam • (f : VelHilbert) - shakhovModeOp τ r k f‖ := by
  by_cases hf0 : (f : VelHilbert) = 0
  · simp [hf0]
  · have hfn : 0 < ‖(f : VelHilbert)‖ := norm_pos_iff.mpr hf0
    have hre_inner : (lam.re - max 0 ((r - 1) / τ)) * ‖(f : VelHilbert)‖ ^ 2 ≤
        (⟪(f : VelHilbert), lam • (f : VelHilbert) - shakhovModeOp τ r k f⟫_ℂ).re := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      linarith [re_inner_shakhovModeOp_le_max hτ r k f]
    have hcs : (⟪(f : VelHilbert), lam • (f : VelHilbert) - shakhovModeOp τ r k f⟫_ℂ).re ≤
        ‖(f : VelHilbert)‖ * ‖lam • (f : VelHilbert) - shakhovModeOp τ r k f‖ := by
      have h := re_inner_le_norm (𝕜 := ℂ) (f : VelHilbert)
        (lam • (f : VelHilbert) - shakhovModeOp τ r k f)
      rwa [RCLike.re_to_complex] at h
    have hmul : ‖(f : VelHilbert)‖ * ((lam.re - max 0 ((r - 1) / τ)) * ‖(f : VelHilbert)‖) ≤
        ‖(f : VelHilbert)‖ * ‖lam • (f : VelHilbert) - shakhovModeOp τ r k f‖ := by
      calc ‖(f : VelHilbert)‖ * ((lam.re - max 0 ((r - 1) / τ)) * ‖(f : VelHilbert)‖)
          = (lam.re - max 0 ((r - 1) / τ)) * ‖(f : VelHilbert)‖ ^ 2 := by ring
        _ ≤ ‖(f : VelHilbert)‖ * ‖lam • (f : VelHilbert) - shakhovModeOp τ r k f‖ :=
            hre_inner.trans hcs
    exact le_of_mul_le_mul_left hmul hfn

/-- Every complex scalar $\lambda$ with $\mathrm{Re} \lambda > \max(0, (r - 1)/\tau)$ lies in
the resolvent set of `shakhovModeOp τ r k`, with resolvent norm bounded by
$(\mathrm{Re} \lambda - \max(0, (r - 1)/\tau))^{-1}$. -/
theorem mem_resolventSet_and_norm_le_shakhovModeOp_of_re_gt {τ : ℝ} (hτ : 0 < τ) (r : ℝ)
    (k : WaveVec) {lam : ℂ} (hre : max 0 ((r - 1) / τ) < lam.re) :
    lam ∈ (shakhovModeOp τ r k).resolventSet ∧
      ‖(shakhovModeOp τ r k).resolvent lam‖ ≤ (lam.re - max 0 ((r - 1) / τ))⁻¹ := by
  set c := lam.re - max 0 ((r - 1) / τ)
  have hc : 0 < c := sub_pos.mpr hre
  have hbd := norm_shift_shakhovModeOp_ge hτ r k lam
  have hcl : _root_.IsClosed
      (Set.range fun f : (shakhovModeOp τ r k).domain ↦
        lam • (f : VelHilbert) - shakhovModeOp τ r k f) := by
    rw [← isSeqClosed_iff_isClosed]
    intro yseq y hyseq hlim
    choose xseq hxseq using hyseq
    have hcauchy_y : CauchySeq yseq := hlim.cauchySeq
    have hcauchy_x : CauchySeq (fun n ↦ (xseq n : VelHilbert)) := by
      rw [Metric.cauchySeq_iff] at hcauchy_y ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_y (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff := hbd (xseq m - xseq n)
      have heq : lam • ((xseq m - xseq n : (shakhovModeOp τ r k).domain) : VelHilbert) -
          shakhovModeOp τ r k (xseq m - xseq n) = yseq m - yseq n := by
        rw [Submodule.coe_sub, smul_sub, (shakhovModeOp τ r k).map_sub, ← hxseq m, ← hxseq n]
        module
      rw [heq, Submodule.coe_sub, ← dist_eq_norm, ← dist_eq_norm] at hdiff
      exact (mul_lt_mul_iff_right₀ hc).mp (hdiff.trans_lt (hN m hm n hn))
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_x
    have hAx_lim : Tendsto (fun n ↦ shakhovModeOp τ r k (xseq n)) atTop (𝓝 (lam • x - y)) := by
      have h1 : (fun n ↦ shakhovModeOp τ r k (xseq n)) =
          fun n ↦ lam • (xseq n : VelHilbert) - yseq n :=
        funext fun n ↦ eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (hxseq n)).symm
      rw [h1]
      exact (hx_lim.const_smul lam).sub hlim
    have hmem_graph : (x, lam • x - y) ∈ (shakhovModeOp τ r k).graph :=
      (shakhovModeOp_isClosed τ r k).isSeqClosed
        (fun n ↦ (shakhovModeOp τ r k).mem_graph (xseq n)) (hx_lim.prodMk_nhds hAx_lim)
    obtain ⟨u, rfl, hAu⟩ := (LinearPMap.mem_graph_iff _).mp hmem_graph
    dsimp only at hAu
    exact ⟨u, by dsimp only; rw [hAu]; abel⟩
  have hd : DenseRange
      (fun f : (shakhovModeOp τ r k).domain ↦
        lam • (f : VelHilbert) - shakhovModeOp τ r k f) := by
    let S : Submodule ℂ VelHilbert :=
      LinearMap.range ((shakhovModeOp τ r k).shiftLinearMap lam)
    have hrange : (Set.range fun f : (shakhovModeOp τ r k).domain ↦
        lam • (f : VelHilbert) - shakhovModeOp τ r k f) = (S : Set VelHilbert) := by
      ext y; simp [S, LinearPMap.shiftLinearMap_apply]
    rw [DenseRange, hrange, S.dense_iff_topologicalClosure_eq_top,
      ← Submodule.orthogonal_eq_bot_iff]
    refine eq_bot_iff.mpr fun g hg ↦ (Submodule.mem_bot ℂ).mpr ?_
    set w₀ : VelHilbert := (-Complex.I) • ((starRingEnd ℂ) lam • g - collisionShiftCLM τ r g)
    have hadj_eq : ∀ f : (streamOp k).domain, ⟪w₀, (f : VelHilbert)⟫_ℂ =
        ⟪g, streamOp k f⟫_ℂ := fun f ↦ by
      let fs : (shakhovModeOp τ r k).domain :=
        ⟨f.1, le_of_eq (shakhovModeOp_domain τ r k).symm f.2⟩
      have hmem : (shakhovModeOp τ r k).shiftLinearMap lam fs ∈ S.topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨fs, rfl⟩
      have h0 : ⟪lam • (fs : VelHilbert) - shakhovModeOp τ r k fs, g⟫_ℂ = 0 := by
        rw [← LinearPMap.shiftLinearMap_apply]
        exact (S.topologicalClosure.mem_orthogonal g).mp hg _ hmem
      have hfs : (⟨(fs : VelHilbert), le_of_eq (shakhovModeOp_domain τ r k) fs.2⟩ :
          (streamOp k).domain) = f := Subtype.ext rfl
      have hfs1 : (fs : VelHilbert) = (f : VelHilbert) := rfl
      rw [shakhovModeOp_apply, hfs, hfs1, sub_sub_eq_add_sub, inner_sub_left, inner_add_left,
        inner_smul_left, inner_smul_left] at h0
      have hB : ⟪collisionShiftCLM τ r (f : VelHilbert), g⟫_ℂ =
          ⟪(f : VelHilbert), collisionShiftCLM τ r g⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (isSelfAdjoint_collisionShiftCLM τ r) _ _
      rw [hB, ← inner_smul_right (f : VelHilbert) g ((starRingEnd ℂ) lam),
        Complex.conj_I] at h0
      have h1 : Complex.I * ⟪streamOp k f, g⟫_ℂ =
          ⟪(f : VelHilbert), (starRingEnd ℂ) lam • g - collisionShiftCLM τ r g⟫_ℂ := by
        rw [inner_sub_right]
        exact eq_of_sub_eq_zero (neg_eq_zero.mp (by rw [← h0]; ring))
      have hII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      have hmul := congrArg ((-Complex.I) * ·) h1
      rw [← mul_assoc, hII, one_mul] at hmul
      have hc := congrArg (starRingEnd ℂ) hmul
      change ⟪(-Complex.I) • ((starRingEnd ℂ) lam • g - collisionShiftCLM τ r g),
        (f : VelHilbert)⟫_ℂ = _
      rw [inner_smul_left]
      simpa only [map_mul, inner_conj_symm] using hc.symm
    have hg_dom : g ∈ (streamOp k)†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists g ⟨w₀, hadj_eq⟩
    have hTadj : (streamOp k)† ⟨g, hg_dom⟩ = w₀ :=
      LinearPMap.adjoint_apply_eq (streamOp_denseDomain k) ⟨g, hg_dom⟩ hadj_eq
    have hgraph : (g, w₀) ∈ (streamOp k).graph := by
      rw [← LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_streamOp k), LinearPMap.mem_graph_iff]
      exact ⟨⟨g, hg_dom⟩, rfl, hTadj⟩
    obtain ⟨u, rfl, hSu⟩ := (LinearPMap.mem_graph_iff _).mp hgraph
    dsimp only at hSu
    have hu_neg : (u : VelHilbert) ∈ (shakhovModeOp τ r (-k)).domain := by
      rw [shakhovModeOp_domain]
      rw [streamOp_neg, LinearPMap.neg_domain]; exact u.2
    have hshift0 : (starRingEnd ℂ) lam • (u : VelHilbert) -
        shakhovModeOp τ r (-k) ⟨u.1, hu_neg⟩ = 0 := by
      rw [shakhovModeOp_apply]
      have hneg_app : streamOp (-k) ⟨u.1, le_of_eq (shakhovModeOp_domain τ r (-k)) hu_neg⟩ =
          -(streamOp k u) := by
        apply Lp.ext
        filter_upwards [streamOp_apply_ae (-k)
            ⟨u.1, le_of_eq (shakhovModeOp_domain τ r (-k)) hu_neg⟩,
          Lp.coeFn_neg (streamOp k u), streamOp_apply_ae k u] with v h1 hneg h2
        rw [h1, hneg, Pi.neg_apply, h2, streamSymbol_neg, neg_mul]
      rw [hneg_app, smul_neg, sub_neg_eq_add, hSu, smul_smul,
        show Complex.I * (-Complex.I) = 1 from by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
      abel
    have hnorm0 := norm_shift_shakhovModeOp_ge hτ r (-k) ((starRingEnd ℂ) lam) ⟨u.1, hu_neg⟩
    rw [Complex.conj_re, hshift0, norm_zero] at hnorm0
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hnorm0 hc)
  have hres : lam ∈ (shakhovModeOp τ r k).resolventSet :=
    LinearPMap.mem_resolventSet_iff_isClosed_denseRange_norm_le.mpr ⟨hcl, hd, c, hc, hbd⟩
  exact ⟨hres, (LinearPMap.isResolventAt_resolvent hres).norm_le_inv hc hbd⟩

/-- For $0 < \tau$ and $0 \le r \le 1$, every spectral value of `shakhovModeOp τ r k` lies in the
closed left half-plane $\mathrm{Re} \lambda \le 0$. -/
theorem re_le_zero_of_mem_spectrum_shakhovModeOp {τ r : ℝ} (hτ : 0 < τ) (hr : r ∈ Set.Icc 0 1)
    (k : WaveVec) {lam : ℂ} (hlam : lam ∈ (shakhovModeOp τ r k).spectrum) :
    lam.re ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hmax : max 0 ((r - 1) / τ) = 0 :=
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hτ.le)
  have hgt : max 0 ((r - 1) / τ) < lam.re := by rwa [hmax]
  exact ((shakhovModeOp τ r k).mem_spectrum_iff lam).mp hlam
    (mem_resolventSet_and_norm_le_shakhovModeOp_of_re_gt hτ r k hgt).1

/-- Lower decay bound for $0 < \tau$ and $0 \le r$:
$-\frac{1}{\tau} \|f\|^2 \le \mathrm{Re} \langle f, \hat{\mathcal{L}}_{\mathbf{k}} f\rangle$. -/
theorem re_inner_shakhovModeOp_ge_neg_inv_tau {τ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (k : WaveVec)
    (f : (shakhovModeOp τ r k).domain) :
    -(1 / τ) * ‖(f : VelHilbert)‖ ^ 2 ≤
      (⟪(f : VelHilbert), shakhovModeOp τ r k f⟫_ℂ).re := by
  rw [re_inner_shakhovModeOp]
  have hpyth := norm_sq_eq_projP5_add_projP8_add_rem (f : VelHilbert)
  have heq : ‖(ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) (f : VelHilbert)‖ =
      ‖(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) (f : VelHilbert)‖ := rfl
  rw [heq]
  have hdiff : (-(1 / τ) *
      ‖(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) (f : VelHilbert)‖ ^ 2 -
        ((1 - r) / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2) - (-(1 / τ) * ‖(f : VelHilbert)‖ ^ 2) =
      (1 / τ) * ‖projP5 (f : VelHilbert)‖ ^ 2 + (r / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2 := by
    rw [← hpyth]; ring
  have hnn : 0 ≤ (1 / τ) * ‖projP5 (f : VelHilbert)‖ ^ 2 +
      (r / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2 := by positivity
  linarith

/-- Lower decay bound for $0 < \tau$ and $r < 0$:
$\frac{r - 1}{\tau} \|f\|^2 \le
\mathrm{Re} \langle f, \hat{\mathcal{L}}_{\mathbf{k}} f\rangle$. -/
theorem re_inner_shakhovModeOp_ge_sub_one_div_tau {τ r : ℝ} (hτ : 0 < τ) (hr : r < 0)
    (k : WaveVec) (f : (shakhovModeOp τ r k).domain) :
    ((r - 1) / τ) * ‖(f : VelHilbert)‖ ^ 2 ≤
      (⟪(f : VelHilbert), shakhovModeOp τ r k f⟫_ℂ).re := by
  rw [re_inner_shakhovModeOp]
  have hpyth := norm_sq_eq_projP5_add_projP8_add_rem (f : VelHilbert)
  have heq : ‖(ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8) (f : VelHilbert)‖ =
      ‖(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) (f : VelHilbert)‖ := rfl
  rw [heq]
  have hdiff : (-(1 / τ) *
      ‖(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) (f : VelHilbert)‖ ^ 2 -
        ((1 - r) / τ) * ‖projP8 (f : VelHilbert)‖ ^ 2) -
        (((r - 1) / τ) * ‖(f : VelHilbert)‖ ^ 2) =
      ((1 - r) / τ) * ‖projP5 (f : VelHilbert)‖ ^ 2 +
        ((-r) / τ) *
          ‖(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) (f : VelHilbert)‖ ^ 2 := by
    rw [← hpyth]; ring
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < -r := by linarith
  have hnn : 0 ≤ ((1 - r) / τ) * ‖projP5 (f : VelHilbert)‖ ^ 2 +
      ((-r) / τ) *
        ‖(1 - projP5 - projP8 : VelHilbert →L[ℂ] VelHilbert) (f : VelHilbert)‖ ^ 2 := by
    positivity
  linarith

/-! ### 3. Spatially Homogeneous Spectrum and Eigenspace Dimensions at `k = 0` -/

/-- At $\mathbf{k} = 0$, the domain of `shakhovModeOp τ r 0` is `⊤`. -/
theorem shakhovModeOp_zero_domain (τ r : ℝ) : (shakhovModeOp τ r 0).domain = ⊤ := by
  rw [shakhovModeOp_domain, streamOp_zero_domain]

/-- At $\mathbf{k} = 0$, `shakhovModeOp τ r 0` reduces to the bounded operator
`collisionShiftCLM τ r`. -/
theorem shakhovModeOp_zero_apply (τ r : ℝ) (f : (shakhovModeOp τ r 0).domain) :
    shakhovModeOp τ r 0 f = collisionShiftCLM τ r (f : VelHilbert) := by
  rw [shakhovModeOp_apply, streamOp_zero_apply, smul_zero, sub_zero]

/-- Identification of `shakhovModeOp τ r 0` with `(collisionShiftCLM τ r).toLinearMap.toPMap ⊤`. -/
theorem shakhovModeOp_zero_eq_toPMap (τ r : ℝ) :
    shakhovModeOp τ r 0 = (collisionShiftCLM τ r).toLinearMap.toPMap ⊤ :=
  LinearPMap.ext (shakhovModeOp_zero_domain τ r) fun f hf _ ↦ shakhovModeOp_zero_apply τ r ⟨f, hf⟩

/-- The five collisional invariants $e_0, \dots, e_4$ lie in the kernel of `shakhovModeOp τ r 0`. -/
theorem shakhovModeOp_zero_shakhovBasis_of_lt_five (τ r : ℝ) {j : Fin 8} (hj : j.val < 5) :
    shakhovModeOp τ r 0 ⟨shakhovBasis j, by simp⟩ = 0 := by
  rw [shakhovModeOp_zero_apply, collisionShiftCLM_apply, shakhovB_shakhovBasis, diagDr_apply_same,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h, one_smul]
  module

/-- The three heat-flux basis vectors $e_5, e_6, e_7$ are eigenvectors of `shakhovModeOp τ r 0`
with eigenvalue $-(1 - r)/\tau$. -/
theorem shakhovModeOp_zero_shakhovBasis_of_five_le (τ r : ℝ) {j : Fin 8} (hj : 5 ≤ j.val) :
    shakhovModeOp τ r 0 ⟨shakhovBasis j, by simp⟩ = (-(1 - r) / τ : ℂ) • shakhovBasis j := by
  rw [shakhovModeOp_zero_apply, collisionShiftCLM_apply, shakhovB_shakhovBasis, diagDr_apply_same,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hj)]
  have hc : (-(1 / τ : ℝ) : ℂ) + ((1 / τ : ℝ) : ℂ) * (r : ℂ) = (-(1 - r) / τ : ℂ) := by
    push_cast; ring
  rw [smul_smul, ← add_smul, hc]

/-- On the orthogonal complement of `span (range shakhovBasis)`, `shakhovModeOp τ r 0` acts as
scalar multiplication by $-1/\tau$. -/
theorem shakhovModeOp_zero_of_mem_orthogonal (τ r : ℝ) {f : VelHilbert}
    (hf : f ∈ (Submodule.span ℂ (Set.range shakhovBasis))ᗮ) :
    shakhovModeOp τ r 0 ⟨f, by simp⟩ = (-1 / τ : ℂ) • f := by
  have hcoeff : ∀ j : Fin 8, shakhovCoeff f j = 0 := fun j ↦ by
    rw [shakhovCoeff_def]
    exact (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨j, rfl⟩)
  have hp5 : projP5 f = 0 := by simp [projP5_apply, hcoeff]
  have hp8 : projP8 f = 0 := by simp [projP8_apply, hcoeff]
  rw [shakhovModeOp_zero_apply, collisionShiftCLM_apply, shakhovB_apply, hp5, hp8, smul_zero,
    add_zero, smul_zero, add_zero]
  congr 1; push_cast; ring

private abbrev projRem : VelHilbert →L[ℂ] VelHilbert :=
  ContinuousLinearMap.id ℂ VelHilbert - projP5 - projP8

private lemma projP5_projRem (f : VelHilbert) : projP5 (projRem f) = 0 := by
  simp [projRem, _root_.sub_apply]

private lemma projP8_projRem (f : VelHilbert) : projP8 (projRem f) = 0 := by
  simp [projRem, _root_.sub_apply]

private lemma projRem_projP5 (f : VelHilbert) : projRem (projP5 f) = 0 := by
  simp [projRem, _root_.sub_apply]

private lemma projRem_projP8 (f : VelHilbert) : projRem (projP8 f) = 0 := by
  simp [projRem, _root_.sub_apply]

private lemma projRem_projRem (f : VelHilbert) : projRem (projRem f) = projRem f := by
  simp only [projRem, _root_.sub_apply, ContinuousLinearMap.id_apply, map_sub, projP5_projP5,
    projP5_projP8, projP8_projP5, projP8_projP8]; abel

private lemma shift_collisionShiftCLM_decomp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (lam : ℂ)
    (g : VelHilbert) :
    lam • g - collisionShiftCLM τ r g =
      lam • projP5 g + (lam + (1 - (r : ℂ)) / (τ : ℂ)) • projP8 g +
        (lam + 1 / (τ : ℂ)) • projRem g := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hg : g = projP5 g + projP8 g + projRem g := by
    simp only [projRem, _root_.sub_apply, ContinuousLinearMap.id_apply]; abel
  have hcoll : collisionShiftCLM τ r g =
      (-((1 - (r : ℂ)) / (τ : ℂ))) • projP8 g + (-(1 / (τ : ℂ))) • projRem g := by
    rw [collisionShiftCLM_apply, shakhovB_apply]
    conv_lhs => rw [show (-(1 / τ : ℝ) : ℂ) • g =
      (-(1 / τ : ℝ) : ℂ) • (projP5 g + projP8 g + projRem g) from congrArg _ hg]
    have h2 : (-(1 / τ : ℝ) : ℂ) • projP8 g + ((1 / τ : ℝ) : ℂ) • (r : ℂ) • projP8 g =
        (-((1 - (r : ℂ)) / (τ : ℂ))) • projP8 g := by
      rw [smul_smul, ← add_smul]
      congr 1; push_cast; field_simp; ring
    have h3 : (-(1 / τ : ℝ) : ℂ) = -(1 / (τ : ℂ)) := by push_cast; ring
    simp only [smul_add]
    rw [show (-(1 / τ : ℝ) : ℂ) • projP5 g +
          (-(1 / τ : ℝ) : ℂ) • projP8 g +
          (-(1 / τ : ℝ) : ℂ) • projRem g +
          (((1 / τ : ℝ) : ℂ) • projP5 g + ((1 / τ : ℝ) : ℂ) • (r : ℂ) • projP8 g) =
        ((-(1 / τ : ℝ) : ℂ) • projP5 g + ((1 / τ : ℝ) : ℂ) • projP5 g) +
          ((-(1 / τ : ℝ) : ℂ) • projP8 g + ((1 / τ : ℝ) : ℂ) • (r : ℂ) • projP8 g) +
          (-(1 / τ : ℝ) : ℂ) • projRem g from by abel,
      ← add_smul, show (-(1 / τ : ℝ) : ℂ) + (1 / τ : ℝ) = 0 from by push_cast; ring,
      zero_smul, zero_add, h2, h3]
  rw [hcoll, show lam • g = lam • (projP5 g + projP8 g + projRem g) from congrArg _ hg]
  module

private lemma three_proj_eq_zero_iff (a b c : ℂ) (g : VelHilbert) :
    a • projP5 g + b • projP8 g + c • projRem g = 0 ↔
      a • projP5 g = 0 ∧ b • projP8 g = 0 ∧ c • projRem g = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3, add_zero, add_zero]⟩
  · have h1 := congrArg projP5 h
    simpa only [map_add, map_smul, map_zero, projP5_projP5, projP5_projP8, projP5_projRem,
      smul_zero, add_zero, zero_add] using h1
  · have h2 := congrArg projP8 h
    simpa only [map_add, map_smul, map_zero, projP8_projP5, projP8_projP8, projP8_projRem,
      smul_zero, add_zero, zero_add] using h2
  · have h3 := congrArg projRem h
    simpa only [map_add, map_smul, map_zero, projRem_projP5, projRem_projP8, projRem_projRem,
      smul_zero, add_zero, zero_add] using h3

private def hermiteAxisUnit (n : ℕ) : VelHilbert :=
  ((((n ! : ℝ).sqrt)⁻¹ : ℝ) : ℂ) • (memLp_hermite3DFun ![n, 0, 0]).toLp
    (fun v ↦ (hermite3DFun ![n, 0, 0] v : ℂ))

private lemma orthonormal_hermiteAxisUnit : Orthonormal ℂ hermiteAxisUnit := by
  rw [orthonormal_iff_ite]
  intro m n
  dsimp only [hermiteAxisUnit]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, L2.inner_def]
  have hae : (fun v : VelSpace ↦
      ⟪(memLp_hermite3DFun ![m, 0, 0]).toLp _ v, (memLp_hermite3DFun ![n, 0, 0]).toLp _ v⟫_ℂ) =ᵐ[
        velMeasure]
      fun v ↦ ((hermite3DFun ![m, 0, 0] v * hermite3DFun ![n, 0, 0] v : ℝ) : ℂ) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_hermite3DFun ![m, 0, 0]),
      MemLp.coeFn_toLp (memLp_hermite3DFun ![n, 0, 0])] with v hm hn
    rw [hm, hn, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal, integral_hermite3DFun_mul_velMeasure]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hpos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hsqrt : Real.sqrt (m ! : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (m ! : ℝ) * Real.sqrt (m ! : ℝ) = (m ! : ℝ) := Real.mul_self_sqrt hpos.le
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    suffices (Real.sqrt (m ! : ℝ))⁻¹ * ((Real.sqrt (m ! : ℝ))⁻¹ * (m ! : ℝ)) = 1 by
      rw [this, Complex.ofReal_one]
    field_simp [hsqrt]
    rw [sq, hsq]
  · have hvec : (![m, 0, 0] : Fin 3 → ℕ) ≠ ![n, 0, 0] := fun h ↦ hmn (congrFun h 0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvec, ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
    simp

/-- `VelHilbert` is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_velHilbert : ¬ FiniteDimensional ℂ VelHilbert := by
  intro hfd
  let k := Module.finrank ℂ VelHilbert + 1
  have hli : LinearIndependent ℂ (fun i : Fin k ↦ hermiteAxisUnit i.val) :=
    orthonormal_hermiteAxisUnit.linearIndependent.comp Fin.val (fun _ _ ↦ Fin.ext)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

private lemma exists_nonzero_mem_shakhov_orthogonal :
    ∃ w : VelHilbert, w ≠ 0 ∧ w ∈ (Submodule.span ℂ (Set.range shakhovBasis))ᗮ := by
  set S := Submodule.span ℂ (Set.range shakhovBasis)
  have hfin : Module.finrank ℂ S = 8 := by
    rw [finrank_span_eq_card linearIndependent_shakhovBasis, Fintype.card_fin]
  have ⟨i, hi⟩ : ∃ i : Fin 9, hermiteAxisUnit i.val ∉ S := by
    by_contra hall; push Not at hall
    let u : Fin 9 → S := fun i ↦ ⟨hermiteAxisUnit i.val, hall i⟩
    have hu : LinearIndependent ℂ u := LinearIndependent.of_comp S.subtype
      (orthonormal_hermiteAxisUnit.linearIndependent.comp Fin.val (fun _ _ ↦ Fin.ext))
    have : FiniteDimensional ℂ S :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range shakhovBasis)
    have hle := hu.fintype_card_le_finrank
    rw [Fintype.card_fin, hfin] at hle; omega
  refine ⟨projRem (hermiteAxisUnit i.val), fun h0 ↦ hi ?_, ?_⟩
  · have hg : hermiteAxisUnit i.val =
        projP5 (hermiteAxisUnit i.val) + projP8 (hermiteAxisUnit i.val) := by
      have : hermiteAxisUnit i.val - projP5 (hermiteAxisUnit i.val) -
          projP8 (hermiteAxisUnit i.val) = 0 := h0
      exact sub_eq_zero.mp (by rw [← sub_sub]; exact this)
    rw [hg, projP5_apply, projP8_apply]
    exact Submodule.add_mem S
      (Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨j, rfl⟩))
  · rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, projRem (hermiteAxisUnit i.val)⟫_ℂ = 0)
      ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    by_cases hj : j.val < 5
    · have hb : shakhovBasis j = projP5 (shakhovBasis j) := by
        rw [projP5_shakhovBasis, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      rw [hb, inner_projP5_left, projP5_projRem, inner_zero_right]
    · have hj5 : 5 ≤ j.val := not_lt.mp hj
      have hb : shakhovBasis j = projP8 (shakhovBasis j) := by
        rw [projP8_shakhovBasis, ite_eq_left_iff.mpr fun h ↦ absurd hj5 h]
      rw [hb, inner_projP8_left, projP8_projRem, inner_zero_right]

/-- Exact three-point spectrum of `shakhovModeOp τ r 0` when $\tau \neq 0$:
$\sigma(\hat{\mathcal{L}}_0) = \{-1/\tau, -(1 - r)/\tau, 0\}$. -/
theorem shakhovModeOp_zero_spectrum {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) :
    (shakhovModeOp τ r 0).spectrum = {(-1 / τ : ℂ), (-(1 - r) / τ : ℂ), 0} := by
  ext lam
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hlam
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨hfast, hslow, hc5⟩
    have hc8 : lam + (1 - (r : ℂ)) / (τ : ℂ) ≠ 0 := fun h ↦
      hslow (eq_of_sub_eq_zero (by linear_combination h))
    have hcR : lam + 1 / (τ : ℂ) ≠ 0 := fun h ↦
      hfast (eq_of_sub_eq_zero (by linear_combination h))
    let R : VelHilbert →L[ℂ] VelHilbert :=
      lam⁻¹ • projP5 + (lam + (1 - (r : ℂ)) / (τ : ℂ))⁻¹ • projP8 +
        (lam + 1 / (τ : ℂ))⁻¹ • projRem
    have hR : LinearPMap.IsResolventAt (shakhovModeOp τ r 0) lam R := by
      refine ⟨fun _ ↦ by simp, fun y ↦ ?_, fun x ↦ ?_⟩
      · rw [shakhovModeOp_zero_apply, shift_collisionShiftCLM_decomp hτ r lam (R y)]
        simp only [R, _root_.add_apply, _root_.smul_apply, map_add, map_smul, projP5_projP5,
          projP5_projP8, projP5_projRem, projP8_projP5, projP8_projP8, projP8_projRem,
          projRem_projP5, projRem_projP8, projRem_projRem, smul_zero, add_zero, zero_add,
          smul_smul, mul_inv_cancel₀ hc5, mul_inv_cancel₀ hc8, mul_inv_cancel₀ hcR, one_smul]
        simp only [projRem, _root_.sub_apply, ContinuousLinearMap.id_apply]; abel
      · rw [shakhovModeOp_zero_apply, shift_collisionShiftCLM_decomp hτ r lam x.1]
        simp only [R, _root_.add_apply, _root_.smul_apply, map_add, map_smul, projP5_projP5,
          projP5_projP8, projP5_projRem, projP8_projP5, projP8_projP8, projP8_projRem,
          projRem_projP5, projRem_projP8, projRem_projRem, smul_zero, add_zero, zero_add,
          smul_smul, mul_inv_cancel₀ hc5, mul_inv_cancel₀ hc8, mul_inv_cancel₀ hcR, one_smul]
        simp only [projRem, _root_.sub_apply, ContinuousLinearMap.id_apply]; abel
    exact ((shakhovModeOp τ r 0).mem_spectrum_iff lam).mp hlam hR.mem_resolventSet
  · rintro (rfl | rfl | rfl)
    · obtain ⟨w, hw0, hw⟩ := exists_nonzero_mem_shakhov_orthogonal
      exact LinearPMap.pointSpectrum_subset_spectrum _ ((LinearPMap.mem_pointSpectrum_iff _).mpr
        ⟨⟨w, by simp⟩, hw0, shakhovModeOp_zero_of_mem_orthogonal τ r hw⟩)
    · have hb0 : shakhovBasis 5 ≠ 0 := fun h ↦ by
        have := norm_shakhovBasis 5; rw [h, norm_zero] at this; norm_num at this
      exact LinearPMap.pointSpectrum_subset_spectrum _ ((LinearPMap.mem_pointSpectrum_iff _).mpr
        ⟨⟨shakhovBasis 5, by simp⟩, hb0,
          shakhovModeOp_zero_shakhovBasis_of_five_le τ r (by decide)⟩)
    · have hb0 : shakhovBasis 0 ≠ 0 := fun h ↦ by
        have := norm_shakhovBasis 0; rw [h, norm_zero] at this; norm_num at this
      exact LinearPMap.pointSpectrum_subset_spectrum _ ((LinearPMap.mem_pointSpectrum_iff _).mpr
        ⟨⟨shakhovBasis 0, by simp⟩, hb0,
          by rw [zero_smul]; exact shakhovModeOp_zero_shakhovBasis_of_lt_five τ r (by decide)⟩)

/-- At $\mathbf{k} = 0$, the essential spectrum of `shakhovModeOp τ r 0` is the singleton
$\{-1/\tau\}$ when $\tau \neq 0$. -/
theorem shakhovModeOp_zero_essentialSpectrum {τ : ℝ} (_hτ : τ ≠ 0) (r : ℝ) :
    (shakhovModeOp τ r 0).essentialSpectrum = {(-1 / τ : ℂ)} := by
  have hcomp : IsCompactOperator (((1 / τ : ℝ) : ℂ) • shakhovB r) := by
    have hfr : LinearMap.HasFiniteRange (((1 / τ : ℝ) : ℂ) • shakhovB r).toLinearMap := by
      rw [ContinuousLinearMap.toLinearMap_smul]
      exact (hasFiniteRange_shakhovB r).smul _
    exact hfr.isCompactOperator
  rw [shakhovModeOp_zero_eq_toPMap, LinearPMap.essentialSpectrum_toPMap_eq, collisionShiftCLM_def,
    ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator _ hcomp,
    show (-(1 / τ : ℝ) : ℂ) = (-1 / τ : ℂ) from by push_cast; ring]
  have hsub : ContinuousLinearMap.essentialSpectrum ℂ
      ((-1 / τ : ℂ) • ContinuousLinearMap.id ℂ VelHilbert) ⊆ {(-1 / τ : ℂ)} := fun z hz ↦ by
    rw [Set.mem_singleton_iff]
    by_contra hne
    set c : ℂ := (-1 / τ : ℂ) - z
    have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hu : IsUnit (c • (1 : VelHilbert →L[ℂ] VelHilbert)) :=
      ⟨⟨c • 1, c⁻¹ • 1,
        ContinuousLinearMap.ext fun v ↦ by simp [smul_smul, inv_mul_cancel₀ hc],
        ContinuousLinearMap.ext fun v ↦ by simp [smul_smul, mul_inv_cancel₀ hc]⟩, rfl⟩
    have heq : ((-1 / τ : ℂ) • ContinuousLinearMap.id ℂ VelHilbert -
        z • (1 : VelHilbert →L[ℂ] VelHilbert)) =
        c • (1 : VelHilbert →L[ℂ] VelHilbert) :=
      ContinuousLinearMap.ext fun v ↦ by simp [c, sub_smul]
    exact (ContinuousLinearMap.mem_essentialSpectrum_iff.mp hz) (heq ▸ hu.isBrowder.isFredholm)
  obtain ⟨z₀, hz₀⟩ :=
    ContinuousLinearMap.essentialSpectrum_nonempty not_finiteDimensional_velHilbert
      ((-1 / τ : ℂ) • ContinuousLinearMap.id ℂ VelHilbert)
  exact Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hsub hz₀ ▸ hz₀))

/-- Exact dimension $5$ of the nullspace of `shakhovModeOp τ r 0` when $\tau \neq 0$ and
$r \neq 1$. -/
theorem finrank_ker_shakhovModeOp_zero_at_zero {τ r : ℝ} (hτ : τ ≠ 0) (hr1 : r ≠ 1) :
    Module.finrank ℂ (LinearMap.ker ((shakhovModeOp τ r 0).shiftLinearMap 0)) = 5 := by
  have hc8 : (0 : ℂ) + (1 - (r : ℂ)) / (τ : ℂ) ≠ 0 := by
    rw [zero_add]
    exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hr1 (Complex.ofReal_injective h.symm))
      (Complex.ofReal_ne_zero.mpr hτ)
  have hcR : (0 : ℂ) + 1 / (τ : ℂ) ≠ 0 := by
    rw [zero_add]; exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr hτ)
  let b5 : Fin 5 → VelHilbert := fun j ↦ shakhovBasis ⟨j.val, by omega⟩
  have hli : LinearIndependent ℂ b5 :=
    linearIndependent_shakhovBasis.comp (fun j : Fin 5 ↦ ⟨j.val, by omega⟩)
      (fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  let S5 := Submodule.span ℂ (Set.range b5)
  have hker : ∀ f : (shakhovModeOp τ r 0).domain,
      f ∈ LinearMap.ker ((shakhovModeOp τ r 0).shiftLinearMap 0) ↔ (f : VelHilbert) ∈ S5 := by
    intro f
    rw [LinearMap.mem_ker, LinearPMap.shiftLinearMap_apply, shakhovModeOp_zero_apply,
      shift_collisionShiftCLM_decomp hτ r 0 f.1, three_proj_eq_zero_iff]
    simp only [zero_smul, true_and, smul_eq_zero, hc8, hcR, false_or]
    constructor
    · rintro ⟨hp8, hpR⟩
      have hf5 : f.1 = projP5 f.1 := by
        have : f.1 - projP5 f.1 - projP8 f.1 = 0 := hpR
        rw [hp8, sub_zero] at this; exact sub_eq_zero.mp this
      rw [hf5, projP5_apply]
      refine Submodule.sum_mem S5 fun j hj ↦ Submodule.smul_mem S5 _ (Submodule.subset_span ?_)
      fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · nomatch hj
      · nomatch hj
      · nomatch hj
    · refine Submodule.span_induction (p := fun x _ ↦ projP8 x = 0 ∧ projRem x = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ ⟨by rw [map_add, hx.1, hy.1, add_zero],
          by rw [map_add, hx.2, hy.2, add_zero]⟩)
        (fun c x _ hx ↦ ⟨by rw [map_smul, hx.1, smul_zero], by rw [map_smul, hx.2, smul_zero]⟩)
      rintro _ ⟨j, rfl⟩
      have hp5 : projP5 (b5 j) = b5 j := by
        dsimp only [b5]; rw [projP5_shakhovBasis, ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h]
      have hp8 : projP8 (b5 j) = 0 := by
        dsimp only [b5]
        rw [projP8_shakhovBasis,
          ite_eq_right_iff.mpr fun h ↦ by dsimp only at h; rw [Fin.val_mk] at h; omega]
      exact ⟨hp8, by simp [projRem, _root_.sub_apply, hp5, hp8]⟩
  let e : LinearMap.ker ((shakhovModeOp τ r 0).shiftLinearMap 0) ≃ₗ[ℂ] S5 :=
    { toFun := fun x ↦ ⟨x.1.1, (hker x.1).mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, by simp⟩, (hker ⟨y.1, by simp⟩).mpr y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [e.finrank_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exact dimension $3$ of the eigenspace of `shakhovModeOp τ r 0` at $-(1 - r)/\tau$ when
$\tau \neq 0$, $r \neq 0$, and $r \neq 1$. -/
theorem finrank_ker_shakhovModeOp_zero_at_slow {τ r : ℝ} (hτ : τ ≠ 0) (hr0 : r ≠ 0)
    (hr1 : r ≠ 1) :
    Module.finrank ℂ (LinearMap.ker ((shakhovModeOp τ r 0).shiftLinearMap (-(1 - r) / τ : ℂ))) =
      3 := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  set lam : ℂ := (-(1 - r) / τ : ℂ)
  have hc5 : lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
    hr1 (Complex.ofReal_injective h.symm))) hτC
  have hc8 : lam + (1 - (r : ℂ)) / (τ : ℂ) = 0 := by dsimp only [lam]; ring
  have hcR : lam + 1 / (τ : ℂ) ≠ 0 := by
    rw [show lam + 1 / (τ : ℂ) = (r : ℂ) / (τ : ℂ) from by dsimp only [lam]; field_simp; ring]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hr0) hτC
  let b3 : Fin 3 → VelHilbert := fun j ↦ shakhovBasis ⟨j.val + 5, by omega⟩
  have hli : LinearIndependent ℂ b3 :=
    linearIndependent_shakhovBasis.comp (fun j : Fin 3 ↦ ⟨j.val + 5, by omega⟩)
      (fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
  let S3 := Submodule.span ℂ (Set.range b3)
  have hker : ∀ f : (shakhovModeOp τ r 0).domain,
      f ∈ LinearMap.ker ((shakhovModeOp τ r 0).shiftLinearMap lam) ↔ (f : VelHilbert) ∈ S3 := by
    intro f
    rw [LinearMap.mem_ker, LinearPMap.shiftLinearMap_apply, shakhovModeOp_zero_apply,
      shift_collisionShiftCLM_decomp hτ r lam f.1, three_proj_eq_zero_iff]
    simp only [hc8, zero_smul, true_and, smul_eq_zero, hc5, hcR, false_or]
    constructor
    · rintro ⟨hp5, hpR⟩
      have hf8 : f.1 = projP8 f.1 := by
        have : f.1 - projP5 f.1 - projP8 f.1 = 0 := hpR
        rw [hp5, sub_zero] at this; exact sub_eq_zero.mp this
      rw [hf8, projP8_apply]
      refine Submodule.sum_mem S3 fun j hj ↦ Submodule.smul_mem S3 _ (Submodule.subset_span ?_)
      fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      · nomatch hj
      · nomatch hj
      · nomatch hj
      · nomatch hj
      · nomatch hj
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · refine Submodule.span_induction (p := fun x _ ↦ projP5 x = 0 ∧ projRem x = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ ⟨by rw [map_add, hx.1, hy.1, add_zero],
          by rw [map_add, hx.2, hy.2, add_zero]⟩)
        (fun c x _ hx ↦ ⟨by rw [map_smul, hx.1, smul_zero], by rw [map_smul, hx.2, smul_zero]⟩)
      rintro _ ⟨j, rfl⟩
      have hp5 : projP5 (b3 j) = 0 := by
        dsimp only [b3]
        rw [projP5_shakhovBasis,
          ite_eq_right_iff.mpr fun h ↦ by dsimp only at h; rw [Fin.val_mk] at h; omega]
      have hp8 : projP8 (b3 j) = b3 j := by
        dsimp only [b3]
        rw [projP8_shakhovBasis,
          ite_eq_left_iff.mpr fun h ↦ by dsimp only at h; rw [Fin.val_mk] at h; omega]
      exact ⟨hp5, by simp [projRem, _root_.sub_apply, hp5, hp8]⟩
  let e : LinearMap.ker ((shakhovModeOp τ r 0).shiftLinearMap lam) ≃ₗ[ℂ] S3 :=
    { toFun := fun x ↦ ⟨x.1.1, (hker x.1).mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, by simp⟩, (hker ⟨y.1, by simp⟩).mpr y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [e.finrank_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exact codimension $8$ of the eigenspace of `shakhovModeOp τ r 0` at $-1/\tau$ in `VelHilbert`
when $\tau \neq 0$ and $r \neq 0$. -/
theorem finrank_coker_ker_shakhovModeOp_zero_at_fast {τ r : ℝ} (hτ : τ ≠ 0) (hr0 : r ≠ 0) :
    Module.finrank ℂ
      (VelHilbert ⧸
        (LinearMap.ker ((shakhovModeOp τ r 0).shiftLinearMap (-1 / τ : ℂ))).map
          (shakhovModeOp τ r 0).domain.subtype) = 8 := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  set lam : ℂ := (-1 / τ : ℂ)
  have hc5 : lam ≠ 0 := div_ne_zero (by norm_num) hτC
  have hc8 : lam + (1 - (r : ℂ)) / (τ : ℂ) ≠ 0 := by
    rw [show lam + (1 - (r : ℂ)) / (τ : ℂ) = -(r : ℂ) / (τ : ℂ) from by
      dsimp only [lam]; field_simp; ring]
    exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr0)) hτC
  have hcR : lam + 1 / (τ : ℂ) = 0 := by dsimp only [lam]; ring
  let coeffLM : VelHilbert →ₗ[ℂ] (Fin 8 → ℂ) :=
    { toFun := fun f j ↦ shakhovCoeff f j
      map_add' := fun f g ↦ funext fun j ↦ by simp [shakhovCoeff_def, inner_add_right]
      map_smul' := fun c f ↦ funext fun j ↦ by simp [shakhovCoeff_def, inner_smul_right] }
  have hsurj : Function.Surjective coeffLM := fun α ↦ ⟨∑ i : Fin 8, α i • shakhovBasis i,
    funext fun j ↦ by
      change shakhovCoeff (∑ i : Fin 8, α i • shakhovBasis i) j = α j
      simp [shakhovCoeff_def, inner_sum, inner_smul_right, inner_shakhovBasis]⟩
  have hker_eq : (LinearMap.ker ((shakhovModeOp τ r 0).shiftLinearMap lam)).map
      (shakhovModeOp τ r 0).domain.subtype = LinearMap.ker coeffLM := by
    ext g
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearPMap.shiftLinearMap_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [shakhovModeOp_zero_apply, shift_collisionShiftCLM_decomp hτ r lam x.1,
        three_proj_eq_zero_iff] at hx
      simp only [hcR, zero_smul, and_true, smul_eq_zero, hc5, hc8, false_or] at hx
      funext j; change shakhovCoeff x.1 j = 0
      by_cases hj : j.val < 5
      · have hb : shakhovBasis j = projP5 (shakhovBasis j) := by
          rw [projP5_shakhovBasis, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        rw [shakhovCoeff_def, hb, inner_projP5_left, hx.1, inner_zero_right]
      · have hj5 : 5 ≤ j.val := not_lt.mp hj
        have hb : shakhovBasis j = projP8 (shakhovBasis j) := by
          rw [projP8_shakhovBasis, ite_eq_left_iff.mpr fun h ↦ absurd hj5 h]
        rw [shakhovCoeff_def, hb, inner_projP8_left, hx.2, inner_zero_right]
    · intro hg
      have hcj : ∀ j : Fin 8, shakhovCoeff g j = 0 := fun j ↦ congrFun hg j
      refine ⟨⟨g, by simp⟩, ?_, rfl⟩
      rw [shakhovModeOp_zero_apply, shift_collisionShiftCLM_decomp hτ r lam g, hcR, zero_smul,
        add_zero]
      simp [projP5_apply, projP8_apply, hcj]
  rw [hker_eq, (coeffLM.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_pi,
    Fintype.card_fin]

end Papers.arxiv_2305_06612

end
