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

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2305_06612.Basic
public import Papers.arxiv_2305_06612.Operators
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import PaperLib.Analysis.UnboundedOperator.Fredholm
import Papers.arxiv_2305_06612.ModeResolventDecay
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Global Phase-Space Linearized Shakhov Operator and Spectral Decomposition

Constructs `phaseFourierEquiv`, defines `shakhovOp` on `PhaseHilbert`, establishes its PDE action,
global dissipativity and growth bounds, and exact point, full, and essential spectra under standard
Lean axioms (`arXiv:2305.06612v1`, Subsection 4.1 lines 369--437). Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2305_06612

open ComplexConjugate Filter InnerProductSpace MeasureTheory Real Set WithLp
open scoped ENNReal InnerProductSpace LinearPMap Nat NNReal Topology

/-! ### 1. Spatial Torus Fourier Basis and Unitary Phase-Space Equivalence -/

/-- Orthonormal Fourier basis $\{e^{\mathrm{i}\mathbf{k}\cdot\mathbf{x}}\}$ of
$L^2(\mathbb{T}^3, \mathrm{torusMeasure}; \mathbb{C})$. -/
def torusBasis : HilbertBasis WaveVec ℂ (Lp ℂ 2 torusMeasure) :=
  (TauCeti.piHilbertBasis fun _ : Fin 3 ↦
    @fourierBasis (2 * Real.pi) instFactTwoPiPos).mapₗᵢ
      (TauCeti.castLpₗᵢ (𝕜 := ℂ) torusMeasure_def.symm)
/-- Defining formula for `torusBasis`. -/
theorem torusBasis_def : torusBasis = (TauCeti.piHilbertBasis fun _ : Fin 3 ↦
    @fourierBasis (2 * Real.pi) instFactTwoPiPos).mapₗᵢ
      (TauCeti.castLpₗᵢ (𝕜 := ℂ) torusMeasure_def.symm) := by unfold torusBasis; rfl

/-- Pointwise spatial Fourier mode $e^{\mathrm{i}\mathbf{k}\cdot\mathbf{x}}$ on $\mathbb{T}^3$. -/
def torusMode (k : WaveVec) (x : TorusSpace) : ℂ :=
  ∏ i : Fin 3, @fourier (2 * Real.pi) (k i) (x i)
/-- Defining formula for `torusMode`. -/
theorem torusMode_def (k : WaveVec) : torusMode k = fun x : TorusSpace ↦
    ∏ i : Fin 3, @fourier (2 * Real.pi) (k i) (x i) := by unfold torusMode; rfl
/-- Pointwise evaluation of `torusMode`. -/
@[simp]
theorem torusMode_apply (k : WaveVec) (x : TorusSpace) :
    torusMode k x = ∏ i : Fin 3, @fourier (2 * Real.pi) (k i) (x i) := by unfold torusMode; rfl

/-- Almost-everywhere representative of `torusBasis k` on `TorusSpace`. -/
theorem coeFn_torusBasis (k : WaveVec) : ⇑(torusBasis k) =ᵐ[torusMeasure] torusMode k := by
  let bπ := TauCeti.piHilbertBasis fun _ : Fin 3 ↦ @fourierBasis (2 * Real.pi) instFactTwoPiPos
  have hpi : ⇑(bπ k) =ᵐ[torusMeasure] fun x : TorusSpace ↦
      ∏ i : Fin 3, (@fourierBasis (2 * Real.pi) instFactTwoPiPos (k i)) (x i) :=
    torusMeasure_def.symm ▸ TauCeti.coeFn_piHilbertBasis _ k
  have hcoord : ∀ᵐ x ∂torusMeasure, ∀ i : Fin 3, (@fourierBasis (2 * Real.pi)
      instFactTwoPiPos (k i)) (x i) = @fourier (2 * Real.pi) (k i) (x i) :=
    ae_all_iff.mpr fun i ↦ by
      have hi : ∀ᵐ x ∂torusMeasure, (@fourierLp (2 * Real.pi) instFactTwoPiPos 2 _ (k i)) (x i) =
          @fourier (2 * Real.pi) (k i) (x i) :=
        torusMeasure_def.symm ▸ (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 ↦
          @AddCircle.haarAddCircle (2 * Real.pi) instFactTwoPiPos) i).tendsto_ae.eventually
            (@coeFn_fourierLp (2 * Real.pi) _ 2 _ _)
      filter_upwards [hi] with x hx; simpa only [coe_fourierBasis] using hx
  filter_upwards [hpi, hcoord] with x h1 h2
  rw [torusBasis_def, HilbertBasis.mapₗᵢ_apply,
    TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) torusMeasure_def.symm (bπ k) x, h1, torusMode_apply]
  exact Finset.prod_congr rfl fun i _ ↦ h2 i

/-- Elementary tensor product $F \otimes G$ in `PhaseHilbert := Lp ℂ 2 phaseMeasure`. -/
def phaseProdMul (F : Lp ℂ 2 torusMeasure) (G : VelHilbert) : PhaseHilbert :=
  TauCeti.castLpₗᵢ (𝕜 := ℂ) phaseMeasure_def.symm (MeasureTheory.Lp.prodMul F G)
/-- Defining formula for `phaseProdMul`. -/
theorem phaseProdMul_def (F : Lp ℂ 2 torusMeasure) (G : VelHilbert) : phaseProdMul F G =
    TauCeti.castLpₗᵢ (𝕜 := ℂ) phaseMeasure_def.symm (MeasureTheory.Lp.prodMul F G) := by
  unfold phaseProdMul; rfl
/-- Almost-everywhere representative of `phaseProdMul F G` on `TorusSpace × VelSpace`. -/
theorem coeFn_phaseProdMul (F : Lp ℂ 2 torusMeasure) (G : VelHilbert) :
    ⇑(phaseProdMul F G) =ᵐ[phaseMeasure] fun p : TorusSpace × VelSpace ↦ F p.1 * G p.2 := by
  have hp : ∀ᵐ p ∂phaseMeasure, ⇑(MeasureTheory.Lp.prodMul F G) p = F p.1 * G p.2 :=
    phaseMeasure_def.symm ▸ MeasureTheory.Lp.coeFn_prodMul F G
  filter_upwards [hp] with p hp'
  rw [phaseProdMul_def, TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) phaseMeasure_def.symm, hp']
/-- Inner product of two elementary tensor products factors across space and velocity. -/
@[simp]
theorem inner_phaseProdMul (F₁ F₂ : Lp ℂ 2 torusMeasure) (G₁ G₂ : VelHilbert) :
    ⟪phaseProdMul F₁ G₁, phaseProdMul F₂ G₂⟫_ℂ = ⟪F₁, F₂⟫_ℂ * ⟪G₁, G₂⟫_ℂ := by
  simp only [phaseProdMul_def, LinearIsometryEquiv.inner_map_map, MeasureTheory.Lp.inner_prodMul]
/-- Multiplicativity of the $L^2$ norm on elementary tensor products. -/
@[simp]
theorem norm_phaseProdMul (F : Lp ℂ 2 torusMeasure) (G : VelHilbert) :
    ‖phaseProdMul F G‖ = ‖F‖ * ‖G‖ := by
  simp only [phaseProdMul_def, LinearIsometryEquiv.norm_map, MeasureTheory.Lp.norm_prodMul]

/-- Isometric inclusion of the $\mathbf{k}$-th Fourier mode `VelHilbert` into `PhaseHilbert`. -/
def modeInclusion (k : WaveVec) : VelHilbert →ₗᵢ[ℂ] PhaseHilbert where
  toFun g := phaseProdMul (torusBasis k) g
  map_add' _ _ := by simp only [phaseProdMul_def, MeasureTheory.Lp.prodMul_add_right, map_add]
  map_smul' _ _ := by
    simp only [phaseProdMul_def, MeasureTheory.Lp.prodMul_smul_right, map_smul, RingHom.id_apply]
  norm_map' _ := by dsimp; rw [norm_phaseProdMul, torusBasis.orthonormal.1 k, one_mul]
/-- Evaluation of `modeInclusion`. -/
@[simp]
theorem modeInclusion_apply (k : WaveVec) (g : VelHilbert) :
    modeInclusion k g = phaseProdMul (torusBasis k) g := by unfold modeInclusion; rfl

/-- `PhaseHilbert` decomposes as the orthogonal Hilbert sum of `VelHilbert` over `WaveVec`. -/
theorem phaseFourierHilbertSum : IsHilbertSum ℂ (fun _ : WaveVec ↦ VelHilbert) modeInclusion := by
  refine IsHilbertSum.mk (fun _ _ hk _ _ ↦ by
    simp only [modeInclusion_apply, inner_phaseProdMul, torusBasis.orthonormal.2 hk, zero_mul]) ?_
  rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  refine eq_bot_iff.mpr fun h hh ↦ (Submodule.mem_bot ℂ).mpr ?_
  obtain ⟨ι, ⟨bV⟩⟩ := exists_hilbertBasis ℂ VelHilbert
  let e := TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2) phaseMeasure_def.symm
  have hbot : e.symm h ∈ (Submodule.span ℂ (Set.range fun ij : WaveVec × ι ↦
      MeasureTheory.Lp.prodMul (torusBasis ij.1) (bV ij.2)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hm =>
      rcases hm with ⟨⟨k, j⟩, rfl⟩
      have h0 : ⟪modeInclusion k (bV j), h⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ h).mp hh _ (Submodule.mem_iSup_of_mem k ⟨bV j, rfl⟩)
      rw [modeInclusion_apply, phaseProdMul_def] at h0
      dsimp only; rwa [← e.inner_map_map _ (e.symm h), e.apply_symm_apply]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul _ _ _ ih => rw [inner_smul_left, ih, mul_zero]
  exact e.symm.injective (((Submodule.mem_bot ℂ).mp
    (HilbertBasis.orthogonal_span_range_prodMul_eq_bot torusBasis bV ▸ hbot)).trans
      (map_zero e.symm).symm)

/-- Unitary spatial Fourier transform `PhaseHilbert ≃ₗᵢ[ℂ] lp (fun _ : WaveVec ↦ VelHilbert) 2`. -/
def phaseFourierEquiv : PhaseHilbert ≃ₗᵢ[ℂ] lp (fun _ : WaveVec ↦ VelHilbert) 2 :=
  phaseFourierHilbertSum.linearIsometryEquiv
/-- Defining formula for `phaseFourierEquiv`. -/
theorem phaseFourierEquiv_def : phaseFourierEquiv =
    phaseFourierHilbertSum.linearIsometryEquiv := by unfold phaseFourierEquiv; rfl
/-- Inverse Fourier transform of a single mode vector `lp.single 2 k g`. -/
@[simp]
theorem phaseFourierEquiv_symm_single (k : WaveVec) (g : VelHilbert) :
    phaseFourierEquiv.symm (lp.single (E := fun _ ↦ VelHilbert) 2 k g) =
      phaseProdMul (torusBasis k) g := by
  rw [phaseFourierEquiv_def, IsHilbertSum.linearIsometryEquiv_symm_apply_single,
    modeInclusion_apply]
/-- Forward Fourier transform of an elementary Fourier-mode tensor `torusBasis k ⊗ g`. -/
@[simp]
theorem phaseFourierEquiv_phaseProdMul_torusBasis (k : WaveVec) (g : VelHilbert) :
    phaseFourierEquiv (phaseProdMul (torusBasis k) g) =
      lp.single (E := fun _ ↦ VelHilbert) 2 k g := by
  rw [← phaseFourierEquiv_symm_single, phaseFourierEquiv.apply_symm_apply]
/-- Inner product with the $\mathbf{k}$-th Fourier mode coefficient of $f$. -/
theorem inner_coord_phaseFourierEquiv (f : PhaseHilbert) (k : WaveVec) (g : VelHilbert) :
    ⟪g, phaseFourierEquiv f k⟫_ℂ = ⟪phaseProdMul (torusBasis k) g, f⟫_ℂ := by
  rw [← lp.inner_single_left (𝕜 := ℂ) k g (phaseFourierEquiv f),
    ← phaseFourierEquiv.symm.inner_map_map, phaseFourierEquiv.symm_apply_apply,
    phaseFourierEquiv_symm_single]

/-! ### 2. Direct-Sum Operator, Global Shakhov Operator, and PDE Connection -/

private def modeDirectSumDomain (τ r : ℝ) :
    Submodule ℂ (lp (fun _ : WaveVec ↦ VelHilbert) 2) where
  carrier := {u | ∃ hu : ∀ k, u k ∈ (shakhovModeOp τ r k).domain,
    Memℓp (fun k ↦ shakhovModeOp τ r k ⟨u k, hu k⟩) 2}
  zero_mem' := ⟨fun _ ↦ Submodule.zero_mem _, by
    convert (zero_mem_ℓp' (E := fun _ : WaveVec ↦ VelHilbert) (p := 2)) using 1
    funext k; exact (shakhovModeOp τ r k).map_zero⟩
  add_mem' {u v} hu hv := ⟨fun k ↦ Submodule.add_mem _ (hu.choose k) (hv.choose k), by
    convert hu.choose_spec.add hv.choose_spec using 1
    funext k; exact (shakhovModeOp τ r k).map_add ⟨u k, hu.choose k⟩ ⟨v k, hv.choose k⟩⟩
  smul_mem' c {u} hu := ⟨fun k ↦ Submodule.smul_mem _ c (hu.choose k), by
    convert hu.choose_spec.const_smul c using 1
    funext k; exact (shakhovModeOp τ r k).map_smul c ⟨u k, hu.choose k⟩⟩

/-- Direct-sum Fourier operator $\bigoplus_{\mathbf{k}\in\mathbb{Z}^3}
\hat{\mathcal{L}}_{\mathbf{k}}$ on $\ell^2(\mathbb{Z}^3; \mathcal{H}_{\mathbf{v}})$. -/
def modeDirectSumOp (τ r : ℝ) :
    lp (fun _ : WaveVec ↦ VelHilbert) 2 →ₗ.[ℂ] lp (fun _ : WaveVec ↦ VelHilbert) 2 where
  domain := modeDirectSumDomain τ r
  toFun :=
    { toFun := fun u ↦ ⟨fun k ↦ shakhovModeOp τ r k ⟨u.1 k, u.2.choose k⟩, u.2.choose_spec⟩
      map_add' := fun u v ↦ Subtype.ext (funext fun k ↦
        (shakhovModeOp τ r k).map_add ⟨u.1 k, u.2.choose k⟩ ⟨v.1 k, v.2.choose k⟩)
      map_smul' := fun c u ↦ Subtype.ext (funext fun k ↦
        (shakhovModeOp τ r k).map_smul c ⟨u.1 k, u.2.choose k⟩) }
/-- Membership characterization for `(modeDirectSumOp τ r).domain`. -/
@[simp]
theorem mem_modeDirectSumOp_domain_iff (τ r : ℝ) (u : lp (fun _ : WaveVec ↦ VelHilbert) 2) :
    u ∈ (modeDirectSumOp τ r).domain ↔ ∃ hu : ∀ k, u k ∈ (shakhovModeOp τ r k).domain,
      Memℓp (fun k ↦ shakhovModeOp τ r k ⟨u k, hu k⟩) 2 := Iff.rfl
/-- Every coordinate of a vector in `(modeDirectSumOp τ r).domain` lies in its mode domain. -/
theorem forall_mem_domain_of_mem_modeDirectSumOp_domain {τ r : ℝ}
    {u : lp (fun _ : WaveVec ↦ VelHilbert) 2} (hu : u ∈ (modeDirectSumOp τ r).domain)
    (k : WaveVec) : u k ∈ (shakhovModeOp τ r k).domain :=
  ((mem_modeDirectSumOp_domain_iff τ r u).mp hu).choose k
/-- Coordinatewise evaluation of `modeDirectSumOp τ r`. -/
@[simp]
theorem modeDirectSumOp_apply_coord (τ r : ℝ) (u : (modeDirectSumOp τ r).domain) (k : WaveVec)
    (hk : u.1 k ∈ (shakhovModeOp τ r k).domain) :
    (modeDirectSumOp τ r u) k = shakhovModeOp τ r k ⟨u.1 k, hk⟩ := by unfold modeDirectSumOp; rfl

private lemma shakhovModeOp_single_coord (τ r : ℝ) (k j : WaveVec)
    (g : (shakhovModeOp τ r k).domain)
    (hj : (lp.single (E := fun _ ↦ VelHilbert) 2 k g.1) j ∈ (shakhovModeOp τ r j).domain) :
    shakhovModeOp τ r j ⟨(lp.single (E := fun _ ↦ VelHilbert) 2 k g.1) j, hj⟩ =
      (lp.single (E := fun _ ↦ VelHilbert) 2 k (shakhovModeOp τ r k g)) j := by
  by_cases hjk : j = k
  · subst hjk; rw [show (⟨_, hj⟩ : (shakhovModeOp τ r j).domain) = g from Subtype.ext (by simp),
      lp.coeFn_single, Pi.single_eq_same]
  · rw [show (⟨_, hj⟩ : (shakhovModeOp τ r j).domain) = 0 from
        Subtype.ext (by simp [Pi.single_eq_of_ne hjk]),
      (shakhovModeOp τ r j).map_zero, lp.coeFn_single, Pi.single_eq_of_ne hjk]

/-- Single-mode vectors `lp.single 2 k g` with $g \in \mathcal{D}(\hat{\mathcal{L}}_{\mathbf{k}})$
belong to `(modeDirectSumOp τ r).domain`. -/
theorem single_mem_modeDirectSumOp_domain (τ r : ℝ) (k : WaveVec) {g : VelHilbert}
    (hg : g ∈ (shakhovModeOp τ r k).domain) :
    lp.single (E := fun _ ↦ VelHilbert) 2 k g ∈ (modeDirectSumOp τ r).domain := by
  have hdom : ∀ j, (lp.single (E := fun _ ↦ VelHilbert) 2 k g) j ∈ (shakhovModeOp τ r j).domain :=
    fun j ↦ by
      rw [lp.coeFn_single]; by_cases hjk : j = k
      · subst hjk; simpa using hg
      · rw [Pi.single_eq_of_ne hjk]; exact Submodule.zero_mem _
  refine ⟨hdom, ?_⟩
  convert lp.memℓp (lp.single (E := fun _ ↦ VelHilbert) 2 k (shakhovModeOp τ r k ⟨g, hg⟩)) using 1
  exact funext fun j ↦ shakhovModeOp_single_coord τ r k j ⟨g, hg⟩ (hdom j)
/-- Action of `modeDirectSumOp τ r` on single-mode vectors `lp.single 2 k g`. -/
@[simp]
theorem modeDirectSumOp_single (τ r : ℝ) (k : WaveVec) (g : (shakhovModeOp τ r k).domain) :
    modeDirectSumOp τ r ⟨lp.single (E := fun _ ↦ VelHilbert) 2 k g.1,
      single_mem_modeDirectSumOp_domain τ r k g.2⟩ =
      lp.single (E := fun _ ↦ VelHilbert) 2 k (shakhovModeOp τ r k g) := by
  ext1; funext j
  exact (modeDirectSumOp_apply_coord τ r _ j (forall_mem_domain_of_mem_modeDirectSumOp_domain
    (single_mem_modeDirectSumOp_domain τ r k g.2) j)).trans (shakhovModeOp_single_coord τ r k j g _)

/-- `modeDirectSumOp τ r` is closed on $\ell^2(\mathbb{Z}^3; \mathcal{H}_{\mathbf{v}})$. -/
theorem modeDirectSumOp_isClosed (τ r : ℝ) : (modeDirectSumOp τ r).IsClosed := by
  rw [LinearPMap.IsClosed, ← isSeqClosed_iff_isClosed]; intro seq p hmem hlim
  have hmode : ∀ k, (p.1 k, p.2 k) ∈ ((shakhovModeOp τ r k).graph : Set _) := fun k ↦ by
    let ev := (lp.evalCLM ℂ (fun _ ↦ VelHilbert) 2 k).continuous.tendsto
    refine (shakhovModeOp_isClosed τ r k).isSeqClosed (fun n ↦ ?_)
      ((ev _ |>.comp (continuous_fst.continuousAt.tendsto.comp hlim)).prodMk_nhds
        (ev _ |>.comp (continuous_snd.continuousAt.tendsto.comp hlim)))
    obtain ⟨un, hun_eq, hvn⟩ := (LinearPMap.mem_graph_iff _).mp (hmem n)
    refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨un.1 k,
      forall_mem_domain_of_mem_modeDirectSumOp_domain un.2 k⟩,
      congrArg (fun u : lp (fun _ : WaveVec ↦ VelHilbert) 2 ↦ u k) hun_eq, ?_⟩
    change _ = (seq n).2 k; rw [← hvn, modeDirectSumOp_apply_coord]
  choose udom hdom_eq hmode_eq using fun k ↦ (LinearPMap.mem_graph_iff _).mp (hmode k)
  dsimp only at hdom_eq hmode_eq
  have hdom : ∀ k, p.1 k ∈ (shakhovModeOp τ r k).domain := fun k ↦ hdom_eq k ▸ (udom k).2
  have hval : ∀ k, shakhovModeOp τ r k ⟨p.1 k, hdom k⟩ = p.2 k := fun k ↦
    (congrArg (shakhovModeOp τ r k) (Subtype.ext (hdom_eq k).symm)).trans (hmode_eq k)
  exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨p.1, ⟨hdom, by simpa only [hval] using lp.memℓp p.2⟩⟩,
    rfl, Subtype.ext (funext fun k ↦ (modeDirectSumOp_apply_coord τ r _ k (hdom k)).trans (hval k))⟩
/-- `modeDirectSumOp τ r` is densely defined on $\ell^2(\mathbb{Z}^3; \mathcal{H}_{\mathbf{v}})$.
-/
theorem modeDirectSumOp_denseDomain (τ r : ℝ) :
    Dense ((modeDirectSumOp τ r).domain : Set (lp (fun _ : WaveVec ↦ VelHilbert) 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.orthogonal_closure, eq_bot_iff]
  refine fun w hw ↦ (Submodule.mem_bot ℂ).mpr (Subtype.ext (funext fun k ↦ ?_))
  have hk : w k ∈ ((shakhovModeOp τ r k).domain)ᗮ := (Submodule.mem_orthogonal _ _).mpr fun _ hf ↦
    by simpa [lp.inner_single_left] using
      (Submodule.mem_orthogonal _ w).mp hw _ (single_mem_modeDirectSumOp_domain τ r k hf)
  rw [lp.coeFn_zero, Pi.zero_apply]; exact (Submodule.mem_bot ℂ).mp (((Submodule.orthogonal_closure
    _).symm.trans (Submodule.orthogonal_eq_bot_iff.mpr
      (Submodule.dense_iff_topologicalClosure_eq_top.mp (shakhovModeOp_denseDomain τ r k)))) ▸ hk)

/-- Global linearized Shakhov operator $\mathcal{L} = -\mathbf{v}\cdot\nabla_{\mathbf{x}} -
\frac{1}{\tau}(I - \mathbb{B}_{8,r})$ on `PhaseHilbert`. -/
def shakhovOp (τ r : ℝ) : PhaseHilbert →ₗ.[ℂ] PhaseHilbert :=
  LinearPMap.unitaryConj phaseFourierEquiv.symm (modeDirectSumOp τ r)
/-- Defining formula for `shakhovOp`. -/
theorem shakhovOp_def (τ r : ℝ) :
    shakhovOp τ r = LinearPMap.unitaryConj phaseFourierEquiv.symm (modeDirectSumOp τ r) := by
  unfold shakhovOp; rfl
/-- Domain characterization for `shakhovOp τ r`. -/
@[simp]
theorem mem_shakhovOp_domain_iff (τ r : ℝ) (f : PhaseHilbert) :
    f ∈ (shakhovOp τ r).domain ↔ phaseFourierEquiv f ∈ (modeDirectSumOp τ r).domain := by
  rw [shakhovOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm]
/-- Evaluation of `shakhovOp τ r` via Fourier conjugation. -/
theorem shakhovOp_apply (τ r : ℝ) (f : (shakhovOp τ r).domain) :
    shakhovOp τ r f = phaseFourierEquiv.symm (modeDirectSumOp τ r
      ⟨phaseFourierEquiv f.1, (mem_shakhovOp_domain_iff τ r f.1).mp f.2⟩) := by
  refine (LinearPMap.unitaryConj_apply phaseFourierEquiv.symm (modeDirectSumOp τ r) f).trans ?_
  congr 2
/-- Fourier intertwining identity for `shakhovOp τ r`. -/
theorem phaseFourierEquiv_shakhovOp (τ r : ℝ) (f : (shakhovOp τ r).domain) :
    phaseFourierEquiv (shakhovOp τ r f) = modeDirectSumOp τ r
      ⟨phaseFourierEquiv f.1, (mem_shakhovOp_domain_iff τ r f.1).mp f.2⟩ := by
  rw [shakhovOp_apply, phaseFourierEquiv.apply_symm_apply]

/-- `shakhovOp τ r` is closed on `PhaseHilbert`. -/
theorem shakhovOp_isClosed (τ r : ℝ) : (shakhovOp τ r).IsClosed := by
  have hgraph : ((shakhovOp τ r).graph : Set (PhaseHilbert × PhaseHilbert)) =
      (fun p : PhaseHilbert × PhaseHilbert ↦ (phaseFourierEquiv p.1, phaseFourierEquiv p.2)) ⁻¹'
        ((modeDirectSumOp τ r).graph : Set _) := by
    ext ⟨x, y⟩; simp only [SetLike.mem_coe, Set.mem_preimage, LinearPMap.mem_graph_iff]
    refine ⟨by rintro ⟨f, rfl, rfl⟩; exact ⟨⟨_, (mem_shakhovOp_domain_iff τ r f.1).mp f.2⟩, rfl,
      (phaseFourierEquiv_shakhovOp τ r f).symm⟩, by
      rintro ⟨u, hx, hy⟩; obtain rfl := phaseFourierEquiv.eq_symm_apply.mpr hx.symm
      refine ⟨⟨_, (mem_shakhovOp_domain_iff τ r _).mpr (by simp)⟩, rfl,
        phaseFourierEquiv.injective ?_⟩
      rw [phaseFourierEquiv_shakhovOp, ← hy]; congr 1; exact Subtype.ext (by simp)⟩
  rw [LinearPMap.IsClosed, hgraph]
  exact (modeDirectSumOp_isClosed τ r).preimage
    ((phaseFourierEquiv.continuous.comp continuous_fst).prodMk
      (phaseFourierEquiv.continuous.comp continuous_snd))
/-- `shakhovOp τ r` is densely defined on `PhaseHilbert`. -/
theorem shakhovOp_denseDomain (τ r : ℝ) : Dense ((shakhovOp τ r).domain : Set PhaseHilbert) :=
  shakhovOp_def τ r ▸ LinearPMap.dense_unitaryConj_domain _ _ (modeDirectSumOp_denseDomain τ r)
/-- Elementary Fourier-mode tensors `torusBasis k ⊗ g` lie in `(shakhovOp τ r).domain`. -/
theorem phaseProdMul_torusBasis_mem_shakhovOp_domain (τ r : ℝ) (k : WaveVec) {g : VelHilbert}
    (hg : g ∈ (shakhovModeOp τ r k).domain) :
    phaseProdMul (torusBasis k) g ∈ (shakhovOp τ r).domain := by
  rw [mem_shakhovOp_domain_iff, phaseFourierEquiv_phaseProdMul_torusBasis]
  exact single_mem_modeDirectSumOp_domain τ r k hg
/-- `shakhovOp τ r` acts modewise on elementary Fourier-mode tensors `torusBasis k ⊗ g`. -/
theorem shakhovOp_phaseProdMul_torusBasis (τ r : ℝ) (k : WaveVec)
    (g : (shakhovModeOp τ r k).domain) :
    shakhovOp τ r ⟨phaseProdMul (torusBasis k) g.1,
      phaseProdMul_torusBasis_mem_shakhovOp_domain τ r k g.2⟩ =
      phaseProdMul (torusBasis k) (shakhovModeOp τ r k g) := by
  rw [shakhovOp_apply, show (⟨phaseFourierEquiv _, (mem_shakhovOp_domain_iff τ r _).mp
      (phaseProdMul_torusBasis_mem_shakhovOp_domain τ r k g.2)⟩ : (modeDirectSumOp τ r).domain) =
      ⟨_, single_mem_modeDirectSumOp_domain τ r k g.2⟩ from
    Subtype.ext (phaseFourierEquiv_phaseProdMul_torusBasis k g.1),
    modeDirectSumOp_single, phaseFourierEquiv_symm_single]

/-- Coordinate derivative of $e^{\mathrm{i} \mathbf{k} \cdot \mathbf{x}}$ at $0$. -/
theorem hasDerivAt_torusMode_coord (k : WaveVec) (x : TorusSpace) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ torusMode k (Function.update x j (x j + (s : TorusCoord))))
      (Complex.I * (k j : ℂ) * torusMode k x) 0 := by
  have hfun : (fun s : ℝ ↦ torusMode k (Function.update x j (x j + (s : TorusCoord)))) =
      fun s : ℝ ↦ torusMode k x * @fourier (2 * Real.pi) (k j) (s : TorusCoord) := funext fun s ↦ by
    rw [torusMode_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1],
      show @fourier (2 * Real.pi) (k j) (x j + (s : TorusCoord)) =
        @fourier (2 * Real.pi) (k j) (x j) * @fourier (2 * Real.pi) (k j) (s : TorusCoord) by
        simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul],
      torusMode_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; ring
  refine hfun ▸ ((hasDerivAt_fourier (2 * Real.pi) (k j) 0).const_mul (torusMode k x)).congr_deriv
    (by rw [fourier_coe_apply]; simp; field_simp [Real.pi_ne_zero])

/-- Almost-everywhere PDE action of `shakhovOp τ r` on elementary Fourier-mode tensors:
$-\mathbf{v} \cdot \nabla_{\mathbf{x}} f - \frac{1}{\tau}(I - \mathbb{B}_{8,r}) f$. -/
theorem shakhovOp_phaseProdMul_pde_ae (τ r : ℝ) (k : WaveVec)
    (g : (shakhovModeOp τ r k).domain) :
    ⇑(shakhovOp τ r ⟨phaseProdMul (torusBasis k) g.1,
        phaseProdMul_torusBasis_mem_shakhovOp_domain τ r k g.2⟩) =ᵐ[phaseMeasure]
      fun p : TorusSpace × VelSpace ↦ (-∑ j : Fin 3, (p.2 j : ℂ) * deriv (fun s : ℝ ↦
        torusMode k (Function.update p.1 j (p.1 j + (s : TorusCoord))) * g.1 p.2) 0) -
          ((1 / τ : ℝ) : ℂ) * (torusMode k p.1 * g.1 p.2) +
          ((1 / τ : ℝ) : ℂ) * (torusMode k p.1 * (shakhovB r g.1) p.2) := by
  rw [shakhovOp_phaseProdMul_torusBasis]
  let g' : (streamOp k).domain := ⟨g.1, le_of_eq (shakhovModeOp_domain τ r k) g.2⟩
  have hmode_vel : ∀ᵐ v : VelSpace ∂velMeasure, (shakhovModeOp τ r k g) v =
      ((-(1 / τ : ℝ) : ℂ) * g.1 v + ((1 / τ : ℝ) : ℂ) * (shakhovB r g.1) v) -
        Complex.I * (streamSymbol k v * g.1 v) := by
    rw [show ⇑(shakhovModeOp τ r k g) = ⇑(collisionShiftCLM τ r g.1 - Complex.I • streamOp k g') by
      rw [shakhovModeOp_apply]]
    filter_upwards [Lp.coeFn_sub (collisionShiftCLM τ r g.1) (Complex.I • streamOp k g'),
      Lp.coeFn_smul Complex.I (streamOp k g'), streamOp_apply_ae k g',
      Lp.coeFn_add ((-(1 / τ : ℝ) : ℂ) • g.1) (((1 / τ : ℝ) : ℂ) • shakhovB r g.1),
      Lp.coeFn_smul (-(1 / τ : ℝ) : ℂ) g.1, Lp.coeFn_smul ((1 / τ : ℝ) : ℂ) (shakhovB r g.1)]
      with v hsub hsmI hst hadd hsm1 hsm2
    rw [hsub, Pi.sub_apply, collisionShiftCLM_apply, hadd, Pi.add_apply, hsm1, Pi.smul_apply,
      smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul, hsmI, Pi.smul_apply, smul_eq_mul, hst]
  filter_upwards [coeFn_phaseProdMul (torusBasis k) (shakhovModeOp τ r k g),
    phaseMeasure_def.symm ▸ TauCeti.ae_of_ae_fst (coeFn_torusBasis k),
    phaseMeasure_def.symm ▸ TauCeti.ae_of_ae_snd hmode_vel] with p hp htb hsm
  rw [hp, htb, hsm]
  simp_rw [fun j ↦ ((hasDerivAt_torusMode_coord k p.1 j).mul_const (g.1 p.2)).deriv.trans
    (by ring : _ = Complex.I * (k j : ℂ) * torusMode k p.1 * g.1 p.2), streamSymbol_apply]
  rw [show (∑ j : Fin 3, (p.2 j : ℂ) * (Complex.I * (k j : ℂ) * torusMode k p.1 * g.1 p.2)) =
      torusMode k p.1 * (Complex.I * ((∑ j : Fin 3, (k j : ℂ) * (p.2 j : ℂ)) * g.1 p.2)) by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  push_cast; ring

/-! ### 3. Global Dissipativity and Two-Regime Decay Bounds -/

private lemma coord_mem_shakhovModeOp_domain {τ r : ℝ} (f : (shakhovOp τ r).domain) (k : WaveVec) :
    phaseFourierEquiv f.1 k ∈ (shakhovModeOp τ r k).domain :=
  forall_mem_domain_of_mem_modeDirectSumOp_domain ((mem_shakhovOp_domain_iff τ r f.1).mp f.2) k

private lemma hasSum_re_inner_shakhovOp (τ r : ℝ) (f : (shakhovOp τ r).domain) :
    HasSum (fun k : WaveVec ↦ (⟪phaseFourierEquiv f.1 k,
        shakhovModeOp τ r k ⟨phaseFourierEquiv f.1 k, coord_mem_shakhovModeOp_domain f k⟩⟫_ℂ).re)
      (⟪f.1, shakhovOp τ r f⟫_ℂ).re := by
  have hsum := Complex.reCLM.hasSum (lp.hasSum_inner (phaseFourierEquiv f.1)
    (modeDirectSumOp τ r ⟨phaseFourierEquiv f.1, (mem_shakhovOp_domain_iff τ r f.1).mp f.2⟩))
  rw [show ⟪phaseFourierEquiv f.1, modeDirectSumOp τ r _⟫_ℂ = ⟪f.1, shakhovOp τ r f⟫_ℂ by
    rw [← phaseFourierEquiv.inner_map_map, phaseFourierEquiv_shakhovOp]] at hsum
  exact hsum.congr_fun fun k ↦ by dsimp only [Complex.reCLM_apply]; rw [modeDirectSumOp_apply_coord]
private lemma hasSum_norm_sq_phaseFourierEquiv (f : PhaseHilbert) :
    HasSum (fun k : WaveVec ↦ ‖phaseFourierEquiv f k‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, phaseFourierEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (phaseFourierEquiv f)

/-- Global dissipativity of `shakhovOp τ r` for $0 < \tau$ and $0 \le r \le 1$. -/
theorem re_inner_shakhovOp_nonpos {τ r : ℝ} (hτ : 0 < τ) (hr : r ∈ Set.Icc 0 1)
    (f : (shakhovOp τ r).domain) : (⟪(f : PhaseHilbert), shakhovOp τ r f⟫_ℂ).re ≤ 0 :=
  hasSum_le (fun k ↦ re_inner_shakhovModeOp_nonpos hτ hr k ⟨_, coord_mem_shakhovModeOp_domain f k⟩)
    (hasSum_re_inner_shakhovOp τ r f) hasSum_zero
/-- Global upper numerical-range bound valid for all $r \in \mathbb{R}$ and $0 < \tau$. -/
theorem re_inner_shakhovOp_le_max {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (f : (shakhovOp τ r).domain) :
    (⟪(f : PhaseHilbert), shakhovOp τ r f⟫_ℂ).re ≤ max 0 ((r - 1) / τ) * ‖(f : PhaseHilbert)‖ ^ 2 :=
  hasSum_le (fun k ↦ re_inner_shakhovModeOp_le_max hτ r k ⟨_, coord_mem_shakhovModeOp_domain f k⟩)
    (hasSum_re_inner_shakhovOp τ r f)
    ((hasSum_norm_sq_phaseFourierEquiv f.1).mul_left (max 0 ((r - 1) / τ)))
/-- Global lower decay bound for $0 < \tau$ and $0 \le r$. -/
theorem re_inner_shakhovOp_ge_neg_inv_tau {τ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r)
    (f : (shakhovOp τ r).domain) :
    -(1 / τ) * ‖(f : PhaseHilbert)‖ ^ 2 ≤ (⟪(f : PhaseHilbert), shakhovOp τ r f⟫_ℂ).re :=
  hasSum_le (fun k ↦ re_inner_shakhovModeOp_ge_neg_inv_tau hτ hr k
      ⟨_, coord_mem_shakhovModeOp_domain f k⟩)
    ((hasSum_norm_sq_phaseFourierEquiv f.1).mul_left (-(1 / τ))) (hasSum_re_inner_shakhovOp τ r f)
/-- Global lower decay bound for $0 < \tau$ and $r < 0$. -/
theorem re_inner_shakhovOp_ge_sub_one_div_tau {τ r : ℝ} (hτ : 0 < τ) (hr : r < 0)
    (f : (shakhovOp τ r).domain) :
    ((r - 1) / τ) * ‖(f : PhaseHilbert)‖ ^ 2 ≤ (⟪(f : PhaseHilbert), shakhovOp τ r f⟫_ℂ).re :=
  hasSum_le (fun k ↦ re_inner_shakhovModeOp_ge_sub_one_div_tau hτ hr k
      ⟨_, coord_mem_shakhovModeOp_domain f k⟩)
    ((hasSum_norm_sq_phaseFourierEquiv f.1).mul_left ((r - 1) / τ))
    (hasSum_re_inner_shakhovOp τ r f)

/-! ### 4. Global Resolvent, Spectrum, Point Spectrum, and Essential Spectrum -/

private lemma exists_finset_waveNumber_gt (K : ℝ) :
    ∃ s : Finset WaveVec, ∀ k : WaveVec, k ∉ s → K < waveNumber k := by
  let N : ℕ := Nat.ceil (max K 0)
  refine ⟨Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ), fun k hk ↦ ?_⟩
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hk; obtain ⟨i, hi⟩ := hk
  have hi_gt : (N : ℝ) < |(k i : ℝ)| := by exact_mod_cast (by rw [lt_abs]; omega : (N : ℤ) < |k i|)
  have hsq : |(k i : ℝ)| ^ 2 ≤ waveNumber k ^ 2 := by
    rw [sq_abs, waveNumber_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  exact lt_of_lt_of_le (lt_of_le_of_lt ((le_max_left K 0).trans (Nat.le_ceil _)) hi_gt)
    (le_of_sq_le_sq hsq (waveNumber_nonneg k))

private lemma exists_finset_resolvent_norm_le_shakhovModeOp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    {lam : ℂ} (hre : lam.re ≠ -(1 / τ)) : ∃ s : Finset WaveVec, ∀ k ∉ s,
      lam ∈ (shakhovModeOp τ r k).resolventSet ∧
        ‖(shakhovModeOp τ r k).resolvent lam‖ ≤ 2 / |lam.re + 1 / τ| := by
  set z : ℂ := -(τ : ℂ) * lam - 1
  have hz_re : z.re = -(τ * (lam.re + 1 / τ)) := by simp [z]; field_simp [hτ]; ring
  obtain ⟨K, hK⟩ := exists_resolvent_norm_le_of_large_waveNumber hτ r
    (hz_re ▸ neg_ne_zero.mpr (mul_ne_zero hτ fun h ↦ hre (eq_neg_of_add_eq_zero_left h)))
  obtain ⟨s, hs⟩ := exists_finset_waveNumber_gt K
  refine ⟨s, fun k hks ↦ ?_⟩
  obtain ⟨hk_res, hk_bd⟩ := hK k (hs k hks)
  refine ⟨(mem_resolventSet_shakhovModeOp_iff_auxStreamCollOp hτ r k lam).mpr hk_res, ?_⟩
  rw [resolvent_shakhovModeOp_eq_smul_auxStreamCollOp hτ r k hk_res, norm_smul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hk_bd (abs_nonneg τ)).trans_eq ?_
  rw [hz_re, abs_neg, abs_mul]; field_simp [abs_ne_zero.mpr hτ]

private lemma exists_uniform_resolvent_shakhovModeOp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) :
    ∃ ζ : ℂ, ∀ k : WaveVec,
      ζ ∈ (shakhovModeOp τ r k).resolventSet ∧ ‖(shakhovModeOp τ r k).resolvent ζ‖ ≤ |τ| := by
  set z₀ : ℂ := ((2 * ‖shakhovB r‖ + 2 : ℝ) : ℂ); set ζ : ℂ := -((τ : ℂ)⁻¹ * (z₀ + 1))
  have haff : -(τ : ℂ) * ζ - 1 = z₀ := by
    dsimp only [ζ]; field_simp [Complex.ofReal_ne_zero.mpr hτ]; ring
  have hz₀_pos : 0 < 2 * ‖shakhovB r‖ + 2 := by positivity
  have hz₀_re : z₀.re ≠ 0 := by simpa [z₀] using hz₀_pos.ne'
  refine ⟨ζ, fun k ↦ ?_⟩
  set A := (Complex.I * (τ : ℂ)) • streamOp k
  have hA := mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz₀_re
  have hA_le : ‖A.resolvent z₀‖ ≤ (2 * ‖shakhovB r‖ + 2)⁻¹ :=
    (show |z₀.re| = 2 * ‖shakhovB r‖ + 2 by simp [z₀, abs_of_pos hz₀_pos]) ▸
      norm_resolvent_I_mul_tau_smul_streamOp_le hτ k hz₀_re
  have hBA_le : ‖(-shakhovB r) * A.resolvent z₀‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [norm_neg]; refine (mul_le_mul_of_nonneg_left hA_le (norm_nonneg _)).trans ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ hz₀_pos (by norm_num)]; linarith
  have hBA_lt : ‖(-shakhovB r) * A.resolvent z₀‖ < 1 := hBA_le.trans_lt (by norm_num)
  have hresAt : LinearPMap.IsResolventAt (auxStreamCollOp τ r k) z₀ _ :=
    auxStreamCollOp_def τ r k ▸ ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one
      (-shakhovB r) hA hBA_lt
  have haux := haff ▸ hresAt.mem_resolventSet
  refine ⟨(mem_resolventSet_shakhovModeOp_iff_auxStreamCollOp hτ r k ζ).mpr haux, ?_⟩
  rw [resolvent_shakhovModeOp_eq_smul_auxStreamCollOp hτ r k haux, norm_smul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, haff, LinearPMap.resolvent_eq_of_isResolventAt hresAt]
  have hone : ‖(1 : VelHilbert →L[ℂ] VelHilbert)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hinv : ‖Ring.inverse (1 - (-shakhovB r) * A.resolvent z₀)‖ ≤ 2 :=
    (NormedRing.norm_inverse_one_sub_le hBA_lt).trans <| by
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [hBA_le] : (1 / 2 : ℝ) ≤ 1 - ‖(-shakhovB r) * A.resolvent z₀‖)]
  have hA_half : ‖A.resolvent z₀‖ ≤ 1 / 2 := hA_le.trans <|
    (inv_anti₀ (by norm_num) (by linarith [norm_nonneg (shakhovB r)] : (2 : ℝ) ≤ _)).trans_eq
      (by norm_num)
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hA_half hinv (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)))
      (abs_nonneg τ)).trans_eq (mul_one _)

private lemma isResolventAt_modeDirectSumOp_of_forall {τ r : ℝ} {lam : ℂ}
    (hres : ∀ k : WaveVec, lam ∈ (shakhovModeOp τ r k).resolventSet)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k : WaveVec, ‖(shakhovModeOp τ r k).resolvent lam‖ ≤ M) :
    LinearPMap.IsResolventAt (modeDirectSumOp τ r) lam
      (lp.mapCLM 2 (fun k ↦ (shakhovModeOp τ r k).resolvent lam) hM hbd) := by
  set R := lp.mapCLM 2 (fun k ↦ (shakhovModeOp τ r k).resolvent lam) hM hbd
  have hR : ∀ y k, R y k = (shakhovModeOp τ r k).resolvent lam (y k) := fun y k ↦
    DFunLike.congr_fun
      (lp.evalCLM_comp_mapCLM (fun j ↦ (shakhovModeOp τ r j).resolvent lam) hM hbd k) y
  have hsm : ∀ y k (hk : R y k ∈ (shakhovModeOp τ r k).domain),
      lam • R y k - shakhovModeOp τ r k ⟨R y k, hk⟩ = y k := fun y k hk ↦ by
    have hr := (LinearPMap.isResolventAt_resolvent (hres k)).smul_sub_apply (y k)
    rwa [show (⟨_, (LinearPMap.isResolventAt_resolvent (hres k)).mem_domain (y k)⟩ :
        (shakhovModeOp τ r k).domain) = ⟨R y k, hk⟩ from Subtype.ext (hR y k).symm] at hr
  have hdom : ∀ y, R y ∈ (modeDirectSumOp τ r).domain := fun y ↦ by
    have hcoord : ∀ k, R y k ∈ (shakhovModeOp τ r k).domain := fun k ↦
      hR y k ▸ (LinearPMap.isResolventAt_resolvent (hres k)).mem_domain (y k)
    refine ⟨hcoord, ?_⟩
    convert lp.memℓp (lam • R y - y) using 1; funext k
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, ← hsm y k (hcoord k)]; abel
  refine ⟨hdom, fun y ↦ Subtype.ext (funext fun k ↦ ?_), fun x ↦ Subtype.ext (funext fun k ↦ ?_)⟩
  · rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, modeDirectSumOp_apply_coord]
    exacts [hsm y k _, forall_mem_domain_of_mem_modeDirectSumOp_domain (hdom y) k]
  · rw [hR, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, modeDirectSumOp_apply_coord]
    exacts [(LinearPMap.isResolventAt_resolvent (hres k)).apply_smul_sub ⟨x.1 k, _⟩,
      forall_mem_domain_of_mem_modeDirectSumOp_domain x.2 k]

/-- For $\tau \neq 0$, $\lambda$ lies in `(modeDirectSumOp τ r).resolventSet` iff
$\lambda$ lies in `(shakhovModeOp τ r k).resolventSet` for all $\mathbf{k} \in \mathbb{Z}^3$. -/
theorem mem_resolventSet_modeDirectSumOp_iff {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (lam : ℂ) :
    lam ∈ (modeDirectSumOp τ r).resolventSet ↔
      ∀ k : WaveVec, lam ∈ (shakhovModeOp τ r k).resolventSet := by
  refine ⟨fun hlam k ↦ ?_, fun hk_res ↦ ?_⟩
  · have hRA := LinearPMap.isResolventAt_resolvent hlam
    set Rk := (lp.evalCLM ℂ (fun _ ↦ VelHilbert) 2 k).comp
      (((modeDirectSumOp τ r).resolvent lam).comp
        (lp.singleContinuousLinearMap ℂ (fun _ ↦ VelHilbert) 2 k))
    have hdom : ∀ y, Rk y ∈ (shakhovModeOp τ r k).domain := fun y ↦
      forall_mem_domain_of_mem_modeDirectSumOp_domain (hRA.mem_domain (lp.single 2 k y)) k
    refine LinearPMap.IsResolventAt.mem_resolventSet (R := Rk) ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hsm := congr_fun (congrArg Subtype.val
        (hRA.smul_sub_apply (lp.single (E := fun _ ↦ VelHilbert) 2 k y))) k
      rwa [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single,
        Pi.single_eq_same, modeDirectSumOp_apply_coord τ r _ k (hdom y)] at hsm
    · let sx : (modeDirectSumOp τ r).domain :=
        ⟨lp.single 2 k x.1, single_mem_modeDirectSumOp_domain τ r k x.2⟩
      have hleft := congr_fun (congrArg Subtype.val (hRA.apply_smul_sub sx)) k
      rw [show lam • sx.1 - modeDirectSumOp τ r sx = lp.single (E := fun _ ↦ VelHilbert) 2 k
          (lam • x.1 - shakhovModeOp τ r k x) by
        ext1; funext j; simp only [sx, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
          modeDirectSumOp_single, lp.coeFn_single]; by_cases hjk : j = k <;> simp [hjk]] at hleft
      simpa [Rk, sx, lp.coeFn_single, Pi.single_eq_same] using hleft
  · have hre : lam.re ≠ -(1 / τ) := fun hEq ↦ by
      have hk₀ : (![1, 0, 0] : WaveVec) ≠ 0 := by decide
      exact ((shakhovModeOp τ r ![1, 0, 0]).mem_spectrum_iff lam).mp
        (LinearPMap.essentialSpectrum_subset_spectrum _
          ((shakhovModeOp_essentialSpectrum hk₀ hτ r).symm ▸ hEq)) (hk_res ![1, 0, 0])
    obtain ⟨s, hs⟩ := exists_finset_resolvent_norm_le_shakhovModeOp hτ r hre
    set M : ℝ := max (2 / |lam.re + 1 / τ|) (∑ j ∈ s, ‖(shakhovModeOp τ r j).resolvent lam‖)
    have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    refine (isResolventAt_modeDirectSumOp_of_forall hk_res hM_nn fun k ↦ ?_).mem_resolventSet
    by_cases hk : k ∈ s
    · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg ((shakhovModeOp τ r j).resolvent lam))
        hk).trans (le_max_right _ _)
    · exact (hs k hk).2.trans (le_max_left _ _)

/-- For $\tau \neq 0$, $\lambda$ lies in the resolvent set of `shakhovOp τ r` iff it lies in the
resolvent set of every Fourier-mode operator `shakhovModeOp τ r k`. -/
theorem mem_resolventSet_shakhovOp_iff {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (lam : ℂ) :
    lam ∈ (shakhovOp τ r).resolventSet ↔
      ∀ k : WaveVec, lam ∈ (shakhovModeOp τ r k).resolventSet := by
  have hspec : (shakhovOp τ r).spectrum = (modeDirectSumOp τ r).spectrum :=
    shakhovOp_def τ r ▸ LinearPMap.spectrum_eq_of_conj
      phaseFourierEquiv.symm.toContinuousLinearEquiv
      (LinearPMap.unitaryConj_domain_eq_map _ _) (fun x ↦ LinearPMap.unitaryConj_apply_map _ _ x)
  rw [← not_iff_not, ← (shakhovOp τ r).mem_spectrum_iff, hspec,
    (modeDirectSumOp τ r).mem_spectrum_iff]
  exact not_iff_not.mpr (mem_resolventSet_modeDirectSumOp_iff hτ r lam)

/-- Action of `(shakhovOp τ r).resolvent lam` on elementary tensors `torusBasis k ⊗ g`. -/
theorem shakhovOp_resolvent_phaseProdMul_torusBasis {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ}
    (hlam : lam ∈ (shakhovOp τ r).resolventSet) (k : WaveVec) (g : VelHilbert) :
    (shakhovOp τ r).resolvent lam (phaseProdMul (torusBasis k) g) =
      phaseProdMul (torusBasis k) ((shakhovModeOp τ r k).resolvent lam g) := by
  have hRA := LinearPMap.isResolventAt_resolvent
    ((mem_resolventSet_shakhovOp_iff hτ r lam).mp hlam k)
  set v := phaseProdMul (torusBasis k) ((shakhovModeOp τ r k).resolvent lam g)
  have hshift : lam • v - shakhovOp τ r
      ⟨v, phaseProdMul_torusBasis_mem_shakhovOp_domain τ r k (hRA.mem_domain g)⟩ =
      phaseProdMul (torusBasis k) g := by
    rw [shakhovOp_phaseProdMul_torusBasis τ r k ⟨_, hRA.mem_domain g⟩]
    change lam • modeInclusion k ((shakhovModeOp τ r k).resolvent lam g) -
        modeInclusion k (shakhovModeOp τ r k ⟨_, hRA.mem_domain g⟩) = modeInclusion k g
    rw [← (modeInclusion k).map_smul, ← (modeInclusion k).map_sub, hRA.smul_sub_apply g]
  rw [← hshift, (LinearPMap.isResolventAt_resolvent hlam).apply_smul_sub ⟨v, _⟩]

/-- Exact point-spectrum decomposition $\sigma_{\mathrm{p}}(\mathcal{L}) =
\bigcup_{\mathbf{k}} \sigma_{\mathrm{p}}(\hat{\mathcal{L}}_{\mathbf{k}})$. -/
theorem shakhovOp_pointSpectrum (τ r : ℝ) :
    (shakhovOp τ r).pointSpectrum = ⋃ k : WaveVec, (shakhovModeOp τ r k).pointSpectrum := by
  rw [shakhovOp_def,
    LinearPMap.pointSpectrum_eq_of_conj phaseFourierEquiv.symm.toContinuousLinearEquiv
      (LinearPMap.unitaryConj_domain_eq_map _ _) (fun x ↦ LinearPMap.unitaryConj_apply_map _ _ x)]
  ext lam; simp only [LinearPMap.mem_pointSpectrum_iff, Set.mem_iUnion]
  refine ⟨fun ⟨u, hu0, hueq⟩ ↦ ?_, fun ⟨k, g, hg0, hgeq⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, u.1 k ≠ 0 := not_forall.mp fun h ↦ hu0 (Subtype.ext (funext h))
    refine ⟨k, ⟨u.1 k, forall_mem_domain_of_mem_modeDirectSumOp_domain u.2 k⟩, hk, ?_⟩
    have hcoord := congr_fun (congrArg Subtype.val hueq) k
    rwa [modeDirectSumOp_apply_coord _ _ _ k _, lp.coeFn_smul, Pi.smul_apply] at hcoord
  · refine ⟨⟨lp.single 2 k g.1, single_mem_modeDirectSumOp_domain τ r k g.2⟩, fun h0 ↦ hg0 (by
        simpa [lp.coeFn_single, lp.coeFn_zero] using congr_fun (congrArg Subtype.val h0) k),
      Subtype.ext (funext fun j ↦ ?_)⟩
    rw [modeDirectSumOp_single, hgeq, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single,
      lp.coeFn_single]; by_cases hjk : j = k <;> simp [hjk]

/-- Exact spectral decomposition for $\tau \neq 0$:
$\sigma(\mathcal{L}) = \bigcup_{\mathbf{k}} \sigma(\hat{\mathcal{L}}_{\mathbf{k}})$. -/
theorem shakhovOp_spectrum {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) :
    (shakhovOp τ r).spectrum = ⋃ k : WaveVec, (shakhovModeOp τ r k).spectrum := by
  ext lam; simp only [LinearPMap.mem_spectrum_iff, Set.mem_iUnion,
    mem_resolventSet_shakhovOp_iff hτ r lam, not_forall]

/-- For $0 < \tau$ and $0 \le r \le 1$, $\sigma(\mathcal{L})$ lies in
$\{\mathrm{Re}\,\lambda \le 0\}$. -/
theorem re_le_zero_of_mem_spectrum_shakhovOp {τ r : ℝ} (hτ : 0 < τ) (hr : r ∈ Set.Icc 0 1)
    {lam : ℂ} (hlam : lam ∈ (shakhovOp τ r).spectrum) : lam.re ≤ 0 := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ((shakhovOp_spectrum hτ.ne' r) ▸ hlam)
  exact re_le_zero_of_mem_spectrum_shakhovModeOp hτ hr k hk

/-- For $\tau \neq 0$, the essential spectrum of `shakhovOp τ r` is the vertical line
$\mathrm{Re}\,\lambda = -1/\tau$. -/
theorem shakhovOp_essentialSpectrum {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) :
    (shakhovOp τ r).essentialSpectrum = {lam : ℂ | lam.re = -(1 / τ)} := by
  rw [shakhovOp_def, LinearPMap.essentialSpectrum_unitaryConj]
  obtain ⟨ζ, hζ⟩ := exists_uniform_resolvent_shakhovModeOp hτ r
  have hζ_at := isResolventAt_modeDirectSumOp_of_forall
    (fun k ↦ (hζ k).1) (abs_nonneg τ) (fun k ↦ (hζ k).2)
  ext lam; rw [LinearPMap.mem_essentialSpectrum_iff,
    LinearPMap.isFredholmShift_iff_isFredholm_normalizedShift hζ_at.mem_resolventSet lam,
    Set.mem_ofPred_eq]
  set T : WaveVec → VelHilbert →L[ℂ] VelHilbert :=
    fun k ↦ (lam - ζ) • (shakhovModeOp τ r k).resolvent ζ + ContinuousLinearMap.id ℂ VelHilbert
  have hsm_bd k : ‖(lam - ζ) • (shakhovModeOp τ r k).resolvent ζ‖ ≤ ‖lam - ζ‖ * |τ| :=
    (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hζ k).2 (norm_nonneg _))
  have hKT_bd k : ‖T k‖ ≤ ‖lam - ζ‖ * |τ| + 1 :=
    (norm_add_le _ _).trans (add_le_add (hsm_bd k) ContinuousLinearMap.norm_id_le)
  rw [show (lam - ζ) • (modeDirectSumOp τ r).resolvent ζ +
        ContinuousLinearMap.id ℂ (lp (fun _ : WaveVec ↦ VelHilbert) 2) =
      lp.mapCLM 2 T (by positivity) hKT_bd by
    rw [LinearPMap.resolvent_eq_of_isResolventAt hζ_at,
      ← lp.mapCLM_smul (lam - ζ) _ (abs_nonneg τ) (fun k ↦ (hζ k).2) (by positivity) hsm_bd,
      ← lp.mapCLM_id zero_le_one (fun _ ↦ ContinuousLinearMap.norm_id_le),
      ← lp.mapCLM_add _ _ (by positivity) hsm_bd zero_le_one _ (by positivity) hKT_bd]]
  by_cases hre : lam.re = -(1 / τ)
  · simp only [hre, iff_true]; intro hF
    have hess : lam ∈ (shakhovModeOp τ r ![1, 0, 0]).essentialSpectrum :=
      (shakhovModeOp_essentialSpectrum (by decide : (![1, 0, 0] : WaveVec) ≠ 0) hτ r).symm ▸ hre
    rw [LinearPMap.mem_essentialSpectrum_iff,
      LinearPMap.isFredholmShift_iff_isFredholm_normalizedShift (hζ ![1, 0, 0]).1 lam] at hess
    exact hess (lp.isFredholm_of_isFredholm_mapCLM (by positivity) hKT_bd hF ![1, 0, 0])
  · simp only [hre, iff_false, not_not]
    obtain ⟨s, hs⟩ := exists_finset_resolvent_norm_le_shakhovModeOp hτ r hre
    have hF_all : ∀ k, (T k).IsFredholm := fun k ↦ by
      rw [← LinearPMap.isFredholmShift_iff_isFredholm_normalizedShift (hζ k).1 lam]
      by_contra hnot; have hess := (LinearPMap.mem_essentialSpectrum_iff _).mpr hnot
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [shakhovModeOp_zero_essentialSpectrum hτ r, Set.mem_singleton_iff] at hess
        exact hre (by simpa [neg_div] using congr_arg Complex.re hess)
      · rw [shakhovModeOp_essentialSpectrum hk0 hτ r] at hess; exact hre hess
    have hTk : ∀ k, T k = 1 - (ζ - lam) • (shakhovModeOp τ r k).resolvent ζ := fun k ↦ by
      ext1 v; simp [T, sub_smul]; abel
    refine lp.isFredholm_mapCLM_of_cofinite_isUnit 2 T (by positivity) hKT_bd s (fun k _ ↦ hF_all k)
      (fun k hks ↦ hTk k ▸ (TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent
        (hζ k).1).mp (hs k hks).1) (M := 1 + ‖ζ - lam‖ * (2 / |lam.re + 1 / τ|)) fun k hks ↦ ?_
    rw [hTk k, TauCeti.LinearPMap.inverse_one_sub_smul_resolvent (hζ k).1 (hs k hks).1]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le <|
      (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hs k hks).2 (norm_nonneg _)))

end Papers.arxiv_2305_06612

end
