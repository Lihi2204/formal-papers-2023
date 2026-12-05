module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2311_04134.ExponentialIntertwining
public import TauCeti.Analysis.Normed.Group.LocallyBounded

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Spaces of Holomorphic and Univalent Mappings (`arXiv:2311.04134`)

This module formalizes the topological spaces of holomorphic and univalent mappings and their
automorphism groups from `main.tex` (§2.1, lines 350–360):

1. **Connectedness & complex manifold structure of `unitDisc`**: `nonempty_unitDisc`,
   `isPreconnected_unitDisc`, `connectedSpace_unitDisc`, `pathConnectedSpace_unitDisc`,
   and scoped manifold instances `instChartedSpaceUnitDisc`, `instIsManifoldUnitDisc`.
2. **Holomorphic mappings (`HolMap D E`, `HolSelfMap D`)**: locally uniform convergence topology
   (`tendsto_holMap_iff_tendstoLocallyUniformlyOn`), `T2Space`, `SecondCountableTopology`,
   `FirstCountableTopology`, closedness in `C(D, E)`, Montel sequential compactness
   (`exists_subseq_tendsto_of_isLocallyBoundedOn`), and topological monoid structure
   (`HolSelfMap.continuousMul`).
3. **Univalent mappings and automorphisms (`UnivalentMap D E`, `UnivalentSelfMap D`)**:
   Hurwitz dichotomy (`injOn_or_const_of_tendstoLocallyUniformlyOn`), topological monoid
   structure (`UnivalentSelfMap.continuousMul`), automorphisms as units
   (`isAutomorphism_iff_isUnit`), holomorphic inverses (`autInv`), integer iterates (`zpowAut`),
   and bridges to biholomorphisms `unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc`
   (`toBiholomorph_unitDisc`, `ofBiholomorph_unitDisc`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2311.04134), Section 2.1
(lines 350–360).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

section UnitDiscTopology

lemma nonempty_unitDisc : Nonempty unitDisc :=
  ⟨⟨0, zero_mem_unitDisc⟩⟩

lemma isPreconnected_unitDisc : IsPreconnected unitDisc :=
  isConnected_unitDisc.isPreconnected

lemma connectedSpace_unitDisc : ConnectedSpace unitDisc :=
  isConnected_iff_connectedSpace.mp isConnected_unitDisc

lemma pathConnectedSpace_unitDisc : PathConnectedSpace unitDisc :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_unitDisc).isPathConnected ⟨0, zero_mem_unitDisc⟩)

/-- Single-chart complex manifold structure on `unitDisc`, definitionally equal to
`Complex.instChartedSpaceUnitBall`. -/
scoped instance instChartedSpaceUnitDisc : ChartedSpace ℂ unitDisc :=
  Complex.instChartedSpaceUnitBall

/-- Complex-analytic manifold structure on `unitDisc`, definitionally equal to
`Complex.instIsManifoldUnitBall`. -/
scoped instance instIsManifoldUnitDisc : IsManifold 𝓘(ℂ) ω unitDisc :=
  Complex.instIsManifoldUnitBall

end UnitDiscTopology

/-! ### Holomorphic Mappings with Locally Uniform Convergence -/

section HolMapSection

/-- The space $\mathrm{Hol}(D, E)$ of holomorphic mappings from $D \subset \mathbb{C}$ into
$E \subset \mathbb{C}$, endowed with the compact-open topology (agreeing with locally uniform
convergence when $D$ is open). -/
structure HolMap (D E : Set ℂ) where
  /-- The underlying continuous map `D → E`. -/
  toContinuousMap : C(D, E)
  /-- Holomorphy of the zero-extended complex-valued representative on `D`. -/
  differentiableOn_val :
    DifferentiableOn ℂ
      (Function.extend Subtype.val (fun z : D ↦ (toContinuousMap z : ℂ)) (fun _ ↦ 0)) D

namespace HolMap

variable {D E F : Set ℂ}

instance instFunLike : FunLike (HolMap D E) D E where
  coe f := f.toContinuousMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance instContinuousMapClass : ContinuousMapClass (HolMap D E) D E where
  map_continuous f := f.toContinuousMap.continuous

@[ext]
theorem ext {f g : HolMap D E} (h : ∀ z : D, f z = g z) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_toContinuousMap (f : HolMap D E) : ⇑f.toContinuousMap = f := rfl

theorem toContinuousMap_injective :
    Function.Injective (HolMap.toContinuousMap : HolMap D E → C(D, E)) :=
  fun _ _ h ↦ ext fun z ↦ by simpa using DFunLike.congr_fun h z

instance instTopologicalSpace : TopologicalSpace (HolMap D E) :=
  TopologicalSpace.induced HolMap.toContinuousMap inferInstance

lemma isInducing_toContinuousMap :
    IsInducing (HolMap.toContinuousMap : HolMap D E → C(D, E)) := ⟨rfl⟩

lemma isEmbedding_toContinuousMap :
    IsEmbedding (HolMap.toContinuousMap : HolMap D E → C(D, E)) :=
  ⟨isInducing_toContinuousMap, toContinuousMap_injective⟩

instance instT2Space : T2Space (HolMap D E) :=
  isEmbedding_toContinuousMap.t2Space

/-- When $D \subset \mathbb{C}$ is open, $\mathrm{Hol}(D, E)$ is second-countable. -/
theorem secondCountableTopology (hD : IsOpen D) : SecondCountableTopology (HolMap D E) := by
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  exact isInducing_toContinuousMap.secondCountableTopology

/-- When $D \subset \mathbb{C}$ is open, $\mathrm{Hol}(D, E)$ is first-countable. -/
theorem firstCountableTopology (hD : IsOpen D) : FirstCountableTopology (HolMap D E) := by
  have : SecondCountableTopology (HolMap D E) := secondCountableTopology hD
  exact inferInstance

/-- Ambient extension of `f : HolMap D E` to `ℂ → ℂ` by `0` outside `D`. -/
@[expose] def toComplexFun (f : HolMap D E) : ℂ → ℂ :=
  Function.extend Subtype.val (fun z : D ↦ (f z : ℂ)) (fun _ ↦ 0)

lemma toComplexFun_def (f : HolMap D E) :
    f.toComplexFun = Function.extend Subtype.val (fun z : D ↦ (f z : ℂ)) (fun _ ↦ 0) := rfl

@[grind =]
lemma toComplexFun_apply (f : HolMap D E) (z : D) : f.toComplexFun z = (f z : ℂ) :=
  Subtype.val_injective.extend_apply (fun w : D ↦ (f w : ℂ)) (fun _ ↦ 0) z

@[simp, grind =]
lemma toComplexFun_apply_of_mem (f : HolMap D E) {z : ℂ} (hz : z ∈ D) :
    f.toComplexFun z = (f ⟨z, hz⟩ : ℂ) :=
  f.toComplexFun_apply ⟨z, hz⟩

@[simp, grind =]
lemma toComplexFun_apply_of_notMem (f : HolMap D E) {z : ℂ} (hz : z ∉ D) :
    f.toComplexFun z = 0 := by
  rw [toComplexFun_def, Function.extend_apply']
  rintro ⟨w, rfl⟩
  exact hz w.2

lemma differentiableOn_toComplexFun (f : HolMap D E) : DifferentiableOn ℂ f.toComplexFun D :=
  f.differentiableOn_val

lemma continuousOn_toComplexFun (f : HolMap D E) : ContinuousOn f.toComplexFun D :=
  f.differentiableOn_toComplexFun.continuousOn

lemma mapsTo_toComplexFun (f : HolMap D E) : Set.MapsTo f.toComplexFun D E := by
  intro z hz
  rw [f.toComplexFun_apply_of_mem hz]
  exact (f ⟨z, hz⟩).2

/-- Construct a `HolMap D E` from a function `g : ℂ → ℂ` that is holomorphic on `D` and maps `D`
into `E`. -/
@[expose] def mkOfMapsTo {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    (hm : Set.MapsTo g D E) : HolMap D E where
  toContinuousMap := ⟨fun z ↦ ⟨g z.1, hm z.2⟩, hg.continuousOn.domRestrict.subtype_mk _⟩
  differentiableOn_val := hg.congr fun z hz ↦ by
    change Function.extend Subtype.val (fun w : D ↦ g w.1) (fun _ ↦ 0) z = g z
    exact Subtype.val_injective.extend_apply (fun w : D ↦ g w.1) (fun _ ↦ 0) ⟨z, hz⟩

@[simp, grind =]
lemma coe_mkOfMapsTo {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) (hm : Set.MapsTo g D E)
    (z : D) : ((mkOfMapsTo hg hm z : E) : ℂ) = g z := rfl

lemma toComplexFun_mkOfMapsTo_eqOn {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    (hm : Set.MapsTo g D E) : Set.EqOn (mkOfMapsTo hg hm).toComplexFun g D :=
  fun _ hz ↦ by simp [hz]

/-- Convergence in `HolMap D E` for open `D` is equivalent to locally uniform convergence of the
complex representatives on `D`. -/
theorem tendsto_holMap_iff_tendstoLocallyUniformlyOn (hD : IsOpen D) {ι : Type*} {l : Filter ι}
    {F : ι → HolMap D E} {f : HolMap D E} :
    Tendsto F l (𝓝 f) ↔
      TendstoLocallyUniformlyOn (fun i ↦ (F i).toComplexFun) f.toComplexFun l D := by
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  rw [isInducing_toContinuousMap.tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,
    tendstoLocallyUniformly_iff_forall_tendsto,
    tendstoLocallyUniformly_iff_forall_tendsto]
  refine forall_congr' fun z ↦ ?_
  rw [← isUniformEmbedding_subtype_val.isUniformInducing.comap_uniformity,
    Filter.tendsto_comap_iff]
  refine tendsto_congr' (Eventually.of_forall fun y ↦ ?_)
  simp

/-- Convergence in `HolMap D E` for open `D` is equivalent to uniform convergence on every compact
subset of `D`. -/
theorem tendsto_holMap_iff_forall_isCompact_tendstoUniformlyOn (hD : IsOpen D) {ι : Type*}
    {l : Filter ι} {F : ι → HolMap D E} {f : HolMap D E} :
    Tendsto F l (𝓝 f) ↔
      ∀ K, K ⊆ D → IsCompact K →
        TendstoUniformlyOn (fun i ↦ (F i).toComplexFun) f.toComplexFun l K := by
  rw [tendsto_holMap_iff_tendstoLocallyUniformlyOn hD,
    tendstoLocallyUniformlyOn_iff_forall_isCompact hD]

/-- When $D$ is open, `HolMap D E` sits as a closed subset of `C(D, E)`. -/
theorem isClosed_range_toContinuousMap (hD : IsOpen D) :
    IsClosed (Set.range (HolMap.toContinuousMap : HolMap D E → C(D, E))) := by
  refine isClosed_iff_forall_filter.mpr fun f l hl hle hlim ↦ ?_
  have : l.NeBot := hl
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  let g : ℂ → ℂ := Function.extend Subtype.val (fun z : D ↦ (f z : ℂ)) (fun _ ↦ 0)
  have hconv : TendstoLocallyUniformly (fun k : C(D, E) ↦ fun z : D ↦ k z) f l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hconvℂ : TendstoLocallyUniformlyOn
      (fun k : C(D, E) ↦ Function.extend Subtype.val (fun z : D ↦ (k z : ℂ)) (fun _ ↦ 0))
      g l D := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,
      tendstoLocallyUniformly_iff_forall_tendsto]
    rw [tendstoLocallyUniformly_iff_forall_tendsto] at hconv
    intro z
    have hz := hconv z
    rw [← isUniformEmbedding_subtype_val.isUniformInducing.comap_uniformity,
      Filter.tendsto_comap_iff] at hz
    refine hz.congr fun p ↦ ?_
    simp only [g, Function.comp_def, Subtype.val_injective.extend_apply]
  have hmem0 : ∀ᶠ k in l, k ∈ Set.range (HolMap.toContinuousMap : HolMap D E → C(D, E)) :=
    le_principal_iff.mp hle
  have hmem : ∀ᶠ k in l,
      DifferentiableOn ℂ
        (Function.extend Subtype.val (fun z : D ↦ (k z : ℂ)) (fun _ ↦ 0)) D := by
    refine hmem0.mono fun k hk ↦ ?_
    obtain ⟨φ, rfl⟩ := hk
    exact φ.differentiableOn_val
  have hg : DifferentiableOn ℂ g D := hconvℂ.differentiableOn hmem hD
  exact ⟨⟨f, hg⟩, rfl⟩

/-- If a `NeBot`-filtered family in `HolMap D E` (with `D` open) converges locally uniformly on `D`
to `g : ℂ → ℂ` mapping `D` into `E`, then `g` is holomorphic on `D` and the family converges to
`mkOfMapsTo` in `HolMap D E`. -/
theorem exists_limit_of_tendstoLocallyUniformlyOn (hD : IsOpen D) {ι : Type*} {l : Filter ι}
    [l.NeBot] {F : ι → HolMap D E} {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun i ↦ (F i).toComplexFun) g l D)
    (hm : Set.MapsTo g D E) :
    ∃ hg : DifferentiableOn ℂ g D, Tendsto F l (𝓝 (mkOfMapsTo hg hm)) := by
  have hg : DifferentiableOn ℂ g D :=
    hconv.differentiableOn (Eventually.of_forall fun i ↦ (F i).differentiableOn_toComplexFun) hD
  refine ⟨hg, (tendsto_holMap_iff_tendstoLocallyUniformlyOn hD).mpr ?_⟩
  refine hconv.congr_right fun z hz ↦ ?_
  rw [(mkOfMapsTo hg hm).toComplexFun_apply_of_mem hz, coe_mkOfMapsTo]

/-- Pointwise evaluation on `HolMap D E` is continuous. -/
lemma continuous_eval (z : D) : Continuous (fun f : HolMap D E ↦ f z) :=
  (continuous_eval_const (F := C(D, E)) z).comp isInducing_toContinuousMap.continuous

/-- Pointwise complex evaluation at `z ∈ D` on `HolMap D E` is continuous. -/
lemma continuous_toComplexFun_eval {z : ℂ} (hz : z ∈ D) :
    Continuous (fun f : HolMap D E ↦ f.toComplexFun z) := by
  have heq : (fun f : HolMap D E ↦ f.toComplexFun z) = fun f ↦ (f ⟨z, hz⟩ : ℂ) := by
    ext f
    exact f.toComplexFun_apply_of_mem hz
  rw [heq]
  exact continuous_subtype_val.comp (continuous_eval ⟨z, hz⟩)

/-- Locally uniform convergence of derivatives along convergence in `HolMap D E` (for open `D`). -/
theorem tendsto_deriv_of_tendsto (hD : IsOpen D) {ι : Type*} {l : Filter ι}
    {F : ι → HolMap D E} {f : HolMap D E} (hF : Tendsto F l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun i ↦ deriv (F i).toComplexFun) (deriv f.toComplexFun) l D :=
  ((tendsto_holMap_iff_tendstoLocallyUniformlyOn hD).mp hF).deriv
    (Eventually.of_forall fun i ↦ (F i).differentiableOn_toComplexFun) hD

/-- Montel selection in `HolMap D Set.univ`: any locally bounded sequence in `HolMap D Set.univ`
(with `D` open) admits a convergent subsequence. -/
theorem exists_subseq_tendsto_of_isLocallyBoundedOn (hD : IsOpen D) (F : ℕ → HolMap D Set.univ)
    (hb : TauCeti.IsLocallyBoundedOn (fun n ↦ (F n).toComplexFun) D) :
    ∃ (σ : ℕ → ℕ) (f : HolMap D Set.univ), StrictMono σ ∧ Tendsto (F ∘ σ) atTop (𝓝 f) := by
  obtain ⟨σ, g, hσ, hg, hconv⟩ :=
    TauCeti.montel hD (fun n ↦ (F n).differentiableOn_toComplexFun) hb
  refine ⟨σ, mkOfMapsTo hg (Set.mapsTo_univ _ _), hσ, ?_⟩
  rw [tendsto_holMap_iff_tendstoLocallyUniformlyOn hD]
  exact hconv.congr_right fun z hz ↦ by simp [hz]

/-- The identity holomorphic self-map on `D`. -/
@[expose] def id (D : Set ℂ) : HolMap D D where
  toContinuousMap := ContinuousMap.id D
  differentiableOn_val := differentiableOn_id.congr fun z hz ↦
    Subtype.val_injective.extend_apply (fun w : D ↦ (w : ℂ)) (fun _ ↦ 0) ⟨z, hz⟩

@[simp, grind =]
lemma id_apply (z : D) : HolMap.id D z = z := rfl

/-- Composition of holomorphic mappings `(ψ ∘ φ) z = ψ (φ z)`. -/
@[expose] def comp (ψ : HolMap E F) (φ : HolMap D E) : HolMap D F where
  toContinuousMap := ψ.toContinuousMap.comp φ.toContinuousMap
  differentiableOn_val := by
    have hcomp : DifferentiableOn ℂ (ψ.toComplexFun ∘ φ.toComplexFun) D :=
      ψ.differentiableOn_toComplexFun.comp φ.differentiableOn_toComplexFun
        φ.mapsTo_toComplexFun
    refine hcomp.congr fun z hz ↦ ?_
    have h1 : Function.extend Subtype.val
        (fun w : D ↦ ((ψ.toContinuousMap.comp φ.toContinuousMap) w : ℂ)) (fun _ ↦ 0) z =
        ((ψ (φ ⟨z, hz⟩) : F) : ℂ) :=
      Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
    rw [h1, Function.comp_apply, φ.toComplexFun_apply_of_mem hz, ψ.toComplexFun_apply]

@[simp, grind =]
lemma comp_apply (ψ : HolMap E F) (φ : HolMap D E) (z : D) : ψ.comp φ z = ψ (φ z) := rfl

end HolMap

/-- Holomorphic self-maps $\mathrm{Hol}(D) := \mathrm{Hol}(D, D)$. -/
abbrev HolSelfMap (D : Set ℂ) := HolMap D D

namespace HolSelfMap

variable {D : Set ℂ}

instance instMonoid : Monoid (HolSelfMap D) where
  mul := HolMap.comp
  one := HolMap.id D
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl

@[simp, grind =]
lemma one_apply (z : D) : (1 : HolSelfMap D) z = z := rfl

@[simp, grind =]
lemma mul_apply (φ ψ : HolSelfMap D) (z : D) : (φ * ψ) z = φ (ψ z) := rfl

@[simp, grind =]
lemma pow_apply (φ : HolSelfMap D) (n : ℕ) (z : D) : (φ ^ n) z = φ^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih, Function.iterate_succ_apply]

/-- For open $D \subset \mathbb{C}$, composition on $\mathrm{Hol}(D)$ is jointly continuous. -/
theorem continuousMul (hD : IsOpen D) : ContinuousMul (HolSelfMap D) := by
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨φ, ψ⟩ ↦ ?_⟩
  rw [ContinuousAt, HolMap.tendsto_holMap_iff_forall_isCompact_tendstoUniformlyOn hD]
  intro K hKD hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L₀ : Set ℂ := ψ.toComplexFun '' K
  have hL₀ : IsCompact L₀ := hK.image_of_continuousOn (ψ.continuousOn_toComplexFun.mono hKD)
  have hL₀D : L₀ ⊆ D := ψ.mapsTo_toComplexFun.mono_left hKD |>.image_subset
  obtain ⟨δ, hδ, hLD⟩ := hL₀.exists_cthickening_subset_open hD hL₀D
  let L : Set ℂ := Metric.cthickening δ L₀
  have hL : IsCompact L := hL₀.cthickening
  have hunif : UniformContinuousOn φ.toComplexFun L :=
    hL.uniformContinuousOn_of_continuous (φ.continuousOn_toComplexFun.mono hLD)
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  let r : ℝ := min δ η
  have hr : 0 < r := lt_min hδ hη
  have hF_lim : Tendsto (fun p : HolSelfMap D × HolSelfMap D ↦ p.1) (𝓝 (φ, ψ)) (𝓝 φ) :=
    continuousAt_fst
  have hG_lim : Tendsto (fun p : HolSelfMap D × HolSelfMap D ↦ p.2) (𝓝 (φ, ψ)) (𝓝 ψ) :=
    continuousAt_snd
  have hF_unif :=
    (HolMap.tendsto_holMap_iff_forall_isCompact_tendstoUniformlyOn hD).mp hF_lim L hLD hL
  have hG_unif :=
    (HolMap.tendsto_holMap_iff_forall_isCompact_tendstoUniformlyOn hD).mp hG_lim K hKD hK
  have hF_ev := (Metric.tendstoUniformlyOn_iff.mp hF_unif) (ε / 2) (half_pos hε)
  have hG_ev := (Metric.tendstoUniformlyOn_iff.mp hG_unif) r hr
  filter_upwards [hF_ev, hG_ev] with p hpF hpG z hzK
  have hzD : z ∈ D := hKD hzK
  have hw₀ : ψ.toComplexFun z ∈ L₀ := ⟨z, hzK, rfl⟩
  have hGz_dist : dist (ψ.toComplexFun z) (p.2.toComplexFun z) < r := hpG z hzK
  have hGz_memL : p.2.toComplexFun z ∈ L := by
    refine Metric.closedBall_subset_cthickening hw₀ δ ?_
    rw [Metric.mem_closedBall, dist_comm]
    exact (lt_of_lt_of_le hGz_dist (min_le_left _ _)).le
  have h1 : dist (φ.toComplexFun (ψ.toComplexFun z)) (φ.toComplexFun (p.2.toComplexFun z)) <
      ε / 2 :=
    hη_unif _ (Metric.self_subset_cthickening _ hw₀) _ hGz_memL
      (lt_of_lt_of_le hGz_dist (min_le_right _ _))
  have h2 : dist (φ.toComplexFun (p.2.toComplexFun z)) (p.1.toComplexFun (p.2.toComplexFun z)) <
      ε / 2 :=
    hpF (p.2.toComplexFun z) hGz_memL
  have hLHS : (φ * ψ).toComplexFun z = φ.toComplexFun (ψ.toComplexFun z) := by
    rw [HolMap.toComplexFun_apply_of_mem _ hzD, mul_apply, ψ.toComplexFun_apply_of_mem hzD,
      φ.toComplexFun_apply]
  have hRHS : (p.1 * p.2).toComplexFun z = p.1.toComplexFun (p.2.toComplexFun z) := by
    rw [HolMap.toComplexFun_apply_of_mem _ hzD, mul_apply, p.2.toComplexFun_apply_of_mem hzD,
      p.1.toComplexFun_apply]
  rw [hLHS, hRHS]
  linarith [dist_triangle (φ.toComplexFun (ψ.toComplexFun z))
    (φ.toComplexFun (p.2.toComplexFun z)) (p.1.toComplexFun (p.2.toComplexFun z))]

end HolSelfMap

namespace HolMap

/-- A `HolMap unitDisc E` induces an `MDifferentiable` map `unitDisc → ℂ` via subtype coercion. -/
theorem mdifferentiable_toComplex {E : Set ℂ} (f : HolMap unitDisc E) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (f z : ℂ)) := by
  intro z
  have hdf : DifferentiableAt ℂ f.toComplexFun z.1 :=
    f.differentiableOn_toComplexFun.differentiableAt (isOpen_unitDisc.mem_nhds z.2)
  have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : unitDisc → ℂ) z := by
    have : Nonempty unitDisc := nonempty_unitDisc
    exact ((contMDiff_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal).of_le
      (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero z
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f.toComplexFun ∘ (Subtype.val : unitDisc → ℂ)) z :=
    (mdifferentiableAt_iff_differentiableAt.mpr hdf).comp z hval
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  exact (f.toComplexFun_apply w).symm

/-- Any `f : HolSelfMap unitDisc` is complex-manifold differentiable on `unitDisc`. -/
theorem mdifferentiable_unitDisc (f : HolSelfMap unitDisc) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  have : Nonempty unitDisc := nonempty_unitDisc
  have hcm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f :=
    ContMDiff.of_comp_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal
      f.mdifferentiable_toComplex.contMDiff
  exact (hcm.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero

/-- Convert an `MDifferentiable` self-map of `unitDisc` into a `HolSelfMap unitDisc`. -/
@[expose] def ofMDifferentiable_unitDisc {f : unitDisc → unitDisc}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) : HolSelfMap unitDisc :=
  HolMap.mkOfMapsTo
    (g := Function.extend Subtype.val (fun z : unitDisc ↦ (f z : ℂ)) (fun _ ↦ 0))
    (fun z hz ↦ by
      have : Nonempty unitDisc := nonempty_unitDisc
      let e := isOpen_unitDisc.isOpenEmbedding_subtypeVal
      let φ := e.toOpenPartialHomeomorph Subtype.val
      have hval_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : unitDisc → ℂ) (f (φ.symm z)) :=
        ((contMDiff_isOpenEmbedding e).of_le
          (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero _
      have hφsymm_on :
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ.symm (Set.range (Subtype.val : unitDisc → ℂ)) :=
        (contMDiffOn_isOpenEmbedding_symm e (n := 1)).mdifferentiableOn one_ne_zero
      have hrange : Set.range (Subtype.val : unitDisc → ℂ) = unitDisc := Subtype.range_coe
      have hz_range : z ∈ Set.range (Subtype.val : unitDisc → ℂ) := hrange.symm ▸ hz
      have hφsymm_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm z :=
        hφsymm_on.mdifferentiableAt ((hrange ▸ isOpen_unitDisc).mem_nhds hz_range)
      have hcomp := hval_at.comp z ((hf (φ.symm z)).comp z hφsymm_at)
      have hdiff : DifferentiableAt ℂ (Subtype.val ∘ f ∘ φ.symm) z :=
        mdifferentiableAt_iff_differentiableAt.mp hcomp
      refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_unitDisc.mem_nhds hz] with w hw
      have hsymm_w : φ.symm w = ⟨w, hw⟩ :=
        e.toOpenPartialHomeomorph_left_inv (x := ⟨w, hw⟩)
      simp only [Function.comp_apply, hsymm_w]
      exact Subtype.val_injective.extend_apply (fun u : unitDisc ↦ (f u : ℂ))
        (fun _ ↦ 0) ⟨w, hw⟩)
    (fun z hz ↦ by
      rw [Subtype.val_injective.extend_apply (fun u : unitDisc ↦ (f u : ℂ)) (fun _ ↦ 0) ⟨z, hz⟩]
      exact (f ⟨z, hz⟩).2)

@[simp, grind =]
lemma ofMDifferentiable_unitDisc_apply {f : unitDisc → unitDisc}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (z : unitDisc) :
    ofMDifferentiable_unitDisc hf z = f z := by
  ext
  exact Subtype.val_injective.extend_apply (fun u : unitDisc ↦ (f u : ℂ)) (fun _ ↦ 0) z

end HolMap

end HolMapSection

/-! ### Univalent Mappings and Automorphisms -/

section UnivalentMapSection

/-- The space $\mathcal{U}(D, E)$ of univalent (injective holomorphic) mappings from
$D \subset \mathbb{C}$ into $E \subset \mathbb{C}$, endowed with the induced locally uniform
convergence topology from $\mathrm{Hol}(D, E)$. -/
structure UnivalentMap (D E : Set ℂ) where
  /-- The underlying holomorphic mapping. -/
  toHolMap : HolMap D E
  /-- Injectivity on `D`. -/
  injective' : Function.Injective toHolMap

namespace UnivalentMap

variable {D E F : Set ℂ}

instance instFunLike : FunLike (UnivalentMap D E) D E where
  coe φ := φ.toHolMap
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

instance instContinuousMapClass : ContinuousMapClass (UnivalentMap D E) D E where
  map_continuous φ := map_continuous φ.toHolMap

@[ext]
theorem ext {φ ψ : UnivalentMap D E} (h : ∀ z : D, φ z = ψ z) : φ = ψ :=
  DFunLike.ext φ ψ h

lemma injective (φ : UnivalentMap D E) : Function.Injective φ := φ.injective'

lemma toHolMap_injective :
    Function.Injective (UnivalentMap.toHolMap : UnivalentMap D E → HolMap D E) :=
  fun _ _ h ↦ ext fun z ↦ DFunLike.congr_fun h z

@[simp, grind =]
lemma coe_toHolMap (φ : UnivalentMap D E) : ⇑φ.toHolMap = φ := rfl

instance instTopologicalSpace : TopologicalSpace (UnivalentMap D E) :=
  TopologicalSpace.induced UnivalentMap.toHolMap inferInstance

lemma isInducing_toHolMap :
    IsInducing (UnivalentMap.toHolMap : UnivalentMap D E → HolMap D E) := ⟨rfl⟩

lemma isEmbedding_toHolMap :
    IsEmbedding (UnivalentMap.toHolMap : UnivalentMap D E → HolMap D E) :=
  ⟨isInducing_toHolMap, toHolMap_injective⟩

instance instT2Space : T2Space (UnivalentMap D E) :=
  isEmbedding_toHolMap.t2Space

/-- When $D \subset \mathbb{C}$ is open, $\mathcal{U}(D, E)$ is second-countable. -/
theorem secondCountableTopology (hD : IsOpen D) : SecondCountableTopology (UnivalentMap D E) := by
  have : SecondCountableTopology (HolMap D E) := HolMap.secondCountableTopology hD
  exact isInducing_toHolMap.secondCountableTopology

/-- When $D \subset \mathbb{C}$ is open, $\mathcal{U}(D, E)$ is first-countable. -/
theorem firstCountableTopology (hD : IsOpen D) : FirstCountableTopology (UnivalentMap D E) := by
  have : SecondCountableTopology (UnivalentMap D E) := secondCountableTopology hD
  exact inferInstance

/-- Ambient complex representative of `φ : UnivalentMap D E`, extended by `0` outside `D`. -/
@[expose] def toComplexFun (φ : UnivalentMap D E) : ℂ → ℂ :=
  φ.toHolMap.toComplexFun

lemma toComplexFun_def (φ : UnivalentMap D E) : φ.toComplexFun = φ.toHolMap.toComplexFun := rfl

@[grind =]
lemma toComplexFun_apply (φ : UnivalentMap D E) (z : D) : φ.toComplexFun z = (φ z : ℂ) :=
  φ.toHolMap.toComplexFun_apply z

@[simp, grind =]
lemma toComplexFun_apply_of_mem (φ : UnivalentMap D E) {z : ℂ} (hz : z ∈ D) :
    φ.toComplexFun z = (φ ⟨z, hz⟩ : ℂ) :=
  φ.toHolMap.toComplexFun_apply_of_mem hz

@[simp, grind =]
lemma toComplexFun_apply_of_notMem (φ : UnivalentMap D E) {z : ℂ} (hz : z ∉ D) :
    φ.toComplexFun z = 0 :=
  φ.toHolMap.toComplexFun_apply_of_notMem hz

lemma differentiableOn_toComplexFun (φ : UnivalentMap D E) :
    DifferentiableOn ℂ φ.toComplexFun D :=
  φ.toHolMap.differentiableOn_toComplexFun

lemma continuousOn_toComplexFun (φ : UnivalentMap D E) :
    ContinuousOn φ.toComplexFun D :=
  φ.toHolMap.continuousOn_toComplexFun

lemma mapsTo_toComplexFun (φ : UnivalentMap D E) : Set.MapsTo φ.toComplexFun D E :=
  φ.toHolMap.mapsTo_toComplexFun

lemma injOn_toComplexFun (φ : UnivalentMap D E) : Set.InjOn φ.toComplexFun D := by
  intro z₁ hz₁ z₂ hz₂ h
  rw [φ.toComplexFun_apply_of_mem hz₁, φ.toComplexFun_apply_of_mem hz₂] at h
  exact congrArg Subtype.val (φ.injective (Subtype.ext h))

/-- Construct a `UnivalentMap D E` from an injective holomorphic function mapping `D` into `E`. -/
@[expose] def mkOfMapsTo {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    (hm : Set.MapsTo g D E) (hinj : Set.InjOn g D) : UnivalentMap D E where
  toHolMap := HolMap.mkOfMapsTo hg hm
  injective' z₁ z₂ h := Subtype.ext (hinj z₁.2 z₂.2 (congrArg Subtype.val h))

@[simp, grind =]
lemma coe_mkOfMapsTo {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) (hm : Set.MapsTo g D E)
    (hinj : Set.InjOn g D) (z : D) : ((mkOfMapsTo hg hm hinj z : E) : ℂ) = g z := rfl

/-- Convergence in `UnivalentMap D E` for open `D` is equivalent to locally uniform convergence of
the complex representatives on `D`. -/
theorem tendsto_univalentMap_iff_tendstoLocallyUniformlyOn (hD : IsOpen D) {ι : Type*}
    {l : Filter ι} {F : ι → UnivalentMap D E} {φ : UnivalentMap D E} :
    Tendsto F l (𝓝 φ) ↔
      TendstoLocallyUniformlyOn (fun i ↦ (F i).toComplexFun) φ.toComplexFun l D := by
  rw [isInducing_toHolMap.tendsto_nhds_iff,
    HolMap.tendsto_holMap_iff_tendstoLocallyUniformlyOn hD]
  rfl

/-- Hurwitz dichotomy for locally uniform limits of univalent mappings on connected open sets. -/
theorem injOn_or_const_of_tendstoLocallyUniformlyOn (hD : IsOpen D) (hconn : IsPreconnected D)
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → UnivalentMap D E} {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun i ↦ (F i).toComplexFun) g l D) :
    Set.InjOn g D ∨ ∃ v : ℂ, ∀ z ∈ D, g z = v :=
  TauCeti.hurwitz_injOn hD hconn
    (Eventually.of_forall fun i ↦ (F i).differentiableOn_toComplexFun)
    hconv (Frequently.of_forall fun i ↦ (F i).injOn_toComplexFun)

/-- The identity univalent self-map on `D`. -/
@[expose] def id (D : Set ℂ) : UnivalentMap D D where
  toHolMap := HolMap.id D
  injective' _ _ h := h

@[simp, grind =]
lemma id_apply (z : D) : UnivalentMap.id D z = z := rfl

/-- Composition of univalent mappings `(ψ ∘ φ) z = ψ (φ z)`. -/
@[expose] def comp (ψ : UnivalentMap E F) (φ : UnivalentMap D E) : UnivalentMap D F where
  toHolMap := ψ.toHolMap.comp φ.toHolMap
  injective' _ _ h := φ.injective (ψ.injective h)

@[simp, grind =]
lemma comp_apply (ψ : UnivalentMap E F) (φ : UnivalentMap D E) (z : D) :
    ψ.comp φ z = ψ (φ z) := rfl

end UnivalentMap

/-- Univalent self-maps $\mathcal{U}(D) := \mathcal{U}(D, D)$. -/
abbrev UnivalentSelfMap (D : Set ℂ) := UnivalentMap D D

namespace UnivalentSelfMap

variable {D : Set ℂ}

instance instMonoid : Monoid (UnivalentSelfMap D) where
  mul := UnivalentMap.comp
  one := UnivalentMap.id D
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl

@[simp, grind =]
lemma one_apply (z : D) : (1 : UnivalentSelfMap D) z = z := rfl

@[simp, grind =]
lemma mul_apply (φ ψ : UnivalentSelfMap D) (z : D) : (φ * ψ) z = φ (ψ z) := rfl

@[simp, grind =]
lemma pow_apply (φ : UnivalentSelfMap D) (n : ℕ) (z : D) : (φ ^ n) z = φ^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih, Function.iterate_succ_apply]

/-- For open $D \subset \mathbb{C}$, $\mathcal{U}(D)$ is a topological monoid under composition. -/
theorem continuousMul (hD : IsOpen D) : ContinuousMul (UnivalentSelfMap D) := by
  have : ContinuousMul (HolSelfMap D) := HolSelfMap.continuousMul hD
  refine ⟨UnivalentMap.isInducing_toHolMap.continuous_iff.mpr ?_⟩
  exact continuous_mul.comp (UnivalentMap.isInducing_toHolMap.continuous.prodMap
    UnivalentMap.isInducing_toHolMap.continuous)

/-- A univalent self-map $\varphi \in \mathcal{U}(D)$ is an *automorphism* if it is surjective onto
$D$. -/
@[expose] def IsAutomorphism (φ : UnivalentSelfMap D) : Prop := Function.Surjective φ

@[simp, grind =]
lemma isAutomorphism_iff {φ : UnivalentSelfMap D} :
    φ.IsAutomorphism ↔ Function.Surjective φ := Iff.rfl

lemma bijective_of_isAutomorphism {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    Function.Bijective φ :=
  ⟨φ.injective, hφ⟩

private lemma image_toComplexFun_eq_of_isAutomorphism {φ : UnivalentSelfMap D}
    (hφ : φ.IsAutomorphism) : φ.toComplexFun '' D = D := by
  refine Set.Subset.antisymm φ.mapsTo_toComplexFun.image_subset fun w hw ↦ ?_
  obtain ⟨z, hz⟩ := hφ ⟨w, hw⟩
  exact ⟨z.1, z.2, by rw [φ.toComplexFun_apply, hz]⟩

/-- Holomorphic inverse of a surjective univalent self-map on an open set `D`. -/
@[expose] def autInv (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    UnivalentSelfMap D :=
  UnivalentMap.mkOfMapsTo
    (g := Function.invFunOn φ.toComplexFun D)
    (by
      have hinv := DifferentiableOn.invFunOn φ.differentiableOn_toComplexFun hD
        φ.injOn_toComplexFun
      rwa [image_toComplexFun_eq_of_isAutomorphism hφ] at hinv)
    (fun w hw ↦ by
      have hw' : w ∈ φ.toComplexFun '' D := by
        rwa [image_toComplexFun_eq_of_isAutomorphism hφ]
      obtain ⟨z, hz, rfl⟩ := hw'
      rwa [φ.injOn_toComplexFun.leftInvOn_invFunOn hz])
    (fun w₁ hw₁ w₂ hw₂ h ↦ by
      have hw₁' : w₁ ∈ φ.toComplexFun '' D := by
        rwa [image_toComplexFun_eq_of_isAutomorphism hφ]
      have hw₂' : w₂ ∈ φ.toComplexFun '' D := by
        rwa [image_toComplexFun_eq_of_isAutomorphism hφ]
      rw [← Function.invFunOn_eq hw₁', ← Function.invFunOn_eq hw₂', h])

@[simp, grind =]
lemma mul_autInv (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    φ * autInv hD hφ = 1 := by
  ext z
  have hz : (z : ℂ) ∈ φ.toComplexFun '' D := by
    obtain ⟨w, hw⟩ := hφ z
    exact ⟨w.1, w.2, by rw [φ.toComplexFun_apply, hw]⟩
  change ((φ (autInv hD hφ z) : D) : ℂ) = z
  rw [← φ.toComplexFun_apply]
  change φ.toComplexFun (Function.invFunOn φ.toComplexFun D z) = z
  exact Function.invFunOn_eq hz

@[simp, grind =]
lemma autInv_mul (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    autInv hD hφ * φ = 1 := by
  ext z
  change Function.invFunOn φ.toComplexFun D (φ z : ℂ) = z
  rw [← φ.toComplexFun_apply z]
  exact φ.injOn_toComplexFun.leftInvOn_invFunOn z.2

lemma apply_autInv (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) (z : D) :
    φ (autInv hD hφ z) = z := by
  have h := DFunLike.congr_fun (mul_autInv hD hφ) z
  simpa only [mul_apply, one_apply] using h

lemma autInv_apply_self (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) (z : D) :
    autInv hD hφ (φ z) = z := by
  have h := DFunLike.congr_fun (autInv_mul hD hφ) z
  simpa only [mul_apply, one_apply] using h

/-- When $D \subset \mathbb{C}$ is open, automorphisms of $D$ coincide with units of the monoid
$\mathcal{U}(D)$. -/
theorem isAutomorphism_iff_isUnit (hD : IsOpen D) {φ : UnivalentSelfMap D} :
    φ.IsAutomorphism ↔ IsUnit φ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨u, hu⟩ z ↦ ?_⟩
  · exact ⟨⟨φ, autInv hD hφ, mul_autInv hD hφ, autInv_mul hD hφ⟩, rfl⟩
  · refine ⟨((u⁻¹ : (UnivalentSelfMap D)ˣ) : UnivalentSelfMap D) z, ?_⟩
    rw [← hu]
    have h := DFunLike.congr_fun u.mul_inv z
    simpa only [Units.val_mul, mul_apply, Units.val_one, one_apply] using h

/-- Unit element in `(UnivalentSelfMap D)ˣ` associated to an automorphism of open `D`. -/
@[expose] def autUnit (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    (UnivalentSelfMap D)ˣ :=
  ⟨φ, autInv hD hφ, mul_autInv hD hφ, autInv_mul hD hφ⟩

@[simp, grind =]
lemma coe_autUnit (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    (autUnit hD hφ : UnivalentSelfMap D) = φ := rfl

@[simp, grind =]
lemma coe_autUnit_inv (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    (((autUnit hD hφ)⁻¹ : (UnivalentSelfMap D)ˣ) : UnivalentSelfMap D) = autInv hD hφ := rfl

/-- Integer iterate $\varphi^{\circ n}$ ($n \in \mathbb{Z}$) for an automorphism $\varphi$ of an
open domain $D \subset \mathbb{C}$. -/
@[expose] def zpowAut (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism)
    (n : ℤ) : UnivalentSelfMap D :=
  ((autUnit hD hφ ^ n : (UnivalentSelfMap D)ˣ) : UnivalentSelfMap D)

@[simp, grind =]
lemma zpowAut_zero (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    zpowAut hD hφ 0 = 1 := by
  simp [zpowAut]

@[simp, grind =]
lemma zpowAut_one (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    zpowAut hD hφ 1 = φ := by
  simp [zpowAut]

@[simp, grind =]
lemma zpowAut_neg_one (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) :
    zpowAut hD hφ (-1) = autInv hD hφ := by
  simp [zpowAut]

lemma zpowAut_add (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) (m n : ℤ) :
    zpowAut hD hφ (m + n) = zpowAut hD hφ m * zpowAut hD hφ n := by
  simp [zpowAut, zpow_add]

@[simp, grind =]
lemma zpowAut_natCast (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism) (n : ℕ) :
    zpowAut hD hφ n = φ ^ n := by
  simp [zpowAut]

@[simp, grind =]
lemma zpowAut_neg_natCast (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism)
    (n : ℕ) : zpowAut hD hφ (-n) = (autInv hD hφ) ^ n := by
  simp [zpowAut, zpow_neg]

lemma zpowAut_isAutomorphism (hD : IsOpen D) {φ : UnivalentSelfMap D} (hφ : φ.IsAutomorphism)
    (n : ℤ) : (zpowAut hD hφ n).IsAutomorphism :=
  (isAutomorphism_iff_isUnit hD).mpr ⟨autUnit hD hφ ^ n, rfl⟩

/-- Every `φ : UnivalentSelfMap unitDisc` is complex-manifold differentiable on `unitDisc`. -/
theorem mdifferentiable_unitDisc (φ : UnivalentSelfMap unitDisc) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ :=
  φ.toHolMap.mdifferentiable_unitDisc

/-- Convert an injective `MDifferentiable` self-map of `unitDisc` into a `UnivalentSelfMap`. -/
@[expose] def ofMDifferentiable_unitDisc {f : unitDisc → unitDisc}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinj : Function.Injective f) :
    UnivalentSelfMap unitDisc where
  toHolMap := HolMap.ofMDifferentiable_unitDisc hf
  injective' _ _ h := hinj <| by
    simpa [HolMap.ofMDifferentiable_unitDisc_apply] using h

@[simp, grind =]
lemma ofMDifferentiable_unitDisc_apply {f : unitDisc → unitDisc}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinj : Function.Injective f) (z : unitDisc) :
    ofMDifferentiable_unitDisc hf hinj z = f z :=
  HolMap.ofMDifferentiable_unitDisc_apply hf z

/-- Package an automorphism `φ : UnivalentSelfMap unitDisc` as a biholomorphism
`unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc`. -/
@[expose] def toBiholomorph_unitDisc {φ : UnivalentSelfMap unitDisc} (hφ : φ.IsAutomorphism) :
    unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc where
  toFun := φ
  invFun := autInv isOpen_unitDisc hφ
  left_inv := autInv_apply_self isOpen_unitDisc hφ
  right_inv := apply_autInv isOpen_unitDisc hφ
  contMDiff_toFun := by
    have : IsManifold 𝓘(ℂ) 1 unitDisc := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    exact φ.mdifferentiable_unitDisc.contMDiff
  contMDiff_invFun := by
    have : IsManifold 𝓘(ℂ) 1 unitDisc := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    exact (autInv isOpen_unitDisc hφ).mdifferentiable_unitDisc.contMDiff

@[simp, grind =]
lemma toBiholomorph_unitDisc_apply {φ : UnivalentSelfMap unitDisc} (hφ : φ.IsAutomorphism)
    (z : unitDisc) : toBiholomorph_unitDisc hφ z = φ z := rfl

@[simp, grind =]
lemma toBiholomorph_unitDisc_symm_apply {φ : UnivalentSelfMap unitDisc} (hφ : φ.IsAutomorphism)
    (z : unitDisc) : (toBiholomorph_unitDisc hφ).symm z = autInv isOpen_unitDisc hφ z := rfl

/-- Package a biholomorphism of `unitDisc` as a `UnivalentSelfMap unitDisc`. -/
@[expose] def ofBiholomorph_unitDisc (e : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc) :
    UnivalentSelfMap unitDisc :=
  ofMDifferentiable_unitDisc (e.mdifferentiable (by simp)) e.injective

lemma isAutomorphism_ofBiholomorph_unitDisc (e : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc) :
    (ofBiholomorph_unitDisc e).IsAutomorphism := fun w ↦
  ⟨e.symm w, by simp [ofBiholomorph_unitDisc]⟩

end UnivalentSelfMap

end UnivalentMapSection

end Papers.arxiv_2311_04134

end
