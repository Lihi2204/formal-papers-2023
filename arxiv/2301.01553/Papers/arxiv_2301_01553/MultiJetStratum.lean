module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Ichiki, "Non-density of C0-Stable
   Mappings on Non-compact Manifolds", arXiv:2301.01553, https://arxiv.org/abs/2301.01553, DOI:
   https://doi.org/10.1093/imrn/rnad288. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.FirstOrder
public import PaperLib.Geometry.Manifold.WhitneyTopology.Stability
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Strong
public import TauCeti.Geometry.Manifold.IsManifold.Pi

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Multi-Jet Criticality Strata and Strong Whitney Continuity Helpers

This supporting module supplies the geometric and analytic infrastructure for the normal crossings
avoidance theorem in `Papers.«arxiv-2301.01553».NormalCrossingsAvoidance`:

1. Postcomposition continuity in the strong Whitney $C^\infty$-topology
   (`continuous_postcomp_whitneyCInf`), fiber criticality transport through an open target
   coordinate chart (`hasDistinctCriticalFiber_diffeomorph_opens_iff`), and containment of a
   strong `C^k` control ball inside any basic jet open neighborhood
   (`exists_strongCkControl_subset_jetBasicOpen`).
2. The multi-jet criticality locus `MultiCritFiberSet`, its closedness
   (`isClosed_multiCritFiberSet`), weak-Whitney continuity of 1-jet evaluation
   (`continuous_firstJetExt_manifoldWeakWhitney`), and openness of avoidance on compact tuple
   domains (`isOpen_avoidMultiCritFiber`).
3. The embedded submanifold structure (`isEmbeddedSubmanifold_multiJetStratum`) and codimension
   lower bound (`codim_multiJetStratum_gt`) for simultaneous corank-`k` common-value strata
   `multiJetStratum` inside `(Fin s → FirstJetSpace I F M)`.

## Main declarations

- `Papers.«arxiv-2301.01553».continuous_postcomp_whitneyCInf`
- `Papers.«arxiv-2301.01553».hasDistinctCriticalFiber_diffeomorph_opens_iff`
- `Papers.«arxiv-2301.01553».exists_strongCkControl_subset_jetBasicOpen`
- `Papers.«arxiv-2301.01553».MultiCritFiberSet`, `Papers.«arxiv-2301.01553».multiJetStratum`
- `Papers.«arxiv-2301.01553».isEmbeddedSubmanifold_multiJetStratum`,
  `Papers.«arxiv-2301.01553».codim_multiJetStratum_gt`
- `Papers.«arxiv-2301.01553».isOpen_avoidMultiCritFiber`
- `Papers.arxiv_2301_01553.extChartAt_firstJet_apply`: extended chart formula on
  `Manifold.FirstJetSpace`.

## Source correspondence

- `main.tex`:
  - Section 3, end of STEP 3 (multi-jet normal crossings avoidance infrastructure used in the
    final contradiction of Theorem 2.2).
-/

public section

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2301_01553

/-! ### Section 1: Jet postcomposition, Whitney continuity, and strong control -/

section PostcompAndStrong

private noncomputable def jetPostcomp
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace P] [ChartedSpace H' P]
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {IN : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    {r : ℕ} (φ : C^∞⟮I', P; IN, N⟯)
    (j : Manifold.JetSpace IM I' M P r) : Manifold.JetSpace IM IN M N r :=
  ⟨j.1, Quotient.lift (fun f : C^∞⟮IM, M; I', P⟯ ↦ Manifold.jetAt IM IN r j.1 (φ.comp f))
    (fun (f₁ f₂ : C^∞⟮IM, M; I', P⟯) (h : Manifold.HasSameJetAt IM I' r j.1 f₁ f₂) ↦
      Manifold.jetAt_eq_iff.mpr <| by
        change Manifold.HasSameJetAt IM IN r j.1 (⇑φ ∘ ⇑f₁) (⇑φ ∘ ⇑f₂)
        exact Manifold.HasSameJetAt.comp f₁.contMDiff f₂.contMDiff φ.contMDiff φ.contMDiff h
          (Manifold.hasSameJetAt_refl (IM := I') (IN := IN) r (f₁ j.1) φ))
    j.2⟩

private theorem jetPostcomp_jetExt
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace P] [ChartedSpace H' P]
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {IN : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    {r : ℕ} (φ : C^∞⟮I', P; IN, N⟯) (f : C^∞⟮IM, M; I', P⟯) (x : M) :
    jetPostcomp φ (Manifold.jetExt IM I' r f x) =
      Manifold.jetExt IM IN r (φ.comp f) x := rfl

private theorem continuous_jetPostcomp
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [T2Space P]
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    {r : ℕ} (φ : C^∞⟮I', P; IN, N⟯) :
    Continuous (jetPostcomp (IM := IM) (M := M) (r := r) φ) := by
  rw [continuous_iff_continuousAt]
  intro j₀
  obtain ⟨f₀, x₀, rfl⟩ := Manifold.jetExt_surjective j₀
  let e : OpenPartialHomeomorph M H := chartAt H x₀
  let eP : OpenPartialHomeomorph P H' := chartAt H' (f₀ x₀)
  let eN : OpenPartialHomeomorph N G := chartAt G (φ (f₀ x₀))
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M := IsManifold.chart_mem_maximalAtlas _
  have heP : eP ∈ IsManifold.maximalAtlas I' ∞ P := IsManifold.chart_mem_maximalAtlas _
  have heN : eN ∈ IsManifold.maximalAtlas IN ∞ N := IsManifold.chart_mem_maximalAtlas _
  let U_dom : Set (Manifold.JetSpace IM I' M P r) :=
    Manifold.jetChartDomain e eP ∩
      Manifold.jetTarget ⁻¹' (φ ⁻¹' eN.source)
  have hU_open : IsOpen U_dom :=
    (Manifold.isOpen_jetChartDomain he heP).inter
      (eN.open_source.preimage φ.contMDiff.continuous |>.preimage Manifold.continuous_jetTarget)
  have hj₀_mem : Manifold.jetExt IM I' r f₀ x₀ ∈ U_dom :=
    ⟨⟨mem_chart_source H x₀, mem_chart_source H' (f₀ x₀)⟩, mem_chart_source G (φ (f₀ x₀))⟩
  have hmaps : ∀ j ∈ U_dom,
      jetPostcomp (IM := IM) (r := r) φ j ∈ Manifold.jetChartDomain e eN := by
    intro j hj
    obtain ⟨f, x, rfl⟩ := Manifold.jetExt_surjective j
    rw [jetPostcomp_jetExt]
    exact ⟨hj.1.1, hj.2⟩
  let Φ : E' → F := eN.extend IN ∘ φ ∘ (eP.extend I').symm
  let lift : U_dom → Manifold.jetChartDomain (IM := IM) (IN := IN) (r := r) e eN :=
    fun j ↦ ⟨jetPostcomp φ j.1, hmaps j.1 j.2⟩
  let τ : Manifold.JetCoordSpace E E' r → Manifold.JetCoordSpace E F r := fun p ↦
    let y₀ : E' := p.2 0 Fin.elim0
    let pSeries : FormalMultilinearSeries ℝ E E' :=
      fun m ↦ if hm : m < r + 1 then p.2 ⟨m, hm⟩ else 0
    (p.1, fun m : Fin (r + 1) ↦ (ftaylorSeries ℝ Φ y₀).taylorComp pSeries m)
  have hcoord_eq : ∀ j : U_dom,
      Manifold.jetChartCoord he heN (lift j) =
        τ (Manifold.jetChartCoord he heP ⟨j.1, j.2.1⟩) := by
    rintro ⟨j, hj⟩
    obtain ⟨f, x, rfl⟩ := Manifold.jetExt_surjective j
    have hx : x ∈ e.source := hj.1.1
    have hfx : f x ∈ eP.source := hj.1.2
    have hφfx : φ (f x) ∈ eN.source := hj.2
    let Ψ : E → E' := eP.extend I' ∘ f ∘ (e.extend IM).symm
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ (e.extend IM x) :=
      Manifold.contDiffAt_writtenInExtend (f.contMDiff x) he hx heP hfx
    have hΦ_cd : ContDiffAt ℝ ∞ Φ (eP.extend I' (f x)) :=
      Manifold.contDiffAt_writtenInExtend (φ.contMDiff (f x)) heP hfx heN hφfx
    have h_ev : (eN.extend IN ∘ (φ.comp f) ∘ (e.extend IM).symm) =ᶠ[𝓝 (e.extend IM x)]
        Φ ∘ Ψ := by
      have hpre : (f ∘ (e.extend IM).symm) ⁻¹' eP.source ∈ 𝓝 (e.extend IM x) := by
        have hc : ContinuousAt (f ∘ (e.extend IM).symm) (e.extend IM x) :=
          f.contMDiff.continuous.continuousAt.comp_of_eq
            (e.continuousAt_extend_symm hx) (e.extend_left_inv hx)
        exact hc.preimage_mem_nhds (by
          rw [Function.comp_apply, e.extend_left_inv hx]
          exact eP.open_source.mem_nhds hfx)
      filter_upwards [hpre] with z hz
      have hzw : f ((e.extend IM).symm z) ∈ eP.source := hz
      simp only [Φ, Ψ, Function.comp_apply, ContMDiffMap.comp_apply]
      rw [eP.extend_left_inv hzw]
    have hΨx : Ψ (e.extend IM x) = eP.extend I' (f x) := by
      simp only [Ψ, Function.comp_apply, e.extend_left_inv hx]
    have hlift_eq : lift ⟨Manifold.jetExt IM I' r f x, hj⟩ =
        ⟨Manifold.jetExt IM IN r (φ.comp f) x,
          (jetPostcomp_jetExt φ f x) ▸ hmaps _ hj⟩ :=
      Subtype.ext (jetPostcomp_jetExt φ f x)
    refine Prod.ext (by simp [lift, τ, jetPostcomp_jetExt]) ?_
    funext m
    have hm_le : (m : ℕ) ≤ r := Nat.le_of_lt_succ m.2
    rw [hlift_eq, Manifold.jetChartCoord_jetExt_snd,
      (h_ev.iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_comp (hΨx.symm ▸ hΦ_cd) hΨ_cd (by simp), hΨx]
    change (ftaylorSeries ℝ Φ (eP.extend I' (f x))).taylorComp
        (ftaylorSeries ℝ Ψ (e.extend IM x)) m =
      (ftaylorSeries ℝ Φ ((Manifold.jetChartCoord he heP
          ⟨Manifold.jetExt IM I' r f x, hj.1⟩).2 0 Fin.elim0)).taylorComp
        (fun k ↦ if hk : k < r + 1 then
          (Manifold.jetChartCoord he heP ⟨Manifold.jetExt IM I' r f x, hj.1⟩).2 ⟨k, hk⟩
          else 0) m
    rw [Manifold.jetChartCoord_jetExt_zero_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hparts : (fun i : Fin c.length ↦ ftaylorSeries ℝ Ψ (e.extend IM x) (c.partSize i)) =
        fun i : Fin c.length ↦ if h : c.partSize i < r + 1 then
          (Manifold.jetChartCoord he heP ⟨Manifold.jetExt IM I' r f x, hj.1⟩).2 ⟨c.partSize i, h⟩
          else 0 := by
      funext i
      have hci : c.partSize i < r + 1 := Nat.lt_succ_of_le ((c.partSize_le i).trans hm_le)
      simp only [ftaylorSeries, hci, ↓reduceDIte, Manifold.jetChartCoord_jetExt_snd, Ψ]
    exact congrArg
      (c.compAlongOrderedFinpartition (ftaylorSeries ℝ Φ (eP.extend I' (f x)) c.length)) hparts
  have hτ_cont : ∀ j : U_dom,
      ContinuousAt τ (Manifold.jetChartCoord he heP ⟨j.1, j.2.1⟩) := by
    intro ⟨j, hj⟩
    obtain ⟨f, x, rfl⟩ := Manifold.jetExt_surjective j
    let p := Manifold.jetChartCoord he heP ⟨Manifold.jetExt IM I' r f x, hj.1⟩
    have hp_val : p.2 0 Fin.elim0 = eP.extend I' (f x) :=
      Manifold.jetChartCoord_jetExt_zero_apply he heP hj.1
    have hΦ_cd : ContDiffAt ℝ ∞ Φ (p.2 0 Fin.elim0) := by
      rw [hp_val]
      exact Manifold.contDiffAt_writtenInExtend (φ.contMDiff (f x)) heP hj.1.2 heN hj.2
    have hy_cont : ContinuousAt (fun q : Manifold.JetCoordSpace E E' r ↦ q.2 0 Fin.elim0) p :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) E' Fin.elim0).continuous.comp
        ((continuous_apply (0 : Fin (r + 1))).comp continuous_snd)).continuousAt
    refine continuousAt_fst.prodMk ?_
    rw [continuousAt_pi]
    intro m
    refine Filter.Tendsto.taylorComp (l := 𝓝 p) (m := (m : ℕ)) ?_ ?_
    · intro l _
      exact (hΦ_cd.continuousAt_iteratedFDeriv (k := l) (by simp)).tendsto.comp hy_cont.tendsto
    · intro l _ hlm
      have hlt : l < r + 1 := Nat.lt_succ_of_le (hlm.trans (Nat.le_of_lt_succ m.2))
      have hcont : ContinuousAt (fun q : Manifold.JetCoordSpace E E' r ↦ q.2 ⟨l, hlt⟩) p :=
        ((continuous_apply (⟨l, hlt⟩ : Fin (r + 1))).comp continuous_snd).continuousAt
      simpa only [hlt, ↓reduceDIte] using hcont.tendsto
  have hcoord_cont : Continuous (fun j : U_dom ↦ Manifold.jetChartCoord he heN (lift j)) := by
    rw [show (fun j : U_dom ↦ Manifold.jetChartCoord he heN (lift j)) =
        fun j : U_dom ↦ τ (Manifold.jetChartCoord he heP ⟨j.1, j.2.1⟩) from funext hcoord_eq]
    rw [continuous_iff_continuousAt]
    intro j
    have hchart_cont : Continuous (fun q : U_dom ↦ Manifold.jetChartCoord he heP ⟨q.1, q.2.1⟩) :=
      (Manifold.isEmbedding_jetChartCoord he heP).continuous.comp
        (Continuous.subtype_mk continuous_subtype_val _)
    exact ContinuousAt.comp (f := fun q : U_dom ↦ Manifold.jetChartCoord he heP ⟨q.1, q.2.1⟩)
      (hτ_cont j) hchart_cont.continuousAt
  have hlift_cont : Continuous lift :=
    (Manifold.isEmbedding_jetChartCoord he heN).continuous_iff.mpr hcoord_cont
  have hU_cont : ContinuousOn (jetPostcomp (IM := IM) (r := r) φ) U_dom :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hlift_cont)
  exact hU_cont.continuousAt (hU_open.mem_nhds hj₀_mem)

/-- Postcomposition by a smooth map `φ : C^∞⟮I', P; IN, N⟯` is continuous in the strong
Whitney $C^\infty$-topology. -/
theorem continuous_postcomp_whitneyCInf
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [T2Space P]
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    (φ : C^∞⟮I', P; IN, N⟯) :
    let _ := Manifold.whitneyCInfTopology (IM := IM) (IN := I') (M := M) (N := P)
    let _ := Manifold.whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
    Continuous (fun f : C^∞⟮IM, M; I', P⟯ ↦ φ.comp f) := by
  let _ := Manifold.whitneyCInfTopology (IM := IM) (IN := I') (M := M) (N := P)
  let _ := Manifold.whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N)
  refine continuous_def.mpr fun U hU ↦ ?_
  rw [Manifold.isOpen_whitneyCInf_iff]
  intro f₀ hf₀
  obtain ⟨k, O, hO, hφf₀, hOU⟩ := Manifold.mem_nhds_whitneyCInf_iff.mp (hU.mem_nhds hf₀)
  refine ⟨k, jetPostcomp (IM := IM) (r := k) φ ⁻¹' O,
    hO.preimage (continuous_jetPostcomp φ), fun x ↦ ?_, fun g hg ↦ hOU fun x ↦ ?_⟩
  · simpa only [Set.mem_preimage, jetPostcomp_jetExt] using hφf₀ x
  · simpa only [Set.mem_preimage, jetPostcomp_jetExt] using hg x

/-- Transport of `Manifold.HasDistinctCriticalFiber` through an open coordinate chart diffeomorphism
`ψ : V ≃ₘ^∞ ℝ^p` in the target manifold `N`. -/
theorem hasDistinctCriticalFiber_diffeomorph_opens_iff
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {IN : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    {p : ℕ} {V : TopologicalSpace.Opens N}
    (ψ : V ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin p))⟯ EuclideanSpace ℝ (Fin p))
    (f : M → EuclideanSpace ℝ (Fin p)) (d : ℕ) :
    Manifold.HasDistinctCriticalFiber IM IN (fun x ↦ ((ψ.symm (f x) : V) : N)) d ↔
      Manifold.HasDistinctCriticalFiber IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) f d := by
  have h1 :
      Manifold.HasDistinctCriticalFiber IM IN (Subtype.val ∘ (fun x ↦ ψ.symm (f x))) d ↔
        Manifold.HasDistinctCriticalFiber IM IN (fun x ↦ ψ.symm (f x)) d := by
    rcases eq_or_ne d 0 with rfl | hd
    · rw [Manifold.hasDistinctCriticalFiber_zero_iff, Manifold.hasDistinctCriticalFiber_zero_iff]
      exact ⟨fun _ ↦ ⟨ψ.symm 0⟩, fun ⟨v⟩ ↦ ⟨v.1⟩⟩
    · rw [Manifold.hasDistinctCriticalFiber_def, Manifold.hasDistinctCriticalFiber_def]
      constructor
      · rintro ⟨y, q, hq_inj, hq⟩
        have hyV : y ∈ V := by
          obtain ⟨-, rfl⟩ := hq ⟨0, Nat.pos_of_ne_zero hd⟩
          exact (ψ.symm (f (q ⟨0, Nat.pos_of_ne_zero hd⟩))).2
        refine ⟨⟨y, hyV⟩, q, hq_inj, fun i ↦ ⟨?_, Subtype.ext (hq i).2⟩⟩
        intro hreg
        apply (hq i).1
        rw [TauCeti.isRegularPoint_iff] at hreg ⊢
        have hmf : mfderiv IM IN (Subtype.val ∘ (fun x ↦ ψ.symm (f x))) (q i) =
            mfderiv IM IN (fun x ↦ ψ.symm (f x)) (q i) := by
          ext v
          exact TauCeti.Manifold.mfderiv_subtype_val_comp_apply v
        rwa [hmf]
      · rintro ⟨y, q, hq_inj, hq⟩
        refine ⟨y.1, q, hq_inj, fun i ↦ ⟨?_, congrArg Subtype.val (hq i).2⟩⟩
        intro hreg
        apply (hq i).1
        rw [TauCeti.isRegularPoint_iff] at hreg ⊢
        have hmf : mfderiv IM IN (Subtype.val ∘ (fun x ↦ ψ.symm (f x))) (q i) =
            mfderiv IM IN (fun x ↦ ψ.symm (f x)) (q i) := by
          ext v
          exact TauCeti.Manifold.mfderiv_subtype_val_comp_apply v
        rwa [← hmf]
  rw [show (fun x ↦ ((ψ.symm (f x) : V) : N)) = Subtype.val ∘ (fun x ↦ ψ.symm (f x)) from rfl, h1]
  exact ψ.symm.hasDistinctCriticalFiber_comp_iff (by simp) f d

/-- Every basic jet open neighborhood of a Euclidean-valued smooth map `f₀` contains a strong
`C^{k₀}` control ball `c.ball f₀` whose compact chart domains cover `M`. -/
theorem exists_strongCkControl_subset_jetBasicOpen
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M] {p : ℕ}
    (f₀ : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    {k₀ : ℕ} {O₀ : Set (Manifold.JetSpace IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) M
      (EuclideanSpace ℝ (Fin p)) k₀)}
    (hO₀ : IsOpen O₀)
    (hf₀ : f₀ ∈ Manifold.jetBasicOpen IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) k₀ O₀) :
    ∃ (c : ContMDiffMap.StrongCkControl IM M ∞),
      c.order = k₀ ∧
      (⋃ i : c.ι, (extChartAt IM (c.center i)).symm ''
        (Subtype.val '' (c.compact i : Set (extChartAt IM (c.center i)).target))) = Set.univ ∧
      ∀ f : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯,
        f ∈ c.ball f₀ → f ∈ Manifold.jetBasicOpen IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) k₀ O₀ := by
  let E_p := EuclideanSpace ℝ (Fin p)
  let I_p := 𝓘(ℝ, E_p)
  have : LocallyCompactSpace H := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨ι, center, K_cov, hlf, hcov⟩ :=
    TauCeti.exists_locallyFinite_compact_extChartAt_cover (I := IM) (M := M)
  let e' : OpenPartialHomeomorph E_p E_p := OpenPartialHomeomorph.refl E_p
  have he' : e' ∈ IsManifold.maximalAtlas I_p ∞ E_p := IsManifold.chart_mem_maximalAtlas (0 : E_p)
  have htol : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧
      ∀ f : C^∞⟮IM, M; I_p, E_p⟯,
        ContMDiffMap.chartCkSeminorm (center i) (K_cov i) k₀ (by simp) (f - f₀) < δ →
        ∀ z ∈ K_cov i, Manifold.jetExt IM I_p k₀ f ((extChartAt IM (center i)).symm z.1) ∈ O₀ := by
    intro i
    let x_c := center i
    let e : OpenPartialHomeomorph M H := chartAt H x_c
    have he : e ∈ IsManifold.maximalAtlas IM ∞ M := IsManifold.chart_mem_maximalAtlas x_c
    obtain ⟨W, hW_open, hW_eq⟩ := (Manifold.isOpen_jetSpace_iff.mp hO₀) e he e' he'
    let K_set : Set E := Subtype.val '' (K_cov i : Set (extChartAt IM x_c).target)
    have hK_compact : IsCompact K_set := (K_cov i).isCompact.image continuous_subtype_val
    have hK_sub : K_set ⊆ (extChartAt IM x_c).target := by
      rintro _ ⟨z, _, rfl⟩; exact z.2
    let J₀ : E → Manifold.JetCoordSpace E E_p k₀ := fun z ↦
      (z, fun m : Fin (k₀ + 1) ↦ iteratedFDeriv ℝ m (f₀ ∘ (extChartAt IM x_c).symm) z)
    have hJ₀_cont : ContinuousOn J₀ (extChartAt IM x_c).target := by
      refine continuousOn_id.prodMk (continuousOn_pi.mpr fun m ↦ ?_)
      have hcd : ContDiffOn ℝ ∞ (f₀ ∘ (extChartAt IM x_c).symm) (extChartAt IM x_c).target :=
        (f₀.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x_c)).contDiffOn
      have hcon := hcd.continuousOn_iteratedFDerivWithin (m := (m : ℕ)) (by simp)
        (uniqueDiffOn_extChartAt_target x_c)
      exact hcon.congr fun z hz ↦
        (iteratedFDerivWithin_of_isOpen (m : ℕ) (isOpen_extChartAt_target x_c) hz).symm
    have hJ₀_maps : ∀ z ∈ K_set, J₀ z ∈ W := by
      rintro z ⟨z', hz', rfl⟩
      have hx_src : (extChartAt IM x_c).symm z'.1 ∈ e.source := by
        rw [← extChartAt_source IM x_c]
        exact (extChartAt IM x_c).map_target z'.2
      have hj_dom : Manifold.jetExt IM I_p k₀ f₀ ((extChartAt IM x_c).symm z'.1) ∈
          Manifold.jetChartDomain e e' := ⟨hx_src, trivial⟩
      have hj_O₀ : (⟨Manifold.jetExt IM I_p k₀ f₀ ((extChartAt IM x_c).symm z'.1), hj_dom⟩ :
          Manifold.jetChartDomain (IM := IM) (IN := I_p) (r := k₀) e e') ∈
          ((↑) : Manifold.jetChartDomain e e' → Manifold.JetSpace IM I_p M E_p k₀) ⁻¹' O₀ :=
        hf₀ _
      rw [← hW_eq] at hj_O₀
      have hcoord_eq : Manifold.jetChartCoord he he'
          ⟨Manifold.jetExt IM I_p k₀ f₀ ((extChartAt IM x_c).symm z'.1), hj_dom⟩ = J₀ z'.1 := by
        rw [Manifold.jetChartCoord_jetExt]
        refine Prod.ext ?_ ?_
        · change extChartAt IM x_c ((extChartAt IM x_c).symm z'.1) = z'.1
          exact (extChartAt IM x_c).right_inv z'.2
        · funext m
          change iteratedFDeriv ℝ m (e'.extend I_p ∘ f₀ ∘ (e.extend IM).symm)
              (extChartAt IM x_c ((extChartAt IM x_c).symm z'.1)) =
            iteratedFDeriv ℝ m (f₀ ∘ (extChartAt IM x_c).symm) z'.1
          rw [(extChartAt IM x_c).right_inv z'.2]
          rfl
      rwa [Set.mem_preimage, hcoord_eq] at hj_O₀
    have himg_compact : IsCompact (J₀ '' K_set) :=
      hK_compact.image_of_continuousOn (hJ₀_cont.mono hK_sub)
    obtain ⟨δ, hδ_pos, hδ_thick⟩ := himg_compact.exists_thickening_subset_open hW_open
      (Set.image_subset_iff.mpr hJ₀_maps)
    refine ⟨δ, hδ_pos, fun f hf z hz ↦ ?_⟩
    have hx_src : (extChartAt IM x_c).symm z.1 ∈ e.source := by
      rw [← extChartAt_source IM x_c]
      exact (extChartAt IM x_c).map_target z.2
    have hj_dom : Manifold.jetExt IM I_p k₀ f ((extChartAt IM x_c).symm z.1) ∈
        Manifold.jetChartDomain e e' := ⟨hx_src, trivial⟩
    have hdist : dist (Manifold.jetChartCoord he he'
        ⟨Manifold.jetExt IM I_p k₀ f ((extChartAt IM x_c).symm z.1), hj_dom⟩) (J₀ z.1) < δ := by
      rw [Manifold.jetChartCoord_jetExt]
      have hfst : e.extend IM ((extChartAt IM x_c).symm z.1) = z.1 := by
        change extChartAt IM x_c ((extChartAt IM x_c).symm z.1) = z.1
        exact (extChartAt IM x_c).right_inv z.2
      rw [hfst, dist_eq_norm, Prod.norm_def]
      have hcoord_diff :
          ∀ m : Fin (k₀ + 1),
            ‖iteratedFDeriv ℝ m (e'.extend I_p ∘ f ∘ (e.extend IM).symm) z.1 -
              iteratedFDeriv ℝ m (f₀ ∘ (extChartAt IM x_c).symm) z.1‖ < δ := by
        intro m
        have hf_cd : ContDiffAt ℝ ∞ (f ∘ (extChartAt IM x_c).symm) z.1 :=
          ((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x_c)).contDiffOn.contDiffAt
            ((isOpen_extChartAt_target x_c).mem_nhds z.2))
        have hf₀_cd : ContDiffAt ℝ ∞ (f₀ ∘ (extChartAt IM x_c).symm) z.1 :=
          ((f₀.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x_c)).contDiffOn.contDiffAt
            ((isOpen_extChartAt_target x_c).mem_nhds z.2))
        have heq_f : e'.extend I_p ∘ f ∘ (e.extend IM).symm = f ∘ (extChartAt IM x_c).symm := rfl
        rw [heq_f, ← iteratedFDeriv_sub_apply (hf_cd.of_le (by simp)) (hf₀_cd.of_le (by simp))]
        have hsub_fn : ((f ∘ (extChartAt IM x_c).symm) - (f₀ ∘ (extChartAt IM x_c).symm)) =
            (f - f₀) ∘ (extChartAt IM x_c).symm := rfl
        rw [hsub_fn, ← iteratedFDerivWithin_of_isOpen (m : ℕ) (isOpen_extChartAt_target x_c) z.2]
        have hchart : ‖ContMDiffMap.chartIteratedFDeriv (f - f₀) x_c (m : ℕ) (by simp) z‖ < δ :=
          (ContMDiffMap.chartCkSeminorm_lt_iff x_c (K_cov i) k₀ (by simp) (f - f₀) hδ_pos).mp
            hf m (Nat.le_of_lt_succ m.2) z hz
        rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hchart
        exact hchart
      refine max_lt (by simpa [J₀] using hδ_pos) ?_
      change ‖(fun m : Fin (k₀ + 1) ↦
          iteratedFDeriv ℝ m (e'.extend I_p ∘ f ∘ (e.extend IM).symm) z.1) -
        (fun m : Fin (k₀ + 1) ↦
          iteratedFDeriv ℝ m (f₀ ∘ (extChartAt IM x_c).symm) z.1)‖ < δ
      rw [Pi.norm_def, ← Real.toNNReal_lt_toNNReal_iff hδ_pos, Real.toNNReal_coe]
      exact (Finset.sup_lt_iff (Real.toNNReal_pos.mpr hδ_pos)).mpr fun m _ ↦ by
        simpa [Real.lt_toNNReal_iff_coe_lt] using hcoord_diff m
    have hmem_W : Manifold.jetChartCoord he he'
        ⟨Manifold.jetExt IM I_p k₀ f ((extChartAt IM x_c).symm z.1), hj_dom⟩ ∈ W :=
      hδ_thick (Metric.mem_thickening_iff.mpr ⟨J₀ z.1, ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩, hdist⟩)
    have hmem_pre : (⟨Manifold.jetExt IM I_p k₀ f ((extChartAt IM x_c).symm z.1), hj_dom⟩ :
        Manifold.jetChartDomain (IM := IM) (IN := I_p) (r := k₀) e e') ∈
        ((↑) : Manifold.jetChartDomain e e' → Manifold.JetSpace IM I_p M E_p k₀) ⁻¹' O₀ := by
      rw [← hW_eq]
      exact hmem_W
    exact hmem_pre
  choose tol htol_pos htol_mem using htol
  let c : ContMDiffMap.StrongCkControl IM M ∞ :=
    { ι := ι
      center := center
      compact := K_cov
      order := k₀
      order_le := by simp
      tolerance := tol
      tolerance_pos := htol_pos
      locallyFinite := hlf }
  refine ⟨c, rfl, hcov, fun f hf x ↦ ?_⟩
  have hx_univ : x ∈ ⋃ i : ι, (extChartAt IM (center i)).symm ''
      (Subtype.val '' (K_cov i : Set (extChartAt IM (center i)).target)) :=
    hcov.symm ▸ Set.mem_univ x
  obtain ⟨i, z, ⟨z', hz', rfl⟩, rfl⟩ := Set.mem_iUnion.mp hx_univ
  exact htol_mem i f (ContMDiffMap.StrongCkControl.mem_ball.mp hf i) z' hz'

end PostcompAndStrong

/-! ### Section 2: Multi-jet criticality locus, embedded submanifold, and openness -/

section MultiJetStratum

/-- The locus of `(p + 1)`-tuples of 1-jets of maps `M → ℝ^p` whose linear parts are all
non-surjective and whose target values all coincide. -/
def MultiCritFiberSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] (p : ℕ) :
    Set (Fin (p + 1) → Manifold.FirstJetSpace IM (EuclideanSpace ℝ (Fin p)) M) :=
  { j | (∀ i : Fin (p + 1), ¬ Surjective (j i).2.2) ∧
        (∀ i₁ i₂ : Fin (p + 1), (j i₁).2.1 = (j i₂).2.1) }

/-- Defining membership characterization of `MultiCritFiberSet`. -/
theorem mem_multiCritFiberSet_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] {p : ℕ}
    {j : Fin (p + 1) → Manifold.FirstJetSpace IM (EuclideanSpace ℝ (Fin p)) M} :
    j ∈ MultiCritFiberSet IM p ↔
      (∀ i : Fin (p + 1), ¬ Surjective (j i).2.2) ∧
        (∀ i₁ i₂ : Fin (p + 1), (j i₁).2.1 = (j i₂).2.1) :=
  Iff.rfl

private theorem firstJetBundle_trivial_trivializationAt_fst
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : M} (p : Manifold.FirstJetSpace IM F M) :
    ((trivializationAt (F × (E →L[ℝ] F))
      (TauCeti.FirstJetBundle IM F (Bundle.Trivial M F)) i p).2).1 = p.2.1 := by
  rw [TauCeti.FirstJetBundle.trivializationAt_apply_snd]
  let v : F × (E →L[ℝ] F) := p.2
  change (TauCeti.FirstJetBundle.coordChange IM F (Bundle.Trivial M F) p.1 i p.1 v).1 = v.1
  rw [TauCeti.FirstJetBundle.coordChange_apply]
  simp

/-- Base set of the preferred trivialization of `TauCeti.FirstJetBundle` for the trivial bundle. -/
theorem trivializationAt_firstJet_baseSet
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x₀ : M) :
    (trivializationAt (F × (E →L[ℝ] F))
      (TauCeti.FirstJetBundle IM F (Bundle.Trivial M F)) x₀).baseSet =
      (chartAt H x₀).source := by
  change (TauCeti.firstJetBundleCore IM F (Bundle.Trivial M F)).baseSet
    ((TauCeti.firstJetBundleCore IM F (Bundle.Trivial M F)).indexAt x₀) = (chartAt H x₀).source
  rw [TauCeti.firstJetBundleCore_baseSet, TauCeti.firstJetBundleCore_indexAt]
  ext y; simp [TauCeti.FirstJetBundle.mem_baseSet_iff]

/-- Extended chart formula on `Manifold.FirstJetSpace`. -/
theorem extChartAt_firstJet_apply
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j₀ j : Manifold.FirstJetSpace IM F M) :
    extChartAt (IM.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j₀ j =
      (extChartAt IM j₀.1 ((trivializationAt (F × (E →L[ℝ] F))
          (TauCeti.FirstJetBundle IM F (Bundle.Trivial M F)) j₀.1 j).1),
       (trivializationAt (F × (E →L[ℝ] F))
          (TauCeti.FirstJetBundle IM F (Bundle.Trivial M F)) j₀.1 j).2) := by
  rw [FiberBundle.extChartAt]; rfl

private theorem extChartAt_firstJet_self
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Manifold.FirstJetSpace IM F M) :
    extChartAt (IM.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j j = (extChartAt IM j.1 j.1, (j.2.1, j.2.2)) := by
  rw [extChartAt_firstJet_apply]
  refine Prod.ext (by rw [Trivialization.coe_fst' _ (mem_baseSet_trivializationAt _ _ j.1)]) ?_
  rw [TauCeti.FirstJetBundle.trivializationAt_apply_snd]
  exact TauCeti.FirstJetBundle.coordChange_self_apply
    (TauCeti.FirstJetBundle.mem_baseSet_self F (Bundle.Trivial M F) j.1) j.2

private theorem extChartAt_firstJet_source_iff
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j₀ j : Manifold.FirstJetSpace IM F M) :
    j ∈ (extChartAt (IM.prod 𝓘(ℝ, F × (E →L[ℝ] F))) j₀).source ↔
      j.1 ∈ (chartAt H j₀.1).source := by
  have hbase := trivializationAt_firstJet_baseSet (IM := IM) (F := F) j₀.1
  rw [FiberBundle.extChartAt, PartialEquiv.trans_source]
  simp only [Trivialization.source_eq, hbase, PartialEquiv.prod_source, PartialEquiv.refl_source,
    extChartAt_source, mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  change (trivializationAt (F × (E →L[ℝ] F))
    (TauCeti.FirstJetBundle IM F (Bundle.Trivial M F)) j₀.1 j).1 ∈ (chartAt H j₀.1).source
  rwa [Trivialization.coe_fst' _ (hbase.symm ▸ h)]

/-- Characterization of non-surjectivity of a continuous linear map between finite-dimensional
spaces via `Manifold.linearCorank`. -/
theorem not_surjective_iff_linearCorank_mem
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) :
    ¬ Surjective L ↔
      Manifold.linearCorank L ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F) ∧
        (Module.finrank ℝ F ≤ Module.finrank ℝ E → 1 ≤ Manifold.linearCorank L) := by
  have hle_min : Manifold.linearCorank L ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F) := by
    rw [Manifold.linearCorank_def]
    exact Nat.sub_le _ _
  have hsurj_iff : Surjective L ↔
      Module.finrank ℝ (LinearMap.range L.toLinearMap) = Module.finrank ℝ F := by
    change Surjective L.toLinearMap ↔ _
    rw [← LinearMap.range_eq_top]
    constructor
    · intro h; rw [h, finrank_top]
    · intro h; exact Submodule.eq_top_of_finrank_eq h
  have hrange_le : Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤ Module.finrank ℝ F :=
    Submodule.finrank_le _
  refine ⟨fun hns ↦ ⟨hle_min, fun hFE ↦ ?_⟩, fun ⟨_, hge⟩ hsurj ↦ ?_⟩
  · have hlt : Module.finrank ℝ (LinearMap.range L.toLinearMap) < Module.finrank ℝ F :=
      lt_of_le_of_ne hrange_le fun heq ↦ hns (hsurj_iff.mpr heq)
    rw [Manifold.linearCorank_def, min_eq_right hFE]
    omega
  · have hFE : Module.finrank ℝ F ≤ Module.finrank ℝ E := by
      rw [← hsurj_iff.mp hsurj]
      exact LinearMap.finrank_range_le L.toLinearMap
    have h1 := hge hFE
    rw [Manifold.linearCorank_def, min_eq_right hFE, hsurj_iff.mp hsurj, Nat.sub_self] at h1
    omega

private theorem isClosed_setOf_not_surjective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsClosed { L : E →L[ℝ] F | ¬ Surjective L } := by
  have hsurj_open : IsOpen { L : E →L[ℝ] F | Surjective L } := by
    have heq : { L : E →L[ℝ] F | Surjective L } =
        { L : E →L[ℝ] F | (Module.finrank ℝ F : Cardinal) ≤
          (L : E →ₗ[ℝ] F).rank } := by
      ext L
      simp only [Set.mem_ofPred_eq]
      change Surjective L.toLinearMap ↔ _
      rw [← LinearMap.range_eq_top, LinearMap.rank, ← finrank_eq_rank, Nat.cast_le]
      exact ⟨fun h ↦ by rw [h, finrank_top],
        fun h ↦ Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)⟩
    rw [heq]
    exact isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F) (Module.finrank ℝ F)
  exact hsurj_open.isClosed_compl

/-- The multi-jet criticality locus `MultiCritFiberSet IM p` is closed. -/
theorem isClosed_multiCritFiberSet
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] (p : ℕ) :
    IsClosed (MultiCritFiberSet (M := M) IM p) := by
  let E_p := EuclideanSpace ℝ (Fin p)
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  have hval_cont : Continuous
      (fun j : Manifold.FirstJetSpace IM E_p M ↦ j.2.1) := by
    rw [continuous_iff_continuousAt]
    intro j₀
    let T := trivializationAt (E_p × (E →L[ℝ] E_p))
      (TauCeti.FirstJetBundle IM E_p (Bundle.Trivial M E_p)) j₀.1
    have hsrc : T.source ∈ 𝓝 j₀ := T.open_source.mem_nhds
      (by rw [Trivialization.mem_source, trivializationAt_firstJet_baseSet]
          exact mem_chart_source H j₀.1)
    have hev : (Prod.fst ∘ Prod.snd ∘ T) =ᶠ[𝓝 j₀]
        (fun j : Manifold.FirstJetSpace IM E_p M ↦ j.2.1) :=
      Filter.Eventually.of_forall fun j ↦ firstJetBundle_trivial_trivializationAt_fst j
    exact (continuousAt_fst.comp (continuousAt_snd.comp
      (T.continuousOn.continuousAt hsrc))).congr_of_eventuallyEq hev.symm
  have hcrit_closed : IsClosed
      { j : Manifold.FirstJetSpace IM E_p M | ¬ Surjective j.2.2 } := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro j₀ hj₀
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hj₀
    let T := trivializationAt (E_p × (E →L[ℝ] E_p))
      (TauCeti.FirstJetBundle IM E_p (Bundle.Trivial M E_p)) j₀.1
    have hbase := trivializationAt_firstJet_baseSet (IM := IM) (F := E_p) j₀.1
    have hsrc : T.source ∈ 𝓝 j₀ := T.open_source.mem_nhds
      (by rw [Trivialization.mem_source, hbase]; exact mem_chart_source H j₀.1)
    have hsurj_open : IsOpen { L : E →L[ℝ] E_p | Surjective L } := by
      rw [← isClosed_compl_iff]
      convert isClosed_setOf_not_surjective (E := E) (F := E_p)
    have hT_cont : ContinuousAt (fun j ↦ (T j).2.2) j₀ :=
      continuousAt_snd.comp (continuousAt_snd.comp (T.continuousOn.continuousAt hsrc))
    have hT_j₀ : (T j₀).2.2 ∈ { L : E →L[ℝ] E_p | Surjective L } := by
      rw [Set.mem_ofPred_eq]
      have hlin : (T j₀).2 = j₀.2 := by
        rw [TauCeti.FirstJetBundle.trivializationAt_apply_snd]
        let v : E_p × (E →L[ℝ] E_p) := j₀.2
        change TauCeti.FirstJetBundle.coordChange IM E_p (Bundle.Trivial M E_p)
          j₀.1 j₀.1 j₀.1 v = v
        exact TauCeti.FirstJetBundle.coordChange_self_apply
          (TauCeti.FirstJetBundle.mem_baseSet_self _ _ j₀.1) v
      rw [hlin]
      exact hj₀
    filter_upwards [hsrc, hT_cont.preimage_mem_nhds (hsurj_open.mem_nhds hT_j₀)]
      with j hj_src hj_surj
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    have hj_base : j.1 ∈ (chartAt H j₀.1).source := by
      rwa [Trivialization.mem_source, hbase] at hj_src
    have hcor : Manifold.linearCorank (T j).2.2 = Manifold.linearCorank j.2.2 :=
      Manifold.linearCorank_trivializationAt_snd hj_base
    by_contra hns
    have hcor_ns := (not_surjective_iff_linearCorank_mem j.2.2).mp hns
    rw [← hcor] at hcor_ns
    exact (not_surjective_iff_linearCorank_mem (T j).2.2).mpr hcor_ns hj_surj
  have hcrit_all : IsClosed { j : Fin (p + 1) → Manifold.FirstJetSpace IM E_p M |
      ∀ i : Fin (p + 1), ¬ Surjective (j i).2.2 } := by
    rw [show { j : Fin (p + 1) → Manifold.FirstJetSpace IM E_p M |
        ∀ i : Fin (p + 1), ¬ Surjective (j i).2.2 } =
        ⋂ i : Fin (p + 1), (fun j : Fin (p + 1) → Manifold.FirstJetSpace IM E_p M ↦ j i) ⁻¹'
          { u | ¬ Surjective u.2.2 } from by ext; simp]
    exact isClosed_iInter fun i ↦ hcrit_closed.preimage (continuous_apply i)
  have hdiag : IsClosed { j : Fin (p + 1) → Manifold.FirstJetSpace IM E_p M |
      ∀ i₁ i₂ : Fin (p + 1), (j i₁).2.1 = (j i₂).2.1 } := by
    rw [show { j : Fin (p + 1) → Manifold.FirstJetSpace IM E_p M |
        ∀ i₁ i₂ : Fin (p + 1), (j i₁).2.1 = (j i₂).2.1 } =
        ⋂ i₁ : Fin (p + 1), ⋂ i₂ : Fin (p + 1),
          { j | (j i₁).2.1 = (j i₂).2.1 } from by ext; simp]
    exact isClosed_iInter fun i₁ ↦ isClosed_iInter fun i₂ ↦
      isClosed_eq (hval_cont.comp (continuous_apply i₁)) (hval_cont.comp (continuous_apply i₂))
  exact hcrit_all.inter hdiag

/-- The multi-jet stratum of `s`-tuples of 1-jets of maps `M → F` with prescribed coranks `k i`
and equal target values. -/
def multiJetStratum
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℕ) (k : Fin s → ℕ) :
    Set (Fin s → Manifold.FirstJetSpace I F M) :=
  { j | (∀ i : Fin s, j i ∈ Manifold.firstJetCorankStratum I F (k i)) ∧
        (∀ i₁ i₂ : Fin s, (j i₁).2.1 = (j i₂).2.1) }

/-- Defining membership characterization of `multiJetStratum`. -/
theorem mem_multiJetStratum_iff
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℕ} {k : Fin s → ℕ} {j : Fin s → Manifold.FirstJetSpace I F M} :
    j ∈ multiJetStratum I s k ↔
      (∀ i : Fin s, j i ∈ Manifold.firstJetCorankStratum I F (k i)) ∧
        (∀ i₁ i₂ : Fin s, (j i₁).2.1 = (j i₂).2.1) :=
  Iff.rfl

/-- Dimension formula for the continuous linear map space `A →L[ℝ] B`. -/
private theorem finrank_continuousLinearMap_local {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Module.finrank ℝ (A →L[ℝ] B) = Module.finrank ℝ A * Module.finrank ℝ B := by
  rw [(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := A) (F' := B)).symm.finrank_eq,
    Module.finrank_linearMap]

/-- **Embedded submanifold structure of multi-jet corank-diagonal strata.** For `1 ≤ s` and
admissible coranks `k i ≤ min (finrank ℝ E) (finrank ℝ F)`, `multiJetStratum I s k` is a smooth
embedded submanifold of `Fin s → FirstJetSpace I F M` of dimension
`s * finrank ℝ E + finrank ℝ F + ∑ i, (finrank ℝ E * finrank ℝ F - corankCodim (k i))`. -/
theorem isEmbeddedSubmanifold_multiJetStratum
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s : ℕ} (hs : 1 ≤ s) {k : Fin s → ℕ}
    (hk : ∀ i, k i ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F)) :
    let _ : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    Manifold.IsEmbeddedSubmanifold
      (ModelWithCorners.pi fun _ : Fin s ↦ I.prod 𝓘(ℝ, F × (E →L[ℝ] F))) ∞
      (s * Module.finrank ℝ E + Module.finrank ℝ F +
        ∑ i : Fin s, (Module.finrank ℝ E * Module.finrank ℝ F -
          Manifold.corankCodim (Module.finrank ℝ E) (Module.finrank ℝ F) (k i)))
      (multiJetStratum (M := M) (F := F) I s k) := by
  dsimp only
  let _ : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let IJet := I.prod 𝓘(ℝ, F × (E →L[ℝ] F))
  let IPi := ModelWithCorners.pi fun _ : Fin s ↦ IJet
  let c : Fin s → ℕ := fun i ↦ Manifold.corankCodim (Module.finrank ℝ E) (Module.finrank ℝ F) (k i)
  let dLin : Fin s → ℕ := fun i ↦ Module.finrank ℝ E * Module.finrank ℝ F - c i
  have hc_le : ∀ i, c i ≤ Module.finrank ℝ E * Module.finrank ℝ F :=
    fun i ↦ Manifold.corankCodim_le_mul (hk i)
  let F_Z := (Fin s → E) × F × (∀ i : Fin s, Fin (dLin i) → ℝ)
  let G_Z := (Fin (s - 1) → F) × (∀ i : Fin s, Fin (c i) → ℝ)
  have hF_dim : Module.finrank ℝ F_Z =
      s * Module.finrank ℝ E + Module.finrank ℝ F + ∑ i : Fin s, dLin i := by
    simp [F_Z, Module.finrank_prod, Module.finrank_pi_fintype]
    ring
  have hG_dim : Module.finrank ℝ G_Z = (s - 1) * Module.finrank ℝ F + ∑ i : Fin s, c i := by
    simp [G_Z, Module.finrank_prod, Module.finrank_pi_fintype]
  have hsum_dc : ∑ i : Fin s, (dLin i + c i) = s * (Module.finrank ℝ E * Module.finrank ℝ F) := by
    calc ∑ i : Fin s, (dLin i + c i)
        = ∑ _i : Fin s, (Module.finrank ℝ E * Module.finrank ℝ F) :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hc_le i)
      _ = s * (Module.finrank ℝ E * Module.finrank ℝ F) := by simp
  have hFG_dim : Module.finrank ℝ F_Z + Module.finrank ℝ G_Z =
      Module.finrank ℝ (Fin s → E × (F × (E →L[ℝ] F))) := by
    rw [hF_dim, hG_dim, Module.finrank_pi_fintype]
    simp only [Module.finrank_prod, finrank_continuousLinearMap_local, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hs_eq : 1 + (s - 1) = s := by omega
    calc s * Module.finrank ℝ E + Module.finrank ℝ F + ∑ i : Fin s, dLin i +
          ((s - 1) * Module.finrank ℝ F + ∑ i : Fin s, c i)
        = s * Module.finrank ℝ E + (1 + (s - 1)) * Module.finrank ℝ F +
            (∑ i : Fin s, dLin i + ∑ i : Fin s, c i) := by ring
      _ = s * Module.finrank ℝ E + s * Module.finrank ℝ F + ∑ i : Fin s, (dLin i + c i) := by
            rw [hs_eq, Finset.sum_add_distrib]
      _ = s * (Module.finrank ℝ E + (Module.finrank ℝ F +
            Module.finrank ℝ E * Module.finrank ℝ F)) := by
            rw [hsum_dc]; ring
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := F_Z) (G := G_Z) hF_dim hFG_dim
    fun (j₀ : Fin s → Manifold.FirstJetSpace I F M) hj₀ ↦ ?_
  have hs0 : 0 < s := hs
  have heLin_all : ∀ i : Fin s,
      ∃ eLin : OpenPartialHomeomorph (E →L[ℝ] F) ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)),
        (j₀ i).2.2 ∈ eLin.source ∧
        TauCeti.IsSliceChart eLin (Set.univ ×ˢ ({0} : Set (Fin (c i) → ℝ)))
          (Manifold.linearCorankStratum E F (k i)) ∧
        ContMDiffOn 𝓘(ℝ, E →L[ℝ] F) 𝓘(ℝ, (Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)) ∞
          eLin eLin.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)) 𝓘(ℝ, E →L[ℝ] F) ∞
          eLin.symm eLin.target := by
    intro i
    have hsub := Manifold.isEmbeddedSubmanifold_linearCorankStratum (E := E) (F := F) ∞ (hk i)
    have hmem : (j₀ i).2.2 ∈ Manifold.linearCorankStratum E F (k i) :=
      Manifold.mem_linearCorankStratum_iff.2 (Manifold.mem_firstJetCorankStratum_iff.1 (hj₀.1 i))
    have hc_eq : Module.finrank ℝ (E →L[ℝ] F) - dLin i = c i := by
      rw [finrank_continuousLinearMap_local]
      dsimp only [dLin]
      have := hc_le i
      omega
    obtain ⟨eLin, hsrc, hslice, he_sm, he_symm⟩ :=
      ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 hsub).2 (j₀ i).2.2 hmem
    let Ψ : (Fin (Module.finrank ℝ (E →L[ℝ] F) - dLin i) → ℝ) ≃L[ℝ] (Fin (c i) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hc_eq])
    let Φ : (Fin (dLin i) → ℝ) ≃L[ℝ] (Fin (dLin i) → ℝ) := ContinuousLinearEquiv.refl ℝ _
    let L := Φ.prodCongr Ψ
    refine ⟨eLin.transHomeomorph L.toHomeomorph, hsrc, ?_, ?_, ?_⟩
    · refine TauCeti.isSliceChart_iff.2 fun A hA ↦ ?_
      rw [OpenPartialHomeomorph.transHomeomorph_source] at hA
      rw [hslice.mem_iff hA]
      simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, mem_prod,
        mem_univ, mem_singleton_iff, true_and]
      change (eLin A).2 = 0 ↔ Ψ (eLin A).2 = 0
      rw [map_eq_zero_iff Ψ Ψ.injective]
    · rw [OpenPartialHomeomorph.transHomeomorph_source]
      have hfun : ⇑(eLin.transHomeomorph L.toHomeomorph) = L ∘ eLin := rfl
      rw [hfun]
      exact L.contDiff.contMDiff.comp_contMDiffOn he_sm
    · have hfun : ⇑(eLin.transHomeomorph L.toHomeomorph).symm = eLin.symm ∘ L.symm := rfl
      rw [hfun]
      exact he_symm.comp L.symm.contDiff.contMDiff.contMDiffOn fun w hw ↦ by
        simpa [L] using hw
  choose eLin heLin_src hsliceLin heLin_sm heLin_symm using heLin_all
  let φ : Fin s → OpenPartialHomeomorph (Manifold.FirstJetSpace I F M) (E × (F × (E →L[ℝ] F))) :=
    fun i ↦ (chartAt (ModelProd H (F × (E →L[ℝ] F))) (j₀ i)).transHomeomorph IJet.toHomeomorph
  let prodChart : ∀ i : Fin s, OpenPartialHomeomorph (E × (F × (E →L[ℝ] F)))
      (E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) :=
    fun i ↦ (OpenPartialHomeomorph.refl E).prod ((OpenPartialHomeomorph.refl F).prod (eLin i))
  let compChart : ∀ i : Fin s, OpenPartialHomeomorph (Manifold.FirstJetSpace I F M)
      (E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) :=
    fun i ↦ (φ i).trans (prodChart i)
  let π_chart : OpenPartialHomeomorph (Fin s → Manifold.FirstJetSpace I F M)
      (∀ i : Fin s, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) :=
    OpenPartialHomeomorph.pi compChart
  let permLin : (∀ i : Fin s, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) ≃ₗ[ℝ] (F_Z × G_Z) :=
    { toFun := fun v ↦
        ((fun i ↦ (v i).1, (v ⟨0, hs0⟩).2.1, fun i ↦ (v i).2.2.1),
         (fun m : Fin (s - 1) ↦ (v ⟨m.1 + 1, by omega⟩).2.1 - (v ⟨0, hs0⟩).2.1,
          fun i ↦ (v i).2.2.2))
      invFun := fun q i ↦
        ((q.1.1 i),
         (if h : i.1 = 0 then q.1.2.1 else q.1.2.1 + q.2.1 ⟨i.1 - 1, by omega⟩,
          (q.1.2.2 i, q.2.2 i)))
      left_inv := fun v ↦ by
        funext i
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
        dsimp only
        split_ifs with hi
        · rw [show i = ⟨0, hs0⟩ from Fin.ext hi]
        · have hi_lt : i.1 < s := i.2
          have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
          rw [hi_eq, add_sub_cancel]
      right_inv := fun ⟨⟨x, y₀, u⟩, ⟨dy, w⟩⟩ ↦ by
        refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext ?_ rfl)
        · simp
        · funext m
          simp
      map_add' := fun v w ↦ by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext ?_ rfl)
        funext m
        change (v ⟨m.1 + 1, by omega⟩).2.1 + (w ⟨m.1 + 1, by omega⟩).2.1 -
            ((v ⟨0, hs0⟩).2.1 + (w ⟨0, hs0⟩).2.1) =
          ((v ⟨m.1 + 1, by omega⟩).2.1 - (v ⟨0, hs0⟩).2.1) +
            ((w ⟨m.1 + 1, by omega⟩).2.1 - (w ⟨0, hs0⟩).2.1)
        abel
      map_smul' := fun r v ↦ by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext ?_ rfl)
        funext m
        change r • (v ⟨m.1 + 1, by omega⟩).2.1 - r • (v ⟨0, hs0⟩).2.1 =
          r • ((v ⟨m.1 + 1, by omega⟩).2.1 - (v ⟨0, hs0⟩).2.1)
        rw [smul_sub] }
  let perm : (∀ i : Fin s, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) ≃L[ℝ] (F_Z × G_Z) :=
    permLin.toContinuousLinearEquiv
  have hφ_src : ∀ i, (φ i).source = (extChartAt IJet (j₀ i)).source := fun i ↦ by
    rw [OpenPartialHomeomorph.transHomeomorph_source, extChartAt_source]
  have hφ_tgt : ∀ i, (φ i).target = (extChartAt IJet (j₀ i)).target := fun i ↦ by
    ext w
    rw [extChartAt_target, IJet.range_eq_univ]
    simp [φ]
  have hcomp_src : ∀ i, (compChart i).source =
      (extChartAt IJet (j₀ i)).source ∩ (φ i) ⁻¹' (Set.univ ×ˢ (Set.univ ×ˢ (eLin i).source)) :=
    fun i ↦ by
    rw [OpenPartialHomeomorph.trans_source, hφ_src i]
    rfl
  let e_tot := π_chart.transHomeomorph perm.toHomeomorph
  have hj₀_e : j₀ ∈ e_tot.source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.pi_toPartialHomeomorph,
      PartialEquiv.pi_source]
    intro i _
    change j₀ i ∈ (compChart i).source
    rw [hcomp_src i]
    refine ⟨mem_extChartAt_source (j₀ i), ?_⟩
    change extChartAt IJet (j₀ i) (j₀ i) ∈ Set.univ ×ˢ (Set.univ ×ˢ (eLin i).source)
    rw [extChartAt_firstJet_self (j₀ i)]
    exact ⟨trivial, trivial, heLin_src i⟩
  have hslice : TauCeti.IsSliceChart e_tot (Set.univ ×ˢ ({0} : Set G_Z))
      (multiJetStratum I s k) := by
    refine TauCeti.isSliceChart_iff.2 fun j hj ↦ ?_
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.pi_toPartialHomeomorph,
      PartialEquiv.pi_source] at hj
    have hj_comp : ∀ i, j i ∈ (compChart i).source := fun i ↦ hj i (mem_univ i)
    have hj_base : ∀ i, (j i).1 ∈ (chartAt H (j₀ i).1).source := fun i ↦ by
      have hi := hj_comp i
      rw [hcomp_src i] at hi
      exact (extChartAt_firstJet_source_iff (j₀ i) (j i)).1 hi.1
    have hφ_fst : ∀ i, (φ i (j i)).2.1 = (j i).2.1 := fun i ↦ by
      change (extChartAt IJet (j₀ i) (j i)).2.1 = (j i).2.1
      rw [extChartAt_firstJet_apply]
      exact firstJetBundle_trivial_trivializationAt_fst (j i)
    have hφ_snd : ∀ i, (φ i (j i)).2.2 =
        ((trivializationAt (F × (E →L[ℝ] F))
          (TauCeti.FirstJetBundle I F (Bundle.Trivial M F)) (j₀ i).1 (j i)).2).2 := fun i ↦ by
      change (extChartAt IJet (j₀ i) (j i)).2.2 = _
      rw [extChartAt_firstJet_apply]
    have hlin_mem : ∀ i, (φ i (j i)).2.2 ∈ (eLin i).source := fun i ↦ by
      have hi := hj_comp i
      rw [hcomp_src i] at hi
      exact hi.2.2.2
    change ((∀ i, j i ∈ Manifold.firstJetCorankStratum I F (k i)) ∧
        ∀ i₁ i₂, (j i₁).2.1 = (j i₂).2.1) ↔
      e_tot j ∈ Set.univ ×ˢ ({0} : Set G_Z)
    have he2 : (e_tot j).2 =
        (fun m : Fin (s - 1) ↦ (j ⟨m.1 + 1, by omega⟩).2.1 - (j ⟨0, hs0⟩).2.1,
         fun i ↦ (eLin i ((φ i (j i)).2.2)).2) := by
      refine Prod.ext ?_ ?_
      · funext m
        change (compChart ⟨m.1 + 1, by omega⟩ (j ⟨m.1 + 1, by omega⟩)).2.1 -
            (compChart ⟨0, hs0⟩ (j ⟨0, hs0⟩)).2.1 = _
        change (φ ⟨m.1 + 1, by omega⟩ (j ⟨m.1 + 1, by omega⟩)).2.1 -
            (φ ⟨0, hs0⟩ (j ⟨0, hs0⟩)).2.1 = _
        rw [hφ_fst, hφ_fst]
      · funext i
        rfl
    rw [mem_prod, mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, he2]
    simp only [mem_univ, true_and, funext_iff, Pi.zero_apply, sub_eq_zero]
    constructor
    · rintro ⟨hcor, hval⟩
      refine ⟨fun m ↦ hval _ _, fun i x ↦ ?_⟩
      have hi := (Manifold.mem_firstJetCorankStratum_iff_trivializationAt (hj_base i)).1 (hcor i)
      rw [← hφ_snd i, (hsliceLin i).mem_iff (hlin_mem i)] at hi
      exact congrFun (Set.mem_singleton_iff.mp hi.2) x
    · rintro ⟨hval, hcor⟩
      refine ⟨fun i ↦ ?_, fun i₁ i₂ ↦ ?_⟩
      · rw [Manifold.mem_firstJetCorankStratum_iff_trivializationAt (hj_base i), ← hφ_snd i,
          (hsliceLin i).mem_iff (hlin_mem i)]
        exact ⟨trivial, Set.mem_singleton_iff.mpr (funext (hcor i))⟩
      · have hall : ∀ m : Fin s, (j m).2.1 = (j ⟨0, hs0⟩).2.1 := fun m ↦ by
          by_cases hm : m.1 = 0
          · rw [show m = ⟨0, hs0⟩ from Fin.ext hm]
          · have hm_lt : m.1 < s := m.2
            have hm' : (⟨m.1 - 1 + 1, by omega⟩ : Fin s) = m := Fin.ext (by dsimp; omega)
            have hstep := hval ⟨m.1 - 1, by omega⟩
            rwa [hm'] at hstep
        rw [hall i₁, hall i₂]
  have hcomp_sm : ∀ i, ContMDiffOn IJet
      𝓘(ℝ, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) ∞
      (compChart i) (compChart i).source := fun i ↦ by
    have hφ_sm : ContMDiffOn IJet 𝓘(ℝ, E × (F × (E →L[ℝ] F))) ∞ (φ i) (φ i).source := by
      rw [hφ_src i, extChartAt_source]
      exact contMDiffOn_extChartAt (I := IJet) (x := j₀ i)
    have hprod_sm : ContMDiffOn 𝓘(ℝ, E × (F × (E →L[ℝ] F)))
        𝓘(ℝ, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) ∞
        (prodChart i) (prodChart i).source :=
      contMDiffOn_iff_contDiffOn.2 <| contDiff_fst.contDiffOn.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk ((contMDiffOn_iff_contDiffOn.1
          (heLin_sm i)).comp (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hp ↦ hp.2.2))
    exact hprod_sm.comp (hφ_sm.mono fun _ h ↦ h.1) fun _ h ↦ h.2
  have hcomp_symm : ∀ i, ContMDiffOn
      𝓘(ℝ, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) IJet ∞
      (compChart i).symm (compChart i).target := fun i ↦ by
    have hφ_symm : ContMDiffOn 𝓘(ℝ, E × (F × (E →L[ℝ] F))) IJet ∞ (φ i).symm (φ i).target := by
      rw [hφ_tgt i]
      exact contMDiffOn_extChartAt_symm (I := IJet) (x := j₀ i)
    have hprod_symm : ContMDiffOn 𝓘(ℝ, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ))))
        𝓘(ℝ, E × (F × (E →L[ℝ] F))) ∞ (prodChart i).symm (prodChart i).target :=
      contMDiffOn_iff_contDiffOn.2 <| contDiff_fst.contDiffOn.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk ((contMDiffOn_iff_contDiffOn.1
          (heLin_symm i)).comp (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hp ↦ hp.2.2))
    exact hφ_symm.comp (hprod_symm.mono fun _ h ↦ h.1) fun _ h ↦ h.2
  have hπ_sm : ContMDiffOn IPi
      𝓘(ℝ, ∀ i : Fin s, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) ∞
      π_chart π_chart.source := by
    rw [contMDiffOn_pi_module_iff]
    intro i
    refine (hcomp_sm i).comp (contMDiffOn_apply (i := i)) fun z hz ↦ ?_
    rw [OpenPartialHomeomorph.pi_toPartialHomeomorph, PartialEquiv.pi_source] at hz
    exact hz i (mem_univ i)
  have hπ_symm : ContMDiffOn
      𝓘(ℝ, ∀ i : Fin s, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) IPi ∞
      π_chart.symm π_chart.target := by
    rw [contMDiffOn_pi_iff]
    intro i
    have hproj : ContMDiff
        𝓘(ℝ, ∀ i : Fin s, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ))))
        𝓘(ℝ, E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) ∞
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin s)
          (φ := fun i : Fin s ↦ E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) i) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin s)
        (φ := fun i : Fin s ↦ E × (F × ((Fin (dLin i) → ℝ) × (Fin (c i) → ℝ)))) i
        ).contDiff.contMDiff
    refine (hcomp_symm i).comp hproj.contMDiffOn fun w hw ↦ ?_
    rw [OpenPartialHomeomorph.pi_toPartialHomeomorph, PartialEquiv.pi_target] at hw
    exact hw i (mem_univ i)
  refine ⟨e_tot, hj₀_e, hslice, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_source]
    have hfun : ⇑e_tot = perm ∘ π_chart := rfl
    rw [hfun]
    exact perm.contDiff.contMDiff.comp_contMDiffOn hπ_sm
  · have hfun : ⇑e_tot.symm = π_chart.symm ∘ perm.symm := rfl
    rw [hfun]
    exact hπ_symm.comp perm.symm.contDiff.contMDiff.contMDiffOn fun w hw ↦ by
      simpa [e_tot] using hw

/-- Strictly supercritical codimension bound for `(p + 1)`-fold critical multi-jet strata. -/
theorem codim_multiJetStratum_gt
    (n p : ℕ) (k : Fin (p + 1) → ℕ)
    (hk_pos : p ≤ n → ∀ i, 1 ≤ k i) :
    (p + 1) * n <
      p * p + ∑ i : Fin (p + 1), Manifold.corankCodim n p (k i) := by
  by_cases hpn : p ≤ n
  · have hterm : ∀ i : Fin (p + 1), n - p + 1 ≤ Manifold.corankCodim n p (k i) := by
      intro i
      have hk1 : 1 ≤ k i := hk_pos hpn i
      rw [Manifold.corankCodim_def, min_eq_right hpn, Nat.sub_self, zero_add]
      have h1 : n - p + 1 ≤ n - p + k i := by omega
      calc n - p + 1 = (n - p + 1) * 1 := (mul_one _).symm
        _ ≤ (n - p + k i) * k i := Nat.mul_le_mul h1 hk1
    have hsum : (p + 1) * (n - p + 1) ≤ ∑ i : Fin (p + 1), Manifold.corankCodim n p (k i) := by
      calc (p + 1) * (n - p + 1)
          = ∑ _i : Fin (p + 1), (n - p + 1) := by simp
        _ ≤ ∑ i : Fin (p + 1), Manifold.corankCodim n p (k i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    have halg : (p + 1) * n + 1 = p * p + (p + 1) * (n - p + 1) := by
      zify [hpn]
      ring
    omega
  · have hnp : n + 1 ≤ p := by omega
    have hlt : (p + 1) * n < p * p := by
      nlinarith
    omega

section WeakWhitneyContinuity

open scoped TauCeti.ManifoldWeakWhitney

private theorem continuous_firstJetExt_manifoldWeakWhitney
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun q : C^∞⟮IM, M; 𝓘(ℝ, F), F⟯ × M ↦ Manifold.firstJetExt IM F q.1 q.2) := by
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  have : LocallyCompactSpace E := inferInstance
  rw [continuous_iff_continuousAt]
  rintro ⟨f₀, x₀⟩
  let T := trivializationAt (F × (E →L[ℝ] F))
    (TauCeti.FirstJetBundle IM F (Bundle.Trivial M F)) x₀
  have hsrc : ∀ q : C^∞⟮IM, M; 𝓘(ℝ, F), F⟯ × M,
      q.2 ∈ (chartAt H x₀).source →
      Manifold.firstJetExt IM F q.1 q.2 ∈ T.source := fun q hq ↦ by
    rw [Trivialization.mem_source, trivializationAt_firstJet_baseSet, Manifold.firstJetExt_proj]
    exact hq
  have htriv_eq : ∀ q : C^∞⟮IM, M; 𝓘(ℝ, F), F⟯ × M,
      q.2 ∈ (chartAt H x₀).source →
      T (Manifold.firstJetExt IM F q.1 q.2) =
        (q.2, (q.1 q.2, continuousMultilinearCurryFin1 ℝ E F
          (iteratedFDerivWithin ℝ 1 (extChartAt 𝓘(ℝ, F) (0 : F) ∘ q.1 ∘ (extChartAt IM x₀).symm)
            (extChartAt IM x₀).target (extChartAt IM x₀ q.2)))) := by
    intro q hq
    refine Prod.ext (by rw [T.coe_fst (hsrc q hq), Manifold.firstJetExt_proj]) ?_
    rw [Manifold.trivializationAt_firstJetExt_boundaryless
      (q.1.contMDiff.mdifferentiableAt (by simp)) hq]
    refine Prod.ext rfl ?_
    ext v
    have heq_rep : extChartAt 𝓘(ℝ, F) (0 : F) ∘ q.1 ∘ (extChartAt IM x₀).symm =
        q.1 ∘ (extChartAt IM x₀).symm := by
      ext z; simp
    rw [heq_rep, iteratedFDerivWithin_of_isOpen 1 (isOpen_extChartAt_target x₀)
        ((extChartAt IM x₀).map_source (by rwa [extChartAt_source])),
      continuousMultilinearCurryFin1_apply]
    exact (iteratedFDeriv_one_apply (fun _ : Fin 1 ↦ v)).symm
  have hval_tend : Tendsto (fun q : C^∞⟮IM, M; 𝓘(ℝ, F), F⟯ × M ↦ q.1 q.2)
      (𝓝 (f₀, x₀)) (𝓝 (f₀ x₀)) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney.continuousAt
  have hchart_tend : Tendsto (fun q : C^∞⟮IM, M; 𝓘(ℝ, F), F⟯ × M ↦
      (q.1, extChartAt IM x₀ q.2)) (𝓝 (f₀, x₀))
      (𝓝 f₀ ×ˢ 𝓝[(extChartAt IM x₀).target] (extChartAt IM x₀ x₀)) := by
    rw [nhds_prod_eq]
    refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact (continuousAt_extChartAt x₀).tendsto.comp tendsto_snd
    · exact tendsto_snd.eventually
        (eventually_of_mem (extChartAt_source_mem_nhds x₀) fun _ h ↦
          (extChartAt IM x₀).map_source h)
  have hder_tend : Tendsto (fun q : C^∞⟮IM, M; 𝓘(ℝ, F), F⟯ × M ↦
      continuousMultilinearCurryFin1 ℝ E F
        (iteratedFDerivWithin ℝ 1 (extChartAt 𝓘(ℝ, F) (0 : F) ∘ q.1 ∘ (extChartAt IM x₀).symm)
          (extChartAt IM x₀).target (extChartAt IM x₀ q.2)))
      (𝓝 (f₀, x₀))
      (𝓝 (continuousMultilinearCurryFin1 ℝ E F
        (iteratedFDerivWithin ℝ 1 (extChartAt 𝓘(ℝ, F) (0 : F) ∘ f₀ ∘ (extChartAt IM x₀).symm)
          (extChartAt IM x₀).target (extChartAt IM x₀ x₀)))) := by
    have ht := (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt (f₀ := f₀) (x := x₀)
      (y := (0 : F)) (mem_extChartAt_target x₀) (by simp) (m := 1) (by simp)).comp hchart_tend
    exact ((continuousMultilinearCurryFin1 ℝ E F).continuous.tendsto _).comp ht
  let T_oph := T.toOpenPartialHomeomorph
  have hT_tend : Tendsto (fun q : C^∞⟮IM, M; 𝓘(ℝ, F), F⟯ × M ↦
      T_oph (Manifold.firstJetExt IM F q.1 q.2))
      (𝓝 (f₀, x₀)) (𝓝 (T_oph (Manifold.firstJetExt IM F f₀ x₀))) := by
    have hprod := continuous_snd.continuousAt.tendsto.prodMk_nhds (hval_tend.prodMk_nhds hder_tend)
    rw [← htriv_eq (f₀, x₀) (mem_chart_source H x₀)] at hprod
    refine hprod.congr' ?_
    filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
      |> continuous_snd.continuousAt.preimage_mem_nhds] with q hq
    exact (htriv_eq q hq).symm
  have hsymm_cont : ContinuousAt T_oph.symm (T_oph (Manifold.firstJetExt IM F f₀ x₀)) := by
    refine T_oph.continuousOn_symm.continuousAt (T_oph.open_target.mem_nhds ?_)
    exact T_oph.map_source (hsrc (f₀, x₀) (mem_chart_source H x₀))
  have hfinal := hsymm_cont.tendsto.comp hT_tend
  rw [Function.comp_def, T_oph.left_inv (hsrc (f₀, x₀) (mem_chart_source H x₀))] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
    |> continuous_snd.continuousAt.preimage_mem_nhds] with q hq
  exact T_oph.left_inv (hsrc q hq)

/-- Avoiding `MultiCritFiberSet IM p` on a compact subset `C ⊆ (Fin (p + 1) → M)` is open in the
weak Whitney topology on `C^∞(M, ℝ^p)`. -/
theorem isOpen_avoidMultiCritFiber
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] {p : ℕ}
    {C : Set (Fin (p + 1) → M)} (hC : IsCompact C) :
    IsOpen { g : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯ |
      ∀ x ∈ C, (fun i : Fin (p + 1) ↦ Manifold.firstJetExt IM (EuclideanSpace ℝ (Fin p)) g (x i)) ∉
        MultiCritFiberSet IM p } := by
  let E_p := EuclideanSpace ℝ (Fin p)
  let Γ_jet : C^∞⟮IM, M; 𝓘(ℝ, E_p), E_p⟯ × (Fin (p + 1) → M) →
      (Fin (p + 1) → Manifold.FirstJetSpace IM E_p M) :=
    fun q i ↦ Manifold.firstJetExt IM E_p q.1 (q.2 i)
  have hΓ_cont : Continuous Γ_jet :=
    continuous_pi fun i : Fin (p + 1) ↦
      (continuous_firstJetExt_manifoldWeakWhitney (IM := IM) (M := M) (F := E_p)).comp
        (continuous_fst.prodMk
          ((continuous_apply i : Continuous (fun x : Fin (p + 1) → M ↦ x i)).comp continuous_snd))
  have hopen_pre : IsOpen (Γ_jet ⁻¹' (MultiCritFiberSet IM p)ᶜ) :=
    (isClosed_multiCritFiberSet (M := M) (IM := IM) p).isOpen_compl.preimage hΓ_cont
  rw [isOpen_iff_mem_nhds]
  intro g₀ hg₀
  have hsub :
      ({g₀} : Set C^∞⟮IM, M; 𝓘(ℝ, E_p), E_p⟯) ×ˢ C ⊆ Γ_jet ⁻¹' (MultiCritFiberSet IM p)ᶜ := by
    rintro ⟨g, x⟩ ⟨hg, hx⟩
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact hg₀ x hx
  obtain ⟨u, v, huo, _, hg₀u, hCv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hC hopen_pre hsub
  exact Filter.mem_of_superset (huo.mem_nhds (hg₀u rfl)) fun g hg x hx ↦
    huv (Set.mk_mem_prod hg (hCv hx))

end WeakWhitneyContinuity

end MultiJetStratum

end Papers.arxiv_2301_01553
