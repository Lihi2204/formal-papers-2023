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

public import PaperLib.Geometry.Manifold.WhitneyTopology.Stability

import PaperLib.Geometry.Manifold.JetBundle.FirstOrder
import PaperLib.Geometry.Manifold.Transversality.Thom
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Papers.arxiv_2301_01553.MultiJetStratum
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Strong
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Normal Crossings Avoidance for Smooth Maps into Charted Targets

This module proves that in the strong Whitney $C^\infty$-topology on $C^\infty(M, N)$ (for a
second-countable Hausdorff finite-dimensional boundaryless smooth source manifold $M$ and a
boundaryless $p$-dimensional Hausdorff smooth target manifold $N$), any smooth map $g_0$ taking
values in a coordinate chart $V \simeq_\infty \mathbb{R}^p$ can be approximated arbitrarily
closely by a smooth map $h$ admitting no $p + 1$ distinct critical points (and hence no $p + 1$
distinct topologically critical points) in a common fiber.

The proof works inside a closed strong-$C^{k_0}$ seminorm ball $B$ around $f_0$ in the Fréchet
space $C^\infty(M, \mathbb{R}^p)$ (endowed with the weak Whitney topology, which makes $B$
completely metrizable and hence Baire), using a countable cover of the off-diagonal configuration
space $M^{(p+1)}$ by compact products of pairwise disjoint chart closures and applying parametric
transversality (`Manifold.mem_residual_setOf_isTransverseToSubmanifold_parametricSliceMap`) to
localized affine 1-jet perturbations against the supercritical multi-jet strata from
`Papers.«arxiv-2301.01553».MultiJetStratum`.

## Main declarations

- `Papers.«arxiv-2301.01553».exists_mem_nhds_not_hasDistinctCriticalFiber_euclidean`: normal
  crossings avoidance for maps `M → EuclideanSpace ℝ (Fin p)` in `Manifold.whitneyCInfTopology`.
- `Papers.«arxiv-2301.01553».exists_mem_nhds_not_hasDistinctCriticalFiber_of_diffeomorph`:
  normal crossings avoidance in `Manifold.whitneyCInfTopology` for maps into a target chart
  `V ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin p))⟯ EuclideanSpace ℝ (Fin p)`.
- `Papers.«arxiv-2301.01553».exists_mem_jetBasicOpen_not_hasDistinctCriticalFiber_of_diffeomorph`:
  basic jet open set form.
- `Papers.«arxiv-2301.01553».exists_mem_nhds_not_hasDistinctTopCriticalFiber_of_diffeomorph` and
  `Papers.«arxiv-2301.01553».exists_mem_jetBasicOpen_not_hasDistinctTopCriticalFiber_of_diffeomorph`
  : corollaries ruling out `p + 1` distinct topologically critical points in a common fiber.

## Source correspondence

- `main.tex`:
  - Section 3, end of STEP 3 (normal crossings avoidance used in the final contradiction of
    `\label{thm:main_a}`): `exists_mem_nhds_not_hasDistinctTopCriticalFiber_of_diffeomorph`.
-/

public section

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2301_01553

section NormalCrossingsAvoidance

private theorem seminorm_linear_le_const_mul_norm
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (S : Seminorm ℝ W) (L : V →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V, S (L v) ≤ C * ‖v‖ := by
  let b := Module.finBasis ℝ V
  let C : ℝ := ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * S (L (b i))
  refine ⟨C, Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg S _), fun v ↦ ?_⟩
  have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
  have hsum_le : ∀ (s : Finset (Fin (Module.finrank ℝ V))) (f : Fin (Module.finrank ℝ V) → W),
      S (∑ i ∈ s, f i) ≤ ∑ i ∈ s, S (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add S _ _).trans (add_le_add_right ih _)
  calc S (L v)
      = S (∑ i, b.repr v i • L (b i)) := by rw [hv, map_sum]; simp [map_smul]
    _ ≤ ∑ i, S (b.repr v i • L (b i)) := hsum_le Finset.univ _
    _ = ∑ i, ‖b.repr v i‖ * S (L (b i)) := by simp [map_smul_eq_mul]
    _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * ‖v‖) * S (L (b i)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          ((b.coord i).toContinuousLinearMap.le_opNorm v) (apply_nonneg S _)
    _ = C * ‖v‖ := by
        dsimp only [C]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

private theorem firstJetExt_congr_of_eventuallyEq
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h₁ h₂ : M → F} {x : M} (h : h₁ =ᶠ[𝓝 x] h₂) :
    Manifold.firstJetExt IM F h₁ x = Manifold.firstJetExt IM F h₂ x := by
  refine Bundle.TotalSpace.ext (by simp) (heq_of_eq (Prod.ext ?_ ?_))
  · simp [h.self_of_nhds]
  · rw [Manifold.firstJetExt_deriv_boundaryless, Manifold.firstJetExt_deriv_boundaryless]
    have hcont : ContinuousAt (extChartAt IM x).symm (extChartAt IM x x) :=
      continuousAt_extChartAt_symm x
    have hinv : (extChartAt IM x).symm (extChartAt IM x x) = x :=
      (extChartAt IM x).left_inv (mem_extChartAt_source x)
    have htend : Filter.Tendsto (extChartAt IM x).symm (𝓝 (extChartAt IM x x)) (𝓝 x) := by
      simpa [hinv] using hcont.tendsto
    exact Filter.EventuallyEq.fderiv_eq (h.comp_tendsto htend)

private theorem iteratedFDeriv_zero_fun_local
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (fun _ : E ↦ (0 : F)) x = 0 := by
  induction m generalizing x with
  | zero => ext v; simp
  | succ m ih =>
    ext v
    rw [iteratedFDeriv_succ_apply_left]
    have h0 : iteratedFDeriv ℝ m (fun _ : E ↦ (0 : F)) = fun _ ↦ 0 := funext ih
    rw [h0]; simp

private abbrev ChartBasis
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [SecondCountableTopology M] : Type _ :=
  { B : Set M // B ∈ TopologicalSpace.countableBasis M ∧
    IsCompact (closure B) ∧ ∃ x : M, closure B ⊆ (extChartAt IM x).source }

private abbrev ChartTuple
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [SecondCountableTopology M]
    (p : ℕ) : Type _ :=
  { P : (Fin (p + 1) → ChartBasis IM M) × (Fin (p + 1) → ChartBasis IM M) //
    (∀ i, closure (P.1 i).1 ⊆ (P.2 i).1) ∧ Pairwise (Disjoint on fun i ↦ (P.2 i).1) }

private theorem exists_chartBasis_closure_subset
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    {x : M} {V : Set M} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ B : ChartBasis IM M, x ∈ B.1 ∧ closure B.1 ⊆ V := by
  have : LocallyCompactSpace H := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK_nhds, hKW, hK_comp⟩ :=
    local_compact_nhds ((hV.inter (isOpen_extChartAt_source (I := IM) x)).mem_nhds
      ⟨hxV, mem_extChartAt_source (I := IM) x⟩)
  obtain ⟨U, hUK, hU_open, hxU⟩ := mem_nhds_iff.mp hK_nhds
  obtain ⟨B, hB_mem, hxB, hBU⟩ :=
    (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open hxU hU_open
  have hcl_K : closure B ⊆ K := closure_minimal (hBU.trans hUK) hK_comp.isClosed
  exact ⟨⟨B, hB_mem, hK_comp.of_isClosed_subset isClosed_closure hcl_K,
    x, hcl_K.trans (hKW.trans inter_subset_right)⟩, hxB, hcl_K.trans (hKW.trans inter_subset_left)⟩

private theorem exists_chartTuple_mem
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    {p : ℕ} {q : Fin (p + 1) → M} (hq : Injective q) :
    ∃ P : ChartTuple IM M p, q ∈ Set.pi Set.univ (fun i ↦ closure (P.1.1 i).1) := by
  classical
  have hsep : ∀ i j : Fin (p + 1), i ≠ j →
      ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ q i ∈ U ∧ q j ∈ V ∧ Disjoint U V :=
    fun i j hij ↦ t2_separation (hq.ne hij)
  let sepL : Fin (p + 1) → Fin (p + 1) → Set M := fun i j ↦
    if h : i ≠ j then (hsep i j h).choose else Set.univ
  let sepR : Fin (p + 1) → Fin (p + 1) → Set M := fun i j ↦
    if h : i ≠ j then (hsep i j h).choose_spec.choose else Set.univ
  let V : Fin (p + 1) → Set M := fun i ↦ (⋂ j, sepL i j) ∩ (⋂ j, sepR j i)
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦
    (isOpen_iInter_of_finite fun j ↦ by
      dsimp only [sepL]
      split_ifs with h
      · exact (hsep i j h).choose_spec.choose_spec.1
      · exact isOpen_univ).inter
    (isOpen_iInter_of_finite fun j ↦ by
      dsimp only [sepR]
      split_ifs with h
      · exact (hsep j i h).choose_spec.choose_spec.2.1
      · exact isOpen_univ)
  have hqV : ∀ i, q i ∈ V i := fun i ↦ by
    refine ⟨mem_iInter.mpr fun j ↦ ?_, mem_iInter.mpr fun j ↦ ?_⟩
    · dsimp only [sepL]
      split_ifs with h
      · exact (hsep i j h).choose_spec.choose_spec.2.2.1
      · exact Set.mem_univ _
    · dsimp only [sepR]
      split_ifs with h
      · exact (hsep j i h).choose_spec.choose_spec.2.2.2.1
      · exact Set.mem_univ _
  have hV_disj : Pairwise (Disjoint on V) := fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
    have hL : x ∈ sepL i j := mem_iInter.mp hxi.1 j
    have hR : x ∈ sepR i j := mem_iInter.mp hxj.2 i
    dsimp only [sepL, sepR] at hL hR
    split_ifs at hL hR
    exact Set.disjoint_left.mp (hsep i j hij).choose_spec.choose_spec.2.2.2.2 hL hR
  choose B₂ hqB₂ hB₂V using fun i ↦ exists_chartBasis_closure_subset IM (hV_open i) (hqV i)
  choose B₁ hqB₁ hB₁B₂ using fun i ↦
    exists_chartBasis_closure_subset IM
      (TopologicalSpace.isOpen_of_mem_countableBasis (B₂ i).2.1) (hqB₂ i)
  refine ⟨⟨(B₁, B₂), hB₁B₂, fun i j hij ↦ (hV_disj hij).mono
    (subset_closure.trans (hB₂V i)) (subset_closure.trans (hB₂V j))⟩,
    fun i _ ↦ subset_closure (hqB₁ i)⟩

private structure ChartTupleData
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] (p : ℕ) (P : ChartTuple IM M p) where
  x₀ : Fin (p + 1) → M
  W : Fin (p + 1) → Set M
  hW_open : ∀ i, IsOpen (W i)
  hW_src : ∀ i, W i ⊆ (extChartAt IM (x₀ i)).source
  hW_disj : Pairwise (Disjoint on W)
  U : Fin (p + 1) → Set M
  hU_open : ∀ i, IsOpen (U i)
  hKU : ∀ i, closure (P.1.1 i).1 ⊆ U i
  hUW : ∀ i, U i ⊆ W i
  ρ : Fin (p + 1) → M → ℝ
  hρ_sm : ∀ i, ContMDiff IM 𝓘(ℝ) ∞ (ρ i)
  hρ_comp : ∀ i, HasCompactSupport (ρ i)
  hρ_tsup : ∀ i, tsupport (ρ i) ⊆ W i
  hρ_one : ∀ i, ∀ y ∈ U i, ρ i y = 1
  hρ_zero : ∀ i j, j ≠ i → ∀ y ∈ U i, ρ j y = 0

private theorem exists_chartTupleData
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M] {p : ℕ} (P : ChartTuple IM M p) :
    Nonempty (ChartTupleData IM M p P) := by
  let W : Fin (p + 1) → Set M := fun i ↦ (P.1.2 i).1
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦
    TopologicalSpace.isOpen_of_mem_countableBasis (P.1.2 i).2.1
  let x₀ : Fin (p + 1) → M := fun i ↦ (P.1.2 i).2.2.2.choose
  have hW_src : ∀ i, W i ⊆ (extChartAt IM (x₀ i)).source := fun i ↦
    subset_closure.trans (P.1.2 i).2.2.2.choose_spec
  choose ρ hρ_sm hρ_one_nhds hρ_comp hρ_tsup _ using fun i ↦
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset IM (P.1.1 i).2.2.1 (hW_open i) (P.2.1 i)
  choose U₀ hU₀_open hKU₀ hU₀_one using fun i ↦
    eventually_nhdsSet_iff_exists.mp (hρ_one_nhds i)
  refine ⟨⟨x₀, W, hW_open, hW_src, P.2.2, fun i ↦ U₀ i ∩ W i,
    fun i ↦ (hU₀_open i).inter (hW_open i), fun i ↦ subset_inter (hKU₀ i) (P.2.1 i),
    fun _ ↦ inter_subset_right, ρ, hρ_sm, hρ_comp, hρ_tsup, fun i y hy ↦ hU₀_one i y hy.1,
    fun i j hji y hy ↦ image_eq_zero_of_notMem_tsupport fun hsup ↦
      Set.disjoint_left.mp (P.2.2 hji.symm) hy.2 (hρ_tsup j hsup)⟩⟩

private abbrev PerturbParam (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) : Type _ :=
  Fin (p + 1) → EuclideanSpace ℝ (Fin p) × (E →L[ℝ] EuclideanSpace ℝ (Fin p))

private noncomputable def perturbFun
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P) (a : PerturbParam E p) (y : M) :
    EuclideanSpace ℝ (Fin p) :=
  ∑ i : Fin (p + 1), D.ρ i y •
    ((a i).1 + (a i).2 (extChartAt IM (D.x₀ i) y - extChartAt IM (D.x₀ i) (D.x₀ i)))

private theorem contMDiff_perturbFun
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P) (a : PerturbParam E p) :
    ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ (perturbFun D a) := by
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  refine ContMDiff.sum fun i _ ↦ contMDiff_of_tsupport fun y hy ↦ ?_
  have hy_src : y ∈ (chartAt H (D.x₀ i)).source := by
    rw [← extChartAt_source IM (D.x₀ i)]
    exact D.hW_src i (D.hρ_tsup i (tsupport_smul_subset_left (D.ρ i) _ hy))
  have hchart : ContMDiffAt IM 𝓘(ℝ, E) ∞ (extChartAt IM (D.x₀ i)) y :=
    contMDiffAt_extChartAt' (I := IM) (x := D.x₀ i) hy_src
  have haff : ContDiff ℝ ∞ (fun w : E ↦
      (a i).1 + (a i).2 (w - extChartAt IM (D.x₀ i) (D.x₀ i))) :=
    contDiff_const.add ((a i).2.contDiff.comp (contDiff_id.sub contDiff_const))
  exact (D.hρ_sm i y).smul (haff.contMDiff.contMDiffAt.comp y hchart)

private noncomputable def perturbLin
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P) :
    PerturbParam E p →ₗ[ℝ]
      C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯ where
  toFun a := ⟨perturbFun D a, contMDiff_perturbFun D a⟩
  map_add' a b := by
    refine DFunLike.ext _ _ fun y ↦ ?_
    change ∑ i, D.ρ i y • (((a i).1 + (b i).1) + ((a i).2 + (b i).2) _) =
      (∑ i, D.ρ i y • ((a i).1 + (a i).2 _)) + (∑ i, D.ρ i y • ((b i).1 + (b i).2 _))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_apply, ← smul_add]
    congr 1; abel
  map_smul' r a := by
    refine DFunLike.ext _ _ fun y ↦ ?_
    change ∑ i, D.ρ i y • ((r • (a i).1) + (r • (a i).2) _) =
      r • ∑ i, D.ρ i y • ((a i).1 + (a i).2 _)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, ← smul_add, smul_comm]

private theorem perturbFun_eq_on_U
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P) {i : Fin (p + 1)} {y : M} (hy : y ∈ D.U i)
    (a : PerturbParam E p) :
    perturbFun D a y =
      (a i).1 + (a i).2 (extChartAt IM (D.x₀ i) y - extChartAt IM (D.x₀ i) (D.x₀ i)) := by
  unfold perturbFun
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [D.hρ_zero i j hji y hy, zero_smul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), D.hρ_one i y hy, one_smul]

private theorem perturbFun_eq_zero_of_notMem
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P) {y : M}
    (hy : y ∉ ⋃ i : Fin (p + 1), tsupport (D.ρ i)) (a : PerturbParam E p) :
    perturbFun D a y = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (mem_iUnion.mpr ⟨i, h⟩), zero_smul]

private noncomputable def perturbJetFamily
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P)
    (g_t : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    (qa : (Fin (p + 1) → M) × PerturbParam E p) (i : Fin (p + 1)) :
    let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    Manifold.FirstJetSpace IM (EuclideanSpace ℝ (Fin p)) M :=
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  Manifold.firstJetExt IM (EuclideanSpace ℝ (Fin p)) (g_t + perturbLin D qa.2) (qa.1 i)

private noncomputable def perturbLocModel
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P)
    (g_t : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    (i : Fin (p + 1)) (v : EuclideanSpace ℝ (Fin p))
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin p)) (y : M) :
    EuclideanSpace ℝ (Fin p) :=
  g_t y + v + L (extChartAt IM (D.x₀ i) y - extChartAt IM (D.x₀ i) (D.x₀ i))

private theorem perturbJetFamily_eq_locModel
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P)
    (g_t : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    (qa : (Fin (p + 1) → M) × PerturbParam E p) (i : Fin (p + 1))
    (hpi : qa.1 i ∈ D.U i) :
    let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    perturbJetFamily D g_t qa i =
      Manifold.firstJetExt IM (EuclideanSpace ℝ (Fin p))
        (perturbLocModel D g_t i (qa.2 i).1 (qa.2 i).2) (qa.1 i) := by
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  refine firstJetExt_congr_of_eventuallyEq ?_
  filter_upwards [(D.hU_open i).mem_nhds hpi] with y hy
  change g_t y + perturbFun D qa.2 y = perturbLocModel D g_t i (qa.2 i).1 (qa.2 i).2 y
  rw [perturbFun_eq_on_U D hy qa.2]
  simp [perturbLocModel, add_assoc]

private noncomputable abbrev JetModel
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (IM : ModelWithCorners ℝ E H) (p : ℕ) :=
  IM.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin p) × (E →L[ℝ] EuclideanSpace ℝ (Fin p)))

private theorem contMDiffAt_perturbJetFamily
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P)
    (g_t : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    {q₀ : Fin (p + 1) → M} (hq₀ : q₀ ∈ Set.pi Set.univ D.U) (a₀ : PerturbParam E p) :
    let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    ContMDiffAt ((ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM).prod 𝓘(ℝ, PerturbParam E p))
      (ModelWithCorners.pi fun _ : Fin (p + 1) ↦ JetModel IM p) ∞
      (perturbJetFamily D g_t) (q₀, a₀) := by
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  let E_p := EuclideanSpace ℝ (Fin p)
  let IPi_M := ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM
  rw [contMDiffAt_pi_iff]
  intro i
  have hq₀i : q₀ i ∈ D.U i := hq₀ i (mem_univ i)
  have hq₀_src : q₀ i ∈ (chartAt H (D.x₀ i)).source := by
    rw [← extChartAt_source IM (D.x₀ i)]
    exact D.hW_src i (D.hUW i hq₀i)
  rw [Bundle.contMDiffAt_totalSpace_iff]
  have hproj_eq : (fun x : (Fin (p + 1) → M) × PerturbParam E p ↦
      (perturbJetFamily D g_t x i).proj) = fun x ↦ x.1 i := by
    funext x
    exact Manifold.firstJetExt_proj IM E_p (⇑g_t + ⇑(perturbLin D x.2)) (x.1 i)
  refine ⟨hproj_eq.symm ▸ (contMDiff_apply.comp contMDiff_fst).contMDiffAt, ?_⟩
  let φ_i : M → E := extChartAt IM (D.x₀ i)
  let z₀_i : E := φ_i (D.x₀ i)
  let gRep : E → E_p := g_t ∘ (extChartAt IM (q₀ i)).symm
  let φRep : E → E := φ_i ∘ (extChartAt IM (q₀ i)).symm
  have hgRep_cd : ContDiffAt ℝ ∞ gRep (extChartAt IM (q₀ i) (q₀ i)) :=
    (g_t.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (q₀ i))).contDiffOn.contDiffAt
      ((isOpen_extChartAt_target (q₀ i)).mem_nhds (mem_extChartAt_target (q₀ i)))
  have hφ_at : ContMDiffAt IM 𝓘(ℝ, E) ∞ φ_i (q₀ i) :=
    contMDiffAt_extChartAt' (I := IM) (x := D.x₀ i) hq₀_src
  have hφRep_cd : ContDiffAt ℝ ∞ φRep (extChartAt IM (q₀ i) (q₀ i)) := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) IM ∞ (extChartAt IM (q₀ i)).symm
        (extChartAt IM (q₀ i) (q₀ i)) :=
      (contMDiffOn_extChartAt_symm (q₀ i)).contMDiffAt
        ((isOpen_extChartAt_target (q₀ i)).mem_nhds (mem_extChartAt_target (q₀ i)))
    have hsymm_eq : (extChartAt IM (q₀ i)).symm (extChartAt IM (q₀ i) (q₀ i)) = q₀ i :=
      (extChartAt IM (q₀ i)).left_inv (mem_extChartAt_source (q₀ i))
    exact ((hsymm_eq ▸ hφ_at).comp (extChartAt IM (q₀ i) (q₀ i)) hsymm).contDiffAt
  have hq_cont : ContinuousAt (fun p : (Fin (p + 1) → M) × PerturbParam E p ↦ p.1 i) (q₀, a₀) :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have hev_nhds : ∀ᶠ p : (Fin (p + 1) → M) × PerturbParam E p in 𝓝 (q₀, a₀),
      p.1 i ∈ D.U i ∧ p.1 i ∈ (chartAt H (q₀ i)).source ∧
      MDifferentiableAt IM 𝓘(ℝ, E) φ_i (p.1 i) ∧
      DifferentiableAt ℝ gRep (extChartAt IM (q₀ i) (p.1 i)) ∧
      DifferentiableAt ℝ φRep (extChartAt IM (q₀ i) (p.1 i)) := by
    have hg_cd1 : ContDiffAt ℝ 1 gRep (extChartAt IM (q₀ i) (q₀ i)) := hgRep_cd.of_le (by simp)
    have hφ_cd1 : ContDiffAt ℝ 1 φRep (extChartAt IM (q₀ i) (q₀ i)) := hφRep_cd.of_le (by simp)
    have hg_ev : ∀ᶠ w in 𝓝 (extChartAt IM (q₀ i) (q₀ i)), DifferentiableAt ℝ gRep w :=
      (hg_cd1.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
    have hφ_ev : ∀ᶠ w in 𝓝 (extChartAt IM (q₀ i) (q₀ i)), DifferentiableAt ℝ φRep w :=
      (hφ_cd1.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
    have hφ_ev_M : ∀ᶠ y in 𝓝 (q₀ i), MDifferentiableAt IM 𝓘(ℝ, E) φ_i y := by
      have hopen := (isOpen_extChartAt_source (I := IM) (D.x₀ i)).mem_nhds
        (by rwa [extChartAt_source])
      filter_upwards [hopen] with y hy
      rw [extChartAt_source] at hy
      exact (contMDiffAt_extChartAt' (I := IM) (n := 1) (x := D.x₀ i) hy).mdifferentiableAt
        one_ne_zero
    have hchart_c : ContinuousAt (extChartAt IM (q₀ i)) (q₀ i) := continuousAt_extChartAt (q₀ i)
    filter_upwards [hq_cont.preimage_mem_nhds ((D.hU_open i).mem_nhds hq₀i),
      hq_cont.preimage_mem_nhds
        ((chartAt H (q₀ i)).open_source.mem_nhds (mem_chart_source H (q₀ i))),
      hq_cont.preimage_mem_nhds hφ_ev_M,
      (ContinuousAt.comp (f := fun p : (Fin (p + 1) → M) × PerturbParam E p ↦ p.1 i)
        hchart_c hq_cont).preimage_mem_nhds hg_ev,
      (ContinuousAt.comp (f := fun p : (Fin (p + 1) → M) × PerturbParam E p ↦ p.1 i)
        hchart_c hq_cont).preimage_mem_nhds hφ_ev] with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hq_sm : ContMDiffAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IM ∞
      (fun p : (Fin (p + 1) → M) × PerturbParam E p ↦ p.1 i) (q₀, a₀) :=
    (contMDiff_apply.comp contMDiff_fst).contMDiffAt
  have ha_sm : ContMDiffAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p))
      𝓘(ℝ, E_p × (E →L[ℝ] E_p)) ∞
      (fun p : (Fin (p + 1) → M) × PerturbParam E p ↦ p.2 i) (q₀, a₀) :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p + 1))
      (φ := fun _ : Fin (p + 1) ↦ E_p × (E →L[ℝ] E_p)) i).contDiff.contMDiff.comp
      contMDiff_snd).contMDiffAt
  have hv_sm : ContMDiffAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) 𝓘(ℝ, E_p) ∞
      (fun p : (Fin (p + 1) → M) × PerturbParam E p ↦ (p.2 i).1) (q₀, a₀) :=
    (ContinuousLinearMap.fst ℝ E_p (E →L[ℝ] E_p)).contDiff.contMDiff.contMDiffAt.comp
      (q₀, a₀) ha_sm
  have hL_sm : ContMDiffAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) 𝓘(ℝ, E →L[ℝ] E_p) ∞
      (fun p : (Fin (p + 1) → M) × PerturbParam E p ↦ (p.2 i).2) (q₀, a₀) :=
    (ContinuousLinearMap.snd ℝ E_p (E →L[ℝ] E_p)).contDiff.contMDiff.contMDiffAt.comp
      (q₀, a₀) ha_sm
  have hval_sm : ContMDiffAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) 𝓘(ℝ, E_p) ∞
      (fun p : (Fin (p + 1) → M) × PerturbParam E p ↦
        g_t (p.1 i) + (p.2 i).1 + (p.2 i).2 (φ_i (p.1 i) - z₀_i)) (q₀, a₀) :=
    ((g_t.contMDiff.contMDiffAt.comp (q₀, a₀) hq_sm).add hv_sm).add
      (isBoundedBilinearMap_apply.contDiff.contMDiff.contMDiffAt.comp (q₀, a₀)
        (hL_sm.prodMk_space ((hφ_at.comp (q₀, a₀) hq_sm).sub contMDiffAt_const)))
  have hext_sm := contMDiffAt_extChartAt.comp (q₀, a₀) hq_sm
  have hder_sm : ContMDiffAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) 𝓘(ℝ, E →L[ℝ] E_p) ∞
      (fun p : (Fin (p + 1) → M) × PerturbParam E p ↦
        fderiv ℝ gRep (extChartAt IM (q₀ i) (p.1 i)) +
          (p.2 i).2.comp (fderiv ℝ φRep (extChartAt IM (q₀ i) (p.1 i)))) (q₀, a₀) :=
    ((hgRep_cd.fderiv_right le_rfl).contMDiffAt.comp (q₀, a₀) hext_sm).add
      (((ContinuousLinearMap.compL ℝ E E E_p).isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt
        ).comp (q₀, a₀) (hL_sm.prodMk_space
          ((hφRep_cd.fderiv_right le_rfl).contMDiffAt.comp (q₀, a₀) hext_sm)))
  refine (hval_sm.prodMk_space hder_sm).congr_of_eventuallyEq ?_
  filter_upwards [hev_nhds] with p ⟨hpU, hp_src, hφ_md, hgRep_d, hφRep_d⟩
  rw [perturbJetFamily_eq_locModel D g_t p i hpU]
  have hloc_md : MDifferentiableAt IM 𝓘(ℝ, E_p)
      (perturbLocModel D g_t i (p.2 i).1 (p.2 i).2) (p.1 i) :=
    ((g_t.contMDiff (p.1 i)).mdifferentiableAt (by simp) |>.add mdifferentiableAt_const).add
      (((p.2 i).2.contDiff.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero).comp (p.1 i)
        (hφ_md.sub mdifferentiableAt_const))
  rw [show (perturbJetFamily D g_t (q₀, a₀) i).proj = q₀ i from
    Manifold.firstJetExt_proj IM E_p (⇑g_t + ⇑(perturbLin D a₀)) (q₀ i)]
  rw [Manifold.trivializationAt_firstJetExt_boundaryless hloc_md hp_src]
  refine Prod.ext rfl ?_
  let w := extChartAt IM (q₀ i) (p.1 i)
  have hfun_eq : (perturbLocModel D g_t i (p.2 i).1 (p.2 i).2 ∘ (extChartAt IM (q₀ i)).symm) =
      fun u ↦ gRep u + (p.2 i).1 + (p.2 i).2 (φRep u - z₀_i) := rfl
  rw [hfun_eq]
  have hd1 : HasFDerivAt (fun u ↦ gRep u + (p.2 i).1) (fderiv ℝ gRep w) w :=
    hgRep_d.hasFDerivAt.add_const (p.2 i).1
  have hd2 : HasFDerivAt (fun u ↦ (p.2 i).2 (φRep u - z₀_i))
      ((p.2 i).2.comp (fderiv ℝ φRep w)) w :=
    (p.2 i).2.hasFDerivAt.comp w (hφRep_d.hasFDerivAt.sub_const z₀_i)
  exact (hd1.add hd2).fderiv

private theorem mfderiv_perturbJetFamily_fst_q
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P)
    (g_t : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    {q₀ : Fin (p + 1) → M} (hq₀ : q₀ ∈ Set.pi Set.univ D.U) (a₀ : PerturbParam E p)
    (i : Fin (p + 1)) (dq : TangentSpace (ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM) q₀) :
    let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    (tangentSpaceCastModel (JetModel IM p) (perturbJetFamily D g_t (q₀, a₀) i)
      (mfderiv (ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM) (JetModel IM p)
        (fun q : Fin (p + 1) → M ↦ perturbJetFamily D g_t (q, a₀) i) q₀ dq)).1 =
      (tangentSpaceCastModel (ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM) q₀ dq) i := by
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  let IPi_M := ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM
  let g_q : (Fin (p + 1) → M) → Manifold.FirstJetSpace IM (EuclideanSpace ℝ (Fin p)) M :=
    fun q ↦ perturbJetFamily D g_t (q, a₀) i
  let J_i := g_q q₀
  have hF_md : MDifferentiableAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p))
      (ModelWithCorners.pi fun _ : Fin (p + 1) ↦ JetModel IM p)
      (perturbJetFamily D g_t) (q₀, a₀) :=
    (contMDiffAt_perturbJetFamily D g_t hq₀ a₀).mdifferentiableAt (by simp)
  have hFi_md : MDifferentiableAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) (JetModel IM p)
      (fun qa ↦ perturbJetFamily D g_t qa i) (q₀, a₀) :=
    (TauCeti.hasMFDerivAt_apply i (perturbJetFamily D g_t (q₀, a₀))).mdifferentiableAt.comp
      (q₀, a₀) hF_md
  have hg_q : MDifferentiableAt IPi_M (JetModel IM p) g_q q₀ :=
    hFi_md.comp q₀ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hfd := hg_q.hasMFDerivAt.2
  rw [(ModelWithCorners.pi_boundaryless _).range_eq_univ, hasFDerivWithinAt_univ] at hfd
  have hfd_fst :=
    (ContinuousLinearMap.fst ℝ E
      (EuclideanSpace ℝ (Fin p) × (E →L[ℝ] EuclideanSpace ℝ (Fin p)))).hasFDerivAt.comp
    (extChartAt IPi_M q₀ q₀) hfd
  have hev_fst :
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p + 1))
        (φ := fun _ : Fin (p + 1) ↦ E) i : (Fin (p + 1) → E) → E) =ᶠ[𝓝
          (extChartAt IPi_M q₀ q₀)]
      (ContinuousLinearMap.fst ℝ E
          (EuclideanSpace ℝ (Fin p) × (E →L[ℝ] EuclideanSpace ℝ (Fin p))) ∘
        writtenInExtChartAt IPi_M (JetModel IM p) q₀ g_q) := by
    filter_upwards [(isOpen_extChartAt_target q₀).mem_nhds (mem_extChartAt_target q₀)] with y hy
    simp only [Function.comp_apply, writtenInExtChartAt, ContinuousLinearMap.proj_apply]
    let q_y := (extChartAt IPi_M q₀).symm y
    have hqy_src : q_y ∈ (extChartAt IPi_M q₀).source := (extChartAt IPi_M q₀).map_target hy
    have hqyi_src : q_y i ∈ (chartAt H (q₀ i)).source := by
      rw [TauCeti.extChartAt_pi, PartialEquiv.pi_source] at hqy_src
      have hmem : q_y i ∈ (extChartAt IM (q₀ i)).source := hqy_src i (mem_univ i)
      rwa [extChartAt_source] at hmem
    have hJi : J_i.1 = q₀ i := Manifold.firstJetExt_proj IM _ _ (q₀ i)
    have hgq_proj : (g_q q_y).proj = q_y i := Manifold.firstJetExt_proj IM _ _ (q_y i)
    have hgoal_eq : (extChartAt (JetModel IM p) J_i (g_q q_y)).1 = y i := by
      rw [extChartAt_firstJet_apply]
      change extChartAt IM J_i.1 ((trivializationAt
        (EuclideanSpace ℝ (Fin p) × (E →L[ℝ] EuclideanSpace ℝ (Fin p)))
        (TauCeti.FirstJetBundle IM (EuclideanSpace ℝ (Fin p))
          (Bundle.Trivial M (EuclideanSpace ℝ (Fin p)))) J_i.1 (g_q q_y)).1) = y i
      rw [hJi, Trivialization.coe_fst' _
        (by rw [trivializationAt_firstJet_baseSet, hgq_proj]; exact hqyi_src), hgq_proj]
      rw [← TauCeti.extChartAt_pi_apply (I := fun _ ↦ IM) q₀ q_y i,
        (extChartAt IPi_M q₀).right_inv hy]
    exact hgoal_eq.symm
  have huniq := (hfd_fst.congr_of_eventuallyEq hev_fst).unique
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p + 1))
      (φ := fun _ : Fin (p + 1) ↦ E) i).hasFDerivAt
  exact DFunLike.congr_fun huniq (tangentSpaceCastModel IPi_M q₀ dq)

private theorem exists_left_inv_fderiv_chart_transition
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {x₀ q : M} (hq_src : q ∈ (extChartAt IM x₀).source) :
    ∃ B' : E →L[ℝ] E,
      B'.comp (fderiv ℝ (extChartAt IM x₀ ∘ (extChartAt IM q).symm)
        (extChartAt IM q q)) = ContinuousLinearMap.id ℝ E := by
  have hq_csrc : q ∈ (chartAt H x₀).source := by rwa [← extChartAt_source IM x₀]
  let τ₁ : E → E := extChartAt IM x₀ ∘ (extChartAt IM q).symm
  let τ₂ : E → E := extChartAt IM q ∘ (extChartAt IM x₀).symm
  let w₀ : E := extChartAt IM q q
  refine ⟨fderiv ℝ τ₂ (τ₁ w₀), ?_⟩
  have hφ_at : ContMDiffAt IM 𝓘(ℝ, E) ∞ (extChartAt IM x₀) q :=
    contMDiffAt_extChartAt' (I := IM) (x := x₀) hq_csrc
  have hsymm_q : ContMDiffAt 𝓘(ℝ, E) IM ∞ (extChartAt IM q).symm w₀ :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
  have hsymm_q_eq : (extChartAt IM q).symm w₀ = q :=
    (extChartAt IM q).left_inv (mem_extChartAt_source q)
  have hτ₁_d : DifferentiableAt ℝ τ₁ w₀ :=
    ((hsymm_q_eq ▸ hφ_at).comp w₀ hsymm_q).contDiffAt.differentiableAt (by simp)
  have hτ₁_eq : τ₁ w₀ = extChartAt IM x₀ q := congrArg (extChartAt IM x₀) hsymm_q_eq
  have hsymm_x : ContMDiffAt 𝓘(ℝ, E) IM ∞ (extChartAt IM x₀).symm (τ₁ w₀) := by
    rw [hτ₁_eq]
    exact (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds ((extChartAt IM x₀).map_source hq_src))
  have hsymm_x_eq : (extChartAt IM x₀).symm (τ₁ w₀) = q := by
    rw [hτ₁_eq]
    exact (extChartAt IM x₀).left_inv hq_src
  have hq_at' : ContMDiffAt IM 𝓘(ℝ, E) ∞ (extChartAt IM q)
      ((extChartAt IM x₀).symm (τ₁ w₀)) := by
    rw [hsymm_x_eq]; exact contMDiffAt_extChartAt
  have hτ₂_d : DifferentiableAt ℝ τ₂ (τ₁ w₀) :=
    (hq_at'.comp (τ₁ w₀) hsymm_x).contDiffAt.differentiableAt (by simp)
  have hev : id =ᶠ[𝓝 w₀] (τ₂ ∘ τ₁) := by
    have hc : ContinuousAt (extChartAt IM q).symm w₀ :=
      (continuousOn_extChartAt_symm q).continuousAt
        ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q),
      hc.preimage_mem_nhds (by rw [hsymm_q_eq]
                               exact (isOpen_extChartAt_source (I := IM) x₀).mem_nhds hq_src)]
      with u hu_tgt hu_src
    simp only [Function.comp_apply, τ₁, τ₂, id_eq]
    rw [(extChartAt IM x₀).left_inv hu_src, (extChartAt IM q).right_inv hu_tgt]
  have hcomp := (hτ₂_d.hasFDerivAt.comp w₀ hτ₁_d.hasFDerivAt).congr_of_eventuallyEq hev
  exact hcomp.unique (hasFDerivAt_id w₀)

private theorem hasFDerivAt_const_prod_add_prod_add
    {V W₁ W₂ W₃ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]
    (w₁ : W₁) (w₂ : W₂) (w₃ : W₃) (L₂ : V →L[ℝ] W₂) (L₃ : V →L[ℝ] W₃) (a₀ : V) :
    HasFDerivAt (fun a : V ↦ (w₁, (w₂ + L₂ a, w₃ + L₃ a)))
      ((0 : V →L[ℝ] W₁).prod (L₂.prod L₃)) a₀ :=
  (hasFDerivAt_const w₁ a₀).prodMk
    ((L₂.hasFDerivAt.const_add w₂).prodMk (L₃.hasFDerivAt.const_add w₃))

private theorem mfderiv_perturbJetFamily_a
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P)
    (g_t : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    {q₀ : Fin (p + 1) → M} (hq₀ : q₀ ∈ Set.pi Set.univ D.U) (a₀ : PerturbParam E p)
    (i : Fin (p + 1)) (da : TangentSpace 𝓘(ℝ, PerturbParam E p) a₀) :
    let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    tangentSpaceCastModel (JetModel IM p) (perturbJetFamily D g_t (q₀, a₀) i)
      (mfderiv 𝓘(ℝ, PerturbParam E p) (JetModel IM p)
        (fun a : PerturbParam E p ↦ perturbJetFamily D g_t (q₀, a) i) a₀ da) =
      let da' := tangentSpaceCastModel 𝓘(ℝ, PerturbParam E p) a₀ da
      (0, ((da' i).1 + (da' i).2 (extChartAt IM (D.x₀ i) (q₀ i) -
          extChartAt IM (D.x₀ i) (D.x₀ i)),
        (da' i).2.comp (fderiv ℝ (extChartAt IM (D.x₀ i) ∘ (extChartAt IM (q₀ i)).symm)
          (extChartAt IM (q₀ i) (q₀ i))))) := by
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  let E_p := EuclideanSpace ℝ (Fin p)
  let g_a : PerturbParam E p → Manifold.FirstJetSpace IM E_p M :=
    fun a ↦ perturbJetFamily D g_t (q₀, a) i
  let J_i := g_a a₀
  let u₀ : E := extChartAt IM (D.x₀ i) (q₀ i) - extChartAt IM (D.x₀ i) (D.x₀ i)
  let B : E →L[ℝ] E := fderiv ℝ (extChartAt IM (D.x₀ i) ∘ (extChartAt IM (q₀ i)).symm)
    (extChartAt IM (q₀ i) (q₀ i))
  let pr_i : PerturbParam E p →L[ℝ] E_p × (E →L[ℝ] E_p) :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p + 1))
      (φ := fun _ : Fin (p + 1) ↦ E_p × (E →L[ℝ] E_p)) i
  let L_val : PerturbParam E p →L[ℝ] E_p :=
    (ContinuousLinearMap.fst ℝ E_p (E →L[ℝ] E_p)).comp pr_i +
      (ContinuousLinearMap.apply ℝ E_p u₀).comp
        ((ContinuousLinearMap.snd ℝ E_p (E →L[ℝ] E_p)).comp pr_i)
  let L_der : PerturbParam E p →L[ℝ] (E →L[ℝ] E_p) :=
    ((ContinuousLinearMap.compL ℝ E E E_p).flip B).comp
      ((ContinuousLinearMap.snd ℝ E_p (E →L[ℝ] E_p)).comp pr_i)
  let L_i : PerturbParam E p →L[ℝ] E × (E_p × (E →L[ℝ] E_p)) :=
    (0 : PerturbParam E p →L[ℝ] E).prod (L_val.prod L_der)
  have hF_md : MDifferentiableAt
      ((ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM).prod 𝓘(ℝ, PerturbParam E p))
      (ModelWithCorners.pi fun _ : Fin (p + 1) ↦ JetModel IM p)
      (perturbJetFamily D g_t) (q₀, a₀) :=
    (contMDiffAt_perturbJetFamily D g_t hq₀ a₀).mdifferentiableAt (by simp)
  have hFi_md : MDifferentiableAt
      ((ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM).prod 𝓘(ℝ, PerturbParam E p)) (JetModel IM p)
      (fun qa ↦ perturbJetFamily D g_t qa i) (q₀, a₀) :=
    (TauCeti.hasMFDerivAt_apply i (perturbJetFamily D g_t (q₀, a₀))).mdifferentiableAt.comp
      (q₀, a₀) hF_md
  have hga_md : MDifferentiableAt 𝓘(ℝ, PerturbParam E p) (JetModel IM p) g_a a₀ :=
    hFi_md.comp a₀ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hq₀i : q₀ i ∈ D.U i := hq₀ i (mem_univ i)
  have hq₀_csrc : q₀ i ∈ (chartAt H (D.x₀ i)).source := by
    rw [← extChartAt_source IM (D.x₀ i)]
    exact D.hW_src i (D.hUW i hq₀i)
  let w₀ : E := extChartAt IM (q₀ i) (q₀ i)
  have hgRep_d : DifferentiableAt ℝ (g_t ∘ (extChartAt IM (q₀ i)).symm) w₀ :=
    ((g_t.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (q₀ i))).contDiffOn.contDiffAt
      ((isOpen_extChartAt_target (q₀ i)).mem_nhds
        (mem_extChartAt_target (q₀ i)))).differentiableAt (by simp)
  have hφRep_d : DifferentiableAt ℝ
      (extChartAt IM (D.x₀ i) ∘ (extChartAt IM (q₀ i)).symm) w₀ := by
    have hφ_at : ContMDiffAt IM 𝓘(ℝ, E) ∞ (extChartAt IM (D.x₀ i)) (q₀ i) :=
      contMDiffAt_extChartAt' (I := IM) (x := D.x₀ i) hq₀_csrc
    have hsymm_q : ContMDiffAt 𝓘(ℝ, E) IM ∞ (extChartAt IM (q₀ i)).symm w₀ :=
      (contMDiffOn_extChartAt_symm (q₀ i)).contMDiffAt
        ((isOpen_extChartAt_target (q₀ i)).mem_nhds (mem_extChartAt_target (q₀ i)))
    have hsymm_q_eq : (extChartAt IM (q₀ i)).symm w₀ = q₀ i :=
      (extChartAt IM (q₀ i)).left_inv (mem_extChartAt_source (q₀ i))
    exact ((hsymm_q_eq ▸ hφ_at).comp w₀ hsymm_q).contDiffAt.differentiableAt (by simp)
  let val₀ : E_p := g_t (q₀ i)
  let der₀ : E →L[ℝ] E_p := fderiv ℝ (g_t ∘ (extChartAt IM (q₀ i)).symm) w₀
  have hwritten : writtenInExtChartAt 𝓘(ℝ, PerturbParam E p) (JetModel IM p) a₀ g_a =
      fun a : PerturbParam E p ↦ (w₀, (val₀ + L_val a, der₀ + L_der a)) := by
    funext a
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq]
    have hga_eq : g_a a =
        Manifold.firstJetExt IM E_p (perturbLocModel D g_t i (a i).1 (a i).2) (q₀ i) :=
      perturbJetFamily_eq_locModel D g_t (q₀, a) i hq₀i
    rw [hga_eq, extChartAt_firstJet_apply]
    have hJi : J_i.1 = q₀ i := Manifold.firstJetExt_proj IM E_p _ (q₀ i)
    have hfst : extChartAt IM J_i.1 ((trivializationAt (E_p × (E →L[ℝ] E_p))
        (TauCeti.FirstJetBundle IM E_p (Bundle.Trivial M E_p)) J_i.1
        (Manifold.firstJetExt IM E_p (perturbLocModel D g_t i (a i).1 (a i).2) (q₀ i))).1) =
        w₀ := by
      rw [hJi, Trivialization.coe_fst' _
        (by rw [trivializationAt_firstJet_baseSet, Manifold.firstJetExt_proj]
            exact mem_chart_source H (q₀ i)),
        Manifold.firstJetExt_proj]
    have hφ_md : MDifferentiableAt IM 𝓘(ℝ, E) (extChartAt IM (D.x₀ i)) (q₀ i) :=
      (contMDiffAt_extChartAt' (I := IM) (x := D.x₀ i) hq₀_csrc).mdifferentiableAt one_ne_zero
    have hloc_md : MDifferentiableAt IM 𝓘(ℝ, E_p)
        (perturbLocModel D g_t i (a i).1 (a i).2) (q₀ i) :=
      ((g_t.contMDiff (q₀ i)).mdifferentiableAt (by simp) |>.add mdifferentiableAt_const).add
        (((a i).2.contDiff.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero).comp (q₀ i)
          (hφ_md.sub mdifferentiableAt_const))
    have hsnd : (trivializationAt (E_p × (E →L[ℝ] E_p))
        (TauCeti.FirstJetBundle IM E_p (Bundle.Trivial M E_p)) J_i.1
        (Manifold.firstJetExt IM E_p (perturbLocModel D g_t i (a i).1 (a i).2) (q₀ i))).2 =
        (val₀ + L_val a, der₀ + L_der a) := by
      rw [hJi, Manifold.trivializationAt_firstJetExt_boundaryless hloc_md
        (mem_chart_source H (q₀ i))]
      refine Prod.ext ?_ ?_
      · change g_t (q₀ i) + (a i).1 + (a i).2 u₀ = g_t (q₀ i) + ((a i).1 + (a i).2 u₀)
        exact add_assoc _ _ _
      · have hd1 : HasFDerivAt (fun u ↦ (g_t ∘ (extChartAt IM (q₀ i)).symm) u + (a i).1)
            der₀ w₀ :=
          hgRep_d.hasFDerivAt.add_const (a i).1
        have hd2 : HasFDerivAt
            (fun u ↦ (a i).2 ((extChartAt IM (D.x₀ i) ∘ (extChartAt IM (q₀ i)).symm) u -
              extChartAt IM (D.x₀ i) (D.x₀ i)))
            ((a i).2.comp B) w₀ :=
          (a i).2.hasFDerivAt.comp w₀ (hφRep_d.hasFDerivAt.sub_const _)
        exact (hd1.add hd2).fderiv
    rw [hfst, hsnd]
  have hfd_ga :
      HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, PerturbParam E p) (JetModel IM p) a₀ g_a) L_i a₀ := by
    rw [hwritten]
    exact hasFDerivAt_const_prod_add_prod_add w₀ val₀ der₀ L_val L_der a₀
  have hcast_ga := hga_md.tangentSpaceCastModel_mfderiv_apply da
  change tangentSpaceCastModel (JetModel IM p) (g_a a₀)
    (mfderiv 𝓘(ℝ, PerturbParam E p) (JetModel IM p) g_a a₀ da) = _
  rw [hcast_ga, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, hfd_ga.fderiv]
  rfl

private theorem isTransverse_perturbJetFamily
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] {p : ℕ} {P : ChartTuple IM M p}
    (D : ChartTupleData IM M p P)
    (g_t : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    (k : Fin (p + 1) → ℕ) :
    let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
    let E_p := EuclideanSpace ℝ (Fin p)
    let IJet := IM.prod 𝓘(ℝ, E_p × (E →L[ℝ] E_p))
    let IPi_M := ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM
    let IPi_J := ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IJet
    let U_tot : TopologicalSpace.Opens ((Fin (p + 1) → M) × PerturbParam E p) :=
      ⟨Set.pi Set.univ D.U ×ˢ Set.univ,
        (isOpen_set_pi Set.finite_univ fun i _ ↦ D.hU_open i).prod isOpen_univ⟩
    let F : U_tot → (Fin (p + 1) → Manifold.FirstJetSpace IM E_p M) :=
      fun z i ↦ Manifold.firstJetExt IM E_p (g_t + perturbLin D z.1.2) (z.1.1 i)
    ContMDiff (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J ∞ F ∧
      Manifold.IsTransverseToSubmanifold (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J F
        (multiJetStratum (M := M) (F := E_p) IM (p + 1) k) := by
  dsimp only
  let _ : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  let E_p := EuclideanSpace ℝ (Fin p)
  let IJet := JetModel IM p
  let IPi_M := ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM
  let IPi_J := ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IJet
  let U_tot : TopologicalSpace.Opens ((Fin (p + 1) → M) × PerturbParam E p) :=
    ⟨Set.pi Set.univ D.U ×ˢ Set.univ,
      (isOpen_set_pi Set.finite_univ fun i _ ↦ D.hU_open i).prod isOpen_univ⟩
  let F : U_tot → (Fin (p + 1) → Manifold.FirstJetSpace IM E_p M) :=
    fun z ↦ perturbJetFamily D g_t z.1
  have hF_sm : ContMDiff (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J ∞ F :=
    fun z ↦ (contMDiffAt_perturbJetFamily D g_t z.2.1 z.1.2).comp z
      contMDiff_subtype_val.contMDiffAt
  refine ⟨hF_sm, ?_⟩
  rw [Manifold.isTransverseToSubmanifold_def]
  intro z
  rw [Manifold.isTransverseToSubmanifoldAt_def]
  intro _
  rcases z with ⟨⟨q₀, a₀⟩, hz⟩
  have hq₀ : q₀ ∈ Set.pi Set.univ D.U := hz.1
  have hF_md : MDifferentiableAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J
      (perturbJetFamily D g_t) (q₀, a₀) :=
    (contMDiffAt_perturbJetFamily D g_t hq₀ a₀).mdifferentiableAt (by simp)
  have hsurj_amb : ∀ w : TangentSpace IPi_J (perturbJetFamily D g_t (q₀, a₀)),
      ∃ v : TangentSpace (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) (q₀, a₀),
        mfderiv (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J
          (perturbJetFamily D g_t) (q₀, a₀) v = w := by
    intro w
    have hFi_md : ∀ i : Fin (p + 1),
        MDifferentiableAt (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IJet
          (fun qa ↦ perturbJetFamily D g_t qa i) (q₀, a₀) :=
      fun i ↦
        (TauCeti.hasMFDerivAt_apply i (perturbJetFamily D g_t (q₀, a₀))).mdifferentiableAt.comp
          (q₀, a₀) hF_md
    have hcomp_i : ∀ (i : Fin (p + 1))
        (v : TangentSpace (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) (q₀, a₀)),
        mfderiv (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J
            (perturbJetFamily D g_t) (q₀, a₀) v i =
          mfderiv IPi_M IJet (fun q : Fin (p + 1) → M ↦ perturbJetFamily D g_t (q, a₀) i) q₀ v.1 +
            mfderiv 𝓘(ℝ, PerturbParam E p) IJet
              (fun a : PerturbParam E p ↦ perturbJetFamily D g_t (q₀, a) i) a₀ v.2 := by
      intro i v
      have h1 := DFunLike.congr_fun (mfderiv_comp (q₀, a₀)
        (TauCeti.hasMFDerivAt_apply (I := fun _ ↦ IJet) i
          (perturbJetFamily D g_t (q₀, a₀))).mdifferentiableAt hF_md) v
      rw [(TauCeti.hasMFDerivAt_apply (I := fun _ ↦ IJet) i
        (perturbJetFamily D g_t (q₀, a₀))).mfderiv] at h1
      exact h1.symm.trans (mfderiv_prod_eq_add_apply (hFi_md i))
    choose B' hB' using fun i : Fin (p + 1) ↦
      exists_left_inv_fderiv_chart_transition (IM := IM) (D.hW_src i (D.hUW i (hq₀ i (mem_univ i))))
    let w_mod : Fin (p + 1) → E × (E_p × (E →L[ℝ] E_p)) :=
      tangentSpaceCastModel IPi_J (perturbJetFamily D g_t (q₀, a₀)) w
    let dq_mod : Fin (p + 1) → E := fun i ↦ (w_mod i).1
    let dq : TangentSpace IPi_M q₀ := (tangentSpaceCastModel IPi_M q₀).symm dq_mod
    let r_mod : Fin (p + 1) → E × (E_p × (E →L[ℝ] E_p)) := fun i ↦
      tangentSpaceCastModel IJet (perturbJetFamily D g_t (q₀, a₀) i)
        (mfderiv IPi_M IJet (fun q : Fin (p + 1) → M ↦ perturbJetFamily D g_t (q, a₀) i) q₀ dq)
    let da_mod : PerturbParam E p := fun i ↦
      ((w_mod i).2.1 - (r_mod i).2.1 - ((w_mod i).2.2 - (r_mod i).2.2)
          (B' i (extChartAt IM (D.x₀ i) (q₀ i) - extChartAt IM (D.x₀ i) (D.x₀ i))),
       ((w_mod i).2.2 - (r_mod i).2.2).comp (B' i))
    let da : TangentSpace 𝓘(ℝ, PerturbParam E p) a₀ :=
      (tangentSpaceCastModel 𝓘(ℝ, PerturbParam E p) a₀).symm da_mod
    let v : TangentSpace (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) (q₀, a₀) :=
      (tangentSpaceCastModel (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) (q₀, a₀)).symm (dq_mod, da_mod)
    refine ⟨v, (tangentSpaceCastModel IPi_J (perturbJetFamily D g_t (q₀, a₀))).injective ?_⟩
    funext i
    change tangentSpaceCastModel IJet (perturbJetFamily D g_t (q₀, a₀) i)
      (mfderiv (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J
        (perturbJetFamily D g_t) (q₀, a₀) v i) = w_mod i
    have hv1 : v.1 = dq := rfl
    have hv2 : v.2 = da := rfl
    rw [hcomp_i i v, map_add, hv1, hv2, mfderiv_perturbJetFamily_a D g_t hq₀ a₀ i da]
    have hda_cast : tangentSpaceCastModel 𝓘(ℝ, PerturbParam E p) a₀ da = da_mod :=
      (tangentSpaceCastModel 𝓘(ℝ, PerturbParam E p) a₀).apply_symm_apply da_mod
    rw [hda_cast]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (r_mod i).1 + 0 = (w_mod i).1
      rw [add_zero]
      dsimp only [r_mod]
      rw [mfderiv_perturbJetFamily_fst_q D g_t hq₀ a₀ i dq]
      exact (tangentSpaceCastModel IPi_M q₀).apply_symm_apply dq_mod ▸ rfl
    · change (r_mod i).2.1 + ((w_mod i).2.1 - (r_mod i).2.1 - ((w_mod i).2.2 - (r_mod i).2.2)
        (B' i _) + (((w_mod i).2.2 - (r_mod i).2.2).comp (B' i)) _) = (w_mod i).2.1
      simp [sub_add_cancel]
    · change (r_mod i).2.2 + (((w_mod i).2.2 - (r_mod i).2.2).comp (B' i)).comp _ =
        (w_mod i).2.2
      rw [ContinuousLinearMap.comp_assoc, hB' i, ContinuousLinearMap.comp_id, add_sub_cancel]
  have hrange_top :
      LinearMap.range (mfderiv (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J
        (perturbJetFamily D g_t ∘ (Subtype.val : U_tot → (Fin (p + 1) → M) × PerturbParam E p))
        (⟨(q₀, a₀), hz⟩ : U_tot)).toLinearMap = ⊤ := by
    rw [TauCeti.Manifold.range_mfderiv_comp_subtype_val
      (⟨(q₀, a₀), hz⟩ : U_tot), LinearMap.range_eq_top]
    exact hsurj_amb
  change LinearMap.range (mfderiv (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J
      (perturbJetFamily D g_t ∘ (Subtype.val : U_tot → (Fin (p + 1) → M) × PerturbParam E p))
      (⟨(q₀, a₀), hz⟩ : U_tot)).toLinearMap ⊔
      Manifold.submanifoldTangentSubspace IPi_J (multiJetStratum (M := M) (F := E_p) IM (p + 1) k)
        ((perturbJetFamily D g_t ∘ (Subtype.val : U_tot → (Fin (p + 1) → M) × PerturbParam E p))
          (⟨(q₀, a₀), hz⟩ : U_tot)) = ⊤
  rw [hrange_top, top_sup_eq]

section BairePerturbation

open scoped TauCeti.ManifoldWeakWhitney

private theorem dense_avoidMultiCritFiber_on_chartTuple
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M] {p : ℕ}
    (f₀ : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    {k₀ : ℕ} (c : ContMDiffMap.StrongCkControl IM M ∞)
    (P : ChartTuple IM M p) :
    let E_p := EuclideanSpace ℝ (Fin p)
    let B : Set C^∞⟮IM, M; 𝓘(ℝ, E_p), E_p⟯ :=
      { g | ∀ i : c.ι, ContMDiffMap.chartCkSeminorm (c.center i) (c.compact i) k₀ (by simp)
        (g - f₀) ≤ c.tolerance i / 2 }
    Dense { g : B |
      ∀ x ∈ Set.pi Set.univ (fun i ↦ closure (P.1.1 i).1),
        (fun i : Fin (p + 1) ↦ Manifold.firstJetExt IM E_p g.1 (x i)) ∉
          MultiCritFiberSet IM p } := by
  dsimp only
  let E_p := EuclideanSpace ℝ (Fin p)
  let I_p := 𝓘(ℝ, E_p)
  let IJet := IM.prod 𝓘(ℝ, E_p × (E →L[ℝ] E_p))
  let IPi_M := ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IM
  let IPi_J := ModelWithCorners.pi fun _ : Fin (p + 1) ↦ IJet
  let B : Set C^∞⟮IM, M; I_p, E_p⟯ :=
    { g | ∀ i : c.ι, ContMDiffMap.chartCkSeminorm (c.center i) (c.compact i) k₀ (by simp)
      (g - f₀) ≤ c.tolerance i / 2 }
  let C_P : Set (Fin (p + 1) → M) := Set.pi Set.univ (fun i ↦ closure (P.1.1 i).1)
  let G_P : Set C^∞⟮IM, M; I_p, E_p⟯ :=
    { g | ∀ x ∈ C_P, (fun i : Fin (p + 1) ↦ Manifold.firstJetExt IM E_p g (x i)) ∉
      MultiCritFiberSet IM p }
  rw [dense_iff_inter_open]
  rintro U hU_open ⟨⟨g, hgB⟩, hgU⟩
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  have hgW : g ∈ W := hgU
  obtain ⟨s_w, r_w, hr_w, hball_w⟩ :=
    ((ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := IM) (M := M) (F := E_p) (n := ∞)
      ).mem_nhds_iff g W).mp (hW_open.mem_nhds hgW)
  let S_w := s_w.sup (ContMDiffMap.chartSeminormFamily (I := IM) (M := M) (F := E_p) (n := ∞))
  let D : ChartTupleData IM M p P := (exists_chartTupleData IM P).some
  let t : ℝ := min (1 / 2) (r_w / (4 * (S_w (g - f₀) + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num)
    (div_pos hr_w
      (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (apply_nonneg S_w _) zero_lt_one)))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_Sw : t * S_w (g - f₀) < r_w / 2 := by
    have h1 : t ≤ r_w / (4 * (S_w (g - f₀) + 1)) := min_le_right _ _
    have hpos : 0 < S_w (g - f₀) + 1 := add_pos_of_nonneg_of_pos (apply_nonneg S_w _) zero_lt_one
    have hmul : t * (S_w (g - f₀) + 1) ≤ r_w / 4 := by
      calc t * (S_w (g - f₀) + 1)
          ≤ (r_w / (4 * (S_w (g - f₀) + 1))) * (S_w (g - f₀) + 1) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = r_w / 4 := by field_simp [hpos.ne']
    nlinarith [apply_nonneg S_w (g - f₀)]
  let g_t : C^∞⟮IM, M; I_p, E_p⟯ := f₀ + (1 - t) • (g - f₀)
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := seminorm_linear_le_const_mul_norm S_w (perturbLin D)
  let K_all : Set M := ⋃ i : Fin (p + 1), tsupport (D.ρ i)
  have hK_all : IsCompact K_all := isCompact_iUnion fun i ↦ D.hρ_comp i
  let supp_img : c.ι → Set M := fun i ↦ (extChartAt IM (c.center i)).symm ''
    (Subtype.val '' (c.compact i : Set (extChartAt IM (c.center i)).target))
  let t_C : Finset c.ι := (c.locallyFinite.finite_nonempty_inter_compact hK_all).toFinset
  let S_C := t_C.sup fun i ↦
    ContMDiffMap.chartCkSeminorm (I := IM) (F := E_p) (n := ∞)
      (c.center i) (c.compact i) k₀ (by simp)
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ := seminorm_linear_le_const_mul_norm S_C (perturbLin D)
  let δ_min : ℝ := if hne : t_C.Nonempty then t_C.inf' hne (fun i ↦ c.tolerance i / 2) else 1
  have hδ_pos : 0 < δ_min := by
    dsimp only [δ_min]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun i _ ↦ half_pos (c.tolerance_pos i)
    · exact zero_lt_one
  let ε : ℝ := min (r_w / (2 * (C₁ + 1))) (t * δ_min / (C₂ + 1))
  have hε_pos : 0 < ε := lt_min
    (div_pos hr_w (mul_pos two_pos (add_pos_of_nonneg_of_pos hC₁_nonneg zero_lt_one)))
    (div_pos (mul_pos ht_pos hδ_pos) (add_pos_of_nonneg_of_pos hC₂_nonneg zero_lt_one))
  let U_tot : TopologicalSpace.Opens ((Fin (p + 1) → M) × PerturbParam E p) :=
    ⟨Set.pi Set.univ D.U ×ˢ Set.univ,
      (isOpen_set_pi Set.finite_univ fun i _ ↦ D.hU_open i).prod isOpen_univ⟩
  let F : U_tot → (Fin (p + 1) → Manifold.FirstJetSpace IM E_p M) :=
    fun z i ↦ Manifold.firstJetExt IM E_p (g_t + perturbLin D z.1.2) (z.1.1 i)
  have hF_sm : ContMDiff (IPi_M.prod 𝓘(ℝ, PerturbParam E p)) IPi_J ∞ F :=
    (isTransverse_perturbJetFamily D g_t (fun _ ↦ 0)).1
  let n : ℕ := Module.finrank ℝ E
  let K_bad : Finset (Fin (p + 1) → Fin (min n p + 1)) :=
    Finset.univ.filter fun k' ↦ (p ≤ n → ∀ i, 1 ≤ (k' i).1)
  have : SecondCountableTopology M := inferInstance
  have : ProperSpace (PerturbParam E p) := FiniteDimensional.proper ℝ _
  have : SecondCountableTopology (PerturbParam E p) := inferInstance
  have : LindelofSpace U_tot := inferInstance
  have hres : (⋂ k' ∈ K_bad, { a : PerturbParam E p |
      Manifold.IsTransverseToSubmanifold IPi_M IPi_J (Manifold.parametricSliceMap F a)
        (multiJetStratum (M := M) (F := E_p) IM (p + 1) (fun i ↦ (k' i).1)) }) ∈
      residual (PerturbParam E p) := by
    refine (Filter.biInter_finset_mem K_bad).mpr fun k' _ ↦ ?_
    have hk_le : ∀ i, (k' i).1 ≤ min (Module.finrank ℝ E) (Module.finrank ℝ E_p) := fun i ↦ by
      rw [finrank_euclideanSpace_fin]
      exact Nat.lt_succ_iff.mp (k' i).2
    have hZ_sub := isEmbeddedSubmanifold_multiJetStratum (I := IM) (M := M) (F := E_p)
      (Nat.succ_pos p) hk_le
    exact Manifold.mem_residual_setOf_isTransverseToSubmanifold_parametricSliceMap hF_sm hZ_sub
      (isTransverse_perturbJetFamily D g_t (fun i ↦ (k' i).1)).2
  obtain ⟨a, ha_ball, ha_trans⟩ :=
    (dense_of_mem_residual hres).inter_open_nonempty (Metric.ball 0 ε) Metric.isOpen_ball
      (Metric.nonempty_ball.2 hε_pos)
  have ha_norm : ‖a‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using ha_ball
  let h : C^∞⟮IM, M; I_p, E_p⟯ := g_t + perturbLin D a
  have hhW : h ∈ W := by
    refine hball_w ?_
    rw [Seminorm.mem_ball]
    have hdiff : h - g = (-t) • (g - f₀) + perturbLin D a := by
      dsimp only [h, g_t]
      rw [sub_smul, one_smul, neg_smul]
      abel
    have hC₁_lt : C₁ * ‖a‖ < r_w / 2 := by
      have h1 : ‖a‖ < r_w / (2 * (C₁ + 1)) := lt_of_lt_of_le ha_norm (min_le_left _ _)
      have hpos : 0 < C₁ + 1 := add_pos_of_nonneg_of_pos hC₁_nonneg zero_lt_one
      calc C₁ * ‖a‖
          ≤ (C₁ + 1) * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
        _ < (C₁ + 1) * (r_w / (2 * (C₁ + 1))) := mul_lt_mul_of_pos_left h1 hpos
        _ = r_w / 2 := by field_simp [hpos.ne']
    calc S_w (h - g)
        = S_w ((-t) • (g - f₀) + perturbLin D a) := by rw [hdiff]
      _ ≤ S_w ((-t) • (g - f₀)) + S_w (perturbLin D a) := map_add_le_add S_w _ _
      _ = t * S_w (g - f₀) + S_w (perturbLin D a) := by
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      _ ≤ t * S_w (g - f₀) + C₁ * ‖a‖ := add_le_add_right (hC₁ a) _
      _ < r_w / 2 + r_w / 2 := add_lt_add ht_Sw hC₁_lt
      _ = r_w := add_halves r_w
  have hhB : h ∈ B := by
    intro i
    let sem_i := ContMDiffMap.chartCkSeminorm (I := IM) (F := E_p) (n := ∞)
      (c.center i) (c.compact i) k₀ (by simp)
    have hdiff : h - f₀ = (1 - t) • (g - f₀) + perturbLin D a := by
      dsimp only [h, g_t]; abel
    have hgt_bound : sem_i ((1 - t) • (g - f₀)) ≤ (1 - t) * (c.tolerance i / 2) := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (hgB i) (by linarith)
    by_cases hi : i ∈ t_C
    · have hδ_le : δ_min ≤ c.tolerance i / 2 := by
        dsimp only [δ_min]
        split_ifs with hne
        · exact Finset.inf'_le _ hi
        · exact absurd ⟨i, hi⟩ hne
      have hC₂_lt : C₂ * ‖a‖ < t * δ_min := by
        have h1 : ‖a‖ < t * δ_min / (C₂ + 1) := lt_of_lt_of_le ha_norm (min_le_right _ _)
        have hpos : 0 < C₂ + 1 := add_pos_of_nonneg_of_pos hC₂_nonneg zero_lt_one
        calc C₂ * ‖a‖
            ≤ (C₂ + 1) * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
          _ < (C₂ + 1) * (t * δ_min / (C₂ + 1)) := mul_lt_mul_of_pos_left h1 hpos
          _ = t * δ_min := by field_simp [hpos.ne']
      have hsem_le : sem_i (perturbLin D a) ≤ S_C (perturbLin D a) :=
        Seminorm.le_def.mp (Finset.le_sup (f := fun j ↦ ContMDiffMap.chartCkSeminorm
          (I := IM) (F := E_p) (n := ∞) (c.center j) (c.compact j) k₀ (by simp)) hi) _
      have hstrict : sem_i (h - f₀) < c.tolerance i / 2 :=
        calc sem_i (h - f₀)
            ≤ sem_i ((1 - t) • (g - f₀)) + sem_i (perturbLin D a) := by
              rw [hdiff]; exact map_add_le_add sem_i _ _
          _ ≤ (1 - t) * (c.tolerance i / 2) + C₂ * ‖a‖ :=
              add_le_add hgt_bound (hsem_le.trans (hC₂ a))
          _ < (1 - t) * (c.tolerance i / 2) + t * δ_min := add_lt_add_right hC₂_lt _
          _ ≤ (1 - t) * (c.tolerance i / 2) + t * (c.tolerance i / 2) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hδ_le ht_pos.le) _
          _ = c.tolerance i / 2 := by ring
      exact hstrict.le
    · have hdisj : Disjoint (supp_img i) K_all := by
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne
        exact hi ((c.locallyFinite.finite_nonempty_inter_compact hK_all).mem_toFinset.mpr
          (Set.nonempty_iff_ne_empty.mpr hne))
      have hzero : sem_i (perturbLin D a) = 0 := by
        refine le_antisymm ((ContMDiffMap.chartCkSeminorm_le_iff _ _ _ _ _ le_rfl).mpr ?_)
          (apply_nonneg sem_i _)
        intro m _ z hz
        rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
        have hy_not : (extChartAt IM (c.center i)).symm z.1 ∉ K_all :=
          Set.disjoint_left.mp hdisj ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
        have hsymm_c : ContinuousAt (extChartAt IM (c.center i)).symm z.1 :=
          (continuousOn_extChartAt_symm (c.center i)).continuousAt
            ((isOpen_extChartAt_target (c.center i)).mem_nhds z.2)
        have hev0 : ((perturbLin D a : M → E_p) ∘ (extChartAt IM (c.center i)).symm) =ᶠ[𝓝 z.1]
            fun _ : E ↦ (0 : E_p) := by
          filter_upwards [hsymm_c.preimage_mem_nhds
            (hK_all.isClosed.isOpen_compl.mem_nhds hy_not)] with w hw
          exact perturbFun_eq_zero_of_notMem D hw a
        rw [iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target (c.center i)) z.2,
          (hev0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero_fun_local]
        simp
      calc sem_i (h - f₀)
          ≤ sem_i ((1 - t) • (g - f₀)) + sem_i (perturbLin D a) := by
            rw [hdiff]; exact map_add_le_add sem_i _ _
        _ ≤ (1 - t) * (c.tolerance i / 2) + 0 := by rw [hzero]; exact add_le_add_left hgt_bound 0
        _ ≤ c.tolerance i / 2 := by nlinarith [c.tolerance_pos i]
  have hhG : h ∈ G_P := by
    intro x hxC hcrit
    rw [mem_multiCritFiberSet_iff] at hcrit
    have hxU : x ∈ Set.pi Set.univ D.U := fun i _ ↦ D.hKU i (hxC i (mem_univ i))
    let j : Fin (p + 1) → Manifold.FirstJetSpace IM E_p M :=
      fun i ↦ Manifold.firstJetExt IM E_p h (x i)
    let k : Fin (p + 1) → ℕ := fun i ↦ Manifold.linearCorank (j i).2.2
    have hk_props : ∀ i, k i ≤ min n p ∧ (p ≤ n → 1 ≤ k i) := fun i ↦ by
      have h1 := (not_surjective_iff_linearCorank_mem (j i).2.2).mp (hcrit.1 i)
      rw [finrank_euclideanSpace_fin] at h1
      exact h1
    have hk_le : ∀ i, k i ≤ min n p := fun i ↦ (hk_props i).1
    have hk_pos : p ≤ n → ∀ i, 1 ≤ k i := fun hpn i ↦ (hk_props i).2 hpn
    let k' : Fin (p + 1) → Fin (min n p + 1) := fun i ↦ ⟨k i, Nat.lt_succ_of_le (hk_le i)⟩
    have hk'_mem : k' ∈ K_bad := Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk_pos⟩
    have htrans_k : Manifold.IsTransverseToSubmanifold IPi_M IPi_J
        (Manifold.parametricSliceMap F a) (multiJetStratum (M := M) (F := E_p) IM (p + 1) k) :=
      Set.mem_iInter₂.mp ha_trans k' hk'_mem
    have hk_le' : ∀ i, k i ≤ min (Module.finrank ℝ E) (Module.finrank ℝ E_p) := fun i ↦ by
      rw [finrank_euclideanSpace_fin]; exact hk_le i
    have hZ_sub := isEmbeddedSubmanifold_multiJetStratum (I := IM) (M := M) (F := E_p)
      (Nat.succ_pos p) hk_le'
    let x_sl : Manifold.parametricSliceOpens U_tot a := ⟨x, ⟨hxU, trivial⟩⟩
    have hj_mem : Manifold.parametricSliceMap F a x_sl ∈
        multiJetStratum (M := M) (F := E_p) IM (p + 1) k :=
      mem_multiJetStratum_iff.mpr ⟨fun i ↦ Manifold.mem_firstJetCorankStratum_iff.mpr rfl, hcrit.2⟩
    have hdim := Manifold.finrank_le_add_of_isTransverseToSubmanifoldAt (I := IPi_M) (J := IPi_J)
      (by simp) hZ_sub hj_mem ((Manifold.isTransverseToSubmanifold_def _ _ _ _).mp htrans_k x_sl)
    have hfin_Ep : Module.finrank ℝ E_p = p := finrank_euclideanSpace_fin
    have hdim_dom : Module.finrank ℝ (Fin (p + 1) → E) = (p + 1) * n := by
      simp [Module.finrank_pi_fintype, n]
    have hfin_clm : Module.finrank ℝ (E →L[ℝ] E_p) = n * p := by
      rw [(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E_p)).symm.finrank_eq,
        Module.finrank_linearMap, hfin_Ep]
    have hdim_cod : Module.finrank ℝ (Fin (p + 1) → E × (E_p × (E →L[ℝ] E_p))) =
        (p + 1) * (n + (p + n * p)) := by
      simp [Module.finrank_pi_fintype, Module.finrank_prod, hfin_clm, hfin_Ep, n]
    rw [hdim_dom, hdim_cod, hfin_Ep] at hdim
    change (p + 1) * (n + (p + n * p)) ≤
      (p + 1) * n + ((p + 1) * n + p +
        ∑ i : Fin (p + 1), (n * p - Manifold.corankCodim n p (k i))) at hdim
    have hsum_dc : (∑ i : Fin (p + 1), (n * p - Manifold.corankCodim n p (k i))) +
        ∑ i : Fin (p + 1), Manifold.corankCodim n p (k i) = (p + 1) * (n * p) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i : Fin (p + 1), (n * p - Manifold.corankCodim n p (k i) +
            Manifold.corankCodim n p (k i))
          = ∑ _i : Fin (p + 1), (n * p) := Finset.sum_congr rfl fun i _ ↦
            Nat.sub_add_cancel (Manifold.corankCodim_le_mul (hk_le i))
        _ = (p + 1) * (n * p) := by simp
    have hgt := codim_multiJetStratum_gt n p k hk_pos
    have hmul_p : (p + 1) * (n + (p + n * p)) =
        (p + 1) * n + (p + 1) * p + (p + 1) * (n * p) := by ring
    have hmul_p2 : (p + 1) * p = p * p + p := by ring
    omega
  exact ⟨⟨h, hhB⟩, hhW, hhG⟩

private theorem exists_mem_jetBasicOpen_not_hasDistinctCriticalFiber_euclidean
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M] {p : ℕ}
    (f₀ : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    {k₀ : ℕ} {O₀ : Set (Manifold.JetSpace IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) M
      (EuclideanSpace ℝ (Fin p)) k₀)}
    (hO₀ : IsOpen O₀)
    (hf₀ : f₀ ∈ Manifold.jetBasicOpen IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) k₀ O₀) :
    ∃ h : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯,
      h ∈ Manifold.jetBasicOpen IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) k₀ O₀ ∧
        ¬ Manifold.HasDistinctCriticalFiber IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) h (p + 1) := by
  let E_p := EuclideanSpace ℝ (Fin p)
  let I_p := 𝓘(ℝ, E_p)
  rcases Nat.eq_zero_or_pos p with rfl | _
  · refine ⟨f₀, hf₀, fun hcrit ↦ ?_⟩
    obtain ⟨y, q, -, hq⟩ := (Manifold.hasDistinctCriticalFiber_def _ _ _ _).mp hcrit
    apply (hq 0).1
    rw [TauCeti.isRegularPoint_iff]
    intro v
    exact ⟨0, (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (f₀ (q 0))).injective
      (Subsingleton.elim _ _)⟩
  · obtain ⟨c, hc_ord, _, hc_sub⟩ := exists_strongCkControl_subset_jetBasicOpen f₀ hO₀ hf₀
    let B : Set C^∞⟮IM, M; I_p, E_p⟯ :=
      { g | ∀ i : c.ι, ContMDiffMap.chartCkSeminorm (c.center i) (c.compact i) k₀ (by simp)
        (g - f₀) ≤ c.tolerance i / 2 }
    have hB_closed : IsClosed B := by
      have heq : B = ⋂ i : c.ι,
          (fun g : C^∞⟮IM, M; I_p, E_p⟯ ↦
            ContMDiffMap.chartCkSeminorm (c.center i) (c.compact i) k₀ (by simp) (g - f₀)) ⁻¹'
            Set.Iic (c.tolerance i / 2) := by
        ext g; simp [B]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Iic.preimage
        ((ContMDiffMap.continuous_chartCkSeminorm (c.center i) (c.compact i) k₀ (by simp)).comp
          (continuous_id.sub continuous_const))
    have : LocallyCompactSpace H := IM.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    have : SigmaCompactSpace M := inferInstance
    let _ := (ContMDiffMap.withSeminorms_manifoldWeakWhitney
      (I := IM) (M := M) (F := E_p) (n := ∞)).isTopologicalAddGroup
    let _ : UniformSpace C^∞⟮IM, M; I_p, E_p⟯ := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup C^∞⟮IM, M; I_p, E_p⟯ := isUniformAddGroup_of_addCommGroup
    have : CompleteSpace C^∞⟮IM, M; I_p, E_p⟯ := ContMDiffMap.completeSpace_manifoldWeakWhitney
    have : TopologicalSpace.MetrizableSpace C^∞⟮IM, M; I_p, E_p⟯ :=
      ContMDiffMap.metrizableSpace_manifoldWeakWhitney_of_sigmaCompact
    have : (uniformity C^∞⟮IM, M; I_p, E_p⟯).IsCountablyGenerated :=
      IsUniformAddGroup.uniformity_countably_generated
    have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace C^∞⟮IM, M; I_p, E_p⟯ :=
      inferInstance
    have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace B :=
      hB_closed.isCompletelyPseudoMetrizableSpace
    have : Countable (TopologicalSpace.countableBasis M) :=
      (TopologicalSpace.countable_countableBasis M).to_subtype
    have : Countable (ChartBasis IM M) :=
      Function.Injective.countable (f := fun b : ChartBasis IM M ↦ (⟨b.1, b.2.1⟩ :
        TopologicalSpace.countableBasis M)) fun _ _ h ↦
          Subtype.ext (congrArg (fun x : TopologicalSpace.countableBasis M ↦ x.1) h)
    let G : ChartTuple IM M p → Set B := fun P ↦
      { g : B | ∀ x ∈ Set.pi Set.univ (fun i ↦ closure (P.1.1 i).1),
        (fun i : Fin (p + 1) ↦ Manifold.firstJetExt IM E_p g.1 (x i)) ∉
          MultiCritFiberSet IM p }
    have hG_open : ∀ P : ChartTuple IM M p, IsOpen (G P) := fun P ↦
      (isOpen_avoidMultiCritFiber (isCompact_univ_pi fun i ↦ (P.1.1 i).2.2.1)).preimage
        continuous_subtype_val
    have hG_dense : ∀ P : ChartTuple IM M p, Dense (G P) :=
      dense_avoidMultiCritFiber_on_chartTuple f₀ c
    have hInter_dense : Dense (⋂ P : ChartTuple IM M p, G P) :=
      dense_iInter_of_isOpen hG_open hG_dense
    have hf₀B : f₀ ∈ B := fun i ↦ by
      simp only [sub_self, map_zero]
      exact (half_pos (c.tolerance_pos i)).le
    have : Nonempty B := ⟨⟨f₀, hf₀B⟩⟩
    obtain ⟨⟨h, hhB⟩, hhG⟩ := hInter_dense.nonempty
    refine ⟨h, hc_sub h (ContMDiffMap.StrongCkControl.mem_ball.mpr fun i ↦ ?_), fun hcrit ↦ ?_⟩
    · have hi := hhB i
      have hsem_eq : ContMDiffMap.chartCkSeminorm (I := IM) (F := E_p) (n := ∞)
          (c.center i) (c.compact i) c.order c.order_le (h - f₀) =
          ContMDiffMap.chartCkSeminorm (I := IM) (F := E_p) (n := ∞)
          (c.center i) (c.compact i) k₀ (by simp) (h - f₀) := by
        cases hc_ord; rfl
      rw [hsem_eq]
      exact hi.trans_lt (half_lt_self (c.tolerance_pos i))
    · obtain ⟨y, q, hq_inj, hq⟩ := (Manifold.hasDistinctCriticalFiber_def _ _ _ _).mp hcrit
      obtain ⟨P, hqP⟩ := exists_chartTuple_mem IM hq_inj
      refine Set.mem_iInter.mp hhG P q hqP
        (mem_multiCritFiberSet_iff.mpr ⟨fun i ↦ ?_, fun i₁ i₂ ↦ ?_⟩)
      · rw [Manifold.firstJetExt_deriv_eq_mfderiv
          ((h.contMDiff (q i)).mdifferentiableAt (by simp))]
        intro hsurj
        exact (hq i).1 ((TauCeti.isRegularPoint_iff (I := IM) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin p)))
          (f := ⇑h) (x := q i)).mpr hsurj)
      · rw [Manifold.firstJetExt_val, Manifold.firstJetExt_val, (hq i₁).2, (hq i₂).2]

end BairePerturbation

section PublicTheorems

open scoped Manifold.WhitneyCInf

/-- **Normal crossings avoidance in Euclidean target.** For a second-countable Hausdorff
finite-dimensional boundaryless smooth source manifold `M` and any smooth map
`f₀ : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯`, every strong
Whitney $C^\infty$-neighborhood `U` of `f₀` contains a smooth map `h` admitting no `p + 1`
distinct critical points in a common fiber. -/
theorem exists_mem_nhds_not_hasDistinctCriticalFiber_euclidean
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M] {p : ℕ}
    (f₀ : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯)
    {U : Set C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯}
    (hU : U ∈ 𝓝 f₀) :
    ∃ h : C^∞⟮IM, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p)⟯,
      h ∈ U ∧
        ¬ Manifold.HasDistinctCriticalFiber IM 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) h (p + 1) := by
  obtain ⟨k₀, O₀, hO₀, hf₀O₀, hO₀U⟩ := Manifold.mem_nhds_whitneyCInf_iff.mp hU
  obtain ⟨h, hhO₀, hh_crit⟩ :=
    exists_mem_jetBasicOpen_not_hasDistinctCriticalFiber_euclidean f₀ hO₀ hf₀O₀
  exact ⟨h, hO₀U hhO₀, hh_crit⟩

/-- **Normal crossings avoidance in a charted target.** Given a smooth map `g₀ : C^∞⟮IM, M; IN, N⟯`
whose image lies in an open set `V ⊆ N` diffeomorphic to `EuclideanSpace ℝ (Fin p)`, every strong
Whitney $C^\infty$-neighborhood `U` of `g₀` contains a smooth map `g` admitting no `p + 1`
distinct critical points in a common fiber. -/
theorem exists_mem_nhds_not_hasDistinctCriticalFiber_of_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    {p : ℕ} {V : TopologicalSpace.Opens N}
    (ψ : V ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin p))⟯ EuclideanSpace ℝ (Fin p))
    (g₀ : C^∞⟮IM, M; IN, N⟯) (hg₀V : ∀ x : M, g₀ x ∈ V)
    {U : Set C^∞⟮IM, M; IN, N⟯} (hU : U ∈ 𝓝 g₀) :
    ∃ g : C^∞⟮IM, M; IN, N⟯,
      g ∈ U ∧ ¬ Manifold.HasDistinctCriticalFiber IM IN g (p + 1) := by
  let E_p := EuclideanSpace ℝ (Fin p)
  let I_p := 𝓘(ℝ, E_p)
  let φ : C^∞⟮I_p, E_p; IN, N⟯ :=
    ⟨fun y ↦ ((ψ.symm y : V) : N), contMDiff_subtype_val.comp ψ.symm.contMDiff⟩
  let f₀ : C^∞⟮IM, M; I_p, E_p⟯ :=
    ⟨fun x ↦ ψ ⟨g₀ x, hg₀V x⟩,
      ψ.contMDiff.comp ((TauCeti.ContMDiff.subtypeVal_comp_iff V
        (fun x ↦ ⟨g₀ x, hg₀V x⟩)).1 g₀.contMDiff)⟩
  have hcomp_eq : φ.comp f₀ = g₀ := by
    ext x
    change ((ψ.symm (ψ ⟨g₀ x, hg₀V x⟩) : V) : N) = g₀ x
    exact congrArg Subtype.val (ψ.symm_apply_apply ⟨g₀ x, hg₀V x⟩)
  have hpre_nhds : (fun f : C^∞⟮IM, M; I_p, E_p⟯ ↦ φ.comp f) ⁻¹' U ∈ 𝓝 f₀ := by
    have hcont : Continuous (fun f : C^∞⟮IM, M; I_p, E_p⟯ ↦ φ.comp f) :=
      continuous_postcomp_whitneyCInf (IM := IM) φ
    exact hcont.continuousAt.preimage_mem_nhds (by rwa [hcomp_eq])
  obtain ⟨h, hh_pre, hh_crit⟩ :=
    exists_mem_nhds_not_hasDistinctCriticalFiber_euclidean f₀ hpre_nhds
  refine ⟨φ.comp h, hh_pre, ?_⟩
  rw [show (φ.comp h : M → N) = fun x ↦ ((ψ.symm (h x) : V) : N) from rfl,
    hasDistinctCriticalFiber_diffeomorph_opens_iff ψ h (p + 1)]
  exact hh_crit

/-- **Basic jet open set form of normal crossings avoidance.** Given `g₀ : C^∞⟮IM, M; IN, N⟯`
mapping into a Euclidean coordinate chart `V ≃ₘ^∞ ℝ^p` and belonging to a basic jet open set
`Manifold.jetBasicOpen IM IN k O` (`IsOpen O`), there exists `g ∈ Manifold.jetBasicOpen IM IN k O`
admitting no `p + 1` distinct critical points in a common fiber. -/
theorem exists_mem_jetBasicOpen_not_hasDistinctCriticalFiber_of_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    {p : ℕ} {V : TopologicalSpace.Opens N}
    (ψ : V ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin p))⟯ EuclideanSpace ℝ (Fin p))
    (g₀ : C^∞⟮IM, M; IN, N⟯) (hg₀V : ∀ x : M, g₀ x ∈ V)
    {k : ℕ} {O : Set (Manifold.JetSpace IM IN M N k)}
    (hO : IsOpen O) (hg₀O : g₀ ∈ Manifold.jetBasicOpen IM IN k O) :
    ∃ g : C^∞⟮IM, M; IN, N⟯,
      g ∈ Manifold.jetBasicOpen IM IN k O ∧ ¬ Manifold.HasDistinctCriticalFiber IM IN g (p + 1) :=
  exists_mem_nhds_not_hasDistinctCriticalFiber_of_diffeomorph ψ g₀ hg₀V
    ((Manifold.isOpen_jetBasicOpen hO).mem_nhds hg₀O)

/-- **Topological normal crossings avoidance in a charted target.** Given `g₀ : C^∞⟮IM, M; IN, N⟯`
mapping into a Euclidean coordinate chart `V ≃ₘ^∞ ℝ^p`, every strong Whitney $C^\infty$-neighborhood
`U` of `g₀` contains a smooth map `g` admitting no `p + 1` distinct topologically critical points
in a common fiber. -/
theorem exists_mem_nhds_not_hasDistinctTopCriticalFiber_of_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    {p : ℕ} {V : TopologicalSpace.Opens N}
    (ψ : V ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin p))⟯ EuclideanSpace ℝ (Fin p))
    (g₀ : C^∞⟮IM, M; IN, N⟯) (hg₀V : ∀ x : M, g₀ x ∈ V)
    {U : Set C^∞⟮IM, M; IN, N⟯} (hU : U ∈ 𝓝 g₀) :
    ∃ g : C^∞⟮IM, M; IN, N⟯,
      g ∈ U ∧ ¬ Manifold.HasDistinctTopCriticalFiber g (p + 1) := by
  obtain ⟨g, hgU, hg_crit⟩ :=
    exists_mem_nhds_not_hasDistinctCriticalFiber_of_diffeomorph ψ g₀ hg₀V hU
  exact ⟨g, hgU, fun htop ↦ hg_crit
    (Manifold.hasDistinctCriticalFiber_of_hasDistinctTopCriticalFiber g.contMDiff (by simp) htop)⟩

/-- **Basic jet open set form of topological normal crossings avoidance.** Given
`g₀ : C^∞⟮IM, M; IN, N⟯` mapping into a Euclidean coordinate chart `V ≃ₘ^∞ ℝ^p` and belonging to
`Manifold.jetBasicOpen IM IN k O` (`IsOpen O`), there exists `g ∈ Manifold.jetBasicOpen IM IN k O`
admitting no `p + 1` distinct topologically critical points in a common fiber. -/
theorem exists_mem_jetBasicOpen_not_hasDistinctTopCriticalFiber_of_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    [SecondCountableTopology M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]
    {p : ℕ} {V : TopologicalSpace.Opens N}
    (ψ : V ≃ₘ^∞⟮IN, 𝓘(ℝ, EuclideanSpace ℝ (Fin p))⟯ EuclideanSpace ℝ (Fin p))
    (g₀ : C^∞⟮IM, M; IN, N⟯) (hg₀V : ∀ x : M, g₀ x ∈ V)
    {k : ℕ} {O : Set (Manifold.JetSpace IM IN M N k)}
    (hO : IsOpen O) (hg₀O : g₀ ∈ Manifold.jetBasicOpen IM IN k O) :
    ∃ g : C^∞⟮IM, M; IN, N⟯,
      g ∈ Manifold.jetBasicOpen IM IN k O ∧ ¬ Manifold.HasDistinctTopCriticalFiber g (p + 1) :=
  exists_mem_nhds_not_hasDistinctTopCriticalFiber_of_diffeomorph ψ g₀ hg₀V
    ((Manifold.isOpen_jetBasicOpen hO).mem_nhds hg₀O)

end PublicTheorems

end NormalCrossingsAvoidance

end Papers.arxiv_2301_01553
