module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Earnest Akofor, "On Quasiconvexity of
   Precompact-Subset Spaces", arXiv:2308.07725, https://arxiv.org/abs/2308.07725, DOI:
   https://doi.org/10.1007/s41478-024-00827-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.PrecompactClosed
public import PaperLib.Topology.MetricSpace.Quasiconvex

/-!
# Hyperspace Subspaces, Path Reparametrization, and Subset Connectivity

Section 2–3 preliminaries for Lipschitz paths and quasiconvexity in metric hyperspaces: regulated
subset spaces $\mathcal{H}(X; C)$, co-finite subset spaces $FS^n(X)$, stable covering subspaces
and completion lifts, arclength factorization and quasigeodesic bridges, relation types and
proximal realization, and subset connectivity with witnesses on `ℝ`.

## Main declarations
- `RegulatedSubsets`, `RegulatedSubsets.toBoundedClosed`, `RegulatedSubsets.ofBoundedClosed`,
  `RegulatedSubsets.equivBoundedClosed`, `RegulatedSubsets.not_isBounded_of_not_isBounded`,
  `RegulatedSubsets.not_exists_singleton_of_not_isBounded`, `RegulatedSubsets.not_exists_covering`,
  `RegulatedSubsets.not_exists_nonempty_stable`, `regulatedSubsets_bounded_tfae`, `CoFiniteSubset`.
- `IsCoveringSubspace`, `IsStableSubspace`, `IsStableCoveringSubspace`, `IsCoveringPrecompact`,
  `IsStablePrecompact`, `IsStableCoveringPrecompact`, `IsCoveringCompacts`, `IsStableCompacts`,
  `IsStableCoveringCompacts`, `completionLift`, `isStableCoveringCompacts_completionLift`.
- `hausdorffDist_eq_sInf_closedThickening`, `constSpeedPar`, `constSpeedPar_normalized`,
  `constSpeedRP`, `not_eVariationOn_eq_of_range_eq`, `geodLength`, `geodLength_geodesic`,
  `qgeodCharLmm_fst`, `qgeodCharLmm_snd`, `not_isQuasigeodesicPath_without_subinterval_len`,
  `geodCharLmm`, `intrinsic_isLengthSpace_of_rectifiablyConnected`,
  `intrinsic_isGeodesicSpace_of_minimallyConnected`.
- `IsLeftCompleteRel`, `IsRightCompleteRel`, `IsCompleteRel`, `IsReducedRel`,
  `IsReducedCompleteRel`, `IsProximalRelWith`, `IsProximalRel`, `IsDenselyCompleteRel`,
  `exists_proximalRelWith_isCompleteRel_of_one_lt`,
  `exists_proximalRel_isCompleteRel_of_nonemptyCompacts`, `isBounded_sUnion_of_isBounded`,
  `precompact_sUnion_of_isCompact`, `compact_sUnion_of_isCompact`,
  `exists_pointwise_cauchySeq_of_countable`, `exists_pointwise_tendsto_of_countable`, `gluLmm`,
  `factznProp`, `IsLipschitzXConnected`, `IsLipschitzWeaklyXConnected`,
  `IsLipschitzDenseWeaklyXConnected`, `IsLipschitzXConnected.toIsLipschitzDenseWeaklyXConnected`.

## Source correspondence
- `main.tex`: Section 2 (`\label{MSpGeodesics}`:
  `\label{HaudDist}`, `\label{SspItem1}`–`\label{SspItem3}`, and lines 282–292) and Section 3
  (`\label{SSpGeodesics}`: `\label{RelTypeDfn}`).

## Formalization Notes
- **`PathLenDfn` parametrization invariance**: `main.tex:216` claims `η ~ γ → ℓ(γ) = ℓ(η)` where
  `η ~ γ` requires only matching endpoints and `range η = range γ`;
  `not_eVariationOn_eq_of_range_eq` witnesses `ℓ(γ) ≠ ℓ(η)` for `p(t) = t (4t - 3)^2` vs `t` on
  `[0, 1]`.
- **`QgeodCharLmm(ii)` denominator fix**: `\label{QgeodCharLmm}`(ii) omits `(t (i + 1) - t i)` in
  `((t (i + 1) - t i) * dist (γ 0) (γ 1))`; `qgeodCharLmm_snd` uses
  `Metric.IsQuasigeodesicPath.of_partition_div`, and
  `not_isQuasigeodesicPath_without_subinterval_len` witnesses failure of the unscaled formula on
  `[0, 1/4] ∪ [1/4, 1]`.
- **`DenseCompl` trace-density guard**: weak connectivity in `\label{DenseCompl}` requires
  `closure (closure {c t | c ∈ S} ∩ range (↑)) = closure {c t | c ∈ S}` so completion points do
  not drop out on intersection with `X`; `IsLipschitzDenseWeaklyXConnected` enforces it. -/

@[expose] public section

open Metric Set TopologicalSpace UniformSpace
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2308_07725

/-! ### Regulated Subset Spaces and Co-Finite Subsets -/

private lemma isBounded_of_hausdorffEDist_ne_top {X : Type*} [MetricSpace X] {s t : Set X}
    (hs : s.Nonempty) (hsb : Bornology.IsBounded s) (hfin : Metric.hausdorffEDist s t ≠ ⊤) :
    Bornology.IsBounded t := by
  obtain ⟨x₀, hx₀⟩ := hs; obtain ⟨R, hR⟩ := hsb.subset_closedBall x₀
  let r : ℝ := (Metric.hausdorffEDist s t).toReal + 1
  have hr_lt : Metric.hausdorffEDist t s < ENNReal.ofReal r := by
    rw [Metric.hausdorffEDist_comm, ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  rw [Metric.isBounded_iff_subset_closedBall x₀]; refine ⟨r + R, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy hr_lt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hyx
  exact (dist_triangle y x x₀).trans (add_le_add hyx.le (hR hx))

/-- The $C$-regulated subset space $\mathcal{H}(X; C)$ of nonempty closed subsets near `C`. -/
@[ext] structure RegulatedSubsets (X : Type*) [MetricSpace X] (C : Closeds X) where
  /-- The underlying closed subset of `X`. -/
  toCloseds : Closeds X
  /-- Nonemptiness of the underlying set. -/
  nonempty' : (toCloseds : Set X).Nonempty
  /-- Finiteness of the Hausdorff extended distance to `C`. -/
  hausdorffEDist_ne_top' : Metric.hausdorffEDist (toCloseds : Set X) (C : Set X) ≠ ⊤

namespace RegulatedSubsets
variable {X : Type*} [MetricSpace X] {C : Closeds X}
/-- `SetLike` instance viewing `A : RegulatedSubsets X C` as a subset of `X`. -/
instance instSetLike : SetLike (RegulatedSubsets X C) X where
  coe A := (A.toCloseds : Set X)
  coe_injective A B h := by cases A; cases B; congr 1; exact SetLike.coe_injective h
/-- Unfolding of coercion from `RegulatedSubsets X C` to `Set X`. -/
theorem coe_def (A : RegulatedSubsets X C) : (A : Set X) = (A.toCloseds : Set X) := rfl
/-- Membership in `RegulatedSubsets.mk`. -/
@[simp, grind =] theorem mem_mk {s hn hf x} : x ∈ mk (C := C) s hn hf ↔ x ∈ s := Iff.rfl
/-- Coercion of `RegulatedSubsets.mk` to `Set X`. -/
@[simp, grind =] theorem coe_mk {s hn hf} : (mk (C := C) s hn hf : Set X) = (s : Set X) := rfl
/-- The underlying set of a `RegulatedSubsets X C` element is nonempty. -/
theorem nonempty (A : RegulatedSubsets X C) : (A : Set X).Nonempty := A.nonempty'
/-- The underlying set of a `RegulatedSubsets X C` element is closed. -/
theorem isClosed (A : RegulatedSubsets X C) : IsClosed (A : Set X) := A.toCloseds.isClosed
/-- Every `A : RegulatedSubsets X C` lies at finite Hausdorff extended distance from `C`. -/
theorem hausdorffEDist_ne_top_base (A : RegulatedSubsets X C) :
    Metric.hausdorffEDist (A : Set X) (C : Set X) ≠ ⊤ := A.hausdorffEDist_ne_top'
/-- Any two elements of `RegulatedSubsets X C` have finite Hausdorff extended distance. -/
theorem hausdorffEDist_ne_top (A B : RegulatedSubsets X C) :
    Metric.hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨A.hausdorffEDist_ne_top_base,
    by rw [Metric.hausdorffEDist_comm]; exact B.hausdorffEDist_ne_top_base⟩)
    Metric.hausdorffEDist_triangle
/-- The Hausdorff metric on `RegulatedSubsets X C`. -/
noncomputable instance instMetricSpace : MetricSpace (RegulatedSubsets X C) where
  dist A B := Metric.hausdorffDist (A : Set X) (B : Set X)
  dist_self _ := Metric.hausdorffDist_self_zero; dist_comm _ _ := Metric.hausdorffDist_comm
  dist_triangle A B _ := Metric.hausdorffDist_triangle (hausdorffEDist_ne_top A B)
  eq_of_dist_eq_zero {A B} h := SetLike.coe_injective <|
    (A.isClosed.hausdorffDist_zero_iff_eq B.isClosed (hausdorffEDist_ne_top A B)).mp h
/-- Unfolding of distance on `RegulatedSubsets X C` as Hausdorff distance. -/
theorem dist_def (A B : RegulatedSubsets X C) :
    dist A B = Metric.hausdorffDist (A : Set X) (B : Set X) := rfl
/-- The extended distance on `RegulatedSubsets X C` equals `Metric.hausdorffEDist`. -/
theorem edist_eq_hausdorffEDist (A B : RegulatedSubsets X C) :
    edist A B = Metric.hausdorffEDist (A : Set X) (B : Set X) := by
  rw [edist_dist, dist_def, Metric.hausdorffDist, ENNReal.ofReal_toReal (hausdorffEDist_ne_top A B)]
/-- If `C` is empty, then `RegulatedSubsets X C` is empty. -/
theorem isEmpty_of_not_nonempty (hC : ¬ (C : Set X).Nonempty) : IsEmpty (RegulatedSubsets X C) :=
  ⟨fun A ↦ hC (Metric.nonempty_of_hausdorffEDist_ne_top A.nonempty A.hausdorffEDist_ne_top_base)⟩
/-- Any inhabitant of `RegulatedSubsets X C` forces `C` to be nonempty. -/
theorem nonempty_base (A : RegulatedSubsets X C) : (C : Set X).Nonempty :=
  Metric.nonempty_of_hausdorffEDist_ne_top A.nonempty A.hausdorffEDist_ne_top_base
/-- Any `A : RegulatedSubsets X C` is bounded whenever `C` is bounded. -/
theorem isBounded (A : RegulatedSubsets X C) (hCb : Bornology.IsBounded (C : Set X)) :
    Bornology.IsBounded (A : Set X) := isBounded_of_hausdorffEDist_ne_top A.nonempty_base hCb
  (by rw [Metric.hausdorffEDist_comm]; exact A.hausdorffEDist_ne_top_base)
/-- If some `A : RegulatedSubsets X C` is bounded, then `C` is bounded. -/
theorem isBounded_base_of_isBounded (A : RegulatedSubsets X C)
    (hA : Bornology.IsBounded (A : Set X)) : Bornology.IsBounded (C : Set X) :=
  isBounded_of_hausdorffEDist_ne_top A.nonempty hA A.hausdorffEDist_ne_top_base
/-- If `C` is unbounded, no element of `RegulatedSubsets X C` is bounded. -/
theorem not_isBounded_of_not_isBounded (hC : ¬ Bornology.IsBounded (C : Set X))
    (A : RegulatedSubsets X C) : ¬ Bornology.IsBounded (A : Set X) :=
  fun hA ↦ hC (A.isBounded_base_of_isBounded hA)
/-- If `C` is unbounded, no element of `RegulatedSubsets X C` is finite. -/
theorem not_finite_of_not_isBounded (hC : ¬ Bornology.IsBounded (C : Set X))
    (A : RegulatedSubsets X C) : ¬ (A : Set X).Finite :=
  fun hfin ↦ A.not_isBounded_of_not_isBounded hC hfin.isBounded
/-- If `C` is unbounded, no singleton `{x}` equals any `A : RegulatedSubsets X C`. -/
theorem ne_singleton_of_not_isBounded (hC : ¬ Bornology.IsBounded (C : Set X))
    (A : RegulatedSubsets X C) (x : X) : (A : Set X) ≠ {x} :=
  fun hx ↦ A.not_finite_of_not_isBounded hC (hx ▸ Set.finite_singleton x)
/-- If `C` is unbounded, no singleton belongs to `RegulatedSubsets X C`. -/
theorem not_exists_singleton_of_not_isBounded (hC : ¬ Bornology.IsBounded (C : Set X)) (x : X) :
    ¬ ∃ A : RegulatedSubsets X C, (A : Set X) = {x} :=
  fun ⟨A, hA⟩ ↦ A.ne_singleton_of_not_isBounded hC x hA
/-- Forgetful map `RegulatedSubsets X C → ClosedBoundeds X` when `C` is bounded. -/
def toBoundedClosed (A : RegulatedSubsets X C) (hCb : Bornology.IsBounded (C : Set X)) :
    ClosedBoundeds X where
  carrier := A; isClosedBounded' := ⟨A.nonempty, A.isClosed, A.isBounded hCb⟩
/-- Unfolding of `RegulatedSubsets.toBoundedClosed`. -/
theorem toBoundedClosed_def (A : RegulatedSubsets X C) {hCb} :
    (A.toBoundedClosed hCb : Set X) = A := rfl
/-- Coercion of `A.toBoundedClosed hCb` to a set equals `(A : Set X)`. -/
@[simp, grind =] theorem coe_toBoundedClosed (A : RegulatedSubsets X C) {hCb} :
    (A.toBoundedClosed hCb : Set X) = A := rfl
/-- `RegulatedSubsets.toBoundedClosed` preserves Hausdorff distance. -/
@[simp, grind =] theorem dist_toBoundedClosed (A B : RegulatedSubsets X C) {hCb} :
    dist (A.toBoundedClosed hCb) (B.toBoundedClosed hCb) = dist A B := rfl
/-- Embed `ClosedBoundeds X` into `RegulatedSubsets X C` when `C` is nonempty and bounded. -/
def ofBoundedClosed (B : ClosedBoundeds X)
    (hCne : (C : Set X).Nonempty) (hCb : Bornology.IsBounded (C : Set X)) :
    RegulatedSubsets X C := ⟨⟨B, B.isClosed⟩, B.nonempty,
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded B.nonempty hCne B.isBounded hCb⟩
/-- Unfolding of `RegulatedSubsets.ofBoundedClosed`. -/
theorem ofBoundedClosed_def (B : ClosedBoundeds X)
    {hCne : (C : Set X).Nonempty} {hCb : Bornology.IsBounded (C : Set X)} :
    (ofBoundedClosed B hCne hCb : Set X) = B := rfl
/-- Coercion of `RegulatedSubsets.ofBoundedClosed B hCne hCb` to a set equals `(B : Set X)`. -/
@[simp, grind =] theorem coe_ofBoundedClosed
    (B : ClosedBoundeds X) {hCne : (C : Set X).Nonempty} {hCb : Bornology.IsBounded (C : Set X)} :
    (ofBoundedClosed B hCne hCb : Set X) = B := rfl
/-- `RegulatedSubsets.ofBoundedClosed` preserves Hausdorff distance. -/
@[simp, grind =] theorem dist_ofBoundedClosed
    (A B : ClosedBoundeds X) {hCne : (C : Set X).Nonempty}
    {hCb : Bornology.IsBounded (C : Set X)} :
    dist (ofBoundedClosed A hCne hCb) (ofBoundedClosed B hCne hCb) = dist A B := rfl
/-- Isometric equivalence `RegulatedSubsets X C ≃ᵢ ClosedBoundeds X` for nonempty bounded `C`. -/
noncomputable def equivBoundedClosed (hCne : (C : Set X).Nonempty)
    (hCb : Bornology.IsBounded (C : Set X)) : RegulatedSubsets X C ≃ᵢ ClosedBoundeds X :=
  { toFun := fun A ↦ A.toBoundedClosed hCb, invFun := fun B ↦ ofBoundedClosed B hCne hCb
    left_inv := fun _ ↦ SetLike.coe_injective rfl, right_inv := fun _ ↦ SetLike.coe_injective rfl
    isometry_toFun := Isometry.of_dist_eq fun A B ↦ dist_toBoundedClosed A B }
/-- Evaluation of `RegulatedSubsets.equivBoundedClosed`. -/
@[simp, grind =] theorem equivBoundedClosed_apply {hCne : (C : Set X).Nonempty}
    {hCb : Bornology.IsBounded (C : Set X)} (A : RegulatedSubsets X C) :
    equivBoundedClosed hCne hCb A = A.toBoundedClosed hCb := rfl
/-- Evaluation of the inverse of `RegulatedSubsets.equivBoundedClosed`. -/
@[simp, grind =] theorem equivBoundedClosed_symm_apply {hCne : (C : Set X).Nonempty}
    {hCb : Bornology.IsBounded (C : Set X)} (B : ClosedBoundeds X) :
    (equivBoundedClosed hCne hCb).symm B = ofBoundedClosed B hCne hCb := rfl
/-- If `C` is nonempty and unbounded, no subspace `J ⊆ RegulatedSubsets X C` contains all
singletons `{x}`. -/
theorem not_exists_covering (hCne : (C : Set X).Nonempty)
    (hCb : ¬ Bornology.IsBounded (C : Set X)) (J : Set (RegulatedSubsets X C)) :
    ¬ ∀ x : X, ∃ A ∈ J, (A : Set X) = {x} := fun hcov ↦ by
  obtain ⟨x₀, -⟩ := hCne
  obtain ⟨A, -, hA⟩ := hcov x₀
  exact A.ne_singleton_of_not_isBounded hCb x₀ hA
/-- If `C` is unbounded, no nonempty subspace `J ⊆ RegulatedSubsets X C` is stable in the sense
that `BCl(A) ⊆ J` for every `A ∈ J`. -/
theorem not_exists_nonempty_stable (hCb : ¬ Bornology.IsBounded (C : Set X))
    (J : Set (RegulatedSubsets X C)) (hJne : J.Nonempty) :
    ¬ ∀ A ∈ J, ∀ D : ClosedBoundeds X, (D : Set X) ⊆ A → ∃ B ∈ J, (B : Set X) = D := fun hst ↦ by
  obtain ⟨A, hAJ⟩ := hJne
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  obtain ⟨B, -, hB⟩ := hst A hAJ (ClosedBoundeds.singleton x₀) (singleton_subset_iff.mpr hx₀)
  exact B.ne_singleton_of_not_isBounded hCb x₀ hB
/-- Equivalence characterization for a nonempty closed `C : Closeds X`:
`RegulatedSubsets X C` meets `ClosedBoundeds X` iff `C` is bounded iff `RegulatedSubsets X C`
coincides with `ClosedBoundeds X`. -/
theorem regulatedSubsets_bounded_tfae (hCne : (C : Set X).Nonempty) :
    List.TFAE [∃ A : RegulatedSubsets X C, Bornology.IsBounded (A : Set X),
      Bornology.IsBounded (C : Set X),
      (∀ A : RegulatedSubsets X C, Bornology.IsBounded (A : Set X)) ∧
        ∀ B : ClosedBoundeds X, ∃ A : RegulatedSubsets X C, (A : Set X) = B] := by
  tfae_have 1 → 2 := fun ⟨A, hA⟩ ↦ A.isBounded_base_of_isBounded hA
  tfae_have 2 → 3 := fun hCb ↦ ⟨fun A ↦ A.isBounded hCb,
    fun B ↦ ⟨ofBoundedClosed B hCne hCb, rfl⟩⟩
  tfae_have 3 → 1 := fun ⟨hAll, _⟩ ↦
    ⟨⟨C, hCne, by simp⟩, hAll ⟨C, hCne, by simp⟩⟩
  tfae_finish
end RegulatedSubsets

section CoFiniteSubset
/-- The co-finite-subset space $FS^n(X) = \{A \in \mathrm{FS}(X) : n \le |A|\}$. -/
def CoFiniteSubset (X : Type*) (n : ℕ) : Set (NonemptyFinset X) :=
  {A : NonemptyFinset X | n ≤ A.1.card}
/-- Unfolding of `CoFiniteSubset`. -/
theorem coFiniteSubset_def (X : Type*) (n : ℕ) :
    CoFiniteSubset X n = {A : NonemptyFinset X | n ≤ A.1.card} := rfl
/-- Membership characterization for `CoFiniteSubset`. -/
@[simp, grind =] theorem mem_coFiniteSubset {X : Type*} {n : ℕ} {A : NonemptyFinset X} :
    A ∈ CoFiniteSubset X n ↔ n ≤ A.1.card := Iff.rfl
/-- Every nonempty finite subset has cardinality at least `1`, so `CoFiniteSubset X 1 = univ`. -/
@[simp] theorem coFiniteSubset_one (X : Type*) : CoFiniteSubset X 1 = univ :=
  eq_univ_iff_forall.mpr fun A ↦ A.2.card_pos
/-- A singleton lies in `CoFiniteSubset X n` if and only if `n ≤ 1`. -/
@[grind =] theorem ofSingleton_mem_coFiniteSubset_iff {X : Type*} {n : ℕ} (x : X) :
    NonemptyFinset.ofSingleton x ∈ CoFiniteSubset X n ↔ n ≤ 1 := by simp [mem_coFiniteSubset]
/-- No singleton belongs to `CoFiniteSubset X n` when `2 ≤ n`. -/
theorem ofSingleton_notMem_coFiniteSubset {X : Type*} {n : ℕ} (hn : 2 ≤ n) (x : X) :
    NonemptyFinset.ofSingleton x ∉ CoFiniteSubset X n := by
  rw [ofSingleton_mem_coFiniteSubset_iff]; omega
end CoFiniteSubset
/-! ### Covering, Stable, and Stable Covering Subspaces -/
section BoundedAndPrecompact
variable {X : Type*} [MetricSpace X]
/-- A subspace `J ⊆ ClosedBoundeds X` is covering if it contains every singleton `{x}`. -/
def IsCoveringSubspace (J : Set (ClosedBoundeds X)) : Prop := ∀ x, ClosedBoundeds.singleton x ∈ J
/-- Unfolding of `IsCoveringSubspace`. -/
theorem isCoveringSubspace_def (J : Set (ClosedBoundeds X)) :
    IsCoveringSubspace J = ∀ x, ClosedBoundeds.singleton x ∈ J := rfl
/-- Equivalence characterization of `IsCoveringSubspace`. -/
@[simp, grind =] theorem isCoveringSubspace_iff {J : Set (ClosedBoundeds X)} :
    IsCoveringSubspace J ↔ ∀ x, ClosedBoundeds.singleton x ∈ J := Iff.rfl
/-- A subspace `J ⊆ ClosedBoundeds X` is stable if it is downward closed under inclusion. -/
def IsStableSubspace (J : Set (ClosedBoundeds X)) : Prop :=
  ∀ C ∈ J, ∀ D : ClosedBoundeds X, (D : Set X) ⊆ C → D ∈ J
/-- Unfolding of `IsStableSubspace`. -/
theorem isStableSubspace_def (J : Set (ClosedBoundeds X)) :
    IsStableSubspace J = ∀ C ∈ J, ∀ D : ClosedBoundeds X, (D : Set X) ⊆ C → D ∈ J := rfl
/-- Equivalence characterization of `IsStableSubspace`. -/
@[simp, grind =] theorem isStableSubspace_iff {J : Set (ClosedBoundeds X)} :
    IsStableSubspace J ↔ ∀ C ∈ J, ∀ D : ClosedBoundeds X, (D : Set X) ⊆ C → D ∈ J := Iff.rfl
/-- A subspace `J ⊆ ClosedBoundeds X` is stable covering if it is covering and stable. -/
def IsStableCoveringSubspace (J : Set (ClosedBoundeds X)) : Prop :=
  IsCoveringSubspace J ∧ IsStableSubspace J
/-- Unfolding of `IsStableCoveringSubspace`. -/
theorem isStableCoveringSubspace_def (J : Set (ClosedBoundeds X)) :
    IsStableCoveringSubspace J = (IsCoveringSubspace J ∧ IsStableSubspace J) := rfl
/-- Equivalence characterization of `IsStableCoveringSubspace`. -/
@[simp, grind =] theorem isStableCoveringSubspace_iff {J : Set (ClosedBoundeds X)} :
    IsStableCoveringSubspace J ↔ IsCoveringSubspace J ∧ IsStableSubspace J := Iff.rfl
/-- A subspace `J ⊆ PrecompactClosed X` is covering if it contains every singleton `{x}`. -/
def IsCoveringPrecompact (J : Set (PrecompactClosed X)) : Prop :=
  ∀ x, PrecompactClosed.ofSingleton x ∈ J
/-- Unfolding of `IsCoveringPrecompact`. -/
theorem isCoveringPrecompact_def (J : Set (PrecompactClosed X)) :
    IsCoveringPrecompact J = ∀ x, PrecompactClosed.ofSingleton x ∈ J := rfl
/-- Equivalence characterization of `IsCoveringPrecompact`. -/
@[simp, grind =] theorem isCoveringPrecompact_iff {J : Set (PrecompactClosed X)} :
    IsCoveringPrecompact J ↔ ∀ x, PrecompactClosed.ofSingleton x ∈ J := Iff.rfl
/-- A subspace `J ⊆ PrecompactClosed X` is stable if it is downward closed under inclusion. -/
def IsStablePrecompact (J : Set (PrecompactClosed X)) : Prop :=
  ∀ C ∈ J, ∀ D : PrecompactClosed X, (D : Set X) ⊆ C → D ∈ J
/-- Unfolding of `IsStablePrecompact`. -/
theorem isStablePrecompact_def (J : Set (PrecompactClosed X)) :
    IsStablePrecompact J = ∀ C ∈ J, ∀ D : PrecompactClosed X, (D : Set X) ⊆ C → D ∈ J := rfl
/-- Equivalence characterization of `IsStablePrecompact`. -/
@[simp, grind =] theorem isStablePrecompact_iff {J : Set (PrecompactClosed X)} :
    IsStablePrecompact J ↔ ∀ C ∈ J, ∀ D : PrecompactClosed X, (D : Set X) ⊆ C → D ∈ J := Iff.rfl
/-- A subspace `J ⊆ PrecompactClosed X` is stable covering if it is covering and stable. -/
def IsStableCoveringPrecompact (J : Set (PrecompactClosed X)) : Prop :=
  IsCoveringPrecompact J ∧ IsStablePrecompact J
/-- Unfolding of `IsStableCoveringPrecompact`. -/
theorem isStableCoveringPrecompact_def (J : Set (PrecompactClosed X)) :
    IsStableCoveringPrecompact J = (IsCoveringPrecompact J ∧ IsStablePrecompact J) := rfl
/-- Equivalence characterization of `IsStableCoveringPrecompact`. -/
@[simp, grind =] theorem isStableCoveringPrecompact_iff {J : Set (PrecompactClosed X)} :
    IsStableCoveringPrecompact J ↔ IsCoveringPrecompact J ∧ IsStablePrecompact J := Iff.rfl
end BoundedAndPrecompact

section Compacts
variable {X : Type*} [TopologicalSpace X]
/-- A subspace `K ⊆ NonemptyCompacts X` is covering if it contains every singleton `{x}`. -/
def IsCoveringCompacts (K : Set (NonemptyCompacts X)) : Prop := ∀ x, ({x} : NonemptyCompacts X) ∈ K
/-- Unfolding of `IsCoveringCompacts`. -/
theorem isCoveringCompacts_def (K : Set (NonemptyCompacts X)) :
    IsCoveringCompacts K = ∀ x, ({x} : NonemptyCompacts X) ∈ K := rfl
/-- Equivalence characterization of `IsCoveringCompacts`. -/
@[simp, grind =] theorem isCoveringCompacts_iff {K : Set (NonemptyCompacts X)} :
    IsCoveringCompacts K ↔ ∀ x, ({x} : NonemptyCompacts X) ∈ K := Iff.rfl
/-- A subspace `K ⊆ NonemptyCompacts X` is stable if it is downward closed under inclusion. -/
def IsStableCompacts (K : Set (NonemptyCompacts X)) : Prop :=
  ∀ C ∈ K, ∀ D : NonemptyCompacts X, (D : Set X) ⊆ C → D ∈ K
/-- Unfolding of `IsStableCompacts`. -/
theorem isStableCompacts_def (K : Set (NonemptyCompacts X)) :
    IsStableCompacts K = ∀ C ∈ K, ∀ D : NonemptyCompacts X, (D : Set X) ⊆ C → D ∈ K := rfl
/-- Equivalence characterization of `IsStableCompacts`. -/
@[simp, grind =] theorem isStableCompacts_iff {K : Set (NonemptyCompacts X)} :
    IsStableCompacts K ↔ ∀ C ∈ K, ∀ D : NonemptyCompacts X, (D : Set X) ⊆ C → D ∈ K := Iff.rfl
/-- A subspace `K ⊆ NonemptyCompacts X` is stable covering if it is covering and stable. -/
def IsStableCoveringCompacts (K : Set (NonemptyCompacts X)) : Prop :=
  IsCoveringCompacts K ∧ IsStableCompacts K
/-- Unfolding of `IsStableCoveringCompacts`. -/
theorem isStableCoveringCompacts_def (K : Set (NonemptyCompacts X)) :
    IsStableCoveringCompacts K = (IsCoveringCompacts K ∧ IsStableCompacts K) := rfl
/-- Equivalence characterization of `IsStableCoveringCompacts`. -/
@[simp, grind =] theorem isStableCoveringCompacts_iff {K : Set (NonemptyCompacts X)} :
    IsStableCoveringCompacts K ↔ IsCoveringCompacts K ∧ IsStableCompacts K := Iff.rfl
end Compacts
section SubspaceBridges
variable {X : Type*} [MetricSpace X]
/-- Image transfer of covering subspaces from `PrecompactClosed X` to `ClosedBoundeds X`. -/
@[grind =] theorem isCoveringSubspace_image_toBoundedClosed_iff
    {J : Set (PrecompactClosed X)} :
    IsCoveringSubspace (PrecompactClosed.toClosedBoundeds '' J) ↔ IsCoveringPrecompact J := by
  refine ⟨fun h x ↦ ?_, fun h x ↦
    ⟨PrecompactClosed.ofSingleton x, h x, PrecompactClosed.toClosedBoundeds_ofSingleton x⟩⟩
  obtain ⟨C, hCJ, hCeq⟩ := h x; exact (PrecompactClosed.toClosedBoundeds_injective
    (hCeq.trans (PrecompactClosed.toClosedBoundeds_ofSingleton x).symm)) ▸ hCJ
/-- Image transfer of stable subspaces from `PrecompactClosed X` to `ClosedBoundeds X`. -/
@[grind =] theorem isStableSubspace_image_toBoundedClosed_iff {J : Set (PrecompactClosed X)} :
    IsStableSubspace (PrecompactClosed.toClosedBoundeds '' J) ↔ IsStablePrecompact J := by
  refine ⟨fun h C hCJ D hDC ↦ ?_, fun h _ ⟨C, hCJ, hC⟩ D hDC ↦ ?_⟩
  · obtain ⟨E, hEJ, hEeq⟩ := h C.toClosedBoundeds ⟨C, hCJ, rfl⟩ D.toClosedBoundeds
      (by simpa only [PrecompactClosed.coe_toClosedBoundeds] using hDC)
    exact PrecompactClosed.toClosedBoundeds_injective hEeq ▸ hEJ
  · subst hC
    let D' : PrecompactClosed X := ⟨D, D.nonempty, D.isClosed, C.totallyBounded.subset
      (by simpa only [PrecompactClosed.coe_toClosedBoundeds] using hDC)⟩
    exact ⟨D', h C hCJ D' (by simpa only [PrecompactClosed.coe_toClosedBoundeds, D',
      PrecompactClosed.coe_mk] using hDC), SetLike.coe_injective (by simp [D'])⟩
/-- Image transfer of stable covering subspaces from `PrecompactClosed X` to `ClosedBoundeds X`. -/
@[grind =] theorem isStableCoveringSubspace_image_toBoundedClosed_iff
    {J : Set (PrecompactClosed X)} :
    IsStableCoveringSubspace (PrecompactClosed.toClosedBoundeds '' J) ↔
      IsStableCoveringPrecompact J := by
  simp only [isStableCoveringSubspace_iff, isStableCoveringPrecompact_iff,
    isCoveringSubspace_image_toBoundedClosed_iff, isStableSubspace_image_toBoundedClosed_iff]
/-- Image transfer of covering subspaces from `NonemptyCompacts X` to `PrecompactClosed X`. -/
@[grind =] theorem isCoveringPrecompact_image_toPrecompactClosed_iff
    {K : Set (NonemptyCompacts X)} :
    IsCoveringPrecompact (NonemptyCompacts.toPrecompactClosed '' K) ↔ IsCoveringCompacts K := by
  refine ⟨fun h x ↦ ?_,
    fun h x ↦ ⟨{x}, h x, SetLike.coe_injective (by simp [PrecompactClosed.coe_ofSingleton])⟩⟩
  obtain ⟨C, hCK, hCeq⟩ := h x; exact SetLike.coe_injective (show (C : Set X) =
    ({x} : NonemptyCompacts X) by rw [← NonemptyCompacts.coe_toPrecompactClosed C, hCeq,
      PrecompactClosed.coe_ofSingleton]; rfl) ▸ hCK
/-- Image transfer of stable subspaces from `NonemptyCompacts X` to `PrecompactClosed X`. -/
@[grind =] theorem isStablePrecompact_image_toPrecompactClosed_iff
    {K : Set (NonemptyCompacts X)} :
    IsStablePrecompact (NonemptyCompacts.toPrecompactClosed '' K) ↔ IsStableCompacts K := by
  refine ⟨fun h C hCK D hDC ↦ ?_, fun h _ ⟨C, hCK, hC⟩ D hDC ↦ ?_⟩
  · obtain ⟨E, hEK, hEeq⟩ := h C.toPrecompactClosed ⟨C, hCK, rfl⟩ D.toPrecompactClosed
      (by simpa only [NonemptyCompacts.coe_toPrecompactClosed] using hDC)
    exact SetLike.coe_injective (show (E : Set X) = D by
      rw [← NonemptyCompacts.coe_toPrecompactClosed E, hEeq,
        NonemptyCompacts.coe_toPrecompactClosed]) ▸ hEK
  · subst hC
    let D' : NonemptyCompacts X := ⟨⟨D, C.isCompact.of_isClosed_subset D.isClosed
      (by simpa only [NonemptyCompacts.coe_toPrecompactClosed] using hDC)⟩, D.nonempty⟩
    exact ⟨D', h C hCK D' (by
        change (D : Set X) ⊆ C
        simpa only [NonemptyCompacts.coe_toPrecompactClosed] using hDC),
      SetLike.coe_injective (by simp [D'])⟩
/-- Image transfer of stable covering subspaces: `NonemptyCompacts X → PrecompactClosed X`. -/
@[grind =] theorem isStableCoveringPrecompact_image_toPrecompactClosed_iff
    {K : Set (NonemptyCompacts X)} :
    IsStableCoveringPrecompact (NonemptyCompacts.toPrecompactClosed '' K) ↔
      IsStableCoveringCompacts K := by
  simp only [isStableCoveringPrecompact_iff, isStableCoveringCompacts_iff,
    isCoveringPrecompact_image_toPrecompactClosed_iff,
    isStablePrecompact_image_toPrecompactClosed_iff]
/-- Image transfer of stable covering subspaces from `NonemptyCompacts X` to
`ClosedBoundeds X`. -/
@[grind =] theorem isStableCoveringSubspace_image_nonemptyCompacts_toBoundedClosed_iff
    {K : Set (NonemptyCompacts X)} :
    IsStableCoveringSubspace (NonemptyCompacts.toClosedBoundeds '' K) ↔
      IsStableCoveringCompacts K := by
  have himg : NonemptyCompacts.toClosedBoundeds '' K =
      PrecompactClosed.toClosedBoundeds '' (NonemptyCompacts.toPrecompactClosed '' K) := by
    ext A; refine ⟨fun ⟨C, hCK, h⟩ ↦ ⟨C.toPrecompactClosed, ⟨C, hCK, rfl⟩,
      h ▸ C.toClosedBoundeds_toPrecompactClosed⟩,
      fun ⟨_, ⟨C, hCK, rfl⟩, h⟩ ↦ ⟨C, hCK, h ▸ C.toClosedBoundeds_toPrecompactClosed.symm⟩⟩
  rw [himg, isStableCoveringSubspace_image_toBoundedClosed_iff,
    isStableCoveringPrecompact_image_toPrecompactClosed_iff]
end SubspaceBridges
section CanonicalSubspaces
/-- The full space `univ : Set (ClosedBoundeds X)` is a stable covering subspace. -/
theorem isStableCoveringSubspace_univ (X : Type*) [MetricSpace X] :
    IsStableCoveringSubspace (univ : Set (ClosedBoundeds X)) :=
  ⟨fun _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩
/-- The full space `univ : Set (PrecompactClosed X)` is a stable covering subspace. -/
theorem isStableCoveringPrecompact_univ (X : Type*) [MetricSpace X] :
    IsStableCoveringPrecompact (univ : Set (PrecompactClosed X)) :=
  ⟨fun _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩
/-- `Set.range PrecompactClosed.toClosedBoundeds` is a stable covering subspace. -/
theorem isStableCoveringSubspace_range_toBoundedClosed (X : Type*) [MetricSpace X] :
    IsStableCoveringSubspace (range (PrecompactClosed.toClosedBoundeds (X := X))) := by
  rw [← image_univ, isStableCoveringSubspace_image_toBoundedClosed_iff]
  exact isStableCoveringPrecompact_univ X
/-- The full space `univ : Set (NonemptyCompacts X)` is a stable covering subspace. -/
theorem isStableCoveringCompacts_univ (X : Type*) [TopologicalSpace X] :
    IsStableCoveringCompacts (univ : Set (NonemptyCompacts X)) :=
  ⟨fun _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩
/-- `Set.range NonemptyCompacts.toPrecompactClosed` is a stable covering subspace. -/
theorem isStableCoveringPrecompact_range_nonemptyCompacts (X : Type*) [MetricSpace X] :
    IsStableCoveringPrecompact (range (NonemptyCompacts.toPrecompactClosed (X := X))) := by
  rw [← image_univ, isStableCoveringPrecompact_image_toPrecompactClosed_iff]
  exact isStableCoveringCompacts_univ X
/-- `Set.range NonemptyFinset.toPrecompactClosed` is a stable covering subspace. -/
theorem isStableCoveringPrecompact_range_nonemptyFiniteSubset (X : Type*) [MetricSpace X] :
    IsStableCoveringPrecompact (range (NonemptyFinset.toPrecompactClosed (X := X))) := by
  refine ⟨fun x ↦ ⟨NonemptyFinset.ofSingleton x,
    SetLike.coe_injective (by simp [PrecompactClosed.coe_ofSingleton])⟩, ?_⟩
  rintro _ ⟨A, rfl⟩ D hDA
  have hfin : (D : Set X).Finite :=
    A.1.finite_toSet.subset (by simpa only [NonemptyFinset.coe_toPrecompactClosed] using hDA)
  refine ⟨⟨hfin.toFinset, hfin.toFinset_nonempty.mpr D.nonempty⟩, SetLike.coe_injective ?_⟩
  rw [NonemptyFinset.coe_toPrecompactClosed, hfin.coe_toFinset]
/-- For `1 ≤ n`, `Set.range (FiniteSubset.toPrecompactClosed (n := n))` is stable covering. -/
theorem isStableCoveringPrecompact_range_finiteSubset (X : Type*) [MetricSpace X] {n : ℕ}
    (hn : 1 ≤ n) :
    IsStableCoveringPrecompact (range (FiniteSubset.toPrecompactClosed (X := X) (n := n))) := by
  refine ⟨fun x ↦ ⟨FiniteSubset.ofSingleton hn x,
    SetLike.coe_injective (by simp [PrecompactClosed.coe_ofSingleton])⟩, ?_⟩
  rintro _ ⟨A, rfl⟩ D hDA
  have hfin : (D : Set X).Finite :=
    A.toSet_finite.subset (by simpa only [FiniteSubset.coe_toPrecompactClosed] using hDA)
  have hcard : hfin.toFinset.card ≤ n := (Finset.card_le_card fun x hx ↦ by
    simpa only [FiniteSubset.coe_toPrecompactClosed, FiniteSubset.toSet_def, Finset.mem_coe] using
      hDA ((hfin.mem_toFinset).mp hx)).trans A.card_le
  refine ⟨⟨hfin.toFinset, hfin.toFinset_nonempty.mpr D.nonempty, hcard⟩, SetLike.coe_injective ?_⟩
  rw [FiniteSubset.coe_toPrecompactClosed, FiniteSubset.toSet_def, hfin.coe_toFinset]
/-- The completion lift $\widetilde{\mathcal{J}}$ in `NonemptyCompacts (Completion X)` of `J`. -/
def completionLift {X : Type*} [MetricSpace X] (J : Set (PrecompactClosed X)) :
    Set (NonemptyCompacts (Completion X)) := {s | ∃ x : Completion X, s = {x}} ∪ ⋃ C ∈ J,
  {D : NonemptyCompacts (Completion X) | (D : Set (Completion X)) ⊆ C.toCompletionCompacts}
/-- Unfolding of `completionLift`. -/
theorem completionLift_def {X : Type*} [MetricSpace X] (J : Set (PrecompactClosed X)) :
    completionLift J = {s | ∃ x : Completion X, s = {x}} ∪ ⋃ C ∈ J, {D : NonemptyCompacts
      (Completion X) | (D : Set (Completion X)) ⊆ C.toCompletionCompacts} := rfl
/-- Membership characterization for `completionLift`. -/
@[simp, grind =] theorem mem_completionLift_iff {X : Type*} [MetricSpace X]
    {J : Set (PrecompactClosed X)} {D : NonemptyCompacts (Completion X)} :
    D ∈ completionLift J ↔ (∃ x : Completion X, D = {x}) ∨
      ∃ C ∈ J, (D : Set (Completion X)) ⊆ C.toCompletionCompacts := by simp [completionLift_def]
/-- Every `C ∈ J` embeds via `toCompletionCompacts` into `completionLift J`. -/
theorem toCompletionCompacts_mem_completionLift {X : Type*} [MetricSpace X]
    {J : Set (PrecompactClosed X)} {C : PrecompactClosed X} (hC : C ∈ J) :
    C.toCompletionCompacts ∈ completionLift J :=
  mem_completionLift_iff.mpr (Or.inr ⟨C, hC, Subset.rfl⟩)
/-- For any `J : Set (PrecompactClosed X)`, `completionLift J` is a stable covering subspace. -/
theorem isStableCoveringCompacts_completionLift {X : Type*} [MetricSpace X]
    (J : Set (PrecompactClosed X)) : IsStableCoveringCompacts (completionLift J) := by
  refine ⟨fun x ↦ mem_completionLift_iff.mpr (Or.inl ⟨x, rfl⟩), fun S hS D hDS ↦ ?_⟩
  rcases mem_completionLift_iff.mp hS with ⟨x, rfl⟩ | ⟨C, hCJ, hSC⟩
  · exact mem_completionLift_iff.mpr (Or.inl ⟨x, SetLike.coe_injective
      (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨D.nonempty, fun _ hy ↦ hDS hy⟩)⟩)
  · exact mem_completionLift_iff.mpr (Or.inr ⟨C, hCJ, hDS.trans hSC⟩)
end CanonicalSubspaces

/-! ### Section 2 Hausdorff Formula, Path Reparametrization, and Quasigeodesics -/

section HausdorffFormula

/-- `dist A B` on `ClosedBoundeds X` equals the infimum of all `r ≥ 0`
such that `A ∪ B ⊆ A_r ∩ B_r`. -/
theorem hausdorffDist_eq_sInf_closedThickening {X : Type*} [PseudoMetricSpace X]
    (A B : ClosedBoundeds X) :
    dist A B = sInf {r : ℝ | ∃ hr : 0 ≤ r,
      (A : Set X) ∪ (B : Set X) ⊆
        (A.closedThickening hr : Set X) ∩ (B.closedThickening hr : Set X)} := by
  let S : Set ℝ := {r : ℝ | ∃ hr : 0 ≤ r,
    (A : Set X) ∪ (B : Set X) ⊆
      (A.closedThickening hr : Set X) ∩ (B.closedThickening hr : Set X)}
  have hmem : dist A B ∈ S := by
    refine ⟨dist_nonneg, fun x hx ↦ ?_⟩
    rcases hx with hxA | hxB
    · exact ⟨ClosedBoundeds.mem_closedThickening_of_mem_dist_le dist_nonneg hxA (by simp),
        ClosedBoundeds.mem_closedThickening_of_dist_le dist_nonneg (by rw [dist_comm]) hxA⟩
    · exact ⟨ClosedBoundeds.mem_closedThickening_of_dist_le dist_nonneg (by rw [dist_comm]) hxB,
        ClosedBoundeds.mem_closedThickening_of_mem_dist_le dist_nonneg hxB (by simp)⟩
  have hbdd : BddBelow S := ⟨0, fun _ ⟨hr, _⟩ ↦ hr⟩
  refine le_antisymm (le_csInf ⟨dist A B, hmem⟩ fun r ⟨hr, hsub⟩ ↦ ?_) (csInf_le hbdd hmem)
  rw [ClosedBoundeds.dist_le_iff_infDist hr]
  exact ⟨fun a ha ↦ (ClosedBoundeds.mem_closedThickening hr).mp (hsub (Or.inl ha)).2,
    fun b hb ↦ (ClosedBoundeds.mem_closedThickening hr).mp (hsub (Or.inr hb)).1⟩

end HausdorffFormula

section PathFactorization
variable {X : Type*} [MetricSpace X] {x y : X}

private lemma continuousOn_of_hasUnitSpeedOn {γbar : ℝ → X} {s : Set ℝ}
    (hunit : HasUnitSpeedOn γbar s) : ContinuousOn γbar s := by
  have hlip : LipschitzOnWith 1 γbar s := by
    intro a ha b hb; wlog hab : a ≤ b generalizing a b
    · rw [edist_comm, edist_comm a b]; exact this hb ha (le_of_not_ge hab)
    have hed : edist (γbar a) (γbar b) ≤ eVariationOn γbar (s ∩ Icc a b) :=
      eVariationOn.edist_le γbar ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩
    refine hed.trans_eq ?_
    rw [hunit ha hb, NNReal.coe_one, one_mul, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact hlip.continuousOn

/-- Every rectifiable path `γ : Path x y` factors through a continuous monotone map
`φ : I → [0, l]` (`l = (eVariationOn γ univ).toReal`) and a unit-speed `γbar : [0, l] → X`. -/
theorem constSpeedPar (γ : Path x y) (hBV : BoundedVariationOn γ univ) :
    ∃ (φ : I → ℝ) (γbar : ℝ → X), Continuous φ ∧ Monotone φ ∧ φ 0 = 0 ∧
      φ 1 = (eVariationOn γ univ).toReal ∧ (∀ t : I, φ t ∈ Icc 0 (eVariationOn γ univ).toReal) ∧
      ContinuousOn γbar (Icc 0 (eVariationOn γ univ).toReal) ∧
      HasUnitSpeedOn γbar (Icc 0 (eVariationOn γ univ).toReal) ∧ ∀ t : I, γ t = γbar (φ t) := by
  have hγe : BoundedVariationOn γ.extend (Icc 0 1) := γ.boundedVariationOn_extend_Icc.mpr hBV
  have hunit : HasUnitSpeedOn (naturalParameterization γ.extend (Icc 0 1) 0) (Icc 0
      (eVariationOn γ univ).toReal) := by simpa only [γ.eVariationOn_extend] using
    hγe.hasUnitSpeedOn_naturalParameterization γ.continuous_extend.continuousOn zero_le_one
  refine ⟨γ.arclengthProgress, naturalParameterization γ.extend (Icc 0 1) 0,
    γ.continuous_arclengthProgress hBV, γ.monotone_arclengthProgress hBV, γ.arclengthProgress_zero,
    γ.arclengthProgress_one, fun t ↦ ⟨γ.arclengthProgress_nonneg t,
      γ.arclengthProgress_le_toReal_eVariationOn hBV t⟩,
    continuousOn_of_hasUnitSpeedOn hunit, hunit, fun t ↦ ?_⟩
  rw [Path.arclengthProgress_apply,
    hγe.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr zero_le_one) t.2, γ.extend_extends' t]
/-- Normalized constant-speed factorization of `γ : Path x y` via `γ.normalizedArclength hBV` and
`γ.constantSpeed hBV`. -/
theorem constSpeedPar_normalized (γ : Path x y) (hBV : BoundedVariationOn γ univ) :
    Continuous (γ.normalizedArclength hBV) ∧ Monotone (γ.normalizedArclength hBV) ∧
    γ.normalizedArclength hBV 0 = 0 ∧ γ.normalizedArclength hBV 1 = 1 ∧
    (∀ s t : I, (eVariationOn (γ.constantSpeed hBV) (uIcc s t)).toReal =
      (eVariationOn (γ.constantSpeed hBV) univ).toReal * |(s : ℝ) - t|) ∧
    ∀ t : I, γ t = γ.constantSpeed hBV (γ.normalizedArclength hBV t) :=
  ⟨γ.continuous_normalizedArclength hBV, γ.monotone_normalizedArclength hBV,
    γ.normalizedArclength_zero hBV, γ.normalizedArclength_one hBV,
    γ.eVariationOn_constantSpeed_uIcc hBV, fun t ↦ (γ.constantSpeed_normalizedArclength hBV t).symm⟩
/-- Every rectifiable path `γ : Path x y` admits a constant-speed path `η : Path x y` with
`range η = range γ`. -/
theorem constSpeedRP (γ : Path x y) (hBV : BoundedVariationOn γ univ) :
    ∃ η : Path x y, range η = range γ ∧ ∀ s t : I,
      (eVariationOn η (uIcc s t)).toReal = (eVariationOn η univ).toReal * |(s : ℝ) - t| :=
  ⟨γ.constantSpeed hBV, γ.range_constantSpeed hBV, γ.eVariationOn_constantSpeed_uIcc hBV⟩

/-- Erratum counterexample (`PathLenDfn`): two rectifiable paths `γ, η : Path (0 : ℝ) 1` can have
identical endpoints and identical image `range η = range γ` (`[0, 1]`) yet unequal lengths. -/
theorem not_eVariationOn_eq_of_range_eq :
    ∃ γ η : Path (0 : ℝ) 1,
      BoundedVariationOn γ univ ∧ BoundedVariationOn η univ ∧
      range η = range γ ∧ eVariationOn γ univ ≠ eVariationOn η univ := by
  let pFun : ℝ → ℝ := fun t ↦ t * (4 * t - 3) ^ 2
  have hp_cont : Continuous pFun :=
    continuous_id.mul ((continuous_const.mul continuous_id |>.sub continuous_const).pow 2)
  let γ : Path (0 : ℝ) 1 := Path.segment 0 1
  let η : Path (0 : ℝ) 1 :=
    { toFun := fun t ↦ pFun t
      continuous_toFun := hp_cont.comp continuous_subtype_val
      source' := by simp [pFun]
      target' := by simp [pFun]; norm_num }
  have hγ_lip : LipschitzWith 1 γ := LipschitzWith.of_dist_le_mul fun s t ↦ by
    simp [γ, Path.segment_apply, AffineMap.lineMap_apply_ring, Subtype.dist_eq, Real.dist_eq]
  have hη_lip : LipschitzWith 105 η := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [NNReal.coe_ofNat, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    change |pFun s - pFun t| ≤ 105 * |(s : ℝ) - t|
    have hfac : pFun s - pFun t =
        ((s : ℝ) - t) * (16 * ((s : ℝ) ^ 2 + s * t + t ^ 2) - 24 * ((s : ℝ) + t) + 9) := by
      dsimp only [pFun]; ring
    have hpoly : |16 * ((s : ℝ) ^ 2 + s * t + t ^ 2) - 24 * ((s : ℝ) + t) + 9| ≤ 105 := by
      rw [abs_le]
      have hs0 : (0 : ℝ) ≤ s := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
      constructor <;> nlinarith [sq_nonneg (s : ℝ), sq_nonneg (t : ℝ)]
    rw [hfac, abs_mul, mul_comm (105 : ℝ)]
    exact mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)
  have hγ_range : range γ = Icc 0 1 := by
    refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; simp [γ, Path.segment_apply,
      AffineMap.lineMap_apply_ring]) ?_
    simp [γ]
  have hη_range : range η = Icc 0 1 := by
    refine Subset.antisymm (by
      rintro _ ⟨t, rfl⟩; change pFun t ∈ Icc 0 1
      have h0 : 0 ≤ pFun t := mul_nonneg t.2.1 (sq_nonneg _)
      have h1 : 0 ≤ (1 - (t : ℝ)) * (4 * (t : ℝ) - 1) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr t.2.2) (sq_nonneg _)
      have hid : 1 - pFun t = (1 - (t : ℝ)) * (4 * (t : ℝ) - 1) ^ 2 := by dsimp only [pFun]; ring
      exact ⟨h0, by linarith⟩) ?_
    have hiv := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) η.continuous.continuousOn
    rw [η.source, η.target] at hiv
    exact hiv.trans (image_subset_range _ _)
  let u : ℕ → I := fun i ↦ if i = 0 then 0 else if i = 1 then ⟨1 / 4, by norm_num, by norm_num⟩
    else if i = 2 then ⟨3 / 4, by norm_num, by norm_num⟩ else 1
  have hu_mono : Monotone u := fun i j hij ↦ by
    rw [← Subtype.coe_le_coe]
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
      simp [u] at hij ⊢ <;> norm_num
  have hη_ge : ENNReal.ofReal 3 ≤ eVariationOn η univ := by
    have hsum : ∑ i ∈ Finset.range 3, edist (η (u (i + 1))) (η (u i)) ≤ eVariationOn η univ :=
      eVariationOn.sum_le hu_mono (fun _ ↦ mem_univ _)
    have hval : ∑ i ∈ Finset.range 3, edist (η (u (i + 1))) (η (u i)) = ENNReal.ofReal 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        edist_dist, Real.dist_eq]
      have h0 : η (u 0) = 0 := by simp [η, u, pFun]
      have h1 : η (u 1) = 1 := by simp [η, u, pFun]; norm_num
      have h2 : η (u 2) = 0 := by simp [η, u, pFun]; norm_num
      have h3 : η (u 3) = 1 := by simp [η, u, pFun]
      rw [h0, h1, h2, h3]
      norm_num [← ENNReal.ofReal_add]
    exact hval ▸ hsum
  have hγ_le : eVariationOn γ univ ≤ ENNReal.ofReal 1 := by
    simpa only [NNReal.coe_one, mul_one, dist_zero_right, norm_one, ENNReal.ofReal_one,
      ENNReal.coe_one] using hγ_lip.eVariationOn_path_le
  refine ⟨γ, η, hγ_lip.boundedVariationOn_path, hη_lip.boundedVariationOn_path,
    hη_range.trans hγ_range.symm, fun heq ↦ ?_⟩
  have hle := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ((hη_ge.trans_eq heq.symm).trans hγ_le)
  linarith

end PathFactorization

section QuasigeodesicCriteria
/-- A constant-speed rectifiable `γ : C(I, X)` is `λ`-quasigeodesic (`1 ≤ λ`) iff its variation
is at most `λ * dist (γ 0) (γ 1)`. -/
theorem geodLength {X : Type*} [MetricSpace X] {lam : ℝ} (hlam : 1 ≤ lam) {γ : C(I, X)}
    (hBV : eVariationOn γ univ ≠ ⊤) (hcs : ∀ s t : I, (eVariationOn γ (uIcc s t)).toReal =
      (eVariationOn γ univ).toReal * |(s : ℝ) - t|) :
    IsQuasigeodesicPath lam γ ↔ eVariationOn γ univ ≤ ENNReal.ofReal (lam * dist (γ 0) (γ 1)) :=
  isQuasigeodesicPath_iff_eVariationOn_univ_le_of_constantSpeed hlam hBV hcs
/-- A constant-speed rectifiable `γ : C(I, X)` lies in `TauCeti.geodesicPaths X` iff its variation
equals `edist (γ 0) (γ 1)`. -/
theorem geodLength_geodesic {X : Type*} [MetricSpace X] {γ : C(I, X)}
    (hBV : eVariationOn γ univ ≠ ⊤) (hcs : ∀ s t : I, (eVariationOn γ (uIcc s t)).toReal =
      (eVariationOn γ univ).toReal * |(s : ℝ) - t|) :
    γ ∈ TauCeti.geodesicPaths X ↔ eVariationOn γ univ = edist (γ 0) (γ 1) :=
  mem_geodesicPaths_iff_eVariationOn_univ_eq_of_constantSpeed hBV hcs
/-- For `1 ≤ lam`, `γ : C(I, X)` is a `λ`-quasigeodesic iff
`dist (γ s) (γ t) ≤ λ * dist (γ 0) (γ 1) * |s - t|` for all `s, t ∈ I`. -/
theorem qgeodCharLmm_fst {X : Type*} [PseudoMetricSpace X] {lam : ℝ} (hlam : 1 ≤ lam)
    {γ : C(I, X)} : IsQuasigeodesicPath lam γ ↔
      ∀ s t : I, dist (γ s) (γ t) ≤ lam * dist (γ 0) (γ 1) * |(s : ℝ) - t| := by
  simp [isQuasigeodesicPath_iff, hlam]
/-- Repaired piecewise quasigeodesic criterion along a strictly monotone partition of `I` with
positive endpoint distance. -/
theorem qgeodCharLmm_snd {X : Type*} [PseudoMetricSpace X] {k : ℕ} (hk : 0 < k)
    {t : Fin (k + 1) → I} (ht0 : t 0 = 0) (htk : t (Fin.last k) = 1) (ht_strict : StrictMono t)
    {lam : Fin k → ℝ} {γ : C(I, X)} (hdist : 0 < dist (γ 0) (γ 1)) (hsub : ∀ i : Fin k,
      IsQuasigeodesicPath (lam i) ⟨γ ∘ Icc.convexComb (t i.castSucc) (t i.succ),
        γ.continuous.comp (Icc.continuous_convexComb _ _)⟩) :
    IsQuasigeodesicPath ((Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      fun i ↦ lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) /
        (((t i.succ : ℝ) - t i.castSucc) * dist (γ 0) (γ 1))) γ :=
  IsQuasigeodesicPath.of_partition_div hk ht0 htk ht_strict hdist hsub

/-- Erratum counterexample (`QgeodCharLmm`(ii)): omitting the subinterval length `(b_i - a_i)` in
`λ = max_i λ_i * dist (γ a_i) (γ b_i) / dist (γ 0) (γ 1)` underestimates the quasigeodesic
constant even on piecewise `1`-geodesics in `ℝ`. -/
theorem not_isQuasigeodesicPath_without_subinterval_len :
    ∃ (t : Fin 3 → I) (γ : C(I, ℝ)),
      t 0 = 0 ∧ t (Fin.last 2) = 1 ∧ StrictMono t ∧ 0 < dist (γ 0) (γ 1) ∧
      (∀ i : Fin 2, IsQuasigeodesicPath 1 ⟨γ ∘ Icc.convexComb (t i.castSucc) (t i.succ),
        γ.continuous.comp (Icc.continuous_convexComb _ _)⟩) ∧
      let lamPaper : ℝ := (Finset.univ : Finset (Fin 2)).sup' ⟨0, Finset.mem_univ _⟩
        fun i ↦ (1 : ℝ) * dist (γ (t i.castSucc)) (γ (t i.succ)) / dist (γ 0) (γ 1)
      ¬ IsQuasigeodesicPath lamPaper γ ∧ ¬ IsQuasigeodesicPath (max 1 lamPaper) γ := by
  let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let t : Fin 3 → I := ![0, q, 1]
  let γ : C(I, ℝ) := ⟨fun u ↦ min (2 * (u : ℝ)) ((2 * (u : ℝ) + 1) / 3),
    (continuous_const.mul continuous_subtype_val).min
      (((continuous_const.mul continuous_subtype_val).add continuous_const).div_const 3)⟩
  have ht0 : t 0 = 0 := rfl
  have ht2 : t (Fin.last 2) = 1 := rfl
  have ht_strict : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    rw [← Subtype.coe_lt_coe]; fin_cases i
    · simp [t, q]
    · simp [t, q]; norm_num
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγq : γ q = 1 / 2 := by simp [γ, q]; norm_num
  have hγ1 : γ 1 = 1 := by simp [γ]; norm_num
  have hdist01 : dist (γ 0) (γ 1) = 1 := by rw [hγ0, hγ1, Real.dist_eq]; norm_num
  have hsub : ∀ i : Fin 2, IsQuasigeodesicPath 1 ⟨γ ∘ Icc.convexComb (t i.castSucc) (t i.succ),
      γ.continuous.comp (Icc.continuous_convexComb _ _)⟩ := fun i ↦ by
    fin_cases i
    · have hval : ∀ u : I, γ (Icc.convexComb (t 0) (t 1) u) = (u : ℝ) / 2 := fun u ↦ by
        have hcoe : (Icc.convexComb (t 0) (t 1) u : ℝ) = (u : ℝ) / 4 := by
          simp [t, q, Icc.coe_convexComb]; ring
        change min (2 * (Icc.convexComb (t 0) (t 1) u : ℝ))
          ((2 * (Icc.convexComb (t 0) (t 1) u : ℝ) + 1) / 3) = (u : ℝ) / 2
        rw [hcoe]
        exact (min_eq_left (by have := u.2.2; linarith)).trans (by ring)
      refine (qgeodCharLmm_fst le_rfl).mpr fun u v ↦ ?_
      change dist (γ (Icc.convexComb (t 0) (t 1) u)) (γ (Icc.convexComb (t 0) (t 1) v)) ≤
        1 * dist (γ (Icc.convexComb (t 0) (t 1) 0)) (γ (Icc.convexComb (t 0) (t 1) 1)) *
          |(u : ℝ) - v|
      rw [hval u, hval v, hval 0, hval 1, Real.dist_eq, Real.dist_eq]
      simp only [Icc.coe_zero, zero_div, Icc.coe_one, zero_sub, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_mul]
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have hval : ∀ u : I, γ (Icc.convexComb (t 1) (t 2) u) = ((u : ℝ) + 1) / 2 := fun u ↦ by
        have hcoe : (Icc.convexComb (t 1) (t 2) u : ℝ) = (1 + 3 * (u : ℝ)) / 4 := by
          simp [t, q, Icc.coe_convexComb]; ring
        change min (2 * (Icc.convexComb (t 1) (t 2) u : ℝ))
          ((2 * (Icc.convexComb (t 1) (t 2) u : ℝ) + 1) / 3) = ((u : ℝ) + 1) / 2
        rw [hcoe]
        exact (min_eq_right (by have := u.2.1; linarith)).trans (by ring)
      refine (qgeodCharLmm_fst le_rfl).mpr fun u v ↦ ?_
      change dist (γ (Icc.convexComb (t 1) (t 2) u)) (γ (Icc.convexComb (t 1) (t 2) v)) ≤
        1 * dist (γ (Icc.convexComb (t 1) (t 2) 0)) (γ (Icc.convexComb (t 1) (t 2) 1)) *
          |(u : ℝ) - v|
      rw [hval u, hval v, hval 0, hval 1, Real.dist_eq, Real.dist_eq]
      simp only [Icc.coe_zero, zero_add, Icc.coe_one]
      have hd01 : |(1 / 2 : ℝ) - (1 + 1) / 2| = 1 / 2 := by norm_num
      rw [hd01, one_mul, show ((u : ℝ) + 1) / 2 - ((v : ℝ) + 1) / 2 = ((u : ℝ) - v) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  refine ⟨t, γ, ht0, ht2, ht_strict, by rw [hdist01]; exact zero_lt_one, hsub, ?_⟩
  dsimp only
  have hd0 : dist (γ (t 0)) (γ (t 1)) = 1 / 2 := by
    change dist (γ 0) (γ q) = 1 / 2; rw [hγ0, hγq, Real.dist_eq]; norm_num
  have hd1 : dist (γ (t 1)) (γ (t 2)) = 1 / 2 := by
    change dist (γ q) (γ 1) = 1 / 2; rw [hγq, hγ1, Real.dist_eq]; norm_num
  have hlam_eq : ((Finset.univ : Finset (Fin 2)).sup' ⟨0, Finset.mem_univ _⟩
      fun i ↦ (1 : ℝ) * dist (γ (t i.castSucc)) (γ (t i.succ)) / dist (γ 0) (γ 1)) = 1 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · change (1 : ℝ) * dist (γ (t 0)) (γ (t 1)) / dist (γ 0) (γ 1) ≤ 1 / 2
        rw [hd0, hdist01]; norm_num
      · change (1 : ℝ) * dist (γ (t 1)) (γ (t 2)) / dist (γ 0) (γ 1) ≤ 1 / 2
        rw [hd1, hdist01]; norm_num
    · refine (Finset.le_sup' (fun i : Fin 2 ↦
        (1 : ℝ) * dist (γ (t i.castSucc)) (γ (t i.succ)) / dist (γ 0) (γ 1))
        (Finset.mem_univ (0 : Fin 2))).trans_eq' ?_
      change (1 : ℝ) * dist (γ (t 0)) (γ (t 1)) / dist (γ 0) (γ 1) = 1 / 2
      rw [hd0, hdist01]; norm_num
  rw [hlam_eq]
  refine ⟨fun h ↦ by linarith [h.one_le], fun h ↦ ?_⟩
  rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)] at h
  have hle := h.dist_le 0 q
  rw [hdist01, hγ0, hγq, Real.dist_eq] at hle
  simp only [q, Icc.coe_zero, zero_sub, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), one_mul] at hle
  norm_num at hle

/-- Characterization of geodesic paths in `TauCeti.geodesicPaths X`. -/
theorem geodCharLmm {X : Type*} [PseudoMetricSpace X] (γ : C(I, X)) :
    List.TFAE [γ ∈ TauCeti.geodesicPaths X,
      ∀ s t : I, dist (γ s) (γ t) ≤ dist (γ 0) (γ 1) * |(s : ℝ) - t|,
      ∀ s t : I, dist (γ s) (γ t) = dist (γ 0) (γ 1) * |(s : ℝ) - t|] := by
  tfae_have 1 ↔ 2 := by
    rw [← isQuasigeodesicPath_one_iff_mem_geodesicPaths, qgeodCharLmm_fst le_rfl]; simp [one_mul]
  tfae_have 1 ↔ 3 := by rw [TauCeti.mem_geodesicPaths_iff]; simp only [mul_comm (dist (γ 0) (γ 1))]
  tfae_finish

/-- On a rectifiably connected metric space `(X, d)`, the intrinsic path-length distance `d_0`
defines a length space structure on `X`. -/
theorem intrinsic_isLengthSpace_of_rectifiablyConnected (X : Type*) [MetricSpace X]
    [IsRectifiablyConnected X] :
    @TauCeti.IsLengthSpace X IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoEMetricSpace :=
  IsRectifiablyConnected.isLengthSpace_intrinsic

/-- On a minimally connected metric space `(X, d)`, the intrinsic path-length distance `d_0`
defines a geodesic space structure on `X`. -/
theorem intrinsic_isGeodesicSpace_of_minimallyConnected (X : Type*) [MetricSpace X]
    [IsMinimallyConnected X] :
    @TauCeti.IsGeodesicSpace X IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoMetricSpace :=
  IsMinimallyConnected.isGeodesicSpace_intrinsic

end QuasigeodesicCriteria

/-! ### Section 3 Relations, Attainment, and Subset Connectivity -/

section RelationsBasic
variable {X : Type*}
/-- A relation `R ⊆ A ×ˢ B` is left-complete if every `a ∈ A` pairs with some `b ∈ B`. -/
def IsLeftCompleteRel (R : Set (X × X)) (A B : Set X) : Prop :=
  R ⊆ A ×ˢ B ∧ ∀ a ∈ A, ∃ b ∈ B, (a, b) ∈ R
/-- Unfolding of `IsLeftCompleteRel`. -/
theorem isLeftCompleteRel_def (R : Set (X × X)) (A B : Set X) :
    IsLeftCompleteRel R A B = (R ⊆ A ×ˢ B ∧ ∀ a ∈ A, ∃ b ∈ B, (a, b) ∈ R) := rfl
/-- Equivalence characterization of `IsLeftCompleteRel`. -/
@[simp, grind =] theorem isLeftCompleteRel_iff {R : Set (X × X)} {A B : Set X} :
    IsLeftCompleteRel R A B ↔ R ⊆ A ×ˢ B ∧ ∀ a ∈ A, ∃ b ∈ B, (a, b) ∈ R := Iff.rfl
/-- A relation `R ⊆ A ×ˢ B` is right-complete if every `b ∈ B` pairs with some `a ∈ A`. -/
def IsRightCompleteRel (R : Set (X × X)) (A B : Set X) : Prop :=
  R ⊆ A ×ˢ B ∧ ∀ b ∈ B, ∃ a ∈ A, (a, b) ∈ R
/-- Unfolding of `IsRightCompleteRel`. -/
theorem isRightCompleteRel_def (R : Set (X × X)) (A B : Set X) :
    IsRightCompleteRel R A B = (R ⊆ A ×ˢ B ∧ ∀ b ∈ B, ∃ a ∈ A, (a, b) ∈ R) := rfl
/-- Equivalence characterization of `IsRightCompleteRel`. -/
@[simp, grind =] theorem isRightCompleteRel_iff {R : Set (X × X)} {A B : Set X} :
    IsRightCompleteRel R A B ↔ R ⊆ A ×ˢ B ∧ ∀ b ∈ B, ∃ a ∈ A, (a, b) ∈ R := Iff.rfl
/-- A relation `R ⊆ A ×ˢ B` is complete if it is both left-complete and right-complete. -/
def IsCompleteRel (R : Set (X × X)) (A B : Set X) : Prop :=
  IsLeftCompleteRel R A B ∧ IsRightCompleteRel R A B
/-- Unfolding of `IsCompleteRel`. -/
theorem isCompleteRel_def (R : Set (X × X)) (A B : Set X) :
    IsCompleteRel R A B = (IsLeftCompleteRel R A B ∧ IsRightCompleteRel R A B) := rfl
/-- Equivalence characterization of `IsCompleteRel`. -/
@[simp, grind =] theorem isCompleteRel_iff {R : Set (X × X)} {A B : Set X} : IsCompleteRel R A B ↔
    R ⊆ A ×ˢ B ∧ (∀ a ∈ A, ∃ b ∈ B, (a, b) ∈ R) ∧ (∀ b ∈ B, ∃ a ∈ A, (a, b) ∈ R) :=
  ⟨fun ⟨hl, hr⟩ ↦ ⟨hl.1, hl.2, hr.2⟩, fun ⟨hsub, hl, hr⟩ ↦ ⟨⟨hsub, hl⟩, ⟨hsub, hr⟩⟩⟩
/-- A relation `R ⊆ A ×ˢ B` is reduced if each `(a, b) ∈ R` is left- or right-unique. -/
def IsReducedRel (R : Set (X × X)) (A B : Set X) : Prop := R ⊆ A ×ˢ B ∧
  ∀ a b : X, (a, b) ∈ R → (∀ b' ∈ B, (a, b') ∈ R → b' = b) ∨ (∀ a' ∈ A, (a', b) ∈ R → a' = a)
/-- Unfolding of `IsReducedRel`. -/
theorem isReducedRel_def (R : Set (X × X)) (A B : Set X) :
    IsReducedRel R A B = (R ⊆ A ×ˢ B ∧ ∀ a b : X, (a, b) ∈ R →
      (∀ b' ∈ B, (a, b') ∈ R → b' = b) ∨ (∀ a' ∈ A, (a', b) ∈ R → a' = a)) := rfl
/-- Equivalence characterization of `IsReducedRel`. -/
@[simp, grind =] theorem isReducedRel_iff {R : Set (X × X)} {A B : Set X} :
    IsReducedRel R A B ↔ R ⊆ A ×ˢ B ∧ ∀ a b : X, (a, b) ∈ R →
      (∀ b' ∈ B, (a, b') ∈ R → b' = b) ∨ (∀ a' ∈ A, (a', b) ∈ R → a' = a) := Iff.rfl
/-- A relation `R ⊆ A ×ˢ B` is reduced complete if it is both complete and reduced. -/
def IsReducedCompleteRel (R : Set (X × X)) (A B : Set X) : Prop :=
  IsCompleteRel R A B ∧ IsReducedRel R A B
/-- Unfolding of `IsReducedCompleteRel`. -/
theorem isReducedCompleteRel_def (R : Set (X × X)) (A B : Set X) :
    IsReducedCompleteRel R A B = (IsCompleteRel R A B ∧ IsReducedRel R A B) := rfl
/-- Equivalence characterization of `IsReducedCompleteRel`. -/
@[simp, grind =] theorem isReducedCompleteRel_iff {R : Set (X × X)} {A B : Set X} :
    IsReducedCompleteRel R A B ↔ IsCompleteRel R A B ∧ IsReducedRel R A B := Iff.rfl
end RelationsBasic
section RelationsMetric
variable {X : Type*} [PseudoMetricSpace X]
/-- A relation `R ⊆ A ×ˢ B` is `λ`-proximal (`1 ≤ λ`) if `dist p.1 p.2 ≤ λ * hausdorffDist A B`. -/
def IsProximalRelWith (lam : ℝ) (R : Set (X × X)) (A B : Set X) : Prop :=
  R ⊆ A ×ˢ B ∧ 1 ≤ lam ∧ ∀ p ∈ R, dist p.1 p.2 ≤ lam * Metric.hausdorffDist A B
/-- Unfolding of `IsProximalRelWith`. -/
theorem isProximalRelWith_def (lam : ℝ) (R : Set (X × X)) (A B : Set X) :
    IsProximalRelWith lam R A B =
      (R ⊆ A ×ˢ B ∧ 1 ≤ lam ∧ ∀ p ∈ R, dist p.1 p.2 ≤ lam * Metric.hausdorffDist A B) := rfl
/-- Equivalence characterization of `IsProximalRelWith`. -/
@[simp, grind =] theorem isProximalRelWith_iff {lam : ℝ} {R : Set (X × X)} {A B : Set X} :
    IsProximalRelWith lam R A B ↔
      R ⊆ A ×ˢ B ∧ 1 ≤ lam ∧ ∀ p ∈ R, dist p.1 p.2 ≤ lam * Metric.hausdorffDist A B := Iff.rfl
/-- Monotonicity of `IsProximalRelWith` in `lam`. -/
theorem IsProximalRelWith.mono {lam lam' : ℝ} {R : Set (X × X)} {A B : Set X}
    (h : IsProximalRelWith lam R A B) (hle : lam ≤ lam') : IsProximalRelWith lam' R A B :=
  ⟨h.1, h.2.1.trans hle, fun p hp ↦ (h.2.2 p hp).trans
    (mul_le_mul_of_nonneg_right hle Metric.hausdorffDist_nonneg)⟩
/-- A relation `R ⊆ A ×ˢ B` is proximal if it is `1`-proximal. -/
def IsProximalRel (R : Set (X × X)) (A B : Set X) : Prop := IsProximalRelWith 1 R A B
/-- Unfolding of `IsProximalRel`. -/
theorem isProximalRel_def (R : Set (X × X)) (A B : Set X) :
    IsProximalRel R A B = IsProximalRelWith 1 R A B := rfl
/-- Equivalence characterization of `IsProximalRel`. -/
@[simp, grind =] theorem isProximalRel_iff {R : Set (X × X)} {A B : Set X} :
    IsProximalRel R A B ↔ R ⊆ A ×ˢ B ∧ ∀ p ∈ R, dist p.1 p.2 ≤ Metric.hausdorffDist A B := by
  simp [isProximalRel_def, isProximalRelWith_iff]
end RelationsMetric
section RelationsTop
variable {X : Type*} [TopologicalSpace X]
/-- A relation `R ⊆ A ×ˢ B` is densely complete if its domain and range are dense in `A`, `B`. -/
def IsDenselyCompleteRel (R : Set (X × X)) (A B : Set X) : Prop := R ⊆ A ×ˢ B ∧
  A ⊆ closure {a ∈ A | ∃ b ∈ B, (a, b) ∈ R} ∧ B ⊆ closure {b ∈ B | ∃ a ∈ A, (a, b) ∈ R}
/-- Unfolding of `IsDenselyCompleteRel`. -/
theorem isDenselyCompleteRel_def (R : Set (X × X)) (A B : Set X) :
    IsDenselyCompleteRel R A B = (R ⊆ A ×ˢ B ∧
      A ⊆ closure {a ∈ A | ∃ b ∈ B, (a, b) ∈ R} ∧ B ⊆ closure {b ∈ B | ∃ a ∈ A, (a, b) ∈ R}) := rfl
/-- Equivalence characterization of `IsDenselyCompleteRel`. -/
@[simp, grind =] theorem isDenselyCompleteRel_iff {R : Set (X × X)} {A B : Set X} :
    IsDenselyCompleteRel R A B ↔ R ⊆ A ×ˢ B ∧
      A ⊆ closure {a ∈ A | ∃ b ∈ B, (a, b) ∈ R} ∧ B ⊆ closure {b ∈ B | ∃ a ∈ A, (a, b) ∈ R} :=
  Iff.rfl
/-- Every complete relation is densely complete. -/
theorem IsCompleteRel.isDenselyCompleteRel {R : Set (X × X)} {A B : Set X}
    (hR : IsCompleteRel R A B) : IsDenselyCompleteRel R A B := by
  rw [isCompleteRel_iff] at hR; exact ⟨hR.1, fun a ha ↦ subset_closure ⟨ha, hR.2.1 a ha⟩,
    fun b hb ↦ subset_closure ⟨hb, hR.2.2 b hb⟩⟩
end RelationsTop
section ProximalRealization
variable {X : Type*} [MetricSpace X]
/-- For `A, B : PrecompactClosed X` and `a ∈ A`, some `b' ∈ B.toCompletionCompacts` realizes
`infDist a B ≤ dist A B`. -/
theorem precompactClosed_exists_mem_completion_dist_le (A B : PrecompactClosed X)
    {a : X} (ha : a ∈ A) : ∃ b' ∈ B.toCompletionCompacts,
      dist (a : Completion X) b' = Metric.infDist a (B : Set X) ∧
      dist (a : Completion X) b' ≤ dist A B := by
  obtain ⟨b', hb', hdist⟩ := B.exists_mem_completion_dist_eq a
  exact ⟨b', hb', hdist, hdist.le.trans (A.infDist_le_dist_of_mem ha)⟩
/-- The canonical `λ`-proximal relation `R_λ ⊆ A ×ˢ B` on `ClosedBoundeds X`. -/
def closedBoundedsProximalRelWith (lam : ℝ) (A B : ClosedBoundeds X) : Set (X × X) :=
  {p ∈ (A : Set X) ×ˢ (B : Set X) | dist p.1 p.2 ≤ lam * dist A B}
/-- Unfolding of `closedBoundedsProximalRelWith`. -/
theorem closedBoundedsProximalRelWith_def (lam : ℝ) (A B : ClosedBoundeds X) :
    closedBoundedsProximalRelWith lam A B =
      {p ∈ (A : Set X) ×ˢ (B : Set X) | dist p.1 p.2 ≤ lam * dist A B} := rfl
/-- Membership characterization for `closedBoundedsProximalRelWith`. -/
@[simp, grind =] theorem mem_closedBoundedsProximalRelWith {lam : ℝ} {A B : ClosedBoundeds X}
    {p : X × X} : p ∈ closedBoundedsProximalRelWith lam A B ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.1 p.2 ≤ lam * dist A B := by
  rw [closedBoundedsProximalRelWith_def]; simp only [mem_prod, SetLike.mem_coe, and_assoc]; rfl
/-- For `1 ≤ lam`, `closedBoundedsProximalRelWith lam A B` is `λ`-proximal. -/
theorem isProximalRelWith_closedBoundedsProximalRelWith {lam : ℝ} (hlam : 1 ≤ lam)
    (A B : ClosedBoundeds X) :
    IsProximalRelWith lam (closedBoundedsProximalRelWith lam A B) (A : Set X) (B : Set X) :=
  ⟨fun _ hp ↦ ⟨(mem_closedBoundedsProximalRelWith.mp hp).1,
    (mem_closedBoundedsProximalRelWith.mp hp).2.1⟩,
    hlam, fun _ hp ↦ (mem_closedBoundedsProximalRelWith.mp hp).2.2⟩
/-- For `1 < lam`, `closedBoundedsProximalRelWith lam A B` is complete. -/
theorem isCompleteRel_closedBoundedsProximalRelWith {lam : ℝ} (hlam : 1 < lam)
    (A B : ClosedBoundeds X) :
    IsCompleteRel (closedBoundedsProximalRelWith lam A B) (A : Set X) (B : Set X) := by
  refine isCompleteRel_iff.mpr ⟨fun _ hp ↦ ⟨(mem_closedBoundedsProximalRelWith.mp hp).1,
    (mem_closedBoundedsProximalRelWith.mp hp).2.1⟩, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := ClosedBoundeds.exists_mem_dist_le_mul hlam ha
    exact ⟨b, hb, mem_closedBoundedsProximalRelWith.mpr ⟨ha, hb, hab⟩⟩
  · obtain ⟨a, ha, hba⟩ := ClosedBoundeds.exists_mem_dist_le_mul hlam hb
    rw [dist_comm b a, dist_comm B A] at hba
    exact ⟨a, ha, mem_closedBoundedsProximalRelWith.mpr ⟨ha, hb, hba⟩⟩
/-- For `1 < lam` and `A, B : ClosedBoundeds X`, there exists a `λ`-proximal complete relation. -/
theorem exists_proximalRelWith_isCompleteRel_of_one_lt {lam : ℝ} (hlam : 1 < lam)
    (A B : ClosedBoundeds X) : ∃ R : Set (X × X),
      IsCompleteRel R (A : Set X) (B : Set X) ∧ IsProximalRelWith lam R (A : Set X) (B : Set X) :=
  ⟨closedBoundedsProximalRelWith lam A B, isCompleteRel_closedBoundedsProximalRelWith hlam A B,
    isProximalRelWith_closedBoundedsProximalRelWith hlam.le A B⟩
/-- The canonical `1`-proximal relation `R ⊆ A ×ˢ B` on `NonemptyCompacts X`. -/
def nonemptyCompactsProximalRel (A B : NonemptyCompacts X) : Set (X × X) :=
  {p ∈ (A : Set X) ×ˢ (B : Set X) | dist p.1 p.2 ≤ dist A B}
/-- Unfolding of `nonemptyCompactsProximalRel`. -/
theorem nonemptyCompactsProximalRel_def (A B : NonemptyCompacts X) :
    nonemptyCompactsProximalRel A B =
      {p ∈ (A : Set X) ×ˢ (B : Set X) | dist p.1 p.2 ≤ dist A B} := rfl
/-- Membership characterization for `nonemptyCompactsProximalRel`. -/
@[simp, grind =] theorem mem_nonemptyCompactsProximalRel {A B : NonemptyCompacts X} {p : X × X} :
    p ∈ nonemptyCompactsProximalRel A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.1 p.2 ≤ dist A B := by
  rw [nonemptyCompactsProximalRel_def]; simp only [mem_prod, SetLike.mem_coe, and_assoc]; rfl
/-- `nonemptyCompactsProximalRel A B` is proximal. -/
theorem isProximalRel_nonemptyCompactsProximalRel (A B : NonemptyCompacts X) :
    IsProximalRel (nonemptyCompactsProximalRel A B) (A : Set X) (B : Set X) :=
  isProximalRel_iff.mpr ⟨fun _ hp ↦ ⟨(mem_nonemptyCompactsProximalRel.mp hp).1,
    (mem_nonemptyCompactsProximalRel.mp hp).2.1⟩,
    fun _ hp ↦ (mem_nonemptyCompactsProximalRel.mp hp).2.2⟩
/-- `nonemptyCompactsProximalRel A B` is complete. -/
theorem isCompleteRel_nonemptyCompactsProximalRel (A B : NonemptyCompacts X) :
    IsCompleteRel (nonemptyCompactsProximalRel A B) (A : Set X) (B : Set X) := by
  have hfin : Metric.hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded
  refine isCompleteRel_iff.mpr ⟨fun _ hp ↦ ⟨(mem_nonemptyCompactsProximalRel.mp hp).1,
    (mem_nonemptyCompactsProximalRel.mp hp).2.1⟩, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨b, hb, hinf⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
    exact ⟨b, hb, mem_nonemptyCompactsProximalRel.mpr
      ⟨ha, hb, hinf ▸ Metric.infDist_le_hausdorffDist_of_mem ha hfin⟩⟩
  · obtain ⟨a, ha, hinf⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty b
    exact ⟨a, ha, mem_nonemptyCompactsProximalRel.mpr ⟨ha, hb, by
      rw [dist_comm a b, ← hinf, dist_comm A B]
      exact Metric.infDist_le_hausdorffDist_of_mem hb (by rwa [Metric.hausdorffEDist_comm])⟩⟩
/-- Every pair `A, B : NonemptyCompacts X` admits a proximal complete relation. -/
theorem exists_proximalRel_isCompleteRel_of_nonemptyCompacts (A B : NonemptyCompacts X) :
    ∃ R : Set (X × X),
      IsCompleteRel R (A : Set X) (B : Set X) ∧ IsProximalRel R (A : Set X) (B : Set X) :=
  ⟨nonemptyCompactsProximalRel A B, isCompleteRel_nonemptyCompactsProximalRel A B,
    isProximalRel_nonemptyCompactsProximalRel A B⟩
/-- Bounded union (`BndImgLmm`): if `𝒞 ⊆ J ⊆ ClosedBoundeds X` is bounded, then `⋃ C ∈ 𝒞, C` is
bounded in `X`. -/
theorem isBounded_sUnion_of_isBounded {J : Set (ClosedBoundeds X)} {𝒞 : Set J}
    (h𝒞 : Bornology.IsBounded 𝒞) :
    Bornology.IsBounded (⋃ C ∈ 𝒞, ((C : ClosedBoundeds X) : Set X)) := by
  have himg : Bornology.IsBounded ((Subtype.val : J → ClosedBoundeds X) '' 𝒞) :=
    isometry_subtype_coe.lipschitzWith.isBounded_image h𝒞
  simpa only [biUnion_image] using ClosedBoundeds.isBounded_biUnion_of_isBounded himg
/-- Precompact union (`UnionLmm` (i)): the union of a compact family in `PrecompactClosed X` is
totally bounded in `X`. -/
theorem precompact_sUnion_of_isCompact {𝒞 : Set (PrecompactClosed X)} (h𝒞 : IsCompact 𝒞) :
    TotallyBounded (⋃ C ∈ 𝒞, (C : Set X)) :=
  PrecompactClosed.totallyBounded_biUnion_of_isCompact h𝒞
/-- Compact union (`UnionLmm` (ii)): the union of a compact family in `NonemptyCompacts X` is
compact in `X`. -/
theorem compact_sUnion_of_isCompact {𝒞 : Set (NonemptyCompacts X)} (h𝒞 : IsCompact 𝒞) :
    IsCompact (⋃ C ∈ 𝒞, (C : Set X)) := by
  rw [isCompact_iff_isSeqCompact]
  intro f hf
  choose C hC𝒞 hfC using fun n ↦ mem_iUnion₂.mp (hf n)
  obtain ⟨C₀, hC₀𝒞, φ, hφ_mono, hC_lim⟩ := h𝒞.isSeqCompact hC𝒞
  choose y hy hinf using fun n ↦ C₀.isCompact.exists_infDist_eq_dist C₀.nonempty (f (φ n))
  obtain ⟨y₀, hy₀, ψ, hψ_mono, hy_lim⟩ := C₀.isCompact.isSeqCompact hy
  refine ⟨y₀, mem_biUnion hC₀𝒞 hy₀, φ ∘ ψ, hφ_mono.comp hψ_mono, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist_fy : Filter.Tendsto (fun n ↦ dist (f (φ n)) (y n)) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
      rw [← hinf n]
      exact (ClosedBoundeds.infDist_le_dist_of_mem (t := C₀.toClosedBoundeds) (hfC (φ n))).trans_eq
        (NonemptyCompacts.isometry_toClosedBoundeds.dist_eq (C (φ n)) C₀))
      (tendsto_iff_dist_tendsto_zero.mp hC_lim)
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_triangle ((f ∘ φ ∘ ψ) n) (y (ψ n)) y₀)
    (by
      simpa only [Function.comp_apply, add_zero] using
        (hdist_fy.comp hψ_mono.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hy_lim))
/-- Pointwise Cauchy diagonal extraction (`PWCCLmm` (i)) on countable domains into sequentially
precompact targets. -/
theorem exists_pointwise_cauchySeq_of_countable {T K : Type*} [Countable T] [PseudoMetricSpace K]
    (hK : IsSeqPrecompact (univ : Set K)) (f : ℕ → T → K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ t : T, CauchySeq (fun n ↦ f (s n) t) :=
  exists_strictMono_forall_cauchySeq_of_countable hK f (fun _ _ ↦ mem_univ _)
/-- Pointwise convergent diagonal extraction (`PWCCLmm` (ii)) on countable domains into
sequentially compact targets. -/
theorem exists_pointwise_tendsto_of_countable {T K : Type*} [Countable T] [TopologicalSpace K]
    (hK : IsSeqCompact (univ : Set K)) (f : ℕ → T → K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : T → K, ∀ t : T, Filter.Tendsto (fun n ↦ f (s n) t)
      Filter.atTop (nhds (g t)) := by
  obtain ⟨s, hs, g, -, hg⟩ :=
    exists_strictMono_forall_tendsto_of_countable hK f (fun _ _ ↦ mem_univ _)
  exact ⟨s, hs, g, hg⟩
/-- Gluing lemma (`GluLmm`): every locally `c`-Lipschitz map on a `λ`-quasiconvex space is
globally `(λ * c)`-Lipschitz. -/
theorem gluLmm {Y : Type*} [PseudoMetricSpace Y] {lam c : ℝ} (hX : IsQuasiconvexSpaceWith lam X)
    {f : X → Y} (hf : IsLocallyLipschitzWith c f) : LipschitzWith (lam * c).toNNReal f :=
  hf.lipschitzWith_of_isQuasiconvexSpaceWith (hX := hX)
/-- Factorization inequality (`FactznProp`): `dist (A ⊔ B) (C ⊔ D) ≤ max (dist A C) (dist B D)`
for `A, B, C, D : ClosedBoundeds X`. -/
theorem factznProp (A B C D : ClosedBoundeds X) :
    dist (A ⊔ B) (C ⊔ D) ≤ max (dist A C) (dist B D) :=
  ClosedBoundeds.dist_sup_le A B C D
end ProximalRealization

/-! ### Lipschitz Subset Connectivity and Weak Connectivity -/
section SubsetConnectivity
variable {X : Type*} [MetricSpace X]
/-- `A` is `L`-Lipschitz `X`-connected to `B` in `J ⊆ ClosedBoundeds X`. -/
def IsLipschitzXConnected (L : ℝ) (J : Set (ClosedBoundeds X)) (A B : ClosedBoundeds X) : Prop :=
  0 ≤ L ∧ ∃ S : Set C(I, X), (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧ (∀ c ∈ S, c 0 ∈ A ∧ c 1 ∈ B) ∧
    IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) ∧
    ∀ t : I, ∃ C ∈ J, (C : Set X) = closure {c t | c ∈ S}
/-- Unfolding of `IsLipschitzXConnected`. -/
theorem isLipschitzXConnected_def (L : ℝ) (J : Set (ClosedBoundeds X)) (A B : ClosedBoundeds X) :
    IsLipschitzXConnected L J A B = (0 ≤ L ∧ ∃ S : Set C(I, X),
      (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧ (∀ c ∈ S, c 0 ∈ A ∧ c 1 ∈ B) ∧
      IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) ∧
      ∀ t : I, ∃ C ∈ J, (C : Set X) = closure {c t | c ∈ S}) := rfl
/-- Equivalence characterization of `IsLipschitzXConnected`. -/
@[simp, grind =] theorem isLipschitzXConnected_iff {L : ℝ} {J : Set (ClosedBoundeds X)}
    {A B : ClosedBoundeds X} : IsLipschitzXConnected L J A B ↔ 0 ≤ L ∧ ∃ S : Set C(I, X),
      (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧ (∀ c ∈ S, c 0 ∈ A ∧ c 1 ∈ B) ∧
      IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) ∧
      ∀ t : I, ∃ C ∈ J, (C : Set X) = closure {c t | c ∈ S} := Iff.rfl
/-- Monotonicity of `IsLipschitzXConnected` in `L`. -/
theorem IsLipschitzXConnected.mono {L L' : ℝ} {J : Set (ClosedBoundeds X)} {A B : ClosedBoundeds X}
    (h : IsLipschitzXConnected L J A B) (hLL' : L ≤ L') : IsLipschitzXConnected L' J A B := by
  rcases h with ⟨hL, S, hLip, hEnd, hRel, hJ⟩; exact ⟨hL.trans hLL', S,
    fun c hc ↦ (hLip c hc).weaken (Real.toNNReal_le_toNNReal hLL'), hEnd, hRel, hJ⟩
/-- `A` is `L`-Lipschitz weakly `X`-connected to `B` in `J ⊆ ClosedBoundeds X`. -/
def IsLipschitzWeaklyXConnected (L : ℝ) (J : Set (ClosedBoundeds X)) (A B : ClosedBoundeds X) :
    Prop := 0 ≤ L ∧ ∃ S : Set C(I, Completion X), (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧
  (∀ c ∈ S, c 0 ∈ closure ((↑) '' (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) ∧
  IsDenselyCompleteRel {(c 0, c 1) | c ∈ S}
    (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))) ∧
  ∀ t : I, ∃ C ∈ J, ((↑) '' (C : Set X)) = closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)
/-- Unfolding of `IsLipschitzWeaklyXConnected`. -/
theorem isLipschitzWeaklyXConnected_def (L : ℝ) (J : Set (ClosedBoundeds X))
    (A B : ClosedBoundeds X) : IsLipschitzWeaklyXConnected L J A B = (0 ≤ L ∧ ∃ S : Set C(I,
      Completion X), (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧ (∀ c ∈ S, c 0 ∈ closure ((↑) ''
        (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) ∧ IsDenselyCompleteRel {(c 0, c 1) |
        c ∈ S} (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))) ∧ ∀ t : I, ∃ C ∈ J,
        ((↑) '' (C : Set X)) = closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) := rfl
/-- Equivalence characterization of `IsLipschitzWeaklyXConnected`. -/
@[simp, grind =] theorem isLipschitzWeaklyXConnected_iff {L : ℝ} {J : Set (ClosedBoundeds X)}
    {A B : ClosedBoundeds X} : IsLipschitzWeaklyXConnected L J A B ↔ 0 ≤ L ∧ ∃ S : Set C(I,
      Completion X), (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧ (∀ c ∈ S, c 0 ∈ closure ((↑) ''
        (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) ∧ IsDenselyCompleteRel {(c 0, c 1) |
        c ∈ S} (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))) ∧ ∀ t : I, ∃ C ∈ J,
        ((↑) '' (C : Set X)) = closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X) := Iff.rfl
/-- Monotonicity of `IsLipschitzWeaklyXConnected` in `L`. -/
theorem IsLipschitzWeaklyXConnected.mono {L L' : ℝ} {J : Set (ClosedBoundeds X)}
    {A B : ClosedBoundeds X} (h : IsLipschitzWeaklyXConnected L J A B) (hLL' : L ≤ L') :
    IsLipschitzWeaklyXConnected L' J A B := by
  rcases h with ⟨hL, S, hLip, hEnd, hRel, hJ⟩; exact ⟨hL.trans hLL', S,
    fun c hc ↦ (hLip c hc).weaken (Real.toNNReal_le_toNNReal hLL'), hEnd, hRel, hJ⟩
/-- `A` is `L`-Lipschitz densely weakly `X`-connected to `B` in `J` (with trace-density guard). -/
def IsLipschitzDenseWeaklyXConnected (L : ℝ) (J : Set (ClosedBoundeds X)) (A B : ClosedBoundeds X) :
    Prop := 0 ≤ L ∧ ∃ S : Set C(I, Completion X), (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧
  (∀ c ∈ S, c 0 ∈ closure ((↑) '' (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) ∧
  IsDenselyCompleteRel {(c 0, c 1) | c ∈ S}
    (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))) ∧
  (∀ t : I, ∃ C ∈ J, ((↑) '' (C : Set X)) = closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X))
    ∧ ∀ t : I, closure (closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) =
      closure {c t | c ∈ S}
/-- Unfolding of `IsLipschitzDenseWeaklyXConnected`. -/
theorem isLipschitzDenseWeaklyXConnected_def (L : ℝ) (J : Set (ClosedBoundeds X))
    (A B : ClosedBoundeds X) : IsLipschitzDenseWeaklyXConnected L J A B = (0 ≤ L ∧ ∃ S : Set C(I,
      Completion X), (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧ (∀ c ∈ S, c 0 ∈ closure ((↑) ''
        (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) ∧ IsDenselyCompleteRel {(c 0, c 1) |
        c ∈ S} (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))) ∧ (∀ t : I, ∃ C ∈ J,
        ((↑) '' (C : Set X)) = closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) ∧ ∀ t : I,
        closure (closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) = closure {c t | c ∈ S}) :=
  rfl
/-- Equivalence characterization of `IsLipschitzDenseWeaklyXConnected`. -/
@[simp, grind =] theorem isLipschitzDenseWeaklyXConnected_iff {L : ℝ} {J : Set (ClosedBoundeds X)}
    {A B : ClosedBoundeds X} : IsLipschitzDenseWeaklyXConnected L J A B ↔ 0 ≤ L ∧ ∃ S : Set C(I,
      Completion X), (∀ c ∈ S, LipschitzWith L.toNNReal c) ∧ (∀ c ∈ S, c 0 ∈ closure ((↑) ''
        (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) ∧ IsDenselyCompleteRel {(c 0, c 1) |
        c ∈ S} (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))) ∧ (∀ t : I, ∃ C ∈ J,
        ((↑) '' (C : Set X)) = closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) ∧ ∀ t : I,
        closure (closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) = closure {c t | c ∈ S} :=
  Iff.rfl
/-- Forgetful implication from dense weak connectivity to weak connectivity. -/
theorem IsLipschitzDenseWeaklyXConnected.toIsLipschitzWeaklyXConnected {L : ℝ}
    {J : Set (ClosedBoundeds X)} {A B : ClosedBoundeds X}
    (h : IsLipschitzDenseWeaklyXConnected L J A B) : IsLipschitzWeaklyXConnected L J A B := by
  rcases h with ⟨hL, S, hLip, hEnd, hRel, hJ, -⟩; exact ⟨hL, S, hLip, hEnd, hRel, hJ⟩
/-- Monotonicity of `IsLipschitzDenseWeaklyXConnected` in `L`. -/
theorem IsLipschitzDenseWeaklyXConnected.mono {L L' : ℝ} {J : Set (ClosedBoundeds X)}
    {A B : ClosedBoundeds X} (h : IsLipschitzDenseWeaklyXConnected L J A B) (hLL' : L ≤ L') :
    IsLipschitzDenseWeaklyXConnected L' J A B := by
  rcases h with ⟨hL, S, hLip, hEnd, hRel, hJ, hDense⟩; exact ⟨hL.trans hLL', S,
    fun c hc ↦ (hLip c hc).weaken (Real.toNNReal_le_toNNReal hLL'), hEnd, hRel, hJ, hDense⟩

private lemma closure_image_subset_of_dense {A B : Set X} (P : X → X → Prop)
    (Q : Completion X → Completion X → Prop) (hA : A ⊆ closure {a ∈ A | ∃ b ∈ B, P a b})
    (hmap : ∀ a ∈ A, ∀ b ∈ B, P a b → Q (a : Completion X) (b : Completion X)) :
    closure (((↑) : X → Completion X) '' A) ⊆
      closure {a' ∈ closure ((↑) '' A) | ∃ b' ∈ closure ((↑) '' B), Q a' b'} := by
  refine closure_minimal ?_ isClosed_closure; rintro _ ⟨a, haA, rfl⟩
  have hsub : ((↑) : X → Completion X) '' {a₀ ∈ A | ∃ b₀ ∈ B, P a₀ b₀} ⊆
      {a' ∈ closure ((↑) '' A) | ∃ b' ∈ closure ((↑) '' B), Q a' b'} := by
    rintro _ ⟨a₀, ⟨ha₀A, b₀, hb₀B, hab⟩, rfl⟩; exact ⟨subset_closure (mem_image_of_mem _ ha₀A),
      b₀, subset_closure (mem_image_of_mem _ hb₀B), hmap a₀ ha₀A b₀ hb₀B hab⟩
  exact closure_mono hsub (image_closure_subset_closure_image (Completion.continuous_coe X)
    (mem_image_of_mem _ (hA haA)))

/-- Every `L`-Lipschitz `X`-connection yields an `L`-Lipschitz dense weak `X`-connection. -/
theorem IsLipschitzXConnected.toIsLipschitzDenseWeaklyXConnected {L : ℝ}
    {J : Set (ClosedBoundeds X)} {A B : ClosedBoundeds X} (h : IsLipschitzXConnected L J A B) :
    IsLipschitzDenseWeaklyXConnected L J A B := by
  rcases h with ⟨hL, S, hLip, hEnd, hRel, hJ⟩
  let ι : X → Completion X := (↑); let ιC : C(X, Completion X) := ⟨ι, Completion.continuous_coe X⟩
  let S' : Set C(I, Completion X) := (fun c ↦ ιC.comp c) '' S
  have hS'_slice : ∀ t : I, {c' t | c' ∈ S'} = ι '' {c t | c ∈ S} := fun t ↦ by ext z; simp [S', ιC]
  refine ⟨hL, S', ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩; change LipschitzWith L.toNNReal (ι ∘ ⇑c)
    simpa only [one_mul] using (Completion.coe_isometry (α := X)).lipschitzWith.comp (hLip c hc)
  · rintro _ ⟨c, hc, rfl⟩; exact ⟨subset_closure (mem_image_of_mem ι (hEnd c hc).1),
      subset_closure (mem_image_of_mem ι (hEnd c hc).2)⟩
  · rw [isDenselyCompleteRel_iff] at hRel ⊢; refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨subset_closure (mem_image_of_mem ι (hEnd c hc).1),
        subset_closure (mem_image_of_mem ι (hEnd c hc).2)⟩
    · refine closure_image_subset_of_dense _ _ hRel.2.1 fun a _ b _ ⟨c, hcS, hceq⟩ ↦ ?_
      rcases Prod.ext_iff.mp hceq with ⟨rfl, rfl⟩; exact ⟨ιC.comp c, ⟨c, hcS, rfl⟩, rfl⟩
    · refine closure_image_subset_of_dense _ _ hRel.2.2 fun b _ a _ ⟨c, hcS, hceq⟩ ↦ ?_
      rcases Prod.ext_iff.mp hceq with ⟨rfl, rfl⟩; exact ⟨ιC.comp c, ⟨c, hcS, rfl⟩, rfl⟩
  · intro t; obtain ⟨C, hCJ, hCeq⟩ := hJ t; refine ⟨C, hCJ, ?_⟩; rw [hS'_slice t, hCeq,
      (Completion.isDenseInducing_coe (α := X)).isInducing.closure_eq_preimage_closure_image,
      image_preimage_eq_inter_range]
  · intro t; rw [hS'_slice t]
    exact le_antisymm (closure_minimal inter_subset_left isClosed_closure) (closure_mono
      fun z hz ↦ ⟨subset_closure hz, by rcases hz with ⟨x, _, rfl⟩; exact mem_range_self x⟩)
end SubsetConnectivity
/-! ### Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- Non-vacuity witness: `univ : Set (NonemptyCompacts ℝ)` is a stable covering subspace. -/
theorem isStableCoveringCompacts_univ_real :
    IsStableCoveringCompacts (univ : Set (NonemptyCompacts ℝ)) := isStableCoveringCompacts_univ ℝ
/-- Non-vacuity witness: `{0}` is `1`-Lipschitz `ℝ`-connected to `{1}` in `univ`. -/
theorem isLipschitzXConnected_singleton_real :
    IsLipschitzXConnected 1 (univ : Set (ClosedBoundeds ℝ))
      (ClosedBoundeds.singleton (0 : ℝ)) (ClosedBoundeds.singleton (1 : ℝ)) := by
  let γ : C(I, ℝ) := (Path.segment (0 : ℝ) 1 : Path (0 : ℝ) 1)
  have hLip : LipschitzWith (1 : ℝ).toNNReal γ := LipschitzWith.of_dist_le' fun s t ↦ by
    simp [γ, Path.segment_apply, AffineMap.lineMap_apply_ring, Subtype.dist_eq, Real.dist_eq]
  refine ⟨zero_le_one, {γ}, fun c hc ↦ (mem_singleton_iff.mp hc) ▸ hLip, fun c hc ↦ ?_,
    ⟨?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · rcases mem_singleton_iff.mp hc with rfl; simp [γ]
  · rintro _ ⟨c, hc, rfl⟩; rcases mem_singleton_iff.mp hc with rfl; simp [γ]
  · intro a ha; rw [ClosedBoundeds.coe_singleton, mem_singleton_iff] at ha; subst ha
    exact subset_closure ⟨ClosedBoundeds.mem_singleton.mpr rfl, 1,
      ClosedBoundeds.mem_singleton.mpr rfl, γ, mem_singleton γ, by simp [γ]⟩
  · intro b hb; rw [ClosedBoundeds.coe_singleton, mem_singleton_iff] at hb; subst hb
    exact subset_closure ⟨ClosedBoundeds.mem_singleton.mpr rfl, 0,
      ClosedBoundeds.mem_singleton.mpr rfl, γ, mem_singleton γ, by simp [γ]⟩
  · refine ⟨ClosedBoundeds.singleton (γ t), mem_univ _, ?_⟩; rw [ClosedBoundeds.coe_singleton,
      show {c t | c ∈ ({γ} : Set C(I, ℝ))} = {γ t} by ext; simp, closure_singleton]
/-- Non-vacuity witness: `{0}` is `1`-Lipschitz densely weakly `ℝ`-connected to `{1}` in `univ`. -/
theorem isLipschitzDenseWeaklyXConnected_singleton_real :
    IsLipschitzDenseWeaklyXConnected 1 (univ : Set (ClosedBoundeds ℝ))
      (ClosedBoundeds.singleton (0 : ℝ)) (ClosedBoundeds.singleton (1 : ℝ)) :=
  isLipschitzXConnected_singleton_real.toIsLipschitzDenseWeaklyXConnected
/-- Non-vacuity of `RegulatedSubsets ℝ ⊤`: `⊤ : Closeds ℝ` belongs to `RegulatedSubsets ℝ ⊤`. -/
theorem nonempty_regulatedSubsets_top_real : Nonempty (RegulatedSubsets ℝ ⊤) :=
  ⟨⟨⊤, ⟨0, trivial⟩, by simp⟩⟩
/-- Obstruction witness: `RegulatedSubsets ℝ ⊤` contains no singleton `{x}`. -/
theorem not_exists_singleton_regulatedSubsets_top_real (x : ℝ) :
    ¬ ∃ A : RegulatedSubsets ℝ ⊤, (A : Set ℝ) = {x} := by
  refine RegulatedSubsets.not_exists_singleton_of_not_isBounded (fun hb ↦ ?_) x
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : ℝ)
  have hmem : r + 1 ∈ Metric.closedBall (0 : ℝ) r := hr (mem_univ _)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem; linarith [le_abs_self (r + 1)]
end Witnesses
end Papers.arxiv_2308_07725
