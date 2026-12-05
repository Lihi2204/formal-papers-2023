module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Uniqueness and homogeneity
   of non-separable Urysohn universal ultrametric spaces", arXiv:2302.00306,
   https://arxiv.org/abs/2302.00306. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00306.RangeSet
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.MetricSpace.Basic

/-!
# Petaloid ultrametric spaces and basic properties

This module formalizes the definition of $\mathscr{N}(R)$-injective spaces, $S$-Urysohn universal
ultrametric spaces, $R$-petaloid spaces (`df:petal`), ultrahomogeneity, and all results of
Section 2 (`sec:pre`) of Yoshito Ishiki, *Uniqueness and homogeneity of non-separable Urysohn
universal ultrametric spaces* (`arXiv:2302.00306`).

## Main declarations

* `IsFiniteRUltrametricInjective`: $\mathscr{N}(R)$-injectivity for finite $R$-ultrametric spaces.
* `IsUrysohnUniversalUltrametric`: separable complete $\mathscr{N}(S)$-injective $S$-ultrametric
  space.
* `IsUltrahomogeneous`, `IsCompactlyUltrahomogeneous`: finite and compact ultrahomogeneity.
* `Petal`, `IsPetaloid`: $R$-petal structure and $R$-petaloid ultrametric spaces (`df:petal`).
* `Petal.zero_subsingleton`: $\Pi(X, \{0\})$ is a singleton (`lem:000`).
* `Petal.exists_dist_eq_infDist`: distance to a petal piece is attained (`lem:18:p6`).
* `Petal.mono`: monotonicity of petals (`lem:petalinclusion`).
* `Petal.trace`, `Petal.exists_piece_eq_Ioi`, `Petal.mem_piece_trace`: trace of a point and its
  petal membership (`lem:trace`).
* `Petal.infDist_eq_sInf`: distance to a petal piece in terms of traces (`lem:approx`).
* `Petal.trace_inter_Ioi_eq_of_dist_le`: equality of upper trace truncations (`cor:equal`).
* `Petal.exists_superset_of_totallyBounded`: totally bounded subsets lie in a single petal piece
  (`prop:compacttrace`).
* `completeSpace_of_isPetaloid`: every $R$-petaloid space is complete (`prop:petalcomp`).
* `isFiniteRUltrametricInjective_of_isPetaloid`: every $R$-petaloid space is
  $\mathscr{N}(R)$-injective (`prop:fininj`).
* `exists_isometry_of_separableSpace`: universality for separable $R$-ultrametric spaces
  (`prop:universal`).
* `Petal.dense_iUnion_finiteExtension`: density of $\bigcup_{T \in \mathbf{F}(R/S)} \Pi(X, T)$
  (`lem:dense`).

## Source correspondence

* Definition `df:petal` (`Unique.tex`, lines 435–479): `Petal`, `IsPetaloid`.
* Section 1 (`Unique.tex`, lines 518–526): `IsUltrahomogeneous`, `IsCompactlyUltrahomogeneous`.
* Lemma `lem:000` (`Unique.tex`, lines 689–704): `Petal.zero_nonempty`, `Petal.zero_subsingleton`.
* Lemma `lem:18:p6` (`Unique.tex`, lines 708–725): `Petal.exists_dist_eq_infDist`.
* Lemma `lem:petalinclusion` (`Unique.tex`, lines 727–740): `Petal.mono`.
* Lemma `lem:trace` (`Unique.tex`, lines 783–863): `Petal.exists_piece_eq_Ioi`,
  `Petal.mem_piece_trace`.
* Lemma `lem:approx` (`Unique.tex`, lines 866–915): `Petal.infDist_eq_sInf`.
* Corollary `cor:equal` (`Unique.tex`, lines 918–935): `Petal.trace_inter_Ioi_eq_of_dist_le`.
* Proposition `prop:compacttrace` (`Unique.tex`, lines 991–1032):
  `Petal.exists_superset_of_totallyBounded`.
* Proposition `prop:petalcomp` (`Unique.tex`, lines 1038–1057): `completeSpace_of_isPetaloid`.
* Proposition `prop:fininj` (`Unique.tex`, lines 1061–1087):
  `isFiniteRUltrametricInjective_of_isPetaloid`.
* Proposition `prop:universal` (`Unique.tex`, lines 1091–1103):
  `exists_isometry_of_separableSpace`.
* Lemma `lem:dense` (`Unique.tex`, lines 1116–1133): `Petal.dense_iUnion_finiteExtension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

private lemma ten_mem_R {R : Set ℝ} (S : tenuousRangeSubsets R) : S.1 ⊆ R :=
  (mem_tenuousRangeSubsets_iff.mp S.2).1

private lemma ten_isRange {R : Set ℝ} (S : tenuousRangeSubsets R) : IsRangeSet S.1 :=
  (mem_tenuousRangeSubsets_iff.mp S.2).2.1

private lemma ten_isTenuous {R : Set ℝ} (S : tenuousRangeSubsets R) : IsTenuous S.1 :=
  (mem_tenuousRangeSubsets_iff.mp S.2).2.2

/-- A metric space `X` is *$\mathscr{N}(R)$-injective* if every isometric embedding `ψ : A → X`
from a finite $R$-valued ultrametric space `A` extends along any isometric embedding `φ : A → B`
into a finite $R$-valued ultrametric space `B`. -/
def IsFiniteRUltrametricInjective (R : Set ℝ) (X : Type*) [MetricSpace X] : Prop :=
  ∀ (A B : Type) [Fintype A] [MetricSpace A] [IsUltrametricDist A]
    [Fintype B] [MetricSpace B] [IsUltrametricDist B],
    IsRValuedDist R A → IsRValuedDist R B →
    ∀ (φ : A → B) (ψ : A → X), Isometry φ → Isometry ψ →
    ∃ θ : B → X, Isometry θ ∧ ∀ a : A, θ (φ a) = ψ a

/-- Characterization of `IsFiniteRUltrametricInjective`. -/
theorem isFiniteRUltrametricInjective_iff {R : Set ℝ} {X : Type*} [MetricSpace X] :
    IsFiniteRUltrametricInjective R X ↔
      ∀ (A B : Type) [Fintype A] [MetricSpace A] [IsUltrametricDist A]
        [Fintype B] [MetricSpace B] [IsUltrametricDist B],
        IsRValuedDist R A → IsRValuedDist R B →
        ∀ (φ : A → B) (ψ : A → X), Isometry φ → Isometry ψ →
        ∃ θ : B → X, Isometry θ ∧ ∀ a : A, θ (φ a) = ψ a :=
  Iff.rfl

/-- Universe-polymorphic extension property deduced from `IsFiniteRUltrametricInjective`. -/
theorem IsFiniteRUltrametricInjective.extend {R : Set ℝ} {X : Type*} [MetricSpace X]
    (hX : IsFiniteRUltrametricInjective R X)
    {A : Type*} {B : Type*} [Finite A] [MetricSpace A] [IsUltrametricDist A]
    [Finite B] [MetricSpace B] [IsUltrametricDist B]
    (hA : IsRValuedDist R A) (hB : IsRValuedDist R B)
    {φ : A → B} {ψ : A → X} (hφ : Isometry φ) (hψ : Isometry ψ) :
    ∃ θ : B → X, Isometry θ ∧ ∀ a : A, θ (φ a) = ψ a := by
  classical
  let fA : Fintype A := Fintype.ofFinite A
  let fB : Fintype B := Fintype.ofFinite B
  let eA : A ≃ Fin (@Fintype.card A fA) := @Fintype.equivFin A fA
  let eB : B ≃ Fin (@Fintype.card B fB) := @Fintype.equivFin B fB
  let mA : MetricSpace (Fin (@Fintype.card A fA)) :=
    MetricSpace.induced eA.symm eA.symm.injective inferInstance
  let mB : MetricSpace (Fin (@Fintype.card B fB)) :=
    MetricSpace.induced eB.symm eB.symm.injective inferInstance
  have huA : @IsUltrametricDist (Fin (@Fintype.card A fA)) mA.toDist :=
    ⟨fun x y z ↦ dist_triangle_max (eA.symm x) (eA.symm y) (eA.symm z)⟩
  have huB : @IsUltrametricDist (Fin (@Fintype.card B fB)) mB.toDist :=
    ⟨fun x y z ↦ dist_triangle_max (eB.symm x) (eB.symm y) (eB.symm z)⟩
  have hrA : @IsRValuedDist R (Fin (@Fintype.card A fA)) mA.toDist :=
    isRValuedDist_iff.mpr fun x y ↦ isRValuedDist_iff.mp hA (eA.symm x) (eA.symm y)
  have hrB : @IsRValuedDist R (Fin (@Fintype.card B fB)) mB.toDist :=
    isRValuedDist_iff.mpr fun x y ↦ isRValuedDist_iff.mp hB (eB.symm x) (eB.symm y)
  have heA : @Isometry A (Fin (@Fintype.card A fA)) PseudoMetricSpace.toPseudoEMetricSpace
      mA.toPseudoEMetricSpace eA :=
    Isometry.of_dist_eq fun x y ↦ by
      change dist (eA.symm (eA x)) (eA.symm (eA y)) = dist x y
      simp
  have heB_symm : @Isometry (Fin (@Fintype.card B fB)) B mB.toPseudoEMetricSpace
      PseudoMetricSpace.toPseudoEMetricSpace eB.symm :=
    Isometry.of_dist_eq fun x y ↦ rfl
  have heA_symm : @Isometry (Fin (@Fintype.card A fA)) A mA.toPseudoEMetricSpace
      PseudoMetricSpace.toPseudoEMetricSpace eA.symm :=
    Isometry.of_dist_eq fun x y ↦ rfl
  have heB : @Isometry B (Fin (@Fintype.card B fB)) PseudoMetricSpace.toPseudoEMetricSpace
      mB.toPseudoEMetricSpace eB :=
    Isometry.of_dist_eq fun x y ↦ by
      change dist (eB.symm (eB x)) (eB.symm (eB y)) = dist x y
      simp
  obtain ⟨θ', hθ'_iso, hθ'_ext⟩ :=
    @hX (Fin (@Fintype.card A fA)) (Fin (@Fintype.card B fB)) inferInstance mA huA
      inferInstance mB huB hrA hrB (eB ∘ φ ∘ eA.symm) (ψ ∘ eA.symm)
      (heB.comp (hφ.comp heA_symm)) (hψ.comp heA_symm)
  refine ⟨θ' ∘ eB, hθ'_iso.comp heB, fun a ↦ ?_⟩
  have := hθ'_ext (eA a)
  simpa using this

/-- Every $\mathscr{N}(R)$-injective metric space (for a range set `R`) is nonempty. -/
theorem IsFiniteRUltrametricInjective.nonempty {R : Set ℝ} (hR : IsRangeSet R)
    {X : Type*} [MetricSpace X] (hX : IsFiniteRUltrametricInjective R X) : Nonempty X := by
  have hu0 : IsUltrametricDist Empty := ⟨fun x ↦ x.elim⟩
  have hu1 : IsUltrametricDist Unit := ⟨fun _ _ _ ↦ by simp⟩
  have hr0 : IsRValuedDist R Empty := isRValuedDist_iff.mpr fun x ↦ x.elim
  have hr1 : IsRValuedDist R Unit := isRValuedDist_iff.mpr fun _ _ ↦ by simpa using hR.zero_mem
  obtain ⟨θ, -, -⟩ := @hX Empty Unit inferInstance inferInstance hu0 inferInstance inferInstance
    hu1 hr0 hr1 Empty.elim Empty.elim
    (Isometry.of_dist_eq fun x ↦ x.elim) (Isometry.of_dist_eq fun x ↦ x.elim)
  exact ⟨θ ()⟩

/-- An *$S$-Urysohn universal ultrametric space* is a separable, complete,
$\mathscr{N}(S)$-injective $S$-valued ultrametric space. -/
def IsUrysohnUniversalUltrametric (S : Set ℝ) (X : Type*) [MetricSpace X] : Prop :=
  IsUltrametricDist X ∧ IsRValuedDist S X ∧ TopologicalSpace.SeparableSpace X ∧ CompleteSpace X ∧
    IsFiniteRUltrametricInjective S X

lemma isUrysohnUniversalUltrametric_iff {S : Set ℝ} {X : Type*} [MetricSpace X] :
    IsUrysohnUniversalUltrametric S X ↔
      IsUltrametricDist X ∧ IsRValuedDist S X ∧ TopologicalSpace.SeparableSpace X ∧
        CompleteSpace X ∧ IsFiniteRUltrametricInjective S X :=
  Iff.rfl

theorem IsUrysohnUniversalUltrametric.nonempty {S : Set ℝ} (hS : IsRangeSet S)
    {X : Type*} [MetricSpace X] (hX : IsUrysohnUniversalUltrametric S X) : Nonempty X :=
  hX.2.2.2.2.nonempty hS

theorem IsUrysohnUniversalUltrametric.subsingleton_of_eq_singleton_zero
    {X : Type*} [MetricSpace X] (hX : IsUrysohnUniversalUltrametric {(0 : ℝ)} X) :
    Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  have hd : dist x y ∈ ({(0 : ℝ)} : Set ℝ) := isRValuedDist_iff.mp hX.2.1 x y
  rw [Set.mem_singleton_iff, dist_eq_zero] at hd
  exact hd

/-- A metric space `X` is *ultrahomogeneous* if every isometry from a finite subset `A ⊆ X` into
`X` extends to an isometric bijection `X ≃ᵢ X`. -/
def IsUltrahomogeneous (X : Type*) [MetricSpace X] : Prop :=
  ∀ (A : Set X), A.Finite → ∀ (φ : A → X), Isometry φ → ∃ F : X ≃ᵢ X, ∀ a : A, F a = φ a

lemma isUltrahomogeneous_iff {X : Type*} [MetricSpace X] :
    IsUltrahomogeneous X ↔
      ∀ (A : Set X), A.Finite → ∀ (φ : A → X), Isometry φ → ∃ F : X ≃ᵢ X, ∀ a : A, F a = φ a :=
  Iff.rfl

/-- A metric space `X` is *compactly ultrahomogeneous* if every isometry from a compact subset
`A ⊆ X` into `X` extends to an isometric bijection `X ≃ᵢ X`. -/
def IsCompactlyUltrahomogeneous (X : Type*) [MetricSpace X] : Prop :=
  ∀ (A : Set X), IsCompact A → ∀ (φ : A → X), Isometry φ → ∃ F : X ≃ᵢ X, ∀ a : A, F a = φ a

lemma isCompactlyUltrahomogeneous_iff {X : Type*} [MetricSpace X] :
    IsCompactlyUltrahomogeneous X ↔
      ∀ (A : Set X), IsCompact A → ∀ (φ : A → X), Isometry φ → ∃ F : X ≃ᵢ X, ∀ a : A, F a = φ a :=
  Iff.rfl

theorem IsCompactlyUltrahomogeneous.isUltrahomogeneous {X : Type*} [MetricSpace X]
    (hX : IsCompactlyUltrahomogeneous X) : IsUltrahomogeneous X :=
  fun A hA φ hφ ↦ hX A hA.isCompact φ hφ

/-- **Definition `df:petal` (`Unique.tex`, lines 435–479)**:
An *$R$-petal* on a metric space `X` is a family `piece : TEN(R) → Set X` of subspaces such that:
- `(P1)` for every `S ∈ TEN(R)`, `piece S` is an $S$-Urysohn universal ultrametric space;
- `(P2)` `⋃ S ∈ TEN(R), piece S = univ`;
- `(P3)` `piece S ∩ piece T = piece (S ∩ T)` for all `S, T ∈ TEN(R)`;
- `(P4)` `infDist x (piece S) ∈ (T \ S) ∪ {0}` whenever `S, T ∈ TEN(R)` and `x ∈ piece T`. -/
structure Petal (R : Set ℝ) (X : Type*) [MetricSpace X] where
  /-- The $S$-piece `Π(X, S)` for each `S ∈ TEN(R)`. -/
  piece : tenuousRangeSubsets R → Set X
  /-- `(P1)`: Each piece `Π(X, S)` is an $S$-Urysohn universal ultrametric space. -/
  urysohn : ∀ S : tenuousRangeSubsets R, IsUrysohnUniversalUltrametric S.1 (piece S)
  /-- `(P2)`: The union of all pieces covers `X`. -/
  iUnion_eq : (⋃ S : tenuousRangeSubsets R, piece S) = Set.univ
  /-- `(P3)`: Intersection of pieces equals the piece of the intersection. -/
  inter_eq : ∀ S T : tenuousRangeSubsets R,
    piece S ∩ piece T = piece ⟨S.1 ∩ T.1, tenuousRangeSubsets.inter S.2 T.2⟩
  /-- `(P4)`: Distance from `x ∈ Π(X, T)` to `Π(X, S)` lies in `(T \ S) ∪ {0}`. -/
  infDist_mem : ∀ (S T : tenuousRangeSubsets R) (x : X),
    x ∈ piece T → Metric.infDist x (piece S) ∈ insert (0 : ℝ) (T.1 \ S.1)

/-- A metric space `X` is *$R$-petaloid* (`df:petal`) if it is an $R$-valued ultrametric space
admitting an $R$-petal. -/
def IsPetaloid (R : Set ℝ) (X : Type*) [MetricSpace X] : Prop :=
  IsUltrametricDist X ∧ IsRValuedDist R X ∧ Nonempty (Petal R X)

lemma isPetaloid_iff {R : Set ℝ} {X : Type*} [MetricSpace X] :
    IsPetaloid R X ↔ IsUltrametricDist X ∧ IsRValuedDist R X ∧ Nonempty (Petal R X) :=
  Iff.rfl

section PetalProperties

variable {R : Set ℝ} {X : Type*} [MetricSpace X]

lemma Petal.piece_nonempty (P : Petal R X) (S : tenuousRangeSubsets R) : (P.piece S).Nonempty := by
  obtain ⟨x⟩ := (P.urysohn S).nonempty (ten_isRange S)
  exact ⟨x.1, x.2⟩

lemma Petal.piece_complete (P : Petal R X) (S : tenuousRangeSubsets R) :
    CompleteSpace (P.piece S) :=
  (P.urysohn S).2.2.2.1

lemma Petal.piece_isClosed (P : Petal R X) (S : tenuousRangeSubsets R) :
    IsClosed (P.piece S) := by
  classical
  have : CompleteSpace (P.piece S) := P.piece_complete S
  rw [← closure_eq_iff_isClosed]
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_closure hx⟩
  have happrox : ∀ n : ℕ, ∃ p : P.piece S, dist (p : X) x < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hx (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨y, hyS⟩, by simpa [dist_comm] using hxy⟩
  choose u hu using happrox
  have hu_tendsto : Tendsto (fun n ↦ (u n : X)) atTop (nhds x) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ lt_trans (hu n) ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn1]
    have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  have hu_cauchy : CauchySeq u := by
    rw [cauchySeq_iff_le_tendsto_0]
    have hc := cauchySeq_iff_le_tendsto_0.mp hu_tendsto.cauchySeq
    simpa [Subtype.dist_eq] using hc
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hy_val : Tendsto (fun n ↦ (u n : X)) atTop (nhds y.1) := tendsto_subtype_rng.mp hy
  rw [tendsto_nhds_unique hu_tendsto hy_val]
  exact y.2

/-- **Lemma `lem:000` (`Unique.tex`, lines 689–704)**:
For any $R$-petal `P`, the piece `Π(X, {0})` is a singleton (nonempty and subsingleton). -/
theorem Petal.zero_nonempty (hR : IsRangeSet R) (P : Petal R X) :
    (P.piece ⟨{(0 : ℝ)}, singleton_zero_mem_tenuousRangeSubsets hR⟩).Nonempty :=
  P.piece_nonempty _

theorem Petal.zero_subsingleton (hR : IsRangeSet R) (P : Petal R X) :
    (P.piece ⟨{(0 : ℝ)}, singleton_zero_mem_tenuousRangeSubsets hR⟩).Subsingleton := by
  have hsub := (P.urysohn ⟨{(0 : ℝ)}, singleton_zero_mem_tenuousRangeSubsets hR⟩)
    |>.subsingleton_of_eq_singleton_zero
  intro x hx y hy
  exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨y, hy⟩)

/-- **Lemma `lem:18:p6` (`Unique.tex`, lines 708–725)**:
For every `S ∈ TEN(R)` and `x ∈ X`, there exists `p ∈ Π(X, S)` such that
`infDist x (Π(X, S)) = dist x p`. -/
theorem Petal.exists_dist_eq_infDist (P : Petal R X) (S : tenuousRangeSubsets R) (x : X) :
    ∃ p ∈ P.piece S, Metric.infDist x (P.piece S) = dist x p := by
  have hx_mem : x ∈ ⋃ T : tenuousRangeSubsets R, P.piece T := by
    rw [P.iUnion_eq]
    exact Set.mem_univ x
  obtain ⟨T, hxT⟩ := Set.mem_iUnion.mp hx_mem
  let U : tenuousRangeSubsets R := ⟨S.1 ∪ T.1, tenuousRangeSubsets.union S.2 T.2⟩
  have hxU : x ∈ P.piece U := by
    have heq : T.1 ∩ U.1 = T.1 := Set.inter_eq_left.mpr Set.subset_union_right
    have hT_sub : P.piece T ⊆ P.piece U := by
      intro z hz
      have hcap : z ∈ P.piece ⟨T.1 ∩ U.1, tenuousRangeSubsets.inter T.2 U.2⟩ := by
        have : (⟨T.1 ∩ U.1, tenuousRangeSubsets.inter T.2 U.2⟩ : tenuousRangeSubsets R) = T :=
          Subtype.ext heq
        rwa [this]
      rw [← P.inter_eq] at hcap
      exact hcap.2
    exact hT_sub hxT
  have hS_sub : P.piece S ⊆ P.piece U := by
    intro z hz
    have heq : S.1 ∩ U.1 = S.1 := Set.inter_eq_left.mpr Set.subset_union_left
    have hcap : z ∈ P.piece ⟨S.1 ∩ U.1, tenuousRangeSubsets.inter S.2 U.2⟩ := by
      have : (⟨S.1 ∩ U.1, tenuousRangeSubsets.inter S.2 U.2⟩ : tenuousRangeSubsets R) = S :=
        Subtype.ext heq
      rwa [this]
    rw [← P.inter_eq] at hcap
    exact hcap.2
  let D : Set ℝ := (fun p ↦ dist x p) '' P.piece S
  have hDE : D ⊆ U.1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact isRValuedDist_iff.mp (P.urysohn U).2.1 ⟨x, hxU⟩ ⟨p, hS_sub hp⟩
  have hD_ne : D.Nonempty := (P.piece_nonempty S).image _
  have hD_bound : (0 : ℝ) ∈ D ∨ ∃ r > 0, D ⊆ Set.Ici r := by
    by_cases hxS : x ∈ P.piece S
    · exact Or.inl ⟨x, hxS, dist_self x⟩
    · right
      obtain ⟨r, hr_pos, hr_ball⟩ :=
        Metric.isOpen_iff.mp (P.piece_isClosed S).isOpen_compl x hxS
      refine ⟨r, hr_pos, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      rw [Set.mem_Ici]
      by_contra! hlt
      exact hr_ball (Metric.mem_ball'.mpr hlt) hp
  obtain ⟨m, ⟨p, hp, rfl⟩, hm_least⟩ :=
    exists_isLeast_of_isTenuous (ten_isTenuous U) (isRangeSet_iff.mp (ten_isRange U)).1
      hDE hD_ne hD_bound
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · exact Metric.infDist_le_dist_of_mem hp
  · exact (Metric.le_infDist (P.piece_nonempty S)).mpr fun q hq ↦ hm_least.2 ⟨q, hq, rfl⟩

/-- **Lemma `lem:petalinclusion` (`Unique.tex`, lines 727–740)**:
If `S, T ∈ TEN(R)` satisfy `S ⊆ T`, then `Π(X, S) ⊆ Π(X, T)`. -/
theorem Petal.mono (P : Petal R X) {S T : tenuousRangeSubsets R} (hST : S.1 ⊆ T.1) :
    P.piece S ⊆ P.piece T := by
  intro x hx
  have hsub : (⟨S.1 ∩ T.1, tenuousRangeSubsets.inter S.2 T.2⟩ : tenuousRangeSubsets R) = S :=
    Subtype.ext (Set.inter_eq_left.mpr hST)
  have hx_cap : x ∈ P.piece S ∩ P.piece T := by
    rw [P.inter_eq, hsub]
    exact hx
  exact hx_cap.2

/-- The *trace* `Tr(x)` (`Unique.tex`, lines 777–781) of `x ∈ X` with respect to an $R$-petal `P`
is `⋂ {S ∈ TEN(R) | x ∈ Π(X, S)}`. -/
def Petal.trace (P : Petal R X) (x : X) : Set ℝ :=
  ⋂ (S : tenuousRangeSubsets R) (_ : x ∈ P.piece S), S.1

lemma Petal.trace_subset_of_mem (P : Petal R X) {x : X} {S : tenuousRangeSubsets R}
    (hx : x ∈ P.piece S) : P.trace x ⊆ S.1 :=
  Set.iInter₂_subset S hx

lemma Petal.trace_mem_tenuousRangeSubsets (P : Petal R X) (x : X) :
    P.trace x ∈ tenuousRangeSubsets R := by
  have hx_mem : x ∈ ⋃ S : tenuousRangeSubsets R, P.piece S := by
    rw [P.iUnion_eq]
    exact Set.mem_univ x
  obtain ⟨S₀, hxS₀⟩ := Set.mem_iUnion.mp hx_mem
  have hsub : P.trace x ⊆ S₀.1 := P.trace_subset_of_mem hxS₀
  have h0 : (0 : ℝ) ∈ P.trace x :=
    Set.mem_iInter₂.mpr fun S _ ↦ (ten_isRange S).zero_mem
  rw [mem_tenuousRangeSubsets_iff]
  refine ⟨hsub.trans (ten_mem_R S₀),
    isRangeSet_iff.mpr ⟨hsub.trans (isRangeSet_iff.mp (ten_isRange S₀)).1, h0⟩, ?_⟩
  exact (ten_isTenuous S₀).rangeSubset (isRangeSet_iff.mp (ten_isRange S₀)).1 hsub h0

/-- **Lemma `lem:trace` (1) (`Unique.tex`, lines 790–795)**:
For every `x ∈ X` and `r > 0`, there exists `S ∈ TEN(R)` such that
`Tr(x) ∩ (r, ∞) = S ∩ (r, ∞)` and `x ∈ Π(X, S)`. -/
theorem Petal.exists_piece_eq_Ioi (P : Petal R X) (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ S : tenuousRangeSubsets R, P.trace x ∩ Set.Ioi r = S.1 ∩ Set.Ioi r ∧ x ∈ P.piece S := by
  classical
  have hx_mem : x ∈ ⋃ S : tenuousRangeSubsets R, P.piece S := by
    rw [P.iUnion_eq]
    exact Set.mem_univ x
  obtain ⟨S₀, hxS₀⟩ := Set.mem_iUnion.mp hx_mem
  let D : Set ℝ := (S₀.1 \ P.trace x) ∩ Set.Ioi r
  have hD_fin : D.Finite :=
    ((ten_isTenuous S₀).finite_inter_Ioi hr).subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  have hpick : ∀ p ∈ hD_fin.toFinset, ∃ Sp : tenuousRangeSubsets R, x ∈ P.piece Sp ∧ p ∉ Sp.1 := by
    intro p hp
    rw [hD_fin.mem_toFinset] at hp
    have hp_not : p ∉ P.trace x := hp.1.2
    simp only [Petal.trace, Set.mem_iInter, not_forall] at hp_not
    obtain ⟨Sp, hxSp, hpSp⟩ := hp_not
    exact ⟨Sp, hxSp, hpSp⟩
  choose Sp hSp_mem hSp_nmem using hpick
  let S_set : Set ℝ := S₀.1 ∩ ⋂ p, ⋂ (hp : p ∈ hD_fin.toFinset), (Sp p hp).1
  have hS_ten : S_set ∈ tenuousRangeSubsets R := by
    have hsub : S_set ⊆ S₀.1 := Set.inter_subset_left
    have h0 : (0 : ℝ) ∈ S_set :=
      ⟨(ten_isRange S₀).zero_mem, Set.mem_iInter₂.mpr fun p hp ↦ (ten_isRange (Sp p hp)).zero_mem⟩
    rw [mem_tenuousRangeSubsets_iff]
    exact ⟨hsub.trans (ten_mem_R S₀),
      isRangeSet_iff.mpr ⟨hsub.trans (isRangeSet_iff.mp (ten_isRange S₀)).1, h0⟩,
      (ten_isTenuous S₀).rangeSubset (isRangeSet_iff.mp (ten_isRange S₀)).1 hsub h0⟩
  have hxS : x ∈ P.piece ⟨S_set, hS_ten⟩ := by
    suffices h : ∀ (F : Finset ℝ) (hF : F ⊆ hD_fin.toFinset),
        x ∈ P.piece ⟨S₀.1 ∩ ⋂ p ∈ F, (Sp p (hF ‹_›)).1, by
          have hsub : S₀.1 ∩ ⋂ p ∈ F, (Sp p (hF ‹_›)).1 ⊆ S₀.1 := Set.inter_subset_left
          have h0 : (0 : ℝ) ∈ S₀.1 ∩ ⋂ p ∈ F, (Sp p (hF ‹_›)).1 :=
            ⟨(ten_isRange S₀).zero_mem,
              Set.mem_iInter₂.mpr fun p hp ↦ (ten_isRange (Sp p (hF hp))).zero_mem⟩
          rw [mem_tenuousRangeSubsets_iff]
          exact ⟨hsub.trans (ten_mem_R S₀),
            isRangeSet_iff.mpr ⟨hsub.trans (isRangeSet_iff.mp (ten_isRange S₀)).1, h0⟩,
            (ten_isTenuous S₀).rangeSubset (isRangeSet_iff.mp (ten_isRange S₀)).1 hsub h0⟩⟩ by
      have := h hD_fin.toFinset Finset.Subset.rfl
      convert this using 2
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      convert hxS₀ using 2
      ext y
      simp
    | @insert a F' ha ih =>
      intro hF
      have ha' : a ∈ hD_fin.toFinset := hF (Finset.mem_insert_self a F')
      have hF' : F' ⊆ hD_fin.toFinset := (Finset.subset_insert a F').trans hF
      have hx_prev := ih hF'
      have hx_a := hSp_mem a ha'
      have hx_inter : x ∈ P.piece _ ∩ P.piece (Sp a ha') := ⟨hx_prev, hx_a⟩
      rw [P.inter_eq] at hx_inter
      convert hx_inter using 2
      ext y
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨hy0, hya, hyF⟩ ↦ ⟨⟨hy0, hyF⟩, hya⟩,
        fun ⟨⟨hy0, hyF⟩, hya⟩ ↦ ⟨hy0, hya, hyF⟩⟩
  refine ⟨⟨S_set, hS_ten⟩, ?_, hxS⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Ioi]
  refine ⟨fun ⟨hy_tr, hyr⟩ ↦ ⟨P.trace_subset_of_mem hxS hy_tr, hyr⟩, fun ⟨hyS, hyr⟩ ↦ ⟨?_, hyr⟩⟩
  by_contra hy_ntr
  have hyD : y ∈ hD_fin.toFinset := hD_fin.mem_toFinset.mpr ⟨⟨hyS.1, hy_ntr⟩, hyr⟩
  exact hSp_nmem y hyD (Set.mem_iInter₂.mp hyS.2 y hyD)

/-- **Lemma `lem:trace` (2) (`Unique.tex`, lines 796–798)**:
Every point `x ∈ X` belongs to the petal piece of its own trace: `x ∈ Π(X, Tr(x))`. -/
theorem Petal.mem_piece_trace (P : Petal R X) (x : X) :
    x ∈ P.piece ⟨P.trace x, P.trace_mem_tenuousRangeSubsets x⟩ := by
  let trS : tenuousRangeSubsets R := ⟨P.trace x, P.trace_mem_tenuousRangeSubsets x⟩
  suffices hzero : Metric.infDist x (P.piece trS) = 0 by
    obtain ⟨p, hp, hdist⟩ := P.exists_dist_eq_infDist trS x
    rw [hzero, eq_comm, dist_eq_zero] at hdist
    change x ∈ P.piece trS
    rw [hdist]
    exact hp
  have hle : ∀ n : ℕ, Metric.infDist x (P.piece trS) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    obtain ⟨Sn, hSn_eq, hxSn⟩ := P.exists_piece_eq_Ioi x hpos
    have hmem := P.infDist_mem trS Sn x hxSn
    rcases hmem with h0 | ⟨hSn, hntr⟩
    · rw [h0]
      exact hpos.le
    · by_contra! hgt
      have hin : Metric.infDist x (P.piece trS) ∈ Sn.1 ∩ Set.Ioi ((1 / 2 : ℝ) ^ n) := ⟨hSn, hgt⟩
      rw [← hSn_eq] at hin
      exact hntr hin.1
  refine le_antisymm ?_ Metric.infDist_nonneg
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall hle)

/-- **Lemma `lem:approx` (`Unique.tex`, lines 866–915)**:
If `S ∈ TEN(R)` and `x ∉ Π(X, S)`, then
`infDist x (Π(X, S)) = sInf {t ∈ R | Tr(x) ∩ (t, ∞) ⊆ S ∩ (t, ∞)}` (attained at `u = infDist`). -/
theorem Petal.infDist_eq_sInf (P : Petal R X) (S : tenuousRangeSubsets R) {x : X}
    (hx : x ∉ P.piece S) :
    let u := Metric.infDist x (P.piece S)
    u ∈ {t ∈ R | P.trace x ∩ Set.Ioi t ⊆ S.1 ∩ Set.Ioi t} ∧
      IsLeast {t ∈ R | P.trace x ∩ Set.Ioi t ⊆ S.1 ∩ Set.Ioi t} u := by
  intro u
  let trS : tenuousRangeSubsets R := ⟨P.trace x, P.trace_mem_tenuousRangeSubsets x⟩
  obtain ⟨p, hp, hup⟩ := P.exists_dist_eq_infDist S x
  have hu_pos : 0 < u := by
    dsimp [u]
    rw [hup, dist_pos]
    intro hxp
    exact hx (hxp ▸ hp)
  have hu_mem : u ∈ P.trace x \ S.1 := by
    have h := P.infDist_mem S trS x (P.mem_piece_trace x)
    rcases h with h0 | hdiff
    · linarith [show u = 0 from h0]
    · exact hdiff
  have hsub : P.trace x ∩ Set.Ioi u ⊆ S.1 ∩ Set.Ioi u := by
    intro s ⟨hs_tr, hs_gt⟩
    refine ⟨?_, hs_gt⟩
    by_contra hs_nS
    let A_set : Set ℝ := (P.trace x \ {s}) ∪ S.1
    have hA_ten : A_set ∈ tenuousRangeSubsets R := by
      have h1 : P.trace x \ {s} ⊆ P.trace x := Set.sdiff_subset
      have hs_pos : 0 < s := lt_trans hu_pos hs_gt
      have h0 : (0 : ℝ) ∈ P.trace x \ {s} :=
        ⟨(ten_isRange trS).zero_mem, fun h ↦ by
          rw [Set.mem_singleton_iff] at h
          linarith⟩
      have hten1 : IsTenuous (P.trace x \ {s}) :=
        (ten_isTenuous trS).rangeSubset (isRangeSet_iff.mp (ten_isRange trS)).1 h1 h0
      rw [mem_tenuousRangeSubsets_iff]
      exact ⟨Set.union_subset (h1.trans (ten_mem_R trS)) (ten_mem_R S),
        isRangeSet_iff.mpr ⟨Set.union_subset (h1.trans (isRangeSet_iff.mp (ten_isRange trS)).1)
          (isRangeSet_iff.mp (ten_isRange S)).1, Or.inl h0⟩,
        isTenuous_union hten1 (h1.trans (isRangeSet_iff.mp (ten_isRange trS)).1)
          (ten_isTenuous S) (isRangeSet_iff.mp (ten_isRange S)).1⟩
    let A : tenuousRangeSubsets R := ⟨A_set, hA_ten⟩
    have hx_nA : x ∉ P.piece A := by
      intro hxA
      have hsA : s ∈ A_set := P.trace_subset_of_mem hxA hs_tr
      rcases hsA with ⟨_, hns⟩ | hsS
      · exact hns rfl
      · exact hs_nS hsS
    let v := Metric.infDist x (P.piece A)
    obtain ⟨q, hq, hvq⟩ := P.exists_dist_eq_infDist A x
    have hv_pos : 0 < v := by
      dsimp [v]
      rw [hvq, dist_pos]
      intro hxq
      exact hx_nA (hxq ▸ hq)
    have hSA : P.piece S ⊆ P.piece A := P.mono Set.subset_union_right
    have hvu : v ≤ u := by
      dsimp [v, u, Metric.infDist]
      exact ENNReal.toReal_mono (Metric.infEDist_ne_top (P.piece_nonempty S))
        (Metric.infEDist_anti hSA)
    have hv_diff : v ∈ P.trace x \ A_set := by
      rcases P.infDist_mem A trS x (P.mem_piece_trace x) with h0 | hdiff
      · linarith [show v = 0 from h0]
      · exact hdiff
    have hvs : v = s := by
      by_contra hne
      exact hv_diff.2 (Or.inl ⟨hv_diff.1, hne⟩)
    linarith [show u < s from hs_gt]
  refine ⟨⟨(ten_mem_R trS) hu_mem.1, hsub⟩, ⟨(ten_mem_R trS) hu_mem.1, hsub⟩, ?_⟩
  rintro t ⟨_, ht_sub⟩
  by_contra! hut
  have hu_in : u ∈ P.trace x ∩ Set.Ioi t := ⟨hu_mem.1, hut⟩
  exact hu_mem.2 (ht_sub hu_in).1

/-- **Corollary `cor:equal` (`Unique.tex`, lines 918–935)**:
If `x, y ∈ X` and `w ∈ R` satisfy `dist x y ≤ w`, then `Tr(x) ∩ (w, ∞) = Tr(y) ∩ (w, ∞)`. -/
theorem Petal.trace_inter_Ioi_eq_of_dist_le (P : Petal R X) {x y : X} {w : ℝ} (_hw : w ∈ R)
    (hxy : dist x y ≤ w) :
    P.trace x ∩ Set.Ioi w = P.trace y ∩ Set.Ioi w := by
  have half : ∀ a b : X, dist a b ≤ w → P.trace a ∩ Set.Ioi w ⊆ P.trace b ∩ Set.Ioi w := by
    intro a b hab
    let trB : tenuousRangeSubsets R := ⟨P.trace b, P.trace_mem_tenuousRangeSubsets b⟩
    by_cases ha : a ∈ P.piece trB
    · exact Set.inter_subset_inter_left _ (P.trace_subset_of_mem ha)
    · have hinf_le : Metric.infDist a (P.piece trB) ≤ w :=
        (Metric.infDist_le_dist_of_mem (P.mem_piece_trace b)).trans hab
      obtain ⟨⟨_, hsub⟩, _⟩ := P.infDist_eq_sInf trB ha
      intro z ⟨hza, hzw⟩
      exact ⟨(hsub ⟨hza, lt_of_le_of_lt hinf_le hzw⟩).1, hzw⟩
  exact Set.Subset.antisymm (half x y hxy) (half y x (dist_comm x y ▸ hxy))

/-- **Proposition `prop:compacttrace` (`Unique.tex`, lines 991–1032)**:
If `K ⊆ X` is totally bounded, there exists `S ∈ TEN(R)` such that `K ⊆ Π(X, S)`. -/
theorem Petal.exists_superset_of_totallyBounded (hR : IsRangeSet R) (hXR : IsRValuedDist R X)
    (P : Petal R X) {K : Set X} (hK : TotallyBounded K) :
    ∃ S : tenuousRangeSubsets R, K ⊆ P.piece S := by
  classical
  by_cases hK_ne : K.Nonempty
  · have hnet : ∀ n : ℕ, ∃ F : Finset X,
        (F : Set X) ⊆ K ∧ K ⊆ ⋃ y ∈ F, Metric.ball y ((1 / 2 : ℝ) ^ n) := by
      intro n
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      obtain ⟨F₀, hF₀_fin, hcov₀⟩ := Metric.totallyBounded_iff.mp hK ((1 / 2 : ℝ) ^ (n + 1)) hpos
      let G := hF₀_fin.toFinset.filter fun y ↦ (K ∩ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1))).Nonempty
      let pick : X → X := fun y ↦
        if h : (K ∩ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1))).Nonempty then h.some else hK_ne.some
      refine ⟨G.image pick, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_image] at hz
        rcases hz with ⟨y, hyG, rfl⟩
        rw [Finset.mem_filter] at hyG
        simp only [pick, hyG.2, dite_eq_left]
        exact hyG.2.some_mem.1
      · intro x hxK
        have hx_cov := hcov₀ hxK
        simp only [Set.mem_iUnion, exists_prop] at hx_cov
        rcases hx_cov with ⟨y, hyF₀, hxy⟩
        have hne : (K ∩ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1))).Nonempty := ⟨x, hxK, hxy⟩
        have hyG : y ∈ G := Finset.mem_filter.mpr ⟨hF₀_fin.mem_toFinset.mpr hyF₀, hne⟩
        refine Set.mem_iUnion₂.mpr ⟨pick y, Finset.mem_image_of_mem pick hyG, ?_⟩
        simp only [pick, hne, dite_eq_left]
        have hp_ball : hne.some ∈ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1)) := hne.some_mem.2
        rw [Metric.mem_ball] at hxy hp_ball ⊢
        have hhalf : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by
          ring
        linarith [dist_triangle x y hne.some, dist_comm y hne.some]
    choose F hFK hFcov using hnet
    let L : ℕ → Finset X := Nat.rec (F 0) (fun k prev ↦ prev ∪ F (k + 1))
    have hL_mono : ∀ n, L n ⊆ L (n + 1) := fun _ ↦ Finset.subset_union_left
    have hL_sub : ∀ n, ∀ y ∈ L n, y ∈ K := by
      intro n
      induction n with
      | zero => exact fun y hy ↦ hFK 0 hy
      | succ n ih =>
        intro y hy
        change y ∈ L n ∪ F (n + 1) at hy
        rcases Finset.mem_union.mp hy with hyn | hyF
        · exact ih y hyn
        · exact hFK (n + 1) hyF
    have hL_cov : ∀ n, K ⊆ ⋃ y ∈ L n, Metric.ball y ((1 / 2 : ℝ) ^ n) := by
      intro n
      cases n with
      | zero => exact hFcov 0
      | succ n =>
        refine (hFcov (n + 1)).trans ?_
        refine Set.iUnion₂_subset fun y hy ↦ Set.subset_iUnion₂_of_subset y
          (Finset.mem_union_right _ hy) ?_
        exact Subset.rfl
    let T : ℕ → Set ℝ := fun n ↦ ⋃ y ∈ L n, P.trace y
    have hT_range : ∀ n, IsRangeSet (T n) := by
      intro n
      obtain ⟨x₀, hx₀⟩ := hK_ne
      have hx₀_ball := hL_cov n hx₀
      simp only [Set.mem_iUnion, exists_prop] at hx₀_ball
      obtain ⟨y₀, hy₀, _⟩ := hx₀_ball
      have hsub : T n ⊆ R :=
        Set.iUnion₂_subset fun y _ ↦
          ten_mem_R ⟨P.trace y, P.trace_mem_tenuousRangeSubsets y⟩
      have h0 : (0 : ℝ) ∈ T n :=
        Set.mem_iUnion₂.mpr
          ⟨y₀, hy₀, (ten_isRange ⟨P.trace y₀, P.trace_mem_tenuousRangeSubsets y₀⟩).zero_mem⟩
      exact isRangeSet_iff.mpr ⟨hsub.trans (isRangeSet_iff.mp hR).1, h0⟩
    have hT_ten : ∀ n, IsTenuous (T n) := by
      intro n
      exact isTenuous_biUnion_finset (L n) (fun y ↦ P.trace y)
        (fun y _ ↦ ten_isTenuous ⟨P.trace y, P.trace_mem_tenuousRangeSubsets y⟩)
        (fun y _ ↦ (isRangeSet_iff.mp
          (ten_isRange ⟨P.trace y, P.trace_mem_tenuousRangeSubsets y⟩)).1)
    have hT_stab : ∀ n, T n ∩ Set.Ioi ((1 / 2 : ℝ) ^ n) =
        T (n + 1) ∩ Set.Ioi ((1 / 2 : ℝ) ^ n) := by
      intro n
      ext r
      simp only [T, Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Set.mem_Ioi]
      refine ⟨fun ⟨⟨y, hy, hry⟩, hr⟩ ↦ ⟨⟨y, hL_mono n hy, hry⟩, hr⟩, ?_⟩
      rintro ⟨⟨y, hy, hry⟩, hr⟩
      have hyK : y ∈ K := hL_sub (n + 1) y hy
      have hy_cov := hL_cov n hyK
      simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hy_cov
      obtain ⟨a, ha, hya⟩ := hy_cov
      have heq := P.trace_inter_Ioi_eq_of_dist_le (w := dist y a)
        (isRValuedDist_iff.mp hXR y a) le_rfl
      have hy_in : r ∈ P.trace y ∩ Set.Ioi (dist y a) := ⟨hry, lt_trans hya hr⟩
      rw [heq] at hy_in
      exact ⟨⟨a, ha, hy_in.1⟩, hr⟩
    obtain ⟨hS_range, hS_ten⟩ := isTenuous_iUnion_of_stabilizing hT_range hT_ten
      (fun n ↦ by positivity)
      (fun m n hmn ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      hT_stab
    have hS_sub : (⋃ n, T n) ⊆ R :=
      Set.iUnion_subset fun n ↦
        Set.iUnion₂_subset fun y _ ↦
          ten_mem_R ⟨P.trace y, P.trace_mem_tenuousRangeSubsets y⟩
    let S : tenuousRangeSubsets R :=
      ⟨⋃ n, T n, mem_tenuousRangeSubsets_iff.mpr ⟨hS_sub, hS_range, hS_ten⟩⟩
    refine ⟨S, ?_⟩
    have hdense_sub : K ⊆ closure (⋃ n : ℕ, {x : X | x ∈ L n}) := by
      intro x hxK
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) ε hε)
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
      have hlt : (1 / 2 : ℝ) ^ N < ε := by
        have := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at this
        exact this
      have hx_cov := hL_cov N hxK
      simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hx_cov
      obtain ⟨y, hy, hxy⟩ := hx_cov
      exact ⟨y, Set.mem_iUnion.mpr ⟨N, hy⟩, lt_trans hxy hlt⟩
    have hunion_sub : (⋃ n : ℕ, {x : X | x ∈ L n}) ⊆ P.piece S := by
      refine Set.iUnion_subset fun n y hy ↦ ?_
      have htr_sub : P.trace y ⊆ S.1 :=
        Set.subset_iUnion_of_subset n
          (Set.subset_iUnion₂ (s := fun y (_ : y ∈ L n) ↦ P.trace y) y hy)
      exact P.mono htr_sub (P.mem_piece_trace y)
    exact hdense_sub.trans ((P.piece_isClosed S).closure_subset_iff.mpr hunion_sub)
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    exact ⟨⟨{(0 : ℝ)}, singleton_zero_mem_tenuousRangeSubsets hR⟩, Set.empty_subset _⟩

/-- **Proposition `prop:petalcomp` (`Unique.tex`, lines 1038–1057)**:
Every $R$-petaloid ultrametric space is complete. -/
theorem completeSpace_of_isPetaloid (hR : IsRangeSet R) (hX : IsPetaloid R X) :
    CompleteSpace X := by
  obtain ⟨_, hXR, ⟨P⟩⟩ := hX
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨S, hS⟩ := P.exists_superset_of_totallyBounded hR hXR hu.totallyBounded_range
  let v : ℕ → P.piece S := fun n ↦ ⟨u n, hS ⟨n, rfl⟩⟩
  have hv : CauchySeq v := by
    rw [cauchySeq_iff_le_tendsto_0] at hu ⊢
    simpa [Subtype.dist_eq] using hu
  have : CompleteSpace (P.piece S) := P.piece_complete S
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hv
  exact ⟨l.1, tendsto_subtype_rng.mp hl⟩

/-- **Proposition `prop:fininj` (`Unique.tex`, lines 1061–1087)**:
Every $R$-petaloid ultrametric space is $\mathscr{N}(R)$-injective. -/
theorem isFiniteRUltrametricInjective_of_isPetaloid (hR : IsRangeSet R) (hX : IsPetaloid R X) :
    IsFiniteRUltrametricInjective R X := by
  obtain ⟨_, _, ⟨P⟩⟩ := hX
  intro A B _ _ _ _ _ _ _ hBR φ ψ hφ hψ
  let S_B : Set ℝ := Set.range fun p : B × B ↦ dist p.1 p.2
  let S_A : Set ℝ := ⋃ a : A, P.trace (ψ a)
  let S_set : Set ℝ := insert (0 : ℝ) (S_B ∪ S_A)
  have hS_sub : S_set ⊆ R := by
    rintro r (rfl | ⟨⟨a, b⟩, rfl⟩ | hr)
    · exact hR.zero_mem
    · exact isRValuedDist_iff.mp hBR a b
    · simp only [S_A, Set.mem_iUnion] at hr
      obtain ⟨a, ha⟩ := hr
      exact ten_mem_R ⟨P.trace (ψ a), P.trace_mem_tenuousRangeSubsets (ψ a)⟩ ha
  have hS_ten : IsTenuous S_set := by
    have hfin1 : (insert (0 : ℝ) S_B).Finite := (Set.finite_range _).insert 0
    have hten2 : IsTenuous S_A := by
      have hbi := isTenuous_biUnion_finset Finset.univ (fun a : A ↦ P.trace (ψ a))
        (fun a _ ↦ ten_isTenuous ⟨P.trace (ψ a), P.trace_mem_tenuousRangeSubsets (ψ a)⟩)
        (fun a _ ↦ (isRangeSet_iff.mp
          (ten_isRange ⟨P.trace (ψ a), P.trace_mem_tenuousRangeSubsets (ψ a)⟩)).1)
      simpa [S_A] using hbi
    have heq : S_set = insert (0 : ℝ) S_B ∪ S_A := by
      ext r
      simp only [S_set, Set.mem_insert_iff, Set.mem_union]
      tauto
    rw [heq]
    exact isTenuous_union (isTenuous_iff.mpr (Or.inl hfin1))
      (Set.insert_subset le_rfl (Set.range_subset_iff.mpr fun _ ↦ dist_nonneg))
      hten2 (Set.iUnion_subset fun a ↦
        (isRangeSet_iff.mp
          (ten_isRange ⟨P.trace (ψ a), P.trace_mem_tenuousRangeSubsets (ψ a)⟩)).1)
  let S : tenuousRangeSubsets R :=
    ⟨S_set, mem_tenuousRangeSubsets_iff.mpr
      ⟨hS_sub, isRangeSet_iff.mpr ⟨hS_sub.trans (isRangeSet_iff.mp hR).1, Set.mem_insert 0 _⟩,
        hS_ten⟩⟩
  have hψ_piece : ∀ a : A, ψ a ∈ P.piece S := by
    intro a
    have htr_sub : P.trace (ψ a) ⊆ S.1 :=
      (Set.subset_iUnion (fun x : A ↦ P.trace (ψ x)) a).trans
        (Set.subset_union_right.trans (Set.subset_insert _ _))
    exact P.mono htr_sub (P.mem_piece_trace (ψ a))
  have hBS : IsRValuedDist S.1 B := isRValuedDist_iff.mpr fun b₁ b₂ ↦
    Set.mem_insert_of_mem _ (Or.inl ⟨(b₁, b₂), rfl⟩)
  have hAS : IsRValuedDist S.1 A := isRValuedDist_iff.mpr fun a₁ a₂ ↦ by
    rw [← hφ.dist_eq a₁ a₂]
    exact isRValuedDist_iff.mp hBS (φ a₁) (φ a₂)
  let ψ' : A → P.piece S := fun a ↦ ⟨ψ a, hψ_piece a⟩
  have hψ' : Isometry ψ' := Isometry.of_dist_eq fun a₁ a₂ ↦ hψ.dist_eq a₁ a₂
  obtain ⟨θ', hθ'_iso, hθ'_ext⟩ :=
    (P.urysohn S).2.2.2.2 A B hAS hBS φ ψ' hφ hψ'
  refine ⟨fun b ↦ (θ' b).1, Isometry.of_dist_eq fun b₁ b₂ ↦ hθ'_iso.dist_eq b₁ b₂, fun a ↦ ?_⟩
  exact congrArg Subtype.val (hθ'_ext a)

/-- Extend an isometry defined on a dense subset into a complete metric space. -/
theorem Isometry.extendOfDense {Z Y : Type*} [MetricSpace Z] [MetricSpace Y] [CompleteSpace Y]
    {D : Set Z} (hD : Dense D) {g : D → Y} (hg : Isometry g) :
    ∃ f : Z → Y, Isometry f ∧ ∀ d : D, f d = g d := by
  classical
  have hseq : ∀ x : Z, ∃ u : ℕ → D, Tendsto (fun n ↦ (u n : Z)) atTop (nhds x) := by
    intro x
    have happrox : ∀ n : ℕ, ∃ d : D, dist (d : Z) x < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨y, hyD, hxy⟩ := Metric.mem_closure_iff.mp (hD x) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⟨y, hyD⟩, by simpa [dist_comm] using hxy⟩
    choose u hu using happrox
    refine ⟨u, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ lt_trans (hu n) ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn1]
    have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  choose u hu using hseq
  have hcauchy : ∀ x : Z, CauchySeq (fun n ↦ g (u x n)) := by
    intro x
    rw [cauchySeq_iff_le_tendsto_0]
    have hc := cauchySeq_iff_le_tendsto_0.mp (hu x).cauchySeq
    simpa [Subtype.dist_eq, hg.dist_eq] using hc
  have hlim : ∀ x : Z, ∃ y : Y, Tendsto (fun n ↦ g (u x n)) atTop (nhds y) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  choose f hf using hlim
  have hf_ext : ∀ d : D, f d = g d := by
    intro d
    have htend : Tendsto (fun n ↦ g (u d.1 n)) atTop (nhds (g d)) :=
      hg.continuous.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr (hu d.1))
    exact tendsto_nhds_unique (hf d.1) htend
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have h1 : Tendsto (fun n ↦ dist (g (u x n)) (g (u y n))) atTop (nhds (dist (f x) (f y))) :=
      (hf x).dist (hf y)
    have h2 : Tendsto (fun n ↦ dist (g (u x n)) (g (u y n))) atTop (nhds (dist x y)) := by
      have heq : (fun n ↦ dist (g (u x n)) (g (u y n))) =
          fun n ↦ dist (u x n : Z) (u y n : Z) := by
        ext n
        exact hg.dist_eq (u x n) (u y n)
      rw [heq]
      exact (hu x).dist (hu y)
    exact tendsto_nhds_unique h1 h2
  exact ⟨f, hf_iso, hf_ext⟩

/-- **Proposition `prop:universal` (`Unique.tex`, lines 1091–1103)**:
Every separable $R$-valued ultrametric space can be isometrically embedded into any $R$-petaloid
ultrametric space. -/
theorem exists_isometry_of_separableSpace (hR : IsRangeSet R) (hX : IsPetaloid R X)
    {Z : Type*} [MetricSpace Z] [IsUltrametricDist Z] (hZR : IsRValuedDist R Z)
    [TopologicalSpace.SeparableSpace Z] :
    ∃ f : Z → X, Isometry f := by
  classical
  have : CompleteSpace X := completeSpace_of_isPetaloid hR hX
  have hinj : IsFiniteRUltrametricInjective R X := isFiniteRUltrametricInjective_of_isPetaloid hR hX
  by_cases hZ : Nonempty Z
  · obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq Z
    let A : ℕ → Finset Z := fun n ↦ (Finset.range (n + 1)).image z
    have hA_mono : ∀ n, (A n : Set Z) ⊆ (A (n + 1) : Set Z) := by
      intro n
      dsimp [A]
      rw [Finset.coe_subset]
      exact Finset.image_subset_image (Finset.range_mono (Nat.le_succ _))
    have hA_le : ∀ m n, m ≤ n → (A m : Set Z) ⊆ (A n : Set Z) := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact Set.Subset.rfl
      | succ k _ ih => exact ih.trans (hA_mono k)
    let step : ∀ (n : ℕ) (prev : A n → X), Isometry prev →
        { next : A (n + 1) → X //
          Isometry next ∧ ∀ a : A n, next (Set.inclusion (hA_mono n) a) = prev a } := by
      intro n prev hprev
      have hex := hinj.extend (hZR.subtype _) (hZR.subtype _)
        (φ := Set.inclusion (hA_mono n)) (Isometry.of_dist_eq fun _ _ ↦ rfl) hprev
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let seq : ∀ n : ℕ, { φ : A n → X // Isometry φ } :=
      Nat.rec
        (let a₀ : A 0 :=
          ⟨z 0, Finset.mem_image_of_mem z (Finset.mem_range.mpr (Nat.zero_lt_succ 0))⟩
         ⟨fun _ ↦ (hinj.nonempty hR).some, Isometry.of_dist_eq fun x y ↦ by
          have hx : x = a₀ := by
            ext
            rcases Finset.mem_image.mp x.2 with ⟨k, hk, hkx⟩
            have hk0 : k = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hk)
            rw [← hkx, hk0]
          have hy : y = a₀ := by
            ext
            rcases Finset.mem_image.mp y.2 with ⟨k, hk, hky⟩
            have hk0 : k = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hk)
            rw [← hky, hk0]
          rw [hx, hy, dist_self, dist_self]⟩)
        (fun n prev ↦ ⟨(step n prev.1 prev.2).1, (step n prev.1 prev.2).2.1⟩)
    have hseq_compat : ∀ (m n : ℕ) (hmn : m ≤ n) (a : A m),
        (seq n).1 ⟨a.1, hA_le m n hmn a.2⟩ = (seq m).1 a := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => intro a; rfl
      | succ k hmk ih =>
        intro a
        have hstep := (step k (seq k).1 (seq k).2).2.2 ⟨a.1, hA_le m k hmk a.2⟩
        exact hstep.trans (ih a)
    let memA : ∀ n : ℕ, z n ∈ (A n : Set Z) := fun n ↦
      Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    let g : Set.range z → X := fun y ↦ (seq y.2.choose).1 ⟨z y.2.choose, memA y.2.choose⟩
    have hg : Isometry g := by
      refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
      let n₁ := y₁.2.choose
      let n₂ := y₂.2.choose
      let N := max n₁ n₂
      have hn₁_eq : (seq N).1 ⟨z n₁, hA_le n₁ N (le_max_left n₁ n₂) (memA n₁)⟩ = g y₁ :=
        hseq_compat n₁ N (le_max_left n₁ n₂) ⟨z n₁, memA n₁⟩
      have hn₂_eq : (seq N).1 ⟨z n₂, hA_le n₂ N (le_max_right n₁ n₂) (memA n₂)⟩ = g y₂ :=
        hseq_compat n₂ N (le_max_right n₁ n₂) ⟨z n₂, memA n₂⟩
      rw [← hn₁_eq, ← hn₂_eq, (seq N).2.dist_eq]
      change dist (z n₁) (z n₂) = dist y₁.1 y₂.1
      rw [y₁.2.choose_spec, y₂.2.choose_spec]
    obtain ⟨f, hf_iso, _⟩ := Isometry.extendOfDense hz hg
    exact ⟨f, hf_iso⟩
  · have hemp : IsEmpty Z := not_nonempty_iff.mp hZ
    exact ⟨fun x ↦ IsEmpty.elim hemp x, Isometry.of_dist_eq fun x ↦ IsEmpty.elim hemp x⟩

/-- **Lemma `lem:dense` (`Unique.tex`, lines 1116–1133)**:
For any `S ∈ TEN(R)`, the union `⋃_{T ∈ F(R/S)} Π(X, T)` is dense in `X`. -/
theorem Petal.dense_iUnion_finiteExtension (hR : IsRangeSet R) (P : Petal R X)
    (S : tenuousRangeSubsets R) :
    Dense (⋃ (T : Set ℝ) (hT : T ∈ finiteExtensionRangeSubsets R S.1),
      P.piece ⟨T, (mem_finiteExtensionRangeSubsets_iff.mp hT).1⟩) := by
  refine Metric.dense_iff.mpr fun x r hr ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) r hr)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
  have hlt : (1 / 2 : ℝ) ^ N < r := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at this
    exact this
  let trS : tenuousRangeSubsets R := ⟨P.trace x, P.trace_mem_tenuousRangeSubsets x⟩
  let tail : Set ℝ := P.trace x ∩ Set.Ici ((1 / 2 : ℝ) ^ N)
  have htail_fin : tail.Finite := (ten_isTenuous trS).finite_inter_Ici hpos
  let Tn_set : Set ℝ := S.1 ∪ tail
  have hTn_ten : Tn_set ∈ tenuousRangeSubsets R := by
    have hsub : Tn_set ⊆ R :=
      Set.union_subset (ten_mem_R S) (Set.inter_subset_left.trans (ten_mem_R trS))
    have h0 : (0 : ℝ) ∈ Tn_set := Or.inl (ten_isRange S).zero_mem
    rw [mem_tenuousRangeSubsets_iff]
    exact ⟨hsub, isRangeSet_iff.mpr ⟨hsub.trans (isRangeSet_iff.mp hR).1, h0⟩,
      isTenuous_union (ten_isTenuous S) (isRangeSet_iff.mp (ten_isRange S)).1
        (isTenuous_iff.mpr (Or.inl htail_fin))
        (Set.inter_subset_left.trans (isRangeSet_iff.mp (ten_isRange trS)).1)⟩
  have hTn_ext : Tn_set ∈ finiteExtensionRangeSubsets R S.1 := by
    rw [mem_finiteExtensionRangeSubsets_iff]
    refine ⟨hTn_ten, Set.subset_union_left, htail_fin.subset ?_⟩
    rintro y ⟨hy1, hy2⟩
    rcases hy1 with hyS | hytail
    · exact (hy2 hyS).elim
    · exact hytail
  let Tn : tenuousRangeSubsets R := ⟨Tn_set, hTn_ten⟩
  obtain ⟨p, hp, hdist_p⟩ := P.exists_dist_eq_infDist Tn x
  have hinf_lt : Metric.infDist x (P.piece Tn) < r := by
    rcases P.infDist_mem Tn trS x (P.mem_piece_trace x) with h0 | ⟨h_tr, h_nTn⟩
    · linarith [show Metric.infDist x (P.piece Tn) = 0 from h0]
    · have h_not_ge : ¬ ((1 / 2 : ℝ) ^ N ≤ Metric.infDist x (P.piece Tn)) :=
        fun hge ↦ h_nTn (Or.inr ⟨h_tr, hge⟩)
      linarith
  refine ⟨p, ?_, Set.mem_iUnion₂.mpr ⟨Tn_set, hTn_ext, hp⟩⟩
  rw [Metric.mem_ball', ← hdist_p]
  exact hinf_lt

end PetalProperties

end Papers.arxiv_2302_00306
