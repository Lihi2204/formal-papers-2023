module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov, "A topological perspective on singular canards
for critical sets with transverse intersections", arXiv:2304.10822 (v1),
https://arxiv.org/abs/2304.10822v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Topology.Grassmannian.GapMetric
public import PaperLib.Topology.Sets.Stratification
public import Papers.arxiv_2304_10822.CriticalVariety
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Whitney Stratifications and Relaxed Stratifications of Critical Varieties

This module formalizes smooth submanifold partitions and stratifications on $\mathbb{R}^2$,
Whitney regularity Conditions (A) and (B) via the Grassmannian `TauCeti.finiteGrassmannian`,
and tangent/secant convergence in `TauCeti.finiteGrassmannian` along smooth planar algebraic
curves.

## Main declarations

- **Tangent spaces, Grassmannian maps, and Whitney regularity**:
  - `tangentSubspace2`, `prodFinTwoEquiv`, `toGrassmannian2`, `tangentGrassmannian`,
    `IsSmoothManifoldPartition`, `IsSmoothStratification`, `SatisfiesWhitneyA`,
    `SatisfiesWhitneyB`, `IsWhitneyStratification`.
- **Vacuum and singleton Whitney criteria**:
  - `tangentSubspace2_of_dim_zero`, `satisfiesWhitneyA_of_empty`,
    `satisfiesWhitneyB_of_empty`, `satisfiesWhitney_singleton_left`.
- **Grassmannian tangent and secant convergence**:
  - `finrank_polyTangentLine`, `toGrassmannian2_polyTangentLine_eq_frameSpan`,
    `tendsto_tangentGrassmannian_subCurve`, `secant_tendsto_polyTangentLine`.

## Source correspondence

- `sections/stratification.tex` (Section 2, `arXiv:2304.10822v1`):
  - Stratification and Whitney stratification definitions:
    `IsSmoothStratification`, `SatisfiesWhitneyA`, `SatisfiesWhitneyB`,
    `IsWhitneyStratification`.

## Formalization Notes

- `sections/stratification.tex` (Section 2, line 53,
  `arXiv:2304.10822v1`): Item (2) of the stratification definition prints the frontier condition
  with `\dim(\mathcal{S}) = 0` in place of `\dim(\mathcal{S}') < \dim(\mathcal{S})`.
  `IsSmoothStratification` implements the standard lower-dimensional frontier condition, and
  `LocalTransverseChart.erratum_stratification_frontier_index_slip` in
  `LocalChartStratification.lean` provides a compiling counterexample refuting the literal printed
  condition on `C.whitneyStrata`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2304_10822

/-- A subset `Y ⊆ X` equipped with an index-ordered stratification `S : α → Set X` with integer
indices `idx : α → ℤ` bounded above by `M`: the strata partition `Y` into pairwise disjoint
subsets whose relative frontier `(closure (S a) ∩ Y) \ S a` is contained in the union of strata
of strictly smaller index. -/
@[expose] def IsSubsetIndexStratification {X : Type*} [TopologicalSpace X] {α : Type*}
    (Y : Set X) (S : α → Set X) (idx : α → ℤ) (M : ℤ) : Prop :=
  (⋃ a, S a) = Y ∧
    Pairwise (Disjoint on S) ∧
    (∀ a, idx a ≤ M) ∧
    ∀ a, (closure (S a) ∩ Y) \ S a ⊆ ⋃ (b : α) (_ : idx b < idx a), S b

/-- Characterization of `IsSubsetIndexStratification`. -/
theorem isSubsetIndexStratification_iff {X : Type*} [TopologicalSpace X] {α : Type*}
    {Y : Set X} {S : α → Set X} {idx : α → ℤ} {M : ℤ} :
    IsSubsetIndexStratification Y S idx M ↔
      (⋃ a, S a) = Y ∧
        Pairwise (Disjoint on S) ∧
        (∀ a, idx a ≤ M) ∧
        ∀ a, (closure (S a) ∩ Y) \ S a ⊆ ⋃ (b : α) (_ : idx b < idx a), S b :=
  Iff.rfl

/-! ### 1. Planar tangent subspaces, Grassmannian maps, and Whitney conditions -/

/-- The intrinsic submanifold tangent subspace of `Z ⊆ ℝ²` at `q`, transported to `ℝ × ℝ`. -/
@[expose] noncomputable def tangentSubspace2 (Z : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    Submodule ℝ (ℝ × ℝ) :=
  Submodule.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toLinearMap
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, ℝ × ℝ) Z q)

/-- Definitional formula for `tangentSubspace2`. -/
theorem tangentSubspace2_def (Z : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    tangentSubspace2 Z q =
      Submodule.map (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toLinearMap
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, ℝ × ℝ) Z q) :=
  rfl

/-- `tangentSubspace2` is unaffected by intersecting `Z` with an open neighborhood of `q`. -/
theorem tangentSubspace2_inter_isOpen {Z U : Set (ℝ × ℝ)} (hU : IsOpen U) {q : ℝ × ℝ}
    (hq : q ∈ U) : tangentSubspace2 (Z ∩ U) q = tangentSubspace2 Z q := by
  rw [tangentSubspace2_def, Manifold.submanifoldTangentSubspace_inter_isOpen hU hq,
    ← tangentSubspace2_def]

/-- `tangentSubspace2` of a `d`-dimensional smooth embedded submanifold has `finrank` equal
to `d`. -/
theorem finrank_tangentSubspace2 {d : ℕ} {Z : Set (ℝ × ℝ)}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ d Z) {q : ℝ × ℝ} (hq : q ∈ Z) :
    Module.finrank ℝ (tangentSubspace2 Z q) = d := by
  rw [tangentSubspace2_def, LinearEquiv.finrank_map_eq,
    hZ.finrank_submanifoldTangentSubspace (by simp) hq]

/-- Canonical continuous linear equivalence identifying `ℝ × ℝ` with `Fin 2 → ℝ`. -/
@[expose] noncomputable def prodFinTwoEquiv : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1)

@[simp]
theorem prodFinTwoEquiv_apply (p : ℝ × ℝ) : prodFinTwoEquiv p = ![p.1, p.2] := rfl

@[simp]
theorem prodFinTwoEquiv_symm_apply (v : Fin 2 → ℝ) :
    prodFinTwoEquiv.symm v = (v 0, v 1) := rfl

/-- Embed a `d`-dimensional subspace of `ℝ × ℝ` into `TauCeti.finiteGrassmannian ℝ d 2`. -/
@[expose] noncomputable def toGrassmannian2 (d : ℕ) (V : Submodule ℝ (ℝ × ℝ))
    (hV : Module.finrank ℝ V = d) : TauCeti.finiteGrassmannian ℝ d 2 :=
  ⟨V.map prodFinTwoEquiv.toLinearMap, by
    rw [LinearEquiv.finrank_map_eq]
    exact hV⟩

@[simp]
theorem coe_toGrassmannian2 (d : ℕ) (V : Submodule ℝ (ℝ × ℝ)) (hV : Module.finrank ℝ V = d) :
    (toGrassmannian2 d V hV : Submodule ℝ (Fin 2 → ℝ)) = V.map prodFinTwoEquiv.toLinearMap :=
  rfl

/-- The Grassmannian tangent space of a `d`-dimensional `C^∞` embedded submanifold `Z ⊆ ℝ²` at
`q ∈ Z`. -/
@[expose] noncomputable def tangentGrassmannian (d : ℕ) {Z : Set (ℝ × ℝ)}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ d Z) {q : ℝ × ℝ} (hq : q ∈ Z) :
    TauCeti.finiteGrassmannian ℝ d 2 :=
  toGrassmannian2 d (tangentSubspace2 Z q) (finrank_tangentSubspace2 hZ hq)

/-- A family `S : α → Set (ℝ × ℝ)` with dimension assignment `dim : α → ℕ` is a smooth manifold
partition of `Y ⊆ ℝ²` if it is locally finite, covers `Y`, is pairwise disjoint, has nonempty
strata, and each `S a` is a `(dim a)`-dimensional `C^∞` embedded submanifold of `ℝ²`. -/
@[expose] def IsSmoothManifoldPartition {α : Type*} (Y : Set (ℝ × ℝ)) (S : α → Set (ℝ × ℝ))
    (dim : α → ℕ) : Prop :=
  LocallyFinite S ∧ (∀ a, (S a).Nonempty) ∧ Pairwise (Disjoint on S) ∧ (⋃ a, S a) = Y ∧
    ∀ a, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ (dim a) (S a)

/-- Defining characterization of `IsSmoothManifoldPartition`. -/
theorem isSmoothManifoldPartition_def {α : Type*} (Y : Set (ℝ × ℝ)) (S : α → Set (ℝ × ℝ))
    (dim : α → ℕ) :
    IsSmoothManifoldPartition Y S dim ↔
      LocallyFinite S ∧ (∀ a, (S a).Nonempty) ∧ Pairwise (Disjoint on S) ∧ (⋃ a, S a) = Y ∧
        ∀ a, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ (dim a) (S a) :=
  Iff.rfl

/-- A family `S : α → Set (ℝ × ℝ)` with dimension map `dim : α → ℕ` is a smooth stratification
of `Y ⊆ ℝ²` if it is a locally finite stratification (`Topology.IsStratification Y S`), a subset
index-ordered stratification (`IsSubsetIndexStratification Y S (fun a ↦ (dim a : ℤ)) 1`), and
each stratum is a `(dim a)`-dimensional `C^∞` embedded submanifold of `ℝ²`. -/
@[expose] def IsSmoothStratification {α : Type*} (Y : Set (ℝ × ℝ)) (S : α → Set (ℝ × ℝ))
    (dim : α → ℕ) : Prop :=
  Topology.IsStratification Y S ∧
    IsSubsetIndexStratification Y S (fun a ↦ (dim a : ℤ)) 1 ∧
    ∀ a, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ (dim a) (S a)

/-- Defining characterization of `IsSmoothStratification`. -/
theorem isSmoothStratification_def {α : Type*} (Y : Set (ℝ × ℝ)) (S : α → Set (ℝ × ℝ))
    (dim : α → ℕ) :
    IsSmoothStratification Y S dim ↔
      Topology.IsStratification Y S ∧
        IsSubsetIndexStratification Y S (fun a ↦ (dim a : ℤ)) 1 ∧
        ∀ a, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ (dim a) (S a) :=
  Iff.rfl

/-- Every smooth stratification is in particular a smooth manifold partition. -/
theorem IsSmoothStratification.isSmoothManifoldPartition {α : Type*} {Y : Set (ℝ × ℝ)}
    {S : α → Set (ℝ × ℝ)} {dim : α → ℕ} (h : IsSmoothStratification Y S dim) :
    IsSmoothManifoldPartition Y S dim :=
  ⟨h.1.locallyFinite, h.1.nonempty_stratum, h.1.pairwiseDisjoint, h.1.iUnion_eq, h.2.2⟩

/-- **Whitney regularity Condition (A)** for a pair `(X, Y)` of `C^∞` embedded submanifolds in
`ℝ²`: whenever `x_k ∈ X` converges to `y ∈ Y` and `T_{x_k} X` converges to `τ` in the
Grassmannian `Gr_{dX}(ℝ²)`, the limiting plane `τ` contains `T_y Y`. -/
@[expose] def SatisfiesWhitneyA (X Y : Set (ℝ × ℝ)) {dX dY : ℕ}
    (hX : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dX X)
    (_hY : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dY Y) : Prop :=
  ∀ y ∈ Y ∩ closure X, ∀ (x : ℕ → ℝ × ℝ) (hx : ∀ k, x k ∈ X),
    Tendsto x atTop (𝓝 y) →
    ∀ τ : TauCeti.finiteGrassmannian ℝ dX 2,
      Tendsto (fun k ↦ tangentGrassmannian dX hX (hx k)) atTop (𝓝 τ) →
      tangentSubspace2 Y y ≤ τ.1.comap prodFinTwoEquiv.toLinearMap

/-- **Whitney regularity Condition (B)** for a pair `(X, Y)` of `C^∞` embedded submanifolds in
`ℝ²`: whenever `x_k ∈ X` and `y_k ∈ Y` both converge to `y ∈ Y ∩ closure X` with `x_k ≠ y_k`,
`T_{x_k} X → τ` in `Gr_{dX}(ℝ²)`, and the secant lines `ℝ · (x_k - y_k) → ℓ` in `Gr_1(ℝ²)`,
we have `ℓ ⊆ τ`. -/
@[expose] def SatisfiesWhitneyB (X Y : Set (ℝ × ℝ)) {dX dY : ℕ}
    (hX : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dX X)
    (_hY : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dY Y) : Prop :=
  ∀ y ∈ Y ∩ closure X, ∀ (x yk : ℕ → ℝ × ℝ) (hx : ∀ k, x k ∈ X), (∀ k, yk k ∈ Y) →
    (hne : ∀ k, x k ≠ yk k) →
    Tendsto x atTop (𝓝 y) → Tendsto yk atTop (𝓝 y) →
    ∀ (τ : TauCeti.finiteGrassmannian ℝ dX 2) (ℓ : TauCeti.finiteGrassmannian ℝ 1 2),
      Tendsto (fun k ↦ tangentGrassmannian dX hX (hx k)) atTop (𝓝 τ) →
      Tendsto (fun k ↦ TauCeti.finiteGrassmannian.frameSpan
        (TauCeti.finiteFullRankFrame.ofNeZero
          ⟨prodFinTwoEquiv (x k - yk k),
            fun h0 ↦ hne k (sub_eq_zero.mp (prodFinTwoEquiv.injective
              (h0.trans (map_zero _).symm)))⟩)) atTop (𝓝 ℓ) →
      ℓ.1 ≤ τ.1

/-- A **Whitney stratification** of `Y ⊆ ℝ²` is a smooth stratification satisfying Whitney
Conditions (A) and (B) for every pair of strata. -/
@[expose] def IsWhitneyStratification {α : Type*} (Y : Set (ℝ × ℝ)) (S : α → Set (ℝ × ℝ))
    (dim : α → ℕ) : Prop :=
  ∃ h : IsSmoothStratification Y S dim,
    ∀ a b, SatisfiesWhitneyA (S a) (S b) (h.2.2 a) (h.2.2 b) ∧
      SatisfiesWhitneyB (S a) (S b) (h.2.2 a) (h.2.2 b)

/-- A 0-dimensional `C^∞` submanifold has trivial tangent subspace `⊥`. -/
theorem tangentSubspace2_of_dim_zero {Z : Set (ℝ × ℝ)}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ 0 Z) {q : ℝ × ℝ} (hq : q ∈ Z) :
    tangentSubspace2 Z q = ⊥ :=
  Submodule.finrank_eq_zero.mp (finrank_tangentSubspace2 hZ hq)

/-- If `Y ∩ closure X = ∅`, Whitney Condition (A) holds vacuously for `(X, Y)`. -/
theorem satisfiesWhitneyA_of_empty {X Y : Set (ℝ × ℝ)} {dX dY : ℕ}
    (hX : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dX X)
    (hY : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dY Y)
    (hemp : Y ∩ closure X = ∅) :
    SatisfiesWhitneyA X Y hX hY := by
  intro y hy
  rw [hemp] at hy
  exact hy.elim

/-- If `Y ∩ closure X = ∅`, Whitney Condition (B) holds vacuously for `(X, Y)`. -/
theorem satisfiesWhitneyB_of_empty {X Y : Set (ℝ × ℝ)} {dX dY : ℕ}
    (hX : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dX X)
    (hY : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dY Y)
    (hemp : Y ∩ closure X = ∅) :
    SatisfiesWhitneyB X Y hX hY := by
  intro y hy
  rw [hemp] at hy
  exact hy.elim

/-- Every singleton `{p}` paired on the left with any `C^∞` submanifold `Y` satisfies Whitney
Conditions (A) and (B) whenever `p ∉ Y` or `Y = {p}`. -/
theorem satisfiesWhitney_singleton_left {Y : Set (ℝ × ℝ)} {dY : ℕ} (p : ℝ × ℝ)
    (hp : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ 0 ({p} : Set (ℝ × ℝ)))
    (hY : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ dY Y)
    (hdisj : p ∉ Y ∨ Y = {p}) :
    SatisfiesWhitneyA {p} Y hp hY ∧ SatisfiesWhitneyB {p} Y hp hY := by
  rcases hdisj with hnot | rfl
  · have hemp : Y ∩ closure ({p} : Set (ℝ × ℝ)) = ∅ := by
      rw [closure_singleton]
      ext q
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hqY, rfl⟩
      exact hnot hqY
    exact ⟨satisfiesWhitneyA_of_empty hp hY hemp, satisfiesWhitneyB_of_empty hp hY hemp⟩
  · refine ⟨?_, ?_⟩
    · intro y hy _ _ _ τ _
      rw [tangentSubspace2_of_dim_zero hp hy.1]
      exact bot_le
    · intro y _ x yk hx hyk hne
      have hx0 : x 0 = p := hx 0
      have hy0 : yk 0 = p := hyk 0
      exact (hne 0 (hx0.trans hy0.symm)).elim

/-! ### 2. Grassmannian convergence and secant/tangent limits along smooth curves -/

/-- At a smooth point `q` of `V(f)` (`polyGrad f q ≠ 0`), `polyTangentLine f q` has `finrank` 1. -/
theorem finrank_polyTangentLine {f : MvPolynomial (Fin 2) ℝ} {q : ℝ × ℝ}
    (hgrad : polyGrad f q ≠ 0) :
    Module.finrank ℝ (polyTangentLine f q) = 1 := by
  rw [polyTangentLine_def]
  exact finrank_span_singleton ((polyTangentVec_ne_zero_iff f q).mpr hgrad)

/-- Identification of `toGrassmannian2 1 (polyTangentLine f q)` with the 1-frame span of
`polyTangentVec f q`. -/
theorem toGrassmannian2_polyTangentLine_eq_frameSpan (f : MvPolynomial (Fin 2) ℝ)
    {q : ℝ × ℝ} (hgrad : polyGrad f q ≠ 0) :
    toGrassmannian2 1 (polyTangentLine f q) (finrank_polyTangentLine hgrad) =
      TauCeti.finiteGrassmannian.frameSpan
        (TauCeti.finiteFullRankFrame.ofNeZero
          ⟨prodFinTwoEquiv (polyTangentVec f q),
            fun h0 ↦ (polyTangentVec_ne_zero_iff f q).mpr hgrad
              (prodFinTwoEquiv.injective (h0.trans (map_zero _).symm))⟩) := by
  apply Subtype.ext
  rw [coe_toGrassmannian2, TauCeti.finiteGrassmannian.coe_frameSpan,
    polyTangentLine_def, Submodule.map_span, Set.image_singleton,
    TauCeti.finiteFullRankFrame.coe_ofNeZero]
  simp [Set.range_const]

private noncomputable def unitLineGrassmannian (v : ℝ × ℝ) (hv : v ≠ 0) :
    TauCeti.finiteGrassmannian ℝ 1 2 :=
  TauCeti.finiteGrassmannian.frameSpan
    (TauCeti.finiteFullRankFrame.ofNeZero
      ⟨prodFinTwoEquiv v, fun h0 ↦ hv (prodFinTwoEquiv.injective
        (h0.trans (map_zero _).symm))⟩)

private lemma toGrassmannian2_polyTangentLine_eq_unitLine (f : MvPolynomial (Fin 2) ℝ)
    {q : ℝ × ℝ} (hgrad : polyGrad f q ≠ 0) :
    toGrassmannian2 1 (polyTangentLine f q) (finrank_polyTangentLine hgrad) =
      unitLineGrassmannian (polyTangentVec f q) ((polyTangentVec_ne_zero_iff f q).mpr hgrad) :=
  toGrassmannian2_polyTangentLine_eq_frameSpan f hgrad

private lemma tendsto_frameSpan_of_tendsto {v : ℕ → ℝ × ℝ} {v₀ : ℝ × ℝ}
    (hv : ∀ k, v k ≠ 0) (hv₀ : v₀ ≠ 0) (ht : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k ↦ unitLineGrassmannian (v k) (hv k))
      atTop
      (𝓝 (unitLineGrassmannian v₀ hv₀)) := by
  have hcont_map : Continuous
      (fun u : {w : Fin 2 → ℝ // w ≠ 0} ↦
        (TauCeti.finiteGrassmannian.frameSpan
          (TauCeti.finiteFullRankFrame.ofNeZero u) : TauCeti.finiteGrassmannian ℝ 1 2)) :=
    TauCeti.finiteGrassmannian.continuous_frameSpan.comp
      TauCeti.finiteFullRankFrame.continuous_ofNeZero
  have hsub : Tendsto
      (fun k ↦ (⟨prodFinTwoEquiv (v k), fun h0 ↦ hv k (prodFinTwoEquiv.injective
        (h0.trans (map_zero _).symm))⟩ : {w : Fin 2 → ℝ // w ≠ 0}))
      atTop
      (𝓝 ⟨prodFinTwoEquiv v₀, fun h0 ↦ hv₀ (prodFinTwoEquiv.injective
        (h0.trans (map_zero _).symm))⟩) :=
    tendsto_subtype_rng.mpr (prodFinTwoEquiv.continuous.continuousAt.tendsto.comp ht)
  exact hcont_map.continuousAt.tendsto.comp hsub

private lemma continuous_polyTangentVec (f : MvPolynomial (Fin 2) ℝ) :
    Continuous (polyTangentVec f) := by
  have h0 : Continuous (fun p : ℝ × ℝ ↦ evalPlane p (MvPolynomial.pderiv 0 f)) :=
    continuous_evalPlane (MvPolynomial.pderiv 0 f)
  have h1 : Continuous (fun p : ℝ × ℝ ↦ evalPlane p (MvPolynomial.pderiv 1 f)) :=
    continuous_evalPlane (MvPolynomial.pderiv 1 f)
  exact h1.neg.prodMk h0

private lemma tangentGrassmannian_subCurve {f : MvPolynomial (Fin 2) ℝ} {U V : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hreg : ∀ q ∈ zeroLocus f ∩ U, polyGrad f q ≠ 0)
    (hsub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ 1 (zeroLocus f ∩ U ∩ V))
    {q : ℝ × ℝ} (hq : q ∈ zeroLocus f ∩ U ∩ V) :
    tangentGrassmannian 1 hsub hq =
      unitLineGrassmannian (polyTangentVec f q)
        ((polyTangentVec_ne_zero_iff f q).mpr (hreg q hq.1)) := by
  have htsub : tangentSubspace2 (zeroLocus f ∩ U ∩ V) q = polyTangentLine f q := by
    rw [tangentSubspace2_inter_isOpen hV hq.2]
    exact submanifoldTangentSubspace_zeroLocus_inter_open hU hreg hq.1
  apply Subtype.ext
  rw [tangentGrassmannian, coe_toGrassmannian2, htsub, unitLineGrassmannian,
    TauCeti.finiteGrassmannian.coe_frameSpan, polyTangentLine_def, Submodule.map_span,
    Set.image_singleton, TauCeti.finiteFullRankFrame.coe_ofNeZero]
  simp [Set.range_const]

/-- Continuity of the Grassmannian tangent map along a smooth open piece of `V(f)`. -/
theorem tendsto_tangentGrassmannian_subCurve {f : MvPolynomial (Fin 2) ℝ}
    {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hreg : ∀ q ∈ zeroLocus f ∩ U, polyGrad f q ≠ 0)
    (hsub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ 1 (zeroLocus f ∩ U ∩ V))
    {y : ℝ × ℝ} (hy_grad : polyGrad f y ≠ 0)
    {x : ℕ → ℝ × ℝ} (hx : ∀ k, x k ∈ zeroLocus f ∩ U ∩ V)
    (hx_lim : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun k ↦ tangentGrassmannian 1 hsub (hx k)) atTop
      (𝓝 (toGrassmannian2 1 (polyTangentLine f y) (finrank_polyTangentLine hy_grad))) := by
  rw [toGrassmannian2_polyTangentLine_eq_unitLine f hy_grad]
  have hlim := tendsto_frameSpan_of_tendsto
    (fun k ↦ (polyTangentVec_ne_zero_iff f (x k)).mpr (hreg (x k) (hx k).1))
    ((polyTangentVec_ne_zero_iff f y).mpr hy_grad)
    ((continuous_polyTangentVec f).continuousAt.tendsto.comp hx_lim)
  exact hlim.congr fun k ↦ (tangentGrassmannian_subCurve hU hV hreg hsub (hx k)).symm

private lemma exists_aligned_seq_of_dot_tendsto_zero {g : ℝ × ℝ} (hg : g ≠ 0)
    {u : ℕ → ℝ × ℝ} (hu_norm : ∀ k, ‖u k‖ = 1)
    (hd_tend : Tendsto (fun k ↦ g.1 * (u k).1 + g.2 * (u k).2) atTop (𝓝 0)) :
    ∃ v : ℕ → ℝ × ℝ,
      (∀ k, v k ≠ 0) ∧
      Tendsto v atTop (𝓝 ((-g.2, g.1) : ℝ × ℝ)) ∧
      (∀ᶠ k in atTop, ∃ r : ℝ, r ≠ 0 ∧ u k = r • v k) := by
  let τ : ℝ × ℝ := (-g.2, g.1)
  have hτ_ne : τ ≠ 0 := by
    intro h0
    apply hg
    ext
    · exact congrArg Prod.snd h0
    · exact neg_eq_zero.mp (congrArg Prod.fst h0)
  have hnorm_sq_pos : 0 < g.1 ^ 2 + g.2 ^ 2 := by
    by_contra hle
    push Not at hle
    have ha : g.1 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    have hb : g.2 = 0 := by nlinarith [sq_nonneg g.1, sq_nonneg g.2]
    exact hg (Prod.ext ha hb)
  have hnorm_sq_ne : g.1 ^ 2 + g.2 ^ 2 ≠ 0 := hnorm_sq_pos.ne'
  set S : ℝ := g.1 ^ 2 + g.2 ^ 2
  let c : ℕ → ℝ := fun k ↦ (-g.2 * (u k).1 + g.1 * (u k).2) / S
  let d : ℕ → ℝ := fun k ↦ g.1 * (u k).1 + g.2 * (u k).2
  have hu_decomp : ∀ k, u k = c k • τ + (d k / S) • g := fun k ↦ by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, τ, c, d]
      field_simp [hnorm_sq_ne]
      simp only [S]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, τ, c, d]
      field_simp [hnorm_sq_ne]
      simp only [S]
      ring
  have herr_tend : Tendsto (fun k ↦ (d k / S) • g) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k ↦ d k / S) atTop (𝓝 0) := by
      simpa [d] using hd_tend.div_const S
    simpa using hdiv.smul_const g
  have hc_τ_eq : ∀ k, c k • τ = u k - (d k / S) • g := fun k ↦
    eq_sub_of_add_eq (hu_decomp k).symm
  have herr_norm : Tendsto (fun k ↦ ‖(d k / S) • g‖) atTop (𝓝 0) := by
    simpa using herr_tend.norm
  have hc_τ_norm : Tendsto (fun k ↦ ‖c k • τ‖) atTop (𝓝 1) := by
    have hsub0 : Tendsto (fun k ↦ ‖c k • τ‖ - 1) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) herr_norm)
      rw [Real.norm_eq_abs, ← hu_norm k, hc_τ_eq k]
      calc
        |‖u k - (d k / S) • g‖ - ‖u k‖| ≤ ‖(u k - (d k / S) • g) - u k‖ :=
          abs_norm_sub_norm_le _ _
        _ = ‖(d k / S) • g‖ := by rw [sub_sub_cancel_left, norm_neg]
    simpa using hsub0.add_const 1
  have hτ_norm_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ_ne
  have hhalf_pos : 0 < 1 / (2 * ‖τ‖) := div_pos one_pos (mul_pos two_pos hτ_norm_pos)
  have habs_c : Tendsto (fun k ↦ |c k|) atTop (𝓝 (1 / ‖τ‖)) := by
    have hdiv := hc_τ_norm.div_const ‖τ‖
    refine hdiv.congr fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ hτ_norm_pos.ne']
  have hev_c : ∀ᶠ k in atTop, 1 / (2 * ‖τ‖) < |c k| :=
    (tendsto_order.mp habs_c).1 (1 / (2 * ‖τ‖))
      (div_lt_div_of_pos_left one_pos hτ_norm_pos (lt_two_mul_self hτ_norm_pos))
  let v : ℕ → ℝ × ℝ := fun k ↦ if c k = 0 then τ else (c k)⁻¹ • u k
  refine ⟨v, fun k ↦ ?_, ?_, ?_⟩
  · dsimp only [v]
    split_ifs with hc0
    · exact hτ_ne
    · refine smul_ne_zero (inv_ne_zero hc0) ?_
      intro hu0
      have h1 := hu_norm k
      rw [hu0, norm_zero] at h1
      norm_num at h1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (?_ : ∀ᶠ k in atTop, ‖v k - τ‖ ≤ (2 * ‖τ‖) * ‖(d k / S) • g‖)
      (by simpa using herr_norm.const_mul (2 * ‖τ‖))
    refine hev_c.mono fun k hk ↦ ?_
    have hc_pos : 0 < |c k| := lt_trans hhalf_pos hk
    have hc0 : c k ≠ 0 := abs_pos.mp hc_pos
    have hvk : v k = (c k)⁻¹ • u k := ite_eq_right_iff.mpr fun h ↦ absurd h hc0
    have hdiff : v k - τ = (c k)⁻¹ • ((d k / S) • g) := by
      rw [hvk, hu_decomp k, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul,
        add_sub_cancel_left]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
    have hinv_le : |c k|⁻¹ ≤ 2 * ‖τ‖ := by
      rw [inv_le_comm₀ hc_pos (mul_pos two_pos hτ_norm_pos)]
      have hinv_eq : (2 * ‖τ‖)⁻¹ = 1 / (2 * ‖τ‖) := (one_div _).symm
      rw [hinv_eq]
      exact hk.le
    exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  · refine hev_c.mono fun k hk ↦ ?_
    have hc0 : c k ≠ 0 := abs_pos.mp (lt_trans hhalf_pos hk)
    refine ⟨c k, hc0, ?_⟩
    have hvk : v k = (c k)⁻¹ • u k := ite_eq_right_iff.mpr fun h ↦ absurd h hc0
    rw [hvk, smul_smul, mul_inv_cancel₀ hc0, one_smul]

private lemma unitLineGrassmannian_smul {u v : ℝ × ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (huv : u = c • v) :
    unitLineGrassmannian v hv = unitLineGrassmannian u hu := by
  apply Subtype.ext
  rw [unitLineGrassmannian, unitLineGrassmannian,
    TauCeti.finiteGrassmannian.coe_frameSpan, TauCeti.finiteGrassmannian.coe_frameSpan,
    TauCeti.finiteFullRankFrame.coe_ofNeZero, TauCeti.finiteFullRankFrame.coe_ofNeZero]
  simp only [Set.range_const]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    refine ⟨c⁻¹, ?_⟩
    rw [huv, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    rw [huv, map_smul]

private lemma frameSpan_eq_unitLineGrassmannian {v : ℝ × ℝ} (hv : v ≠ 0)
    (hpf : prodFinTwoEquiv v ≠ 0) :
    (TauCeti.finiteGrassmannian.frameSpan
      (TauCeti.finiteFullRankFrame.ofNeZero ⟨prodFinTwoEquiv v, hpf⟩) :
        TauCeti.finiteGrassmannian ℝ 1 2) =
      unitLineGrassmannian v hv := by
  apply Subtype.ext
  simp [unitLineGrassmannian, TauCeti.finiteGrassmannian.coe_frameSpan]

private lemma secant_evalPlaneDeriv_div_tendsto_zero {f : MvPolynomial (Fin 2) ℝ}
    {y : ℝ × ℝ} {x yk : ℕ → ℝ × ℝ}
    (hx_zero : ∀ k, evalPlane (x k) f = 0) (hyk_zero : ∀ k, evalPlane (yk k) f = 0)
    (hne : ∀ k, x k ≠ yk k)
    (hx_lim : Tendsto x atTop (𝓝 y)) (hyk_lim : Tendsto yk atTop (𝓝 y)) :
    Tendsto (fun k ↦ (polyGrad f y).1 * (‖x k - yk k‖⁻¹ • (x k - yk k)).1 +
      (polyGrad f y).2 * (‖x k - yk k‖⁻¹ • (x k - yk k)).2) atTop (𝓝 0) := by
  have hstrict : HasStrictFDerivAt (fun q : ℝ × ℝ ↦ evalPlane q f) (evalPlaneDeriv f y) y := by
    have hs := (contDiff_evalPlane f 1).hasStrictFDerivAt (x := y) one_ne_zero
    rwa [(hasFDerivAt_evalPlane f y).fderiv] at hs
  have ho := (hstrict.isLittleO.comp_tendsto (hx_lim.prodMk_nhds hyk_lim)).norm_norm
  have hdiv := ho.tendsto_div_nhds_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hdiv.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  have hsub_ne : x k - yk k ≠ 0 := sub_ne_zero.mpr (hne k)
  have hnorm_pos : 0 < ‖x k - yk k‖ := norm_pos_iff.mpr hsub_ne
  have heq : (polyGrad f y).1 * (‖x k - yk k‖⁻¹ • (x k - yk k)).1 +
      (polyGrad f y).2 * (‖x k - yk k‖⁻¹ • (x k - yk k)).2 =
      ‖x k - yk k‖⁻¹ * evalPlaneDeriv f y (x k - yk k) := by
    simp only [evalPlaneDeriv_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [heq, hx_zero k, hyk_zero k, sub_self, zero_sub, norm_neg, norm_mul, norm_inv, norm_norm,
    div_eq_inv_mul, mul_comm]

/-- Convergence of secant lines `ℝ · (x_k - y_k)` on `V(f)` to the tangent line `T_y V(f)` in
`TauCeti.finiteGrassmannian ℝ 1 2` whenever `y` is a smooth point of `V(f)`. -/
theorem secant_tendsto_polyTangentLine {f : MvPolynomial (Fin 2) ℝ}
    {y : ℝ × ℝ} (hgrad : polyGrad f y ≠ 0)
    {x yk : ℕ → ℝ × ℝ} (hx_zero : ∀ k, evalPlane (x k) f = 0)
    (hyk_zero : ∀ k, evalPlane (yk k) f = 0)
    (hne : ∀ k, x k ≠ yk k)
    (hx_lim : Tendsto x atTop (𝓝 y)) (hyk_lim : Tendsto yk atTop (𝓝 y)) :
    Tendsto (fun k ↦ (TauCeti.finiteGrassmannian.frameSpan
      (TauCeti.finiteFullRankFrame.ofNeZero
        ⟨prodFinTwoEquiv (x k - yk k),
          fun h0 ↦ hne k (sub_eq_zero.mp (prodFinTwoEquiv.injective
            (h0.trans (map_zero _).symm)))⟩) : TauCeti.finiteGrassmannian ℝ 1 2))
      atTop
      (𝓝 (toGrassmannian2 1 (polyTangentLine f y) (finrank_polyTangentLine hgrad))) := by
  rw [toGrassmannian2_polyTangentLine_eq_unitLine f hgrad]
  let u : ℕ → ℝ × ℝ := fun k ↦ ‖x k - yk k‖⁻¹ • (x k - yk k)
  have hd_tend : Tendsto
      (fun k ↦ (polyGrad f y).1 * (u k).1 + (polyGrad f y).2 * (u k).2) atTop (𝓝 0) :=
    secant_evalPlaneDeriv_div_tendsto_zero hx_zero hyk_zero hne hx_lim hyk_lim
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by
    have hsub_ne : x k - yk k ≠ 0 := sub_ne_zero.mpr (hne k)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsub_ne)]
  obtain ⟨v, hv_ne, hv_lim, hv_align⟩ :=
    exists_aligned_seq_of_dot_tendsto_zero hgrad hu_norm hd_tend
  have hlim_frame :=
    tendsto_frameSpan_of_tendsto hv_ne ((polyTangentVec_ne_zero_iff f y).mpr hgrad) hv_lim
  refine hlim_frame.congr' ?_
  refine hv_align.mono fun k ⟨r, hr0, hur⟩ ↦ ?_
  dsimp only
  have hsub_ne : x k - yk k ≠ 0 := sub_ne_zero.mpr (hne k)
  have hnorm_ne : ‖x k - yk k‖ ≠ 0 := norm_ne_zero_iff.mpr hsub_ne
  rw [frameSpan_eq_unitLineGrassmannian hsub_ne _]
  refine unitLineGrassmannian_smul hsub_ne (hv_ne k) (mul_ne_zero hnorm_ne hr0) ?_
  have hu_eq : x k - yk k = ‖x k - yk k‖ • u k := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
  conv_lhs => rw [hu_eq, hur, smul_smul]

end Papers.arxiv_2304_10822
