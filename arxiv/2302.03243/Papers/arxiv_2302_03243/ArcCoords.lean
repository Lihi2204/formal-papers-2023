module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "The Extension of the
   Desargues Theorem, the Converse, Symmetry and Enumeration", arXiv:2302.03243v1,
   https://arxiv.org/abs/2302.03243v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03243.SimplexBasics
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Projective Hyperplanes, Arcs, and Coordinate Systems

Formalization of Section 4 of Aiden A. Bruen,
*"The Extension of the Desargues Theorem, the Converse, Symmetry and Enumeration"*
(`arXiv:2302.03243v1`), on canonical projective spaces `ℙ F V` under standard Lean axioms.

## Main declarations

* `IsHyperplane`: codimension-`1` subspaces (`Module.finrank F H.submodule = n`) inside an
  `n`-dimensional projective space (`Module.finrank F V = n + 1`).
* `IsArc`, `isArc_iff_forall_card_eq_simplex`: projective arcs of size at least `n + 1` in `Σ_n`,
  together with equivalence to every `(n + 1)`-subset forming an `n`-simplex (`IsSimplex`).
* `IsCoordSystem`, `isCoordSystem_iff_isProjectiveFrame`: coordinate systems of `n + 2` points in
  `Σ_n` and equivalence to `Projectivization.IsProjectiveFrame`.
* `exists_coordSystem_disjoint_hyperplane`: existence of a coordinate system in `Σ_n` (`1 ≤ n`)
  avoiding any given hyperplane `H` whenever `(2 : ℕ∞) < ENat.card F`.
* `exists_coordSystem_disjoint_hyperplane_fin_three_rat`: concrete `ℚ` witness in `Σ_2`.

## Source correspondence

Citing `BruenDesarguesExtension.tex` (`arXiv:2302.03243v1`):

* Section 4: `IsHyperplane`, `IsArc`,
  `isArc_iff_forall_card_eq_simplex`, `IsCoordSystem`, `isCoordSystem_iff_isProjectiveFrame`.
* Section 4, Theorem 4.1: `exists_coordSystem_disjoint_hyperplane` (`1 ≤ n`, `|F| > 2`).

## Formalization Notes

None in Theorem 4.1 (`1 ≤ n` rules out the degenerate single-point space `Σ_0`, which cannot hold
`2` distinct points); Remark 4.2 is analyzed in `Papers/arxiv_2302_03243/ArcSections.lean`,
`Papers/arxiv_2302_03243/ExtendedDesargues.lean`, and `README.md#formalization-notes`.
-/

public section

open scoped LinearAlgebra.Projectivization
open Projectivization hiding Subspace

namespace Papers.arxiv_2302_03243

namespace ArcSectionInternal

/-- An independent family of projective points is injective. -/
theorem independent_injective {F V ι : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {f : ι → ℙ F V} (hf : Independent f) : Function.Injective f :=
  fun _ _ h ↦ (independent_iff.mp hf).injective (congrArg Projectivization.rep h)

/-- The `finrank` of the span of an independent finite family equals the index cardinality. -/
theorem independent_finrank_span {F V ι : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Fintype ι] {f : ι → ℙ F V} (hf : Independent f) :
    Module.finrank F (Projectivization.Subspace.span (Set.range f)).submodule = Fintype.card ι := by
  rw [Projectivization.Subspace.submodule_span_eq_span_rep, ← Set.range_comp]
  exact finrank_span_eq_card (independent_iff.mp hf)

/-- The `finrank` of the span of an independent finite subset equals `S.card`. -/
theorem independent_subset_finrank_span {F V ι : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {f : ι → ℙ F V} {S : Finset ι} (hS : Independent fun i : S ↦ f i.1) :
    Module.finrank F (Projectivization.Subspace.span (f '' (S : Set ι))).submodule = S.card := by
  have hr : (f '' (S : Set ι)) = Set.range (fun i : S ↦ f i.1) := by ext x; simp
  rw [hr, independent_finrank_span hS, Fintype.card_coe]

/-- A finite family whose span has `finrank` equal to `Fintype.card ι` is independent. -/
theorem independent_of_span_finrank_eq {F V ι : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Fintype ι] {f : ι → ℙ F V}
    (hcard : Module.finrank F (Projectivization.Subspace.span (Set.range f)).submodule =
      Fintype.card ι) : Independent f := by
  rw [independent_iff]
  set M := Projectivization.Subspace.span (Set.range f)
  let w : ι → M.submodule := fun i ↦ ⟨(f i).rep,
    (Projectivization.Subspace.mem_submodule_iff M (rep_ne_zero (f i))).mpr
      (by rw [mk_rep]; exact Projectivization.Subspace.subset_span _ ⟨i, rfl⟩)⟩
  have hw_span : Submodule.span F (Set.range w) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : (x : V) ∈ Submodule.span F (Set.range (Projectivization.rep ∘ f)) := by
      simpa only [← Projectivization.Subspace.submodule_span_eq_span_rep, Set.range_comp] using x.2
    have hmap : Submodule.span F (Set.range (Projectivization.rep ∘ f)) =
        (Submodule.span F (Set.range w)).map M.submodule.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hmap] at hx; obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    exact Subtype.ext hyx ▸ hy
  exact (linearIndependent_iff_card_eq_finrank_span.mpr (by
    change Fintype.card ι = Module.finrank F (Submodule.span F (Set.range w))
    rw [hw_span, finrank_top, hcard])).map' M.submodule.subtype (Submodule.ker_subtype M.submodule)

/-- Adjoining a point outside `M` increases `finrank` by `1`. -/
theorem span_point_sup_finrank {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {p : ℙ F V} {M : Projectivization.Subspace F V} [Module.Finite F M.submodule] (hp : p ∉ M) :
    Module.finrank F (Projectivization.Subspace.span {p} ⊔ M).submodule =
      Module.finrank F M.submodule + 1 := by
  have : Module.Finite F (Projectivization.Subspace.span {p}).submodule := by
    rw [Projectivization.Subspace.submodule_span_singleton]; infer_instance
  have hinf : Projectivization.Subspace.span {p} ⊓ M = ⊥ := by
    rw [eq_bot_iff]; intro q ⟨hq1, hq2⟩
    exact False.elim (hp (mem_joinLine_self_iff.mp (by simpa [joinLine_self] using hq1) ▸ hq2))
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq
    (Projectivization.Subspace.span {p}) M
  have hinf0 : Module.finrank F (Projectivization.Subspace.span {p} ⊓ M).submodule = 0 := by
    rw [hinf, Projectivization.Subspace.submodule.map_bot, finrank_bot]
  have hp1 : Module.finrank F (Projectivization.Subspace.span {p}).submodule = 1 := by
    rw [Projectivization.Subspace.submodule_span_singleton, finrank_submodule]
  omega

/-- Spans of subsets of an independent family intersect in the span of the intersection. -/
theorem independent_span_image_inf {F V κ : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [DecidableEq κ] {f : κ → ℙ F V} (hf : Independent f) (S₁ S₂ : Finset κ) :
    Projectivization.Subspace.span (f '' (S₁ : Set κ)) ⊓
        Projectivization.Subspace.span (f '' (S₂ : Set κ)) =
      Projectivization.Subspace.span (f '' ((S₁ ∩ S₂ : Finset κ) : Set κ)) := by
  apply le_antisymm
  · intro x ⟨hx₁, hx₂⟩; induction x using Projectivization.ind with | h v hv =>
    have hsub : ∀ S : Finset κ, Projectivization.mk F v hv ∈
        Projectivization.Subspace.span (f '' (S : Set κ)) →
        ∃ d : κ → F, (∀ i ∉ S, d i = 0) ∧ ∑ i ∈ S, d i • (f i).rep = v := by
      intro S hxS
      have hvS : v ∈ Submodule.span F (Set.range fun i : S ↦ (f i.1).rep) := by
        have himg : Set.range (fun i : S ↦ (f i.1).rep) =
            Projectivization.rep '' (f '' (S : Set κ)) := by ext y; simp
        rw [himg, ← Projectivization.Subspace.submodule_span_eq_span_rep]
        exact (Projectivization.Subspace.mem_submodule_iff _ hv).mpr hxS
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hvS
      refine ⟨fun i ↦ if hi : i ∈ S then c ⟨i, hi⟩ else 0, fun i hi ↦ by simp [hi], ?_⟩
      rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • (f i.1).rep) (fun _ ↦ zero_smul _ _),
        ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    obtain ⟨d₁, hd₁, hv₁⟩ := hsub S₁ hx₁; obtain ⟨d₂, hd₂, hv₂⟩ := hsub S₂ hx₂
    have hv₁' : ∑ i ∈ S₁ ∪ S₂, d₁ i • (f i).rep = v := (Finset.sum_subset
      (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))
      fun i _ hi ↦ by rw [hd₁ i hi, zero_smul]).symm.trans hv₁
    have hv₂' : ∑ i ∈ S₁ ∪ S₂, d₂ i • (f i).rep = v := (Finset.sum_subset
      (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))
      fun i _ hi ↦ by rw [hd₂ i hi, zero_smul]).symm.trans hv₂
    have hdiff : ∑ i ∈ S₁ ∪ S₂, (d₁ i - d₂ i) • (f i).rep = 0 := by
      simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hv₁', hv₂', sub_self]
    have hz := linearIndependent_iff'.mp (independent_iff.mp hf) (S₁ ∪ S₂)
      (fun i ↦ d₁ i - d₂ i) hdiff
    have hvI : v = ∑ i ∈ S₁ ∩ S₂, d₁ i • (f i).rep := by
      rw [← hv₁']; symm; refine Finset.sum_subset Finset.inter_subset_union fun i hiU hiI ↦ ?_
      by_cases hi₁ : i ∈ S₁
      · rw [sub_eq_zero.mp (hz i hiU), hd₂ i fun h ↦ hiI (Finset.mem_inter.mpr ⟨hi₁, h⟩), zero_smul]
      · rw [hd₁ i hi₁, zero_smul]
    rw [← Projectivization.Subspace.mem_submodule_iff _ hv,
      Projectivization.Subspace.submodule_span_eq_span_rep, hvI]
    exact sum_mem fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨f i, ⟨i, hi, rfl⟩, rfl⟩)
  · intro _ hx
    exact ⟨Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)) hx,
      Projectivization.Subspace.span_le_span
        (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)) hx⟩

/-- Spans of subsets inside an independent subset `U` intersect in the span of the intersection. -/
theorem span_image_inf_of_subset {F V κ : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [DecidableEq κ] {f : κ → ℙ F V} {U : Finset κ} (hU : Independent fun x : U ↦ f x.1)
    {S₁ S₂ : Finset κ} (h₁ : S₁ ⊆ U) (h₂ : S₂ ⊆ U) :
    Projectivization.Subspace.span (f '' (S₁ : Set κ)) ⊓
        Projectivization.Subspace.span (f '' (S₂ : Set κ)) =
      Projectivization.Subspace.span (f '' ((S₁ ∩ S₂ : Finset κ) : Set κ)) := by
  have himg : ∀ W : Finset κ, W ⊆ U → (f '' (W : Set κ)) =
      (fun x : U ↦ f x.1) '' ((W.subtype (· ∈ U) : Finset U) : Set U) := by
    intro W hW; ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hW hz⟩, Finset.mem_subtype.mpr hz, rfl⟩
    · rintro ⟨⟨z, _⟩, hzW, rfl⟩; exact ⟨z, Finset.mem_subtype.mp hzW, rfl⟩
  rw [himg S₁ h₁, himg S₂ h₂, independent_span_image_inf hU,
    show (S₁.subtype (· ∈ U)) ∩ (S₂.subtype (· ∈ U)) = (S₁ ∩ S₂).subtype (· ∈ U) from
      by ext x; simp]
  congr 1; exact (himg (S₁ ∩ S₂) (Finset.inter_subset_left.trans h₁)).symm

/-- If `c ∈ joinLine a b` with `a ≠ c` and `a ≠ b`, then `joinLine a c = joinLine a b`. -/
theorem joinLine_eq_of_mem_ne {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {a b c : ℙ F V} (hc : c ∈ joinLine a b) (hac : a ≠ c) (hab : a ≠ b) :
    joinLine a c = joinLine a b :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone
        (joinLine_le_iff.mpr ⟨mem_joinLine_left a b, hc⟩))
      ((finrank_submodule_joinLine_eq_two_iff.mpr hac).trans
        (finrank_submodule_joinLine_eq_two_iff.mpr hab).symm))

end ArcSectionInternal

open ArcSectionInternal

section Helpers

private lemma subspace_eq_of_le_of_finrank_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {L M : Projectivization.Subspace F V} [Module.Finite F M.submodule]
    (hLM : L ≤ M) (hdim : Module.finrank F L.submodule = Module.finrank F M.submodule) : L = M :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hLM) hdim)

private lemma frameVecOfDeletedBasis_apply_self {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) (i₀ : ι)
    (b : Module.Basis {j : ι // j ≠ i₀} K V) :
    frameVecOfDeletedBasis i₀ b i₀ = -∑ j : {j : ι // j ≠ i₀}, b j := by
  have hsum : ∑ i : ι, (1 : K) • frameVecOfDeletedBasis i₀ b i = 0 :=
    ((isFrameLift_frameVecOfDeletedBasis hcard i₀ b).sum_smul_eq_zero_iff (fun _ ↦ 1)).mpr
      ⟨1, fun _ ↦ rfl⟩
  simp_rw [one_smul] at hsum
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun k ↦ frameVecOfDeletedBasis i₀ b k) i₀] at hsum
  have h1 : (∑ j : {j : ι // j ≠ i₀}, frameVecOfDeletedBasis i₀ b j.1) =
      ∑ j : {j : ι // j ≠ i₀}, b j :=
    Finset.sum_congr rfl fun j _ ↦ frameVecOfDeletedBasis_apply_of_ne b j.2
  exact eq_neg_of_add_eq_zero_left (h1 ▸ hsum)

end Helpers

/-! ### Hyperplanes, Arcs, and Coordinate Systems -/

section ArcsAndCoordSystems

/-- A projective subspace `H` is a hyperplane in $\Sigma_n$ (`Module.finrank F V = n + 1`) when
`Module.finrank F H.submodule = n`. -/
def IsHyperplane {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (n : ℕ) (H : Projectivization.Subspace F V) : Prop :=
  Module.finrank F V = n + 1 ∧ Module.finrank F H.submodule = n

/-- Definitional unfolding of `IsHyperplane`. -/
theorem isHyperplane_def {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (n : ℕ) (H : Projectivization.Subspace F V) :
    IsHyperplane n H = (Module.finrank F V = n + 1 ∧ Module.finrank F H.submodule = n) := by rfl

@[simp, grind =] theorem isHyperplane_iff {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} {H : Projectivization.Subspace F V} :
    IsHyperplane n H ↔ Module.finrank F V = n + 1 ∧ Module.finrank F H.submodule = n := by rfl

/-- Ambient vector `finrank` extracted from `IsHyperplane`. -/
theorem IsHyperplane.finrank_ambient {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane n H) :
    Module.finrank F V = n + 1 := by exact hH.1

/-- Hyperplane submodule `finrank` extracted from `IsHyperplane`. -/
theorem IsHyperplane.finrank_submodule {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane n H) :
    Module.finrank F H.submodule = n := by exact hH.2

/-- If `ℙ F V` contains an `n`-dimensional hyperplane, `V` is finite-dimensional over `F`. -/
theorem IsHyperplane.finiteDimensional {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane n H) : FiniteDimensional F V :=
  Module.finite_of_finrank_eq_succ hH.finrank_ambient

/-- In `Σ_n` (`Module.finrank F V = n + 1`), `IsHyperplane n H` is equivalent to codimension `1`. -/
theorem isHyperplane_iff_finrank_quotient_eq_one {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hV : Module.finrank F V = n + 1) (H : Projectivization.Subspace F V) :
    IsHyperplane n H ↔ Module.finrank F (V ⧸ H.submodule) = 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have hq := Submodule.finrank_quotient_add_finrank H.submodule; rw [hV] at hq
  exact ⟨fun ⟨_, hH⟩ ↦ by omega, fun h1 ↦ ⟨hV, by omega⟩⟩

/-- Every hyperplane `H` in `Σ_n` has quotient `finrank` equal to `1`. -/
theorem IsHyperplane.finrank_quotient_eq_one {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} {H : Projectivization.Subspace F V} (hH : IsHyperplane n H) :
    Module.finrank F (V ⧸ H.submodule) = 1 :=
  (isHyperplane_iff_finrank_quotient_eq_one hH.finrank_ambient H).mp hH

/-- Transport of `IsHyperplane` along a linear equivalence `e : V ≃ₗ[F] W`. -/
theorem IsHyperplane.mapEquiv {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {n : ℕ} {H : Projectivization.Subspace F V}
    (hH : IsHyperplane n H) (e : V ≃ₗ[F] W) :
    IsHyperplane n (Projectivization.Subspace.map e.toLinearMap e.injective H) := by
  refine ⟨e.finrank_eq.symm.trans hH.1, ?_⟩
  rw [Projectivization.Subspace.submodule_map]
  exact (e.submoduleMap H.submodule).finrank_eq.symm.trans hH.2

/-- A family `Γ : ι → ℙ F V` is an **arc** in $\Sigma_n$ (`Module.finrank F V = n + 1`) if
`n + 1 ≤ Fintype.card ι`, `Γ` is injective, and every `(≤ n + 1)`-subset is independent. -/
def IsArc {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    (n : ℕ) (Γ : ι → ℙ F V) : Prop :=
  Module.finrank F V = n + 1 ∧ n + 1 ≤ Fintype.card ι ∧ Function.Injective Γ ∧
    InGeneralPosition (n + 1) Γ

/-- Definitional unfolding of `IsArc`. -/
theorem isArc_def {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    (n : ℕ) (Γ : ι → ℙ F V) :
    IsArc n Γ = (Module.finrank F V = n + 1 ∧ n + 1 ≤ Fintype.card ι ∧ Function.Injective Γ ∧
      InGeneralPosition (n + 1) Γ) := by rfl

@[grind =] theorem isArc_iff {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    {n : ℕ} {Γ : ι → ℙ F V} :
    IsArc n Γ ↔ Module.finrank F V = n + 1 ∧ n + 1 ≤ Fintype.card ι ∧ Function.Injective Γ ∧
      InGeneralPosition (n + 1) Γ := by rfl

/-- Ambient vector `finrank` extracted from `IsArc`. -/
theorem IsArc.finrank_ambient {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) : Module.finrank F V = n + 1 := by
  exact hΓ.1

/-- Lower cardinality bound extracted from `IsArc`. -/
theorem IsArc.card_ge {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) : n + 1 ≤ Fintype.card ι := by
  exact hΓ.2.1

/-- Injectivity of an arc `Γ`. -/
theorem IsArc.injective {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) : Function.Injective Γ := by
  exact hΓ.2.2.1

/-- General-position property extracted from `IsArc`. -/
theorem IsArc.inGeneralPosition {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) : InGeneralPosition (n + 1) Γ := by
  exact hΓ.2.2.2

/-- If `ℙ F V` admits an `n`-arc, `V` is finite-dimensional over `F`. -/
theorem IsArc.finiteDimensional {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) : FiniteDimensional F V :=
  Module.finite_of_finrank_eq_succ hΓ.finrank_ambient

/-- Any subset `S` of size at most `n + 1` of an `n`-arc is projectively independent. -/
theorem IsArc.independent_subset {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) {S : Finset ι}
    (hS : S.card ≤ n + 1) : Independent (fun i : S ↦ Γ i.1) := by exact hΓ.2.2.2 S hS

/-- Any subset `S` of size at most `n + 1` of an `n`-arc spans a subspace of `finrank = S.card`. -/
theorem IsArc.finrank_span_image {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) {S : Finset ι} (hS : S.card ≤ n + 1) :
    Module.finrank F (Projectivization.Subspace.span (Γ '' (S : Set ι))).submodule = S.card :=
  independent_subset_finrank_span (hΓ.independent_subset hS)

/-- Any `(n + 1)`-subset of an `n`-arc spans the ambient projective space `⊤`. -/
theorem IsArc.span_eq_top_of_card_eq {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) {S : Finset ι} (hS : S.card = n + 1) :
    Projectivization.Subspace.span (Γ '' (S : Set ι)) = ⊤ := by
  have : FiniteDimensional F V := hΓ.finiteDimensional
  exact subspace_eq_of_le_of_finrank_eq le_top (by
    rw [Projectivization.Subspace.submodule.map_top, finrank_top, hΓ.finrank_span_image hS.le,
      hS, hΓ.finrank_ambient])

/-- Equivalence between `IsArc n Γ` and the simplex characterization: `Γ` is an injective family of
at least `n + 1` points in `Σ_n` every `(n + 1)`-subset of which forms an `n`-simplex. -/
theorem isArc_iff_forall_card_eq_simplex {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} :
    IsArc n Γ ↔ Module.finrank F V = n + 1 ∧ n + 1 ≤ Fintype.card ι ∧ Function.Injective Γ ∧
      ∀ (S : Finset ι) (e : Fin (n + 1) ≃ S), IsSimplex (fun k ↦ Γ (e k).1) := by
  classical
  rw [isArc_iff]
  refine and_congr_right fun hV ↦ and_congr_right fun hcard ↦ and_congr_right fun hinj ↦ ?_
  constructor
  · intro hgp S e
    have hScard : S.card = n + 1 := by
      have := Fintype.card_congr e; simp only [Fintype.card_fin, Fintype.card_coe] at this
      exact this.symm
    have hsp : Set.range (fun k : Fin (n + 1) ↦ Γ (e k).1) = Γ '' (S : Set ι) := by
      ext p; constructor
      · rintro ⟨k, rfl⟩; exact ⟨(e k).1, (e k).2, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    refine isSimplex_iff.mpr ⟨(hgp S hScard.le).comp_injective e.injective, ?_⟩
    rw [hsp]
    exact (IsArc.span_eq_top_of_card_eq (isArc_iff.mpr ⟨hV, hcard, hinj, hgp⟩) hScard)
  · intro hsim T hT
    obtain ⟨S, hTS, hScard⟩ := Finset.exists_superset_card_eq hT hcard
    let e : Fin (n + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    have hindS : Independent (fun x : S ↦ Γ x.1) := by
      have hs := (hsim S e).independent.comp_injective e.symm.injective
      convert hs using 1; ext x; simp
    exact hindS.comp_injective (h := fun x : T ↦ ⟨x.1, hTS x.2⟩)
      (fun a b h ↦ Subtype.ext (congrArg (fun x : S ↦ x.1) h))

/-- Transport of `IsArc` along a linear equivalence `e : V ≃ₗ[F] W`. -/
theorem IsArc.mapEquiv {F V W ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ)
    (e : V ≃ₗ[F] W) : IsArc n (Projectivization.mapEquiv e ∘ Γ) := by
  exact ⟨e.finrank_eq.symm.trans hΓ.1, hΓ.2.1,
    (Projectivization.mapEquiv e).injective.comp hΓ.2.2.1,
    (inGeneralPosition_mapEquiv_comp_iff e).mpr hΓ.2.2.2⟩

/-- Reindexing an arc along an equivalence `κ ≃ ι` preserves `IsArc`. -/
theorem IsArc.comp_equiv {F V ι κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] [Fintype κ] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsArc n Γ) (e : κ ≃ ι) :
    IsArc n (Γ ∘ e) := by
  exact ⟨hΓ.1, Fintype.card_congr e ▸ hΓ.2.1, hΓ.2.2.1.comp e.injective,
    (inGeneralPosition_comp_equiv_iff e).mpr hΓ.2.2.2⟩

/-- A **coordinate system** in $\Sigma_n$ is an arc of size `n + 2`. -/
def IsCoordSystem {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    (n : ℕ) (Γ : ι → ℙ F V) : Prop := Fintype.card ι = n + 2 ∧ IsArc n Γ

/-- Definitional unfolding of `IsCoordSystem`. -/
theorem isCoordSystem_def {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    (n : ℕ) (Γ : ι → ℙ F V) : IsCoordSystem n Γ = (Fintype.card ι = n + 2 ∧ IsArc n Γ) := by rfl

@[grind =] theorem isCoordSystem_iff {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} :
    IsCoordSystem n Γ ↔ Fintype.card ι = n + 2 ∧ IsArc n Γ := by rfl

/-- Every coordinate system in `Σ_n` is an arc in `Σ_n`. -/
theorem IsCoordSystem.isArc {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsCoordSystem n Γ) : IsArc n Γ := by exact hΓ.2

/-- Every coordinate system in `Σ_n` has cardinality `n + 2`. -/
theorem IsCoordSystem.card_eq {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsCoordSystem n Γ) : Fintype.card ι = n + 2 := by
  exact hΓ.1

/-- For `1 ≤ n` in a space of `finrank = n + 1`, `Γ : Fin (n + 2) → ℙ F V` is a coordinate system
if and only if it is in general position (`InGeneralPosition (n + 1) Γ`). -/
theorem isCoordSystem_fin_iff_inGeneralPosition {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 1 ≤ n) (hV : Module.finrank F V = n + 1)
    (Γ : Fin (n + 2) → ℙ F V) :
    IsCoordSystem n Γ ↔ InGeneralPosition (n + 1) Γ := by
  rw [isCoordSystem_iff, isArc_iff]
  refine ⟨fun h ↦ h.2.2.2.2, fun hgp ↦ ⟨by simp, hV, by simp, ?_, hgp⟩⟩
  exact inGeneralPosition_two_iff_injective.mp (hgp.mono (by omega))

/-- For `1 ≤ n` and `Fintype.card ι = n + 2`, `IsCoordSystem n Γ ↔ IsProjectiveFrame Γ`. -/
theorem isCoordSystem_iff_isProjectiveFrame {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype ι] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 2)
    (Γ : ι → ℙ F V) : IsCoordSystem n Γ ↔ IsProjectiveFrame Γ := by
  classical
  constructor
  · rintro ⟨_, hV, _, _, hgp⟩; have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    let s₀ : Finset ι := Finset.univ.erase i₀
    have hs₀card : s₀.card = n + 1 := by simp [s₀, hcard]
    let heqv : {j : ι // j ≠ i₀} ≃ s₀ :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
       fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hli₀ : LinearIndependent F (fun j : {j : ι // j ≠ i₀} ↦ (Γ j.1).rep) := by
      convert (independent_iff.mp (hgp s₀ hs₀card.le)).comp heqv heqv.injective; rfl
    have hcard_del : Fintype.card {j : ι // j ≠ i₀} = Module.finrank F V := by
      have h1 : Fintype.card {x : ι // x = i₀} = 1 := by simp
      have hc := Fintype.card_subtype_compl (fun x : ι ↦ x = i₀); rw [h1] at hc
      change Fintype.card {j : ι // j ≠ i₀} = _ at hc; omega
    have htop_del : ⊤ ≤ Submodule.span F (Set.range fun j : {j : ι // j ≠ i₀} ↦ (Γ j.1).rep) := by
      rw [← eq_top_iff]; exact Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli₀, hcard_del])
    let b := Module.Basis.mk hli₀ htop_del; let c := b.repr (Γ i₀).rep
    have hc_ne : ∀ j : {j : ι // j ≠ i₀}, c j ≠ 0 := fun j hcj ↦ by
      let s₁ : Finset ι := insert i₀ (s₀.erase j.1)
      have hs₁card : s₁.card = n + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [s₀]),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩), hs₀card]; omega
      have hrep_in : (Γ i₀).rep ∈ Submodule.span F
          ((fun x : s₁ ↦ (Γ x.1).rep) '' {x : s₁ | x.1 ≠ i₀}) := by
        have hsum : (Γ i₀).rep = ∑ k ∈ Finset.univ.erase j, c k • b k := by
          conv_lhs => rw [← b.sum_repr (Γ i₀).rep]
          rw [← Finset.add_sum_erase Finset.univ (fun k ↦ c k • b k) (Finset.mem_univ j),
            hcj, zero_smul, zero_add]
        rw [hsum]; refine sum_mem fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨k.1, Finset.mem_insert_of_mem <| Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩⟩,
          k.2, (Module.Basis.mk_apply hli₀ htop_del k).symm⟩
      exact (independent_iff.mp (hgp s₁ hs₁card.le)).notMem_span_image
        (by simp : (⟨i₀, Finset.mem_insert_self _ _⟩ : s₁) ∉ {x : s₁ | x.1 ≠ i₀}) hrep_in
    let u : {j : ι // j ≠ i₀} → Fˣ := fun j ↦ Units.mk0 (-c j) (neg_ne_zero.mpr (hc_ne j))
    let b' := b.unitsSMul u
    have heq : (fun i ↦ mk F (frameVecOfDeletedBasis i₀ b' i)
        (frameVecOfDeletedBasis_ne_zero (by omega) i₀ b' i)) = Γ := by
      ext1 i; by_cases hi : i = i₀
      · subst hi; rw [← (Γ i).mk_rep]; refine (mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, ?_⟩
        rw [one_smul]; have h0 := frameVecOfDeletedBasis_apply_self (by omega) i b'
        have hsum : (∑ j : {j : ι // j ≠ i}, b' j) = -∑ j : {j : ι // j ≠ i}, c j • b j := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp [b', u, Module.Basis.unitsSMul_apply, Units.smul_mk0, neg_smul]
        rw [h0, hsum, neg_neg, b.sum_repr]
      · rw [← (Γ i).mk_rep]; refine (mk_eq_mk_iff' F _ _ _ _).mpr ⟨-c ⟨i, hi⟩, ?_⟩
        rw [frameVecOfDeletedBasis_apply_of_ne b' hi]
        simp only [b', u, Module.Basis.unitsSMul_apply, Units.smul_mk0, neg_smul, neg_inj]
        rw [Module.Basis.mk_apply hli₀ htop_del ⟨i, hi⟩]
    exact heq ▸ isProjectiveFrame_of_deletedBasis (by omega) i₀ b'
  · intro hf
    have hV : Module.finrank F V = n + 1 := by have := hf.finrank_add_one_eq_card; omega
    exact ⟨hcard, hV, by omega, hf.injective_of_three_le_card (by omega),
      by simpa [hcard] using hf.inGeneralPosition⟩

/-- Transport of `IsCoordSystem` along a linear equivalence `e : V ≃ₗ[F] W`. -/
theorem IsCoordSystem.mapEquiv {F V W ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype ι] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsCoordSystem n Γ)
    (e : V ≃ₗ[F] W) : IsCoordSystem n (Projectivization.mapEquiv e ∘ Γ) := ⟨hΓ.1, hΓ.2.mapEquiv e⟩

/-- Reindexing a coordinate system along `κ ≃ ι` preserves `IsCoordSystem`. -/
theorem IsCoordSystem.comp_equiv {F V ι κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] [Fintype κ] {n : ℕ} {Γ : ι → ℙ F V} (hΓ : IsCoordSystem n Γ) (e : κ ≃ ι) :
    IsCoordSystem n (Γ ∘ e) := ⟨(Fintype.card_congr e).trans hΓ.1, hΓ.2.comp_equiv e⟩

/-- A field `F` satisfies `(2 : ℕ∞) < ENat.card F` iff it has an element distinct from `0` and
`1`. -/
theorem two_lt_enatCard_iff_exists_ne_zero_ne_one {F : Type*} [Field F] :
    (2 : ℕ∞) < ENat.card F ↔ ∃ z : F, z ≠ 0 ∧ z ≠ 1 := by
  classical
  constructor
  · intro hF; by_contra! h
    have hinj : Function.Injective (fun x : F ↦ if x = 0 then (0 : Fin 2) else 1) := by
      intro x y hxy
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · exact hx.trans hy.symm
      · exfalso; simp [hx, hy] at hxy
      · exfalso; simp [hx, hy] at hxy
      · exact (h x hx).trans (h y hy).symm
    have hle := ENat.card_le_card_of_injective hinj
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at hle
    exact (not_le_of_gt hF) hle
  · rintro ⟨z, hz0, hz1⟩
    let f : Fin 3 → F := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => z
    have hinj : Function.Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
      · rfl
      · exact absurd hab.symm one_ne_zero
      · exact absurd hab.symm hz0
      · exact absurd hab one_ne_zero
      · rfl
      · exact absurd hab.symm hz1
      · exact absurd hab hz0
      · exact absurd hab hz1
      · rfl
    have hle := ENat.card_le_card_of_injective hinj
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat] at hle
    exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hle

private lemma exists_linearEquiv_map_hyperplane {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] {n : ℕ}
    {H₁ : Projectivization.Subspace F V} {H₂ : Projectivization.Subspace F W}
    (h₁ : IsHyperplane n H₁) (h₂ : IsHyperplane n H₂) :
    ∃ e : V ≃ₗ[F] W, Projectivization.Subspace.map e.toLinearMap e.injective H₁ = H₂ := by
  have : FiniteDimensional F V := h₁.finiteDimensional
  have : FiniteDimensional F W := h₂.finiteDimensional
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl H₁.submodule
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl H₂.submodule
  have hsum₁ := Submodule.finrank_sup_add_finrank_inf_eq H₁.submodule C₁
  have hsum₂ := Submodule.finrank_sup_add_finrank_inf_eq H₂.submodule C₂
  rw [hC₁.sup_eq_top, hC₁.inf_eq_bot, finrank_top, finrank_bot, add_zero, h₁.1, h₁.2] at hsum₁
  rw [hC₂.sup_eq_top, hC₂.inf_eq_bot, finrank_top, finrank_bot, add_zero, h₂.1, h₂.2] at hsum₂
  let eH := LinearEquiv.ofFinrankEq H₁.submodule H₂.submodule (h₁.2.trans h₂.2.symm)
  let eC := LinearEquiv.ofFinrankEq C₁ C₂ (by omega : Module.finrank F C₁ = Module.finrank F C₂)
  let p₁ := Submodule.prodEquivOfIsCompl H₁.submodule C₁ hC₁
  let p₂ := Submodule.prodEquivOfIsCompl H₂.submodule C₂ hC₂
  let e := p₁.symm.trans ((eH.prodCongr eC).trans p₂)
  have hp₁ : ∀ x : H₁.submodule, p₁ (x, 0) = (x : V) := fun x ↦ by
    change ((H₁.submodule.subtype.coprod C₁.subtype) (x, 0) : V) = x; simp
  have hp₂ : ∀ y : H₂.submodule, p₂ (y, 0) = (y : W) := fun y ↦ by
    change ((H₂.submodule.subtype.coprod C₂.subtype) (y, 0) : W) = y; simp
  refine ⟨e, Projectivization.Subspace.submodule.injective ?_⟩
  rw [Projectivization.Subspace.submodule_map]; ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    have hps := p₁.symm_apply_eq.mpr (hp₁ ⟨v, hv⟩).symm
    change p₂ (eH (p₁.symm v).1, eC (p₁.symm v).2) ∈ H₂.submodule
    rw [hps, map_zero, hp₂]; exact (eH ⟨v, hv⟩).2
  · intro hw; refine ⟨(eH.symm ⟨w, hw⟩ : V), (eH.symm ⟨w, hw⟩).2, ?_⟩
    have hps := p₁.symm_apply_eq.mpr (hp₁ (eH.symm ⟨w, hw⟩)).symm
    change p₂ (eH (p₁.symm (eH.symm ⟨w, hw⟩ : V)).1, eC (p₁.symm _).2) = w
    rw [hps, map_zero, LinearEquiv.apply_symm_apply, hp₂]

/-- For `1 ≤ n`, a hyperplane `H` in $\Sigma_n$, and a field `F` with `(2 : ℕ∞) < ENat.card F`,
there exists a coordinate system `Γ : Fin (n + 2) → ℙ F V` disjoint from `H`. -/
theorem exists_coordSystem_disjoint_hyperplane {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (hn : 1 ≤ n) (hF : (2 : ℕ∞) < ENat.card F)
    {H : Projectivization.Subspace F V} (hH : IsHyperplane n H) :
    ∃ Γ : Fin (n + 2) → ℙ F V, IsCoordSystem n Γ ∧ ∀ i : Fin (n + 2), Γ i ∉ H := by
  classical
  obtain ⟨z₀, hz₀0, hz₀1⟩ := two_lt_enatCard_iff_exists_ne_zero_ne_one.mp hF
  let z : F := if (n : F) + 1 = 0 then z₀ else 1
  have hz0 : z ≠ 0 := by dsimp only [z]; split_ifs <;> [exact hz₀0; exact one_ne_zero]
  have hnz : (n : F) + z ≠ 0 := by
    dsimp only [z]; split_ifs with h
    · intro heq; exact hz₀1 (by calc z₀ = (n : F) + z₀ - (n : F) := (add_sub_cancel_left _ _).symm
        _ = 0 - (n : F) := by rw [heq]
        _ = (n : F) + 1 - (n : F) := by rw [h]
        _ = 1 := add_sub_cancel_left _ _)
    · exact h
  let φ : (Fin (n + 1) → F) →ₗ[F] F := ∑ i : Fin (n + 1), LinearMap.proj i
  have hφ_single : ∀ i : Fin (n + 1), φ (Pi.single i 1) = 1 := fun i ↦ by
    simp [φ, LinearMap.sum_apply, Pi.single_apply]
  let K : Projectivization.Subspace F (Fin (n + 1) → F) := (LinearMap.ker φ).projectivization
  have hK : IsHyperplane n K := by
    refine ⟨by simp, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hsurj : Function.Surjective φ := fun a ↦
      ⟨a • Pi.single 0 1, by rw [map_smul, hφ_single 0, smul_eq_mul, mul_one]⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_self] at hrn
    dsimp only [K]; rw [Projectivization.Subspace.submodule.apply_symm_apply]; omega
  let w : Fin (n + 1) → F := fun i ↦ if i = Fin.last n then z else 1
  have hw_ne : ∀ i : Fin (n + 1), w i ≠ 0 := fun i ↦ by
    by_cases hi : i = Fin.last n <;> simp [w, hi, hz0, one_ne_zero]
  have hφw : φ w = (n : F) + z := by
    simp only [φ, LinearMap.sum_apply, LinearMap.proj_apply]; rw [Fin.sum_univ_castSucc]
    simp [w, fun i : Fin n ↦ Fin.castSucc_ne_last i]
  let eIdx : Fin (n + 1) ≃ {j : Fin (n + 2) // j ≠ Fin.last (n + 1)} :=
    ⟨fun k ↦ ⟨k.castSucc, Fin.castSucc_ne_last k⟩, fun j ↦ j.1.castPred j.2,
     fun _ ↦ Fin.castPred_castSucc, fun j ↦ Subtype.ext (Fin.castSucc_castPred j.1 j.2)⟩
  let b := ((Pi.basisFun F (Fin (n + 1))).unitsSMul
    (fun k ↦ Units.mk0 (-w k) (neg_ne_zero.mpr (hw_ne k)))).reindex eIdx
  let Γ₀ : Fin (n + 2) → ℙ F (Fin (n + 1) → F) :=
    fun i ↦ mk F (frameVecOfDeletedBasis (Fin.last (n + 1)) b i)
      (frameVecOfDeletedBasis_ne_zero (by simp) (Fin.last (n + 1)) b i)
  have hΓ₀_off : ∀ i : Fin (n + 2), Γ₀ i ∉ K := fun i hi ↦ by
    have hmem : frameVecOfDeletedBasis (Fin.last (n + 1)) b i ∈ LinearMap.ker φ := by
      simpa [K] using (Projectivization.Subspace.mem_submodule_iff K _).mpr hi
    rw [LinearMap.mem_ker] at hmem
    induction i using Fin.lastCases with
    | last =>
      have hvec : frameVecOfDeletedBasis (Fin.last (n + 1)) b (Fin.last (n + 1)) = w := by
        have h0 := frameVecOfDeletedBasis_apply_self (by simp) (Fin.last (n + 1)) b
        rw [h0, ← eIdx.sum_comp]; ext m
        simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.unitsSMul_apply, Pi.basisFun_apply, Units.smul_mk0, neg_smul,
          Finset.sum_neg_distrib, neg_neg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single m (fun x _ hxm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hxm.symm)
          (fun hm ↦ absurd (Finset.mem_univ m) hm), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hvec, hφw] at hmem; exact hnz hmem
    | cast k =>
      have hk := Fin.castSucc_ne_last k; rw [frameVecOfDeletedBasis_apply_of_ne b hk] at hmem
      have hbk : b ⟨k.castSucc, hk⟩ = (-w k) • Pi.single k (1 : F) := by
        change b (eIdx k) = _; simp [b, Module.Basis.unitsSMul_apply, Units.smul_mk0]
      rw [hbk, map_smul, hφ_single k, smul_eq_mul, mul_one, neg_eq_zero] at hmem; exact hw_ne k hmem
  obtain ⟨e, he⟩ := exists_linearEquiv_map_hyperplane hK hH
  refine ⟨Projectivization.mapEquiv e ∘ Γ₀,
    ((isCoordSystem_iff_isProjectiveFrame hn (by simp) Γ₀).mpr
      (isProjectiveFrame_of_deletedBasis (by simp) (Fin.last (n + 1)) b)).mapEquiv e,
    fun i hi ↦ ?_⟩
  rw [← he, Function.comp_apply, Projectivization.mapEquiv_apply,
    Projectivization.Subspace.mem_map_iff] at hi
  obtain ⟨p, hp, hpe⟩ := hi
  exact hΓ₀_off i ((Projectivization.map_injective e.toLinearMap e.injective hpe) ▸ hp)

end ArcsAndCoordSystems

/-! ### Concrete Benchmark Witness over `ℚ` -/

section BenchmarkWitness

/-- Concrete witness over `ℚ`: a `4`-point coordinate system in $\Sigma_2$ disjoint from the
coordinate line `x_2 = 0`. -/
theorem exists_coordSystem_disjoint_hyperplane_fin_three_rat :
    ∃ Γ : Fin 4 → ℙ ℚ (Fin 3 → ℚ), IsCoordSystem 2 Γ ∧
      ∀ i, Γ i ∉ (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).ker.projectivization := by
  refine exists_coordSystem_disjoint_hyperplane (n := 2) (by decide) ?_
    (isHyperplane_iff.mpr ⟨by simp, ?_⟩)
  · exact two_lt_enatCard_iff_exists_ne_zero_ne_one.mpr ⟨2, by norm_num, by norm_num⟩
  · have hsurj : Function.Surjective (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) :=
      fun a ↦ ⟨Pi.single 2 a, by simp⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_self] at hrn
    rw [Projectivization.Subspace.submodule.apply_symm_apply]; omega

end BenchmarkWitness

end Papers.arxiv_2302_03243
