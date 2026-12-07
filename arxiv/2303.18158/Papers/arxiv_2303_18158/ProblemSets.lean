/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v2), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LinearImageClosure
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2303_18158.ConicMixedBinary

/-!
# Separable and Rank-One Mixed-Binary Epigraph Sets and Co-Occurrence Graphs

Core problem-level definitions and shared projection/Fourier–Motzkin lemmas for constrained
optimization of separable and rank-one convex functions with binary indicator variables:
1. **Sign-constrained ambient cones**: `Papers.arxiv_2303_18158.signConstrainedSpace` models
   `{x : ι → ℝ | ∀ i ∈ I, 0 ≤ x i}`, recovering `Set.univ` when `I = ∅`.
2. **Mixed-binary epigraph sets**: `Papers.arxiv_2303_18158.separableSet` (`\eqref{eq:H}`) and
   `Papers.arxiv_2303_18158.rankOneSet` (`\eqref{eq:T}`) model the separable and rank-one
   indicator epigraph sets over `ℝ × (ι → ℝ) × (ι → ℝ)`.
3. **Binary co-occurrence graph**: `Papers.arxiv_2303_18158.cooccurrenceGraph` constructs the
   simple graph `G_Z` on `ι` in which distinct indices `i ≠ j` are adjacent iff some `z ∈ Z` has
   `z i = 1 ∧ z j = 1`.
4. **Projected affine-slice closure and `EReal` sum elimination**:
   `Papers.arxiv_2303_18158.closure_proj_affine_slice_eq_of_zero_slice` and
   `Papers.arxiv_2303_18158.closure_proj_affine_slice_eq` record `\label{lem:cl}`, and
   `Papers.arxiv_2303_18158.exists_sum_eq_of_ereal_le_iff` eliminates auxiliary epigraph vectors
   `t` from `∀ i, f i ≤ (t i : EReal)` and `∑ i, t i = τ`.

## Main declarations

* `Papers.arxiv_2303_18158.signConstrainedSpace`, `Papers.arxiv_2303_18158.separableSet`,
  `Papers.arxiv_2303_18158.rankOneSet`, `Papers.arxiv_2303_18158.cooccurrenceGraph`.
* `Papers.arxiv_2303_18158.closure_proj_affine_slice_eq`,
  `Papers.arxiv_2303_18158.closure_proj_affine_slice_eq_of_zero_slice`.
* `Papers.arxiv_2303_18158.exists_sum_eq_of_ereal_le_iff`.

## Source correspondence

Read against
`sections/{introduction,conic_set,application,appendix}.tex`:
* `\eqref{eq:H}` (`introduction.tex` 26–34, `application.tex` 13–20):
  `Papers.arxiv_2303_18158.signConstrainedSpace`, `Papers.arxiv_2303_18158.separableSet`.
* `\eqref{eq:T}` (`introduction.tex` 43–50, `application.tex` 92–100, 410–413):
  `Papers.arxiv_2303_18158.rankOneSet`, `Papers.arxiv_2303_18158.cooccurrenceGraph`.
* `\label{lem:tools}` item `\label{lem:cl}` (`conic_set.tex` 281–283, `appendix.tex` 27–41):
  `Papers.arxiv_2303_18158.closure_proj_affine_slice_eq_of_zero_slice`,
  `Papers.arxiv_2303_18158.closure_proj_affine_slice_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_18158

open Set
open scoped BigOperators

section ProblemDefs

/-- The sign-constrained continuous domain `{x : ι → ℝ | ∀ i ∈ I, 0 ≤ x i}`. -/
def signConstrainedSpace {ι : Type*} (I : Set ι) : Set (ι → ℝ) :=
  {x | ∀ i ∈ I, 0 ≤ x i}

/-- Defining set presentation of `signConstrainedSpace`. -/
theorem signConstrainedSpace_def {ι : Type*} (I : Set ι) :
    signConstrainedSpace I = {x | ∀ i ∈ I, 0 ≤ x i} := by
  rfl

@[simp, grind =]
theorem mem_signConstrainedSpace_iff {ι : Type*} {I : Set ι} {x : ι → ℝ} :
    x ∈ signConstrainedSpace I ↔ ∀ i ∈ I, 0 ≤ x i :=
  Iff.rfl

@[simp, grind =]
theorem signConstrainedSpace_empty (ι : Type*) :
    signConstrainedSpace (∅ : Set ι) = Set.univ := by
  ext x; simp

/-- Zero belongs to `signConstrainedSpace I` for every `I`. -/
theorem zero_mem_signConstrainedSpace {ι : Type*} (I : Set ι) :
    (0 : ι → ℝ) ∈ signConstrainedSpace I :=
  fun _ _ ↦ le_rfl

/-- `signConstrainedSpace I` is closed under vector addition. -/
theorem add_mem_signConstrainedSpace {ι : Type*} {I : Set ι} {x y : ι → ℝ}
    (hx : x ∈ signConstrainedSpace I) (hy : y ∈ signConstrainedSpace I) :
    x + y ∈ signConstrainedSpace I :=
  fun i hi ↦ add_nonneg (hx i hi) (hy i hi)

/-- `signConstrainedSpace I` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_signConstrainedSpace {ι : Type*} {I : Set ι} {c : ℝ} (hc : 0 ≤ c)
    {x : ι → ℝ} (hx : x ∈ signConstrainedSpace I) :
    c • x ∈ signConstrainedSpace I :=
  fun i hi ↦ mul_nonneg hc (hx i hi)

/-- `signConstrainedSpace I` is convex in `ι → ℝ`. -/
theorem convex_signConstrainedSpace {ι : Type*} (I : Set ι) :
    Convex ℝ (signConstrainedSpace I) :=
  fun _ hx _ hy _ _ ha hb _ ↦ add_mem_signConstrainedSpace
    (smul_mem_signConstrainedSpace ha hx) (smul_mem_signConstrainedSpace hb hy)

/-- `signConstrainedSpace I` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_signConstrainedSpace {ι : Type*} (I : Set ι) :
    IsClosed (signConstrainedSpace I) := by
  have heq : signConstrainedSpace I = ⋂ i ∈ I, {x : ι → ℝ | 0 ≤ x i} := by
    ext x; simp
  rw [heq]
  exact isClosed_biInter fun i _ ↦ isClosed_le continuous_const (continuous_apply i)

/-- **Separable mixed-binary epigraph set `H`.** Triples `(τ, x, z)` with `x ∈ X`, `z ∈ Z`,
`∑ i, h i (x i) ≤ (τ : EReal)`, and complementarity `x i * (1 - z i) = 0` for all `i : ι`. -/
def separableSet {ι : Type*} [Fintype ι] (X Z : Set (ι → ℝ)) (h : ι → ℝ → EReal) :
    Set (ℝ × (ι → ℝ) × (ι → ℝ)) :=
  {p | p.2.1 ∈ X ∧ p.2.2 ∈ Z ∧ ∑ i, h i (p.2.1 i) ≤ (p.1 : EReal) ∧
    ∀ i, p.2.1 i * (1 - p.2.2 i) = 0}

/-- Defining set presentation of `separableSet`. -/
theorem separableSet_def {ι : Type*} [Fintype ι] (X Z : Set (ι → ℝ)) (h : ι → ℝ → EReal) :
    separableSet X Z h =
      {p | p.2.1 ∈ X ∧ p.2.2 ∈ Z ∧ ∑ i, h i (p.2.1 i) ≤ (p.1 : EReal) ∧
        ∀ i, p.2.1 i * (1 - p.2.2 i) = 0} := by
  rfl

@[simp, grind =]
theorem mem_separableSet_iff {ι : Type*} [Fintype ι] {X Z : Set (ι → ℝ)}
    {h : ι → ℝ → EReal} {p : ℝ × (ι → ℝ) × (ι → ℝ)} :
    p ∈ separableSet X Z h ↔
      p.2.1 ∈ X ∧ p.2.2 ∈ Z ∧ ∑ i, h i (p.2.1 i) ≤ (p.1 : EReal) ∧
        ∀ i, p.2.1 i * (1 - p.2.2 i) = 0 :=
  Iff.rfl

/-- **Rank-one mixed-binary epigraph set `T`.** Triples `(τ, x, z)` with `x ∈ X`, `z ∈ Z`,
`h (∑ i, a i * x i) ≤ (τ : EReal)`, and complementarity `x i * (1 - z i) = 0` for all `i : ι`. -/
def rankOneSet {ι : Type*} [Fintype ι] (X Z : Set (ι → ℝ)) (a : ι → ℝ) (h : ℝ → EReal) :
    Set (ℝ × (ι → ℝ) × (ι → ℝ)) :=
  {p | p.2.1 ∈ X ∧ p.2.2 ∈ Z ∧ h (∑ i, a i * p.2.1 i) ≤ (p.1 : EReal) ∧
    ∀ i, p.2.1 i * (1 - p.2.2 i) = 0}

/-- Defining set presentation of `rankOneSet`. -/
theorem rankOneSet_def {ι : Type*} [Fintype ι] (X Z : Set (ι → ℝ)) (a : ι → ℝ)
    (h : ℝ → EReal) :
    rankOneSet X Z a h =
      {p | p.2.1 ∈ X ∧ p.2.2 ∈ Z ∧ h (∑ i, a i * p.2.1 i) ≤ (p.1 : EReal) ∧
        ∀ i, p.2.1 i * (1 - p.2.2 i) = 0} := by
  rfl

@[simp, grind =]
theorem mem_rankOneSet_iff {ι : Type*} [Fintype ι] {X Z : Set (ι → ℝ)} {a : ι → ℝ}
    {h : ℝ → EReal} {p : ℝ × (ι → ℝ) × (ι → ℝ)} :
    p ∈ rankOneSet X Z a h ↔
      p.2.1 ∈ X ∧ p.2.2 ∈ Z ∧ h (∑ i, a i * p.2.1 i) ≤ (p.1 : EReal) ∧
        ∀ i, p.2.1 i * (1 - p.2.2 i) = 0 :=
  Iff.rfl

/-- **Binary co-occurrence graph `G_Z`.** Distinct coordinates `i ≠ j` are adjacent iff there
exists a vector `z ∈ Z` with `z i = 1` and `z j = 1`. -/
def cooccurrenceGraph {ι : Type*} (Z : Set (ι → ℝ)) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ z ∈ Z, z i = 1 ∧ z j = 1
  symm := ⟨fun _ _ ⟨hne, z, hz, hi, hj⟩ ↦ ⟨hne.symm, z, hz, hj, hi⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Defining relation of `cooccurrenceGraph`. -/
theorem cooccurrenceGraph_def {ι : Type*} (Z : Set (ι → ℝ)) (i j : ι) :
    (cooccurrenceGraph Z).Adj i j ↔ i ≠ j ∧ ∃ z ∈ Z, z i = 1 ∧ z j = 1 :=
  Iff.rfl

@[simp, grind =]
theorem cooccurrenceGraph_adj {ι : Type*} {Z : Set (ι → ℝ)} {i j : ι} :
    (cooccurrenceGraph Z).Adj i j ↔ i ≠ j ∧ ∃ z ∈ Z, z i = 1 ∧ z j = 1 :=
  Iff.rfl

end ProblemDefs

section ProjectionAndFourierMotzkin

/-- **Closure of a projected affine slice (slice-kernel recession form).** For convex `U ⊆ E` in a
finite-dimensional real normed space, if `∃ η ∈ intrinsicInterior ℝ U, B η = b` and every recession
vector of `{η ∈ closure U | B η = b}` in `ker A` vanishes, then closure commutes with projecting
the slice `{η ∈ U | B η = b}` along `A`. -/
theorem closure_proj_affine_slice_eq {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {U : Set E} (hU : Convex ℝ U) (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (b : G)
    (hri : ∃ η ∈ intrinsicInterior ℝ U, B η = b)
    (hrec : ∀ η ∈ Set.recessionCone ℝ {η ∈ closure U | B η = b}, A η = 0 → η = 0) :
    closure {μ : F | ∃ η ∈ U, A η = μ ∧ B η = b} =
      {μ : F | ∃ η ∈ closure U, A η = μ ∧ B η = b} :=
  hU.closure_linear_image_inter_affine_eq A B b hri hrec

/-- **Closure of a projected affine slice (zero-slice recession form).** For convex `U ⊆ E` in a
finite-dimensional real normed space, if `∃ η ∈ intrinsicInterior ℝ U, B η = b` and `0` is the only
vector in `Set.recessionCone ℝ {η ∈ closure U | A η = 0 ∧ B η = b}`, then closure commutes with
projecting `{η ∈ U | B η = b}` along `A`.

Under Lean's convention `Set.recessionCone ℝ ∅ = ⊤`, the zero-slice recession hypothesis `hrec₀`
implicitly enforces nonemptiness of the zero-slice `{η ∈ closure U | A η = 0 ∧ B η = b}` in
nontrivial spaces, avoiding the empty-zero-slice convention ambiguity between the main-text
statement and appendix proof. -/
theorem closure_proj_affine_slice_eq_of_zero_slice {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {U : Set E} (hU : Convex ℝ U) (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (b : G)
    (hri : ∃ η ∈ intrinsicInterior ℝ U, B η = b)
    (hrec₀ : ∀ η ∈ Set.recessionCone ℝ {η ∈ closure U | A η = 0 ∧ B η = b}, η = 0) :
    closure {μ : F | ∃ η ∈ U, A η = μ ∧ B η = b} =
      {μ : F | ∃ η ∈ closure U, A η = μ ∧ B η = b} :=
  hU.closure_linear_image_inter_affine_eq_of_zero_slice A B b hri hrec₀

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, (g i : EReal) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hbot a (Finset.mem_insert_self a s), ih fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_eq_top_of_mem {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) {j : ι} (hj : j ∈ s) (htop : f j = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj, htop]
  exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot (s.erase j) fun i hi ↦
    hbot i (Finset.mem_of_mem_erase hi))

/-- **Finite-sum Fourier–Motzkin elimination over `EReal`.** Over a nonempty finite index type `ι`,
if `∀ i, f i ≠ ⊥`, then there exists `t : ι → ℝ` with `∀ i, f i ≤ (t i : EReal)` and
`∑ i, t i = τ` if and only if `∑ i, f i ≤ (τ : EReal)`. -/
theorem exists_sum_eq_of_ereal_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → EReal}
    (hbot : ∀ i, f i ≠ ⊥) (τ : ℝ) :
    (∃ t : ι → ℝ, (∀ i, f i ≤ (t i : EReal)) ∧ ∑ i, t i = τ) ↔ ∑ i, f i ≤ (τ : EReal) := by
  classical
  constructor
  · rintro ⟨t, hle, hsum⟩
    calc
      ∑ i, f i ≤ ∑ i, (t i : EReal) := Finset.sum_le_sum fun i _ ↦ hle i
      _ = ((∑ i, t i : ℝ) : EReal) := ereal_coe_sum Finset.univ t
      _ = (τ : EReal) := by rw [hsum]
  · intro hle
    have hne_top : ∀ i, f i ≠ ⊤ := fun i htop ↦ EReal.coe_ne_top τ (top_le_iff.mp
      (ereal_sum_eq_top_of_mem (fun k _ ↦ hbot k) (Finset.mem_univ i) htop ▸ hle))
    let r : ι → ℝ := fun i ↦ (f i).toReal
    have hf_eq : ∀ i, f i = (r i : EReal) := fun i ↦ (EReal.coe_toReal (hne_top i) (hbot i)).symm
    have hr_sum : ∑ i, r i ≤ τ := by
      have hle' : ∑ i, (r i : EReal) ≤ (τ : EReal) := by simpa [← hf_eq] using hle
      rw [ereal_coe_sum Finset.univ r, EReal.coe_le_coe_iff] at hle'
      exact hle'
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let t : ι → ℝ := Function.update r i₀ (r i₀ + (τ - ∑ i, r i))
    refine ⟨t, fun i ↦ ?_, ?_⟩
    · rw [hf_eq i, EReal.coe_le_coe_iff]
      by_cases hi : i = i₀
      · subst hi; simp only [t, Function.update_self]; linarith
      · simp [t, Function.update_of_ne hi]
    · simp only [t, Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
      linarith [Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀)]

end ProjectionAndFourierMotzkin

end Papers.arxiv_2303_18158

end
end
