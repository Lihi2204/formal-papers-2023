module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Greedy Minimal and Maximal Orthonormal Bases for Seminorms

This module formalizes the greedy orthogonal-complement extremal bases of Section 3
(`\section{Minimal and Maximal Bases}`) of Stefan Gerdjikov and Nikolai
Nikolov, *Some inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$* (`arXiv:2303.03210v1`),
for a `𝕜`-seminorm `f` on an inner product space `V` over `𝕜` (`[RCLike 𝕜]`):

1. **Definitions and recursive characterizations**:
   `IsMinimalBasis` and `IsMaximalBasis`, one-dimensional automatic extremality, orthogonal-tail
   bases `tailOrthogonal`, and recursive characterizations `isMinimalBasis_succ_iff` and
   `isMaximalBasis_succ_iff` matching the inductive definition in `main.tex`.
2. **Monotonicity, subbases, and level-set reindexing**:
   `IsMinimalBasis.monotone`, `IsMaximalBasis.antitone`, restriction `subbasis` along order
   embeddings `Fin m ↪o Fin n`, and invariance under permutations preserving `f ∘ b`.
3. **Existence in finite dimension**:
   `exists_isMinimalBasis` and `exists_isMaximalBasis` on any finite-dimensional inner product
   space `V` via compactness of unit spheres and continuity of seminorms in finite dimension.

## Main declarations

* `Papers.arxiv_2303_03210.IsMinimalBasis`, `Papers.arxiv_2303_03210.isMinimalBasis_def`,
  `Papers.arxiv_2303_03210.isMinimalBasis_iff`: $f$-minimal orthonormal bases.
* `Papers.arxiv_2303_03210.IsMaximalBasis`, `Papers.arxiv_2303_03210.isMaximalBasis_def`,
  `Papers.arxiv_2303_03210.isMaximalBasis_iff`: $f$-maximal orthonormal bases.
* `Papers.arxiv_2303_03210.isMinimalBasis_fin_zero`,
  `Papers.arxiv_2303_03210.isMaximalBasis_fin_zero`,
  `Papers.arxiv_2303_03210.isMinimalBasis_fin_one`,
  `Papers.arxiv_2303_03210.isMaximalBasis_fin_one`,
  `Papers.arxiv_2303_03210.tailOrthogonal`, `Papers.arxiv_2303_03210.coe_tailOrthogonal_apply`,
  `Papers.arxiv_2303_03210.isMinimalBasis_succ_iff`,
  `Papers.arxiv_2303_03210.isMaximalBasis_succ_iff`: base cases and recursive characterizations.
* `Papers.arxiv_2303_03210.IsMinimalBasis.monotone`,
  `Papers.arxiv_2303_03210.IsMaximalBasis.antitone`,
  `Papers.arxiv_2303_03210.subbasis`, `Papers.arxiv_2303_03210.coe_subbasis_apply`,
  `Papers.arxiv_2303_03210.IsMinimalBasis.subbasis`,
  `Papers.arxiv_2303_03210.IsMaximalBasis.subbasis`,
  `Papers.arxiv_2303_03210.IsMinimalBasis.reindex_of_seminorm_eq`,
  `Papers.arxiv_2303_03210.IsMaximalBasis.reindex_of_seminorm_eq`: ordering, restriction along
  order embeddings, and level-set permutation invariance.
* `Papers.arxiv_2303_03210.exists_isMinimalBasis_of_finrank_eq`,
  `Papers.arxiv_2303_03210.exists_isMaximalBasis_of_finrank_eq`,
  `Papers.arxiv_2303_03210.exists_isMinimalBasis`,
  `Papers.arxiv_2303_03210.exists_isMaximalBasis`: existence in finite dimension.

## Source correspondence

* `main.tex` (`\section{Minimal and Maximal Bases}`, lines 257–271).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_03210

section ExtremalDefs

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-! ### 1. Minimal and maximal orthonormal bases and recursive characterizations -/

/-- An orthonormal basis `b` indexed by `Fin n` is *$f$-minimal* for a `𝕜`-seminorm `f` if each
`b i` minimizes `f` among all unit vectors orthogonal to `{b k | k < i}`. -/
def IsMinimalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) : Prop :=
  ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → f (b i) ≤ f u

/-- Propositional unfolding equation for `IsMinimalBasis`. -/
theorem isMinimalBasis_def {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) :
    IsMinimalBasis b f =
      ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → f (b i) ≤ f u := by
  rfl

/-- Characterization of `IsMinimalBasis`. -/
@[simp, grind =]
theorem isMinimalBasis_iff {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) :
    IsMinimalBasis b f ↔
      ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → f (b i) ≤ f u := by
  rfl

/-- An orthonormal basis `b` indexed by `Fin n` is *$f$-maximal* for a `𝕜`-seminorm `f` if each
`b i` maximizes `f` among all unit vectors orthogonal to `{b k | k < i}`. -/
def IsMaximalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) : Prop :=
  ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → f u ≤ f (b i)

/-- Propositional unfolding equation for `IsMaximalBasis`. -/
theorem isMaximalBasis_def {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) :
    IsMaximalBasis b f =
      ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → f u ≤ f (b i) := by
  rfl

/-- Characterization of `IsMaximalBasis`. -/
@[simp, grind =]
theorem isMaximalBasis_iff {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) :
    IsMaximalBasis b f ↔
      ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) → f u ≤ f (b i) := by
  rfl

/-- Every `Fin 0`-indexed orthonormal basis is vacuously $f$-minimal. -/
theorem isMinimalBasis_fin_zero (b : OrthonormalBasis (Fin 0) 𝕜 V) (f : Seminorm 𝕜 V) :
    IsMinimalBasis b f :=
  fun i ↦ i.elim0

/-- Every `Fin 0`-indexed orthonormal basis is vacuously $f$-maximal. -/
theorem isMaximalBasis_fin_zero (b : OrthonormalBasis (Fin 0) 𝕜 V) (f : Seminorm 𝕜 V) :
    IsMaximalBasis b f :=
  fun i ↦ i.elim0

private lemma seminorm_eq_of_fin_one (b : OrthonormalBasis (Fin 1) 𝕜 V) (f : Seminorm 𝕜 V)
    {u : V} (hu : ‖u‖ = 1) : f u = f (b 0) := by
  have hrepr : u = ⟪b 0, u⟫_𝕜 • b 0 := by
    simpa only [Fin.sum_univ_one] using (b.sum_repr' u).symm
  have hnorm_coeff : ‖⟪b 0, u⟫_𝕜‖ = 1 := by
    have h1 : ‖⟪b 0, u⟫_𝕜 • b 0‖ = 1 := hrepr ▸ hu
    simpa only [norm_smul, b.orthonormal.1 0, mul_one] using h1
  rw [hrepr, map_smul_eq_mul, hnorm_coeff, one_mul]

/-- Every `Fin 1`-indexed orthonormal basis is $f$-minimal for every `𝕜`-seminorm `f`, because all
unit vectors in a one-dimensional space have equal seminorm. -/
theorem isMinimalBasis_fin_one (b : OrthonormalBasis (Fin 1) 𝕜 V) (f : Seminorm 𝕜 V) :
    IsMinimalBasis b f := by
  intro i u hu _
  rw [Fin.eq_zero i, seminorm_eq_of_fin_one b f hu]

/-- Every `Fin 1`-indexed orthonormal basis is $f$-maximal for every `𝕜`-seminorm `f`, because all
unit vectors in a one-dimensional space have equal seminorm. -/
theorem isMaximalBasis_fin_one (b : OrthonormalBasis (Fin 1) 𝕜 V) (f : Seminorm 𝕜 V) :
    IsMaximalBasis b f := by
  intro i u hu _
  rw [Fin.eq_zero i, seminorm_eq_of_fin_one b f hu]

/-- The `Fin n`-indexed orthonormal basis on the orthogonal complement `(𝕜 ∙ b 0)ᗮ` formed by the
remaining vectors `j ↦ b j.succ` of `b : OrthonormalBasis (Fin (n + 1)) 𝕜 V`. -/
noncomputable def tailOrthogonal {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) 𝕜 V) :
    OrthonormalBasis (Fin n) 𝕜 (𝕜 ∙ b 0)ᗮ :=
  have hon : Orthonormal 𝕜 fun j : Fin n ↦
      (⟨b j.succ, Submodule.mem_orthogonal_singleton_iff_inner_right.2 <|
        b.inner_eq_zero (Fin.succ_ne_zero j).symm⟩ : (𝕜 ∙ b 0)ᗮ) :=
    orthonormal_iff_ite.2 fun i j ↦ by simp [orthonormal_iff_ite.1 b.orthonormal]
  have : Fact (Module.finrank 𝕜 V = n + 1) :=
    ⟨by simp [Module.finrank_eq_card_basis b.toBasis]⟩
  have : FiniteDimensional 𝕜 V := b.toBasis.finiteDimensional_of_finite
  OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin,
      Submodule.finrank_orthogonal_span_singleton (n := n) (b.orthonormal.ne_zero 0)])).ge

/-- Coercion to `V` maps `tailOrthogonal b j` to `b j.succ`. -/
@[simp, grind =]
theorem coe_tailOrthogonal_apply {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) 𝕜 V) (j : Fin n) :
    (tailOrthogonal b j : V) = b j.succ := by
  rw [tailOrthogonal, OrthonormalBasis.coe_mk]

/-- Recursive characterization of $f$-minimality: `b : OrthonormalBasis (Fin (n + 1)) 𝕜 V` is
$f$-minimal if and only if `b 0` minimizes `f` on the unit sphere of `V` and `tailOrthogonal b` is
minimal for the restriction of `f` to `(𝕜 ∙ b 0)ᗮ`. -/
theorem isMinimalBasis_succ_iff {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) 𝕜 V)
    (f : Seminorm 𝕜 V) :
    IsMinimalBasis b f ↔
      IsMinOn f (Metric.sphere (0 : V) 1) (b 0) ∧
        IsMinimalBasis (tailOrthogonal b) (f.comp (𝕜 ∙ b 0)ᗮ.subtype) := by
  rw [isMinimalBasis_iff, isMinimalBasis_iff, isMinOn_iff, Fin.forall_fin_succ]
  refine and_congr ?_ ?_
  · exact ⟨fun h0 u hu ↦ h0 u (mem_sphere_zero_iff_norm.mp hu) fun k hk ↦
        (Fin.not_lt_zero k hk).elim,
      fun h0 u hu _ ↦ h0 u (mem_sphere_zero_iff_norm.mpr hu)⟩
  · refine forall_congr' fun j ↦ ⟨fun hj u hu horth ↦ ?_, fun hj u hu horth ↦ ?_⟩
    · simp only [Seminorm.comp_apply, Submodule.coe_subtype, coe_tailOrthogonal_apply]
      refine hj (u : V) hu fun k ↦ Fin.cases ?_ (fun k' hk' ↦ ?_) k
      · exact fun _ ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
      · simpa only [Submodule.coe_inner, coe_tailOrthogonal_apply] using
          horth k' (Fin.succ_lt_succ_iff.mp hk')
    · have hu0 : u ∈ (𝕜 ∙ b 0)ᗮ :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth 0 (Fin.succ_pos j))
      let u' : (𝕜 ∙ b 0)ᗮ := ⟨u, hu0⟩
      have hres := hj u' hu fun k' hk' ↦ by
        simpa only [Submodule.coe_inner, coe_tailOrthogonal_apply] using
          horth k'.succ (Fin.succ_lt_succ_iff.mpr hk')
      simpa only [Seminorm.comp_apply, Submodule.coe_subtype, coe_tailOrthogonal_apply] using hres

/-- Recursive characterization of $f$-maximality: `b : OrthonormalBasis (Fin (n + 1)) 𝕜 V` is
$f$-maximal if and only if `b 0` maximizes `f` on the unit sphere of `V` and `tailOrthogonal b` is
maximal for the restriction of `f` to `(𝕜 ∙ b 0)ᗮ`. -/
theorem isMaximalBasis_succ_iff {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) 𝕜 V)
    (f : Seminorm 𝕜 V) :
    IsMaximalBasis b f ↔
      IsMaxOn f (Metric.sphere (0 : V) 1) (b 0) ∧
        IsMaximalBasis (tailOrthogonal b) (f.comp (𝕜 ∙ b 0)ᗮ.subtype) := by
  rw [isMaximalBasis_iff, isMaximalBasis_iff, isMaxOn_iff, Fin.forall_fin_succ]
  refine and_congr ?_ ?_
  · exact ⟨fun h0 u hu ↦ h0 u (mem_sphere_zero_iff_norm.mp hu) fun k hk ↦
        (Fin.not_lt_zero k hk).elim,
      fun h0 u hu _ ↦ h0 u (mem_sphere_zero_iff_norm.mpr hu)⟩
  · refine forall_congr' fun j ↦ ⟨fun hj u hu horth ↦ ?_, fun hj u hu horth ↦ ?_⟩
    · simp only [Seminorm.comp_apply, Submodule.coe_subtype, coe_tailOrthogonal_apply]
      refine hj (u : V) hu fun k ↦ Fin.cases ?_ (fun k' hk' ↦ ?_) k
      · exact fun _ ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
      · simpa only [Submodule.coe_inner, coe_tailOrthogonal_apply] using
          horth k' (Fin.succ_lt_succ_iff.mp hk')
    · have hu0 : u ∈ (𝕜 ∙ b 0)ᗮ :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth 0 (Fin.succ_pos j))
      let u' : (𝕜 ∙ b 0)ᗮ := ⟨u, hu0⟩
      have hres := hj u' hu fun k' hk' ↦ by
        simpa only [Submodule.coe_inner, coe_tailOrthogonal_apply] using
          horth k'.succ (Fin.succ_lt_succ_iff.mpr hk')
      simpa only [Seminorm.comp_apply, Submodule.coe_subtype, coe_tailOrthogonal_apply] using hres

/-! ### 2. Monotonicity, antitonicity, subbases, and level-set reindexing -/

/-- For an $f$-minimal orthonormal basis `b`, the sequence `i ↦ f (b i)` is nondecreasing. -/
theorem IsMinimalBasis.monotone {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V}
    (hb : IsMinimalBasis b f) : Monotone (f ∘ b) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hb i (b j) (b.orthonormal.1 j) fun k hk ↦ b.inner_eq_zero (hk.trans hlt).ne

/-- For an $f$-maximal orthonormal basis `b`, the sequence `i ↦ f (b i)` is nonincreasing. -/
theorem IsMaximalBasis.antitone {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V}
    (hb : IsMaximalBasis b f) : Antitone (f ∘ b) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hb i (b j) (b.orthonormal.1 j) fun k hk ↦ b.inner_eq_zero (hk.trans hlt).ne

/-- Restriction of `b : OrthonormalBasis (Fin n) 𝕜 V` along an order embedding `φ : Fin m ↪o Fin n`
to an orthonormal basis of `Submodule.span 𝕜 (Set.range (b ∘ φ))`. -/
noncomputable def subbasis {m n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) (φ : Fin m ↪o Fin n) :
    OrthonormalBasis (Fin m) 𝕜 (Submodule.span 𝕜 (Set.range (b ∘ φ))) :=
  let W := Submodule.span 𝕜 (Set.range (b ∘ φ))
  let v : Fin m → W := fun j ↦ ⟨b (φ j), Submodule.subset_span (Set.mem_range_self j)⟩
  have hon : Orthonormal 𝕜 v :=
    orthonormal_iff_ite.2 fun i j ↦ by
      simp [v, orthonormal_iff_ite.1 b.orthonormal, φ.injective.eq_iff]
  have hsp : (⊤ : Submodule 𝕜 W) ≤ Submodule.span 𝕜 (Set.range v) := by
    rintro ⟨x, hx⟩ -
    refine Submodule.span_induction
      (p := fun y hy ↦ (⟨y, hy⟩ : W) ∈ Submodule.span 𝕜 (Set.range v)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
    · exact Submodule.zero_mem _
    · intro _ _ _ _ ih₁ ih₂; exact Submodule.add_mem _ ih₁ ih₂
    · intro c _ _ ih; exact Submodule.smul_mem _ c ih
  OrthonormalBasis.mk hon hsp

/-- Coercion to `V` maps `subbasis b φ j` to `b (φ j)`. -/
@[simp, grind =]
theorem coe_subbasis_apply {m n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) (φ : Fin m ↪o Fin n)
    (j : Fin m) : (subbasis b φ j : V) = b (φ j) := by
  rw [subbasis, OrthonormalBasis.coe_mk]

private lemma subbasis_inner_eq_zero_of_lt {m n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V)
    (φ : Fin m ↪o Fin n) {i : Fin m} {u : Submodule.span 𝕜 (Set.range (b ∘ φ))}
    (horth : ∀ k < i, ⟪subbasis b φ k, u⟫_𝕜 = 0) {r : Fin n} (hr : r < φ i) :
    ⟪b r, (u : V)⟫_𝕜 = 0 := by
  have hu : (u : V) = ∑ j : Fin m, ⟪subbasis b φ j, u⟫_𝕜 • b (φ j) := by
    let W := Submodule.span 𝕜 (Set.range (b ∘ φ))
    have hsum := congrArg W.subtype ((subbasis b φ).sum_repr' u).symm
    simpa only [map_sum, map_smul, Submodule.coe_subtype, coe_subbasis_apply] using hsum
  rw [hu, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_right]
  rcases lt_or_ge j i with hj | hj
  · rw [horth j hj, zero_mul]
  · rw [b.inner_eq_zero (hr.trans_le (φ.monotone hj)).ne, mul_zero]

/-- Restricting an $f$-minimal orthonormal basis along an order embedding `φ : Fin m ↪o Fin n`
yields a minimal basis for the restriction of `f` to `Submodule.span 𝕜 (Set.range (b ∘ φ))`. -/
theorem IsMinimalBasis.subbasis {m n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V}
    (hb : IsMinimalBasis b f) (φ : Fin m ↪o Fin n) :
    IsMinimalBasis (Papers.arxiv_2303_03210.subbasis b φ)
      (f.comp (Submodule.span 𝕜 (Set.range (b ∘ φ))).subtype) := by
  intro i u hu horth
  simp only [Seminorm.comp_apply, Submodule.coe_subtype, coe_subbasis_apply]
  exact hb (φ i) (u : V) hu fun r hr ↦ subbasis_inner_eq_zero_of_lt b φ horth hr

/-- Restricting an $f$-maximal orthonormal basis along an order embedding `φ : Fin m ↪o Fin n`
yields a maximal basis for the restriction of `f` to `Submodule.span 𝕜 (Set.range (b ∘ φ))`. -/
theorem IsMaximalBasis.subbasis {m n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V}
    (hb : IsMaximalBasis b f) (φ : Fin m ↪o Fin n) :
    IsMaximalBasis (Papers.arxiv_2303_03210.subbasis b φ)
      (f.comp (Submodule.span 𝕜 (Set.range (b ∘ φ))).subtype) := by
  intro i u hu horth
  simp only [Seminorm.comp_apply, Submodule.coe_subtype, coe_subbasis_apply]
  exact hb (φ i) (u : V) hu fun r hr ↦ subbasis_inner_eq_zero_of_lt b φ horth hr

private lemma exists_eq_and_forall_lt_exists_lt_perm_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {g : Fin n → α} (hg : Monotone g) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ j : Fin n, g (σ j) = g j) (i : Fin n) :
    ∃ i₀ : Fin n, g i₀ = g i ∧ ∀ m < i₀, ∃ k < i, σ k = m := by
  let S : Finset (Fin n) := Finset.univ.filter fun m ↦ g m < g i
  have hS_lt : ∀ k ∈ S, k < i := fun k hk ↦
    lt_of_not_ge fun hik ↦ (Finset.mem_filter.mp hk).2.not_ge (hg hik)
  have hS_map : S.map σ.toEmbedding = S := by
    refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) (by simp)
    rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
    simp only [S, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rwa [hσ k]
  let T : Finset (Fin n) := Finset.univ.filter fun m ↦ g i ≤ g m
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
  let i₀ : Fin n := T.min' ⟨i, hiT⟩
  have hi₀_le : i₀ ≤ i := T.min'_le i hiT
  have hi₀_mem : i₀ ∈ T := T.min'_mem ⟨i, hiT⟩
  have hi₀_eq : g i₀ = g i := le_antisymm (hg hi₀_le) (Finset.mem_filter.mp hi₀_mem).2
  refine ⟨i₀, hi₀_eq, fun m hm ↦ ?_⟩
  have hm_not_T : m ∉ T := fun hmT ↦ hm.not_ge (T.min'_le m hmT)
  have hm_lt : g m < g i := by
    simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hm_not_T
  have hmS : m ∈ S.map σ.toEmbedding := by
    rw [hS_map]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_lt⟩
  rcases Finset.mem_map.mp hmS with ⟨k, hkS, hkm⟩
  exact ⟨k, hS_lt k hkS, hkm⟩

/-- Reindexing an $f$-minimal orthonormal basis `b` by `σ.symm` for a permutation
`σ : Equiv.Perm (Fin n)` satisfying `∀ i, f (b (σ i)) = f (b i)` preserves $f$-minimality. -/
theorem IsMinimalBasis.reindex_of_seminorm_eq {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hb : IsMinimalBasis b f) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i : Fin n, f (b (σ i)) = f (b i)) :
    IsMinimalBasis (b.reindex σ.symm) f := by
  intro i u hu horth
  obtain ⟨i₀, hi₀_eq, hi₀_prev⟩ := exists_eq_and_forall_lt_exists_lt_perm_eq hb.monotone hσ i
  have hbi : f ((b.reindex σ.symm) i) = f (b i₀) := by
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, hσ i]
    exact hi₀_eq.symm
  rw [hbi]
  refine hb i₀ u hu fun m hm ↦ ?_
  obtain ⟨k, hk, rfl⟩ := hi₀_prev m hm
  simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_symm] using horth k hk

/-- Reindexing an $f$-maximal orthonormal basis `b` by `σ.symm` for a permutation
`σ : Equiv.Perm (Fin n)` satisfying `∀ i, f (b (σ i)) = f (b i)` preserves $f$-maximality. -/
theorem IsMaximalBasis.reindex_of_seminorm_eq {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i : Fin n, f (b (σ i)) = f (b i)) :
    IsMaximalBasis (b.reindex σ.symm) f := by
  intro i u hu horth
  have hσ' : ∀ j : Fin n, OrderDual.toDual (f (b (σ j))) = OrderDual.toDual (f (b j)) :=
    fun j ↦ congrArg OrderDual.toDual (hσ j)
  obtain ⟨i₀, hi₀_eq, hi₀_prev⟩ :=
    exists_eq_and_forall_lt_exists_lt_perm_eq hb.antitone.dual_right hσ' i
  have hbi : f ((b.reindex σ.symm) i) = f (b i₀) := by
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, hσ i]
    exact (congrArg OrderDual.ofDual hi₀_eq).symm
  rw [hbi]
  refine hb i₀ u hu fun m hm ↦ ?_
  obtain ⟨k, hk, rfl⟩ := hi₀_prev m hm
  simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_symm] using horth k hk

end ExtremalDefs

/-! ### 3. Existence of minimal and maximal orthonormal bases in finite dimension -/

section Existence

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private noncomputable def consOrthogonal {n : ℕ} [FiniteDimensional 𝕜 V]
    (hn : Module.finrank 𝕜 V = n + 1) {v₀ : V} (hv₀ : ‖v₀‖ = 1)
    (b' : OrthonormalBasis (Fin n) 𝕜 (𝕜 ∙ v₀)ᗮ) : OrthonormalBasis (Fin (n + 1)) 𝕜 V :=
  let v : Fin (n + 1) → V := Fin.cons v₀ fun j ↦ (b' j : V)
  have hon : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [v, inner_self_eq_norm_sq_to_K, hv₀]
    · simp [v, Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b' j').2,
        (Fin.succ_ne_zero j').symm]
    · have h0 : ⟪v₀, (b' i' : V)⟫_𝕜 = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b' i').2
      have h0' : ⟪(b' i' : V), v₀⟫_𝕜 = 0 := by rw [← inner_conj_symm, h0, map_zero]
      simp [v, h0', Fin.succ_ne_zero i']
    · simpa [v] using orthonormal_iff_ite.1 b'.orthonormal i' j'
  OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])).ge

private lemma consOrthogonal_zero {n : ℕ} [FiniteDimensional 𝕜 V]
    (hn : Module.finrank 𝕜 V = n + 1) {v₀ : V} (hv₀ : ‖v₀‖ = 1)
    (b' : OrthonormalBasis (Fin n) 𝕜 (𝕜 ∙ v₀)ᗮ) :
    consOrthogonal hn hv₀ b' 0 = v₀ := by
  rw [consOrthogonal, OrthonormalBasis.coe_mk]
  rfl

private lemma consOrthogonal_succ {n : ℕ} [FiniteDimensional 𝕜 V]
    (hn : Module.finrank 𝕜 V = n + 1) {v₀ : V} (hv₀ : ‖v₀‖ = 1)
    (b' : OrthonormalBasis (Fin n) 𝕜 (𝕜 ∙ v₀)ᗮ) (j : Fin n) :
    consOrthogonal hn hv₀ b' j.succ = (b' j : V) := by
  rw [consOrthogonal, OrthonormalBasis.coe_mk]
  rfl

/-- Every finite-dimensional inner product space `V` of dimension `n` admits an $f$-minimal
orthonormal basis indexed by `Fin n` for any `𝕜`-seminorm `f`. -/
theorem exists_isMinimalBasis_of_finrank_eq [FiniteDimensional 𝕜 V] (f : Seminorm 𝕜 V) {n : ℕ}
    (hn : Module.finrank 𝕜 V = n) :
    ∃ b : OrthonormalBasis (Fin n) 𝕜 V, IsMinimalBasis b f := by
  induction n generalizing V with
  | zero =>
    let b₀ : OrthonormalBasis (Fin 0) 𝕜 V := (stdOrthonormalBasis 𝕜 V).reindex (finCongr hn)
    exact ⟨b₀, isMinimalBasis_fin_zero b₀ f⟩
  | succ n ih =>
    have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
    have : ProperSpace V := FiniteDimensional.proper 𝕜 V
    have hne : (Metric.sphere (0 : V) 1).Nonempty :=
      ⟨stdOrthonormalBasis 𝕜 V ⟨0, by omega⟩, by simp⟩
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn hne f.continuous_of_finiteDimensional.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
    have : Fact (Module.finrank 𝕜 V = n + 1) := ⟨hn⟩
    have hfinW : Module.finrank 𝕜 (𝕜 ∙ v₀)ᗮ = n :=
      Submodule.finrank_orthogonal_span_singleton hv₀_ne
    obtain ⟨b', hb'⟩ := ih (f.comp (𝕜 ∙ v₀)ᗮ.subtype) hfinW
    let b := consOrthogonal hn hv₀_norm b'
    have hb0 : b 0 = v₀ := consOrthogonal_zero hn hv₀_norm b'
    have hbs : ∀ j : Fin n, b j.succ = (b' j : V) := consOrthogonal_succ hn hv₀_norm b'
    refine ⟨b, (isMinimalBasis_succ_iff b f).mpr ⟨hb0 ▸ hv₀_min, ?_⟩⟩
    intro j u hu horth
    let u' : (𝕜 ∙ v₀)ᗮ := ⟨(u : V), hb0 ▸ u.2⟩
    have hres := hb' j u' hu fun k hk ↦ by
      have hk_eq : (b' k : V) = (tailOrthogonal b k : V) := by
        rw [coe_tailOrthogonal_apply, hbs]
      simpa only [Submodule.coe_inner, hk_eq] using horth k hk
    simpa only [Seminorm.comp_apply, Submodule.coe_subtype, coe_tailOrthogonal_apply, hbs]
      using hres

/-- Every finite-dimensional inner product space `V` of dimension `n` admits an $f$-maximal
orthonormal basis indexed by `Fin n` for any `𝕜`-seminorm `f`. -/
theorem exists_isMaximalBasis_of_finrank_eq [FiniteDimensional 𝕜 V] (f : Seminorm 𝕜 V) {n : ℕ}
    (hn : Module.finrank 𝕜 V = n) :
    ∃ b : OrthonormalBasis (Fin n) 𝕜 V, IsMaximalBasis b f := by
  induction n generalizing V with
  | zero =>
    let b₀ : OrthonormalBasis (Fin 0) 𝕜 V := (stdOrthonormalBasis 𝕜 V).reindex (finCongr hn)
    exact ⟨b₀, isMaximalBasis_fin_zero b₀ f⟩
  | succ n ih =>
    have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
    have : ProperSpace V := FiniteDimensional.proper 𝕜 V
    have hne : (Metric.sphere (0 : V) 1).Nonempty :=
      ⟨stdOrthonormalBasis 𝕜 V ⟨0, by omega⟩, by simp⟩
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMaxOn hne f.continuous_of_finiteDimensional.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
    have : Fact (Module.finrank 𝕜 V = n + 1) := ⟨hn⟩
    have hfinW : Module.finrank 𝕜 (𝕜 ∙ v₀)ᗮ = n :=
      Submodule.finrank_orthogonal_span_singleton hv₀_ne
    obtain ⟨b', hb'⟩ := ih (f.comp (𝕜 ∙ v₀)ᗮ.subtype) hfinW
    let b := consOrthogonal hn hv₀_norm b'
    have hb0 : b 0 = v₀ := consOrthogonal_zero hn hv₀_norm b'
    have hbs : ∀ j : Fin n, b j.succ = (b' j : V) := consOrthogonal_succ hn hv₀_norm b'
    refine ⟨b, (isMaximalBasis_succ_iff b f).mpr ⟨hb0 ▸ hv₀_max, ?_⟩⟩
    intro j u hu horth
    let u' : (𝕜 ∙ v₀)ᗮ := ⟨(u : V), hb0 ▸ u.2⟩
    have hres := hb' j u' hu fun k hk ↦ by
      have hk_eq : (b' k : V) = (tailOrthogonal b k : V) := by
        rw [coe_tailOrthogonal_apply, hbs]
      simpa only [Submodule.coe_inner, hk_eq] using horth k hk
    simpa only [Seminorm.comp_apply, Submodule.coe_subtype, coe_tailOrthogonal_apply, hbs]
      using hres

/-- Every finite-dimensional inner product space `V` admits an $f$-minimal orthonormal basis
indexed by `Fin (Module.finrank 𝕜 V)` for any `𝕜`-seminorm `f`. -/
theorem exists_isMinimalBasis [FiniteDimensional 𝕜 V] (f : Seminorm 𝕜 V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V, IsMinimalBasis b f :=
  exists_isMinimalBasis_of_finrank_eq f rfl

/-- Every finite-dimensional inner product space `V` admits an $f$-maximal orthonormal basis
indexed by `Fin (Module.finrank 𝕜 V)` for any `𝕜`-seminorm `f`. -/
theorem exists_isMaximalBasis [FiniteDimensional 𝕜 V] (f : Seminorm 𝕜 V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V, IsMaximalBasis b f :=
  exists_isMaximalBasis_of_finrank_eq f rfl

end Existence

end Papers.arxiv_2303_03210
