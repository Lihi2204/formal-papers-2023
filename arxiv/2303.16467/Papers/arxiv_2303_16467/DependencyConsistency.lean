module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"A complex analogue of the Goodman-Pollack-Wenger theorem",
arXiv:2303.16467 (arXiv:2303.16467v2), https://arxiv.org/abs/2303.16467.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex Dependency-Consistency and Carathéodory Subfamily Reduction

This module formalizes the definition of complex *dependency-consistency* between a finite family
`𝓕` of subsets of `ℂ^d` (`EuclideanSpace ℂ (Fin d)`) and a subset `P ⊆ ℂ^k`
(`EuclideanSpace ℂ (Fin k)`), together with its bounded-cardinality variant and the Carathéodory
reduction showing that for families of nonempty sets it suffices to test subfamilies of cardinality
at most `2 * k + 3`, following Section 3 of Daniel McGinnis,
*A complex analogue of the Goodman-Pollack-Wenger theorem* (`arXiv:2303.16467v2`).

## Main declarations

- `Papers.arxiv_2303_16467.IsDependencyConsistent`: complex dependency-consistency of a finite
  family `𝓕` of subsets of `ℂ^d` with a target set `P ⊆ ℂ^k`.
- `Papers.arxiv_2303_16467.isDependencyConsistent_def`,
  `Papers.arxiv_2303_16467.isDependencyConsistent_iff`: unfolding API for
  `IsDependencyConsistent`.
- `Papers.arxiv_2303_16467.IsDependencyConsistent.mono_right`: monotonicity of
  `IsDependencyConsistent` in the target set `P`.
- `Papers.arxiv_2303_16467.isDependencyConsistent_empty`,
  `Papers.arxiv_2303_16467.exists_isDependencyConsistent_empty`: vacuous dependency-consistency
  of the empty family.
- `Papers.arxiv_2303_16467.exists_isDependencyConsistent_iff`: existence of a target set
  `P ⊆ ℂ^k` is equivalent to dependency-consistency with `Set.univ`.
- `Papers.arxiv_2303_16467.isDependencyConsistent_of_exists_mem`,
  `Papers.arxiv_2303_16467.not_isDependencyConsistent_pair_singleton`: positive (common-point
  family) and negative (two distinct singletons vs. a singleton target) benchmark witnesses for
  `IsDependencyConsistent`.
- `Papers.arxiv_2303_16467.IsBoundedDependencyConsistent`: variant of `IsDependencyConsistent`
  restricting affine dependences to subfamilies `𝓕' ⊆ 𝓕` with `𝓕'.card ≤ m`.
- `Papers.arxiv_2303_16467.isBoundedDependencyConsistent_def`,
  `Papers.arxiv_2303_16467.isBoundedDependencyConsistent_iff`,
  `Papers.arxiv_2303_16467.IsBoundedDependencyConsistent.mono_right`,
  `Papers.arxiv_2303_16467.IsBoundedDependencyConsistent.anti_left`,
  `Papers.arxiv_2303_16467.isBoundedDependencyConsistent_empty`,
  `Papers.arxiv_2303_16467.exists_isBoundedDependencyConsistent_iff`,
  `Papers.arxiv_2303_16467.IsDependencyConsistent.isBoundedDependencyConsistent`: complete API
  for `IsBoundedDependencyConsistent`.
- `Papers.arxiv_2303_16467.isDependencyConsistent_iff_card_le_two_mul_add_three`: for finite
  families of nonempty subsets of `ℂ^d`, `IsDependencyConsistent 𝓕 P` is equivalent to
  `IsBoundedDependencyConsistent (2 * k + 3) 𝓕 P`.

## Source correspondence

- Definition 3.1 (`main.tex`, lines 168–178,
  `arXiv:2303.16467v2`): `Papers.arxiv_2303_16467.IsDependencyConsistent`.
- Remark 3.2 (`main.tex`, lines 180–187, `arXiv:2303.16467v2`):
  `Papers.arxiv_2303_16467.IsBoundedDependencyConsistent`,
  `Papers.arxiv_2303_16467.isDependencyConsistent_iff_card_le_two_mul_add_three`.

## Formalization Notes

None (in this module; see `README.md#formalization-notes` for the compactness, nonemptiness,
and dimension hypotheses in Theorem 3.4).
-/

public section

namespace Papers.arxiv_2303_16467

/-- A finite family `𝓕` of subsets of `ℂ^d` (`EuclideanSpace ℂ (Fin d)`) is
*dependency-consistent* with a subset `P ⊆ ℂ^k` (`EuclideanSpace ℂ (Fin k)`) if there exists a
map `φ : ↥𝓕 → EuclideanSpace ℂ (Fin k)` landing in `P` such that every nontrivial complex affine
dependence `∑ F ∈ 𝓕', a F = 0`, `∑ F ∈ 𝓕', a F • φ F = 0` (`∃ F ∈ 𝓕', a F ≠ 0`) on a subfamily
`𝓕' ⊆ 𝓕` lifts via nonnegative real rescalings `r F ≥ 0` and points `p F ∈ F` to a nontrivial
complex affine dependence `∑ F ∈ 𝓕', (r F : ℂ) * a F = 0`,
`∑ F ∈ 𝓕', ((r F : ℂ) * a F) • p F = 0` with `∃ F ∈ 𝓕', (r F : ℂ) * a F ≠ 0`. -/
def IsDependencyConsistent {d k : ℕ}
    (𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d))))
    (P : Set (EuclideanSpace ℂ (Fin k))) : Prop :=
  ∃ φ : ↥𝓕 → EuclideanSpace ℂ (Fin k), (∀ F, φ F ∈ P) ∧
    ∀ (𝓕' : Finset ↥𝓕) (a : ↥𝓕 → ℂ),
      (∃ F ∈ 𝓕', a F ≠ 0) →
      ∑ F ∈ 𝓕', a F = 0 →
      ∑ F ∈ 𝓕', a F • φ F = 0 →
      ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → EuclideanSpace ℂ (Fin d)),
        (∀ F ∈ 𝓕', 0 ≤ r F) ∧
        (∀ F ∈ 𝓕', p F ∈ (F : Set (EuclideanSpace ℂ (Fin d)))) ∧
        (∃ F ∈ 𝓕', (r F : ℂ) * a F ≠ 0) ∧
        ∑ F ∈ 𝓕', (r F : ℂ) * a F = 0 ∧
        ∑ F ∈ 𝓕', ((r F : ℂ) * a F) • p F = 0

theorem isDependencyConsistent_def {d k : ℕ}
    (𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d))))
    (P : Set (EuclideanSpace ℂ (Fin k))) :
    IsDependencyConsistent 𝓕 P =
      ∃ φ : ↥𝓕 → EuclideanSpace ℂ (Fin k), (∀ F, φ F ∈ P) ∧
        ∀ (𝓕' : Finset ↥𝓕) (a : ↥𝓕 → ℂ),
          (∃ F ∈ 𝓕', a F ≠ 0) →
          ∑ F ∈ 𝓕', a F = 0 →
          ∑ F ∈ 𝓕', a F • φ F = 0 →
          ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → EuclideanSpace ℂ (Fin d)),
            (∀ F ∈ 𝓕', 0 ≤ r F) ∧
            (∀ F ∈ 𝓕', p F ∈ (F : Set (EuclideanSpace ℂ (Fin d)))) ∧
            (∃ F ∈ 𝓕', (r F : ℂ) * a F ≠ 0) ∧
            ∑ F ∈ 𝓕', (r F : ℂ) * a F = 0 ∧
            ∑ F ∈ 𝓕', ((r F : ℂ) * a F) • p F = 0 := by
  rfl

theorem isDependencyConsistent_iff {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    {P : Set (EuclideanSpace ℂ (Fin k))} :
    IsDependencyConsistent 𝓕 P ↔
      ∃ φ : ↥𝓕 → EuclideanSpace ℂ (Fin k), (∀ F, φ F ∈ P) ∧
        ∀ (𝓕' : Finset ↥𝓕) (a : ↥𝓕 → ℂ),
          (∃ F ∈ 𝓕', a F ≠ 0) →
          ∑ F ∈ 𝓕', a F = 0 →
          ∑ F ∈ 𝓕', a F • φ F = 0 →
          ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → EuclideanSpace ℂ (Fin d)),
            (∀ F ∈ 𝓕', 0 ≤ r F) ∧
            (∀ F ∈ 𝓕', p F ∈ (F : Set (EuclideanSpace ℂ (Fin d)))) ∧
            (∃ F ∈ 𝓕', (r F : ℂ) * a F ≠ 0) ∧
            ∑ F ∈ 𝓕', (r F : ℂ) * a F = 0 ∧
            ∑ F ∈ 𝓕', ((r F : ℂ) * a F) • p F = 0 :=
  Iff.rfl

/-- Dependency-consistency is monotone in the target set `P`. -/
theorem IsDependencyConsistent.mono_right {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    {P Q : Set (EuclideanSpace ℂ (Fin k))}
    (hPQ : P ⊆ Q) (h : IsDependencyConsistent 𝓕 P) :
    IsDependencyConsistent 𝓕 Q := by
  rcases h with ⟨φ, hφP, hφ⟩
  exact ⟨φ, fun F ↦ hPQ (hφP F), hφ⟩

@[simp, grind =]
theorem exists_isDependencyConsistent_iff {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))} :
    (∃ P : Set (EuclideanSpace ℂ (Fin k)), IsDependencyConsistent 𝓕 P) ↔
      IsDependencyConsistent 𝓕 (Set.univ : Set (EuclideanSpace ℂ (Fin k))) :=
  ⟨fun ⟨_, hP⟩ ↦ hP.mono_right (Set.subset_univ _), fun h ↦ ⟨Set.univ, h⟩⟩

/-- The empty family of subsets of `ℂ^d` is dependency-consistent with every subset `P ⊆ ℂ^k`. -/
@[simp]
theorem isDependencyConsistent_empty {d k : ℕ}
    {P : Set (EuclideanSpace ℂ (Fin k))} :
    IsDependencyConsistent (∅ : Finset (Set (EuclideanSpace ℂ (Fin d)))) P :=
  ⟨fun F ↦ False.elim (Finset.notMem_empty F.1 F.2),
    fun F ↦ False.elim (Finset.notMem_empty F.1 F.2),
    fun _ _ ⟨F, _⟩ ↦ False.elim (Finset.notMem_empty F.1 F.2)⟩

/-- The empty family of subsets of `ℂ^d` is dependency-consistent with some subset `P ⊆ ℂ^k`. -/
theorem exists_isDependencyConsistent_empty {d k : ℕ} :
    ∃ P : Set (EuclideanSpace ℂ (Fin k)),
      IsDependencyConsistent (∅ : Finset (Set (EuclideanSpace ℂ (Fin d)))) P :=
  ⟨Set.univ, isDependencyConsistent_empty⟩

/-- Any finite family `𝓕` of subsets of `ℂ^d` sharing a common point `x₀ ∈ ⋂ F ∈ 𝓕, F` is
dependency-consistent with every nonempty target set `P ⊆ ℂ^k`. -/
theorem isDependencyConsistent_of_exists_mem {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    {P : Set (EuclideanSpace ℂ (Fin k))}
    (h𝓕 : ∃ x₀, ∀ F ∈ 𝓕, x₀ ∈ F) (hP : P.Nonempty) :
    IsDependencyConsistent 𝓕 P := by
  rcases h𝓕 with ⟨x₀, hx₀⟩
  rcases hP with ⟨y₀, hy₀⟩
  refine ⟨fun _ ↦ y₀, fun _ ↦ hy₀, fun 𝓕' a ha_ne ha_sum _ ↦ ?_⟩
  refine ⟨fun _ ↦ 1, fun _ ↦ x₀, fun _ _ ↦ zero_le_one, fun F _ ↦ hx₀ F.1 F.2, ?_, ?_, ?_⟩
  · simpa using ha_ne
  · simpa using ha_sum
  · simp [← Finset.sum_smul, ha_sum]

/-- Two distinct singleton subsets `{x₁}` and `{x₂}` (`x₁ ≠ x₂`) of `ℂ^d` are not
dependency-consistent with any singleton target `{y₀} ⊆ ℂ^k`. -/
theorem not_isDependencyConsistent_pair_singleton {d k : ℕ}
    {x₁ x₂ : EuclideanSpace ℂ (Fin d)} (hx : x₁ ≠ x₂)
    {y₀ : EuclideanSpace ℂ (Fin k)} :
    ¬ IsDependencyConsistent ({({x₁} : Set (EuclideanSpace ℂ (Fin d))), {x₂}} :
        Finset (Set (EuclideanSpace ℂ (Fin d)))) {y₀} := by
  classical
  rintro ⟨φ, hφP, hφ⟩
  let 𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d))) := {{x₁}, {x₂}}
  have hne_set : ({x₁} : Set (EuclideanSpace ℂ (Fin d))) ≠ {x₂} := by
    intro h
    exact hx (Set.singleton_eq_singleton_iff.mp h)
  let F₁ : ↥𝓕 := ⟨{x₁}, by simp [𝓕]⟩
  let F₂ : ↥𝓕 := ⟨{x₂}, by simp [𝓕]⟩
  have hF₁₂ : F₁ ≠ F₂ := fun h ↦ hne_set (congrArg Subtype.val h)
  let a : ↥𝓕 → ℂ := fun F ↦ if F = F₁ then 1 else -1
  have ha_ne : ∃ F ∈ ({F₁, F₂} : Finset ↥𝓕), a F ≠ 0 :=
    ⟨F₁, by simp, by simp [a]⟩
  have ha_sum : ∑ F ∈ ({F₁, F₂} : Finset ↥𝓕), a F = 0 := by
    simp [Finset.sum_pair hF₁₂, a, hF₁₂.symm]
  have ha_comb : ∑ F ∈ ({F₁, F₂} : Finset ↥𝓕), a F • φ F = 0 := by
    have hφ₁ : φ F₁ = y₀ := hφP F₁
    have hφ₂ : φ F₂ = y₀ := hφP F₂
    simp [Finset.sum_pair hF₁₂, a, hF₁₂.symm, hφ₁, hφ₂]
  obtain ⟨r, p, hr_nonneg, hp_mem, hr_ne, hr_sum, hr_comb⟩ :=
    hφ {F₁, F₂} a ha_ne ha_sum ha_comb
  have hp₁ : p F₁ = x₁ := hp_mem F₁ (by simp)
  have hp₂ : p F₂ = x₂ := hp_mem F₂ (by simp)
  rw [Finset.sum_pair hF₁₂] at hr_sum hr_comb
  simp only [a, ↓reduceIte, ite_eq_right hF₁₂.symm, mul_one, mul_neg_one] at hr_sum hr_comb
  have hr_eq : (r F₁ : ℂ) = (r F₂ : ℂ) := add_eq_zero_iff_eq_neg.mp hr_sum |>.trans (neg_neg _)
  have hr₁_ne : (r F₁ : ℂ) ≠ 0 := by
    rcases hr_ne with ⟨F, hF, hF_ne⟩
    rcases Finset.mem_insert.mp hF with rfl | hF₂
    · simpa [a] using hF_ne
    · rw [Finset.mem_singleton.mp hF₂] at hF_ne
      rw [hr_eq]
      intro h0
      exact hF_ne (by simp [a, hF₁₂.symm, h0])
  rw [hp₁, hp₂, ← hr_eq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hr_comb
  rcases smul_eq_zero.mp hr_comb with h0 | hsub
  · exact hr₁_ne h0
  · exact hx (sub_eq_zero.mp hsub)

/-- Bounded-cardinality variant of `Papers.arxiv_2303_16467.IsDependencyConsistent`: a finite
family `𝓕` of subsets of `ℂ^d` (`EuclideanSpace ℂ (Fin d)`) is *`m`-bounded
dependency-consistent* with a subset `P ⊆ ℂ^k` (`EuclideanSpace ℂ (Fin k)`) if there exists a map
`φ : ↥𝓕 → EuclideanSpace ℂ (Fin k)` landing in `P` such that every nontrivial complex affine
dependence on a subfamily `𝓕' ⊆ 𝓕` of cardinality `𝓕'.card ≤ m` lifts via nonnegative real
rescalings `r F ≥ 0` and points `p F ∈ F` to a nontrivial complex affine dependence. -/
def IsBoundedDependencyConsistent {d k : ℕ} (m : ℕ)
    (𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d))))
    (P : Set (EuclideanSpace ℂ (Fin k))) : Prop :=
  ∃ φ : ↥𝓕 → EuclideanSpace ℂ (Fin k), (∀ F, φ F ∈ P) ∧
    ∀ (𝓕' : Finset ↥𝓕) (a : ↥𝓕 → ℂ),
      𝓕'.card ≤ m →
      (∃ F ∈ 𝓕', a F ≠ 0) →
      ∑ F ∈ 𝓕', a F = 0 →
      ∑ F ∈ 𝓕', a F • φ F = 0 →
      ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → EuclideanSpace ℂ (Fin d)),
        (∀ F ∈ 𝓕', 0 ≤ r F) ∧
        (∀ F ∈ 𝓕', p F ∈ (F : Set (EuclideanSpace ℂ (Fin d)))) ∧
        (∃ F ∈ 𝓕', (r F : ℂ) * a F ≠ 0) ∧
        ∑ F ∈ 𝓕', (r F : ℂ) * a F = 0 ∧
        ∑ F ∈ 𝓕', ((r F : ℂ) * a F) • p F = 0

theorem isBoundedDependencyConsistent_def {d k : ℕ} (m : ℕ)
    (𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d))))
    (P : Set (EuclideanSpace ℂ (Fin k))) :
    IsBoundedDependencyConsistent m 𝓕 P =
      ∃ φ : ↥𝓕 → EuclideanSpace ℂ (Fin k), (∀ F, φ F ∈ P) ∧
        ∀ (𝓕' : Finset ↥𝓕) (a : ↥𝓕 → ℂ),
          𝓕'.card ≤ m →
          (∃ F ∈ 𝓕', a F ≠ 0) →
          ∑ F ∈ 𝓕', a F = 0 →
          ∑ F ∈ 𝓕', a F • φ F = 0 →
          ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → EuclideanSpace ℂ (Fin d)),
            (∀ F ∈ 𝓕', 0 ≤ r F) ∧
            (∀ F ∈ 𝓕', p F ∈ (F : Set (EuclideanSpace ℂ (Fin d)))) ∧
            (∃ F ∈ 𝓕', (r F : ℂ) * a F ≠ 0) ∧
            ∑ F ∈ 𝓕', (r F : ℂ) * a F = 0 ∧
            ∑ F ∈ 𝓕', ((r F : ℂ) * a F) • p F = 0 := by
  rfl

theorem isBoundedDependencyConsistent_iff {d k : ℕ} {m : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    {P : Set (EuclideanSpace ℂ (Fin k))} :
    IsBoundedDependencyConsistent m 𝓕 P ↔
      ∃ φ : ↥𝓕 → EuclideanSpace ℂ (Fin k), (∀ F, φ F ∈ P) ∧
        ∀ (𝓕' : Finset ↥𝓕) (a : ↥𝓕 → ℂ),
          𝓕'.card ≤ m →
          (∃ F ∈ 𝓕', a F ≠ 0) →
          ∑ F ∈ 𝓕', a F = 0 →
          ∑ F ∈ 𝓕', a F • φ F = 0 →
          ∃ (r : ↥𝓕 → ℝ) (p : ↥𝓕 → EuclideanSpace ℂ (Fin d)),
            (∀ F ∈ 𝓕', 0 ≤ r F) ∧
            (∀ F ∈ 𝓕', p F ∈ (F : Set (EuclideanSpace ℂ (Fin d)))) ∧
            (∃ F ∈ 𝓕', (r F : ℂ) * a F ≠ 0) ∧
            ∑ F ∈ 𝓕', (r F : ℂ) * a F = 0 ∧
            ∑ F ∈ 𝓕', ((r F : ℂ) * a F) • p F = 0 :=
  Iff.rfl

/-- Bounded dependency-consistency is monotone in the target set `P`. -/
theorem IsBoundedDependencyConsistent.mono_right {d k m : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    {P Q : Set (EuclideanSpace ℂ (Fin k))}
    (hPQ : P ⊆ Q) (h : IsBoundedDependencyConsistent m 𝓕 P) :
    IsBoundedDependencyConsistent m 𝓕 Q := by
  rcases h with ⟨φ, hφP, hφ⟩
  exact ⟨φ, fun F ↦ hPQ (hφP F), hφ⟩

/-- Bounded dependency-consistency is antitone in the cardinality bound `m`. -/
theorem IsBoundedDependencyConsistent.anti_left {d k m₁ m₂ : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    {P : Set (EuclideanSpace ℂ (Fin k))}
    (hm : m₁ ≤ m₂) (h : IsBoundedDependencyConsistent m₂ 𝓕 P) :
    IsBoundedDependencyConsistent m₁ 𝓕 P := by
  rcases h with ⟨φ, hφP, hφ⟩
  exact ⟨φ, hφP, fun 𝓕' a hcard ↦ hφ 𝓕' a (hcard.trans hm)⟩

@[simp, grind =]
theorem exists_isBoundedDependencyConsistent_iff {d k m : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))} :
    (∃ P : Set (EuclideanSpace ℂ (Fin k)), IsBoundedDependencyConsistent m 𝓕 P) ↔
      IsBoundedDependencyConsistent m 𝓕 (Set.univ : Set (EuclideanSpace ℂ (Fin k))) :=
  ⟨fun ⟨_, hP⟩ ↦ hP.mono_right (Set.subset_univ _), fun h ↦ ⟨Set.univ, h⟩⟩

/-- The empty family of subsets of `ℂ^d` is `m`-bounded dependency-consistent with every subset
`P ⊆ ℂ^k`. -/
@[simp]
theorem isBoundedDependencyConsistent_empty {d k m : ℕ}
    {P : Set (EuclideanSpace ℂ (Fin k))} :
    IsBoundedDependencyConsistent m (∅ : Finset (Set (EuclideanSpace ℂ (Fin d)))) P :=
  ⟨fun F ↦ False.elim (Finset.notMem_empty F.1 F.2),
    fun F ↦ False.elim (Finset.notMem_empty F.1 F.2),
    fun _ _ _ ⟨F, _⟩ ↦ False.elim (Finset.notMem_empty F.1 F.2)⟩

/-- Unbounded dependency-consistency implies `m`-bounded dependency-consistency for every `m`. -/
theorem IsDependencyConsistent.isBoundedDependencyConsistent {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    {P : Set (EuclideanSpace ℂ (Fin k))}
    (h : IsDependencyConsistent 𝓕 P) (m : ℕ) :
    IsBoundedDependencyConsistent m 𝓕 P := by
  rcases h with ⟨φ, hφP, hφ⟩
  exact ⟨φ, hφP, fun 𝓕' a _ ↦ hφ 𝓕' a⟩

private lemma finrank_real_euclideanSpace_prod_complex (k : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin k) × ℂ) = 2 * k + 2 := by
  rw [Module.finrank_prod, finrank_real_of_complex, finrank_euclideanSpace_fin,
    Complex.finrank_real_complex]

private lemma zero_mem_convexHull_image_of_sum_eq_zero {α E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset α} (hs : s.Nonempty) {v : α → E} (hv : ∑ x ∈ s, v x = 0) :
    (0 : E) ∈ convexHull ℝ (v '' (s : Set α)) := by
  have hcm : s.centerMass (fun _ ↦ (1 : ℝ)) v = 0 := by
    simp [Finset.centerMass, hv]
  rw [← hcm]
  refine s.centerMass_mem_convexHull (fun _ _ ↦ zero_le_one) ?_
    (fun x hx ↦ Set.mem_image_of_mem v hx)
  simpa using hs.card_pos

private lemma exists_subfamily_card_le_two_mul_add_three {α : Type*} {k : ℕ}
    (φ : α → EuclideanSpace ℂ (Fin k)) (𝓕' : Finset α) (a : α → ℂ)
    (ha_ne : ∃ F ∈ 𝓕', a F ≠ 0)
    (ha_sum : ∑ F ∈ 𝓕', a F = 0)
    (ha_comb : ∑ F ∈ 𝓕', a F • φ F = 0) :
    ∃ (𝓖 : Finset α) (s : α → ℝ),
      𝓖 ⊆ 𝓕' ∧
      𝓖.card ≤ 2 * k + 3 ∧
      (∀ F, 0 ≤ s F) ∧
      (∃ F ∈ 𝓖, (s F : ℂ) * a F ≠ 0) ∧
      ∑ F ∈ 𝓖, (s F : ℂ) * a F = 0 ∧
      ∑ F ∈ 𝓖, ((s F : ℂ) * a F) • φ F = 0 := by
  classical
  let 𝓕'₀ : Finset α := 𝓕'.filter (fun F ↦ a F ≠ 0)
  have h𝓕'₀_sub : 𝓕'₀ ⊆ 𝓕' := Finset.filter_subset _ _
  have h𝓕'₀_ne : 𝓕'₀.Nonempty := by
    rcases ha_ne with ⟨F₀, hF₀_mem, hF₀_ne⟩
    exact ⟨F₀, Finset.mem_filter.mpr ⟨hF₀_mem, hF₀_ne⟩⟩
  have ha_sum₀ : ∑ F ∈ 𝓕'₀, a F = 0 := by
    simpa [𝓕'₀, Finset.sum_filter_ne_zero] using ha_sum
  have ha_comb₀ : ∑ F ∈ 𝓕'₀, a F • φ F = 0 := by
    rw [Finset.sum_filter_of_ne]
    · exact ha_comb
    · intro F _ hne hzero
      apply hne
      rw [hzero, zero_smul]
  let v : α → EuclideanSpace ℂ (Fin k) × ℂ := fun F ↦ (a F • φ F, a F)
  have hv_sum : ∑ F ∈ 𝓕'₀, v F = 0 := by
    ext <;> simp [v, Prod.fst_sum, Prod.snd_sum, ha_comb₀, ha_sum₀]
  have h0_mem :
      (0 : EuclideanSpace ℂ (Fin k) × ℂ) ∈ convexHull ℝ (v '' (𝓕'₀ : Set α)) :=
    zero_mem_convexHull_image_of_sum_eq_zero h𝓕'₀_ne hv_sum
  obtain ⟨ι, hι, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hw_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  have hcard_ι : Fintype.card ι ≤ 2 * k + 3 := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
        hz_aff.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (EuclideanSpace ℂ (Fin k) × ℂ) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = 2 * k + 3 := by
        rw [finrank_real_euclideanSpace_prod_complex]
  have hι_ne : Nonempty ι := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have hzero : (∑ i : ι, w i) = 0 := by simp
    linarith
  obtain ⟨i₀⟩ := hι_ne
  choose g hg_mem hg_eq using fun i : ι ↦ hz_sub (Set.mem_range_self i)
  let 𝓖 : Finset α := Finset.univ.image g
  let s : α → ℝ := fun F ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = F), w i
  have h𝓖_sub : 𝓖 ⊆ 𝓕' := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨i, _, rfl⟩
    exact h𝓕'₀_sub (hg_mem i)
  have h𝓖_card : 𝓖.card ≤ 2 * k + 3 := Finset.card_image_le.trans hcard_ι
  have hs_nonneg : ∀ F, 0 ≤ s F := fun F ↦ Finset.sum_nonneg fun i _ ↦ (hw_pos i).le
  have hs_pos_gi₀ : 0 < s (g i₀) :=
    Finset.sum_pos (fun i _ ↦ hw_pos i)
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have ha_gi₀_ne : a (g i₀) ≠ 0 := (Finset.mem_filter.mp (hg_mem i₀)).2
  have hg_maps : ∀ i ∈ (Finset.univ : Finset ι), g i ∈ 𝓖 :=
    fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i)
  have hw_v : ∑ i : ι, w i • v (g i) = 0 := by
    simpa [hg_eq] using hw_comb
  have hs_sum : ∑ F ∈ 𝓖, (s F : ℂ) * a F = 0 := by
    have h1 :
        ∑ F ∈ 𝓖, (s F : ℂ) * a F =
          ∑ F ∈ 𝓖, ∑ i ∈ Finset.univ.filter (fun i ↦ g i = F), (w i : ℂ) * a (g i) := by
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      simp only [s, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [h1, Finset.sum_fiberwise_of_maps_to hg_maps]
    have h2 := congrArg Prod.snd hw_v
    simpa [v, Prod.snd_sum, Complex.real_smul] using h2
  have hs_comb : ∑ F ∈ 𝓖, ((s F : ℂ) * a F) • φ F = 0 := by
    have h1 :
        ∑ F ∈ 𝓖, ((s F : ℂ) * a F) • φ F =
          ∑ F ∈ 𝓖, ∑ i ∈ Finset.univ.filter (fun i ↦ g i = F), w i • (a (g i) • φ (g i)) := by
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [mul_smul, Complex.coe_smul]
      simp only [s, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [h1, Finset.sum_fiberwise_of_maps_to hg_maps]
    have h2 := congrArg Prod.fst hw_v
    simpa [v, Prod.fst_sum] using h2
  refine ⟨𝓖, s, h𝓖_sub, h𝓖_card, hs_nonneg, ?_, hs_sum, hs_comb⟩
  exact ⟨g i₀, Finset.mem_image_of_mem g (Finset.mem_univ i₀),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos_gi₀.ne') ha_gi₀_ne⟩

/-- For a finite family `𝓕` of nonempty subsets of `ℂ^d` (`EuclideanSpace ℂ (Fin d)`) and any
target subset `P ⊆ ℂ^k` (`EuclideanSpace ℂ (Fin k)`), complex dependency-consistency is equivalent
to `(2 * k + 3)`-bounded dependency-consistency, since every nontrivial complex affine dependence in
`ℂ^k × ℂ ≅ ℝ^(2k + 2)` reduces by Carathéodory's theorem to a positive real combination of at most
`2 * k + 3` terms. -/
theorem isDependencyConsistent_iff_card_le_two_mul_add_three {d k : ℕ}
    {𝓕 : Finset (Set (EuclideanSpace ℂ (Fin d)))}
    (h𝓕_ne : ∀ F ∈ 𝓕, F.Nonempty)
    {P : Set (EuclideanSpace ℂ (Fin k))} :
    IsDependencyConsistent 𝓕 P ↔ IsBoundedDependencyConsistent (2 * k + 3) 𝓕 P := by
  constructor
  · exact fun h ↦ h.isBoundedDependencyConsistent (2 * k + 3)
  · rintro ⟨φ, hφP, hφ⟩
    refine ⟨φ, hφP, fun 𝓕' a ha_ne ha_sum ha_comb ↦ ?_⟩
    classical
    obtain ⟨𝓖, s, h𝓖_sub, h𝓖_card, hs_nonneg, hs_ne, hs_sum, hs_comb⟩ :=
      exists_subfamily_card_le_two_mul_add_three φ 𝓕' a ha_ne ha_sum ha_comb
    obtain ⟨r₀, p₀, hr₀_nonneg, hp₀_mem, hr₀_ne, hr₀_sum, hr₀_comb⟩ :=
      hφ 𝓖 (fun F ↦ (s F : ℂ) * a F) h𝓖_card hs_ne hs_sum hs_comb
    let r : ↥𝓕 → ℝ := fun F ↦ if F ∈ 𝓖 then r₀ F * s F else 0
    let p : ↥𝓕 → EuclideanSpace ℂ (Fin d) :=
      fun F ↦ if F ∈ 𝓖 then p₀ F else (h𝓕_ne F.1 F.2).some
    refine ⟨r, p, ?_, ?_, ?_, ?_, ?_⟩
    · intro F _
      by_cases hF : F ∈ 𝓖
      · simp [r, hF, mul_nonneg (hr₀_nonneg F hF) (hs_nonneg F)]
      · simp [r, hF]
    · intro F _
      by_cases hF : F ∈ 𝓖
      · simpa [p, hF] using hp₀_mem F hF
      · simpa [p, hF] using (h𝓕_ne F.1 F.2).some_mem
    · rcases hr₀_ne with ⟨F₁, hF₁_𝓖, hF₁_ne⟩
      refine ⟨F₁, h𝓖_sub hF₁_𝓖, ?_⟩
      simpa [r, hF₁_𝓖, mul_assoc] using hF₁_ne
    · rw [← Finset.sum_subset h𝓖_sub]
      · refine (Finset.sum_congr rfl fun F hF ↦ ?_).trans hr₀_sum
        simp [r, hF, mul_assoc]
      · intro F _ hF
        simp [r, hF]
    · rw [← Finset.sum_subset h𝓖_sub]
      · refine (Finset.sum_congr rfl fun F hF ↦ ?_).trans hr₀_comb
        simp [r, p, hF, mul_assoc]
      · intro F _ hF
        simp [r, hF]

end Papers.arxiv_2303_16467
