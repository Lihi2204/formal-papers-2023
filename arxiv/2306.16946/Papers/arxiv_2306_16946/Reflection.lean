module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "On exterior powers of
   reflection representations", arXiv:2306.16946, https://arxiv.org/abs/2306.16946, DOI:
   https://doi.org/10.1017/S0004972723000965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Generalized Reflections and Reflection Hyperplanes

This module formalizes Section 2 of Hongsheng Hu,
*On exterior powers of reflection representations* (`arXiv:2306.16946`):

1. `IsGeneralizedReflection`: a linear endomorphism `s : Module.End F V` is a *(generalized)
   reflection* if it is diagonalizable (`⨆ μ : F, s.eigenspace μ = ⊤`) and
   `Module.finrank F (LinearMap.range (s - LinearMap.id)) = 1`.
2. `reflectionHyperplane`: the reflection hyperplane `H_s := LinearMap.ker (s - LinearMap.id)`.
3. `IsReflectionVector`: a nonzero vector `α ∈ LinearMap.range (s - LinearMap.id)`.
4. Spectral decomposition (`exists_reflectionEigenvalue`, `isCompl_reflectionHyperplane_span`,
   `finrank_reflectionHyperplane_add_one`, `reflectionEigenvalue_ne_zero`): every reflection vector
   is an eigenvector for a unique eigenvalue `λ_s ≠ 1` (nonzero when `s` is invertible), and
   `V = H_s ⊕ F · α_s`.
5. `lem_refl`: transvection-like rank-one representation `s v = v + f v • α_s` for a nonzero
   linear functional `f : Module.Dual F V`.

## Main declarations

- `Papers.arxiv_2306_16946.IsGeneralizedReflection`
- `Papers.arxiv_2306_16946.reflectionHyperplane`
- `Papers.arxiv_2306_16946.IsReflectionVector`
- `Papers.arxiv_2306_16946.exists_reflectionVector`
- `Papers.arxiv_2306_16946.exists_reflectionEigenvalue`
- `Papers.arxiv_2306_16946.isCompl_reflectionHyperplane_span`
- `Papers.arxiv_2306_16946.finrank_reflectionHyperplane_add_one`
- `Papers.arxiv_2306_16946.reflectionEigenvalue_ne_zero`
- `Papers.arxiv_2306_16946.lem_refl`

## Source correspondence

- `exterior-powers.tex`:
  - `\label{def-refl}`: `IsGeneralizedReflection`, `reflectionHyperplane`, `IsReflectionVector`,
    `exists_reflectionEigenvalue`, `reflectionEigenvalue_ne_zero`.
  - `\label{lem-refl}`: `lem_refl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_16946

section Definitions

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A linear endomorphism `s : Module.End F V` is a *(generalized) reflection* if it is
diagonalizable (`⨆ μ : F, s.eigenspace μ = ⊤`) and `im(s - Id_V)` has dimension `1`. -/
def IsGeneralizedReflection (s : Module.End F V) : Prop :=
  (⨆ μ : F, s.eigenspace μ = ⊤) ∧ Module.finrank F (LinearMap.range (s - LinearMap.id)) = 1

/-- Unfolding equation for `IsGeneralizedReflection`. -/
theorem isGeneralizedReflection_def (s : Module.End F V) :
    IsGeneralizedReflection s ↔
      (⨆ μ : F, s.eigenspace μ = ⊤) ∧ Module.finrank F (LinearMap.range (s - LinearMap.id)) = 1 :=
  Iff.rfl

/-- The *reflection hyperplane* `H_s := ker(s - Id_V)` of an endomorphism `s`. -/
def reflectionHyperplane (s : Module.End F V) : Submodule F V :=
  LinearMap.ker (s - LinearMap.id)

/-- Unfolding equation for `reflectionHyperplane`. -/
theorem reflectionHyperplane_def (s : Module.End F V) :
    reflectionHyperplane s = LinearMap.ker (s - LinearMap.id) :=
  rfl

/-- A vector belongs to `reflectionHyperplane s` if and only if it is fixed by `s`. -/
@[simp, grind =]
theorem mem_reflectionHyperplane_iff {s : Module.End F V} {v : V} :
    v ∈ reflectionHyperplane s ↔ s v = v := by
  simp [reflectionHyperplane, sub_eq_zero]

/-- The reflection hyperplane coincides with the fixed submodule of `s`. -/
theorem reflectionHyperplane_eq_fixedSubmodule (s : Module.End F V) :
    reflectionHyperplane s = s.fixedSubmodule := by
  ext v
  simp

/-- A nonzero vector `α ∈ im(s - Id_V)` is a *reflection vector* of `s`. -/
def IsReflectionVector (s : Module.End F V) (α : V) : Prop :=
  α ∈ LinearMap.range (s - LinearMap.id) ∧ α ≠ 0

/-- Unfolding equation for `IsReflectionVector`. -/
theorem isReflectionVector_def (s : Module.End F V) (α : V) :
    IsReflectionVector s α ↔ α ∈ LinearMap.range (s - LinearMap.id) ∧ α ≠ 0 :=
  Iff.rfl

end Definitions

section Properties

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Every generalized reflection has at least one reflection vector. -/
theorem exists_reflectionVector {s : Module.End F V} (hs : IsGeneralizedReflection s) :
    ∃ α : V, IsReflectionVector s α := by
  have hnt : Nontrivial (LinearMap.range (s - LinearMap.id)) :=
    Module.nontrivial_of_finrank_eq_succ hs.2
  obtain ⟨⟨α, hα⟩, hne⟩ := exists_ne (0 : LinearMap.range (s - LinearMap.id))
  exact ⟨α, hα, fun h0 ↦ hne (Subtype.ext h0)⟩

/-- For `μ ≠ 1`, `s.eigenspace μ ≤ LinearMap.range (s - LinearMap.id)`. -/
private theorem eigenspace_le_range_sub_id (s : Module.End F V) {μ : F} (hμ : μ ≠ 1) :
    s.eigenspace μ ≤ LinearMap.range (s - LinearMap.id) := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx
  refine ⟨(μ - 1)⁻¹ • x, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, hx]
  have h1 : μ • x - x = (μ - 1) • x := by module
  rw [h1, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hμ), one_smul]

/-- **Spectral characterization of reflection vectors**: if `s` is a generalized reflection,
there is a unique scalar `λ_s ≠ 1` such that `im(s - Id_V) = s.eigenspace λ_s`; in particular,
every reflection vector `α` satisfies `s α = λ_s • α`. -/
theorem exists_reflectionEigenvalue [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) :
    ∃ lam : F, lam ≠ 1 ∧ LinearMap.range (s - LinearMap.id) = s.eigenspace lam ∧
      ∀ α, IsReflectionVector s α → s α = lam • α := by
  have hne_top : s.eigenspace 1 ≠ ⊤ := by
    intro htop
    have h1 : LinearMap.range (s - LinearMap.id) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext v
      have hv : v ∈ s.eigenspace 1 := htop ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff, one_smul] at hv
      simp [hv]
    have hfin := hs.2
    rw [h1, finrank_bot] at hfin
    exact zero_ne_one hfin
  have hex_lam : ∃ lam : F, lam ≠ 1 ∧ s.eigenspace lam ≠ ⊥ := by
    by_contra! hall
    have hsup : ⨆ μ : F, s.eigenspace μ ≤ s.eigenspace 1 := by
      refine iSup_le fun μ ↦ ?_
      by_cases hμ : μ = 1
      · subst hμ; exact le_rfl
      · rw [hall μ hμ]; exact bot_le
    exact hne_top (top_le_iff.mp (hs.1.symm.trans_le hsup))
  obtain ⟨lam, hlam1, hlam_ne⟩ := hex_lam
  have hle : s.eigenspace lam ≤ LinearMap.range (s - LinearMap.id) :=
    eigenspace_le_range_sub_id s hlam1
  have hnt : Nontrivial (s.eigenspace lam) := Submodule.nontrivial_iff_ne_bot.mpr hlam_ne
  have hpos : 0 < Module.finrank F (s.eigenspace lam) := Module.finrank_pos
  have hle_fin : Module.finrank F (s.eigenspace lam) ≤
      Module.finrank F (LinearMap.range (s - LinearMap.id)) :=
    Submodule.finrank_mono hle
  have hrange_fin : Module.finrank F (LinearMap.range (s - LinearMap.id)) = 1 := hs.2
  have heq_fin : Module.finrank F (s.eigenspace lam) =
      Module.finrank F (LinearMap.range (s - LinearMap.id)) := by
    omega
  have heq : LinearMap.range (s - LinearMap.id) = s.eigenspace lam :=
    (Submodule.eq_of_le_of_finrank_eq hle heq_fin).symm
  refine ⟨lam, hlam1, heq, fun α hα ↦ ?_⟩
  have hmem : α ∈ s.eigenspace lam := heq ▸ hα.1
  exact Module.End.mem_eigenspace_iff.mp hmem

/-- If `s` is an invertible generalized reflection and `s α = lam • α` for a reflection vector `α`,
then `lam ≠ 0`. -/
theorem reflectionEigenvalue_ne_zero {s : Module.End F V} (hs_inj : Function.Injective s)
    {α : V} (hα : IsReflectionVector s α) {lam : F} (hlam : s α = lam • α) :
    lam ≠ 0 := by
  rintro rfl
  rw [zero_smul] at hlam
  exact hα.2 (hs_inj (hlam.trans (map_zero s).symm))

/-- For any reflection vector `α` of a generalized reflection `s`, `im(s - Id_V) = F · α`. -/
theorem range_sub_id_eq_span_singleton [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α) :
    LinearMap.range (s - LinearMap.id) = F ∙ α := by
  have hle : F ∙ α ≤ LinearMap.range (s - LinearMap.id) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hα.1)
  have hfin : Module.finrank F (F ∙ α) = Module.finrank F (LinearMap.range (s - LinearMap.id)) := by
    rw [finrank_span_singleton hα.2, hs.2]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- **Direct-sum decomposition `V = H_s ⊕ F · α_s`**: the reflection hyperplane and the span of a
reflection vector are complementary subspaces of `V`. -/
theorem isCompl_reflectionHyperplane_span [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α) :
    IsCompl (reflectionHyperplane s) (F ∙ α) := by
  obtain ⟨lam, hlam1, heq, _⟩ := exists_reflectionEigenvalue hs
  have hspan : F ∙ α = s.eigenspace lam :=
    (range_sub_id_eq_span_singleton hs hα).symm.trans heq
  rw [hspan]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, mem_reflectionHyperplane_iff, Module.End.mem_eigenspace_iff,
      Submodule.mem_bot]
    refine ⟨fun ⟨hv1, hvlam⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    have hsub : (lam - 1) • v = 0 := by
      calc (lam - 1) • v = lam • v - v := by module
        _ = s v - v := by rw [hvlam]
        _ = 0 := sub_eq_zero.mpr hv1
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam1)
  · rw [codisjoint_iff, eq_top_iff, ← hs.1]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ1 : μ = 1
    · subst hμ1
      intro v hv
      have hv1 : s v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv
      exact Submodule.mem_sup_left (mem_reflectionHyperplane_iff.mpr hv1)
    · by_cases hμlam : μ = lam
      · subst hμlam
        exact le_sup_right
      · intro v hv
        have hv_range : v ∈ LinearMap.range (s - LinearMap.id) :=
          eigenspace_le_range_sub_id s hμ1 hv
        rw [heq] at hv_range
        rw [Module.End.mem_eigenspace_iff] at hv hv_range
        have hsub : (μ - lam) • v = 0 := by
          calc (μ - lam) • v = μ • v - lam • v := by module
            _ = s v - s v := by rw [← hv, ← hv_range]
            _ = 0 := sub_self _
        have hv0 : v = 0 := (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμlam)
        simp [hv0]

/-- The reflection hyperplane has codimension `1`: `dim H_s + 1 = dim V`. -/
theorem finrank_reflectionHyperplane_add_one [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) :
    Module.finrank F (reflectionHyperplane s) + 1 = Module.finrank F V := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (s - LinearMap.id)
  rw [hs.2, add_comm] at hsum
  exact hsum

/-- **Lemma 2.2 (`\ref{lem-refl}`)**: if `s` is a generalized reflection on `V` with reflection
vector `α`, then there exists a nonzero linear functional `f : Module.Dual F V` such that
`s v = v + f v • α` for all `v ∈ V`. -/
theorem lem_refl [FiniteDimensional F V] {s : Module.End F V}
    (hs : IsGeneralizedReflection s) {α : V} (hα : IsReflectionVector s α) :
    ∃ f : Module.Dual F V, f ≠ 0 ∧ ∀ v : V, s v = v + f v • α := by
  have hrange : LinearMap.range (s - LinearMap.id) = F ∙ α :=
    range_sub_id_eq_span_singleton hs hα
  let cod : V →ₗ[F] (F ∙ α) :=
    (s - LinearMap.id).codRestrict (F ∙ α) fun v ↦ hrange ▸ LinearMap.mem_range_self _ v
  let equivSpan : F ≃ₗ[F] (F ∙ α) :=
    LinearEquiv.toSpanNonzeroSingleton F V α hα.2
  let f : Module.Dual F V := equivSpan.symm.toLinearMap.comp cod
  have hf_apply (v : V) : f v • α = s v - v := by
    have h1 : equivSpan (f v) = cod v := equivSpan.apply_symm_apply (cod v)
    have h2 : (equivSpan (f v) : V) = (cod v : V) := congrArg Subtype.val h1
    simpa [equivSpan, cod] using h2
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hzero : s - LinearMap.id = 0 := by
      ext v
      have h := hf_apply v
      rw [hf0, LinearMap.zero_apply, zero_smul] at h
      exact h.symm
    have hfin := hs.2
    rw [hzero, LinearMap.range_zero, finrank_bot] at hfin
    exact zero_ne_one hfin
  refine ⟨f, hf_ne, fun v ↦ ?_⟩
  have h := hf_apply v
  exact eq_add_of_sub_eq' h.symm

end Properties

end Papers.arxiv_2306_16946
