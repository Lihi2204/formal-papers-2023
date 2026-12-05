module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Extending the primal-dual
   2-approximation algorithm beyond uncrossable set families", arXiv:2307.08270,
   https://arxiv.org/abs/2307.08270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2307_08270.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Combinations of Semi-Uncrossable Set Families, Examples 1–4, and Table 1

Formalizes Theorem 2, Examples 1–4, Observation (B), and the full sharpness
classification in Table 1 of Zeev Nutov, "Extending the primal-dual
2-approximation algorithm beyond uncrossable set families" (`arXiv:2307.08270`).

## Main results

- `isSemiUncrossable_union_of_monotone` and `isSemiUncrossable_union_of_proper_disjointness`
  (`theorem_comb`, Theorem `\label{t:comb}`): if `𝒜, ℬ` are semi-uncrossable, then `𝒜 ∪ ℬ` is
  semi-uncrossable when `𝒜` is monotone or when `𝒜` is proper and `ℬ` is disjointness compliable.
- `isUncrossable_union_of_monotone` (Observation (B)): if `𝒜, ℬ` are both monotone, then
  `𝒜 ∪ ℬ` is monotone and hence always uncrossable (clarifying the `(m, m)` entry in Table 1).
- `isUncrossable_union_of_proper`: if `𝒜, ℬ` are both proper, then `𝒜 ∪ ℬ` is proper and
  uncrossable.
- `example1_properties`, `example1_fin4`: Example 1 (semi-uncrossable, not uncrossable,
  symmetrization not semi-uncrossable).
- `example2_properties`, `example2_fin8`: Example 2 (`3`-CF ∪ Shortest `st`-Path is
  semi-uncrossable but not uncrossable).
- `example3_fin4`, `example4_fin4`: Examples 3 and 4 showing sharpness of Theorem `\label{t:comb}`.
-/

public section

namespace Papers.arxiv_2307_08270

section TheoremComb

variable {V : Type*}

private lemma semiUncrossable_pair_mono [DecidableEq V] {ℱ₁ ℱ₂ : Finset (Finset V)}
    (hsub : ℱ₁ ⊆ ℱ₂) {A B : Finset V}
    (h : (A ∩ B ∈ ℱ₁ ∧ (A ∪ B ∈ ℱ₁ ∨ A \ B ∈ ℱ₁ ∨ B \ A ∈ ℱ₁)) ∨
      (A \ B ∈ ℱ₁ ∧ B \ A ∈ ℱ₁)) :
    (A ∩ B ∈ ℱ₂ ∧ (A ∪ B ∈ ℱ₂ ∨ A \ B ∈ ℱ₂ ∨ B \ A ∈ ℱ₂)) ∨
      (A \ B ∈ ℱ₂ ∧ B \ A ∈ ℱ₂) := by
  rcases h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hsub h1, Or.inl (hsub h2)⟩
  · exact Or.inl ⟨hsub h1, Or.inr (Or.inl (hsub h2))⟩
  · exact Or.inl ⟨hsub h1, Or.inr (Or.inr (hsub h2))⟩
  · exact Or.inr ⟨hsub h1, hsub h2⟩

private lemma semiUncrossable_pair_symm [DecidableEq V] {ℱ : Finset (Finset V)} {A B : Finset V}
    (h : (A ∩ B ∈ ℱ ∧ (A ∪ B ∈ ℱ ∨ A \ B ∈ ℱ ∨ B \ A ∈ ℱ)) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ)) :
    (B ∩ A ∈ ℱ ∧ (B ∪ A ∈ ℱ ∨ B \ A ∈ ℱ ∨ A \ B ∈ ℱ)) ∨ (B \ A ∈ ℱ ∧ A \ B ∈ ℱ) := by
  rw [Finset.inter_comm, Finset.union_comm]
  tauto

private lemma semiUncrossable_pair_of_trivial [DecidableEq V] {ℱ : Finset (Finset V)}
    {A B : Finset V} (hA : A ∈ ℱ) (hB : B ∈ ℱ)
    (htriv : ¬ ((A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty)) :
    (A ∩ B ∈ ℱ ∧ (A ∪ B ∈ ℱ ∨ A \ B ∈ ℱ ∨ B \ A ∈ ℱ)) ∨ (A \ B ∈ ℱ ∧ B \ A ∈ ℱ) := by
  by_cases hAB : A ⊆ B
  · exact Or.inl ⟨by rwa [Finset.inter_eq_left.mpr hAB],
      Or.inl (by rwa [Finset.union_eq_right.mpr hAB])⟩
  · by_cases hBA : B ⊆ A
    · exact Or.inl ⟨by rwa [Finset.inter_eq_right.mpr hBA],
        Or.inl (by rwa [Finset.union_eq_left.mpr hBA])⟩
    · have h1 : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr hAB
      have h2 : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hBA
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        intro hne
        exact htriv ⟨hne, h1, h2⟩
      exact Or.inr ⟨by rwa [Finset.sdiff_eq_self_of_disjoint hdisj],
        by rwa [Finset.sdiff_eq_self_of_disjoint hdisj.symm]⟩

/-- Theorem `\label{t:comb}`(i) (`arXiv:2307.08270`, Section 1 and Section 2): the union of a
monotone family `𝒜` and a semi-uncrossable family `ℬ` is semi-uncrossable. -/
theorem isSemiUncrossable_union_of_monotone [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (h𝒜 : IsSemiUncrossable 𝒜) (hℬ : IsSemiUncrossable ℬ) (hmon : IsMonotone 𝒜) :
    IsSemiUncrossable (𝒜 ∪ ℬ) := by
  rw [isSemiUncrossable_iff] at h𝒜 hℬ ⊢
  rw [isMonotone_iff] at hmon
  have hcross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ,
      (A ∩ B ∈ 𝒜 ∪ ℬ ∧ (A ∪ B ∈ 𝒜 ∪ ℬ ∨ A \ B ∈ 𝒜 ∪ ℬ ∨ B \ A ∈ 𝒜 ∪ ℬ)) ∨
      (A \ B ∈ 𝒜 ∪ ℬ ∧ B \ A ∈ 𝒜 ∪ ℬ) := by
    intro A hA B hB
    by_cases htriv : (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty
    · obtain ⟨hne_inter, hne_AB, _⟩ := htriv
      have h1 : A ∩ B ∈ 𝒜 := hmon A hA (A ∩ B) hne_inter Finset.inter_subset_left
      have h2 : A \ B ∈ 𝒜 := hmon A hA (A \ B) hne_AB Finset.sdiff_subset
      exact Or.inl ⟨Finset.mem_union_left ℬ h1, Or.inr (Or.inl (Finset.mem_union_left ℬ h2))⟩
    · exact semiUncrossable_pair_of_trivial (Finset.mem_union_left ℬ hA)
        (Finset.mem_union_right 𝒜 hB) htriv
  intro A hA B hB
  rcases Finset.mem_union.mp hA with hA' | hA' <;> rcases Finset.mem_union.mp hB with hB' | hB'
  · exact semiUncrossable_pair_mono Finset.subset_union_left (h𝒜 A hA' B hB')
  · exact hcross A hA' B hB'
  · exact semiUncrossable_pair_symm (hcross B hB' A hA')
  · exact semiUncrossable_pair_mono Finset.subset_union_right (hℬ A hA' B hB')

/-- Theorem `\label{t:comb}`(ii) (`arXiv:2307.08270`, Section 1 and Section 2): the union of a
proper family `𝒜` and a semi-uncrossable disjointness-compliable family `ℬ` is
semi-uncrossable. -/
theorem isSemiUncrossable_union_of_proper_disjointness [Fintype V] [DecidableEq V]
    {𝒜 ℬ : Finset (Finset V)} (h𝒜 : IsSemiUncrossable 𝒜) (hℬ : IsSemiUncrossable ℬ)
    (hprop : IsProper 𝒜) (hdisjℬ : IsDisjointnessCompliable ℬ) :
    IsSemiUncrossable (𝒜 ∪ ℬ) := by
  rw [isSemiUncrossable_iff] at h𝒜 hℬ ⊢
  rw [isProper_iff, isSymmetric_iff, isDisjointnessCompliable_iff] at hprop
  rw [isDisjointnessCompliable_iff] at hdisjℬ
  rcases hprop with ⟨hsym𝒜, hdisj𝒜⟩
  have hcross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ,
      (A ∩ B ∈ 𝒜 ∪ ℬ ∧ (A ∪ B ∈ 𝒜 ∪ ℬ ∨ A \ B ∈ 𝒜 ∪ ℬ ∨ B \ A ∈ 𝒜 ∪ ℬ)) ∨
      (A \ B ∈ 𝒜 ∪ ℬ ∧ B \ A ∈ 𝒜 ∪ ℬ) := by
    intro A hA B hB
    by_cases htriv : (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty
    · obtain ⟨hne_inter, _, hne_BA⟩ := htriv
      have ha : A ∩ B ∈ 𝒜 ∨ A \ B ∈ 𝒜 := by
        simpa [Finset.sdiff_inter_self_left] using
          hdisj𝒜 A hA (A ∩ B) hne_inter Finset.inter_subset_left
      have hb : B \ A ∈ 𝒜 ∨ A ∪ B ∈ 𝒜 := by
        have hsub : B \ A ⊆ Aᶜ := fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        have h' := hdisj𝒜 Aᶜ (hsym𝒜 A hA) (B \ A) hne_BA hsub
        have heq : Aᶜ \ (B \ A) = (A ∪ B)ᶜ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]; tauto
        rw [heq] at h'
        exact h'.imp_right fun hc ↦ by simpa [compl_compl] using hsym𝒜 _ hc
      have hc : A ∩ B ∈ ℬ ∨ B \ A ∈ ℬ := by
        simpa [Finset.sdiff_inter_self_right] using
          hdisjℬ B hB (A ∩ B) hne_inter Finset.inter_subset_right
      rcases hc with hc1 | hc2
      · rcases hb with hb1 | hb2
        · exact Or.inl ⟨Finset.mem_union_right 𝒜 hc1,
            Or.inr (Or.inr (Finset.mem_union_left ℬ hb1))⟩
        · exact Or.inl ⟨Finset.mem_union_right 𝒜 hc1,
            Or.inl (Finset.mem_union_left ℬ hb2)⟩
      · rcases ha with ha1 | ha2
        · exact Or.inl ⟨Finset.mem_union_left ℬ ha1,
            Or.inr (Or.inr (Finset.mem_union_right 𝒜 hc2))⟩
        · exact Or.inr ⟨Finset.mem_union_left ℬ ha2, Finset.mem_union_right 𝒜 hc2⟩
    · exact semiUncrossable_pair_of_trivial (Finset.mem_union_left ℬ hA)
        (Finset.mem_union_right 𝒜 hB) htriv
  intro A hA B hB
  rcases Finset.mem_union.mp hA with hA' | hA' <;> rcases Finset.mem_union.mp hB with hB' | hB'
  · exact semiUncrossable_pair_mono Finset.subset_union_left (h𝒜 A hA' B hB')
  · exact hcross A hA' B hB'
  · exact semiUncrossable_pair_symm (hcross B hB' A hA')
  · exact semiUncrossable_pair_mono Finset.subset_union_right (hℬ A hA' B hB')

/-- **Theorem `\label{t:comb}`** (`arXiv:2307.08270`, Section 1): let `𝒜, ℬ` be semi-uncrossable
set families over a ground set `V`. Then `𝒜 ∪ ℬ` is semi-uncrossable if (i) `𝒜` is monotone, or
(ii) `𝒜` is proper and `ℬ` is disjointness compliable. -/
theorem theorem_comb [Fintype V] [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (h𝒜 : IsSemiUncrossable 𝒜) (hℬ : IsSemiUncrossable ℬ)
    (hcase : IsMonotone 𝒜 ∨ (IsProper 𝒜 ∧ IsDisjointnessCompliable ℬ)) :
    IsSemiUncrossable (𝒜 ∪ ℬ) := by
  rcases hcase with hmon | ⟨hprop, hdisj⟩
  · exact isSemiUncrossable_union_of_monotone h𝒜 hℬ hmon
  · exact isSemiUncrossable_union_of_proper_disjointness h𝒜 hℬ hprop hdisj

/-- The union of two monotone families is monotone (`arXiv:2307.08270`, Observation (B)). -/
theorem isMonotone_union [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (h𝒜 : IsMonotone 𝒜) (hℬ : IsMonotone ℬ) : IsMonotone (𝒜 ∪ ℬ) := by
  rw [isMonotone_iff] at h𝒜 hℬ ⊢
  intro S hS S' hne hsub
  rcases Finset.mem_union.mp hS with hS' | hS'
  · exact Finset.mem_union_left ℬ (h𝒜 S hS' S' hne hsub)
  · exact Finset.mem_union_right 𝒜 (hℬ S hS' S' hne hsub)

/-- **Observation (B)** (`arXiv:2307.08270`, Section 2): the union of two monotone families is
always uncrossable. This also clarifies the `(m, m)` cell in Table 1, where
the union is unconditionally uncrossable rather than only semi-uncrossable. -/
theorem isUncrossable_union_of_monotone [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (h𝒜 : IsMonotone 𝒜) (hℬ : IsMonotone ℬ) : IsUncrossable (𝒜 ∪ ℬ) :=
  (isMonotone_union h𝒜 hℬ).isUncrossable

/-- The union of two symmetric families is symmetric. -/
theorem isSymmetric_union [Fintype V] [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (h𝒜 : IsSymmetric 𝒜) (hℬ : IsSymmetric ℬ) : IsSymmetric (𝒜 ∪ ℬ) := by
  rw [isSymmetric_iff] at h𝒜 hℬ ⊢
  intro S hS
  rcases Finset.mem_union.mp hS with hS' | hS'
  · exact Finset.mem_union_left ℬ (h𝒜 S hS')
  · exact Finset.mem_union_right 𝒜 (hℬ S hS')

/-- The union of two disjointness-compliable families is disjointness compliable. -/
theorem isDisjointnessCompliable_union [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (h𝒜 : IsDisjointnessCompliable 𝒜) (hℬ : IsDisjointnessCompliable ℬ) :
    IsDisjointnessCompliable (𝒜 ∪ ℬ) := by
  rw [isDisjointnessCompliable_iff] at h𝒜 hℬ ⊢
  intro S hS S' hne hsub
  rcases Finset.mem_union.mp hS with hS' | hS'
  · exact (h𝒜 S hS' S' hne hsub).imp (Finset.mem_union_left ℬ) (Finset.mem_union_left ℬ)
  · exact (hℬ S hS' S' hne hsub).imp (Finset.mem_union_right 𝒜) (Finset.mem_union_right 𝒜)

/-- The union of two proper families is proper. -/
theorem isProper_union [Fintype V] [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (h𝒜 : IsProper 𝒜) (hℬ : IsProper ℬ) : IsProper (𝒜 ∪ ℬ) := by
  rw [isProper_iff] at h𝒜 hℬ ⊢
  exact ⟨isSymmetric_union h𝒜.1 hℬ.1, isDisjointnessCompliable_union h𝒜.2 hℬ.2⟩

/-- The union of two proper families is always uncrossable (`arXiv:2307.08270`, Table 1). -/
theorem isUncrossable_union_of_proper [Fintype V] [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (h𝒜 : IsProper 𝒜) (hℬ : IsProper ℬ) : IsUncrossable (𝒜 ∪ ℬ) :=
  (isProper_union h𝒜 hℬ).isUncrossable

end TheoremComb

section Examples

variable {V : Type*}

/-- **Example 1** (`arXiv:2307.08270`, Section 1): for pairwise disjoint nonempty `X, Y` and
distinct `s, t ∉ X ∪ Y` partitioning `V`, the family `ℱ = {{s, t}, X ∪ {s}, {s}, {t}}` is
semi-uncrossable, not uncrossable, and its symmetrization `ℱ ∪ {Sᶜ : S ∈ ℱ}` is not
semi-uncrossable. -/
theorem example1_properties [Fintype V] [DecidableEq V] {X Y : Finset V} {s t : V}
    (hst : s ≠ t) (hXne : X.Nonempty) (hYne : Y.Nonempty) (hXY : Disjoint X Y)
    (hsX : s ∉ X) (htX : t ∉ X) (hsY : s ∉ Y) (htY : t ∉ Y)
    (hV : X ∪ Y ∪ ({s, t} : Finset V) = Finset.univ) :
    let A : Finset V := {s, t}
    let B : Finset V := X ∪ {s}
    let ℱ : Finset (Finset V) := {A, B, {s}, {t}}
    let ℱ_sym : Finset (Finset V) := ℱ ∪ ℱ.image (·ᶜ)
    IsSemiUncrossable ℱ ∧ ¬ IsUncrossable ℱ ∧ ¬ IsSemiUncrossable ℱ_sym := by
  intro A B ℱ ℱ_sym
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨y₀, hy₀⟩ := hYne
  have hx₀_ne_s : x₀ ≠ s := fun h ↦ hsX (h ▸ hx₀)
  have hx₀_ne_t : x₀ ≠ t := fun h ↦ htX (h ▸ hx₀)
  have hy₀_ne_s : y₀ ≠ s := fun h ↦ hsY (h ▸ hy₀)
  have hy₀_ne_t : y₀ ≠ t := fun h ↦ htY (h ▸ hy₀)
  have hy₀_notX : y₀ ∉ X := Finset.disjoint_right.mp hXY hy₀
  have hx₀_notY : x₀ ∉ Y := Finset.disjoint_left.mp hXY hx₀
  have hAB_inter : A ∩ B = {s} := by
    ext v
    simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hvX | hvs⟩
      · rfl
      · rfl
      · exact absurd hvX htX
      · exact absurd hvs hst.symm
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inr rfl⟩
  have hAB_sdiff : A \ B = {t} := by
    ext v
    simp only [A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · exact absurd (Or.inr rfl) hnot
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rintro (ht | heq)
      · exact htX ht
      · exact hst heq.symm
  have hBA_sdiff : B \ A = X := by
    ext v
    simp only [A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvX | rfl, hnot⟩
      · exact hvX
      · exact absurd (Or.inl rfl) hnot
    · intro hvX
      refine ⟨Or.inl hvX, ?_⟩
      rintro (rfl | rfl)
      · exact hsX hvX
      · exact htX hvX
  have hmemA : A ∈ ℱ := by simp [ℱ]
  have hmemB : B ∈ ℱ := by simp [ℱ]
  have hmems : ({s} : Finset V) ∈ ℱ := by simp [ℱ]
  have hmemt : ({t} : Finset V) ∈ ℱ := by simp [ℱ]
  have hsemi : IsSemiUncrossable ℱ := by
    rw [isSemiUncrossable_iff]
    intro S hS T hT
    have htriv : ∀ U ∈ ℱ, ∀ W ∈ ℱ, U ⊆ W ∨ W ⊆ U ∨ Disjoint U W →
        (U ∩ W ∈ ℱ ∧ (U ∪ W ∈ ℱ ∨ U \ W ∈ ℱ ∨ W \ U ∈ ℱ)) ∨ (U \ W ∈ ℱ ∧ W \ U ∈ ℱ) := by
      intro U hU W hW hlam
      apply semiUncrossable_pair_of_trivial hU hW
      rintro ⟨h1, h2, h3⟩
      rcases hlam with hUW | hWU | hdisj
      · exact (Finset.sdiff_eq_empty_iff_subset.mpr hUW) ▸ h2 |>.elim fun _ hx ↦
          Finset.notMem_empty _ hx
      · exact (Finset.sdiff_eq_empty_iff_subset.mpr hWU) ▸ h3 |>.elim fun _ hx ↦
          Finset.notMem_empty _ hx
      · exact (Finset.disjoint_iff_inter_eq_empty.mp hdisj) ▸ h1 |>.elim fun _ hx ↦
          Finset.notMem_empty _ hx
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hS hT
    rcases hS with rfl | rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl | rfl
    · exact htriv _ hmemA _ hmemA (Or.inl Finset.Subset.rfl)
    · exact Or.inl ⟨hAB_inter ▸ hmems, Or.inr (Or.inl (hAB_sdiff ▸ hmemt))⟩
    · exact htriv _ hmemA _ hmems (Or.inr (Or.inl (by simp [A])))
    · exact htriv _ hmemA _ hmemt (Or.inr (Or.inl (by simp [A])))
    · exact semiUncrossable_pair_symm (Or.inl ⟨hAB_inter ▸ hmems,
        Or.inr (Or.inl (hAB_sdiff ▸ hmemt))⟩)
    · exact htriv _ hmemB _ hmemB (Or.inl Finset.Subset.rfl)
    · exact htriv _ hmemB _ hmems (Or.inr (Or.inl (by simp [B])))
    · exact htriv _ hmemB _ hmemt (Or.inr (Or.inr (by
        rw [Finset.disjoint_singleton_right]
        simp [B, htX, hst.symm])))
    · exact htriv _ hmems _ hmemA (Or.inl (by simp [A]))
    · exact htriv _ hmems _ hmemB (Or.inl (by simp [B]))
    · exact htriv _ hmems _ hmems (Or.inl Finset.Subset.rfl)
    · exact htriv _ hmems _ hmemt (Or.inr (Or.inr (Finset.disjoint_singleton.mpr hst)))
    · exact htriv _ hmemt _ hmemA (Or.inl (by simp [A]))
    · exact htriv _ hmemt _ hmemB (Or.inr (Or.inr (by
        rw [Finset.disjoint_singleton_left]
        simp [B, htX, hst.symm])))
    · exact htriv _ hmemt _ hmems (Or.inr (Or.inr (Finset.disjoint_singleton.mpr hst.symm)))
    · exact htriv _ hmemt _ hmemt (Or.inl Finset.Subset.rfl)
  have hnot_unc : ¬ IsUncrossable ℱ := by
    rw [isUncrossable_iff]
    intro hunc
    rcases hunc A hmemA B hmemB with ⟨_, hunion⟩ | ⟨_, hsdiff⟩
    · simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hunion
      rcases hunion with h | h | h | h
      · have : x₀ ∈ A := h ▸ Finset.mem_union_right A (Finset.mem_union_left {s} hx₀)
        simp [A, hx₀_ne_s, hx₀_ne_t] at this
      · have : t ∈ B := h ▸ Finset.mem_union_left B (by simp [A])
        simp [B, htX, hst.symm] at this
      · have : t ∈ ({s} : Finset V) := h ▸ Finset.mem_union_left B (by simp [A])
        simp [hst.symm] at this
      · have : s ∈ ({t} : Finset V) := h ▸ Finset.mem_union_left B (by simp [A])
        simp [hst] at this
    · rw [hBA_sdiff] at hsdiff
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hsdiff
      rcases hsdiff with h | h | h | h
      · exact hsX (h ▸ (by simp [A] : s ∈ A))
      · exact hsX (h ▸ (by simp [B] : s ∈ B))
      · exact hsX (h ▸ Finset.mem_singleton_self s)
      · exact htX (h ▸ Finset.mem_singleton_self t)
  have hnot_sym : ¬ IsSemiUncrossable ℱ_sym := by
    rw [isSemiUncrossable_iff]
    intro hsemi_sym
    have hAc : Aᶜ ∈ ℱ_sym := Finset.mem_union_right ℱ (Finset.mem_image_of_mem _ hmemA)
    have hBc : Bᶜ ∈ ℱ_sym := Finset.mem_union_right ℱ (Finset.mem_image_of_mem _ hmemB)
    have hAc_inter_Bc : Aᶜ ∩ Bᶜ = Y := by
      ext v
      have hv_univ : v ∈ X ∪ Y ∪ ({s, t} : Finset V) := hV ▸ Finset.mem_univ v
      simp only [A, B, Finset.mem_inter, Finset.mem_compl, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hv_univ ⊢
      constructor
      · rintro ⟨h1, h2⟩
        rcases hv_univ with (hvX | hvY) | (rfl | rfl)
        · exact absurd (Or.inl hvX) h2
        · exact hvY
        · exact absurd (Or.inl rfl) h1
        · exact absurd (Or.inr rfl) h1
      · intro hvY
        refine ⟨?_, ?_⟩
        · rintro (rfl | rfl)
          · exact hsY hvY
          · exact htY hvY
        · rintro (hvX | rfl)
          · exact Finset.disjoint_left.mp hXY hvX hvY
          · exact hsY hvY
    have hAc_sdiff_Bc : Aᶜ \ Bᶜ = X := by
      ext v
      simp only [A, B, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_not]
      constructor
      · rintro ⟨h1, hvX | rfl⟩
        · exact hvX
        · exact absurd (Or.inl rfl) h1
      · intro hvX
        refine ⟨?_, Or.inl hvX⟩
        rintro (rfl | rfl)
        · exact hsX hvX
        · exact htX hvX
    have hY_not : Y ∉ ℱ_sym := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmem1 | hmem2
      · simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hmem1
        rcases hmem1 with h | h | h | h
        · exact hsY (h ▸ (by simp [A] : s ∈ A))
        · exact hsY (h ▸ (by simp [B] : s ∈ B))
        · exact hsY (h ▸ Finset.mem_singleton_self s)
        · exact htY (h ▸ Finset.mem_singleton_self t)
      · obtain ⟨S, hSℱ, hSc⟩ := Finset.mem_image.mp hmem2
        simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hSℱ
        rcases hSℱ with rfl | rfl | rfl | rfl
        · have hxAc : x₀ ∈ Aᶜ := by simp [A, hx₀_ne_s, hx₀_ne_t]
          exact hx₀_notY (hSc ▸ hxAc)
        · have htBc : t ∈ Bᶜ := by simp [B, htX, hst.symm]
          exact htY (hSc ▸ htBc)
        · have htsc : t ∈ ({s} : Finset V)ᶜ := by simp [hst.symm]
          exact htY (hSc ▸ htsc)
        · have hstc : s ∈ ({t} : Finset V)ᶜ := by simp [hst]
          exact hsY (hSc ▸ hstc)
    have hX_not : X ∉ ℱ_sym := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmem1 | hmem2
      · simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hmem1
        rcases hmem1 with h | h | h | h
        · exact hsX (h ▸ (by simp [A] : s ∈ A))
        · exact hsX (h ▸ (by simp [B] : s ∈ B))
        · exact hsX (h ▸ Finset.mem_singleton_self s)
        · exact htX (h ▸ Finset.mem_singleton_self t)
      · obtain ⟨S, hSℱ, hSc⟩ := Finset.mem_image.mp hmem2
        simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hSℱ
        rcases hSℱ with rfl | rfl | rfl | rfl
        · have hyAc : y₀ ∈ Aᶜ := by simp [A, hy₀_ne_s, hy₀_ne_t]
          exact hy₀_notX (hSc ▸ hyAc)
        · have hyBc : y₀ ∈ Bᶜ := by simp [B, hy₀_notX, hy₀_ne_s]
          exact hy₀_notX (hSc ▸ hyBc)
        · have hysc : y₀ ∈ ({s} : Finset V)ᶜ := by simp [hy₀_ne_s]
          exact hy₀_notX (hSc ▸ hysc)
        · have hytc : y₀ ∈ ({t} : Finset V)ᶜ := by simp [hy₀_ne_t]
          exact hy₀_notX (hSc ▸ hytc)
    rcases hsemi_sym Aᶜ hAc Bᶜ hBc with ⟨hinter, _⟩ | ⟨hsdiff, _⟩
    · exact hY_not (hAc_inter_Bc ▸ hinter)
    · exact hX_not (hAc_sdiff_Bc ▸ hsdiff)
  exact ⟨hsemi, hnot_unc, hnot_sym⟩

/-- Concrete `Fin 4` realization of Example 1 (`arXiv:2307.08270`, Section 1). -/
theorem example1_fin4 :
    let ℱ : Finset (Finset (Fin 4)) := {{0, 1}, {2, 0}, {0}, {1}}
    IsSemiUncrossable ℱ ∧ ¬ IsUncrossable ℱ ∧ ¬ IsSemiUncrossable (ℱ ∪ ℱ.image (·ᶜ)) := by
  have h := example1_properties (V := Fin 4) (X := {2}) (Y := {3}) (s := 0) (t := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact h

/-- **Example 2** (`arXiv:2307.08270`, Section 1): combining the monotone `3`-Constrained Forest
family `𝒜 = {S : 1 ≤ |S| ≤ 2}` and the proper Shortest `st`-Path family
`ℬ = {S : |S ∩ {s, t}| = 1}` yields a semi-uncrossable family that is not uncrossable whenever
there exists a subset `X` disjoint from `{s, t}` with `|X| ≥ 3`. -/
theorem example2_properties [Fintype V] [DecidableEq V] {X : Finset V} {s t : V}
    (hst : s ≠ t) (hX3 : 3 ≤ X.card) (hsX : s ∉ X) (htX : t ∉ X) :
    let 𝒜 : Finset (Finset V) := Finset.univ.filter fun S ↦ 1 ≤ S.card ∧ S.card ≤ 2
    let ℬ : Finset (Finset V) := Finset.univ.filter fun S ↦ (S ∩ {s, t}).card = 1
    IsMonotone 𝒜 ∧ IsProper ℬ ∧ IsSemiUncrossable (𝒜 ∪ ℬ) ∧ ¬ IsUncrossable (𝒜 ∪ ℬ) := by
  intro 𝒜 ℬ
  have hmon : IsMonotone 𝒜 := by
    rw [isMonotone_iff]
    intro S hS S' hne hsub
    have hS' := (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.one_le_card.mpr hne, (Finset.card_le_card hsub).trans hS'.2⟩
  have hsymℬ : IsSymmetric ℬ := by
    rw [isSymmetric_iff]
    intro S hS
    have hcard : (S ∩ {s, t}).card = 1 := (Finset.mem_filter.mp hS).2
    have htot : (S ∩ {s, t}).card + (Sᶜ ∩ {s, t}).card = ({s, t} : Finset V).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext v
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        tauto
      · exact Finset.disjoint_left.mpr fun v hv1 hv2 ↦
          (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).1) (Finset.mem_inter.mp hv1).1
    have hst_card : ({s, t} : Finset V).card = 2 := Finset.card_pair hst
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hdisjℬ : IsDisjointnessCompliable ℬ := by
    rw [isDisjointnessCompliable_iff_disjoint_union]
    intro S₁ S₂ hdisj hU
    have hcard : ((S₁ ∪ S₂) ∩ {s, t}).card = 1 := (Finset.mem_filter.mp hU).2
    rw [Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
      at hcard
    have hcases : (S₁ ∩ {s, t}).card = 1 ∨ (S₂ ∩ {s, t}).card = 1 := by omega
    exact hcases.imp (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hpropℬ : IsProper ℬ := isProper_iff.mpr ⟨hsymℬ, hdisjℬ⟩
  have hsemi : IsSemiUncrossable (𝒜 ∪ ℬ) :=
    isSemiUncrossable_union_of_monotone hmon.isUncrossable.isSemiUncrossable
      hpropℬ.isUncrossable.isSemiUncrossable hmon
  have hnot_unc : ¬ IsUncrossable (𝒜 ∪ ℬ) := by
    rw [isUncrossable_iff]
    intro hunc
    let A : Finset V := {s, t}
    let B : Finset V := X ∪ {s}
    have hA : A ∈ 𝒜 ∪ ℬ := Finset.mem_union_left ℬ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_pair hst]; omega,
        by rw [Finset.card_pair hst]⟩)
    have hB_inter : B ∩ {s, t} = {s} := by
      ext v
      simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvX | rfl, hvs | hvt⟩
        · exact absurd hvX (hvs ▸ hsX)
        · exact absurd hvX (hvt ▸ htX)
        · rfl
        · exact absurd hvt hst
      · rintro rfl
        exact ⟨Or.inr rfl, Or.inl rfl⟩
    have hB : B ∈ 𝒜 ∪ ℬ := Finset.mem_union_right 𝒜
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hB_inter, Finset.card_singleton]⟩)
    have hBA : B \ A = X := by
      ext v
      simp only [A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvX | rfl, hnot⟩
        · exact hvX
        · exact absurd (Or.inl rfl) hnot
      · intro hvX
        refine ⟨Or.inl hvX, ?_⟩
        rintro (rfl | rfl)
        · exact hsX hvX
        · exact htX hvX
    have hAB_union_card : 3 ≤ (A ∪ B).card :=
      hX3.trans (Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_right))
    have hAB_union_inter : (A ∪ B) ∩ {s, t} = {s, t} :=
      Finset.inter_eq_right.mpr Finset.subset_union_left
    have hX_inter : X ∩ {s, t} = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      intro hvX hst'
      rcases hst' with rfl | rfl
      · exact hsX hvX
      · exact htX hvX
    rcases hunc A hA B hB with ⟨_, hunion⟩ | ⟨_, hsdiff⟩
    · rcases Finset.mem_union.mp hunion with h1 | h2
      · have := (Finset.mem_filter.mp h1).2.2
        omega
      · have := (Finset.mem_filter.mp h2).2
        rw [hAB_union_inter, Finset.card_pair hst] at this
        omega
    · rw [hBA] at hsdiff
      rcases Finset.mem_union.mp hsdiff with h1 | h2
      · have := (Finset.mem_filter.mp h1).2.2
        omega
      · have := (Finset.mem_filter.mp h2).2
        rw [hX_inter, Finset.card_empty] at this
        omega
  exact ⟨hmon, hpropℬ, hsemi, hnot_unc⟩

/-- Concrete `Fin 8` realization of Example 2 (`arXiv:2307.08270`, Section 1). -/
theorem example2_fin8 :
    let 𝒜 : Finset (Finset (Fin 8)) := Finset.univ.filter fun S ↦ 1 ≤ S.card ∧ S.card ≤ 2
    let ℬ : Finset (Finset (Fin 8)) := Finset.univ.filter fun S ↦ (S ∩ {0, 1}).card = 1
    IsMonotone 𝒜 ∧ IsProper ℬ ∧ IsSemiUncrossable (𝒜 ∪ ℬ) ∧ ¬ IsUncrossable (𝒜 ∪ ℬ) :=
  example2_properties (V := Fin 8) (X := {2, 3, 4}) (s := 0) (t := 1)
    (by decide) (by decide) (by decide) (by decide)

/-- **Example 3** (`arXiv:2307.08270`, Section 1): two uncrossable disjointness-compliable
families whose union is not semi-uncrossable. -/
theorem example3_fin4 :
    let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}, {0}}
    let ℬ : Finset (Finset (Fin 4)) := {{0, 2}, {0}}
    IsUncrossable 𝒜 ∧ IsDisjointnessCompliable 𝒜 ∧
      IsUncrossable ℬ ∧ IsDisjointnessCompliable ℬ ∧
      ¬ IsSemiUncrossable (𝒜 ∪ ℬ) := by
  decide

/-- **Example 4** (`arXiv:2307.08270`, Section 1): a proper family and a symmetric uncrossable
family whose union is not semi-uncrossable. -/
theorem example4_fin4 :
    let 𝒜 : Finset (Finset (Fin 4)) := Finset.univ.filter fun S ↦ (S ∩ {2, 3}).card = 1
    let ℬ : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
    IsProper 𝒜 ∧ IsSymmetric ℬ ∧ IsUncrossable ℬ ∧ ¬ IsSemiUncrossable (𝒜 ∪ ℬ) := by
  decide

end Examples

section Table1

/-- Table 1 negative entries `(d, d)`: two disjointness-compliable
uncrossable families need not have a semi-uncrossable union. -/
theorem table1_disj_disj_not_semiUncrossable :
    ∃ 𝒜 ℬ : Finset (Finset (Fin 4)),
      IsUncrossable 𝒜 ∧ IsDisjointnessCompliable 𝒜 ∧
      IsUncrossable ℬ ∧ IsDisjointnessCompliable ℬ ∧
      ¬ IsSemiUncrossable (𝒜 ∪ ℬ) :=
  ⟨{{0, 1}, {0}}, {{0, 2}, {0}}, example3_fin4⟩

/-- Table 1 negative entries `(d, s)`, `(s, s)`, and `(s, d+s)`: a proper
family and a symmetric uncrossable family need not have a semi-uncrossable union. -/
theorem table1_proper_symm_not_semiUncrossable :
    ∃ 𝒜 ℬ : Finset (Finset (Fin 4)),
      IsProper 𝒜 ∧ IsSymmetric ℬ ∧ IsUncrossable ℬ ∧ ¬ IsSemiUncrossable (𝒜 ∪ ℬ) :=
  ⟨Finset.univ.filter fun S ↦ (S ∩ {2, 3}).card = 1, {{0, 1}, {2, 3}}, example4_fin4⟩

/-- Table 1 positive-only entries `(d, m)`, `(s, m)`, `(m, d+s)`, `(d, d+s)`:
a monotone family and a proper family have a semi-uncrossable union that need not be
uncrossable. -/
theorem table1_monotone_proper_not_uncrossable :
    ∃ 𝒜 ℬ : Finset (Finset (Fin 8)),
      IsMonotone 𝒜 ∧ IsProper ℬ ∧ IsSemiUncrossable (𝒜 ∪ ℬ) ∧ ¬ IsUncrossable (𝒜 ∪ ℬ) :=
  ⟨Finset.univ.filter fun S ↦ 1 ≤ S.card ∧ S.card ≤ 2,
    Finset.univ.filter fun S ↦ (S ∩ {0, 1}).card = 1, example2_fin8⟩

end Table1

end Papers.arxiv_2307_08270
