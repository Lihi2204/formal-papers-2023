module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_15520.GroupSpaces

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Brooks Quasimorphism Space, Linear Maps, Symmetrized Relations, and Brooks Basis Sets

The Brooks quasimorphism space `Br(F)`, its bounded kernel `K_Br(F) ∩ Br(F)`, the quotient space
`Br̂(F)`, the canonical linear maps `σ₁`, `σ₂`, `σ` and `Ĉ(F) →ₗ[𝕜] Br̂(F)`, the symmetry and
symmetrized extension relations `s_w`, `se_w`, Brooks basis sets `W_Br'`, `IsBrooksBasisSet`, and
bridges to `PaperLib`'s `Group.IsQuasimorphism` and `Memℓp`.

## Main declarations

- `Papers.arxiv_2306_15520.FreeGroup.brooksQuasi`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksQuasi_real_isQuasimorphism`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksSubmodule`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksSubmodule_real_le_quasimorphismSubmodule`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksQuasiFun`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksBasis`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksBoundedKernel`,
  `Papers.arxiv_2306_15520.FreeGroup.mem_brooksBoundedKernel_iff_memℓp`,
  `Papers.arxiv_2306_15520.FreeGroup.quotBrooks`,
  `Papers.arxiv_2306_15520.FreeGroup.quotBrooksQuasi`.
- `Papers.arxiv_2306_15520.FreeGroup.sigma1`,
  `Papers.arxiv_2306_15520.FreeGroup.sigma2`,
  `Papers.arxiv_2306_15520.FreeGroup.sigma`,
  `Papers.arxiv_2306_15520.FreeGroup.quotCountingToQuotBrooks`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksCountingKernel`,
  `Papers.arxiv_2306_15520.FreeGroup.symRel`,
  `Papers.arxiv_2306_15520.FreeGroup.symExt`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksPreWords`,
  `Papers.arxiv_2306_15520.FreeGroup.IsBrooksBasisSet`,
  `Papers.arxiv_2306_15520.FreeGroup.exists_isBrooksBasisSet`.

## Source correspondence

- `\label{eq:cdef}` (`main.tex`): `FreeGroup.brooksSubmodule`.
- `\label{fig:comm}` (`main.tex`):
  `FreeGroup.quotCountingToQuotBrooks`, `FreeGroup.quotCountingToQuotBrooks_comp_mkQ`.
- `\label{eq:kern}` (`main.tex`):
  `FreeGroup.brooksCountingKernel`, `FreeGroup.brooksCountingKernel_eq_ker_sigma1_sup_comap`.
- `\label{teor:ker}` (`main.tex`): `FreeGroup.symRel`,
  `FreeGroup.symExt`, `FreeGroup.symRel_mem_brooksCountingKernel`,
  `FreeGroup.symExt_mem_brooksCountingKernel`.
- `\label{teor:bas}` (`main.tex`): `FreeGroup.brooksPreWords`,
  `FreeGroup.IsBrooksBasisSet`, `FreeGroup.exists_isBrooksBasisSet`.
- `\label{lemm:cbas}` (`main.tex`):
  `FreeGroup.linearIndependent_brooksQuasi_of_subset`, `FreeGroup.brooksBasis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

open scoped ENNReal

namespace FreeGroup

section BrooksSpace

variable {α : Type*}

/-- The Brooks quasimorphism `φ_w = p_w - p_{w⁻¹}` on `_root_.FreeGroup α` with values in `𝕜`. -/
noncomputable def brooksQuasi (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    _root_.FreeGroup α → 𝕜 :=
  elemCount 𝕜 w - elemCount 𝕜 w⁻¹

/-- Definitional unfolding of `FreeGroup.brooksQuasi`. -/
theorem brooksQuasi_def (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    brooksQuasi 𝕜 w = elemCount 𝕜 w - elemCount 𝕜 w⁻¹ := by rfl

@[simp] theorem brooksQuasi_one (𝕜 : Type*) [Ring 𝕜] :
    brooksQuasi 𝕜 (1 : _root_.FreeGroup α) = 0 := by simp [brooksQuasi_def]

@[simp] theorem brooksQuasi_inv (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    brooksQuasi 𝕜 w⁻¹ = -brooksQuasi 𝕜 w := by simp [brooksQuasi_def, neg_sub]

/-- Antisymmetry under argument inversion: `brooksQuasi 𝕜 w v⁻¹ = -brooksQuasi 𝕜 w v`. -/
theorem brooksQuasi_apply_inv (𝕜 : Type*) [Ring 𝕜] (w v : _root_.FreeGroup α) :
    brooksQuasi 𝕜 w v⁻¹ = -brooksQuasi 𝕜 w v := by
  simp only [brooksQuasi_def, Pi.sub_apply, elemCount_inv, inv_inv, neg_sub]

/-- For `w ≠ 1`, `brooksQuasi ℝ w` agrees with `_root_.FreeGroup.brooksQuasimorphism w.toWord`. -/
theorem brooksQuasi_real_eq_brooksQuasimorphism [DecidableEq α] {w : _root_.FreeGroup α}
    (hw : w ≠ 1) (v : _root_.FreeGroup α) :
    brooksQuasi ℝ w v = _root_.FreeGroup.brooksQuasimorphism w.toWord v := by
  rw [brooksQuasi_def, Pi.sub_apply, elemCount_sub_inv_real_eq_brooksQuasimorphism hw v]

/-- For every `w : _root_.FreeGroup α`, `brooksQuasi ℝ w` is a quasimorphism on
`_root_.FreeGroup α`. -/
theorem brooksQuasi_real_isQuasimorphism (w : _root_.FreeGroup α) :
    Group.IsQuasimorphism (brooksQuasi ℝ w) := by
  classical
  by_cases hw : w = 1
  · subst hw; rw [brooksQuasi_one]; exact ⟨0, le_rfl, by simp⟩
  · have hne : w.toWord ≠ [] := mt _root_.FreeGroup.toWord_eq_nil_iff.mp hw
    have heq : brooksQuasi ℝ w = _root_.FreeGroup.brooksQuasimorphism w.toWord := by
      ext v; exact brooksQuasi_real_eq_brooksQuasimorphism hw v
    rw [heq]
    exact _root_.FreeGroup.isQuasimorphism_brooksQuasimorphism hne

/-- The Brooks space `Br(F)` spanned by `{φ_w | w ≠ 1}` inside `_root_.FreeGroup α → 𝕜`. -/
@[expose] noncomputable def brooksSubmodule (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    Submodule 𝕜 (_root_.FreeGroup α → 𝕜) :=
  Submodule.span 𝕜 {f | ∃ w : _root_.FreeGroup α, w ≠ 1 ∧ f = brooksQuasi 𝕜 w}

/-- Definitional unfolding of `FreeGroup.brooksSubmodule`. -/
theorem brooksSubmodule_def (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    brooksSubmodule 𝕜 α =
      Submodule.span 𝕜 {f | ∃ w : _root_.FreeGroup α, w ≠ 1 ∧ f = brooksQuasi 𝕜 w} := by rfl

/-- `brooksSubmodule 𝕜 α` equals the span of `Set.range (brooksQuasi 𝕜)`. -/
theorem brooksSubmodule_eq_span_range (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    brooksSubmodule 𝕜 α = Submodule.span 𝕜 (Set.range (brooksQuasi 𝕜 (α := α))) := by
  refine le_antisymm (Submodule.span_mono fun _ ⟨w, _, hw⟩ ↦ ⟨w, hw.symm⟩)
    (Submodule.span_le.mpr fun _ ⟨w, hw⟩ ↦ ?_)
  subst hw; by_cases hw1 : w = 1
  · subst hw1; rw [brooksQuasi_one]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨w, hw1, rfl⟩

/-- `brooksSubmodule 𝕜 α` is a submodule of `countingSubmodule 𝕜 α`. -/
theorem brooksSubmodule_le_countingSubmodule (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    brooksSubmodule 𝕜 α ≤ countingSubmodule 𝕜 α := by
  rw [brooksSubmodule_def, Submodule.span_le]
  rintro _ ⟨w, _, rfl⟩; rw [brooksQuasi_def]
  exact Submodule.sub_mem _ (coe_elemCountFun 𝕜 α w ▸ (elemCountFun 𝕜 α w).2)
    (coe_elemCountFun 𝕜 α w⁻¹ ▸ (elemCountFun 𝕜 α w⁻¹).2)

/-- Every function in `brooksSubmodule ℝ α` is a quasimorphism on `_root_.FreeGroup α`. -/
theorem brooksSubmodule_real_le_quasimorphismSubmodule (α : Type*) :
    brooksSubmodule ℝ α ≤ Group.quasimorphismSubmodule (_root_.FreeGroup α) := by
  rw [brooksSubmodule_def, Submodule.span_le]
  rintro _ ⟨w, _, rfl⟩
  exact (Group.mem_quasimorphismSubmodule_iff _).mpr (brooksQuasi_real_isQuasimorphism w)

/-- The Brooks quasimorphism `brooksQuasi 𝕜 w` viewed as an element of `brooksSubmodule 𝕜 α`. -/
noncomputable def brooksQuasiFun (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    brooksSubmodule 𝕜 α :=
  ⟨brooksQuasi 𝕜 w, (brooksSubmodule_eq_span_range 𝕜 α).symm ▸ Submodule.subset_span ⟨w, rfl⟩⟩

/-- Definitional unfolding of `FreeGroup.brooksQuasiFun`. -/
theorem brooksQuasiFun_def (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    brooksQuasiFun 𝕜 α w =
      ⟨brooksQuasi 𝕜 w,
        (brooksSubmodule_eq_span_range 𝕜 α).symm ▸ Submodule.subset_span ⟨w, rfl⟩⟩ := by rfl

@[simp] theorem coe_brooksQuasiFun (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    (brooksQuasiFun 𝕜 α w : _root_.FreeGroup α → 𝕜) = brooksQuasi 𝕜 w := by rfl

@[simp] theorem brooksQuasiFun_one (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    brooksQuasiFun 𝕜 α 1 = 0 := by ext v; simp

@[simp] theorem brooksQuasiFun_inv (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    brooksQuasiFun 𝕜 α w⁻¹ = -brooksQuasiFun 𝕜 α w := by ext v; simp

/-- No non-identity element of `_root_.FreeGroup α` equals its own inverse. -/
theorem inv_ne_self_of_ne_one {w : _root_.FreeGroup α} (hw : w ≠ 1) : w⁻¹ ≠ w := by
  intro h
  have hsq : w ^ 2 = (1 : _root_.FreeGroup α) ^ 2 := by
    rw [pow_two, one_pow]; nth_rw 1 [← h]; exact inv_mul_cancel w
  exact hw (pow_left_injective (show 2 ≠ 0 by norm_num) hsq)

/-- For `w ≠ 1`, `({w, w⁻¹} ∩ W).ncard = 1` iff `W` contains either `w` or `w⁻¹` exclusively. -/
theorem ncard_pair_inter_eq_one_iff {W : Set (_root_.FreeGroup α)} {w : _root_.FreeGroup α}
    (hw : w ≠ 1) :
    ({w, w⁻¹} ∩ W).ncard = 1 ↔ (w ∈ W ∧ w⁻¹ ∉ W) ∨ (w ∉ W ∧ w⁻¹ ∈ W) := by
  have hne : w⁻¹ ≠ w := inv_ne_self_of_ne_one hw
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
    have hamem : a ∈ ({w, w⁻¹} ∩ W) := by rw [ha]; exact Set.mem_singleton a
    rcases hamem.1 with haw | haw
    · rw [haw] at ha
      refine Or.inl ⟨haw ▸ hamem.2, fun hinv ↦ hne ?_⟩
      exact Set.mem_singleton_iff.mp (ha ▸ ⟨Or.inr rfl, hinv⟩)
    · rw [haw] at ha
      refine Or.inr ⟨fun hwmem ↦ hne ?_, haw ▸ hamem.2⟩
      exact (Set.mem_singleton_iff.mp (ha ▸ ⟨Or.inl rfl, hwmem⟩)).symm
  · rintro (⟨hwmem, hinv⟩ | ⟨hwmem, hinv⟩)
    · have heq : ({w, w⁻¹} ∩ W : Set (_root_.FreeGroup α)) = {w} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hW⟩ ↦ hx.elim id fun h ↦ (hinv (h ▸ hW)).elim,
          fun hx ↦ ⟨Or.inl hx, hx ▸ hwmem⟩⟩
      rw [heq, Set.ncard_singleton]
    · have heq : ({w, w⁻¹} ∩ W : Set (_root_.FreeGroup α)) = {w⁻¹} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hW⟩ ↦ hx.elim (fun h ↦ (hwmem (h ▸ hW)).elim) id,
          fun hx ↦ ⟨Or.inr hx, hx ▸ hinv⟩⟩
      rw [heq, Set.ncard_singleton]

/-- Given a choice `W ⊆ {w | w ≠ 1}` of one representative from each inverse pair `{w, w⁻¹}`,
the family `{brooksQuasi 𝕜 w | w ∈ W}` is linearly independent over `𝕜`. -/
theorem linearIndependent_brooksQuasi_of_subset {𝕜 : Type*} [Field 𝕜]
    {W : Set (_root_.FreeGroup α)} (hsub : W ⊆ {w | w ≠ 1})
    (hcard : ∀ w : _root_.FreeGroup α, w ≠ 1 → ({w, w⁻¹} ∩ W).ncard = 1) :
    LinearIndependent 𝕜 fun w : W ↦ brooksQuasi 𝕜 w.1 := by
  classical
  have hnot_inv : ∀ w ∈ W, w⁻¹ ∉ W := fun w hw ↦ by
    rcases (ncard_pair_inter_eq_one_iff (hsub hw)).mp (hcard w (hsub hw)) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (h hw).elim
  rw [linearIndependent_iff']
  intro s g hg u₀ hu₀
  let f₁ : W → {w : _root_.FreeGroup α // w ≠ 1} := fun u ↦ ⟨u.1, hsub u.2⟩
  let f₂ : W → {w : _root_.FreeGroup α // w ≠ 1} := fun u ↦ ⟨u.1⁻¹, inv_ne_one.mpr (hsub u.2)⟩
  let c : {w : _root_.FreeGroup α // w ≠ 1} → 𝕜 := fun w ↦
    if hw : w.1 ∈ W then g ⟨w.1, hw⟩ else if hw' : w.1⁻¹ ∈ W then -g ⟨w.1⁻¹, hw'⟩ else 0
  have hf₁ : Function.Injective f₁ := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hf₂ : Function.Injective f₂ := fun _ _ h ↦ Subtype.ext (inv_injective (Subtype.mk.inj h))
  have hc₁ : ∀ u : W, c (f₁ u) = g u := fun u ↦ by simp [c, f₁, u.2]
  have hc₂ : ∀ u : W, c (f₂ u) = -g u := fun u ↦ by simp [c, f₂, hnot_inv u.1 u.2, u.2]
  have hdisj : Disjoint (s.image f₁) (s.image f₂) := by
    rw [Finset.disjoint_left]; rintro w hw₁ hw₂
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨v, _, hvu⟩ := Finset.mem_image.mp hw₂
    exact hnot_inv v.1 v.2 ((Subtype.mk.inj hvu) ▸ u.2)
  have hsum : ∑ w ∈ s.image f₁ ∪ s.image f₂, c w • elemCount 𝕜 w.1 = 0 := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ hf₁ h),
      Finset.sum_image (fun a _ b _ h ↦ hf₂ h), ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hg
    rw [hc₁ u, hc₂ u, brooksQuasi_def, smul_sub, neg_smul, sub_eq_add_neg]
  simpa [hc₁ u₀] using linearIndependent_iff'.mp
    (linearIndependent_elemCount_ne_one (𝕜 := 𝕜) (α := α)) (s.image f₁ ∪ s.image f₂) c hsum
    (f₁ u₀) (Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ hu₀))

/-- `brooksQuasiFun` restricted to a representative subset `W` is linearly independent in
`brooksSubmodule 𝕜 α`. -/
theorem linearIndependent_brooksQuasiFun_of_subset {𝕜 : Type*} [Field 𝕜]
    {W : Set (_root_.FreeGroup α)} (hsub : W ⊆ {w | w ≠ 1})
    (hcard : ∀ w : _root_.FreeGroup α, w ≠ 1 → ({w, w⁻¹} ∩ W).ncard = 1) :
    LinearIndependent 𝕜 fun w : W ↦ brooksQuasiFun 𝕜 α w.1 := by
  exact LinearIndependent.of_comp (brooksSubmodule 𝕜 α).subtype
    (linearIndependent_brooksQuasi_of_subset hsub hcard)

/-- `brooksQuasiFun` restricted to a representative subset `W` spans `brooksSubmodule 𝕜 α`. -/
theorem span_brooksQuasiFun_of_subset {𝕜 : Type*} [Field 𝕜] {W : Set (_root_.FreeGroup α)}
    (hcard : ∀ w : _root_.FreeGroup α, w ≠ 1 → ({w, w⁻¹} ∩ W).ncard = 1) :
    Submodule.span 𝕜 (Set.range fun w : W ↦ brooksQuasiFun 𝕜 α w.1) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro f
  have hmem : ∀ w : _root_.FreeGroup α, brooksQuasiFun 𝕜 α w ∈
      Submodule.span 𝕜 (Set.range fun u : W ↦ brooksQuasiFun 𝕜 α u.1) := fun w ↦ by
    by_cases hw : w = 1
    · subst hw; rw [brooksQuasiFun_one]; exact Submodule.zero_mem _
    · rcases (ncard_pair_inter_eq_one_iff hw).mp (hcard w hw) with ⟨hwW, _⟩ | ⟨_, hinvW⟩
      · exact Submodule.subset_span ⟨⟨w, hwW⟩, rfl⟩
      · rw [show brooksQuasiFun 𝕜 α w = -brooksQuasiFun 𝕜 α w⁻¹ by rw [brooksQuasiFun_inv, neg_neg]]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨w⁻¹, hinvW⟩, rfl⟩)
  have hf2 : (f : _root_.FreeGroup α → 𝕜) ∈ Submodule.span 𝕜 (Set.range (brooksQuasi 𝕜 (α := α))) :=
    (brooksSubmodule_eq_span_range 𝕜 α) ▸ f.2
  have hsub : f.1 ∈ Submodule.map (brooksSubmodule 𝕜 α).subtype
      (Submodule.span 𝕜 (Set.range fun u : W ↦ brooksQuasiFun 𝕜 α u.1)) :=
    Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ ⟨brooksQuasiFun 𝕜 α w, hmem w, rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ c) hf2
  obtain ⟨g, hg, hgf⟩ := hsub; exact Subtype.ext hgf ▸ hg

/-- Given a choice `W ⊆ {w | w ≠ 1}` of one representative from each inverse pair `{w, w⁻¹}`,
the canonical basis of `brooksSubmodule 𝕜 α` indexed by `W`. -/
noncomputable def brooksBasis (𝕜 : Type*) [Field 𝕜] {W : Set (_root_.FreeGroup α)}
    (hsub : W ⊆ {w | w ≠ 1}) (hcard : ∀ w : _root_.FreeGroup α, w ≠ 1 → ({w, w⁻¹} ∩ W).ncard = 1) :
    Module.Basis W 𝕜 (brooksSubmodule 𝕜 α) :=
  Module.Basis.mk (linearIndependent_brooksQuasiFun_of_subset hsub hcard)
    (span_brooksQuasiFun_of_subset hcard).ge

@[simp] theorem brooksBasis_apply (𝕜 : Type*) [Field 𝕜] {W : Set (_root_.FreeGroup α)}
    (hsub : W ⊆ {w | w ≠ 1}) (hcard : ∀ w : _root_.FreeGroup α, w ≠ 1 → ({w, w⁻¹} ∩ W).ncard = 1)
    (w : W) : brooksBasis 𝕜 hsub hcard w = brooksQuasiFun 𝕜 α w.1 := by
  exact Module.Basis.mk_apply _ _ w

/-- The kernel submodule of bounded Brooks functions inside `brooksSubmodule 𝕜 α`. -/
noncomputable def brooksBoundedKernel (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    Submodule 𝕜 (brooksSubmodule 𝕜 α) :=
  (boundedFunctions 𝕜 (_root_.FreeGroup α)).comap (brooksSubmodule 𝕜 α).subtype

/-- Definitional unfolding of `FreeGroup.brooksBoundedKernel`. -/
theorem brooksBoundedKernel_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    brooksBoundedKernel 𝕜 α =
      (boundedFunctions 𝕜 (_root_.FreeGroup α)).comap (brooksSubmodule 𝕜 α).subtype := by rfl

/-- Membership in `brooksBoundedKernel 𝕜 α` is equivalent to `Memℓp f.1 ∞`. -/
theorem mem_brooksBoundedKernel_iff_memℓp {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    {f : brooksSubmodule 𝕜 α} : f ∈ brooksBoundedKernel 𝕜 α ↔ Memℓp f.1 ∞ := by
  exact mem_boundedFunctions_iff_memℓp

@[simp, grind =] theorem mem_brooksBoundedKernel_iff {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    {f : brooksSubmodule 𝕜 α} :
    f ∈ brooksBoundedKernel 𝕜 α ↔ ∃ C : ℝ, ∀ v : _root_.FreeGroup α, ‖f.1 v‖ ≤ C := by
  exact mem_boundedFunctions_iff

/-- The quotient Brooks space `Br̂(F)` of Brooks functions modulo bounded Brooks functions. -/
abbrev quotBrooks (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :=
  (brooksSubmodule 𝕜 α) ⧸ (brooksBoundedKernel 𝕜 α)

/-- Equivalence class `φ̂_w` of a Brooks quasimorphism in `FreeGroup.quotBrooks 𝕜 α`. -/
noncomputable def quotBrooksQuasi (𝕜 : Type*) [NormedField 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    quotBrooks 𝕜 α :=
  (brooksBoundedKernel 𝕜 α).mkQ (brooksQuasiFun 𝕜 α w)

/-- Definitional unfolding of `FreeGroup.quotBrooksQuasi`. -/
theorem quotBrooksQuasi_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    quotBrooksQuasi 𝕜 α w = (brooksBoundedKernel 𝕜 α).mkQ (brooksQuasiFun 𝕜 α w) := by rfl

@[simp] theorem quotBrooksQuasi_one (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    quotBrooksQuasi 𝕜 α 1 = 0 := by simp [quotBrooksQuasi_def]

@[simp] theorem quotBrooksQuasi_inv (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeGroup α) :
    quotBrooksQuasi 𝕜 α w⁻¹ = -quotBrooksQuasi 𝕜 α w := by simp [quotBrooksQuasi_def]

theorem quotBrooksQuasi_eq_zero_iff (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeGroup α) :
    quotBrooksQuasi 𝕜 α w = 0 ↔ brooksQuasiFun 𝕜 α w ∈ brooksBoundedKernel 𝕜 α := by
  exact Submodule.Quotient.mk_eq_zero (brooksBoundedKernel 𝕜 α)

end BrooksSpace

section LinearMaps

variable {α : Type*}

/-- Antisymmetrization map `f ↦ (v ↦ f v - f v⁻¹)` on functions `_root_.FreeGroup α → 𝕜`. -/
def sigma1Fun (𝕜 : Type*) [Ring 𝕜] (f : _root_.FreeGroup α → 𝕜) : _root_.FreeGroup α → 𝕜 :=
  fun v ↦ f v - f v⁻¹

/-- Definitional unfolding of `FreeGroup.sigma1Fun`. -/
theorem sigma1Fun_def (𝕜 : Type*) [Ring 𝕜] (f : _root_.FreeGroup α → 𝕜) (v : _root_.FreeGroup α) :
    sigma1Fun 𝕜 f v = f v - f v⁻¹ := by rfl

/-- `sigma1Fun 𝕜` maps `elemCount 𝕜 w` to `brooksQuasi 𝕜 w`. -/
theorem sigma1Fun_elemCount (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    sigma1Fun 𝕜 (elemCount 𝕜 w) = brooksQuasi 𝕜 w := by
  ext v; simp [sigma1Fun_def, brooksQuasi_def, elemCount_inv]

/-- The linear map `σ₁ : C(F) →ₗ[𝕜] Br(F)` sending `p_w` to `φ_w`. -/
noncomputable def sigma1 (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    countingSubmodule 𝕜 α →ₗ[𝕜] brooksSubmodule 𝕜 α where
  toFun f := ⟨sigma1Fun 𝕜 f.1, by
    refine Submodule.span_induction (fun y hy ↦ ?_) ?_ ?_ ?_ f.2
    · obtain ⟨w, rfl⟩ := hy; rw [sigma1Fun_elemCount]; exact (brooksQuasiFun 𝕜 α w).2
    · rw [show sigma1Fun 𝕜 (0 : _root_.FreeGroup α → 𝕜) = 0 by ext v; simp [sigma1Fun_def]]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [show sigma1Fun 𝕜 (x + y) = sigma1Fun 𝕜 x + sigma1Fun 𝕜 y by
        ext v; simp [sigma1Fun_def]; ring]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [show sigma1Fun 𝕜 (c • x) = c • sigma1Fun 𝕜 x by ext v; simp [sigma1Fun_def, mul_sub]]
      exact Submodule.smul_mem _ c hx⟩
  map_add' x y := by ext v; simp [sigma1Fun_def]; ring
  map_smul' c x := by ext v; simp [sigma1Fun_def, mul_sub]

@[simp] theorem coe_sigma1 (𝕜 : Type*) [Field 𝕜] (α : Type*) (f : countingSubmodule 𝕜 α) :
    (sigma1 𝕜 α f : _root_.FreeGroup α → 𝕜) = sigma1Fun 𝕜 f.1 := by rfl

@[simp] theorem sigma1_elemCountFun (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    sigma1 𝕜 α (elemCountFun 𝕜 α w) = brooksQuasiFun 𝕜 α w := by
  ext v; simp [sigma1Fun_def, brooksQuasi_def, elemCount_inv]

/-- `sigma1 𝕜 α : C(F) →ₗ[𝕜] Br(F)` is surjective over every field `𝕜`. -/
theorem sigma1_surjective (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    Function.Surjective (sigma1 𝕜 α) := by
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']; intro g
  have hg : (g : _root_.FreeGroup α → 𝕜) ∈ Submodule.span 𝕜 (Set.range (brooksQuasi 𝕜 (α := α))) :=
    (brooksSubmodule_eq_span_range 𝕜 α) ▸ g.2
  have hsub : g.1 ∈ Submodule.map (brooksSubmodule 𝕜 α).subtype (LinearMap.range (sigma1 𝕜 α)) :=
    Submodule.span_induction
      (fun _ ⟨w, hw⟩ ↦ hw ▸ ⟨brooksQuasiFun 𝕜 α w, ⟨elemCountFun 𝕜 α w, by simp⟩, rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ c) hg
  obtain ⟨y, hy, hyg⟩ := hsub; exact Subtype.ext hyg ▸ hy

/-- The quotient map `σ₂ : Br(F) →ₗ[𝕜] Br̂(F)`. -/
noncomputable def sigma2 (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    brooksSubmodule 𝕜 α →ₗ[𝕜] quotBrooks 𝕜 α :=
  (brooksBoundedKernel 𝕜 α).mkQ

/-- Definitional unfolding of `FreeGroup.sigma2`. -/
theorem sigma2_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    sigma2 𝕜 α = (brooksBoundedKernel 𝕜 α).mkQ := by rfl

@[simp] theorem sigma2_brooksQuasiFun (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeGroup α) :
    sigma2 𝕜 α (brooksQuasiFun 𝕜 α w) = quotBrooksQuasi 𝕜 α w := by rfl

/-- `sigma2 𝕜 α` is surjective. -/
theorem sigma2_surjective (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    Function.Surjective (sigma2 𝕜 α) := by exact Submodule.mkQ_surjective _

/-- The composite linear map `σ = σ₂ ∘ σ₁ : C(F) →ₗ[𝕜] Br̂(F)`. -/
noncomputable def sigma (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    countingSubmodule 𝕜 α →ₗ[𝕜] quotBrooks 𝕜 α :=
  (sigma2 𝕜 α).comp (sigma1 𝕜 α)

/-- Definitional unfolding of `FreeGroup.sigma`. -/
theorem sigma_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    sigma 𝕜 α = (sigma2 𝕜 α).comp (sigma1 𝕜 α) := by rfl

@[simp] theorem sigma_elemCountFun (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeGroup α) :
    sigma 𝕜 α (elemCountFun 𝕜 α w) = quotBrooksQuasi 𝕜 α w := by simp [sigma_def]

/-- `sigma 𝕜 α` is surjective. -/
theorem sigma_surjective (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    Function.Surjective (sigma 𝕜 α) := by
  exact (sigma2_surjective 𝕜 α).comp (sigma1_surjective 𝕜 α)

/-- The canonical quotient linear map `Ĉ(F) →ₗ[𝕜] Br̂(F)` making the diagram with `σ₁`, `σ₂`,
and `σ` commute. -/
noncomputable def quotCountingToQuotBrooks (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    quotCounting 𝕜 α →ₗ[𝕜] quotBrooks 𝕜 α :=
  (boundedKernel 𝕜 α).mapQ (brooksBoundedKernel 𝕜 α) (sigma1 𝕜 α) fun f hf ↦ by
    rw [Submodule.mem_comap]
    have hf' : f.1 ∈ boundedFunctions 𝕜 (_root_.FreeGroup α) :=
      mem_boundedFunctions_iff.mpr (mem_boundedKernel_iff.mp hf)
    exact (boundedFunctions 𝕜 (_root_.FreeGroup α)).sub_mem hf' (comp_inv_mem_boundedFunctions hf')

/-- Commutativity of the quotient diagram: composing `quotCountingToQuotBrooks` with the quotient
projection `(boundedKernel 𝕜 α).mkQ` recovers `sigma 𝕜 α`. -/
theorem quotCountingToQuotBrooks_comp_mkQ (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    (quotCountingToQuotBrooks 𝕜 α).comp (boundedKernel 𝕜 α).mkQ = sigma 𝕜 α := by
  exact Submodule.mapQ_mkQ (boundedKernel 𝕜 α) (brooksBoundedKernel 𝕜 α) (sigma1 𝕜 α)

@[simp] theorem quotCountingToQuotBrooks_quotElemCount (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeGroup α) :
    quotCountingToQuotBrooks 𝕜 α (quotElemCount 𝕜 α w) = quotBrooksQuasi 𝕜 α w := by
  simp [quotElemCount_def, quotCountingToQuotBrooks, quotBrooksQuasi_def]

/-- The Brooks kernel `K_Br(F) = ker σ` inside `countingSubmodule 𝕜 α`. -/
noncomputable def brooksCountingKernel (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    Submodule 𝕜 (countingSubmodule 𝕜 α) :=
  LinearMap.ker (sigma 𝕜 α)

/-- Definitional unfolding of `FreeGroup.brooksCountingKernel`. -/
theorem brooksCountingKernel_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    brooksCountingKernel 𝕜 α = LinearMap.ker (sigma 𝕜 α) := by rfl

@[grind =] theorem mem_brooksCountingKernel_iff {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    {f : countingSubmodule 𝕜 α} :
    f ∈ brooksCountingKernel 𝕜 α ↔ sigma 𝕜 α f = 0 := by rfl

/-- Membership in `brooksCountingKernel 𝕜 α` is equivalent to `sigma1 𝕜 α f` lying in
`brooksBoundedKernel 𝕜 α`. -/
@[simp] theorem mem_brooksCountingKernel_iff_sigma1_mem {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    {f : countingSubmodule 𝕜 α} :
    f ∈ brooksCountingKernel 𝕜 α ↔ sigma1 𝕜 α f ∈ brooksBoundedKernel 𝕜 α := by
  rw [mem_brooksCountingKernel_iff, sigma_def, LinearMap.comp_apply, sigma2_def,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Characterization `K_Br = ker σ₁ ⊔ σ₁⁻¹(ker σ₂)`. -/
theorem brooksCountingKernel_eq_ker_sigma1_sup_comap (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    brooksCountingKernel 𝕜 α =
      LinearMap.ker (sigma1 𝕜 α) ⊔ (LinearMap.ker (sigma2 𝕜 α)).comap (sigma1 𝕜 α) := by
  rw [brooksCountingKernel_def, sigma_def, LinearMap.ker_comp]
  symm; refine sup_of_le_right fun x hx ↦ ?_
  rw [LinearMap.mem_ker] at hx; simp [Submodule.mem_comap, hx]

end LinearMaps

section SymmetryRelations

variable {α : Type*}

/-- The symmetry relation `s_w = p_w + p_{w⁻¹}` as a function `_root_.FreeGroup α → 𝕜`. -/
noncomputable def symRelFun (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    _root_.FreeGroup α → 𝕜 :=
  elemCount 𝕜 w + elemCount 𝕜 w⁻¹

/-- Definitional unfolding of `FreeGroup.symRelFun`. -/
theorem symRelFun_def (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    symRelFun 𝕜 w = elemCount 𝕜 w + elemCount 𝕜 w⁻¹ := by rfl

/-- The symmetry relation `s_w = p_w + p_{w⁻¹}` in `FreeGroup.countingSubmodule 𝕜 α`. -/
noncomputable def symRel (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    countingSubmodule 𝕜 α :=
  elemCountFun 𝕜 α w + elemCountFun 𝕜 α w⁻¹

/-- Definitional unfolding of `FreeGroup.symRel`. -/
theorem symRel_def (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    symRel 𝕜 w = elemCountFun 𝕜 α w + elemCountFun 𝕜 α w⁻¹ := by rfl

@[simp] theorem coe_symRel (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    (symRel 𝕜 w : _root_.FreeGroup α → 𝕜) = symRelFun 𝕜 w := by
  simp [symRel_def, symRelFun_def]

/-- The symmetrized extension relation `se_w = l_w - r_{w⁻¹}` as a function. -/
noncomputable def symExtFun [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    _root_.FreeGroup α → 𝕜 :=
  leftExtFun 𝕜 w - rightExtFun 𝕜 w⁻¹

/-- Definitional unfolding of `FreeGroup.symExtFun`. -/
theorem symExtFun_def [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    symExtFun 𝕜 w = leftExtFun 𝕜 w - rightExtFun 𝕜 w⁻¹ := by rfl

/-- The symmetrized extension relation `se_w = l_w - r_{w⁻¹}` in
`FreeGroup.countingSubmodule 𝕜 α`. -/
noncomputable def symExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    countingSubmodule 𝕜 α :=
  leftExt 𝕜 w - rightExt 𝕜 w⁻¹

/-- Definitional unfolding of `FreeGroup.symExt`. -/
theorem symExt_def [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    symExt 𝕜 w = leftExt 𝕜 w - rightExt 𝕜 w⁻¹ := by rfl

@[simp] theorem coe_symExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    (symExt 𝕜 w : _root_.FreeGroup α → 𝕜) = symExtFun 𝕜 w := by simp [symExt_def, symExtFun_def]

private lemma leftExtFun_eq_cast [Fintype α] [DecidableEq α] (𝕜 : Type*) [Ring 𝕜]
    (w : _root_.FreeGroup α) :
    leftExtFun 𝕜 w = elemCount 𝕜 w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
        elemCount 𝕜 (_root_.FreeGroup.mk [s] * w) := by rw [leftExtFun_def]; congr!

private lemma rightExtFun_eq_cast [Fintype α] [DecidableEq α] (𝕜 : Type*) [Ring 𝕜]
    (w : _root_.FreeGroup α) :
    rightExtFun 𝕜 w = elemCount 𝕜 w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.getLast? ≠ some (s.1, !s.2)),
        elemCount 𝕜 (w * _root_.FreeGroup.mk [s]) := by rw [rightExtFun_def]; congr!

private lemma sum_filter_head_eq_sum_filter_getLast [Fintype α] [DecidableEq α]
    {M : Type*} [AddCommMonoid M] (w : _root_.FreeGroup α) (g : α × Bool → M) :
    ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
        g (s.1, !s.2) =
      ∑ t ∈ Finset.univ.filter (fun t : α × Bool ↦ w⁻¹.toWord.getLast? ≠ some (t.1, !t.2)),
        g t := by
  refine Finset.sum_bij (fun s _ ↦ (s.1, !s.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, _root_.FreeGroup.toWord_inv,
      _root_.FreeGroup.invRev, List.getLast?_reverse, List.head?_map, ne_eq] at hs ⊢
    intro hmap; apply hs
    cases h : w.toWord.head? with
    | none => simp [h] at hmap
    | some a =>
      rw [h, Option.map_some] at hmap
      have ha := Option.some.inj hmap
      rcases a with ⟨a₁, a₂⟩; rcases s with ⟨s₁, s₂⟩; cases a₂ <;> cases s₂ <;> simp_all
  · intro a _ b _ hab
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩; cases a₂ <;> cases b₂ <;> simp_all
  · intro t ht
    refine ⟨(t.1, !t.2), ?_, by ext <;> simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, _root_.FreeGroup.toWord_inv,
      _root_.FreeGroup.invRev, List.getLast?_reverse, List.head?_map, ne_eq] at ht ⊢
    intro hhead; apply ht; rw [hhead, Option.map_some]; simp

@[simp] theorem sigma1_symRel_eq_zero (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    sigma1 𝕜 α (symRel 𝕜 w) = 0 := by simp [symRel_def]

/-- `sigma1 𝕜 α (leftExt 𝕜 w)` coincides with `symExt 𝕜 w` inside `countingSubmodule 𝕜 α`. -/
theorem sigma1_leftExt_eq_symExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    Submodule.inclusion (brooksSubmodule_le_countingSubmodule 𝕜 α) (sigma1 𝕜 α (leftExt 𝕜 w)) =
      symExt 𝕜 w := by
  classical
  ext v
  rw [Submodule.coe_inclusion, coe_sigma1, sigma1Fun_def, coe_leftExt, coe_symExt,
    symExtFun_def, leftExtFun_eq_cast, rightExtFun_eq_cast]
  simp only [Pi.sub_apply, Finset.sum_apply, elemCount_inv]
  have hinv : ∀ s : α × Bool,
      (_root_.FreeGroup.mk [s] * w)⁻¹ = w⁻¹ * _root_.FreeGroup.mk [(s.1, !s.2)] := fun s ↦ by
    rw [mul_inv_rev, _root_.FreeGroup.inv_mk, _root_.FreeGroup.invRev]; simp
  simp_rw [hinv]
  rw [sum_filter_head_eq_sum_filter_getLast w
    (fun t ↦ elemCount 𝕜 (w⁻¹ * _root_.FreeGroup.mk [t]) v)]

/-- `sigma1 𝕜 α (rightExt 𝕜 w⁻¹)` coincides with `-symExt 𝕜 w` inside `countingSubmodule 𝕜 α`. -/
theorem sigma1_rightExt_inv_eq_neg_symExt [Fintype α] (𝕜 : Type*) [Field 𝕜]
    (w : _root_.FreeGroup α) :
    Submodule.inclusion (brooksSubmodule_le_countingSubmodule 𝕜 α)
        (sigma1 𝕜 α (rightExt 𝕜 w⁻¹)) =
      -symExt 𝕜 w := by
  classical
  ext v
  rw [Submodule.coe_inclusion, coe_sigma1, sigma1Fun_def, coe_rightExt,
    NegMemClass.coe_neg, coe_symExt, symExtFun_def, leftExtFun_eq_cast, rightExtFun_eq_cast]
  simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, elemCount_inv, inv_inv]
  have hinv : ∀ t : α × Bool,
      (w⁻¹ * _root_.FreeGroup.mk [t])⁻¹ = _root_.FreeGroup.mk [(t.1, !t.2)] * w := fun t ↦ by
    rw [mul_inv_rev, inv_inv, _root_.FreeGroup.inv_mk, _root_.FreeGroup.invRev]; simp
  have hsimp : ∀ s : α × Bool, ((s.1, !s.2).1, !(s.1, !s.2).2) = s := fun ⟨_, s₂⟩ ↦ by
    cases s₂ <;> simp
  simp_rw [hinv]
  have hsum := sum_filter_head_eq_sum_filter_getLast w
    (fun t ↦ elemCount 𝕜 (_root_.FreeGroup.mk [(t.1, !t.2)] * w) v)
  simp_rw [hsimp] at hsum; rw [← hsum]; ring

/-- `sigma1 𝕜 α (symExt 𝕜 w)` equals `2 • symExt 𝕜 w` inside `countingSubmodule 𝕜 α`. -/
theorem sigma1_symExt_eq_two_smul [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    Submodule.inclusion (brooksSubmodule_le_countingSubmodule 𝕜 α) (sigma1 𝕜 α (symExt 𝕜 w)) =
      (2 : 𝕜) • symExt 𝕜 w := by
  conv_lhs => rw [symExt_def]
  rw [map_sub, map_sub, sigma1_leftExt_eq_symExt, sigma1_rightExt_inv_eq_neg_symExt,
    sub_neg_eq_add, ← two_smul 𝕜 (symExt 𝕜 w)]

/-- Every symmetry relation `symRel 𝕜 w` lies in `brooksCountingKernel 𝕜 α`. -/
theorem symRel_mem_brooksCountingKernel (𝕜 : Type*) [NormedField 𝕜] (w : _root_.FreeGroup α) :
    symRel 𝕜 w ∈ brooksCountingKernel 𝕜 α := by
  rw [mem_brooksCountingKernel_iff, sigma_def, LinearMap.comp_apply, sigma1_symRel_eq_zero,
    map_zero]

/-- Every symmetrized extension relation `symExt 𝕜 w` lies in `brooksCountingKernel 𝕜 α`. -/
theorem symExt_mem_brooksCountingKernel [Fintype α] (𝕜 : Type*) [NormedField 𝕜]
    (w : _root_.FreeGroup α) : symExt 𝕜 w ∈ brooksCountingKernel 𝕜 α := by
  rw [mem_brooksCountingKernel_iff, sigma_def, LinearMap.comp_apply, sigma2_def,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_brooksBoundedKernel_iff]
  have hsym_bdd : symExt 𝕜 w ∈ boundedKernel 𝕜 α := by
    rw [symExt_def]
    exact (boundedKernel 𝕜 α).sub_mem (leftExt_mem_boundedKernel 𝕜 w)
      (rightExt_mem_boundedKernel 𝕜 w⁻¹)
  obtain ⟨C, hC⟩ := mem_boundedKernel_iff.mp hsym_bdd
  refine ⟨‖(2 : 𝕜)‖ * C, fun v ↦ ?_⟩
  have hval := congrArg (fun f : countingSubmodule 𝕜 α ↦ f.1 v) (sigma1_symExt_eq_two_smul 𝕜 w)
  simp only [Submodule.coe_inclusion, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hval
  rw [hval, norm_mul]; exact mul_le_mul_of_nonneg_left (hC v) (norm_nonneg (2 : 𝕜))

end SymmetryRelations

section BrooksBasisSets

variable {α : Type*}

/-- The Brooks pre-basis set `W_Br' = (W̄ ∪ {a₁, a₂}) \ {1}`. -/
def brooksPreWords (a₁ a₂ : α) : Set (_root_.FreeGroup α) :=
  (basisWords a₁ a₂ ∪ {_root_.FreeGroup.of a₁, _root_.FreeGroup.of a₂}) \ {1}

/-- Definitional unfolding of `FreeGroup.brooksPreWords`. -/
theorem brooksPreWords_def (a₁ a₂ : α) :
    brooksPreWords a₁ a₂ =
      (basisWords a₁ a₂ ∪ {_root_.FreeGroup.of a₁, _root_.FreeGroup.of a₂}) \ {1} := by rfl

@[simp, grind =] theorem mem_brooksPreWords_iff (a₁ a₂ : α) (w : _root_.FreeGroup α) :
    w ∈ brooksPreWords a₁ a₂ ↔
      (w ∈ basisWords a₁ a₂ ∨ w = _root_.FreeGroup.of a₁ ∨ w = _root_.FreeGroup.of a₂) ∧ w ≠ 1 := by
  rfl

/-- Predicate specifying a Brooks basis representative set `W ⊆ brooksPreWords a₁ a₂` choosing
exactly one member from each inverse pair `{w, w⁻¹}` for `w ∈ brooksPreWords a₁ a₂`. -/
def IsBrooksBasisSet (a₁ a₂ : α) (W : Set (_root_.FreeGroup α)) : Prop :=
  W ⊆ brooksPreWords a₁ a₂ ∧ ∀ w ∈ brooksPreWords a₁ a₂, ({w, w⁻¹} ∩ W).ncard = 1

/-- Definitional unfolding of `FreeGroup.IsBrooksBasisSet`. -/
theorem isBrooksBasisSet_def (a₁ a₂ : α) (W : Set (_root_.FreeGroup α)) :
    IsBrooksBasisSet a₁ a₂ W =
      (W ⊆ brooksPreWords a₁ a₂ ∧ ∀ w ∈ brooksPreWords a₁ a₂, ({w, w⁻¹} ∩ W).ncard = 1) := by rfl

@[simp, grind =] theorem isBrooksBasisSet_iff {a₁ a₂ : α} {W : Set (_root_.FreeGroup α)} :
    IsBrooksBasisSet a₁ a₂ W ↔
      W ⊆ brooksPreWords a₁ a₂ ∧ ∀ w ∈ brooksPreWords a₁ a₂, ({w, w⁻¹} ∩ W).ncard = 1 := by
  rfl

/-- Characterization
`brooksPreWords a₁ a₂ = (basisPreWords a₁ a₂ ∪ {of a₁, (of a₁)⁻¹}) \ {1}`. -/
theorem brooksPreWords_eq (a₁ a₂ : α) :
    brooksPreWords a₁ a₂ =
      (basisPreWords a₁ a₂ ∪ {_root_.FreeGroup.of a₁, (_root_.FreeGroup.of a₁)⁻¹}) \ {1} := by
  classical
  ext w
  simp only [mem_brooksPreWords_iff, mem_basisWords_iff, Set.mem_sdiff, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨(⟨hw | rfl, _⟩ | rfl | rfl), hne1⟩
    · exact ⟨Or.inl hw, hne1⟩
    · exact ⟨Or.inr (Or.inr rfl), hne1⟩
    · exact ⟨Or.inr (Or.inl rfl), hne1⟩
    · by_cases h : a₁ = a₂
      · subst h; exact ⟨Or.inr (Or.inl rfl), hne1⟩
      · exact ⟨Or.inl (of_mem_basisPreWords_of_ne (Ne.symm h)), hne1⟩
  · rintro ⟨hw | rfl | rfl, hne1⟩
    · by_cases h : w = _root_.FreeGroup.of a₂
      · exact ⟨Or.inr (Or.inr h), hne1⟩
      · exact ⟨Or.inl ⟨Or.inl hw, h⟩, hne1⟩
    · exact ⟨Or.inr (Or.inl rfl), hne1⟩
    · have hne : (_root_.FreeGroup.of a₁)⁻¹ ≠ _root_.FreeGroup.of a₂ := fun heq ↦ by
        have := congrArg _root_.FreeGroup.toWord heq
        simp [_root_.FreeGroup.of, _root_.FreeGroup.invRev] at this
      exact ⟨Or.inl ⟨Or.inr rfl, hne⟩, hne1⟩

/-- `brooksPreWords a₁ a₂` is invariant under inversion. -/
theorem inv_mem_brooksPreWords_iff {a₁ a₂ : α} (w : _root_.FreeGroup α) :
    w⁻¹ ∈ brooksPreWords a₁ a₂ ↔ w ∈ brooksPreWords a₁ a₂ := by
  rw [brooksPreWords_eq]
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    inv_mem_basisPreWords_iff, inv_eq_one]
  constructor
  · rintro ⟨h | h | h, hne⟩
    · exact ⟨Or.inl h, hne⟩
    · exact ⟨Or.inr (Or.inr (inv_eq_iff_eq_inv.mp h)), hne⟩
    · exact ⟨Or.inr (Or.inl (by simpa using congrArg Inv.inv h)), hne⟩
  · rintro ⟨h | h | h, hne⟩
    · exact ⟨Or.inl h, hne⟩
    · exact ⟨Or.inr (Or.inr (by simp [h])), hne⟩
    · exact ⟨Or.inr (Or.inl (by simp [h])), hne⟩

/-- There exists a canonical Brooks basis representative set `W` satisfying
`IsBrooksBasisSet a₁ a₂ W`. -/
theorem exists_isBrooksBasisSet (a₁ a₂ : α) :
    ∃ W : Set (_root_.FreeGroup α), IsBrooksBasisSet a₁ a₂ W := by
  refine ⟨{w ∈ brooksPreWords a₁ a₂ | WellOrderingRel w w⁻¹}, fun _ hw ↦ hw.1, fun w hw ↦ ?_⟩
  have hne1 : w ≠ 1 := (mem_brooksPreWords_iff a₁ a₂ w).mp hw |>.2
  have hwinv_mem : w⁻¹ ∈ brooksPreWords a₁ a₂ := (inv_mem_brooksPreWords_iff w).mpr hw
  rw [ncard_pair_inter_eq_one_iff hne1]
  rcases trichotomous_of WellOrderingRel w w⁻¹ with hlt | heq | hgt
  · exact Or.inl ⟨⟨hw, hlt⟩, fun h ↦ asymm_of WellOrderingRel hlt (by simpa using h.2)⟩
  · exact (inv_ne_self_of_ne_one hne1 heq.symm).elim
  · exact Or.inr ⟨fun h ↦ asymm_of WellOrderingRel hgt h.2, ⟨hwinv_mem, by simpa using hgt⟩⟩

/-- Every element of `brooksPreWords a₁ a₂` outside `{of a₁, (of a₁)⁻¹, of a₂, (of a₂)⁻¹}` lies in
`basisWords a₁ a₂` together with its inverse. -/
theorem mem_basisWords_and_inv_mem_basisWords_of_mem_brooksPreWords {a₁ a₂ : α}
    {w : _root_.FreeGroup α} (hw : w ∈ brooksPreWords a₁ a₂)
    (hne : w ∉ ({_root_.FreeGroup.of a₁, (_root_.FreeGroup.of a₁)⁻¹,
      _root_.FreeGroup.of a₂, (_root_.FreeGroup.of a₂)⁻¹} : Set (_root_.FreeGroup α))) :
    w ∈ basisWords a₁ a₂ ∧ w⁻¹ ∈ basisWords a₁ a₂ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  rcases hne with ⟨hne1, hne1inv, hne2, hne2inv⟩
  have hw_bas : w ∈ basisWords a₁ a₂ := by
    rcases (mem_brooksPreWords_iff a₁ a₂ w).mp hw with ⟨h | h | h, _⟩
    · exact h
    · exact (hne1 h).elim
    · exact (hne2 h).elim
  have hw_pre : w ∈ basisPreWords a₁ a₂ := by
    rcases (mem_basisWords_iff a₁ a₂ w).mp hw_bas with ⟨h | h, _⟩
    · exact h
    · exact (hne1inv h).elim
  exact ⟨hw_bas, (mem_basisWords_iff a₁ a₂ w⁻¹).mpr
    ⟨Or.inl ((inv_mem_basisPreWords_iff w).mpr hw_pre), fun h ↦ hne2inv (by rw [← inv_inv w, h])⟩⟩

end BrooksBasisSets

end FreeGroup

end Papers.arxiv_2306_15520
