module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2303_15088.RankOneDecomposition

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Papers.arxiv_2303_15088.HeisenbergCapability
import Papers.arxiv_2303_15088.RankOneCapabilityModels

/-!
# Capability Criterion for Rank-One Nilpotent Lie Superalgebras

Formalization of the capability necessity and full classification theorem `\label{th4.4,th5a}`
(lines 200–202) in Section 1 of Ibrahem Yakzan Hasan and Rudra Narayan Padhan, "Finite-dimensional
nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear maps"
(`arXiv:2303.15088`):

- `isCapable_iff_of_isNilpotent_finrank_derived_eq_one` and
  `rank_one_nilpotent_classification_and_capable` (`\label{th4.4,th5a}`): over a quadratically
  closed field `F` with `char F ≠ 2, 3`, a finite-dimensional nilpotent Lie superalgebra `(L, ℒ)`
  of superdimension `(k | l)` with `1`-dimensional derived subalgebra decomposes as
  `H(m, n) × A(k - 2m - 1 | l - n)` (`1 ≤ m + n`) or `H_m × A(k - m | l - m - 1)` (`1 ≤ m`), and
  is capable if and only if `(L, ℒ) ≅ H(1, 0) × A(k - 3 | l)` or
  `(L, ℒ) ≅ H_1 × A(k - 1 | l - 2)`.

## Main declarations

- `Papers.«arxiv-2303.15088».isCapable_iff_of_isNilpotent_finrank_derived_eq_one`
- `Papers.«arxiv-2303.15088».rank_one_nilpotent_classification_and_capable`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

section Helpers

private lemma bracket_eq_zero_of_mem_center_left {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {x : L} (hx : x ∈ centerSubmodule ℒ) (y : L) : bracket ℒ x y = 0 :=
  (mem_centerSubmodule_iff ℒ).mp hx y

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp


private lemma exists_centralExt_of_isCapable {F : Type*} {L : Type*}
    [Field F] [AddCommGroup L] [Module F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hcap : IsCapable.{u} ℒ) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module F E)
      (ℰ : ZMod 2 → Submodule F E) (_ : DirectSum.Decomposition ℰ) (_ : LieSuperalgebra F ℰ)
      (p : Hom _ ℰ ℒ), Function.Surjective p ∧ p.kerSubmodule = centerSubmodule ℰ := by
  rw [isCapable_def] at hcap
  rcases hcap with ⟨E, _, _, ℰ, _, _, ⟨e⟩⟩
  let _ := decompositionQuotientGrading ℰ (isGradedIdeal_centerSubmodule ℰ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℰ (isGradedIdeal_centerSubmodule ℰ)
  refine ⟨E, inferInstance, inferInstance, ℰ, inferInstance, inferInstance,
    e.symm.toHom.comp (mkQ ℰ (isGradedIdeal_centerSubmodule ℰ)), ?_, ?_⟩
  · intro l
    obtain ⟨q, hq⟩ := e.symm.surjective l
    obtain ⟨x, hx⟩ := mkQ_surjective ℰ (isGradedIdeal_centerSubmodule ℰ) q
    exact ⟨x, by rw [Hom.comp_apply, LieSuperalgebra.Equiv.coe_toHom, hx, hq]⟩
  · ext z
    have h0 : e.symm 0 = 0 := map_zero e.symm
    rw [Hom.mem_kerSubmodule_iff, Hom.comp_apply, LieSuperalgebra.Equiv.coe_toHom, ← h0,
      e.symm.injective.eq_iff, mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]

private lemma bracket_mem_center_of_map_bracket_eq_zero {F E L : Type*} [Field F]
    [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hker : p.kerSubmodule = centerSubmodule ℰ) {x y : E}
    (hbr : bracket ℒ (p x) (p y) = 0) :
    bracket ℰ x y ∈ centerSubmodule ℰ := by
  rw [← hker, Hom.mem_kerSubmodule_iff, p.map_bracket, hbr]

private lemma sub_mem_center_of_map_eq {F E L : Type*} [Field F]
    [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hker : p.kerSubmodule = centerSubmodule ℰ) {x y : E}
    (heq : p x = p y) :
    x - y ∈ centerSubmodule ℰ := by
  rw [← hker, Hom.mem_kerSubmodule_iff, map_sub, heq, sub_self]

private lemma bracket_triple_eq_zero_of_map {F E L : Type*} [Field F]
    [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hker : p.kerSubmodule = centerSubmodule ℰ) (a : E) {b c : E}
    (hbc : bracket ℒ (p b) (p c) = 0) :
    bracket ℰ a (bracket ℰ b c) = 0 :=
  bracket_eq_zero_of_mem_center_right ℰ a
    (bracket_mem_center_of_map_bracket_eq_zero p hker hbc)

private lemma bracket_eq_zero_of_comm_factors {F E L : Type*} [Field F]
    [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hker : p.kerSubmodule = centerSubmodule ℰ)
    {i j k : ZMod 2} {x a b : E} (hx : x ∈ ℰ i) (ha : a ∈ ℰ j) (hb : b ∈ ℰ k)
    (hbx : bracket ℒ (p b) (p x) = 0) (hxa : bracket ℒ (p x) (p a) = 0) :
    bracket ℰ x (bracket ℰ a b) = 0 := by
  have hcyc := bracket_jacobi_cyclic ℰ hx ha hb
  rw [bracket_triple_eq_zero_of_map p hker a hbx,
      bracket_triple_eq_zero_of_map p hker b hxa,
      smul_zero, smul_zero, add_zero, add_zero] at hcyc
  rcases Int.units_eq_one_or (koszulSign i k) with h | h
  · simpa [h] using hcyc
  · simpa [h] using hcyc

end Helpers


/-! ### Capability necessity for `H(m, n) × A(a | b)` and `H_m × A(a | b)` -/

section CapabilityNecessity

private lemma isCapable_left_of_directProdGrading_heisenberg_abelian
    {F : Type*} {H A : Type u} [Field F]
    [AddCommGroup H] [Module F H] [AddCommGroup A] [Module F A]
    (ℋ : ZMod 2 → Submodule F H) (𝒜 : ZMod 2 → Submodule F A)
    [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]
    [DirectSum.Decomposition 𝒜] [LieSuperalgebra F 𝒜]
    (hHeis : IsHeisenberg ℋ) (hab : IsAbelian 𝒜)
    (hcap :
      let _ := decompositionDirectProdGrading ℋ 𝒜
      let _ := prod ℋ 𝒜
      IsCapable.{u} (directProdGrading ℋ 𝒜)) :
    IsCapable.{u} ℋ := by
  let _ := decompositionDirectProdGrading ℋ 𝒜
  let _ := prod ℋ 𝒜
  rcases exists_centralExt_of_isCapable hcap with ⟨E, _, _, ℰ, _, _, p, hp_surj, hp_ker⟩
  let q₁ : Hom _ ℰ ℋ := (fst ℋ 𝒜).comp p
  let q₂ : Hom _ ℰ 𝒜 := (snd ℋ 𝒜).comp p
  have hK₂_graded : IsGradedSubmodule ℰ q₂.kerSubmodule := fun i x hx ↦ by
    rw [Hom.mem_kerSubmodule_iff] at hx ⊢
    rw [← q₂.proj_map i x, hx, map_zero]
  have hK₂_br :
      ∀ x ∈ q₂.kerSubmodule, ∀ y ∈ q₂.kerSubmodule, bracket ℰ x y ∈ q₂.kerSubmodule :=
    fun x hx y _ ↦ by
      rw [Hom.mem_kerSubmodule_iff, q₂.map_bracket, (Hom.mem_kerSubmodule_iff _).mp hx,
        map_zero, LinearMap.zero_apply]
  let ℰ₀ := subGrading ℰ q₂.kerSubmodule
  let _ := decompositionSubGrading ℰ hK₂_graded
  let _ := subalgebra ℰ hK₂_graded hK₂_br
  let p₀ : Hom _ ℰ₀ ℋ :=
    { toLinearMap := q₁.toLinearMap.comp q₂.kerSubmodule.subtype
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i x hx ↦ by
        rw [add_zero]
        have hxE : (x : E) ∈ ℰ i := hx
        exact q₁.map_mem_grading hxE
      map_bracket' := fun x y ↦ q₁.map_bracket x.1 y.1 }
  have hp₀_apply : ∀ x : ↥q₂.kerSubmodule, p₀ x = (p x.1).1 := fun x ↦ by
    change q₁ x.1 = (p x.1).1
    rw [Hom.comp_apply, fst_apply]
  have hp₀_surj : Function.Surjective p₀ := fun h ↦ by
    obtain ⟨e, he⟩ := hp_surj (h, 0)
    have he₂ : e ∈ q₂.kerSubmodule := by
      rw [Hom.mem_kerSubmodule_iff, Hom.comp_apply, snd_apply, he]
    refine ⟨⟨e, he₂⟩, ?_⟩
    rw [hp₀_apply, he]
  have hp₀_ker : p₀.kerSubmodule ≤ centerSubmodule ℰ₀ := fun z hz ↦ by
    rw [Hom.mem_kerSubmodule_iff, hp₀_apply] at hz
    have hz₂ : (p z.1).2 = 0 := by
      have hk := (Hom.mem_kerSubmodule_iff q₂).mp z.2
      rwa [Hom.comp_apply, snd_apply] at hk
    have hpz : p z.1 = 0 := Prod.ext hz hz₂
    have hzZ : z.1 ∈ centerSubmodule ℰ := by rwa [← hp_ker, Hom.mem_kerSubmodule_iff]
    exact (mem_centerSubmodule_iff ℰ₀).mpr fun w ↦
      Subtype.ext ((mem_centerSubmodule_iff ℰ).mp hzZ w.1)
  have h_lift_comm : ∀ h ∈ derivedSubmodule ℋ,
      ∃ d ∈ q₂.kerSubmodule, p d = (h, 0) ∧ ∀ w ∈ q₁.kerSubmodule, bracket ℰ d w = 0 := by
    intro h hh
    rw [derivedSubmodule_def] at hh
    refine Submodule.span_induction ?_
      ⟨0, zero_mem _, by rw [map_zero]; rfl, fun w _ ↦ by rw [map_zero, LinearMap.zero_apply]⟩
      (fun a b _ _ ⟨d₁, hd₁, hp₁, hc₁⟩ ⟨d₂, hd₂, hp₂, hc₂⟩ ↦
        ⟨d₁ + d₂, add_mem hd₁ hd₂, by rw [map_add, hp₁, hp₂, Prod.mk_add_mk, add_zero],
          fun w hw ↦ by rw [map_add, LinearMap.add_apply, hc₁ w hw, hc₂ w hw, add_zero]⟩)
      (fun r a _ ⟨d, hd, hpd, hc⟩ ↦
        ⟨r • d, Submodule.smul_mem _ r hd, by rw [map_smul, hpd, Prod.smul_mk, smul_zero],
          fun w hw ↦ by rw [map_smul, LinearMap.smul_apply, hc w hw, smul_zero]⟩) hh
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨u, hu⟩ := hp_surj (x, 0)
    obtain ⟨v, hv⟩ := hp_surj (y, 0)
    have hpd : p (bracket ℰ u v) = (bracket ℋ x y, 0) := by
      rw [p.map_bracket, hu, hv, prod_bracket_apply, (isAbelian_iff 𝒜).mp hab 0 0]
    refine ⟨bracket ℰ u v, ?_, hpd, fun w hw ↦ ?_⟩
    · rw [Hom.mem_kerSubmodule_iff, Hom.comp_apply, snd_apply, hpd]
    · have hhom : ∀ {i j k : ZMod 2} {a b c : E},
          a ∈ ℰ i → b ∈ ℰ j → c ∈ ℰ k → q₁ c = 0 → bracket ℰ (bracket ℰ a b) c = 0 := by
        intro i j k a b c ha hb hc hqc
        have hqc' : (p c).1 = 0 := by rwa [Hom.comp_apply, fst_apply] at hqc
        have hbc : bracket (directProdGrading ℋ 𝒜) (p b) (p c) = 0 := by
          rw [prod_bracket_apply, hqc', map_zero]
          exact Prod.ext rfl ((isAbelian_iff 𝒜).mp hab _ _)
        have hca : bracket (directProdGrading ℋ 𝒜) (p c) (p a) = 0 := by
          rw [prod_bracket_apply, hqc', map_zero, LinearMap.zero_apply]
          exact Prod.ext rfl ((isAbelian_iff 𝒜).mp hab _ _)
        have hcb_ab := bracket_eq_zero_of_comm_factors p hp_ker hc ha hb hbc hca
        exact (bracket_eq_zero_comm_of_mem ℰ (bracket_mem_grading ha hb) hc).mpr hcb_ab
      have hq1w : ∀ k : ZMod 2, q₁ (proj ℰ k w) = 0 := fun k ↦ by
        rw [← q₁.proj_map k w, (Hom.mem_kerSubmodule_iff _).mp hw, map_zero]
      rw [← proj_zero_add_proj_one ℰ u, ← proj_zero_add_proj_one ℰ v, ← proj_zero_add_proj_one ℰ w]
      simp only [map_add, LinearMap.add_apply,
        hhom (proj_mem ℰ 0 u) (proj_mem ℰ 0 v) (proj_mem ℰ 0 w) (hq1w 0),
        hhom (proj_mem ℰ 0 u) (proj_mem ℰ 0 v) (proj_mem ℰ 1 w) (hq1w 1),
        hhom (proj_mem ℰ 0 u) (proj_mem ℰ 1 v) (proj_mem ℰ 0 w) (hq1w 0),
        hhom (proj_mem ℰ 0 u) (proj_mem ℰ 1 v) (proj_mem ℰ 1 w) (hq1w 1),
        hhom (proj_mem ℰ 1 u) (proj_mem ℰ 0 v) (proj_mem ℰ 0 w) (hq1w 0),
        hhom (proj_mem ℰ 1 u) (proj_mem ℰ 0 v) (proj_mem ℰ 1 w) (hq1w 1),
        hhom (proj_mem ℰ 1 u) (proj_mem ℰ 1 v) (proj_mem ℰ 0 w) (hq1w 0),
        hhom (proj_mem ℰ 1 u) (proj_mem ℰ 1 v) (proj_mem ℰ 1 w) (hq1w 1), add_zero]
  refine IsCapable.of_isCentralExtension_center_eq_bot ⟨hp₀_surj, hp₀_ker⟩ (eq_bot_iff.mpr ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe] at hz
  have hp₀z_cen : p₀ z ∈ centerSubmodule ℋ := (mem_centerSubmodule_iff ℋ).mpr fun h ↦ by
    obtain ⟨w, hw⟩ := hp₀_surj h
    rw [← hw, ← p₀.map_bracket, (mem_centerSubmodule_iff ℰ₀).mp hz w, map_zero]
  have hp₀z_der : p₀ z ∈ derivedSubmodule ℋ :=
    ((isHeisenberg_iff ℋ).mp hHeis).1 ▸ hp₀z_cen
  obtain ⟨d, hdK₂, hpd, hd_comm⟩ := h_lift_comm (p₀ z) hp₀z_der
  have hz₂ : (p z.1).2 = 0 := by
    have hk := (Hom.mem_kerSubmodule_iff q₂).mp z.2
    rwa [Hom.comp_apply, snd_apply] at hk
  have hpz1 : p z.1 = (p₀ z, 0) := Prod.ext (hp₀_apply z).symm hz₂
  have hzd_cen : z.1 - d ∈ centerSubmodule ℰ :=
    sub_mem_center_of_map_eq p hp_ker (hpz1.trans hpd.symm)
  have hz1_cen : z.1 ∈ centerSubmodule ℰ := (mem_centerSubmodule_iff ℰ).mpr fun e ↦ by
    obtain ⟨e₀, he₀⟩ := hp_surj ((p e).1, 0)
    have he₀K₂ : e₀ ∈ q₂.kerSubmodule := by
      rw [Hom.mem_kerSubmodule_iff, Hom.comp_apply, snd_apply, he₀]
    have hee₀K₁ : e - e₀ ∈ q₁.kerSubmodule := by
      rw [Hom.mem_kerSubmodule_iff, map_sub, sub_eq_zero, Hom.comp_apply, Hom.comp_apply,
        fst_apply, fst_apply, he₀]
    have h1 : bracket ℰ z.1 e₀ = 0 :=
      congrArg Subtype.val ((mem_centerSubmodule_iff ℰ₀).mp hz ⟨e₀, he₀K₂⟩)
    have h2 : bracket ℰ z.1 (e - e₀) = 0 := by
      rw [← sub_add_cancel z.1 d, map_add, LinearMap.add_apply,
        bracket_eq_zero_of_mem_center_left ℰ hzd_cen _, hd_comm _ hee₀K₁, zero_add]
    rw [← add_sub_cancel e₀ e, map_add, h1, h2, zero_add]
  rw [← hp_ker, Hom.mem_kerSubmodule_iff] at hz1_cen
  simp only [Submodule.mem_bot]
  change p₀ z = 0
  rw [hp₀_apply, hz1_cen]; rfl

private lemma isCapable_evenHeisenbergModel_prod_abelian_iff
    (F : Type u) [Field F] [NeZero (2 : F)] [NeZero (3 : F)]
    {m n a b : ℕ} (hmn : 1 ≤ m + n) :
    let _ := evenHeisenbergModel F m n
    let _ := abelianModel F a b
    let _ := decompositionDirectProdGrading (evenHeisenbergGrading F m n) (abelianGrading F a b)
    let _ := prod (evenHeisenbergGrading F m n) (abelianGrading F a b)
    IsCapable.{u} (directProdGrading (evenHeisenbergGrading F m n) (abelianGrading F a b)) ↔
      m = 1 ∧ n = 0 := by
  let _ := evenHeisenbergModel F m n
  let _ := abelianModel F a b
  let _ := decompositionDirectProdGrading (evenHeisenbergGrading F m n) (abelianGrading F a b)
  let _ := prod (evenHeisenbergGrading F m n) (abelianGrading F a b)
  refine ⟨fun hcap ↦ ?_, fun ⟨hm1, hn0⟩ ↦ ?_⟩
  · have hH_cap : IsCapable.{u} (evenHeisenbergGrading F m n) :=
      isCapable_left_of_directProdGrading_heisenberg_abelian
        (evenHeisenbergGrading F m n) (abelianGrading F a b)
        ((isEvenCenterHeisenberg_iff _).mp (isEvenCenterHeisenberg_evenHeisenbergModel F hmn)).1
        (isAbelian_abelianModel F a b) hcap
    exact (isCapable_evenHeisenbergModel_iff F hmn).mp hH_cap
  · subst hm1; subst hn0
    exact isCapable_evenHeisenbergModel_one_zero_prod_abelianModel F a b

private lemma isCapable_oddHeisenbergModel_prod_abelian_iff
    (F : Type u) [Field F] {m a b : ℕ} (hm : 1 ≤ m) :
    let _ := oddHeisenbergModel F m
    let _ := abelianModel F a b
    let _ := decompositionDirectProdGrading (oddHeisenbergGrading F m) (abelianGrading F a b)
    let _ := prod (oddHeisenbergGrading F m) (abelianGrading F a b)
    IsCapable.{u} (directProdGrading (oddHeisenbergGrading F m) (abelianGrading F a b)) ↔
      m = 1 := by
  let _ := oddHeisenbergModel F m
  let _ := abelianModel F a b
  let _ := decompositionDirectProdGrading (oddHeisenbergGrading F m) (abelianGrading F a b)
  let _ := prod (oddHeisenbergGrading F m) (abelianGrading F a b)
  refine ⟨fun hcap ↦ ?_, fun hm1 ↦ ?_⟩
  · have hH_cap : IsCapable.{u} (oddHeisenbergGrading F m) :=
      isCapable_left_of_directProdGrading_heisenberg_abelian
        (oddHeisenbergGrading F m) (abelianGrading F a b)
        ((isOddCenterHeisenberg_iff _).mp (isOddCenterHeisenberg_oddHeisenbergModel F hm)).1
        (isAbelian_abelianModel F a b) hcap
    exact (isCapable_oddHeisenbergModel_iff F hm).mp hH_cap
  · subst hm1
    exact isCapable_oddHeisenbergModel_one_prod_abelianModel F a b

end CapabilityNecessity

/-! ### Main Theorem (`\label{th4.4,th5a}`) and capability criterion -/

section MainTheorem

/-- **Capability Criterion (Theorem `\label{th4.4,th5a}`)**: Over a quadratically closed field
`F` (`F : Type u`) with `char F ≠ 2, 3`, a finite-dimensional nilpotent Lie superalgebra `(L, ℒ)`
of superdimension `(k | l)` with `1`-dimensional derived subalgebra is capable in universe `u` if
and only if `(L, ℒ)` is isomorphic either to `H(1, 0) × A(k - 3 | l)` (with `3 ≤ k`) or to
`H_1 × A(k - 1 | l - 2)` (with `1 ≤ k`, `2 ≤ l`). -/
theorem isCapable_iff_of_isNilpotent_finrank_derived_eq_one
    {F : Type u} {L : Type*} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a)
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {k l : ℕ}
    (hnil : IsNilpotentLieSuperalgebra ℒ)
    (hk : Module.finrank F ↥(ℒ 0) = k)
    (hl : Module.finrank F ↥(ℒ 1) = l)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 1) :
    IsCapable.{u} ℒ ↔
      (3 ≤ k ∧ Nonempty (
        let _ := evenHeisenbergModel F 1 0
        let _ := abelianModel F (k - 3) l
        let _ := decompositionDirectProdGrading
          (evenHeisenbergGrading F 1 0) (abelianGrading F (k - 3) l)
        let _ := prod (evenHeisenbergGrading F 1 0) (abelianGrading F (k - 3) l)
        LieSuperalgebra.Equiv F ℒ (directProdGrading
          (evenHeisenbergGrading F 1 0) (abelianGrading F (k - 3) l)))) ∨
      (1 ≤ k ∧ 2 ≤ l ∧ Nonempty (
        let _ := oddHeisenbergModel F 1
        let _ := abelianModel F (k - 1) (l - 2)
        let _ := decompositionDirectProdGrading
          (oddHeisenbergGrading F 1) (abelianGrading F (k - 1) (l - 2))
        let _ := prod (oddHeisenbergGrading F 1) (abelianGrading F (k - 1) (l - 2))
        LieSuperalgebra.Equiv F ℒ (directProdGrading
          (oddHeisenbergGrading F 1) (abelianGrading F (k - 1) (l - 2))))) := by
  have hfinD : FiniteDimensional F (derivedSubmodule ℒ) :=
    Module.finite_of_finrank_pos (hdim ▸ Nat.zero_lt_one)
  have hsum := finrank_inf_zero_add_finrank_inf_one ℒ (isGradedSubmodule_derivedSubmodule ℒ)
  rw [hdim] at hsum
  have hr_le : Module.finrank F ↥(ℒ 0 ⊓ derivedSubmodule ℒ) ≤ 1 := by omega
  refine ⟨fun hcap ↦ ?_, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le with hr0 | hr1
    · have hs1 : Module.finrank F ↥(ℒ 1 ⊓ derivedSubmodule ℒ) = 1 := by omega
      rcases rank_one_nilpotent_iso_oddHeisenberg_prod_abelian hnil hk hl hdim hs1 with
        ⟨m, hm, hmk, hm1l, ⟨e⟩⟩
      let _ := oddHeisenbergModel F m
      let _ := abelianModel F (k - m) (l - m - 1)
      let _ := decompositionDirectProdGrading
        (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))
      let _ := prod (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))
      have hcap_prod : IsCapable.{u}
          (directProdGrading (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))) :=
        (e.isCapable_iff).mp hcap
      have hm1 : m = 1 := (isCapable_oddHeisenbergModel_prod_abelian_iff F hm).mp hcap_prod
      subst hm1
      have hsub : l - 1 - 1 = l - 2 := by omega
      rw [hsub] at e
      exact Or.inr ⟨hmk, hm1l, ⟨e⟩⟩
    · rcases rank_one_nilpotent_iso_evenHeisenberg_prod_abelian hsq hnil hk hl hdim hr1 with
        ⟨m, n, hmn, h2m1, hnl, ⟨e⟩⟩
      let _ := evenHeisenbergModel F m n
      let _ := abelianModel F (k - 2 * m - 1) (l - n)
      let _ := decompositionDirectProdGrading
        (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))
      let _ := prod (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))
      have hcap_prod : IsCapable.{u}
          (directProdGrading
            (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))) :=
        (e.isCapable_iff).mp hcap
      obtain ⟨hm1, hn0⟩ := (isCapable_evenHeisenbergModel_prod_abelian_iff F hmn).mp hcap_prod
      subst hm1; subst hn0
      have hsub1 : k - 2 * 1 - 1 = k - 3 := by omega
      have hsub2 : l - 0 = l := by omega
      rw [hsub1, hsub2] at e
      exact Or.inl ⟨by omega, ⟨e⟩⟩
  · rintro (⟨_, ⟨e⟩⟩ | ⟨_, _, ⟨e⟩⟩)
    · let _ := evenHeisenbergModel F 1 0
      let _ := abelianModel F (k - 3) l
      let _ := decompositionDirectProdGrading
        (evenHeisenbergGrading F 1 0) (abelianGrading F (k - 3) l)
      let _ := prod (evenHeisenbergGrading F 1 0) (abelianGrading F (k - 3) l)
      exact (e.isCapable_iff).mpr
        (isCapable_evenHeisenbergModel_one_zero_prod_abelianModel F (k - 3) l)
    · let _ := oddHeisenbergModel F 1
      let _ := abelianModel F (k - 1) (l - 2)
      let _ := decompositionDirectProdGrading
        (oddHeisenbergGrading F 1) (abelianGrading F (k - 1) (l - 2))
      let _ := prod (oddHeisenbergGrading F 1) (abelianGrading F (k - 1) (l - 2))
      exact (e.isCapable_iff).mpr
        (isCapable_oddHeisenbergModel_one_prod_abelianModel F (k - 1) (l - 2))

/-- **Theorem `\label{th4.4,th5a}`**: Let `(L, ℒ)` be a finite-dimensional nilpotent Lie
superalgebra over a quadratically closed field `F` (`F : Type u`) with `char F ≠ 2, 3`, of
superdimension `(k | l)` and `1`-dimensional derived subalgebra `derivedSubmodule ℒ` of
superdimension `(r | s)` (`r + s = 1`).
1. If `r = 1, s = 0`, then `L ≅ H(m, n) × A(k - 2m - 1 | l - n)` for some `m, n` with `1 ≤ m + n`.
2. If `r = 0, s = 1`, then `L ≅ H_m × A(k - m | l - m - 1)` for some `m` with `1 ≤ m`.
3. `L` is capable iff `L ≅ H(1, 0) × A(k - 3 | l)` or `L ≅ H_1 × A(k - 1 | l - 2)`. -/
theorem rank_one_nilpotent_classification_and_capable
    {F : Type u} {L : Type*} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a)
    [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {k l : ℕ}
    (hnil : IsNilpotentLieSuperalgebra ℒ)
    (hk : Module.finrank F ↥(ℒ 0) = k)
    (hl : Module.finrank F ↥(ℒ 1) = l)
    (hdim : Module.finrank F (derivedSubmodule ℒ) = 1) :
    (Module.finrank F ↥(ℒ 0 ⊓ derivedSubmodule ℒ) = 1 →
      ∃ m n : ℕ, 1 ≤ m + n ∧ 2 * m + 1 ≤ k ∧ n ≤ l ∧
        Nonempty (
          let _ := evenHeisenbergModel F m n
          let _ := abelianModel F (k - 2 * m - 1) (l - n)
          let _ := decompositionDirectProdGrading
            (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))
          let _ := prod (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))
          LieSuperalgebra.Equiv F ℒ (directProdGrading
            (evenHeisenbergGrading F m n) (abelianGrading F (k - 2 * m - 1) (l - n))))) ∧
    (Module.finrank F ↥(ℒ 1 ⊓ derivedSubmodule ℒ) = 1 →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ m + 1 ≤ l ∧
        Nonempty (
          let _ := oddHeisenbergModel F m
          let _ := abelianModel F (k - m) (l - m - 1)
          let _ := decompositionDirectProdGrading
            (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))
          let _ := prod (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))
          LieSuperalgebra.Equiv F ℒ (directProdGrading
            (oddHeisenbergGrading F m) (abelianGrading F (k - m) (l - m - 1))))) ∧
    (IsCapable.{u} ℒ ↔
      (3 ≤ k ∧ Nonempty (
        let _ := evenHeisenbergModel F 1 0
        let _ := abelianModel F (k - 3) l
        let _ := decompositionDirectProdGrading
          (evenHeisenbergGrading F 1 0) (abelianGrading F (k - 3) l)
        let _ := prod (evenHeisenbergGrading F 1 0) (abelianGrading F (k - 3) l)
        LieSuperalgebra.Equiv F ℒ (directProdGrading
          (evenHeisenbergGrading F 1 0) (abelianGrading F (k - 3) l)))) ∨
      (1 ≤ k ∧ 2 ≤ l ∧ Nonempty (
        let _ := oddHeisenbergModel F 1
        let _ := abelianModel F (k - 1) (l - 2)
        let _ := decompositionDirectProdGrading
          (oddHeisenbergGrading F 1) (abelianGrading F (k - 1) (l - 2))
        let _ := prod (oddHeisenbergGrading F 1) (abelianGrading F (k - 1) (l - 2))
        LieSuperalgebra.Equiv F ℒ (directProdGrading
          (oddHeisenbergGrading F 1) (abelianGrading F (k - 1) (l - 2)))))) :=
  ⟨fun hr ↦ rank_one_nilpotent_iso_evenHeisenberg_prod_abelian hsq hnil hk hl hdim hr,
   fun hs ↦ rank_one_nilpotent_iso_oddHeisenberg_prod_abelian hnil hk hl hdim hs,
   isCapable_iff_of_isNilpotent_finrank_derived_eq_one hsq hnil hk hl hdim⟩

end MainTheorem

end Papers.arxiv_2303_15088
