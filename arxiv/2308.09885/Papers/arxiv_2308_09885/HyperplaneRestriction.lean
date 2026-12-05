module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.LinearClassification
public import Papers.arxiv_2308_09885.WhitneyInvariants

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hyperplane Restriction and Classification of Restrictions

Formalization of hyperplane restriction `A / H_{α, a} = (A + H_{α, a}) / H_{α, a}`, the
non-essential restriction reduction `A / O`, and the repaired classification of hyperplane
restrictions (Section 6, lines 778–802) of Hang Cai, Houshan Fu, and Suijie
Wang, *One-element Extensions of Hyperplane Arrangements* (`arXiv:2308.09885`), under standard Lean
axioms:

- **Hyperplane restriction**: `arrRestrictHyp`, representing
  `A / H_{α, a} = (A + H_{α, a}) / H_{α, a}` (`\label{SEC4}`, line 781), together with its
  direct indexing `directRestrictHyp` over `{i : Fin m // ¬ H_{α, a} ⊆ H_i}`.
- **Non-essential restriction reduction**: `arrRestrictToNormalSpan`,
  `isEssentialSpaceArr_arrRestrictToNormalSpan`, `affineFlatOrderIsoNormalSpan`, and
  `charPolyExt_eq_X_pow_mul_arrRestrictToNormalSpan` (`\label{SEC4}`, lines 789–792).
- **Corollary 6.1 (repaired)**: `corollary_6_1_orderIso` and `corollary_6_1_repaired` under
  `X_{(α, a)} = X_{(α', a')}` (`\label{contraction}`, lines 794–802).

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`, `\label{SEC4}` lines
778–802).

## Formalization Notes

In Corollary 6.1 (`\label{contraction}`, lines 794–802), the literal hypothesis
`X_{(α, a)} ⊆ X_{(α', a')}` fails on Example 2.4 (`Papers/arxiv_2308_09885/ExamplesAndErrata.lean`);
replacing it by `X_{(α, a)} = X_{(α', a')}` yields `corollary_6_1_repaired`.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### 1. Hyperplane restriction `A / H_{α, a}` (`\label{SEC4}`, line 781) -/

section HyperplaneRestriction

variable {F : Type*} [Field F] {d m : ℕ}

/-- Nonvanishing of the linear functional on the appended hyperplane `H_{α, a}` when `α ≠ 0`. -/
lemma extendArr_last_lin_ne_zero (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    {α : Fin d → F} (hα : α ≠ 0) (a : F) :
    (extendArr A α a (Fin.last m)).1 ≠ 0 := by
  rw [extendArr_last, hypPair_def, ne_eq, dotForm_eq_zero_iff]
  exact hα

/-- The hyperplane `H_{α, a}` viewed as a flat of `A + H_{α, a}` when `α ≠ 0`. -/
@[expose] noncomputable def hypFlatInExtendArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) : AffineFlat (extendArr A α a) :=
  flatOfHyperplane (extendArr A α a) (Fin.last m) (extendArr_last_lin_ne_zero A hα a)

@[simp, grind =]
theorem set_hypFlatInExtendArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) :
    (hypFlatInExtendArr A α a hα).set = affineHyperplaneSet (hypPair α a) := by
  dsimp only [hypFlatInExtendArr]
  rw [set_flatOfHyperplane, extendArr_last]

/-- Hyperplane restriction `A / H_{α, a} = (A + H_{α, a}) / H_{α, a}` (`\label{SEC4}`,
line 781). -/
noncomputable def arrRestrictHyp (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) :
    {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)} →
      (↥(dirSubspace (hypFlatInExtendArr A α a hα)) →ₗ[F] F) × F :=
  arrRestrict (extendArr A α a) (hypFlatInExtendArr A α a hα)

@[simp, grind =]
theorem arrRestrictHyp_apply (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0)
    (k : {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}) :
    arrRestrictHyp A α a hα k =
      arrRestrict (extendArr A α a) (hypFlatInExtendArr A α a hα) k := by
  dsimp only [arrRestrictHyp]

/-- Direction subspace of `H_{α, a}` equals `ker (dotForm α)`. -/
lemma dirSubspace_hypFlatInExtendArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) :
    dirSubspace (hypFlatInExtendArr A α a hα) = LinearMap.ker (dotForm α) := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hb : basePoint (hypFlatInExtendArr A α a hα) ∈ affineHyperplaneSet (hypPair α a) := by
      rw [← set_hypFlatInExtendArr A α a hα]; exact basePoint_mem _
    have hbv :
        basePoint (hypFlatInExtendArr A α a hα) + v ∈ affineHyperplaneSet (hypPair α a) := by
      rw [← set_hypFlatInExtendArr A α a hα]
      exact (mem_affineFlat_set_iff_add_dirSubspace _).mpr ⟨⟨v, hv⟩, rfl⟩
    rw [hypPair_def, mem_affineHyperplaneSet_iff] at hb hbv
    rw [map_add, hb] at hbv
    exact LinearMap.mem_ker.mpr (add_left_cancel (hbv.trans (add_zero a).symm))
  · have hb : basePoint (hypFlatInExtendArr A α a hα) ∈ affineHyperplaneSet (hypPair α a) := by
      rw [← set_hypFlatInExtendArr A α a hα]; exact basePoint_mem _
    rw [hypPair_def, mem_affineHyperplaneSet_iff] at hb
    have hbv : basePoint (hypFlatInExtendArr A α a hα) + v ∈
        (hypFlatInExtendArr A α a hα).set := by
      rw [set_hypFlatInExtendArr A α a hα, hypPair_def, mem_affineHyperplaneSet_iff, map_add,
        hb, LinearMap.mem_ker.mp hv, add_zero]
    obtain ⟨w, hw⟩ := (mem_affineFlat_set_iff_add_dirSubspace _).mp hbv
    exact (add_left_cancel hw) ▸ w.2

/-- Dimension identity `dim H_{α, a} + 1 = d` for `α ≠ 0`. -/
lemma finrank_dirSubspace_hypFlatInExtendArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) :
    finrank F (dirSubspace (hypFlatInExtendArr A α a hα)) + 1 = d := by
  rw [dirSubspace_hypFlatInExtendArr]
  have hf : dotForm α ≠ 0 := by rwa [ne_eq, dotForm_eq_zero_iff]
  obtain ⟨v, hv⟩ : ∃ v : Fin d → F, dotForm α v ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  have htop : LinearMap.range (dotForm α) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun c ↦
      ⟨(c / dotForm α v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotForm α)
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  omega

/-- Direct indexing of `A / H_{α, a}` by `{i : Fin m // ¬ H_{α, a} ⊆ H_i}`. -/
noncomputable def directRestrictHyp (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) :
    {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)} →
      (↥(dirSubspace (hypFlatInExtendArr A α a hα)) →ₗ[F] F) × F :=
  fun i ↦
    ((A i.1).1.comp (dirSubspace (hypFlatInExtendArr A α a hα)).subtype,
      (A i.1).2 - (A i.1).1 (basePoint (hypFlatInExtendArr A α a hα)))

@[simp, grind =]
theorem directRestrictHyp_apply (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0)
    (i : {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}) :
    directRestrictHyp A α a hα i =
      ((A i.1).1.comp (dirSubspace (hypFlatInExtendArr A α a hα)).subtype,
        (A i.1).2 - (A i.1).1 (basePoint (hypFlatInExtendArr A α a hα))) := by
  dsimp only [directRestrictHyp]

/-- Index bijection between `{i : Fin m // ¬ H_{α, a} ⊆ H_i}` and the index set of
`arrRestrictHyp A α a hα`. -/
def directToRestrictHypEquiv (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) :
    {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)} ≃
      {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
        affineHyperplaneSet (extendArr A α a k)} where
  toFun i := ⟨i.1.castSucc, by rw [set_hypFlatInExtendArr, extendArr_castSucc]; exact i.2⟩
  invFun k :=
    ⟨k.1.castPred fun hlast ↦ k.2 (by
      have h1 : affineHyperplaneSet (extendArr A α a k.1) = (hypFlatInExtendArr A α a hα).set := by
        rw [hlast, extendArr_last, set_hypFlatInExtendArr]
      rw [h1]),
    by
      have hne : k.1 ≠ Fin.last m := fun hlast ↦ k.2 (by
        have h1 : affineHyperplaneSet (extendArr A α a k.1) =
            (hypFlatInExtendArr A α a hα).set := by
          rw [hlast, extendArr_last, set_hypFlatInExtendArr]
        rw [h1])
      have hcast : (k.1.castPred hne).castSucc = k.1 := Fin.castSucc_castPred k.1 hne
      have hk2 : ¬ (hypFlatInExtendArr A α a hα).set ⊆
          affineHyperplaneSet (extendArr A α a ((k.1.castPred hne).castSucc)) := by
        rw [hcast]; exact k.2
      have heq_set : (hypFlatInExtendArr A α a hα).set = affineHyperplaneSet (hypPair α a) :=
        set_hypFlatInExtendArr A α a hα
      have heq_hyp : affineHyperplaneSet (extendArr A α a ((k.1.castPred hne).castSucc)) =
          affineHyperplaneSet (A (k.1.castPred hne)) := by
        rw [extendArr_castSucc]
      have hk3 : ¬ affineHyperplaneSet (hypPair α a) ⊆
          affineHyperplaneSet (extendArr A α a ((k.1.castPred hne).castSucc)) :=
        heq_set ▸ hk2
      rwa [heq_hyp] at hk3⟩
  left_inv i := Subtype.ext Fin.castPred_castSucc
  right_inv k := Subtype.ext (Fin.castSucc_castPred k.1 fun hlast ↦ k.2 (by
    have h1 : affineHyperplaneSet (extendArr A α a k.1) =
        (hypFlatInExtendArr A α a hα).set := by
      rw [hlast, extendArr_last, set_hypFlatInExtendArr]
    rw [h1]))

@[simp, grind =]
theorem directToRestrictHypEquiv_apply (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0)
    (i : {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}) :
    (directToRestrictHypEquiv A α a hα i).1 = i.1.castSucc := by
  dsimp only [directToRestrictHypEquiv]; rfl

/-- `directRestrictHyp` agrees with `arrRestrictHyp` along `directToRestrictHypEquiv`. -/
lemma directRestrictHyp_eq_comp (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0)
    (i : {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}) :
    directRestrictHyp A α a hα i =
      arrRestrictHyp A α a hα (directToRestrictHypEquiv A α a hα i) := by
  rw [directRestrictHyp_apply, arrRestrictHyp_apply, arrRestrict_apply,
    directToRestrictHypEquiv_apply, extendArr_castSucc]

/-- `arrRestrictHyp` never has an ambient degenerate hyperplane. -/
lemma not_hasAmbientHyperplane_arrRestrictHyp (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) :
    ¬ hasAmbientHyperplane (arrRestrictHyp A α a hα) := by
  rw [hasAmbientHyperplane_def]; rintro ⟨k, hk0⟩
  apply k.2; intro x hxH
  obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace _).mp hxH
  rw [← mem_affineHyperplaneSet_arrRestrict, mem_affineHyperplaneSet_iff, ← arrRestrictHyp_apply,
    hk0]
  rfl

/-- `directRestrictHyp` never has an ambient degenerate hyperplane. -/
lemma not_hasAmbientHyperplane_directRestrictHyp (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (a : F) (hα : α ≠ 0) :
    ¬ hasAmbientHyperplane (directRestrictHyp A α a hα) := by
  rw [hasAmbientHyperplane_def]; rintro ⟨i, hi0⟩
  apply i.2; intro x hxH
  have hxH' : x ∈ (hypFlatInExtendArr A α a hα).set := by rwa [set_hypFlatInExtendArr]
  obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace _).mp hxH'
  have hmem : v ∈ affineHyperplaneSet (directRestrictHyp A α a hα i) := by
    rw [mem_affineHyperplaneSet_iff, hi0]; rfl
  rw [directRestrictHyp_eq_comp, arrRestrictHyp_apply, mem_affineHyperplaneSet_arrRestrict] at hmem
  simpa [directToRestrictHypEquiv_apply] using hmem

/-- Order isomorphism between flat lattices of `directRestrictHyp` and `arrRestrictHyp`. -/
noncomputable def affineFlatDirectToRestrictHypOrderIso
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) (hα : α ≠ 0)
    [Fintype {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}]
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}] :
    AffineFlat (directRestrictHyp A α a hα) ≃o AffineFlat (arrRestrictHyp A α a hα) :=
  affineFlatOrderIsoOfAffineEquiv (LinearEquiv.refl F _) (directToRestrictHypEquiv A α a hα) 0
    (fun j ↦ by rw [directRestrictHyp_eq_comp])
    (fun j w ↦ by rw [directRestrictHyp_eq_comp]; simp)

/-- Unsigned Whitney numbers of the first kind agree for `directRestrictHyp` and
`arrRestrictHyp`. -/
lemma whitneyFirstUnsigned_directRestrictHyp_eq
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) (hα : α ≠ 0)
    [Fintype {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}]
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}]
    (k : ℕ) :
    whitneyFirstUnsigned (directRestrictHyp A α a hα) k =
      whitneyFirstUnsigned (arrRestrictHyp A α a hα) k :=
  whitneyFirstUnsigned_of_affineEquiv_set (LinearEquiv.refl F _)
    (directToRestrictHypEquiv A α a hα)
    (0 : ↥(dirSubspace (hypFlatInExtendArr A α a hα)))
    (fun j ↦ by rw [directRestrictHyp_eq_comp])
    (fun j w ↦ by rw [directRestrictHyp_eq_comp]; simp) k

/-- Whitney numbers of the second kind agree for `directRestrictHyp` and `arrRestrictHyp`. -/
lemma whitneySecond_directRestrictHyp_eq
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) (hα : α ≠ 0)
    [Fintype {i : Fin m // ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (A i)}]
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}]
    (k : ℕ) :
    whitneySecond (directRestrictHyp A α a hα) k =
      whitneySecond (arrRestrictHyp A α a hα) k := by
  let iso := affineFlatDirectToRestrictHypOrderIso A α a hα
  classical
  rw [whitneySecond_def, whitneySecond_def]
  refine Finset.card_bij (fun Y _ ↦ iso Y)
    (fun Y hY ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun _ _ _ _ h ↦ iso.injective h)
    (fun Z hZ ↦ ⟨iso.symm Z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      iso.apply_symm_apply Z⟩)
  · have hdim : affineFlatDim (iso Y) = affineFlatDim Y :=
      affineFlatDim_affineFlatOrderIsoOfAffineEquiv _ _ _ _ _ Y
    rw [hdim]; exact (Finset.mem_filter.mp hY).2
  · have hdim : affineFlatDim (iso (iso.symm Z)) = affineFlatDim (iso.symm Z) :=
      affineFlatDim_affineFlatOrderIsoOfAffineEquiv _ _ _ _ _ (iso.symm Z)
    rw [iso.apply_symm_apply] at hdim
    rw [← hdim]; exact (Finset.mem_filter.mp hZ).2

end HyperplaneRestriction

/-! ### 2. Non-essential restriction reduction (`\label{SEC4}`, lines 789–792) -/

section NonEssentialRestriction

variable {F : Type*} [Field F] {d m : ℕ}

/-- An arrangement `B` in an `F`-vector space `V` is essential if its linear functionals
span `V →ₗ[F] F`. -/
def IsEssentialSpaceArr {V ι : Type*} [AddCommGroup V] [Module F V]
    (B : ι → (V →ₗ[F] F) × F) : Prop :=
  Submodule.span F (Set.range fun i ↦ (B i).1) = ⊤

lemma isEssentialSpaceArr_def {V ι : Type*} [AddCommGroup V] [Module F V]
    (B : ι → (V →ₗ[F] F) × F) :
    IsEssentialSpaceArr B ↔ Submodule.span F (Set.range fun i ↦ (B i).1) = ⊤ :=
  Iff.rfl

/-- Restriction `A / O` of `A` to the normal-vector span `O = normalSpan A` (`\label{SEC4}`,
line 789). -/
@[expose] def arrRestrictToNormalSpan (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    Fin m → (↥(normalSpan A) →ₗ[F] F) × F :=
  fun i ↦ ((A i).1.comp (normalSpan A).subtype, (A i).2)

@[simp, grind =]
theorem arrRestrictToNormalSpan_apply (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (i : Fin m) :
    arrRestrictToNormalSpan A i = ((A i).1.comp (normalSpan A).subtype, (A i).2) :=
  rfl

/-- Over `ℝ`, `normalSpan A` and `normalKer A` are orthogonal complements and hence disjoint. -/
theorem disjoint_normalSpan_normalKer_real (A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    Disjoint (normalSpan A) (normalKer A) := by
  have horth : ∀ x ∈ normalSpan A, ∀ z ∈ normalKer A, dotForm x z = 0 := by
    intro x hxO
    rw [normalSpan_def] at hxO
    induction hxO using Submodule.span_induction with
    | mem _ hmem =>
      intro z hz
      obtain ⟨i, rfl⟩ := hmem
      rw [dotForm_normalVec]
      rw [normalKer_def, Submodule.mem_iInf] at hz
      exact LinearMap.mem_ker.mp (hz i)
    | zero => intro _ _; simp
    | add u v _ _ hu hv =>
      intro z hz
      have hu' := hu z hz; have hv' := hv z hz
      simp only [dotForm_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib] at hu' hv' ⊢
      rw [hu', hv', add_zero]
    | smul c u _ hu =>
      intro z hz
      have hu' := hu z hz
      simp only [dotForm_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hu' ⊢
      rw [hu', mul_zero]
  rw [Submodule.disjoint_def]
  intro x hxO hxK
  have hdot0 : dotForm x x = 0 := horth x hxO x hxK
  rw [dotForm_apply] at hdot0
  have hsq : ∀ i ∈ (Finset.univ : Finset (Fin d)), x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)).mp hdot0
  ext i
  exact mul_self_eq_zero.mp (hsq i (Finset.mem_univ i))

private lemma finrank_normalSpan_add_normalKer (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    finrank F (normalSpan A) + finrank F (normalKer A) = d := by
  have heq : (⨅ i ∈ (Set.univ : Set (Fin m)), LinearMap.ker (A i).1) = normalKer A := by
    simp [normalKer_def]
  rw [normalSpan_def, ← Set.image_univ, finrank_span_normalVec_eq_sub_finrank_iInf_ker, heq,
    Module.finrank_fin_fun]
  have hle : finrank F (normalKer A) ≤ d := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (normalKer A)
  omega

private lemma isCompl_normalSpan_normalKer {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hO : Disjoint (normalSpan A) (normalKer A)) :
    IsCompl (normalSpan A) (normalKer A) := by
  refine ⟨hO, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (normalSpan A) (normalKer A)
  rw [disjoint_iff.mp hO, finrank_bot, add_zero] at hdim
  rw [hdim, finrank_normalSpan_add_normalKer, Module.finrank_fin_fun]

/-- When `Disjoint (normalSpan A) (normalKer A)`, the restriction `A / O` to `O = normalSpan A`
is essential (`\label{SEC4}`, line 789). -/
theorem isEssentialSpaceArr_arrRestrictToNormalSpan {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hO : Disjoint (normalSpan A) (normalKer A)) :
    IsEssentialSpaceArr (arrRestrictToNormalSpan A) := by
  rw [isEssentialSpaceArr_def, eq_top_iff]
  intro φ _
  let res : ((Fin d → F) →ₗ[F] F) →ₗ[F] (↥(normalSpan A) →ₗ[F] F) :=
    { toFun := fun f ↦ f.comp (normalSpan A).subtype
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  have hker_res : LinearMap.ker res = (normalSpan A).dualAnnihilator := by
    ext f; simp [res, LinearMap.ext_iff, Submodule.mem_dualAnnihilator]
  let S_lin : Submodule F ((Fin d → F) →ₗ[F] F) :=
    Submodule.span F (Set.range fun i ↦ (A i).1)
  have hS_map :
      S_lin.map res = Submodule.span F (Set.range fun i ↦ (arrRestrictToNormalSpan A i).1) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hdisj : Disjoint S_lin (LinearMap.ker res) := by
    rw [Submodule.disjoint_def]
    intro f hfS hfK
    have hf_span : normalOfLin f ∈ normalSpan A := by
      clear hfK
      rw [normalSpan_def]
      induction hfS using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨i, hi_eq⟩ := hmem
        dsimp only at hi_eq
        exact Submodule.subset_span ⟨i, by rw [← hi_eq, ← dotForm_normalVec, normalOfLin_dotForm]⟩
      | zero =>
        have h0 : normalOfLin (0 : (Fin d → F) →ₗ[F] F) = 0 := by ext i; simp [normalOfLin_apply]
        rw [h0]; exact Submodule.zero_mem _
      | add u v _ _ hu hv =>
        have hadd : normalOfLin (u + v) = normalOfLin u + normalOfLin v := by
          ext i; simp [normalOfLin_apply]
        rw [hadd]; exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
        have hsmul : normalOfLin (c • u) = c • normalOfLin u := by
          ext i; simp [normalOfLin_apply]
        rw [hsmul]; exact Submodule.smul_mem _ c hu
    rw [hker_res, Submodule.mem_dualAnnihilator] at hfK
    have hf_ker : normalOfLin f ∈ normalKer A := by
      rw [normalKer_def, Submodule.mem_iInf]; intro i
      rw [LinearMap.mem_ker]
      have hcomm : (A i).1 (normalOfLin f) = f (normalVec A i) := by
        rw [← dotForm_normalVec, dotForm_apply]
        conv_rhs => rw [← dotForm_normalOfLin f, dotForm_apply]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm]
      exact hfK (normalVec A i) ((normalSpan_def A).symm ▸ Submodule.subset_span ⟨i, rfl⟩)
    have h0 : normalOfLin f = 0 :=
      Submodule.disjoint_def.mp hO (normalOfLin f) hf_span hf_ker
    rw [← dotForm_normalOfLin f, h0, dotForm_zero]
  have hfin_S : finrank F S_lin = finrank F (normalSpan A) := by
    let e : ↥(normalSpan A) ≃ₗ[F] ↥S_lin :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨dotForm v, by
          rw [normalSpan_def] at hv
          induction hv using Submodule.span_induction with
          | mem _ hmem =>
            obtain ⟨i, rfl⟩ := hmem
            rw [dotForm_normalVec]; exact Submodule.subset_span ⟨i, rfl⟩
          | zero => simp
          | add u w _ _ hu hw =>
            have hadd : dotForm (u + w) = dotForm u + dotForm w :=
              LinearMap.ext fun x ↦ by simp [dotForm_apply, add_mul, Finset.sum_add_distrib]
            rw [hadd]; exact Submodule.add_mem _ hu hw
          | smul c u _ hu =>
            have hsmul : dotForm (c • u) = c • dotForm u :=
              LinearMap.ext fun x ↦ by simp [dotForm_apply, mul_assoc, Finset.mul_sum]
            rw [hsmul]; exact Submodule.smul_mem _ c hu⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨normalOfLin f, by
          dsimp only [S_lin] at hf
          induction hf using Submodule.span_induction with
          | mem _ hmem =>
            obtain ⟨i, hi_eq⟩ := hmem
            dsimp only at hi_eq
            rw [normalSpan_def]
            exact Submodule.subset_span
              ⟨i, by rw [← hi_eq, ← dotForm_normalVec, normalOfLin_dotForm]⟩
          | zero =>
            have h0 : normalOfLin (0 : (Fin d → F) →ₗ[F] F) = 0 := by
              ext i; simp [normalOfLin_apply]
            rw [h0]; exact Submodule.zero_mem _
          | add u w _ _ hu hw =>
            have hadd : normalOfLin (u + w) = normalOfLin u + normalOfLin w := by
              ext i; simp [normalOfLin_apply]
            rw [hadd]; exact Submodule.add_mem _ hu hw
          | smul c u _ hu =>
            have hsmul : normalOfLin (c • u) = c • normalOfLin u := by
              ext i; simp [normalOfLin_apply]
            rw [hsmul]; exact Submodule.smul_mem _ c hu⟩
        map_add' := fun u w ↦ Subtype.ext (LinearMap.ext fun x ↦ by
          simp [dotForm_apply, add_mul, Finset.sum_add_distrib])
        map_smul' := fun c u ↦ Subtype.ext (LinearMap.ext fun x ↦ by
          simp [dotForm_apply, mul_assoc, Finset.mul_sum])
        left_inv := fun v ↦ Subtype.ext (normalOfLin_dotForm v.1)
        right_inv := fun f ↦ Subtype.ext (dotForm_normalOfLin f.1) }
    exact e.finrank_eq.symm
  have hfin_map : finrank F ↥(S_lin.map res) = finrank F (↥(normalSpan A) →ₗ[F] F) := by
    let f_res : ↥S_lin →ₗ[F] ↥(S_lin.map res) := res.submoduleMap S_lin
    have hinj : Function.Injective f_res := fun ⟨u, hu⟩ ⟨w, hw⟩ heq ↦ by
      have hval : res u = res w := congrArg Subtype.val heq
      have hsub : u - w ∈ S_lin ⊓ LinearMap.ker res :=
        ⟨S_lin.sub_mem hu hw, LinearMap.mem_ker.mpr (by rw [map_sub, hval, sub_self])⟩
      rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hsub
      exact Subtype.ext (sub_eq_zero.mp hsub)
    have hsurj : Function.Surjective f_res := fun ⟨y, hy⟩ ↦ by
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨u, hu⟩, rfl⟩
    rw [← (LinearEquiv.ofBijective f_res ⟨hinj, hsurj⟩).finrank_eq, hfin_S,
      Subspace.dual_finrank_eq]
  have htop_map : S_lin.map res = ⊤ := Submodule.eq_top_of_finrank_eq hfin_map
  rw [← hS_map, htop_map]
  trivial

private lemma arrRestrictToNormalSpan_lin_eq_zero_iff
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hO : Disjoint (normalSpan A) (normalKer A)) (i : Fin m) :
    (arrRestrictToNormalSpan A i).1 = 0 ↔ (A i).1 = 0 := by
  refine ⟨fun h0 ↦ LinearMap.ext fun x ↦ ?_, fun h0 ↦ by simp [arrRestrictToNormalSpan_apply, h0]⟩
  have htop : normalSpan A ⊔ normalKer A = ⊤ := (isCompl_normalSpan_normalKer hO).sup_eq_top
  have hx : x ∈ normalSpan A ⊔ normalKer A := htop ▸ Submodule.mem_top
  obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
  have hu0 : (A i).1 u = 0 := LinearMap.congr_fun h0 ⟨u, hu⟩
  rw [normalKer_def, Submodule.mem_iInf] at hk
  have hk0 : (A i).1 k = 0 := LinearMap.mem_ker.mp (hk i)
  rw [map_add, hu0, hk0, add_zero, LinearMap.zero_apply]

private lemma mem_affineHyperplaneSet_add_normalKer
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} {i : Fin m}
    (u : ↥(normalSpan A)) (k : ↥(normalKer A)) :
    u.1 + k.1 ∈ affineHyperplaneSet (A i) ↔
      u ∈ affineHyperplaneSet (arrRestrictToNormalSpan A i) := by
  have hk : k.1 ∈ ⨅ j, LinearMap.ker (A j).1 := by
    rw [← normalKer_def]; exact k.2
  have hk0 : (A i).1 k.1 = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hk i)
  simp [arrRestrictToNormalSpan_apply, mem_affineHyperplaneSet_iff, map_add, hk0]

private lemma exists_decompose_normalSpan_normalKer
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hO : Disjoint (normalSpan A) (normalKer A)) (x : Fin d → F) :
    ∃ (u : ↥(normalSpan A)) (k : ↥(normalKer A)), x = u.1 + k.1 := by
  have hx : x ∈ normalSpan A ⊔ normalKer A :=
    (isCompl_normalSpan_normalKer hO).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨⟨u, hu⟩, ⟨k, hk⟩, rfl⟩

/-- Order isomorphism `L(A) ≃o L(A / O)` when `Disjoint (normalSpan A) (normalKer A)`
(`\label{SEC4}`, line 791). -/
noncomputable def affineFlatOrderIsoNormalSpan {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hO : Disjoint (normalSpan A) (normalKer A)) :
    AffineFlat A ≃o AffineFlat (arrRestrictToNormalSpan A) where
  toFun X :=
    ⟨OrderDual.toDual {u : ↥(normalSpan A) | u.1 ∈ X.set}, by
      obtain ⟨⟨x₀, hx₀⟩, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
      rw [← AffineFlat.set_def, AffineFlat.set_def, ← hSX] at hx₀
      obtain ⟨u₀, k₀, rfl⟩ := exists_decompose_normalSpan_normalKer hO x₀
      refine mem_affineFlatFinset_iff.mpr
        ⟨⟨u₀, by
          change u₀.1 ∈ X.set
          rw [AffineFlat.set_def, ← hSX]
          exact Set.mem_iInter₂.mpr fun i hi ↦ by
            have h1 :=
              (mem_affineHyperplaneSet_add_normalKer u₀ k₀).mp (Set.mem_iInter₂.mp hx₀ i hi)
            simpa using
              (mem_affineHyperplaneSet_add_normalKer u₀ ⟨0, (normalKer A).zero_mem⟩).mpr h1⟩,
         S, fun i hi h0 ↦ hS i hi ((arrRestrictToNormalSpan_lin_eq_zero_iff hO i).mp h0), ?_⟩
      ext u; simp only [Set.mem_iInter]
      change (∀ i ∈ S, u ∈ affineHyperplaneSet (arrRestrictToNormalSpan A i)) ↔ u.1 ∈ X.set
      rw [AffineFlat.set_def, ← hSX, Set.mem_iInter₂]
      refine forall₂_congr fun i _ ↦ ?_
      simp⟩
  invFun Y :=
    ⟨OrderDual.toDual {x : Fin d → F | ∃ (u : ↥(normalSpan A)) (k : ↥(normalKer A)),
        u ∈ Y.set ∧ x = u.1 + k.1}, by
      obtain ⟨⟨u₀, hu₀⟩, S, hS, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
      refine mem_affineFlatFinset_iff.mpr
        ⟨⟨u₀.1, ⟨u₀, ⟨0, (normalKer A).zero_mem⟩, hu₀, by simp⟩⟩,
         S, fun i hi h0 ↦ hS i hi ((arrRestrictToNormalSpan_lin_eq_zero_iff hO i).mpr h0), ?_⟩
      ext x; simp only [Set.mem_iInter]
      change (∀ i ∈ S, x ∈ affineHyperplaneSet (A i)) ↔
        ∃ (u : ↥(normalSpan A)) (k : ↥(normalKer A)), u ∈ Y.set ∧ x = u.1 + k.1
      refine ⟨fun hx ↦ ?_, fun ⟨u, k, huY, hxeq⟩ i hi ↦ ?_⟩
      · obtain ⟨u, k, rfl⟩ := exists_decompose_normalSpan_normalKer hO x
        refine ⟨u, k, ?_, rfl⟩
        rw [AffineFlat.set_def, ← hSY]
        exact Set.mem_iInter₂.mpr fun i hi ↦
          (mem_affineHyperplaneSet_add_normalKer u k).mp (hx i hi)
      · rw [hxeq, mem_affineHyperplaneSet_add_normalKer]
        rw [AffineFlat.set_def, ← hSY] at huY
        exact Set.mem_iInter₂.mp huY i hi⟩
  left_inv X := AffineFlat.ext (by
    obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
    ext x
    change (∃ (u : ↥(normalSpan A)) (k : ↥(normalKer A)), u.1 ∈ X.set ∧ x = u.1 + k.1) ↔
      x ∈ X.set
    rw [AffineFlat.set_def, ← hSX] at *
    refine ⟨fun ⟨u, k, huX, hxeq⟩ ↦ Set.mem_iInter₂.mpr fun i hi ↦ ?_, fun hx ↦ ?_⟩
    · rw [hxeq, mem_affineHyperplaneSet_add_normalKer]
      have hu0 : u.1 + (⟨0, (normalKer A).zero_mem⟩ : ↥(normalKer A)).1 ∈
          affineHyperplaneSet (A i) := by
        simpa using Set.mem_iInter₂.mp huX i hi
      simpa using (mem_affineHyperplaneSet_add_normalKer u ⟨0, (normalKer A).zero_mem⟩).mp hu0
    · obtain ⟨u, k, rfl⟩ := exists_decompose_normalSpan_normalKer hO x
      refine ⟨u, k, Set.mem_iInter₂.mpr fun i hi ↦ ?_, rfl⟩
      have h1 := (mem_affineHyperplaneSet_add_normalKer u k).mp (Set.mem_iInter₂.mp hx i hi)
      simpa using (mem_affineHyperplaneSet_add_normalKer u ⟨0, (normalKer A).zero_mem⟩).mpr h1)
  right_inv Y := AffineFlat.ext (by
    ext u
    change (∃ (u' : ↥(normalSpan A)) (k : ↥(normalKer A)), u' ∈ Y.set ∧ u.1 = u'.1 + k.1) ↔
      u ∈ Y.set
    refine ⟨fun ⟨u', k, hu'Y, heq⟩ ↦ ?_, fun hu ↦ ⟨u, ⟨0, (normalKer A).zero_mem⟩, hu, by simp⟩⟩
    have hdiff : u.1 - u'.1 = k.1 := sub_eq_of_eq_add' heq
    have hmem : u.1 - u'.1 ∈ normalSpan A ⊓ normalKer A :=
      ⟨(normalSpan A).sub_mem u.2 u'.2, hdiff ▸ k.2⟩
    rw [disjoint_iff.mp hO, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem ▸ hu'Y)
  map_rel_iff' := fun {X₁ X₂} ↦ by
    change {u : ↥(normalSpan A) | u.1 ∈ X₂.set} ⊆
        {u : ↥(normalSpan A) | u.1 ∈ X₁.set} ↔ X₂.set ⊆ X₁.set
    refine ⟨fun hsub x hx ↦ ?_, fun hsub u hu ↦ hsub hu⟩
    obtain ⟨u, k, rfl⟩ := exists_decompose_normalSpan_normalKer hO x
    obtain ⟨_, S₁, _, hSX₁⟩ := mem_affineFlatFinset_iff.mp X₁.2
    obtain ⟨_, S₂, _, hSX₂⟩ := mem_affineFlatFinset_iff.mp X₂.2
    have huX₂ : u.1 ∈ X₂.set := by
      rw [AffineFlat.set_def, ← hSX₂] at hx ⊢
      refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have h1 := (mem_affineHyperplaneSet_add_normalKer u k).mp (Set.mem_iInter₂.mp hx i hi)
      simpa using (mem_affineHyperplaneSet_add_normalKer u ⟨0, (normalKer A).zero_mem⟩).mpr h1
    have huX₁ : u.1 ∈ X₁.set := hsub huX₂
    rw [AffineFlat.set_def, ← hSX₁] at huX₁ ⊢
    refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
    rw [mem_affineHyperplaneSet_add_normalKer]
    have h1 : u.1 ∈ affineHyperplaneSet (A i) := Set.mem_iInter₂.mp huX₁ i hi
    simpa using (mem_affineHyperplaneSet_add_normalKer u ⟨0, (normalKer A).zero_mem⟩).mp
      (by simpa using h1)

private lemma affineFlatDim_normalSpan_eq {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hO : Disjoint (normalSpan A) (normalKer A)) (X : AffineFlat A) :
    affineFlatDim X =
      affineFlatDim (affineFlatOrderIsoNormalSpan hO X) + (d - finrank F (normalSpan A)) := by
  let Y := affineFlatOrderIsoNormalSpan hO X
  have hYset : Y.set = {u : ↥(normalSpan A) | u.1 ∈ X.set} := rfl
  have hdir_eq :
      vectorSpan F X.set = (vectorSpan F Y.set).map (normalSpan A).subtype ⊔ normalKer A := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      obtain ⟨u₁, k₁, rfl⟩ := exists_decompose_normalSpan_normalKer hO x₁
      obtain ⟨u₂, k₂, rfl⟩ := exists_decompose_normalSpan_normalKer hO x₂
      obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
      have hu₁ : u₁ ∈ Y.set := by
        rw [AffineFlat.set_def, ← hSX] at hx₁
        change u₁.1 ∈ X.set; rw [AffineFlat.set_def, ← hSX]
        refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
        have h1 := (mem_affineHyperplaneSet_add_normalKer u₁ k₁).mp (Set.mem_iInter₂.mp hx₁ i hi)
        simpa using (mem_affineHyperplaneSet_add_normalKer u₁ ⟨0, (normalKer A).zero_mem⟩).mpr h1
      have hu₂ : u₂ ∈ Y.set := by
        rw [AffineFlat.set_def, ← hSX] at hx₂
        change u₂.1 ∈ X.set; rw [AffineFlat.set_def, ← hSX]
        refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
        have h1 := (mem_affineHyperplaneSet_add_normalKer u₂ k₂).mp (Set.mem_iInter₂.mp hx₂ i hi)
        simpa using (mem_affineHyperplaneSet_add_normalKer u₂ ⟨0, (normalKer A).zero_mem⟩).mpr h1
      change (u₁.1 + k₁.1) - (u₂.1 + k₂.1) ∈ _
      rw [show (u₁.1 + k₁.1) - (u₂.1 + k₂.1) = (u₁ - u₂).1 + (k₁ - k₂).1 by
        simp [sub_eq_add_neg]; abel]
      exact Submodule.add_mem_sup
        (Submodule.mem_map_of_mem (vsub_mem_vectorSpan F hu₁ hu₂))
        (k₁ - k₂).2
    · refine sup_le ?_ ?_
      · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        rw [hYset] at hu₁ hu₂
        exact vsub_mem_vectorSpan F hu₁ hu₂
      · intro k hk
        obtain ⟨x₀, hx₀⟩ := X.set_nonempty
        obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
        have hx₀k : x₀ + k ∈ X.set := by
          rw [AffineFlat.set_def, ← hSX] at hx₀ ⊢
          refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
          rw [normalKer_def, Submodule.mem_iInf] at hk
          have hk0 : (A i).1 k = 0 := LinearMap.mem_ker.mp (hk i)
          rw [mem_affineHyperplaneSet_iff, map_add, hk0, add_zero]
          exact mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ i hi)
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx₀k hx₀
  have hdisj : Disjoint ((vectorSpan F Y.set).map (normalSpan A).subtype) (normalKer A) :=
    hO.mono_left (Submodule.map_subtype_le _ _)
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq
    ((vectorSpan F Y.set).map (normalSpan A).subtype) (normalKer A)
  have hmap_dim : finrank F ↥((vectorSpan F Y.set).map (normalSpan A).subtype) =
      finrank F (vectorSpan F Y.set) :=
    (Submodule.equivMapOfInjective (normalSpan A).subtype
      (Submodule.injective_subtype _) _).finrank_eq.symm
  have hK_dim : finrank F (normalKer A) = d - finrank F (normalSpan A) := by
    have hsum := finrank_normalSpan_add_normalKer A; omega
  rw [← hdir_eq, disjoint_iff.mp hdisj, finrank_bot, add_zero, hmap_dim, hK_dim] at hsup_dim
  rw [affineFlatDim_def, affineFlatDim_def]
  exact hsup_dim

private lemma mu_congr_orderIso {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ β) (e x) (e y) =
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ α) x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hxy (e.injective h)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy]
      have hmap : (Finset.Ico x y).map e.toEquiv.toEmbedding = Finset.Ico (e x) (e y) := by
        ext b; simp only [Finset.mem_map, Finset.mem_Ico, Equiv.coe_toEmbedding,
          OrderIso.coe_toEquiv]
        exact ⟨fun ⟨a, ⟨h1, h2⟩, hab⟩ ↦ hab ▸ ⟨e.map_rel_iff.mpr h1, e.lt_iff_lt.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨e.symm b, ⟨e.map_rel_iff.mp (by simpa using h1),
            e.lt_iff_lt.mp (by simpa using h2)⟩, e.apply_symm_apply b⟩⟩
      rw [← hmap, Finset.sum_map]; congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le) le_rfl hzy)) z rfl

/-- Characteristic polynomial reduction `χ(A, t) = t^{d - dim O} χ(A / O, t)` when
`Disjoint (normalSpan A) (normalKer A)` (`\label{SEC4}`, line 791). -/
theorem charPolyExt_eq_X_pow_mul_arrRestrictToNormalSpan
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hO : Disjoint (normalSpan A) (normalKer A)) :
    charPolyExt A =
      Polynomial.X ^ (d - finrank F (normalSpan A)) *
        charPolyExt (arrRestrictToNormalSpan A) := by
  classical
  have hamb : hasAmbientHyperplane A ↔ hasAmbientHyperplane (arrRestrictToNormalSpan A) := by
    rw [hasAmbientHyperplane_def, hasAmbientHyperplane_def]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
    · ext; · simp [arrRestrictToNormalSpan_apply, hi]
      · simp [arrRestrictToNormalSpan_apply, hi]
    · have h1 : (A i).1 = 0 :=
        (arrRestrictToNormalSpan_lin_eq_zero_iff hO i).mp (congrArg Prod.fst hi)
      have h2 : (A i).2 = 0 := congrArg Prod.snd hi
      exact Prod.ext h1 h2
  by_cases hA : hasAmbientHyperplane A
  · rw [charPolyExt_of_hasAmbientHyperplane hA,
      charPolyExt_of_hasAmbientHyperplane (hamb.mp hA), mul_zero]
  · rw [charPolyExt_of_not_hasAmbientHyperplane hA,
      charPolyExt_of_not_hasAmbientHyperplane (mt hamb.mpr hA),
      charPolyAffine_def, charPolyAffine_def, Finset.mul_sum]
    let iso := affineFlatOrderIsoNormalSpan hO
    refine Fintype.sum_equiv iso.toEquiv _ _ fun X ↦ ?_
    dsimp only [OrderIso.coe_toEquiv]
    have hbot : iso ⊥ = ⊥ := map_bot iso
    have hmu : affineMobius (arrRestrictToNormalSpan A) ⊥ (iso X) = affineMobius A ⊥ X := by
      rw [← hbot, affineMobius_def, affineMobius_def]
      exact mu_congr_orderIso iso ⊥ X
    rw [hmu, affineFlatDim_normalSpan_eq hO X, pow_add]
    ring

end NonEssentialRestriction

/-! ### 3. Corollary 6.1 repaired (`\label{contraction}`, lines 794–802) -/

section Corollary61

variable {F : Type*} [Field F] {d m : ℕ}

/-- If `β ≠ 0` and adjoining `β` does not strictly increase the rank of `span {α_i | i ∈ S}`,
then `β ∈ span {α_i | i ∈ S}`. -/
lemma mem_span_normalVec_of_finrank_union_le
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} {S : Set (Fin m)} {β : Fin d → F}
    (hβ : β ≠ 0)
    (hle : finrank F ↥(Submodule.span F ((normalVec A '' S) ∪ {β})) ≤
      finrank F ↥(Submodule.span F (normalVec A '' S))) :
    β ∈ Submodule.span F (normalVec A '' S) := by
  by_contra hnot
  have hdisj : Disjoint (Submodule.span F (normalVec A '' S)) (Submodule.span F {β}) := by
    rw [Submodule.disjoint_def]
    intro x hxW hx1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd ((inv_smul_smul₀ hc β) ▸
        (Submodule.span F (normalVec A '' S)).smul_mem c⁻¹ hxW) hnot
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F (normalVec A '' S)) (Submodule.span F {β})
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton hβ,
    ← Submodule.span_union] at hdim
  omega

private lemma hypFlatInExtendArr_eq_of_stratumFlat_eq
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hstr : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) =
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a')) :
    classification_1 hA (mem_arrStratum_self _ _)
        ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mpr hstr.symm)
        (hypFlatInExtendArr A α a hα) =
      hypFlatInExtendArr A α' a' hα' := by
  apply AffineFlat.ext
  by_cases hH : (hypFlatInExtendArr A α a hα).set ∈ affineFlatFinset A
  · rw [classification_1_of_mem hA _ _ hH, set_hypFlatInExtendArr, set_hypFlatInExtendArr]
    have hsub : affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (hypPair α' a') := by
      let W : AffineFlat A := ⟨OrderDual.toDual (hypFlatInExtendArr A α a hα).set, hH⟩
      have hW_sub : W.set ⊆ affineHyperplaneSet (hypPair α a) := by
        change (hypFlatInExtendArr A α a hα).set ⊆ _; rw [set_hypFlatInExtendArr]
      obtain ⟨v₀, hv₀_zero, hv₀_W⟩ := exists_zeroFlat_mem_of_isEssentialArr hA W
      have hv₀_H' : v₀ ∈ affineHyperplaneSet (hypPair α' a') :=
        (lemma_3_2 hstr.le ⟨hW_sub hv₀_W, hv₀_zero⟩).1
      have hdir_le : LinearMap.ker (dotForm α) ≤ LinearMap.ker (dotForm α') := by
        have hdirW : dirSubspace W = LinearMap.ker (dotForm α) := by
          ext v
          refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
          · have hb : basePoint W ∈ affineHyperplaneSet (hypPair α a) := hW_sub (basePoint_mem W)
            have hbv : basePoint W + v ∈ affineHyperplaneSet (hypPair α a) :=
              hW_sub ((mem_affineFlat_set_iff_add_dirSubspace W).mpr ⟨⟨v, hv⟩, rfl⟩)
            rw [hypPair_def, mem_affineHyperplaneSet_iff] at hb hbv
            rw [map_add, hb] at hbv
            exact LinearMap.mem_ker.mpr (add_left_cancel (hbv.trans (add_zero a).symm))
          · have hb : basePoint W ∈ affineHyperplaneSet (hypPair α a) := hW_sub (basePoint_mem W)
            rw [hypPair_def, mem_affineHyperplaneSet_iff] at hb
            have hbv : basePoint W + v ∈ W.set := by
              change basePoint W + v ∈ (hypFlatInExtendArr A α a hα).set
              rw [set_hypFlatInExtendArr, hypPair_def, mem_affineHyperplaneSet_iff, map_add,
                hb, LinearMap.mem_ker.mp hv, add_zero]
            obtain ⟨w, hw⟩ := (mem_affineFlat_set_iff_add_dirSubspace W).mp hbv
            exact (add_left_cancel hw) ▸ w.2
        have hdir_eq : dirSubspace W = ⨅ i ∈ arrLocalize A W, LinearMap.ker (A i).1 := by
          rw [← vectorSpan_eq_dirSubspace]
          exact vectorSpan_affineFlat_eq_iInf_ker W.set_nonempty (iInter_arrLocalize_eq W)
        have hmem_span : α ∈ Submodule.span F (normalVec A '' (arrLocalize A W : Set (Fin m))) := by
          rw [mem_span_normalVec_iff_iInf_ker_le]; simp only [Finset.mem_coe]
          rw [← hdir_eq, hdirW]
        have hrank := lemma_3_1 hA hstr.le W
        have hsup : Submodule.span F ((normalVec A '' (arrLocalize A W : Set (Fin m))) ∪ {α}) =
            Submodule.span F (normalVec A '' (arrLocalize A W : Set (Fin m))) := by
          rw [Submodule.span_union, sup_eq_left, Submodule.span_singleton_le_iff_mem]
          exact hmem_span
        rw [hsup] at hrank
        have hmem_span' := mem_span_normalVec_of_finrank_union_le hα' hrank
        rw [mem_span_normalVec_iff_iInf_ker_le] at hmem_span'
        simp only [Finset.mem_coe] at hmem_span'
        rw [← hdir_eq, hdirW] at hmem_span'
        exact hmem_span'
      intro y hy
      have hyW : y ∈ W.set := by
        change y ∈ (hypFlatInExtendArr A α a hα).set; rwa [set_hypFlatInExtendArr]
      obtain ⟨⟨v, hv⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace W).mp hyW
      obtain ⟨⟨u, hu⟩, hvu⟩ := (mem_affineFlat_set_iff_add_dirSubspace W).mp hv₀_W
      have hv_ker : v ∈ LinearMap.ker (dotForm α) := by
        have hv' := (mem_affineFlat_set_iff_add_dirSubspace W).mpr ⟨⟨v, hv⟩, rfl⟩
        have hb := hW_sub (basePoint_mem W)
        have hbv := hW_sub hv'
        rw [hypPair_def, mem_affineHyperplaneSet_iff] at hb hbv
        rw [map_add, hb] at hbv
        exact LinearMap.mem_ker.mpr (add_left_cancel (hbv.trans (add_zero a).symm))
      have hu_ker : u ∈ LinearMap.ker (dotForm α) := by
        have hu' := (mem_affineFlat_set_iff_add_dirSubspace W).mpr ⟨⟨u, hu⟩, rfl⟩
        have hb := hW_sub (basePoint_mem W)
        have hbu := hW_sub hu'
        rw [hypPair_def, mem_affineHyperplaneSet_iff] at hb hbu
        rw [map_add, hb] at hbu
        exact LinearMap.mem_ker.mpr (add_left_cancel (hbu.trans (add_zero a).symm))
      rw [← hvu, hypPair_def, mem_affineHyperplaneSet_iff, map_add,
        LinearMap.mem_ker.mp (hdir_le hu_ker), add_zero] at hv₀_H'
      rw [hypPair_def, mem_affineHyperplaneSet_iff, map_add,
        LinearMap.mem_ker.mp (hdir_le hv_ker), add_zero, hv₀_H']
    have hdim_eq : affineFlatDim (hypFlatInExtendArr A α a hα) =
        affineFlatDim (hypFlatInExtendArr A α' a' hα') := by
      have h1 := finrank_dirSubspace_hypFlatInExtendArr A α a hα
      have h2 := finrank_dirSubspace_hypFlatInExtendArr A α' a' hα'
      rw [affineFlatDim_def, affineFlatDim_def, vectorSpan_eq_dirSubspace,
        vectorSpan_eq_dirSubspace]
      omega
    have hdir_eq : vectorSpan F (hypFlatInExtendArr A α a hα).set =
        vectorSpan F (hypFlatInExtendArr A α' a' hα').set :=
      Submodule.eq_of_le_of_finrank_eq
        (vectorSpan_mono F (by simpa [set_hypFlatInExtendArr] using hsub))
        (by simpa [affineFlatDim_def] using hdim_eq)
    obtain ⟨w₀, hw₀⟩ := (hypFlatInExtendArr A α a hα).set_nonempty
    rw [set_hypFlatInExtendArr] at hw₀
    ext x; refine ⟨fun hx ↦ hsub hx, fun hx ↦ ?_⟩
    have hvw : x - w₀ ∈ vectorSpan F (hypFlatInExtendArr A α a hα).set := by
      rw [hdir_eq]
      simpa [vsub_eq_sub, set_hypFlatInExtendArr] using vsub_mem_vectorSpan F hx (hsub hw₀)
    have hvw_ker : x - w₀ ∈ LinearMap.ker (dotForm α) := by
      rw [← dirSubspace_hypFlatInExtendArr A α a hα]
      obtain ⟨⟨u, hu⟩, hwu⟩ := (mem_affineFlat_set_iff_add_dirSubspace
        (hypFlatInExtendArr A α a hα)).mp (by rwa [set_hypFlatInExtendArr])
      have hwu' : basePoint (hypFlatInExtendArr A α a hα) + u = w₀ := hwu
      have hsub_u : x - basePoint (hypFlatInExtendArr A α a hα) ∈
          dirSubspace (hypFlatInExtendArr A α a hα) := by
        have h1 : x - w₀ ∈ dirSubspace (hypFlatInExtendArr A α a hα) := by
          rw [← vectorSpan_eq_dirSubspace]; exact hvw
        have h2 : w₀ - basePoint (hypFlatInExtendArr A α a hα) = u := sub_eq_of_eq_add' hwu'.symm
        have h3 : x - basePoint (hypFlatInExtendArr A α a hα) = (x - w₀) + u := by
          rw [← h2]; abel
        rw [h3]; exact (dirSubspace _).add_mem h1 hu
      have h4 : x - w₀ = (x - basePoint (hypFlatInExtendArr A α a hα)) - u := by
        rw [← sub_eq_of_eq_add' hwu'.symm]; abel
      rw [h4]; exact (dirSubspace _).sub_mem hsub_u hu
    rw [mem_affineHyperplaneSet_hypPair] at hw₀ ⊢
    have hk := LinearMap.mem_ker.mp hvw_ker
    rw [dotForm_apply] at hk
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hk
    linear_combination hk + hw₀
  · have hH_eq : (hypFlatInExtendArr A α a hα).set =
        (⊥ : AffineFlat A).set ∩ affineHyperplaneSet (hypPair α a) := by
      rw [set_hypFlatInExtendArr, AffineFlat.set_bot, Set.univ_inter]
    rw [classification_1_of_inter hA _ _ hH hH_eq, AffineFlat.set_bot, Set.univ_inter,
      set_hypFlatInExtendArr]

/-- Explicit order isomorphism `L(A / H_{α, a}) ≃o L(A / H_{α', a'})` when `A` is essential and
`X_{(α, a)} = X_{(α', a')}` in `L(Ã)` (`\label{contraction}`, repaired). -/
noncomputable def corollary_6_1_orderIso
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hstr : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) =
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}]
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α' a' hα').set ⊆
      affineHyperplaneSet (extendArr A α' a' k)}] :
    AffineFlat (arrRestrictHyp A α a hα) ≃o AffineFlat (arrRestrictHyp A α' a' hα') :=
  let φ := classification_1 hA (mem_arrStratum_self _ _)
    ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mpr hstr.symm)
  let hφH := hypFlatInExtendArr_eq_of_stratumFlat_eq hA hα hα' hstr
  let isoIci : Set.Ici (hypFlatInExtendArr A α a hα) ≃o
      Set.Ici (hypFlatInExtendArr A α' a' hα') :=
    { toFun := fun Z ↦ ⟨φ Z.1, hφH ▸ φ.map_rel_iff.mpr Z.2⟩
      invFun := fun W ↦ ⟨φ.symm W.1, by
        have h' : φ (φ.symm W.1) ≥ φ (hypFlatInExtendArr A α a hα) := by
          rw [φ.apply_symm_apply, hφH]; exact W.2
        exact φ.map_rel_iff.mp h'⟩
      left_inv := fun Z ↦ Subtype.ext (φ.symm_apply_apply Z.1)
      right_inv := fun W ↦ Subtype.ext (φ.apply_symm_apply W.1)
      map_rel_iff' := φ.map_rel_iff' }
  ((affineFlatRestrictOrderIso (extendArr A α a) (hypFlatInExtendArr A α a hα)).trans isoIci).trans
    (affineFlatRestrictOrderIso (extendArr A α' a') (hypFlatInExtendArr A α' a' hα')).symm

/-- **Repaired Corollary 6.1** (`\label{contraction}`, lines 794–802): if `A` is essential and
`X_{(α, a)} = X_{(α', a')}` in `L(Ã)` with `α ≠ 0` and `α' ≠ 0`, then
`L(A / H_{α, a}) ≃o L(A / H_{α', a'})` and `χ(A / H_{α, a}, t) = χ(A / H_{α', a'}, t)`. -/
theorem corollary_6_1_repaired
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hstr : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) =
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α a hα).set ⊆
      affineHyperplaneSet (extendArr A α a k)}]
    [Fintype {k : Fin (m + 1) // ¬ (hypFlatInExtendArr A α' a' hα').set ⊆
      affineHyperplaneSet (extendArr A α' a' k)}] :
    Nonempty (AffineFlat (arrRestrictHyp A α a hα) ≃o AffineFlat (arrRestrictHyp A α' a' hα')) ∧
      charPolyExt (arrRestrictHyp A α a hα) = charPolyExt (arrRestrictHyp A α' a' hα') := by
  let iso₁ := affineFlatRestrictOrderIso (extendArr A α a) (hypFlatInExtendArr A α a hα)
  let iso₂ := affineFlatRestrictOrderIso (extendArr A α' a') (hypFlatInExtendArr A α' a' hα')
  let ψ := corollary_6_1_orderIso hA hα hα' hstr
  classical
  refine ⟨⟨ψ⟩, ?_⟩
  rw [charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrictHyp A α a hα),
    charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrictHyp A α' a' hα'),
    charPolyAffine_def, charPolyAffine_def]
  refine Fintype.sum_equiv ψ.toEquiv _ _ fun Y ↦ ?_
  dsimp only [OrderIso.coe_toEquiv]
  have hbot : ψ ⊥ = ⊥ := map_bot ψ
  have hmu : affineMobius (arrRestrictHyp A α' a' hα') ⊥ (ψ Y) =
      affineMobius (arrRestrictHyp A α a hα) ⊥ Y := by
    rw [← hbot, affineMobius_def, affineMobius_def]
    exact mu_congr_orderIso ψ ⊥ Y
  have hdim : affineFlatDim (ψ Y) = affineFlatDim Y := by
    let φ := classification_1 hA (mem_arrStratum_self _ _)
      ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mpr hstr.symm)
    have hψ_def : (iso₂ (ψ Y)).1 = φ (iso₁ Y).1 := by
      have h1 : ψ Y = iso₂.symm ⟨φ (iso₁ Y).1,
          hypFlatInExtendArr_eq_of_stratumFlat_eq hA hα hα' hstr ▸
            φ.map_rel_iff.mpr (iso₁ Y).2⟩ := rfl
      rw [h1, iso₂.apply_symm_apply]
    have hφ_dim : affineFlatDim (φ (iso₁ Y).1) = affineFlatDim (iso₁ Y).1 := by
      by_cases hmem : (iso₁ Y).1.set ∈ affineFlatFinset A
      · rw [affineFlatDim_def, affineFlatDim_def, classification_1_of_mem hA _ _ hmem]
      · have hparent : ∃ Y₀ : AffineFlat A,
            (iso₁ Y).1.set = Y₀.set ∩ affineHyperplaneSet (hypPair α a) ∧
              ¬ dirSubspace Y₀ ≤ LinearMap.ker (dotForm α) ∧
              affineFlatDim (iso₁ Y).1 + 1 = affineFlatDim Y₀ := by
          obtain ⟨hne, S, hS, hSZ⟩ := mem_affineFlatFinset_iff.mp (iso₁ Y).1.2
          let S₀ : Finset (Fin m) := S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
          have hS₀ : ∀ i ∈ S₀, (A i).1 ≠ 0 := fun i hi ↦ by
            simpa using hS i.castSucc (Finset.mem_preimage.mp hi)
          have hsubY : (iso₁ Y).1.set ⊆ ⋂ i ∈ S₀, affineHyperplaneSet (A i) := by
            intro x hx
            rw [AffineFlat.set_def, ← hSZ] at hx
            refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
            simpa using Set.mem_iInter₂.mp hx i.castSucc (Finset.mem_preimage.mp hi)
          let Y₀ : AffineFlat A := ⟨OrderDual.toDual (⋂ i ∈ S₀, affineHyperplaneSet (A i)),
            mem_affineFlatFinset_iff.mpr ⟨hne.mono hsubY, S₀, hS₀, rfl⟩⟩
          have hlast : Fin.last m ∈ S := by
            by_contra hlast_not
            have hZ_eq_Y : (iso₁ Y).1.set = Y₀.set := by
              ext x
              rw [AffineFlat.set_def, ← hSZ]
              change (x ∈ ⋂ k ∈ S, affineHyperplaneSet (extendArr A α a k)) ↔
                x ∈ ⋂ i ∈ S₀, affineHyperplaneSet (A i)
              simp only [Set.mem_iInter, S₀, Finset.mem_preimage]
              refine ⟨fun h i hi ↦ by simpa using h i.castSucc hi, fun h k hk ↦ ?_⟩
              refine Fin.lastCases (fun h' ↦ (hlast_not h').elim) (fun i hi ↦ ?_) k hk
              simpa using h i hi
            exact hmem (hZ_eq_Y ▸ Y₀.2)
          have hZ_eq : (iso₁ Y).1.set = Y₀.set ∩ affineHyperplaneSet (hypPair α a) := by
            ext x
            rw [AffineFlat.set_def, ← hSZ]
            change (x ∈ ⋂ k ∈ S, affineHyperplaneSet (extendArr A α a k)) ↔
              x ∈ (⋂ i ∈ S₀, affineHyperplaneSet (A i)) ∩ affineHyperplaneSet (hypPair α a)
            simp only [Set.mem_iInter, Set.mem_inter_iff, S₀, Finset.mem_preimage]
            refine ⟨fun h ↦ ⟨fun i hi ↦ by simpa using h i.castSucc hi,
                by simpa using h (Fin.last m) hlast⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
            refine Fin.lastCases (fun _ ↦ by simpa using h2)
              (fun i hi ↦ by simpa using h1 i hi) k hk
          have hnot_dir : ¬ dirSubspace Y₀ ≤ LinearMap.ker (dotForm α) := by
            intro hle
            obtain ⟨z₀, hz₀⟩ := (iso₁ Y).1.set_nonempty
            have hz₀' := hz₀; rw [hZ_eq] at hz₀'
            have hsubH : Y₀.set ⊆ affineHyperplaneSet (hypPair α a) := by
              intro y hy
              obtain ⟨⟨v, hv⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y₀).mp hy
              obtain ⟨⟨v₀, hv₀⟩, hzv₀⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y₀).mp hz₀'.1
              have hz₀H := hz₀'.2
              rw [← hzv₀, hypPair_def, mem_affineHyperplaneSet_iff, map_add,
                LinearMap.mem_ker.mp (hle hv₀), add_zero] at hz₀H
              rw [hypPair_def, mem_affineHyperplaneSet_iff, map_add,
                LinearMap.mem_ker.mp (hle hv), add_zero, hz₀H]
            exact hmem ((hZ_eq.trans (Set.inter_eq_left.mpr hsubH)) ▸ Y₀.2)
          obtain ⟨_, _, hdim_drop⟩ := inter_hypPair_mem_affineFlatFinset hnot_dir a
          refine ⟨Y₀, hZ_eq, hnot_dir, ?_⟩
          rw [affineFlatDim_def, hZ_eq]; exact hdim_drop
        obtain ⟨Y₀, hZY₀, hnot_dir, hdim₁⟩ := hparent
        have hnot_dir' : ¬ dirSubspace Y₀ ≤ LinearMap.ker (dotForm α') := by
          intro hle'
          have hdir_eq : dirSubspace Y₀ = ⨅ i ∈ arrLocalize A Y₀, LinearMap.ker (A i).1 := by
            rw [← vectorSpan_eq_dirSubspace]
            exact vectorSpan_affineFlat_eq_iInf_ker Y₀.set_nonempty (iInter_arrLocalize_eq Y₀)
          have hmem_span' :
              α' ∈ Submodule.span F (normalVec A '' (arrLocalize A Y₀ : Set (Fin m))) := by
            rw [mem_span_normalVec_iff_iInf_ker_le]; simp only [Finset.mem_coe]
            rw [← hdir_eq]; exact hle'
          have hrank := lemma_3_1 hA hstr.ge Y₀
          have hsup : Submodule.span F ((normalVec A '' (arrLocalize A Y₀ : Set (Fin m))) ∪ {α'}) =
              Submodule.span F (normalVec A '' (arrLocalize A Y₀ : Set (Fin m))) := by
            rw [Submodule.span_union, sup_eq_left, Submodule.span_singleton_le_iff_mem]
            exact hmem_span'
          rw [hsup] at hrank
          have hmem_span := mem_span_normalVec_of_finrank_union_le hα hrank
          rw [mem_span_normalVec_iff_iInf_ker_le] at hmem_span
          simp only [Finset.mem_coe] at hmem_span
          rw [← hdir_eq] at hmem_span
          exact hnot_dir hmem_span
        obtain ⟨_, _, hdim₂⟩ := inter_hypPair_mem_affineFlatFinset hnot_dir' a'
        have hφ_set := classification_1_of_inter hA (mem_arrStratum_self _ _)
          ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mpr hstr.symm) hmem hZY₀
        have hdimφ : affineFlatDim (φ (iso₁ Y).1) + 1 = affineFlatDim Y₀ := by
          rw [affineFlatDim_def, hφ_set]; exact hdim₂
        omega
    have hd1 := affineFlatDim_affineFlatRestrictOrderIso (extendArr A α a)
      (hypFlatInExtendArr A α a hα) Y
    have hd2 : affineFlatDim (ψ Y) = affineFlatDim (iso₂ (ψ Y)).1 := by
      convert (affineFlatDim_affineFlatRestrictOrderIso (extendArr A α' a')
        (hypFlatInExtendArr A α' a' hα') (ψ Y)).symm
      rfl
    rw [hd2, hψ_def, hφ_dim, hd1]
    rfl
  rw [hmu, hdim]

end Corollary61

end Papers.arxiv_2308_09885
