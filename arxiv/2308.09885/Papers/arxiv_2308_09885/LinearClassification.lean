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

public import Papers.arxiv_2308_09885.Classification

import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Non-Essential Reduction and Linear Arrangement Classifications

Formalization of the non-essential reduction (`\label{SEC2}`, lines 501–505) and Corollaries
3.3–3.5 of
Hang Cai, Houshan Fu, and Suijie Wang, *One-element Extensions of Hyperplane Arrangements*
(`arXiv:2308.09885`), under standard Lean axioms:

- **Non-essential reduction**: `extendArrOrderIsoProdFinTwo` for `α ∉ normalSpan A`, and
  quotient reduction `extendArrEssentializeOrderIso` for `α ∈ normalSpan A`.
- **Special classifications**: `classification_2`, `classification_3`, and `classification_4`.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### 4. Reduction of non-essential arrangements (`\label{SEC2}`, lines 501–505) -/

section NonEssentialReduction

variable {F : Type*} [Field F] {d m : ℕ}

/-- The subspace `O = span {α_1, ..., α_m} ≤ F^d` spanned by the normal vectors of `A`. -/
def normalSpan (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) : Submodule F (Fin d → F) :=
  Submodule.span F (Set.range (normalVec A))

lemma normalSpan_def (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    normalSpan A = Submodule.span F (Set.range (normalVec A)) := by unfold normalSpan; rfl

theorem isEssentialArr_iff_normalSpan_eq_top (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    IsEssentialArr A ↔ normalSpan A = ⊤ := isEssentialArr_def A

private lemma not_dirSubspace_le_ker_of_not_mem_normalSpan
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} {α : Fin d → F} (hα : α ∉ normalSpan A)
    (X : AffineFlat A) : ¬ dirSubspace X ≤ LinearMap.ker (dotForm α) := by
  intro hle
  obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
  have hle' : (⨅ i ∈ (Set.univ : Set (Fin m)), LinearMap.ker (A i).1) ≤
      LinearMap.ker (dotForm α) := by
    have hsub : (⨅ i ∈ (Set.univ : Set (Fin m)), LinearMap.ker (A i).1) ≤ dirSubspace X := by
      rw [← vectorSpan_eq_dirSubspace X, vectorSpan_affineFlat_eq_iInf_ker X.set_nonempty hSX]
      exact iInf₂_mono' fun i hi ↦ ⟨i, Set.mem_univ i, le_rfl⟩
    exact hsub.trans hle
  rw [← mem_span_normalVec_iff_iInf_ker_le, Set.image_univ] at hle'
  exact hα hle'

/-- For any `α ∉ normalSpan A` and `a : F`, `L(A + H_{α, a}) ≃o L(A) × Fin 2`. -/
noncomputable def extendArrOrderIsoProdFinTwo {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} (hα : α ∉ normalSpan A) (a : F) :
    AffineFlat (extendArr A α a) ≃o AffineFlat A × Fin 2 := by
  classical
  have hnot_inter : ∀ X : AffineFlat A,
      X.set ∩ affineHyperplaneSet (hypPair α a) ∉ affineFlatFinset A := fun X hmem ↦
    not_dirSubspace_le_ker_of_not_mem_normalSpan hα
      ⟨OrderDual.toDual (X.set ∩ affineHyperplaneSet (hypPair α a)), hmem⟩
      (dirSubspace_le_ker_of_subset_hypPair Set.inter_subset_right)
  let toF : AffineFlat (extendArr A α a) → AffineFlat A × Fin 2 := fun Z ↦
    if hZ : Z.set ∈ affineFlatFinset A then (⟨OrderDual.toDual Z.set, hZ⟩, 0)
    else ((exists_parent_flat_of_not_mem hZ).choose, 1)
  let invF : AffineFlat A × Fin 2 → AffineFlat (extendArr A α a) := fun P ↦
    if P.2 = 0 then ⟨OrderDual.toDual P.1.set, mem_affineFlatFinset_extendArr_of_mem P.1.2⟩
    else ⟨OrderDual.toDual (P.1.set ∩ affineHyperplaneSet (hypPair α a)),
      (inter_hypPair_mem_affineFlatFinset
        (not_dirSubspace_le_ker_of_not_mem_normalSpan hα P.1) a).2.1⟩
  have htoF_mem : ∀ {Z : AffineFlat (extendArr A α a)} (hZ : Z.set ∈ affineFlatFinset A),
      toF Z = (⟨OrderDual.toDual Z.set, hZ⟩, 0) := fun hZ ↦ by dsimp only [toF]; split_ifs; rfl
  have htoF_not : ∀ {Z : AffineFlat (extendArr A α a)} (hnot : Z.set ∉ affineFlatFinset A),
      toF Z = ((exists_parent_flat_of_not_mem hnot).choose, 1) := fun hnot ↦ by
    dsimp only [toF]; split_ifs; rfl
  have hleft : Function.LeftInverse invF toF := fun Z ↦ by
    apply AffineFlat.ext
    by_cases hZ : Z.set ∈ affineFlatFinset A
    · rw [htoF_mem hZ]; dsimp only [invF]; split_ifs with h0
      · rfl
      · exact (h0 rfl).elim
    · rw [htoF_not hZ]; dsimp only [invF]; split_ifs with h0
      · exact absurd h0 one_ne_zero
      · exact (exists_parent_flat_of_not_mem hZ).choose_spec.1.symm
  have hright : Function.RightInverse invF toF := fun ⟨X, b⟩ ↦ by
    fin_cases b
    · dsimp only [invF]; split_ifs with h0
      · let Z₀ : AffineFlat (extendArr A α a) :=
          ⟨OrderDual.toDual X.set, mem_affineFlatFinset_extendArr_of_mem X.2⟩
        have hX_mem : Z₀.set ∈ affineFlatFinset A := by rw [AffineFlat.set_def]; exact X.2
        change toF Z₀ = (X, 0); rw [htoF_mem hX_mem]; exact Prod.ext (AffineFlat.ext rfl) rfl
      · exact (h0 rfl).elim
    · dsimp only [invF]; split_ifs with h0
      · exact absurd h0 (by decide)
      · let Z₁ : AffineFlat (extendArr A α a) :=
          ⟨OrderDual.toDual (X.set ∩ affineHyperplaneSet (hypPair α a)),
            (inter_hypPair_mem_affineFlatFinset
              (not_dirSubspace_le_ker_of_not_mem_normalSpan hα X) a).2.1⟩
        have hX_not : Z₁.set ∉ affineFlatFinset A := by rw [AffineFlat.set_def]; exact hnot_inter X
        have hZ₁_eq : Z₁.set = X.set ∩ affineHyperplaneSet (hypPair α a) := by
          rw [AffineFlat.set_def]; rfl
        change toF Z₁ = (X, 1); rw [htoF_not hX_not]
        exact Prod.ext (unique_parent_flat_of_not_mem hX_not
          (exists_parent_flat_of_not_mem hX_not).choose_spec.1 hZ₁_eq) rfl
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {Z₁ Z₂} ↦ by
        change toF Z₁ ≤ toF Z₂ ↔ Z₁ ≤ Z₂
        by_cases h1 : Z₁.set ∈ affineFlatFinset A <;> by_cases h2 : Z₂.set ∈ affineFlatFinset A
        · rw [htoF_mem h1, htoF_mem h2, Prod.le_def, AffineFlat.le_iff, AffineFlat.le_iff]
          simp only [le_refl, and_true]
          let X₁ : AffineFlat A := ⟨OrderDual.toDual Z₁.set, h1⟩
          let X₂ : AffineFlat A := ⟨OrderDual.toDual Z₂.set, h2⟩
          have hX₁ : X₁.set = Z₁.set := by rw [AffineFlat.set_def]; rfl
          have hX₂ : X₂.set = Z₂.set := by rw [AffineFlat.set_def]; rfl
          change X₂.set ⊆ X₁.set ↔ Z₂.set ⊆ Z₁.set
          rw [hX₁, hX₂]
        · obtain ⟨Y₂, hZY₂, _, _⟩ := exists_parent_flat_of_not_mem h2
          rw [htoF_mem h1, htoF_not h2, unique_parent_flat_of_not_mem h2
            (exists_parent_flat_of_not_mem h2).choose_spec.1 hZY₂, Prod.le_def,
            AffineFlat.le_iff, AffineFlat.le_iff]
          let X₁ : AffineFlat A := ⟨OrderDual.toDual Z₁.set, h1⟩
          have hX₁ : X₁.set = Z₁.set := by rw [AffineFlat.set_def]; rfl
          change (Y₂.set ⊆ X₁.set ∧ (0 : Fin 2) ≤ 1) ↔ Z₂.set ⊆ Z₁.set
          rw [hX₁]; simp only [Fin.zero_le, and_true]
          exact ⟨fun hsub ↦ hZY₂.symm ▸ Set.inter_subset_left.trans hsub,
            fun hsub ↦ parent_flat_subset_of_subset h2 (X := X₁) hZY₂ hsub⟩
        · obtain ⟨Y₁, hZY₁, _, _⟩ := exists_parent_flat_of_not_mem h1
          rw [htoF_not h1, htoF_mem h2, unique_parent_flat_of_not_mem h1
            (exists_parent_flat_of_not_mem h1).choose_spec.1 hZY₁, Prod.le_def,
            AffineFlat.le_iff, AffineFlat.le_iff]
          let X₂ : AffineFlat A := ⟨OrderDual.toDual Z₂.set, h2⟩
          have hX₂ : X₂.set = Z₂.set := by rw [AffineFlat.set_def]; rfl
          change (X₂.set ⊆ Y₁.set ∧ (1 : Fin 2) ≤ 0) ↔ Z₂.set ⊆ Z₁.set
          refine ⟨fun h ↦ absurd h.2 (by decide), fun hsub ↦ False.elim ?_⟩
          exact not_dirSubspace_le_ker_of_not_mem_normalSpan hα X₂
            (dirSubspace_le_ker_of_subset_hypPair (W := X₂)
              fun x hx ↦ (hZY₁ ▸ hsub (hX₂ ▸ hx)).2)
        · obtain ⟨Y₁, hZY₁, _, _⟩ := exists_parent_flat_of_not_mem h1
          obtain ⟨Y₂, hZY₂, _, _⟩ := exists_parent_flat_of_not_mem h2
          rw [htoF_not h1, htoF_not h2,
            unique_parent_flat_of_not_mem h1 (exists_parent_flat_of_not_mem h1).choose_spec.1 hZY₁,
            unique_parent_flat_of_not_mem h2 (exists_parent_flat_of_not_mem h2).choose_spec.1 hZY₂,
            Prod.le_def, AffineFlat.le_iff, AffineFlat.le_iff]
          simp only [le_refl, and_true]
          exact ⟨fun hsub ↦ by rw [hZY₁, hZY₂]; exact Set.inter_subset_inter_left _ hsub,
            fun hsub ↦ parent_flat_subset_of_subset h2 hZY₂
              (hsub.trans (hZY₁ ▸ Set.inter_subset_left))⟩ }

/-- All one-element extensions with `α ∉ normalSpan A` have mutually isomorphic intersection
posets. -/
noncomputable def classification_not_mem_normalSpan {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α α' : Fin d → F} (hα : α ∉ normalSpan A) (hα' : α' ∉ normalSpan A) (a a' : F) :
    AffineFlat (extendArr A α a) ≃o AffineFlat (extendArr A α' a') :=
  (extendArrOrderIsoProdFinTwo hα a).trans (extendArrOrderIsoProdFinTwo hα' a').symm

/-- Kernel intersection `K = ⋂_{i} ker α_i` of an arrangement `A`. -/
def normalKer (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) : Submodule F (Fin d → F) :=
  ⨅ i : Fin m, LinearMap.ker (A i).1

lemma normalKer_def (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    normalKer A = ⨅ i : Fin m, LinearMap.ker (A i).1 := by
  dsimp only [normalKer]

private lemma finrank_quot_normalKer_eq (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    finrank F ((Fin d → F) ⧸ normalKer A) = finrank F (normalSpan A) := by
  have h1 := Submodule.finrank_quotient_add_finrank (normalKer A)
  have h2 : finrank F (normalSpan A) = finrank F (Fin d → F) - finrank F (normalKer A) := by
    have heq : (⨅ i ∈ (Set.univ : Set (Fin m)), LinearMap.ker (A i).1) = normalKer A := by
      simp [normalKer]
    rw [normalSpan_def, ← Set.image_univ, finrank_span_normalVec_eq_sub_finrank_iInf_ker, heq]
  omega

private noncomputable def quotNormalKerCoordEquiv (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    ((Fin d → F) ⧸ normalKer A) ≃ₗ[F] (Fin (finrank F (normalSpan A)) → F) :=
  (Module.finBasis F ((Fin d → F) ⧸ normalKer A)).equivFun.trans
    (LinearEquiv.piCongrLeft' F (fun _ ↦ F) (finCongr (finrank_quot_normalKer_eq A)))

/-- Surjective linear projection `π : (Fin d → F) →ₗ[F] (Fin (finrank F (normalSpan A)) → F)`
with kernel `normalKer A`. -/
noncomputable def essentializeProj (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    (Fin d → F) →ₗ[F] (Fin (finrank F (normalSpan A)) → F) :=
  (quotNormalKerCoordEquiv A).toLinearMap.comp (normalKer A).mkQ

theorem essentializeProj_surjective (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    Function.Surjective (essentializeProj A) :=
  (quotNormalKerCoordEquiv A).surjective.comp (Submodule.mkQ_surjective _)

theorem ker_essentializeProj (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    LinearMap.ker (essentializeProj A) = normalKer A := by
  rw [essentializeProj, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot,
    Submodule.ker_mkQ]

private noncomputable def factorAlongEssentializeProj (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (f : (Fin d → F) →ₗ[F] F) (hf : normalKer A ≤ LinearMap.ker f) :
    (Fin (finrank F (normalSpan A)) → F) →ₗ[F] F :=
  ((normalKer A).liftQ f hf).comp (quotNormalKerCoordEquiv A).symm.toLinearMap

private lemma factorAlongEssentializeProj_comp (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (f : (Fin d → F) →ₗ[F] F) (hf : normalKer A ≤ LinearMap.ker f) :
    (factorAlongEssentializeProj A f hf).comp (essentializeProj A) = f := by
  ext x
  simp [factorAlongEssentializeProj, essentializeProj]

/-- Essentialized coordinate arrangement `ess(A)` in `Fin (finrank F (normalSpan A)) → F`. -/
noncomputable def essentializeArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    Fin m → ((Fin (finrank F (normalSpan A)) → F) →ₗ[F] F) × F :=
  fun i ↦ (factorAlongEssentializeProj A (A i).1 (iInf_le _ i), (A i).2)

/-- `essentializeArr A` is always essential (`IsEssentialArr (essentializeArr A)`). -/
theorem isEssentialArr_essentializeArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    IsEssentialArr (essentializeArr A) := by
  rw [isEssentialArr_def, eq_top_iff]
  intro y _
  have hle : (⨅ i ∈ (Set.univ : Set (Fin m)), LinearMap.ker (essentializeArr A i).1) ≤
      LinearMap.ker (dotForm y) := by
    intro z hz
    obtain ⟨x, rfl⟩ := essentializeProj_surjective A z
    have hx_ker : x ∈ normalKer A := by
      rw [normalKer, Submodule.mem_iInf]
      intro i
      have hzi := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz i) (Set.mem_univ i)
      rw [LinearMap.mem_ker] at hzi ⊢
      have hc := LinearMap.congr_fun
        (factorAlongEssentializeProj_comp A (A i).1 (iInf_le _ i)) x
      change (factorAlongEssentializeProj A (A i).1 (iInf_le _ i)) (essentializeProj A x) = 0
        at hzi
      rw [← LinearMap.comp_apply, hc] at hzi
      exact hzi
    rw [← ker_essentializeProj A, LinearMap.mem_ker] at hx_ker
    simp [hx_ker]
  rw [← mem_span_normalVec_iff_iInf_ker_le, Set.image_univ] at hle
  exact hle

/-- Descended normal vector in `Fin (finrank F (normalSpan A)) → F` for `α ∈ normalSpan A`. -/
noncomputable def essentializeNormalVec (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (α : Fin d → F) (hα : α ∈ normalSpan A) : Fin (finrank F (normalSpan A)) → F :=
  normalOfLin (factorAlongEssentializeProj A (dotForm α) (by
    have hα' : α ∈ Submodule.span F (normalVec A '' (Set.univ : Set (Fin m))) := by
      simpa [normalSpan_def] using hα
    rw [mem_span_normalVec_iff_iInf_ker_le] at hα'
    simpa [normalKer] using hα'))

/-- For `α ∈ normalSpan A`, `L(A + H_{α, a}) ≃o L(ess(A) + H_{ᾱ, a})`, reducing to an essential
arrangement. -/
noncomputable def extendArrEssentializeOrderIso (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    {α : Fin d → F} (hα : α ∈ normalSpan A) (a : F) :
    AffineFlat (extendArr A α a) ≃o
      AffineFlat (extendArr (essentializeArr A) (essentializeNormalVec A α hα) a) := by
  let π := essentializeProj A
  have hsurj := essentializeProj_surjective A
  have hcomp : ∀ k : Fin (m + 1),
      (extendArr (essentializeArr A) (essentializeNormalVec A α hα) a k).1.comp π =
        (extendArr A α a k).1 ∧
      (extendArr (essentializeArr A) (essentializeNormalVec A α hα) a k).2 =
        (extendArr A α a k).2 := fun k ↦ Fin.lastCases
    (by
      rw [extendArr_last, extendArr_last, hypPair_def, hypPair_def, essentializeNormalVec,
        dotForm_normalOfLin]
      exact ⟨factorAlongEssentializeProj_comp A (dotForm α) _, rfl⟩)
    (fun i ↦ by
      rw [extendArr_castSucc, extendArr_castSucc]
      exact ⟨factorAlongEssentializeProj_comp A (A i).1 (iInf_le _ i), rfl⟩) k
  have hpre : ∀ k : Fin (m + 1),
      π ⁻¹' affineHyperplaneSet (extendArr (essentializeArr A) (essentializeNormalVec A α hα) a k) =
        affineHyperplaneSet (extendArr A α a k) := fun k ↦ by
    ext x; simp only [Set.mem_preimage, mem_affineHyperplaneSet_iff]
    rw [← (hcomp k).1, ← (hcomp k).2, LinearMap.comp_apply]
  have hpre_iInter : ∀ S : Finset (Fin (m + 1)),
      π ⁻¹' (⋂ k ∈ S, affineHyperplaneSet
        (extendArr (essentializeArr A) (essentializeNormalVec A α hα) a k)) =
      ⋂ k ∈ S, affineHyperplaneSet (extendArr A α a k) := fun S ↦ by
    rw [Set.preimage_iInter₂]; simp only [hpre]
  have hpre_image : ∀ Z : AffineFlat (extendArr A α a), π ⁻¹' (π '' Z.set) = Z.set := fun Z ↦ by
    obtain ⟨_, S, _, hSZ⟩ := mem_affineFlatFinset_iff.mp Z.2
    rw [AffineFlat.set_def, ← hSZ, ← hpre_iInter S, Set.image_preimage_eq _ hsurj]
  have hne0_iff : ∀ k : Fin (m + 1),
      (extendArr (essentializeArr A) (essentializeNormalVec A α hα) a k).1 ≠ 0 ↔
        (extendArr A α a k).1 ≠ 0 := fun k ↦
    ⟨fun h1 h2 ↦ h1 (LinearMap.ext fun z ↦ by
        obtain ⟨x, rfl⟩ := hsurj z
        simpa [h2] using LinearMap.congr_fun (hcomp k).1 x),
     fun h1 h2 ↦ h1 (by rw [← (hcomp k).1, h2, LinearMap.zero_comp])⟩
  exact
    { toFun := fun Z ↦
        ⟨OrderDual.toDual (π '' Z.set), by
          obtain ⟨hne, S, hS, hSZ⟩ := mem_affineFlatFinset_iff.mp Z.2
          refine mem_affineFlatFinset_iff.mpr
            ⟨hne.image π, S, fun k hk ↦ (hne0_iff k).mpr (hS k hk), ?_⟩
          rw [AffineFlat.set_def, ← hSZ, ← hpre_iInter S, Set.image_preimage_eq _ hsurj]
          rfl⟩
      invFun := fun W ↦
        ⟨OrderDual.toDual (π ⁻¹' W.set), by
          obtain ⟨hne, S, hS, hSW⟩ := mem_affineFlatFinset_iff.mp W.2
          refine mem_affineFlatFinset_iff.mpr ⟨hne.preimage hsurj, S,
            fun k hk ↦ (hne0_iff k).mp (hS k hk), ?_⟩
          rw [AffineFlat.set_def, ← hSW, hpre_iInter S]
          rfl⟩
      left_inv := fun Z ↦ AffineFlat.ext (hpre_image Z)
      right_inv := fun W ↦ AffineFlat.ext (Set.image_preimage_eq _ hsurj)
      map_rel_iff' := fun {Z₁ Z₂} ↦ by
        change π '' Z₂.set ⊆ π '' Z₁.set ↔ Z₂.set ⊆ Z₁.set
        refine ⟨fun hsub ↦ ?_, Set.image_mono⟩
        rw [← hpre_image Z₁]
        exact (Set.subset_preimage_image π Z₂.set).trans (Set.preimage_mono hsub) }

end NonEssentialReduction

/-! ### 5. Special classifications: Corollaries 3.3, 3.4, and 3.5 -/

section SpecialClassifications

variable {F : Type*} [Field F] {d m : ℕ}

/-- Predicate that `A` is a linear (central) arrangement: every hyperplane passes through `0`. -/
def IsLinearArr {ι : Type*} (A : ι → ((Fin d → F) →ₗ[F] F) × F) : Prop :=
  ∀ i : ι, (A i).2 = 0

lemma isLinearArr_def {ι : Type*} (A : ι → ((Fin d → F) →ₗ[F] F) × F) :
    IsLinearArr A ↔ ∀ i : ι, (A i).2 = 0 := Iff.rfl

private lemma mem_affineHyperplaneSet_iff_of_stratumFlat_eq {V ι : Type*} [AddCommGroup V]
    [Module F V] [Fintype ι] {A : ι → (V →ₗ[F] F) × F} {x y : V}
    (hst : stratumFlat A x = stratumFlat A y) {k : ι} (hk : (A k).1 ≠ 0) :
    x ∈ affineHyperplaneSet (A k) ↔ y ∈ affineHyperplaneSet (A k) :=
  ⟨fun hx ↦ (hst ▸ stratumFlat_set_subset_of_mem_of_ne_zero hk hx) (mem_stratumFlat_set A y),
   fun hy ↦ (hst.symm ▸ stratumFlat_set_subset_of_mem_of_ne_zero hk hy) (mem_stratumFlat_set A x)⟩

/-- For an essential linear arrangement `A`, `L_0(A) = {0}`. -/
theorem zeroFlats_eq_singleton_zero {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A) : zeroFlats A = {0} := by
  classical
  ext v
  rw [mem_zeroFlats_iff, Finset.mem_singleton]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨_, S, _, hSv⟩ := mem_affineFlatFinset_iff.mp hv
    have h0_mem : (0 : Fin d → F) ∈ ({v} : Set (Fin d → F)) := by
      rw [← hSv]; refine Set.mem_iInter₂.mpr fun i _ ↦ ?_
      rw [mem_affineHyperplaneSet_iff, map_zero, hlin i]
    exact (Set.mem_singleton_iff.mp h0_mem).symm
  · subst hv
    refine mem_affineFlatFinset_iff.mpr
      ⟨⟨0, Set.mem_singleton 0⟩, Finset.univ.filter fun i ↦ (A i).1 ≠ 0,
        fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter,
      mem_affineHyperplaneSet_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun hx i _ ↦ by rw [hx, map_zero, hlin i]⟩
    have hx_ker : x ∈ normalKer A := by
      rw [normalKer, Submodule.mem_iInf]
      intro i
      by_cases hi0 : (A i).1 = 0
      · simp [hi0]
      · rw [LinearMap.mem_ker, h i hi0, hlin i]
    rw [normalKer, iInf_ker_eq_bot_of_isEssentialArr hA, Submodule.mem_bot] at hx_ker
    exact hx_ker

private lemma stratumFlat_inducedAdjointArr_eq_of_isLinearArr
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A)
    {X : AffineFlat (adjointArr A)} {α α' : Fin d → F}
    (hα : α ∈ arrStratum (adjointArr A) X) (hα' : α' ∈ arrStratum (adjointArr A) X)
    {a a' : F} (ha : a = 0 ↔ a' = 0) :
    stratumFlat (inducedAdjointArr A) (Fin.snoc α a) =
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') := by
  have hz0 : zeroFlats A = {0} := zeroFlats_eq_singleton_zero hA hlin
  have hstX : stratumFlat (adjointArr A) α = stratumFlat (adjointArr A) α' :=
    ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mp hα).trans
      ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mp hα').symm
  have hiff : ∀ k : zeroFlats A ⊕ oneFlats A,
      ((inducedAdjointArr A k).1 ≠ 0 ∧
        Fin.snoc α a ∈ affineHyperplaneSet (inducedAdjointArr A k)) ↔
      ((inducedAdjointArr A k).1 ≠ 0 ∧
        Fin.snoc α' a' ∈ affineHyperplaneSet (inducedAdjointArr A k)) := by
    rintro (v | L)
    · have hv0 : v.1 = 0 := Finset.mem_singleton.mp (hz0 ▸ v.2)
      refine and_congr_right fun _ ↦ ?_
      rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero,
        mem_affineHyperplaneSet_inducedAdjointZero]
      simp [hv0, eq_comm, ha]
    · rw [inducedAdjointArr_inr]
      refine and_congr_right fun _ ↦ ?_
      rw [mem_affineHyperplaneSet_inducedAdjointOne, mem_affineHyperplaneSet_inducedAdjointOne]
      have hL_ne : (adjointArr A L).1 ≠ 0 := by
        rw [adjointArr_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
        exact oneFlatGen_ne_zero A L
      have h1 := mem_affineHyperplaneSet_iff_of_stratumFlat_eq hstX hL_ne
      rw [adjointArr_apply, mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_hypPair] at h1
      simpa [mul_comm] using h1
  exact le_antisymm
    (stratumFlat_le_of_forall_mem fun k hne hmem ↦ ((hiff k).mp ⟨hne, hmem⟩).2)
    (stratumFlat_le_of_forall_mem fun k hne hmem ↦ ((hiff k).mpr ⟨hne, hmem⟩).2)

/-- **Corollary 3.3**: for an essential linear arrangement `A` and
`α, α' ∈ M(σA / X)` with `X ∈ L(σA)`, `L(A + H_α) ≃o L(A + H_{α'})`. -/
noncomputable def classification_2 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A)
    {X : AffineFlat (adjointArr A)} {α α' : Fin d → F}
    (hα : α ∈ arrStratum (adjointArr A) X) (hα' : α' ∈ arrStratum (adjointArr A) X) :
    AffineFlat (extendArr A α 0) ≃o AffineFlat (extendArr A α' 0) :=
  classification_1 hA (mem_arrStratum_self _ _)
    ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mpr
      (stratumFlat_inducedAdjointArr_eq_of_isLinearArr hA hlin hα hα' Iff.rfl).symm)

/-- **Corollary 3.4**: for an essential linear arrangement `A`,
`X ∈ L(σA)`, `α, α' ∈ M(σA / X)`, and nonzero `a, a' ∈ F \ {0}`, both
`L(A + H_α) ≃o L(A + H_{α'})` and `L(A + H_{α, a}) ≃o L(A + H_{α', a'})`. -/
noncomputable def classification_3 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (hlin : IsLinearArr A)
    {X : AffineFlat (adjointArr A)} {α α' : Fin d → F}
    (hα : α ∈ arrStratum (adjointArr A) X) (hα' : α' ∈ arrStratum (adjointArr A) X)
    {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    (AffineFlat (extendArr A α 0) ≃o AffineFlat (extendArr A α' 0)) ×
      (AffineFlat (extendArr A α a) ≃o AffineFlat (extendArr A α' a')) :=
  ⟨classification_2 hA hlin hα hα',
    classification_1 hA (mem_arrStratum_self _ _)
      ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mpr
        (stratumFlat_inducedAdjointArr_eq_of_isLinearArr hA hlin hα hα'
          ⟨fun h ↦ absurd h ha, fun h ↦ absurd h ha'⟩).symm)⟩

/-- The linear arrangement `A_0 = {H_{v} : v ∈ L_0(A)}` dual to `0`-dimensional flats of `A`. -/
def zeroFlatsLinearArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    zeroFlats A → ((Fin d → F) →ₗ[F] F) × F := fun v ↦ hypPair v.1 0

@[simp] lemma zeroFlatsLinearArr_apply (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (v : zeroFlats A) :
    zeroFlatsLinearArr A v = hypPair v.1 0 := by
  dsimp only [zeroFlatsLinearArr]

/-- The combined linear arrangement `Ā = A_0 ∪ σA^o` in `F^d`. -/
noncomputable def barAdjointArr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    (zeroFlats A ⊕ oneFlats A) → ((Fin d → F) →ₗ[F] F) × F :=
  Sum.elim (zeroFlatsLinearArr A) (adjointArr A)

@[simp] lemma barAdjointArr_inl (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (v : zeroFlats A) :
    barAdjointArr A (.inl v) = hypPair v.1 0 := by
  dsimp only [barAdjointArr, Sum.elim_inl, zeroFlatsLinearArr]

@[simp] lemma barAdjointArr_inr (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (L : oneFlats A) :
    barAdjointArr A (.inr L) = adjointArr A L := by
  dsimp only [barAdjointArr, Sum.elim_inr]

/-- **Corollary 3.5**: for an essential arrangement `A` and
`α, α' ∈ M(Ā / X)` with `X ∈ L(Ā)`, `L(A + H_α) ≃o L(A + H_{α'})`. -/
noncomputable def classification_4 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {X : AffineFlat (barAdjointArr A)} {α α' : Fin d → F}
    (hα : α ∈ arrStratum (barAdjointArr A) X) (hα' : α' ∈ arrStratum (barAdjointArr A) X) :
    AffineFlat (extendArr A α 0) ≃o AffineFlat (extendArr A α' 0) := by
  have hstX : stratumFlat (barAdjointArr A) α = stratumFlat (barAdjointArr A) α' :=
    ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mp hα).trans
      ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mp hα').symm
  have hmem_bar_iff : ∀ (β : Fin d → F) (k : zeroFlats A ⊕ oneFlats A),
      Fin.snoc β 0 ∈ affineHyperplaneSet (inducedAdjointArr A k) ↔
        β ∈ affineHyperplaneSet (barAdjointArr A k) := by
    intro β k; rcases k with v | L
    · rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero,
        barAdjointArr_inl, mem_affineHyperplaneSet_hypPair]
    · rw [inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne,
        barAdjointArr_inr, adjointArr_apply, mem_affineHyperplaneSet_hypPair]
  have hiff : ∀ k : zeroFlats A ⊕ oneFlats A,
      ((inducedAdjointArr A k).1 ≠ 0 ∧
        Fin.snoc α 0 ∈ affineHyperplaneSet (inducedAdjointArr A k)) ↔
      ((inducedAdjointArr A k).1 ≠ 0 ∧
        Fin.snoc α' 0 ∈ affineHyperplaneSet (inducedAdjointArr A k)) := by
    intro k; refine and_congr_right fun _ ↦ ?_
    rw [hmem_bar_iff α k, hmem_bar_iff α' k]
    by_cases hk0 : (barAdjointArr A k).1 = 0
    · simp [mem_affineHyperplaneSet_iff, hk0]
    · exact mem_affineHyperplaneSet_iff_of_stratumFlat_eq hstX hk0
  have hst_tilde : stratumFlat (inducedAdjointArr A) (Fin.snoc α 0) =
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' 0) :=
    le_antisymm
      (stratumFlat_le_of_forall_mem fun k hne hmem ↦ ((hiff k).mp ⟨hne, hmem⟩).2)
      (stratumFlat_le_of_forall_mem fun k hne hmem ↦ ((hiff k).mpr ⟨hne, hmem⟩).2)
  exact classification_1 hA (mem_arrStratum_self _ _)
    ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mpr hst_tilde.symm)

end SpecialClassifications

end Papers.arxiv_2308_09885
