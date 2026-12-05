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

public import Papers.arxiv_2308_09885.Defs

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Classification of One-Element Extensions of Hyperplane Arrangements

Formalization of Section 3 of Hang Cai, Houshan Fu, and Suijie Wang,
*One-element Extensions of Hyperplane Arrangements* (`arXiv:2308.09885`), under standard Lean
axioms:

- **Flat & subset rank** (`\eqref{rank}`, `\eqref{rank-identity}`): `flatRank`, `subsetRank`,
  `subsetRank_eq_flatRank_of_iInter_eq`, `flatRank_eq_subsetRank_arrLocalize`.
- **Key monotonicity lemmas**: `lemma_3_1`, `subsetRank_extendArr_localize_le`,
  and `lemma_3_2`.
- **Main classification theorem**: `classification_1` constructing
  the explicit order isomorphism `AffineFlat (extendArr A α a) ≃o AffineFlat (extendArr A α' a')`
  when `(α, a)` and `(α', a')` lie in the same stratum of `inducedAdjointArr A`.
- **Non-essential reduction**: `extendArrOrderIsoProdFinTwo` for
  `α ∉ normalSpan A`, and quotient reduction `extendArrEssentializeOrderIso` for
  `α ∈ normalSpan A`.
- **Special classifications**: `classification_2`, `classification_3`, and `classification_4`.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### 1. Rank of flats and subsets (`\eqref{rank}`, `\eqref{rank-identity}`) -/

section SubsetRank

variable {F ι : Type*} [Field F]

/-- The rank `rank_A(B) = rank {α_i | i ∈ B}` of a subset `B : Finset ι` of hyperplanes. -/
noncomputable def subsetRank {d : ℕ} (A : ι → ((Fin d → F) →ₗ[F] F) × F) (B : Finset ι) : ℕ :=
  finrank F (Submodule.span F (normalVec A '' (B : Set ι)))

lemma subsetRank_def {d : ℕ} (A : ι → ((Fin d → F) →ₗ[F] F) × F) (B : Finset ι) :
    subsetRank A B = finrank F (Submodule.span F (normalVec A '' (B : Set ι))) := by
  dsimp only [subsetRank]

theorem subsetRank_mono {d : ℕ} (A : ι → ((Fin d → F) →ₗ[F] F) × F) {B₁ B₂ : Finset ι}
    (h : B₁ ⊆ B₂) : subsetRank A B₁ ≤ subsetRank A B₂ := by
  rw [subsetRank_def, subsetRank_def]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h)))

private def dotFormLM (d : ℕ) : (Fin d → F) →ₗ[F] Dual F (Fin d → F) where
  toFun := dotForm
  map_add' α β := LinearMap.ext fun x ↦ by simp [dotForm_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c α := LinearMap.ext fun x ↦ by simp [dotForm_apply, mul_assoc, Finset.mul_sum]

private lemma dotFormLM_injective (d : ℕ) : Function.Injective (dotFormLM (F := F) d) := by
  intro u v h
  have hsub : dotForm (u - v) = 0 := LinearMap.ext fun x ↦ by
    have hx : dotForm u x = dotForm v x := LinearMap.congr_fun h x
    simp only [dotForm_apply, LinearMap.zero_apply, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib] at hx ⊢
    exact sub_eq_zero.mpr hx
  exact sub_eq_zero.mp (dotForm_eq_zero_iff.mp hsub)

private lemma dualCoannihilator_map_dotFormLM {d : ℕ} (W : Submodule F (Fin d → F)) :
    (W.map (dotFormLM d)).dualCoannihilator = ⨅ w ∈ W, LinearMap.ker (dotForm w) := by
  ext x
  simp only [Submodule.mem_dualCoannihilator, Submodule.mem_map, Submodule.mem_iInf,
    LinearMap.mem_ker]
  exact ⟨fun h w hw ↦ h (dotForm w) ⟨w, hw, rfl⟩, by rintro h _ ⟨w, hw, rfl⟩; exact h w hw⟩

private lemma dualCoannihilator_span_normalVec {d : ℕ}
    (A : ι → ((Fin d → F) →ₗ[F] F) × F) (S : Set ι) :
    ((Submodule.span F (normalVec A '' S)).map (dotFormLM d)).dualCoannihilator =
      ⨅ i ∈ S, LinearMap.ker (A i).1 := by
  rw [dualCoannihilator_map_dotFormLM]; ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h i hi ↦ ?_, fun h w hw ↦ ?_⟩
  · simpa using h (normalVec A i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · induction hw using Submodule.span_induction with
    | mem _ hmem => obtain ⟨i, hi, rfl⟩ := hmem; simpa using h i hi
    | zero => simp
    | add u v _ _ hu hv =>
      have hadd := LinearMap.congr_fun (map_add (dotFormLM d) u v) x
      dsimp only [dotFormLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply] at hadd
      rw [hadd, hu, hv, add_zero]
    | smul c u _ hu =>
      have hsmul := LinearMap.congr_fun (map_smul (dotFormLM d) c u) x
      dsimp only [dotFormLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        smul_eq_mul] at hsmul
      rw [hsmul, hu, mul_zero]

/-- A vector `β` lies in `span {α_i | i ∈ S}` iff `⋂_{i ∈ S} ker α_i ≤ ker β`. -/
theorem mem_span_normalVec_iff_iInf_ker_le {d : ℕ}
    (A : ι → ((Fin d → F) →ₗ[F] F) × F) (S : Set ι) (β : Fin d → F) :
    β ∈ Submodule.span F (normalVec A '' S) ↔
      (⨅ i ∈ S, LinearMap.ker (A i).1) ≤ LinearMap.ker (dotForm β) := by
  let W := Submodule.span F (normalVec A '' S)
  have hmap : β ∈ W ↔ dotFormLM d β ∈ W.map (dotFormLM d) :=
    ⟨fun h ↦ Submodule.mem_map.mpr ⟨β, h, rfl⟩, fun h ↦ by
      obtain ⟨u, hu, heq⟩ := Submodule.mem_map.mp h
      exact dotFormLM_injective d heq ▸ hu⟩
  rw [hmap, ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W.map (dotFormLM d)),
    dualCoannihilator_span_normalVec, Submodule.mem_dualAnnihilator]
  exact Iff.rfl

/-- Rank-nullity bridge: `finrank (span {α_i | i ∈ S}) = d - finrank (⋂_{i ∈ S} ker α_i)`. -/
theorem finrank_span_normalVec_eq_sub_finrank_iInf_ker {d : ℕ}
    (A : ι → ((Fin d → F) →ₗ[F] F) × F) (S : Set ι) :
    finrank F ↥(Submodule.span F (normalVec A '' S)) =
      finrank F (Fin d → F) - finrank F ↥(⨅ i ∈ S, LinearMap.ker (A i).1) := by
  let W := Submodule.span F (normalVec A '' S)
  let K : Submodule F (Fin d → F) := ⨅ i ∈ S, LinearMap.ker (A i).1
  have h1 : finrank F W = finrank F (W.map (dotFormLM d)) :=
    (Submodule.equivMapOfInjective (dotFormLM d) (dotFormLM_injective d) W).finrank_eq
  have h2 : W.map (dotFormLM d) = K.dualAnnihilator := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W.map (dotFormLM d)),
      dualCoannihilator_span_normalVec]
  have h3 : finrank F K.dualAnnihilator = finrank F ((Fin d → F) ⧸ K) :=
    (Subspace.quotEquivAnnihilator K).finrank_eq.symm
  have h4 : finrank F ((Fin d → F) ⧸ K) + finrank F ↥(⨅ i ∈ S, LinearMap.ker (A i).1) =
      finrank F (Fin d → F) := Submodule.finrank_quotient_add_finrank K
  dsimp only [W] at h1; rw [h1, h2, h3]; omega

end SubsetRank

section FlatRank

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- The rank `rank_A(X) = dim V - dim X` of an affine flat `X : AffineFlat A`. -/
noncomputable def flatRank {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) : ℕ :=
  finrank F V - affineFlatDim X

lemma flatRank_def {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) :
    flatRank X = finrank F V - affineFlatDim X := by dsimp only [flatRank]

/-- Equation `\eqref{rank-identity}`: if `X = ⋂_{H ∈ B} H ∈ L(A)`, then `rank_A(B) = rank_A(X)`. -/
theorem subsetRank_eq_flatRank_of_iInter_eq {d : ℕ}
    {A : ι → ((Fin d → F) →ₗ[F] F) × F} {B : Finset ι} {X : AffineFlat A}
    (hBX : (⋂ i ∈ B, affineHyperplaneSet (A i)) = X.set) :
    subsetRank A B = flatRank X := by
  have hB : (⨅ i ∈ (B : Set ι), LinearMap.ker (A i).1) = ⨅ i ∈ B, LinearMap.ker (A i).1 := by
    ext v; simp
  rw [subsetRank_def, flatRank_def, affineFlatDim_def,
    vectorSpan_affineFlat_eq_iInf_ker X.set_nonempty hBX,
    finrank_span_normalVec_eq_sub_finrank_iInf_ker, hB]

/-- `X.set` equals the intersection of all hyperplanes in its localization `arrLocalize A X`. -/
theorem iInter_arrLocalize_eq {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) :
    (⋂ i ∈ arrLocalize A X, affineHyperplaneSet (A i)) = X.set := by
  obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
  ext x
  simp only [Set.mem_iInter, mem_arrLocalize_iff]
  refine ⟨fun h ↦ ?_, fun hx i hi ↦ hi hx⟩
  rw [AffineFlat.set_def, ← hSX]
  refine Set.mem_iInter₂.mpr fun i hi ↦ h i ?_
  rw [AffineFlat.set_def, ← hSX]
  exact Set.iInter₂_subset i hi

/-- `rank_A(X) = rank_A(A_X)` for every flat `X : AffineFlat A`. -/
theorem flatRank_eq_subsetRank_arrLocalize {d : ℕ}
    {A : ι → ((Fin d → F) →ₗ[F] F) × F} (X : AffineFlat A) :
    flatRank X = subsetRank A (arrLocalize A X) :=
  (subsetRank_eq_flatRank_of_iInter_eq (iInter_arrLocalize_eq X)).symm

end FlatRank

/-! ### 2. Key lemmas for essential arrangements (Lemmas 3.1 and 3.2) -/

section KeyLemmas

variable {F : Type*} [Field F] {d m : ℕ}

private lemma finrank_inf_ker_of_not_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W : Submodule F V) (f : V →ₗ[F] F) (hf : ¬ W ≤ LinearMap.ker f) :
    finrank F ↥(W ⊓ LinearMap.ker f) + 1 = finrank F W := by
  have hf0 : f ≠ 0 := fun h0 ↦ hf (by simp [h0])
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, f v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hf0 (LinearMap.ext hall)
  have hsurj : Function.Surjective f := fun r ↦
    ⟨(r * (f v₀)⁻¹) • v₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ hv₀]⟩
  have hq1 : finrank F (V ⧸ LinearMap.ker f) = 1 := by
    rw [(LinearMap.quotKerEquivOfSurjective f hsurj).finrank_eq, Module.finrank_self]
  have hsup : W ⊔ LinearMap.ker f = ⊤ := by
    have hlt : LinearMap.ker f < W ⊔ LinearMap.ker f :=
      lt_of_le_of_ne le_sup_right fun h ↦ hf (h ▸ le_sup_left)
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle_top : finrank F ↥(W ⊔ LinearMap.ker f) ≤ finrank F V := Submodule.finrank_le _
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
    rw [hq1] at hq
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker f)
  rw [hsup, finrank_top] at hdim
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [hq1] at hq
  omega

lemma vectorSpan_eq_dirSubspace {V ι : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] {A : ι → (V →ₗ[F] F) × F} (X : AffineFlat A) :
    vectorSpan F X.set = dirSubspace X := by
  ext v
  obtain ⟨x₀, hx₀⟩ := X.set_nonempty
  obtain ⟨⟨u₀, hu₀⟩, hx₀_eq⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hx₀
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · induction hv using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hmem
      obtain ⟨⟨ux, hux⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hx
      obtain ⟨⟨uy, huy⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hy
      simpa [vsub_eq_sub, add_sub_add_left_eq_sub] using (dirSubspace X).sub_mem hux huy
    | zero => exact (dirSubspace X).zero_mem
    | add _ _ _ _ h1 h2 => exact (dirSubspace X).add_mem h1 h2
    | smul c _ _ h1 => exact (dirSubspace X).smul_mem c h1
  · have hmem1 : basePoint X + (u₀ + v) ∈ X.set :=
      (mem_affineFlat_set_iff_add_dirSubspace X).mpr
        ⟨⟨u₀ + v, (dirSubspace X).add_mem hu₀ hv⟩, rfl⟩
    have hsub := vsub_mem_vectorSpan F hmem1 hx₀
    rw [← hx₀_eq, vsub_eq_sub] at hsub
    simpa [add_sub_add_left_eq_sub] using hsub

/-- Every nonzero hyperplane containing `x` also contains `stratumFlat A x`. -/
theorem stratumFlat_set_subset_of_mem_of_ne_zero {V ι : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] {A : ι → (V →ₗ[F] F) × F} {x : V} {i : ι}
    (hne : (A i).1 ≠ 0) (hx : x ∈ affineHyperplaneSet (A i)) :
    (stratumFlat A x).set ⊆ affineHyperplaneSet (A i) := by
  let H : AffineFlat A := ⟨OrderDual.toDual (affineHyperplaneSet (A i)),
    mem_affineFlatFinset_iff.mpr ⟨⟨x, hx⟩, {i}, by simp [hne], by simp⟩⟩
  exact (le_stratumFlat_iff A x H).mpr hx

lemma stratumFlat_le_of_forall_mem {V ι : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] {A : ι → (V →ₗ[F] F) × F} {x y : V}
    (h : ∀ i : ι, (A i).1 ≠ 0 → x ∈ affineHyperplaneSet (A i) →
      y ∈ affineHyperplaneSet (A i)) :
    stratumFlat A x ≤ stratumFlat A y := by
  rw [le_stratumFlat_iff]
  obtain ⟨_, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp (stratumFlat A x).2
  have hxS : x ∈ ⋂ i ∈ S, affineHyperplaneSet (A i) := hSX.symm ▸ mem_stratumFlat_set A x
  rw [AffineFlat.set_def, ← hSX]
  exact Set.mem_iInter₂.mpr fun i hi ↦ h i (hS i hi) (Set.mem_iInter₂.mp hxS i hi)

/-- In an essential arrangement `A`, the intersection of all normal kernels is `⊥`. -/
theorem iInf_ker_eq_bot_of_isEssentialArr {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) : (⨅ i : Fin m, LinearMap.ker (A i).1) = ⊥ := by
  have h0 : (⨅ i ∈ (Set.univ : Set (Fin m)), LinearMap.ker (A i).1) = ⊥ := by
    rw [← dualCoannihilator_span_normalVec, Set.image_univ, (isEssentialArr_def A).mp hA]
    ext x
    simp only [Submodule.mem_dualCoannihilator, Submodule.mem_map, Submodule.mem_top, true_and,
      Submodule.mem_bot]
    refine ⟨fun h ↦ ?_, fun hx _ ⟨v, hv⟩ ↦ by simp [← hv, hx]⟩
    by_contra hx0
    have hdot : dotForm x ≠ 0 := fun hd ↦ hx0 (dotForm_eq_zero_iff.mp hd)
    obtain ⟨v, hv⟩ : ∃ v : Fin d → F, dotForm x v ≠ 0 := by
      by_contra hall; push Not at hall; exact hdot (LinearMap.ext hall)
    have hcomm : dotForm v x = dotForm x v := by
      simp only [dotForm_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact hv (hcomm ▸ h (dotForm v) ⟨v, rfl⟩)
  simpa using h0

/-- Intersecting a nonempty affine flat `Y` with a hyperplane `H_{α, a}` whose normal kernel does
not contain `dirSubspace Y` produces a nonempty flat of dimension `dim Y - 1`. -/
theorem inter_hypPair_mem_affineFlatFinset {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {Y : AffineFlat A} {α : Fin d → F} (hnot : ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α))
    (a : F) :
    (Y.set ∩ affineHyperplaneSet (hypPair α a)).Nonempty ∧
      Y.set ∩ affineHyperplaneSet (hypPair α a) ∈ affineFlatFinset (extendArr A α a) ∧
      finrank F (vectorSpan F (Y.set ∩ affineHyperplaneSet (hypPair α a))) + 1 =
        affineFlatDim Y := by
  obtain ⟨v₀, hv₀, hv₀_ker⟩ : ∃ v₀ ∈ dirSubspace Y, dotForm α v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hnot hall
  let y₀ := basePoint Y
  let c := (a - dotForm α y₀) * (dotForm α v₀)⁻¹
  let z₀ := y₀ + c • v₀
  have hz₀_Y : z₀ ∈ Y.set :=
    (mem_affineFlat_set_iff_add_dirSubspace Y).mpr ⟨⟨c • v₀, (dirSubspace Y).smul_mem c hv₀⟩, rfl⟩
  have hz₀_H : z₀ ∈ affineHyperplaneSet (hypPair α a) := by
    rw [hypPair_def, mem_affineHyperplaneSet_iff]
    dsimp only [z₀, c]
    rw [map_add, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hv₀_ker, add_sub_cancel]
  have hne : (Y.set ∩ affineHyperplaneSet (hypPair α a)).Nonempty := ⟨z₀, hz₀_Y, hz₀_H⟩
  obtain ⟨_, S, hS, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
  let S' : Finset (Fin (m + 1)) := insert (Fin.last m) (S.map (Fin.castSuccEmb))
  have hS' : ∀ k ∈ S', (extendArr A α a k).1 ≠ 0 := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hkS
    · have hα0 : dotForm α ≠ 0 := fun h0 ↦ hnot (by simp [h0])
      simpa [hypPair_def] using hα0
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hkS
      simpa using hS i hi
  have hS'_eq : (⋂ k ∈ S', affineHyperplaneSet (extendArr A α a k)) =
      Y.set ∩ affineHyperplaneSet (hypPair α a) := by
    ext x
    simp only [S', Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, Set.mem_iInter,
      Set.mem_inter_iff]
    refine ⟨fun h ↦ ⟨?_, by simpa using h (Fin.last m) (Or.inl rfl)⟩, fun ⟨hxY, hxH⟩ k hk ↦ ?_⟩
    · rw [AffineFlat.set_def, ← hSY]
      exact Set.mem_iInter₂.mpr fun i hi ↦ by simpa using h i.castSucc (Or.inr ⟨i, hi, rfl⟩)
    · rcases hk with rfl | ⟨i, hi, rfl⟩
      · simpa using hxH
      · rw [AffineFlat.set_def, ← hSY] at hxY
        simpa using Set.mem_iInter₂.mp hxY i hi
  have hdir_inter : vectorSpan F (Y.set ∩ affineHyperplaneSet (hypPair α a)) =
      dirSubspace Y ⊓ LinearMap.ker (dotForm α) := by
    rw [vectorSpan_affineFlat_eq_iInf_ker hne hS'_eq, ← vectorSpan_eq_dirSubspace Y,
      vectorSpan_affineFlat_eq_iInf_ker Y.set_nonempty hSY]
    ext v
    simp only [S', Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, Submodule.mem_iInf,
      Submodule.mem_inf, LinearMap.mem_ker]
    refine ⟨fun h ↦ ⟨fun i hi ↦ by simpa using h i.castSucc (Or.inr ⟨i, hi, rfl⟩),
        by simpa [hypPair_def] using h (Fin.last m) (Or.inl rfl)⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
    rcases hk with rfl | ⟨i, hi, rfl⟩
    · simpa [hypPair_def] using h2
    · simpa using h1 i hi
  refine ⟨hne, mem_affineFlatFinset_iff.mpr ⟨hne, S', hS', hS'_eq⟩, ?_⟩
  rw [hdir_inter, affineFlatDim_def, vectorSpan_eq_dirSubspace Y]
  exact finrank_inf_ker_of_not_le (dirSubspace Y) (dotForm α) hnot

/-- Every flat of an essential arrangement `A` contains at least one `0`-dimensional flat. -/
theorem exists_zeroFlat_mem_of_isEssentialArr {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (Y : AffineFlat A) :
    ∃ v ∈ zeroFlats A, v ∈ Y.set := by
  induction hn : affineFlatDim Y using Nat.strong_induction_on generalizing Y with
  | _ k ih =>
    by_cases hk0 : k = 0
    · obtain ⟨y₀, hy₀⟩ := Y.set_nonempty
      have hdir0 : dirSubspace Y = ⊥ :=
        Submodule.finrank_eq_zero.mp (by
          rw [← vectorSpan_eq_dirSubspace Y, ← affineFlatDim_def, hn, hk0])
      have hset : Y.set = {y₀} := by
        ext x
        rw [mem_affineFlat_set_iff_add_dirSubspace Y, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩
          rw [hdir0, Submodule.mem_bot] at hv
          have hy₀' := hy₀
          rw [mem_affineFlat_set_iff_add_dirSubspace Y] at hy₀'
          obtain ⟨⟨w, hw⟩, rfl⟩ := hy₀'
          rw [hdir0, Submodule.mem_bot] at hw
          simp [hv, hw]
        · rintro rfl
          have hy₀' := hy₀
          rwa [mem_affineFlat_set_iff_add_dirSubspace Y] at hy₀'
      refine ⟨y₀, mem_zeroFlats_iff.mpr (hset ▸ Y.2), hy₀⟩
    · have hdir_ne : dirSubspace Y ≠ ⊥ := fun hbot ↦ hk0 (by
        rw [← hn, affineFlatDim_def, vectorSpan_eq_dirSubspace Y]; simp [hbot])
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, ¬ dirSubspace Y ≤ LinearMap.ker (A i₀).1 := by
        by_contra hall; push Not at hall
        have hle : dirSubspace Y ≤ ⨅ i : Fin m, LinearMap.ker (A i).1 := le_iInf hall
        rw [iInf_ker_eq_bot_of_isEssentialArr hA, le_bot_iff] at hle
        exact hdir_ne hle
      have hi₀' : ¬ dirSubspace Y ≤ LinearMap.ker (dotForm (normalVec A i₀)) := by
        simpa using hi₀
      obtain ⟨hne, _, hdim_drop⟩ := inter_hypPair_mem_affineFlatFinset hi₀' (A i₀).2
      have hhyp_eq : hypPair (normalVec A i₀) (A i₀).2 = A i₀ := by
        rw [hypPair_def, dotForm_normalVec]
      rw [hhyp_eq] at hne hdim_drop
      have hmemA : Y.set ∩ affineHyperplaneSet (A i₀) ∈ affineFlatFinset A := by
        obtain ⟨_, S, hS, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
        have hi₀_ne : (A i₀).1 ≠ 0 := fun h0 ↦ hi₀ (by simp [h0])
        refine mem_affineFlatFinset_iff.mpr ⟨hne, insert i₀ S,
          fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hi₀_ne) (hS j), ?_⟩
        ext x
        simp only [Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
        refine ⟨fun h ↦ ⟨?_, h i₀ (Or.inl rfl)⟩, fun ⟨hxY, hxi⟩ j hj ↦ ?_⟩
        · rw [AffineFlat.set_def, ← hSY]
          exact Set.mem_iInter₂.mpr fun j hjS ↦ h j (Or.inr hjS)
        · rcases hj with rfl | hjS
          · exact hxi
          · rw [AffineFlat.set_def, ← hSY] at hxY
            exact Set.mem_iInter₂.mp hxY j hjS
      let Y' : AffineFlat A := ⟨OrderDual.toDual (Y.set ∩ affineHyperplaneSet (A i₀)), hmemA⟩
      have hY'_dim : affineFlatDim Y' < k := by
        have hd : affineFlatDim Y' + 1 = affineFlatDim Y := by
          rw [affineFlatDim_def]; exact hdim_drop
        omega
      obtain ⟨v, hv0, hvY'⟩ := ih (affineFlatDim Y') hY'_dim Y' rfl
      exact ⟨v, hv0, hvY'.1⟩

private lemma iInf_ker_mem_oneFlats_of_finrank_eq_one {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (S : Finset (Fin m)) (hfr : finrank F ↥(⨅ i ∈ S, LinearMap.ker (A i).1) = 1) :
    (⨅ i ∈ S, LinearMap.ker (A i).1) ∈ oneFlats A := by
  classical
  rw [mem_oneFlats_iff]
  refine ⟨hfr, ?_⟩
  let S' := S.filter fun i ↦ (linearizeArr A i).1 ≠ 0
  have hne : (⋂ i ∈ S', affineHyperplaneSet (linearizeArr A i)).Nonempty :=
    ⟨0, Set.mem_iInter₂.mpr fun i _ ↦ by simp [mem_affineHyperplaneSet_iff]⟩
  let X : AffineFlat (linearizeArr A) :=
    ⟨OrderDual.toDual (⋂ i ∈ S', affineHyperplaneSet (linearizeArr A i)),
      mem_affineFlatFinset_iff.mpr ⟨hne, S', fun i hi ↦ (Finset.mem_filter.mp hi).2, rfl⟩⟩
  have hXset : (⋂ i ∈ S', affineHyperplaneSet (linearizeArr A i)) = X.set := by
    rw [AffineFlat.set_def]; rfl
  refine ⟨X, ?_⟩
  rw [← hXset, vectorSpan_affineFlat_eq_iInf_ker hne hXset]
  ext v
  simp only [S', Finset.mem_filter, Submodule.mem_iInf, LinearMap.mem_ker, linearizeArr_apply]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ h i hi.1⟩
  by_cases h0 : (A i).1 = 0
  · simp [h0]
  · exact h i ⟨hi, h0⟩

private lemma iInf_ker_eq_iSup_oneFlats {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) (S : Finset (Fin m)) :
    (⨅ i ∈ S, LinearMap.ker (A i).1) =
      ⨆ (L : oneFlats A) (_ : L.1 ≤ ⨅ i ∈ S, LinearMap.ker (A i).1), L.1 := by
  classical
  induction hn : finrank F ↥(⨅ i ∈ S, LinearMap.ker (A i).1) using Nat.strong_induction_on
    generalizing S with
  | _ k ih =>
    let Z : Submodule F (Fin d → F) := ⨅ i ∈ S, LinearMap.ker (A i).1
    change finrank F ↥Z = k at hn
    let M : Submodule F (Fin d → F) := ⨆ (L : oneFlats A) (_ : L.1 ≤ Z), L.1
    have hMZ : M ≤ Z := iSup₂_le fun L hL ↦ hL
    refine le_antisymm ?_ hMZ
    by_cases hk0 : k = 0
    · have hZ0 : Z = ⊥ := Submodule.finrank_eq_zero.mp (hn.trans hk0)
      change Z ≤ M; rw [hZ0]; exact bot_le
    by_cases hk1 : k = 1
    · have hL : Z ∈ oneFlats A := iInf_ker_mem_oneFlats_of_finrank_eq_one S (hn.trans hk1)
      exact le_iSup₂ (f := fun (L : oneFlats A) (_ : L.1 ≤ Z) ↦ L.1) ⟨Z, hL⟩ le_rfl
    have hZ_ne : Z ≠ ⊥ := fun hbot ↦ hk0 (by
      have h0 : finrank F Z = 0 := by simp [hbot]
      exact hn.symm.trans h0)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, ¬ Z ≤ LinearMap.ker (A i₀).1 := by
      by_contra hall; push Not at hall
      exact hZ_ne (le_bot_iff.mp ((le_iInf hall).trans_eq (iInf_ker_eq_bot_of_isEssentialArr hA)))
    have hstep : ∀ j : Fin m, ¬ Z ≤ LinearMap.ker (A j).1 →
        (⨅ i ∈ insert j S, LinearMap.ker (A i).1) = Z ⊓ LinearMap.ker (A j).1 ∧
          finrank F ↥(Z ⊓ LinearMap.ker (A j).1) + 1 = k := by
      intro j hj
      have heq : (⨅ i ∈ insert j S, LinearMap.ker (A i).1) = Z ⊓ LinearMap.ker (A j).1 := by
        ext v; simp [Z, Finset.mem_insert, or_imp, forall_and, and_comm]
      exact ⟨heq, hn ▸ finrank_inf_ker_of_not_le Z (A j).1 hj⟩
    obtain ⟨heq₁, hfr₁⟩ := hstep i₀ hi₀
    let Z₁ := Z ⊓ LinearMap.ker (A i₀).1
    have hfr₁' : finrank F ↥Z₁ + 1 = k := hfr₁
    have hZ₁_eq : Z₁ = ⨆ (L : oneFlats A) (_ : L.1 ≤ Z₁), L.1 := by
      have hih₁ := ih (finrank F ↥Z₁) (by omega) (insert i₀ S)
        (congrArg (fun N : Submodule F (Fin d → F) ↦ finrank F ↥N) heq₁)
      rwa [heq₁] at hih₁
    have hZ₁_le_M : Z₁ ≤ M := by
      rw [hZ₁_eq]
      exact iSup₂_le fun L (hL : L.1 ≤ Z₁) ↦
        le_iSup₂ (f := fun (L : oneFlats A) (_ : L.1 ≤ Z) ↦ L.1) L (hL.trans inf_le_left)
    have hZ₁_ne : Z₁ ≠ ⊥ := fun hbot ↦ by
      have h0 : finrank F Z₁ = 0 := by simp [hbot]
      omega
    have hexL₁ : ∃ L₁ : oneFlats A, L₁.1 ≤ Z₁ := by
      by_contra hall; push Not at hall
      have hle_bot : Z₁ ≤ ⊥ := by
        rw [hZ₁_eq]
        exact iSup₂_le fun L (hL : L.1 ≤ Z₁) ↦ (hall L hL).elim
      exact hZ₁_ne (le_bot_iff.mp hle_bot)
    obtain ⟨L₁, hL₁⟩ := hexL₁
    obtain ⟨i₁, hi₁_u⟩ : ∃ i₁ : Fin m, (A i₁).1 (oneFlatGen A L₁) ≠ 0 := by
      by_contra hall; push Not at hall
      have hmem : oneFlatGen A L₁ ∈ (⨅ i : Fin m, LinearMap.ker (A i).1) :=
        (Submodule.mem_iInf _).mpr hall
      rw [iInf_ker_eq_bot_of_isEssentialArr hA, Submodule.mem_bot] at hmem
      exact oneFlatGen_ne_zero A L₁ hmem
    have hi₁ : ¬ Z ≤ LinearMap.ker (A i₁).1 := fun hle ↦
      hi₁_u (hle ((inf_le_left : Z₁ ≤ Z) (hL₁ (oneFlatGen_mem A L₁))))
    obtain ⟨heq₂, hfr₂⟩ := hstep i₁ hi₁
    let Z₂ := Z ⊓ LinearMap.ker (A i₁).1
    have hfr₂' : finrank F ↥Z₂ + 1 = k := hfr₂
    have hZ₂_eq : Z₂ = ⨆ (L : oneFlats A) (_ : L.1 ≤ Z₂), L.1 := by
      have hih₂ := ih (finrank F ↥Z₂) (by omega) (insert i₁ S)
        (congrArg (fun N : Submodule F (Fin d → F) ↦ finrank F ↥N) heq₂)
      rwa [heq₂] at hih₂
    have hZ₂_le_M : Z₂ ≤ M := by
      rw [hZ₂_eq]
      exact iSup₂_le fun L (hL : L.1 ≤ Z₂) ↦
        le_iSup₂ (f := fun (L : oneFlats A) (_ : L.1 ≤ Z) ↦ L.1) L (hL.trans inf_le_left)
    have hlt12 : Z₁ < Z₁ ⊔ Z₂ := by
      refine lt_of_le_of_ne le_sup_left fun hsup12 ↦ ?_
      have hZ₂_le_Z₁ : Z₂ ≤ Z₁ := hsup12 ▸ le_sup_right
      have hZ₂_eq_Z₁ : Z₂ = Z₁ := Submodule.eq_of_le_of_finrank_eq hZ₂_le_Z₁ (by omega)
      have hu_mem : oneFlatGen A L₁ ∈ Z₂ := hZ₂_eq_Z₁.symm ▸ hL₁ (oneFlatGen_mem A L₁)
      exact hi₁_u (Submodule.mem_inf.mp hu_mem).2
    have hsup_eq : Z₁ ⊔ Z₂ = Z :=
      Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) (by
        have hlt_fr : finrank F ↥Z₁ < finrank F ↥(Z₁ ⊔ Z₂) :=
          Submodule.finrank_lt_finrank_of_lt hlt12
        have hle_fr : finrank F ↥(Z₁ ⊔ Z₂) ≤ finrank F ↥Z :=
          Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
        omega)
    change Z ≤ M
    rw [← hsup_eq]
    exact sup_le hZ₁_le_M hZ₂_le_M

private lemma finrank_sup_singleton_of_notMem {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W : Submodule F V) {β : V} (hβ : β ∉ W) :
    finrank F ↥(W ⊔ Submodule.span F {β}) = finrank F W + 1 := by
  have hβ_ne : β ≠ 0 := fun h0 ↦ hβ (h0 ▸ W.zero_mem)
  have hdisj : Disjoint W (Submodule.span F {β}) := by
    rw [Submodule.disjoint_def]
    intro x hxW hx1
    rw [Submodule.mem_span_singleton] at hx1
    obtain ⟨c, rfl⟩ := hx1
    by_cases hc : c = 0
    · rw [hc, zero_smul]
    · exact False.elim (hβ (by
        have hmem := W.smul_mem c⁻¹ hxW
        rwa [inv_smul_smul₀ hc] at hmem))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F {β})
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton hβ_ne] at hdim
  exact hdim

/-- **Lemma 3.1**: if `A` is essential and `X_{(α, a)} ⊆ X_{(α', a')}` in
`L(Ã)` (`stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤ stratumFlat ... (Fin.snoc α a)`),
then for every `Y : AffineFlat A`, the rank of `(normalVec A '' arrLocalize A Y) ∪ {α}` is `≤`
that of `(normalVec A '' arrLocalize A Y) ∪ {α'}`. -/
theorem lemma_3_1 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (Y : AffineFlat A) :
    finrank F ↥(Submodule.span F
        ((normalVec A '' (arrLocalize A Y : Set (Fin m))) ∪ {α})) ≤
      finrank F ↥(Submodule.span F
        ((normalVec A '' (arrLocalize A Y : Set (Fin m))) ∪ {α'})) := by
  let S := arrLocalize A Y
  let W := Submodule.span F (normalVec A '' (S : Set (Fin m)))
  have hspan_eq : ∀ β : Fin d → F,
      Submodule.span F ((normalVec A '' (S : Set (Fin m))) ∪ {β}) =
        W ⊔ Submodule.span F {β} := fun β ↦ Submodule.span_union _ _
  rw [hspan_eq α, hspan_eq α']
  by_cases hα' : α' ∈ W
  · have hW' : W ⊔ Submodule.span F {α'} = W :=
      sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hα')
    rw [hW']
    have hα : α ∈ W := by
      have hS_coe : (⨅ i ∈ (S : Set (Fin m)), LinearMap.ker (A i).1) =
          ⨅ i ∈ S, LinearMap.ker (A i).1 := by ext v; simp
      rw [mem_span_normalVec_iff_iInf_ker_le, hS_coe] at hα' ⊢
      rw [iInf_ker_eq_iSup_oneFlats hA S] at hα' ⊢
      refine iSup₂_le fun L hL ↦ ?_
      rw [← span_oneFlatGen_eq A L, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
        dotForm_apply]
      have hLα' : Fin.snoc α' a' ∈ affineHyperplaneSet (inducedAdjointArr A (Sum.inr L)) := by
        rw [inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne]
        have hmem := hα' (le_iSup₂ (f := fun (L' : oneFlats A) (_ : L'.1 ≤ _) ↦ L'.1) L hL
          (oneFlatGen_mem A L))
        rw [LinearMap.mem_ker, dotForm_apply] at hmem
        simpa [mul_comm] using hmem
      have hne0 : (inducedAdjointArr A (Sum.inr L)).1 ≠ 0 := by
        rw [inducedAdjointArr_inr, inducedAdjointOne_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
        intro h0
        exact oneFlatGen_ne_zero A L (funext fun i ↦ by simpa using congr_fun h0 i.castSucc)
      have hLα : Fin.snoc α a ∈ affineHyperplaneSet (inducedAdjointArr A (Sum.inr L)) :=
        stratumFlat_set_subset_of_mem_of_ne_zero hne0 hLα'
          ((AffineFlat.le_iff.mp hle) (mem_stratumFlat_set _ _))
      rw [inducedAdjointArr_inr, mem_affineHyperplaneSet_inducedAdjointOne] at hLα
      simpa [mul_comm] using hLα
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hα)]
  · rw [finrank_sup_singleton_of_notMem W hα']
    by_cases hα : α ∈ W
    · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hα)]
      exact Nat.le_add_right _ 1
    · rw [finrank_sup_singleton_of_notMem W hα]

private lemma normalVec_extendArr_last (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (β : Fin d → F) (b : F) : normalVec (extendArr A β b) (Fin.last m) = β :=
  dotFormLM_injective d (by
    change dotForm (normalVec (extendArr A β b) (Fin.last m)) = dotForm β
    rw [dotForm_normalVec, extendArr_last, hypPair_def])

private lemma normalVec_extendArr_castSucc (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (β : Fin d → F) (b : F) (i : Fin m) :
    normalVec (extendArr A β b) i.castSucc = normalVec A i :=
  dotFormLM_injective d (by
    change dotForm (normalVec (extendArr A β b) i.castSucc) = dotForm (normalVec A i)
    rw [dotForm_normalVec, extendArr_castSucc, dotForm_normalVec])

/-- Subset-rank form of Lemma 3.1. -/
theorem subsetRank_extendArr_localize_le {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) (Y : AffineFlat A) :
    subsetRank (extendArr A α a) (insert (Fin.last m) ((arrLocalize A Y).map (Fin.castSuccEmb))) ≤
      subsetRank (extendArr A α' a')
        (insert (Fin.last m) ((arrLocalize A Y).map (Fin.castSuccEmb))) := by
  have himg : ∀ (β : Fin d → F) (b : F),
      normalVec (extendArr A β b) ''
          ((insert (Fin.last m) ((arrLocalize A Y).map (Fin.castSuccEmb)) : Finset (Fin (m + 1))) :
            Set (Fin (m + 1))) =
        (normalVec A '' (arrLocalize A Y : Set (Fin m))) ∪ {β} := by
    intro β b; ext x
    simp only [Finset.coe_insert, Finset.coe_map, Fin.castSuccEmb_apply, Set.mem_image,
      Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl | ⟨i, hi, rfl⟩, rfl⟩
      · exact Or.inr (normalVec_extendArr_last A β b)
      · exact Or.inl ⟨i, hi, (normalVec_extendArr_castSucc A β b i).symm⟩
    · rintro (⟨i, hi, rfl⟩ | hxb)
      · exact ⟨i.castSucc, Or.inr ⟨i, hi, rfl⟩, normalVec_extendArr_castSucc A β b i⟩
      · rw [hxb]; exact ⟨Fin.last m, Or.inl rfl, normalVec_extendArr_last A β b⟩
  rw [subsetRank_def, subsetRank_def, himg α a, himg α' a']
  exact lemma_3_1 hA hle Y

/-- **Lemma 3.2**: if `X_{(α, a)} ⊆ X_{(α', a')}` in `L(Ã)`, then
`H_{α', a'} ∩ L_0(A) ⊆ H_{α, a} ∩ L_0(A)`. -/
theorem lemma_3_2 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a)) :
    affineHyperplaneSet (hypPair α' a') ∩ (zeroFlats A : Set (Fin d → F)) ⊆
      affineHyperplaneSet (hypPair α a) ∩ (zeroFlats A : Set (Fin d → F)) := by
  rintro v ⟨hvH', hv0⟩
  refine ⟨?_, hv0⟩
  have h0_α' : Fin.snoc α' a' ∈ affineHyperplaneSet (inducedAdjointArr A (Sum.inl ⟨v, hv0⟩)) := by
    rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero]
    rw [mem_affineHyperplaneSet_hypPair] at hvH'; simpa [mul_comm] using hvH'
  have hne0 : (inducedAdjointArr A (Sum.inl ⟨v, hv0⟩)).1 ≠ 0 := by
    rw [inducedAdjointArr_inl, inducedAdjointZero_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
    intro h0; have hlast := congr_fun h0 (Fin.last d); simp at hlast
  have h0_α : Fin.snoc α a ∈ affineHyperplaneSet (inducedAdjointArr A (Sum.inl ⟨v, hv0⟩)) :=
    stratumFlat_set_subset_of_mem_of_ne_zero hne0 h0_α'
      ((AffineFlat.le_iff.mp hle) (mem_stratumFlat_set _ _))
  rw [inducedAdjointArr_inl, mem_affineHyperplaneSet_inducedAdjointZero] at h0_α
  rw [mem_affineHyperplaneSet_hypPair]; simpa [mul_comm] using h0_α

end KeyLemmas

/-! ### 3. Main classification theorem -/

section ClassificationOne

variable {F : Type*} [Field F] {d m : ℕ}

lemma dirSubspace_le_ker_of_subset_hypPair {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {W : AffineFlat A} {α : Fin d → F} {a : F}
    (hsub : W.set ⊆ affineHyperplaneSet (hypPair α a)) :
    dirSubspace W ≤ LinearMap.ker (dotForm α) := by
  intro v hv
  obtain ⟨w₀, hw₀⟩ := W.set_nonempty
  obtain ⟨⟨u, hu⟩, hwu⟩ := (mem_affineFlat_set_iff_add_dirSubspace W).mp hw₀
  have hv1 : basePoint W + (u + v) ∈ W.set :=
    (mem_affineFlat_set_iff_add_dirSubspace W).mpr ⟨⟨u + v, (dirSubspace W).add_mem hu hv⟩, rfl⟩
  have h0 := mem_affineHyperplaneSet_hypPair.mp (hsub hw₀)
  have h1 := mem_affineHyperplaneSet_hypPair.mp (hsub hv1)
  dsimp only at hwu
  rw [← hwu] at h0
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at h0 h1
  rw [LinearMap.mem_ker, dotForm_apply]
  linear_combination h1 - h0

private lemma affineFlat_eq_of_subset_of_dim_eq {V ι : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype ι] {A : ι → (V →ₗ[F] F) × F} {W Y : AffineFlat A}
    (hsub : W.set ⊆ Y.set) (hdim : affineFlatDim W = affineFlatDim Y) : W = Y := by
  apply AffineFlat.ext
  have hdir : vectorSpan F W.set = vectorSpan F Y.set :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono F hsub)
      (by simpa [affineFlatDim_def] using hdim)
  obtain ⟨w₀, hw₀⟩ := W.set_nonempty
  ext x
  refine ⟨fun hx ↦ hsub hx, fun hx ↦ ?_⟩
  have hvw : x - w₀ ∈ dirSubspace W := by
    rw [← vectorSpan_eq_dirSubspace W, hdir]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx (hsub hw₀)
  obtain ⟨⟨u, hu⟩, hwu⟩ := (mem_affineFlat_set_iff_add_dirSubspace W).mp hw₀
  exact (mem_affineFlat_set_iff_add_dirSubspace W).mpr
    ⟨⟨u + (x - w₀), (dirSubspace W).add_mem hu hvw⟩, by rw [← add_assoc, hwu, add_sub_cancel]⟩

private lemma inter_mem_affineFlatFinset_of_nonempty {V ι : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] {A : ι → (V →ₗ[F] F) × F} {X Y : AffineFlat A}
    (hne : (X.set ∩ Y.set).Nonempty) :
    X.set ∩ Y.set ∈ affineFlatFinset A := by
  classical
  obtain ⟨_, SX, hSX_ne, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
  obtain ⟨_, SY, hSY_ne, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
  refine mem_affineFlatFinset_iff.mpr ⟨hne, SX ∪ SY, fun i hi ↦
    (Finset.mem_union.mp hi).elim (hSX_ne i) (hSY_ne i), ?_⟩
  ext x
  simp only [Finset.mem_union, Set.mem_iInter, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hxX, hxY⟩ i hi ↦ ?_⟩
  · rw [AffineFlat.set_def, ← hSX]; exact Set.mem_iInter₂.mpr fun i hi ↦ h i (Or.inl hi)
  · rw [AffineFlat.set_def, ← hSY]; exact Set.mem_iInter₂.mpr fun i hi ↦ h i (Or.inr hi)
  · rcases hi with hiX | hiY
    · rw [AffineFlat.set_def, ← hSX] at hxX; exact Set.mem_iInter₂.mp hxX i hiX
    · rw [AffineFlat.set_def, ← hSY] at hxY; exact Set.mem_iInter₂.mp hxY i hiY

lemma mem_affineFlatFinset_extendArr_of_mem {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} {a : F} {X : Set (Fin d → F)} (hX : X ∈ affineFlatFinset A) :
    X ∈ affineFlatFinset (extendArr A α a) := by
  obtain ⟨hne, S, hS, hSX⟩ := mem_affineFlatFinset_iff.mp hX
  refine mem_affineFlatFinset_iff.mpr ⟨hne, S.map (Fin.castSuccEmb), fun k hk ↦ ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    simpa using hS i hi
  · ext x
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, Set.mem_iInter]
    rw [← hSX, Set.mem_iInter₂]
    exact ⟨fun h i hi ↦ by simpa using h i.castSucc ⟨i, hi, rfl⟩,
      by rintro h _ ⟨i, hi, rfl⟩; simpa using h i hi⟩

private lemma not_dirSubspace_le_ker_of_inter_eq_not_mem {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} {a : F} {Z : AffineFlat (extendArr A α a)}
    (hnot : Z.set ∉ affineFlatFinset A) {Y : AffineFlat A}
    (hZY : Z.set = Y.set ∩ affineHyperplaneSet (hypPair α a)) :
    ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α) := by
  intro hle
  obtain ⟨z₀, hz₀⟩ := Z.set_nonempty
  have hz₀' := hz₀; rw [hZY] at hz₀'
  have hsubH : Y.set ⊆ affineHyperplaneSet (hypPair α a) := by
    intro y hy
    obtain ⟨⟨v, hv⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hy
    obtain ⟨⟨v₀, hv₀⟩, hzv₀⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp hz₀'.1
    have hz₀H := hz₀'.2
    rw [← hzv₀, hypPair_def, mem_affineHyperplaneSet_iff, map_add,
      LinearMap.mem_ker.mp (hle hv₀), add_zero] at hz₀H
    rw [hypPair_def, mem_affineHyperplaneSet_iff, map_add,
      LinearMap.mem_ker.mp (hle hv), add_zero, hz₀H]
  exact hnot ((hZY.trans (Set.inter_eq_left.mpr hsubH)) ▸ Y.2)

lemma exists_parent_flat_of_not_mem {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} {a : F} {Z : AffineFlat (extendArr A α a)}
    (hnot : Z.set ∉ affineFlatFinset A) :
    ∃ Y : AffineFlat A, Z.set = Y.set ∩ affineHyperplaneSet (hypPair α a) ∧
      ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α) ∧
      affineFlatDim Z + 1 = affineFlatDim Y := by
  obtain ⟨hne, S, hS, hSZ⟩ := mem_affineFlatFinset_iff.mp Z.2
  let S₀ : Finset (Fin m) := S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
  have hS₀ : ∀ i ∈ S₀, (A i).1 ≠ 0 := fun i hi ↦ by
    simpa using hS i.castSucc (Finset.mem_preimage.mp hi)
  have hsubY : Z.set ⊆ ⋂ i ∈ S₀, affineHyperplaneSet (A i) := by
    intro x hx
    rw [AffineFlat.set_def, ← hSZ] at hx
    refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
    simpa using Set.mem_iInter₂.mp hx i.castSucc (Finset.mem_preimage.mp hi)
  let Y : AffineFlat A := ⟨OrderDual.toDual (⋂ i ∈ S₀, affineHyperplaneSet (A i)),
    mem_affineFlatFinset_iff.mpr ⟨hne.mono hsubY, S₀, hS₀, rfl⟩⟩
  have hlast : Fin.last m ∈ S := by
    by_contra hlast_not
    have hZ_eq_Y : Z.set = Y.set := by
      ext x
      rw [AffineFlat.set_def, ← hSZ]
      change (x ∈ ⋂ k ∈ S, affineHyperplaneSet (extendArr A α a k)) ↔
        x ∈ ⋂ i ∈ S₀, affineHyperplaneSet (A i)
      simp only [Set.mem_iInter, S₀, Finset.mem_preimage]
      refine ⟨fun h i hi ↦ by simpa using h i.castSucc hi, fun h k hk ↦ ?_⟩
      refine Fin.lastCases (fun h' ↦ (hlast_not h').elim) (fun i hi ↦ ?_) k hk
      simpa using h i hi
    exact hnot (hZ_eq_Y ▸ Y.2)
  have hZ_eq : Z.set = Y.set ∩ affineHyperplaneSet (hypPair α a) := by
    ext x
    rw [AffineFlat.set_def, ← hSZ]
    change (x ∈ ⋂ k ∈ S, affineHyperplaneSet (extendArr A α a k)) ↔
      x ∈ (⋂ i ∈ S₀, affineHyperplaneSet (A i)) ∩ affineHyperplaneSet (hypPair α a)
    simp only [Set.mem_iInter, Set.mem_inter_iff, S₀, Finset.mem_preimage]
    refine ⟨fun h ↦ ⟨fun i hi ↦ by simpa using h i.castSucc hi,
        by simpa using h (Fin.last m) hlast⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
    refine Fin.lastCases (fun _ ↦ by simpa using h2) (fun i hi ↦ by simpa using h1 i hi) k hk
  have hnot_dir := not_dirSubspace_le_ker_of_inter_eq_not_mem hnot hZ_eq
  obtain ⟨_, _, hdim_drop⟩ := inter_hypPair_mem_affineFlatFinset hnot_dir a
  refine ⟨Y, hZ_eq, hnot_dir, ?_⟩
  rw [affineFlatDim_def, hZ_eq]; exact hdim_drop

lemma unique_parent_flat_of_not_mem {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} {a : F} {Z : AffineFlat (extendArr A α a)}
    (hnot : Z.set ∉ affineFlatFinset A) {Y₁ Y₂ : AffineFlat A}
    (h1 : Z.set = Y₁.set ∩ affineHyperplaneSet (hypPair α a))
    (h2 : Z.set = Y₂.set ∩ affineHyperplaneSet (hypPair α a)) : Y₁ = Y₂ := by
  have hne12 : (Y₁.set ∩ Y₂.set).Nonempty :=
    Z.set_nonempty.mono fun x hx ↦ ⟨(h1 ▸ hx).1, (h2 ▸ hx).1⟩
  let W : AffineFlat A :=
    ⟨OrderDual.toDual (Y₁.set ∩ Y₂.set), inter_mem_affineFlatFinset_of_nonempty hne12⟩
  have hZW : Z.set = W.set ∩ affineHyperplaneSet (hypPair α a) := by
    ext x; change x ∈ Z.set ↔ (x ∈ Y₁.set ∧ x ∈ Y₂.set) ∧ x ∈ affineHyperplaneSet (hypPair α a)
    exact ⟨fun hx ↦ ⟨⟨(h1 ▸ hx).1, (h2 ▸ hx).1⟩, (h1 ▸ hx).2⟩,
      fun ⟨⟨hx1, _⟩, hxH⟩ ↦ h1.symm ▸ ⟨hx1, hxH⟩⟩
  have hnot_dirW := not_dirSubspace_le_ker_of_inter_eq_not_mem hnot hZW
  have hW_le_1 : dirSubspace W ≤ dirSubspace Y₁ := by
    rw [← vectorSpan_eq_dirSubspace W, ← vectorSpan_eq_dirSubspace Y₁]
    exact vectorSpan_mono F (Set.inter_subset_left : W.set ⊆ Y₁.set)
  have hW_le_2 : dirSubspace W ≤ dirSubspace Y₂ := by
    rw [← vectorSpan_eq_dirSubspace W, ← vectorSpan_eq_dirSubspace Y₂]
    exact vectorSpan_mono F (Set.inter_subset_right : W.set ⊆ Y₂.set)
  have hnot_dir1 : ¬ dirSubspace Y₁ ≤ LinearMap.ker (dotForm α) := fun hle ↦
    hnot_dirW (hW_le_1.trans hle)
  have hnot_dir2 : ¬ dirSubspace Y₂ ≤ LinearMap.ker (dotForm α) := fun hle ↦
    hnot_dirW (hW_le_2.trans hle)
  obtain ⟨_, _, hdimW⟩ := inter_hypPair_mem_affineFlatFinset hnot_dirW a
  obtain ⟨_, _, hdim1⟩ := inter_hypPair_mem_affineFlatFinset hnot_dir1 a
  obtain ⟨_, _, hdim2⟩ := inter_hypPair_mem_affineFlatFinset hnot_dir2 a
  rw [← hZW, ← affineFlatDim_def] at hdimW
  rw [← h1, ← affineFlatDim_def] at hdim1
  rw [← h2, ← affineFlatDim_def] at hdim2
  exact (affineFlat_eq_of_subset_of_dim_eq Set.inter_subset_left (by omega)).symm.trans
    (affineFlat_eq_of_subset_of_dim_eq (W := W) (Y := Y₂) Set.inter_subset_right (by omega))

lemma parent_flat_subset_of_subset {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {α : Fin d → F} {a : F} {Z : AffineFlat (extendArr A α a)}
    (hnot : Z.set ∉ affineFlatFinset A) {Y X : AffineFlat A}
    (hZY : Z.set = Y.set ∩ affineHyperplaneSet (hypPair α a))
    (hZX : Z.set ⊆ X.set) : Y.set ⊆ X.set := by
  have hne : (Y.set ∩ X.set).Nonempty := Z.set_nonempty.mono fun x hx ↦ ⟨(hZY ▸ hx).1, hZX hx⟩
  let W : AffineFlat A :=
    ⟨OrderDual.toDual (Y.set ∩ X.set), inter_mem_affineFlatFinset_of_nonempty hne⟩
  have hZW : Z.set = W.set ∩ affineHyperplaneSet (hypPair α a) := by
    ext x
    change x ∈ Z.set ↔ (x ∈ Y.set ∧ x ∈ X.set) ∧ x ∈ affineHyperplaneSet (hypPair α a)
    exact ⟨fun hx ↦ ⟨⟨(hZY ▸ hx).1, hZX hx⟩, (hZY ▸ hx).2⟩,
      fun ⟨⟨hxY, _⟩, hxH⟩ ↦ hZY.symm ▸ ⟨hxY, hxH⟩⟩
  have hW_eq : W.set = Y.set := congrArg AffineFlat.set (unique_parent_flat_of_not_mem hnot hZW hZY)
  exact hW_eq ▸ Set.inter_subset_right

private lemma dirSubspace_le_ker_transfer {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    (W : AffineFlat A) (hdir : dirSubspace W ≤ LinearMap.ker (dotForm α)) :
    dirSubspace W ≤ LinearMap.ker (dotForm α') := by
  have hdir_eq : dirSubspace W = ⨅ i ∈ arrLocalize A W, LinearMap.ker (A i).1 := by
    rw [← vectorSpan_eq_dirSubspace W]
    exact vectorSpan_affineFlat_eq_iInf_ker W.set_nonempty (iInter_arrLocalize_eq W)
  have hmem_span : α ∈ Submodule.span F (normalVec A '' (arrLocalize A W : Set (Fin m))) := by
    rw [mem_span_normalVec_iff_iInf_ker_le]
    simp only [Finset.mem_coe]
    rw [← hdir_eq]; exact hdir
  have hrank := lemma_3_1 hA hle W
  have hsup : Submodule.span F ((normalVec A '' (arrLocalize A W : Set (Fin m))) ∪ {α}) =
      Submodule.span F (normalVec A '' (arrLocalize A W : Set (Fin m))) := by
    rw [Submodule.span_union, sup_eq_left, Submodule.span_singleton_le_iff_mem]; exact hmem_span
  rw [hsup] at hrank
  have hmem_span' : α' ∈ Submodule.span F (normalVec A '' (arrLocalize A W : Set (Fin m))) := by
    by_contra hnot'
    have hdim := finrank_sup_singleton_of_notMem
      (Submodule.span F (normalVec A '' (arrLocalize A W : Set (Fin m)))) hnot'
    rw [← Submodule.span_union] at hdim
    omega
  rw [mem_span_normalVec_iff_iInf_ker_le] at hmem_span'
  simp only [Finset.mem_coe] at hmem_span'
  rw [← hdir_eq] at hmem_span'
  exact hmem_span'

private lemma subset_hypPair_transfer {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    {W : AffineFlat A} (hsub : W.set ⊆ affineHyperplaneSet (hypPair α a)) :
    W.set ⊆ affineHyperplaneSet (hypPair α' a') := by
  obtain ⟨v₀, hv₀_zero, hv₀_W⟩ := exists_zeroFlat_mem_of_isEssentialArr hA W
  have hv₀_H' : v₀ ∈ affineHyperplaneSet (hypPair α' a') :=
    (lemma_3_2 hle ⟨hsub hv₀_W, hv₀_zero⟩).1
  have hdir_α' := dirSubspace_le_ker_transfer hA hle W (dirSubspace_le_ker_of_subset_hypPair hsub)
  intro y hy
  obtain ⟨⟨v, hv⟩, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace W).mp hy
  obtain ⟨⟨u, hu⟩, hvu⟩ := (mem_affineFlat_set_iff_add_dirSubspace W).mp hv₀_W
  rw [← hvu, hypPair_def, mem_affineHyperplaneSet_iff, map_add,
    LinearMap.mem_ker.mp (hdir_α' hu), add_zero] at hv₀_H'
  rw [hypPair_def, mem_affineHyperplaneSet_iff, map_add,
    LinearMap.mem_ker.mp (hdir_α' hv), add_zero, hv₀_H']

private lemma image_parent_flat_properties {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle₁ : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (_hle₂ : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    {Z : AffineFlat (extendArr A α a)} (hnot : Z.set ∉ affineFlatFinset A)
    {Y : AffineFlat A} (hZY : Z.set = Y.set ∩ affineHyperplaneSet (hypPair α a))
    (hnot_dir : ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α)) :
    Y.set ∩ affineHyperplaneSet (hypPair α' a') ∈ affineFlatFinset (extendArr A α' a') ∧
      Y.set ∩ affineHyperplaneSet (hypPair α' a') ∉ affineFlatFinset A := by
  have hnot_dir' : ¬ dirSubspace Y ≤ LinearMap.ker (dotForm α') := fun hle' ↦
    hnot_dir (dirSubspace_le_ker_transfer hA hle₁ Y hle')
  obtain ⟨_, hmem_ext', hdim'⟩ := inter_hypPair_mem_affineFlatFinset hnot_dir' a'
  obtain ⟨_, _, hdim⟩ := inter_hypPair_mem_affineFlatFinset hnot_dir a
  refine ⟨hmem_ext', fun hW_mem ↦ ?_⟩
  let W : AffineFlat A :=
    ⟨OrderDual.toDual (Y.set ∩ affineHyperplaneSet (hypPair α' a')), hW_mem⟩
  have hWZ : W.set ⊆ Z.set := by
    rw [hZY]
    exact Set.subset_inter Set.inter_subset_left
      (subset_hypPair_transfer hA hle₁ (W := W) Set.inter_subset_right)
  have hdim_eq : finrank F (vectorSpan F W.set) = finrank F (vectorSpan F Z.set) := by
    change finrank F (vectorSpan F (Y.set ∩ affineHyperplaneSet (hypPair α' a'))) =
      finrank F (vectorSpan F Z.set)
    rw [hZY]; omega
  have hdir_eq : vectorSpan F W.set = vectorSpan F Z.set :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono F hWZ) hdim_eq
  obtain ⟨w₀, hw₀⟩ := W.set_nonempty
  have hWZ_eq : W.set = Z.set := by
    ext x; refine ⟨fun hx ↦ hWZ hx, fun hx ↦ ?_⟩
    have hvw : x - w₀ ∈ dirSubspace W := by
      rw [← vectorSpan_eq_dirSubspace W, hdir_eq]
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hx (hWZ hw₀)
    obtain ⟨⟨u, hu⟩, hwu⟩ := (mem_affineFlat_set_iff_add_dirSubspace W).mp hw₀
    exact (mem_affineFlat_set_iff_add_dirSubspace W).mpr
      ⟨⟨u + (x - w₀), (dirSubspace W).add_mem hu hvw⟩, by rw [← add_assoc, hwu, add_sub_cancel]⟩
  exact hnot (hWZ_eq ▸ W.2)

private noncomputable def classificationMapAux {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle₁ : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (hle₂ : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    (Z : AffineFlat (extendArr A α a)) : AffineFlat (extendArr A α' a') := by
  classical
  exact if hZ : Z.set ∈ affineFlatFinset A then
    ⟨OrderDual.toDual Z.set, mem_affineFlatFinset_extendArr_of_mem hZ⟩
  else
    let h := exists_parent_flat_of_not_mem hZ
    ⟨OrderDual.toDual (h.choose.set ∩ affineHyperplaneSet (hypPair α' a')),
      (image_parent_flat_properties hA hle₁ hle₂ hZ h.choose_spec.1 h.choose_spec.2.1).1⟩

private lemma classificationMapAux_of_mem {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle₁ : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (hle₂ : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    {Z : AffineFlat (extendArr A α a)} (hZ : Z.set ∈ affineFlatFinset A) :
    (classificationMapAux hA hle₁ hle₂ Z).set = Z.set := by
  simp only [classificationMapAux, hZ, ↓reduceDIte]
  erw [AffineFlat.set_def]

private lemma classificationMapAux_of_inter {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle₁ : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (hle₂ : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    {Z : AffineFlat (extendArr A α a)} (hnot : Z.set ∉ affineFlatFinset A)
    {Y : AffineFlat A} (hZY : Z.set = Y.set ∩ affineHyperplaneSet (hypPair α a)) :
    (classificationMapAux hA hle₁ hle₂ Z).set =
      Y.set ∩ affineHyperplaneSet (hypPair α' a') := by
  simp only [classificationMapAux, hnot, ↓reduceDIte]
  erw [AffineFlat.set_def]
  dsimp only [OrderDual.ofDual_toDual]
  rw [unique_parent_flat_of_not_mem hnot (exists_parent_flat_of_not_mem hnot).choose_spec.1 hZY]

private lemma classificationMapAux_left_inv {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle₁ : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (hle₂ : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    (Z : AffineFlat (extendArr A α a)) :
    classificationMapAux hA hle₂ hle₁ (classificationMapAux hA hle₁ hle₂ Z) = Z := by
  apply AffineFlat.ext
  by_cases hZ : Z.set ∈ affineFlatFinset A
  · have h1 := classificationMapAux_of_mem hA hle₁ hle₂ hZ
    rw [classificationMapAux_of_mem hA hle₂ hle₁ (h1 ▸ hZ), h1]
  · obtain ⟨Y, hZY, hnot_dir, _⟩ := exists_parent_flat_of_not_mem hZ
    have h1 := classificationMapAux_of_inter hA hle₁ hle₂ hZ hZY
    have h1_not : (classificationMapAux hA hle₁ hle₂ Z).set ∉ affineFlatFinset A :=
      h1 ▸ (image_parent_flat_properties hA hle₁ hle₂ hZ hZY hnot_dir).2
    rw [classificationMapAux_of_inter hA hle₂ hle₁ h1_not h1, hZY]

private lemma classificationMapAux_mono {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {α α' : Fin d → F} {a a' : F}
    (hle₁ : stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α a))
    (hle₂ : stratumFlat (inducedAdjointArr A) (Fin.snoc α a) ≤
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a'))
    {Z₁ Z₂ : AffineFlat (extendArr A α a)} (h12 : Z₁ ≤ Z₂) :
    classificationMapAux hA hle₁ hle₂ Z₁ ≤ classificationMapAux hA hle₁ hle₂ Z₂ := by
  rw [AffineFlat.le_iff] at h12 ⊢
  by_cases h1 : Z₁.set ∈ affineFlatFinset A <;> by_cases h2 : Z₂.set ∈ affineFlatFinset A
  · rw [classificationMapAux_of_mem hA hle₁ hle₂ h1, classificationMapAux_of_mem hA hle₁ hle₂ h2]
    exact h12
  · obtain ⟨Y₂, hZY₂, _, _⟩ := exists_parent_flat_of_not_mem h2
    rw [classificationMapAux_of_mem hA hle₁ hle₂ h1,
      classificationMapAux_of_inter hA hle₁ hle₂ h2 hZY₂]
    exact Set.inter_subset_left.trans
      (parent_flat_subset_of_subset h2 (X := ⟨OrderDual.toDual Z₁.set, h1⟩) hZY₂ h12)
  · obtain ⟨Y₁, hZY₁, _, _⟩ := exists_parent_flat_of_not_mem h1
    rw [classificationMapAux_of_inter hA hle₁ hle₂ h1 hZY₁,
      classificationMapAux_of_mem hA hle₁ hle₂ h2]
    exact Set.subset_inter (fun x hx ↦ (hZY₁ ▸ h12 hx).1)
      (subset_hypPair_transfer hA hle₂ (W := ⟨OrderDual.toDual Z₂.set, h2⟩)
        fun x hx ↦ (hZY₁ ▸ h12 hx).2)
  · obtain ⟨Y₁, hZY₁, _, _⟩ := exists_parent_flat_of_not_mem h1
    obtain ⟨Y₂, hZY₂, _, _⟩ := exists_parent_flat_of_not_mem h2
    rw [classificationMapAux_of_inter hA hle₁ hle₂ h1 hZY₁,
      classificationMapAux_of_inter hA hle₁ hle₂ h2 hZY₂]
    exact Set.inter_subset_inter_left _
      (parent_flat_subset_of_subset h2 hZY₂ (h12.trans (hZY₁ ▸ Set.inter_subset_left)))

private lemma stratumFlat_snoc_eq_of_mem_arrStratum {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {X : AffineFlat (inducedAdjointArr A)} {α α' : Fin d → F} {a a' : F}
    (hα : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X)
    (hα' : Fin.snoc α' a' ∈ arrStratum (inducedAdjointArr A) X) :
    stratumFlat (inducedAdjointArr A) (Fin.snoc α a) =
      stratumFlat (inducedAdjointArr A) (Fin.snoc α' a') :=
  ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mp hα).trans
    ((mem_arrStratum_iff_stratumFlat_eq _ _ _).mp hα').symm

/-- **Theorem 2.1**: if `A` is essential and `(α, a)` and `(α', a')`
belong to the same stratum `arrStratum (inducedAdjointArr A) X` of the induced adjoint
arrangement, then `L(A + H_{α, a}) ≃o L(A + H_{α', a'})`. -/
noncomputable def classification_1 {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {X : AffineFlat (inducedAdjointArr A)}
    {α α' : Fin d → F} {a a' : F}
    (hα : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X)
    (hα' : Fin.snoc α' a' ∈ arrStratum (inducedAdjointArr A) X) :
    AffineFlat (extendArr A α a) ≃o AffineFlat (extendArr A α' a') :=
  have hst := stratumFlat_snoc_eq_of_mem_arrStratum hα hα'
  { toFun := classificationMapAux hA hst.ge hst.le
    invFun := classificationMapAux hA hst.le hst.ge
    left_inv := classificationMapAux_left_inv hA hst.ge hst.le
    right_inv := classificationMapAux_left_inv hA hst.le hst.ge
    map_rel_iff' := fun {Z₁ Z₂} ↦ by
      change classificationMapAux hA hst.ge hst.le Z₁ ≤
        classificationMapAux hA hst.ge hst.le Z₂ ↔ Z₁ ≤ Z₂
      exact ⟨fun h ↦ by
        have h' := classificationMapAux_mono hA hst.le hst.ge h
        rwa [classificationMapAux_left_inv hA hst.ge hst.le Z₁,
          classificationMapAux_left_inv hA hst.ge hst.le Z₂] at h',
       classificationMapAux_mono hA hst.ge hst.le⟩ }

/-- `classification_1` acts as the identity on flats belonging to `L(A)`. -/
theorem classification_1_of_mem {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {X : AffineFlat (inducedAdjointArr A)}
    {α α' : Fin d → F} {a a' : F}
    (hα : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X)
    (hα' : Fin.snoc α' a' ∈ arrStratum (inducedAdjointArr A) X)
    {Z : AffineFlat (extendArr A α a)} (hZ : Z.set ∈ affineFlatFinset A) :
    (classification_1 hA hα hα' Z).set = Z.set :=
  have hst := stratumFlat_snoc_eq_of_mem_arrStratum hα hα'
  classificationMapAux_of_mem hA hst.ge hst.le hZ

/-- `classification_1` maps `Y ∩ H_{α, a} ∉ L(A)` to `Y ∩ H_{α', a'}`. -/
theorem classification_1_of_inter {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA : IsEssentialArr A) {X : AffineFlat (inducedAdjointArr A)}
    {α α' : Fin d → F} {a a' : F}
    (hα : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X)
    (hα' : Fin.snoc α' a' ∈ arrStratum (inducedAdjointArr A) X)
    {Z : AffineFlat (extendArr A α a)} (hnot : Z.set ∉ affineFlatFinset A)
    {Y : AffineFlat A} (hZY : Z.set = Y.set ∩ affineHyperplaneSet (hypPair α a)) :
    (classification_1 hA hα hα' Z).set = Y.set ∩ affineHyperplaneSet (hypPair α' a') :=
  have hst := stratumFlat_snoc_eq_of_mem_arrStratum hα hα'
  classificationMapAux_of_inter hA hst.ge hst.le hnot hZY

end ClassificationOne

end Papers.arxiv_2308_09885
