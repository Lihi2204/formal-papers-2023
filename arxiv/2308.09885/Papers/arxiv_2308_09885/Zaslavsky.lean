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

public import Papers.arxiv_2308_09885.NBCAndZaslavsky
public import PaperLib.Geometry.HyperplaneArrangement.Face

/-!
# Zaslavsky's Region and Face Count Formulas

Formalization of Zaslavsky's region count formula `r(A) = (-1)^d χ(A, -1)` and `i`-face count
formulas `f_i(A) = ∑_{X ∈ L(A), dim X = i} (-1)^i χ(A / X, -1) = ∑_{j = 0}^i c_{ij}(A)`
(Section 2.1) from `Extension-Affine.tex` (`arXiv:2308.09885`).

## Main declarations

- `regionCount_eq_eval_neg_one`: `r(A) = (-1)^d χ(A, -1)`.
- `faceCount_eq_sum_eval_neg_one`: `f_i(A) = ∑_{X ∈ L(A), dim X = i} (-1)^i χ(A / X, -1)` when
  `V ∉ A`.
- `faceCount_eq_sum_whitneyCoeff`: `f_i(A) = ∑_{j = 0}^i c_{ij}(A)`.

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`, Section 2.1
lines 276–299). Errata: none in this section.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### Zaslavsky's region and face count formulas -/

section ZaslavskyFormulas

variable {V ι ι' : Type*} [AddCommGroup V] [Module ℝ V]

private lemma card_faceOfDim_equiv [Finite ι] [Finite ι']
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (e : ι' ≃ ι) (k : ℕ) :
    Fintype.card (FaceOfDim (A ∘ e) k) = Fintype.card (FaceOfDim A k) := by
  classical
  have hface_iff : ∀ S : Set V, IsFace (A ∘ e) S ↔ IsFace A S := fun S ↦ by
    rw [isFace_iff_exists_point, isFace_iff_exists_point]
    refine exists_congr fun x ↦ ?_
    rw [show faceOfPoint (A ∘ e) x = faceOfPoint A x from by
      ext y; simp only [mem_faceOfPoint_iff, funext_iff, signVector_apply, Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i' ↦ h (e i')⟩]
  exact Fintype.card_congr
    { toFun := fun F ↦ ⟨⟨F.1.1, (hface_iff F.1.1).mp F.1.2⟩, F.2⟩
      invFun := fun F ↦ ⟨⟨F.1.1, (hface_iff F.1.1).mpr F.1.2⟩, F.2⟩
      left_inv := fun _ ↦ FaceOfDim.ext (Face.ext rfl)
      right_inv := fun _ ↦ FaceOfDim.ext (Face.ext rfl) }

private lemma sign_add_eq_of_abs_lt {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hab; rw [sign_neg h, sign_neg (by linarith [(abs_lt.mp hab).2])]
  · rw [abs_of_pos h] at hab; rw [sign_pos h, sign_pos (by linarith [(abs_lt.mp hab).1])]

private lemma mem_arrComplement_iff_faceDim_eq_finrank [Finite ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : ¬ hasAmbientHyperplane A) (x : V) :
    x ∈ arrComplement A ↔ faceDim (faceAt A x).1 = finrank ℝ V := by
  classical
  let _ := Fintype.ofFinite ι
  rw [mem_arrComplement_iff]
  constructor
  · intro hx
    have hx_ne : ∀ i : ι, eval (A i) x ≠ 0 := fun i h0 ↦
      hx i (mem_affineHyperplaneSet_iff.mpr (by rw [eval_def, sub_eq_zero] at h0; exact h0))
    have htop : vectorSpan ℝ (faceAt A x).1 = ⊤ := by
      rw [eq_top_iff]; intro v _
      let S : Finset ℝ := Finset.univ.image fun i : ι ↦
        |eval (A i) x| / (2 * (|(A i).1 v| + 1))
      let t : ℝ := if h : S.Nonempty then S.min' h else 1
      have ht_pos : 0 < t := by
        dsimp only [t]; split_ifs with h
        · obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S h)
          have hi : eval (A i) x ≠ 0 := hx_ne i
          rw [← hi_eq]; positivity
        · exact zero_lt_one
      have hxt : x + t • v ∈ (faceAt A x).1 := by
        rw [coe_faceAt, mem_faceOfPoint_iff]; funext i
        rw [signVector_apply, signVector_apply, eval_add_smul]
        apply sign_add_eq_of_abs_lt (hx_ne i)
        have hmemS : |eval (A i) x| / (2 * (|(A i).1 v| + 1)) ∈ S :=
          Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hle : t ≤ |eval (A i) x| / (2 * (|(A i).1 v| + 1)) := by
          dsimp only [t]; split_ifs with h
          · exact Finset.min'_le S _ hmemS
          · exact absurd ⟨_, hmemS⟩ h
        have hbd : t * (2 * (|(A i).1 v| + 1)) ≤ |eval (A i) x| :=
          (le_div_iff₀ (by positivity : 0 < 2 * (|(A i).1 v| + 1))).mp hle
        rw [abs_mul, abs_of_pos ht_pos]; nlinarith [abs_nonneg ((A i).1 v)]
      have htv : t • v ∈ vectorSpan ℝ (faceAt A x).1 := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxt (self_mem_faceOfPoint A x)
      have hsm := (vectorSpan ℝ (faceAt A x).1).smul_mem t⁻¹ htv
      rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsm
    rw [faceDim_def, htop, finrank_top]
  · intro hdim i hmem
    have htop : vectorSpan ℝ (faceAt A x).1 = ⊤ := Submodule.eq_top_of_finrank_eq hdim
    have h0 : eval (A i) x = 0 := by
      rw [eval_def, sub_eq_zero]; exact mem_affineHyperplaneSet_iff.mp hmem
    have hlin0 : (A i).1 = 0 := LinearMap.ext fun v ↦ by
      obtain ⟨ε, hε, hrel⟩ := exists_pos_add_smul_mem_face (faceAt A x)
        (self_mem_faceOfPoint A x) (htop.symm ▸ Submodule.mem_top : v ∈ vectorSpan ℝ (faceAt A x).1)
      have hxt := hrel (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
      have hsign := congrFun ((mem_faceOfPoint_iff _ _ _).mp (coe_faceAt A x ▸ hxt)) i
      simp only [signVector_apply, eval_add_smul, h0, zero_add, sign_zero] at hsign
      by_contra hne
      have hne' : ε / 2 * (A i).1 v ≠ 0 := mul_ne_zero (by positivity) hne
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · simp [sign_neg hlt] at hsign
      · simp [sign_pos hgt] at hsign
    have hc0 : (A i).2 = 0 := by
      rw [eval_def, hlin0, LinearMap.zero_apply, zero_sub, neg_eq_zero] at h0; exact h0
    exact hA ((hasAmbientHyperplane_def A).mpr ⟨i, Prod.ext hlin0 hc0⟩)

private lemma sign_eq_zero_iff' {a : ℝ} : SignType.sign a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sign_zero⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [sign_neg hlt] at h
  · simp [sign_pos hgt] at h

private lemma faceDim_stratumFlat_eq [Fintype ι]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) :
    faceDim (faceAt A x).1 = affineFlatDim (stratumFlat A x) := by
  classical
  let X := stratumFlat A x
  have hx_str := mem_arrStratum_self A x
  have hsub : (faceAt A x).1 ⊆ X.set := fun y hy ↦ by
    have hsign := (mem_faceOfPoint_iff _ _ _).mp (coe_faceAt A x ▸ hy)
    obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
    rw [AffineFlat.set_def, ← hSX]
    refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
    have hxi : x ∈ affineHyperplaneSet (A i) := by
      have hxX : x ∈ X.set := mem_stratumFlat_set A x
      rw [AffineFlat.set_def, ← hSX] at hxX; exact Set.mem_iInter₂.mp hxX i hi
    have hsi := congrFun hsign i
    simp only [signVector_apply, eval_def, mem_affineHyperplaneSet_iff.mp hxi, sub_self,
      sign_zero, sign_eq_zero_iff', sub_eq_zero] at hsi
    exact mem_affineHyperplaneSet_iff.mpr hsi
  have hle : vectorSpan ℝ X.set ≤ vectorSpan ℝ (faceAt A x).1 := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    let v := y₁ - y₂
    let J := Finset.univ.filter fun i : ι ↦ ¬ X.set ⊆ affineHyperplaneSet (A i)
    let S : Finset ℝ := J.image fun i ↦ |eval (A i) x| / (2 * (|(A i).1 v| + 1))
    let t : ℝ := if h : S.Nonempty then S.min' h else 1
    have ht_pos : 0 < t := by
      dsimp only [t]; split_ifs with h
      · obtain ⟨i, hiJ, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S h)
        have hne : eval (A i) x ≠ 0 := fun h0 ↦
          (mem_arrStratum_iff.mp hx_str).2 i (Finset.mem_filter.mp hiJ).2
            (mem_affineHyperplaneSet_iff.mpr (by rw [eval_def, sub_eq_zero] at h0; exact h0))
        rw [← hi_eq]; positivity
      · exact zero_lt_one
    have hxt : x + t • v ∈ (faceAt A x).1 := by
      rw [coe_faceAt, mem_faceOfPoint_iff]; funext i
      rw [signVector_apply, signVector_apply, eval_add_smul]
      by_cases hiX : X.set ⊆ affineHyperplaneSet (A i)
      · have h1 := mem_affineHyperplaneSet_iff.mp (hiX hy₁)
        have h2 := mem_affineHyperplaneSet_iff.mp (hiX hy₂)
        have hv0 : (A i).1 v = 0 := by simp [v, map_sub, h1, h2]
        rw [hv0, mul_zero, add_zero]
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiX⟩
        have hne : eval (A i) x ≠ 0 := fun h0 ↦
          (mem_arrStratum_iff.mp hx_str).2 i hiX
            (mem_affineHyperplaneSet_iff.mpr (by rw [eval_def, sub_eq_zero] at h0; exact h0))
        apply sign_add_eq_of_abs_lt hne
        have hmemS : |eval (A i) x| / (2 * (|(A i).1 v| + 1)) ∈ S := Finset.mem_image_of_mem _ hiJ
        have hle' : t ≤ |eval (A i) x| / (2 * (|(A i).1 v| + 1)) := by
          dsimp only [t]; split_ifs with h
          · exact Finset.min'_le S _ hmemS
          · exact absurd ⟨_, hmemS⟩ h
        have hbd : t * (2 * (|(A i).1 v| + 1)) ≤ |eval (A i) x| :=
          (le_div_iff₀ (by positivity : 0 < 2 * (|(A i).1 v| + 1))).mp hle'
        rw [abs_mul, abs_of_pos ht_pos]; nlinarith [abs_nonneg ((A i).1 v)]
    have htv : t • v ∈ vectorSpan ℝ (faceAt A x).1 := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxt (self_mem_faceOfPoint A x)
    have hsm := (vectorSpan ℝ (faceAt A x).1).smul_mem t⁻¹ htv
    simpa [vsub_eq_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] using hsm
  rw [faceDim_def, affineFlatDim_def, le_antisymm (vectorSpan_mono ℝ hsub) hle]

private lemma sign_const_on_convex_of_ne_zero {h : (V →ₗ[ℝ] ℝ) × ℝ} {S : Set V}
    (hconv : Convex ℝ S) (hne : ∀ z ∈ S, eval h z ≠ 0) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    SignType.sign (eval h y) = SignType.sign (eval h x) := by
  have hcontra : ∀ u v, u ∈ S → v ∈ S → eval h u < 0 → 0 < eval h v → False :=
    fun u v hu hv hult hvgt ↦ by
      let d := eval h v - eval h u; have hd : 0 < d := by linarith
      have hab : eval h v / d + -eval h u / d = 1 := by
        dsimp only [d]; rw [← add_div, sub_eq_add_neg]; exact div_self hd.ne'
      refine hne ((eval h v / d) • u + (-eval h u / d) • v) (hconv hu hv
        (div_nonneg hvgt.le hd.le) (div_nonneg (by linarith) hd.le) hab) ?_
      rw [eval_convex_combo h hab, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      dsimp only [d]; rw [mul_comm (eval h v), neg_mul, sub_eq_add_neg, add_neg_cancel, zero_div]
  rcases lt_or_gt_of_ne (hne y hy) with hylt | hygt <;>
    rcases lt_or_gt_of_ne (hne x hx) with hxlt | hxgt
  · rw [sign_neg hylt, sign_neg hxlt]
  · exact (hcontra y x hy hx hylt hxgt).elim
  · exact (hcontra x y hx hy hxlt hygt).elim
  · rw [sign_pos hygt, sign_pos hxgt]

private lemma eval_eq_zero_iff {h : (V →ₗ[ℝ] ℝ) × ℝ} {x : V} :
    eval h x = 0 ↔ x ∈ affineHyperplaneSet h := by
  rw [eval_def, sub_eq_zero, mem_affineHyperplaneSet_iff]

private noncomputable def stratumEquivComplementRestrict {F W ι : Type*} [Field F]
    [AddCommGroup W] [Module F W] [Fintype ι] (A : ι → (W →ₗ[F] F) × F) (X : AffineFlat A) :
    arrStratum A X ≃ arrComplement (arrRestrict A X) where
  toFun x := ⟨⟨x.1 - basePoint X, by
      obtain ⟨v, hv⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp (mem_arrStratum_iff.mp x.2).1
      have hsub : x.1 - basePoint X = v.1 := sub_eq_of_eq_add' hv.symm
      rw [hsub]; exact v.2⟩,
    by
      rw [mem_arrComplement_iff]; intro k hk
      rw [mem_affineHyperplaneSet_arrRestrict, add_sub_cancel] at hk
      exact (mem_arrStratum_iff.mp x.2).2 k.1 k.2 hk⟩
  invFun v := ⟨basePoint X + v.1.1, mem_arrStratum_iff.mpr
    ⟨(mem_affineFlat_set_iff_add_dirSubspace X).mpr ⟨v.1, rfl⟩, fun i hi hmem ↦
      mem_arrComplement_iff.mp v.2 ⟨i, hi⟩ (mem_affineHyperplaneSet_arrRestrict.mpr hmem)⟩⟩
  left_inv x := Subtype.ext (add_sub_cancel _ _)
  right_inv v := Subtype.ext (Subtype.ext (add_sub_cancel_left _ _))

private lemma card_faceOfDim_top_eq_eval_neg_one_aux :
    ∀ (m : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (A : Fin m → (V →ₗ[ℝ] ℝ) × ℝ),
      ¬ hasAmbientHyperplane A →
        ((Fintype.card (FaceOfDim A (finrank ℝ V)) : ℕ) : ℤ) =
          (-1 : ℤ) ^ (finrank ℝ V) * (charPolyAffine A).eval (-1)
  | 0, V, _, _, _, A, _ => by
    rw [charPolyAffine_empty, Polynomial.eval_X_pow]
    have hcard : Fintype.card (FaceOfDim A (finrank ℝ V)) = 1 := by
      rw [Fintype.card_eq_one_iff]
      have htop : vectorSpan ℝ (faceAt A (0 : V)).1 = ⊤ :=
        Submodule.eq_top_iff'.mpr fun v ↦ by
          have hv : v ∈ (faceAt A (0 : V)).1 := by
            rw [coe_faceAt, mem_faceOfPoint_iff]; funext i; exact Fin.elim0 i
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hv (self_mem_faceOfPoint A 0)
      refine ⟨⟨faceAt A 0, by rw [faceDim_def, htop, finrank_top]⟩, fun F ↦ ?_⟩
      apply FaceOfDim.ext; dsimp only
      rw [← faceAt_eq_of_mem F.1.2.1.choose_spec, faceAt_eq_iff]; funext i; exact Fin.elim0 i
    rw [hcard, Nat.cast_one, ← pow_add, ← two_mul, pow_mul]; norm_num
  | m + 1, V, _, _, _, A, hA => by
    classical
    have hA' : ¬ hasAmbientHyperplane (A ∘ Fin.castSucc) := fun h ↦
      hA (by
        obtain ⟨i, hi⟩ := (hasAmbientHyperplane_def _).mp h
        exact (hasAmbientHyperplane_def A).mpr ⟨i.castSucc, hi⟩)
    by_cases hdeg : (A (Fin.last m)).1 = 0 ∨
        ∃ i : Fin m, affineHyperplaneSet (A i.castSucc) = affineHyperplaneSet (A (Fin.last m))
    · rw [charPolyAffine_eq_castSucc_of_degenerate A hdeg]
      have hcomp_iff : ∀ x : V, x ∈ arrComplement A ↔ x ∈ arrComplement (A ∘ Fin.castSucc) := by
        intro x; simp only [mem_arrComplement_iff, Function.comp_apply]
        refine ⟨fun h i ↦ h i.castSucc, fun h j ↦ ?_⟩
        cases j using Fin.lastCases with
        | cast i => exact h i
        | last =>
          rcases hdeg with h0 | ⟨i, heq⟩
          · intro hmem
            have hc0 : (A (Fin.last m)).2 ≠ 0 := fun hc0 ↦
              hA ((hasAmbientHyperplane_def A).mpr ⟨Fin.last m, Prod.ext h0 hc0⟩)
            rw [mem_affineHyperplaneSet_iff, h0, LinearMap.zero_apply] at hmem
            exact hc0 hmem.symm
          · rw [← heq]; exact h i
      have hequiv : FaceOfDim A (finrank ℝ V) ≃ FaceOfDim (A ∘ Fin.castSucc) (finrank ℝ V) :=
        { toFun := fun F ↦ ⟨coarsenFace A Fin.castSucc F.1, by
            let x := F.1.2.1.choose
            have hxF : x ∈ F.1.1 := F.1.2.1.choose_spec
            have hxC : x ∈ arrComplement A := (mem_arrComplement_iff_faceDim_eq_finrank hA x).mpr
              (by rw [faceAt_eq_of_mem hxF, F.2])
            rw [coarsenFace_def, ← mem_arrComplement_iff_faceDim_eq_finrank hA']
            exact (hcomp_iff x).mp hxC⟩
          invFun := fun G ↦ ⟨faceAt A G.1.2.1.choose, by
            let x := G.1.2.1.choose
            have hxG : x ∈ G.1.1 := G.1.2.1.choose_spec
            have hxC' : x ∈ arrComplement (A ∘ Fin.castSucc) :=
              (mem_arrComplement_iff_faceDim_eq_finrank hA' x).mpr
                (by rw [faceAt_eq_of_mem hxG, G.2])
            rw [← mem_arrComplement_iff_faceDim_eq_finrank hA]
            exact (hcomp_iff x).mpr hxC'⟩
          left_inv := fun F ↦ by
            apply FaceOfDim.ext; dsimp only
            let y := (coarsenFace A Fin.castSucc F.1).2.1.choose
            have hyG : y ∈ (coarsenFace A Fin.castSucc F.1).1 :=
              (coarsenFace A Fin.castSucc F.1).2.1.choose_spec
            let x := F.1.2.1.choose
            have hxF : x ∈ F.1.1 := F.1.2.1.choose_spec
            have hxG : x ∈ (coarsenFace A Fin.castSucc F.1).1 :=
              subset_coarsenFace A Fin.castSucc F.1 hxF
            have hyF : y ∈ F.1.1 := by
              rw [← faceAt_eq_of_mem hxF, coe_faceAt, mem_faceOfPoint_iff]; funext j
              cases j using Fin.lastCases with
              | cast i =>
                exact congrFun ((signOfFace_eq_signVector hyG).symm.trans
                  (signOfFace_eq_signVector hxG)) i
              | last =>
                rcases hdeg with h0 | ⟨i, heq⟩
                · simp [signVector_apply, eval_def, h0]
                · refine sign_const_on_convex_of_ne_zero (coarsenFace A Fin.castSucc F.1).2.convex
                    (fun z hz h0 ↦ ?_) hxG hyG
                  have hzC' : z ∈ arrComplement (A ∘ Fin.castSucc) :=
                    (mem_arrComplement_iff_faceDim_eq_finrank hA' z).mpr (by
                      rw [faceAt_eq_of_mem hz]
                      have hsub := faceDim_mono (subset_coarsenFace A Fin.castSucc F.1)
                      rw [F.2] at hsub; exact le_antisymm (faceDim_le_finrank _) hsub)
                  exact mem_arrComplement_iff.mp hzC' i (heq.symm ▸ eval_eq_zero_iff.mp h0)
            exact faceAt_eq_of_mem hyF
          right_inv := fun G ↦ by
            apply FaceOfDim.ext; dsimp only
            rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem G.1.2.1.choose_spec }
      rw [Fintype.card_congr hequiv]
      exact card_faceOfDim_top_eq_eval_neg_one_aux m V (A ∘ Fin.castSucc) hA'
    · push Not at hdeg
      obtain ⟨h_lin, h_uniq⟩ := hdeg
      let Hfl := flatOfHyperplane A (Fin.last m) h_lin
      have hdim : finrank ℝ (dirSubspace Hfl) + 1 = finrank ℝ V :=
        finrank_dirSubspace_flatOfHyperplane A (Fin.last m) h_lin
      let splitG : Finset (FaceOfDim (A ∘ Fin.castSucc) (finrank ℝ V)) :=
        Finset.univ.filter fun G ↦ (G.1.1 ∩ Hfl.set).Nonempty
      have hfib_sum : Fintype.card (FaceOfDim A (finrank ℝ V)) =
          Fintype.card (FaceOfDim (A ∘ Fin.castSucc) (finrank ℝ V)) + splitG.card := by
        let g : FaceOfDim A (finrank ℝ V) → FaceOfDim (A ∘ Fin.castSucc) (finrank ℝ V) :=
          fun F ↦ ⟨coarsenFace A Fin.castSucc F.1, by
            have hsub := faceDim_mono (subset_coarsenFace A Fin.castSucc F.1)
            rw [F.2] at hsub; exact le_antisymm (faceDim_le_finrank _) hsub⟩
        rw [← Finset.card_univ (α := FaceOfDim A (finrank ℝ V)), Finset.card_eq_sum_ones,
          ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
        have hperG : ∀ G : FaceOfDim (A ∘ Fin.castSucc) (finrank ℝ V),
            #{F : FaceOfDim A (finrank ℝ V) | g F = G} = 1 + if G ∈ splitG then 1 else 0 := by
          intro G
          by_cases hG : G ∈ splitG
          · simp only [hG, ↓reduceIte]
            obtain ⟨x₀, hx₀G, hx₀H⟩ := (Finset.mem_filter.mp hG).2
            have hx₀0 : eval (A (Fin.last m)) x₀ = 0 :=
              eval_eq_zero_iff.mpr (set_flatOfHyperplane A (Fin.last m) h_lin ▸ hx₀H)
            obtain ⟨v, hv⟩ : ∃ v : V, (A (Fin.last m)).1 v ≠ 0 := by
              by_contra h0; push Not at h0; exact h_lin (LinearMap.ext h0)
            have htop : vectorSpan ℝ G.1.1 = ⊤ := Submodule.eq_top_of_finrank_eq G.2
            obtain ⟨ε, hε, hrel⟩ := exists_pos_add_smul_mem_face G.1 hx₀G
              (htop.symm ▸ Submodule.mem_top : v ∈ vectorSpan ℝ G.1.1)
            let x1 := x₀ + (ε / 2) • v
            let x2 := x₀ + (-(ε / 2)) • v
            have hx1G : x1 ∈ G.1.1 := hrel (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
            have hx2G : x2 ∈ G.1.1 :=
              hrel (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
            have he1 : eval (A (Fin.last m)) x1 = (ε / 2) * (A (Fin.last m)).1 v := by
              rw [eval_add_smul, hx₀0, zero_add]
            have he2 : eval (A (Fin.last m)) x2 = -(ε / 2) * (A (Fin.last m)).1 v := by
              rw [eval_add_smul, hx₀0, zero_add]
            obtain ⟨xp, hxpG, hxp, xm, hxmG, hxm⟩ :
                ∃ xp ∈ G.1.1, 0 < eval (A (Fin.last m)) xp ∧
                  ∃ xm ∈ G.1.1, eval (A (Fin.last m)) xm < 0 := by
              rcases lt_or_gt_of_ne hv with hlt | hgt
              · exact ⟨x2, hx2G, by rw [he2]; nlinarith, x1, hx1G, by rw [he1]; nlinarith⟩
              · exact ⟨x1, hx1G, by rw [he1]; nlinarith, x2, hx2G, by rw [he2]; nlinarith⟩
            have hxpC : xp ∈ arrComplement A := by
              rw [mem_arrComplement_iff]; intro j; cases j using Fin.lastCases with
              | last => rw [← eval_eq_zero_iff]; exact hxp.ne'
              | cast i =>
                have hC' := (mem_arrComplement_iff_faceDim_eq_finrank hA' xp).mpr
                  (by rw [faceAt_eq_of_mem hxpG, G.2])
                exact mem_arrComplement_iff.mp hC' i
            have hxmC : xm ∈ arrComplement A := by
              rw [mem_arrComplement_iff]; intro j; cases j using Fin.lastCases with
              | last => rw [← eval_eq_zero_iff]; exact hxm.ne
              | cast i =>
                have hC' := (mem_arrComplement_iff_faceDim_eq_finrank hA' xm).mpr
                  (by rw [faceAt_eq_of_mem hxmG, G.2])
                exact mem_arrComplement_iff.mp hC' i
            let Fp : FaceOfDim A (finrank ℝ V) :=
              ⟨faceAt A xp, (mem_arrComplement_iff_faceDim_eq_finrank hA xp).mp hxpC⟩
            let Fm : FaceOfDim A (finrank ℝ V) :=
              ⟨faceAt A xm, (mem_arrComplement_iff_faceDim_eq_finrank hA xm).mp hxmC⟩
            have hne_pm : Fp ≠ Fm := fun h ↦ by
              have hs := congrFun ((faceAt_eq_iff A xp xm).mp (congrArg Subtype.val h)) (Fin.last m)
              simp only [signVector_apply, sign_pos hxp, sign_neg hxm] at hs; cases hs
            have hfib_eq : (Finset.univ.filter fun F : FaceOfDim A (finrank ℝ V) ↦ g F = G) =
                {Fp, Fm} := by
              ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · intro hg
                have hGc : coarsenFace A Fin.castSucc F.1 = G.1 := congrArg Subtype.val hg
                obtain ⟨z, hzF⟩ := F.1.2.1
                have hzG : z ∈ G.1.1 :=
                  ((coarsenFace_eq_iff_subset A Fin.castSucc F.1 G.1).mp hGc) hzF
                have hzC : z ∈ arrComplement A :=
                  (mem_arrComplement_iff_faceDim_eq_finrank hA z).mpr
                    (by rw [faceAt_eq_of_mem hzF, F.2])
                have hzl : eval (A (Fin.last m)) z ≠ 0 := fun h0 ↦
                  mem_arrComplement_iff.mp hzC (Fin.last m) (eval_eq_zero_iff.mp h0)
                have hcast : ∀ w ∈ G.1.1, ∀ i : Fin m,
                    signVector A z i.castSucc = signVector A w i.castSucc := fun w hwG i ↦
                  congrFun
                    ((signOfFace_eq_signVector hzG).symm.trans (signOfFace_eq_signVector hwG)) i
                rcases lt_or_gt_of_ne hzl with hlt | hgt
                · refine Or.inr (FaceOfDim.ext ?_); dsimp only [Fm]
                  rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext j
                  cases j using Fin.lastCases with
                  | last => simp [signVector_apply, sign_neg hlt, sign_neg hxm]
                  | cast i => exact hcast xm hxmG i
                · refine Or.inl (FaceOfDim.ext ?_); dsimp only [Fp]
                  rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext j
                  cases j using Fin.lastCases with
                  | last => simp [signVector_apply, sign_pos hgt, sign_pos hxp]
                  | cast i => exact hcast xp hxpG i
              · rintro (rfl | rfl) <;> apply FaceOfDim.ext <;> dsimp only [g, Fp, Fm] <;>
                  rw [coarsenFace_faceAt] <;> exact faceAt_eq_of_mem ‹_›
            rw [hfib_eq, Finset.card_pair hne_pm]
          · simp only [hG, ↓reduceIte, add_zero]
            have hno : ∀ z ∈ G.1.1, eval (A (Fin.last m)) z ≠ 0 := fun z hzG h0 ↦
              hG (Finset.mem_filter.mpr ⟨Finset.mem_univ G, ⟨z, hzG,
                set_flatOfHyperplane A (Fin.last m) h_lin ▸ eval_eq_zero_iff.mp h0⟩⟩)
            obtain ⟨x₀, hx₀G⟩ := G.1.2.1
            have hx₀C : x₀ ∈ arrComplement A := by
              rw [mem_arrComplement_iff]; intro j; cases j using Fin.lastCases with
              | last => rw [← eval_eq_zero_iff]; exact hno x₀ hx₀G
              | cast i =>
                have hC' := (mem_arrComplement_iff_faceDim_eq_finrank hA' x₀).mpr
                  (by rw [faceAt_eq_of_mem hx₀G, G.2])
                exact mem_arrComplement_iff.mp hC' i
            let F₀ : FaceOfDim A (finrank ℝ V) :=
              ⟨faceAt A x₀, (mem_arrComplement_iff_faceDim_eq_finrank hA x₀).mp hx₀C⟩
            have hfib_eq :
                (Finset.univ.filter fun F : FaceOfDim A (finrank ℝ V) ↦ g F = G) = {F₀} := by
              ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ FaceOfDim.ext (by
                dsimp only [g, F₀]; rw [coarsenFace_faceAt]; exact faceAt_eq_of_mem hx₀G)⟩
              have hGc : coarsenFace A Fin.castSucc F.1 = G.1 := congrArg Subtype.val hg
              obtain ⟨z, hzF⟩ := F.1.2.1
              have hzG : z ∈ G.1.1 :=
                ((coarsenFace_eq_iff_subset A Fin.castSucc F.1 G.1).mp hGc) hzF
              apply FaceOfDim.ext; dsimp only [F₀]
              rw [← faceAt_eq_of_mem hzF, faceAt_eq_iff]; funext j
              cases j using Fin.lastCases with
              | last => exact sign_const_on_convex_of_ne_zero G.1.2.convex hno hx₀G hzG
              | cast i =>
                exact congrFun ((signOfFace_eq_signVector hzG).symm.trans
                  (signOfFace_eq_signVector hx₀G)) i
            rw [hfib_eq, Finset.card_singleton]
        have hperG' : ∀ G ∈ (Finset.univ : Finset (FaceOfDim (A ∘ Fin.castSucc) (finrank ℝ V))),
            #{F ∈ Finset.univ | g F = G} = 1 + if G ∈ splitG then 1 else 0 := fun G _ ↦ by
          simpa using hperG G
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hperG', Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, smul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_one]
      have hH_not_sub :
          ∀ i : Fin m, ¬ Hfl.set ⊆ affineHyperplaneSet (A i.castSucc) := fun i hsub ↦ by
        apply h_uniq i (le_antisymm _ hsub)
        have hker_le : LinearMap.ker (A (Fin.last m)).1 ≤ LinearMap.ker (A i.castSucc).1 := by
          rw [← dirSubspace_flatOfHyperplane A (Fin.last m) h_lin]
          intro u hu; rw [mem_dirSubspace_iff, set_flatOfHyperplane] at hu
          have h1 := mem_affineHyperplaneSet_iff.mp (hsub (basePoint_mem Hfl))
          have h2 := mem_affineHyperplaneSet_iff.mp (hsub hu)
          rw [map_add, h1] at h2
          exact LinearMap.mem_ker.mpr (add_left_cancel (h2.trans (add_zero _).symm))
        by_cases hi0 : (A i.castSucc).1 = 0
        · exfalso
          have hc0 : (A i.castSucc).2 ≠ 0 := fun hc0 ↦
            hA ((hasAmbientHyperplane_def A).mpr ⟨i.castSucc, Prod.ext hi0 hc0⟩)
          have hm := mem_affineHyperplaneSet_iff.mp (hsub (basePoint_mem Hfl))
          rw [hi0, LinearMap.zero_apply] at hm; exact hc0 hm.symm
        · have hker_eq : LinearMap.ker (A (Fin.last m)).1 = LinearMap.ker (A i.castSucc).1 :=
            Submodule.eq_of_le_of_finrank_eq hker_le (by
              have h1 := finrank_dirSubspace_flatOfHyperplane A i.castSucc hi0
              have h2 := finrank_dirSubspace_flatOfHyperplane A (Fin.last m) h_lin
              rw [dirSubspace_flatOfHyperplane] at h1 h2; omega)
          have hH : Hfl.set = affineHyperplaneSet (A (Fin.last m)) :=
            set_flatOfHyperplane A (Fin.last m) h_lin
          intro y hy; change y ∈ Hfl.set; rw [hH, mem_affineHyperplaneSet_iff]
          have hsub_ker : y - basePoint Hfl ∈ LinearMap.ker (A i.castSucc).1 := by
            rw [LinearMap.mem_ker, map_sub, mem_affineHyperplaneSet_iff.mp hy,
              mem_affineHyperplaneSet_iff.mp (hsub (basePoint_mem Hfl)), sub_self]
          rw [← hker_eq, LinearMap.mem_ker, map_sub, sub_eq_zero] at hsub_ker
          rw [hsub_ker, mem_affineHyperplaneSet_iff.mp (hH ▸ basePoint_mem Hfl)]
      have hface_iff : ∀ (w₁ w₂ : ↥(dirSubspace Hfl))
          (hw₁ : w₁ ∈ arrComplement (arrRestrict A Hfl))
          (hw₂ : w₂ ∈ arrComplement (arrRestrict A Hfl)),
          faceAt (arrRestrict A Hfl) w₁ = faceAt (arrRestrict A Hfl) w₂ ↔
            faceAt (A ∘ Fin.castSucc) (basePoint Hfl + w₁.1) =
              faceAt (A ∘ Fin.castSucc) (basePoint Hfl + w₂.1) := by
        intro w₁ w₂ hw₁ hw₂
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
        · have hw₂_mem : w₂ ∈ (faceAt (arrRestrict A Hfl) w₁).1 := by
            rw [heq]; exact self_mem_faceOfPoint _ w₂
          rw [faceAt_eq_iff]; funext i
          simp only [signVector_apply, Function.comp_apply]
          have hnot := hH_not_sub i
          refine sign_const_on_convex_of_ne_zero
            (convex_segment (basePoint Hfl + w₁.1) (basePoint Hfl + w₂.1))
            (fun z hz h0 ↦ ?_)
            (right_mem_segment ℝ (basePoint Hfl + w₁.1) (basePoint Hfl + w₂.1))
            (left_mem_segment ℝ (basePoint Hfl + w₁.1) (basePoint Hfl + w₂.1))
          rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
          have hz_eq : a • (basePoint Hfl + w₁.1) + b • (basePoint Hfl + w₂.1) =
              basePoint Hfl + (a • w₁ + b • w₂).1 := by
            simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
            calc a • basePoint Hfl + a • w₁.1 + (b • basePoint Hfl + b • w₂.1)
                = (a + b) • basePoint Hfl + (a • w₁.1 + b • w₂.1) := by rw [add_smul]; abel
              _ = basePoint Hfl + (a • w₁.1 + b • w₂.1) := by rw [hab, one_smul]
          have hw_mem : a • w₁ + b • w₂ ∈ (faceAt (arrRestrict A Hfl) w₁).1 :=
            (faceAt (arrRestrict A Hfl) w₁).2.convex
              (self_mem_faceOfPoint _ w₁) hw₂_mem ha hb hab
          have hnot_mem : a • w₁ + b • w₂ ∉
              affineHyperplaneSet (arrRestrict A Hfl ⟨i.castSucc, hnot⟩) := by
            rw [coe_faceAt, mem_faceOfPoint_iff] at hw_mem
            have hsk := congrFun hw_mem ⟨i.castSucc, hnot⟩
            rw [signVector_apply, signVector_apply] at hsk
            intro hm
            have h0' : eval (arrRestrict A Hfl ⟨i.castSucc, hnot⟩) (a • w₁ + b • w₂) = 0 :=
              eval_eq_zero_iff.mpr hm
            rw [h0', sign_zero] at hsk
            exact mem_arrComplement_iff.mp hw₁ ⟨i.castSucc, hnot⟩
              (eval_eq_zero_iff.mp (sign_eq_zero_iff'.mp hsk.symm))
          apply hnot_mem; rw [mem_affineHyperplaneSet_arrRestrict, ← hz_eq]
          exact eval_eq_zero_iff.mp h0
        · have hx₂_mem : basePoint Hfl + w₂.1 ∈
              (faceAt (A ∘ Fin.castSucc) (basePoint Hfl + w₁.1)).1 := by
            rw [heq]; exact self_mem_faceOfPoint _ _
          rw [faceAt_eq_iff]; funext k
          simp only [signVector_apply]
          refine sign_const_on_convex_of_ne_zero (convex_segment w₁ w₂) (fun z hz h0 ↦ ?_)
            (right_mem_segment ℝ w₁ w₂) (left_mem_segment ℝ w₁ w₂)
          rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
          have hz_eq : a • (basePoint Hfl + w₁.1) + b • (basePoint Hfl + w₂.1) =
              basePoint Hfl + (a • w₁ + b • w₂).1 := by
            simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
            calc a • basePoint Hfl + a • w₁.1 + (b • basePoint Hfl + b • w₂.1)
                = (a + b) • basePoint Hfl + (a • w₁.1 + b • w₂.1) := by rw [add_smul]; abel
              _ = basePoint Hfl + (a • w₁.1 + b • w₂.1) := by rw [hab, one_smul]
          have hx_mem : basePoint Hfl + (a • w₁ + b • w₂).1 ∈
              (faceAt (A ∘ Fin.castSucc) (basePoint Hfl + w₁.1)).1 := by
            rw [← hz_eq]
            exact (faceAt (A ∘ Fin.castSucc) (basePoint Hfl + w₁.1)).2.convex
              (self_mem_faceOfPoint _ _) hx₂_mem ha hb hab
          cases hk_last : k.1 using Fin.lastCases with
          | last => exact absurd (hk_last ▸ k.2) (by simp [Hfl, set_flatOfHyperplane])
          | cast i =>
            rw [coe_faceAt, mem_faceOfPoint_iff] at hx_mem
            have hsi := congrFun hx_mem i
            simp only [signVector_apply, Function.comp_apply] at hsi
            have hm : basePoint Hfl + (a • w₁ + b • w₂).1 ∈ affineHyperplaneSet (A i.castSucc) := by
              rw [← hk_last]; exact mem_affineHyperplaneSet_arrRestrict.mp (eval_eq_zero_iff.mp h0)
            rw [eval_eq_zero_iff.mpr hm, sign_zero] at hsi
            have hx₁_not : basePoint Hfl + w₁.1 ∉ affineHyperplaneSet (A i.castSucc) := by
              rw [← hk_last, ← mem_affineHyperplaneSet_arrRestrict]
              exact mem_arrComplement_iff.mp hw₁ k
            exact hx₁_not (eval_eq_zero_iff.mp (sign_eq_zero_iff'.mp hsi.symm))
      have hsplit_card : splitG.card =
          Fintype.card (FaceOfDim (arrRestrict A Hfl) (finrank ℝ (dirSubspace Hfl))) := by
        refine Finset.card_bij
          (fun G (hG : G ∈ splitG) ↦
            let hne := (Finset.mem_filter.mp hG).2
            let x := hne.choose
            have hxG : x ∈ G.1.1 := hne.choose_spec.1
            have hxH : x ∈ Hfl.set := hne.choose_spec.2
            have hx_str : x ∈ arrStratum A Hfl := mem_arrStratum_iff.mpr
              ⟨hxH, fun j hj hmem ↦ by
                cases j using Fin.lastCases with
                | last => exact hj (by rw [set_flatOfHyperplane])
                | cast i =>
                  have hC' := (mem_arrComplement_iff_faceDim_eq_finrank hA' x).mpr
                    (by rw [faceAt_eq_of_mem hxG, G.2])
                  exact mem_arrComplement_iff.mp hC' i hmem⟩
            let w := (stratumEquivComplementRestrict A Hfl ⟨x, hx_str⟩).1
            ⟨faceAt (arrRestrict A Hfl) w,
              (mem_arrComplement_iff_faceDim_eq_finrank
                (not_hasAmbientHyperplane_arrRestrict A Hfl) w).mp
                (stratumEquivComplementRestrict A Hfl ⟨x, hx_str⟩).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun G₁ hG₁ G₂ hG₂ heq ↦ ?_)
          (fun R _ ↦ ?_)
        · dsimp only at heq
          have hfeq := congrArg Subtype.val heq
          let x₁ := (Finset.mem_filter.mp hG₁).2.choose
          let x₂ := (Finset.mem_filter.mp hG₂).2.choose
          have hx₁G : x₁ ∈ G₁.1.1 := (Finset.mem_filter.mp hG₁).2.choose_spec.1
          have hx₂G : x₂ ∈ G₂.1.1 := (Finset.mem_filter.mp hG₂).2.choose_spec.1
          have hx₁H : x₁ ∈ Hfl.set := (Finset.mem_filter.mp hG₁).2.choose_spec.2
          have hx₂H : x₂ ∈ Hfl.set := (Finset.mem_filter.mp hG₂).2.choose_spec.2
          have hx₁_str : x₁ ∈ arrStratum A Hfl := mem_arrStratum_iff.mpr
            ⟨hx₁H, fun j hj hmem ↦ by
              cases j using Fin.lastCases with
              | last => exact hj (by rw [set_flatOfHyperplane])
              | cast i =>
                have hC' := (mem_arrComplement_iff_faceDim_eq_finrank hA' x₁).mpr
                  (by rw [faceAt_eq_of_mem hx₁G, G₁.2])
                exact mem_arrComplement_iff.mp hC' i hmem⟩
          have hx₂_str : x₂ ∈ arrStratum A Hfl := mem_arrStratum_iff.mpr
            ⟨hx₂H, fun j hj hmem ↦ by
              cases j using Fin.lastCases with
              | last => exact hj (by rw [set_flatOfHyperplane])
              | cast i =>
                have hC' := (mem_arrComplement_iff_faceDim_eq_finrank hA' x₂).mpr
                  (by rw [faceAt_eq_of_mem hx₂G, G₂.2])
                exact mem_arrComplement_iff.mp hC' i hmem⟩
          let w₁ := (stratumEquivComplementRestrict A Hfl ⟨x₁, hx₁_str⟩).1
          let w₂ := (stratumEquivComplementRestrict A Hfl ⟨x₂, hx₂_str⟩).1
          have hbw₁ : basePoint Hfl + w₁.1 = x₁ := congrArg Subtype.val
            ((stratumEquivComplementRestrict A Hfl).symm_apply_apply ⟨x₁, hx₁_str⟩)
          have hbw₂ : basePoint Hfl + w₂.1 = x₂ := congrArg Subtype.val
            ((stratumEquivComplementRestrict A Hfl).symm_apply_apply ⟨x₂, hx₂_str⟩)
          have hfa := (hface_iff w₁ w₂
            (stratumEquivComplementRestrict A Hfl ⟨x₁, hx₁_str⟩).2
            (stratumEquivComplementRestrict A Hfl ⟨x₂, hx₂_str⟩).2).mp hfeq
          rw [hbw₁, hbw₂, faceAt_eq_of_mem hx₁G, faceAt_eq_of_mem hx₂G] at hfa
          exact FaceOfDim.ext hfa
        · obtain ⟨w, hwR⟩ := R.1.2.1
          have hwC : w ∈ arrComplement (arrRestrict A Hfl) :=
            (mem_arrComplement_iff_faceDim_eq_finrank
              (not_hasAmbientHyperplane_arrRestrict A Hfl) w).mpr
              (by rw [faceAt_eq_of_mem hwR, R.2])
          let x := ((stratumEquivComplementRestrict A Hfl).symm ⟨w, hwC⟩).1
          have hx_str := mem_arrStratum_iff.mp
            ((stratumEquivComplementRestrict A Hfl).symm ⟨w, hwC⟩).2
          have hxC' : x ∈ arrComplement (A ∘ Fin.castSucc) :=
            mem_arrComplement_iff.mpr fun i ↦ hx_str.2 i.castSucc (hH_not_sub i)
          let G : FaceOfDim (A ∘ Fin.castSucc) (finrank ℝ V) :=
            ⟨faceAt (A ∘ Fin.castSucc) x, (mem_arrComplement_iff_faceDim_eq_finrank hA' x).mp hxC'⟩
          have hG_in : G ∈ splitG :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ G, ⟨x, self_mem_faceOfPoint _ x, hx_str.1⟩⟩
          refine ⟨G, hG_in, FaceOfDim.ext ?_⟩
          dsimp only
          let y := (Finset.mem_filter.mp hG_in).2.choose
          have hyG : y ∈ G.1.1 := (Finset.mem_filter.mp hG_in).2.choose_spec.1
          have hyH : y ∈ Hfl.set := (Finset.mem_filter.mp hG_in).2.choose_spec.2
          have hy_str : y ∈ arrStratum A Hfl := mem_arrStratum_iff.mpr
            ⟨hyH, fun j hj hmem ↦ by
              cases j using Fin.lastCases with
              | last => exact hj (by rw [set_flatOfHyperplane])
              | cast i =>
                have hC' := (mem_arrComplement_iff_faceDim_eq_finrank hA' y).mpr
                  (by rw [faceAt_eq_of_mem hyG, G.2])
                exact mem_arrComplement_iff.mp hC' i hmem⟩
          let wy := (stratumEquivComplementRestrict A Hfl ⟨y, hy_str⟩).1
          have hbwy : basePoint Hfl + wy.1 = y := congrArg Subtype.val
            ((stratumEquivComplementRestrict A Hfl).symm_apply_apply ⟨y, hy_str⟩)
          have hbw : basePoint Hfl + w.1 = x := rfl
          have hfa : faceAt (A ∘ Fin.castSucc) (basePoint Hfl + wy.1) =
              faceAt (A ∘ Fin.castSucc) (basePoint Hfl + w.1) := by
            rw [hbwy, hbw]; exact faceAt_eq_of_mem hyG
          rw [← faceAt_eq_of_mem hwR]
          exact (hface_iff wy w (stratumEquivComplementRestrict A Hfl ⟨y, hy_str⟩).2 hwC).mpr hfa
      have hlt :
          finrank ℝ ↥(dirSubspace (flatOfHyperplane A (Fin.last m) h_lin)) < finrank ℝ V := by
        dsimp only [Hfl] at hdim; omega
      let e_fin :=
        (Fintype.equivFin {j : Fin (m + 1) // ¬ Hfl.set ⊆ affineHyperplaneSet (A j)}).symm
      have hih1 := card_faceOfDim_top_eq_eval_neg_one_aux m V (A ∘ Fin.castSucc) hA'
      have hih2 := card_faceOfDim_top_eq_eval_neg_one_aux _ (dirSubspace Hfl)
        (arrRestrict A Hfl ∘ e_fin) (fun h ↦ not_hasAmbientHyperplane_arrRestrict A Hfl (by
          obtain ⟨i, hi⟩ := (hasAmbientHyperplane_def _).mp h
          exact (hasAmbientHyperplane_def (arrRestrict A Hfl)).mpr ⟨e_fin i, hi⟩))
      rw [card_faceOfDim_equiv (arrRestrict A Hfl) e_fin,
        charPolyAffine_of_affineEquiv (A := arrRestrict A Hfl) (B := arrRestrict A Hfl ∘ e_fin)
          (LinearEquiv.refl ℝ _) e_fin 0 (fun _ ↦ by simp)] at hih2
      rw [hfib_sum, hsplit_card, Nat.cast_add, hih1, hih2,
        charPolyAffine_eq_sub_restrict A h_lin h_uniq, Polynomial.eval_sub, mul_sub]
      have hpow : (-1 : ℤ) ^ finrank ℝ V = -((-1 : ℤ) ^ finrank ℝ ↥(dirSubspace Hfl)) := by
        rw [← hdim, pow_succ', neg_one_mul]
      rw [hpow, neg_mul]; ring
termination_by m V _ _ _ _ _ => (finrank ℝ V, m)
decreasing_by all_goals simp_wf; omega

/-- **Zaslavsky's region count formula (1975, Section 2.1)**: for any real affine hyperplane
arrangement `A` in `V`, `r(A) = (-1)^d χ(A, -1)`. -/
theorem regionCount_eq_eval_neg_one [Fintype ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    (regionCount A : ℤ) = (-1 : ℤ) ^ (finrank ℝ V) * (charPolyExt A).eval (-1) := by
  classical
  by_cases hA : hasAmbientHyperplane A
  · rw [regionCount_def, faceCount_def, ite_eq_left_iff.mpr (fun h ↦ absurd hA h),
      charPolyExt_of_hasAmbientHyperplane hA, Polynomial.eval_zero, mul_zero, Nat.cast_zero]
  · rw [regionCount_def, faceCount_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
      charPolyExt_of_not_hasAmbientHyperplane hA]
    let e := (Fintype.equivFin ι).symm
    have hA' : ¬ hasAmbientHyperplane (A ∘ e) := fun h ↦
      hA (by
        obtain ⟨i, hi⟩ := (hasAmbientHyperplane_def (A ∘ e)).mp h
        exact (hasAmbientHyperplane_def A).mpr ⟨e i, hi⟩)
    rw [← card_faceOfDim_equiv A e,
      ← charPolyAffine_of_affineEquiv (B := A ∘ e) (LinearEquiv.refl ℝ V) e 0 (fun _ ↦ by simp)]
    exact card_faceOfDim_top_eq_eval_neg_one_aux (Fintype.card ι) V (A ∘ e) hA'

attribute [local instance] Classical.propDecidable

/-- **Zaslavsky's `i`-face count formula (1975, Section 2.1)**: when `V ∉ A`,
`f_i(A) = ∑_{X ∈ L(A), dim X = i} (-1)^i χ(A / X, -1)`. -/
theorem faceCount_eq_sum_eval_neg_one [Fintype ι] [FiniteDimensional ℝ V]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hA : ¬ hasAmbientHyperplane A) (i : ℕ) :
    (faceCount A i : ℤ) =
      (Finset.univ.filter fun X : AffineFlat A ↦ affineFlatDim X = i).sum fun X ↦
        (-1 : ℤ) ^ i * (charPolyExt (arrRestrict A X)).eval (-1) := by
  rw [faceCount_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hA)]
  let f : FaceOfDim A i → AffineFlat A := fun F ↦ stratumFlat A F.1.2.1.choose
  have hmaps : ∀ F ∈ (Finset.univ : Finset (FaceOfDim A i)),
      f F ∈ Finset.univ.filter fun X : AffineFlat A ↦ affineFlatDim X = i := by
    intro F _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← faceDim_stratumFlat_eq A F.1.2.1.choose, faceAt_eq_of_mem F.1.2.1.choose_spec, F.2]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun X hXm ↦ ?_
  have hXi : affineFlatDim X = i := (Finset.mem_filter.mp hXm).2
  have hbij : #{F ∈ (Finset.univ : Finset (FaceOfDim A i)) | f F = X} =
      Fintype.card (FaceOfDim (arrRestrict A X) (finrank ℝ (dirSubspace X))) := by
    refine Finset.card_bij
      (fun F (hF : F ∈ Finset.univ.filter fun F : FaceOfDim A i ↦ f F = X) ↦
        let x := F.1.2.1.choose
        have hx_str : x ∈ arrStratum A X :=
          (mem_arrStratum_iff_stratumFlat_eq A x X).mpr (Finset.mem_filter.mp hF).2
        let w := (stratumEquivComplementRestrict A X ⟨x, hx_str⟩).1
        ⟨faceAt (arrRestrict A X) w,
          (mem_arrComplement_iff_faceDim_eq_finrank (not_hasAmbientHyperplane_arrRestrict A X) w).mp
            (stratumEquivComplementRestrict A X ⟨x, hx_str⟩).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun F₁ hF₁ F₂ hF₂ heq ↦ ?_)
      (fun R _ ↦ ?_)
    · dsimp only at heq
      have hfeq := congrArg Subtype.val heq
      let x₁ := F₁.1.2.1.choose
      let x₂ := F₂.1.2.1.choose
      have hx₁F : x₁ ∈ F₁.1.1 := F₁.1.2.1.choose_spec
      have hx₂F : x₂ ∈ F₂.1.1 := F₂.1.2.1.choose_spec
      have hx₁_str : x₁ ∈ arrStratum A X :=
        (mem_arrStratum_iff_stratumFlat_eq A x₁ X).mpr (Finset.mem_filter.mp hF₁).2
      have hx₂_str : x₂ ∈ arrStratum A X :=
        (mem_arrStratum_iff_stratumFlat_eq A x₂ X).mpr (Finset.mem_filter.mp hF₂).2
      let w₁ := (stratumEquivComplementRestrict A X ⟨x₁, hx₁_str⟩).1
      let w₂ := (stratumEquivComplementRestrict A X ⟨x₂, hx₂_str⟩).1
      have hw₂_mem : w₂ ∈ (faceAt (arrRestrict A X) w₁).1 := by
        dsimp only at hfeq
        rw [hfeq]; exact self_mem_faceOfPoint _ w₂
      apply FaceOfDim.ext
      rw [← faceAt_eq_of_mem hx₁F, ← faceAt_eq_of_mem hx₂F, faceAt_eq_iff]; funext j
      simp only [signVector_apply]
      by_cases hjX : X.set ⊆ affineHyperplaneSet (A j)
      · have h1 := eval_eq_zero_iff.mpr (hjX (mem_arrStratum_iff.mp hx₁_str).1)
        have h2 := eval_eq_zero_iff.mpr (hjX (mem_arrStratum_iff.mp hx₂_str).1)
        rw [h1, h2]
      · refine sign_const_on_convex_of_ne_zero (convex_segment x₁ x₂) (fun z hz h0 ↦ ?_)
          (right_mem_segment ℝ x₁ x₂) (left_mem_segment ℝ x₁ x₂)
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        have hbw₁ : basePoint X + w₁.1 = x₁ := congrArg Subtype.val
          ((stratumEquivComplementRestrict A X).symm_apply_apply ⟨x₁, hx₁_str⟩)
        have hbw₂ : basePoint X + w₂.1 = x₂ := congrArg Subtype.val
          ((stratumEquivComplementRestrict A X).symm_apply_apply ⟨x₂, hx₂_str⟩)
        have hz_eq : a • x₁ + b • x₂ = basePoint X + (a • w₁ + b • w₂).1 := by
          rw [← hbw₁, ← hbw₂]
          simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
          calc a • basePoint X + a • w₁.1 + (b • basePoint X + b • w₂.1)
              = (a + b) • basePoint X + (a • w₁.1 + b • w₂.1) := by rw [add_smul]; abel
            _ = basePoint X + (a • w₁.1 + b • w₂.1) := by rw [hab, one_smul]
        have hw_mem : a • w₁ + b • w₂ ∈ (faceAt (arrRestrict A X) w₁).1 :=
          (faceAt (arrRestrict A X) w₁).2.convex
            (self_mem_faceOfPoint _ w₁) hw₂_mem ha hb hab
        rw [coe_faceAt, mem_faceOfPoint_iff] at hw_mem
        have hsk := congrFun hw_mem ⟨j, hjX⟩
        rw [signVector_apply, signVector_apply] at hsk
        have hm : a • w₁ + b • w₂ ∈ affineHyperplaneSet (arrRestrict A X ⟨j, hjX⟩) := by
          rw [mem_affineHyperplaneSet_arrRestrict, ← hz_eq]; exact eval_eq_zero_iff.mp h0
        rw [eval_eq_zero_iff.mpr hm, sign_zero] at hsk
        exact mem_arrComplement_iff.mp
          (stratumEquivComplementRestrict A X ⟨x₁, hx₁_str⟩).2 ⟨j, hjX⟩
          (eval_eq_zero_iff.mp (sign_eq_zero_iff'.mp hsk.symm))
    · obtain ⟨w, hwR⟩ := R.1.2.1
      have hwC : w ∈ arrComplement (arrRestrict A X) :=
        (mem_arrComplement_iff_faceDim_eq_finrank (not_hasAmbientHyperplane_arrRestrict A X) w).mpr
          (by rw [faceAt_eq_of_mem hwR, R.2])
      let x := ((stratumEquivComplementRestrict A X).symm ⟨w, hwC⟩).1
      have hx_str := ((stratumEquivComplementRestrict A X).symm ⟨w, hwC⟩).2
      have hxX_eq : stratumFlat A x = X := (mem_arrStratum_iff_stratumFlat_eq A x X).mp hx_str
      let F : FaceOfDim A i := ⟨faceAt A x, by rw [faceDim_stratumFlat_eq A x, hxX_eq, hXi]⟩
      have hF_in : F ∈ Finset.univ.filter fun F : FaceOfDim A i ↦ f F = X := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ F, ?_⟩
        dsimp only [f]
        have hmem : F.1.2.1.choose ∈ faceOfPoint A x := by
          have h0 := F.1.2.1.choose_spec
          rwa [← coe_faceAt A x]
        have hst : stratumFlat A F.1.2.1.choose = stratumFlat A x := by
          rw [← mem_arrStratum_iff_stratumFlat_eq, mem_arrStratum_iff]
          have hsign := (mem_faceOfPoint_iff _ _ _).mp hmem
          refine ⟨?_, fun j hj hm ↦ ?_⟩
          · obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
            rw [hxX_eq, AffineFlat.set_def, ← hSX]
            refine Set.mem_iInter₂.mpr fun j hjS ↦ ?_
            have hxj : x ∈ affineHyperplaneSet (A j) := by
              have hxX : x ∈ ⋂ i ∈ S, affineHyperplaneSet (A i) :=
                hSX.symm ▸ (mem_arrStratum_iff.mp hx_str).1
              exact Set.mem_iInter₂.mp hxX j hjS
            have hsj := congrFun hsign j
            simp only [signVector_apply] at hsj
            exact eval_eq_zero_iff.mp (sign_eq_zero_iff'.mp
              (hsj.trans ((congrArg SignType.sign (eval_eq_zero_iff.mpr hxj)).trans sign_zero)))
          · have hsj := congrFun hsign j
            simp only [signVector_apply] at hsj
            exact (mem_arrStratum_iff.mp hx_str).2 j (by rwa [hxX_eq] at hj)
              (eval_eq_zero_iff.mp (sign_eq_zero_iff'.mp
                (hsj.symm.trans ((congrArg SignType.sign (eval_eq_zero_iff.mpr hm)).trans
                  sign_zero))))
        rw [hst, hxX_eq]
      refine ⟨F, hF_in, FaceOfDim.ext ?_⟩
      dsimp only
      let y := F.1.2.1.choose
      have hyF : y ∈ (faceAt A x).1 := F.1.2.1.choose_spec
      have hy_str : y ∈ arrStratum A X :=
        (mem_arrStratum_iff_stratumFlat_eq A y X).mpr (Finset.mem_filter.mp hF_in).2
      let wy := (stratumEquivComplementRestrict A X ⟨y, hy_str⟩).1
      have hwy_mem : wy ∈ (faceAt (arrRestrict A X) w).1 := by
        rw [coe_faceAt, mem_faceOfPoint_iff]; funext k
        simp only [signVector_apply]
        refine sign_const_on_convex_of_ne_zero (convex_segment w wy) (fun z hz h0 ↦ ?_)
          (left_mem_segment ℝ w wy) (right_mem_segment ℝ w wy)
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        have hbwy : basePoint X + wy.1 = y := congrArg Subtype.val
          ((stratumEquivComplementRestrict A X).symm_apply_apply ⟨y, hy_str⟩)
        have hbw : basePoint X + w.1 = x := rfl
        have hz_eq : basePoint X + (a • w + b • wy).1 = a • x + b • y := by
          rw [← hbwy, ← hbw]
          simp only [Submodule.coe_add, Submodule.coe_smul, smul_add]
          calc basePoint X + (a • w.1 + b • wy.1)
              = (a + b) • basePoint X + (a • w.1 + b • wy.1) := by rw [hab, one_smul]
            _ = a • basePoint X + a • w.1 + (b • basePoint X + b • wy.1) := by rw [add_smul]; abel
        have hx_seg : a • x + b • y ∈ (faceAt A x).1 :=
          (faceAt A x).2.convex (self_mem_faceOfPoint A x) hyF ha hb hab
        rw [coe_faceAt, mem_faceOfPoint_iff] at hx_seg
        have hsk := congrFun hx_seg k.1
        rw [signVector_apply, signVector_apply] at hsk
        have hm : a • x + b • y ∈ affineHyperplaneSet (A k.1) := by
          rw [← hz_eq]; exact mem_affineHyperplaneSet_arrRestrict.mp (eval_eq_zero_iff.mp h0)
        rw [eval_eq_zero_iff.mpr hm, sign_zero] at hsk
        exact mem_arrComplement_iff.mp hwC k
          (mem_affineHyperplaneSet_arrRestrict.mpr
            (eval_eq_zero_iff.mp (sign_eq_zero_iff'.mp hsk.symm)))
      rw [← faceAt_eq_of_mem hwR]
      exact faceAt_eq_of_mem hwy_mem
  rw [hbij]
  have hreg := regionCount_eq_eval_neg_one (arrRestrict A X)
  rw [regionCount_def, faceCount_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_hasAmbientHyperplane_arrRestrict A X))] at hreg
  rw [hreg, finrank_dirSubspace_eq, hXi]

/-- **Zaslavsky's face count identity in terms of Whitney coefficients (Section 2.1)**:
`f_i(A) = ∑_{j = 0}^i c_{ij}(A)`. -/
theorem faceCount_eq_sum_whitneyCoeff [Fintype ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (i : ℕ) :
    faceCount A i = ∑ j ∈ Finset.range (i + 1), whitneyCoeff A i j := by
  by_cases hA : hasAmbientHyperplane A
  · rw [faceCount_def]; simp_rw [whitneyCoeff_def]; simp [hA]
  · zify
    rw [faceCount_eq_sum_eval_neg_one hA i]
    have hXsum : ∀ X ∈ Finset.univ.filter (fun X : AffineFlat A ↦ affineFlatDim X = i),
        (-1 : ℤ) ^ i * (charPolyExt (arrRestrict A X)).eval (-1) =
          ∑ j ∈ Finset.range (i + 1), (whitneyFirstUnsigned (arrRestrict A X) j : ℤ) := by
      intro X hXm
      have hXi : affineFlatDim X = i := (Finset.mem_filter.mp hXm).2
      have hdeg : (charPolyExt (arrRestrict A X)).natDegree < i + 1 := by
        rw [charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict A X)]
        refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
        refine coeff_charPolyAffine_eq_zero_of_lt _ ?_
        rw [finrank_dirSubspace_eq, hXi]; exact hn
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjX : j ≤ finrank ℝ (dirSubspace X) := by rw [finrank_dirSubspace_eq, hXi]; exact hji
      have hcoeff := neg_one_pow_mul_coeff_charPolyExt
        (not_hasAmbientHyperplane_arrRestrict A X) hjX
      rw [finrank_dirSubspace_eq, hXi] at hcoeff
      have hidx : i + 1 - 1 - j = i - j := by omega
      rw [hidx]
      have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ (i - j) = (-1 : ℤ) ^ j := by
        rw [← pow_add, show i + (i - j) = 2 * (i - j) + j by omega, pow_add, pow_mul]
        norm_num
      calc (-1 : ℤ) ^ i * ((charPolyExt (arrRestrict A X)).coeff (i - j) * (-1 : ℤ) ^ (i - j))
          = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (i - j)) *
              (charPolyExt (arrRestrict A X)).coeff (i - j) := by ring
        _ = (-1 : ℤ) ^ j * (charPolyExt (arrRestrict A X)).coeff (i - j) := by rw [hpow]
        _ = (whitneyFirstUnsigned (arrRestrict A X) j : ℤ) := hcoeff
    refine (Finset.sum_congr rfl hXsum).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [whitneyCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hA), Nat.cast_sum]

end ZaslavskyFormulas

end Papers.arxiv_2308_09885
