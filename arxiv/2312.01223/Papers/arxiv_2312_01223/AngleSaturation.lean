module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01223.CupCapSaturation
public import PaperLib.Geometry.Euclidean.ConvexTriangle

/-!
# Angle-Robust Cup–Cap Saturation and Flattening Lemma

Angle-robust $(k, \ell; \varphi)$-cup-cap saturation (`main.tex:670`) and the Section 5 flattening
lemma (`\label{lem:rotate}`, `main.tex:672-700`) for Damásdi, Dong, Scheucher, and Zeng,
*Saturation results around the Erdős–Szekeres problem* (`arXiv:2312.01223`,
`main.tex`), under standard Lean axioms.

## Main declarations

- **Angle-robust saturation (`main.tex:670`)**: `IsAngleCupCapSaturated`,
  `isAngleCupCapSaturated_def`, `isAngleCupCapSaturated_iff`,
  `isAngleCupCapSaturated_iff_planarRotate`, `isAngleCupCapSaturated_image_add_right_iff`,
  `isAngleCupCapSaturated_image_uniformScale_iff`, `IsAngleCupCapSaturated.isCupCapSaturated`,
  `IsAngleCupCapSaturated.isCupCapSaturated_planarRotate`.
- **Flattening lemma (`\label{lem:rotate}`, `main.tex:672-700`)**:
  `exists_flatten_isAngleCupCapSaturated`.

## Source correspondence

- Anchored to `main.tex` (`arXiv:2312.01223`): `main.tex:670` and
  `\label{lem:rotate}` (`main.tex:672-700`).
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

/-! ### 1. Angle-Robust Cup–Cap Saturation (`main.tex:670`) -/

section AngleCupCapSaturation

/-- A finite planar point set `P` is **$(k, \ell; \varphi)$-cup-cap-saturated** (`main.tex:670`)
if every rotation of `P` by any angle `θ ∈ (-φ, φ)` around any center `c` is
`(k, l)`-cup-cap-saturated. -/
def IsAngleCupCapSaturated (k l : ℕ) (φ : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ θ ∈ Set.Ioo (-φ) φ, ∀ c : EuclideanSpace ℝ (Fin 2),
    IsCupCapSaturated k l (P.image (fun p ↦ planarRotate θ (p - c) + c))

theorem isAngleCupCapSaturated_def (k l : ℕ) (φ : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAngleCupCapSaturated k l φ P =
      ∀ θ ∈ Set.Ioo (-φ) φ, ∀ c : EuclideanSpace ℝ (Fin 2),
        IsCupCapSaturated k l (P.image (fun p ↦ planarRotate θ (p - c) + c)) := by
  rfl

@[grind =]
theorem isAngleCupCapSaturated_iff {k l : ℕ} {φ : ℝ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsAngleCupCapSaturated k l φ P ↔
      ∀ θ ∈ Set.Ioo (-φ) φ, ∀ c : EuclideanSpace ℝ (Fin 2),
        IsCupCapSaturated k l (P.image (fun p ↦ planarRotate θ (p - c) + c)) := by
  rfl

private lemma planarRotate_sub_add (θ : ℝ) (p c : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ (p - c) + c = planarRotate θ p + (c - planarRotate θ c) :=
  ext_fin_two.mpr ⟨by simp; ring, by simp; ring⟩

/-- Rotation around an arbitrary center reduces to rotation around the origin by translation
invariance of `IsCupCapSaturated`. -/
theorem isAngleCupCapSaturated_iff_planarRotate {k l : ℕ} {φ : ℝ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsAngleCupCapSaturated k l φ P ↔
      ∀ θ ∈ Set.Ioo (-φ) φ, IsCupCapSaturated k l (P.image (planarRotate θ)) := by
  rw [isAngleCupCapSaturated_iff]
  refine ⟨fun h θ hθ ↦ by simpa using h θ hθ 0, fun h θ hθ c ↦ ?_⟩
  have himg : P.image (fun p ↦ planarRotate θ (p - c) + c) =
      (P.image (planarRotate θ)).image (· + (c - planarRotate θ c)) := by
    ext z; simp only [Finset.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨p, hp, hpe⟩ ↦ ⟨p, hp, by rwa [← planarRotate_sub_add]⟩,
      fun ⟨p, hp, hpe⟩ ↦ ⟨p, hp, by rwa [planarRotate_sub_add]⟩⟩
  rw [himg, isCupCapSaturated_image_add_right_iff]; exact h θ hθ

/-- Translation invariance of `IsAngleCupCapSaturated`. -/
theorem isAngleCupCapSaturated_image_add_right_iff {k l : ℕ} {φ : ℝ}
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (t : EuclideanSpace ℝ (Fin 2)) :
    IsAngleCupCapSaturated k l φ (P.image (· + t)) ↔ IsAngleCupCapSaturated k l φ P := by
  rw [isAngleCupCapSaturated_iff_planarRotate, isAngleCupCapSaturated_iff_planarRotate]
  refine forall₂_congr fun θ _ ↦ ?_
  have himg : (P.image (· + t)).image (planarRotate θ) =
      (P.image (planarRotate θ)).image (· + planarRotate θ t) := by
    ext z; simp only [Finset.mem_image, exists_exists_and_eq_and, planarRotate_add_vec]
  rw [himg, isCupCapSaturated_image_add_right_iff]

/-- Uniform positive scaling invariance of `IsAngleCupCapSaturated`. -/
theorem isAngleCupCapSaturated_image_uniformScale_iff {k l : ℕ} {φ : ℝ} {α : ℝ}
    (hα : 0 < α) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAngleCupCapSaturated k l φ (P.image (planarAnisoScale α α)) ↔
      IsAngleCupCapSaturated k l φ P := by
  rw [isAngleCupCapSaturated_iff_planarRotate, isAngleCupCapSaturated_iff_planarRotate]
  refine forall₂_congr fun θ _ ↦ ?_
  have himg : (P.image (planarAnisoScale α α)).image (planarRotate θ) =
      (P.image (planarRotate θ)).image (planarAnisoScale α α) := by
    ext z; simp only [Finset.mem_image, exists_exists_and_eq_and,
      planarRotate_planarAnisoScale_diag]
  rw [himg, isCupCapSaturated_image_planarAnisoScale_iff hα hα]

/-- Every `(k, l; φ)`-cup-cap-saturated set with `0 < φ` is `(k, l)`-cup-cap-saturated. -/
theorem IsAngleCupCapSaturated.isCupCapSaturated {k l : ℕ} {φ : ℝ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsAngleCupCapSaturated k l φ P)
    (hφ : 0 < φ) : IsCupCapSaturated k l P := by
  have h0 := isAngleCupCapSaturated_iff_planarRotate.mp h 0 ⟨neg_lt_zero.mpr hφ, hφ⟩
  have himg : P.image (planarRotate 0) = P := by ext z; simp
  rwa [himg] at h0

/-- Rotating an angle-saturated set by `θ ∈ (-φ, φ)` yields a cup-cap-saturated set. -/
theorem IsAngleCupCapSaturated.isCupCapSaturated_planarRotate {k l : ℕ} {φ θ : ℝ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsAngleCupCapSaturated k l φ P)
    (hθ : θ ∈ Set.Ioo (-φ) φ) : IsCupCapSaturated k l (P.image (planarRotate θ)) :=
  isAngleCupCapSaturated_iff_planarRotate.mp h θ hθ

end AngleCupCapSaturation

/-! ### 2. Flattening Lemma (`\label{lem:rotate}`, `main.tex:672-700`) -/

section FlatteningLemma

private noncomputable def vertScaleAffineEquiv (δ : ℝ) (hδ : δ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearEquiv.ofLinearMap
    { toFun := planarAnisoScale 1 δ
      map_add' := fun _ _ ↦ ext_fin_two.mpr ⟨by simp, by simp [mul_add]⟩
      map_smul' := fun _ _ ↦ ext_fin_two.mpr ⟨by simp, by simp [mul_left_comm]⟩ }
    { toFun := planarAnisoScale 1 δ⁻¹
      map_add' := fun _ _ ↦ ext_fin_two.mpr ⟨by simp, by simp [mul_add]⟩
      map_smul' := fun _ _ ↦ ext_fin_two.mpr ⟨by simp, by simp [mul_left_comm]⟩ }
    (by ext p i; fin_cases i <;> simp [hδ])
    (by ext p i; fin_cases i <;> simp [hδ])).toAffineEquiv

@[simp]
private lemma vertScaleAffineEquiv_apply (δ : ℝ) (hδ : δ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    vertScaleAffineEquiv δ hδ p = planarAnisoScale 1 δ p := rfl

private lemma hasCup_image_planarRotate_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2)))) (θ : ℝ)
    (hmono : ∀ u ∈ P, ∀ v ∈ P, u 0 < v 0 → planarRotate θ u 0 < planarRotate θ v 0)
    (k : ℕ) :
    HasCup ((P.image (planarRotate θ) : Finset _) : Set _) k ↔ HasCup (P : Set _) k := by
  classical
  have hcup_seq : ∀ {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)),
      StrictMono (fun i ↦ s i 0) → StrictMono (fun i ↦ planarRotate θ (s i) 0) →
      (IsCupSeq (planarRotate θ ∘ s) ↔ IsCupSeq s) := fun s hs hs' ↦ by
    simp only [isCupSeq_iff, Function.comp_apply, hs, hs', true_and]
    exact forall₂_congr fun i hi ↦ by
      rw [← areaForm_pos_iff_planarSlope_lt (hs' (by simp [Fin.lt_def]))
          (hs' (by simp [Fin.lt_def])), ← areaForm_pos_iff_planarSlope_lt
          (hs (by simp [Fin.lt_def])) (hs (by simp [Fin.lt_def])),
        planarRotate_sub, planarRotate_sub, areaForm_planarRotate]
  simp only [hasCup_iff_exists_isCupSeq]
  refine ⟨fun ⟨s', hs'r, hs'c⟩ ↦ ?_, fun ⟨s, hsr, hsc⟩ ↦ ?_⟩
  · choose s hsP hseq using fun i ↦ show ∃ p ∈ P, planarRotate θ p = s' i by
      simpa using hs'r (Set.mem_range_self i)
    have hsm : StrictMono (fun i ↦ s i 0) := fun i j hij ↦ by
      have hlt' : planarRotate θ (s i) 0 < planarRotate θ (s j) 0 := by
        simpa [hseq] using hs'c.1 hij
      exact (lt_or_gt_of_ne (hP.fst_ne (hsP i) (hsP j)
        (fun h ↦ hlt'.ne (congrArg (fun z ↦ planarRotate θ z 0) h)))).resolve_right
        fun hgt ↦ absurd (hmono _ (hsP j) _ (hsP i) hgt) hlt'.not_gt
    exact ⟨s, Set.range_subset_iff.mpr hsP, (hcup_seq s hsm
      (fun _ _ hij ↦ by simpa [hseq] using hs'c.1 hij)).mp
      (by rwa [show planarRotate θ ∘ s = s' from funext hseq])⟩
  · exact ⟨planarRotate θ ∘ s, fun _ ⟨i, h⟩ ↦ h ▸ Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (hsr (Set.mem_range_self i))), (hcup_seq s hsc.1 fun _ _ hij ↦
        hmono _ (hsr (Set.mem_range_self _)) _ (hsr (Set.mem_range_self _)) (hsc.1 hij)).mpr hsc⟩

private lemma isPlanarGeneric_and_isCupCapFree_image_planarRotate
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2)))) (θ : ℝ)
    (hmono : ∀ u ∈ P, ∀ v ∈ P, u 0 < v 0 → planarRotate θ u 0 < planarRotate θ v 0)
    (k l : ℕ) :
    IsPlanarGeneric ((P.image (planarRotate θ) : Finset _) : Set _) ∧
      (IsCupCapFree ((P.image (planarRotate θ) : Finset _) : Set _) k l ↔
        IsCupCapFree (P : Set _) k l) := by
  classical
  have hgen' : IsPlanarGeneric ((P.image (planarRotate θ) : Finset _) : Set _) := by
    rw [Finset.coe_image, isPlanarGeneric_iff, inAffineGeneralPosition_image_planarRotate_iff]
    refine ⟨hP.inAffineGeneralPosition, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h0; by_contra huv
    rcases lt_or_gt_of_ne (hP.fst_ne hu hv (fun h ↦ huv (congrArg _ h))) with hlt | hlt
    exacts [(hmono u hu v hv hlt).ne h0, (hmono v hv u hu hlt).ne h0.symm]
  have hcap_iff : HasCap ((P.image (planarRotate θ) : Finset _) : Set _) l ↔
      HasCap (P : Set _) l := by
    rw [← hasCup_image_planarReflectY_iff (S := ↑(P.image (planarRotate θ))),
      ← hasCup_image_planarReflectY_iff (S := ↑P)]
    have hP_refl : IsPlanarGeneric (((P.image planarReflectY : Finset _) : Set _)) := by
      rw [Finset.coe_image, isPlanarGeneric_image_planarReflectY]; exact hP
    have himg : planarReflectY '' ((P.image (planarRotate θ) : Finset _) : Set _) =
        (((P.image planarReflectY).image (planarRotate (-θ)) : Finset _) : Set _) := by
      ext z; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨p, hp, h1⟩, h2⟩ ↦ ⟨planarReflectY p, ⟨p, hp, rfl⟩,
          by rw [← h2, ← h1, planarReflectY_planarRotate]⟩,
        fun ⟨_, ⟨p, hp, h1⟩, h2⟩ ↦ ⟨planarRotate θ p, ⟨p, hp, rfl⟩,
          by rw [← h2, ← h1, planarReflectY_planarRotate]⟩⟩
    have hmono' : ∀ u ∈ P.image planarReflectY, ∀ v ∈ P.image planarReflectY,
        u 0 < v 0 → planarRotate (-θ) u 0 < planarRotate (-θ) v 0 := fun _ hu _ hv hlt ↦ by
      rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
      simpa only [← planarReflectY_planarRotate, planarReflectY_apply_zero] using
        hmono u₀ hu₀ v₀ hv₀ (by simpa [planarReflectY_apply_zero] using hlt)
    rw [himg, hasCup_image_planarRotate_iff hP_refl (-θ) hmono' l, Finset.coe_image]
  refine ⟨hgen', ?_⟩
  rw [isCupCapFree_iff, isCupCapFree_iff, hasCup_image_planarRotate_iff hP θ hmono k, hcap_iff]

private lemma cos_pos_and_le_of_mem_Ioo {φ θ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hθ : θ ∈ Set.Ioo (-φ) φ) : 0 < Real.cos φ ∧ Real.cos φ ≤ Real.cos θ :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, hφpi⟩, by
    rw [← Real.cos_abs θ]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
      (by linarith [Real.pi_pos]) (abs_lt.mpr hθ).le⟩

private lemma exists_delta_order_bound {P₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hvery : IsVeryGeneric (P₀ : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2) :
    let U₀ := (P₀.finite_toSet.union (finite_spannedLineIntersections P₀.finite_toSet)).toFinset
    ∃ δ₁ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, ∀ θ ∈ Set.Ioo (-φ) φ, ∀ u ∈ U₀, ∀ v ∈ U₀, u ≠ v →
      (Real.cos φ / 2) * |v 0 - u 0| <
        |planarRotate θ (planarAnisoScale 1 δ v) 0 -
          planarRotate θ (planarAnisoScale 1 δ u) 0| ∧
      (u 0 < v 0 → planarRotate θ (planarAnisoScale 1 δ u) 0 <
          planarRotate θ (planarAnisoScale 1 δ v) 0) ∧
      0 < (planarRotate θ (planarAnisoScale 1 δ v) 0 -
          planarRotate θ (planarAnisoScale 1 δ u) 0) * (v 0 - u 0) := by
  classical
  have hU₀_fin : ((P₀ : Set _) ∪ spannedLineIntersections (P₀ : Set _)).Finite :=
    P₀.finite_toSet.union (finite_spannedLineIntersections P₀.finite_toSet)
  let U₀ := hU₀_fin.toFinset
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφpi⟩
  let B : Finset ℝ := insert 1 (U₀.offDiag.image
    (fun uv ↦ (Real.cos φ / 2) * |uv.2 0 - uv.1 0| / (|uv.2 1 - uv.1 1| + 1)))
  let δ₁ : ℝ := B.min' (Finset.insert_nonempty 1 _)
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_offDiag] at hr
    rcases hr with rfl | ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    · norm_num
    · have h0ne : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ huv ((isVeryGeneric_iff.mp hvery).2
        (hU₀_fin.mem_toFinset.mp hu) (hU₀_fin.mem_toFinset.mp hv) h.symm)
      exact div_pos (mul_pos (half_pos hcos_pos) (abs_pos.mpr h0ne)) (by positivity)
  refine ⟨δ₁, hδ₁_pos, fun δ hδ θ hθ u hu v hv huv ↦ ?_⟩
  have hcos_le : Real.cos φ ≤ Real.cos θ := (cos_pos_and_le_of_mem_Ioo hφ0 hφpi hθ).2
  have hdir : ∀ x ∈ U₀, ∀ y ∈ U₀, x 0 < y 0 → (Real.cos φ / 2) * (y 0 - x 0) <
      planarRotate θ (planarAnisoScale 1 δ y) 0 -
        planarRotate θ (planarAnisoScale 1 δ x) 0 := fun x hx y hy hlt ↦ by
    have hpos : 0 < y 0 - x 0 := sub_pos.mpr hlt
    have hmem := Finset.min'_le B _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, fun h ↦ hpos.ne' (sub_eq_zero.mpr
        (congrArg (fun z ↦ z 0) h.symm))⟩, rfl⟩))
    have hbnd : δ * |y 1 - x 1| < (Real.cos φ / 2) * (y 0 - x 0) := by
      rw [← abs_of_pos hpos]
      nlinarith [(lt_div_iff₀ (by positivity : 0 < |y 1 - x 1| + 1)).mp
        (lt_of_lt_of_le hδ.2 hmem), hδ.1]
    have hsin : |δ * Real.sin θ * (y 1 - x 1)| ≤ δ * |y 1 - x 1| := by
      rw [abs_mul, abs_mul, abs_of_pos hδ.1]; exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hδ.1.le (Real.abs_sin_le_one θ)) (abs_nonneg _)
    have hdiff : planarRotate θ (planarAnisoScale 1 δ y) 0 -
        planarRotate θ (planarAnisoScale 1 δ x) 0 =
        Real.cos θ * (y 0 - x 0) - δ * Real.sin θ * (y 1 - x 1) := by
      simp only [planarRotate_apply_zero, planarAnisoScale_apply_zero, planarAnisoScale_apply_one]
      ring
    have := mul_le_mul_of_nonneg_right hcos_le hpos.le; linarith [(abs_le.mp hsin).2]
  rcases lt_or_gt_of_ne (fun h ↦ huv ((isVeryGeneric_iff.mp hvery).2
      (hU₀_fin.mem_toFinset.mp hu) (hU₀_fin.mem_toFinset.mp hv) h)) with hlt | hlt
  · have hlt' := hdir u hu v hv hlt
    have hpos := lt_trans (mul_pos (half_pos hcos_pos) (sub_pos.mpr hlt)) hlt'
    exact ⟨by rwa [abs_of_pos (sub_pos.mpr hlt), abs_of_pos hpos],
      fun _ ↦ sub_pos.mp hpos, mul_pos hpos (sub_pos.mpr hlt)⟩
  · have hlt' := hdir v hv u hu hlt
    have hpos := lt_trans (mul_pos (half_pos hcos_pos) (sub_pos.mpr hlt)) hlt'
    exact ⟨by rwa [abs_sub_comm, abs_sub_comm (planarRotate θ (planarAnisoScale 1 δ v) 0),
        abs_of_pos (sub_pos.mpr hlt), abs_of_pos hpos],
      fun h ↦ absurd (h.trans hlt) (lt_irrefl _),
      mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hlt)⟩

private lemma exists_delta_cone_bound {P₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP₀ : IsPlanarGeneric (P₀ : Set (EuclideanSpace ℝ (Fin 2))))
    {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2) {g₀ : ℝ} (hg₀ : 0 < g₀) :
    ∃ δ₂ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₂, ∀ θ ∈ Set.Ioo (-φ) φ,
      ∀ a ∈ P₀, ∀ b ∈ P₀, a ≠ b → ∀ p ∈ P₀,
        ∀ z ∈ line[ℝ, planarRotate θ (planarAnisoScale 1 δ a),
          planarRotate θ (planarAnisoScale 1 δ b)],
          (z 0 - planarRotate θ (planarAnisoScale 1 δ p) 0) *
            planarRotate (-θ) (z - planarRotate θ (planarAnisoScale 1 δ p)) 0 ≤ 0 →
          |z 0 - planarRotate θ (planarAnisoScale 1 δ p) 0| < (Real.cos φ / 4) * g₀ := by
  classical
  let cφ : ℝ := Real.cos φ
  have hcos_pos : 0 < cφ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφpi⟩
  let Cval : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ := fun p a b ↦ |a 1 + planarSlope a b * (p 0 - a 0) - p 1|
  let B : Finset ℝ := insert 1
    (P₀.offDiag.image (fun uv ↦ (cφ / 2) / (|planarSlope uv.1 uv.2| + 1)) ∪
     (P₀ ×ˢ P₀.offDiag).image
      (fun q ↦ ((cφ / 4) * g₀) / (2 * Cval q.1 q.2.1 q.2.2 / cφ + 2 * Cval q.1 q.2.1 q.2.2 + 1)))
  let δ₂ : ℝ := B.min' (Finset.insert_nonempty 1 _)
  have hδ₂_pos : 0 < δ₂ := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    simp only [B, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag,
      Finset.mem_product] at hr
    rcases hr with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    exacts [by norm_num, div_pos (half_pos hcos_pos) (by positivity),
      div_pos (mul_pos (by positivity) hg₀) (by positivity)]
  refine ⟨δ₂, hδ₂_pos, fun δ hδ θ hθ a ha b hb hab p hp z hz hcone ↦ ?_⟩
  have hlt_B : ∀ r ∈ B, δ < r := fun r hr ↦ lt_of_lt_of_le hδ.2 (Finset.min'_le B r hr)
  have hcos_le : cφ ≤ Real.cos θ := (cos_pos_and_le_of_mem_Ioo hφ0 hφpi hθ).2
  have hd₂ : δ * |planarSlope a b| < cφ / 2 := by
    have hmem := hlt_B _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩)))
    nlinarith [(lt_div_iff₀ (by positivity : 0 < |planarSlope a b| + 1)).mp hmem, hδ.1]
  let e := (vertScaleAffineEquiv δ hδ.1.ne').trans (planarRotateAffineEquiv θ)
  have he : ∀ u, e u = planarRotate θ (planarAnisoScale 1 δ u) := fun u ↦ by simp [e]
  let v := e.symm z; let w := planarRotate (-θ) z
  have hwv : w = planarAnisoScale 1 δ v := by
    have hzv : z = planarRotate θ (planarAnisoScale 1 δ v) := by
      rw [← he v]; exact (e.apply_symm_apply z).symm
    simp [w, hzv]
  have hv_line : v ∈ line[ℝ, a, b] := by
    have hm : v ∈ AffineSubspace.map e.symm.toAffineMap line[ℝ, e a, e b] :=
      AffineSubspace.mem_map.mpr ⟨z, by simpa only [he] using hz, rfl⟩
    rw [AffineSubspace.map_span, Set.image_pair] at hm
    simpa [AffineEquiv.coe_toAffineMap] using hm
  have hv_eq := (mem_spannedLine_iff_of_ne (hP₀.fst_ne ha hb hab)).mp hv_line
  let σp := planarAnisoScale 1 δ p; let p' := planarRotate θ σp
  have hwp1_bound : |w 1 - σp 1| ≤
      δ * Cval p a b + δ * |planarSlope a b| * |w 0 - σp 0| := by
    have hwp0 : w 0 - σp 0 = v 0 - p 0 := by simp [hwv, σp]
    have hwp1 : w 1 - σp 1 = δ * (v 1 - p 1) := by
      simp only [hwv, σp, planarAnisoScale_apply_one]; ring
    have hv1 : v 1 - p 1 =
        (a 1 + planarSlope a b * (p 0 - a 0) - p 1) + planarSlope a b * (v 0 - p 0) := by
      rw [hv_eq]; ring
    rw [hwp1, abs_mul, abs_of_pos hδ.1, hv1, hwp0]
    have := abs_add_le (a 1 + planarSlope a b * (p 0 - a 0) - p 1) (planarSlope a b * (v 0 - p 0))
    simp only [Cval, abs_mul] at this ⊢; nlinarith [hδ.1]
  have hz0_diff : z 0 - p' 0 = Real.cos θ * (w 0 - σp 0) - Real.sin θ * (w 1 - σp 1) := by
    have hzw : z = planarRotate θ w := by simp [w]
    simp only [hzw, p', planarRotate_apply_zero]; ring
  have hw0_bound : |w 0 - σp 0| ≤ (2 * Cval p a b / cφ) * δ := by
    by_cases hw0 : w 0 - σp 0 = 0
    · rw [hw0, abs_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hcos_pos.le) hδ.1.le
    · have hcone' : (z 0 - p' 0) * (w 0 - σp 0) ≤ 0 := by
        have heq : planarRotate (-θ) (z - p') 0 = w 0 - σp 0 := by
          simp only [w, σp, p', ← planarRotate_sub, planarRotate_neg_apply, PiLp.sub_apply]
        rwa [← heq]
      have hsq : cφ * |w 0 - σp 0| * |w 0 - σp 0| ≤ |w 1 - σp 1| * |w 0 - σp 0| := by
        have h1 : Real.cos θ * (w 0 - σp 0) ^ 2 ≤ Real.sin θ * (w 0 - σp 0) * (w 1 - σp 1) := by
          linarith [show Real.cos θ * (w 0 - σp 0) ^ 2 -
            Real.sin θ * (w 0 - σp 0) * (w 1 - σp 1) = (z 0 - p' 0) * (w 0 - σp 0) by
              rw [hz0_diff]; ring]
        have h2 : Real.sin θ * (w 0 - σp 0) * (w 1 - σp 1) ≤ |w 1 - σp 1| * |w 0 - σp 0| :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_mul, mul_comm |w 1 - σp 1|]; exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)) (abs_nonneg _))
        have h3 : cφ * |w 0 - σp 0| ^ 2 ≤ Real.cos θ * (w 0 - σp 0) ^ 2 := by
          rw [← sq_abs (w 0 - σp 0)]; exact mul_le_mul_of_nonneg_right hcos_le (sq_nonneg _)
        rw [sq] at h3; linarith
      have hcos_abs := le_of_mul_le_mul_right hsq (abs_pos.mpr hw0)
      calc |w 0 - σp 0| = ((cφ / 2) * |w 0 - σp 0|) * (2 / cφ) := by field_simp [hcos_pos.ne']
        _ ≤ (δ * Cval p a b) * (2 / cφ) := mul_le_mul_of_nonneg_right
            (by nlinarith [hwp1_bound, abs_nonneg (w 0 - σp 0)]) (by positivity)
        _ = (2 * Cval p a b / cφ) * δ := by ring
  have hw1_bound' : |w 1 - σp 1| ≤ 2 * δ * Cval p a b := by
    have := mul_le_mul hd₂.le hw0_bound (abs_nonneg _) (by positivity)
    have : (cφ / 2) * ((2 * Cval p a b / cφ) * δ) = δ * Cval p a b := by field_simp [hcos_pos.ne']
    linarith [hwp1_bound]
  let M : ℝ := 2 * Cval p a b / cφ + 2 * Cval p a b
  have hz_abs : |z 0 - p' 0| ≤ M * δ := by
    have htri := abs_sub (Real.cos θ * (w 0 - σp 0)) (Real.sin θ * (w 1 - σp 1))
    rw [← hz0_diff, abs_mul, abs_mul] at htri
    have := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg (w 0 - σp 0))
    have := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg (w 1 - σp 1))
    dsimp [M]; linarith
  have hlt3 := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp (hlt_B _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, a, b),
      Finset.mem_product.mpr ⟨hp, Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩, rfl⟩))))
  rw [mul_comm] at hz_abs; linarith [mul_lt_mul_of_pos_left (lt_add_one M) hδ.1]

private lemma continuous_finset_inf' {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ S.inf' hS (fun a ↦ f a x)) := by
  classical
  induction S using Finset.induction with
  | empty => simp at hS
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · simp_rw [Finset.inf'_insert hs]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sup' {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ S.sup' hS (fun a ↦ f a x)) := by
  classical
  induction S using Finset.induction with
  | empty => simp at hS
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · simp_rw [Finset.sup'_insert hs]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma exists_first_eq_and_approx_left {U L : ℝ → ℝ} (hU : Continuous U)
    (hL : Continuous L) {x₀ x₁ : ℝ} (hlt : x₀ < x₁) (h0 : L x₀ < U x₀) (h1 : U x₁ ≤ L x₁) :
    ∃ x_star ∈ Set.Ioc x₀ x₁, U x_star = L x_star ∧
      ∀ r : ℝ, 0 < r → ∃ x ∈ Set.Ioo x₀ x_star, L x < U x ∧ |x - x_star| < r / 2 ∧
        |U x - U x_star| < r / 2 ∧ |L x - L x_star| < r / 2 := by
  let S : Set ℝ := {x ∈ Set.Icc x₀ x₁ | U x ≤ L x}
  have hS_bdd : BddBelow S := ⟨x₀, fun _ hx ↦ hx.1.1⟩
  let x_star : ℝ := sInf S
  have hx_mem : x_star ∈ S :=
    (isClosed_Icc.inter (isClosed_le hU hL)).csInf_mem ⟨x₁, ⟨hlt.le, le_rfl⟩, h1⟩ hS_bdd
  have hx_gt : x₀ < x_star := lt_of_le_of_ne hx_mem.1.1 (fun h ↦ by linarith [h ▸ hx_mem.2])
  have h_gt_on : ∀ x ∈ Set.Ico x₀ x_star, L x < U x := fun x hx ↦ by_contra fun hle ↦ by
    push Not at hle; exact hx.2.not_ge (csInf_le hS_bdd ⟨⟨hx.1, hx.2.le.trans hx_mem.1.2⟩, hle⟩)
  have h_eq : U x_star = L x_star := by
    refine le_antisymm hx_mem.2 (le_of_not_gt fun hlt_UL ↦ ?_)
    obtain ⟨δ, _, hδU⟩ := Metric.continuousAt_iff.mp (hL.sub hU).continuousAt
      ((L x_star - U x_star) / 2) (by linarith)
    let y : ℝ := max x₀ (x_star - δ / 2)
    have hy_lt : y < x_star := max_lt hx_gt (by linarith)
    have hy_dist : dist y x_star < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right x₀ (x_star - δ / 2)], by linarith⟩
    have hy_mem : U y ≤ L y := by
      have := (abs_lt.mp (by simpa [Real.dist_eq] using hδU hy_dist)).1; linarith
    exact hy_lt.not_ge (csInf_le hS_bdd ⟨⟨le_max_left _ _, hy_lt.le.trans hx_mem.1.2⟩, hy_mem⟩)
  refine ⟨x_star, ⟨hx_gt, hx_mem.1.2⟩, h_eq, fun r hr ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hUδ⟩ := Metric.continuousAt_iff.mp hU.continuousAt (r / 2) (half_pos hr)
  obtain ⟨δ₂, hδ₂, hLδ⟩ := Metric.continuousAt_iff.mp hL.continuousAt (r / 2) (half_pos hr)
  let m : ℝ := min (r / 2) (min δ₁ δ₂)
  have hm_pos : 0 < m := lt_min (half_pos hr) (lt_min hδ₁ hδ₂)
  let η : ℝ := min (x_star - x₀) m / 2
  have hη_pos : 0 < η := half_pos (lt_min (sub_pos.mpr hx_gt) hm_pos)
  let x : ℝ := x_star - η
  have hx_gt0 : x₀ < x := by dsimp [x, η]; linarith [min_le_left (x_star - x₀) m]
  have hdist : dist x x_star < m := by
    have : η ≤ m / 2 := by dsimp [η]; linarith [min_le_right (x_star - x₀) m]
    rw [Real.dist_eq, show x - x_star = -η by ring, abs_neg, abs_of_pos hη_pos]; linarith
  refine ⟨x, ⟨hx_gt0, by dsimp [x]; linarith⟩, h_gt_on x ⟨hx_gt0.le, by dsimp [x]; linarith⟩,
    by rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _),
    by simpa [Real.dist_eq] using
      hUδ (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))),
    by simpa [Real.dist_eq] using
      hLδ (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))⟩

private lemma exists_first_eq_and_approx {U L : ℝ → ℝ} (hU : Continuous U)
    (hL : Continuous L) {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) (h0 : L x₀ < U x₀) (h1 : U x₁ ≤ L x₁) :
    ∃ x_star ∈ Set.uIcc x₀ x₁, U x_star = L x_star ∧
      ∀ r : ℝ, 0 < r → ∃ x ∈ Set.uIcc x₀ x₁, L x < U x ∧ |x - x_star| < r / 2 ∧
        |U x - U x_star| < r / 2 ∧ |L x - L x_star| < r / 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x_star, hx_mem, heq, happrox⟩ := exists_first_eq_and_approx_left hU hL hlt h0 h1
    refine ⟨x_star, Set.Icc_subset_uIcc ⟨hx_mem.1.le, hx_mem.2⟩, heq, fun r hr ↦ ?_⟩
    obtain ⟨x, hx, hLU, hx1, hx2, hx3⟩ := happrox r hr
    exact ⟨x, Set.Icc_subset_uIcc ⟨hx.1.le, hx.2.le.trans hx_mem.2⟩, hLU, hx1, hx2, hx3⟩
  · obtain ⟨t_star, ht_mem, heq, happrox⟩ := exists_first_eq_and_approx_left
      (hU.comp continuous_neg) (hL.comp continuous_neg) (neg_lt_neg hlt)
      (by simpa using h0) (by simpa using h1)
    refine ⟨-t_star, Set.uIcc_comm x₀ x₁ ▸ Set.Icc_subset_uIcc
      ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩, heq, fun r hr ↦ ?_⟩
    obtain ⟨t, ht, hLU, ht1, ht2, ht3⟩ := happrox r hr
    exact ⟨-t, Set.uIcc_comm x₀ x₁ ▸ Set.Icc_subset_uIcc
      ⟨by linarith [ht.2, ht_mem.2], by linarith [ht.1]⟩, hLU,
      by rwa [show -t - -t_star = -(t - t_star) by ring, abs_neg], ht2, ht3⟩

private lemma two_le_card_interval_partition {P' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP' : IsPlanarGeneric (P' : Set (EuclideanSpace ℝ (Fin 2))))
    (hcard : 2 ≤ P'.card) {p_plus : EuclideanSpace ℝ (Fin 2)} (hpP' : p_plus ∉ P')
    (hp_gen : IsPlanarGeneric (insert p_plus (P' : Set (EuclideanSpace ℝ (Fin 2)))))
    {min_gap : ℝ} (hgap_pos : 0 < min_gap)
    (hgap_le : ∀ a ∈ P', ∀ b ∈ P', a ≠ b → min_gap ≤ |b 0 - a 0|) :
    ∃ I : Set ℝ, ∃ x_good : ℝ,
      p_plus 0 ∈ I ∧ x_good ∈ I ∧ Set.uIcc (p_plus 0) x_good ⊆ I ∧ (∀ p' ∈ P', p' 0 ∉ I) ∧
      (∀ x ∈ I, ∀ p' ∈ P', (x < p' 0 ↔ p_plus 0 < p' 0) ∧ (p' 0 < x ↔ p' 0 < p_plus 0)) ∧
      (∀ p' ∈ P', min_gap / 2 ≤ |x_good - p' 0|) := by
  classical
  obtain ⟨s, hs_range, hs_mono⟩ := exists_strictMono_fst_range_eq P' hP'
  have hs_mem : ∀ i : Fin P'.card, s i ∈ P' := fun i ↦
    Finset.mem_coe.mp (hs_range ▸ Set.mem_range_self i)
  have hmem_s : ∀ p' ∈ P', ∃ i : Fin P'.card, s i = p' := fun p' hp' ↦
    Set.mem_range.mp (hs_range.symm ▸ Finset.mem_coe.mpr hp')
  have hp_ne : ∀ i : Fin P'.card, p_plus 0 ≠ s i 0 := fun i ↦ hp_gen.fst_ne
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (hs_mem i)) (fun h ↦ hpP' (h ▸ hs_mem i))
  have hfinish : ∀ (I : Set ℝ) (xg : ℝ), I.OrdConnected → p_plus 0 ∈ I → xg ∈ I →
      (∀ p' ∈ P', p' 0 ∉ I) → (∀ p' ∈ P', min_gap / 2 ≤ |xg - p' 0|) →
      ∃ I : Set ℝ, ∃ x_good : ℝ, p_plus 0 ∈ I ∧ x_good ∈ I ∧ Set.uIcc (p_plus 0) x_good ⊆ I ∧
        (∀ p' ∈ P', p' 0 ∉ I) ∧
        (∀ x ∈ I, ∀ p' ∈ P', (x < p' 0 ↔ p_plus 0 < p' 0) ∧ (p' 0 < x ↔ p' 0 < p_plus 0)) ∧
        (∀ p' ∈ P', min_gap / 2 ≤ |x_good - p' 0|) := fun I xg hI hpI hxg hnot hgap ↦
    ⟨I, xg, hpI, hxg, hI.uIcc_subset hpI hxg, hnot, fun x hx p' hp' ↦
      ⟨⟨fun hxp ↦ by_contra fun h ↦ hnot p' hp' (hI.out hx hpI ⟨hxp.le, not_lt.mp h⟩),
        fun hpp ↦ by_contra fun h ↦ hnot p' hp' (hI.out hpI hx ⟨hpp.le, not_lt.mp h⟩)⟩,
       ⟨fun hpx ↦ by_contra fun h ↦ hnot p' hp' (hI.out hpI hx ⟨not_lt.mp h, hpx.le⟩),
        fun hpp ↦ by_contra fun h ↦ hnot p' hp' (hI.out hx hpI ⟨not_lt.mp h, hpp.le⟩)⟩⟩, hgap⟩
  let i0 : Fin P'.card := ⟨0, by omega⟩; let ilast : Fin P'.card := ⟨P'.card - 1, by omega⟩
  by_cases hL : p_plus 0 < s i0 0
  · let xg : ℝ := min (p_plus 0 - 1) (s i0 0 - min_gap / 2)
    refine hfinish (Set.Iio (s i0 0)) xg Set.ordConnected_Iio hL
      (min_lt_iff.mpr (Or.inr (by linarith))) (fun p' hp' hI ↦ let ⟨i, hi⟩ := hmem_s p' hp'
        hI.not_ge (hi ▸ hs_mono.monotone (Nat.zero_le i.1))) fun p' hp' ↦ ?_
    obtain ⟨i, rfl⟩ := hmem_s p' hp'
    have hle : s i0 0 ≤ s i 0 := hs_mono.monotone (Nat.zero_le i.1)
    have hxg : xg ≤ s i0 0 - min_gap / 2 := min_le_right _ _
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · by_cases hR : s ilast 0 < p_plus 0
    · let xg : ℝ := max (p_plus 0 + 1) (s ilast 0 + min_gap / 2)
      refine hfinish (Set.Ioi (s ilast 0)) xg Set.ordConnected_Ioi hR
        (lt_max_iff.mpr (Or.inr (by linarith))) (fun p' hp' hI ↦ let ⟨i, hi⟩ := hmem_s p' hp'
          hI.not_ge (hi ▸ hs_mono.monotone (Nat.le_sub_one_of_lt i.2))) fun p' hp' ↦ ?_
      obtain ⟨i, rfl⟩ := hmem_s p' hp'
      have hle : s i 0 ≤ s ilast 0 := hs_mono.monotone (Nat.le_sub_one_of_lt i.2)
      have hxg : s ilast 0 + min_gap / 2 ≤ xg := le_max_right _ _
      rw [abs_of_nonneg (by linarith)]; linarith
    · let leftIdx := Finset.univ.filter (fun i : Fin P'.card ↦ s i 0 < p_plus 0)
      have hi0_mem : i0 ∈ leftIdx := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hL) (hp_ne i0).symm⟩
      let k := leftIdx.max' ⟨i0, hi0_mem⟩
      have hk_mem : s k 0 < p_plus 0 :=
        (Finset.mem_filter.mp (Finset.max'_mem leftIdx ⟨i0, hi0_mem⟩)).2
      have hk_lt_last : k < ilast :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt k.2) (fun heq ↦ hR (heq ▸ hk_mem))
      let k1 : Fin P'.card := ⟨k.1 + 1, by omega⟩
      have hk1_gt : p_plus 0 < s k1 0 := by_contra fun hle ↦
        (by simp [Fin.le_def, k1] : ¬ k1 ≤ k) (Finset.le_max' leftIdx k1 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hle) (hp_ne k1).symm⟩))
      have hk_lt : s k 0 < s k1 0 := hk_mem.trans hk1_gt
      have hgap_k : min_gap ≤ s k1 0 - s k 0 := by
        simpa only [abs_of_pos (sub_pos.mpr hk_lt)] using hgap_le (s k) (hs_mem k)
          (s k1) (hs_mem k1) (fun h ↦ hk_lt.ne (congrArg (fun z ↦ z 0) h))
      let xg : ℝ := (s k 0 + s k1 0) / 2
      refine hfinish (Set.Ioo (s k 0) (s k1 0)) xg Set.ordConnected_Ioo ⟨hk_mem, hk1_gt⟩
        ⟨by dsimp [xg]; linarith, by dsimp [xg]; linarith⟩ (fun p' hp' hI ↦ ?_) fun p' hp' ↦ ?_
      · obtain ⟨i, rfl⟩ := hmem_s p' hp'; rcases le_or_gt i k with hik | hki
        exacts [hI.1.not_ge (hs_mono.monotone hik),
          hI.2.not_ge (hs_mono.monotone (Fin.le_def.mpr hki))]
      · obtain ⟨i, rfl⟩ := hmem_s p' hp'; rcases le_or_gt i k with hik | hki
        · have hle : s i 0 ≤ s k 0 := hs_mono.monotone hik
          dsimp [xg]; rw [abs_of_nonneg (by linarith)]; linarith
        · have hle : s k1 0 ≤ s i 0 := hs_mono.monotone (Fin.le_def.mpr hki)
          dsimp [xg]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

private lemma areaForm_cyc_sub (u v w : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (v - u) (w - u) =
      stdPlaneOrientation.areaForm (w - v) (u - v) := by
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring

private lemma strictAboveLine_planarReflectY_iff (a b q : EuclideanSpace ℝ (Fin 2)) :
    StrictAboveLine (planarReflectY a) (planarReflectY b) (planarReflectY q) ↔
      StrictBelowLine a b q := by
  simp only [strictAboveLine_iff, strictBelowLine_iff, planarReflectY_apply_zero,
    planarReflectY_apply_one, planarSlope_planarReflectY]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

private lemma isPlanarGeneric_insert_of_avoid_lines {P' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP' : IsPlanarGeneric (P' : Set (EuclideanSpace ℝ (Fin 2))))
    {q : EuclideanSpace ℝ (Fin 2)} (hq0 : ∀ p' ∈ P', p' 0 ≠ q 0)
    (hq_lines : ∀ a ∈ P', ∀ b ∈ P', a 0 < b 0 → q 1 ≠ a 1 + planarSlope a b * (q 0 - a 0)) :
    q ∉ P' ∧ IsPlanarGeneric (insert q (P' : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨fun h ↦ hq0 q h rfl, ?_, fun x hx y hy h0 ↦ ?_⟩
  · rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
    have h0 : ∀ a ∈ P', ∀ b ∈ P', a 0 < b 0 →
        stdPlaneOrientation.areaForm (b - a) (q - a) ≠ 0 := fun a ha b hb hlt ↦ by
      rcases lt_or_gt_of_ne (hq_lines a ha b hb hlt) with h1 | h1
      exacts [((strictBelowLine_iff_areaForm_neg hlt).mp ⟨hlt.ne, h1⟩).ne,
        ((strictAboveLine_iff_areaForm_pos hlt).mp ⟨hlt.ne, h1⟩).ne']
    have harea_q : ∀ a ∈ P', ∀ b ∈ P', a ≠ b →
        stdPlaneOrientation.areaForm (b - a) (q - a) ≠ 0 := fun a ha b hb hab ↦ by
      rcases lt_or_gt_of_ne (hP'.fst_ne ha hb hab) with hlt | hlt
      · exact h0 a ha b hb hlt
      · rw [areaForm_cyc_sub a b q, stdPlaneOrientation.areaForm_swap, neg_ne_zero]
        exact h0 b hb a ha hlt
    intro x hx y hy z hz hxy hxz hyz
    rcases Set.mem_insert_iff.mp hx with rfl | hxP <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyP <;>
      rcases Set.mem_insert_iff.mp hz with rfl | hzP <;> try exact absurd rfl ‹_›
    exacts [by rw [areaForm_cyc_sub]; exact harea_q y hyP z hzP hyz,
      by rw [stdPlaneOrientation.areaForm_swap, neg_ne_zero]; exact harea_q x hxP z hzP hxz,
      harea_q x hxP y hyP hxy, hP'.areaForm_ne_zero hxP hyP hzP hxy hxz hyz]
  · rcases Set.mem_insert_iff.mp hx with rfl | hxP <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyP
    exacts [rfl, absurd h0.symm (hq0 y hyP), absurd h0 (hq0 x hxP), hP'.2 hxP hyP h0]

private lemma isCup_insert_replace {P' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP' : IsPlanarGeneric (P' : Set (EuclideanSpace ℝ (Fin 2))))
    {q_plus p_plus : EuclideanSpace ℝ (Fin 2)} (hqP' : q_plus ∉ P') (hpP' : p_plus ∉ P')
    (hq_gen : IsPlanarGeneric (insert q_plus (P' : Set (EuclideanSpace ℝ (Fin 2)))))
    (hp_gen : IsPlanarGeneric (insert p_plus (P' : Set (EuclideanSpace ℝ (Fin 2)))))
    (hx_ord : ∀ p' ∈ P', (q_plus 0 < p' 0 ↔ p_plus 0 < p' 0) ∧
      (p' 0 < q_plus 0 ↔ p' 0 < p_plus 0))
    (hside : ∀ a ∈ P', ∀ b ∈ P', a 0 < b 0 →
      (StrictAboveLine a b q_plus ↔ StrictAboveLine a b p_plus))
    (C' : Finset (EuclideanSpace ℝ (Fin 2)))
    (hC'sub : (C' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q_plus (P' : Set _))
    (hqC' : q_plus ∈ C') :
    let C'' := insert p_plus (C'.erase q_plus)
    C''.card = C'.card ∧ (C'' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert p_plus (P' : Set _) ∧
      (IsCup C' → IsCup C'') := by
  classical
  let D := C'.erase q_plus; let C'' := insert p_plus D
  have hDP' : (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P' := fun z hz ↦
    (Set.mem_insert_iff.mp (hC'sub (Finset.mem_erase.mp hz).2)).resolve_left
      (Finset.mem_erase.mp hz).1
  have hcard : C''.card = C'.card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hpP' (hDP' h)), Finset.card_erase_of_mem hqC']
    have := Finset.card_pos.mpr ⟨q_plus, hqC'⟩; omega
  have hC''sub : (C'' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert p_plus (P' : Set _) := fun z hz ↦
    (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ Set.mem_insert _ _)
      (fun h ↦ Set.mem_insert_of_mem _ (hDP' h))
  have harea_eqv : ∀ a ∈ P', ∀ b ∈ P', a ≠ b →
      (0 < stdPlaneOrientation.areaForm (b - a) (q_plus - a) ↔
        0 < stdPlaneOrientation.areaForm (b - a) (p_plus - a)) := fun a ha b hb hab ↦ by
    rcases lt_or_gt_of_ne (hP'.fst_ne ha hb hab) with hlt | hlt
    · simpa only [strictAboveLine_iff_areaForm_pos hlt] using hside a ha b hb hlt
    · have hsw : ∀ u : EuclideanSpace ℝ (Fin 2), stdPlaneOrientation.areaForm (b - a) (u - a) =
          -stdPlaneOrientation.areaForm (a - b) (u - b) := fun u ↦ by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      have hs : 0 < stdPlaneOrientation.areaForm (a - b) (q_plus - b) ↔
          0 < stdPlaneOrientation.areaForm (a - b) (p_plus - b) := by
        simpa only [strictAboveLine_iff_areaForm_pos hlt] using hside b hb a ha hlt
      have hne : ∀ r, r ∉ P' → IsPlanarGeneric (insert r (P' : Set _)) →
          stdPlaneOrientation.areaForm (a - b) (r - b) ≠ 0 := fun r hrP hr_gen ↦ by
        rw [← neg_ne_zero, ← hsw]
        exact hr_gen.areaForm_ne_zero (Set.mem_insert_of_mem _ ha) (Set.mem_insert_of_mem _ hb)
          (Set.mem_insert _ _) hab (fun h ↦ hrP (h ▸ ha)) (fun h ↦ hrP (h ▸ hb))
      rw [hsw q_plus, hsw p_plus, Left.neg_pos_iff, Left.neg_pos_iff]
      exact ⟨fun hn ↦ (lt_or_gt_of_ne (hne p_plus hpP' hp_gen)).resolve_right fun hp ↦
          hn.not_gt (hs.mpr hp),
        fun hn ↦ (lt_or_gt_of_ne (hne q_plus hqP' hq_gen)).resolve_right fun hp ↦
          hn.not_gt (hs.mp hp)⟩
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ if z = q_plus then p_plus else z
  have htriple : ∀ x ∈ C', ∀ y ∈ C', ∀ z ∈ C', x ≠ y → x ≠ z → y ≠ z →
      (0 < stdPlaneOrientation.areaForm (y - x) (z - x) ↔
        0 < stdPlaneOrientation.areaForm (f y - f x) (f z - f x)) := by
    intro x hx y hy z hz hxy hxz hyz
    have hP : ∀ u ∈ C', u ≠ q_plus → u ∈ P' := fun u hu h ↦
      (Set.mem_insert_iff.mp (hC'sub hu)).resolve_left h
    rcases eq_or_ne x q_plus with rfl | hxq
    · simp only [f, ↓reduceIte, hxy.symm, hxz.symm]
      rw [areaForm_cyc_sub x y z, areaForm_cyc_sub p_plus y z]
      exact harea_eqv y (hP y hy hxy.symm) z (hP z hz hxz.symm) hyz
    · rcases eq_or_ne y q_plus with rfl | hyq
      · simp only [f, hxq, ↓reduceIte, hyz.symm]
        rw [areaForm_cyc_sub x y z, areaForm_cyc_sub y z x,
          areaForm_cyc_sub x p_plus z, areaForm_cyc_sub p_plus z x]
        exact harea_eqv z (hP z hz hyz.symm) x (hP x hx hxq) hxz.symm
      · rcases eq_or_ne z q_plus with rfl | hzq
        · simp only [f, hxq, hyq, ↓reduceIte]
          exact harea_eqv x (hP x hx hxq) y (hP y hy hyq) hxy
        · simp only [f, hxq, hyq, hzq, ↓reduceIte]
  refine ⟨hcard, hC''sub, fun hcup ↦ ?_⟩
  rcases isCup_iff.mp hcup with ⟨s, hsr, hscup⟩
  let s' := f ∘ s ∘ Fin.cast hcard
  have hmem_of : ∀ m, s m ∈ C' := fun m ↦ Finset.mem_coe.mp (hsr ▸ Set.mem_range_self m)
  have hr : Set.range s' = (C'' : Set _) := by
    ext z; simp only [s', Set.mem_range, Function.comp_apply, Finset.mem_coe, C'', D]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ ?_, fun hz ↦ ?_⟩
    · by_cases hiq : s (Fin.cast hcard i) = q_plus
      · simp [f, hiq]
      · simp only [f, hiq, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hiq, hmem_of _⟩)
    · rcases Finset.mem_insert.mp hz with rfl | hzD
      · rcases (hsr.symm ▸ hqC' : q_plus ∈ Set.range s) with ⟨i, hi⟩
        exact ⟨Fin.cast hcard.symm i, by simp [f, hi]⟩
      · have hm := Finset.mem_erase.mp hzD
        rcases (hsr.symm ▸ hm.2 : z ∈ Set.range s) with ⟨i, hi⟩
        exact ⟨Fin.cast hcard.symm i, by simp [f, hi, hm.1]⟩
  have hm : StrictMono (fun i ↦ s' i 0) := fun i j hij ↦ by
    let i' := Fin.cast hcard i; let j' := Fin.cast hcard j
    have hij' : i' < j' := hij
    have hne : s i' ≠ s j' := fun h ↦ (hscup.1 hij').ne (congrArg (fun z ↦ z 0) h)
    by_cases hi : s i' = q_plus
    · have hj : s j' ≠ q_plus := fun h ↦ hne (hi.trans h.symm)
      have hjP' := (Set.mem_insert_iff.mp (hC'sub (hmem_of j'))).resolve_left hj
      simpa [s', f, hi, hj, i', j'] using
        (hx_ord (s j') hjP').1.mp (by simpa [hi] using hscup.1 hij')
    · by_cases hj : s j' = q_plus
      · have hiP' := (Set.mem_insert_iff.mp (hC'sub (hmem_of i'))).resolve_left hi
        simpa [s', f, hi, hj, i', j'] using
          (hx_ord (s i') hiP').2.mp (by simpa [hj] using hscup.1 hij')
      · simpa [s', f, hi, hj, i', j'] using hscup.1 hij'
  refine isCup_iff.mpr ⟨s', hr, hm, fun i hi ↦ ?_⟩
  have hi' : i + 2 < C'.card := hcard ▸ hi
  have ha01 := hscup.1 (show Fin.cast hcard ⟨i, by omega⟩ <
    Fin.cast hcard ⟨i + 1, by omega⟩ from by simp only [Fin.lt_def, Fin.val_cast]; omega)
  have ha12 := hscup.1 (show Fin.cast hcard ⟨i + 1, by omega⟩ <
    Fin.cast hcard ⟨i + 2, hi⟩ from by simp only [Fin.lt_def, Fin.val_cast]; omega)
  have heq_pos := htriple _ (hmem_of _) _ (hmem_of _) _ (hmem_of _)
    (fun h ↦ ha01.ne (congrArg (fun z ↦ z 0) h))
    (fun h ↦ (ha01.trans ha12).ne (congrArg (fun z ↦ z 0) h))
    (fun h ↦ ha12.ne (congrArg (fun z ↦ z 0) h))
  exact (areaForm_pos_iff_planarSlope_lt (hm (by simp [Fin.lt_def]))
    (hm (by simp [Fin.lt_def]))).mp (heq_pos.mp
    ((areaForm_pos_iff_planarSlope_lt ha01 ha12).mpr (hscup.2 i hi')))

private lemma isCup_and_isCap_insert_replace {P' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP' : IsPlanarGeneric (P' : Set (EuclideanSpace ℝ (Fin 2))))
    {q_plus p_plus : EuclideanSpace ℝ (Fin 2)} (hqP' : q_plus ∉ P') (hpP' : p_plus ∉ P')
    (hq_gen : IsPlanarGeneric (insert q_plus (P' : Set (EuclideanSpace ℝ (Fin 2)))))
    (hp_gen : IsPlanarGeneric (insert p_plus (P' : Set (EuclideanSpace ℝ (Fin 2)))))
    (hx_ord : ∀ p' ∈ P', (q_plus 0 < p' 0 ↔ p_plus 0 < p' 0) ∧
      (p' 0 < q_plus 0 ↔ p' 0 < p_plus 0))
    (hside : ∀ a ∈ P', ∀ b ∈ P', a 0 < b 0 →
      (StrictAboveLine a b q_plus ↔ StrictAboveLine a b p_plus))
    (C' : Finset (EuclideanSpace ℝ (Fin 2)))
    (hC'sub : (C' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q_plus (P' : Set _))
    (hqC' : q_plus ∈ C') :
    let C'' := insert p_plus (C'.erase q_plus)
    C''.card = C'.card ∧ (C'' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert p_plus (P' : Set _) ∧
      (IsCup C' → IsCup C'') ∧ (IsCap C' → IsCap C'') := by
  classical
  obtain ⟨hcard, hsub, hcup⟩ :=
    isCup_insert_replace hP' hqP' hpP' hq_gen hp_gen hx_ord hside C' hC'sub hqC'
  refine ⟨hcard, hsub, hcup, fun hcap ↦ ?_⟩
  have hinj := planarReflectY_injective
  have hside_r : ∀ a' ∈ P'.image planarReflectY, ∀ b' ∈ P'.image planarReflectY, a' 0 < b' 0 →
      (StrictAboveLine a' b' (planarReflectY q_plus) ↔
        StrictAboveLine a' b' (planarReflectY p_plus)) := fun a' ha' b' hb' hab' ↦ by
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    have hab : a 0 < b 0 := by simpa only [planarReflectY_apply_zero] using hab'
    rw [strictAboveLine_planarReflectY_iff, strictAboveLine_planarReflectY_iff,
      strictBelowLine_iff_areaForm_neg hab, strictBelowLine_iff_areaForm_neg hab]
    have hneq : ∀ r, r ∉ P' → IsPlanarGeneric (insert r (P' : Set _)) →
        stdPlaneOrientation.areaForm (b - a) (r - a) ≠ 0 := fun r hrP hr_gen ↦
      hr_gen.areaForm_ne_zero (Set.mem_insert_of_mem _ ha) (Set.mem_insert_of_mem _ hb)
        (Set.mem_insert _ _) (fun h ↦ hab.ne (congrArg (fun z ↦ z 0) h))
        (fun h ↦ hrP (h ▸ ha)) (fun h ↦ hrP (h ▸ hb))
    have hs := hside a ha b hb hab
    rw [strictAboveLine_iff_areaForm_pos hab, strictAboveLine_iff_areaForm_pos hab] at hs
    exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp fun h0 ↦ h.not_gt (hs.mpr h0))
        (hneq p_plus hpP' hp_gen),
      fun h ↦ lt_of_le_of_ne (not_lt.mp fun h0 ↦ h.not_gt (hs.mp h0))
        (hneq q_plus hqP' hq_gen)⟩
  have hcup_r := (isCup_insert_replace (by rw [Finset.coe_image,
      isPlanarGeneric_image_planarReflectY]; exact hP')
    (fun h ↦ let ⟨z, hz, he⟩ := Finset.mem_image.mp h; hqP' (hinj he ▸ hz))
    (fun h ↦ let ⟨z, hz, he⟩ := Finset.mem_image.mp h; hpP' (hinj he ▸ hz))
    (by rw [Finset.coe_image, ← Set.image_insert_eq, isPlanarGeneric_image_planarReflectY]
        exact hq_gen)
    (by rw [Finset.coe_image, ← Set.image_insert_eq, isPlanarGeneric_image_planarReflectY]
        exact hp_gen)
    (fun p' hp' ↦ by rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩; simpa using hx_ord p hp)
    hside_r (C'.image planarReflectY)
    (by simp only [Finset.coe_image, ← Set.image_insert_eq]; exact Set.image_mono hC'sub)
    (Finset.mem_image_of_mem _ hqC')).2.2 ((isCup_image_planarReflectY_iff C').mpr hcap)
  rwa [← Finset.image_erase hinj, ← Finset.image_insert, isCup_image_planarReflectY_iff] at hcup_r

private lemma not_isCupCapFree_of_card_lt_two {k l : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hPsat : IsCupCapSaturated k l P)
    (hcard : P.card < 2) (θ : ℝ) {p_plus : EuclideanSpace ℝ (Fin 2)}
    (hpP' : p_plus ∉ P.image (planarRotate θ))
    (hp_gen : IsPlanarGeneric
      (insert p_plus ((P.image (planarRotate θ) : Finset _) : Set _)))
    (hfree_p : IsCupCapFree
      (insert p_plus ((P.image (planarRotate θ) : Finset _) : Set _)) k l) : False := by
  classical
  have hk1 : k ≤ 1 → False := fun hk ↦ by
    interval_cases k
    exacts [hfree_p.1 ⟨∅, by simp, rfl, isCup_empty⟩,
      hfree_p.1 ⟨{p_plus}, by simp, by simp, isCup_singleton p_plus⟩]
  have hl1 : l ≤ 1 → False := fun hl ↦ by
    interval_cases l
    exacts [hfree_p.2 ⟨∅, by simp, rfl, isCap_empty⟩,
      hfree_p.2 ⟨{p_plus}, by simp, by simp, isCap_singleton p_plus⟩]
  rcases (by omega : P.card = 0 ∨ P.card = 1) with h0 | h1
  · have hPempty : P = ∅ := Finset.card_eq_zero.mp h0
    have hfree_inv := hPsat.not_isCupCapFree_insert (q := planarRotate (-θ) p_plus)
      (by simp [hPempty])
      (by rw [hPempty, Finset.coe_empty, ← Set.singleton_def]; exact isPlanarGeneric_singleton _)
    rw [isCupCapFree_iff, not_and_or, not_not, not_not] at hfree_inv
    have hle1 : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
        (C : Set _) ⊆ insert (planarRotate (-θ) p_plus) (P : Set _) → C.card ≤ 1 := fun C hC ↦
      (Finset.card_le_card (t := {planarRotate (-θ) p_plus}) fun z hz ↦ by
        simpa [hPempty] using hC hz).trans (Finset.card_singleton _).le
    rcases hfree_inv with ⟨C, hCsub, hCk, _⟩ | ⟨D, hDsub, hDl, _⟩
    exacts [hk1 (hCk ▸ hle1 C hCsub), hl1 (hDl ▸ hle1 D hDsub)]
  · obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp h1; let p'₀ := planarRotate θ p₀
    have hp'₀_mem : p'₀ ∈ P.image (planarRotate θ) := by simp [hp₀, p'₀]
    have hp0_ne := hp_gen.fst_ne (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ hp'₀_mem) (fun h ↦ hpP' (h ▸ hp'₀_mem))
    let q_inv : EuclideanSpace ℝ (Fin 2) := p₀ + planarPoint 1 0
    have hq_inv0 : q_inv 0 ≠ p₀ 0 := by simp [q_inv]
    have hfree_inv := hPsat.not_isCupCapFree_insert
      (by rw [hp₀, Finset.mem_singleton]; exact fun h ↦ hq_inv0 (congrArg (fun z ↦ z 0) h))
      (by rw [hp₀, Finset.coe_singleton]; exact isPlanarGeneric_pair_of_fst_ne hq_inv0)
    rw [isCupCapFree_iff, not_and_or, not_not, not_not] at hfree_inv
    have hle2 : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
        (C : Set _) ⊆ insert q_inv (P : Set _) → C.card ≤ 2 := fun C hCsub ↦
      (Finset.card_le_card (t := {q_inv, p₀}) fun z hz ↦ by
        have hz' := hCsub hz; simp only [hp₀, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz'; rcases hz' with rfl | rfl <;> simp).trans
        Finset.card_le_two
    have hsub_pair : (({p_plus, p'₀} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) ⊆
        insert p_plus ((P.image (planarRotate θ) : Finset _) : Set _) := fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ hp'₀_mem]
    have hcard_pair : ({p_plus, p'₀} : Finset (EuclideanSpace ℝ (Fin 2))).card = 2 :=
      Finset.card_pair (fun h ↦ hp0_ne (congrArg (fun z ↦ z 0) h))
    rcases hfree_inv with ⟨C, hCsub, hCk, _⟩ | ⟨D, hDsub, hDl, _⟩
    · have := hle2 C hCsub; rcases (by omega : k ≤ 1 ∨ k = 2) with hk | rfl
      exacts [hk1 hk,
        hfree_p.1 ⟨{p_plus, p'₀}, hsub_pair, hcard_pair, isCup_pair_of_fst_ne hp0_ne⟩]
    · have := hle2 D hDsub; rcases (by omega : l ≤ 1 ∨ l = 2) with hl | rfl
      exacts [hl1 hl,
        hfree_p.2 ⟨{p_plus, p'₀}, hsub_pair, hcard_pair, isCap_pair_of_fst_ne hp0_ne⟩]

private lemma abs_coord_sub_lt_of_dist_lt {x c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : dist x c < r) : |x 0 - c 0| < r ∧ |x 1 - c 1| < r := by
  have hle : ∀ i : Fin 2, |x i - c i| ≤ dist x c := fun i ↦ by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq dist_nonneg, dist_sq_eq]
    fin_cases i
    exacts [Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))]
  exact ⟨lt_of_le_of_lt (hle 0) hr, lt_of_le_of_lt (hle 1) hr⟩

private lemma dist_le_abs_sub_add (u c : EuclideanSpace ℝ (Fin 2)) :
    dist u c ≤ |u 0 - c 0| + |u 1 - c 1| := by
  have hsq : dist u c ^ 2 ≤ (|u 0 - c 0| + |u 1 - c 1|) ^ 2 := by
    rw [dist_sq_eq, ← sq_abs (u 0 - c 0), ← sq_abs (u 1 - c 1)]
    nlinarith [abs_nonneg (u 0 - c 0), abs_nonneg (u 1 - c 1)]
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

private lemma exists_flatten_cell_point {P' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP'gen : IsPlanarGeneric (P' : Set (EuclideanSpace ℝ (Fin 2)))) (hcard_ge : 2 ≤ P'.card)
    {p_plus : EuclideanSpace ℝ (Fin 2)} (hpP' : p_plus ∉ P')
    (hp_gen : IsPlanarGeneric (insert p_plus (P' : Set (EuclideanSpace ℝ (Fin 2)))))
    {I : Set ℝ} {x_good min_gap : ℝ} (hxg_in_I : x_good ∈ I)
    (hI_uIcc : Set.uIcc (p_plus 0) x_good ⊆ I)
    (hxg_gap : ∀ p' ∈ P', min_gap / 2 ≤ |x_good - p' 0|)
    {GoodZ : Set (EuclideanSpace ℝ (Fin 2))} (hGoodZ_open : IsOpen GoodZ)
    (hline_GoodZ : ∀ a ∈ P', ∀ b ∈ P', a ≠ b → ∀ z ∈ line[ℝ, a, b],
      (∀ p' ∈ P', min_gap / 2 ≤ |z 0 - p' 0|) → z ∈ GoodZ)
    (hz_inter_GoodZ : ∀ z ∈ spannedLineIntersections (P' : Set _), z 0 ∈ I → z ∈ GoodZ) :
    ∃ q_plus : EuclideanSpace ℝ (Fin 2), q_plus ∈ GoodZ ∧ q_plus 0 ∈ I ∧
      (∀ a ∈ P', ∀ b ∈ P', a 0 < b 0 → q_plus 1 ≠ a 1 + planarSlope a b * (q_plus 0 - a 0)) ∧
      (∀ a ∈ P', ∀ b ∈ P', a 0 < b 0 →
        (StrictAboveLine a b q_plus ↔ StrictAboveLine a b p_plus)) := by
  classical
  let ordPairs := (P' ×ˢ P').filter (fun uv ↦ uv.1 0 < uv.2 0)
  let lineVal : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun e x ↦ e.1 1 + planarSlope e.1 e.2 * (x - e.1 0)
  have hcont_line : ∀ e, Continuous (lineVal e) := fun e ↦
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  let upperPairs := ordPairs.filter (fun e ↦ p_plus 1 < lineVal e (p_plus 0))
  let lowerPairs := ordPairs.filter (fun e ↦ lineVal e (p_plus 0) < p_plus 1)
  have hord_ne : ordPairs.Nonempty := by
    obtain ⟨p₁, hp₁, p₂, hp₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < P'.card)
    rcases lt_or_gt_of_ne (hP'gen.fst_ne hp₁ hp₂ h12) with hlt | hlt
    exacts [⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hlt⟩⟩,
      ⟨(p₂, p₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₂, hp₁⟩, hlt⟩⟩]
  have hpair_mem_line : ∀ e ∈ ordPairs, ∀ x : ℝ,
      planarPoint x (lineVal e x) ∈ line[ℝ, e.1, e.2] := fun e he x ↦
    (mem_spannedLine_iff_of_ne (Finset.mem_filter.mp he).2.ne).mpr (by simp [lineVal])
  have hpair_split : ∀ e ∈ ordPairs, e ∈ upperPairs ∨ e ∈ lowerPairs := fun e he ↦ by
    have hm := Finset.mem_filter.mp he; have hm1 := Finset.mem_product.mp hm.1
    have hne_val : p_plus 1 ≠ lineVal e (p_plus 0) := fun h ↦ by
      have hdx : e.2 0 - e.1 0 ≠ 0 := sub_ne_zero.mpr hm.2.ne'
      have h1 : p_plus 1 - e.1 1 =
          ((e.2 1 - e.1 1) / (e.2 0 - e.1 0)) * (p_plus 0 - e.1 0) := by
        simpa [lineVal, planarSlope_def] using sub_eq_iff_eq_add'.mpr h
      exact hp_gen.areaForm_ne_zero (Set.mem_insert_of_mem _ hm1.1)
        (Set.mem_insert_of_mem _ hm1.2) (Set.mem_insert _ _)
        (fun h' ↦ hm.2.ne (congrArg (fun z ↦ z 0) h'))
        (fun h' ↦ hpP' (h' ▸ hm1.1)) (fun h' ↦ hpP' (h' ▸ hm1.2)) (by
          simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
          rw [h1]; field_simp; ring)
    rcases lt_or_gt_of_ne hne_val with hlt | hlt
    exacts [Or.inl (Finset.mem_filter.mpr ⟨he, hlt⟩), Or.inr (Finset.mem_filter.mpr ⟨he, hlt⟩)]
  have hvdist : ∀ y η r : ℝ, |η| < r →
      dist (planarPoint x_good (y + η)) (planarPoint x_good y) < r := fun y η r hη ↦
    lt_of_le_of_lt (dist_le_abs_sub_add _ _) (by simpa using hη)
  have hgood_of_line : ∀ e ∈ ordPairs, planarPoint x_good (lineVal e x_good) ∈ GoodZ :=
    fun e he ↦ let hm := Finset.mem_filter.mp he; let hm1 := Finset.mem_product.mp hm.1
      hline_GoodZ e.1 hm1.1 e.2 hm1.2 (fun h ↦ hm.2.ne (congrArg (fun z ↦ z 0) h)) _
        (hpair_mem_line e he x_good) (fun p' hp' ↦ by simpa using hxg_gap p' hp')
  have hfound_q : ∃ q_plus : EuclideanSpace ℝ (Fin 2), q_plus ∈ GoodZ ∧ q_plus 0 ∈ I ∧
      (∀ e ∈ upperPairs, q_plus 1 < lineVal e (q_plus 0)) ∧
      (∀ e ∈ lowerPairs, lineVal e (q_plus 0) < q_plus 1) := by
    by_cases hU_ne : upperPairs.Nonempty
    · let U : ℝ → ℝ := fun x ↦ upperPairs.inf' hU_ne (fun e ↦ lineVal e x)
      have hU_p : p_plus 1 < U (p_plus 0) :=
        (Finset.lt_inf'_iff hU_ne).mpr fun e he ↦ (Finset.mem_filter.mp he).2
      by_cases hLU_open : ∀ hL : lowerPairs.Nonempty,
          lowerPairs.sup' hL (fun e ↦ lineVal e x_good) < U x_good
      · obtain ⟨e_u, he_u, he_u_eq⟩ := Finset.exists_mem_eq_inf' hU_ne (fun e ↦ lineVal e x_good)
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hGoodZ_open
          (planarPoint x_good (U x_good)) (by
            rw [show U x_good = lineVal e_u x_good from he_u_eq]
            exact hgood_of_line e_u (Finset.mem_filter.mp he_u).1)
        let η : ℝ := (if hL : lowerPairs.Nonempty then
          min r (U x_good - lowerPairs.sup' hL (fun e ↦ lineVal e x_good)) else r) / 2
        have hη_pos : 0 < η := by
          dsimp [η]; split_ifs with hL
          exacts [half_pos (lt_min hr_pos (sub_pos.mpr (hLU_open hL))), half_pos hr_pos]
        have hdist_u : dist (planarPoint x_good (U x_good - η))
            (planarPoint x_good (U x_good)) < r := by
          have hη_r : η < r := by
            dsimp [η]; split_ifs with hL
            · linarith [min_le_left r (U x_good - lowerPairs.sup' hL (fun e ↦ lineVal e x_good))]
            · linarith
          simpa [sub_eq_add_neg] using
            hvdist (U x_good) (-η) r (by rwa [abs_neg, abs_of_pos hη_pos])
        refine ⟨planarPoint x_good (U x_good - η), hr_ball hdist_u, by simpa using hxg_in_I,
          fun e he ↦ by have := Finset.inf'_le (fun e ↦ lineVal e x_good) he; simp; linarith,
          fun e he ↦ ?_⟩
        have hL : lowerPairs.Nonempty := ⟨e, he⟩
        have hle_L := Finset.le_sup' (fun e ↦ lineVal e x_good) he
        have hη_le : η ≤ (U x_good - lowerPairs.sup' hL (fun e ↦ lineVal e x_good)) / 2 := by
          dsimp [η]; split_ifs
          linarith [min_le_right r (U x_good - lowerPairs.sup' hL (fun e ↦ lineVal e x_good))]
        have := hLU_open hL; simp; linarith
      · push Not at hLU_open; obtain ⟨hL_ne, hUL_good⟩ := hLU_open
        let L : ℝ → ℝ := fun x ↦ lowerPairs.sup' hL_ne (fun e ↦ lineVal e x)
        have hLU_p : L (p_plus 0) < U (p_plus 0) :=
          ((Finset.sup'_lt_iff hL_ne).mpr fun e he ↦ (Finset.mem_filter.mp he).2).trans hU_p
        obtain ⟨x_star, hx_star_mem, hx_star_eq, happrox⟩ := exists_first_eq_and_approx
          (continuous_finset_inf' upperPairs hU_ne lineVal fun e _ ↦ hcont_line e)
          (continuous_finset_sup' lowerPairs hL_ne lineVal fun e _ ↦ hcont_line e)
          (fun h ↦ by rw [h] at hLU_p; exact hLU_p.not_ge hUL_good) hLU_p hUL_good
        obtain ⟨e₁, he₁, he₁_eq⟩ := Finset.exists_mem_eq_inf' hU_ne (fun e ↦ lineVal e x_star)
        obtain ⟨e₂, he₂, he₂_eq⟩ := Finset.exists_mem_eq_sup' hL_ne (fun e ↦ lineVal e x_star)
        let z_star := planarPoint x_star (U x_star)
        have hline_ne : line[ℝ, e₁.1, e₁.2] ≠ line[ℝ, e₂.1, e₂.2] := fun heq ↦ by
          have hp_line1 := hpair_mem_line e₁ (Finset.mem_filter.mp he₁).1 (p_plus 0)
          rw [heq, mem_spannedLine_iff_of_ne
            (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.ne] at hp_line1
          simp only [planarPoint_apply_zero, planarPoint_apply_one] at hp_line1
          have h1 : p_plus 1 < lineVal e₁ (p_plus 0) := (Finset.mem_filter.mp he₁).2
          have h2 : lineVal e₂ (p_plus 0) < p_plus 1 := (Finset.mem_filter.mp he₂).2
          change lineVal e₁ (p_plus 0) = lineVal e₂ (p_plus 0) at hp_line1; linarith
        have he1_m := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
        have he2_m := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1
        have hz_inter : z_star ∈ spannedLineIntersections (P' : Set _) := by
          rw [spannedLineIntersections_def]
          refine ⟨e₁.1, he1_m.1, e₁.2, he1_m.2, e₂.1, he2_m.1, e₂.2, he2_m.2,
            fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.ne
              (congrArg (fun z ↦ z 0) h),
            fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.ne
              (congrArg (fun z ↦ z 0) h), hline_ne,
            by have := hpair_mem_line e₁ (Finset.mem_filter.mp he₁).1 x_star
               rwa [← he₁_eq] at this,
            by have := hpair_mem_line e₂ (Finset.mem_filter.mp he₂).1 x_star
               dsimp only [z_star, U]; rwa [hx_star_eq, he₂_eq]⟩
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hGoodZ_open z_star
          (hz_inter_GoodZ z_star hz_inter (by simpa [z_star] using hI_uIcc hx_star_mem))
        obtain ⟨x, hx_uIcc, hx_LU, hx1, hx2, hx3⟩ := happrox r hr_pos
        let q_plus := planarPoint x ((L x + U x) / 2)
        have hdist_q : dist q_plus z_star < r := by
          have hdy : |(L x + U x) / 2 - U x_star| < r / 2 := by
            rw [show (L x + U x) / 2 - U x_star =
              ((L x - L x_star) + (U x - U x_star)) / 2 by linarith [hx_star_eq],
              abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le (L x - L x_star) (U x - U x_star)]
          exact lt_of_le_of_lt (dist_le_abs_sub_add q_plus z_star)
            (by simpa [q_plus, z_star] using add_lt_add hx1 hdy)
        refine ⟨q_plus, hr_ball hdist_q, by simpa [q_plus] using hI_uIcc hx_uIcc,
          fun e he ↦ by have := Finset.inf'_le (fun e ↦ lineVal e x) he; simp [q_plus]; linarith,
          fun e he ↦ by have := Finset.le_sup' (fun e ↦ lineVal e x) he; simp [q_plus]; linarith⟩
    · have hL_ne : lowerPairs.Nonempty := let ⟨e₀, he₀⟩ := hord_ne
        (hpair_split e₀ he₀).elim (fun hU ↦ absurd ⟨e₀, hU⟩ hU_ne) fun hL ↦ ⟨e₀, hL⟩
      let L : ℝ → ℝ := fun x ↦ lowerPairs.sup' hL_ne (fun e ↦ lineVal e x)
      obtain ⟨e_l, he_l, he_l_eq⟩ := Finset.exists_mem_eq_sup' hL_ne (fun e ↦ lineVal e x_good)
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hGoodZ_open
        (planarPoint x_good (L x_good)) (by
          rw [show L x_good = lineVal e_l x_good from he_l_eq]
          exact hgood_of_line e_l (Finset.mem_filter.mp he_l).1)
      have hdist_l : dist (planarPoint x_good (L x_good + r / 2))
          (planarPoint x_good (L x_good)) < r :=
        hvdist (L x_good) (r / 2) r (by rw [abs_of_pos (half_pos hr_pos)]; linarith)
      exact ⟨planarPoint x_good (L x_good + r / 2), hr_ball hdist_l, by simpa using hxg_in_I,
        fun e he ↦ absurd ⟨e, he⟩ hU_ne, fun e he ↦ by
          have := Finset.le_sup' (fun e ↦ lineVal e x_good) he; simp; linarith⟩
  obtain ⟨q_plus, hq_GoodZ, hq_in_I, hq_upper, hq_lower⟩ := hfound_q
  refine ⟨q_plus, hq_GoodZ, hq_in_I, fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · rcases hpair_split (a, b)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩) with hU | hL
    exacts [(hq_upper (a, b) hU).ne, (hq_lower (a, b) hL).ne']
  · simp only [strictAboveLine_iff, hab.ne, ne_eq, not_false_eq_true, true_and]
    rcases hpair_split (a, b)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩) with hU | hL
    · have hq := hq_upper (a, b) hU; have hp : p_plus 1 < lineVal (a, b) (p_plus 0) :=
        (Finset.mem_filter.mp hU).2
      exact ⟨fun h ↦ absurd h hq.not_gt, fun h ↦ absurd h hp.not_gt⟩
    · have hq := hq_lower (a, b) hL; have hp : lineVal (a, b) (p_plus 0) < p_plus 1 :=
        (Finset.mem_filter.mp hL).2
      exact ⟨fun _ ↦ hp, fun _ ↦ hq⟩

/-- **Flattening Lemma (`\label{lem:rotate}`, `main.tex:672-700`)**: for any very generic
`(k, l)`-cup-cap-saturated finite set `P₀` and any `φ ∈ (0, π / 2)`, there exists `δ₀ > 0`
such that flattening `P₀` by any `δ ∈ (0, δ₀)` via `(x, y) ↦ (x, δ y)` preserves cardinality
and very-genericity and yields a `(k, l; φ)`-cup-cap-saturated set. -/
theorem exists_flatten_isAngleCupCapSaturated {k l : ℕ} {φ : ℝ}
    {P₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hvery : IsVeryGeneric (P₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hsat : IsCupCapSaturated k l P₀) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      let P := P₀.image (planarAnisoScale 1 δ)
      P.card = P₀.card ∧ IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsAngleCupCapSaturated k l φ P := by
  classical
  have hU₀_fin : ((P₀ : Set _) ∪ spannedLineIntersections (P₀ : Set _)).Finite :=
    P₀.finite_toSet.union (finite_spannedLineIntersections P₀.finite_toSet)
  let g₀ : ℝ := if h : P₀.offDiag.Nonempty then
    (P₀.offDiag.image (fun uv ↦ |uv.2 0 - uv.1 0|)).min' (h.image _) else 1
  have hg₀_pos : 0 < g₀ := by
    dsimp [g₀]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro r hr
      rcases Finset.mem_image.mp hr with ⟨⟨u, v⟩, huv, rfl⟩
      have hm := Finset.mem_offDiag.mp huv
      exact abs_pos.mpr (sub_ne_zero.mpr (hvery.isPlanarGeneric.fst_ne hm.2.1 hm.1 hm.2.2.symm))
    · norm_num
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_order_bound hvery hφ0 hφpi
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_delta_cone_bound hvery.isPlanarGeneric hφ0 hφpi hg₀_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun δ hδ ↦ ?_⟩
  let σ := planarAnisoScale (1 : ℝ) δ; let P := P₀.image σ
  have hPcard : P.card = P₀.card :=
    Finset.card_image_of_injective P₀ (planarAnisoScale_injective one_ne_zero hδ.1.ne')
  have hPvery : IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.coe_image, isVeryGeneric_image_planarAnisoScale_iff one_ne_zero hδ.1.ne']
    exact hvery
  have hPsat : IsCupCapSaturated k l P := by
    dsimp [P]; rwa [isCupCapSaturated_image_planarAnisoScale_iff one_pos hδ.1]
  refine ⟨hPcard, hPvery, isAngleCupCapSaturated_iff_planarRotate.mpr fun θ hθ ↦ ?_⟩
  let τ := planarRotate θ; let P' := P.image τ
  have hU_bound := hδ₁ δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩ θ hθ
  have hcone_bound := hδ₂ δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩ θ hθ
  have hmono_P : ∀ u ∈ P, ∀ v ∈ P, u 0 < v 0 → τ u 0 < τ v 0 := fun u hu v hv hlt ↦ by
    rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
    exact (hU_bound u₀ (hU₀_fin.mem_toFinset.mpr (Or.inl hu₀)) v₀
      (hU₀_fin.mem_toFinset.mpr (Or.inl hv₀))
      (fun h ↦ hlt.ne (congrArg (fun z ↦ σ z 0) h))).2.1 (by simpa [σ] using hlt)
  obtain ⟨hP'gen, hP'free_iff⟩ :=
    isPlanarGeneric_and_isCupCapFree_image_planarRotate hPvery.isPlanarGeneric θ hmono_P k l
  have hP'free := hP'free_iff.mpr hPsat.isCupCapFree
  rw [isCupCapSaturated_iff]; refine ⟨hP'gen, hP'free, fun p_plus hpP' hp_gen hfree_p ↦ ?_⟩
  rcases Nat.lt_or_ge P'.card 2 with hcard_lt | hcard_ge
  · exact not_isCupCapFree_of_card_lt_two hPsat
      (by rwa [Finset.card_image_of_injective P (planarRotate_injective θ)] at hcard_lt)
      θ hpP' hp_gen hfree_p
  · have hP0_off : P₀.offDiag.Nonempty := by
      have hP0_card : 2 ≤ P₀.card := by
        rwa [← hPcard, ← Finset.card_image_of_injective P (planarRotate_injective θ)]
      obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp (by omega : 1 < P₀.card)
      exact ⟨(a₀, b₀), Finset.mem_offDiag.mpr ⟨ha₀, hb₀, hab₀⟩⟩
    have hg₀_eq : g₀ = (P₀.offDiag.image (fun uv ↦ |uv.2 0 - uv.1 0|)).min'
        (hP0_off.image _) := by dsimp [g₀]; split_ifs; rfl
    have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφpi⟩
    let min_gap : ℝ := (Real.cos φ / 2) * g₀
    have hgap_le : ∀ a ∈ P', ∀ b ∈ P', a ≠ b → min_gap ≤ |b 0 - a 0| := fun a ha b hb hab ↦ by
      simp only [P', P, Finset.mem_image] at ha hb
      rcases ha with ⟨_, ⟨a₀, ha₀, rfl⟩, rfl⟩; rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
      have hab0 : a₀ ≠ b₀ := fun h ↦ hab (by simp [h])
      have h1 := (hU_bound a₀ (hU₀_fin.mem_toFinset.mpr (Or.inl ha₀))
        b₀ (hU₀_fin.mem_toFinset.mpr (Or.inl hb₀)) hab0).1
      have hg_le : g₀ ≤ |b₀ 0 - a₀ 0| := by
        rw [hg₀_eq]; exact Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨(a₀, b₀), Finset.mem_offDiag.mpr ⟨ha₀, hb₀, hab0⟩, rfl⟩)
      exact (mul_le_mul_of_nonneg_left hg_le (half_pos hcos_pos).le).trans h1.le
    obtain ⟨I, x_good, _, hxg_in_I, hI_uIcc, hI_avoid, hx_ord_I, hxg_gap⟩ :=
      two_le_card_interval_partition hP'gen hcard_ge hpP' hp_gen
        (mul_pos (half_pos hcos_pos) hg₀_pos) hgap_le
    let GoodZ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | ∀ p' ∈ P', 0 < (z 0 - p' 0) * planarRotate (-θ) (z - p') 0}
    have hGoodZ_open : IsOpen GoodZ := by
      rw [show GoodZ = ⋂ p' ∈ P', {z : EuclideanSpace ℝ (Fin 2) |
          0 < (z 0 - p' 0) * planarRotate (-θ) (z - p') 0} by ext z; simp [GoodZ]]
      refine isOpen_biInter_finset fun p' _ ↦ isOpen_lt continuous_const ?_
      have hz0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      have hz1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      refine (hz0.sub continuous_const).mul ?_
      simp only [planarRotate_apply_zero, PiLp.sub_apply]
      exact (continuous_const.mul (hz0.sub continuous_const)).sub
        (continuous_const.mul (hz1.sub continuous_const))
    have hline_GoodZ : ∀ a ∈ P', ∀ b ∈ P', a ≠ b → ∀ z ∈ line[ℝ, a, b],
        (∀ p' ∈ P', min_gap / 2 ≤ |z 0 - p' 0|) → z ∈ GoodZ := by
      intro a ha b hb hab z hz hdist p' hp'
      simp only [P', P, Finset.mem_image] at ha hb hp'
      rcases ha with ⟨_, ⟨a₀, ha₀, rfl⟩, rfl⟩
      rcases hb with ⟨_, ⟨b₀, hb₀, rfl⟩, rfl⟩
      rcases hp' with ⟨_, ⟨p₀, hp₀, rfl⟩, rfl⟩
      by_contra hle; push Not at hle
      have hlt := hcone_bound a₀ ha₀ b₀ hb₀ (fun h ↦ hab (by simp [h])) p₀ hp₀ z hz hle
      have hge := hdist (τ (σ p₀)) (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp₀))
      have heq_min : min_gap / 2 = (Real.cos φ / 4) * g₀ := by dsimp [min_gap]; ring
      linarith
    have hz_inter_GoodZ : ∀ z ∈ spannedLineIntersections (P' : Set _),
        z 0 ∈ I → z ∈ GoodZ := fun z hz_inter hz_in_I ↦ by
      let eAff := (vertScaleAffineEquiv δ hδ.1.ne').trans (planarRotateAffineEquiv θ)
      have heAff : ∀ p, eAff p = τ (σ p) := fun p ↦ by simp [eAff, τ, σ]
      have hP'_aff : (P' : Set _) = eAff '' (P₀ : Set _) := by ext w; simp [P', P, heAff]
      rw [hP'_aff, spannedLineIntersections_image_affineEquiv] at hz_inter
      rcases hz_inter with ⟨u, hu_inter, hu_eq⟩
      have hu_tau : τ (σ u) = z := by simpa [heAff] using hu_eq
      intro p' hp'; simp only [P', P, Finset.mem_image] at hp'
      rcases hp' with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hne_pu : p ≠ u := fun h ↦ hI_avoid (τ (σ p))
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)) (by rwa [h, hu_tau])
      have h3 := (hU_bound p (hU₀_fin.mem_toFinset.mpr (Or.inl hp)) u
        (hU₀_fin.mem_toFinset.mpr (Or.inr hu_inter)) hne_pu).2.2
      have heq_rot : planarRotate (-θ) (z - τ (σ p)) 0 = u 0 - p 0 := by
        rw [← hu_tau, planarRotate_sub, planarRotate_neg_apply]
        simp [σ]
      change 0 < (z 0 - τ (σ p) 0) * planarRotate (-θ) (z - τ (σ p)) 0
      rw [heq_rot, ← hu_tau]; exact h3
    obtain ⟨q_plus, hq_GoodZ, hq_in_I, hq_lines, hside⟩ := exists_flatten_cell_point hP'gen
      hcard_ge hpP' hp_gen hxg_in_I hI_uIcc hxg_gap hGoodZ_open hline_GoodZ hz_inter_GoodZ
    have hq0_ne : ∀ p' ∈ P', p' 0 ≠ q_plus 0 := fun p' hp' heq ↦ hI_avoid p' hp' (heq ▸ hq_in_I)
    obtain ⟨hqP', hq_gen⟩ := isPlanarGeneric_insert_of_avoid_lines hP'gen hq0_ne hq_lines
    have hinv0 : ∀ p, planarRotate (-θ) (q_plus - τ p) 0 = planarRotate (-θ) q_plus 0 - p 0 :=
      fun p ↦ by rw [← planarRotate_sub]; simp [τ]
    have hq_inv_not : planarRotate (-θ) q_plus ∉ P := fun hmem ↦ hqP'
      (Finset.mem_image.mpr ⟨planarRotate (-θ) q_plus, hmem, by simp⟩)
    have hmono_ins : ∀ u ∈ insert (planarRotate (-θ) q_plus) P,
        ∀ v ∈ insert (planarRotate (-θ) q_plus) P, u 0 < v 0 → τ u 0 < τ v 0 := by
      have heq_rot : ∀ p ∈ P, (q_plus 0 < τ p 0 ↔ planarRotate (-θ) q_plus 0 < p 0) ∧
          (τ p 0 < q_plus 0 ↔ p 0 < planarRotate (-θ) q_plus 0) := fun p hp ↦ by
        have hpos := hq_GoodZ (τ p) (Finset.mem_image_of_mem τ hp); rw [hinv0] at hpos
        rcases lt_or_gt_of_ne (hq0_ne (τ p) (Finset.mem_image_of_mem τ hp)).symm with hq | hq
        · have hlt : planarRotate (-θ) q_plus 0 < p 0 := by nlinarith
          exact ⟨⟨fun _ ↦ hlt, fun _ ↦ hq⟩,
            ⟨fun h ↦ absurd (hq.trans h) (lt_irrefl _),
             fun h ↦ absurd (hlt.trans h) (lt_irrefl _)⟩⟩
        · have hgt : p 0 < planarRotate (-θ) q_plus 0 := by nlinarith
          exact ⟨⟨fun h ↦ absurd (h.trans hq) (lt_irrefl _),
            fun h ↦ absurd (h.trans hgt) (lt_irrefl _)⟩, ⟨fun _ ↦ hgt, fun _ ↦ hq⟩⟩
      intro u hu v hv hlt
      have hτq : τ (planarRotate (-θ) q_plus) = q_plus := by simp [τ]
      rcases Finset.mem_insert.mp hu with rfl | huP <;>
        rcases Finset.mem_insert.mp hv with rfl | hvP
      exacts [absurd rfl hlt.ne, by rw [hτq]; exact (heq_rot v hvP).1.mpr hlt,
        by rw [hτq]; exact (heq_rot u huP).2.mpr hlt, hmono_P u huP v hvP hlt]
    have hgen_ins_inv : IsPlanarGeneric (insert (planarRotate (-θ) q_plus) (P : Set _)) := by
      have hP_img : planarRotate (-θ) '' (P' : Set _) = (P : Set _) := by
        ext z; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, P', τ]
        exact ⟨fun ⟨_, ⟨w, hw, h1⟩, h2⟩ ↦ by rwa [← h2, ← h1, planarRotate_neg_apply],
          fun hz ↦ ⟨planarRotate θ z, ⟨z, hz, rfl⟩, by rw [planarRotate_neg_apply]⟩⟩
      have himg : insert (planarRotate (-θ) q_plus) (P : Set _) =
          planarRotate (-θ) '' insert q_plus (P' : Set _) := by rw [Set.image_insert_eq, hP_img]
      rw [himg, isPlanarGeneric_iff, inAffineGeneralPosition_image_planarRotate_iff]
      refine ⟨hq_gen.inAffineGeneralPosition, ?_⟩
      have hinv_ne : ∀ p ∈ P, p 0 ≠ planarRotate (-θ) q_plus 0 := fun p hp heq ↦ by
        have hpos := hq_GoodZ (τ p) (Finset.mem_image_of_mem τ hp)
        rw [hinv0, ← heq, sub_self, mul_zero] at hpos; exact lt_irrefl 0 hpos
      rw [← himg]; intro u hu v hv h0
      rcases Set.mem_insert_iff.mp hu with rfl | huP <;>
        rcases Set.mem_insert_iff.mp hv with rfl | hvP
      exacts [rfl, absurd h0.symm (hinv_ne v hvP), absurd h0 (hinv_ne u huP),
        hPvery.isPlanarGeneric.2 huP hvP h0]
    have hfree_q_ins : ¬ IsCupCapFree (insert q_plus (P' : Set _)) k l := by
      have himg_ins : ((insert (planarRotate (-θ) q_plus) P).image τ : Finset _) =
          insert q_plus P' := by
        ext z; simp only [Finset.mem_image, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, rfl | hwP, rfl⟩
          exacts [Or.inl (by simp [τ]), Or.inr (Finset.mem_image_of_mem τ hwP)]
        · rintro (hz | hzP')
          · exact ⟨planarRotate (-θ) z, Or.inl (by rw [hz]), by simp [τ]⟩
          · rcases Finset.mem_image.mp hzP' with ⟨w, hwP, rfl⟩; exact ⟨w, Or.inr hwP, rfl⟩
      have heqv := (isPlanarGeneric_and_isCupCapFree_image_planarRotate
        (by simpa [Finset.coe_insert] using hgen_ins_inv) θ hmono_ins k l).2
      rw [himg_ins, Finset.coe_insert] at heqv
      simpa [Finset.coe_insert, heqv] using hPsat.not_isCupCapFree_insert hq_inv_not hgen_ins_inv
    have hx_ord : ∀ p' ∈ P', (q_plus 0 < p' 0 ↔ p_plus 0 < p' 0) ∧
        (p' 0 < q_plus 0 ↔ p' 0 < p_plus 0) := fun p' hp' ↦ hx_ord_I (q_plus 0) hq_in_I p' hp'
    rw [isCupCapFree_iff, not_and_or, not_not, not_not] at hfree_q_ins
    rcases hfree_q_ins with ⟨C', hC'sub, hC'card, hC'cup⟩ | ⟨D', hD'sub, hD'card, hD'cap⟩
    · have hqC' : q_plus ∈ C' := by_contra fun hqnot ↦ hP'free.1 ⟨C', fun z hz ↦
        (Set.mem_insert_iff.mp (hC'sub hz)).resolve_left (fun h ↦ hqnot (h ▸ hz)),
        hC'card, hC'cup⟩
      obtain ⟨hcard_eq, hsub, hcup', _⟩ := isCup_and_isCap_insert_replace hP'gen hqP' hpP'
        hq_gen hp_gen hx_ord hside C' hC'sub hqC'
      exact hfree_p.1 ⟨_, hsub, hcard_eq.trans hC'card, hcup' hC'cup⟩
    · have hqD' : q_plus ∈ D' := by_contra fun hqnot ↦ hP'free.2 ⟨D', fun z hz ↦
        (Set.mem_insert_iff.mp (hD'sub hz)).resolve_left (fun h ↦ hqnot (h ▸ hz)),
        hD'card, hD'cap⟩
      obtain ⟨hcard_eq, hsub, _, hcap'⟩ := isCup_and_isCap_insert_replace hP'gen hqP' hpP'
        hq_gen hp_gen hx_ord hside D' hD'sub hqD'
      exact hfree_p.2 ⟨_, hsub, hcard_eq.trans hD'card, hcap' hD'cap⟩

end FlatteningLemma

end Papers.arxiv_2312_01223
