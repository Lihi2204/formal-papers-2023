module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. V. Alekseevsky, I. M. Shirokov,
   "Geometry of saccades and saccadic cycles", arXiv:2306.15074 (v1),
   https://arxiv.org/abs/2306.15074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_15074.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hopf Bundle Diffeomorphism and Geodesics on Listing's Hemisphere

Formalization of Propositions 1 and 2 of `arXiv:2306.15074v1`:
- **Proposition 1**: The restricted Hopf map `χ : S⁺_L → S̃²_E = S²_E \ {-i}` is a smooth
  diffeomorphism (bijection with smooth inverse `σ(A) = (1 - A i) / ‖1 - A i‖`), and
  `χ(S¹_L) = {-i}`.
- **Proposition 2**: Any two distinct points `a, b ∈ S⁺_L` determine a unique oriented geodesic
  `γ_{p,m}(t) = cos t • p + sin t • m = exp(t v) * p` of Listing's sphere `S²_L` with
  `p = cos θ • j + sin θ • k ∈ S¹_L`, `q = i * p`, `m = exp(ψ q) = cos ψ + sin ψ • q ∈ S⁺_L`,
  and `v = m * star p = sin ψ • i - cos ψ • p ∈ S²_E`. When `m = 1`, `γ_{p,1}(t) = exp((π/2 - t) p)`
  traces the 1-parameter subgroup `t ↦ exp(t p)`. Moreover, `Ad_{exp(t p)} = R^{2t}_p` and
  `χ(γ_{p,m}(t)) = Ad_{exp(t v)}(-i) = R^{2t}_v(-i)` traces the gaze circle
  `S²_E ∩ (-i + span(i + A, i + B))`.

## Main declarations

- `Papers.«arxiv-2306.15074».hopfMap_unitQuatSphere_image`: `χ '' ℍ₁ = S²_E` (Section 2).
- `Papers.«arxiv-2306.15074».hopfMap_listingCircle_image`: `χ '' S¹_L = {-i}` (Proposition 1).
- `Papers.«arxiv-2306.15074».hopfMap_listingSection`, `listingSection_hopfMap`: mutual inverse
  relations between `χ` on `S⁺_L` and `σ` on `S̃²_E` (Proposition 1).
- `Papers.«arxiv-2306.15074».listingHomeomorph`: homeomorphism `S⁺_L ≃ₜ S̃²_E` (Proposition 1).
- `Papers.«arxiv-2306.15074».contDiff_hopfMap`, `contDiffOn_listingSection`,
  `puncturedEyeSphere_subset_openHalfSpace`, `contDiffOn_listingSection_puncturedEyeSphere`:
  `C^∞` smoothness of `χ` and `σ` on `S̃²_E` (Proposition 1).
- `Papers.«arxiv-2306.15074».listingGeodesic`, `listingGeodesic_zero`,
  `listingGeodesic_pi_div_two`, `listingTopPoint`, `listingGeodesicAxis`:
  canonical geodesic parametrization on `S²_L` (Proposition 2).
- `Papers.«arxiv-2306.15074».exists_cos_sin_of_mem_listingCircle`,
  `existsUnique_listingGeodesic`: angle parametrization of `S¹_L` and existence/uniqueness of
  the oriented geodesic through distinct `a, b ∈ S⁺_L` (Proposition 2(i)).
- `Papers.«arxiv-2306.15074».hopfMap_listingGeodesic`, `hopfMap_listingGeodesic_rot3D`: Hopf
  projection of `γ_{p,m}` and its `SO(3)` rotation representation `R^{2t}_v(-i)`
  (Proposition 2(iii)).
- `Papers.«arxiv-2306.15074».gazePlane`, `gazeCircle`,
  `gazePlane_eq_orth_listingGeodesicAxis`, `hopfMap_listingGeodesic_range_eq_gazeCircle`,
  `exists_listingGeodesic_range_eq_gazeCircle`:
  the gaze plane `Π(A, B, -i)`, gaze circle `S¹_{a,b} = S²_E ∩ Π(A, B, -i)`, and equality
  `χ(γ_{p,m}(ℝ)) = S¹_{a,b}` (Proposition 2(iii)).

## Source correspondence

- `samplepaper.tex:315, 327-343` (Section 2 Hopf orbit, Proposition 1, Proposition 2).

## Formalization notes

- In Proposition 2(i) (`samplepaper.tex:338`), uniqueness of the oriented geodesic through
  `a, b ∈ S⁺_L` requires `a ≠ b` (for `a = b`, infinitely many great circles pass through `a`,
  and `span(i + A, i + B)` is 1-dimensional rather than a plane).
- In Proposition 2(ii) (`samplepaper.tex:341`), `γ_{p,1}(t) = cos t • p + sin t • 1 =
  exp((π/2 - t) p)` coincides with the 1-parameter subgroup `t ↦ exp(t p)` up to the phase
  reparametrization `t ↦ π/2 - t`.
-/

public section

open scoped Quaternion RealInnerProductSpace

namespace Papers.arxiv_2306_15074

/-! ### Proposition 1: Hopf bundle on `S⁺_L` and Listing's section `σ` -/

/-- Explicit coordinate formula for `χ(a)` when `a ∈ S²_L` (`a.imI = 0`, `a.normSq = 1`). -/
theorem hopfMap_eq_of_mem_listingSphere {a : ℍ} (ha : a ∈ listingSphere) :
    hopfMap a =
      (2 * a.re ^ 2 - 1) • quatI + (2 * a.re * a.imK) • quatJ + (-2 * a.re * a.imJ) • quatK := by
  rcases mem_listingSphere_iff.mp ha with ⟨hnsq, himI⟩
  have hsum : a.re ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', himI, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hnsq
    linarith [sq a.re, sq a.imJ, sq a.imK]
  rw [hopfMap_coords]
  ext <;> simp [himI] <;> linarith

/-- **Proposition 1 (boundary)** (`samplepaper.tex:329`): `χ(p) = -i` for every `p ∈ S¹_L`. -/
theorem hopfMap_eq_neg_quatI_of_mem_listingCircle {p : ℍ} (hp : p ∈ listingCircle) :
    hopfMap p = -quatI := by
  rw [hopfMap_eq_of_mem_listingSphere (listingCircle_subset_listingSphere hp)]
  rcases mem_listingCircle_iff.mp hp with ⟨_, hre, _⟩
  ext <;> simp [hre]

/-- **Proposition 1 (boundary image)** (`samplepaper.tex:329`): `χ '' S¹_L = {-i}`. -/
theorem hopfMap_listingCircle_image : hopfMap '' listingCircle = {-quatI} := by
  ext y
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hopfMap_eq_neg_quatI_of_mem_listingCircle hp
  · rintro rfl
    exact ⟨quatJ, quatJ_mem_listingCircle,
      hopfMap_eq_neg_quatI_of_mem_listingCircle quatJ_mem_listingCircle⟩

/-- **Proposition 1 (mapping)** (`samplepaper.tex:328-329`): `χ` maps `S⁺_L` into `S̃²_E`. -/
theorem hopfMap_mapsTo_puncturedEyeSphere :
    Set.MapsTo hopfMap listingHemisphere puncturedEyeSphere := by
  intro a ha
  have ha_s2 : a ∈ listingSphere := listingHemisphere_subset_listingSphere ha
  have hre_pos : 0 < a.re := (mem_listingHemisphere_iff.mp ha).2.2
  have hA_eye : hopfMap a ∈ eyeSphere :=
    hopfMap_mem_eyeSphere (listingHemisphere_subset_unitQuatSphere ha)
  refine mem_puncturedEyeSphere_iff.mpr ⟨hA_eye, fun heq ↦ ?_⟩
  rw [hopfMap_eq_of_mem_listingSphere ha_s2] at heq
  have himI := congrArg QuaternionAlgebra.imI heq
  simp at himI
  nlinarith [sq_pos_of_pos hre_pos]

/-- Norm squared of `1 - A * i` for `A ∈ S²_E`: `‖1 - A * i‖² = 2 * (1 + A.imI)`. -/
theorem normSq_one_sub_mul_quatI {A : ℍ} (hA : A ∈ eyeSphere) :
    (1 - A * quatI).normSq = 2 * (1 + A.imI) := by
  rcases mem_eyeSphere_iff.mp hA with ⟨hre, hnsq⟩
  simp only [Quaternion.normSq_def', hre] at hnsq
  simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, quatI_re, quatI_imI, quatI_imJ, quatI_imK, hre]
  linarith [sq A.imI, sq A.imJ, sq A.imK]

/-- Norm of `1 - A * i` for `A ∈ S²_E`: `‖1 - A * i‖ = √(2 * (1 + A.imI))`. -/
private lemma norm_one_sub_mul_quatI {A : ℍ} (hA : A ∈ eyeSphere) :
    ‖1 - A * quatI‖ = Real.sqrt (2 * (1 + A.imI)) := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_one_sub_mul_quatI hA]

theorem norm_one_sub_mul_quatI_pos {A : ℍ} (hA : A ∈ puncturedEyeSphere) :
    0 < ‖1 - A * quatI‖ := by
  have hA_eye : A ∈ eyeSphere := (mem_puncturedEyeSphere_iff.mp hA).1
  have himI := (mem_puncturedEyeSphere_iff_imI_gt_neg_one hA_eye).mp hA
  rw [norm_one_sub_mul_quatI hA_eye]
  exact Real.sqrt_pos.mpr (by linarith)

/-- **Proposition 1 (section image)** (`samplepaper.tex:333`): `σ` maps `S̃²_E` into `S⁺_L`. -/
theorem listingSection_mapsTo_listingHemisphere :
    Set.MapsTo listingSection puncturedEyeSphere listingHemisphere := by
  intro A hA
  have hA_eye : A ∈ eyeSphere := (mem_puncturedEyeSphere_iff.mp hA).1
  have hre : A.re = 0 := (mem_eyeSphere_iff.mp hA_eye).1
  have himI := (mem_puncturedEyeSphere_iff_imI_gt_neg_one hA_eye).mp hA
  have hnorm_pos : 0 < ‖1 - A * quatI‖ := norm_one_sub_mul_quatI_pos hA
  rw [listingSection_def]
  refine mem_listingHemisphere_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Quaternion.normSq_smul, normSq_one_sub_mul_quatI hA_eye, norm_one_sub_mul_quatI hA_eye]
    have hpos : 0 < 2 * (1 + A.imI) := by linarith
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp [hre]
  · simp only [Quaternion.re_smul, Quaternion.re_sub, Quaternion.re_one, Quaternion.re_mul,
      quatI_re, quatI_imI, quatI_imJ, quatI_imK, hre, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hnorm_pos) (by linarith)

/-- **Proposition 1 (right inverse)** (`samplepaper.tex:328-333`): `χ(σ(A)) = A` for `A ∈ S̃²_E`. -/
theorem hopfMap_listingSection {A : ℍ} (hA : A ∈ puncturedEyeSphere) :
    hopfMap (listingSection A) = A := by
  have hA_eye : A ∈ eyeSphere := (mem_puncturedEyeSphere_iff.mp hA).1
  rcases mem_eyeSphere_iff.mp hA_eye with ⟨hre, hnsq⟩
  have hsq_sum : A.imI ^ 2 + A.imJ ^ 2 + A.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', hre, zero_pow (by decide : 2 ≠ 0), zero_add] at hnsq
    linarith [sq A.imI, sq A.imJ, sq A.imK]
  have himI := (mem_puncturedEyeSphere_iff_imI_gt_neg_one hA_eye).mp hA
  have hpos : 0 < 2 * (1 + A.imI) := by linarith
  have hs := listingSection_mapsTo_listingHemisphere hA
  rw [hopfMap_eq_of_mem_listingSphere (listingHemisphere_subset_listingSphere hs)]
  simp only [listingSection_def, norm_one_sub_mul_quatI hA_eye, Quaternion.re_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_one, Quaternion.imJ_one, Quaternion.imK_one,
    Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul, quatI_re, quatI_imI,
    quatI_imJ, quatI_imK, hre, smul_eq_mul]
  have hsqrt_sq : Real.sqrt (2 * (1 + A.imI)) ^ 2 = 2 * (1 + A.imI) := Real.sq_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (2 * (1 + A.imI)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  ext
  · simp [hre]
  · simp only [Quaternion.imI_add, Quaternion.imI_smul, quatI_imI, quatJ_imI, quatK_imI,
      smul_eq_mul, mul_one, mul_zero, add_zero]
    field_simp [hsqrt_ne]
    rw [hsqrt_sq]
    nlinarith
  · simp only [Quaternion.imJ_add, Quaternion.imJ_smul, quatI_imJ, quatJ_imJ, quatK_imJ,
      smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    field_simp [hsqrt_ne]
    rw [hsqrt_sq]
    ring
  · simp only [Quaternion.imK_add, Quaternion.imK_smul, quatI_imK, quatJ_imK, quatK_imK,
      smul_eq_mul, mul_zero, mul_one, zero_add]
    field_simp [hsqrt_ne]
    rw [hsqrt_sq]
    ring

/-- **Proposition 1 (left inverse)** (`samplepaper.tex:328-333`): `σ(χ(a)) = a` for `a ∈ S⁺_L`. -/
theorem listingSection_hopfMap {a : ℍ} (ha : a ∈ listingHemisphere) :
    listingSection (hopfMap a) = a := by
  rcases mem_listingHemisphere_iff.mp ha with ⟨hnsq, himI, hre_pos⟩
  have hsum : a.re ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', himI, zero_pow (by decide : 2 ≠ 0), add_zero] at hnsq
    linarith [sq a.re, sq a.imJ, sq a.imK]
  have hA := hopfMap_mapsTo_puncturedEyeSphere ha
  have hA_eye : hopfMap a ∈ eyeSphere := (mem_puncturedEyeSphere_iff.mp hA).1
  rw [listingSection_def, norm_one_sub_mul_quatI hA_eye,
    hopfMap_eq_of_mem_listingSphere (listingHemisphere_subset_listingSphere ha)]
  have hval : 2 * (1 + ((2 * a.re ^ 2 - 1) • quatI + (2 * a.re * a.imK) • quatJ +
      (-2 * a.re * a.imJ) • quatK).imI) = (2 * a.re) ^ 2 := by
    simp; ring
  rw [hval, Real.sqrt_sq (by linarith)]
  have ha_ne : a.re ≠ 0 := hre_pos.ne'
  ext
  · simp; field_simp [ha_ne]
  · simp [himI]
  · simp; field_simp [ha_ne]
  · simp; field_simp [ha_ne]

/-- **Section 2 (Hopf orbit)** (`samplepaper.tex:315`): `χ '' ℍ₁ = S²_E`. -/
theorem hopfMap_unitQuatSphere_image : hopfMap '' unitQuatSphere = eyeSphere := by
  ext A
  simp only [Set.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact hopfMap_mem_eyeSphere ha
  · intro hA
    by_cases hneg : A = -quatI
    · refine ⟨quatJ, quatJ_mem_unitQuatSphere, ?_⟩
      rw [hneg]
      exact hopfMap_eq_neg_quatI_of_mem_listingCircle quatJ_mem_listingCircle
    · have hA_punct : A ∈ puncturedEyeSphere := mem_puncturedEyeSphere_iff.mpr ⟨hA, hneg⟩
      exact ⟨listingSection A,
        listingHemisphere_subset_unitQuatSphere (listingSection_mapsTo_listingHemisphere hA_punct),
        hopfMap_listingSection hA_punct⟩

/-- **Proposition 1 (bijection)** (`samplepaper.tex:327-333`):
Explicit equivalence `S⁺_L ≃ S̃²_E`. -/
noncomputable def listingEquiv : listingHemisphere ≃ puncturedEyeSphere where
  toFun a := ⟨hopfMap a.1, hopfMap_mapsTo_puncturedEyeSphere a.2⟩
  invFun A := ⟨listingSection A.1, listingSection_mapsTo_listingHemisphere A.2⟩
  left_inv a := Subtype.ext (listingSection_hopfMap a.2)
  right_inv A := Subtype.ext (hopfMap_listingSection A.2)

/-- Continuity of `hopfMap : ℍ → ℍ`. -/
theorem continuous_hopfMap : Continuous hopfMap := by
  have h : hopfMap = fun a : ℍ ↦ a * quatI * star a := funext fun a ↦ by
    rw [hopfMap_def, quatAd_def]
  rw [h]
  exact ((continuous_id.mul continuous_const).mul continuous_star)

/-- Continuity of `listingSection` on `S̃²_E`. -/
theorem continuousOn_listingSection : ContinuousOn listingSection puncturedEyeSphere := by
  have h : listingSection = fun A : ℍ ↦ ‖1 - A * quatI‖⁻¹ • (1 - A * quatI) :=
    funext listingSection_def
  rw [h]
  have hsub : Continuous (fun A : ℍ ↦ (1 : ℍ) - A * quatI) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  refine (ContinuousOn.inv₀ hsub.norm.continuousOn ?_).smul hsub.continuousOn
  intro A hA
  exact (norm_one_sub_mul_quatI_pos hA).ne'

/-- **Proposition 1 (homeomorphism)** (`samplepaper.tex:327-333`): Homeomorphism `S⁺_L ≃ₜ S̃²_E`. -/
noncomputable def listingHomeomorph : listingHemisphere ≃ₜ puncturedEyeSphere where
  toEquiv := listingEquiv
  continuous_toFun := continuous_hopfMap.comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun :=
    (continuousOn_listingSection.comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _

/-- **Proposition 1 (smoothness of `χ`)** (`samplepaper.tex:328`): `χ : ℍ → ℍ` is `C^∞`. -/
theorem contDiff_hopfMap : ContDiff ℝ ⊤ hopfMap := by
  have h : hopfMap = fun a : ℍ ↦ a * quatI * star a := funext fun a ↦ by
    rw [hopfMap_def, quatAd_def]
  rw [h]
  let starCLM : ℍ →L[ℝ] ℍ :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r a ↦ by ext <;> simp
      cont := continuous_star }
  exact (contDiff_id.mul contDiff_const).mul starCLM.contDiff

/-- **Proposition 1 (smoothness of `σ`)** (`samplepaper.tex:333`): `σ` is `C^∞` on the open
hemisphere neighborhood `{A : ℍ | 0 < 1 + A.imI}` containing `S̃²_E`. -/
theorem contDiffOn_listingSection :
    ContDiffOn ℝ ⊤ listingSection {A : ℍ | 0 < 1 + A.imI} := by
  have h : listingSection = fun A : ℍ ↦ ‖1 - A * quatI‖⁻¹ • (1 - A * quatI) :=
    funext listingSection_def
  rw [h]
  have hsub : ContDiff ℝ ⊤ (fun A : ℍ ↦ (1 : ℍ) - A * quatI) :=
    contDiff_const.sub (contDiff_id.mul contDiff_const)
  have hne : ∀ A ∈ {A : ℍ | 0 < 1 + A.imI}, (1 : ℍ) - A * quatI ≠ 0 := by
    intro A hA heq
    have hre := congrArg QuaternionAlgebra.re heq
    simp only [Quaternion.re_sub, Quaternion.re_one, Quaternion.re_mul, quatI_re, quatI_imI,
      quatI_imJ, quatI_imK, Quaternion.re_zero] at hre
    linarith [show 0 < 1 + A.imI from hA]
  have hsub_on : ContDiffOn ℝ ⊤ (fun A : ℍ ↦ (1 : ℍ) - A * quatI) {A : ℍ | 0 < 1 + A.imI} :=
    hsub.contDiffOn
  refine ((ContDiffOn.norm (𝕜 := ℝ) (hf := hsub_on) (h0 := hne)).inv fun A hA ↦ ?_).smul
    hsub_on
  exact norm_ne_zero_iff.mpr (hne A hA)

/-- **Proposition 1 (open half-space containment)** (`samplepaper.tex:327-330`):
`S̃²_E ⊆ {A : ℍ | 0 < 1 + A.imI}`. -/
theorem puncturedEyeSphere_subset_openHalfSpace :
    puncturedEyeSphere ⊆ {A : ℍ | 0 < 1 + A.imI} := by
  intro A hA
  have hA_eye : A ∈ eyeSphere := (mem_puncturedEyeSphere_iff.mp hA).1
  have himI := (mem_puncturedEyeSphere_iff_imI_gt_neg_one hA_eye).mp hA
  change 0 < 1 + A.imI
  linarith

/-- **Proposition 1 (smoothness of `σ` on `S̃²_E`)** (`samplepaper.tex:327-330`):
`σ` is `C^∞` on `S̃²_E`. -/
theorem contDiffOn_listingSection_puncturedEyeSphere :
    ContDiffOn ℝ ⊤ listingSection puncturedEyeSphere :=
  contDiffOn_listingSection.mono puncturedEyeSphere_subset_openHalfSpace

/-! ### Proposition 2: Geodesics of Listing's sphere and gaze circles -/

/-- Canonical parametrization `γ_{p,m}(t) = cos t • p + sin t • m` of an oriented great circle
on Listing's sphere `S²_L` (`samplepaper.tex:339`). -/
noncomputable def listingGeodesic (p m : ℍ) (t : ℝ) : ℍ :=
  Real.cos t • p + Real.sin t • m

theorem listingGeodesic_def (p m : ℍ) (t : ℝ) :
    listingGeodesic p m t = Real.cos t • p + Real.sin t • m := by
  unfold listingGeodesic; rfl

@[simp] theorem listingGeodesic_zero (p m : ℍ) : listingGeodesic p m 0 = p := by
  simp [listingGeodesic_def]

@[simp] theorem listingGeodesic_pi_div_two (p m : ℍ) :
    listingGeodesic p m (Real.pi / 2) = m := by
  simp [listingGeodesic_def]

/-- The top point `m = exp(ψ q) = cos ψ + sin ψ • (i * p)` of a Listing geodesic
(`samplepaper.tex:340`). -/
noncomputable def listingTopPoint (p : ℍ) (ψ : ℝ) : ℍ :=
  NormedSpace.exp (ψ • (quatI * p))

theorem listingTopPoint_def (p : ℍ) (ψ : ℝ) :
    listingTopPoint p ψ = NormedSpace.exp (ψ • (quatI * p)) := by
  unfold listingTopPoint; rfl

/-- The rotation axis `v = m * star p = sin ψ • i - cos ψ • p` of a Listing geodesic
(`samplepaper.tex:340`). -/
noncomputable def listingGeodesicAxis (p : ℍ) (ψ : ℝ) : ℍ :=
  listingTopPoint p ψ * star p

theorem listingGeodesicAxis_def (p : ℍ) (ψ : ℝ) :
    listingGeodesicAxis p ψ = listingTopPoint p ψ * star p := by
  unfold listingGeodesicAxis; rfl

theorem quatI_mul_mem_listingCircle {p : ℍ} (hp : p ∈ listingCircle) :
    quatI * p ∈ listingCircle := by
  rcases mem_listingCircle_iff.mp hp with ⟨hnsq, hre, himI⟩
  refine mem_listingCircle_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [map_mul, normSq_quatI, hnsq, one_mul]
  · simp [hre, himI]
  · simp [hre, himI]

theorem listingTopPoint_eq {p : ℍ} (hp : p ∈ listingCircle) (ψ : ℝ) :
    listingTopPoint p ψ = (Real.cos ψ : ℍ) + Real.sin ψ • (quatI * p) := by
  rw [listingTopPoint_def]
  exact exp_smul_of_mem_eyeSphere
    (listingCircle_subset_eyeSphere (quatI_mul_mem_listingCircle hp)) ψ

theorem listingTopPoint_mem_listingHemisphere {p : ℍ} (hp : p ∈ listingCircle) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    listingTopPoint p ψ ∈ listingHemisphere := by
  rw [listingTopPoint_eq hp ψ]
  rcases mem_listingCircle_iff.mp hp with ⟨_, hp_re, hp_imI⟩
  rcases mem_listingCircle_iff.mp (quatI_mul_mem_listingCircle hp) with ⟨hq_nsq, hq_re, hq_imI⟩
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  refine mem_listingHemisphere_iff.mpr ⟨?_, ?_, ?_⟩
  · simp only [Quaternion.normSq_def', Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, hq_re, hq_imI, smul_eq_mul] at hq_nsq ⊢
    nlinarith [Real.cos_sq_add_sin_sq ψ, sq (quatI * p).imJ, sq (quatI * p).imK]
  · simp [hp_re]
  · simp [hp_re, hp_imI, hcos]

/-- Explicit formula `v = m * star p = sin ψ • i - cos ψ • p` (`samplepaper.tex:340`). -/
theorem listingGeodesicAxis_eq {p : ℍ} (hp : p ∈ listingCircle) (ψ : ℝ) :
    listingGeodesicAxis p ψ = Real.sin ψ • quatI - Real.cos ψ • p := by
  rcases mem_listingCircle_iff.mp hp with ⟨_, hre, himI⟩
  have hp_star : star p = -p := eyeSphere_star (listingCircle_subset_eyeSphere hp)
  have hp_sq : p * p = -1 := eyeSphere_mul_self (listingCircle_subset_eyeSphere hp)
  rw [listingGeodesicAxis_def, listingTopPoint_eq hp ψ, hp_star, add_mul, mul_neg,
    Quaternion.coe_mul_eq_smul, smul_mul_assoc, mul_neg, mul_assoc quatI p p, hp_sq]
  ext <;> simp [hre, himI]

theorem listingGeodesicAxis_mem_eyeSphere {p : ℍ} (hp : p ∈ listingCircle) (ψ : ℝ) :
    listingGeodesicAxis p ψ ∈ eyeSphere := by
  rcases mem_listingCircle_iff.mp hp with ⟨hnsq, hre, himI⟩
  rw [listingGeodesicAxis_eq hp ψ]
  simp only [Quaternion.normSq_def', hre, himI, zero_pow (by decide : 2 ≠ 0), zero_add] at hnsq
  refine mem_eyeSphere_iff.mpr ⟨?_, ?_⟩
  · simp [hre]
  · simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, quatI_re, quatI_imI, quatI_imJ, quatI_imK, hre, himI, smul_eq_mul]
    nlinarith [Real.cos_sq_add_sin_sq ψ, sq p.imJ, sq p.imK]

/-- **Proposition 2(i)** (`samplepaper.tex:339`): `γ_{p,m}(t) = exp(t v) * p`. -/
theorem listingGeodesic_eq_exp_mul {p : ℍ} (hp : p ∈ listingCircle) (ψ t : ℝ) :
    listingGeodesic p (listingTopPoint p ψ) t =
      NormedSpace.exp (t • listingGeodesicAxis p ψ) * p := by
  have hv_eye := listingGeodesicAxis_mem_eyeSphere hp ψ
  have hp_star : star p = -p := eyeSphere_star (listingCircle_subset_eyeSphere hp)
  have hp_sq : p * p = -1 := eyeSphere_mul_self (listingCircle_subset_eyeSphere hp)
  have hvp : listingGeodesicAxis p ψ * p = listingTopPoint p ψ := by
    rw [listingGeodesicAxis_def, mul_assoc, hp_star, neg_mul, hp_sq, neg_neg, mul_one]
  rw [listingGeodesic_def, exp_smul_of_mem_eyeSphere hv_eye t, add_mul,
    Quaternion.coe_mul_eq_smul, smul_mul_assoc, hvp]

/-- Every point on `γ_{p,m}` lies in Listing's sphere `S²_L`. -/
theorem listingGeodesic_mem_listingSphere {p : ℍ} (hp : p ∈ listingCircle) (ψ t : ℝ) :
    listingGeodesic p (listingTopPoint p ψ) t ∈ listingSphere := by
  rw [listingGeodesic_eq_exp_mul hp ψ t]
  have hexp_u1 := exp_smul_mem_unitQuatSphere (mem_eyeSphere_iff.mp
    (listingGeodesicAxis_mem_eyeSphere hp ψ)).1 t
  have hnsq := unitQuatSphere_mul hexp_u1
    (listingSphere_subset_unitQuatSphere (listingCircle_subset_listingSphere hp))
  refine mem_listingSphere_iff.mpr ⟨mem_unitQuatSphere_iff.mp hnsq, ?_⟩
  rw [← listingGeodesic_eq_exp_mul hp ψ t, listingGeodesic_def, listingTopPoint_eq hp ψ]
  rcases mem_listingCircle_iff.mp hp with ⟨_, hre, himI⟩
  simp [hre, himI]

/-- For `ψ ∈ (-π/2, π/2)` and `t ∈ (0, π)`, `γ_{p,m}(t) ∈ S⁺_L`. -/
theorem listingGeodesic_mem_listingHemisphere {p : ℍ} (hp : p ∈ listingCircle) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    listingGeodesic p (listingTopPoint p ψ) t ∈ listingHemisphere := by
  have hs2 := listingGeodesic_mem_listingSphere hp ψ t
  refine mem_listingHemisphere_iff.mpr
    ⟨(mem_listingSphere_iff.mp hs2).1, (mem_listingSphere_iff.mp hs2).2, ?_⟩
  rw [listingGeodesic_def, listingTopPoint_eq hp ψ]
  rcases mem_listingCircle_iff.mp hp with ⟨_, hre, himI⟩
  simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_coe, Quaternion.re_mul,
    quatI_re, quatI_imI, quatI_imJ, quatI_imK, hre, himI, smul_eq_mul]
  have hsin : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  simp only [mul_zero, zero_mul, sub_zero, zero_add, add_zero]
  exact mul_pos hsin hcos

/-- **Proposition 2(ii)** (`samplepaper.tex:341`): When `m = 1` (`ψ = 0`),
`γ_{p,1}(t) = exp((π/2 - t) • p)` reparametrizes the 1-parameter subgroup `s ↦ exp(s • p)`. -/
theorem listingGeodesic_top_one {p : ℍ} (hp : p ∈ listingCircle) (t : ℝ) :
    listingGeodesic p (listingTopPoint p 0) t = NormedSpace.exp ((Real.pi / 2 - t) • p) := by
  rw [listingGeodesic_def, listingTopPoint_eq hp 0,
    exp_smul_of_mem_eyeSphere (listingCircle_subset_eyeSphere hp) (Real.pi / 2 - t),
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  (ext <;> simp); ring

/-- **Proposition 2(iii)** (`samplepaper.tex:342`): Adjoint action along `exp(t • p)` is
`Ad_{exp(t • p)} = R^{2t}_p` in `SO(3)`. -/
theorem quatAdSO3_exp_listingCircle {p : ℍ} (hp : p ∈ listingCircle) (t : ℝ) :
    quatAdSO3 (exp_smul_mem_unitQuatSphere (mem_listingCircle_iff.mp hp).2.1 t) =
      rot3D (pureQuatToVec p) (2 * t) := by
  have h := quatAdSO3_exp_half (listingCircle_subset_eyeSphere hp) (2 * t)
  have h2 : 2 * t / 2 = t := by ring
  simpa [h2] using h

/-- **Proposition 2(iii)** (`samplepaper.tex:342`): The Hopf image of `γ_{p,m}(t)` is
`χ(γ_{p,m}(t)) = Ad_{exp(t • v)}(-i)`, rotating `-i` around axis `v` by angle `2t`. -/
theorem hopfMap_listingGeodesic {p : ℍ} (hp : p ∈ listingCircle) (ψ t : ℝ) :
    hopfMap (listingGeodesic p (listingTopPoint p ψ) t) =
      quatAd (NormedSpace.exp (t • listingGeodesicAxis p ψ)) (-quatI) := by
  rw [listingGeodesic_eq_exp_mul hp ψ t, hopfMap_equivariant,
    hopfMap_eq_neg_quatI_of_mem_listingCircle hp]

/-- Every point `χ(γ_{p,m}(t))` lies on the gaze circle `S²_E ∩ (-i + v⊥)`. -/
theorem hopfMap_listingGeodesic_mem_gazePlane {p : ℍ} (hp : p ∈ listingCircle) (ψ t : ℝ) :
    ⟪hopfMap (listingGeodesic p (listingTopPoint p ψ) t) - (-quatI),
      listingGeodesicAxis p ψ⟫ = 0 := by
  have hv := listingGeodesicAxis_mem_eyeSphere hp ψ
  rcases mem_eyeSphere_iff.mp hv with ⟨hv_re, hv_nsq⟩
  have hv_sum : (listingGeodesicAxis p ψ).imI ^ 2 + (listingGeodesicAxis p ψ).imJ ^ 2 +
      (listingGeodesicAxis p ψ).imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', hv_re, zero_pow (by decide : 2 ≠ 0), zero_add] at hv_nsq
    linarith [sq (listingGeodesicAxis p ψ).imI, sq (listingGeodesicAxis p ψ).imJ,
      sq (listingGeodesicAxis p ψ).imK]
  have hexp_u1 := exp_smul_mem_unitQuatSphere hv_re t
  have hcomm : quatAd (NormedSpace.exp (t • listingGeodesicAxis p ψ)) (listingGeodesicAxis p ψ) =
      listingGeodesicAxis p ψ := by
    rw [quatAd_def, exp_smul_of_mem_eyeSphere hv t]
    have hstar : star ((Real.cos t : ℍ) + Real.sin t • listingGeodesicAxis p ψ) =
        (Real.cos t : ℍ) - Real.sin t • listingGeodesicAxis p ψ := by
      simp [star_add, eyeSphere_star hv, sub_eq_add_neg]
    rw [hstar]
    have hv_sq : listingGeodesicAxis p ψ * listingGeodesicAxis p ψ = -1 := eyeSphere_mul_self hv
    have hsin1 : -(Real.sin t • (1 : ℍ)) = -(Real.sin t : ℍ) := by ext <;> simp
    calc ((Real.cos t : ℍ) + Real.sin t • listingGeodesicAxis p ψ) * listingGeodesicAxis p ψ *
            ((Real.cos t : ℍ) - Real.sin t • listingGeodesicAxis p ψ)
        = (Real.cos t • listingGeodesicAxis p ψ - (Real.sin t : ℍ)) *
            ((Real.cos t : ℍ) - Real.sin t • listingGeodesicAxis p ψ) := by
          rw [add_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc, hv_sq, smul_neg,
            hsin1, ← sub_eq_add_neg]
      _ = ((Real.cos t ^ 2 + Real.sin t ^ 2 : ℝ) : ℍ) * listingGeodesicAxis p ψ := by
          ext <;> simp [hv_re]
          · linear_combination (Real.sin t * Real.cos t) * hv_sum
          · linear_combination (listingGeodesicAxis p ψ).imI * Real.cos_sq_add_sin_sq t
          · linear_combination (listingGeodesicAxis p ψ).imJ * Real.cos_sq_add_sin_sq t
          · linear_combination (listingGeodesicAxis p ψ).imK * Real.cos_sq_add_sin_sq t
      _ = listingGeodesicAxis p ψ := by rw [Real.cos_sq_add_sin_sq]; simp
  rw [hopfMap_listingGeodesic hp ψ t, inner_sub_left]
  have h1 : ⟪quatAd (NormedSpace.exp (t • listingGeodesicAxis p ψ)) (-quatI),
      listingGeodesicAxis p ψ⟫ = ⟪-quatI, listingGeodesicAxis p ψ⟫ := by
    nth_rw 2 [← hcomm]
    exact inner_quatAd hexp_u1 (-quatI) (listingGeodesicAxis p ψ)
  rw [h1, sub_self]

private lemma listingGeodesic_unique {a b p : ℍ} {ψ t_a t_b : ℝ}
    (hp : p ∈ listingCircle) (hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hta0 : 0 < t_a) (htab : t_a < t_b) (htbpi : t_b < Real.pi)
    (hga : listingGeodesic p (listingTopPoint p ψ) t_a = a)
    (hgb : listingGeodesic p (listingTopPoint p ψ) t_b = b)
    {p' : ℍ} {ψ' t_a' t_b' : ℝ}
    (hp' : p' ∈ listingCircle) (hψ' : ψ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hta0' : 0 < t_a') (htab' : t_a' < t_b') (htbpi' : t_b' < Real.pi)
    (hga' : listingGeodesic p' (listingTopPoint p' ψ') t_a' = a)
    (hgb' : listingGeodesic p' (listingTopPoint p' ψ') t_b' = b) :
    p' = p ∧ ψ' = ψ ∧ t_a' = t_a ∧ t_b' = t_b := by
  have hcosψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  have hcosψ' : 0 < Real.cos ψ' := Real.cos_pos_of_mem_Ioo hψ'
  have hsinta : 0 < Real.sin t_a := Real.sin_pos_of_mem_Ioo ⟨hta0, htab.trans htbpi⟩
  have hdet : 0 < Real.sin (t_b - t_a) :=
    Real.sin_pos_of_mem_Ioo ⟨sub_pos.mpr htab, by linarith⟩
  have hdet' : 0 < Real.sin (t_b' - t_a') :=
    Real.sin_pos_of_mem_Ioo ⟨sub_pos.mpr htab', by linarith⟩
  have hp_lin : Real.sin (t_b - t_a) • p = Real.sin t_b • a - Real.sin t_a • b := by
    rw [← hga, ← hgb, listingGeodesic_def, listingGeodesic_def, Real.sin_sub]
    module
  have hp'_lin : Real.sin (t_b' - t_a') • p' = Real.sin t_b' • a - Real.sin t_a' • b := by
    rw [← hga', ← hgb', listingGeodesic_def, listingGeodesic_def, Real.sin_sub]
    module
  have hare : a.re = Real.sin t_a * Real.cos ψ := by
    rw [← hga, listingGeodesic_def, listingTopPoint_eq hp ψ]
    rcases mem_listingCircle_iff.mp hp with ⟨_, hpre, hpimI⟩
    simp [hpre, hpimI]
  have hbre : b.re = Real.sin t_b * Real.cos ψ := by
    rw [← hgb, listingGeodesic_def, listingTopPoint_eq hp ψ]
    rcases mem_listingCircle_iff.mp hp with ⟨_, hpre, hpimI⟩
    simp [hpre, hpimI]
  have hare' : a.re = Real.sin t_a' * Real.cos ψ' := by
    rw [← hga', listingGeodesic_def, listingTopPoint_eq hp' ψ']
    rcases mem_listingCircle_iff.mp hp' with ⟨_, hpre, hpimI⟩
    simp [hpre, hpimI]
  have hbre' : b.re = Real.sin t_b' * Real.cos ψ' := by
    rw [← hgb', listingGeodesic_def, listingTopPoint_eq hp' ψ']
    rcases mem_listingCircle_iff.mp hp' with ⟨_, hpre, hpimI⟩
    simp [hpre, hpimI]
  let w : ℍ := b.re • a - a.re • b
  have hw_eq1 : w = (Real.cos ψ * Real.sin (t_b - t_a)) • p := by
    simp only [w, hare, hbre]
    calc (Real.sin t_b * Real.cos ψ) • a - (Real.sin t_a * Real.cos ψ) • b
        = Real.cos ψ • (Real.sin t_b • a - Real.sin t_a • b) := by module
      _ = (Real.cos ψ * Real.sin (t_b - t_a)) • p := by rw [← hp_lin, smul_smul]
  have hw_eq2 : w = (Real.cos ψ' * Real.sin (t_b' - t_a')) • p' := by
    simp only [w, hare', hbre']
    calc (Real.sin t_b' * Real.cos ψ') • a - (Real.sin t_a' * Real.cos ψ') • b
        = Real.cos ψ' • (Real.sin t_b' • a - Real.sin t_a' • b) := by module
      _ = (Real.cos ψ' * Real.sin (t_b' - t_a')) • p' := by rw [← hp'_lin, smul_smul]
  have hp_eq : p' = p := by
    have c1_pos : 0 < Real.cos ψ * Real.sin (t_b - t_a) := mul_pos hcosψ hdet
    have c2_pos : 0 < Real.cos ψ' * Real.sin (t_b' - t_a') := mul_pos hcosψ' hdet'
    have hrel : (Real.cos ψ' * Real.sin (t_b' - t_a')) • p' =
        (Real.cos ψ * Real.sin (t_b - t_a)) • p := by rw [← hw_eq2, hw_eq1]
    have hnsq := congrArg Quaternion.normSq hrel
    simp only [Quaternion.normSq_smul, (mem_listingCircle_iff.mp hp').1,
      (mem_listingCircle_iff.mp hp).1, mul_one] at hnsq
    have hceq : Real.cos ψ' * Real.sin (t_b' - t_a') = Real.cos ψ * Real.sin (t_b - t_a) := by
      nlinarith
    rw [hceq] at hrel
    exact smul_right_injective ℍ c1_pos.ne' hrel
  rw [hp_eq] at hga' hgb'
  have hinner_top : ∀ (φ : ℝ), ⟪(Real.cos φ : ℍ) + Real.sin φ • (quatI * p), p⟫ = 0 := by
    intro φ
    rcases mem_listingCircle_iff.mp hp with ⟨_, hp_re, hp_imI⟩
    simp [Quaternion.inner_def, hp_re, hp_imI]; ring
  have hap : ⟪a, p⟫ = Real.cos t_a := by
    rw [← hga, listingGeodesic_def, listingTopPoint_eq hp ψ, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, Quaternion.inner_self,
      (mem_listingCircle_iff.mp hp).1, hinner_top ψ, mul_one, mul_zero, add_zero]
  have hap' : ⟪a, p⟫ = Real.cos t_a' := by
    rw [← hga', listingGeodesic_def, listingTopPoint_eq hp ψ', inner_add_left,
      real_inner_smul_left, real_inner_smul_left, Quaternion.inner_self,
      (mem_listingCircle_iff.mp hp).1, hinner_top ψ', mul_one, mul_zero, add_zero]
  have hta_eq : t_a' = t_a :=
    Real.injOn_cos ⟨hta0'.le, (htab'.trans htbpi').le⟩ ⟨hta0.le, (htab.trans htbpi).le⟩
      (hap'.symm.trans hap)
  have hbp : ⟪b, p⟫ = Real.cos t_b := by
    rw [← hgb, listingGeodesic_def, listingTopPoint_eq hp ψ, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, Quaternion.inner_self,
      (mem_listingCircle_iff.mp hp).1, hinner_top ψ, mul_one, mul_zero, add_zero]
  have hbp' : ⟪b, p⟫ = Real.cos t_b' := by
    rw [← hgb', listingGeodesic_def, listingTopPoint_eq hp ψ', inner_add_left,
      real_inner_smul_left, real_inner_smul_left, Quaternion.inner_self,
      (mem_listingCircle_iff.mp hp).1, hinner_top ψ', mul_one, mul_zero, add_zero]
  have htb_eq : t_b' = t_b :=
    Real.injOn_cos ⟨(hta0'.trans htab').le, htbpi'.le⟩ ⟨(hta0.trans htab).le, htbpi.le⟩
      (hbp'.symm.trans hbp)
  rw [hta_eq] at hga' hare'
  have hm_eq : listingTopPoint p ψ' = listingTopPoint p ψ := by
    have h1 : Real.sin t_a • listingTopPoint p ψ' = Real.sin t_a • listingTopPoint p ψ := by
      have := hga'.trans hga.symm
      rw [listingGeodesic_def, listingGeodesic_def] at this
      exact add_left_cancel this
    exact smul_right_injective ℍ hsinta.ne' h1
  have hsinψ_eq : Real.sin ψ' = Real.sin ψ := by
    rw [listingTopPoint_eq hp ψ', listingTopPoint_eq hp ψ] at hm_eq
    have hc : (Real.cos ψ' : ℍ) = (Real.cos ψ : ℍ) := by
      have : Real.cos ψ' = Real.cos ψ := mul_left_cancel₀ hsinta.ne' (hare'.symm.trans hare)
      rw [this]
    rw [hc] at hm_eq
    have h1 := add_left_cancel hm_eq
    have hqp_ne : quatI * p ≠ 0 := by
      intro h0
      have := (mem_listingCircle_iff.mp (quatI_mul_mem_listingCircle hp)).1
      simp [h0] at this
    exact smul_left_injective ℝ hqp_ne h1
  exact ⟨hp_eq, Real.injOn_sin ⟨hψ'.1.le, hψ'.2.le⟩ ⟨hψ.1.le, hψ.2.le⟩ hsinψ_eq, hta_eq, htb_eq⟩

private lemma orth_decomp_listing {p : ℍ} (hp : p ∈ listingCircle) {x : ℍ} (hx : x.imI = 0) :
    x = ⟪x, p⟫ • p + (x.re : ℍ) + ⟪x, quatI * p⟫ • (quatI * p) := by
  rcases mem_listingCircle_iff.mp hp with ⟨hp_nsq, hp_re, hp_imI⟩
  have hjk : p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', hp_re, hp_imI, zero_pow (by decide : 2 ≠ 0),
      zero_add] at hp_nsq
    linarith [sq p.imJ, sq p.imK]
  ext
  · simp [Quaternion.inner_def, hp_re, hp_imI, hx]
  · simp [Quaternion.inner_def, hp_re, hp_imI, hx]
  · simp only [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_coe, Quaternion.inner_def,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      quatI_re, quatI_imI, quatI_imJ, quatI_imK, hp_re, hp_imI, hx, smul_eq_mul, add_zero]
    linear_combination (-x.imJ) * hjk
  · simp only [Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_coe, Quaternion.inner_def,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      quatI_re, quatI_imI, quatI_imJ, quatI_imK, hp_re, hp_imI, hx, smul_eq_mul, add_zero]
    linear_combination (-x.imK) * hjk

private lemma span_top_coords {p : ℍ} (hp : p ∈ listingCircle) {ψ : ℝ} (hcos : 0 < Real.cos ψ)
    {x : ℍ} (hx_imI : x.imI = 0) (htan : Real.sin ψ / Real.cos ψ = ⟪x, quatI * p⟫ / x.re)
    (hx_re : x.re ≠ 0) :
    x = ⟪x, p⟫ • p + (x.re / Real.cos ψ) • listingTopPoint p ψ := by
  conv_lhs => rw [orth_decomp_listing hp hx_imI]
  rw [listingTopPoint_eq hp ψ, smul_add, smul_smul]
  have hc : (x.re / Real.cos ψ) • (Real.cos ψ : ℍ) = (x.re : ℍ) := by
    have hmul : x.re / Real.cos ψ * Real.cos ψ = x.re := div_mul_cancel₀ _ hcos.ne'
    ext <;> simp [hmul]
  have hs : x.re / Real.cos ψ * Real.sin ψ = ⟪x, quatI * p⟫ := by
    calc x.re / Real.cos ψ * Real.sin ψ = x.re * (Real.sin ψ / Real.cos ψ) := by ring
      _ = x.re * (⟪x, quatI * p⟫ / x.re) := by rw [htan]
      _ = ⟪x, quatI * p⟫ := mul_div_cancel₀ _ hx_re
  rw [hc, hs, add_assoc]

private lemma unit_top_coords {p : ℍ} (hp : p ∈ listingCircle) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {x : ℍ} (hx_nsq : x.normSq = 1)
    {c₁ c₂ : ℝ} (hx_eq : x = c₁ • p + c₂ • listingTopPoint p ψ) :
    c₁ ^ 2 + c₂ ^ 2 = 1 := by
  have hm_hemi := listingTopPoint_mem_listingHemisphere hp hψ
  have hpq : ⟪p, listingTopPoint p ψ⟫ = 0 := by
    rcases mem_listingCircle_iff.mp hp with ⟨_, hp_re, hp_imI⟩
    simp [listingTopPoint_eq hp ψ, Quaternion.inner_def, hp_re, hp_imI]; ring
  have hnsq := congrArg Quaternion.normSq hx_eq
  rw [hx_nsq, Quaternion.normSq_add, Quaternion.normSq_smul, Quaternion.normSq_smul,
    (mem_listingCircle_iff.mp hp).1, (mem_listingHemisphere_iff.mp hm_hemi).1,
    mul_one, mul_one] at hnsq
  have hcross : (c₁ • p * star (c₂ • listingTopPoint p ψ)).re = 0 := by
    have h1 : (c₁ • p * star (c₂ • listingTopPoint p ψ)).re =
        c₁ * c₂ * ⟪p, listingTopPoint p ψ⟫ := by
      simp [Quaternion.inner_def]; ring
    rw [h1, hpq, mul_zero]
  linarith

private lemma arccos_param_of_unit {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hunit : c₁ ^ 2 + c₂ ^ 2 = 1) :
    Real.arccos c₁ ∈ Set.Ioo 0 Real.pi ∧
      Real.cos (Real.arccos c₁) = c₁ ∧ Real.sin (Real.arccos c₁) = c₂ := by
  have hc₁_lo : -1 ≤ c₁ := by nlinarith [sq_pos_of_pos hc₂]
  have hc₁_hi : c₁ ≤ 1 := by nlinarith [sq_pos_of_pos hc₂]
  have hcos : Real.cos (Real.arccos c₁) = c₁ := Real.cos_arccos hc₁_lo hc₁_hi
  have hsin_nn : 0 ≤ Real.sin (Real.arccos c₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsin_sq : Real.sin (Real.arccos c₁) ^ 2 = c₂ ^ 2 := by
    have htrig := Real.cos_sq_add_sin_sq (Real.arccos c₁)
    have hcsq : Real.cos (Real.arccos c₁) ^ 2 = c₁ ^ 2 := by rw [hcos]
    linarith
  have hsin : Real.sin (Real.arccos c₁) = c₂ := by nlinarith
  have hc₁_lt : c₁ < 1 := by nlinarith [sq_pos_of_pos hc₂]
  have hc₁_gt : -1 < c₁ := by nlinarith [sq_pos_of_pos hc₂]
  exact ⟨⟨Real.arccos_pos.mpr hc₁_lt, Real.arccos_lt_pi.mpr hc₁_gt⟩, hcos, hsin⟩

/-- **Proposition 2(i)** (`samplepaper.tex:338-340`): Any two distinct points `a, b ∈ S⁺_L`
lie on a unique oriented geodesic `γ_{p,m}` of Listing's sphere (`p ∈ S¹_L`,
`ψ ∈ (-π/2, π/2)`, `0 < t_a < t_b < π`). -/
theorem existsUnique_listingGeodesic {a b : ℍ} (ha : a ∈ listingHemisphere)
    (hb : b ∈ listingHemisphere) (hab : a ≠ b) :
    ∃ (p : ℍ) (ψ t_a t_b : ℝ),
      p ∈ listingCircle ∧
      ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      0 < t_a ∧ t_a < t_b ∧ t_b < Real.pi ∧
      listingGeodesic p (listingTopPoint p ψ) t_a = a ∧
      listingGeodesic p (listingTopPoint p ψ) t_b = b ∧
      ∀ (p' : ℍ) (ψ' t_a' t_b' : ℝ),
        p' ∈ listingCircle →
        ψ' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
        0 < t_a' → t_a' < t_b' → t_b' < Real.pi →
        listingGeodesic p' (listingTopPoint p' ψ') t_a' = a →
        listingGeodesic p' (listingTopPoint p' ψ') t_b' = b →
        p' = p ∧ ψ' = ψ ∧ t_a' = t_a ∧ t_b' = t_b := by
  rcases mem_listingHemisphere_iff.mp ha with ⟨ha_nsq, ha_imI, ha_re⟩
  rcases mem_listingHemisphere_iff.mp hb with ⟨hb_nsq, hb_imI, hb_re⟩
  let w : ℍ := b.re • a - a.re • b
  have hw_re : w.re = 0 := by simp [w]; ring
  have hw_imI : w.imI = 0 := by simp [w, ha_imI, hb_imI]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hrel : b.re • a = a.re • b := sub_eq_zero.mp hw0
    have hnsq := congrArg Quaternion.normSq hrel
    simp only [Quaternion.normSq_smul, ha_nsq, hb_nsq, mul_one] at hnsq
    have hre_eq : b.re = a.re := by nlinarith
    rw [hre_eq] at hrel
    exact hab (smul_right_injective ℍ ha_re.ne' hrel)
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let p₀ : ℍ := ‖w‖⁻¹ • w
  have hp₀_circle : p₀ ∈ listingCircle := by
    refine mem_listingCircle_iff.mpr ⟨?_, by simp [p₀, hw_re], by simp [p₀, hw_imI]⟩
    rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self, inv_pow, ← sq,
      inv_mul_cancel₀ (pow_ne_zero 2 hw_norm_pos.ne')]
  have hw_q₀ : ⟪w, quatI * p₀⟫ = 0 := by
    have hwp₀ : w = ‖w‖ • p₀ := by simp [p₀, smul_smul, mul_inv_cancel₀ hw_norm_pos.ne']
    rw [hwp₀, real_inner_smul_left]
    have hpq : ⟪p₀, quatI * p₀⟫ = 0 := by
      rcases mem_listingCircle_iff.mp hp₀_circle with ⟨_, hp_re, hp_imI⟩
      simp [Quaternion.inner_def, hp_re, hp_imI]; ring
    rw [hpq, mul_zero]
  have ha_q₀_rel : b.re * ⟪a, quatI * p₀⟫ = a.re * ⟪b, quatI * p₀⟫ := by
    have : ⟪w, quatI * p₀⟫ = b.re * ⟪a, quatI * p₀⟫ - a.re * ⟪b, quatI * p₀⟫ := by
      simp [w, inner_sub_left, real_inner_smul_left]
    linarith
  let ψ : ℝ := Real.arctan (⟪a, quatI * p₀⟫ / a.re)
  have hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcosψ_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  have htanψ_a : Real.sin ψ / Real.cos ψ = ⟪a, quatI * p₀⟫ / a.re := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have htanψ_b : Real.sin ψ / Real.cos ψ = ⟪b, quatI * p₀⟫ / b.re := by
    rw [htanψ_a, div_eq_div_iff ha_re.ne' hb_re.ne']
    linarith
  have ha_span := span_top_coords hp₀_circle hcosψ_pos ha_imI htanψ_a ha_re.ne'
  have hb_span := span_top_coords hp₀_circle hcosψ_pos hb_imI htanψ_b hb_re.ne'
  obtain ⟨hsa_Ioo, hsa_cos, hsa_sin⟩ :=
    arccos_param_of_unit (div_pos ha_re hcosψ_pos) (unit_top_coords hp₀_circle hψ ha_nsq ha_span)
  obtain ⟨hsb_Ioo, hsb_cos, hsb_sin⟩ :=
    arccos_param_of_unit (div_pos hb_re hcosψ_pos) (unit_top_coords hp₀_circle hψ hb_nsq hb_span)
  have hsa_ne : Real.arccos ⟪a, p₀⟫ ≠ Real.arccos ⟪b, p₀⟫ := fun heq ↦ hab <| by
    rw [ha_span, hb_span, ← hsa_cos, ← hsa_sin, ← hsb_cos, ← hsb_sin, heq]
  rcases lt_or_gt_of_ne hsa_ne with hlt | hgt
  · have hga : listingGeodesic p₀ (listingTopPoint p₀ ψ) (Real.arccos ⟪a, p₀⟫) = a := by
      rw [listingGeodesic_def, hsa_cos, hsa_sin]; exact ha_span.symm
    have hgb : listingGeodesic p₀ (listingTopPoint p₀ ψ) (Real.arccos ⟪b, p₀⟫) = b := by
      rw [listingGeodesic_def, hsb_cos, hsb_sin]; exact hb_span.symm
    exact ⟨p₀, ψ, Real.arccos ⟪a, p₀⟫, Real.arccos ⟪b, p₀⟫, hp₀_circle, hψ,
      hsa_Ioo.1, hlt, hsb_Ioo.2, hga, hgb,
      fun p' ψ' t_a' t_b' hp' hψ' hta0' htab' htbpi' hga' hgb' ↦
        listingGeodesic_unique hp₀_circle hψ hsa_Ioo.1 hlt hsb_Ioo.2 hga hgb
          hp' hψ' hta0' htab' htbpi' hga' hgb'⟩
  · let p₁ : ℍ := -p₀
    have hp₁_circle : p₁ ∈ listingCircle := by
      rcases mem_listingCircle_iff.mp hp₀_circle with ⟨h1, h2, h3⟩
      exact mem_listingCircle_iff.mpr ⟨by simp [p₁, h1], by simp [p₁, h2], by simp [p₁, h3]⟩
    have hm_neg : listingTopPoint p₁ (-ψ) = listingTopPoint p₀ ψ := by
      rw [listingTopPoint_eq hp₁_circle (-ψ), listingTopPoint_eq hp₀_circle ψ]
      simp [p₁, Real.cos_neg, Real.sin_neg]
    have hga₁ :
        listingGeodesic p₁ (listingTopPoint p₁ (-ψ)) (Real.pi - Real.arccos ⟪a, p₀⟫) = a := by
      rw [listingGeodesic_def, hm_neg, Real.cos_pi_sub, Real.sin_pi_sub, hsa_cos, hsa_sin]
      calc (-⟪a, p₀⟫) • p₁ + (a.re / Real.cos ψ) • listingTopPoint p₀ ψ
          = ⟪a, p₀⟫ • p₀ + (a.re / Real.cos ψ) • listingTopPoint p₀ ψ := by simp [p₁]
        _ = a := ha_span.symm
    have hgb₁ :
        listingGeodesic p₁ (listingTopPoint p₁ (-ψ)) (Real.pi - Real.arccos ⟪b, p₀⟫) = b := by
      rw [listingGeodesic_def, hm_neg, Real.cos_pi_sub, Real.sin_pi_sub, hsb_cos, hsb_sin]
      calc (-⟪b, p₀⟫) • p₁ + (b.re / Real.cos ψ) • listingTopPoint p₀ ψ
          = ⟪b, p₀⟫ • p₀ + (b.re / Real.cos ψ) • listingTopPoint p₀ ψ := by simp [p₁]
        _ = b := hb_span.symm
    have hψ₁ : -ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
    refine ⟨p₁, -ψ, Real.pi - Real.arccos ⟪a, p₀⟫, Real.pi - Real.arccos ⟪b, p₀⟫, hp₁_circle, hψ₁,
      sub_pos.mpr hsa_Ioo.2, sub_lt_sub_left hgt Real.pi, sub_lt_self Real.pi hsb_Ioo.1,
      hga₁, hgb₁,
      fun p' ψ' t_a' t_b' hp' hψ' hta0' htab' htbpi' hga' hgb' ↦
        listingGeodesic_unique hp₁_circle hψ₁
          (sub_pos.mpr hsa_Ioo.2) (sub_lt_sub_left hgt Real.pi) (sub_lt_self Real.pi hsb_Ioo.1)
          hga₁ hgb₁ hp' hψ' hta0' htab' htbpi' hga' hgb'⟩

/-! ### Gaze planes, gaze circles, and `SO(3)` rotation action (Proposition 2(iii)) -/

open Matrix

/-- The gaze plane `Π(A, B, -i) = -i + span(i + A, i + B)` (`samplepaper.tex:342, 378`). -/
def gazePlane (A B : ℍ) : Set ℍ :=
  {X : ℍ | X + quatI ∈ Submodule.span ℝ ({quatI + A, quatI + B} : Set ℍ)}

theorem gazePlane_def (A B : ℍ) :
    gazePlane A B =
      {X : ℍ | X + quatI ∈ Submodule.span ℝ ({quatI + A, quatI + B} : Set ℍ)} := by
  unfold gazePlane; rfl

@[simp] theorem mem_gazePlane_iff {A B X : ℍ} :
    X ∈ gazePlane A B ↔ X + quatI ∈ Submodule.span ℝ ({quatI + A, quatI + B} : Set ℍ) := by
  rw [gazePlane_def]; rfl

/-- The gaze circle `S¹(A, B) = S²_E ∩ Π(A, B, -i)` (`samplepaper.tex:342, 378`). -/
def gazeCircle (A B : ℍ) : Set ℍ := eyeSphere ∩ gazePlane A B

theorem gazeCircle_def (A B : ℍ) : gazeCircle A B = eyeSphere ∩ gazePlane A B := by
  unfold gazeCircle; rfl

@[simp] theorem mem_gazeCircle_iff {A B X : ℍ} :
    X ∈ gazeCircle A B ↔ X ∈ eyeSphere ∧ X ∈ gazePlane A B := by
  rw [gazeCircle_def]; rfl

/-- **Proposition 2(iii)** (`samplepaper.tex:342`): In `ℝ³ ≅ E³`, the Hopf image of
`γ_{p,m}(t)` is the `SO(3)` rotation `R^{2t}_v(-i)` of `-i` around axis `v` by angle `2t`. -/
theorem hopfMap_listingGeodesic_rot3D {p : ℍ} (hp : p ∈ listingCircle) (ψ t : ℝ) :
    pureQuatToVec (hopfMap (listingGeodesic p (listingTopPoint p ψ) t)) =
      (rot3D (pureQuatToVec (listingGeodesicAxis p ψ)) (2 * t) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        pureQuatToVec (-quatI) := by
  rw [hopfMap_listingGeodesic hp ψ t]
  have hv := listingGeodesicAxis_mem_eyeSphere hp ψ
  have hv_re : (listingGeodesicAxis p ψ).re = 0 := (mem_eyeSphere_iff.mp hv).1
  have hexp_u1 := exp_smul_mem_unitQuatSphere hv_re t
  have hrot := quatAdSO3_exp_half hv (2 * t)
  have hhalf : 2 * t / 2 = t := by ring
  have hmat :
      (rot3D (pureQuatToVec (listingGeodesicAxis p ψ)) (2 * t) : Matrix (Fin 3) (Fin 3) ℝ) =
        (quatAdSO3 hexp_u1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hso3 :
        quatAdSO3 hexp_u1 = rot3D (pureQuatToVec (listingGeodesicAxis p ψ)) (2 * t) := by
      simpa [hhalf] using hrot
    exact congrArg Subtype.val hso3.symm
  have hnegi_re : (-quatI).re = 0 := by simp
  have hofLp : ∀ x : ℍ, (pureQuatToVec x).ofLp = Quaternion.imVec x :=
    fun x ↦ funext fun i ↦ pureQuatToVec_apply x i
  rw [hmat, hofLp, hofLp, quatAdSO3_mulVec hexp_u1 hnegi_re]

private lemma quatAd_exp_self {v : ℍ} (hv : v ∈ eyeSphere) (t : ℝ) :
    quatAd (NormedSpace.exp (t • v)) v = v := by
  rcases mem_eyeSphere_iff.mp hv with ⟨hv_re, hv_nsq⟩
  have hv_sum : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', hv_re, zero_pow (by decide : 2 ≠ 0), zero_add] at hv_nsq
    linarith [sq v.imI, sq v.imJ, sq v.imK]
  rw [quatAd_def, exp_smul_of_mem_eyeSphere hv t]
  have hstar : star ((Real.cos t : ℍ) + Real.sin t • v) =
      (Real.cos t : ℍ) - Real.sin t • v := by
    simp [star_add, eyeSphere_star hv, sub_eq_add_neg]
  rw [hstar]
  have hv_sq : v * v = -1 := eyeSphere_mul_self hv
  have hsin1 : -(Real.sin t • (1 : ℍ)) = -(Real.sin t : ℍ) := by ext <;> simp
  calc ((Real.cos t : ℍ) + Real.sin t • v) * v * ((Real.cos t : ℍ) - Real.sin t • v)
      = (Real.cos t • v - (Real.sin t : ℍ)) * ((Real.cos t : ℍ) - Real.sin t • v) := by
        rw [add_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc, hv_sq, smul_neg,
          hsin1, ← sub_eq_add_neg]
    _ = ((Real.cos t ^ 2 + Real.sin t ^ 2 : ℝ) : ℍ) * v := by
        ext <;> simp [hv_re]
        · linear_combination (Real.sin t * Real.cos t) * hv_sum
        · linear_combination v.imI * Real.cos_sq_add_sin_sq t
        · linear_combination v.imJ * Real.cos_sq_add_sin_sq t
        · linear_combination v.imK * Real.cos_sq_add_sin_sq t
    _ = v := by rw [Real.cos_sq_add_sin_sq]; simp

private lemma quatAd_exp_orth {v e₁ : ℍ} (hv : v ∈ eyeSphere) (he₁ : e₁ ∈ eyeSphere)
    (hve₁ : ⟪v, e₁⟫ = 0) (t : ℝ) :
    quatAd (NormedSpace.exp (t • v)) e₁ =
      Real.cos (2 * t) • e₁ + Real.sin (2 * t) • (v * e₁) := by
  have hv_re : v.re = 0 := (mem_eyeSphere_iff.mp hv).1
  have he₁_re : e₁.re = 0 := (mem_eyeSphere_iff.mp he₁).1
  have hanti : e₁ * v = -(v * e₁) :=
    eyeSphere_anticommute_of_inner_eq_zero he₁_re hv_re (by rw [real_inner_comm, hve₁])
  have hv_sq : v * v = -1 := eyeSphere_mul_self hv
  have he₂v : (v * e₁) * v = e₁ := by
    calc (v * e₁) * v = (-(e₁ * v)) * v := by rw [hanti, neg_neg]
      _ = -(e₁ * (v * v)) := by rw [neg_mul, mul_assoc]
      _ = -(e₁ * (-1)) := by rw [hv_sq]
      _ = e₁ := by simp
  rw [quatAd_def, exp_smul_of_mem_eyeSphere hv t]
  have hstar : star ((Real.cos t : ℍ) + Real.sin t • v) =
      (Real.cos t : ℍ) - Real.sin t • v := by
    simp [star_add, eyeSphere_star hv, sub_eq_add_neg]
  rw [hstar]
  have h1 : ((Real.cos t : ℍ) + Real.sin t • v) * e₁ =
      Real.cos t • e₁ + Real.sin t • (v * e₁) := by
    rw [add_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc]
  rw [h1, mul_sub, add_mul, add_mul, Quaternion.mul_coe_eq_smul, Quaternion.mul_coe_eq_smul,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hanti, he₂v,
    smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul]
  have hcos2 : Real.cos (2 * t) = Real.cos t * Real.cos t - Real.sin t * Real.sin t := by
    rw [Real.cos_two_mul]
    linear_combination Real.cos_sq_add_sin_sq t
  have hsin2 : Real.sin (2 * t) = Real.sin t * Real.cos t + Real.cos t * Real.sin t := by
    rw [Real.sin_two_mul]; ring
  rw [hcos2, hsin2]
  module

private lemma mul_mem_eyeSphere_of_orth {u w : ℍ} (hu : u ∈ eyeSphere) (hw : w ∈ eyeSphere)
    (huw : ⟪u, w⟫ = 0) :
    u * w ∈ eyeSphere ∧ ⟪u, u * w⟫ = 0 ∧ ⟪w, u * w⟫ = 0 := by
  have hu_re : u.re = 0 := (mem_eyeSphere_iff.mp hu).1
  have hw_re : w.re = 0 := (mem_eyeSphere_iff.mp hw).1
  have huw_re : (u * w).re = 0 := by
    have h1 : ⟪u, w⟫ = -(u * w).re := by
      rw [Quaternion.inner_def, eyeSphere_star hw, mul_neg, Quaternion.re_neg]
    linarith
  have huw_eye : u * w ∈ eyeSphere := by
    refine mem_eyeSphere_iff.mpr ⟨huw_re, ?_⟩
    rw [map_mul, (mem_eyeSphere_iff.mp hu).2, (mem_eyeSphere_iff.mp hw).2, mul_one]
  have hu_uw : ⟪u, u * w⟫ = 0 := by
    rw [Quaternion.inner_def, eyeSphere_star huw_eye, mul_neg, Quaternion.re_neg, ← mul_assoc,
      eyeSphere_mul_self hu, neg_mul, one_mul, Quaternion.re_neg, hw_re, neg_zero, neg_zero]
  have hw_uw : ⟪w, u * w⟫ = 0 := by
    rw [Quaternion.inner_def, eyeSphere_star huw_eye,
      eyeSphere_anticommute_of_inner_eq_zero hu_re hw_re huw, neg_neg, ← mul_assoc,
      eyeSphere_mul_self hw, neg_mul, one_mul, Quaternion.re_neg, hu_re, neg_zero]
  exact ⟨huw_eye, hu_uw, hw_uw⟩

private lemma orthonormal_pureQuat_decomp {u₀ u₁ u₂ : ℍ}
    (hu₀ : u₀ ∈ eyeSphere) (hu₁ : u₁ ∈ eyeSphere) (hu₂ : u₂ ∈ eyeSphere)
    (h01 : ⟪u₀, u₁⟫ = 0) (h02 : ⟪u₀, u₂⟫ = 0) (h12 : ⟪u₁, u₂⟫ = 0)
    {x : ℍ} (hx : x.re = 0) :
    x = ⟪x, u₀⟫ • u₀ + ⟪x, u₁⟫ • u₁ + ⟪x, u₂⟫ • u₂ := by
  have hu₀_re : u₀.re = 0 := (mem_eyeSphere_iff.mp hu₀).1
  have hu₁_re : u₁.re = 0 := (mem_eyeSphere_iff.mp hu₁).1
  have hu₂_re : u₂.re = 0 := (mem_eyeSphere_iff.mp hu₂).1
  let b : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![pureQuatToVec u₀, pureQuatToVec u₁, pureQuatToVec u₂]
  have h00 : ⟪u₀, u₀⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hu₀).2]
  have h11 : ⟪u₁, u₁⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hu₁).2]
  have h22 : ⟪u₂, u₂⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hu₂).2]
  have hon : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [b]
    · rw [inner_pureQuatToVec hu₀_re hu₀_re, h00]
    · simp [inner_pureQuatToVec, hu₀_re, hu₁_re, h01]
    · simp [inner_pureQuatToVec, hu₀_re, hu₂_re, h02]
    · simp [inner_pureQuatToVec, hu₁_re, hu₀_re, real_inner_comm, h01]
    · rw [inner_pureQuatToVec hu₁_re hu₁_re, h11]
    · simp [inner_pureQuatToVec, hu₁_re, hu₂_re, h12]
    · simp [inner_pureQuatToVec, hu₂_re, hu₀_re, real_inner_comm, h02]
    · simp [inner_pureQuatToVec, hu₂_re, hu₁_re, real_inner_comm, h12]
    · rw [inner_pureQuatToVec hu₂_re hu₂_re, h22]
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range b) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  let ob : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    OrthonormalBasis.mk hon htop
  have hob : ∀ i, ob i = b i := congrFun (OrthonormalBasis.coe_mk hon htop)
  have hsum := ob.sum_repr_symm (ob.repr (pureQuatToVec x))
  rw [ob.repr.symm_apply_apply] at hsum
  simp only [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, hob] at hsum
  dsimp [b] at hsum
  rw [inner_pureQuatToVec hu₀_re hx, inner_pureQuatToVec hu₁_re hx,
    inner_pureQuatToVec hu₂_re hx, real_inner_comm x u₀, real_inner_comm x u₁,
    real_inner_comm x u₂] at hsum
  have hq := congrArg vecToPureQuat hsum.symm
  simpa [map_add, map_smul, hx, hu₀_re, hu₁_re, hu₂_re, add_assoc] using hq

private lemma orthonormal_pureQuat_normSq {u₀ u₁ u₂ : ℍ}
    (hu₀ : u₀ ∈ eyeSphere) (hu₁ : u₁ ∈ eyeSphere) (hu₂ : u₂ ∈ eyeSphere)
    (h01 : ⟪u₀, u₁⟫ = 0) (h02 : ⟪u₀, u₂⟫ = 0) (h12 : ⟪u₁, u₂⟫ = 0)
    {x : ℍ} (hx : x.re = 0) :
    x.normSq = ⟪x, u₀⟫ ^ 2 + ⟪x, u₁⟫ ^ 2 + ⟪x, u₂⟫ ^ 2 := by
  have hdecomp := orthonormal_pureQuat_decomp hu₀ hu₁ hu₂ h01 h02 h12 hx
  rw [← Quaternion.inner_self]
  conv_lhs => rw [hdecomp]
  have h00 : ⟪u₀, u₀⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hu₀).2]
  have h11 : ⟪u₁, u₁⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hu₁).2]
  have h22 : ⟪u₂, u₂⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hu₂).2]
  have h10 : ⟪u₁, u₀⟫ = 0 := by rw [real_inner_comm, h01]
  have h20 : ⟪u₂, u₀⟫ = 0 := by rw [real_inner_comm, h02]
  have h21 : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm, h12]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h00, h11, h22, h01, h02, h12, h10, h20, h21]
  ring

private lemma listingGeodesic_basis_props {p : ℍ} (hp : p ∈ listingCircle) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    let v := listingGeodesicAxis p ψ
    let e₁ := (Real.cos ψ)⁻¹ • (-quatI + Real.sin ψ • v)
    let e₂ := v * e₁
    v ∈ eyeSphere ∧ e₁ ∈ eyeSphere ∧ e₂ ∈ eyeSphere ∧
      ⟪v, e₁⟫ = 0 ∧ ⟪v, e₂⟫ = 0 ∧ ⟪e₁, e₂⟫ = 0 ∧
      ⟪-quatI, v⟫ = -Real.sin ψ ∧
      -quatI = (-Real.sin ψ) • v + Real.cos ψ • e₁ := by
  intro v e₁ e₂
  have hv_eye : v ∈ eyeSphere := listingGeodesicAxis_mem_eyeSphere hp ψ
  rcases mem_listingCircle_iff.mp hp with ⟨_, hp_re, hp_imI⟩
  have hneg_i_v : ⟪-quatI, v⟫ = -Real.sin ψ := by
    simp [v, listingGeodesicAxis_eq hp ψ, Quaternion.inner_def, hp_re, hp_imI]
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
  have he₁_re : e₁.re = 0 := by
    simp [e₁, (mem_eyeSphere_iff.mp hv_eye).1]
  have hvv : ⟪v, v⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hv_eye).2]
  have hve₁ : ⟪v, e₁⟫ = 0 := by
    rw [real_inner_comm]
    simp only [e₁, real_inner_smul_left, inner_add_left, hneg_i_v, hvv, mul_one,
      neg_add_cancel, mul_zero]
  have he₁_eye : e₁ ∈ eyeSphere := by
    refine mem_eyeSphere_iff.mpr ⟨he₁_re, ?_⟩
    rw [← Quaternion.inner_self]
    have hii : ⟪-quatI, -quatI⟫ = 1 := by simp
    have hvi : ⟪v, -quatI⟫ = -Real.sin ψ := by rw [real_inner_comm, hneg_i_v]
    simp only [e₁, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, hii, hneg_i_v, hvi, hvv]
    have hcos_sq : 1 - Real.sin ψ ^ 2 = Real.cos ψ ^ 2 := by
      linear_combination -Real.cos_sq_add_sin_sq ψ
    calc (Real.cos ψ)⁻¹ * ((Real.cos ψ)⁻¹ * (1 + Real.sin ψ * -Real.sin ψ) +
            Real.sin ψ * ((Real.cos ψ)⁻¹ * (-Real.sin ψ + Real.sin ψ * 1)))
        = (Real.cos ψ)⁻¹ * (Real.cos ψ)⁻¹ * (1 - Real.sin ψ ^ 2) := by ring
      _ = (Real.cos ψ)⁻¹ * (Real.cos ψ)⁻¹ * Real.cos ψ ^ 2 := by rw [hcos_sq]
      _ = 1 := by field_simp [hcos.ne']
  obtain ⟨he₂_eye, hve₂, he₁₂⟩ := mul_mem_eyeSphere_of_orth hv_eye he₁_eye hve₁
  have hneg_i_eq : -quatI = (-Real.sin ψ) • v + Real.cos ψ • e₁ := by
    simp only [e₁, smul_smul, mul_inv_cancel₀ hcos.ne', one_smul]
    module
  exact ⟨hv_eye, he₁_eye, he₂_eye, hve₁, hve₂, he₁₂, hneg_i_v, hneg_i_eq⟩

private lemma span_pair_eq_orth_of_basis {v e₁ e₂ u₁ u₂ : ℍ}
    (hv : v ∈ eyeSphere) (he₁ : e₁ ∈ eyeSphere) (he₂ : e₂ ∈ eyeSphere)
    (hve₁ : ⟪v, e₁⟫ = 0) (hve₂ : ⟪v, e₂⟫ = 0) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hu₁_re : u₁.re = 0) (hu₁_v : ⟪u₁, v⟫ = 0)
    (hu₂_re : u₂.re = 0) (hu₂_v : ⟪u₂, v⟫ = 0)
    (hli : LinearIndependent ℝ ![u₁, u₂]) :
    (Submodule.span ℝ ({u₁, u₂} : Set ℍ) : Set ℍ) =
      {w : ℍ | w.re = 0 ∧ ⟪w, v⟫ = 0} := by
  let P : Submodule ℝ ℍ := Submodule.span ℝ (Set.range ![e₁, e₂])
  have he₁_re : e₁.re = 0 := (mem_eyeSphere_iff.mp he₁).1
  have he₂_re : e₂.re = 0 := (mem_eyeSphere_iff.mp he₂).1
  have he₁v : ⟪e₁, v⟫ = 0 := by rw [real_inner_comm, hve₁]
  have he₂v : ⟪e₂, v⟫ = 0 := by rw [real_inner_comm, hve₂]
  have hmem_P : ∀ w : ℍ, w ∈ P ↔ w.re = 0 ∧ ⟪w, v⟫ = 0 := by
    intro w
    constructor
    · intro hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        fin_cases i
        · exact ⟨he₁_re, he₁v⟩
        · exact ⟨he₂_re, he₂v⟩
      | zero => exact ⟨rfl, inner_zero_left v⟩
      | add x y _ _ hx hy =>
        exact ⟨by simp [hx.1, hy.1], by rw [inner_add_left, hx.2, hy.2, add_zero]⟩
      | smul r x _ hx =>
        exact ⟨by simp [hx.1], by rw [real_inner_smul_left, hx.2, mul_zero]⟩
    · rintro ⟨hw_re, hw_v⟩
      have hdecomp := orthonormal_pureQuat_decomp hv he₁ he₂ hve₁ hve₂ he₁₂ hw_re
      rw [hw_v, zero_smul, zero_add] at hdecomp
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hli_e : LinearIndependent ℝ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have he₁₁ : ⟪e₁, e₁⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp he₁).2]
    have he₂₂ : ⟪e₂, e₂⟫ = 1 := by rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp he₂).2]
    have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun x ↦ ⟪x, e₁⟫) hc
      simp only [inner_add_left, real_inner_smul_left, he₁₁, he₂₁, inner_zero_left,
        mul_one, mul_zero, add_zero] at h
      exact h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun x ↦ ⟪x, e₂⟫) hc
      simp only [inner_add_left, real_inner_smul_left, he₁₂, he₂₂, inner_zero_left,
        mul_zero, mul_one, zero_add] at h
      exact h
    intro i; fin_cases i <;> assumption
  have hrange_u : Set.range ![u₁, u₂] = {u₁, u₂} := by
    ext z; simp [or_comm]
  let U : Submodule ℝ ℍ := Submodule.span ℝ (Set.range ![u₁, u₂])
  have hle : U ≤ P := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact (hmem_P u₁).mpr ⟨hu₁_re, hu₁_v⟩
    · exact (hmem_P u₂).mpr ⟨hu₂_re, hu₂_v⟩
  have hfin_P : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hrank_eq : Module.finrank ℝ U = Module.finrank ℝ P := by
    rw [finrank_span_eq_card hli, finrank_span_eq_card hli_e]
  have hUP : U = P := Submodule.eq_of_le_of_finrank_eq hle hrank_eq
  have hspan_eq : Submodule.span ℝ ({u₁, u₂} : Set ℍ) = P := by
    rw [← hrange_u]; exact hUP
  ext w
  change w ∈ Submodule.span ℝ ({u₁, u₂} : Set ℍ) ↔ w.re = 0 ∧ ⟪w, v⟫ = 0
  rw [hspan_eq, hmem_P]

private lemma exists_angle_of_sq_add_sq {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ α : ℝ, Real.cos α = c ∧ Real.sin α = s := by
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc_lo hc_hi
  have hsin_nn : 0 ≤ Real.sin (Real.arccos c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsin_sq : Real.sin (Real.arccos c) ^ 2 = s ^ 2 := by
    have htrig := Real.cos_sq_add_sin_sq (Real.arccos c)
    rw [hcos] at htrig
    linarith
  rcases le_total 0 s with hs_nn | hs_np
  · exact ⟨Real.arccos c, hcos, by nlinarith⟩
  · exact ⟨-Real.arccos c, by rw [Real.cos_neg, hcos], by rw [Real.sin_neg]; nlinarith⟩

/-- **Proposition 2(i) (angle parametrization of `S¹_L`)** (`samplepaper.tex:339-340`):
Every `p ∈ S¹_L` has the form `p = cos θ • j + sin θ • k`. -/
theorem exists_cos_sin_of_mem_listingCircle {p : ℍ} (hp : p ∈ listingCircle) :
    ∃ θ : ℝ, p = Real.cos θ • quatJ + Real.sin θ • quatK := by
  rcases mem_listingCircle_iff.mp hp with ⟨hnsq, hre, himI⟩
  have hjk : p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', hre, himI, zero_pow (by decide : 2 ≠ 0),
      zero_add] at hnsq
    linarith [sq p.imJ, sq p.imK]
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_of_sq_add_sq hjk
  refine ⟨θ, ?_⟩
  ext <;> simp [hre, himI, hcos, hsin]

/-- **Proposition 2(iii) (gaze plane characterization)** (`samplepaper.tex:342, 378`):
For distinct points `a = γ_{p,m}(t_a)` and `b = γ_{p,m}(t_b)` on `γ_{p,m}((0, π)) ⊂ S⁺_L`
(`ψ ∈ (-π/2, π/2)`, `0 < t_a < t_b < π`) with gaze images `A = χ(a)` and `B = χ(b)`,
the gaze plane `Π(A, B, -i) = -i + span(i + A, i + B)` equals `-i + v⊥` in `E³`. -/
theorem gazePlane_eq_orth_listingGeodesicAxis {p : ℍ} (hp : p ∈ listingCircle)
    {ψ t_a t_b : ℝ} (hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hta0 : 0 < t_a) (htab : t_a < t_b) (htbpi : t_b < Real.pi) :
    gazePlane (hopfMap (listingGeodesic p (listingTopPoint p ψ) t_a))
      (hopfMap (listingGeodesic p (listingTopPoint p ψ) t_b)) =
      {X : ℍ | X.re = 0 ∧ ⟪X + quatI, listingGeodesicAxis p ψ⟫ = 0} := by
  set a := listingGeodesic p (listingTopPoint p ψ) t_a
  set b := listingGeodesic p (listingTopPoint p ψ) t_b
  set A := hopfMap a
  set B := hopfMap b
  set v := listingGeodesicAxis p ψ
  have ha_hemi : a ∈ listingHemisphere :=
    listingGeodesic_mem_listingHemisphere hp hψ ⟨hta0, htab.trans htbpi⟩
  have hb_hemi : b ∈ listingHemisphere :=
    listingGeodesic_mem_listingHemisphere hp hψ ⟨hta0.trans htab, htbpi⟩
  have hab : a ≠ b := by
    intro heq
    have hinner_top : ∀ φ : ℝ, ⟪(Real.cos φ : ℍ) + Real.sin φ • (quatI * p), p⟫ = 0 := by
      intro φ
      rcases mem_listingCircle_iff.mp hp with ⟨_, hp_re, hp_imI⟩
      simp [Quaternion.inner_def, hp_re, hp_imI]; ring
    have hap : ⟪a, p⟫ = Real.cos t_a := by
      simp only [a, listingGeodesic_def, listingTopPoint_eq hp ψ, inner_add_left,
        real_inner_smul_left, Quaternion.inner_self, (mem_listingCircle_iff.mp hp).1,
        hinner_top ψ, mul_one, mul_zero, add_zero]
    have hbp : ⟪b, p⟫ = Real.cos t_b := by
      simp only [b, listingGeodesic_def, listingTopPoint_eq hp ψ, inner_add_left,
        real_inner_smul_left, Quaternion.inner_self, (mem_listingCircle_iff.mp hp).1,
        hinner_top ψ, mul_one, mul_zero, add_zero]
    have hcos_eq : Real.cos t_a = Real.cos t_b := by rw [← hap, ← hbp, heq]
    have ht_eq := Real.injOn_cos ⟨hta0.le, (htab.trans htbpi).le⟩
      ⟨(hta0.trans htab).le, htbpi.le⟩ hcos_eq
    linarith
  have hA_punct : A ∈ puncturedEyeSphere := hopfMap_mapsTo_puncturedEyeSphere ha_hemi
  have hB_punct : B ∈ puncturedEyeSphere := hopfMap_mapsTo_puncturedEyeSphere hb_hemi
  have hAB : A ≠ B := by
    intro heq
    apply hab
    calc a = listingSection A := (listingSection_hopfMap ha_hemi).symm
      _ = listingSection B := by rw [heq]
      _ = b := listingSection_hopfMap hb_hemi
  have hA_eye : A ∈ eyeSphere := (mem_puncturedEyeSphere_iff.mp hA_punct).1
  have hB_eye : B ∈ eyeSphere := (mem_puncturedEyeSphere_iff.mp hB_punct).1
  have hu₁_re : (quatI + A).re = 0 := by simp [(mem_eyeSphere_iff.mp hA_eye).1]
  have hu₂_re : (quatI + B).re = 0 := by simp [(mem_eyeSphere_iff.mp hB_eye).1]
  have hu₁_v : ⟪quatI + A, v⟫ = 0 := by
    have h1 : quatI + A = A - (-quatI) := by abel
    rw [h1]
    exact hopfMap_listingGeodesic_mem_gazePlane hp ψ t_a
  have hu₂_v : ⟪quatI + B, v⟫ = 0 := by
    have h1 : quatI + B = B - (-quatI) := by abel
    rw [h1]
    exact hopfMap_listingGeodesic_mem_gazePlane hp ψ t_b
  have hli : LinearIndependent ℝ ![quatI + A, quatI + B] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hiA_ne : quatI + A ≠ 0 := by
      intro h0
      exact (mem_puncturedEyeSphere_iff.mp hA_punct).2 (eq_neg_of_add_eq_zero_right h0)
    have hiB_ne : quatI + B ≠ 0 := by
      intro h0
      exact (mem_puncturedEyeSphere_iff.mp hB_punct).2 (eq_neg_of_add_eq_zero_right h0)
    have hc0 : c 0 = 0 := by
      by_contra h0
      let r : ℝ := -(c 1 / c 0)
      have hir : quatI + A = r • (quatI + B) := by
        have h1 : c 0 • (quatI + A) = (-c 1) • (quatI + B) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hc
        calc quatI + A = (c 0)⁻¹ • (c 0 • (quatI + A)) := by
              rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (c 0)⁻¹ • ((-c 1) • (quatI + B)) := by rw [h1]
          _ = r • (quatI + B) := by rw [smul_smul]; congr 1; ring
      have hr0 : r ≠ 0 := by
        intro hr
        rw [hr, zero_smul] at hir
        exact hiA_ne hir
      have hA_eq : A = r • (quatI + B) - quatI := eq_sub_of_add_eq' hir
      rcases mem_eyeSphere_iff.mp hA_eye with ⟨_, hA_nsq⟩
      rcases mem_eyeSphere_iff.mp hB_eye with ⟨hB_re, hB_nsq⟩
      have hB_sum : B.imI ^ 2 + B.imJ ^ 2 + B.imK ^ 2 = 1 := by
        simp only [Quaternion.normSq_def', hB_re, zero_pow (by decide : 2 ≠ 0),
          zero_add] at hB_nsq
        linarith [sq B.imI, sq B.imJ, sq B.imK]
      rw [hA_eq] at hA_nsq
      simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub,
        Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_smul, Quaternion.imI_smul,
        Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_add, Quaternion.imI_add,
        Quaternion.imJ_add, Quaternion.imK_add, quatI_re, quatI_imI, quatI_imJ, quatI_imK,
        hB_re, smul_eq_mul] at hA_nsq
      have hpoly : 2 * (1 + B.imI) * r * (r - 1) = 0 := by
        linear_combination hA_nsq - r ^ 2 * hB_sum
      have hB_imI : 0 < 1 + B.imI := by
        linarith [(mem_puncturedEyeSphere_iff_imI_gt_neg_one hB_eye).mp hB_punct]
      have hr1 : r = 1 := by
        rcases mul_eq_zero.mp hpoly with h12 | hr_sub
        · exfalso
          rcases mul_eq_zero.mp h12 with h1 | hr_eq
          · linarith
          · exact hr0 hr_eq
        · exact sub_eq_zero.mp hr_sub
      rw [hr1, one_smul] at hir
      exact hAB (add_left_cancel hir)
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right hiB_ne
    intro i; fin_cases i <;> assumption
  obtain ⟨hv_eye, he₁_eye, he₂_eye, hve₁, hve₂, he₁₂, _, _⟩ :=
    listingGeodesic_basis_props hp hψ
  have hspan := span_pair_eq_orth_of_basis hv_eye he₁_eye he₂_eye hve₁ hve₂ he₁₂
    hu₁_re hu₁_v hu₂_re hu₂_v hli
  ext X
  rw [mem_gazePlane_iff]
  change X + quatI ∈ (Submodule.span ℝ ({quatI + A, quatI + B} : Set ℍ) : Set ℍ) ↔
    X.re = 0 ∧ ⟪X + quatI, listingGeodesicAxis p ψ⟫ = 0
  rw [hspan]
  simp

/-- **Proposition 2(iii) (gaze circle image)** (`samplepaper.tex:342, 378`):
For `p ∈ S¹_L`, `ψ ∈ (-π/2, π/2)`, and `0 < t_a < t_b < π`, the Hopf projection of the
geodesic `γ_{p,m}(ℝ)` traces the entire gaze circle `S¹_{a,b} = S²_E ∩ Π(A, B, -i)`
where `A = χ(γ_{p,m}(t_a))` and `B = χ(γ_{p,m}(t_b))`. -/
theorem hopfMap_listingGeodesic_range_eq_gazeCircle {p : ℍ} (hp : p ∈ listingCircle)
    {ψ t_a t_b : ℝ} (hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hta0 : 0 < t_a) (htab : t_a < t_b) (htbpi : t_b < Real.pi) :
    Set.range (fun t : ℝ ↦ hopfMap (listingGeodesic p (listingTopPoint p ψ) t)) =
      gazeCircle (hopfMap (listingGeodesic p (listingTopPoint p ψ) t_a))
        (hopfMap (listingGeodesic p (listingTopPoint p ψ) t_b)) := by
  have hgaze := gazePlane_eq_orth_listingGeodesicAxis hp hψ hta0 htab htbpi
  ext X
  rw [mem_gazeCircle_iff, hgaze]
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have hX_eye : hopfMap (listingGeodesic p (listingTopPoint p ψ) t) ∈ eyeSphere :=
      hopfMap_mem_eyeSphere
        (listingSphere_subset_unitQuatSphere (listingGeodesic_mem_listingSphere hp ψ t))
    refine ⟨hX_eye, (mem_eyeSphere_iff.mp hX_eye).1, ?_⟩
    have h1 : hopfMap (listingGeodesic p (listingTopPoint p ψ) t) + quatI =
        hopfMap (listingGeodesic p (listingTopPoint p ψ) t) - (-quatI) := by abel
    rw [h1]
    exact hopfMap_listingGeodesic_mem_gazePlane hp ψ t
  · rintro ⟨hX_eye, hX_re, hX_orth⟩
    let v := listingGeodesicAxis p ψ
    let e₁ := (Real.cos ψ)⁻¹ • (-quatI + Real.sin ψ • v)
    let e₂ := v * e₁
    obtain ⟨hv_eye, he₁_eye, he₂_eye, hve₁, hve₂, he₁₂, hneg_i_v, hneg_i_eq⟩ :=
      listingGeodesic_basis_props hp hψ
    have hXv : ⟪X, v⟫ = -Real.sin ψ := by
      have hadd : ⟪X + quatI, v⟫ = ⟪X, v⟫ - ⟪-quatI, v⟫ := by
        rw [inner_add_left, inner_neg_left, sub_neg_eq_add]
      linarith
    have hX_nsq := orthonormal_pureQuat_normSq hv_eye he₁_eye he₂_eye hve₁ hve₂ he₁₂ hX_re
    rw [(mem_eyeSphere_iff.mp hX_eye).2, hXv] at hX_nsq
    have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
    have hunit : (⟪X, e₁⟫ / Real.cos ψ) ^ 2 + (⟪X, e₂⟫ / Real.cos ψ) ^ 2 = 1 := by
      have hsq_sum : ⟪X, e₁⟫ ^ 2 + ⟪X, e₂⟫ ^ 2 = Real.cos ψ ^ 2 := by
        linear_combination -hX_nsq - Real.cos_sq_add_sin_sq ψ
      rw [div_pow, div_pow, ← add_div, hsq_sum, div_self (pow_ne_zero 2 hcos.ne')]
    obtain ⟨α, hcosα, hsinα⟩ := exists_angle_of_sq_add_sq hunit
    refine ⟨α / 2, ?_⟩
    rw [hopfMap_listingGeodesic hp ψ (α / 2)]
    have had_neg_i :
        quatAd (NormedSpace.exp ((α / 2) • v)) (-quatI) =
          (-Real.sin ψ) • v + (Real.cos ψ * Real.cos α) • e₁ +
            (Real.cos ψ * Real.sin α) • e₂ := by
      calc quatAd (NormedSpace.exp ((α / 2) • v)) (-quatI)
          = quatAd (NormedSpace.exp ((α / 2) • v)) ((-Real.sin ψ) • v + Real.cos ψ • e₁) := by
              rw [hneg_i_eq]
        _ = (-Real.sin ψ) • v +
              Real.cos ψ • (Real.cos (2 * (α / 2)) • e₁ + Real.sin (2 * (α / 2)) • e₂) := by
              rw [quatAd_add, quatAd_smul, quatAd_smul, quatAd_exp_self hv_eye (α / 2),
                quatAd_exp_orth hv_eye he₁_eye hve₁ (α / 2)]
        _ = (-Real.sin ψ) • v + (Real.cos ψ * Real.cos α) • e₁ +
              (Real.cos ψ * Real.sin α) • e₂ := by
              have h2a : 2 * (α / 2) = α := by ring
              rw [h2a, smul_add, ← smul_smul (Real.cos ψ) (Real.cos α) e₁,
                ← smul_smul (Real.cos ψ) (Real.sin α) e₂, add_assoc]
    have hc1 : Real.cos ψ * Real.cos α = ⟪X, e₁⟫ := by
      rw [hcosα, mul_div_cancel₀ _ hcos.ne']
    have hc2 : Real.cos ψ * Real.sin α = ⟪X, e₂⟫ := by
      rw [hsinα, mul_div_cancel₀ _ hcos.ne']
    rw [had_neg_i, hc1, hc2, ← hXv]
    exact (orthonormal_pureQuat_decomp hv_eye he₁_eye he₂_eye hve₁ hve₂ he₁₂ hX_re).symm

/-- **Proposition 2(iii) (gaze circle geodesic witness)** (`samplepaper.tex:342`):
For distinct `a, b ∈ S⁺_L`, there exist `p ∈ S¹_L` and `ψ ∈ (-π/2, π/2)` whose geodesic
projects under `χ` onto the gaze circle `S¹(χ(a), χ(b))`. -/
theorem exists_listingGeodesic_range_eq_gazeCircle {a b : ℍ} (ha : a ∈ listingHemisphere)
    (hb : b ∈ listingHemisphere) (hab : a ≠ b) :
    ∃ (p : ℍ) (ψ : ℝ),
      p ∈ listingCircle ∧
      ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      Set.range (fun t : ℝ ↦ hopfMap (listingGeodesic p (listingTopPoint p ψ) t)) =
        gazeCircle (hopfMap a) (hopfMap b) := by
  obtain ⟨p, ψ, t_a, t_b, hp, hψ, hta0, htab, htbpi, hga, hgb, _⟩ :=
    existsUnique_listingGeodesic ha hb hab
  refine ⟨p, ψ, hp, hψ, ?_⟩
  rw [← hga, ← hgb]
  exact hopfMap_listingGeodesic_range_eq_gazeCircle hp hψ hta0 htab htbpi

end Papers.arxiv_2306_15074
