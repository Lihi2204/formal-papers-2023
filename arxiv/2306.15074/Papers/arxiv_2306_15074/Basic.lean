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

public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.Analysis.Quaternion
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import PaperLib.Geometry.Euclidean.Rodrigues

/-!
# Basic Quaternion, Hopf Bundle, and Listing Geometry Definitions

Foundational definitions and algebraic lemmas for the quaternion model of eye positions,
the Hopf bundle `χ : S³ → S²_E`, Listing's hemisphere `S⁺_L`, Listing's section `σ`,
admissible frames `fᵃ`, and the `SO(3)` rotation representation from Section 2 of
`arXiv:2306.15074v1`.

## Main declarations

- `Papers.«arxiv-2306.15074».quatI`, `quatJ`, `quatK`: standard imaginary unit quaternions.
- `Papers.«arxiv-2306.15074».unitQuatSphere`: the unit quaternion 3-sphere `S³ = ℍ₁`.
- `Papers.«arxiv-2306.15074».eyeSpace`, `eyeSphere`, `puncturedEyeSphere`: the 3-dimensional
  imaginary subspace `E³ = Im ℍ`, the eye sphere `S²_E`, and the punctured eye sphere `S̃²_E`.
- `Papers.«arxiv-2306.15074».quatAd`, `quatAdSO3`: the quaternion adjoint action `Ad_a x = a x a⁻¹`
  and its representation in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
- `Papers.«arxiv-2306.15074».hopfMap`: the Hopf bundle `χ(a) = Ad_a i` (Definition 1).
- `Papers.«arxiv-2306.15074».listingSphere`, `listingHemisphere`, `listingCircle`: Listing's
  sphere `S²_L`, Listing's hemisphere `S⁺_L`, and Listing's circle `S¹_L`.
- `Papers.«arxiv-2306.15074».listingSection`: Listing's section `σ : S̃²_E → S⁺_L`
  (Definition 2(i)).
- `Papers.«arxiv-2306.15074».standardFrame`, `admissibleFrame`: the standard frame
  `f¹ = (i, j, k)` and admissible frames `fᵃ = Ad_a f¹` (Definition 2(ii)).

## Source correspondence

- `samplepaper.tex:306-336` (Section 2, Definition 1, Definition 2).

## Formalization notes

None.
-/

public section

open scoped Quaternion RealInnerProductSpace
open Matrix

namespace Papers.arxiv_2306_15074

/-- The first standard imaginary unit quaternion `i`. -/
def quatI : ℍ := ⟨0, 1, 0, 0⟩

/-- The second standard imaginary unit quaternion `j`. -/
def quatJ : ℍ := ⟨0, 0, 1, 0⟩

/-- The third standard imaginary unit quaternion `k`. -/
def quatK : ℍ := ⟨0, 0, 0, 1⟩

@[simp] theorem quatI_re : quatI.re = 0 := by unfold quatI; rfl
@[simp] theorem quatI_imI : quatI.imI = 1 := by unfold quatI; rfl
@[simp] theorem quatI_imJ : quatI.imJ = 0 := by unfold quatI; rfl
@[simp] theorem quatI_imK : quatI.imK = 0 := by unfold quatI; rfl

@[simp] theorem quatJ_re : quatJ.re = 0 := by unfold quatJ; rfl
@[simp] theorem quatJ_imI : quatJ.imI = 0 := by unfold quatJ; rfl
@[simp] theorem quatJ_imJ : quatJ.imJ = 1 := by unfold quatJ; rfl
@[simp] theorem quatJ_imK : quatJ.imK = 0 := by unfold quatJ; rfl

@[simp] theorem quatK_re : quatK.re = 0 := by unfold quatK; rfl
@[simp] theorem quatK_imI : quatK.imI = 0 := by unfold quatK; rfl
@[simp] theorem quatK_imJ : quatK.imJ = 0 := by unfold quatK; rfl
@[simp] theorem quatK_imK : quatK.imK = 1 := by unfold quatK; rfl

@[simp] theorem quatI_mul_quatI : quatI * quatI = -1 := by ext <;> simp
@[simp] theorem quatJ_mul_quatJ : quatJ * quatJ = -1 := by ext <;> simp
@[simp] theorem quatK_mul_quatK : quatK * quatK = -1 := by ext <;> simp

@[simp] theorem quatI_mul_quatJ : quatI * quatJ = quatK := by ext <;> simp
@[simp] theorem quatJ_mul_quatI : quatJ * quatI = -quatK := by ext <;> simp
@[simp] theorem quatJ_mul_quatK : quatJ * quatK = quatI := by ext <;> simp
@[simp] theorem quatK_mul_quatJ : quatK * quatJ = -quatI := by ext <;> simp
@[simp] theorem quatK_mul_quatI : quatK * quatI = quatJ := by ext <;> simp
@[simp] theorem quatI_mul_quatK : quatI * quatK = -quatJ := by ext <;> simp

@[simp] theorem star_quatI : star quatI = -quatI := by ext <;> simp
@[simp] theorem star_quatJ : star quatJ = -quatJ := by ext <;> simp
@[simp] theorem star_quatK : star quatK = -quatK := by ext <;> simp

@[simp] theorem normSq_quatI : quatI.normSq = 1 := by simp [Quaternion.normSq_def']
@[simp] theorem normSq_quatJ : quatJ.normSq = 1 := by simp [Quaternion.normSq_def']
@[simp] theorem normSq_quatK : quatK.normSq = 1 := by simp [Quaternion.normSq_def']

@[simp] theorem norm_quatI : ‖quatI‖ = 1 := by
  rw [norm_eq_sqrt_real_inner quatI, Quaternion.inner_self, normSq_quatI, Real.sqrt_one]

@[simp] theorem norm_quatJ : ‖quatJ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner quatJ, Quaternion.inner_self, normSq_quatJ, Real.sqrt_one]

@[simp] theorem norm_quatK : ‖quatK‖ = 1 := by
  rw [norm_eq_sqrt_real_inner quatK, Quaternion.inner_self, normSq_quatK, Real.sqrt_one]

/-- Decomposition of any quaternion into `re • 1 + imI • i + imJ • j + imK • k`. -/
theorem quat_decompose (q : ℍ) :
    q = (q.re : ℍ) + q.imI • quatI + q.imJ • quatJ + q.imK • quatK := by
  ext <;> simp

/-- The 3-sphere `S³ = ℍ₁` of unit quaternions `a.normSq = 1`. -/
def unitQuatSphere : Set ℍ := {a : ℍ | a.normSq = 1}

theorem unitQuatSphere_def : unitQuatSphere = {a : ℍ | a.normSq = 1} := by
  unfold unitQuatSphere; rfl

@[simp] theorem mem_unitQuatSphere_iff {a : ℍ} : a ∈ unitQuatSphere ↔ a.normSq = 1 := by
  rw [unitQuatSphere_def]; rfl

theorem mem_unitQuatSphere_iff_norm_eq_one {a : ℍ} : a ∈ unitQuatSphere ↔ ‖a‖ = 1 := by
  rw [mem_unitQuatSphere_iff, Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h
    have hnonneg : 0 ≤ ‖a‖ := norm_nonneg a
    nlinarith
  · intro h; simp [h]

theorem one_mem_unitQuatSphere : (1 : ℍ) ∈ unitQuatSphere := by simp
theorem quatI_mem_unitQuatSphere : quatI ∈ unitQuatSphere := by simp
theorem quatJ_mem_unitQuatSphere : quatJ ∈ unitQuatSphere := by simp
theorem quatK_mem_unitQuatSphere : quatK ∈ unitQuatSphere := by simp

theorem unitQuatSphere_mul {a b : ℍ} (ha : a ∈ unitQuatSphere) (hb : b ∈ unitQuatSphere) :
    a * b ∈ unitQuatSphere := by
  simp only [mem_unitQuatSphere_iff, map_mul] at ha hb ⊢
  rw [ha, hb, mul_one]

theorem unitQuatSphere_star {a : ℍ} (ha : a ∈ unitQuatSphere) : star a ∈ unitQuatSphere := by
  simp only [mem_unitQuatSphere_iff, Quaternion.normSq_star] at ha ⊢
  exact ha

theorem unitQuatSphere_mul_star {a : ℍ} (ha : a ∈ unitQuatSphere) : a * star a = 1 := by
  rw [Quaternion.self_mul_star, mem_unitQuatSphere_iff.mp ha, Quaternion.coe_one]

theorem unitQuatSphere_star_mul {a : ℍ} (ha : a ∈ unitQuatSphere) : star a * a = 1 := by
  rw [Quaternion.star_mul_self, mem_unitQuatSphere_iff.mp ha, Quaternion.coe_one]

theorem unitQuatSphere_inv_eq_star {a : ℍ} (ha : a ∈ unitQuatSphere) : a⁻¹ = star a :=
  inv_eq_of_mul_eq_one_right (unitQuatSphere_mul_star ha)

/-- The 3-dimensional Euclidean space `E³ = Im ℍ` of pure imaginary quaternions. -/
def eyeSpace : Submodule ℝ ℍ where
  carrier := {x : ℍ | x.re = 0}
  zero_mem' := rfl
  add_mem' hx hy := by simp_all
  smul_mem' r x hx := by simp_all

@[simp] theorem mem_eyeSpace_iff {x : ℍ} : x ∈ eyeSpace ↔ x.re = 0 := by
  unfold eyeSpace; rfl

theorem quatI_mem_eyeSpace : quatI ∈ eyeSpace := by simp
theorem quatJ_mem_eyeSpace : quatJ ∈ eyeSpace := by simp
theorem quatK_mem_eyeSpace : quatK ∈ eyeSpace := by simp

/-- Linear map sending a quaternion's imaginary part to `EuclideanSpace ℝ (Fin 3)`. -/
def pureQuatToVec : ℍ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 (Quaternion.imVec x)
  map_add' x y := by
    ext i; fin_cases i <;> simp [Quaternion.imVec_def]
  map_smul' r x := by
    ext i; fin_cases i <;> simp [Quaternion.imVec_def]

/-- Linear isometric embedding of `EuclideanSpace ℝ (Fin 3)` into pure imaginary quaternions. -/
def vecToPureQuat : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℍ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' u v := by ext <;> simp
  map_smul' r v := by ext <;> simp

@[simp] theorem pureQuatToVec_apply (x : ℍ) (i : Fin 3) :
    pureQuatToVec x i = Quaternion.imVec x i := by
  unfold pureQuatToVec; rfl

@[simp] theorem vecToPureQuat_re (v : EuclideanSpace ℝ (Fin 3)) :
    (vecToPureQuat v).re = 0 := by
  unfold vecToPureQuat; rfl

@[simp] theorem vecToPureQuat_imI (v : EuclideanSpace ℝ (Fin 3)) :
    (vecToPureQuat v).imI = v 0 := by
  unfold vecToPureQuat; rfl

@[simp] theorem vecToPureQuat_imJ (v : EuclideanSpace ℝ (Fin 3)) :
    (vecToPureQuat v).imJ = v 1 := by
  unfold vecToPureQuat; rfl

@[simp] theorem vecToPureQuat_imK (v : EuclideanSpace ℝ (Fin 3)) :
    (vecToPureQuat v).imK = v 2 := by
  unfold vecToPureQuat; rfl

@[simp] theorem pureQuatToVec_vecToPureQuat (v : EuclideanSpace ℝ (Fin 3)) :
    pureQuatToVec (vecToPureQuat v) = v := by
  ext i; fin_cases i <;> simp

@[simp] theorem vecToPureQuat_pureQuatToVec {x : ℍ} (hx : x.re = 0) :
    vecToPureQuat (pureQuatToVec x) = x := by
  ext <;> simp [hx]

theorem inner_pureQuatToVec {x y : ℍ} (hx : x.re = 0) (hy : y.re = 0) :
    ⟪pureQuatToVec x, pureQuatToVec y⟫ = ⟪x, y⟫ := by
  rw [PiLp.inner_apply, Quaternion.inner_def, Fin.sum_univ_three]
  simp only [pureQuatToVec_apply, Quaternion.imVec_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    RCLike.inner_apply, conj_trivial, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hx, hy]
  ring

theorem norm_pureQuatToVec {x : ℍ} (hx : x.re = 0) : ‖pureQuatToVec x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_pureQuatToVec hx hx]

/-- The unit eye sphere `S²_E = S³ ∩ E³` in the imaginary quaternion space `E³`. -/
def eyeSphere : Set ℍ := {x : ℍ | x.re = 0 ∧ x.normSq = 1}

theorem eyeSphere_def : eyeSphere = {x : ℍ | x.re = 0 ∧ x.normSq = 1} := by
  unfold eyeSphere; rfl

@[simp] theorem mem_eyeSphere_iff {x : ℍ} : x ∈ eyeSphere ↔ x.re = 0 ∧ x.normSq = 1 := by
  rw [eyeSphere_def]; rfl

theorem mem_eyeSphere_iff_norm {x : ℍ} : x ∈ eyeSphere ↔ x.re = 0 ∧ ‖x‖ = 1 := by
  rw [mem_eyeSphere_iff, ← mem_unitQuatSphere_iff, mem_unitQuatSphere_iff_norm_eq_one]

theorem quatI_mem_eyeSphere : quatI ∈ eyeSphere := ⟨rfl, normSq_quatI⟩
theorem quatJ_mem_eyeSphere : quatJ ∈ eyeSphere := ⟨rfl, normSq_quatJ⟩
theorem quatK_mem_eyeSphere : quatK ∈ eyeSphere := ⟨rfl, normSq_quatK⟩

theorem eyeSphere_mul_self {x : ℍ} (hx : x ∈ eyeSphere) : x * x = -1 := by
  rcases mem_eyeSphere_iff.mp hx with ⟨hre, hnsq⟩
  simp only [Quaternion.normSq_def', hre, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at hnsq
  ext <;> simp [hre] <;> linarith

theorem eyeSphere_star {x : ℍ} (hx : x ∈ eyeSphere) : star x = -x := by
  ext <;> simp [(mem_eyeSphere_iff.mp hx).1]

theorem eyeSphere_anticommute_of_inner_eq_zero {x y : ℍ} (hx : x.re = 0) (hy : y.re = 0)
    (hxy : ⟪x, y⟫ = 0) : x * y = -(y * x) := by
  rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, hx, hy] at hxy
  ext <;> simp [hx, hy] <;> linarith

/-- The punctured eye sphere `S̃²_E = S²_E \ {-i}`. -/
def puncturedEyeSphere : Set ℍ := eyeSphere \ {-quatI}

theorem puncturedEyeSphere_def : puncturedEyeSphere = eyeSphere \ {-quatI} := by
  unfold puncturedEyeSphere; rfl

@[simp] theorem mem_puncturedEyeSphere_iff {A : ℍ} :
    A ∈ puncturedEyeSphere ↔ A ∈ eyeSphere ∧ A ≠ -quatI := by
  rw [puncturedEyeSphere_def]; rfl

theorem quatI_mem_puncturedEyeSphere : quatI ∈ puncturedEyeSphere := by
  refine ⟨quatI_mem_eyeSphere, fun h ↦ ?_⟩
  have h1 : quatI.imI = (-quatI).imI := congrArg QuaternionAlgebra.imI h
  simp at h1
  linarith

theorem mem_puncturedEyeSphere_iff_imI_gt_neg_one {A : ℍ} (hA : A ∈ eyeSphere) :
    A ∈ puncturedEyeSphere ↔ -1 < A.imI := by
  rcases mem_eyeSphere_iff.mp hA with ⟨hre, hnsq⟩
  rw [mem_puncturedEyeSphere_iff]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun hgt ↦ ⟨hA, fun heq ↦ by simp [heq] at hgt⟩⟩
  have hsq : A.imI ^ 2 + A.imJ ^ 2 + A.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', hre, zero_pow (by decide : 2 ≠ 0), zero_add] at hnsq
    linarith [sq A.imI, sq A.imJ, sq A.imK]
  have hge : -1 ≤ A.imI := by nlinarith [sq_nonneg A.imJ, sq_nonneg A.imK]
  refine lt_of_le_of_ne hge fun heq ↦ hne ?_
  have himI : A.imI = -1 := heq.symm
  have hjk : A.imJ = 0 ∧ A.imK = 0 := by
    have : A.imJ ^ 2 + A.imK ^ 2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg A.imJ, sq_nonneg A.imK]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg A.imJ, sq_nonneg A.imK])⟩
  ext <;> simp [hre, himI, hjk.1, hjk.2]

/-- The quaternion adjoint action `Ad_a x = a * x * star a` (which equals `a * x * a⁻¹` on `S³`). -/
def quatAd (a x : ℍ) : ℍ := a * x * star a

theorem quatAd_def (a x : ℍ) : quatAd a x = a * x * star a := by
  unfold quatAd; rfl

@[simp] theorem quatAd_one (x : ℍ) : quatAd 1 x = x := by simp [quatAd_def]

@[simp] theorem quatAd_neg (a x : ℍ) : quatAd (-a) x = quatAd a x := by
  simp [quatAd_def]

@[simp] theorem quatAd_zero (a : ℍ) : quatAd a 0 = 0 := by simp [quatAd_def]

@[simp] theorem quatAd_add (a x y : ℍ) : quatAd a (x + y) = quatAd a x + quatAd a y := by
  simp [quatAd_def, mul_add, add_mul]

@[simp] theorem quatAd_smul (a : ℍ) (r : ℝ) (x : ℍ) : quatAd a (r • x) = r • quatAd a x := by
  simp [quatAd_def]

theorem quatAd_mul (a b x : ℍ) : quatAd (a * b) x = quatAd a (quatAd b x) := by
  simp only [quatAd_def, star_mul, mul_assoc]

theorem quatAd_star_quatAd {a : ℍ} (ha : a ∈ unitQuatSphere) (x : ℍ) :
    quatAd (star a) (quatAd a x) = x := by
  rw [← quatAd_mul, unitQuatSphere_star_mul ha, quatAd_one]

theorem quatAd_quatAd_star {a : ℍ} (ha : a ∈ unitQuatSphere) (x : ℍ) :
    quatAd a (quatAd (star a) x) = x := by
  rw [← quatAd_mul, unitQuatSphere_mul_star ha, quatAd_one]

theorem re_quatAd_eq_zero {a x : ℍ} (hx : x.re = 0) : (quatAd a x).re = 0 := by
  simp only [quatAd_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, hx]
  ring

theorem normSq_quatAd {a : ℍ} (ha : a ∈ unitQuatSphere) (x : ℍ) :
    (quatAd a x).normSq = x.normSq := by
  simp only [quatAd_def, map_mul, Quaternion.normSq_star, mem_unitQuatSphere_iff.mp ha]
  ring

theorem quatAd_mem_eyeSphere {a : ℍ} (ha : a ∈ unitQuatSphere) {x : ℍ} (hx : x ∈ eyeSphere) :
    quatAd a x ∈ eyeSphere := by
  rcases mem_eyeSphere_iff.mp hx with ⟨hre, hnsq⟩
  exact mem_eyeSphere_iff.mpr ⟨re_quatAd_eq_zero hre, by rw [normSq_quatAd ha, hnsq]⟩

theorem inner_quatAd {a : ℍ} (ha : a ∈ unitQuatSphere) (x y : ℍ) :
    ⟪quatAd a x, quatAd a y⟫ = ⟪x, y⟫ := by
  rw [Quaternion.inner_def, Quaternion.inner_def, quatAd_def, quatAd_def, star_mul, star_mul,
    star_star]
  have h1 : a * x * star a * (a * (star y * star a)) = a * (x * star y) * star a := by
    calc a * x * star a * (a * (star y * star a))
        = a * x * (star a * a) * star y * star a := by simp only [mul_assoc]
      _ = a * (x * star y) * star a := by
          rw [unitQuatSphere_star_mul ha, mul_one]; simp only [mul_assoc]
  rw [h1]
  have h2 : (a * (x * star y) * star a).re = (star a * (a * (x * star y))).re := by
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    ring
  rw [h2, ← mul_assoc, unitQuatSphere_star_mul ha, one_mul]

/-- The `SO(3)` rotation matrix `Ad_a` on `Fin 3 → ℝ` for a unit quaternion `a ∈ S³`. -/
def quatAdSO3 {a : ℍ} (ha : a ∈ unitQuatSphere) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Quaternion.toSO3 (star a),
    Quaternion.toSO3_mem_specialOrthogonalGroup
      (by rw [Quaternion.normSq_star]; exact mem_unitQuatSphere_iff.mp ha)⟩

theorem quatAdSO3_mulVec {a : ℍ} (ha : a ∈ unitQuatSphere) {x : ℍ} (hx : x.re = 0) :
    (quatAdSO3 ha : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Quaternion.imVec x =
      Quaternion.imVec (quatAd a x) := by
  have hstar : (star a).normSq = 1 := by
    rw [Quaternion.normSq_star]; exact mem_unitQuatSphere_iff.mp ha
  change Quaternion.toSO3 (star a) *ᵥ Quaternion.imVec x = Quaternion.imVec (quatAd a x)
  rw [Quaternion.toSO3_mulVec_eq_imVec_conj hstar, star_star]
  have hpure : (⟨0, Quaternion.imVec x 0, Quaternion.imVec x 1, Quaternion.imVec x 2⟩ : ℍ) = x := by
    ext <;> simp [hx]
  rw [hpure, quatAd_def]

theorem quatAdSO3_mul {a b : ℍ} (ha : a ∈ unitQuatSphere) (hb : b ∈ unitQuatSphere) :
    quatAdSO3 (unitQuatSphere_mul ha hb) = quatAdSO3 ha * quatAdSO3 hb := by
  ext1
  change Quaternion.toSO3 (star (a * b)) = Quaternion.toSO3 (star a) * Quaternion.toSO3 (star b)
  rw [star_mul]
  exact Quaternion.toSO3_mul_of_normSq_eq_one
    (by rw [Quaternion.normSq_star]; exact mem_unitQuatSphere_iff.mp hb)
    (by rw [Quaternion.normSq_star]; exact mem_unitQuatSphere_iff.mp ha)

/-- Kernel of the `ℤ₂`-covering `Ad : S³ → SO(3)`: `Ad_a = Ad_b ↔ b = a ∨ b = -a`. -/
theorem quatAdSO3_eq_iff {a b : ℍ} (ha : a ∈ unitQuatSphere) (hb : b ∈ unitQuatSphere) :
    quatAdSO3 ha = quatAdSO3 hb ↔ b = a ∨ b = -a := by
  constructor
  · intro heq
    have hmat : Quaternion.toSO3 (star a) = Quaternion.toSO3 (star b) := congrArg Subtype.val heq
    have hconj : ∀ x : ℍ, x.re = 0 → quatAd a x = quatAd b x := by
      intro x hx
      have hv := congrFun (congrArg Matrix.mulVec hmat) (Quaternion.imVec x)
      change (quatAdSO3 ha : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Quaternion.imVec x =
        (quatAdSO3 hb : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Quaternion.imVec x at hv
      rw [quatAdSO3_mulVec ha hx, quatAdSO3_mulVec hb hx] at hv
      ext
      · rw [re_quatAd_eq_zero hx, re_quatAd_eq_zero hx]
      · exact congrFun hv 0
      · exact congrFun hv 1
      · exact congrFun hv 2
    set u := star a * b
    have hu_norm : u.normSq = 1 := by
      rw [map_mul, Quaternion.normSq_star, mem_unitQuatSphere_iff.mp ha,
        mem_unitQuatSphere_iff.mp hb, one_mul]
    have hu_comm : ∀ x : ℍ, x.re = 0 → u * x = x * u := by
      intro x hx
      have h1 := hconj x hx
      simp only [quatAd_def] at h1
      calc u * x = star a * (b * x * star b) * b := by
            simp only [u, mul_assoc, unitQuatSphere_star_mul hb, mul_one]
        _ = star a * (a * x * star a) * b := by rw [← h1]
        _ = x * u := by
            simp only [u, ← mul_assoc, unitQuatSphere_star_mul ha, one_mul]
    have hci := hu_comm quatI rfl
    have hcj := hu_comm quatJ rfl
    have himI : u.imI = 0 := by
      have := congrArg QuaternionAlgebra.imK hcj
      simp at this; linarith
    have himJ : u.imJ = 0 := by
      have := congrArg QuaternionAlgebra.imK hci
      simp at this; linarith
    have himK : u.imK = 0 := by
      have := congrArg QuaternionAlgebra.imJ hci
      simp at this; linarith
    have hre_sq : u.re ^ 2 = 1 := by
      simp only [Quaternion.normSq_def', himI, himJ, himK, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at hu_norm
      linarith [sq u.re]
    rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
    · left
      have hu1 : u = 1 := by ext <;> simp [h1, himI, himJ, himK]
      calc b = a * u := by simp only [u, ← mul_assoc, unitQuatSphere_mul_star ha, one_mul]
        _ = a := by rw [hu1, mul_one]
    · right
      have hum1 : u = -1 := by ext <;> simp [hm1, himI, himJ, himK]
      calc b = a * u := by simp only [u, ← mul_assoc, unitQuatSphere_mul_star ha, one_mul]
        _ = -a := by rw [hum1, mul_neg, mul_one]
  · rintro (rfl | rfl)
    · rfl
    · ext1; simp [quatAdSO3]

/-- Surjectivity of `quatAdSO3 : S³ → SO(3)`. -/
theorem quatAdSO3_surjective (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ (a : ℍ) (ha : a ∈ unitQuatSphere), quatAdSO3 ha = R := by
  obtain ⟨q, hq, hto⟩ := Quaternion.exists_toSO3_eq_of_mem_specialOrthogonalGroup R.2
  refine ⟨star q, by rw [mem_unitQuatSphere_iff, Quaternion.normSq_star]; exact hq, ?_⟩
  ext1
  change Quaternion.toSO3 (star (star q)) = R.1
  rw [star_star, hto]

private lemma exp_crossProductMatrix_mem_SO3 (w : Fin 3 → ℝ) :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ w) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hww : 0 < w ⬝ᵥ w := by
      rw [dotProduct, Fin.sum_univ_three]
      have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hw0; ext i; fin_cases i <;> simp [h]
      rcases hne with h0 | h1 | h2
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (w 1), sq_nonneg (w 2)]
      · nlinarith [sq_nonneg (w 0), sq_pos_of_ne_zero h1, sq_nonneg (w 2)]
      · nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_pos_of_ne_zero h2]
    set r := Real.sqrt (w ⬝ᵥ w)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hww
    set n := r⁻¹ • w
    have hn : n ⬝ᵥ n = 1 := by
      simp only [n, dotProduct_smul, smul_dotProduct, smul_eq_mul, r]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hww.le, inv_mul_cancel₀ hww.ne']
    have hwn : r • n = w := by simp [n, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    have hexp_eq : TauCeti.crossProductMatrix ℝ w = r • TauCeti.crossProductMatrix ℝ n := by
      rw [← map_smul, hwn]
    rw [hexp_eq]
    have hneg : (-n) ⬝ᵥ (-n) = 1 := by simp [hn]
    let q : ℍ := ⟨Real.cos (r / 2), Real.sin (r / 2) * (-n) 0,
      Real.sin (r / 2) * (-n) 1, Real.sin (r / 2) * (-n) 2⟩
    have hq : q.normSq = 1 := by
      rw [Quaternion.normSq_eq_re_sq_add_dotProduct_imVec]
      have him : Quaternion.imVec q = Real.sin (r / 2) • (-n) := by
        ext i; fin_cases i <;> simp [q]
      rw [him, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        hneg, mul_one, ← sq]
      exact Real.cos_sq_add_sin_sq (r / 2)
    have hrot := Quaternion.toSO3_cos_sin_half hneg r
    rw [map_neg, smul_neg, neg_neg] at hrot
    rw [← hrot]
    exact Quaternion.toSO3_mem_specialOrthogonalGroup hq

/-- Counterclockwise rotation `R^φ_v ∈ SO(3)` around unit axis `v` by angle `φ`,
defined via `exp(φ [v]_×)`. -/
noncomputable def rot3D (v : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨NormedSpace.exp (φ • TauCeti.crossProductMatrix ℝ v.ofLp), by
    rw [← map_smul]
    exact exp_crossProductMatrix_mem_SO3 (φ • v.ofLp)⟩

/-- Exponential formula for a pure imaginary unit quaternion:
`exp (t • u) = cos t + sin t • u` when `u ∈ S²_E`. -/
theorem exp_smul_of_mem_eyeSphere {u : ℍ} (hu : u ∈ eyeSphere) (t : ℝ) :
    NormedSpace.exp (t • u) = (Real.cos t : ℍ) + Real.sin t • u := by
  have hre : u.re = 0 := (mem_eyeSphere_iff.mp hu).1
  have hnorm_u : ‖u‖ = 1 := (mem_eyeSphere_iff_norm.mp hu).2
  have hre_tu : (t • u).re = 0 := by simp [hre]
  rw [Quaternion.exp_of_re_eq_zero _ hre_tu]
  have hnorm : ‖t • u‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hnorm_u, mul_one]
  rw [hnorm, Real.cos_abs]
  by_cases ht : t = 0
  · simp [ht]
  · rw [smul_smul]
    congr 1
    rcases le_or_gt 0 t with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg, div_mul_cancel₀ _ ht]
    · rw [abs_of_neg hneg, Real.sin_neg, neg_div, div_neg, neg_neg, div_mul_cancel₀ _ ht]

theorem exp_smul_mem_unitQuatSphere {u : ℍ} (hu : u.re = 0) (t : ℝ) :
    NormedSpace.exp (t • u) ∈ unitQuatSphere := by
  rw [mem_unitQuatSphere_iff, Quaternion.normSq_exp]
  simp [hu]

/-- Half-angle correspondence between `Ad_{exp((φ / 2) • u)}` and `R^φ_u` for `u ∈ S²_E`. -/
theorem quatAdSO3_exp_half {u : ℍ} (hu : u ∈ eyeSphere) (φ : ℝ) :
    quatAdSO3 (exp_smul_mem_unitQuatSphere (mem_eyeSphere_iff.mp hu).1 (φ / 2)) =
      rot3D (pureQuatToVec u) φ := by
  ext1
  have hre : u.re = 0 := (mem_eyeSphere_iff.mp hu).1
  have hexp : NormedSpace.exp ((φ / 2) • u) =
      (⟨Real.cos (φ / 2), Real.sin (φ / 2) * u.imI,
        Real.sin (φ / 2) * u.imJ, Real.sin (φ / 2) * u.imK⟩ : ℍ) := by
    rw [exp_smul_of_mem_eyeSphere hu (φ / 2)]
    ext <;> simp [hre]
  change Quaternion.toSO3 (star (NormedSpace.exp ((φ / 2) • u))) =
    NormedSpace.exp (φ • TauCeti.crossProductMatrix ℝ (pureQuatToVec u).ofLp)
  rw [hexp]
  have hstar : star (⟨Real.cos (φ / 2), Real.sin (φ / 2) * u.imI,
      Real.sin (φ / 2) * u.imJ, Real.sin (φ / 2) * u.imK⟩ : ℍ) =
      ⟨Real.cos (φ / 2), Real.sin (φ / 2) * (-(pureQuatToVec u).ofLp) 0,
        Real.sin (φ / 2) * (-(pureQuatToVec u).ofLp) 1,
        Real.sin (φ / 2) * (-(pureQuatToVec u).ofLp) 2⟩ := by
    ext <;> simp [pureQuatToVec_apply, Quaternion.imVec_apply]
  rw [hstar]
  have hn : (-(pureQuatToVec u).ofLp) ⬝ᵥ (-(pureQuatToVec u).ofLp) = 1 := by
    have hnorm := norm_pureQuatToVec hre
    rw [(mem_eyeSphere_iff_norm.mp hu).2] at hnorm
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at hsq
    simp only [dotProduct, Fin.sum_univ_three, Pi.neg_apply, neg_mul_neg,
      RCLike.inner_apply, conj_trivial] at hsq ⊢
    linarith
  have hrot := Quaternion.toSO3_cos_sin_half hn φ
  rw [map_neg, smul_neg, neg_neg] at hrot
  exact hrot

/-- **Definition 1** (`samplepaper.tex:317-320`): The Hopf bundle `χ : S³ = ℍ₁ → S²_E`
defined by `χ(a) = Ad_a i = a * i * star a`. -/
def hopfMap (a : ℍ) : ℍ := quatAd a quatI

theorem hopfMap_def (a : ℍ) : hopfMap a = quatAd a quatI := by
  unfold hopfMap; rfl

@[simp] theorem hopfMap_one : hopfMap 1 = quatI := by simp [hopfMap_def]

@[simp] theorem hopfMap_neg (a : ℍ) : hopfMap (-a) = hopfMap a := by simp [hopfMap_def]

theorem hopfMap_equivariant (g a : ℍ) : hopfMap (g * a) = quatAd g (hopfMap a) :=
  quatAd_mul g a quatI

theorem hopfMap_mem_eyeSphere {a : ℍ} (ha : a ∈ unitQuatSphere) : hopfMap a ∈ eyeSphere :=
  quatAd_mem_eyeSphere ha quatI_mem_eyeSphere

/-- Explicit coordinate formula for `χ(a)` in the basis `(i, j, k)`. -/
theorem hopfMap_coords (a : ℍ) :
    hopfMap a =
      (a.re ^ 2 + a.imI ^ 2 - a.imJ ^ 2 - a.imK ^ 2) • quatI +
      (2 * (a.imI * a.imJ + a.re * a.imK)) • quatJ +
      (2 * (a.imI * a.imK - a.re * a.imJ)) • quatK := by
  ext <;>
    simp [hopfMap_def, quatAd_def] <;>
    ring

/-- Listing's sphere `S²_L = S³ ∩ span(1, j, k) = S³ ∩ i⊥`. -/
def listingSphere : Set ℍ := {a : ℍ | a.normSq = 1 ∧ a.imI = 0}

theorem listingSphere_def : listingSphere = {a : ℍ | a.normSq = 1 ∧ a.imI = 0} := by
  unfold listingSphere; rfl

@[simp] theorem mem_listingSphere_iff {a : ℍ} : a ∈ listingSphere ↔ a.normSq = 1 ∧ a.imI = 0 := by
  rw [listingSphere_def]; rfl

theorem listingSphere_subset_unitQuatSphere : listingSphere ⊆ unitQuatSphere :=
  fun _ ha ↦ (mem_listingSphere_iff.mp ha).1

/-- Listing's hemisphere `S⁺_L = {a = a₀ 1 + a₂ j + a₃ k ∈ S²_L | a₀ > 0}` (the configuration
space of the eye under Listing's law). -/
def listingHemisphere : Set ℍ := {a : ℍ | a.normSq = 1 ∧ a.imI = 0 ∧ 0 < a.re}

theorem listingHemisphere_def :
    listingHemisphere = {a : ℍ | a.normSq = 1 ∧ a.imI = 0 ∧ 0 < a.re} := by
  unfold listingHemisphere; rfl

@[simp] theorem mem_listingHemisphere_iff {a : ℍ} :
    a ∈ listingHemisphere ↔ a.normSq = 1 ∧ a.imI = 0 ∧ 0 < a.re := by
  rw [listingHemisphere_def]; rfl

theorem listingHemisphere_subset_listingSphere : listingHemisphere ⊆ listingSphere :=
  fun _ ha ↦ ⟨(mem_listingHemisphere_iff.mp ha).1, (mem_listingHemisphere_iff.mp ha).2.1⟩

theorem listingHemisphere_subset_unitQuatSphere : listingHemisphere ⊆ unitQuatSphere :=
  fun _ ha ↦ (mem_listingHemisphere_iff.mp ha).1

theorem one_mem_listingHemisphere : (1 : ℍ) ∈ listingHemisphere :=
  mem_listingHemisphere_iff.mpr ⟨by simp, rfl, by simp⟩

theorem star_mem_listingHemisphere {a : ℍ} (ha : a ∈ listingHemisphere) :
    star a ∈ listingHemisphere := by
  rcases mem_listingHemisphere_iff.mp ha with ⟨hnsq, himI, hre⟩
  exact mem_listingHemisphere_iff.mpr
    ⟨by rw [Quaternion.normSq_star]; exact hnsq, by simp [himI], by simp [hre]⟩

/-- Listing's circle `S¹_L = {a ∈ S²_L | a₀ = 0} = S³ ∩ span(j, k)` (boundary of `S⁺_L`). -/
def listingCircle : Set ℍ := {p : ℍ | p.normSq = 1 ∧ p.re = 0 ∧ p.imI = 0}

theorem listingCircle_def :
    listingCircle = {p : ℍ | p.normSq = 1 ∧ p.re = 0 ∧ p.imI = 0} := by
  unfold listingCircle; rfl

@[simp] theorem mem_listingCircle_iff {p : ℍ} :
    p ∈ listingCircle ↔ p.normSq = 1 ∧ p.re = 0 ∧ p.imI = 0 := by
  rw [listingCircle_def]; rfl

theorem listingCircle_subset_listingSphere : listingCircle ⊆ listingSphere :=
  fun _ hp ↦ ⟨(mem_listingCircle_iff.mp hp).1, (mem_listingCircle_iff.mp hp).2.2⟩

theorem listingCircle_subset_eyeSphere : listingCircle ⊆ eyeSphere :=
  fun _ hp ↦ ⟨(mem_listingCircle_iff.mp hp).2.1, (mem_listingCircle_iff.mp hp).1⟩

theorem quatJ_mem_listingCircle : quatJ ∈ listingCircle := ⟨normSq_quatJ, rfl, rfl⟩
theorem quatK_mem_listingCircle : quatK ∈ listingCircle := ⟨normSq_quatK, rfl, rfl⟩

/-- **Definition 2(i)** (`samplepaper.tex:333`): Listing's section `σ : S̃²_E → S⁺_L`
given explicitly by `σ(A) = (1 - A * i) / ‖1 - A * i‖`. -/
noncomputable def listingSection (A : ℍ) : ℍ := ‖1 - A * quatI‖⁻¹ • (1 - A * quatI)

theorem listingSection_def (A : ℍ) :
    listingSection A = ‖1 - A * quatI‖⁻¹ • (1 - A * quatI) := by
  unfold listingSection; rfl

@[simp] theorem listingSection_quatI : listingSection quatI = 1 := by
  have h1 : (1 : ℍ) - quatI * quatI = (2 : ℝ) := by
    rw [quatI_mul_quatI, sub_neg_eq_add]
    ext <;> simp
    norm_num
  rw [listingSection_def, h1, Quaternion.norm_coe, Real.norm_of_nonneg (by norm_num)]
  ext <;> simp

/-- **Definition 2(ii)** (`samplepaper.tex:334-335`): The standard (primary) orthonormal frame
`f¹ = (i, j, k)` of `E³`. -/
def standardFrame : Fin 3 → ℍ := ![quatI, quatJ, quatK]

@[simp] theorem standardFrame_zero : standardFrame 0 = quatI := by unfold standardFrame; rfl
@[simp] theorem standardFrame_one : standardFrame 1 = quatJ := by unfold standardFrame; rfl
@[simp] theorem standardFrame_two : standardFrame 2 = quatK := by unfold standardFrame; rfl

/-- **Definition 2(ii)** (`samplepaper.tex:335`): The admissible (moving) orthonormal frame
`fᵃ = Ad_a f¹ = (a i a⁻¹, a j a⁻¹, a k a⁻¹)` associated to `a ∈ S⁺_L`. -/
def admissibleFrame (a : ℍ) (idx : Fin 3) : ℍ := quatAd a (standardFrame idx)

theorem admissibleFrame_def (a : ℍ) (idx : Fin 3) :
    admissibleFrame a idx = quatAd a (standardFrame idx) := by
  unfold admissibleFrame; rfl

@[simp] theorem admissibleFrame_one (idx : Fin 3) : admissibleFrame 1 idx = standardFrame idx := by
  simp [admissibleFrame_def]

@[simp] theorem admissibleFrame_zero (a : ℍ) : admissibleFrame a 0 = hopfMap a := by
  rw [admissibleFrame_def, standardFrame_zero, hopfMap_def]

end Papers.arxiv_2306_15074
