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

public import «Papers».arxiv_2306_15074.HopfListing
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Listing's Law Eye-Position Frame, Saccade Descriptions, and the Law of Half Angle

Formalization of Section 3 (`samplepaper.tex:357-366`) and Section 4 (`samplepaper.tex:368-415`)
of `arXiv:2306.15074v1`:
- **Section 3 (Listing's law)**: Every admissible frame `fᵃ = Ad_a f¹` (`a ∈ S³`) is orthonormal,
  and Listing's law selects the unique admissible eye-position frame `f(A) = f^{σ(A)}` at each
  gaze direction `A ∈ S̃²_E` (`f(A)₀ = A`).
- **Definition 3**: For `A ∈ S̃²_E`, the `A`-Listing normal `N_A = (i + A) / ‖i + A‖` and the
  `A`-Listing plane `L_A = N_A⊥ ⊂ E³`.
- **Three descriptions of a saccade `Sac(A, B)`**:
  1. Geodesic segment `ab` in Listing's hemisphere `S⁺_L` (`saccadeQuatCurve`),
  2. Gaze curve `AB = χ(ab)` in `S̃²_E` (`saccadeGazeCurve`),
  3. One-parameter rotation curve `R^{t φ}_Ω` in `SO(3)` (`saccadeRotCurve`).
- **Proposition 3**:
  (i) The rotation axis `[Ω] = ℝ Ω` of any saccade starting at `A` lies in `L_A = N_A⊥`.
  (ii) **Law of half angle**: `Sac(A, B)` is realized by rotation `R^φ_Ω` around
       `[Ω] = ℝ(N_A × N_B) = L_A ∩ L_B` by angle `φ = 2 ψ` where
       `ψ = ∠(N_A, N_B) = ∠(A + i, B + i)`.
  (iii) For two consecutive saccades `Sac(A₀, A₁)` and `Sac(A₁, A₂)` with linearly independent
        axes `Ω₁, Ω₂`, `L_{A₁} = span(Ω₁, Ω₂)` and `N_{A₁} = i* / ‖i*‖`, where `i*` is the
        first dual vector to the basis `(i, Ω₁, Ω₂)`.

## Main declarations

- `Papers.«arxiv-2306.15074».admissibleFrame_inner`: orthonormality of `fᵃ` (`a ∈ S³`).
- `Papers.«arxiv-2306.15074».eyePositionFrame`, `eyePositionFrame_zero`: Listing's law
  eye-position frame `f(A) = f^{σ(A)}` (Section 3).
- `Papers.«arxiv-2306.15074».listingNormal`, `listingPlane`: `N_A` and `L_A` (Definition 3).
- `Papers.«arxiv-2306.15074».listingNormal_hopfMap`: `N_{χ(a)} = a * i` for `a ∈ S⁺_L`.
- `Papers.«arxiv-2306.15074».saccadeAxis`, `saccadeAngle`, `saccadeQuatCurve`,
  `saccadeGazeCurve`, `saccadeRotCurve`: the three descriptions of a saccade.
- `Papers.«arxiv-2306.15074».saccadeQuatCurve_eq_listingGeodesic`,
  `saccadeGazeCurve_mem_gazeCircle`, `saccadeRotCurve_mulVec_eq_saccadeGazeCurve`:
  explicit equivalence of all three descriptions of `Sac(A, B)`.
- `Papers.«arxiv-2306.15074».proposition_3_i_axis_mem_listingPlane`: Proposition 3(i).
- `Papers.«arxiv-2306.15074».proposition_3_ii_law_of_half_angle`,
  `saccadeHalfAngle_eq_angle_from_southPole`: Proposition 3(ii) and inscribed-angle identity.
- `Papers.«arxiv-2306.15074».proposition_3_iii_listingPlane_eq_span`,
  `proposition_3_iii_listingNormal_eq_dual`: Proposition 3(iii).

## Source correspondence

- `samplepaper.tex:357-366` (Section 3, Listing's law).
- `samplepaper.tex:368-415` (Section 4, Definition 3, Proposition 3).

## Formalization notes

- In Proposition 3(iii) (`samplepaper.tex:391-392`), "distinct axes of rotation `Ω₁, Ω₂`"
  means distinct 1-dimensional axes `[Ω₁] ≠ [Ω₂]` (equivalently `Ω₁` and `Ω₂` are linearly
  independent, `Ω₂ ≠ ±Ω₁`); if `Ω₂ = -Ω₁`, then `[Ω₁] = [Ω₂]` and `span(Ω₁, Ω₂)` has
  dimension 1 rather than 2.
-/

public section

open scoped Quaternion RealInnerProductSpace
open Matrix

namespace Papers.arxiv_2306_15074

/-! ### Quaternion cross product on `E³` -/

/-- The cross product `u × v` on `E³ = Im ℍ`, transported from `Fin 3 → ℝ`. -/
def quatCross (u v : ℍ) : ℍ :=
  ⟨0, u.imJ * v.imK - u.imK * v.imJ, u.imK * v.imI - u.imI * v.imK,
    u.imI * v.imJ - u.imJ * v.imI⟩

theorem quatCross_def (u v : ℍ) :
    quatCross u v =
      ⟨0, u.imJ * v.imK - u.imK * v.imJ, u.imK * v.imI - u.imI * v.imK,
        u.imI * v.imJ - u.imJ * v.imI⟩ := by
  unfold quatCross; rfl

@[simp] theorem quatCross_re (u v : ℍ) : (quatCross u v).re = 0 := by rw [quatCross_def]
@[simp] theorem quatCross_imI (u v : ℍ) : (quatCross u v).imI = u.imJ * v.imK - u.imK * v.imJ := by
  rw [quatCross_def]
@[simp] theorem quatCross_imJ (u v : ℍ) : (quatCross u v).imJ = u.imK * v.imI - u.imI * v.imK := by
  rw [quatCross_def]
@[simp] theorem quatCross_imK (u v : ℍ) : (quatCross u v).imK = u.imI * v.imJ - u.imJ * v.imI := by
  rw [quatCross_def]

theorem pureQuatToVec_quatCross (u v : ℍ) :
    pureQuatToVec (quatCross u v) =
      WithLp.toLp 2 (crossProduct (Quaternion.imVec u) (Quaternion.imVec v)) := by
  ext i
  fin_cases i <;>
    simp [pureQuatToVec_apply, quatCross_def, Quaternion.imVec_def, crossProduct]

@[simp] theorem quatCross_self (u : ℍ) : quatCross u u = 0 := by
  ext <;> simp <;> ring

@[simp] theorem quatCross_neg_left (u v : ℍ) : quatCross (-u) v = -quatCross u v := by
  ext <;> simp <;> ring

@[simp] theorem quatCross_neg_right (u v : ℍ) : quatCross u (-v) = -quatCross u v := by
  ext <;> simp <;> ring

theorem quatCross_skew (u v : ℍ) : quatCross v u = -quatCross u v := by
  ext <;> simp <;> ring

/-- Fundamental quaternion product identity for pure imaginary quaternions `u, v ∈ E³`:
`u * v = -⟪u, v⟫ + u × v`. -/
theorem pure_mul_eq_neg_inner_add_quatCross {u v : ℍ} (hu : u.re = 0) (hv : v.re = 0) :
    u * v = (-⟪u, v⟫ : ℝ) + quatCross u v := by
  ext <;> simp [Quaternion.inner_def, hu, hv] <;> ring

/-- Left orthogonality `⟪u × v, u⟫ = 0`. -/
theorem inner_quatCross_left (u v : ℍ) : ⟪quatCross u v, u⟫ = 0 := by
  simp [Quaternion.inner_def]
  ring

/-- Right orthogonality `⟪u × v, v⟫ = 0`. -/
theorem inner_quatCross_right (u v : ℍ) : ⟪quatCross u v, v⟫ = 0 := by
  rw [quatCross_skew, inner_neg_left, inner_quatCross_left, neg_zero]

/-- Lagrange norm-squared identity for `u, v ∈ E³`: `‖u × v‖² = u.normSq * v.normSq - ⟪u, v⟫²`. -/
theorem normSq_quatCross {u v : ℍ} (hu : u.re = 0) (hv : v.re = 0) :
    (quatCross u v).normSq = u.normSq * v.normSq - ⟪u, v⟫ ^ 2 := by
  simp [Quaternion.normSq_def', Quaternion.inner_def, hu, hv]
  ring

/-- Scalar triple product identity: `⟪w, u × v⟫ = ⟪u, v × w⟫`. -/
theorem inner_quatCross_comm (u v w : ℍ) :
    ⟪w, quatCross u v⟫ = ⟪u, quatCross v w⟫ := by
  simp [Quaternion.inner_def]
  ring

/-- Cross product vanishes iff `u` and `v` are linearly dependent in `E³`. -/
theorem quatCross_eq_zero_iff_not_linearIndependent {u v : ℍ} (hu : u.re = 0) (hv : v.re = 0) :
    quatCross u v = 0 ↔ ¬ LinearIndependent ℝ ![u, v] := by
  constructor
  · intro h0 hli
    have hnsq : (quatCross u v).normSq = 0 := by rw [h0]; simp
    rw [normSq_quatCross hu hv] at hnsq
    have hu0 : u ≠ 0 := hli.ne_zero 0
    have hcomb_nsq : (⟪u, v⟫ • u - u.normSq • v).normSq = 0 := by
      simp only [Quaternion.normSq_def', Quaternion.inner_def, Quaternion.re_sub,
        Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_smul,
        Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        hu, hv, smul_eq_mul] at hnsq ⊢
      linear_combination (u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2) * hnsq
    have hcomb_zero : ⟪u, v⟫ • u + (-u.normSq) • v = 0 := by
      rw [neg_smul, ← sub_eq_add_neg]
      exact Quaternion.normSq_eq_zero.mp hcomb_nsq
    have hdep := Fintype.linearIndependent_iff.mp hli ![⟪u, v⟫, -u.normSq] (by
      rw [Fin.sum_univ_two]; exact hcomb_zero)
    have h1 := hdep 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero,
      Quaternion.normSq_eq_zero] at h1
    exact hu0 h1
  · intro hnli
    by_contra hne
    apply hnli
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have hu_eq : u = (-(g 1 / g 0)) • v := by
        have h1 : g 0 • u = (-g 1) • v := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
        calc u = (g 0)⁻¹ • (g 0 • u) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (g 0)⁻¹ • ((-g 1) • v) := by rw [h1]
          _ = (-(g 1 / g 0)) • v := by rw [smul_smul]; congr 1; ring
      apply hne
      rw [hu_eq]
      ext <;> simp <;> ring
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hg
      refine (smul_eq_zero.mp hg).resolve_right fun hv0 ↦ hne ?_
      ext <;> simp [hv0, quatCross_def]
    intro i; fin_cases i <;> assumption

/-! ### Section 3: Listing's law and admissible eye-position frames -/

/-- Orthonormality of any admissible frame `fᵃ = Ad_a f¹` (`samplepaper.tex:335, 360`). -/
theorem admissibleFrame_inner {a : ℍ} (ha : a ∈ unitQuatSphere) (idx₁ idx₂ : Fin 3) :
    ⟪admissibleFrame a idx₁, admissibleFrame a idx₂⟫ = if idx₁ = idx₂ then 1 else 0 := by
  rw [admissibleFrame_def, admissibleFrame_def, inner_quatAd ha]
  fin_cases idx₁ <;> fin_cases idx₂ <;>
    simp [standardFrame_zero, standardFrame_one, standardFrame_two, Quaternion.inner_def]

/-- **Section 3** (`samplepaper.tex:360-361`): The unique admissible eye-position frame
`f(A) = f^{σ(A)}` determined by Listing's law at gaze direction `A ∈ S̃²_E`. -/
noncomputable def eyePositionFrame (A : ℍ) : Fin 3 → ℍ := admissibleFrame (listingSection A)

theorem eyePositionFrame_def (A : ℍ) :
    eyePositionFrame A = admissibleFrame (listingSection A) := by
  unfold eyePositionFrame; rfl

/-- **Section 3** (`samplepaper.tex:360-361`): The first vector of `f(A)` is the gaze direction
`A` for every `A ∈ S̃²_E`. -/
theorem eyePositionFrame_zero {A : ℍ} (hA : A ∈ puncturedEyeSphere) :
    eyePositionFrame A 0 = A := by
  rw [eyePositionFrame_def, admissibleFrame_zero, hopfMap_listingSection hA]

/-! ### Definition 3: `A`-Listing's normal `N_A` and `A`-Listing's plane `L_A` -/

/-- **Definition 3** (`samplepaper.tex:383-384`): The `A`-Listing normal
`N_A = (i + A) / ‖i + A‖` for `A ∈ S̃²_E`. -/
noncomputable def listingNormal (A : ℍ) : ℍ := ‖quatI + A‖⁻¹ • (quatI + A)

theorem listingNormal_def (A : ℍ) :
    listingNormal A = ‖quatI + A‖⁻¹ • (quatI + A) := by
  unfold listingNormal; rfl

/-- **Definition 3** (`samplepaper.tex:383-384`): The `A`-Listing plane
`L_A = N_A⊥ ⊂ E³` orthogonal to `N_A`. -/
noncomputable def listingPlane (A : ℍ) : Submodule ℝ ℍ where
  carrier := {v : ℍ | v.re = 0 ∧ ⟪v, listingNormal A⟫ = 0}
  zero_mem' := ⟨rfl, inner_zero_left _⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by rw [inner_add_left, hx.2, hy.2, add_zero]⟩
  smul_mem' r x hx := ⟨by simp [hx.1], by rw [real_inner_smul_left, hx.2, mul_zero]⟩

@[simp] theorem mem_listingPlane_iff {A v : ℍ} :
    v ∈ listingPlane A ↔ v.re = 0 ∧ ⟪v, listingNormal A⟫ = 0 := by
  unfold listingPlane; rfl

@[simp] theorem listingNormal_quatI : listingNormal quatI = quatI := by
  have h2 : quatI + quatI = (2 : ℝ) • quatI := by ext <;> simp [one_add_one_eq_two]
  rw [listingNormal_def, h2, norm_smul, Real.norm_of_nonneg (by norm_num), norm_quatI, mul_one,
    smul_smul]
  norm_num

theorem normSq_quatI_add {A : ℍ} (hA : A ∈ eyeSphere) :
    (quatI + A).normSq = 2 * (1 + A.imI) := by
  rcases mem_eyeSphere_iff.mp hA with ⟨hre, hnsq⟩
  simp only [Quaternion.normSq_def', hre] at hnsq
  simp only [Quaternion.normSq_def', Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, quatI_re, quatI_imI, quatI_imJ, quatI_imK, hre]
  linarith [sq A.imI, sq A.imJ, sq A.imK]

private lemma norm_quatI_add {A : ℍ} (hA : A ∈ eyeSphere) :
    ‖quatI + A‖ = Real.sqrt (2 * (1 + A.imI)) := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_quatI_add hA]

theorem norm_quatI_add_pos {A : ℍ} (hA : A ∈ puncturedEyeSphere) :
    0 < ‖quatI + A‖ := by
  have hA_eye := (mem_puncturedEyeSphere_iff.mp hA).1
  have himI := (mem_puncturedEyeSphere_iff_imI_gt_neg_one hA_eye).mp hA
  rw [norm_quatI_add hA_eye]
  exact Real.sqrt_pos.mpr (by linarith)

/-- `N_A ∈ S²_E` for every `A ∈ S̃²_E`. -/
theorem listingNormal_mem_eyeSphere {A : ℍ} (hA : A ∈ puncturedEyeSphere) :
    listingNormal A ∈ eyeSphere := by
  have hA_eye := (mem_puncturedEyeSphere_iff.mp hA).1
  have himI := (mem_puncturedEyeSphere_iff_imI_gt_neg_one hA_eye).mp hA
  have hpos : 0 < 2 * (1 + A.imI) := by linarith
  rw [listingNormal_def]
  refine mem_eyeSphere_iff.mpr ⟨by simp [(mem_eyeSphere_iff.mp hA_eye).1], ?_⟩
  rw [Quaternion.normSq_smul, normSq_quatI_add hA_eye, norm_quatI_add hA_eye, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- `⟪N_A, i⟫ > 0` for every `A ∈ S̃²_E`. -/
theorem inner_listingNormal_quatI_pos {A : ℍ} (hA : A ∈ puncturedEyeSphere) :
    0 < ⟪listingNormal A, quatI⟫ := by
  have hA_eye := (mem_puncturedEyeSphere_iff.mp hA).1
  have himI := (mem_puncturedEyeSphere_iff_imI_gt_neg_one hA_eye).mp hA
  have hnorm_pos := norm_quatI_add_pos hA
  rw [listingNormal_def, real_inner_smul_left]
  have hinner : ⟪quatI + A, quatI⟫ = 1 + A.imI := by
    simp [Quaternion.inner_def, (mem_eyeSphere_iff.mp hA_eye).1]
  rw [hinner]
  exact mul_pos (inv_pos.mpr hnorm_pos) (by linarith)

/-- **Fundamental quaternion identity**: for `a ∈ S⁺_L`, `N_{χ(a)} = a * i`. -/
theorem listingNormal_hopfMap {a : ℍ} (ha : a ∈ listingHemisphere) :
    listingNormal (hopfMap a) = a * quatI := by
  rcases mem_listingHemisphere_iff.mp ha with ⟨hnsq, himI, hre_pos⟩
  have hsum : a.re ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', himI, zero_pow (by decide : 2 ≠ 0), add_zero] at hnsq
    linarith [sq a.re, sq a.imJ, sq a.imK]
  have hA := hopfMap_mapsTo_puncturedEyeSphere ha
  have hA_eye := (mem_puncturedEyeSphere_iff.mp hA).1
  rw [listingNormal_def, norm_quatI_add hA_eye,
    hopfMap_eq_of_mem_listingSphere (listingHemisphere_subset_listingSphere ha)]
  have hval : 2 * (1 + ((2 * a.re ^ 2 - 1) • quatI + (2 * a.re * a.imK) • quatJ +
      (-2 * a.re * a.imJ) • quatK).imI) = (2 * a.re) ^ 2 := by
    simp; ring
  rw [hval, Real.sqrt_sq (by linarith)]
  have ha_ne : a.re ≠ 0 := hre_pos.ne'
  ext
  · simp [himI]
  · simp; field_simp [ha_ne]; ring
  · simp; field_simp [ha_ne]
  · simp; field_simp [ha_ne]

/-- Inverse correspondence: any `N ∈ S²_E` with `⟪N, i⟫ > 0` equals `N_{χ(a)}` for the unique
`a = -N * i ∈ S⁺_L`. -/
theorem neg_mul_quatI_mem_listingHemisphere {N : ℍ} (hN : N ∈ eyeSphere)
    (hNi : 0 < ⟪N, quatI⟫) : -N * quatI ∈ listingHemisphere := by
  rcases mem_eyeSphere_iff.mp hN with ⟨hre, hnsq⟩
  have himI_pos : 0 < N.imI := by
    simpa [Quaternion.inner_def, hre] using hNi
  refine mem_listingHemisphere_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [map_mul, Quaternion.normSq_neg, hnsq, normSq_quatI, mul_one]
  · simp [hre]
  · simp [hre, himI_pos]

theorem listingNormal_hopfMap_neg_mul_quatI {N : ℍ} (hN : N ∈ eyeSphere)
    (hNi : 0 < ⟪N, quatI⟫) : listingNormal (hopfMap (-N * quatI)) = N := by
  rw [listingNormal_hopfMap (neg_mul_quatI_mem_listingHemisphere hN hNi), mul_assoc,
    quatI_mul_quatI, mul_neg, mul_one, neg_neg]

/-- Injectivity of `A ↦ N_A` on `S̃²_E`. -/
theorem listingNormal_injOn : Set.InjOn listingNormal puncturedEyeSphere := by
  intro A hA B hB heq
  have ha := listingSection_mapsTo_listingHemisphere hA
  have hb := listingSection_mapsTo_listingHemisphere hB
  have h1 : listingSection A * quatI = listingSection B * quatI := by
    rw [← listingNormal_hopfMap ha, ← listingNormal_hopfMap hb,
      hopfMap_listingSection hA, hopfMap_listingSection hB, heq]
  have hab : listingSection A = listingSection B := by
    calc listingSection A = (listingSection A * quatI) * (-quatI) := by
          rw [mul_assoc, mul_neg, quatI_mul_quatI, neg_neg, mul_one]
      _ = (listingSection B * quatI) * (-quatI) := by rw [h1]
      _ = listingSection B := by
          rw [mul_assoc, mul_neg, quatI_mul_quatI, neg_neg, mul_one]
  calc A = hopfMap (listingSection A) := (hopfMap_listingSection hA).symm
    _ = hopfMap (listingSection B) := by rw [hab]
    _ = B := hopfMap_listingSection hB

/-- `L_A = L_B ↔ A = B` for `A, B ∈ S̃²_E`. -/
theorem listingPlane_eq_iff {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) : listingPlane A = listingPlane B ↔ A = B := by
  refine ⟨fun hpl ↦ listingNormal_injOn hA hB ?_, fun h ↦ by rw [h]⟩
  have hNA := listingNormal_mem_eyeSphere hA
  have hNB := listingNormal_mem_eyeSphere hB
  have hNAi := inner_listingNormal_quatI_pos hA
  have hNBi := inner_listingNormal_quatI_pos hB
  -- `N_A - ⟪N_A, N_B⟫ • N_B ∈ L_B = L_A`, so `⟪N_A, N_B⟫^2 = 1`.
  let w := listingNormal A - ⟪listingNormal A, listingNormal B⟫ • listingNormal B
  have hw_B : w ∈ listingPlane B := by
    refine mem_listingPlane_iff.mpr ⟨?_, ?_⟩
    · simp only [w, Quaternion.re_sub, Quaternion.re_smul, (mem_eyeSphere_iff.mp hNA).1,
        (mem_eyeSphere_iff.mp hNB).1, smul_eq_mul, mul_zero, sub_self]
    · rw [inner_sub_left, real_inner_smul_left]
      have h1 : ⟪listingNormal B, listingNormal B⟫ = 1 := by
        rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hNB).2]
      rw [h1, mul_one, sub_self]
  rw [← hpl] at hw_B
  have hw_orth := (mem_listingPlane_iff.mp hw_B).2
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm (listingNormal B) (listingNormal A)]
    at hw_orth
  have hNA1 : ⟪listingNormal A, listingNormal A⟫ = 1 := by
    rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hNA).2]
  rw [hNA1] at hw_orth
  have hsq : ⟪listingNormal A, listingNormal B⟫ ^ 2 = 1 := by
    have hcomm : ⟪listingNormal B, listingNormal A⟫ = ⟪listingNormal A, listingNormal B⟫ :=
      real_inner_comm _ _
    rw [hcomm] at hw_orth
    linear_combination -hw_orth
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · have hdiff : (listingNormal A - listingNormal B).normSq = 0 := by
      have hexp : (listingNormal A - listingNormal B).normSq =
          (listingNormal A).normSq + (listingNormal B).normSq -
            2 * ⟪listingNormal A, listingNormal B⟫ := by
        simp [Quaternion.normSq_def', Quaternion.inner_def]; ring
      rw [hexp, (mem_eyeSphere_iff.mp hNA).2, (mem_eyeSphere_iff.mp hNB).2, hpos]
      ring
    exact sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp hdiff)
  · exfalso
    have hsum : (listingNormal A + listingNormal B).normSq = 0 := by
      have hexp : (listingNormal A + listingNormal B).normSq =
          (listingNormal A).normSq + (listingNormal B).normSq +
            2 * ⟪listingNormal A, listingNormal B⟫ := by
        simp [Quaternion.normSq_def', Quaternion.inner_def]; ring
      rw [hexp, (mem_eyeSphere_iff.mp hNA).2, (mem_eyeSphere_iff.mp hNB).2, hneg]
      ring
    have heq_neg : listingNormal A = -listingNormal B :=
      eq_neg_of_add_eq_zero_left (Quaternion.normSq_eq_zero.mp hsum)
    rw [heq_neg, inner_neg_left] at hNAi
    linarith

/-! ### Three descriptions of saccades & Proposition 3 -/

/-- Half-angle `ψ = ∠(N_A, N_B)` between Listing's normals of `A` and `B`. -/
noncomputable def saccadeHalfAngle (A B : ℍ) : ℝ :=
  InnerProductGeometry.angle (pureQuatToVec (listingNormal A)) (pureQuatToVec (listingNormal B))

theorem saccadeHalfAngle_def (A B : ℍ) :
    saccadeHalfAngle A B =
      InnerProductGeometry.angle (pureQuatToVec (listingNormal A))
        (pureQuatToVec (listingNormal B)) := by
  unfold saccadeHalfAngle; rfl

/-- Saccadic rotation angle `φ = 2 ∠(N_A, N_B)` (`samplepaper.tex:387-390`). -/
noncomputable def saccadeAngle (A B : ℍ) : ℝ := 2 * saccadeHalfAngle A B

theorem saccadeAngle_def (A B : ℍ) :
    saccadeAngle A B = 2 * saccadeHalfAngle A B := by
  unfold saccadeAngle; rfl

/-- Unit rotation axis `Ω = (N_A × N_B) / ‖N_A × N_B‖` of `Sac(A, B)` (`samplepaper.tex:388`). -/
noncomputable def saccadeAxis (A B : ℍ) : ℍ :=
  ‖quatCross (listingNormal A) (listingNormal B)‖⁻¹ •
    quatCross (listingNormal A) (listingNormal B)

theorem saccadeAxis_def (A B : ℍ) :
    saccadeAxis A B =
      ‖quatCross (listingNormal A) (listingNormal B)‖⁻¹ •
        quatCross (listingNormal A) (listingNormal B) := by
  unfold saccadeAxis; rfl

/-- Description (i) of `Sac(A, B)` (`samplepaper.tex:375`): geodesic segment in `S⁺_L`
connecting `a = σ(A)` to `b = σ(B)`, parametrized by `t ∈ [0, 1]`. -/
noncomputable def saccadeQuatCurve (a b : ℍ) (t : ℝ) : ℍ :=
  NormedSpace.exp
    ((t * saccadeHalfAngle (hopfMap a) (hopfMap b)) •
      saccadeAxis (hopfMap a) (hopfMap b)) * a

theorem saccadeQuatCurve_def (a b : ℍ) (t : ℝ) :
    saccadeQuatCurve a b t =
      NormedSpace.exp
        ((t * saccadeHalfAngle (hopfMap a) (hopfMap b)) •
          saccadeAxis (hopfMap a) (hopfMap b)) * a := by
  unfold saccadeQuatCurve; rfl

@[simp] theorem saccadeQuatCurve_zero (a b : ℍ) : saccadeQuatCurve a b 0 = a := by
  simp [saccadeQuatCurve_def]

/-- Description (ii) of `Sac(A, B)` (`samplepaper.tex:376`): gaze curve `χ(ab)` in `S̃²_E`. -/
noncomputable def saccadeGazeCurve (A B : ℍ) (t : ℝ) : ℍ :=
  hopfMap (saccadeQuatCurve (listingSection A) (listingSection B) t)

theorem saccadeGazeCurve_def (A B : ℍ) (t : ℝ) :
    saccadeGazeCurve A B t =
      hopfMap (saccadeQuatCurve (listingSection A) (listingSection B) t) := by
  unfold saccadeGazeCurve; rfl

/-- Description (iii) of `Sac(A, B)` (`samplepaper.tex:379`): one-parameter curve
`t ↦ R^{t φ}_Ω` in `SO(3)`. -/
noncomputable def saccadeRotCurve (A B : ℍ) (t : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rot3D (pureQuatToVec (saccadeAxis A B)) (t * saccadeAngle A B)

theorem saccadeRotCurve_def (A B : ℍ) (t : ℝ) :
    saccadeRotCurve A B t =
      rot3D (pureQuatToVec (saccadeAxis A B)) (t * saccadeAngle A B) := by
  unfold saccadeRotCurve; rfl

/-- Key product identity: `b * star a = ⟪N_A, N_B⟫ + N_A × N_B` for `a, b ∈ S⁺_L`. -/
theorem listingHemisphere_mul_star_eq {a b : ℍ} (ha : a ∈ listingHemisphere)
    (hb : b ∈ listingHemisphere) :
    b * star a =
      (⟪listingNormal (hopfMap a), listingNormal (hopfMap b)⟫ : ℝ) +
        quatCross (listingNormal (hopfMap a)) (listingNormal (hopfMap b)) := by
  have hA := hopfMap_mapsTo_puncturedEyeSphere ha
  have hB := hopfMap_mapsTo_puncturedEyeSphere hb
  have hNA := listingNormal_mem_eyeSphere hA
  have hNB := listingNormal_mem_eyeSphere hB
  have hprod : (b * quatI) * (a * quatI) = -(b * star a) := by
    have ha_star : star a = a.re - a.imI • quatI - a.imJ • quatJ - a.imK • quatK := by
      ext <;> simp
    have hqi : quatI * a = star a * quatI := by
      rcases mem_listingHemisphere_iff.mp ha with ⟨_, ha_imI, _⟩
      ext <;> simp [ha_imI]
    calc (b * quatI) * (a * quatI)
        = b * (quatI * a) * quatI := by simp only [mul_assoc]
      _ = b * (star a * quatI) * quatI := by rw [hqi]
      _ = (b * star a) * (quatI * quatI) := by simp only [mul_assoc]
      _ = -(b * star a) := by rw [quatI_mul_quatI, mul_neg, mul_one]
  have hpm := pure_mul_eq_neg_inner_add_quatCross
    (mem_eyeSphere_iff.mp hNB).1 (mem_eyeSphere_iff.mp hNA).1
  rw [listingNormal_hopfMap ha, listingNormal_hopfMap hb] at hpm ⊢
  have hcomm : ⟪b * quatI, a * quatI⟫ = ⟪a * quatI, b * quatI⟫ := real_inner_comm _ _
  have hskew : quatCross (b * quatI) (a * quatI) = -quatCross (a * quatI) (b * quatI) :=
    quatCross_skew _ _
  rw [hprod, hcomm, hskew] at hpm
  have hneg := congrArg Neg.neg hpm
  simp only [neg_neg, neg_add, Quaternion.coe_neg] at hneg
  exact hneg

/-- Nonvanishing of `N_A × N_B` for distinct `A, B ∈ S̃²_E`. -/
theorem quatCross_listingNormal_ne_zero {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) :
    quatCross (listingNormal A) (listingNormal B) ≠ 0 := by
  intro h0
  have ha := listingSection_mapsTo_listingHemisphere hA
  have hb := listingSection_mapsTo_listingHemisphere hB
  have hmul := listingHemisphere_mul_star_eq ha hb
  rw [hopfMap_listingSection hA, hopfMap_listingSection hB, h0, add_zero] at hmul
  have ha_u1 := listingHemisphere_subset_unitQuatSphere ha
  have hb_u1 := listingHemisphere_subset_unitQuatSphere hb
  have hnsq : (listingSection B * star (listingSection A)).normSq = 1 :=
    mem_unitQuatSphere_iff.mp (unitQuatSphere_mul hb_u1 (unitQuatSphere_star ha_u1))
  rw [hmul, Quaternion.normSq_coe] at hnsq
  rcases sq_eq_one_iff.mp hnsq with h1 | hm1
  · rw [h1, Quaternion.coe_one] at hmul
    have hab : listingSection B = listingSection A := by
      calc listingSection B = (listingSection B * star (listingSection A)) * listingSection A := by
            rw [mul_assoc, unitQuatSphere_star_mul ha_u1, mul_one]
        _ = listingSection A := by rw [hmul, one_mul]
    exact hAB (by rw [← hopfMap_listingSection hA, ← hopfMap_listingSection hB, hab])
  · rw [hm1] at hmul
    have hab : listingSection B = -listingSection A := by
      calc listingSection B = (listingSection B * star (listingSection A)) * listingSection A := by
            rw [mul_assoc, unitQuatSphere_star_mul ha_u1, mul_one]
        _ = -listingSection A := by rw [hmul, Quaternion.coe_neg, Quaternion.coe_one, neg_mul,
            one_mul]
    have hre1 := (mem_listingHemisphere_iff.mp ha).2.2
    have hre2 := (mem_listingHemisphere_iff.mp hb).2.2
    rw [hab, Quaternion.re_neg] at hre2
    linarith

/-- `saccadeAxis A B ∈ S²_E` for distinct `A, B ∈ S̃²_E`. -/
theorem saccadeAxis_mem_eyeSphere {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) :
    saccadeAxis A B ∈ eyeSphere := by
  have hne := quatCross_listingNormal_ne_zero hA hB hAB
  have hpos : 0 < ‖quatCross (listingNormal A) (listingNormal B)‖ := norm_pos_iff.mpr hne
  rw [saccadeAxis_def]
  refine mem_eyeSphere_iff.mpr ⟨by simp, ?_⟩
  rw [Quaternion.normSq_smul, Quaternion.normSq_eq_norm_mul_self, inv_pow, ← sq,
    inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]

/-- **Proposition 3(i)** (`samplepaper.tex:385-386`): The rotation axis `Ω` of `Sac(A, B)`
belongs to both `L_A` and `L_B` (and `[Ω] = L_A ∩ L_B` when `A ≠ B`). -/
theorem saccadeAxis_mem_listingPlane_left (A B : ℍ) : saccadeAxis A B ∈ listingPlane A := by
  rw [mem_listingPlane_iff, saccadeAxis_def]
  exact ⟨by simp, by rw [real_inner_smul_left, inner_quatCross_left, mul_zero]⟩

theorem saccadeAxis_mem_listingPlane_right (A B : ℍ) : saccadeAxis A B ∈ listingPlane B := by
  rw [mem_listingPlane_iff, saccadeAxis_def]
  exact ⟨by simp, by rw [real_inner_smul_left, inner_quatCross_right, mul_zero]⟩

/-- **Proposition 3(i)** (`samplepaper.tex:385-386`): For a saccade `Sac(A, B)` with
`A, B ∈ S̃²_E` (`A ≠ B`), the unit rotation axis `Ω ∈ S²_E` spans `[Ω] = ℝ Ω ⊆ L_A`
and is orthogonal to `N_A`. -/
theorem proposition_3_i_axis_mem_listingPlane {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) :
    saccadeAxis A B ∈ eyeSphere ∧
      Submodule.span ℝ {saccadeAxis A B} ≤ listingPlane A ∧
      ⟪saccadeAxis A B, listingNormal A⟫ = 0 :=
  ⟨saccadeAxis_mem_eyeSphere hA hB hAB,
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (saccadeAxis_mem_listingPlane_left A B)),
    (mem_listingPlane_iff.mp (saccadeAxis_mem_listingPlane_left A B)).2⟩

/-- Any vector `v ∈ L_A ∩ L_B` is a scalar multiple of `saccadeAxis A B` when `A ≠ B`,
establishing `[Ω] = ℝ(N_A × N_B) = L_A ∩ L_B` (`samplepaper.tex:388`). -/
theorem mem_listingPlane_inter_iff_mem_span_saccadeAxis {A B v : ℍ}
    (hA : A ∈ puncturedEyeSphere) (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) :
    v ∈ listingPlane A ⊓ listingPlane B ↔ v ∈ Submodule.span ℝ {saccadeAxis A B} := by
  have hΩ_A := saccadeAxis_mem_listingPlane_left A B
  have hΩ_B := saccadeAxis_mem_listingPlane_right A B
  have hΩ_eye := saccadeAxis_mem_eyeSphere hA hB hAB
  have hΩ_ne : saccadeAxis A B ≠ 0 := by
    intro h0; have := (mem_eyeSphere_iff.mp hΩ_eye).2; simp [h0] at this
  constructor
  · intro hv
    rw [Submodule.mem_inf, mem_listingPlane_iff, mem_listingPlane_iff] at hv
    rcases hv with ⟨⟨hv_re, hv_NA⟩, ⟨_, hv_NB⟩⟩
    have hNA := listingNormal_mem_eyeSphere hA
    have hNB := listingNormal_mem_eyeSphere hB
    have hcross_ne := quatCross_listingNormal_ne_zero hA hB hAB
    have hcol : quatCross v (quatCross (listingNormal A) (listingNormal B)) = 0 := by
      ext
      · simp
      · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
          Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, Quaternion.imI_zero, hv_re, (mem_eyeSphere_iff.mp hNA).1,
          (mem_eyeSphere_iff.mp hNB).1] at hv_NA hv_NB ⊢
        linear_combination (-(listingNormal B).imI) * hv_NA + (listingNormal A).imI * hv_NB
      · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
          Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, Quaternion.imJ_zero, hv_re, (mem_eyeSphere_iff.mp hNA).1,
          (mem_eyeSphere_iff.mp hNB).1] at hv_NA hv_NB ⊢
        linear_combination (-(listingNormal B).imJ) * hv_NA + (listingNormal A).imJ * hv_NB
      · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
          Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, Quaternion.imK_zero, hv_re, (mem_eyeSphere_iff.mp hNA).1,
          (mem_eyeSphere_iff.mp hNB).1] at hv_NA hv_NB ⊢
        linear_combination (-(listingNormal B).imK) * hv_NA + (listingNormal A).imK * hv_NB
    have hnli := (quatCross_eq_zero_iff_not_linearIndependent hv_re (quatCross_re _ _)).mp hcol
    rw [Fintype.linearIndependent_iff] at hnli
    push Not at hnli
    obtain ⟨g, hg_sum, idx, hidx⟩ := hnli
    rw [Fin.sum_univ_two] at hg_sum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg_sum
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hg_sum
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hg_sum).resolve_right hcross_ne
      fin_cases idx <;> contradiction
    rw [Submodule.mem_span_singleton]
    refine ⟨-(g 1 / g 0) * ‖quatCross (listingNormal A) (listingNormal B)‖, ?_⟩
    have hnorm_ne : ‖quatCross (listingNormal A) (listingNormal B)‖ ≠ 0 :=
      (norm_pos_iff.mpr hcross_ne).ne'
    calc (-(g 1 / g 0) * ‖quatCross (listingNormal A) (listingNormal B)‖) • saccadeAxis A B
        = (-(g 1 / g 0)) • (‖quatCross (listingNormal A) (listingNormal B)‖ • saccadeAxis A B) := by
            rw [smul_smul]
      _ = (-(g 1 / g 0)) • quatCross (listingNormal A) (listingNormal B) := by
            rw [saccadeAxis_def, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_ne,
              mul_one]
      _ = (g 0)⁻¹ • ((-g 1) • quatCross (listingNormal A) (listingNormal B)) := by
            rw [smul_smul]; congr 1; ring
      _ = (g 0)⁻¹ • (g 0 • v) := by
            rw [neg_smul, eq_neg_of_add_eq_zero_right hg_sum, neg_neg]
      _ = v := by rw [smul_smul, inv_mul_cancel₀ hg0, one_smul]
  · intro hv
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.mem_inf.mpr ⟨hΩ_A, hΩ_B⟩)

/-- **Proposition 3(ii) (Law of half angle — quaternion step)** (`samplepaper.tex:387-390`):
For `a, b ∈ S⁺_L` (`a ≠ b`), `exp(ψ • Ω) * a = b` where `ψ = ∠(N_{χ(a)}, N_{χ(b)})`. -/
theorem exp_saccadeHalfAngle_mul_eq {a b : ℍ} (ha : a ∈ listingHemisphere)
    (hb : b ∈ listingHemisphere) (hab : a ≠ b) :
    NormedSpace.exp
      ((saccadeHalfAngle (hopfMap a) (hopfMap b)) •
        saccadeAxis (hopfMap a) (hopfMap b)) * a = b := by
  have ha_u1 := listingHemisphere_subset_unitQuatSphere ha
  have hA := hopfMap_mapsTo_puncturedEyeSphere ha
  have hB := hopfMap_mapsTo_puncturedEyeSphere hb
  have hAB : hopfMap a ≠ hopfMap b := fun heq ↦
    hab (by rw [← listingSection_hopfMap ha, ← listingSection_hopfMap hb, heq])
  have hNA := listingNormal_mem_eyeSphere hA
  have hNB := listingNormal_mem_eyeSphere hB
  have hΩ := saccadeAxis_mem_eyeSphere hA hB hAB
  set ψ := saccadeHalfAngle (hopfMap a) (hopfMap b)
  have hψ_nonneg : 0 ≤ ψ := InnerProductGeometry.angle_nonneg _ _
  have hψ_le_pi : ψ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hsinψ_nonneg : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ_nonneg hψ_le_pi
  have hNA_norm : ‖pureQuatToVec (listingNormal (hopfMap a))‖ = 1 := by
    rw [norm_pureQuatToVec (mem_eyeSphere_iff.mp hNA).1, (mem_eyeSphere_iff_norm.mp hNA).2]
  have hNB_norm : ‖pureQuatToVec (listingNormal (hopfMap b))‖ = 1 := by
    rw [norm_pureQuatToVec (mem_eyeSphere_iff.mp hNB).1, (mem_eyeSphere_iff_norm.mp hNB).2]
  have hcosψ : Real.cos ψ = ⟪listingNormal (hopfMap a), listingNormal (hopfMap b)⟫ := by
    have h := InnerProductGeometry.cos_angle
      (pureQuatToVec (listingNormal (hopfMap a))) (pureQuatToVec (listingNormal (hopfMap b)))
    rw [hNA_norm, hNB_norm, mul_one, div_one,
      inner_pureQuatToVec (mem_eyeSphere_iff.mp hNA).1 (mem_eyeSphere_iff.mp hNB).1] at h
    exact h
  have hcross_norm :
      ‖quatCross (listingNormal (hopfMap a)) (listingNormal (hopfMap b))‖ = Real.sin ψ := by
    have hsq : ‖quatCross (listingNormal (hopfMap a)) (listingNormal (hopfMap b))‖ ^ 2 =
        Real.sin ψ ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self,
        normSq_quatCross (mem_eyeSphere_iff.mp hNA).1 (mem_eyeSphere_iff.mp hNB).1,
        (mem_eyeSphere_iff.mp hNA).2, (mem_eyeSphere_iff.mp hNB).2, one_mul, ← hcosψ]
      linarith [Real.cos_sq_add_sin_sq ψ]
    nlinarith [norm_nonneg (quatCross (listingNormal (hopfMap a)) (listingNormal (hopfMap b)))]
  have hcross_ne := quatCross_listingNormal_ne_zero hA hB hAB
  have hsin_ne : Real.sin ψ ≠ 0 := by rw [← hcross_norm]; exact norm_ne_zero_iff.mpr hcross_ne
  rw [exp_smul_of_mem_eyeSphere hΩ ψ, saccadeAxis_def, hcross_norm, smul_smul,
    mul_inv_cancel₀ hsin_ne, one_smul, hcosψ, ← listingHemisphere_mul_star_eq ha hb,
    mul_assoc, unitQuatSphere_star_mul ha_u1, mul_one]

/-- Endpoint `saccadeQuatCurve a b 1 = b` for distinct `a, b ∈ S⁺_L` (`samplepaper.tex:375`). -/
theorem saccadeQuatCurve_one {a b : ℍ} (ha : a ∈ listingHemisphere)
    (hb : b ∈ listingHemisphere) (hab : a ≠ b) : saccadeQuatCurve a b 1 = b := by
  rw [saccadeQuatCurve_def, one_mul]
  exact exp_saccadeHalfAngle_mul_eq ha hb hab

/-- Transport of the Listing eye-position frame `f(A)` to `f(B)` under `Ad_{exp(ψ • Ω)}`
(`samplepaper.tex:364, 387-390`). -/
theorem exp_saccadeHalfAngle_eyePositionFrame {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) (idx : Fin 3) :
    quatAd (NormedSpace.exp (saccadeHalfAngle A B • saccadeAxis A B)) (eyePositionFrame A idx) =
      eyePositionFrame B idx := by
  have ha := listingSection_mapsTo_listingHemisphere hA
  have hb := listingSection_mapsTo_listingHemisphere hB
  have hab : listingSection A ≠ listingSection B := fun heq ↦
    hAB (by rw [← hopfMap_listingSection hA, ← hopfMap_listingSection hB, heq])
  have hstep := exp_saccadeHalfAngle_mul_eq ha hb hab
  rw [hopfMap_listingSection hA, hopfMap_listingSection hB] at hstep
  rw [eyePositionFrame_def, eyePositionFrame_def, admissibleFrame_def, admissibleFrame_def,
    ← quatAd_mul, hstep]

/-- Every point on `saccadeQuatCurve a b t` for `t ∈ [0, 1]` stays inside Listing's
hemisphere `S⁺_L` (`samplepaper.tex:375`). -/
theorem saccadeQuatCurve_mem_listingHemisphere {a b : ℍ} (ha : a ∈ listingHemisphere)
    (hb : b ∈ listingHemisphere) (hab : a ≠ b) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    saccadeQuatCurve a b t ∈ listingHemisphere := by
  have ha_u1 := listingHemisphere_subset_unitQuatSphere ha
  have hA := hopfMap_mapsTo_puncturedEyeSphere ha
  have hB := hopfMap_mapsTo_puncturedEyeSphere hb
  have hAB : hopfMap a ≠ hopfMap b := fun heq ↦
    hab (by rw [← listingSection_hopfMap ha, ← listingSection_hopfMap hb, heq])
  have hΩ := saccadeAxis_mem_eyeSphere hA hB hAB
  set ψ := saccadeHalfAngle (hopfMap a) (hopfMap b)
  set Ω := saccadeAxis (hopfMap a) (hopfMap b)
  have hψ_pos : 0 < ψ := by
    have hnonneg : 0 ≤ ψ := InnerProductGeometry.angle_nonneg _ _
    refine lt_of_le_of_ne hnonneg fun h0 ↦ hAB ?_
    have hNA := listingNormal_mem_eyeSphere hA
    have hNB := listingNormal_mem_eyeSphere hB
    have hNA_norm : ‖pureQuatToVec (listingNormal (hopfMap a))‖ = 1 := by
      rw [norm_pureQuatToVec (mem_eyeSphere_iff.mp hNA).1, (mem_eyeSphere_iff_norm.mp hNA).2]
    have hNB_norm : ‖pureQuatToVec (listingNormal (hopfMap b))‖ = 1 := by
      rw [norm_pureQuatToVec (mem_eyeSphere_iff.mp hNB).1, (mem_eyeSphere_iff_norm.mp hNB).2]
    have hcos := InnerProductGeometry.cos_angle
      (pureQuatToVec (listingNormal (hopfMap a))) (pureQuatToVec (listingNormal (hopfMap b)))
    have hψ_eq : InnerProductGeometry.angle (pureQuatToVec (listingNormal (hopfMap a)))
        (pureQuatToVec (listingNormal (hopfMap b))) = 0 := h0.symm
    rw [hψ_eq, Real.cos_zero, hNA_norm, hNB_norm, mul_one, div_one,
      inner_pureQuatToVec (mem_eyeSphere_iff.mp hNA).1 (mem_eyeSphere_iff.mp hNB).1] at hcos
    have hdiff : (listingNormal (hopfMap a) - listingNormal (hopfMap b)).normSq = 0 := by
      have hexp : (listingNormal (hopfMap a) - listingNormal (hopfMap b)).normSq =
          (listingNormal (hopfMap a)).normSq + (listingNormal (hopfMap b)).normSq -
            2 * ⟪listingNormal (hopfMap a), listingNormal (hopfMap b)⟫ := by
        simp [Quaternion.normSq_def', Quaternion.inner_def]; ring
      rw [hexp, (mem_eyeSphere_iff.mp hNA).2, (mem_eyeSphere_iff.mp hNB).2, ← hcos]
      ring
    exact listingNormal_injOn hA hB (sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp hdiff))
  have hψ_lt_pi : ψ < Real.pi := by
    have hle : ψ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    refine lt_of_le_of_ne hle fun hpi ↦ ?_
    have hNA := listingNormal_mem_eyeSphere hA
    have hNB := listingNormal_mem_eyeSphere hB
    have hNA_norm : ‖pureQuatToVec (listingNormal (hopfMap a))‖ = 1 := by
      rw [norm_pureQuatToVec (mem_eyeSphere_iff.mp hNA).1, (mem_eyeSphere_iff_norm.mp hNA).2]
    have hNB_norm : ‖pureQuatToVec (listingNormal (hopfMap b))‖ = 1 := by
      rw [norm_pureQuatToVec (mem_eyeSphere_iff.mp hNB).1, (mem_eyeSphere_iff_norm.mp hNB).2]
    have hcos := InnerProductGeometry.cos_angle
      (pureQuatToVec (listingNormal (hopfMap a))) (pureQuatToVec (listingNormal (hopfMap b)))
    have hψ_eq : InnerProductGeometry.angle (pureQuatToVec (listingNormal (hopfMap a)))
        (pureQuatToVec (listingNormal (hopfMap b))) = Real.pi := hpi
    rw [hψ_eq, Real.cos_pi, hNA_norm, hNB_norm, mul_one, div_one,
      inner_pureQuatToVec (mem_eyeSphere_iff.mp hNA).1 (mem_eyeSphere_iff.mp hNB).1] at hcos
    have hsum : (listingNormal (hopfMap a) + listingNormal (hopfMap b)).normSq = 0 := by
      have hexp : (listingNormal (hopfMap a) + listingNormal (hopfMap b)).normSq =
          (listingNormal (hopfMap a)).normSq + (listingNormal (hopfMap b)).normSq +
            2 * ⟪listingNormal (hopfMap a), listingNormal (hopfMap b)⟫ := by
        simp [Quaternion.normSq_def', Quaternion.inner_def]; ring
      rw [hexp, (mem_eyeSphere_iff.mp hNA).2, (mem_eyeSphere_iff.mp hNB).2, ← hcos]
      ring
    have heq_neg : listingNormal (hopfMap a) = -listingNormal (hopfMap b) :=
      eq_neg_of_add_eq_zero_left (Quaternion.normSq_eq_zero.mp hsum)
    have h1 := inner_listingNormal_quatI_pos hA
    have h2 := inner_listingNormal_quatI_pos hB
    rw [heq_neg, inner_neg_left] at h1
    linarith
  have hsinψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo ⟨hψ_pos, hψ_lt_pi⟩
  -- Express `saccadeQuatCurve a b t = (sin((1-t)ψ)/sin ψ) • a + (sin(tψ)/sin ψ) • b`
  have hcomb : saccadeQuatCurve a b t =
      (Real.sin ((1 - t) * ψ) / Real.sin ψ) • a + (Real.sin (t * ψ) / Real.sin ψ) • b := by
    have hb_eq : b = Real.cos ψ • a + Real.sin ψ • (Ω * a) := by
      have h := exp_saccadeHalfAngle_mul_eq ha hb hab
      rw [exp_smul_of_mem_eyeSphere hΩ ψ, add_mul, Quaternion.coe_mul_eq_smul,
        smul_mul_assoc] at h
      exact h.symm
    have hcur : saccadeQuatCurve a b t = Real.cos (t * ψ) • a + Real.sin (t * ψ) • (Ω * a) := by
      unfold saccadeQuatCurve
      rw [exp_smul_of_mem_eyeSphere hΩ (t * ψ), add_mul, Quaternion.coe_mul_eq_smul,
        smul_mul_assoc]
    rw [hcur, hb_eq]
    have hsin_sub : Real.sin ((1 - t) * ψ) =
        Real.sin ψ * Real.cos (t * ψ) - Real.cos ψ * Real.sin (t * ψ) := by
      have h := Real.sin_sub ψ (t * ψ)
      have h1 : ψ - t * ψ = (1 - t) * ψ := by ring
      rw [h1] at h
      exact h
    rw [hsin_sub, smul_add, smul_smul, smul_smul]
    have hsin_ne := hsinψ_pos.ne'
    ext <;> simp <;> field_simp [hsin_ne] <;> ring
  have hexp_u1 := exp_smul_mem_unitQuatSphere (mem_eyeSphere_iff.mp hΩ).1 (t * ψ)
  have hnsq := unitQuatSphere_mul hexp_u1 ha_u1
  refine mem_listingHemisphere_iff.mpr ⟨mem_unitQuatSphere_iff.mp hnsq, ?_, ?_⟩
  · rw [hcomb]
    simp [(mem_listingHemisphere_iff.mp ha).2.1, (mem_listingHemisphere_iff.mp hb).2.1]
  · rw [hcomb]
    simp only [Quaternion.re_add, Quaternion.re_smul, smul_eq_mul]
    have ha_re := (mem_listingHemisphere_iff.mp ha).2.2
    have hb_re := (mem_listingHemisphere_iff.mp hb).2.2
    have h1 : 0 ≤ Real.sin ((1 - t) * ψ) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (sub_nonneg.mpr ht.2) hψ_pos.le)
      (by nlinarith [ht.1, ht.2, hψ_lt_pi])
    have h2 : 0 ≤ Real.sin (t * ψ) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg ht.1 hψ_pos.le)
      (by nlinarith [ht.1, ht.2, hψ_lt_pi])
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hsinψ_pos, ha_re]
    · have h2_pos : 0 < Real.sin (t * ψ) := Real.sin_pos_of_mem_Ioo
        ⟨mul_pos ht_pos hψ_pos, by nlinarith [ht.2, hψ_lt_pi]⟩
      have h1_nonneg : 0 ≤ Real.sin ((1 - t) * ψ) / Real.sin ψ := div_nonneg h1 hsinψ_pos.le
      have h2_pos' : 0 < Real.sin (t * ψ) / Real.sin ψ := div_pos h2_pos hsinψ_pos
      nlinarith

/-- Every point on `saccadeGazeCurve A B t` for `t ∈ [0, 1]` stays inside the punctured
eye sphere `S̃²_E` (`samplepaper.tex:376`). -/
theorem saccadeGazeCurve_mem_puncturedEyeSphere {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    saccadeGazeCurve A B t ∈ puncturedEyeSphere := by
  have ha := listingSection_mapsTo_listingHemisphere hA
  have hb := listingSection_mapsTo_listingHemisphere hB
  have hab : listingSection A ≠ listingSection B := fun heq ↦
    hAB (by rw [← hopfMap_listingSection hA, ← hopfMap_listingSection hB, heq])
  rw [saccadeGazeCurve_def]
  exact hopfMap_mapsTo_puncturedEyeSphere (saccadeQuatCurve_mem_listingHemisphere ha hb hab ht)

/-- **Proposition 3(ii) (Law of half angle)** (`samplepaper.tex:387-390`):
For `A, B ∈ S̃²_E` (`A ≠ B`), the gaze curve `saccadeGazeCurve A B t` is obtained by
rotating `A` around `[Ω] = ℝ(N_A × N_B) = L_A ∩ L_B` by angle `t * φ = 2 t ∠(N_A, N_B)`,
and reaches `B` at `t = 1`. -/
theorem proposition_3_ii_law_of_half_angle {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) (t : ℝ) :
    saccadeGazeCurve A B t =
      quatAd (NormedSpace.exp ((t * saccadeAngle A B / 2) • saccadeAxis A B)) A ∧
    saccadeGazeCurve A B 0 = A ∧
    saccadeGazeCurve A B 1 = B := by
  have ha := listingSection_mapsTo_listingHemisphere hA
  have hb := listingSection_mapsTo_listingHemisphere hB
  have hab : listingSection A ≠ listingSection B := fun heq ↦
    hAB (by rw [← hopfMap_listingSection hA, ← hopfMap_listingSection hB, heq])
  have h2 : t * saccadeAngle A B / 2 = t * saccadeHalfAngle A B := by
    unfold saccadeAngle; ring
  have h1 : saccadeQuatCurve (listingSection A) (listingSection B) 1 = listingSection B := by
    unfold saccadeQuatCurve
    rw [hopfMap_listingSection hA, hopfMap_listingSection hB, one_mul]
    have hstep := exp_saccadeHalfAngle_mul_eq ha hb hab
    rw [hopfMap_listingSection hA, hopfMap_listingSection hB] at hstep
    exact hstep
  refine ⟨?_, ?_, ?_⟩
  · unfold saccadeGazeCurve saccadeQuatCurve
    rw [hopfMap_listingSection hA, hopfMap_listingSection hB, hopfMap_equivariant,
      hopfMap_listingSection hA, h2]
  · unfold saccadeGazeCurve saccadeQuatCurve
    simp [hopfMap_listingSection hA]
  · unfold saccadeGazeCurve
    rw [h1, hopfMap_listingSection hB]

/-- Compatibility of `saccadeRotCurve A B t` with the quaternion rotation in `SO(3)`. -/
theorem saccadeRotCurve_eq_quatAdSO3 {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) (t : ℝ) :
    saccadeRotCurve A B t =
      quatAdSO3 (exp_smul_mem_unitQuatSphere
        (mem_eyeSphere_iff.mp (saccadeAxis_mem_eyeSphere hA hB hAB)).1
        (t * saccadeAngle A B / 2)) :=
  (quatAdSO3_exp_half (saccadeAxis_mem_eyeSphere hA hB hAB) (t * saccadeAngle A B)).symm

/-- **Equivalence of Descriptions (i) and (ii) on `S⁺_L`** (`samplepaper.tex:374-376`):
On the unique oriented Listing geodesic `γ_{p,m}` passing through distinct points
`a = γ_{p,m}(t_a)` and `b = γ_{p,m}(t_b)` in `S⁺_L` (`0 < t_a < t_b < π`), the parameter
length `t_b - t_a` equals `ψ = ∠(N_{χ(a)}, N_{χ(b)})`, the geodesic rotation axis `v`
coincides with `Ω = (N_{χ(a)} × N_{χ(b)}) / ‖N_{χ(a)} × N_{χ(b)}‖`, and
`γ_{p,m}(t_a + t (t_b - t_a)) = saccadeQuatCurve a b t` for all `t ∈ ℝ`. -/
theorem saccadeQuatCurve_eq_listingGeodesic {a b p : ℍ} {ψ t_a t_b : ℝ}
    (ha : a ∈ listingHemisphere) (hb : b ∈ listingHemisphere) (hab : a ≠ b)
    (hp : p ∈ listingCircle)
    (hta0 : 0 < t_a) (htab : t_a < t_b) (htbpi : t_b < Real.pi)
    (hga : listingGeodesic p (listingTopPoint p ψ) t_a = a)
    (hgb : listingGeodesic p (listingTopPoint p ψ) t_b = b) :
    t_b - t_a = saccadeHalfAngle (hopfMap a) (hopfMap b) ∧
      listingGeodesicAxis p ψ = saccadeAxis (hopfMap a) (hopfMap b) ∧
      ∀ t : ℝ, listingGeodesic p (listingTopPoint p ψ) (t_a + t * (t_b - t_a)) =
        saccadeQuatCurve a b t := by
  set v := listingGeodesicAxis p ψ
  set ψ_sac := saccadeHalfAngle (hopfMap a) (hopfMap b)
  set Ω := saccadeAxis (hopfMap a) (hopfMap b)
  have hv_eye : v ∈ eyeSphere := listingGeodesicAxis_mem_eyeSphere hp ψ
  have hv_re : v.re = 0 := (mem_eyeSphere_iff.mp hv_eye).1
  have hv_sum : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
    have hv_nsq := (mem_eyeSphere_iff.mp hv_eye).2
    simp only [Quaternion.normSq_def', hv_re, zero_pow (by decide : 2 ≠ 0), zero_add] at hv_nsq
    linarith [sq v.imI, sq v.imJ, sq v.imK]
  have hp_u1 : p ∈ unitQuatSphere :=
    listingSphere_subset_unitQuatSphere (listingCircle_subset_listingSphere hp)
  have ha_u1 : a ∈ unitQuatSphere := listingHemisphere_subset_unitQuatSphere ha
  have hA := hopfMap_mapsTo_puncturedEyeSphere ha
  have hB := hopfMap_mapsTo_puncturedEyeSphere hb
  have hAB : hopfMap a ≠ hopfMap b := fun heq ↦
    hab (by rw [← listingSection_hopfMap ha, ← listingSection_hopfMap hb, heq])
  have hΩ := saccadeAxis_mem_eyeSphere hA hB hAB
  have hΩ_re : Ω.re = 0 := (mem_eyeSphere_iff.mp hΩ).1
  have ha_exp : a = NormedSpace.exp (t_a • v) * p :=
    hga.symm.trans (listingGeodesic_eq_exp_mul hp ψ t_a)
  have hb_exp : b = NormedSpace.exp (t_b • v) * p :=
    hgb.symm.trans (listingGeodesic_eq_exp_mul hp ψ t_b)
  have hexp_mul_star :
      NormedSpace.exp (t_b • v) * star (NormedSpace.exp (t_a • v)) =
        (Real.cos (t_b - t_a) : ℍ) + Real.sin (t_b - t_a) • v := by
    rw [exp_smul_of_mem_eyeSphere hv_eye t_b, exp_smul_of_mem_eyeSphere hv_eye t_a]
    have hstar : star ((Real.cos t_a : ℍ) + Real.sin t_a • v) =
        (Real.cos t_a : ℍ) - Real.sin t_a • v := by
      simp [star_add, eyeSphere_star hv_eye, sub_eq_add_neg]
    rw [hstar]
    have h1 : ((Real.cos t_b : ℍ) + Real.sin t_b • v) *
        ((Real.cos t_a : ℍ) - Real.sin t_a • v) =
        ((Real.cos t_b * Real.cos t_a + Real.sin t_b * Real.sin t_a : ℝ) : ℍ) +
          (Real.sin t_b * Real.cos t_a - Real.cos t_b * Real.sin t_a) • v := by
      ext <;> simp [hv_re]
      · linear_combination (Real.sin t_b * Real.sin t_a) * hv_sum
      · ring
      · ring
      · ring
    rw [h1, ← Real.cos_sub, ← Real.sin_sub]
  have hb_star_a_geo :
      b * star a = (Real.cos (t_b - t_a) : ℍ) + Real.sin (t_b - t_a) • v := by
    calc b * star a
        = (NormedSpace.exp (t_b • v) * p) * star (NormedSpace.exp (t_a • v) * p) := by
            rw [ha_exp, hb_exp]
      _ = NormedSpace.exp (t_b • v) * (p * star p) * star (NormedSpace.exp (t_a • v)) := by
            rw [star_mul]; simp only [mul_assoc]
      _ = NormedSpace.exp (t_b • v) * star (NormedSpace.exp (t_a • v)) := by
            rw [unitQuatSphere_mul_star hp_u1, mul_one]
      _ = (Real.cos (t_b - t_a) : ℍ) + Real.sin (t_b - t_a) • v := hexp_mul_star
  have hb_star_a_sac : b * star a = (Real.cos ψ_sac : ℍ) + Real.sin ψ_sac • Ω := by
    have hstep := exp_saccadeHalfAngle_mul_eq ha hb hab
    calc b * star a
        = (NormedSpace.exp (ψ_sac • Ω) * a) * star a := by rw [hstep]
      _ = NormedSpace.exp (ψ_sac • Ω) * (a * star a) := by simp only [mul_assoc]
      _ = NormedSpace.exp (ψ_sac • Ω) := by rw [unitQuatSphere_mul_star ha_u1, mul_one]
      _ = (Real.cos ψ_sac : ℍ) + Real.sin ψ_sac • Ω := exp_smul_of_mem_eyeSphere hΩ ψ_sac
  have hrel :
      (Real.cos (t_b - t_a) : ℍ) + Real.sin (t_b - t_a) • v =
        (Real.cos ψ_sac : ℍ) + Real.sin ψ_sac • Ω :=
    hb_star_a_geo.symm.trans hb_star_a_sac
  have hcos_eq : Real.cos (t_b - t_a) = Real.cos ψ_sac := by
    have hre := congrArg QuaternionAlgebra.re hrel
    simpa [hv_re, hΩ_re] using hre
  have ht_diff_Ioo : t_b - t_a ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr htab, by linarith⟩
  have ht_eq : t_b - t_a = ψ_sac :=
    Real.injOn_cos ⟨ht_diff_Ioo.1.le, ht_diff_Ioo.2.le⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hcos_eq
  have hsin_ne : Real.sin ψ_sac ≠ 0 := by
    rw [← ht_eq]
    exact (Real.sin_pos_of_mem_Ioo ht_diff_Ioo).ne'
  have hv_eq : v = Ω := by
    have h1 : (Real.cos ψ_sac : ℍ) + Real.sin ψ_sac • v =
        (Real.cos ψ_sac : ℍ) + Real.sin ψ_sac • Ω := by
      simpa [ht_eq] using hrel
    exact smul_right_injective ℍ hsin_ne (add_left_cancel h1)
  refine ⟨ht_eq, hv_eq, fun t ↦ ?_⟩
  rw [listingGeodesic_eq_exp_mul hp ψ (t_a + t * (t_b - t_a))]
  have hexp_add :
      NormedSpace.exp ((t_a + t * (t_b - t_a)) • v) =
        NormedSpace.exp ((t * (t_b - t_a)) • v) * NormedSpace.exp (t_a • v) := by
    rw [exp_smul_of_mem_eyeSphere hv_eye (t_a + t * (t_b - t_a)),
      exp_smul_of_mem_eyeSphere hv_eye (t * (t_b - t_a)),
      exp_smul_of_mem_eyeSphere hv_eye t_a]
    have hprod :
        ((Real.cos (t * (t_b - t_a)) : ℍ) + Real.sin (t * (t_b - t_a)) • v) *
          ((Real.cos t_a : ℍ) + Real.sin t_a • v) =
          ((Real.cos t_a * Real.cos (t * (t_b - t_a)) -
            Real.sin t_a * Real.sin (t * (t_b - t_a)) : ℝ) : ℍ) +
            (Real.sin t_a * Real.cos (t * (t_b - t_a)) +
              Real.cos t_a * Real.sin (t * (t_b - t_a))) • v := by
      ext <;> simp [hv_re]
      · linear_combination -(Real.sin (t * (t_b - t_a)) * Real.sin t_a) * hv_sum
      · ring
      · ring
      · ring
    rw [hprod, ← Real.cos_add, ← Real.sin_add]
  calc NormedSpace.exp ((t_a + t * (t_b - t_a)) • v) * p
      = (NormedSpace.exp ((t * (t_b - t_a)) • v) * NormedSpace.exp (t_a • v)) * p := by
          rw [hexp_add]
    _ = NormedSpace.exp ((t * (t_b - t_a)) • v) * (NormedSpace.exp (t_a • v) * p) := by
          simp only [mul_assoc]
    _ = NormedSpace.exp ((t * ψ_sac) • Ω) * a := by
          rw [← ha_exp, ht_eq, hv_eq]
    _ = saccadeQuatCurve a b t := by
          unfold saccadeQuatCurve; rfl

/-- **Equivalence of Descriptions (i) and (ii) on `S̃²_E`** (`samplepaper.tex:375-378`):
For distinct `A, B ∈ S̃²_E`, the saccadic gaze curve `saccadeGazeCurve A B t` lies on the
gaze circle `S¹(A, B) = S²_E ∩ Π(A, B, -i)` for all `t ∈ ℝ`. -/
theorem saccadeGazeCurve_mem_gazeCircle {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) (t : ℝ) :
    saccadeGazeCurve A B t ∈ gazeCircle A B := by
  have ha := listingSection_mapsTo_listingHemisphere hA
  have hb := listingSection_mapsTo_listingHemisphere hB
  have hab : listingSection A ≠ listingSection B := fun heq ↦
    hAB (by rw [← hopfMap_listingSection hA, ← hopfMap_listingSection hB, heq])
  obtain ⟨p, ψ, t_a, t_b, hp, hψ, hta0, htab, htbpi, hga, hgb, _⟩ :=
    existsUnique_listingGeodesic ha hb hab
  obtain ⟨_, _, hcurve⟩ :=
    saccadeQuatCurve_eq_listingGeodesic ha hb hab hp hta0 htab htbpi hga hgb
  have hrange := hopfMap_listingGeodesic_range_eq_gazeCircle hp hψ hta0 htab htbpi
  rw [hga, hgb, hopfMap_listingSection hA, hopfMap_listingSection hB] at hrange
  rw [← hrange]
  refine ⟨t_a + t * (t_b - t_a), ?_⟩
  dsimp only
  rw [hcurve t]
  rfl

/-- **Equivalence of Descriptions (ii) and (iii)** (`samplepaper.tex:376-380, 387-390`):
The one-parameter rotation curve `R^{t φ}_Ω` in `SO(3)` acts on `A` by
`R^{t φ}_Ω A = saccadeGazeCurve A B t`. -/
theorem saccadeRotCurve_mulVec_eq_saccadeGazeCurve {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) (t : ℝ) :
    (saccadeRotCurve A B t : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pureQuatToVec A =
      pureQuatToVec (saccadeGazeCurve A B t) := by
  have hA_re : A.re = 0 := (mem_eyeSphere_iff.mp (mem_puncturedEyeSphere_iff.mp hA).1).1
  have hu := exp_smul_mem_unitQuatSphere
    (mem_eyeSphere_iff.mp (saccadeAxis_mem_eyeSphere hA hB hAB)).1 (t * saccadeAngle A B / 2)
  rw [saccadeRotCurve_eq_quatAdSO3 hA hB hAB t]
  have hvec : (pureQuatToVec A : Fin 3 → ℝ) = Quaternion.imVec A :=
    funext fun i ↦ pureQuatToVec_apply A i
  rw [hvec, quatAdSO3_mulVec hu hA_re, ← (proposition_3_ii_law_of_half_angle hA hB hAB t).1]
  ext i
  exact (pureQuatToVec_apply _ i).symm

/-- **Proposition 3(ii) (Inscribed-angle identity)** (`samplepaper.tex:405`):
The half-angle `ψ = ∠(N_A, N_B)` equals the angle `∠(A - (-i), B - (-i))` subtended at
the south pole `-i`. -/
theorem saccadeHalfAngle_eq_angle_from_southPole (A B : ℍ) :
    saccadeHalfAngle A B =
      InnerProductGeometry.angle (pureQuatToVec (A - (-quatI))) (pureQuatToVec (B - (-quatI))) := by
  have hA_sub : A - (-quatI) = quatI + A := by rw [sub_neg_eq_add, add_comm]
  have hB_sub : B - (-quatI) = quatI + B := by rw [sub_neg_eq_add, add_comm]
  rw [hA_sub, hB_sub]
  unfold saccadeHalfAngle
  rw [listingNormal_def, listingNormal_def, map_smul, map_smul]
  by_cases hA0 : quatI + A = 0
  · simp [hA0, InnerProductGeometry.angle_zero_left]
  · by_cases hB0 : quatI + B = 0
    · simp [hB0, InnerProductGeometry.angle_zero_right]
    · have hA_pos : 0 < ‖quatI + A‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hA0)
      have hB_pos : 0 < ‖quatI + B‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hB0)
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hA_pos,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hB_pos]

/-- **Proposition 3(iii) (Listing plane from consecutive axes)** (`samplepaper.tex:391-393`):
If `Sac(A₀, A₁)` and `Sac(A₁, A₂)` have linearly independent rotation axes `Ω₁, Ω₂ ∈ S²_E`,
then `L_{A₁} = span(Ω₁, Ω₂)` inside `E³`. -/
theorem proposition_3_iii_listingPlane_eq_span {A₁ Ω₁ Ω₂ : ℍ}
    (hA₁ : A₁ ∈ puncturedEyeSphere) (hΩ₁ : Ω₁ ∈ eyeSphere) (hΩ₂ : Ω₂ ∈ eyeSphere)
    (hΩ₁_L : Ω₁ ∈ listingPlane A₁) (hΩ₂_L : Ω₂ ∈ listingPlane A₁)
    (hli : LinearIndependent ℝ ![Ω₁, Ω₂]) :
    listingPlane A₁ = Submodule.span ℝ ({Ω₁, Ω₂} : Set ℍ) := by
  apply le_antisymm
  · intro v hv
    rcases mem_listingPlane_iff.mp hv with ⟨hv_re, hv_NA⟩
    have hNA := listingNormal_mem_eyeSphere hA₁
    have hΩ₁_re := (mem_eyeSphere_iff.mp hΩ₁).1
    have hΩ₂_re := (mem_eyeSphere_iff.mp hΩ₂).1
    have hΩ₁_NA := (mem_listingPlane_iff.mp hΩ₁_L).2
    have hΩ₂_NA := (mem_listingPlane_iff.mp hΩ₂_L).2
    have hdep3 : ¬ LinearIndependent ℝ ![v, Ω₁, Ω₂] := by
      intro hli3
      let c₀ : ℝ := ⟪Ω₁, quatCross Ω₂ (listingNormal A₁)⟫
      let c₁ : ℝ := ⟪Ω₂, quatCross v (listingNormal A₁)⟫
      let c₂ : ℝ := ⟪v, quatCross Ω₁ (listingNormal A₁)⟫
      have hsum_zero : c₀ • v + c₁ • Ω₁ + c₂ • Ω₂ = 0 := by
        ext
        · simp [c₀, c₁, c₂, hv_re, hΩ₁_re, hΩ₂_re]
        · simp only [c₀, c₁, c₂, quatCross_re, quatCross_imI, quatCross_imJ, quatCross_imK,
            Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
            Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imI_add, Quaternion.imI_smul,
            Quaternion.imI_zero, hv_re, hΩ₁_re, hΩ₂_re,
            (mem_eyeSphere_iff.mp hNA).1, smul_eq_mul] at hv_NA hΩ₁_NA hΩ₂_NA ⊢
          linear_combination
            (Ω₁.imJ * Ω₂.imK - Ω₁.imK * Ω₂.imJ) * hv_NA +
            (Ω₂.imJ * v.imK - Ω₂.imK * v.imJ) * hΩ₁_NA +
            (v.imJ * Ω₁.imK - v.imK * Ω₁.imJ) * hΩ₂_NA
        · simp only [c₀, c₁, c₂, quatCross_re, quatCross_imI, quatCross_imJ, quatCross_imK,
            Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
            Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imJ_add, Quaternion.imJ_smul,
            Quaternion.imJ_zero, hv_re, hΩ₁_re, hΩ₂_re,
            (mem_eyeSphere_iff.mp hNA).1, smul_eq_mul] at hv_NA hΩ₁_NA hΩ₂_NA ⊢
          linear_combination
            (Ω₁.imK * Ω₂.imI - Ω₁.imI * Ω₂.imK) * hv_NA +
            (Ω₂.imK * v.imI - Ω₂.imI * v.imK) * hΩ₁_NA +
            (v.imK * Ω₁.imI - v.imI * Ω₁.imK) * hΩ₂_NA
        · simp only [c₀, c₁, c₂, quatCross_re, quatCross_imI, quatCross_imJ, quatCross_imK,
            Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
            Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imK_add, Quaternion.imK_smul,
            Quaternion.imK_zero, hv_re, hΩ₁_re, hΩ₂_re,
            (mem_eyeSphere_iff.mp hNA).1, smul_eq_mul] at hv_NA hΩ₁_NA hΩ₂_NA ⊢
          linear_combination
            (Ω₁.imI * Ω₂.imJ - Ω₁.imJ * Ω₂.imI) * hv_NA +
            (Ω₂.imI * v.imJ - Ω₂.imJ * v.imI) * hΩ₁_NA +
            (v.imI * Ω₁.imJ - v.imJ * Ω₁.imI) * hΩ₂_NA
      have hcoeff := Fintype.linearIndependent_iff.mp hli3 ![c₀, c₁, c₂] (by
        rw [Fin.sum_univ_three]; exact hsum_zero)
      have hc₀ : c₀ = 0 := hcoeff 0
      have hcross_ne : quatCross Ω₁ Ω₂ ≠ 0 :=
        mt (quatCross_eq_zero_iff_not_linearIndependent hΩ₁_re hΩ₂_re).mp (not_not.mpr hli)
      have hcol_NA : quatCross (quatCross Ω₁ Ω₂) (listingNormal A₁) = 0 := by
        ext
        · simp
        · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
            Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
            Quaternion.imK_star, Quaternion.imI_zero, hΩ₁_re, hΩ₂_re,
            (mem_eyeSphere_iff.mp hNA).1] at hΩ₁_NA hΩ₂_NA ⊢
          linear_combination Ω₂.imI * hΩ₁_NA - Ω₁.imI * hΩ₂_NA
        · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
            Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
            Quaternion.imK_star, Quaternion.imJ_zero, hΩ₁_re, hΩ₂_re,
            (mem_eyeSphere_iff.mp hNA).1] at hΩ₁_NA hΩ₂_NA ⊢
          linear_combination Ω₂.imJ * hΩ₁_NA - Ω₁.imJ * hΩ₂_NA
        · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
            Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
            Quaternion.imK_star, Quaternion.imK_zero, hΩ₁_re, hΩ₂_re,
            (mem_eyeSphere_iff.mp hNA).1] at hΩ₁_NA hΩ₂_NA ⊢
          linear_combination Ω₂.imK * hΩ₁_NA - Ω₁.imK * hΩ₂_NA
      have hdep2 := (quatCross_eq_zero_iff_not_linearIndependent (quatCross_re _ _)
        (mem_eyeSphere_iff.mp hNA).1).mp hcol_NA
      rw [Fintype.linearIndependent_iff] at hdep2
      push Not at hdep2
      obtain ⟨d, hd_sum, jdx, hjdx⟩ := hdep2
      rw [Fin.sum_univ_two] at hd_sum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd_sum
      have hd0 : d 0 ≠ 0 := by
        intro hd0
        rw [hd0, zero_smul, zero_add] at hd_sum
        have hNA_ne : listingNormal A₁ ≠ 0 := by
          intro h0; have := (mem_eyeSphere_iff.mp hNA).2; simp [h0] at this
        have hd1 : d 1 = 0 := (smul_eq_zero.mp hd_sum).resolve_right hNA_ne
        fin_cases jdx <;> contradiction
      have hc₀' : ⟪listingNormal A₁, quatCross Ω₁ Ω₂⟫ = 0 := by
        rw [inner_quatCross_comm]; exact hc₀
      have hinner_d := congrArg (fun x ↦ ⟪listingNormal A₁, x⟫) hd_sum
      simp only [inner_add_right, real_inner_smul_right, hc₀', mul_zero, zero_add,
        inner_zero_right] at hinner_d
      have hNA1 : ⟪listingNormal A₁, listingNormal A₁⟫ = 1 := by
        rw [Quaternion.inner_self, (mem_eyeSphere_iff.mp hNA).2]
      rw [hNA1, mul_one] at hinner_d
      rw [hinner_d, zero_smul, add_zero] at hd_sum
      exact hcross_ne ((smul_eq_zero.mp hd_sum).resolve_left hd0)
    rw [Fintype.linearIndependent_iff] at hdep3
    push Not at hdep3
    obtain ⟨g, hg_sum, idx, hidx⟩ := hdep3
    rw [Fin.sum_univ_three] at hg_sum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg_sum
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hg_sum
      have h12 := Fintype.linearIndependent_iff.mp hli ![g 1, g 2] (by
        rw [Fin.sum_univ_two]; exact hg_sum)
      fin_cases idx
      · exact hidx h0
      · exact hidx (h12 0)
      · exact hidx (h12 1)
    rw [Submodule.mem_span_pair]
    refine ⟨-(g 1 / g 0), -(g 2 / g 0), ?_⟩
    have hv_eq : g 0 • v = (-g 1) • Ω₁ + (-g 2) • Ω₂ := by
      rw [neg_smul, neg_smul, ← neg_add]
      exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hg_sum)
    calc -(g 1 / g 0) • Ω₁ + -(g 2 / g 0) • Ω₂
        = (g 0)⁻¹ • ((-g 1) • Ω₁ + (-g 2) • Ω₂) := by
            rw [smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
      _ = (g 0)⁻¹ • (g 0 • v) := by rw [hv_eq]
      _ = v := by rw [smul_smul, inv_mul_cancel₀ hg0, one_smul]
  · intro v hv
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ hΩ₁_L) (Submodule.smul_mem _ c₂ hΩ₂_L)

/-- **Proposition 3(iii) (Listing normal via dual basis vector `i*`)** (`samplepaper.tex:395-397`):
For linearly independent rotation axes `Ω₁, Ω₂ ∈ L_{A₁} ∩ S²_E`, `(i, Ω₁, Ω₂)` is a basis of `E³`,
and the first dual vector `i* = ⟪i, Ω₁ × Ω₂⟫⁻¹ • (Ω₁ × Ω₂)` satisfies `N_{A₁} = i* / ‖i*‖`. -/
theorem proposition_3_iii_listingNormal_eq_dual {A₁ Ω₁ Ω₂ : ℍ}
    (hA₁ : A₁ ∈ puncturedEyeSphere) (hΩ₁ : Ω₁ ∈ eyeSphere) (hΩ₂ : Ω₂ ∈ eyeSphere)
    (hΩ₁_L : Ω₁ ∈ listingPlane A₁) (hΩ₂_L : Ω₂ ∈ listingPlane A₁)
    (hli : LinearIndependent ℝ ![Ω₁, Ω₂]) :
    let iDual : ℍ := ⟪quatI, quatCross Ω₁ Ω₂⟫⁻¹ • quatCross Ω₁ Ω₂
    ⟪iDual, quatI⟫ = 1 ∧ ⟪iDual, Ω₁⟫ = 0 ∧ ⟪iDual, Ω₂⟫ = 0 ∧
      listingNormal A₁ = ‖iDual‖⁻¹ • iDual := by
  have hNA := listingNormal_mem_eyeSphere hA₁
  have hNAi := inner_listingNormal_quatI_pos hA₁
  have hΩ₁_re := (mem_eyeSphere_iff.mp hΩ₁).1
  have hΩ₂_re := (mem_eyeSphere_iff.mp hΩ₂).1
  have hΩ₁_NA := (mem_listingPlane_iff.mp hΩ₁_L).2
  have hΩ₂_NA := (mem_listingPlane_iff.mp hΩ₂_L).2
  have hcross_ne : quatCross Ω₁ Ω₂ ≠ 0 :=
    mt (quatCross_eq_zero_iff_not_linearIndependent hΩ₁_re hΩ₂_re).mp (not_not.mpr hli)
  have hcol : quatCross (quatCross Ω₁ Ω₂) (listingNormal A₁) = 0 := by
    ext
    · simp
    · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
        Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.imI_zero, hΩ₁_re, hΩ₂_re,
        (mem_eyeSphere_iff.mp hNA).1] at hΩ₁_NA hΩ₂_NA ⊢
      linear_combination Ω₂.imI * hΩ₁_NA - Ω₁.imI * hΩ₂_NA
    · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
        Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.imJ_zero, hΩ₁_re, hΩ₂_re,
        (mem_eyeSphere_iff.mp hNA).1] at hΩ₁_NA hΩ₂_NA ⊢
      linear_combination Ω₂.imJ * hΩ₁_NA - Ω₁.imJ * hΩ₂_NA
    · simp only [quatCross_imI, quatCross_imJ, quatCross_imK, Quaternion.inner_def,
        Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, Quaternion.imK_zero, hΩ₁_re, hΩ₂_re,
        (mem_eyeSphere_iff.mp hNA).1] at hΩ₁_NA hΩ₂_NA ⊢
      linear_combination Ω₂.imK * hΩ₁_NA - Ω₁.imK * hΩ₂_NA
  have hdep := (quatCross_eq_zero_iff_not_linearIndependent (quatCross_re _ _)
    (mem_eyeSphere_iff.mp hNA).1).mp hcol
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨d, hd_sum, jdx, hjdx⟩ := hdep
  rw [Fin.sum_univ_two] at hd_sum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd_sum
  have hNA_ne : listingNormal A₁ ≠ 0 := by
    intro h0; have := (mem_eyeSphere_iff.mp hNA).2; simp [h0] at this
  have hd0 : d 0 ≠ 0 := by
    intro hd0
    rw [hd0, zero_smul, zero_add] at hd_sum
    have hd1 : d 1 = 0 := (smul_eq_zero.mp hd_sum).resolve_right hNA_ne
    fin_cases jdx <;> contradiction
  let c : ℝ := -(d 1 / d 0)
  have hcross_eq : quatCross Ω₁ Ω₂ = c • listingNormal A₁ := by
    calc quatCross Ω₁ Ω₂ = (d 0)⁻¹ • (d 0 • quatCross Ω₁ Ω₂) := by
          rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
      _ = (d 0)⁻¹ • ((-d 1) • listingNormal A₁) := by
          rw [neg_smul, eq_neg_of_add_eq_zero_right hd_sum, neg_neg]
      _ = c • listingNormal A₁ := by rw [smul_smul]; congr 1; ring
  have hc_ne : c ≠ 0 := by
    intro hc0; apply hcross_ne; rw [hcross_eq, hc0, zero_smul]
  have hinner_i : ⟪quatI, quatCross Ω₁ Ω₂⟫ = c * ⟪listingNormal A₁, quatI⟫ := by
    rw [hcross_eq, real_inner_smul_right, real_inner_comm]
  have hinner_i_ne : ⟪quatI, quatCross Ω₁ Ω₂⟫ ≠ 0 := by
    rw [hinner_i]; exact mul_ne_zero hc_ne hNAi.ne'
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left]
    have hcomm : ⟪quatCross Ω₁ Ω₂, quatI⟫ = ⟪quatI, quatCross Ω₁ Ω₂⟫ := real_inner_comm _ _
    rw [hcomm, inv_mul_cancel₀ hinner_i_ne]
  · rw [real_inner_smul_left, inner_quatCross_left, mul_zero]
  · rw [real_inner_smul_left, inner_quatCross_right, mul_zero]
  · have hid_eq : ⟪quatI, quatCross Ω₁ Ω₂⟫⁻¹ • quatCross Ω₁ Ω₂ =
        ⟪listingNormal A₁, quatI⟫⁻¹ • listingNormal A₁ := by
      rw [hinner_i, hcross_eq, smul_smul, mul_inv]; congr 1; field_simp [hc_ne]
    rw [hid_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNAi.le),
      (mem_eyeSphere_iff_norm.mp hNA).2, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ hNAi.ne', one_smul]

/-- **Proposition 3(iii) (Basis `(i, Ω₁, Ω₂)` of `E³`)** (`samplepaper.tex:397, 408`):
For linearly independent rotation axes `Ω₁, Ω₂ ∈ L_{A₁} ∩ S²_E`, `(i, Ω₁, Ω₂)` is linearly
independent in `E³`. -/
theorem linearIndependent_quatI_of_mem_listingPlane {A₁ Ω₁ Ω₂ : ℍ}
    (hA₁ : A₁ ∈ puncturedEyeSphere) (hΩ₁ : Ω₁ ∈ eyeSphere) (hΩ₂ : Ω₂ ∈ eyeSphere)
    (hΩ₁_L : Ω₁ ∈ listingPlane A₁) (hΩ₂_L : Ω₂ ∈ listingPlane A₁)
    (hli : LinearIndependent ℝ ![Ω₁, Ω₂]) :
    LinearIndependent ℝ ![quatI, Ω₁, Ω₂] := by
  obtain ⟨hi_i, hi_Ω₁, hi_Ω₂, _⟩ :=
    proposition_3_iii_listingNormal_eq_dual hA₁ hΩ₁ hΩ₂ hΩ₁_L hΩ₂_L hli
  set iDual : ℍ := ⟪quatI, quatCross Ω₁ Ω₂⟫⁻¹ • quatCross Ω₁ Ω₂
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  have hg0 : g 0 = 0 := by
    have hinner := congrArg (fun x ↦ ⟪iDual, x⟫) hg
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      hi_i, hi_Ω₁, hi_Ω₂, mul_one, mul_zero, add_zero] at hinner
    exact hinner
  have h12_sum : g 1 • Ω₁ + g 2 • Ω₂ = 0 := by
    simpa [hg0, add_assoc] using hg
  have h12 := Fintype.linearIndependent_iff.mp hli ![g 1, g 2] (by
    rw [Fin.sum_univ_two]; exact h12_sum)
  intro idx
  fin_cases idx
  · exact hg0
  · exact h12 0
  · exact h12 1

/-- Non-degenerate witness for Proposition 3(iii) (`A₁ = i`, `Ω₁ = j`, `Ω₂ = k`). -/
theorem proposition_3_iii_nondegenerate_witness :
    ∃ (A₁ Ω₁ Ω₂ : ℍ),
      A₁ ∈ puncturedEyeSphere ∧
      Ω₁ ∈ eyeSphere ∧
      Ω₂ ∈ eyeSphere ∧
      Ω₁ ∈ listingPlane A₁ ∧
      Ω₂ ∈ listingPlane A₁ ∧
      LinearIndependent ℝ ![Ω₁, Ω₂] := by
  refine ⟨quatI, quatJ, quatK, quatI_mem_puncturedEyeSphere, quatJ_mem_eyeSphere,
    quatK_mem_eyeSphere, ?_, ?_, ?_⟩
  · exact mem_listingPlane_iff.mpr
      ⟨quatJ_re, by rw [listingNormal_quatI]; simp [Quaternion.inner_def]⟩
  · exact mem_listingPlane_iff.mpr
      ⟨quatK_re, by rw [listingNormal_quatI]; simp [Quaternion.inner_def]⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hg0 : g 0 = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hg
      simpa using h
    have hg1 : g 1 = 0 := by
      have h := congrArg QuaternionAlgebra.imK hg
      simpa using h
    intro idx
    fin_cases idx
    · exact hg0
    · exact hg1

end Papers.arxiv_2306_15074
