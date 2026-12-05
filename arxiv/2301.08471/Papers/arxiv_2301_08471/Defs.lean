module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimosthenis Drivaliaris, Nikos Yannakakis,
   "A geometric characterization of range-kernel complementarity", arXiv:2301.08471,
   https://arxiv.org/abs/2301.08471v1, DOI: https://doi.org/10.1016/j.laa.2023.03.014.. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.LumerGiles
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Shared Definitions for `arXiv:2301.08471v1`

Operator-theoretic definitions and basic API for `arXiv:2301.08471v1`
(`main.tex`).
-/

public section

namespace Papers.arxiv_2301_08471

open Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The **pencil class** $\mathcal{E}_A$ of `A : X →L[ℂ] X`. -/
def pencilClass (A : X →L[ℂ] X) : Set (X →L[ℂ] X) :=
  {T : X →L[ℂ] X | A.ker.map (T : X →ₗ[ℂ] X) = A.ker ∧
    ∃ t : ℝ, 0 < t ∧ IsUnit (A + (t : ℂ) • T)}
/-- Defining formula for `pencilClass`. -/
theorem pencilClass_def (A : X →L[ℂ] X) : pencilClass A = {T : X →L[ℂ] X |
    A.ker.map (T : X →ₗ[ℂ] X) = A.ker ∧ ∃ t : ℝ, 0 < t ∧ IsUnit (A + (t : ℂ) • T)} := by rfl
/-- Membership characterization for `pencilClass`. -/
@[simp, grind =] theorem mem_pencilClass_iff {A T : X →L[ℂ] X} : T ∈ pencilClass A ↔
    A.ker.map (T : X →ₗ[ℂ] X) = A.ker ∧ ∃ t : ℝ, 0 < t ∧ IsUnit (A + (t : ℂ) • T) := by
  exact Iff.rfl
/-- Set-image formulation of membership in `pencilClass`. -/
theorem mem_pencilClass_iff_image {A T : X →L[ℂ] X} : T ∈ pencilClass A ↔
    T '' (A.ker : Set X) = (A.ker : Set X) ∧ ∃ t : ℝ, 0 < t ∧ IsUnit (A + (t : ℂ) • T) := by
  rw [mem_pencilClass_iff, and_congr_left_iff]; intro _
  rw [← SetLike.coe_set_eq]; constructor <;> intro h <;> ext y <;>
    simpa [Submodule.mem_map] using Set.ext_iff.mp h y
/-- Every `T ∈ pencilClass A` forms a regular linear pencil `A + z • T`. -/
theorem regular_linear_pencil_of_mem_pencilClass {A T : X →L[ℂ] X} (hT : T ∈ pencilClass A) :
    ∃ z : ℂ, IsUnit (A + z • T) := by
  obtain ⟨_, t, _, ht⟩ := mem_pencilClass_iff.mp hT; exact ⟨(t : ℂ), ht⟩

/-- Normalized semi-inner-product real-part ratios of `A` and `T` outside `ker A ∪ ker T`. -/
def cosineRatioSet (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) : Set ℝ :=
  {r : ℝ | ∃ x : X, x ∉ (A.ker : Set X) ∪ (T.ker : Set X) ∧
    r = RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖)}
/-- Defining formula for `cosineRatioSet`. -/
theorem cosineRatioSet_def (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) :
    cosineRatioSet A s T = {r : ℝ | ∃ x : X, x ∉ (A.ker : Set X) ∪ (T.ker : Set X) ∧
      r = RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖)} := by rfl
/-- Membership characterization for `cosineRatioSet`. -/
@[simp, grind =] theorem mem_cosineRatioSet_iff {A T : X →L[ℂ] X} {s : X → X → ℂ} {r : ℝ} :
    r ∈ cosineRatioSet A s T ↔ ∃ x : X,
      A x ≠ 0 ∧ T x ≠ 0 ∧ r = RCLike.re (s (A x) (T x)) / (‖A x‖ * ‖T x‖) := by
  simp [cosineRatioSet_def, SetLike.mem_coe, not_or, and_assoc]
/-- `cosineRatioSet A s T` is nonempty if and only if both `A` and `T` are nonzero. -/
@[simp] theorem cosineRatioSet_nonempty_iff (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) :
    (cosineRatioSet A s T).Nonempty ↔ A ≠ 0 ∧ T ≠ 0 := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨hA, hT⟩ ↦ ?_⟩
  · obtain ⟨x, hAx, hTx, _⟩ := mem_cosineRatioSet_iff.mp hr
    exact ⟨fun h0 ↦ hAx (by simp [h0]), fun h0 ↦ hTx (by simp [h0])⟩
  · obtain ⟨x, hAx⟩ : ∃ x : X, A x ≠ 0 := by by_contra h; push Not at h; exact hA (ext h)
    by_cases hTx : T x ≠ 0
    · exact ⟨_, mem_cosineRatioSet_iff.mpr ⟨x, hAx, hTx, rfl⟩⟩
    · obtain ⟨y, hTy⟩ : ∃ y : X, T y ≠ 0 := by by_contra h; push Not at h; exact hT (ext h)
      by_cases hAy : A y ≠ 0
      · exact ⟨_, mem_cosineRatioSet_iff.mpr ⟨y, hAy, hTy, rfl⟩⟩
      · exact ⟨_, mem_cosineRatioSet_iff.mpr ⟨x + y,
          by simp [map_add, not_not.mp hAy, hAx], by simp [map_add, not_not.mp hTx, hTy], rfl⟩⟩
/-- The cosine ratio set vanishes when the left operator is `0`. -/
@[simp] theorem cosineRatioSet_zero_left (s : X → X → ℂ) (T : X →L[ℂ] X) :
    cosineRatioSet (0 : X →L[ℂ] X) s T = ∅ := by ext r; simp
/-- The cosine ratio set vanishes when the right operator is `0`. -/
@[simp] theorem cosineRatioSet_zero_right (A : X →L[ℂ] X) (s : X → X → ℂ) :
    cosineRatioSet A s (0 : X →L[ℂ] X) = ∅ := by ext r; simp

/-- The **operator cosine** $\cos_T(A)$ of `A` relative to `T` and `s`, totalized at `1`. -/
noncomputable def operatorCosine (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) : ℝ :=
  sInf (insert (1 : ℝ) (cosineRatioSet A s T))
/-- Defining formula for `operatorCosine`. -/
theorem operatorCosine_def (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) :
    operatorCosine A s T = sInf (insert (1 : ℝ) (cosineRatioSet A s T)) := by rfl
/-- The operator cosine of `0` relative to `T` is `1`. -/
@[simp] theorem operatorCosine_zero_left (s : X → X → ℂ) (T : X →L[ℂ] X) :
    operatorCosine (0 : X →L[ℂ] X) s T = 1 := by simp [operatorCosine_def]
/-- The operator cosine of `A` relative to `0` is `1`. -/
@[simp] theorem operatorCosine_zero_right (A : X →L[ℂ] X) (s : X → X → ℂ) :
    operatorCosine A s (0 : X →L[ℂ] X) = 1 := by simp [operatorCosine_def]

/-- The **operator angle** $\phi_T(A) := \arccos(\cos_T(A)) \in [0, \pi]$. -/
noncomputable def operatorAngle (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) : ℝ :=
  Real.arccos (operatorCosine A s T)
/-- Defining formula for `operatorAngle`. -/
theorem operatorAngle_def (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) :
    operatorAngle A s T = Real.arccos (operatorCosine A s T) := by rfl
/-- Every operator angle lies in `[0, π]`. -/
theorem operatorAngle_mem_Icc (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) :
    operatorAngle A s T ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
/-- The operator angle of `0` relative to `T` is `0`. -/
@[simp] theorem operatorAngle_zero_left (s : X → X → ℂ) (T : X →L[ℂ] X) :
    operatorAngle (0 : X →L[ℂ] X) s T = 0 := by simp [operatorAngle_def]
/-- The operator angle of `A` relative to `0` is `0`. -/
@[simp] theorem operatorAngle_zero_right (A : X →L[ℂ] X) (s : X → X → ℂ) :
    operatorAngle A s (0 : X →L[ℂ] X) = 0 := by simp [operatorAngle_def]
/-- Strict angle separation `operatorAngle A s T < π` holds iff `-1 < operatorCosine A s T`. -/
theorem operatorAngle_lt_pi_iff_neg_one_lt (A : X →L[ℂ] X) (s : X → X → ℂ) (T : X →L[ℂ] X) :
    operatorAngle A s T < Real.pi ↔ -1 < operatorCosine A s T := Real.arccos_lt_pi

/-- The **Krein ray angle** $\phi_{e^{i\theta} I}(A)$ along `exp (i θ) • 1`. -/
noncomputable def kreinRayAngle (A : X →L[ℂ] X) (s : X → X → ℂ) (θ : ℝ) : ℝ :=
  operatorAngle A s (Complex.exp ((θ : ℂ) * Complex.I) • (1 : X →L[ℂ] X))
/-- Defining formula for `kreinRayAngle`. -/
theorem kreinRayAngle_def (A : X →L[ℂ] X) (s : X → X → ℂ) (θ : ℝ) :
    kreinRayAngle A s θ =
      operatorAngle A s (Complex.exp ((θ : ℂ) * Complex.I) • (1 : X →L[ℂ] X)) := by rfl
/-- Evaluating `kreinRayAngle A s` at `θ = 0` yields `operatorAngle A s 1`. -/
@[simp] theorem kreinRayAngle_zero (A : X →L[ℂ] X) (s : X → X → ℂ) :
    kreinRayAngle A s 0 = operatorAngle A s 1 := by simp [kreinRayAngle_def]

/-- **Krein amplitude** $\mathrm{Am}_0(A)$ over $\theta \in [0, 2\pi]$. -/
noncomputable def kreinAmplitude (A : X →L[ℂ] X) (s : X → X → ℂ) : ℝ :=
  sInf ((fun θ : ℝ ↦ kreinRayAngle A s θ) '' Set.Icc (0 : ℝ) (2 * Real.pi))
/-- Defining formula for `kreinAmplitude`. -/
theorem kreinAmplitude_def (A : X →L[ℂ] X) (s : X → X → ℂ) :
    kreinAmplitude A s =
      sInf ((fun θ : ℝ ↦ kreinRayAngle A s θ) '' Set.Icc (0 : ℝ) (2 * Real.pi)) := by rfl

/-- **Generalized amplitude** $\mathrm{Am}(A) := \inf_{T \in \mathcal{E}_A} \phi_T(A)$. -/
noncomputable def generalizedAmplitude (A : X →L[ℂ] X) (s : X → X → ℂ) : ℝ :=
  sInf (insert Real.pi ((fun T : X →L[ℂ] X ↦ operatorAngle A s T) '' pencilClass A))
/-- Defining formula for `generalizedAmplitude`. -/
theorem generalizedAmplitude_def (A : X →L[ℂ] X) (s : X → X → ℂ) :
    generalizedAmplitude A s =
      sInf (insert Real.pi ((fun T : X →L[ℂ] X ↦ operatorAngle A s T) '' pencilClass A)) := by rfl
private lemma bddBelow_insert_operatorAngle (A : X →L[ℂ] X) (s : X → X → ℂ) :
    BddBelow (insert Real.pi ((fun T : X →L[ℂ] X ↦ operatorAngle A s T) '' pencilClass A)) :=
  ⟨0, by rintro r (rfl | ⟨T, _, rfl⟩); exacts [Real.pi_pos.le, (operatorAngle_mem_Icc A s T).1]⟩
/-- Every generalized amplitude lies in `[0, π]`. -/
theorem generalizedAmplitude_mem_Icc (A : X →L[ℂ] X) (s : X → X → ℂ) :
    generalizedAmplitude A s ∈ Set.Icc (0 : ℝ) Real.pi := by
  rw [generalizedAmplitude_def]
  exact ⟨le_csInf (Set.insert_nonempty _ _)
      (by rintro r (rfl | ⟨T, _, rfl⟩); exacts [Real.pi_pos.le, (operatorAngle_mem_Icc A s T).1]),
    csInf_le (bddBelow_insert_operatorAngle A s) (Set.mem_insert Real.pi _)⟩
/-- Upper bound `generalizedAmplitude A s ≤ operatorAngle A s T` for `T ∈ pencilClass A`. -/
theorem generalizedAmplitude_le_operatorAngle {A T : X →L[ℂ] X} (s : X → X → ℂ)
    (hT : T ∈ pencilClass A) : generalizedAmplitude A s ≤ operatorAngle A s T := by
  rw [generalizedAmplitude_def]
  exact csInf_le (bddBelow_insert_operatorAngle A s) (Set.mem_insert_of_mem _ ⟨T, hT, rfl⟩)
/-- Strict generalized-amplitude separation `generalizedAmplitude A s < π`. -/
theorem generalizedAmplitude_lt_pi_iff (A : X →L[ℂ] X) (s : X → X → ℂ) :
    generalizedAmplitude A s < Real.pi ↔ ∃ T ∈ pencilClass A, operatorAngle A s T < Real.pi := by
  refine ⟨fun hlt ↦ ?_,
    fun ⟨T, hT, hlt⟩ ↦ (generalizedAmplitude_le_operatorAngle s hT).trans_lt hlt⟩
  by_contra hnone; push Not at hnone
  have hle : Real.pi ≤ generalizedAmplitude A s := by
    rw [generalizedAmplitude_def]
    exact le_csInf (Set.insert_nonempty _ _)
      (by rintro r (rfl | ⟨T, hT, rfl⟩); exacts [le_rfl, hnone T hT])
  linarith
/-- Characterization of `generalizedAmplitude A s = π`. -/
theorem generalizedAmplitude_eq_pi_iff (A : X →L[ℂ] X) (s : X → X → ℂ) :
    generalizedAmplitude A s = Real.pi ↔ ∀ T ∈ pencilClass A, operatorAngle A s T = Real.pi := by
  refine ⟨fun h T hT ↦ le_antisymm (operatorAngle_mem_Icc A s T).2 ?_, fun h ↦ ?_⟩
  · rw [← h]; exact generalizedAmplitude_le_operatorAngle s hT
  · rw [generalizedAmplitude_def]
    exact le_antisymm (csInf_le (bddBelow_insert_operatorAngle A s) (Set.mem_insert Real.pi _))
      (le_csInf (Set.insert_nonempty _ _)
        (by rintro r (rfl | ⟨T, hT, rfl⟩); exacts [le_rfl, (h T hT).ge]))

/-- The $L^2$-product block operator `A ⊕ B` on `WithLp 2 (X × X)`. -/
def prodMapL2 (A B : X →L[ℂ] X) :
    WithLp 2 (X × X) →L[ℂ] WithLp 2 (X × X) := A.withLpProdMap 2 B
/-- Defining formula for `prodMapL2`. -/
theorem prodMapL2_def (A B : X →L[ℂ] X) : prodMapL2 A B = A.withLpProdMap 2 B := by rfl
/-- Coordinate application formula for `prodMapL2`. -/
@[simp, grind =] theorem prodMapL2_apply (A B : X →L[ℂ] X) (p : WithLp 2 (X × X)) :
    prodMapL2 A B p = WithLp.toLp 2 (A p.fst, B p.snd) := by rw [prodMapL2_def, withLpProdMap_apply]

/-- A contraction `T : X →L[ℂ] X` is **primitive** if `σ(T) ⊆ {1} ∪ B(0, 1)`. -/
def IsPrimitiveContraction (T : X →L[ℂ] X) : Prop :=
  ‖T‖ ≤ 1 ∧ spectrum ℂ T ⊆ insert (1 : ℂ) (Metric.ball (0 : ℂ) 1)
/-- Defining characterization of `IsPrimitiveContraction`. -/
theorem isPrimitiveContraction_def {T : X →L[ℂ] X} : IsPrimitiveContraction T ↔
    ‖T‖ ≤ 1 ∧ spectrum ℂ T ⊆ insert (1 : ℂ) (Metric.ball (0 : ℂ) 1) := by exact Iff.rfl
/-- Equivalence characterization of `IsPrimitiveContraction`. -/
@[simp, grind =] theorem isPrimitiveContraction_iff {T : X →L[ℂ] X} : IsPrimitiveContraction T ↔
    ‖T‖ ≤ 1 ∧ spectrum ℂ T ⊆ insert (1 : ℂ) (Metric.ball (0 : ℂ) 1) := by exact Iff.rfl
/-- A primitive contraction has operator norm at most `1`. -/
theorem IsPrimitiveContraction.norm_le_one {T : X →L[ℂ] X} (hT : IsPrimitiveContraction T) :
    ‖T‖ ≤ 1 := hT.1
/-- The spectrum of a primitive contraction lies in `{1} ∪ B(0, 1)`. -/
theorem IsPrimitiveContraction.spectrum_subset {T : X →L[ℂ] X} (hT : IsPrimitiveContraction T) :
    spectrum ℂ T ⊆ insert (1 : ℂ) (Metric.ball (0 : ℂ) 1) := hT.2

end Papers.arxiv_2301_08471

namespace ContinuousLinearMap

open scoped ENNReal InnerProductSpace

/-- Isometric equivalence on `lp (fun _ ↦ ℂ) 2` induced by an index bijection. -/
noncomputable def lpEquivOfEquiv {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun x := ⟨fun b ↦ x (e.symm b),
    (memℓp_gen_iff (by norm_num)).mpr
      ((Equiv.summable_iff e.symm).mpr (x.prop.summable (by norm_num)))⟩
  invFun y := ⟨fun a ↦ y (e a),
    (memℓp_gen_iff (by norm_num)).mpr
      ((Equiv.summable_iff e).mpr (y.prop.summable (by norm_num)))⟩
  left_inv x := by ext a; simp
  right_inv y := by ext b; simp
  map_add' x₁ x₂ := by ext b; rfl
  map_smul' c x := by ext b; simp
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    let y : lp (fun _ : β ↦ ℂ) 2 := ⟨fun b ↦ x (e.symm b),
      (memℓp_gen_iff hp).mpr ((Equiv.summable_iff e.symm).mpr (x.prop.summable hp))⟩
    have hpow : ‖y‖ ^ (2 : ENNReal).toReal = ‖x‖ ^ (2 : ENNReal).toReal := by
      rw [lp.norm_rpow_eq_tsum hp y, lp.norm_rpow_eq_tsum hp x]
      exact e.symm.tsum_eq (fun a ↦ ‖x a‖ ^ (2 : ENNReal).toReal)
    exact le_antisymm
      ((Real.rpow_le_rpow_iff (norm_nonneg y) (norm_nonneg x) hp).mp hpow.le)
      ((Real.rpow_le_rpow_iff (norm_nonneg x) (norm_nonneg y) hp).mp hpow.ge)

/-- Bilateral shift as a linear isometry equivalence on `lp (fun _ : ℤ ↦ ℂ) 2`. -/
noncomputable def bilateralShiftEquiv :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpEquivOfEquiv
    ⟨(· + 1), (· - 1), fun k ↦ add_sub_cancel_right k 1, fun j ↦ sub_add_cancel j 1⟩

/-- Bilateral shift as a continuous linear map on `lp (fun _ : ℤ ↦ ℂ) 2`. -/
noncomputable def bilateralShift :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  bilateralShiftEquiv.toLinearIsometry.toContinuousLinearMap

/-- Defining formula for `bilateralShift`. -/
theorem bilateralShift_def :
    bilateralShift = bilateralShiftEquiv.toLinearIsometry.toContinuousLinearMap := by rfl

/-- Coordinate evaluation of `bilateralShift`. -/
@[simp] theorem bilateralShift_apply (x : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) :
    bilateralShift x j = x (j - 1) := by rfl

/-- `bilateralShift` is unitary on `lp (fun _ : ℤ ↦ ℂ) 2`. -/
theorem bilateralShift_mem_unitary :
    bilateralShift ∈ unitary (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
  let S : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    bilateralShiftEquiv.symm.toLinearIsometry.toContinuousLinearMap
  have hadj : star bilateralShift = S := by
    change ContinuousLinearMap.adjoint bilateralShift = S
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, bilateralShiftEquiv y⟫_ℂ = ⟪bilateralShiftEquiv.symm x, y⟫_ℂ
    conv_lhs => rw [← bilateralShiftEquiv.apply_symm_apply x]
    exact bilateralShiftEquiv.inner_map_map (bilateralShiftEquiv.symm x) y
  rw [Unitary.mem_iff, hadj]
  refine ⟨?_, ?_⟩ <;> ext x : 1
  · exact bilateralShiftEquiv.symm_apply_apply x
  · exact bilateralShiftEquiv.apply_symm_apply x

end ContinuousLinearMap
