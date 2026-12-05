module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.CentralConfiguration
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Perpendicular Bisector Theorems for Central Configurations, Dumbbells, and Rigid Bodies

Formalizes the geometric perpendicular bisector results of `arXiv:2307.01935v1`:
- Planar $90^\circ$ rotation `perpRot`, rod line `rodLine`, `AffineSubspace.perpBisector`, open
  hourglass cones `openConePos` and `openConeNeg`, complement partition `rodLine ∪ perpBisector`,
  and strict quadrant signs of `torqueKernel α` for every $\alpha > 0$.
- **Conley's Perpendicular Bisector Theorem** (`conley_perpBisector`) on
  `Dynamics.IsCentralConfiguration`.
- **Dumbbell & planar rigid bodies in relative equilibrium**: `Dumbbell`, `PlanarRigidBody`
  (`ofDensity`, `ofDiscrete`), `centrifugal_rotational_accel_eq_zero`,
  `rotational_accel_torqueKernel_sum_eq_zero`, `torqueKernel_measure_cone_balance`,
  `dumbbell_rigidBodies_perpBisector_measure`, `dumbbell_rigidBodies_perpBisector`,
  `dumbbell_pointMass_perpBisector`, `twoDumbbells_perpBisector`, and a $3$-$4$-$5$
  non-collinear isosceles witness `exists_isosceles_dumbbell_pointMass_re`.

## Main declarations

`perpRot`, `rodLine`, `openConePos`, `openConeNeg`, `torqueKernel`, `conley_perpBisector`,
`Dumbbell`, `PlanarRigidBody`, `PlanarRigidBody.ofDensity`, `PlanarRigidBody.ofDiscrete`,
`centrifugal_rotational_accel_eq_zero`, `rotational_accel_torqueKernel_sum_eq_zero`,
`torqueKernel_measure_cone_balance`, `dumbbell_rigidBodies_perpBisector_measure`,
`dumbbell_rigidBodies_perpBisector`, `pointMassRigidBody`, `dumbbell_pointMass_perpBisector`,
`Dumbbell.toPlanarRigidBody`, `twoDumbbells_perpBisector`,
`exists_isosceles_dumbbell_pointMass_re`.

## Source correspondence

From `Dumbbell_RE_Thesis.tex` (`arXiv:2307.01935v1`):
- `\label{PerpBisThm}` (lines 1985–1988, 2028–2030): `openConePos`, `openConeNeg`,
  `conley_perpBisector`.
- `\label{Perpendicular_Bisector_Theorem_for_Dumbbell_and_Rigid_Bodies}` (lines 1990–2007),
  `\label{Discrete Body Centrifugal Force}` (lines 2010–2013),
  `\label{eq:RigidBody_dumbbell_acceleration}` (lines 2014–2030): `Dumbbell`, `PlanarRigidBody`,
  `centrifugal_rotational_accel_eq_zero`, `rotational_accel_torqueKernel_sum_eq_zero`,
  `dumbbell_rigidBodies_perpBisector_measure`, `dumbbell_rigidBodies_perpBisector`.
- `\label{RE1DB}` (lines 404–407) & `\label{RE2DB}` (lines 878–881):
  `dumbbell_pointMass_perpBisector`, `twoDumbbells_perpBisector`.
-/

public section

namespace Papers.arxiv_2307_01935

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

/-! ### 1. Planar Open Cones Determined by a Segment and its Perpendicular Bisector -/

/-- Counterclockwise $90^\circ$ rotation $(v_0, v_1) \mapsto (-v_1, v_0)$ on $\mathbb{R}^2$. -/
noncomputable def perpRot : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    { toFun := fun v ↦ !₂[-v 1, v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

@[simp] lemma perpRot_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : perpRot v 0 = -v 1 := by rfl
@[simp] lemma perpRot_apply_one (v : EuclideanSpace ℝ (Fin 2)) : perpRot v 1 = v 0 := by rfl

/-- Explicit $2 \times 2$ determinant formula for `⟪u, perpRot v⟫_ℝ`. -/
theorem inner_perpRot_right (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, perpRot v⟫_ℝ = u 1 * v 0 - u 0 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, perpRot_apply_zero, perpRot_apply_one,
    RCLike.inner_apply, conj_trivial]; ring

/-- Every planar vector is orthogonal to `perpRot v`. -/
@[simp] theorem inner_self_perpRot (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perpRot v⟫_ℝ = 0 := by
  rw [inner_perpRot_right]; ring

/-- Symmetry form of orthogonality between `perpRot v` and `v`. -/
@[simp] theorem inner_perpRot_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪perpRot v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_perpRot]

/-- Applying `perpRot` twice negates every planar vector. -/
@[simp] theorem perpRot_perpRot (v : EuclideanSpace ℝ (Fin 2)) : perpRot (perpRot v) = -v := by
  ext i; fin_cases i <;> simp

private lemma inner_perpRot_eq_zero_iff_exists_smul {u w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ⟪u, perpRot w⟫_ℝ = 0 ↔ ∃ t : ℝ, u = t • w := by
  refine ⟨fun h0 ↦ ?_, fun ⟨t, ht⟩ ↦ by rw [ht, real_inner_smul_left, inner_self_perpRot, mul_zero]⟩
  rw [inner_perpRot_right, sub_eq_zero] at h0
  have hsq : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    have hn : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
  refine ⟨(u 0 * w 0 + u 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2), ?_⟩
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
  · field_simp [hsq.ne']; linear_combination -w 1 * h0
  · field_simp [hsq.ne']; linear_combination w 0 * h0

/-- Affine line spanned by planar points `r₁` and `r₂`. -/
noncomputable def rodLine (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ {r₁, r₂}

/-- Signed normal offset from `r₁` equals signed normal offset from `r₂`. -/
theorem inner_sub_left_perpRot_eq_right (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - r₁, perpRot (r₂ - r₁)⟫_ℝ = ⟪p - r₂, perpRot (r₂ - r₁)⟫_ℝ := by
  rw [(sub_add_sub_cancel p r₂ r₁).symm, inner_add_left, inner_self_perpRot, add_zero]

/-- Signed normal offset from `r₁` equals signed normal offset from `midpoint ℝ r₁ r₂`. -/
theorem inner_sub_left_perpRot_eq_midpoint (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - r₁, perpRot (r₂ - r₁)⟫_ℝ = ⟪p - midpoint ℝ r₁ r₂, perpRot (r₂ - r₁)⟫_ℝ := by
  have hmid : p - midpoint ℝ r₁ r₂ = (p - r₁) - (2 : ℝ)⁻¹ • (r₂ - r₁) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  rw [hmid, inner_sub_left (p - r₁), real_inner_smul_left, inner_self_perpRot, mul_zero, sub_zero]

/-- For `r₁ ≠ r₂`, `p ∈ rodLine r₁ r₂` iff `p - midpoint ℝ r₁ r₂` is orthogonal to
`perpRot (r₂ - r₁)`. -/
theorem mem_rodLine_iff_inner_perpRot_eq_zero {r₁ r₂ : EuclideanSpace ℝ (Fin 2)} (hr : r₁ ≠ r₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ rodLine r₁ r₂ ↔ ⟪p - midpoint ℝ r₁ r₂, perpRot (r₂ - r₁)⟫_ℝ = 0 := by
  rw [← inner_sub_left_perpRot_eq_midpoint,
    inner_perpRot_eq_zero_iff_exists_smul (sub_ne_zero.mpr hr.symm), rodLine,
    ← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ r₁ r₂) p,
    direction_affineSpan, mem_vectorSpan_pair_rev]
  simp only [vsub_eq_sub, eq_comm]

/-- Squared-distance difference identity relative to `midpoint ℝ r₁ r₂` and `r₂ - r₁`. -/
theorem norm_sub_sq_sub_norm_sub_sq (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    ‖p - r₁‖ ^ 2 - ‖p - r₂‖ ^ 2 = 2 * ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ := by
  have hsum : p - midpoint ℝ r₁ r₂ = (2 : ℝ)⁻¹ • ((p - r₁) + (p - r₂)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have hdiff : r₂ - r₁ = (p - r₁) - (p - r₂) := by abel
  have hpol : ∀ a b : EuclideanSpace ℝ (Fin 2), ‖a‖ ^ 2 - ‖b‖ ^ 2 = ⟪a + b, a - b⟫_ℝ := fun a b ↦ by
    rw [← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq b, inner_add_left,
      inner_sub_right, inner_sub_right, real_inner_comm b a]; ring
  rw [hpol (p - r₁) (p - r₂), hsum, hdiff, real_inner_smul_left]; ring

/-- `p` is strictly closer to `r₂` than to `r₁` iff `0 < ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ`. -/
theorem norm_sub_right_lt_left_iff (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    ‖p - r₂‖ < ‖p - r₁‖ ↔ 0 < ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_pos, norm_sub_sq_sub_norm_sub_sq]
  constructor <;> intro h <;> linarith

/-- `p` is strictly closer to `r₁` than to `r₂` iff `⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ < 0`. -/
theorem norm_sub_left_lt_right_iff (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    ‖p - r₁‖ < ‖p - r₂‖ ↔ ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ < 0 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_neg, norm_sub_sq_sub_norm_sub_sq]
  constructor <;> intro h <;> linarith

/-- First-and-third-quadrant open hourglass cone determined by `rodLine r₁ r₂` and
`AffineSubspace.perpBisector r₁ r₂`. -/
def openConePos (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ * ⟪p - midpoint ℝ r₁ r₂, perpRot (r₂ - r₁)⟫_ℝ}

/-- Second-and-fourth-quadrant open hourglass cone determined by `rodLine r₁ r₂` and
`AffineSubspace.perpBisector r₁ r₂`. -/
def openConeNeg (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ * ⟪p - midpoint ℝ r₁ r₂, perpRot (r₂ - r₁)⟫_ℝ < 0}

@[simp] lemma mem_openConePos_iff (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openConePos r₁ r₂ ↔
      0 < ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ * ⟪p - midpoint ℝ r₁ r₂, perpRot (r₂ - r₁)⟫_ℝ := by rfl

@[simp] lemma mem_openConeNeg_iff (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openConeNeg r₁ r₂ ↔
      ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ * ⟪p - midpoint ℝ r₁ r₂, perpRot (r₂ - r₁)⟫_ℝ < 0 := by rfl

private lemma continuous_coneCoordProd (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ * ⟪p - midpoint ℝ r₁ r₂, perpRot (r₂ - r₁)⟫_ℝ :=
  ((continuous_id.sub continuous_const).inner continuous_const).mul
    ((continuous_id.sub continuous_const).inner continuous_const)

/-- `openConePos r₁ r₂` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_openConePos (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) : IsOpen (openConePos r₁ r₂) :=
  isOpen_lt continuous_const (continuous_coneCoordProd r₁ r₂)

/-- `openConeNeg r₁ r₂` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_openConeNeg (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) : IsOpen (openConeNeg r₁ r₂) :=
  isOpen_lt (continuous_coneCoordProd r₁ r₂) continuous_const

/-- `openConePos r₁ r₂` and `openConeNeg r₁ r₂` are disjoint. -/
theorem disjoint_openConePos_openConeNeg (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (openConePos r₁ r₂) (openConeNeg r₁ r₂) :=
  Set.disjoint_left.mpr fun p hpos hneg ↦
    lt_asymm ((mem_openConePos_iff r₁ r₂ p).mp hpos) ((mem_openConeNeg_iff r₁ r₂ p).mp hneg)

/-- Swapping `r₁` and `r₂` preserves `openConePos`. -/
theorem openConePos_comm (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    openConePos r₂ r₁ = openConePos r₁ r₂ := by
  ext p; simp only [mem_openConePos_iff, midpoint_comm r₂ r₁, ← neg_sub r₂ r₁, map_neg,
    inner_neg_right, neg_mul_neg]

/-- Swapping `r₁` and `r₂` preserves `openConeNeg`. -/
theorem openConeNeg_comm (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    openConeNeg r₂ r₁ = openConeNeg r₁ r₂ := by
  ext p; simp only [mem_openConeNeg_iff, midpoint_comm r₂ r₁, ← neg_sub r₂ r₁, map_neg,
    inner_neg_right, neg_mul_neg]

/-- Complement partition: for `r₁ ≠ r₂`, `p ∉ openConePos r₁ r₂ ∪ openConeNeg r₁ r₂` iff `p` lies
on `rodLine r₁ r₂` or `AffineSubspace.perpBisector r₁ r₂`. -/
theorem notMem_openCone_union_iff {r₁ r₂ : EuclideanSpace ℝ (Fin 2)} (hr : r₁ ≠ r₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∉ openConePos r₁ r₂ ∪ openConeNeg r₁ r₂ ↔
      p ∈ (rodLine r₁ r₂ : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (AffineSubspace.perpBisector r₁ r₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Set.mem_union, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, mem_openConePos_iff,
    mem_openConeNeg_iff, mem_rodLine_iff_inner_perpRot_eq_zero hr,
    AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
  simp only [vsub_eq_sub]
  set a := ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ
  set b := ⟪p - midpoint ℝ r₁ r₂, perpRot (r₂ - r₁)⟫_ℝ
  have h0 : ¬ (0 < a * b ∨ a * b < 0) ↔ a * b = 0 :=
    ⟨fun h ↦ (lt_trichotomy 0 (a * b)).elim (fun hp ↦ absurd (.inl hp) h)
      (·.elim Eq.symm fun hn ↦ absurd (.inr hn) h), by rintro h (hp | hn) <;> linarith⟩
  rw [h0, mul_eq_zero, or_comm]

/-- Scalar rotational torque kernel $\langle p - r_1, \mathrm{perpRot}(r_2 - r_1) \rangle
(\|p - r_2\|^{-\alpha} - \|p - r_1\|^{-\alpha})$ for power-law exponent `α`. -/
noncomputable def torqueKernel (α : ℝ) (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪p - r₁, perpRot (r₂ - r₁)⟫_ℝ * (‖p - r₂‖ ^ (-α) - ‖p - r₁‖ ^ (-α))

lemma torqueKernel_def (α : ℝ) (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    torqueKernel α r₁ r₂ p =
      ⟪p - r₁, perpRot (r₂ - r₁)⟫_ℝ * (‖p - r₂‖ ^ (-α) - ‖p - r₁‖ ^ (-α)) := by rfl

@[simp] lemma torqueKernel_self_left (α : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    torqueKernel α r₁ r₂ r₁ = 0 := by rw [torqueKernel_def, sub_self, inner_zero_left, zero_mul]

@[simp] lemma torqueKernel_self_right (α : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    torqueKernel α r₁ r₂ r₂ = 0 := by rw [torqueKernel_def, inner_self_perpRot, zero_mul]

/-- Swapping `r₁` and `r₂` leaves `torqueKernel α r₁ r₂ p` invariant. -/
theorem torqueKernel_comm (α : ℝ) (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    torqueKernel α r₂ r₁ p = torqueKernel α r₁ r₂ p := by
  rw [torqueKernel_def, torqueKernel_def, ← neg_sub r₂ r₁, map_neg, inner_neg_right,
    ← inner_sub_left_perpRot_eq_right]; ring

private lemma ne_endpoints_of_inner_perpRot_ne_zero {r₁ r₂ p : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪p - r₁, perpRot (r₂ - r₁)⟫_ℝ ≠ 0) : p ≠ r₁ ∧ p ≠ r₂ :=
  ⟨fun hp ↦ h (by rw [hp, sub_self, inner_zero_left]),
    fun hp ↦ h (by rw [hp, inner_self_perpRot])⟩

private lemma rpow_neg_norm_sub_iff {α : ℝ} (hα : 0 < α) {r₁ r₂ p : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪p - r₁, perpRot (r₂ - r₁)⟫_ℝ ≠ 0) :
    (0 < ‖p - r₂‖ ^ (-α) - ‖p - r₁‖ ^ (-α) ↔ 0 < ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ) ∧
      (‖p - r₂‖ ^ (-α) - ‖p - r₁‖ ^ (-α) < 0 ↔ ⟪p - midpoint ℝ r₁ r₂, r₂ - r₁⟫_ℝ < 0) := by
  obtain ⟨hne₁, hne₂⟩ := ne_endpoints_of_inner_perpRot_ne_zero h
  have hn₁ : 0 < ‖p - r₁‖ := norm_sub_pos_iff.mpr hne₁
  have hn₂ : 0 < ‖p - r₂‖ := norm_sub_pos_iff.mpr hne₂
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → (0 < x ^ (-α) - y ^ (-α) ↔ x < y) := fun hx hy ↦ by
    rw [sub_pos, Real.rpow_neg hx.le, Real.rpow_neg hy.le,
      inv_lt_inv₀ (Real.rpow_pos_of_pos hy α) (Real.rpow_pos_of_pos hx α),
      Real.rpow_lt_rpow_iff hx.le hy.le hα]
  refine ⟨(hpos hn₂ hn₁).trans (norm_sub_right_lt_left_iff r₁ r₂ p), ?_⟩
  rw [← neg_pos, neg_sub, hpos hn₁ hn₂, norm_sub_left_lt_right_iff]

/-- Strict positivity of `torqueKernel α r₁ r₂ p` on `openConePos r₁ r₂` for all `α > 0`. -/
theorem torqueKernel_pos_of_mem_openConePos {α : ℝ} (hα : 0 < α)
    {r₁ r₂ p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ openConePos r₁ r₂) :
    0 < torqueKernel α r₁ r₂ p := by
  rw [mem_openConePos_iff, ← inner_sub_left_perpRot_eq_midpoint] at hp
  obtain ⟨hgt, hlt⟩ := rpow_neg_norm_sub_iff hα (right_ne_zero_of_mul hp.ne')
  rw [torqueKernel_def, mul_comm]
  exact mul_pos_iff.mpr ((mul_pos_iff.mp hp).imp (fun ⟨ha, hb⟩ ↦ ⟨hgt.mpr ha, hb⟩)
    fun ⟨ha, hb⟩ ↦ ⟨hlt.mpr ha, hb⟩)

/-- Strict negativity of `torqueKernel α r₁ r₂ p` on `openConeNeg r₁ r₂` for all `α > 0`. -/
theorem torqueKernel_neg_of_mem_openConeNeg {α : ℝ} (hα : 0 < α)
    {r₁ r₂ p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ openConeNeg r₁ r₂) :
    torqueKernel α r₁ r₂ p < 0 := by
  rw [mem_openConeNeg_iff, ← inner_sub_left_perpRot_eq_midpoint] at hp
  obtain ⟨hgt, hlt⟩ := rpow_neg_norm_sub_iff hα (right_ne_zero_of_mul hp.ne)
  rw [torqueKernel_def, mul_comm]
  exact mul_neg_iff.mpr ((mul_neg_iff.mp hp).imp (fun ⟨ha, hb⟩ ↦ ⟨hgt.mpr ha, hb⟩)
    fun ⟨ha, hb⟩ ↦ ⟨hlt.mpr ha, hb⟩)

/-- `torqueKernel α r₁ r₂ p` vanishes on `rodLine r₁ r₂ ∪ AffineSubspace.perpBisector r₁ r₂`. -/
theorem torqueKernel_eq_zero_of_mem_axes (α : ℝ) {r₁ r₂ p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (rodLine r₁ r₂ : Set (EuclideanSpace ℝ (Fin 2))) ∪
      (AffineSubspace.perpBisector r₁ r₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    torqueKernel α r₁ r₂ p = 0 := by
  by_cases hr : r₁ = r₂
  · rw [hr, torqueKernel_def, sub_self, map_zero, inner_zero_right, zero_mul]
  · rcases hp with hrod | hbis
    · rw [SetLike.mem_coe, mem_rodLine_iff_inner_perpRot_eq_zero hr,
        ← inner_sub_left_perpRot_eq_midpoint] at hrod; rw [torqueKernel_def, hrod, zero_mul]
    · rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq, dist_eq_norm,
        dist_eq_norm] at hbis; rw [torqueKernel_def, hbis, sub_self, mul_zero]

private lemma rpow_neg_three_eq_inv_pow {x : ℝ} (hx : 0 ≤ x) : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
  rw [Real.rpow_neg hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma torqueKernel_three_eq_inner (r₁ r₂ p : EuclideanSpace ℝ (Fin 2)) :
    torqueKernel 3 r₁ r₂ p =
      ⟪(‖p - r₂‖ ^ 3)⁻¹ • (p - r₂) - (‖p - r₁‖ ^ 3)⁻¹ • (p - r₁), perpRot (r₂ - r₁)⟫_ℝ := by
  rw [inner_sub_left ((‖p - r₂‖ ^ 3)⁻¹ • (p - r₂)), real_inner_smul_left, real_inner_smul_left,
    ← inner_sub_left_perpRot_eq_right, torqueKernel_def,
    rpow_neg_three_eq_inv_pow (norm_nonneg _), rpow_neg_three_eq_inv_pow (norm_nonneg _)]; ring

/-! ### 2. Conley's Perpendicular Bisector Theorem -/

/-- Projecting `Dynamics.newtonianGrad m q j - Dynamics.newtonianGrad m q i` onto
`perpRot (q j - q i)` eliminates the direct `i`-`j` attraction and yields the mass-weighted sum of
`torqueKernel 3 (q i) (q j) (q k)`. -/
theorem inner_newtonianGrad_sub_perpRot_eq_sum {N : ℕ} (m : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin 2)) {i j : Fin N} (hij : i ≠ j) :
    ⟪Dynamics.newtonianGrad m q j - Dynamics.newtonianGrad m q i, perpRot (q j - q i)⟫_ℝ =
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), m k * torqueKernel 3 (q i) (q j) (q k) := by
  have hj_exp : ⟪Dynamics.newtonianGrad m q j, perpRot (q j - q i)⟫_ℝ =
      ∑ k : Fin N, m k * (‖q k - q j‖ ^ 3)⁻¹ * ⟪q k - q i, perpRot (q j - q i)⟫_ℝ := by
    rw [Dynamics.newtonianGrad_apply, sum_inner]
    have hz : m j * (‖q j - q j‖ ^ 3)⁻¹ * ⟪q j - q i, perpRot (q j - q i)⟫_ℝ = 0 := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hz, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [real_inner_smul_left, norm_sub_rev (q j) (q k), div_eq_mul_inv,
        ← inner_sub_left_perpRot_eq_right]
  have hi_exp : ⟪Dynamics.newtonianGrad m q i, perpRot (q j - q i)⟫_ℝ =
      ∑ k : Fin N, m k * (‖q k - q i‖ ^ 3)⁻¹ * ⟪q k - q i, perpRot (q j - q i)⟫_ℝ := by
    rw [Dynamics.newtonianGrad_apply, sum_inner]
    have hz : m i * (‖q i - q i‖ ^ 3)⁻¹ * ⟪q i - q i, perpRot (q j - q i)⟫_ℝ = 0 := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hz, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [real_inner_smul_left, norm_sub_rev (q i) (q k), div_eq_mul_inv]
  rw [inner_sub_left, hj_exp, hi_exp, ← Finset.sum_sub_distrib]
  have hfull : (∑ k : Fin N, (m k * (‖q k - q j‖ ^ 3)⁻¹ * ⟪q k - q i, perpRot (q j - q i)⟫_ℝ -
        m k * (‖q k - q i‖ ^ 3)⁻¹ * ⟪q k - q i, perpRot (q j - q i)⟫_ℝ)) =
      ∑ k : Fin N, m k * torqueKernel 3 (q i) (q j) (q k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [torqueKernel_def, rpow_neg_three_eq_inv_pow (norm_nonneg _),
        rpow_neg_three_eq_inv_pow (norm_nonneg _)]; ring
  rw [hfull, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

private lemma conley_opposite_cone {N : ℕ} {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {q : Fin N → EuclideanSpace ℝ (Fin 2)} (hq : Dynamics.IsCentralConfiguration m q)
    {i j : Fin N} (hij : i ≠ j) {k₀ : Fin N} (hk₀ : q k₀ ∈ openConePos (q i) (q j)) :
    ∃ k, q k ∈ openConeNeg (q i) (q j) := by
  have hne : q i ≠ q j := hq.isCollisionFree.ne hij
  have hdiff : Dynamics.newtonianGrad m q j - Dynamics.newtonianGrad m q i =
      -(Dynamics.newtonianPotential m q • (q j - q i)) := by
    rw [hq.newtonianGrad_eq]; simp only [Pi.neg_apply, Pi.smul_apply]; module
  let s := Finset.univ.filter fun k : Fin N ↦ k ≠ i ∧ k ≠ j
  have hsum : ∑ k ∈ s, m k * torqueKernel 3 (q i) (q j) (q k) = 0 := by
    rw [← inner_newtonianGrad_sub_perpRot_eq_sum m q hij, hdiff, inner_neg_left,
      real_inner_smul_left, inner_self_perpRot, mul_zero, neg_zero]
  have hthree : (0 : ℝ) < 3 := by norm_num
  have hk₀_s : k₀ ∈ s := by
    rw [mem_openConePos_iff, ← inner_sub_left_perpRot_eq_midpoint] at hk₀
    obtain ⟨hi, hj⟩ := ne_endpoints_of_inner_perpRot_ne_zero (right_ne_zero_of_mul hk₀.ne')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hi (congr_arg q h),
      fun h ↦ hj (congr_arg q h)⟩
  by_contra! hno_neg
  have hnonneg : ∀ k ∈ s, 0 ≤ m k * torqueKernel 3 (q i) (q j) (q k) := fun k _ ↦ by
    by_cases hk_pos : q k ∈ openConePos (q i) (q j)
    · exact mul_nonneg (hm k).le (torqueKernel_pos_of_mem_openConePos hthree hk_pos).le
    · have hax := (notMem_openCone_union_iff hne (q k)).mp (not_or.mpr ⟨hk_pos, hno_neg k⟩)
      rw [torqueKernel_eq_zero_of_mem_axes 3 hax, mul_zero]
  exact (Finset.sum_pos' hnonneg ⟨k₀, hk₀_s,
    mul_pos (hm k₀) (torqueKernel_pos_of_mem_openConePos hthree hk₀)⟩).ne' hsum

/-- **Conley's Perpendicular Bisector Theorem**: in any planar central configuration
`Dynamics.IsCentralConfiguration m q` of positive masses `m`, for any `i ≠ j`, one open cone of
`(q i, q j)` contains a point of `q` if and only if the other open cone also contains a point of
`q`. -/
theorem conley_perpBisector {N : ℕ} {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {q : Fin N → EuclideanSpace ℝ (Fin 2)} (hq : Dynamics.IsCentralConfiguration m q)
    {i j : Fin N} (hij : i ≠ j) :
    (∃ k, q k ∈ openConePos (q i) (q j)) ↔ (∃ k, q k ∈ openConeNeg (q i) (q j)) := by
  constructor
  · rintro ⟨k₀, hk₀⟩; exact conley_opposite_cone hm hq hij hk₀
  · rintro ⟨k₀, hk₀⟩
    let refl : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toLinearMap :=
          { toFun := fun v ↦ !₂[v 0, -v 1]
            map_add' := fun u v ↦ by ext a; fin_cases a <;> simp [add_comm]
            map_smul' := fun c v ↦ by ext a; fin_cases a <;> simp }
        norm_map' := fun v ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring }
    have hq_refl : Dynamics.IsCentralConfiguration m (refl ∘ q) :=
      (Dynamics.isCentralConfiguration_comp_linearIsometry_iff refl).mpr hq
    have hswap : ∀ p u v : EuclideanSpace ℝ (Fin 2),
        ⟪refl p - midpoint ℝ (refl u) (refl v), refl v - refl u⟫_ℝ *
          ⟪refl p - midpoint ℝ (refl u) (refl v), perpRot (refl v - refl u)⟫_ℝ =
        -(⟪p - midpoint ℝ u v, v - u⟫_ℝ * ⟪p - midpoint ℝ u v, perpRot (v - u)⟫_ℝ) := fun p u v ↦ by
      simp only [refl, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
        Fin.sum_univ_two, PiLp.sub_apply, midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul, perpRot_apply_zero, perpRot_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]; ring
    have hk₀' : (refl ∘ q) k₀ ∈ openConePos ((refl ∘ q) i) ((refl ∘ q) j) := by
      rw [mem_openConePos_iff]; exact (hswap (q k₀) (q i) (q j)).symm ▸ neg_pos.mpr hk₀
    obtain ⟨k, hk⟩ := conley_opposite_cone hm hq_refl hij hk₀'
    rw [mem_openConeNeg_iff, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      hswap, neg_lt_zero] at hk
    exact ⟨k, hk⟩

/-! ### 3. Perpendicular Bisector Theorem for a Dumbbell and Planar Rigid Bodies -/

/-- Planar massless-rod dumbbell with distinct endpoints `r₁ ≠ r₂`, total mass `M₁ > 0`, and
endpoint mass fractions `x₁, x₂ > 0` summing to `1`. -/
@[ext] structure Dumbbell where
  /-- Position $\vec{r}_1$ of the first endpoint mass in $\mathbb{R}^2$. -/
  r₁ : EuclideanSpace ℝ (Fin 2)
  /-- Position $\vec{r}_2$ of the second endpoint mass in $\mathbb{R}^2$. -/
  r₂ : EuclideanSpace ℝ (Fin 2)
  /-- Positive rod length ($\vec{r}_1 \ne \vec{r}_2$). -/
  hr : r₁ ≠ r₂
  /-- Total mass $M_1$ of the dumbbell. -/
  M₁ : ℝ
  /-- Mass fraction $x_1$ at $\vec{r}_1$. -/
  x₁ : ℝ
  /-- Mass fraction $x_2$ at $\vec{r}_2$. -/
  x₂ : ℝ
  /-- Strict positivity of $M_1$. -/
  hM₁ : 0 < M₁
  /-- Strict positivity of $x_1$. -/
  hx₁ : 0 < x₁
  /-- Strict positivity of $x_2$. -/
  hx₂ : 0 < x₂
  /-- Normalization $x_1 + x_2 = 1$. -/
  hx_sum : x₁ + x₂ = 1

/-- Mass $M_1 x_1$ of the first endpoint of `D : Dumbbell`. -/
def Dumbbell.mass₁ (D : Dumbbell) : ℝ := D.M₁ * D.x₁
/-- Mass $M_1 x_2$ of the second endpoint of `D : Dumbbell`. -/
def Dumbbell.mass₂ (D : Dumbbell) : ℝ := D.M₁ * D.x₂
@[simp] lemma Dumbbell.mass₁_def (D : Dumbbell) : D.mass₁ = D.M₁ * D.x₁ := by rfl
@[simp] lemma Dumbbell.mass₂_def (D : Dumbbell) : D.mass₂ = D.M₁ * D.x₂ := by rfl
lemma Dumbbell.mass₁_pos (D : Dumbbell) : 0 < D.mass₁ := mul_pos D.hM₁ D.hx₁
lemma Dumbbell.mass₂_pos (D : Dumbbell) : 0 < D.mass₂ := mul_pos D.hM₁ D.hx₂

/-- Mutual Newtonian gravitational force exerted on `D.r₁` by `D.r₂`. -/
noncomputable def Dumbbell.mutualForce (D : Dumbbell) : EuclideanSpace ℝ (Fin 2) :=
  (D.mass₁ * D.mass₂ / ‖D.r₂ - D.r₁‖ ^ 3) • (D.r₂ - D.r₁)

/-- Planar rigid body modeled by a measurable spatial region $\mathcal{B} \subseteq \mathbb{R}^2$
and a finite positive mass measure supported on $\mathcal{B}$. -/
@[ext] structure PlanarRigidBody where
  /-- Spatial subset $\mathcal{B} \subseteq \mathbb{R}^2$ occupied by the body. -/
  region : Set (EuclideanSpace ℝ (Fin 2))
  /-- Measurability of $\mathcal{B}$. -/
  hmeas : MeasurableSet region
  /-- Nonnegative finite mass measure on $\mathbb{R}^2$. -/
  massMeasure : Measure (EuclideanSpace ℝ (Fin 2))
  /-- Finiteness of total mass. -/
  isFinite : IsFiniteMeasure massMeasure
  /-- Zero mass outside $\mathcal{B}$. -/
  hsupp : ∀ ⦃A : Set (EuclideanSpace ℝ (Fin 2))⦄,
    MeasurableSet A → A ⊆ regionᶜ → massMeasure A = 0
  /-- Strictly positive total mass on $\mathcal{B}$. -/
  hmass_pos : 0 < massMeasure region

/-- Every `PlanarRigidBody` carries a finite mass measure. -/
instance instIsFiniteMeasureMassMeasure (B : PlanarRigidBody) : IsFiniteMeasure B.massMeasure :=
  B.isFinite

/-- The mass of any measurable set `s` agrees with the mass of `B.region ∩ s`. -/
theorem PlanarRigidBody.massMeasure_inter_region (B : PlanarRigidBody)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s) :
    B.massMeasure (B.region ∩ s) = B.massMeasure s := by
  have hdiff : B.massMeasure (s \ B.region) = 0 := B.hsupp (hs.diff B.hmeas) fun _ hx ↦ hx.2
  have hunion : B.region ∩ s ∪ s \ B.region = s := by
    ext x; exact ⟨fun h ↦ h.elim And.right And.left,
      fun hx ↦ (em (x ∈ B.region)).elim (fun hB ↦ .inl ⟨hB, hx⟩) (fun hB ↦ .inr ⟨hx, hB⟩)⟩
  have hdisj : Disjoint (B.region ∩ s) (s \ B.region) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  calc B.massMeasure (B.region ∩ s)
      = B.massMeasure (B.region ∩ s) + B.massMeasure (s \ B.region) := by rw [hdiff, add_zero]
    _ = B.massMeasure (B.region ∩ s ∪ s \ B.region) := (measure_union hdisj (hs.diff B.hmeas)).symm
    _ = B.massMeasure s := congr_arg B.massMeasure hunion

/-- Continuous-density planar rigid body on measurable region `B` with nonnegative Lebesgue
integrable density `δ` satisfying $\int_B \delta > 0$. -/
noncomputable def PlanarRigidBody.ofDensity (B : Set (EuclideanSpace ℝ (Fin 2)))
    (hmeas : MeasurableSet B) (δ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hδ_nonneg : ∀ p ∈ B, 0 ≤ δ p) (hδ_int : IntegrableOn δ B volume)
    (hmass_pos : 0 < ∫ p in B, δ p ∂volume) : PlanarRigidBody where
  region := B; hmeas := hmeas
  massMeasure := volume.withDensity fun p ↦ ENNReal.ofReal (B.indicator δ p)
  isFinite := isFiniteMeasure_withDensity_ofReal
    ((integrable_indicator_iff hmeas).mpr hδ_int).hasFiniteIntegral
  hsupp A hA hAB := by
    rw [withDensity_apply _ hA, setLIntegral_congr_fun hA fun p hp ↦ by
      rw [Set.indicator_of_notMem (hAB hp), ENNReal.ofReal_zero], lintegral_zero]
  hmass_pos := by
    rw [withDensity_apply _ hmeas, setLIntegral_congr_fun hmeas fun p hp ↦ by
      rw [Set.indicator_of_mem hp],
      ← ofReal_integral_eq_lintegral_ofReal hδ_int ((ae_restrict_mem hmeas).mono hδ_nonneg)]
    exact ENNReal.ofReal_pos.mpr hmass_pos

@[simp] lemma PlanarRigidBody.ofDensity_region (B : Set (EuclideanSpace ℝ (Fin 2)))
    (hmeas : MeasurableSet B) (δ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hδ_nonneg : ∀ p ∈ B, 0 ≤ δ p) (hδ_int : IntegrableOn δ B volume)
    (hmass_pos : 0 < ∫ p in B, δ p ∂volume) :
    (PlanarRigidBody.ofDensity B hmeas δ hδ_nonneg hδ_int hmass_pos).region = B := by rfl

/-- Set-integral evaluation on `PlanarRigidBody.ofDensity` yields $\int_{B} \delta(p) f(p)$. -/
theorem PlanarRigidBody.setIntegral_ofDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hmeas : MeasurableSet B)
    (δ : EuclideanSpace ℝ (Fin 2) → ℝ) (hδ_nonneg : ∀ p ∈ B, 0 ≤ δ p)
    (hδ_int : IntegrableOn δ B volume) (hmass_pos : 0 < ∫ p in B, δ p ∂volume)
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ p in B, f p ∂(PlanarRigidBody.ofDensity B hmeas δ hδ_nonneg hδ_int hmass_pos).massMeasure =
      ∫ p in B, δ p • f p ∂volume := by
  change ∫ p in B, f p ∂volume.withDensity (fun p ↦ ENNReal.ofReal (B.indicator δ p)) = _
  have hae : AEMeasurable (fun p ↦ ENNReal.ofReal (B.indicator δ p)) (volume.restrict B) :=
    (((integrable_indicator_iff hmeas).mpr hδ_int).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      ).mono_measure Measure.restrict_le_self
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hae
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f hmeas]
  exact setIntegral_congr_fun hmeas fun p hp ↦ by
    rw [Set.indicator_of_mem hp, ENNReal.toReal_ofReal (hδ_nonneg p hp)]

/-- Discretized planar rigid body consisting of `k > 0` point masses `p : Fin k → ℝ²` with positive
weights `m : Fin k → ℝ`. -/
noncomputable def PlanarRigidBody.ofDiscrete {k : ℕ} (hk : 0 < k)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) {m : Fin k → ℝ} (hm : ∀ j, 0 < m j) :
    PlanarRigidBody where
  region := Set.range p; hmeas := (Set.finite_range p).isClosed.measurableSet
  massMeasure := ∑ j : Fin k, ENNReal.ofReal (m j) • Measure.dirac (p j)
  isFinite := by
    rw [isFiniteMeasure_iff, ← Measure.sum_fintype, Measure.sum_apply _ .univ, tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ,
      Set.indicator_of_mem (mem_univ _), Pi.one_apply, mul_one]; exact ENNReal.ofReal_lt_top
  hsupp A hA hAp := by
    rw [← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA,
      Set.indicator_of_notMem (fun hpA ↦ hAp hpA ⟨j, rfl⟩), mul_zero]
  hmass_pos := by
    let j₀ : Fin k := ⟨0, hk⟩
    have hmeas_r : MeasurableSet (Set.range p) := (Set.finite_range p).isClosed.measurableSet
    rw [← Measure.sum_fintype, Measure.sum_apply _ hmeas_r, tsum_fintype]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j ↦
      (ENNReal.ofReal (m j) • Measure.dirac (p j)) (Set.range p))
      (fun _ _ ↦ bot_le) (Finset.mem_univ j₀))
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas_r,
      Set.indicator_of_mem (mem_range_self j₀), Pi.one_apply, mul_one]
    exact ENNReal.ofReal_pos.mpr (hm j₀)

@[simp] lemma PlanarRigidBody.ofDiscrete_region {k : ℕ} (hk : 0 < k)
    (p : Fin k → EuclideanSpace ℝ (Fin 2)) {m : Fin k → ℝ} (hm : ∀ j, 0 < m j) :
    (PlanarRigidBody.ofDiscrete hk p hm).region = Set.range p := by rfl

/-- Set-integral evaluation on `PlanarRigidBody.ofDiscrete` yields $\sum_j m_j f(p_j)$. -/
theorem PlanarRigidBody.setIntegral_ofDiscrete {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : ℕ} (hk : 0 < k) (p : Fin k → EuclideanSpace ℝ (Fin 2))
    {m : Fin k → ℝ} (hm : ∀ j, 0 < m j) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ q in Set.range p, f q ∂(PlanarRigidBody.ofDiscrete hk p hm).massMeasure =
      ∑ j : Fin k, m j • f (p j) := by
  change ∫ q in Set.range p, f q ∂(∑ j : Fin k, ENNReal.ofReal (m j) • Measure.dirac (p j)) = _
  rw [← Measure.sum_fintype,
    Measure.restrict_sum _ (Set.finite_range p).isClosed.measurableSet, Measure.sum_fintype,
    integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    classical
    rw [Measure.restrict_smul, integral_smul_measure, setIntegral_dirac,
      ENNReal.toReal_ofReal (hm j).le]; simp only [mem_range_self, ↓reduceIte]
  · intro j _
    classical
    rw [Measure.restrict_smul, restrict_dirac]; split_ifs
    · exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    · rw [smul_zero]; exact integrable_zero_measure

/-- Centrifugal acceleration $\dot\varphi^2 (\vec{r} - \vec{c})$ around rotation center `c`. -/
noncomputable def centrifugalAccel (c : EuclideanSpace ℝ (Fin 2)) (dφ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := dφ ^ 2 • (r - c)

@[simp] lemma centrifugalAccel_apply (c : EuclideanSpace ℝ (Fin 2)) (dφ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : centrifugalAccel c dφ r = dφ ^ 2 • (r - c) := by rfl

/-- **Centrifugal rotational acceleration cancellation**: the centrifugal acceleration difference
across `D : Dumbbell` is parallel to the rod and orthogonal to `perpRot (D.r₂ - D.r₁)`. -/
theorem centrifugal_rotational_accel_eq_zero (D : Dumbbell) (c : EuclideanSpace ℝ (Fin 2))
    (dφ : ℝ) :
    ⟪centrifugalAccel c dφ D.r₂ - centrifugalAccel c dφ D.r₁, perpRot (D.r₂ - D.r₁)⟫_ℝ = 0 := by
  rw [centrifugalAccel_apply, centrifugalAccel_apply, ← smul_sub, sub_sub_sub_cancel_right,
    real_inner_smul_left, inner_self_perpRot, mul_zero]

/-- Newtonian gravitational acceleration exerted at `r` by `B : PlanarRigidBody`. -/
noncomputable def bodyGravAccel (B : PlanarRigidBody) (r : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∫ p in B.region, (‖p - r‖ ^ 3)⁻¹ • (p - r) ∂B.massMeasure

/-- Total Newtonian gravitational acceleration at `r` from rigid bodies `B`. -/
noncomputable def rigidBodiesGravAccel {m : ℕ} (B : Fin m → PlanarRigidBody)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := ∑ k : Fin m, bodyGravAccel (B k) r

/-- Uniform positive distance separation between all bodies `B k` and `{D.r₁, D.r₂}`. -/
def IsSeparatedFromDumbbell {m : ℕ} (D : Dumbbell) (B : Fin m → PlanarRigidBody) : Prop :=
  ∃ δ > 0, ∀ k, ∀ p ∈ (B k).region, δ ≤ ‖p - D.r₁‖ ∧ δ ≤ ‖p - D.r₂‖

@[simp] lemma isSeparatedFromDumbbell_iff {m : ℕ} (D : Dumbbell) (B : Fin m → PlanarRigidBody) :
    IsSeparatedFromDumbbell D B ↔
      ∃ δ > 0, ∀ k, ∀ p ∈ (B k).region, δ ≤ ‖p - D.r₁‖ ∧ δ ≤ ‖p - D.r₂‖ := by rfl

/-- Compact rigid bodies avoiding `D.r₁` and `D.r₂` satisfy `IsSeparatedFromDumbbell`. -/
theorem isSeparatedFromDumbbell_of_isCompact {m : ℕ} (D : Dumbbell) (B : Fin m → PlanarRigidBody)
    (hK : ∀ k, IsCompact (B k).region)
    (hdisj : ∀ k, D.r₁ ∉ (B k).region ∧ D.r₂ ∉ (B k).region) :
    IsSeparatedFromDumbbell D B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨1, zero_lt_one, fun k ↦ Fin.elim0 k⟩
  · have hsingle : ∀ k : Fin m, ∃ δ > 0, ∀ p ∈ (B k).region,
        δ ≤ ‖p - D.r₁‖ ∧ δ ≤ ‖p - D.r₂‖ := fun k ↦ by
      have hne : (B k).region.Nonempty :=
        nonempty_iff_ne_empty.mpr fun hemp ↦ (B k).hmass_pos.ne' (by simp [hemp])
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ min ‖p - D.r₁‖ ‖p - D.r₂‖
      have hg : Continuous g :=
        ((continuous_id.sub continuous_const).norm).min ((continuous_id.sub continuous_const).norm)
      obtain ⟨p₀, hp₀, hmin⟩ := (hK k).exists_isMinOn hne hg.continuousOn
      exact ⟨g p₀, lt_min (norm_sub_pos_iff.mpr fun h ↦ (hdisj k).1 (h ▸ hp₀))
        (norm_sub_pos_iff.mpr fun h ↦ (hdisj k).2 (h ▸ hp₀)),
        fun p hp ↦ ⟨(hmin hp).trans (min_le_left _ _), (hmin hp).trans (min_le_right _ _)⟩⟩
    choose δ hδ_pos hδ_le using hsingle
    have hne_u : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne_u δ, (Finset.lt_inf'_iff hne_u).mpr fun k _ ↦ hδ_pos k,
      fun k p hp ↦ ⟨(Finset.inf'_le δ (Finset.mem_univ k)).trans (hδ_le k p hp).1,
        (Finset.inf'_le δ (Finset.mem_univ k)).trans (hδ_le k p hp).2⟩⟩

private lemma integrableOn_gravKernel_of_le (B : PlanarRigidBody) (r : EuclideanSpace ℝ (Fin 2))
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ p ∈ B.region, δ ≤ ‖p - r‖) :
    IntegrableOn (fun p ↦ (‖p - r‖ ^ 3)⁻¹ • (p - r)) B.region B.massMeasure := by
  have hcont : ContinuousOn (fun p ↦ (‖p - r‖ ^ 3)⁻¹ • (p - r)) B.region :=
    (ContinuousOn.inv₀ (((continuous_id.sub continuous_const).norm.pow 3).continuousOn) fun p hp ↦
      pow_ne_zero 3 (lt_of_lt_of_le hδ (hsep p hp)).ne').smul
      (continuous_id.sub continuous_const).continuousOn
  refine Integrable.of_bound (hcont.aestronglyMeasurable B.hmeas) (δ ^ 2)⁻¹ ?_
  filter_upwards [ae_restrict_mem B.hmeas] with p hp
  have hn_pos : 0 < ‖p - r‖ := lt_of_lt_of_le hδ (hsep p hp)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hn_pos.le 3)),
    show (‖p - r‖ ^ 3)⁻¹ * ‖p - r‖ = (‖p - r‖ ^ 2)⁻¹ by field_simp [hn_pos.ne']]
  exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le (hsep p hp) 2)

/-- Planar relative equilibrium of `D : Dumbbell` rotating at speed `dφ` around `c` under gravity
from `B : Fin m → PlanarRigidBody` and equal-and-opposite rod tension `±τ • (D.r₂ - D.r₁)`. -/
def IsDumbbellRigidBodiesRE {m : ℕ} (c : EuclideanSpace ℝ (Fin 2)) (dφ : ℝ) (D : Dumbbell)
    (B : Fin m → PlanarRigidBody) : Prop :=
  ∃ τ : ℝ,
    D.mass₁ • (centrifugalAccel c dφ D.r₁ + rigidBodiesGravAccel B D.r₁) +
        D.mutualForce + τ • (D.r₂ - D.r₁) = 0 ∧
      D.mass₂ • (centrifugalAccel c dφ D.r₂ + rigidBodiesGravAccel B D.r₂) -
        D.mutualForce - τ • (D.r₂ - D.r₁) = 0

@[simp] lemma isDumbbellRigidBodiesRE_iff {m : ℕ} (c : EuclideanSpace ℝ (Fin 2)) (dφ : ℝ)
    (D : Dumbbell) (B : Fin m → PlanarRigidBody) :
    IsDumbbellRigidBodiesRE c dφ D B ↔
      ∃ τ : ℝ,
        D.mass₁ • (centrifugalAccel c dφ D.r₁ + rigidBodiesGravAccel B D.r₁) +
            D.mutualForce + τ • (D.r₂ - D.r₁) = 0 ∧
          D.mass₂ • (centrifugalAccel c dφ D.r₂ + rigidBodiesGravAccel B D.r₂) -
            D.mutualForce - τ • (D.r₂ - D.r₁) = 0 := by rfl

/-- **Internal rod and centrifugal cancellation**: in any separated planar relative equilibrium of
`(D, B)`, the total gravitational torque integral vanishes. -/
theorem rotational_accel_torqueKernel_sum_eq_zero {m : ℕ} {c : EuclideanSpace ℝ (Fin 2)}
    {dφ : ℝ} {D : Dumbbell} {B : Fin m → PlanarRigidBody} (hsep : IsSeparatedFromDumbbell D B)
    (hRE : IsDumbbellRigidBodiesRE c dφ D B) :
    ∑ k : Fin m, ∫ p in (B k).region, torqueKernel 3 D.r₁ D.r₂ p ∂(B k).massMeasure = 0 := by
  obtain ⟨τ, heq₁, heq₂⟩ := hRE
  obtain ⟨δ, hδ, hδ_le⟩ := hsep
  have ha₁ : centrifugalAccel c dφ D.r₁ + rigidBodiesGravAccel B D.r₁ =
      -((D.mass₁⁻¹ * (D.mass₁ * D.mass₂ / ‖D.r₂ - D.r₁‖ ^ 3 + τ)) • (D.r₂ - D.r₁)) := by
    have hcomb : D.mass₁ • (centrifugalAccel c dφ D.r₁ + rigidBodiesGravAccel B D.r₁) =
        -((D.mass₁ * D.mass₂ / ‖D.r₂ - D.r₁‖ ^ 3 + τ) • (D.r₂ - D.r₁)) := by
      rw [Dumbbell.mutualForce, add_assoc, ← add_smul] at heq₁
      exact eq_neg_of_add_eq_zero_left heq₁
    have hs := congr_arg (D.mass₁⁻¹ • ·) hcomb
    rwa [inv_smul_smul₀ D.mass₁_pos.ne', smul_neg, smul_smul] at hs
  have ha₂ : centrifugalAccel c dφ D.r₂ + rigidBodiesGravAccel B D.r₂ =
      (D.mass₂⁻¹ * (D.mass₁ * D.mass₂ / ‖D.r₂ - D.r₁‖ ^ 3 + τ)) • (D.r₂ - D.r₁) := by
    have hcomb : D.mass₂ • (centrifugalAccel c dφ D.r₂ + rigidBodiesGravAccel B D.r₂) =
        (D.mass₁ * D.mass₂ / ‖D.r₂ - D.r₁‖ ^ 3 + τ) • (D.r₂ - D.r₁) := by
      rw [Dumbbell.mutualForce, sub_sub, ← add_smul] at heq₂; exact sub_eq_zero.mp heq₂
    have hs := congr_arg (D.mass₂⁻¹ • ·) hcomb
    rwa [inv_smul_smul₀ D.mass₂_pos.ne', smul_smul] at hs
  have hgrav_perp :
      ⟪rigidBodiesGravAccel B D.r₂ - rigidBodiesGravAccel B D.r₁, perpRot (D.r₂ - D.r₁)⟫_ℝ = 0 := by
    have hp := congr_arg (⟪·, perpRot (D.r₂ - D.r₁)⟫_ℝ) (congr_arg₂ (· - ·) ha₂ ha₁)
    simp only [sub_neg_eq_add, ← add_smul, real_inner_smul_left, inner_self_perpRot, mul_zero] at hp
    have hsp : centrifugalAccel c dφ D.r₂ + rigidBodiesGravAccel B D.r₂ -
        (centrifugalAccel c dφ D.r₁ + rigidBodiesGravAccel B D.r₁) =
        (centrifugalAccel c dφ D.r₂ - centrifugalAccel c dφ D.r₁) +
          (rigidBodiesGravAccel B D.r₂ - rigidBodiesGravAccel B D.r₁) := by abel
    rwa [hsp, inner_add_left, centrifugal_rotational_accel_eq_zero, zero_add] at hp
  rw [rigidBodiesGravAccel, rigidBodiesGravAccel, ← Finset.sum_sub_distrib, sum_inner] at hgrav_perp
  rw [← hgrav_perp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint₁ := integrableOn_gravKernel_of_le (B k) D.r₁ hδ fun p hp ↦ (hδ_le k p hp).1
  have hint₂ := integrableOn_gravKernel_of_le (B k) D.r₂ hδ fun p hp ↦ (hδ_le k p hp).2
  have hinner := (innerSL ℝ (perpRot (D.r₂ - D.r₁))).integral_comp_comm (hint₂.sub hint₁)
  simp only [innerSL_apply_apply, Pi.sub_apply] at hinner
  rw [bodyGravAccel, bodyGravAccel, ← integral_sub hint₂ hint₁, real_inner_comm, ← hinner]
  exact setIntegral_congr_fun (B k).hmeas fun p _ ↦ by
    rw [torqueKernel_three_eq_inner, real_inner_comm]

private lemma cone_mass_zero_of_sum_int_zero {m : ℕ} {B : Fin m → PlanarRigidBody}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))} (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hint : ∀ k, IntegrableOn f (B k).region (B k).massMeasure)
    (hsum : ∑ k : Fin m, ∫ p in (B k).region, f p ∂(B k).massMeasure = 0)
    (hpos : ∀ p ∈ C₁, 0 < f p) (hnonneg : ∀ p, p ∉ C₂ → 0 ≤ f p)
    (hC₂_zero : ∀ k, (B k).massMeasure C₂ = 0) : ∀ k, (B k).massMeasure C₁ = 0 := by
  have hae_nn : ∀ k, 0 ≤ᵐ[(B k).massMeasure.restrict (B k).region] f := fun k ↦ by
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun p hp ↦ by_contra fun hn ↦ hp (hnonneg p hn)) ?_
    rw [Measure.restrict_apply hC₂, Set.inter_comm, (B k).massMeasure_inter_region hC₂, hC₂_zero]
  intro k₀
  have hint_zero : ∫ p in (B k₀).region, f p ∂(B k₀).massMeasure = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      setIntegral_nonneg_of_ae_restrict (hae_nn j)).mp hsum k₀ (Finset.mem_univ k₀)
  have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae (hae_nn k₀) (hint k₀)).mp hint_zero
  rw [← (B k₀).massMeasure_inter_region hC₁, Set.inter_comm, ← Measure.restrict_apply hC₁]
  exact measure_mono_null (fun p hp ↦ (hpos p hp).ne') (ae_iff.mp hae_zero)

/-- **General power-law measure-level open-cone balance**: for any `α > 0` and `r₁ ≠ r₂`, if
`torqueKernel α r₁ r₂` is integrable on each `(B k).region` and its total integral vanishes, then
`openConePos r₁ r₂` carries positive mass in some body iff `openConeNeg r₁ r₂` does. -/
theorem torqueKernel_measure_cone_balance {m : ℕ} {α : ℝ} (hα : 0 < α)
    {r₁ r₂ : EuclideanSpace ℝ (Fin 2)} (hr : r₁ ≠ r₂) {B : Fin m → PlanarRigidBody}
    (hint : ∀ k, IntegrableOn (torqueKernel α r₁ r₂) (B k).region (B k).massMeasure)
    (hsum : ∑ k : Fin m, ∫ p in (B k).region, torqueKernel α r₁ r₂ p ∂(B k).massMeasure = 0) :
    (∃ k, 0 < (B k).massMeasure (openConePos r₁ r₂)) ↔
      (∃ k, 0 < (B k).massMeasure (openConeNeg r₁ r₂)) := by
  have hm_pos := (isOpen_openConePos r₁ r₂).measurableSet
  have hm_neg := (isOpen_openConeNeg r₁ r₂).measurableSet
  constructor
  · rintro ⟨k₀, hk₀⟩; by_contra! hno
    refine hk₀.ne' (cone_mass_zero_of_sum_int_zero hm_pos hm_neg hint hsum
      (fun _ hp ↦ torqueKernel_pos_of_mem_openConePos hα hp) (fun p hp ↦ ?_)
      (fun k ↦ nonpos_iff_eq_zero.mp (hno k)) k₀)
    by_cases hp_pos : p ∈ openConePos r₁ r₂
    · exact (torqueKernel_pos_of_mem_openConePos hα hp_pos).le
    · exact (torqueKernel_eq_zero_of_mem_axes α
        ((notMem_openCone_union_iff hr p).mp (not_or.mpr ⟨hp_pos, hp⟩))).ge
  · rintro ⟨k₀, hk₀⟩; by_contra! hno
    have hsum_neg : ∑ k : Fin m,
        ∫ p in (B k).region, (-torqueKernel α r₁ r₂) p ∂(B k).massMeasure = 0 := by
      simp only [Pi.neg_apply, integral_neg, Finset.sum_neg_distrib, hsum, neg_zero]
    refine hk₀.ne' (cone_mass_zero_of_sum_int_zero hm_neg hm_pos (fun k ↦ (hint k).neg) hsum_neg
      (fun _ hp ↦ neg_pos.mpr (torqueKernel_neg_of_mem_openConeNeg hα hp)) (fun p hp ↦ ?_)
      (fun k ↦ nonpos_iff_eq_zero.mp (hno k)) k₀)
    simp only [Pi.neg_apply, Left.nonneg_neg_iff]
    by_cases hp_neg : p ∈ openConeNeg r₁ r₂
    · exact (torqueKernel_neg_of_mem_openConeNeg hα hp_neg).le
    · exact (torqueKernel_eq_zero_of_mem_axes α
        ((notMem_openCone_union_iff hr p).mp (not_or.mpr ⟨hp, hp_neg⟩))).le

private lemma integrableOn_torqueKernel_three_of_sep {m : ℕ} {D : Dumbbell}
    {B : Fin m → PlanarRigidBody} (hsep : IsSeparatedFromDumbbell D B) (k : Fin m) :
    IntegrableOn (torqueKernel 3 D.r₁ D.r₂) (B k).region (B k).massMeasure := by
  obtain ⟨δ, hδ, hδ_le⟩ := hsep
  have hint₁ := integrableOn_gravKernel_of_le (B k) D.r₁ hδ fun p hp ↦ (hδ_le k p hp).1
  have hint₂ := integrableOn_gravKernel_of_le (B k) D.r₂ hδ fun p hp ↦ (hδ_le k p hp).2
  have hfn : torqueKernel 3 D.r₁ D.r₂ = fun p ↦ ⟪perpRot (D.r₂ - D.r₁),
      (‖p - D.r₂‖ ^ 3)⁻¹ • (p - D.r₂) - (‖p - D.r₁‖ ^ 3)⁻¹ • (p - D.r₁)⟫_ℝ :=
    funext fun p ↦ by rw [real_inner_comm, torqueKernel_three_eq_inner]
  rw [hfn]; exact (innerSL ℝ (perpRot (D.r₂ - D.r₁))).integrable_comp (hint₂.sub hint₁)

/-- **Measure-level Perpendicular Bisector Theorem for a Dumbbell and Planar Rigid Bodies**: in any
separated planar relative equilibrium of `(D, B)`, positive mass in `openConePos D.r₁ D.r₂` occurs
if and only if positive mass in `openConeNeg D.r₁ D.r₂` occurs. -/
theorem dumbbell_rigidBodies_perpBisector_measure {m : ℕ} {c : EuclideanSpace ℝ (Fin 2)}
    {dφ : ℝ} {D : Dumbbell} {B : Fin m → PlanarRigidBody} (hsep : IsSeparatedFromDumbbell D B)
    (hRE : IsDumbbellRigidBodiesRE c dφ D B) :
    (∃ k, 0 < (B k).massMeasure (openConePos D.r₁ D.r₂)) ↔
      (∃ k, 0 < (B k).massMeasure (openConeNeg D.r₁ D.r₂)) :=
  torqueKernel_measure_cone_balance (by norm_num) D.hr (integrableOn_torqueKernel_three_of_sep hsep)
    (rotational_accel_torqueKernel_sum_eq_zero hsep hRE)

/-- **Perpendicular Bisector Theorem for Relative Equilibria of a Dumbbell and Planar Rigid
Bodies**: if `(D, B)` are in a separated planar relative equilibrium and one open cone of `D`
contains `(B k).region`, then the opposite open cone intersects `(B k').region` for some `k'`. -/
theorem dumbbell_rigidBodies_perpBisector {m : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {dφ : ℝ}
    {D : Dumbbell} {B : Fin m → PlanarRigidBody} (hsep : IsSeparatedFromDumbbell D B)
    (hRE : IsDumbbellRigidBodiesRE c dφ D B) :
    ((∃ k, (B k).region ⊆ openConePos D.r₁ D.r₂) →
        ∃ k', ((B k').region ∩ openConeNeg D.r₁ D.r₂).Nonempty) ∧
      ((∃ k, (B k).region ⊆ openConeNeg D.r₁ D.r₂) →
        ∃ k', ((B k').region ∩ openConePos D.r₁ D.r₂).Nonempty) := by
  have hbal := dumbbell_rigidBodies_perpBisector_measure hsep hRE
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k', hk'⟩ := hbal.mp ⟨k, lt_of_lt_of_le (B k).hmass_pos (measure_mono hk)⟩
    rw [← (B k').massMeasure_inter_region (isOpen_openConeNeg D.r₁ D.r₂).measurableSet] at hk'
    exact ⟨k', nonempty_iff_ne_empty.mpr fun hemp ↦ hk'.ne' (by simp [hemp])⟩
  · obtain ⟨k', hk'⟩ := hbal.mpr ⟨k, lt_of_lt_of_le (B k).hmass_pos (measure_mono hk)⟩
    rw [← (B k').massMeasure_inter_region (isOpen_openConePos D.r₁ D.r₂).measurableSet] at hk'
    exact ⟨k', nonempty_iff_ne_empty.mpr fun hemp ↦ hk'.ne' (by simp [hemp])⟩

/-- Single point-mass body of mass `M₂ > 0` at `r_p` as a `PlanarRigidBody`. -/
noncomputable def pointMassRigidBody (r_p : EuclideanSpace ℝ (Fin 2)) {M₂ : ℝ} (hM₂ : 0 < M₂) :
    PlanarRigidBody :=
  PlanarRigidBody.ofDiscrete zero_lt_one (fun _ : Fin 1 ↦ r_p) (fun _ ↦ hM₂)

@[simp] lemma pointMassRigidBody_region (r_p : EuclideanSpace ℝ (Fin 2)) {M₂ : ℝ} (hM₂ : 0 < M₂) :
    (pointMassRigidBody r_p hM₂).region = ({r_p} : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext q; simp [pointMassRigidBody, eq_comm]

/-- **Dumbbell and Point-Mass Perpendicular Bisector Corollary**: if `D : Dumbbell` and a point
mass at `r_p ∉ {D.r₁, D.r₂}` (`M₂ > 0`) are in planar relative equilibrium, then `r_p` lies on
`rodLine D.r₁ D.r₂` (collinear) or `AffineSubspace.perpBisector D.r₁ D.r₂` (isosceles). -/
theorem dumbbell_pointMass_perpBisector {c : EuclideanSpace ℝ (Fin 2)} {dφ : ℝ} {D : Dumbbell}
    {r_p : EuclideanSpace ℝ (Fin 2)} (hrp : r_p ∉ ({D.r₁, D.r₂} : Set (EuclideanSpace ℝ (Fin 2))))
    {M₂ : ℝ} (hM₂ : 0 < M₂) (hRE : IsDumbbellRigidBodiesRE c dφ D ![pointMassRigidBody r_p hM₂]) :
    r_p ∈ (rodLine D.r₁ D.r₂ : Set (EuclideanSpace ℝ (Fin 2))) ∪
      (AffineSubspace.perpBisector D.r₁ D.r₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hrp₁ : D.r₁ ≠ r_p := fun h ↦ hrp (by simp [h])
  have hrp₂ : D.r₂ ≠ r_p := fun h ↦ hrp (by simp [h])
  have hsep : IsSeparatedFromDumbbell D ![pointMassRigidBody r_p hM₂] :=
    isSeparatedFromDumbbell_of_isCompact D _ (fun k ↦ by fin_cases k; simp)
      (fun k ↦ by fin_cases k; simp [hrp₁, hrp₂])
  obtain ⟨hpos_imp, hneg_imp⟩ := dumbbell_rigidBodies_perpBisector hsep hRE
  rw [← notMem_openCone_union_iff D.hr]; rintro (hpos | hneg)
  · obtain ⟨k', q, hq_reg, hq_neg⟩ := hpos_imp ⟨0, by simpa using hpos⟩; fin_cases k'
    rw [Matrix.cons_val_fin_one, pointMassRigidBody_region, mem_singleton_iff] at hq_reg
    exact (disjoint_openConePos_openConeNeg D.r₁ D.r₂).notMem_of_mem_left hpos (hq_reg ▸ hq_neg)
  · obtain ⟨k', q, hq_reg, hq_pos⟩ := hneg_imp ⟨0, by simpa using hneg⟩; fin_cases k'
    rw [Matrix.cons_val_fin_one, pointMassRigidBody_region, mem_singleton_iff] at hq_reg
    exact (disjoint_openConePos_openConeNeg D.r₁ D.r₂).notMem_of_mem_left (hq_reg ▸ hq_pos) hneg

/-- View a `Dumbbell` as a two-point discretized `PlanarRigidBody`. -/
noncomputable def Dumbbell.toPlanarRigidBody (D : Dumbbell) : PlanarRigidBody :=
  PlanarRigidBody.ofDiscrete zero_lt_two ![D.r₁, D.r₂] (m := ![D.mass₁, D.mass₂]) fun j ↦ by
    fin_cases j
    · exact D.mass₁_pos
    · exact D.mass₂_pos

@[simp] lemma Dumbbell.toPlanarRigidBody_region (D : Dumbbell) :
    D.toPlanarRigidBody.region = ({D.r₁, D.r₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext q; simp only [Dumbbell.toPlanarRigidBody, PlanarRigidBody.ofDiscrete_region, mem_range,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mem_insert_iff, mem_singleton_iff]; tauto

/-- **Two-Dumbbell Perpendicular Bisector Corollary**: if two endpoint-disjoint dumbbells `D₁, D₂`
are in planar relative equilibrium, then `{D₂.r₁, D₂.r₂}` is neither contained in
`openConePos D₁.r₁ D₁.r₂` nor contained in `openConeNeg D₁.r₁ D₁.r₂`. -/
theorem twoDumbbells_perpBisector {c : EuclideanSpace ℝ (Fin 2)} {dφ : ℝ} {D₁ D₂ : Dumbbell}
    (hdisj : Disjoint ({D₁.r₁, D₁.r₂} : Set (EuclideanSpace ℝ (Fin 2))) {D₂.r₁, D₂.r₂})
    (hRE : IsDumbbellRigidBodiesRE c dφ D₁ ![D₂.toPlanarRigidBody]) :
    ¬ ({D₂.r₁, D₂.r₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ openConePos D₁.r₁ D₁.r₂ ∧
      ¬ ({D₂.r₁, D₂.r₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ openConeNeg D₁.r₁ D₁.r₂ := by
  have hsep : IsSeparatedFromDumbbell D₁ ![D₂.toPlanarRigidBody] :=
    isSeparatedFromDumbbell_of_isCompact D₁ _ (fun k ↦ by fin_cases k; simp) fun k ↦ by
      fin_cases k; simp only [Matrix.cons_val_fin_one, Dumbbell.toPlanarRigidBody_region]
      exact ⟨disjoint_left.mp hdisj (by simp), disjoint_left.mp hdisj (by simp)⟩
  obtain ⟨hpos_imp, hneg_imp⟩ := dumbbell_rigidBodies_perpBisector hsep hRE
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨k', q, hq_reg, hq_neg⟩ := hpos_imp ⟨0, by simpa using hsub⟩; fin_cases k'
    rw [Matrix.cons_val_fin_one, Dumbbell.toPlanarRigidBody_region] at hq_reg
    exact (disjoint_openConePos_openConeNeg D₁.r₁ D₁.r₂).notMem_of_mem_left (hsub hq_reg) hq_neg
  · obtain ⟨k', q, hq_reg, hq_pos⟩ := hneg_imp ⟨0, by simpa using hsub⟩; fin_cases k'
    rw [Matrix.cons_val_fin_one, Dumbbell.toPlanarRigidBody_region] at hq_reg
    exact (disjoint_openConePos_openConeNeg D₁.r₁ D₁.r₂).notMem_of_mem_left hq_pos (hsub hq_reg)

/-- **Concrete $3$-$4$-$5$ non-collinear isosceles relative equilibrium**: an equal-mass dumbbell
at $(2, -3), (2, 3)$ and a point mass at $(-2, 0)$ rotate around $0$ at speed $\dot\varphi = 1 /
\sqrt{125}$ in planar RE with $r_p \in \mathrm{perpBisector}(r_1, r_2) \setminus
\mathrm{rodLine}(r_1, r_2)$. -/
theorem exists_isosceles_dumbbell_pointMass_re :
    ∃ (D : Dumbbell) (r_p : EuclideanSpace ℝ (Fin 2)) (M₂ : ℝ) (hM₂ : 0 < M₂) (dφ : ℝ),
      0 < dφ ∧ r_p ∉ ({D.r₁, D.r₂} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsSeparatedFromDumbbell D ![pointMassRigidBody r_p hM₂] ∧
        IsDumbbellRigidBodiesRE 0 dφ D ![pointMassRigidBody r_p hM₂] ∧
        r_p ∈ AffineSubspace.perpBisector D.r₁ D.r₂ ∧ r_p ∉ rodLine D.r₁ D.r₂ := by
  have hr_ne : (!₂[(2 : ℝ), -3] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[2, 3] := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1; norm_num at h1
  let D : Dumbbell := ⟨!₂[2, -3], !₂[2, 3], hr_ne, 1 / 2, 1 / 2, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  let r_p : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  have hM₂ : (0 : ℝ) < 1 / 2 := by norm_num
  have hrp_notMem : r_p ∉ ({D.r₁, D.r₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor <;> intro h <;>
      have h0 := congr_fun (congr_arg WithLp.ofLp h) 0 <;> norm_num [D, r_p] at h0
  have hnorm : ∀ {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}, 0 ≤ r →
      (v 0 ^ 2 + v 1 ^ 2 = r ^ 2) → ‖v‖ = r := fun {v r} hr hsq ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; exact hsq
  have hn₁ : ‖r_p - D.r₁‖ = 5 := hnorm (by norm_num) (by norm_num [D, r_p])
  have hn₂ : ‖r_p - D.r₂‖ = 5 := hnorm (by norm_num) (by norm_num [D, r_p])
  have hn₁₂ : ‖D.r₂ - D.r₁‖ = 6 := hnorm (by norm_num) (by norm_num [D])
  have hsep : IsSeparatedFromDumbbell D ![pointMassRigidBody r_p hM₂] :=
    ⟨5, by norm_num, fun k p hp ↦ by
      fin_cases k; rw [Matrix.cons_val_fin_one, pointMassRigidBody_region, mem_singleton_iff] at hp
      exact hp ▸ ⟨hn₁.ge, hn₂.ge⟩⟩
  have hgrav : ∀ r (hr : ‖r_p - r‖ = 5), rigidBodiesGravAccel ![pointMassRigidBody r_p hM₂] r =
      (1 / 250 : ℝ) • (r_p - r) := fun r hr ↦ by
    rw [rigidBodiesGravAccel, Fin.sum_univ_one, Matrix.cons_val_zero, bodyGravAccel,
      pointMassRigidBody, PlanarRigidBody.ofDiscrete_region, PlanarRigidBody.setIntegral_ofDiscrete,
      Fin.sum_univ_one, hr]; norm_num [smul_smul]
  have hRE : IsDumbbellRigidBodiesRE 0 (Real.sqrt (1 / 125)) D ![pointMassRigidBody r_p hM₂] := by
    refine ⟨(1 / 2000 : ℝ) - 1 / 3456, ?_, ?_⟩
    · rw [centrifugalAccel_apply, Real.sq_sqrt (by norm_num), hgrav _ hn₁, Dumbbell.mutualForce,
        hn₁₂]; ext i; fin_cases i <;> norm_num [D, r_p, Dumbbell.mass₁, Dumbbell.mass₂]
    · rw [centrifugalAccel_apply, Real.sq_sqrt (by norm_num), hgrav _ hn₂, Dumbbell.mutualForce,
        hn₁₂]; ext i; fin_cases i <;> norm_num [D, r_p, Dumbbell.mass₁, Dumbbell.mass₂]
  have hbis : r_p ∈ AffineSubspace.perpBisector D.r₁ D.r₂ := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_eq_norm, dist_eq_norm, hn₁, hn₂]
  have hnot_rod : r_p ∉ rodLine D.r₁ D.r₂ := by
    rw [mem_rodLine_iff_inner_perpRot_eq_zero D.hr, ← inner_sub_left_perpRot_eq_midpoint,
      inner_perpRot_right]; norm_num [D, r_p]
  exact ⟨D, r_p, 1 / 2, hM₂, Real.sqrt (1 / 125), Real.sqrt_pos.mpr (by norm_num),
    hrp_notMem, hsep, hRE, hbis, hnot_rod⟩

/-- **Erratum 8 Counterexample (Section 5.4.2, lines 2018–2026)**: on a horizontal `D : Dumbbell`
of total mass `1` (`r₁ = (0, 0)`, `r₂ = (3, 0)`) and separated unit point mass
`B = ![pointMassRigidBody (0, 4) 1]`, the true Newtonian gravitational acceleration and rotational
torque integral (`torqueKernel 3`) strictly disagree with the printed inverse-fourth
(`2 / M₁`, `torqueKernel 4`) formulas. -/
theorem dumbbell_gravAccel_paper_exponent_counterexample :
    ∃ (D : Dumbbell) (r_p : EuclideanSpace ℝ (Fin 2)) (M₂ : ℝ) (hM₂ : 0 < M₂),
      let B := ![pointMassRigidBody r_p hM₂]
      D.mass₁ + D.mass₂ = 1 ∧ M₂ = 1 ∧ IsSeparatedFromDumbbell D B ∧
        (rigidBodiesGravAccel B D.r₁ ≠
          (2 : ℝ) • ((‖r_p - D.r₁‖ ^ 4)⁻¹ • (r_p - D.r₁))) ∧
        (1 / (D.mass₁ + D.mass₂)) *
            ∑ k : Fin 1, ∫ p in (B k).region, torqueKernel 3 D.r₁ D.r₂ p ∂(B k).massMeasure =
          -183 / 2000 ∧
        (2 / (D.mass₁ + D.mass₂)) *
            ∑ k : Fin 1, ∫ p in (B k).region, torqueKernel 4 D.r₁ D.r₂ p ∂(B k).massMeasure =
          -1107 / 20000 ∧
        (1 / (D.mass₁ + D.mass₂)) *
            ∑ k : Fin 1, ∫ p in (B k).region, torqueKernel 3 D.r₁ D.r₂ p ∂(B k).massMeasure ≠
          (2 / (D.mass₁ + D.mass₂)) *
            ∑ k : Fin 1, ∫ p in (B k).region, torqueKernel 4 D.r₁ D.r₂ p ∂(B k).massMeasure := by
  have hr_ne : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[3, 0] := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; norm_num at h0
  let D : Dumbbell := ⟨!₂[0, 0], !₂[3, 0], hr_ne, 1, 1 / 2, 1 / 2,
    zero_lt_one, by norm_num, by norm_num, by norm_num⟩
  let r_p : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
  have hM₂ : (0 : ℝ) < 1 := zero_lt_one
  have hnorm : ∀ {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}, 0 ≤ r →
      (v 0 ^ 2 + v 1 ^ 2 = r ^ 2) → ‖v‖ = r := fun {v r} hr hsq ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; exact hsq
  have hn₁ : ‖r_p - D.r₁‖ = 4 := hnorm (by norm_num) (by norm_num [D, r_p])
  have hn₂ : ‖r_p - D.r₂‖ = 5 := hnorm (by norm_num) (by norm_num [D, r_p])
  have hsep : IsSeparatedFromDumbbell D ![pointMassRigidBody r_p hM₂] :=
    ⟨4, by norm_num, fun k p hp ↦ by
      fin_cases k; rw [Matrix.cons_val_fin_one, pointMassRigidBody_region, mem_singleton_iff] at hp
      exact hp ▸ ⟨hn₁.ge, by linarith⟩⟩
  have hgrav : rigidBodiesGravAccel ![pointMassRigidBody r_p hM₂] D.r₁ ≠
      (2 : ℝ) • ((‖r_p - D.r₁‖ ^ 4)⁻¹ • (r_p - D.r₁)) := by
    intro h
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    rw [rigidBodiesGravAccel, Fin.sum_univ_one, Matrix.cons_val_zero, bodyGravAccel,
      pointMassRigidBody, PlanarRigidBody.ofDiscrete_region, PlanarRigidBody.setIntegral_ofDiscrete,
      Fin.sum_univ_one, hn₁] at h1
    norm_num [D, r_p] at h1
  have ht3 : (1 / (D.mass₁ + D.mass₂)) * ∑ k : Fin 1, ∫ p in
      (![pointMassRigidBody r_p hM₂] k).region, torqueKernel 3 D.r₁ D.r₂ p
      ∂(![pointMassRigidBody r_p hM₂] k).massMeasure = -183 / 2000 := by
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, pointMassRigidBody,
      PlanarRigidBody.ofDiscrete_region, PlanarRigidBody.setIntegral_ofDiscrete, Fin.sum_univ_one,
      torqueKernel_def, hn₁, hn₂, inner_perpRot_right, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
      Real.rpow_natCast]
    norm_num [D, r_p, Dumbbell.mass₁, Dumbbell.mass₂]
  have ht4 : (2 / (D.mass₁ + D.mass₂)) * ∑ k : Fin 1, ∫ p in
      (![pointMassRigidBody r_p hM₂] k).region, torqueKernel 4 D.r₁ D.r₂ p
      ∂(![pointMassRigidBody r_p hM₂] k).massMeasure = -1107 / 20000 := by
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, pointMassRigidBody,
      PlanarRigidBody.ofDiscrete_region, PlanarRigidBody.setIntegral_ofDiscrete, Fin.sum_univ_one,
      torqueKernel_def, hn₁, hn₂, inner_perpRot_right, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
      Real.rpow_natCast]
    norm_num [D, r_p, Dumbbell.mass₁, Dumbbell.mass₂]
  exact ⟨D, r_p, 1, hM₂, by norm_num [D, Dumbbell.mass₁, Dumbbell.mass₂], rfl, hsep, hgrav, ht3,
    ht4, by rw [ht3, ht4]; norm_num⟩

end Papers.arxiv_2307_01935
