module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.PDE.PeriodicBoxGreen
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Canonical Carriers, Function Spaces, and Weak Solutions for 3D Euler and Navier–Stokes

Defines the 3-torus $\mathbb{T}^3 = (\mathbb{R}/2\pi\mathbb{Z})^3$ via `UnitAddTorus (Fin 3)` and
`UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)`, Euclidean vector and Frobenius matrix carriers,
periodic differential operators, the solenoidal Hilbert spaces $H$ and $V$, Sobolev/Besov spaces
$W^{1,q}(\mathbb{T}^3)$ and $B^\beta_{q,\infty}(\mathbb{T}^3)$, weak Euler solutions,
Leray–Hopf weak Navier–Stokes solutions, and oscillating shear flow witnesses.

## Source correspondence

* Section 2 (`main.tex`, lines 289–365):
  * Spaces $L^p(\mathbb{T}^3)$, $W^{1,q}(\mathbb{T}^3)$, $H$, $V$,
    and $B^\beta_{q,\infty}(\mathbb{T}^3)$.
  * Definition 1: `IsWeakEulerSolution`.
  * Definition 2: `IsLerayHopfWeakSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace

/-! ### 1. Torus Carrier, Box Measure, and Tensor Algebra -/

/-- Three-dimensional torus $\mathbb{T}^3 \cong (\mathbb{R}/2\pi\mathbb{Z})^3$ modeled canonically
via `UnitAddTorus (Fin 3)`. -/
abbrev Torus3 : Type := UnitAddTorus (Fin 3)

/-- Three-dimensional Euclidean vector space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Frobenius-normed $3 \times 3$ matrix space $\mathbb{R}^{3 \times 3}$. -/
abbrev Mat3 : Type := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Scaled periodic Lebesgue measure $\mathrm{d}x$ on $\mathbb{T}^3$ of total mass $(2\pi)^3$. -/
def μT : Measure Torus3 := UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)

/-- Definitional unfolding of `μT`. -/
theorem μT_def : μT = UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi) := by rfl

scoped instance instIsFiniteMeasure_μT : IsFiniteMeasure μT := by
  rw [μT_def]; infer_instance

scoped instance instIsAddLeftInvariant_μT : μT.IsAddLeftInvariant := by
  rw [μT_def, UnitAddTorus.periodicBoxMeasure_def]
  have hpi : Measure.IsAddLeftInvariant (volume : Measure Torus3) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  infer_instance

scoped instance instIsAddRightInvariant_μT : μT.IsAddRightInvariant := by
  rw [μT_def, UnitAddTorus.periodicBoxMeasure_def]
  have hpi : Measure.IsAddRightInvariant (volume : Measure Torus3) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  infer_instance

/-- Total `μT`-measure of `Torus3`. -/
@[simp]
theorem μT_univ : μT Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ 3) := by
  rw [μT_def, UnitAddTorus.periodicBoxMeasure_univ]

/-- Total real `μT`-measure of `Torus3`, equal to $(2\pi)^3$. -/
@[simp]
theorem μT_real_univ : μT.real Set.univ = (2 * Real.pi) ^ 3 := by
  rw [μT_def, UnitAddTorus.periodicBoxMeasure_real_univ 3 (by positivity)]

/-- Bochner integral scaling for `μT` against `volume`. -/
theorem integral_μT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus3 → E) :
    ∫ z, f z ∂μT = ((2 * Real.pi) ^ 3) • ∫ z, f z := by
  rw [μT_def, UnitAddTorus.integral_periodicBoxMeasure (by positivity)]

/-- Real-valued Bochner integral scaling for `μT`. -/
theorem integral_μT_real (f : Torus3 → ℝ) :
    ∫ z, f z ∂μT = (2 * Real.pi) ^ 3 * ∫ z, f z := by
  rw [μT_def, UnitAddTorus.integral_periodicBoxMeasure_real (by positivity)]

/-- `μT` and `volume` share the same null sets on `Torus3`. -/
theorem ae_μT_iff {p : Torus3 → Prop} :
    (∀ᵐ z ∂μT, p z) ↔ ∀ᵐ z ∂(volume : Measure Torus3), p z := by
  rw [μT_def]
  exact UnitAddTorus.ae_periodicBoxMeasure_iff (by positivity)

/-- Outer product $(u \otimes v)_{i,j} = u_i v_j$ in `Mat3`. -/
def outerVec3 (u v : Vec3) : Mat3 :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦ u p.1 * v p.2

/-- Entrywise formula for `outerVec3`. -/
@[simp]
theorem outerVec3_apply (u v : Vec3) (i j : Fin 3) :
    outerVec3 u v (i, j) = u i * v j := by rfl

/-- Continuity of `outerVec3`. -/
theorem continuous_outerVec3 : Continuous (fun p : Vec3 × Vec3 ↦ outerVec3 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun p ↦ ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp continuous_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp continuous_snd)

/-- Exact Frobenius norm identity `‖u ⊗ v‖ = ‖u‖ * ‖v‖`. -/
theorem norm_outerVec3 (u v : Vec3) : ‖outerVec3 u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖outerVec3 u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [outerVec3_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
  have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  nlinarith [norm_nonneg (outerVec3 u v), hnn]

/-- Frobenius pairing bound `|⟪u ⊗ v, M⟫| ≤ ‖u‖ * ‖v‖ * ‖M‖`. -/
theorem abs_inner_outerVec3_le (u v : Vec3) (M : Mat3) :
    |⟪outerVec3 u v, M⟫_ℝ| ≤ ‖u‖ * ‖v‖ * ‖M‖ := by
  calc |⟪outerVec3 u v, M⟫_ℝ|
      ≤ ‖outerVec3 u v‖ * ‖M‖ := abs_real_inner_le_norm _ _
    _ = ‖u‖ * ‖v‖ * ‖M‖ := by rw [norm_outerVec3]

/-- Outer product bilinearity identities. -/
theorem outerVec3_add_left (u₁ u₂ v : Vec3) :
    outerVec3 (u₁ + u₂) v = outerVec3 u₁ v + outerVec3 u₂ v := by
  ext ⟨i, j⟩; simp [add_mul]

theorem outerVec3_add_right (u v₁ v₂ : Vec3) :
    outerVec3 u (v₁ + v₂) = outerVec3 u v₁ + outerVec3 u v₂ := by
  ext ⟨i, j⟩; simp [mul_add]

theorem outerVec3_sub_left (u₁ u₂ v : Vec3) :
    outerVec3 (u₁ - u₂) v = outerVec3 u₁ v - outerVec3 u₂ v := by
  ext ⟨i, j⟩; simp [sub_mul]

theorem outerVec3_sub_right (u v₁ v₂ : Vec3) :
    outerVec3 u (v₁ - v₂) = outerVec3 u v₁ - outerVec3 u v₂ := by
  ext ⟨i, j⟩; simp [mul_sub]

theorem outerVec3_smul_left (c : ℝ) (u v : Vec3) :
    outerVec3 (c • u) v = c • outerVec3 u v := by
  ext ⟨i, j⟩; simp [mul_assoc]

theorem outerVec3_smul_right (c : ℝ) (u v : Vec3) :
    outerVec3 u (c • v) = c • outerVec3 u v := by
  ext ⟨i, j⟩; simp; ring

/-- Matrix-vector product `(M y)_i = ∑_j M_{i,j} y_j`. -/
def matMulVec (M : Mat3) (y : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦ ∑ j : Fin 3, M (i, j) * y j

/-- Component formula for `matMulVec`. -/
@[simp]
theorem matMulVec_apply (M : Mat3) (y : Vec3) (i : Fin 3) :
    matMulVec M y i = ∑ j : Fin 3, M (i, j) * y j := by rfl

/-- Exact Frobenius operator bound `‖M y‖ ≤ ‖M‖ * ‖y‖`. -/
theorem norm_matMulVec_le (M : Mat3) (y : Vec3) :
    ‖matMulVec M y‖ ≤ ‖M‖ * ‖y‖ := by
  have hsq : ‖matMulVec M y‖ ^ 2 ≤ (‖M‖ * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [matMulVec_apply, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [mul_pow, ← Finset.mul_sum] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M (i, j)) (fun j ↦ y j)
  have hnn : 0 ≤ ‖M‖ * ‖y‖ := mul_nonneg (norm_nonneg M) (norm_nonneg y)
  nlinarith [norm_nonneg (matMulVec M y), hnn]

/-- Canonical $2\pi$-periodic quotient homomorphism $\mathbb{R}^3 \to \mathbb{T}^3$. -/
def toTorus3 : Vec3 →+ Torus3 where
  toFun x i := ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [add_div]

/-- Component evaluation of `toTorus3`. -/
@[simp]
theorem toTorus3_apply (x : Vec3) (i : Fin 3) :
    toTorus3 x i = ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl

/-- Continuity of `toTorus3`. -/
theorem continuous_toTorus3 : Continuous toTorus3 := by
  refine continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp ?_
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).div_const _

/-- Pullback (periodic extension) of a torus map `u : Torus3 → F` along `toTorus3`. -/
def periodicLift {F : Type*} (u : Torus3 → F) (x : Vec3) : F := u (toTorus3 x)

/-- Pointwise evaluation of `periodicLift`. -/
@[simp]
theorem periodicLift_apply {F : Type*} (u : Torus3 → F) (x : Vec3) :
    periodicLift u x = u (toTorus3 x) := by rfl

/-- Principal fundamental-domain lift `principalLift : Torus3 → (-π, π]^3`. -/
def principalLift (z : Torus3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦ (2 * Real.pi) * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z i)).1

/-- `principalLift` is a right inverse to `toTorus3`. -/
@[simp]
theorem toTorus3_principalLift (z : Torus3) : toTorus3 (principalLift z) = z := by
  ext i
  rw [toTorus3_apply]
  change (((2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z i)).1 / (2 * Real.pi) : ℝ) :
      UnitAddCircle)) = z i
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hpi]
  exact AddCircle.coe_equivIoc

/-- Every coordinate of `principalLift z` lies in `(-π, π]`. -/
theorem principalLift_mem_Ioc (z : Torus3) (i : Fin 3) :
    principalLift z i ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hi := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z i)).2
  change -1 / 2 < (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z i)).1 ∧
      (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z i)).1 ≤ -1 / 2 + 1 at hi
  change -Real.pi < 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z i)).1 ∧
      2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z i)).1 ≤ Real.pi
  constructor <;> nlinarith [Real.pi_pos]

/-- Inside the open ball of radius $\pi$, `principalLift (toTorus3 y) = y`. -/
theorem principalLift_toTorus3_of_norm_lt_pi {y : Vec3} (hy : ‖y‖ < Real.pi) :
    principalLift (toTorus3 y) = y := by
  ext i
  have hcoord : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
  have hlt : |y i| < Real.pi := hcoord.trans_lt hy
  have hmem : y i / (2 * Real.pi) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [abs_lt] at hlt
    rw [Set.mem_Ioc]
    constructor
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  change (2 * Real.pi) * (AddCircle.equivIoc (1 : ℝ) (-1 / 2)
      ((y i / (2 * Real.pi) : ℝ) : UnitAddCircle)).1 = y i
  rw [AddCircle.equivIoc_coe_eq hmem]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  exact mul_div_cancel₀ _ hpi

/-- On the fundamental domain $(-π, π]^3$, `principalLift (toTorus3 x) = x`. -/
theorem principalLift_toTorus3_of_mem_box {x : Vec3}
    (hx : ∀ i : Fin 3, x i ∈ Set.Ioc (-Real.pi) Real.pi) :
    principalLift (toTorus3 x) = x := by
  ext i
  have hmem : x i / (2 * Real.pi) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    have h := hx i
    rw [Set.mem_Ioc] at h ⊢
    constructor
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  change (2 * Real.pi) * (AddCircle.equivIoc (1 : ℝ) (-1 / 2)
      ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)).1 = x i
  rw [AddCircle.equivIoc_coe_eq hmem]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  exact mul_div_cancel₀ _ hpi

/-- Norm bound `‖principalLift w‖ ≤ 2 * Real.pi * Real.sqrt 3 * ‖w‖`. -/
theorem norm_principalLift_le (w : Torus3) :
    ‖principalLift w‖ ≤ 2 * Real.pi * Real.sqrt 3 * ‖w‖ := by
  have hcoord (i : Fin 3) : |principalLift w i| ≤ 2 * Real.pi * ‖w‖ := by
    let t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (w i)).1
    have ht_mem := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (w i)).2
    have ht_abs : |t| ≤ (1 : ℝ) / 2 := abs_le.2 ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have ht_coe : (t : UnitAddCircle) = w i := AddCircle.coe_equivIoc
    have hnorm_t : ‖(t : UnitAddCircle)‖ = |t| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using ht_abs)
    have hwi : |t| ≤ ‖w‖ := by
      rw [← hnorm_t, ht_coe]
      exact norm_le_pi_norm w i
    have hpw : principalLift w i = 2 * Real.pi * t := rfl
    rw [hpw, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hwi (by positivity)
  have hsq : ‖principalLift w‖ ^ 2 ≤ (2 * Real.pi * Real.sqrt 3 * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 3, ‖principalLift w i‖ ^ 2
        ≤ ∑ _i : Fin 3, (2 * Real.pi * ‖w‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = 3 * (2 * Real.pi * ‖w‖) ^ 2 := by simp
      _ = (2 * Real.pi * Real.sqrt 3 * ‖w‖) ^ 2 := by
          calc 3 * (2 * Real.pi * ‖w‖) ^ 2
              = (Real.sqrt 3) ^ 2 * (2 * Real.pi * ‖w‖) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = (2 * Real.pi * Real.sqrt 3 * ‖w‖) ^ 2 := by ring
  have hnn : 0 ≤ 2 * Real.pi * Real.sqrt 3 * ‖w‖ :=
    mul_nonneg (by positivity) (norm_nonneg w)
  nlinarith [norm_nonneg (principalLift w), hnn]

/-- Fundamental cube Lebesgue-integral identity between `μT` and `[a, a + 2π]^3`. -/
theorem lintegral_μT_eq_setLIntegral_box (f : Torus3 → ℝ≥0∞) (a : Fin 3 → ℝ) :
    ∫⁻ z, f z ∂μT =
      ∫⁻ x in {x : Vec3 | ∀ i, x i ∈ Set.Ioc (a i) (a i + 2 * Real.pi)},
        f (toTorus3 x) := by
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := by positivity
  let Q : Set (Fin 3 → ℝ) := {y | ∀ i, y i ∈ Set.Ioc (a i) (a i + L)}
  have hstep1 :
      ∫⁻ x in {x : Vec3 | ∀ i, x i ∈ Set.Ioc (a i) (a i + L)}, f (toTorus3 x) =
        ∫⁻ y in Q, f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle)) := by
    simpa [Q, toTorus3] using (PiLp.volume_preserving_ofLp (Fin 3)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y : Fin 3 → ℝ ↦ f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) Q
  let e : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (Homeomorph.smul (Units.mk0 L⁻¹ (inv_ne_zero hL.ne'))).toMeasurableEquiv
  have he_map : Measure.map e (volume : Measure (Fin 3 → ℝ)) =
      ENNReal.ofReal (L ^ 3) • (volume : Measure (Fin 3 → ℝ)) := by
    change Measure.map (fun y : Fin 3 → ℝ ↦ L⁻¹ • y) volume = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne'), Module.finrank_pi,
      Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hL 3)]
  let Q1 : Set (Fin 3 → ℝ) := {y | ∀ i, y i ∈ Set.Ioc (a i / L) (a i / L + 1)}
  have hpre : e ⁻¹' Q1 = Q := by
    ext y; simp only [Q, Q1, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
    refine forall_congr' fun i ↦ ?_
    change a i / L < L⁻¹ * y i ∧ L⁻¹ * y i ≤ a i / L + 1 ↔ a i < y i ∧ y i ≤ a i + L
    have hl : a i / L = L⁻¹ * a i := div_eq_inv_mul (a i) L
    have hr : a i / L + 1 = L⁻¹ * (a i + L) := by field_simp [hL.ne']
    rw [hr, hl, mul_lt_mul_iff_right₀ (inv_pos.2 hL), mul_le_mul_iff_right₀ (inv_pos.2 hL)]
  have hfn (y : Fin 3 → ℝ) :
      f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle)) =
        f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) := by
    congr 1; funext i; change ((y i / L : ℝ) : UnitAddCircle) = ((L⁻¹ * y i : ℝ) : UnitAddCircle)
    rw [div_eq_inv_mul]
  rw [hstep1]
  simp_rw [hfn]
  have hmap_eq : ∫⁻ y in e ⁻¹' Q1, f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) =
      ∫⁻ z in Q1, f (fun i ↦ ((z i : ℝ) : UnitAddCircle)) ∂(Measure.map e volume) := by
    rw [e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map]
  rw [← hpre, hmap_eq, he_map, Measure.restrict_smul, lintegral_smul_measure,
    μT_def, UnitAddTorus.periodicBoxMeasure_def, lintegral_smul_measure]
  congr 1
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact UnitAddTorus.lintegral_preimage f (fun i ↦ a i / L)

/-- Fundamental cube Bochner-integral identity between `μT` and `[a, a + 2π]^3`. -/
theorem integral_μT_eq_setIntegral_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus3 → E) (a : Fin 3 → ℝ) :
    ∫ z, f z ∂μT =
      ∫ x in {x : Vec3 | ∀ i, x i ∈ Set.Ioc (a i) (a i + 2 * Real.pi)},
        f (toTorus3 x) := by
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := by positivity
  let eL : Vec3 ≃ᵐ (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv
  have heL : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  let Q : Set (Fin 3 → ℝ) := {y | ∀ i, y i ∈ Set.Ioc (a i) (a i + L)}
  have hstep1 :
      ∫ x in {x : Vec3 | ∀ i, x i ∈ Set.Ioc (a i) (a i + L)}, f (toTorus3 x) =
        ∫ y in Q, f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle)) := by
    simpa [Q, eL, toTorus3] using heL.setIntegral_preimage_emb eL.measurableEmbedding
      (fun y : Fin 3 → ℝ ↦ f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle))) Q
  let e : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (Homeomorph.smul (Units.mk0 L⁻¹ (inv_ne_zero hL.ne'))).toMeasurableEquiv
  have he_map : Measure.map e (volume : Measure (Fin 3 → ℝ)) =
      ENNReal.ofReal (L ^ 3) • (volume : Measure (Fin 3 → ℝ)) := by
    change Measure.map (fun y : Fin 3 → ℝ ↦ L⁻¹ • y) volume = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne'), Module.finrank_pi,
      Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hL 3)]
  let Q1 : Set (Fin 3 → ℝ) := {y | ∀ i, y i ∈ Set.Ioc (a i / L) (a i / L + 1)}
  have hpre : e ⁻¹' Q1 = Q := by
    ext y; simp only [Q, Q1, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
    refine forall_congr' fun i ↦ ?_
    change a i / L < L⁻¹ * y i ∧ L⁻¹ * y i ≤ a i / L + 1 ↔ a i < y i ∧ y i ≤ a i + L
    have hl : a i / L = L⁻¹ * a i := div_eq_inv_mul (a i) L
    have hr : a i / L + 1 = L⁻¹ * (a i + L) := by field_simp [hL.ne']
    rw [hr, hl, mul_lt_mul_iff_right₀ (inv_pos.2 hL), mul_le_mul_iff_right₀ (inv_pos.2 hL)]
  have hfn (y : Fin 3 → ℝ) :
      f (fun i ↦ ((y i / L : ℝ) : UnitAddCircle)) =
        f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) := by
    congr 1; funext i; change ((y i / L : ℝ) : UnitAddCircle) = ((L⁻¹ * y i : ℝ) : UnitAddCircle)
    rw [div_eq_inv_mul]
  rw [hstep1]
  simp_rw [hfn]
  have hmap_eq : ∫ y in e ⁻¹' Q1, f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) =
      ∫ z in Q1, f (fun i ↦ ((z i : ℝ) : UnitAddCircle)) ∂(Measure.map e volume) := by
    rw [e.measurableEmbedding.restrict_map, e.measurableEmbedding.integral_map]
  rw [← hpre, hmap_eq, he_map, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hL.le 3), integral_μT]
  congr 1
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact UnitAddTorus.integral_preimage f (fun i ↦ a i / L)

private lemma lintegral_neg_eq_self_cube (f : Torus3 → ℝ≥0∞) :
    ∫⁻ z, f (-z) ∂μT = ∫⁻ z, f z ∂μT := by
  rw [lintegral_μT_eq_setLIntegral_box (fun z ↦ f (-z)) (fun _ ↦ -Real.pi),
    lintegral_μT_eq_setLIntegral_box f (fun _ ↦ -Real.pi)]
  simp_rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let B_oc : Set Vec3 := {x : Vec3 | ∀ i, x i ∈ Set.Ioc (-Real.pi) Real.pi}
  let B_co : Set Vec3 := {x : Vec3 | ∀ i, x i ∈ Set.Ico (-Real.pi) Real.pi}
  have hbox_ae : B_oc =ᵐ[volume] B_co := by
    have hface (c : ℝ) (i : Fin 3) : (volume : Measure Vec3) {x : Vec3 | x i = c} = 0 := by
      let S : Set Vec3 := {x : Vec3 | x i = 0}
      have hker : LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap ≠ ⊤ := by
        intro htop
        have hmem : EuclideanSpace.single i (1 : ℝ) ∈
            LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap :=
          htop ▸ Submodule.mem_top
        rw [LinearMap.mem_ker] at hmem
        change (EuclideanSpace.single i (1 : ℝ)) i = 0 at hmem
        simp [PiLp.single_eq_same] at hmem
      have hS : (volume : Measure Vec3) S = 0 := by
        have hSeq : S = ((EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.ker : Set Vec3) := by
          ext x; rfl
        rw [hSeq]
        exact MeasureTheory.Measure.addHaar_submodule (volume : Measure Vec3) _ hker
      let v : Vec3 := c • EuclideanSpace.single i 1
      have hpre : (fun x : Vec3 ↦ x + (-v)) ⁻¹' S = {x : Vec3 | x i = c} := by
        ext x; simp [S, v, add_neg_eq_zero]
      have hS_meas : NullMeasurableSet S (volume : Measure Vec3) := by
        have : S = (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' {(0 : ℝ)} := by ext x; simp [S]
        rw [this]
        exact ((MeasurableSet.singleton 0).preimage
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).nullMeasurableSet
      rw [← hpre,
        (measurePreserving_add_right (volume : Measure Vec3) (-v)).measure_preimage hS_meas]
      exact hS
    have hnull : (volume : Measure Vec3)
        ((⋃ i : Fin 3, {x : Vec3 | x i = -Real.pi}) ∪
          ⋃ i : Fin 3, {x : Vec3 | x i = Real.pi}) = 0 :=
      measure_union_null (measure_iUnion_null (hface (-Real.pi)))
        (measure_iUnion_null (hface Real.pi))
    filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hx
    simp only [B_oc, B_co, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun h i ↦ ⟨(h i).1.le, lt_of_le_of_ne (h i).2 (hx.2 i)⟩,
      fun h i ↦ ⟨lt_of_le_of_ne (h i).1 (Ne.symm (hx.1 i)), (h i).2.le⟩⟩
  have hpres := Measure.measurePreserving_neg (volume : Measure Vec3)
  have hpre_box : (MeasurableEquiv.neg Vec3) ⁻¹' B_oc = B_co := by
    ext x
    simp only [B_oc, B_co, mem_preimage, MeasurableEquiv.neg_apply, mem_ofPred_eq,
      Set.mem_Ioc, Set.mem_Ico, PiLp.neg_apply]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  calc ∫⁻ x in B_oc, f (-toTorus3 x)
      = ∫⁻ x in B_oc, f (toTorus3 (-x)) := by
          simp_rw [map_neg]
    _ = ∫⁻ x in B_co, f (toTorus3 (-x)) := by rw [Measure.restrict_congr_set hbox_ae]
    _ = ∫⁻ x in (MeasurableEquiv.neg Vec3) ⁻¹' B_oc,
          f (toTorus3 ((MeasurableEquiv.neg Vec3) x)) := by
          rw [hpre_box]; rfl
    _ = ∫⁻ x in B_oc, f (toTorus3 x) :=
          hpres.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg Vec3).measurableEmbedding
            (fun x ↦ f (toTorus3 x)) B_oc

scoped instance instIsNegInvariant_μT : μT.IsNegInvariant := by
  refine ⟨Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.neg_apply, ← setLIntegral_one (μ := μT) (-s), ← setLIntegral_one (μ := μT) s]
  rw [← lintegral_indicator hs.neg, ← lintegral_indicator hs]
  have hind : (fun z : Torus3 ↦ (-s).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) =
      fun z ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (-z) := by
    ext z
    by_cases hz : -z ∈ s
    · rw [Set.indicator_of_mem (Set.mem_neg.mpr hz), Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem (fun h ↦ hz (Set.mem_neg.mp h)),
        Set.indicator_of_notMem hz]
  rw [hind]
  exact lintegral_neg_eq_self_cube (s.indicator (fun _ ↦ 1))

/-! ### 2. Torus Differential Operators and Integration by Parts -/

/-- Spatial partial derivative $\partial_{x_j} f(z)$ on $\mathbb{T}^3$ scaled to $[0, 2\pi)^3$. -/
def torusPartialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (f : Torus3 → F) (z : Torus3) : F :=
  fderiv ℝ (fun h : Vec3 ↦ f (z + toTorus3 h)) 0 (EuclideanSpace.single j 1)

/-- Definitional formula for `torusPartialDeriv`. -/
theorem torusPartialDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (f : Torus3 → F) (z : Torus3) :
    torusPartialDeriv j f z =
      fderiv ℝ (fun h : Vec3 ↦ f (z + toTorus3 h)) 0 (EuclideanSpace.single j 1) := by rfl

/-- Scalar spatial gradient $\nabla \psi(z) \in \mathbb{R}^3$ on $\mathbb{T}^3$. -/
def torusGrad (ψ : Torus3 → ℝ) (z : Torus3) : Vec3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ torusPartialDeriv j ψ z

/-- Component evaluation of `torusGrad`. -/
@[simp]
theorem torusGrad_apply (ψ : Torus3 → ℝ) (z : Torus3) (j : Fin 3) :
    torusGrad ψ z j = torusPartialDeriv j ψ z := by rfl

/-- Spatial velocity gradient $(\nabla u)_{i,j} = \partial_{x_j} u_i \in \mathrm{Mat}_3$. -/
def torusSpatialGrad (u : Torus3 → Vec3) (z : Torus3) : Mat3 :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦ torusPartialDeriv p.2 (fun w ↦ u w p.1) z

/-- Entry evaluation of `torusSpatialGrad`. -/
@[simp]
theorem torusSpatialGrad_apply (u : Torus3 → Vec3) (z : Torus3) (i j : Fin 3) :
    torusSpatialGrad u z (i, j) = torusPartialDeriv j (fun w ↦ u w i) z := by rfl

/-- Spatial divergence $\mathrm{div}\,u(z) = \sum_{i=0}^2 \partial_{x_i} u_i(z)$. -/
def torusDiv (u : Torus3 → Vec3) (z : Torus3) : ℝ :=
  ∑ i : Fin 3, torusPartialDeriv i (fun w ↦ u w i) z

/-- Definitional formula for `torusDiv`. -/
theorem torusDiv_def (u : Torus3 → Vec3) (z : Torus3) :
    torusDiv u z = ∑ i : Fin 3, torusPartialDeriv i (fun w ↦ u w i) z := by rfl

/-- Vector Laplacian $(\Delta u)_i = \sum_{j=0}^2 \partial_{x_j}^2 u_i$ on $\mathbb{T}^3$. -/
def torusVecLaplacian (u : Torus3 → Vec3) (z : Torus3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    ∑ j : Fin 3, torusPartialDeriv j (fun w ↦ torusPartialDeriv j (fun y ↦ u y i) w) z

/-- Component evaluation of `torusVecLaplacian`. -/
@[simp]
theorem torusVecLaplacian_apply (u : Torus3 → Vec3) (z : Torus3) (i : Fin 3) :
    torusVecLaplacian u z i =
      ∑ j : Fin 3, torusPartialDeriv j (fun w ↦ torusPartialDeriv j (fun y ↦ u y i) w) z := by rfl

/-- Smoothness $C^\infty(\mathbb{T}^3; F)$ defined via the periodic lift $\mathbb{R}^3 \to F$. -/
def IsSmoothTorus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Torus3 → F) : Prop :=
  ContDiff ℝ ∞ (periodicLift f)

/-- Smoothness characterization via `periodicLift`. -/
@[simp]
theorem isSmoothTorus_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Torus3 → F} :
    IsSmoothTorus f ↔ ContDiff ℝ ∞ (periodicLift f) := by rfl

/-- Smooth periodic divergence-free vector field on $\mathbb{T}^3$. -/
def IsSmoothDivFree (u : Torus3 → Vec3) : Prop :=
  IsSmoothTorus u ∧ ∀ z : Torus3, torusDiv u z = 0

/-- Characterization of `IsSmoothDivFree`. -/
@[simp]
theorem isSmoothDivFree_iff {u : Torus3 → Vec3} :
    IsSmoothDivFree u ↔ IsSmoothTorus u ∧ ∀ z : Torus3, torusDiv u z = 0 := by rfl

/-- `torusPartialDeriv` matches the Euclidean partial derivative of `periodicLift`. -/
theorem torusPartialDeriv_periodicLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (f : Torus3 → F) (x : Vec3) :
    torusPartialDeriv j f (toTorus3 x) =
      fderiv ℝ (periodicLift f) x (EuclideanSpace.single j 1) := by
  have hfun : (fun h : Vec3 ↦ f (toTorus3 x + toTorus3 h)) =
      fun h : Vec3 ↦ periodicLift f (x + h) := by
    ext h; simp [periodicLift, map_add]
  rw [torusPartialDeriv_def, hfun, fderiv_comp_add_left]
  simp

/-- Any `IsSmoothTorus` function is continuous on `Torus3`. -/
theorem IsSmoothTorus.continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Torus3 → F} (hf : IsSmoothTorus f) : Continuous f := by
  rw [isSmoothTorus_iff] at hf
  rw [continuous_iff_continuousAt]
  intro z₀
  have harg : ContinuousAt (fun z : Torus3 ↦ principalLift z₀ + principalLift (z - z₀)) z₀ := by
    refine continuousAt_const.add ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (2 * Real.pi * Real.sqrt 3 + 1), div_pos hε (by positivity), fun z hz ↦ ?_⟩
    have hp0 : principalLift (0 : Torus3) = 0 := by
      ext i
      change (2 * Real.pi) * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) ((0 : ℝ) : UnitAddCircle)).1 = 0
      rw [AddCircle.equivIoc_coe_eq (by norm_num)]
      ring
    rw [sub_self, hp0, dist_zero_right]
    have hbd := norm_principalLift_le (z - z₀)
    have hlt : 2 * Real.pi * Real.sqrt 3 * ‖z - z₀‖ < ε := by
      calc 2 * Real.pi * Real.sqrt 3 * ‖z - z₀‖
          ≤ (2 * Real.pi * Real.sqrt 3 + 1) * ‖z - z₀‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (2 * Real.pi * Real.sqrt 3 + 1) * (ε / (2 * Real.pi * Real.sqrt 3 + 1)) := by
            rw [dist_eq_norm] at hz; exact mul_lt_mul_of_pos_left hz (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact hbd.trans_lt hlt
  have hcomp : ContinuousAt
      (fun z : Torus3 ↦ periodicLift f (principalLift z₀ + principalLift (z - z₀))) z₀ :=
    (ContDiff.continuous hf).continuousAt.comp harg
  refine hcomp.congr (Eventually.of_forall fun z ↦ ?_)
  simp [periodicLift, map_add, toTorus3_principalLift, add_sub_cancel]

/-- Any `IsSmoothTorus` function lies in $L^p(\mu_T)$ for all $p \in [1, \infty]$. -/
theorem IsSmoothTorus.memLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Torus3 → F} (hf : IsSmoothTorus f) (p : ℝ≥0∞) : MemLp f p μT :=
  hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Smoothness is preserved by continuous linear postcomposition. -/
theorem IsSmoothTorus.comp_clm {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂) {f : Torus3 → F₁}
    (hf : IsSmoothTorus f) : IsSmoothTorus (fun z ↦ L (f z)) := by
  rw [isSmoothTorus_iff] at hf ⊢
  exact L.contDiff.comp hf

/-- Smoothness is closed under `torusPartialDeriv`. -/
theorem IsSmoothTorus.partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Torus3 → F} (hf : IsSmoothTorus f) (j : Fin 3) :
    IsSmoothTorus (torusPartialDeriv j f) := by
  rw [isSmoothTorus_iff] at hf ⊢
  have hfun : periodicLift (torusPartialDeriv j f) =
      fun x ↦ fderiv ℝ (periodicLift f) x (EuclideanSpace.single j 1) :=
    funext (torusPartialDeriv_periodicLift j f)
  rw [hfun]
  exact ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j 1)).contDiff).comp
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

/-- Smoothness is closed under addition, scalar multiplication, multiplication, and divergence. -/
theorem IsSmoothTorus.add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Torus3 → F} (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    IsSmoothTorus (fun z ↦ f z + g z) := by
  rw [isSmoothTorus_iff] at hf hg ⊢; exact hf.add hg

theorem IsSmoothTorus.smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : Torus3 → F} (hf : IsSmoothTorus f) :
    IsSmoothTorus (fun z ↦ c • f z) := by
  rw [isSmoothTorus_iff] at hf ⊢; exact contDiff_const.smul hf

theorem IsSmoothTorus.coord {u : Torus3 → Vec3} (hu : IsSmoothTorus u) (i : Fin 3) :
    IsSmoothTorus (fun z ↦ u z i) :=
  hu.comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i)

theorem IsSmoothTorus.mul {f g : Torus3 → ℝ} (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    IsSmoothTorus (fun z ↦ f z * g z) := by
  rw [isSmoothTorus_iff] at hf hg ⊢; exact hf.mul hg

theorem IsSmoothTorus.div {u : Torus3 → Vec3} (hu : IsSmoothTorus u) :
    IsSmoothTorus (torusDiv u) := by
  rw [isSmoothTorus_iff]
  have hfun : periodicLift (torusDiv u) =
      fun x ↦ ∑ i : Fin 3, periodicLift (torusPartialDeriv i fun w ↦ u w i) x := by
    ext x; simp [periodicLift, torusDiv_def]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ (hu.coord i).partialDeriv i

private theorem isBoxPeriodic_periodicLift {F : Type*} (f : Torus3 → F) :
    PeriodicBoxGreen.IsBoxPeriodic 0 (PeriodicBoxGreen.twoPiVec 3) (periodicLift f) := by
  intro i x
  simp only [periodicLift_apply, PeriodicBoxGreen.twoPiVec_apply]
  congr 1
  ext j
  rw [toTorus3_apply, toTorus3_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    simp [add_div]
  · simp [Ne.symm hij]

private theorem Ioc_box_ae_eq_euclideanBox :
    {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioc 0 (2 * Real.pi)} =ᵐ[volume]
      PaperLib.Analysis.PDE.euclideanBox (0 : Vec3) (PeriodicBoxGreen.twoPiVec 3) := by
  have hface (i : Fin 3) : (volume : Measure Vec3) {x : Vec3 | x i = 0} = 0 := by
    have hker : LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single i (1 : ℝ) ∈
          LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap :=
        htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      change (EuclideanSpace.single i (1 : ℝ)) i = 0 at hmem
      simp [PiLp.single_eq_same] at hmem
    have hSeq : {x : Vec3 | x i = 0} =
        ((EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.ker : Set Vec3) := by
      ext x; rfl
    rw [hSeq]
    exact MeasureTheory.Measure.addHaar_submodule (volume : Measure Vec3) _ hker
  have hnull : (volume : Measure Vec3) (⋃ i : Fin 3, {x : Vec3 | x i = 0}) = 0 :=
    measure_iUnion_null fun i ↦ hface i
  filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists] at hx
  simp only [Set.mem_Ioc, PaperLib.Analysis.PDE.mem_euclideanBox_iff,
    PeriodicBoxGreen.twoPiVec_apply, PiLp.zero_apply]
  exact ⟨fun h i ↦ ⟨(h i).1.le, (h i).2⟩,
    fun h i ↦ ⟨lt_of_le_of_ne (h i).1 (Ne.symm (hx i)), (h i).2⟩⟩

/-- **Periodic divergence theorem** on $\mathbb{T}^3$ with `μT`:
$\int_{\mathbb{T}^3} \mathrm{div}\,u\,\mathrm{d}x = 0$. -/
theorem integral_torusDiv_eq_zero {u : Torus3 → Vec3} (hu : IsSmoothTorus u) :
    ∫ z, torusDiv u z ∂μT = 0 := by
  rw [integral_μT_eq_setIntegral_box _ (fun _ ↦ 0)]
  simp only [zero_add]
  have hbox : {x : Vec3 | ∀ i, x i ∈ Set.Ioc 0 (2 * Real.pi)} =ᵐ[volume]
      PaperLib.Analysis.PDE.euclideanBox (0 : Vec3) (PeriodicBoxGreen.twoPiVec 3) :=
    Ioc_box_ae_eq_euclideanBox
  rw [setIntegral_congr_set hbox]
  have hdiv : (fun x ↦ torusDiv u (toTorus3 x)) =
      PaperLib.Analysis.PDE.spatialDiv (periodicLift u) := by
    ext x
    rw [torusDiv_def, PaperLib.Analysis.PDE.spatialDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : (fun y ↦ periodicLift u y i) = periodicLift (fun w ↦ u w i) := rfl
    rw [hcomp, torusPartialDeriv_periodicLift, PaperLib.Analysis.PDE.partialDeriv_apply]
  rw [hdiv]
  rw [isSmoothTorus_iff] at hu
  exact PeriodicBoxGreen.integral_spatialDiv_euclideanBox_eq_zero_of_contDiff_isBoxPeriodic
    (fun i ↦ by simp only [PiLp.zero_apply, PeriodicBoxGreen.twoPiVec_apply]; positivity)
    (hu.of_le (by simp)) (isBoxPeriodic_periodicLift u)

/-- Every partial derivative of a smooth torus function integrates to zero over $\mathbb{T}^3$. -/
theorem integral_torusPartialDeriv_eq_zero {f : Torus3 → ℝ} (hf : IsSmoothTorus f) (j : Fin 3) :
    ∫ z, torusPartialDeriv j f z ∂μT = 0 := by
  let u : Torus3 → Vec3 := fun z ↦ f z • EuclideanSpace.single j 1
  have hu : IsSmoothTorus u := by
    rw [isSmoothTorus_iff] at hf ⊢
    exact hf.smul contDiff_const
  have hdiv : torusDiv u = torusPartialDeriv j f := by
    ext z
    rw [torusDiv_def, Finset.sum_eq_single j]
    · simp only [u, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one]
    · intro i _ hij
      have h0 : (fun w ↦ u w i) = 0 := by
        ext w; simp [u, hij]
      rw [h0, torusPartialDeriv_def]
      simp
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [← hdiv]
  exact integral_torusDiv_eq_zero hu

/-- Product rule for `torusPartialDeriv`. -/
theorem torusPartialDeriv_mul {f g : Torus3 → ℝ} (hf : IsSmoothTorus f) (hg : IsSmoothTorus g)
    (j : Fin 3) (z : Torus3) :
    torusPartialDeriv j (fun w ↦ f w * g w) z =
      torusPartialDeriv j f z * g z + f z * torusPartialDeriv j g z := by
  rw [isSmoothTorus_iff] at hf hg
  have hd1 : DifferentiableAt ℝ (fun h : Vec3 ↦ f (z + toTorus3 h)) 0 := by
    have : (fun h : Vec3 ↦ f (z + toTorus3 h)) =
        fun h : Vec3 ↦ periodicLift f (principalLift z + h) := by
      ext h; simp [periodicLift, map_add, toTorus3_principalLift]
    rw [this]
    exact ((hf.differentiable (by simp)).differentiableAt).comp 0
      ((differentiableAt_const (principalLift z)).add differentiableAt_id)
  have hd2 : DifferentiableAt ℝ (fun h : Vec3 ↦ g (z + toTorus3 h)) 0 := by
    have : (fun h : Vec3 ↦ g (z + toTorus3 h)) =
        fun h : Vec3 ↦ periodicLift g (principalLift z + h) := by
      ext h; simp [periodicLift, map_add, toTorus3_principalLift]
    rw [this]
    exact ((hg.differentiable (by simp)).differentiableAt).comp 0
      ((differentiableAt_const (principalLift z)).add differentiableAt_id)
  change (fderiv ℝ ((fun h : Vec3 ↦ f (z + toTorus3 h)) * (fun h : Vec3 ↦ g (z + toTorus3 h))) 0)
      (EuclideanSpace.single j 1) =
    torusPartialDeriv j f z * g z + f z * torusPartialDeriv j g z
  rw [fderiv_mul hd1 hd2]
  simp only [add_apply, smul_apply, smul_eq_mul, map_zero, add_zero, torusPartialDeriv_def]
  ring

/-- Integration by parts on $\mathbb{T}^3$: $\int f\,\partial_j g = -\int (\partial_j f)\,g$. -/
theorem integral_mul_torusPartialDeriv {f g : Torus3 → ℝ} (hf : IsSmoothTorus f)
    (hg : IsSmoothTorus g) (j : Fin 3) :
    ∫ z, f z * torusPartialDeriv j g z ∂μT =
      - ∫ z, torusPartialDeriv j f z * g z ∂μT := by
  have hzero := integral_torusPartialDeriv_eq_zero (hf.mul hg) j
  have h1 : Integrable (fun z ↦ torusPartialDeriv j f z * g z) μT :=
    ((hf.partialDeriv j).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2 : Integrable (fun z ↦ f z * torusPartialDeriv j g z) μT :=
    (hf.continuous.mul (hg.partialDeriv j).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsum : ∫ z, (torusPartialDeriv j f z * g z + f z * torusPartialDeriv j g z) ∂μT = 0 := by
    simpa only [torusPartialDeriv_mul hf hg j] using hzero
  rw [integral_add h1 h2] at hsum
  linarith

/-- Vanishing of the trilinear convective term $\int_{\mathbb{T}^3} (u \otimes u) : \nabla u = 0$
for every smooth divergence-free periodic vector field $u$. -/
theorem integral_inner_outerVec3_torusSpatialGrad_eq_zero {u : Torus3 → Vec3}
    (hu : IsSmoothDivFree u) :
    ∫ z, ⟪outerVec3 (u z) (u z), torusSpatialGrad u z⟫_ℝ ∂μT = 0 := by
  let w : Torus3 → Vec3 := fun z ↦ ((1 / 2 : ℝ) * ‖u z‖ ^ 2) • u z
  have hnorm_sq : IsSmoothTorus (fun z ↦ ‖u z‖ ^ 2) := by
    rw [isSmoothTorus_iff]
    exact (contDiff_norm_sq ℝ).comp hu.1
  have hw_smooth : IsSmoothTorus w := by
    rw [isSmoothTorus_iff]
    exact (contDiff_const.mul hnorm_sq).smul hu.1
  have hhalf_sq : IsSmoothTorus (fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2) :=
    contDiff_const.mul hnorm_sq
  have hpw (z : Torus3) :
      torusDiv w z = ⟪outerVec3 (u z) (u z), torusSpatialGrad u z⟫_ℝ := by
    have hsq_eq : (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) =
        fun y ↦ ∑ k : Fin 3, (1 / 2 : ℝ) * (u y k * u y k) := by
      ext y
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    have hd_sq (i : Fin 3) :
        torusPartialDeriv i (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) z =
          ∑ k : Fin 3, u z k * torusPartialDeriv i (fun y ↦ u y k) z := by
      rw [hsq_eq]
      have hterm (k : Fin 3) :
          torusPartialDeriv i (fun y ↦ u y k * u y k) z =
            2 * (u z k * torusPartialDeriv i (fun y ↦ u y k) z) := by
        rw [torusPartialDeriv_mul (hu.1.coord k) (hu.1.coord k) i z]
        ring
      rw [torusPartialDeriv_def]
      have hd_each (k : Fin 3) :
          HasFDerivAt (fun h : Vec3 ↦ (1 / 2 : ℝ) * (u (z + toTorus3 h) k * u (z + toTorus3 h) k))
            ((1 / 2 : ℝ) • fderiv ℝ (fun h : Vec3 ↦ u (z + toTorus3 h) k * u (z + toTorus3 h) k) 0)
            0 := by
        have hdiff : DifferentiableAt ℝ
            (fun h : Vec3 ↦ u (z + toTorus3 h) k * u (z + toTorus3 h) k) 0 := by
          have hl : (fun h : Vec3 ↦ u (z + toTorus3 h) k * u (z + toTorus3 h) k) =
              fun h : Vec3 ↦ periodicLift (fun y ↦ u y k * u y k) (principalLift z + h) := by
            ext h; simp [periodicLift, map_add, toTorus3_principalLift]
          rw [hl]
          have hs := (hu.1.coord k).mul (hu.1.coord k)
          rw [isSmoothTorus_iff] at hs
          exact ((hs.differentiable (by simp)).differentiableAt).comp 0
            ((differentiableAt_const (principalLift z)).add differentiableAt_id)
        exact hdiff.hasFDerivAt.const_smul (1 / 2 : ℝ)
      rw [(HasFDerivAt.fun_sum fun k _ ↦ hd_each k).fderiv]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (1 / 2 : ℝ) * torusPartialDeriv i (fun y ↦ u y k * u y k) z = _
      rw [hterm k]; ring
    rw [torusDiv_def]
    have hterm_div (i : Fin 3) :
        torusPartialDeriv i (fun y ↦ w y i) z =
          (∑ k : Fin 3, u z k * torusPartialDeriv i (fun y ↦ u y k) z) * u z i +
            ((1 / 2 : ℝ) * ‖u z‖ ^ 2) * torusPartialDeriv i (fun y ↦ u y i) z := by
      have hw_i : (fun y ↦ w y i) =
          fun y ↦ ((1 / 2 : ℝ) * ‖u y‖ ^ 2) * u y i := by
        ext y; simp [w, smul_eq_mul]
      rw [hw_i, torusPartialDeriv_mul hhalf_sq (hu.1.coord i) i z, hd_sq i]
    simp_rw [hterm_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← torusDiv_def, hu.2 z,
      mul_zero, add_zero, Finset.sum_mul]
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [outerVec3_apply, torusSpatialGrad_apply, RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [← hpw]
  exact integral_torusDiv_eq_zero hw_smooth

/-! ### 3. Solenoidal Hilbert Spaces `H`, `V` and Sobolev/Besov Spaces -/

/-- Submodule of `Lp Vec3 2 μT` spanned by smooth periodic divergence-free fields. -/
def smoothDivFreeL2Submodule : Submodule ℝ (Lp Vec3 2 μT) :=
  Submodule.span ℝ
    {f : Lp Vec3 2 μT | ∃ u : Torus3 → Vec3, IsSmoothDivFree u ∧ (f : Torus3 → Vec3) =ᵐ[μT] u}

/-- Solenoidal Hilbert space $H = \overline{C^\infty_{\sigma}(\mathbb{T}^3)}^{L^2}$. -/
def divFreeHSubmodule : Submodule ℝ (Lp Vec3 2 μT) :=
  smoothDivFreeL2Submodule.topologicalClosure

/-- `divFreeHSubmodule` is complete as a closed subspace of $L^2(\mathbb{T}^3; \mathbb{R}^3)$. -/
scoped instance instCompleteSpace_divFreeHSubmodule : CompleteSpace divFreeHSubmodule :=
  smoothDivFreeL2Submodule.isClosed_topologicalClosure.completeSpace_coe

/-- Membership of a measurable field $u : \mathbb{T}^3 \to \mathbb{R}^3$ in $H$. -/
def MemDivFreeH (u : Torus3 → Vec3) : Prop :=
  ∃ f ∈ divFreeHSubmodule, (f : Torus3 → Vec3) =ᵐ[μT] u

/-- Characterization of `MemDivFreeH` via `MemLp` and `toLp`. -/
theorem memDivFreeH_iff {u : Torus3 → Vec3} :
    MemDivFreeH u ↔ ∃ hu : MemLp u 2 μT, hu.toLp u ∈ divFreeHSubmodule := by
  constructor
  · rintro ⟨f, hf, hfu⟩
    have hu : MemLp u 2 μT := (Lp.memLp f).ae_eq hfu
    refine ⟨hu, ?_⟩
    have heq : hu.toLp u = f := Lp.ext (hu.coeFn_toLp.trans hfu.symm)
    simpa [heq] using hf
  · rintro ⟨hu, hmem⟩
    exact ⟨hu.toLp u, hmem, hu.coeFn_toLp⟩

/-- Any `MemDivFreeH` field lies in $L^2(\mu_T)$. -/
theorem MemDivFreeH.memLp {u : Torus3 → Vec3} (hu : MemDivFreeH u) : MemLp u 2 μT :=
  (memDivFreeH_iff.1 hu).1

/-- Any smooth divergence-free vector field belongs to `MemDivFreeH`. -/
theorem IsSmoothDivFree.memDivFreeH {u : Torus3 → Vec3} (hu : IsSmoothDivFree u) :
    MemDivFreeH u := by
  have hm : MemLp u 2 μT := hu.1.memLp 2
  exact memDivFreeH_iff.2 ⟨hm, smoothDivFreeL2Submodule.le_topologicalClosure
    (Submodule.subset_span ⟨u, hu, hm.coeFn_toLp⟩)⟩

/-- Weak gradient predicate `HasTorusWeakGrad u G` on $\mathbb{T}^3$: $u, G \in L^1(\mu_T)$
and $\int u_i \partial_j \psi = -\int G_{i,j} \psi$
for all smooth $\psi : \mathbb{T}^3 \to \mathbb{R}$. -/
def HasTorusWeakGrad (u : Torus3 → Vec3) (G : Torus3 → Mat3) : Prop :=
  AEStronglyMeasurable u μT ∧
  AEStronglyMeasurable G μT ∧
  MemLp u 1 μT ∧
  MemLp G 1 μT ∧
  ∀ (ψ : Torus3 → ℝ) (i j : Fin 3), IsSmoothTorus ψ →
    ∫ z, u z i * torusPartialDeriv j ψ z ∂μT = - ∫ z, G z (i, j) * ψ z ∂μT

/-- Classical smooth fields satisfy `HasTorusWeakGrad u (torusSpatialGrad u)`. -/
theorem IsSmoothTorus.hasTorusWeakGrad {u : Torus3 → Vec3} (hu : IsSmoothTorus u) :
    HasTorusWeakGrad u (torusSpatialGrad u) := by
  have hgrad_smooth : IsSmoothTorus (torusSpatialGrad u) := by
    rw [isSmoothTorus_iff]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
    refine contDiff_pi.2 fun p ↦ (hu.coord p.1).partialDeriv p.2
  refine ⟨hu.continuous.aestronglyMeasurable, hgrad_smooth.continuous.aestronglyMeasurable,
    hu.memLp 1, hgrad_smooth.memLp 1, fun ψ i j hψ ↦ ?_⟩
  rw [integral_mul_torusPartialDeriv (hu.coord i) hψ j]
  simp [torusSpatialGrad_apply]

/-- Weak gradient selector on $\mathbb{T}^3$
(uniquely determined a.e. whenever `HasTorusWeakGrad` holds). -/
def torusWeakGrad (u : Torus3 → Vec3) : Torus3 → Mat3 :=
  @dite _ (∃ G : Torus3 → Mat3, HasTorusWeakGrad u G) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Membership in $W^{1,q}(\mathbb{T}^3)$ (`1 ≤ q ≤ ∞`). -/
def MemTorusW1p (q : ℝ≥0∞) (u : Torus3 → Vec3) : Prop :=
  MemLp u q μT ∧ ∃ G : Torus3 → Mat3, HasTorusWeakGrad u G ∧ MemLp G q μT

/-- Full $W^{1,q}(\mathbb{T}^3)$ norm `‖u‖_q + ‖∇u‖_q`. -/
def torusW1pNorm (q : ℝ≥0∞) (u : Torus3 → Vec3) : ℝ :=
  (eLpNorm u q μT).toReal + (eLpNorm (torusWeakGrad u) q μT).toReal

/-- Nonnegativity of `torusW1pNorm`. -/
theorem torusW1pNorm_nonneg (q : ℝ≥0∞) (u : Torus3 → Vec3) : 0 ≤ torusW1pNorm q u :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Periodic Sobolev space $W^{1,2}(\mathbb{T}^3; \mathbb{R}^3)$ equipped with Hilbert norm
$\|u\|_{1,2}^2 = \|u\|_2^2 + \|\nabla u\|_2^2$. -/
@[ext]
structure TorusW12 where
  /-- Underlying $L^2(\mu_T; \mathbb{R}^3)$ field. -/
  val : Lp Vec3 2 μT
  /-- Weak spatial gradient in $L^2(\mu_T; \mathrm{Mat}_3)$. -/
  grad : Lp Mat3 2 μT
  /-- Weak derivative compatibility on $\mathbb{T}^3$. -/
  hasWeakGrad : HasTorusWeakGrad (val : Torus3 → Vec3) (grad : Torus3 → Mat3)

/-- Nikol'skiĭ–Besov increment bound $\|u(\cdot + y) - u(\cdot)\|_q \le c \|y\|^\beta$. -/
def HasBesovBound (q : ℝ≥0∞) (β : ℝ) (u : Torus3 → Vec3) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ y : Vec3, eLpNorm (fun z ↦ u (z + toTorus3 y) - u z) q μT ≤
    ENNReal.ofReal (c * ‖y‖ ^ β)

/-- Membership in the Besov space $B^\beta_{q,\infty}(\mathbb{T}^3)$. -/
def MemTorusBesov (q : ℝ≥0∞) (β : ℝ) (u : Torus3 → Vec3) : Prop :=
  MemLp u q μT ∧ ∃ c : ℝ, HasBesovBound q β u c

/-- Besov seminorm
$[u]_{B^\beta_{q,\infty}} = \inf \{ c \ge 0 : \forall y, \|u(\cdot+y)-u(\cdot)\|_q
\le c |y|^\beta \}$. -/
def besovSeminorm (q : ℝ≥0∞) (β : ℝ) (u : Torus3 → Vec3) : ℝ :=
  sInf {c : ℝ | HasBesovBound q β u c}

/-- Full Besov norm $\|u\|_{B^\beta_{q,\infty}} = \|u\|_q + [u]_{B^\beta_{q,\infty}}$. -/
def torusBesovNorm (q : ℝ≥0∞) (β : ℝ) (u : Torus3 → Vec3) : ℝ :=
  (eLpNorm u q μT).toReal + besovSeminorm q β u

/-- Nonnegativity of `besovSeminorm`. -/
theorem besovSeminorm_nonneg (q : ℝ≥0∞) (β : ℝ) (u : Torus3 → Vec3) :
    0 ≤ besovSeminorm q β u := by
  by_cases hne : ({c : ℝ | HasBesovBound q β u c}).Nonempty
  · exact le_csInf hne fun c hc ↦ hc.1
  · rw [besovSeminorm, Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]

/-- Nonnegativity of `torusBesovNorm`. -/
theorem torusBesovNorm_nonneg (q : ℝ≥0∞) (β : ℝ) (u : Torus3 → Vec3) :
    0 ≤ torusBesovNorm q β u :=
  add_nonneg ENNReal.toReal_nonneg (besovSeminorm_nonneg q β u)

/-- The infimum constant `besovSeminorm q β u` realizes `HasBesovBound`
whenever `MemTorusBesov` holds. -/
theorem MemTorusBesov.hasBesovBound {q : ℝ≥0∞} {β : ℝ} {u : Torus3 → Vec3}
    (hu : MemTorusBesov q β u) : HasBesovBound q β u (besovSeminorm q β u) := by
  refine ⟨besovSeminorm_nonneg q β u, fun y ↦ ?_⟩
  let S : Set ℝ := {c : ℝ | HasBesovBound q β u c}
  obtain ⟨c₀, hc₀⟩ := hu.2
  have hS_ne : S.Nonempty := ⟨c₀, hc₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun c hc ↦ hc.1⟩
  have hle (c : ℝ) (hc : c ∈ S) :
      eLpNorm (fun z ↦ u (z + toTorus3 y) - u z) q μT ≤ ENNReal.ofReal (c * ‖y‖ ^ β) := hc.2 y
  by_cases hy0 : ‖y‖ ^ β = 0
  · simpa [hy0] using hle c₀ hc₀
  · have hy_pos : 0 < ‖y‖ ^ β :=
      lt_of_le_of_ne (Real.rpow_nonneg (norm_nonneg y) β) (Ne.symm hy0)
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨c, hcS, hc_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right (sInf S) (div_pos (NNReal.coe_pos.2 hδ) hy_pos))
    calc eLpNorm (fun z ↦ u (z + toTorus3 y) - u z) q μT
        ≤ ENNReal.ofReal (c * ‖y‖ ^ β) := hle c hcS
      _ ≤ ENNReal.ofReal ((besovSeminorm q β u + δ / (‖y‖ ^ β)) * ‖y‖ ^ β) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc_lt.le hy_pos.le)
      _ = ENNReal.ofReal (besovSeminorm q β u * ‖y‖ ^ β + (δ : ℝ)) := by
          have hne : ‖y‖ ^ β ≠ 0 := hy0
          congr 1; field_simp [hne]
      _ ≤ ENNReal.ofReal (besovSeminorm q β u * ‖y‖ ^ β) + (δ : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_add_le

/-! ### 4. Space-Time Function Spaces and Weak PDE Solutions -/

/-- Test function space
$\mathcal{D}_T = \{ \phi \in C^\infty_0([0, T) \times \mathbb{T}^3) : \mathrm{div}\,\phi = 0 \}$. -/
def IsTestFieldT (T : ℝ) (φ : ℝ → Torus3 → Vec3) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × Vec3 ↦ φ p.1 (toTorus3 p.2)) ∧
  (∃ T' : ℝ, T' < T ∧ ∀ t : ℝ, T' ≤ t → ∀ z : Torus3, φ t z = 0) ∧
  (∀ t : ℝ, ∀ z : Torus3, torusDiv (φ t) z = 0)

/-- Weak solution to the 3D space-periodic Euler equations (`def:Euler-weak-solution`). -/
def IsWeakEulerSolution (T : ℝ) (v₀ : Torus3 → Vec3) (v : ℝ → Torus3 → Vec3) : Prop :=
  MemDivFreeH v₀ ∧
  AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
  (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
    MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT ≤ C) ∧
  ∀ φ : ℝ → Torus3 → Vec3, IsTestFieldT T φ →
    ∫ t in Set.Ioo 0 T, ∫ z,
      (⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
        ⟪outerVec3 (v t z) (v t z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
      - ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT

/-- Global energy conservation
$\frac{1}{2}\|v(t)\|_2^2 = \frac{1}{2}\|v_0\|_2^2$ (a.e. $t \in (0,T)$). -/
def ConservesKineticEnergy (T : ℝ) (v₀ : Torus3 → Vec3) (v : ℝ → Torus3 → Vec3) : Prop :=
  ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
    ∫ z, ‖v t z‖ ^ 2 ∂μT = ∫ z, ‖v₀ z‖ ^ 2 ∂μT

/-- Pointwise-in-time energy conservation on $[0, T]$ for weakly continuous solutions. -/
def ConservesKineticEnergyEverywhere (T : ℝ) (v₀ : Torus3 → Vec3) (v : ℝ → Torus3 → Vec3) : Prop :=
  ∀ t ∈ Set.Icc 0 T, MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT = ∫ z, ‖v₀ z‖ ^ 2 ∂μT

/-- Space-time Besov regularity $L^p(0, T; B^\beta_{q,\infty}(\mathbb{T}^3))$. -/
def MemSpaceTimeBesov (T : ℝ) (p q : ℝ≥0∞) (β : ℝ) (v : ℝ → Torus3 → Vec3) : Prop :=
  AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemTorusBesov q β (v t)) ∧
  MemLp (fun t ↦ torusBesovNorm q β (v t)) p (volume.restrict (Set.Ioo 0 T))

/-- Space-time Besov norm $\|v\|_{L^p(0,T; B^\beta_{q,\infty})}$. -/
def spaceTimeBesovNorm (T : ℝ) (p q : ℝ≥0∞) (β : ℝ) (v : ℝ → Torus3 → Vec3) : ℝ :=
  (eLpNorm (fun t ↦ torusBesovNorm q β (v t)) p (volume.restrict (Set.Ioo 0 T))).toReal

/-- Space-time Sobolev regularity $L^r(0, T; W^{1,q}(\mathbb{T}^3))$. -/
def MemSpaceTimeW1p (T : ℝ) (r q : ℝ≥0∞) (v : ℝ → Torus3 → Vec3) : Prop :=
  AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemTorusW1p q (v t)) ∧
  MemLp (fun t ↦ torusW1pNorm q (v t)) r (volume.restrict (Set.Ioo 0 T))

/-- Space-time Sobolev norm $\|v\|_{L^r(0,T; W^{1,q})}$. -/
def spaceTimeW1pNorm (T : ℝ) (r q : ℝ≥0∞) (v : ℝ → Torus3 → Vec3) : ℝ :=
  (eLpNorm (fun t ↦ torusW1pNorm q (v t)) r (volume.restrict (Set.Ioo 0 T))).toReal

/-- Space-periodic Leray–Hopf weak solution
to the 3D Navier–Stokes equations (`def:LH-weak-solution`). -/
def IsLerayHopfWeakSolution (T ν : ℝ) (v₀ : Torus3 → Vec3) (v : ℝ → Torus3 → Vec3) : Prop :=
  MemDivFreeH v₀ ∧
  AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
  (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
    MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT ≤ C) ∧
  (∃ G : ℝ → Torus3 → Mat3,
    AEStronglyMeasurable (Function.uncurry G) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      HasTorusWeakGrad (v t) (G t) ∧ MemLp (G t) 2 μT) ∧
    IntegrableOn (fun t ↦ ∫ z, ‖G t z‖ ^ 2 ∂μT) (Set.Ioo 0 T) volume ∧
    (∀ φ : ℝ → Torus3 → Vec3, IsTestFieldT T φ →
      ∫ t in Set.Ioo 0 T, ∫ z,
        (⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ -
          ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ +
          ⟪outerVec3 (v t z) (v t z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
        - ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT) ∧
    (∀ t ∈ Set.Icc 0 T, MemDivFreeH (v t) ∧
      (1 / 2 : ℝ) * (∫ z, ‖v t z‖ ^ 2 ∂μT) +
          ν * ∫ τ in Set.Ioo 0 t, (∫ z, ‖G τ z‖ ^ 2 ∂μT) ≤
        (1 / 2 : ℝ) * (∫ z, ‖v₀ z‖ ^ 2 ∂μT))) ∧
  Tendsto (fun t ↦ ∫ z, ‖v t z - v₀ z‖ ^ 2 ∂μT) (𝓝[>] 0) (𝓝 0)

/-! ### 5. Non-Trivial Oscillating Shear Flow Carrier -/

/-- Stationary periodic shear velocity field $w(x) = (0, \sin(x_0), 0)$ on $\mathbb{T}^3$. -/
def shearVec3 (z : Torus3) : Vec3 :=
  WithLp.toLp 2 ![0, (UnitAddTorus.mFourier ![1, 0, 0] z).im, 0]

/-- Exponentially decaying viscous shear flow $v^\nu(t, x) = e^{-\nu t}(0, \sin(x_0), 0)$. -/
def shearFlowDecay (ν t : ℝ) (z : Torus3) : Vec3 :=
  Real.exp (-ν * t) • shearVec3 z

/-- Explicit lift of `shearVec3` to Euclidean space $\mathbb{R}^3$. -/
theorem periodicLift_shearVec3 (x : Vec3) :
    periodicLift shearVec3 x = WithLp.toLp 2 ![0, Real.sin (x 0), 0] := by
  ext i
  rw [periodicLift_apply, shearVec3]
  fin_cases i
  · rfl
  · change (UnitAddTorus.mFourier ![1, 0, 0] (toTorus3 x)).im = Real.sin (x 0)
    have hto : toTorus3 x = fun j : Fin 3 ↦ ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle) := rfl
    rw [hto, TauCeti.UnitAddTorus.mFourier_coe_apply]
    have hsum : (∑ i : Fin 3, ((![1, 0, 0] i : ℤ) : ℂ) * ((x i / (2 * Real.pi) : ℝ) : ℂ)) =
        ((x 0 / (2 * Real.pi) : ℝ) : ℂ) := by
      simp [Fin.sum_univ_three]
    rw [hsum]
    have harg : (2 * ↑Real.pi * Complex.I * ((x 0 / (2 * Real.pi) : ℝ) : ℂ)) =
        (x 0 : ℂ) * Complex.I := by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    rw [harg, Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re]
  · rfl

/-- `shearVec3` is smooth and divergence-free on $\mathbb{T}^3$. -/
theorem isSmoothDivFree_shearVec3 : IsSmoothDivFree shearVec3 := by
  have hsm : IsSmoothTorus shearVec3 := by
    rw [isSmoothTorus_iff]
    have hfn : periodicLift shearVec3 = fun x : Vec3 ↦ WithLp.toLp 2 ![0, Real.sin (x 0), 0] :=
      funext periodicLift_shearVec3
    rw [hfn]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
    refine contDiff_pi.2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · let p0 : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
      change ContDiff ℝ ∞ fun x : Vec3 ↦ Real.sin (p0 x)
      exact Real.contDiff_sin.comp p0.contDiff
    · exact contDiff_const
  refine ⟨hsm, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = z := ⟨principalLift z, toTorus3_principalLift z⟩
  rw [torusDiv_def, Fin.sum_univ_three]
  have hp0 : torusPartialDeriv 0 (fun w ↦ shearVec3 w 0) (toTorus3 x) = 0 := by
    rw [torusPartialDeriv_periodicLift]
    have hc : periodicLift (fun w ↦ shearVec3 w 0) = 0 := by
      ext y; change (periodicLift shearVec3 y) 0 = 0; rw [periodicLift_shearVec3]; rfl
    rw [hc]; simp
  have hp1 : torusPartialDeriv 1 (fun w ↦ shearVec3 w 1) (toTorus3 x) = 0 := by
    rw [torusPartialDeriv_periodicLift]
    have hc : periodicLift (fun w ↦ shearVec3 w 1) = fun y ↦ Real.sin (y 0) := by
      ext y; change (periodicLift shearVec3 y) 1 = _; rw [periodicLift_shearVec3]; rfl
    rw [hc]
    have hd : HasFDerivAt (Real.sin ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) 0))
        ((Real.cos (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
      (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    change (fderiv ℝ (Real.sin ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) 0)) x)
        (EuclideanSpace.single 1 1) = 0
    rw [hd.fderiv]
    simp
  have hp2 : torusPartialDeriv 2 (fun w ↦ shearVec3 w 2) (toTorus3 x) = 0 := by
    rw [torusPartialDeriv_periodicLift]
    have hc : periodicLift (fun w ↦ shearVec3 w 2) = 0 := by
      ext y; change (periodicLift shearVec3 y) 2 = 0; rw [periodicLift_shearVec3]; rfl
    rw [hc]; simp
  linarith

/-! ### 6. Unfolding and Projection API for Function Spaces and Weak Solutions -/

/-- Definitional unfolding of `smoothDivFreeL2Submodule`. -/
theorem smoothDivFreeL2Submodule_def :
    smoothDivFreeL2Submodule = Submodule.span ℝ
      {f : Lp Vec3 2 μT |
        ∃ u : Torus3 → Vec3, IsSmoothDivFree u ∧ (f : Torus3 → Vec3) =ᵐ[μT] u} := by
  rfl

/-- Definitional unfolding of `divFreeHSubmodule`. -/
theorem divFreeHSubmodule_def : divFreeHSubmodule = smoothDivFreeL2Submodule.topologicalClosure :=
  by rfl

/-- Characterization of `HasTorusWeakGrad`. -/
theorem hasTorusWeakGrad_iff {u : Torus3 → Vec3} {G : Torus3 → Mat3} :
    HasTorusWeakGrad u G ↔
      AEStronglyMeasurable u μT ∧
      AEStronglyMeasurable G μT ∧
      MemLp u 1 μT ∧
      MemLp G 1 μT ∧
      ∀ (ψ : Torus3 → ℝ) (i j : Fin 3), IsSmoothTorus ψ →
        ∫ z, u z i * torusPartialDeriv j ψ z ∂μT = - ∫ z, G z (i, j) * ψ z ∂μT := by rfl

namespace HasTorusWeakGrad

theorem aestronglyMeasurable_left {u : Torus3 → Vec3} {G : Torus3 → Mat3}
    (h : HasTorusWeakGrad u G) : AEStronglyMeasurable u μT := h.1

theorem aestronglyMeasurable_right {u : Torus3 → Vec3} {G : Torus3 → Mat3}
    (h : HasTorusWeakGrad u G) : AEStronglyMeasurable G μT := h.2.1

theorem memLp_left {u : Torus3 → Vec3} {G : Torus3 → Mat3}
    (h : HasTorusWeakGrad u G) : MemLp u 1 μT := h.2.2.1

theorem memLp_right {u : Torus3 → Vec3} {G : Torus3 → Mat3}
    (h : HasTorusWeakGrad u G) : MemLp G 1 μT := h.2.2.2.1

theorem ibp {u : Torus3 → Vec3} {G : Torus3 → Mat3} (h : HasTorusWeakGrad u G)
    (ψ : Torus3 → ℝ) (i j : Fin 3) (hψ : IsSmoothTorus ψ) :
    ∫ z, u z i * torusPartialDeriv j ψ z ∂μT = - ∫ z, G z (i, j) * ψ z ∂μT :=
  h.2.2.2.2 ψ i j hψ

end HasTorusWeakGrad

/-- Definitional unfolding of `torusWeakGrad`. -/
theorem torusWeakGrad_def (u : Torus3 → Vec3) :
    torusWeakGrad u =
      @dite _ (∃ G : Torus3 → Mat3, HasTorusWeakGrad u G) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- When `HasTorusWeakGrad u G` holds, `torusWeakGrad u` satisfies `HasTorusWeakGrad u`. -/
theorem hasTorusWeakGrad_torusWeakGrad {u : Torus3 → Vec3} {G : Torus3 → Mat3}
    (hG : HasTorusWeakGrad u G) : HasTorusWeakGrad u (torusWeakGrad u) := by
  have hex : ∃ G₀ : Torus3 → Mat3, HasTorusWeakGrad u G₀ := ⟨G, hG⟩
  rw [torusWeakGrad_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Characterization of `MemTorusW1p`. -/
theorem memTorusW1p_iff {q : ℝ≥0∞} {u : Torus3 → Vec3} :
    MemTorusW1p q u ↔ MemLp u q μT ∧ ∃ G : Torus3 → Mat3, HasTorusWeakGrad u G ∧ MemLp G q μT := by
  rfl

/-- Definitional unfolding of `torusW1pNorm`. -/
theorem torusW1pNorm_def (q : ℝ≥0∞) (u : Torus3 → Vec3) :
    torusW1pNorm q u = (eLpNorm u q μT).toReal + (eLpNorm (torusWeakGrad u) q μT).toReal := by
  rfl

/-- Characterization of `HasBesovBound`. -/
theorem hasBesovBound_iff {q : ℝ≥0∞} {β : ℝ} {u : Torus3 → Vec3} {c : ℝ} :
    HasBesovBound q β u c ↔
      0 ≤ c ∧ ∀ y : Vec3, eLpNorm (fun z ↦ u (z + toTorus3 y) - u z) q μT ≤
        ENNReal.ofReal (c * ‖y‖ ^ β) := by rfl

/-- Characterization of `MemTorusBesov`. -/
theorem memTorusBesov_iff {q : ℝ≥0∞} {β : ℝ} {u : Torus3 → Vec3} :
    MemTorusBesov q β u ↔ MemLp u q μT ∧ ∃ c : ℝ, HasBesovBound q β u c := by rfl

/-- Definitional unfolding of `besovSeminorm`. -/
theorem besovSeminorm_def (q : ℝ≥0∞) (β : ℝ) (u : Torus3 → Vec3) :
    besovSeminorm q β u = sInf {c : ℝ | HasBesovBound q β u c} := by rfl

/-- Definitional unfolding of `torusBesovNorm`. -/
theorem torusBesovNorm_def (q : ℝ≥0∞) (β : ℝ) (u : Torus3 → Vec3) :
    torusBesovNorm q β u = (eLpNorm u q μT).toReal + besovSeminorm q β u := by rfl

/-- Characterization of `IsTestFieldT`. -/
theorem isTestFieldT_iff {T : ℝ} {φ : ℝ → Torus3 → Vec3} :
    IsTestFieldT T φ ↔
      ContDiff ℝ ∞ (fun p : ℝ × Vec3 ↦ φ p.1 (toTorus3 p.2)) ∧
      (∃ T' : ℝ, T' < T ∧ ∀ t : ℝ, T' ≤ t → ∀ z : Torus3, φ t z = 0) ∧
      (∀ t : ℝ, ∀ z : Torus3, torusDiv (φ t) z = 0) := by rfl

/-- Characterization of `IsWeakEulerSolution`. -/
theorem isWeakEulerSolution_iff {T : ℝ} {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3} :
    IsWeakEulerSolution T v₀ v ↔
      MemDivFreeH v₀ ∧
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT ≤ C) ∧
      ∀ φ : ℝ → Torus3 → Vec3, IsTestFieldT T φ →
        ∫ t in Set.Ioo 0 T, ∫ z,
          (⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
            ⟪outerVec3 (v t z) (v t z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
          - ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT := by rfl

/-- Characterization of `ConservesKineticEnergy`. -/
theorem conservesKineticEnergy_iff {T : ℝ} {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3} :
    ConservesKineticEnergy T v₀ v ↔
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫ z, ‖v t z‖ ^ 2 ∂μT = ∫ z, ‖v₀ z‖ ^ 2 ∂μT := by rfl

/-- Characterization of `ConservesKineticEnergyEverywhere`. -/
theorem conservesKineticEnergyEverywhere_iff {T : ℝ} {v₀ : Torus3 → Vec3}
    {v : ℝ → Torus3 → Vec3} :
    ConservesKineticEnergyEverywhere T v₀ v ↔
      ∀ t ∈ Set.Icc 0 T, MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT = ∫ z, ‖v₀ z‖ ^ 2 ∂μT := by
  rfl

/-- Characterization of `MemSpaceTimeBesov`. -/
theorem memSpaceTimeBesov_iff {T : ℝ} {p q : ℝ≥0∞} {β : ℝ} {v : ℝ → Torus3 → Vec3} :
    MemSpaceTimeBesov T p q β v ↔
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemTorusBesov q β (v t)) ∧
      MemLp (fun t ↦ torusBesovNorm q β (v t)) p (volume.restrict (Set.Ioo 0 T)) := by rfl

/-- Definitional unfolding of `spaceTimeBesovNorm`. -/
theorem spaceTimeBesovNorm_def (T : ℝ) (p q : ℝ≥0∞) (β : ℝ) (v : ℝ → Torus3 → Vec3) :
    spaceTimeBesovNorm T p q β v =
      (eLpNorm (fun t ↦ torusBesovNorm q β (v t)) p (volume.restrict (Set.Ioo 0 T))).toReal := by
  rfl

/-- Characterization of `MemSpaceTimeW1p`. -/
theorem memSpaceTimeW1p_iff {T : ℝ} {r q : ℝ≥0∞} {v : ℝ → Torus3 → Vec3} :
    MemSpaceTimeW1p T r q v ↔
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemTorusW1p q (v t)) ∧
      MemLp (fun t ↦ torusW1pNorm q (v t)) r (volume.restrict (Set.Ioo 0 T)) := by rfl

/-- Definitional unfolding of `spaceTimeW1pNorm`. -/
theorem spaceTimeW1pNorm_def (T : ℝ) (r q : ℝ≥0∞) (v : ℝ → Torus3 → Vec3) :
    spaceTimeW1pNorm T r q v =
      (eLpNorm (fun t ↦ torusW1pNorm q (v t)) r (volume.restrict (Set.Ioo 0 T))).toReal := by rfl

/-- Characterization of `IsLerayHopfWeakSolution`. -/
theorem isLerayHopfWeakSolution_iff {T ν : ℝ} {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3} :
    IsLerayHopfWeakSolution T ν v₀ v ↔
      MemDivFreeH v₀ ∧
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT ≤ C) ∧
      (∃ G : ℝ → Torus3 → Mat3,
        AEStronglyMeasurable (Function.uncurry G) ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          HasTorusWeakGrad (v t) (G t) ∧ MemLp (G t) 2 μT) ∧
        IntegrableOn (fun t ↦ ∫ z, ‖G t z‖ ^ 2 ∂μT) (Set.Ioo 0 T) volume ∧
        (∀ φ : ℝ → Torus3 → Vec3, IsTestFieldT T φ →
          ∫ t in Set.Ioo 0 T, ∫ z,
            (⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ -
              ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ +
              ⟪outerVec3 (v t z) (v t z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
            - ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT) ∧
        (∀ t ∈ Set.Icc 0 T, MemDivFreeH (v t) ∧
          (1 / 2 : ℝ) * (∫ z, ‖v t z‖ ^ 2 ∂μT) +
              ν * ∫ τ in Set.Ioo 0 t, (∫ z, ‖G τ z‖ ^ 2 ∂μT) ≤
            (1 / 2 : ℝ) * (∫ z, ‖v₀ z‖ ^ 2 ∂μT))) ∧
      Tendsto (fun t ↦ ∫ z, ‖v t z - v₀ z‖ ^ 2 ∂μT) (𝓝[>] 0) (𝓝 0) := by rfl

/-- Pointwise evaluation of `shearFlowDecay`. -/
theorem shearFlowDecay_apply (ν t : ℝ) (z : Torus3) :
    shearFlowDecay ν t z = Real.exp (-ν * t) • shearVec3 z := by rfl

end Papers.arxiv_2307_04410

end
