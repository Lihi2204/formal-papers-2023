module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2305_13251.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_2305_13251.FirstOrderNecessary

/-!
# Section 3.2: Second-Order Counterexamples for Distances on `ℝ`

Formalization of the Section 3.2 counterexamples (`euclidDist`, `arctanDist`, `arctanUpper`) of
`arXiv:2305.13251v1` (`DR.tex` lines 1375–1438) under standard Lean axioms:

- `euclidDist` (`d(x, y) = |x - y|`): continuous on `ℝ²` and `C²` (hence twice differentiable)
  on `upperHalfPlane`, yet both `∂₁⁻(∂₁⁺ d)(x, x)` and `∂₁⁺(∂₁⁻ d)(x, x)` diverge to `-∞`,
  refuting the Section 3.2 theorem and Remark L1437 (both under `ContDiffOn ℝ 2` and literal
  twice differentiability of `d|_X`).
- `arctanDist` (`d(x, y) = |arctan y - arctan x|`) and `arctanUpper`: continuous on `ℝ²` and `C²`
  on `upperHalfPlane`, yet `∂₁₂(d|_X)(1, 1) = 0 < 1 / 2 = ∂₁₁(d|_X)(1, 2)`, refuting Remark L1437.
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology

private lemma twiceDiffOn_upperHalfPlane_of_contDiffOn {d : ℝ × ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d upperHalfPlane) :
    DifferentiableOn ℝ d upperHalfPlane ∧
      DifferentiableOn ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane :=
  ⟨hd.differentiableOn (by decide),
    (hd.fderivWithin (m := 1) uniqueDiffOn_upperHalfPlane (by norm_num)).differentiableOn
      (by decide)⟩

/-! ### Euclidean metric counterexample (`∂₁⁻(∂₁⁺ d)(x, x)` and `∂₁⁺(∂₁⁻ d)(x, x)`) -/

/-- The standard Euclidean distance `d(x, y) = |x - y|` on `ℝ`. -/
def euclidDist (p : ℝ × ℝ) : ℝ := |p.1 - p.2|

/-- Unapplied formula for `euclidDist`. -/
theorem euclidDist_def : euclidDist = fun p : ℝ × ℝ ↦ |p.1 - p.2| := by rfl

/-- Evaluation formula for `euclidDist`. -/
@[simp]
theorem euclidDist_apply (p : ℝ × ℝ) : euclidDist p = |p.1 - p.2| := by rfl

/-- `euclidDist` is a metric on `ℝ`. -/
theorem isDistance_euclidDist : IsDistance euclidDist := by
  simpa [euclidDist_def] using isDistance_abs_sub_of_injective Function.injective_id

/-- `euclidDist` is continuous on `ℝ × ℝ`. -/
theorem continuous_euclidDist : Continuous euclidDist := by
  rw [euclidDist_def]
  exact continuous_abs.comp (continuous_fst.sub continuous_snd)

/-- `euclidDist` is `C²` on `upperHalfPlane`, where it equals `(x, y) ↦ y - x`. -/
theorem contDiffOn_upperHalfPlane_euclidDist : ContDiffOn ℝ 2 euclidDist upperHalfPlane := by
  refine (contDiff_snd.sub contDiff_fst : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 - p.1)).contDiffOn.congr
    fun p hp ↦ ?_
  rw [mem_upperHalfPlane] at hp
  rw [euclidDist_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hp)]

private lemma rightDirDeriv_euclidDist_fst {x y dx L : ℝ}
    (hlin : ∀ᶠ h : ℝ in 𝓝[>] 0, |(x + h * dx) - y| - |x - y| = h * L) :
    rightDirDeriv euclidDist (x, y) (dx, 0) = L := by
  refine HasRightDirDerivAt.rightDirDeriv_eq ?_
  rw [hasRightDirDerivAt_iff]
  refine Tendsto.congr' (EventuallyEq.symm ?_) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, hlin] with h (hh : 0 < h) hlin'
  have hpt : (x, y) + h • (dx, (0 : ℝ)) = (x + h * dx, y) := by ext <;> simp
  rw [hpt, euclidDist_apply, euclidDist_apply, hlin', mul_div_cancel_left₀ L hh.ne']

private lemma partial1Pos_euclidDist_of_lt {x y : ℝ} (hxy : x < y) :
    partial1Pos euclidDist (x, y) = -1 := by
  rw [partial1Pos_apply]
  refine rightDirDeriv_euclidDist_fst ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hxy)] with h hh
  rw [abs_sub_comm (x + h * 1) y, abs_sub_comm x y,
    abs_of_nonneg (by linarith [hh.2]), abs_of_nonneg (by linarith)]
  ring

private lemma partial1Pos_euclidDist_of_ge {x y : ℝ} (hyx : y ≤ x) :
    partial1Pos euclidDist (x, y) = 1 := by
  rw [partial1Pos_apply]
  refine rightDirDeriv_euclidDist_fst ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.2 hyx)]
  ring

/-- For `euclidDist`, the difference quotient defining `∂₁⁻(∂₁⁺ d)(x, x)` diverges to `-∞`. -/
theorem tendsto_partial1Pos_slope_euclidDist_atBot (x : ℝ) :
    Tendsto
      (fun h : ℝ ↦ (partial1Pos euclidDist (x - h, x) - partial1Pos euclidDist (x, x)) / h)
      (𝓝[>] 0) atBot := by
  refine Tendsto.congr' (EventuallyEq.symm ?_)
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [partial1Pos_euclidDist_of_lt (by linarith), partial1Pos_euclidDist_of_ge le_rfl]
  ring

/-- For `euclidDist`, `∂₁⁻(∂₁⁺ euclidDist)(x, x)` does not exist in `ℝ`. -/
theorem not_exists_hasRightDirDerivAt_partial1Pos_euclidDist (x : ℝ) :
    ¬ ∃ L : ℝ, HasRightDirDerivAt (partial1Pos euclidDist) (x, x) (-1, 0) L := by
  rintro ⟨L, hL⟩
  have hslope : Tendsto
      (fun h : ℝ ↦ (partial1Pos euclidDist (x - h, x) - partial1Pos euclidDist (x, x)) / h)
      (𝓝[>] 0) (𝓝 L) := by
    refine ((hasRightDirDerivAt_iff _ _ _ _).1 hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    have hpt : (x, x) + h • (-1, 0) = (x - h, x) := by ext <;> simp [sub_eq_add_neg]
    rw [hpt]
  exact not_tendsto_atBot_of_tendsto_nhds hslope (tendsto_partial1Pos_slope_euclidDist_atBot x)

/-- Disproof of the implicit existence claim in the Section 3.2 theorem:
`∂₁⁻(∂₁⁺ d)(x, x)` need not exist even when `d` is continuous and `C²` on `X`. -/
theorem not_forall_exists_hasRightDirDerivAt_partial1Pos :
    ¬ ∀ d : ℝ × ℝ → ℝ, IsDistance d → Continuous d → ContDiffOn ℝ 2 d upperHalfPlane →
      ∀ x : ℝ, ∃ L : ℝ, HasRightDirDerivAt (partial1Pos d) (x, x) (-1, 0) L := by
  intro h
  exact not_exists_hasRightDirDerivAt_partial1Pos_euclidDist 0
    (h euclidDist isDistance_euclidDist continuous_euclidDist
      contDiffOn_upperHalfPlane_euclidDist 0)

/-- Weakened-regularity disproof of the implicit existence claim in the Section 3.2 theorem:
`∂₁⁻(∂₁⁺ d)(x, x)` need not exist even when `d` is continuous and `d|_X` is literally twice
differentiable. -/
theorem not_forall_exists_hasRightDirDerivAt_partial1Pos_of_twiceDiff :
    ¬ ∀ d : ℝ × ℝ → ℝ, IsDistance d → Continuous d →
      (DifferentiableOn ℝ d upperHalfPlane ∧
        DifferentiableOn ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane) →
      ∀ x : ℝ, ∃ L : ℝ, HasRightDirDerivAt (partial1Pos d) (x, x) (-1, 0) L := by
  intro h
  exact not_exists_hasRightDirDerivAt_partial1Pos_euclidDist 0
    (h euclidDist isDistance_euclidDist continuous_euclidDist
      (twiceDiffOn_upperHalfPlane_of_contDiffOn contDiffOn_upperHalfPlane_euclidDist) 0)

private lemma partial1Neg_euclidDist_of_gt {x y : ℝ} (hyx : y < x) :
    partial1Neg euclidDist (x, y) = -1 := by
  rw [partial1Neg_apply]
  refine rightDirDeriv_euclidDist_fst ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hyx)] with h hh
  rw [abs_of_nonneg (by linarith [hh.2]), abs_of_nonneg (by linarith)]
  ring

private lemma partial1Neg_euclidDist_of_le {x y : ℝ} (hxy : x ≤ y) :
    partial1Neg euclidDist (x, y) = 1 := by
  rw [partial1Neg_apply]
  refine rightDirDeriv_euclidDist_fst ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [abs_sub_comm (x + h * -1) y, abs_sub_comm x y,
    abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.2 hxy)]
  ring

/-- For `euclidDist`, the difference quotient defining `∂₁⁺(∂₁⁻ d)(x, x)` diverges to `-∞`. -/
theorem tendsto_partial1Neg_slope_euclidDist_atBot (x : ℝ) :
    Tendsto
      (fun h : ℝ ↦ (partial1Neg euclidDist (x + h, x) - partial1Neg euclidDist (x, x)) / h)
      (𝓝[>] 0) atBot := by
  refine Tendsto.congr' (EventuallyEq.symm ?_)
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [partial1Neg_euclidDist_of_gt (by linarith), partial1Neg_euclidDist_of_le le_rfl]
  ring

/-- For `euclidDist`, `∂₁⁺(∂₁⁻ euclidDist)(x, x)` does not exist in `ℝ`. -/
theorem not_exists_hasRightDirDerivAt_partial1Neg_euclidDist (x : ℝ) :
    ¬ ∃ L : ℝ, HasRightDirDerivAt (partial1Neg euclidDist) (x, x) (1, 0) L := by
  rintro ⟨L, hL⟩
  have hslope : Tendsto
      (fun h : ℝ ↦ (partial1Neg euclidDist (x + h, x) - partial1Neg euclidDist (x, x)) / h)
      (𝓝[>] 0) (𝓝 L) := by
    refine ((hasRightDirDerivAt_iff _ _ _ _).1 hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    have hpt : (x, x) + h • (1, 0) = (x + h, x) := by ext <;> simp
    rw [hpt]
  exact not_tendsto_atBot_of_tendsto_nhds hslope (tendsto_partial1Neg_slope_euclidDist_atBot x)

/-- Disproof of the implicit existence claim in Remark L1437:
`∂₁⁺(∂₁⁻ d)(x, x)` need not exist even when `d` is continuous and `C²` on `X`. -/
theorem not_forall_exists_hasRightDirDerivAt_partial1Neg :
    ¬ ∀ d : ℝ × ℝ → ℝ, IsDistance d → Continuous d → ContDiffOn ℝ 2 d upperHalfPlane →
      ∀ x : ℝ, ∃ L : ℝ, HasRightDirDerivAt (partial1Neg d) (x, x) (1, 0) L := by
  intro h
  exact not_exists_hasRightDirDerivAt_partial1Neg_euclidDist 0
    (h euclidDist isDistance_euclidDist continuous_euclidDist
      contDiffOn_upperHalfPlane_euclidDist 0)

/-- Weakened-regularity disproof of the implicit existence claim in Remark L1437:
`∂₁⁺(∂₁⁻ d)(x, x)` need not exist even when `d` is continuous and `d|_X` is literally twice
differentiable. -/
theorem not_forall_exists_hasRightDirDerivAt_partial1Neg_of_twiceDiff :
    ¬ ∀ d : ℝ × ℝ → ℝ, IsDistance d → Continuous d →
      (DifferentiableOn ℝ d upperHalfPlane ∧
        DifferentiableOn ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane) →
      ∀ x : ℝ, ∃ L : ℝ, HasRightDirDerivAt (partial1Neg d) (x, x) (1, 0) L := by
  intro h
  exact not_exists_hasRightDirDerivAt_partial1Neg_euclidDist 0
    (h euclidDist isDistance_euclidDist continuous_euclidDist
      (twiceDiffOn_upperHalfPlane_of_contDiffOn contDiffOn_upperHalfPlane_euclidDist) 0)

/-! ### Arctangent metric counterexample (`∂₁₁ d|_X(x, y) ≤ ∂₁₂ d|_X(x, x)`) -/

/-- The arctangent metric `d(x, y) = |arctan y - arctan x|` on `ℝ`. -/
noncomputable def arctanDist (p : ℝ × ℝ) : ℝ := |Real.arctan p.2 - Real.arctan p.1|

/-- The smooth upper-half-plane representative `arctan y - arctan x` of `arctanDist`. -/
noncomputable def arctanUpper (p : ℝ × ℝ) : ℝ := Real.arctan p.2 - Real.arctan p.1

/-- Unapplied formula for `arctanDist`. -/
theorem arctanDist_def :
    arctanDist = fun p : ℝ × ℝ ↦ |Real.arctan p.2 - Real.arctan p.1| := by rfl

/-- Evaluation formula for `arctanDist`. -/
@[simp]
theorem arctanDist_apply (p : ℝ × ℝ) :
    arctanDist p = |Real.arctan p.2 - Real.arctan p.1| := by rfl

/-- Unapplied formula for `arctanUpper`. -/
theorem arctanUpper_def :
    arctanUpper = fun p : ℝ × ℝ ↦ Real.arctan p.2 - Real.arctan p.1 := by rfl

/-- Evaluation formula for `arctanUpper`. -/
@[simp]
theorem arctanUpper_apply (p : ℝ × ℝ) :
    arctanUpper p = Real.arctan p.2 - Real.arctan p.1 := by rfl

/-- `arctanDist` is a metric on `ℝ`. -/
theorem isDistance_arctanDist : IsDistance arctanDist := by
  have h := isDistance_abs_sub_of_injective Real.arctan_injective
  have heq : arctanDist = fun p : ℝ × ℝ ↦ |Real.arctan p.1 - Real.arctan p.2| := by
    ext p; rw [arctanDist_apply, abs_sub_comm]
  rwa [heq]

/-- `arctanDist` is continuous on `ℝ × ℝ`. -/
theorem continuous_arctanDist : Continuous arctanDist := by
  rw [arctanDist_def]
  exact continuous_abs.comp
    ((Real.continuous_arctan.comp continuous_snd).sub
      (Real.continuous_arctan.comp continuous_fst))

/-- `arctanDist` and `arctanUpper` agree on `upperHalfPlane`. -/
theorem eqOn_arctanDist_arctanUpper : EqOn arctanDist arctanUpper upperHalfPlane := by
  intro p hp
  rw [mem_upperHalfPlane] at hp
  rw [arctanDist_apply, arctanUpper_apply,
    abs_of_nonneg (sub_nonneg.2 (Real.arctan_le_arctan_iff.2 hp))]

private lemma contDiff_arctanUpper : ContDiff ℝ 2 arctanUpper := by
  rw [arctanUpper_def]
  exact (Real.contDiff_arctan.comp contDiff_snd).sub (Real.contDiff_arctan.comp contDiff_fst)

/-- `arctanDist` is `C²` on `upperHalfPlane`. -/
theorem contDiffOn_upperHalfPlane_arctanDist : ContDiffOn ℝ 2 arctanDist upperHalfPlane :=
  contDiff_arctanUpper.contDiffOn.congr eqOn_arctanDist_arctanUpper

private lemma partial1_arctanUpper (p : ℝ × ℝ) :
    partial1 arctanUpper p = -(1 / (1 + p.1 ^ 2)) := by
  rw [partial1_def]
  have hderiv : HasDerivAt (fun s : ℝ ↦ arctanUpper (s, p.2)) (-(1 / (1 + p.1 ^ 2))) p.1 := by
    simpa [arctanUpper_apply] using (Real.hasDerivAt_arctan p.1).const_sub (Real.arctan p.2)
  exact hderiv.deriv

/-- On `arctanUpper`, `∂₁₁ arctanUpper (1, 2) = 1 / 2`. -/
theorem arctanUpper_partial11_eq : partial1 (partial1 arctanUpper) (1, 2) = 1 / 2 := by
  rw [partial1_def]
  have heq : (fun s : ℝ ↦ partial1 arctanUpper (s, 2)) = fun s : ℝ ↦ -(1 + s ^ 2)⁻¹ := by
    ext s; rw [partial1_arctanUpper, one_div]
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * 1) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).fun_pow 2).const_add (1 : ℝ)
  have hinv : HasDerivAt (fun s : ℝ ↦ -(1 + s ^ 2)⁻¹) (-(-(2 * 1) / (1 + 1 ^ 2) ^ 2)) 1 :=
    (hsq.inv (by norm_num)).fun_neg
  rw [heq, hinv.deriv]; norm_num

/-- On `arctanUpper`, `∂₁₂ arctanUpper (1, 1) = 0`. -/
theorem arctanUpper_crossPartial12_eq : crossPartial12 arctanUpper (1, 1) = 0 := by
  rw [crossPartial12_def, partial2_def]
  have heq : (fun t : ℝ ↦ partial1 arctanUpper (1, t)) = fun _ ↦ -(1 / (1 + 1 ^ 2)) := by
    ext t; exact partial1_arctanUpper (1, t)
  rw [heq]; exact deriv_const 1 _

/-- Disproof of Remark L1437 on `arctanUpper`:
`∂₁₂ arctanUpper (1, 1) = 0 < 1 / 2 = ∂₁₁ arctanUpper (1, 2)`. -/
theorem arctanUpper_partial11_gt_crossPartial12 :
    crossPartial12 arctanUpper (1, 1) < partial1 (partial1 arctanUpper) (1, 2) := by
  rw [arctanUpper_crossPartial12_eq, arctanUpper_partial11_eq]; norm_num

/-- On `interior upperHalfPlane`, `∂₁₁ arctanDist (1, 2) = 1 / 2` directly for `arctanDist`. -/
theorem arctanDist_partial11_at_one_two : partial1 (partial1 arctanDist) (1, 2) = 1 / 2 := by
  have hopen : IsOpen (interior upperHalfPlane) := isOpen_interior
  have h12 : ((1 : ℝ), (2 : ℝ)) ∈ interior upperHalfPlane :=
    mem_interior_upperHalfPlane_of_lt (by norm_num)
  have hp1_eq : partial1 arctanDist =ᶠ[𝓝 ((1 : ℝ), (2 : ℝ))] partial1 arctanUpper := by
    filter_upwards [hopen.mem_nhds h12] with q hq
    have hpre : ((fun s : ℝ ↦ (s, q.2)) ⁻¹' interior upperHalfPlane) ∈ 𝓝 q.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds hq)
    rw [partial1_def, partial1_def]
    exact EventuallyEq.deriv_eq (by
      filter_upwards [hpre] with s hs
      exact eqOn_arctanDist_arctanUpper (interior_subset hs))
  have hline : (fun s : ℝ ↦ partial1 arctanDist (s, 2)) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ partial1 arctanUpper (s, 2) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hp1_eq
  rw [partial1_def, hline.deriv_eq, ← partial1_def (partial1 arctanUpper) (1, 2)]
  exact arctanUpper_partial11_eq

/-- On `upperHalfPlane`, the iterated within-derivative of `arctanDist` agrees with the
unrestricted second Fréchet derivative of `arctanUpper`. -/
theorem fderivWithin_fderivWithin_arctanDist {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    fderivWithin ℝ (fderivWithin ℝ arctanDist upperHalfPlane) upperHalfPlane p =
      fderiv ℝ (fderiv ℝ arctanUpper) p := by
  have h1 : EqOn (fderivWithin ℝ arctanDist upperHalfPlane) (fderiv ℝ arctanUpper)
      upperHalfPlane := fun q hq ↦ by
    have hcongr : fderivWithin ℝ arctanDist upperHalfPlane q =
        fderivWithin ℝ arctanUpper upperHalfPlane q :=
      fderivWithin_congr eqOn_arctanDist_arctanUpper (eqOn_arctanDist_arctanUpper hq)
    have hdq : DifferentiableAt ℝ arctanUpper q :=
      contDiff_arctanUpper.differentiable (by decide) q
    rw [hcongr, hdq.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalfPlane q hq)]
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ arctanUpper) p :=
    (contDiff_arctanUpper.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) p
  rw [fderivWithin_congr h1 (h1 hp),
    hd_fderiv.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_upperHalfPlane p hp)]

private lemma arctanDist_second_fderivWithin_gt :
    fderivWithin ℝ (fderivWithin ℝ arctanDist upperHalfPlane) upperHalfPlane (1, 1) (0, 1) (1, 0) <
      fderivWithin ℝ (fderivWithin ℝ arctanDist upperHalfPlane) upperHalfPlane
        (1, 2) (1, 0) (1, 0) := by
  rw [fderivWithin_fderivWithin_arctanDist (mem_upperHalfPlane.2 le_rfl),
    fderivWithin_fderivWithin_arctanDist (mem_upperHalfPlane.2 (by norm_num))]
  have hp1_eq : partial1 arctanUpper = fun q ↦ fderiv ℝ arctanUpper q (1, 0) := by
    ext q; exact partial1_eq_fderiv (contDiff_arctanUpper.differentiable (by decide) q)
  have hp1_diff : DifferentiableAt ℝ (fderiv ℝ arctanUpper) (1, 2) :=
    (contDiff_arctanUpper.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) (1, 2)
  have hp11 : partial1 (partial1 arctanUpper) (1, 2) =
      fderiv ℝ (fderiv ℝ arctanUpper) (1, 2) (1, 0) (1, 0) := by
    have hcomp : HasFDerivAt (partial1 arctanUpper)
        ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ arctanUpper) (1, 2)))
        (1, 2) := by
      rw [hp1_eq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp (1, 2) hp1_diff.hasFDerivAt
    rw [partial1_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]; rfl
  have hc12 : crossPartial12 arctanUpper (1, 1) =
      fderiv ℝ (fderiv ℝ arctanUpper) (1, 1) (0, 1) (1, 0) :=
    crossPartial12_eq_fderiv_fderiv contDiff_arctanUpper.contDiffAt
  rw [← hp11, ← hc12, arctanUpper_partial11_eq, arctanUpper_crossPartial12_eq]
  norm_num

/-- Quantified disproof of Remark L1437 directly for `d|_X` via `fderivWithin`:
`∂₁₁ d|_X(x, y) ≤ ∂₁₂ d|_X(x, x)` fails for `arctanDist` at `(1, 2) ∈ X`. -/
theorem not_forall_second_fderivWithin_diag_le :
    ¬ ∀ d : ℝ × ℝ → ℝ, IsDistance d → Continuous d → ContDiffOn ℝ 2 d upperHalfPlane →
      ∀ x y : ℝ, (x, y) ∈ upperHalfPlane →
        fderivWithin ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane (x, y) (1, 0) (1, 0) ≤
          fderivWithin ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane (x, x) (0, 1) (1, 0) := by
  intro h
  have hineq := h arctanDist isDistance_arctanDist continuous_arctanDist
    contDiffOn_upperHalfPlane_arctanDist 1 2 (mem_upperHalfPlane.2 (by norm_num))
  exact not_lt_of_ge hineq arctanDist_second_fderivWithin_gt

/-- Weakened-regularity quantified disproof of Remark L1437 directly for `d|_X` via `fderivWithin`:
`∂₁₁ d|_X(x, y) ≤ ∂₁₂ d|_X(x, x)` fails even when `d|_X` is only assumed literally twice
differentiable. -/
theorem not_forall_second_fderivWithin_diag_le_of_twiceDiff :
    ¬ ∀ d : ℝ × ℝ → ℝ, IsDistance d → Continuous d →
      (DifferentiableOn ℝ d upperHalfPlane ∧
        DifferentiableOn ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane) →
      ∀ x y : ℝ, (x, y) ∈ upperHalfPlane →
        fderivWithin ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane (x, y) (1, 0) (1, 0) ≤
          fderivWithin ℝ (fderivWithin ℝ d upperHalfPlane) upperHalfPlane (x, x) (0, 1) (1, 0) := by
  intro h
  have hineq := h arctanDist isDistance_arctanDist continuous_arctanDist
    (twiceDiffOn_upperHalfPlane_of_contDiffOn contDiffOn_upperHalfPlane_arctanDist)
    1 2 (mem_upperHalfPlane.2 (by norm_num))
  exact not_lt_of_ge hineq arctanDist_second_fderivWithin_gt

end Papers.arxiv_2305_13251
