module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Beck, David Lannes, Lisl Weynans,
   "A numerical method for wave-structure interactions in the Boussinesq regime",
   arXiv:2307.01749, https://arxiv.org/abs/2307.01749. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2307_01749.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Numerical Schemes for Boussinesq Wave-Structure Interactions (Section 3 & Remark 4.1)

Formalizes Section 3 and the artificial-viscosity remark of Section 4.1 of Beck, Lannes, and
Weynans (`arXiv:2307.01749`):

1. **Spatial discretization & discrete Neumann Helmholtz operator `R_1`** (Section 3.1):
   exterior finite-volume cells matching Figure 2 (`CellulesVolfini.pdf`), the tridiagonal matrix
   `discreteHelmholtzMatrix` for `1 - κ² ∂_x²` with second-order homogeneous Neumann BC, its
   `ℓ^∞` discrete maximum principle and invertibility (`det ≠ 0`), the second-order boundary
   extrapolation `discreteNeumannTrace`, and exact Taylor truncation bounds for both the Neumann
   trace and centered second differences.
2. **First-order Lax-Friedrichs + Explicit Euler scheme** (Section 3.2):
   interface fluxes `lfFluxRight` and `lfFluxLeft` linked to
   `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`, conservative + source update `lfStepU`,
   explicit Euler ODE step `eulerStepTheta`, constant-state and rest-state invariance, and exact
   preservation of even/odd reflection symmetry across `x = 0`.
3. **Second-order MacCormack + Heun scheme & boundary artificial viscosity** (Section 3.3 &
   Section 4.1 Remark):
   predictor/corrector steps `mcPredictU`, `heunPredictTheta`, `mcCorrectU`, `heunCorrectTheta`,
   constant-state, rest-state, and reflection-symmetry preservation, second-order local truncation
   error `O(dt³)` for Heun's method (`heun_local_truncation_order_two`), and second-order scaling
   of the boundary artificial viscosity term `artificialViscosityTerm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01749

open Set Finset Matrix NumericalAnalysis.FiniteVolume

/-! ### Section 3.1: Exterior Finite-Volume Mesh and Discrete Operator `R_1` -/

/-- Left edge `x_{i - 1/2}` of exterior cell `C_i` (`i ≠ 0`), matching Section 3.1 and Figure 2. -/
def exteriorCellLeftEdge (ℓ dx : ℝ) (i : ℤ) : ℝ :=
  if 0 < i then ℓ + cellLeftEdge dx i else -ℓ + cellLeftEdge dx i

/-- Right edge `x_{i + 1/2}` of exterior cell `C_i` (`i ≠ 0`), matching Section 3.1 and Figure 2. -/
def exteriorCellRightEdge (ℓ dx : ℝ) (i : ℤ) : ℝ :=
  if 0 < i then ℓ + cellRightEdge dx i else -ℓ + cellRightEdge dx i

/-- Center `x_i` of exterior cell `C_i` (`i ≠ 0`): `ℓ + i Δx` on `E_+` and `-ℓ + i Δx` on `E_-`. -/
def exteriorCellCenter (ℓ dx : ℝ) (i : ℤ) : ℝ :=
  if 0 < i then ℓ + cellCenter dx i else -ℓ + cellCenter dx i

/-- Exponentially localized source shape `b(x) = (0, exp(-|x| / κ))` (eq. (3.3)). -/
def sourceShape (κ x : ℝ) : ℝ × ℝ :=
  (0, Real.exp (-|x| / κ))

/-- Cell-evaluated source shape `b_i = b(i Δx)` (eq. (3.7)). -/
def sourceShapeCell (κ dx : ℝ) (i : ℤ) : ℝ × ℝ :=
  sourceShape κ ((i : ℝ) * dx)

/-- Right boundary discharge `q_{0^+} = Θ_1 - ℓ Θ_2` (0-indexed: `Θ 0 - ℓ * Θ 1`, eq. (3.11)). -/
def boundaryDischargePlus (ℓ : ℝ) (Θ : Fin 7 → ℝ) : ℝ :=
  Θ 0 - ℓ * Θ 1

/-- Left boundary discharge `q_{0^-} = Θ_1 + ℓ Θ_2` (0-indexed: `Θ 0 + ℓ * Θ 1`, eq. (3.11)). -/
def boundaryDischargeMinus (ℓ : ℝ) (Θ : Fin 7 → ℝ) : ℝ :=
  Θ 0 + ℓ * Θ 1

@[simp]
theorem exteriorCellLeftEdge_apply (ℓ dx : ℝ) (i : ℤ) :
    exteriorCellLeftEdge ℓ dx i =
      if 0 < i then ℓ + cellLeftEdge dx i else -ℓ + cellLeftEdge dx i := by rfl

@[simp]
theorem exteriorCellRightEdge_apply (ℓ dx : ℝ) (i : ℤ) :
    exteriorCellRightEdge ℓ dx i =
      if 0 < i then ℓ + cellRightEdge dx i else -ℓ + cellRightEdge dx i := by rfl

@[simp]
theorem exteriorCellCenter_apply (ℓ dx : ℝ) (i : ℤ) :
    exteriorCellCenter ℓ dx i =
      if 0 < i then ℓ + cellCenter dx i else -ℓ + cellCenter dx i := by rfl

@[simp]
theorem sourceShape_apply (κ x : ℝ) :
    sourceShape κ x = (0, Real.exp (-|x| / κ)) := by rfl

@[simp]
theorem sourceShapeCell_apply (κ dx : ℝ) (i : ℤ) :
    sourceShapeCell κ dx i = (0, Real.exp (-|(i : ℝ) * dx| / κ)) := by rfl

@[simp]
theorem boundaryDischargePlus_apply (ℓ : ℝ) (Θ : Fin 7 → ℝ) :
    boundaryDischargePlus ℓ Θ = Θ 0 - ℓ * Θ 1 := by rfl

@[simp]
theorem boundaryDischargeMinus_apply (ℓ : ℝ) (Θ : Fin 7 → ℝ) :
    boundaryDischargeMinus ℓ Θ = Θ 0 + ℓ * Θ 1 := by rfl

/-- Every exterior cell `C_i` (`i ≠ 0`) has width `Δx`. -/
theorem exteriorCellRightEdge_sub_leftEdge (ℓ dx : ℝ) (i : ℤ) :
    exteriorCellRightEdge ℓ dx i - exteriorCellLeftEdge ℓ dx i = dx := by
  simp only [exteriorCellRightEdge_apply, exteriorCellLeftEdge_apply]
  split_ifs <;> linarith [cellRightEdge_sub_cellLeftEdge dx i]

/-- Reflection symmetry of exterior cell centers: `x_{-i} = -x_i` for every `i ≠ 0`. -/
theorem exteriorCellCenter_neg (ℓ dx : ℝ) {i : ℤ} (hi : i ≠ 0) :
    exteriorCellCenter ℓ dx (-i) = -exteriorCellCenter ℓ dx i := by
  simp only [exteriorCellCenter_apply, cellCenter_def]
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hpos : 0 < -i := by omega
    have hnot : ¬ (0 < i) := by omega
    simp only [hpos, hnot, ↓reduceIte, Int.cast_neg]
    ring
  · have hnot : ¬ (0 < -i) := by omega
    simp only [hgt, hnot, ↓reduceIte, Int.cast_neg]
    ring

/-- The discrete source shape `b_i` is even in the cell index `i`. -/
theorem sourceShapeCell_neg (κ dx : ℝ) (i : ℤ) :
    sourceShapeCell κ dx (-i) = sourceShapeCell κ dx i := by
  simp only [sourceShapeCell_apply, Int.cast_neg, neg_mul, abs_neg]

/-- Discrete Helmholtz matrix `A` for `1 - κ² ∂_x²` on `N` cells with second-order homogeneous
Neumann BC at the contact boundary (`i = 0`, representing cell `1`) and homogeneous Dirichlet BC
at the outer far-field boundary (`i = N - 1`, Section 3.1.2). -/
def discreteHelmholtzMatrix (N : ℕ) (κ dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    let r := (κ / dx) ^ 2
    if i.val = 0 then
      if j.val = 0 then 1 + (2 / 3) * r
      else if j.val = 1 then -(2 / 3) * r
      else 0
    else
      if j.val = i.val then 1 + 2 * r
      else if j.val + 1 = i.val ∨ i.val + 1 = j.val then -r
      else 0

/-- Second-order Neumann boundary trace extrapolation `(R_1 F)_± = (4/3) v_{±1} - (1/3) v_{±2}`
(eq. (3.5), `defR1pm`). -/
def discreteNeumannTrace (v₁ v₂ : ℝ) : ℝ :=
  (4 / 3) * v₁ - (1 / 3) * v₂

@[simp]
theorem discreteNeumannTrace_apply (v₁ v₂ : ℝ) :
    discreteNeumannTrace v₁ v₂ = (4 / 3) * v₁ - (1 / 3) * v₂ := by rfl

/-- Substituting the second-order Neumann ghost trace `v_0 = (4/3) v_1 - (1/3) v_2` into the
centered second difference `(v_2 - 2 v_1 + v_0) / dx²` produces the boundary stencil
`(2/3) (v_2 - v_1) / dx²` (Section 3.1.2). -/
theorem neumann_stencil_from_extrapolation (v₁ v₂ dx : ℝ) :
    (v₂ - 2 * v₁ + discreteNeumannTrace v₁ v₂) / dx ^ 2 =
      (2 / 3) * ((v₂ - v₁) / dx ^ 2) := by
  rw [discreteNeumannTrace_apply]
  ring

private lemma discreteHelmholtz_diag_dom {N : ℕ} (κ dx : ℝ) (i : Fin N) :
    1 ≤ discreteHelmholtzMatrix N κ dx i i -
      ∑ j ∈ Finset.univ.erase i, |discreteHelmholtzMatrix N κ dx i j| := by
  set r := (κ / dx) ^ 2
  have hr : 0 ≤ r := sq_nonneg (κ / dx)
  by_cases hi0 : i.val = 0
  · have hdiag : discreteHelmholtzMatrix N κ dx i i = 1 + (2 / 3) * r := by
      simp [discreteHelmholtzMatrix, hi0, r]
    have hsum : ∑ j ∈ Finset.univ.erase i, |discreteHelmholtzMatrix N κ dx i j| ≤
        (2 / 3) * r := by
      by_cases hN : 1 < N
      · let j1 : Fin N := ⟨1, hN⟩
        have hj1_mem : j1 ∈ Finset.univ.erase i := by
          rw [Finset.mem_erase]
          exact ⟨fun h => by
            have hv := congrArg Fin.val h
            dsimp [j1] at hv
            omega, Finset.mem_univ _⟩
        have hsingle :
            ∑ j ∈ Finset.univ.erase i, |discreteHelmholtzMatrix N κ dx i j| =
              |discreteHelmholtzMatrix N κ dx i j1| := by
          refine Finset.sum_eq_single j1 ?_ (fun h => absurd hj1_mem h)
          intro j hj hne
          have hji : j.val ≠ 0 := by
            intro h0
            rw [Finset.mem_erase] at hj
            exact hj.1 (Fin.ext (by omega))
          have hj1 : j.val ≠ 1 := fun h1 => hne (Fin.ext h1)
          simp [discreteHelmholtzMatrix, hi0, hji, hj1]
        rw [hsingle]
        have hval : discreteHelmholtzMatrix N κ dx i j1 = -(2 / 3) * r := by
          simp [discreteHelmholtzMatrix, hi0, j1, r]
        rw [hval, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3),
          abs_of_nonneg hr]
      · have hzero :
            ∑ j ∈ Finset.univ.erase i, |discreteHelmholtzMatrix N κ dx i j| = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_erase] at hj
          have h1 : j.val < N := j.isLt
          have h0 : j.val = 0 := by omega
          exact absurd (Fin.ext (by omega)) hj.1
        rw [hzero]
        positivity
    linarith
  · have hdiag : discreteHelmholtzMatrix N κ dx i i = 1 + 2 * r := by
      simp [discreteHelmholtzMatrix, hi0, r]
    have hsum : ∑ j ∈ Finset.univ.erase i, |discreteHelmholtzMatrix N κ dx i j| ≤ 2 * r := by
      let S : Finset (Fin N) :=
        (Finset.univ.erase i).filter (fun j => j.val + 1 = i.val ∨ i.val + 1 = j.val)
      have hfilt :
          ∑ j ∈ Finset.univ.erase i, |discreteHelmholtzMatrix N κ dx i j| =
            ∑ j ∈ S, |discreteHelmholtzMatrix N κ dx i j| := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro j hj hnot
        have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hnotadj : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := by
          intro hadj
          exact hnot (Finset.mem_filter.mpr ⟨hj, hadj⟩)
        simp [discreteHelmholtzMatrix, hi0, hne, hnotadj]
      have hterm : ∀ j ∈ S, |discreteHelmholtzMatrix N κ dx i j| = r := by
        intro j hj
        have hmem := Finset.mem_filter.mp hj
        have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hmem.1).1 (Fin.ext h)
        have hval : discreteHelmholtzMatrix N κ dx i j = -r := by
          simp [discreteHelmholtzMatrix, hi0, hne, hmem.2, r]
        rw [hval, abs_neg, abs_of_nonneg hr]
      have hcard : S.card ≤ 2 := by
        let f : Fin N → Bool := fun j => decide (j.val + 1 = i.val)
        have hinj : Set.InjOn f S := by
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          by_cases h1 : a.val + 1 = i.val
          · have h2 : b.val + 1 = i.val := by
              have : decide (b.val + 1 = i.val) = true := by simpa [f, h1] using hab.symm
              exact of_decide_eq_true this
            exact Fin.ext (by omega)
          · have h2 : ¬ (b.val + 1 = i.val) := by
              have : decide (b.val + 1 = i.val) = false := by simpa [f, h1] using hab.symm
              exact of_decide_eq_false this
            have ha2 : i.val + 1 = a.val := ha'.resolve_left h1
            have hb2 : i.val + 1 = b.val := hb'.resolve_left h2
            exact Fin.ext (by omega)
        calc
          S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 2 := by decide
      rw [hfilt, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcardR : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
      nlinarith
    linarith

/-- Discrete `ℓ^∞` maximum principle (`‖R_1‖_{∞→∞} ≤ 1`): every entry of `v` is bounded by the
maximum absolute value of `(discreteHelmholtzMatrix N κ dx) *ᵥ v`. -/
theorem discreteHelmholtz_max_principle {N : ℕ} (hN : 2 ≤ N) {κ dx : ℝ}
    (v : Fin N → ℝ) :
    ∀ i : Fin N, |v i| ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun j => |(discreteHelmholtzMatrix N κ dx).mulVec v j|) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin N => |v j|) hne
  set A := discreteHelmholtzMatrix N κ dx
  have hdd := discreteHelmholtz_diag_dom (N := N) κ dx i₀
  have hdiag_nonneg : 0 ≤ A i₀ i₀ := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hrow : A.mulVec v i₀ =
      A i₀ i₀ * v i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ (fun j => A i₀ j * v j) (Finset.mem_univ i₀)]
  have htri : |A i₀ i₀ * v i₀| - |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| ≤
      |A.mulVec v i₀| := by
    rw [hrow]
    have h1 := abs_sub_abs_le_abs_sub (A i₀ i₀ * v i₀)
      (-(∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j))
    rw [sub_neg_eq_add, abs_neg] at h1
    exact h1
  have hoff : |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j| ≤
      (∑ j ∈ Finset.univ.erase i₀, |A i₀ j|) * |v i₀| := by
    calc
      |∑ j ∈ Finset.univ.erase i₀, A i₀ j * v j|
          ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * |v j| := by
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * |v i₀| := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i₀, |A i₀ j|) * |v i₀| := (Finset.sum_mul _ _ _).symm
  have hbound : |v i₀| ≤ |A.mulVec v i₀| := by
    have hdiag_abs : |A i₀ i₀ * v i₀| = A i₀ i₀ * |v i₀| := by
      rw [abs_mul, abs_of_nonneg hdiag_nonneg]
    have h1 : (A i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |A i₀ j|) * |v i₀| ≤ |A.mulVec v i₀| := by
      linarith
    have h2 : |v i₀| ≤ (A i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |A i₀ j|) * |v i₀| := by
      nlinarith [abs_nonneg (v i₀)]
    linarith
  intro i
  exact (hi₀_max i (Finset.mem_univ i)).trans
    (hbound.trans (Finset.le_sup' (fun j => |A.mulVec v j|) (Finset.mem_univ i₀)))

/-- Invertibility of the discrete Helmholtz operator: `(discreteHelmholtzMatrix N κ dx).det ≠ 0`
for all `N ≥ 2` and `κ, dx : ℝ`. -/
theorem discreteHelmholtz_det_ne_zero {N : ℕ} (hN : 2 ≤ N) (κ dx : ℝ) :
    (discreteHelmholtzMatrix N κ dx).det ≠ 0 := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hinj : Function.Injective (discreteHelmholtzMatrix N κ dx).mulVec := by
    intro u w huw
    have hdiff : (discreteHelmholtzMatrix N κ dx).mulVec (u - w) = 0 := by
      rw [Matrix.mulVec_sub, huw, sub_self]
    ext i
    have hle := discreteHelmholtz_max_principle hN (κ := κ) (dx := dx) (u - w) i
    have hsup :
        Finset.univ.sup' hne
          (fun j => |(discreteHelmholtzMatrix N κ dx).mulVec (u - w) j|) = 0 := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun j _ => by simp [hdiff]
      · exact Finset.le_sup'_of_le _ (Finset.mem_univ i) (abs_nonneg _)
    rw [hsup] at hle
    have hsub : u i - w i = 0 := abs_nonpos_iff.mp hle
    linarith
  have hunit : IsUnit (discreteHelmholtzMatrix N κ dx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  exact hunit.ne_zero

private lemma taylorWithinEval_eq_sum_iteratedDeriv {f : ℝ → ℝ} {x₀ x : ℝ} {n : ℕ}
    (hx : x₀ ≠ x) (hf : ContDiff ℝ n f) :
    taylorWithinEval f n (uIcc x₀ x) x₀ x =
      ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀ * (x - x₀) ^ k := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hu : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hx
  have hid : iteratedDerivWithin k f (uIcc x₀ x) x₀ = iteratedDeriv k f x₀ := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv]
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.contDiffAt.of_le (by exact_mod_cast hk_le))
      left_mem_uIcc]
  rw [hid, smul_eq_mul]
  ring

/-- Third-order Taylor truncation error of the second-order Neumann boundary extrapolation
`discreteNeumannTrace` at `ℓ` when `v'(ℓ) = 0`. -/
theorem discreteNeumannTrace_taylor_error {ℓ dx M : ℝ} (hdx : 0 < dx) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v)
    (hderiv0 : deriv v ℓ = 0)
    (hM : ∀ x ∈ Set.Icc ℓ (ℓ + 2 * dx), |iteratedDeriv 3 v x| ≤ M) :
    |discreteNeumannTrace (v (ℓ + dx)) (v (ℓ + 2 * dx)) - v ℓ| ≤ (2 / 3) * M * dx ^ 3 := by
  have hne1 : ℓ ≠ ℓ + dx := by linarith
  have hne2 : ℓ ≠ ℓ + 2 * dx := by linarith
  obtain ⟨ξ₁, hξ₁, hrem1⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne1 hv.contDiffOn
  obtain ⟨ξ₂, hξ₂, hrem2⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne2 hv.contDiffOn
  rw [taylorWithinEval_eq_sum_iteratedDeriv hne1 (hv.of_le (by norm_num))] at hrem1
  rw [taylorWithinEval_eq_sum_iteratedDeriv hne2 (hv.of_le (by norm_num))] at hrem2
  have hξ₁_mem : ξ₁ ∈ Set.Icc ℓ (ℓ + 2 * dx) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁
    exact ⟨le_of_lt hξ₁.1, by linarith [hξ₁.2]⟩
  have hξ₂_mem : ξ₂ ∈ Set.Icc ℓ (ℓ + 2 * dx) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₂
    exact ⟨le_of_lt hξ₂.1, le_of_lt hξ₂.2⟩
  have hT1 : v (ℓ + dx) - (v ℓ + (1 / 2) * iteratedDeriv 2 v ℓ * dx ^ 2) =
      iteratedDeriv 3 v ξ₁ * dx ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, add_sub_cancel_left,
      inv_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one, hderiv0, zero_mul, mul_zero]
      at hrem1
    linarith
  have hT2 : v (ℓ + 2 * dx) - (v ℓ + 2 * iteratedDeriv 2 v ℓ * dx ^ 2) =
      iteratedDeriv 3 v ξ₂ * (8 * dx ^ 3) / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, add_sub_cancel_left,
      inv_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one, hderiv0, zero_mul, mul_zero]
      at hrem2
    have hpow : (2 * dx) ^ 2 = 4 * dx ^ 2 := by ring
    have hpow3 : (2 * dx) ^ 3 = 8 * dx ^ 3 := by ring
    rw [hpow, hpow3] at hrem2
    linarith
  have hcomb : discreteNeumannTrace (v (ℓ + dx)) (v (ℓ + 2 * dx)) - v ℓ =
      (2 / 9) * iteratedDeriv 3 v ξ₁ * dx ^ 3 - (4 / 9) * iteratedDeriv 3 v ξ₂ * dx ^ 3 := by
    rw [discreteNeumannTrace_apply]
    linarith
  rw [hcomb]
  have h1 := hM ξ₁ hξ₁_mem
  have h2 := hM ξ₂ hξ₂_mem
  have hdx3 : 0 ≤ dx ^ 3 := by positivity
  calc
    |(2 / 9) * iteratedDeriv 3 v ξ₁ * dx ^ 3 - (4 / 9) * iteratedDeriv 3 v ξ₂ * dx ^ 3|
        ≤ |(2 / 9) * iteratedDeriv 3 v ξ₁ * dx ^ 3| +
          |(4 / 9) * iteratedDeriv 3 v ξ₂ * dx ^ 3| := abs_sub _ _
    _ = (2 / 9) * |iteratedDeriv 3 v ξ₁| * dx ^ 3 +
          (4 / 9) * |iteratedDeriv 3 v ξ₂| * dx ^ 3 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 9),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / 9), abs_of_nonneg hdx3]
    _ ≤ (2 / 9) * M * dx ^ 3 + (4 / 9) * M * dx ^ 3 := by nlinarith
    _ = (2 / 3) * M * dx ^ 3 := by ring

/-- Second-order Taylor truncation error of the centered second-difference operator:
`|(v(x + dx) - 2 v(x) + v(x - dx)) / dx² - v''(x)| ≤ (1 / 12) M dx²`. -/
theorem centered_second_diff_taylor_error {x dx M : ℝ} (hdx : 0 < dx) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v)
    (hM : ∀ y ∈ Set.Icc (x - dx) (x + dx), |iteratedDeriv 4 v y| ≤ M) :
    |(v (x + dx) - 2 * v x + v (x - dx)) / dx ^ 2 - deriv (deriv v) x| ≤
      (1 / 12) * M * dx ^ 2 := by
  have hne1 : x ≠ x + dx := by linarith
  have hne2 : x ≠ x - dx := by linarith
  obtain ⟨ξ₁, hξ₁, hrem1⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne1 hv.contDiffOn
  obtain ⟨ξ₂, hξ₂, hrem2⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne2 hv.contDiffOn
  rw [taylorWithinEval_eq_sum_iteratedDeriv hne1 (hv.of_le (by norm_num))] at hrem1
  rw [taylorWithinEval_eq_sum_iteratedDeriv hne2 (hv.of_le (by norm_num))] at hrem2
  have hξ₁_mem : ξ₁ ∈ Set.Icc (x - dx) (x + dx) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁
    exact ⟨by linarith [hξ₁.1], le_of_lt hξ₁.2⟩
  have hξ₂_mem : ξ₂ ∈ Set.Icc (x - dx) (x + dx) := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂
    exact ⟨le_of_lt hξ₂.1, by linarith [hξ₂.2]⟩
  have h2_eq : iteratedDeriv 2 v x = deriv (deriv v) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hsum : v (x + dx) - 2 * v x + v (x - dx) - deriv (deriv v) x * dx ^ 2 =
      (iteratedDeriv 4 v ξ₁ + iteratedDeriv 4 v ξ₂) * dx ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, add_sub_cancel_left,
      sub_sub_cancel_left, inv_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one, h2_eq]
      at hrem1 hrem2
    linarith
  have hdiv : (v (x + dx) - 2 * v x + v (x - dx)) / dx ^ 2 - deriv (deriv v) x =
      (iteratedDeriv 4 v ξ₁ + iteratedDeriv 4 v ξ₂) * dx ^ 2 / 24 := by
    have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx.ne'
    field_simp [hdx2]
    linarith
  rw [hdiv]
  have h1 := hM ξ₁ hξ₁_mem
  have h2 := hM ξ₂ hξ₂_mem
  have hdx2_nn : 0 ≤ dx ^ 2 := sq_nonneg dx
  calc
    |(iteratedDeriv 4 v ξ₁ + iteratedDeriv 4 v ξ₂) * dx ^ 2 / 24|
        = |iteratedDeriv 4 v ξ₁ + iteratedDeriv 4 v ξ₂| * dx ^ 2 / 24 := by
          rw [abs_div, abs_mul, abs_of_nonneg hdx2_nn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
    _ ≤ (|iteratedDeriv 4 v ξ₁| + |iteratedDeriv 4 v ξ₂|) * dx ^ 2 / 24 := by
          gcongr
          exact abs_add_le _ _
    _ ≤ (M + M) * dx ^ 2 / 24 := by nlinarith
    _ = (1 / 12) * M * dx ^ 2 := by ring

/-! ### Section 3.2: First-Order Lax-Friedrichs + Explicit Euler Scheme -/

/-- Pairwise Lax-Friedrichs numerical flux
`(1/2)(F_L + F_R) - (dx / (2 dt))(U_R - U_L)` matching eqs. (3.8)-(3.9). -/
def lfNumericalFlux (dt dx : ℝ) (U_L U_R F_L F_R : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 : ℝ) • (F_L + F_R - (dx / dt) • (U_R - U_L))

/-- Right interface Lax-Friedrichs flux `F_{κ, i + 1/2}` (eqs. (3.8)-(3.9)), using boundary value
`(U_{0^-}, F_{0^-})` when `i = -1`. -/
def lfFluxRight (dt dx : ℝ) (U F : ℤ → ℝ × ℝ) (U0M F0M : ℝ × ℝ) (i : ℤ) : ℝ × ℝ :=
  if i = -1 then lfNumericalFlux dt dx (U (-1)) U0M (F (-1)) F0M
  else lfNumericalFlux dt dx (U i) (U (i + 1)) (F i) (F (i + 1))

/-- Left interface Lax-Friedrichs flux `F_{κ, i - 1/2}` (eqs. (3.8)-(3.9)), using boundary value
`(U_{0^+}, F_{0^+})` when `i = 1`. -/
def lfFluxLeft (dt dx : ℝ) (U F : ℤ → ℝ × ℝ) (U0P F0P : ℝ × ℝ) (i : ℤ) : ℝ × ℝ :=
  if i = 1 then lfNumericalFlux dt dx U0P (U 1) F0P (F 1)
  else lfNumericalFlux dt dx (U (i - 1)) (U i) (F (i - 1)) (F i)

/-- One time step of the first-order Lax-Friedrichs finite-volume scheme for `U = (ζ, q)`
(eqs. (3.6)-(3.9)). -/
def lfStepU (dt dx κ : ℝ) (U F : ℤ → ℝ × ℝ) (U0P U0M F0P F0M : ℝ × ℝ)
    (SP SM : ℝ) (i : ℤ) : ℝ × ℝ :=
  U i - (dt / dx) • (lfFluxRight dt dx U F U0M F0M i - lfFluxLeft dt dx U F U0P F0P i) +
    dt • ((if 0 < i then SP else SM) • sourceShapeCell κ dx i)

/-- One time step of the first-order explicit Euler scheme for the 7-component ODE vector `Θ`
(eq. (3.12)). -/
def eulerStepTheta (dt : ℝ) (G : (Fin 7 → ℝ) → ℝ → ℝ → ℝ → Fin 7 → ℝ)
    (Θ : Fin 7 → ℝ) (r1P r1M fExt : ℝ) : Fin 7 → ℝ :=
  fun k => Θ k + dt * G Θ r1P r1M fExt k

@[simp]
theorem lfNumericalFlux_apply (dt dx : ℝ) (U_L U_R F_L F_R : ℝ × ℝ) :
    lfNumericalFlux dt dx U_L U_R F_L F_R =
      (1 / 2 : ℝ) • (F_L + F_R - (dx / dt) • (U_R - U_L)) := by rfl

@[simp]
theorem eulerStepTheta_apply (dt : ℝ) (G : (Fin 7 → ℝ) → ℝ → ℝ → ℝ → Fin 7 → ℝ)
    (Θ : Fin 7 → ℝ) (r1P r1M fExt : ℝ) (k : Fin 7) :
    eulerStepTheta dt G Θ r1P r1M fExt k = Θ k + dt * G Θ r1P r1M fExt k := by rfl

/-- Direct agreement between `lfNumericalFlux` and the canonical
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` with numerical dissipation `L = dx / dt`. -/
theorem lfFlux_eq_canonical (dt dx : ℝ) (f : ℝ × ℝ → ℝ × ℝ) (U_L U_R : ℝ × ℝ) :
    lfNumericalFlux dt dx U_L U_R (f U_L) (f U_R) =
      laxFriedrichsFlux f (dx / dt) U_L U_R := by
  rw [lfNumericalFlux_apply, laxFriedrichsFlux_def]

/-- Constant-state invariance of the first-order Lax-Friedrichs step with zero source. -/
theorem lfStep_const_invariant (dt dx κ : ℝ) (U₀ F₀ : ℝ × ℝ) (i : ℤ) :
    lfStepU dt dx κ (fun _ => U₀) (fun _ => F₀) U₀ U₀ F₀ F₀ 0 0 i = U₀ := by
  simp only [lfStepU, lfFluxRight, lfFluxLeft, lfNumericalFlux_apply, sub_self, smul_zero,
    sub_zero, ite_self, zero_smul, add_zero]

/-- The rest equilibrium `(ζ = 0, q = 0, Θ = 0, F_ext = 0)` is a fixed point of the coupled
first-order Lax-Friedrichs + Explicit Euler scheme whenever `G 0 0 0 0 = 0`. -/
theorem lfStep_rest_fixed_point (dt dx κ : ℝ)
    (G : (Fin 7 → ℝ) → ℝ → ℝ → ℝ → Fin 7 → ℝ) (hG0 : G 0 0 0 0 = 0) :
    (∀ i : ℤ, lfStepU dt dx κ (fun _ => (0, 0)) (fun _ => (0, 0))
        (0, 0) (0, 0) (0, 0) (0, 0) 0 0 i = (0, 0)) ∧
      eulerStepTheta dt G 0 0 0 0 = 0 := by
  refine ⟨fun i => lfStep_const_invariant dt dx κ (0, 0) (0, 0) i, ?_⟩
  ext k
  simp [eulerStepTheta_apply, hG0]

private lemma lfNumericalFlux_symm (dt dx : ℝ) {U_L U_R U_L' U_R' F_L F_R F_L' F_R' : ℝ × ℝ}
    (hU1 : U_L'.1 = U_R.1) (hU2 : U_L'.2 = -U_R.2)
    (hU3 : U_R'.1 = U_L.1) (hU4 : U_R'.2 = -U_L.2)
    (hF1 : F_L'.1 = -F_R.1) (hF2 : F_L'.2 = F_R.2)
    (hF3 : F_R'.1 = -F_L.1) (hF4 : F_R'.2 = F_L.2) :
    (lfNumericalFlux dt dx U_L' U_R' F_L' F_R').1 =
        -(lfNumericalFlux dt dx U_L U_R F_L F_R).1 ∧
      (lfNumericalFlux dt dx U_L' U_R' F_L' F_R').2 =
        (lfNumericalFlux dt dx U_L U_R F_L F_R).2 := by
  simp only [lfNumericalFlux_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, smul_eq_mul, hU1, hU2, hU3, hU4, hF1, hF2, hF3, hF4]
  constructor <;> ring

/-- Exact preservation of even-`ζ` / odd-`q` reflection symmetry by one step of the first-order
Lax-Friedrichs scheme (used in Section 4.1 wave generation and Section 4.2 return to
equilibrium). -/
theorem lfStep_preserves_symmetry (dt dx κ : ℝ)
    {U F : ℤ → ℝ × ℝ} {U0P U0M F0P F0M : ℝ × ℝ} {SP SM : ℝ}
    (hU_even : ∀ i : ℤ, i ≠ 0 → (U (-i)).1 = (U i).1)
    (hU_odd : ∀ i : ℤ, i ≠ 0 → (U (-i)).2 = -(U i).2)
    (hF_odd : ∀ i : ℤ, i ≠ 0 → (F (-i)).1 = -(F i).1)
    (hF_even : ∀ i : ℤ, i ≠ 0 → (F (-i)).2 = (F i).2)
    (hU0_even : U0M.1 = U0P.1) (hU0_odd : U0M.2 = -U0P.2)
    (hF0_odd : F0M.1 = -F0P.1) (hF0_even : F0M.2 = F0P.2)
    (hS_odd : SM = -SP) :
    ∀ i : ℤ, 0 < i →
      (lfStepU dt dx κ U F U0P U0M F0P F0M SP SM (-i)).1 =
          (lfStepU dt dx κ U F U0P U0M F0P F0M SP SM i).1 ∧
        (lfStepU dt dx κ U F U0P U0M F0P F0M SP SM (-i)).2 =
          -(lfStepU dt dx κ U F U0P U0M F0P F0M SP SM i).2 := by
  intro i hi
  have hi_ne : i ≠ 0 := by omega
  have hneg_not_pos : ¬ (0 < -i) := by omega
  have hRL : (lfFluxRight dt dx U F U0M F0M (-i)).1 = -(lfFluxLeft dt dx U F U0P F0P i).1 ∧
      (lfFluxRight dt dx U F U0M F0M (-i)).2 = (lfFluxLeft dt dx U F U0P F0P i).2 := by
    by_cases hi1 : i = 1
    · subst hi1
      simp only [lfFluxRight, lfFluxLeft, ↓reduceIte]
      exact lfNumericalFlux_symm dt dx
        (hU_even 1 (by omega)) (hU_odd 1 (by omega)) hU0_even hU0_odd
        (hF_odd 1 (by omega)) (hF_even 1 (by omega)) hF0_odd hF0_even
    · have h1 : -i ≠ -1 := by omega
      have h2 : i - 1 ≠ 0 := by omega
      have h3 : -i + 1 = -(i - 1) := by omega
      simp only [lfFluxRight, lfFluxLeft, h1, hi1, ↓reduceIte, h3]
      exact lfNumericalFlux_symm dt dx
        (hU_even i hi_ne) (hU_odd i hi_ne) (hU_even (i - 1) h2) (hU_odd (i - 1) h2)
        (hF_odd i hi_ne) (hF_even i hi_ne) (hF_odd (i - 1) h2) (hF_even (i - 1) h2)
  have hLR : (lfFluxLeft dt dx U F U0P F0P (-i)).1 = -(lfFluxRight dt dx U F U0M F0M i).1 ∧
      (lfFluxLeft dt dx U F U0P F0P (-i)).2 = (lfFluxRight dt dx U F U0M F0M i).2 := by
    have h1 : -i ≠ 1 := by omega
    have h2 : i ≠ -1 := by omega
    have h3 : i + 1 ≠ 0 := by omega
    have h4 : -i - 1 = -(i + 1) := by omega
    simp only [lfFluxRight, lfFluxLeft, h1, h2, ↓reduceIte, h4]
    exact lfNumericalFlux_symm dt dx
      (hU_even (i + 1) h3) (hU_odd (i + 1) h3) (hU_even i hi_ne) (hU_odd i hi_ne)
      (hF_odd (i + 1) h3) (hF_even (i + 1) h3) (hF_odd i hi_ne) (hF_even i hi_ne)
  simp only [lfStepU, hi, hneg_not_pos, ↓reduceIte, hS_odd,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, sourceShapeCell_apply, Int.cast_neg, neg_mul, abs_neg,
    hU_even i hi_ne, hU_odd i hi_ne, hRL.1, hRL.2, hLR.1, hLR.2]
  constructor <;> ring

/-! ### Section 3.3: Second-Order MacCormack + Heun Scheme & Artificial Viscosity -/

/-- MacCormack predictor step `U^{n,*}` with symmetric backward/forward differencing on `E_+`/`E_-`
(eqs. (3.16)-(3.19)). -/
def mcPredictU (dt dx κ : ℝ) (U F : ℤ → ℝ × ℝ) (F0P F0M : ℝ × ℝ)
    (SP SM : ℝ) (i : ℤ) : ℝ × ℝ :=
  if 1 < i then
    U i - (dt / dx) • (F i - F (i - 1)) + dt • (SP • sourceShapeCell κ dx i)
  else if i = 1 then
    U 1 - (dt / dx) • (F 1 - F0P) + dt • (SP • sourceShapeCell κ dx 1)
  else if i = -1 then
    U (-1) - (dt / dx) • (F0M - F (-1)) + dt • (SM • sourceShapeCell κ dx (-1))
  else
    U i - (dt / dx) • (F (i + 1) - F i) + dt • (SM • sourceShapeCell κ dx i)

/-- Heun predictor step `Θ^{n,*}` for the 7-component ODE (eq. (3.20)). -/
def heunPredictTheta (dt : ℝ) (G : (Fin 7 → ℝ) → ℝ → ℝ → ℝ → Fin 7 → ℝ)
    (Θ : Fin 7 → ℝ) (r1P r1M fExt : ℝ) : Fin 7 → ℝ :=
  eulerStepTheta dt G Θ r1P r1M fExt

/-- MacCormack corrector step `U^{n+1}` with symmetric differencing on `E_+`/`E_-`
(eqs. (3.24)-(3.25)). -/
def mcCorrectU (dt dx κ : ℝ) (U F Fstar : ℤ → ℝ × ℝ) (F0P F0M : ℝ × ℝ)
    (SP SM SPstar SMstar : ℝ) (i : ℤ) : ℝ × ℝ :=
  if 1 < i then
    U i - (dt / (2 * dx)) • (F i - F (i - 1) + Fstar (i + 1) - Fstar i) +
      dt • (((SP + SPstar) / 2) • sourceShapeCell κ dx i)
  else if i = 1 then
    U 1 - (dt / (2 * dx)) • (F 1 - F0P + Fstar 2 - Fstar 1) +
      dt • (((SP + SPstar) / 2) • sourceShapeCell κ dx 1)
  else if i = -1 then
    U (-1) - (dt / (2 * dx)) • (F0M - F (-1) + Fstar (-1) - Fstar (-2)) +
      dt • (((SM + SMstar) / 2) • sourceShapeCell κ dx (-1))
  else
    U i - (dt / (2 * dx)) • (F (i + 1) - F i + Fstar i - Fstar (i - 1)) +
      dt • (((SM + SMstar) / 2) • sourceShapeCell κ dx i)

/-- Heun corrector step `Θ^{n+1}` for the 7-component ODE (eq. (3.26)). -/
def heunCorrectTheta (dt : ℝ) (G : (Fin 7 → ℝ) → ℝ → ℝ → ℝ → Fin 7 → ℝ)
    (Θ Θstar : Fin 7 → ℝ) (r1P r1M fExt r1Pstar r1Mstar fExtNext : ℝ) : Fin 7 → ℝ :=
  fun k => Θ k + (dt / 2) * (G Θ r1P r1M fExt k + G Θstar r1Pstar r1Mstar fExtNext k)

@[simp]
theorem heunCorrectTheta_apply (dt : ℝ) (G : (Fin 7 → ℝ) → ℝ → ℝ → ℝ → Fin 7 → ℝ)
    (Θ Θstar : Fin 7 → ℝ) (r1P r1M fExt r1Pstar r1Mstar fExtNext : ℝ) (k : Fin 7) :
    heunCorrectTheta dt G Θ Θstar r1P r1M fExt r1Pstar r1Mstar fExtNext k =
      Θ k + (dt / 2) * (G Θ r1P r1M fExt k + G Θstar r1Pstar r1Mstar fExtNext k) := by rfl

/-- Constant-state invariance of both the MacCormack predictor and corrector with zero source. -/
theorem mcStep_const_invariant (dt dx κ : ℝ) (U₀ F₀ F₀star : ℝ × ℝ) (i : ℤ) :
    mcPredictU dt dx κ (fun _ => U₀) (fun _ => F₀) F₀ F₀ 0 0 i = U₀ ∧
      mcCorrectU dt dx κ (fun _ => U₀) (fun _ => F₀) (fun _ => F₀star) F₀ F₀ 0 0 0 0 i = U₀ := by
  constructor
  · simp only [mcPredictU]
    split_ifs <;> simp
  · simp only [mcCorrectU]
    split_ifs <;> simp

/-- The rest equilibrium `(ζ = 0, q = 0, Θ = 0, F_ext = 0)` is a fixed point of all four stages
of the second-order MacCormack + Heun scheme whenever `G 0 0 0 0 = 0`. -/
theorem mcStep_rest_fixed_point (dt dx κ : ℝ)
    (G : (Fin 7 → ℝ) → ℝ → ℝ → ℝ → Fin 7 → ℝ) (hG0 : G 0 0 0 0 = 0) :
    (∀ i : ℤ, mcPredictU dt dx κ (fun _ => (0, 0)) (fun _ => (0, 0))
        (0, 0) (0, 0) 0 0 i = (0, 0)) ∧
      heunPredictTheta dt G 0 0 0 0 = 0 ∧
      (∀ i : ℤ, mcCorrectU dt dx κ (fun _ => (0, 0)) (fun _ => (0, 0)) (fun _ => (0, 0))
        (0, 0) (0, 0) 0 0 0 0 i = (0, 0)) ∧
      heunCorrectTheta dt G 0 0 0 0 0 0 0 0 = 0 := by
  refine ⟨fun i => (mcStep_const_invariant dt dx κ (0, 0) (0, 0) (0, 0) i).1, ?_,
    fun i => (mcStep_const_invariant dt dx κ (0, 0) (0, 0) (0, 0) i).2, ?_⟩
  · ext k; simp [heunPredictTheta, eulerStepTheta_apply, hG0]
  · ext k; simp [heunCorrectTheta_apply, hG0]

/-- Exact preservation of even-`ζ` / odd-`q` reflection symmetry by the symmetric MacCormack
predictor and corrector steps (eqs. (3.16)-(3.19), (3.24)-(3.25)). -/
theorem mcStep_preserves_symmetry (dt dx κ : ℝ)
    {U F Fstar : ℤ → ℝ × ℝ} {F0P F0M : ℝ × ℝ} {SP SM SPstar SMstar : ℝ}
    (hU_even : ∀ i : ℤ, i ≠ 0 → (U (-i)).1 = (U i).1)
    (hU_odd : ∀ i : ℤ, i ≠ 0 → (U (-i)).2 = -(U i).2)
    (hF_odd : ∀ i : ℤ, i ≠ 0 → (F (-i)).1 = -(F i).1)
    (hF_even : ∀ i : ℤ, i ≠ 0 → (F (-i)).2 = (F i).2)
    (hFs_odd : ∀ i : ℤ, i ≠ 0 → (Fstar (-i)).1 = -(Fstar i).1)
    (hFs_even : ∀ i : ℤ, i ≠ 0 → (Fstar (-i)).2 = (Fstar i).2)
    (hF0_odd : F0M.1 = -F0P.1) (hF0_even : F0M.2 = F0P.2)
    (hS_odd : SM = -SP) (hSs_odd : SMstar = -SPstar) :
    (∀ i : ℤ, 0 < i →
      (mcPredictU dt dx κ U F F0P F0M SP SM (-i)).1 =
          (mcPredictU dt dx κ U F F0P F0M SP SM i).1 ∧
        (mcPredictU dt dx κ U F F0P F0M SP SM (-i)).2 =
          -(mcPredictU dt dx κ U F F0P F0M SP SM i).2) ∧
    (∀ i : ℤ, 0 < i →
      (mcCorrectU dt dx κ U F Fstar F0P F0M SP SM SPstar SMstar (-i)).1 =
          (mcCorrectU dt dx κ U F Fstar F0P F0M SP SM SPstar SMstar i).1 ∧
        (mcCorrectU dt dx κ U F Fstar F0P F0M SP SM SPstar SMstar (-i)).2 =
          -(mcCorrectU dt dx κ U F Fstar F0P F0M SP SM SPstar SMstar i).2) := by
  constructor
  · intro i hi
    by_cases hi1 : i = 1
    · subst hi1
      simp only [mcPredictU, show ¬ (1 < (-1 : ℤ)) by omega, show (-1 : ℤ) ≠ 1 by omega,
        show ¬ (1 < (1 : ℤ)) by omega, ↓reduceIte, hS_odd,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, sourceShapeCell_apply, Int.cast_neg, neg_mul, abs_neg,
        hU_even 1 (by omega), hU_odd 1 (by omega),
        hF_odd 1 (by omega), hF_even 1 (by omega), hF0_odd, hF0_even]
      constructor <;> ring
    · have hgt : 1 < i := by omega
      have h1 : ¬ (1 < -i) := by omega
      have h2 : -i ≠ 1 := by omega
      have h3 : -i ≠ -1 := by omega
      have h4 : -i + 1 = -(i - 1) := by omega
      simp only [mcPredictU, hgt, h1, h2, h3, ↓reduceIte, h4, hS_odd,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, sourceShapeCell_apply, Int.cast_neg, neg_mul, abs_neg,
        hU_even i (by omega), hU_odd i (by omega),
        hF_odd i (by omega), hF_even i (by omega), hF_odd (i - 1) (by omega),
        hF_even (i - 1) (by omega)]
      constructor <;> ring
  · intro i hi
    by_cases hi1 : i = 1
    · subst hi1
      simp only [mcCorrectU, show ¬ (1 < (-1 : ℤ)) by omega, show (-1 : ℤ) ≠ 1 by omega,
        show ¬ (1 < (1 : ℤ)) by omega, ↓reduceIte, hS_odd, hSs_odd,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, sourceShapeCell_apply, Int.cast_neg, neg_mul, abs_neg,
        hU_even 1 (by omega), hU_odd 1 (by omega),
        hF_odd 1 (by omega), hF_even 1 (by omega), hFs_odd 1 (by omega), hFs_even 1 (by omega),
        hFs_odd 2 (by omega), hFs_even 2 (by omega), hF0_odd, hF0_even]
      constructor <;> ring
    · have hgt : 1 < i := by omega
      have h1 : ¬ (1 < -i) := by omega
      have h2 : -i ≠ 1 := by omega
      have h3 : -i ≠ -1 := by omega
      have h4 : -i + 1 = -(i - 1) := by omega
      have h5 : -i - 1 = -(i + 1) := by omega
      simp only [mcCorrectU, hgt, h1, h2, h3, ↓reduceIte, h4, h5,
        hS_odd, hSs_odd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sourceShapeCell_apply,
        Int.cast_neg, neg_mul, abs_neg,
        hU_even i (by omega), hU_odd i (by omega), hF_odd i (by omega), hF_even i (by omega),
        hF_odd (i - 1) (by omega), hF_even (i - 1) (by omega),
        hFs_odd i (by omega), hFs_even i (by omega),
        hFs_odd (i + 1) (by omega), hFs_even (i + 1) (by omega)]
      constructor <;> ring

/-- For autonomous (constant-forcing) evaluation, the 7-component Heun predictor-corrector step
(`heunPredictTheta` followed by `heunCorrectTheta`) coincides with the canonical
`heunStep` (`PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun`). -/
theorem heunCorrectTheta_eq_heunStep (dt : ℝ) (G : (Fin 7 → ℝ) → ℝ → ℝ → ℝ → Fin 7 → ℝ)
    (Θ : Fin 7 → ℝ) (r1P r1M fExt : ℝ) :
    heunCorrectTheta dt G Θ (heunPredictTheta dt G Θ r1P r1M fExt)
        r1P r1M fExt r1P r1M fExt =
      heunStep (fun y => G y r1P r1M fExt) dt Θ := by
  have hpred : heunPredictTheta dt G Θ r1P r1M fExt = Θ + dt • G Θ r1P r1M fExt := by
    ext j
    simp [heunPredictTheta, eulerStepTheta_apply, smul_eq_mul]
  ext k
  rw [heunCorrectTheta_apply, hpred, heunStep_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Second-order local truncation error (`O(dt³)`) of `heunStep` for an autonomous
ODE `y' = F(y)`: if `y ∈ C³` solves `deriv y = F ∘ y` and `F ∈ C²` with `|y'''| ≤ M_y` and
`|F''| ≤ M_F`, then
`|y(t + dt) - heunStep F dt (y t)| ≤ (M_y / 6 + M_F * (F (y t))² / 4) dt³`. -/
theorem heun_local_truncation_order_two {F y : ℝ → ℝ} {t dt M_y M_F : ℝ} (hdt : 0 < dt)
    (hy : ContDiff ℝ 3 y) (hF : ContDiff ℝ 2 F)
    (hode : ∀ s, deriv y s = F (y s))
    (hMy : ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 3 y s| ≤ M_y)
    (hMF : ∀ z ∈ Set.uIcc (y t) (y t + dt * F (y t)), |iteratedDeriv 2 F z| ≤ M_F) :
    |y (t + dt) - heunStep F dt (y t)| ≤
      (M_y / 6 + M_F * F (y t) ^ 2 / 4) * dt ^ 3 := by
  have hMy_nn : 0 ≤ M_y := (abs_nonneg _).trans (hMy t ⟨le_rfl, by linarith⟩)
  have hMF_nn : 0 ≤ M_F := (abs_nonneg _).trans (hMF (y t) left_mem_uIcc)
  have hne_t : t ≠ t + dt := by linarith
  obtain ⟨ξ, hξ, hrem_y⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_t hy.contDiffOn
  rw [taylorWithinEval_eq_sum_iteratedDeriv hne_t (hy.of_le (by norm_num))] at hrem_y
  have hξ_mem : ξ ∈ Set.Icc t (t + dt) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ
    exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
  have hy2 : iteratedDeriv 2 y t = deriv F (y t) * F (y t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv y = F ∘ y := funext hode
    rw [hfun]
    have hdF : HasDerivAt F (deriv F (y t)) (y t) :=
      (hF.differentiable (by norm_num) (y t)).hasDerivAt
    have hdy : HasDerivAt y (F (y t)) t := by
      rw [← hode t]
      exact (hy.differentiable (by norm_num) t).hasDerivAt
    exact (hdF.comp t hdy).deriv
  have hTy : y (t + dt) - (y t + dt * F (y t) + (1 / 2) * deriv F (y t) * F (y t) * dt ^ 2) =
      iteratedDeriv 3 y ξ * dt ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, add_sub_cancel_left,
      inv_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one, hode t, hy2] at hrem_y
    linarith
  by_cases hFy0 : F (y t) = 0
  · have hstep : heunStep F dt (y t) = y t := by
      simp [heunStep_apply, hFy0]
    rw [hstep]
    have heq : y (t + dt) - y t = iteratedDeriv 3 y ξ * dt ^ 3 / 6 := by
      rw [hFy0] at hTy
      linarith
    rw [heq, hFy0]
    have hdt3 : 0 ≤ dt ^ 3 := by positivity
    calc
      |iteratedDeriv 3 y ξ * dt ^ 3 / 6|
          = |iteratedDeriv 3 y ξ| * dt ^ 3 / 6 := by
            rw [abs_div, abs_mul, abs_of_nonneg hdt3, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      _ ≤ M_y * dt ^ 3 / 6 := by nlinarith [hMy ξ hξ_mem]
      _ = (M_y / 6 + M_F * 0 ^ 2 / 4) * dt ^ 3 := by ring
  · have hne_y : y t ≠ y t + dt * F (y t) := by
      intro h
      have hmul : dt * F (y t) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact hdt.ne' h1
      · exact hFy0 h2
    obtain ⟨η, hη, hrem_F⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne_y hF.contDiffOn
    rw [taylorWithinEval_eq_sum_iteratedDeriv hne_y (hF.of_le (by norm_num))] at hrem_F
    have hη_mem : η ∈ Set.uIcc (y t) (y t + dt * F (y t)) := Set.Ioo_subset_Icc_self hη
    have hTF : F (y t + dt * F (y t)) - (F (y t) + deriv F (y t) * (dt * F (y t))) =
        iteratedDeriv 2 F η * (dt * F (y t)) ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
        Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, add_sub_cancel_left,
        inv_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one] at hrem_F
      linarith
    have hdiff : y (t + dt) - heunStep F dt (y t) =
        iteratedDeriv 3 y ξ * dt ^ 3 / 6 -
          (dt / 2) * (iteratedDeriv 2 F η * (dt * F (y t)) ^ 2 / 2) := by
      rw [heunStep_apply, smul_eq_mul, smul_eq_mul]
      linear_combination hTy - (dt / 2) * hTF
    rw [hdiff]
    have hdt3 : 0 ≤ dt ^ 3 := by positivity
    have hFy2 : 0 ≤ F (y t) ^ 2 := sq_nonneg _
    calc
      |iteratedDeriv 3 y ξ * dt ^ 3 / 6 -
          (dt / 2) * (iteratedDeriv 2 F η * (dt * F (y t)) ^ 2 / 2)|
          ≤ |iteratedDeriv 3 y ξ * dt ^ 3 / 6| +
            |(dt / 2) * (iteratedDeriv 2 F η * (dt * F (y t)) ^ 2 / 2)| := abs_sub _ _
      _ = |iteratedDeriv 3 y ξ| * dt ^ 3 / 6 +
            |iteratedDeriv 2 F η| * F (y t) ^ 2 * dt ^ 3 / 4 := by
            have hsimp : (dt / 2) * (iteratedDeriv 2 F η * (dt * F (y t)) ^ 2 / 2) =
                iteratedDeriv 2 F η * F (y t) ^ 2 * dt ^ 3 / 4 := by ring
            rw [hsimp, abs_div, abs_div, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg hdt3, abs_of_nonneg hFy2,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      _ ≤ M_y * dt ^ 3 / 6 + M_F * F (y t) ^ 2 * dt ^ 3 / 4 := by
            have h1 : |iteratedDeriv 3 y ξ| * dt ^ 3 ≤ M_y * dt ^ 3 :=
              mul_le_mul_of_nonneg_right (hMy ξ hξ_mem) hdt3
            have h2 : |iteratedDeriv 2 F η| * (F (y t) ^ 2 * dt ^ 3) ≤
                M_F * (F (y t) ^ 2 * dt ^ 3) :=
              mul_le_mul_of_nonneg_right (hMF η hη_mem) (mul_nonneg hFy2 hdt3)
            linarith
      _ = (M_y / 6 + M_F * F (y t) ^ 2 / 4) * dt ^ 3 := by ring

/-- Boundary artificial viscosity term `ν (Δx / Δt) (ζ_{i+1} - 2 ζ_i + ζ_{i-1})` added near the
contact boundary in the MacCormack corrector (Section 4.1, Remark). -/
def artificialViscosityTerm (ν dt dx : ℝ) (ζ : ℤ → ℝ) (i : ℤ) : ℝ :=
  ν * (dx / dt) * (ζ (i + 1) - 2 * ζ i + ζ (i - 1))

@[simp]
theorem artificialViscosityTerm_apply (ν dt dx : ℝ) (ζ : ℤ → ℝ) (i : ℤ) :
    artificialViscosityTerm ν dt dx ζ i =
      ν * (dx / dt) * (ζ (i + 1) - 2 * ζ i + ζ (i - 1)) := by rfl

/-- Rewriting the artificial viscosity term as `ν (Δx³ / Δt)` times the centered discrete
second derivative `(ζ_{i+1} - 2 ζ_i + ζ_{i-1}) / Δx²` (Section 4.1, Remark). -/
theorem artificialViscosityTerm_eq_second_diff {ν dt dx : ℝ} (hdx : dx ≠ 0) (ζ : ℤ → ℝ) (i : ℤ) :
    artificialViscosityTerm ν dt dx ζ i =
      ν * (dx ^ 3 / dt) * ((ζ (i + 1) - 2 * ζ i + ζ (i - 1)) / dx ^ 2) := by
  rw [artificialViscosityTerm_apply]
  field_simp [hdx]

/-- At fixed CFL ratio `Δx / Δt = c`, the effective viscosity coefficient `ν Δx³ / Δt` equals
`ν c Δx²`, confirming that the boundary artificial viscosity preserves second-order accuracy
(Section 4.1, Remark). -/
theorem artificialViscosity_coeff_order_two {ν dt dx c : ℝ} (hdt : dt ≠ 0) (hratio : dx / dt = c) :
    ν * (dx ^ 3 / dt) = ν * c * dx ^ 2 := by
  have hdx : dx = c * dt := by
    rw [← hratio, div_mul_cancel₀ _ hdt]
  rw [hdx]
  field_simp [hdt]

end Papers.arxiv_2307_01749
