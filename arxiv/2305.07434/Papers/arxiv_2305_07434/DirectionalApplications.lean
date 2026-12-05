module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.BranchCutTheorems
public import Papers.arxiv_2305_07434.QuadraticFormAndSpherical

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Directional Distribution Applications: Bingham and Kent (`§§3.1, 3.4`)

Formalizes Sections 3.1 and 3.4 of Kume, Sei, and Wood, *"A branch cut approach to the
probability density and distribution functions of a linear combination of central and non-central
Chi-square random variables"* (`arXiv:2305.07434v1`, `Univariate_integral_reduced.tex:979-1009,
1086-1110`) under standard Lean axioms:

1. **Bingham distribution (`§3.1`, `eqn:Bingh`, `eqn:explicit:c4`)**:
   * `binghamConst_diagonal_branchCut_eq`, `binghamConst_diagonal_branchCut_even`,
     `binghamConst_diagonal_branchCut_odd`: general-`p` branch-cut integral formulas for
     `binghamConst (Matrix.diagonal θ)` and any `StrictMono θ`.
   * `binghamConst_fin_three_eq`: explicit `p = 3` trigonometric and improper-integral formula.
   * `binghamConst_fin_four_eq_trig`, `binghamConst_fin_four_eq_unit_interval`: explicit `p = 4`
     `[0, π / 2]` trigonometric and `[0, 1]` algebraic integral forms (`eqn:explicit:c4`).
2. **Kent distribution (`§3.4`, `p = 3`)**:
   * `kent_p3_const_repaired`: repaired contour-plus-unbounded integral representation for
     `θ = ![θ₁, θ₁ + α, θ₁ + 2 * α]`, `γ = ![0, γ₂, 0]`, `α / 2 < r < α`.
   * `kent_p3_printed_disproof`: concrete refutation of the printed `L1103-1104` formula at
     `θ₁ = 0, α = 2, γ₂ = 0, r = 3 / 2`.

## Source correspondence & errata

* `Univariate_integral_reduced.tex:979-1009` (`eqn:Bingh`, `p = 3`, `eqn:explicit:c4`).
* `Univariate_integral_reduced.tex:1086-1110`: the printed formula `L1103` has prefactor
  `-r * exp (-α / 2) / (2 * π)` instead of `+r * exp (-α / 2) / 2` and omits the circular
  Jacobian factor `i * exp (i * u)` (writing `-Im(...)` instead of `+Re(exp (i * u) * ...)`).
  At `θ₁ = 0, α = 2, γ₂ = 0, r = 3 / 2`, conjugation symmetry `u ↦ 2 * π - u` forces the printed
  `Im` integral to vanish identically, making the printed RHS strictly negative while the true
  normalizing constant is strictly positive.
-/

public section

open scoped Pointwise

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Interval NNReal Topology

namespace Papers.arxiv_2305_07434

/-! ### 1. Bingham Distribution (`§3.1`, `eqn:Bingh`, `eqn:explicit:c4`) -/

section BinghamApplications

private lemma fisherBinghamConst_sigma_fin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ γ : ι → ℝ) :
    fisherBinghamConst (Matrix.diagonal fun p : Σ _ : ι, Fin 1 ↦ θ p.1)
        (WithLp.toLp 2 fun p : Σ _ : ι, Fin 1 ↦ γ p.1) =
      fisherBinghamConst (Matrix.diagonal θ) (WithLp.toLp 2 γ) := by
  let e : (Σ _ : ι, Fin 1) ≃ ι :=
    ⟨fun p ↦ p.1, fun i ↦ ⟨i, 0⟩, fun ⟨_, j⟩ ↦ by fin_cases j; rfl, fun _ ↦ rfl⟩
  simpa [show θ ∘ e = fun p : Σ _ : ι, Fin 1 ↦ θ p.1 from rfl,
    show γ ∘ e = fun p : Σ _ : ι, Fin 1 ↦ γ p.1 from rfl] using
    fisherBinghamConst_diagonal_equiv e θ γ

private lemma binghamConst_sigma_fin_one {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    binghamConst (Matrix.diagonal fun p : Σ _ : ι, Fin 1 ↦ θ p.1) =
      binghamConst (Matrix.diagonal θ) := by
  have h := fisherBinghamConst_sigma_fin_one θ (0 : ι → ℝ)
  rw [show (WithLp.toLp 2 fun p : Σ _ : ι, Fin 1 ↦ (0 : ι → ℝ) p.1) = 0 from by ext p; simp,
    show WithLp.toLp 2 (0 : ι → ℝ) = 0 from by ext i; simp] at h
  simpa [binghamConst_def] using h

private lemma diag_add_smul_one_dir {α : Type*} [DecidableEq α] (f : α → ℝ) (c : ℝ) :
    Matrix.diagonal (fun i ↦ f i + c) = Matrix.diagonal f + c • (1 : Matrix α α ℝ) := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma setIntegral_image_add_right {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℝ → ℝ) (c : ℝ) :
    (∫ t in (fun x : ℝ ↦ x + c) '' s, f t) = ∫ t in s, f (t + c) := by
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hs
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).add_const c).hasDerivWithinAt)
    (fun x _ y _ h ↦ add_right_cancel h)]
  simp only [abs_one, one_smul]

private lemma branchCutIntegral_add_const {p : ℕ} (θ : Fin p → ℝ) (k : ℕ) (c : ℝ) :
    branchCutIntegral (fun i ↦ θ i + c) k 1 = Real.exp (-c) * branchCutIntegral θ k 1 := by
  by_cases hk : 2 * k + 1 < p
  · rw [branchCutIntegral_of_lt _ hk 1, branchCutIntegral_of_lt _ hk 1, ← integral_const_mul]
    have him : (fun x : ℝ ↦ x + c) '' Ioo (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩) =
        Ioo (θ ⟨2 * k, by omega⟩ + c) (θ ⟨2 * k + 1, hk⟩ + c) := by
      ext t; refine ⟨fun ⟨x, hx, he⟩ ↦ by subst he; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        fun ht ↦ ⟨t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_add_cancel t c⟩⟩
    rw [← him, setIntegral_image_add_right measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hp : (∏ i : Fin p, (θ i + c - (t + c))) = ∏ i : Fin p, (θ i - t) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hp, show -1 * (t + c) = -c + -1 * t by ring, Real.exp_add, mul_div_assoc']
  · simp [branchCutIntegral_of_le _ (not_lt.mp hk) 1]

private lemma unboundedBranchCutIntegral_add_const {k : ℕ} (θ : Fin (2 * k + 1) → ℝ) (c : ℝ) :
    unboundedBranchCutIntegral (fun i ↦ θ i + c) 1 =
      Real.exp (-c) * unboundedBranchCutIntegral θ 1 := by
  rw [unboundedBranchCutIntegral_def, unboundedBranchCutIntegral_def, ← integral_const_mul]
  have him : (fun x : ℝ ↦ x + c) '' Ioi (θ (Fin.last (2 * k))) =
      Ioi (θ (Fin.last (2 * k)) + c) := by
    ext t; refine ⟨fun ⟨x, hx, he⟩ ↦ by subst he; exact add_lt_add_left (mem_Ioi.mp hx) c,
      fun ht ↦ ⟨t - c, by rw [mem_Ioi] at ht ⊢; linarith, sub_add_cancel t c⟩⟩
  rw [← him, setIntegral_image_add_right measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hp : (∏ i : Fin (2 * k + 1), (θ i + c - (t + c))) = ∏ i : Fin (2 * k + 1), (θ i - t) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hp, show -1 * (t + c) = -c + -1 * t by ring, Real.exp_add, mul_div_assoc']

private lemma binghamConst_diagonal_branchCut_of_pos {p : ℕ} (hp : 0 < p) {θ : Fin p → ℝ}
    (hθ : StrictMono θ) (hpos : ∀ i, 0 < θ i) :
    binghamConst (Matrix.diagonal θ) =
      2 * Real.pi ^ ((p : ℝ) / 2 - 1) *
        ((∑ k ∈ Finset.range (p / 2), (-1 : ℝ) ^ k * branchCutIntegral θ k 1) +
          if hk : Odd p then
            (-1 : ℝ) ^ (p / 2) *
              unboundedBranchCutIntegral (k := p / 2)
                (θ ∘ Fin.cast (by
                  have := Nat.div_add_mod p 2; rw [Nat.odd_iff.mp hk] at this; omega)) 1
          else 0) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hb := binghamConst_eq_chiSquaredLinCombPDFReal_one hpos (fun _ : Fin p ↦ Nat.one_pos)
  rw [binghamConst_sigma_fin_one θ, theorem_two_pdf hθ hpos one_pos] at hb
  have hsum : (∑ _ : Fin p, ((1 : ℕ) : ℝ)) / 2 = (p : ℝ) / 2 := by simp
  have hprod : (∏ i : Fin p, θ i ^ (((1 : ℕ) : ℝ) / 2)) = ∏ i : Fin p, Real.sqrt (θ i) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_one, Real.sqrt_eq_rpow]
  have hne : (∏ i : Fin p, Real.sqrt (θ i)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hpos i)).ne'
  have hpi : Real.pi ^ ((p : ℝ) / 2) * Real.pi⁻¹ = Real.pi ^ ((p : ℝ) / 2 - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add Real.pi_pos, Real.rpow_neg_one]
  rw [hsum, hprod] at hb
  rw [hb]
  set S : ℝ := (∑ k ∈ Finset.range (p / 2), (-1 : ℝ) ^ k * branchCutIntegral θ k 1) +
    if hk : Odd p then
      (-1 : ℝ) ^ (p / 2) *
        unboundedBranchCutIntegral (k := p / 2)
          (θ ∘ Fin.cast (by
            have := Nat.div_add_mod p 2; rw [Nat.odd_iff.mp hk] at this; omega)) 1
    else 0
  calc 2 * Real.pi ^ ((p : ℝ) / 2) * (1 / ∏ i : Fin p, Real.sqrt (θ i)) *
        (((∏ i : Fin p, Real.sqrt (θ i)) / Real.pi) * S)
      = 2 * (Real.pi ^ ((p : ℝ) / 2) * Real.pi⁻¹) *
          (((∏ i : Fin p, Real.sqrt (θ i))⁻¹ * ∏ i : Fin p, Real.sqrt (θ i)) * S) := by
        simp only [div_eq_mul_inv, one_mul]; ring
    _ = 2 * Real.pi ^ ((p : ℝ) / 2 - 1) * S := by
        rw [inv_mul_cancel₀ hne, one_mul, hpi]

/-- **Equation `(11)` (`eqn:Bingh`)**: general-`p` branch-cut integral representation of the
diagonal Bingham normalizing constant `binghamConst (Matrix.diagonal θ)` on `S^{p - 1}` for any
strictly increasing parameter vector `θ : Fin p → ℝ` (`Univariate_integral_reduced.tex:983`). -/
theorem binghamConst_diagonal_branchCut_eq {p : ℕ} (hp : 0 < p) {θ : Fin p → ℝ}
    (hθ : StrictMono θ) :
    binghamConst (Matrix.diagonal θ) =
      2 * Real.pi ^ ((p : ℝ) / 2 - 1) *
        ((∑ k ∈ Finset.range (p / 2), (-1 : ℝ) ^ k * branchCutIntegral θ k 1) +
          if hk : Odd p then
            (-1 : ℝ) ^ (p / 2) *
              unboundedBranchCutIntegral (k := p / 2)
                (θ ∘ Fin.cast (by
                  have := Nat.div_add_mod p 2; rw [Nat.odd_iff.mp hk] at this; omega)) 1
          else 0) := by
  let c : ℝ := 1 - θ ⟨0, hp⟩
  let θ' : Fin p → ℝ := fun i ↦ θ i + c
  have hθ' : StrictMono θ' := fun i j hij ↦ by dsimp [θ']; linarith [hθ hij]
  have hpos' : ∀ i : Fin p, 0 < θ' i := fun i ↦ by
    have hle := hθ.monotone (show (⟨0, hp⟩ : Fin p) ≤ i from Nat.zero_le i.val)
    dsimp [θ', c]; linarith
  have hshift := binghamConst_add_smul_one (Matrix.diagonal θ) c
  rw [← diag_add_smul_one_dir] at hshift
  have hb : binghamConst (Matrix.diagonal θ) = Real.exp c * binghamConst (Matrix.diagonal θ') := by
    rw [hshift, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hb, binghamConst_diagonal_branchCut_of_pos hp hθ' hpos']
  have hfin : (∑ k ∈ Finset.range (p / 2), (-1 : ℝ) ^ k * branchCutIntegral θ' k 1) =
      Real.exp (-c) * ∑ k ∈ Finset.range (p / 2), (-1 : ℝ) ^ k * branchCutIntegral θ k 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [branchCutIntegral_add_const θ k c]; ring
  have hunb : (if hk : Odd p then (-1 : ℝ) ^ (p / 2) * unboundedBranchCutIntegral (k := p / 2)
          (θ' ∘ Fin.cast (by
            have := Nat.div_add_mod p 2; rw [Nat.odd_iff.mp hk] at this; omega)) 1
        else 0) =
      Real.exp (-c) * (if hk : Odd p then
          (-1 : ℝ) ^ (p / 2) * unboundedBranchCutIntegral (k := p / 2)
            (θ ∘ Fin.cast (by
              have := Nat.div_add_mod p 2; rw [Nat.odd_iff.mp hk] at this; omega)) 1
        else 0) := by
    split_ifs with hk
    · change (-1 : ℝ) ^ (p / 2) *
          unboundedBranchCutIntegral (fun i ↦ (θ ∘ Fin.cast _) i + c) 1 = _
      rw [unboundedBranchCutIntegral_add_const]; ring
    · ring
  rw [hfin, hunb, ← mul_add, mul_left_comm (2 * Real.pi ^ ((p : ℝ) / 2 - 1)),
    ← mul_assoc (Real.exp c), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Even-dimension specialization (`p = 2 * k`) of `binghamConst_diagonal_branchCut_eq`. -/
theorem binghamConst_diagonal_branchCut_even {k : ℕ} (hk : 0 < k) {θ : Fin (2 * k) → ℝ}
    (hθ : StrictMono θ) :
    binghamConst (Matrix.diagonal θ) =
      2 * Real.pi ^ ((k : ℝ) - 1) *
        ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * branchCutIntegral θ r 1 := by
  have h := binghamConst_diagonal_branchCut_eq (p := 2 * k) (by omega) hθ
  have hnot : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩
  simp only [hnot, ↓reduceDIte, add_zero, show ((2 * k : ℕ) : ℝ) / 2 = k by push_cast; ring,
    show (2 * k) / 2 = k by omega] at h
  exact h

/-- Odd-dimension specialization (`p = 2 * k + 1`) of `binghamConst_diagonal_branchCut_eq`. -/
theorem binghamConst_diagonal_branchCut_odd {k : ℕ} {θ : Fin (2 * k + 1) → ℝ}
    (hθ : StrictMono θ) :
    binghamConst (Matrix.diagonal θ) =
      2 * Real.pi ^ ((k : ℝ) - 1 / 2) *
        ((∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * branchCutIntegral θ r 1) +
          (-1 : ℝ) ^ k * unboundedBranchCutIntegral θ 1) := by
  have h := binghamConst_diagonal_branchCut_eq (p := 2 * k + 1) (by omega) hθ
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hcast : ∀ {k₁ : ℕ} (hc : 2 * k₁ + 1 = 2 * k + 1),
      unboundedBranchCutIntegral (θ ∘ Fin.cast hc) 1 = unboundedBranchCutIntegral θ 1 :=
    fun {k₁} _ ↦ by cases (by omega : k₁ = k); congr 1
  simp only [hodd, ↓reduceDIte, show (2 * k + 1) / 2 = k by omega, hcast,
    show ((2 * k + 1 : ℕ) : ℝ) / 2 - 1 = (k : ℝ) - 1 / 2 by push_cast; ring] at h
  exact h

/-- **Section 3.1 (`p = 3` Bingham normalizing constant)** (`Univariate_integral_reduced.tex:989`):
explicit trigonometric and improper Gaussian-square integral expression for `C(θ) / (4 * √π)`. -/
theorem binghamConst_fin_three_eq {θ : Fin 3 → ℝ} (hθ : StrictMono θ) :
    binghamConst (Matrix.diagonal θ) / (4 * Real.sqrt Real.pi) =
      Real.exp (-θ 0) *
        (∫ u in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-(θ 1 - θ 0) * Real.sin u ^ 2) /
            Real.sqrt (θ 2 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2)) -
      Real.exp (-θ 2) *
        ∫ u in Ioi (0 : ℝ),
          Real.exp (-u ^ 2) / Real.sqrt ((θ 2 - θ 0 + u ^ 2) * (θ 2 - θ 1 + u ^ 2)) := by
  have h := binghamConst_diagonal_branchCut_odd (k := 1) hθ
  rw [Finset.sum_range_one, pow_zero, one_mul, pow_one,
    branchCutIntegral_eq_trig hθ (k := 0) (by decide) 1,
    unboundedBranchCutIntegral_eq hθ (s := 1) one_pos] at h
  have hf1 : (Finset.univ.filter fun i : Fin 3 ↦ i.val ≠ 2 * 0 ∧ i.val ≠ 2 * 0 + 1) =
      {2} := by decide
  have hf2 : (Finset.univ.filter fun i : Fin 3 ↦ i ≠ (2 : Fin 3)) = {0, 1} := by decide
  simp only [show (⟨2 * 0, by decide⟩ : Fin 3) = 0 from rfl,
    show (⟨2 * 0 + 1, by decide⟩ : Fin 3) = 1 from rfl, show Fin.last 2 = (2 : Fin 3) from rfl,
    hf1, hf2, Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    neg_mul, one_mul, Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at h
  have hi : (∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-((θ 1 - θ 0) * Real.sin u ^ 2)) /
          Real.sqrt (θ 2 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2)) =
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-(θ 1 - θ 0) * Real.sin u ^ 2) /
          Real.sqrt (θ 2 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [neg_mul]
  rw [hi] at h
  rw [h, show (4 * Real.sqrt Real.pi : ℝ) = (2 * Real.sqrt Real.pi) * 2 by ring,
    mul_div_mul_left _ _ (by positivity : (2 * Real.sqrt Real.pi : ℝ) ≠ 0)]
  ring

/-- **Section 3.1 (`p = 4` Bingham, Equation `eqn:explicit:c4`, trigonometric form)**
(`Univariate_integral_reduced.tex:999`): `C(θ) / (4 * π)` as a difference of two `[0, π / 2]`
trigonometric integrals. -/
theorem binghamConst_fin_four_eq_trig {θ : Fin 4 → ℝ} (hθ : StrictMono θ) :
    binghamConst (Matrix.diagonal θ) / (4 * Real.pi) =
      Real.exp (-θ 0) *
        (∫ u in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-(θ 1 - θ 0) * Real.sin u ^ 2) /
            Real.sqrt ((θ 2 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2) *
              (θ 3 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2))) -
      Real.exp (-θ 2) *
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-(θ 3 - θ 2) * Real.sin u ^ 2) /
            Real.sqrt ((θ 0 - θ 2 * Real.cos u ^ 2 - θ 3 * Real.sin u ^ 2) *
              (θ 1 - θ 2 * Real.cos u ^ 2 - θ 3 * Real.sin u ^ 2)) := by
  have h := binghamConst_diagonal_branchCut_even (k := 2) (by decide) hθ
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
    branchCutIntegral_eq_trig hθ (k := 0) (by decide) 1,
    branchCutIntegral_eq_trig hθ (k := 1) (by decide) 1] at h
  have hf0 : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 * 0 ∧ i.val ≠ 2 * 0 + 1) =
      {2, 3} := by decide
  have hf1 : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 * 1 ∧ i.val ≠ 2 * 1 + 1) =
      {0, 1} := by decide
  simp only [show (⟨2 * 0, by decide⟩ : Fin 4) = 0 from rfl,
    show (⟨2 * 0 + 1, by decide⟩ : Fin 4) = 1 from rfl,
    show (⟨2 * 1, by decide⟩ : Fin 4) = 2 from rfl,
    show (⟨2 * 1 + 1, by decide⟩ : Fin 4) = 3 from rfl,
    hf0, hf1, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1), neg_mul, one_mul, Nat.cast_ofNat,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
  have hi0 : (∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-((θ 1 - θ 0) * Real.sin u ^ 2)) /
          Real.sqrt ((θ 2 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2) *
            (θ 3 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2))) =
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-(θ 1 - θ 0) * Real.sin u ^ 2) /
          Real.sqrt ((θ 2 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2) *
            (θ 3 - θ 0 * Real.cos u ^ 2 - θ 1 * Real.sin u ^ 2)) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [neg_mul]
  have hi1 : (∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-((θ 3 - θ 2) * Real.sin u ^ 2)) /
          Real.sqrt ((θ 0 - θ 2 * Real.cos u ^ 2 - θ 3 * Real.sin u ^ 2) *
            (θ 1 - θ 2 * Real.cos u ^ 2 - θ 3 * Real.sin u ^ 2))) =
      ∫ u in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-(θ 3 - θ 2) * Real.sin u ^ 2) /
          Real.sqrt ((θ 0 - θ 2 * Real.cos u ^ 2 - θ 3 * Real.sin u ^ 2) *
            (θ 1 - θ 2 * Real.cos u ^ 2 - θ 3 * Real.sin u ^ 2)) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [neg_mul]
  rw [hi0, hi1] at h
  rw [h, show (4 * Real.pi : ℝ) = (2 * Real.pi) * 2 by ring,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  ring

/-- **Section 3.1 (`p = 4` Bingham, Equation `eqn:explicit:c4`, `[0, 1]` algebraic form)**
(`Univariate_integral_reduced.tex:1002-1005`): `C(θ) / (4 * π)` as a difference of two `[0, 1]`
algebraic branch-cut integrals. -/
theorem binghamConst_fin_four_eq_unit_interval {θ : Fin 4 → ℝ} (hθ : StrictMono θ) :
    binghamConst (Matrix.diagonal θ) / (4 * Real.pi) =
      (Real.exp (-θ 0) / 2) *
        (∫ u in (0 : ℝ)..1,
          Real.exp (-u * (θ 1 - θ 0)) /
            Real.sqrt (u * (1 - u) *
              (θ 2 - θ 0 - u * (θ 1 - θ 0)) * (θ 3 - θ 0 - u * (θ 1 - θ 0)))) -
      (Real.exp (-θ 2) / 2) *
        ∫ u in (0 : ℝ)..1,
          Real.exp (-u * (θ 3 - θ 2)) /
            Real.sqrt (u * (1 - u) *
              (θ 0 - θ 2 - u * (θ 3 - θ 2)) * (θ 1 - θ 2 - u * (θ 3 - θ 2))) := by
  have h := binghamConst_diagonal_branchCut_even (k := 2) (by decide) hθ
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
    branchCutIntegral_eq_unit_interval hθ (k := 0) (by decide) 1,
    branchCutIntegral_eq_unit_interval hθ (k := 1) (by decide) 1] at h
  have hf0 : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 * 0 ∧ i.val ≠ 2 * 0 + 1) =
      {2, 3} := by decide
  have hf1 : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 * 1 ∧ i.val ≠ 2 * 1 + 1) =
      {0, 1} := by decide
  simp only [show (⟨2 * 0, by decide⟩ : Fin 4) = 0 from rfl,
    show (⟨2 * 0 + 1, by decide⟩ : Fin 4) = 1 from rfl,
    show (⟨2 * 1, by decide⟩ : Fin 4) = 2 from rfl,
    show (⟨2 * 1 + 1, by decide⟩ : Fin 4) = 3 from rfl,
    hf0, hf1, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1), neg_mul, one_mul, Nat.cast_ofNat,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
  have hi0 : (∫ u in (0 : ℝ)..1, Real.exp (-(u * (θ 1 - θ 0))) /
        Real.sqrt (u * (1 - u) *
          ((θ 2 - θ 0 - u * (θ 1 - θ 0)) * (θ 3 - θ 0 - u * (θ 1 - θ 0))))) =
      ∫ u in (0 : ℝ)..1, Real.exp (-u * (θ 1 - θ 0)) /
        Real.sqrt (u * (1 - u) *
          (θ 2 - θ 0 - u * (θ 1 - θ 0)) * (θ 3 - θ 0 - u * (θ 1 - θ 0))) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [neg_mul, mul_assoc (u * (1 - u))]
  have hi1 : (∫ u in (0 : ℝ)..1, Real.exp (-(u * (θ 3 - θ 2))) /
        Real.sqrt (u * (1 - u) *
          ((θ 0 - θ 2 - u * (θ 3 - θ 2)) * (θ 1 - θ 2 - u * (θ 3 - θ 2))))) =
      ∫ u in (0 : ℝ)..1, Real.exp (-u * (θ 3 - θ 2)) /
        Real.sqrt (u * (1 - u) *
          (θ 0 - θ 2 - u * (θ 3 - θ 2)) * (θ 1 - θ 2 - u * (θ 3 - θ 2))) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [neg_mul, mul_assoc (u * (1 - u))]
  rw [hi0, hi1] at h
  rw [h, show (4 * Real.pi : ℝ) = (2 * Real.pi) * 2 by ring,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  ring

end BinghamApplications

/-! ### 2. Kent Distribution (`§3.4`, `p = 3`) and Printed `L1103` Disproof -/

section KentApplications

private lemma branchCutIntegrand_add_sub {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ)
    (γ : Fin p → ℝ) (c : ℝ) (t : ℂ) :
    branchCutIntegrand (fun i ↦ θ i + c) n γ (t - (c : ℂ)) =
      branchCutIntegrand θ n γ t := by
  rw [branchCutIntegrand_def, branchCutIntegrand_def]
  have ha : ∀ x : ℝ, ((x + c : ℝ) : ℂ) + (t - (c : ℂ)) = (x : ℂ) + t := fun x ↦ by
    push_cast; ring
  have hsum : (∑ i : Fin p, ((γ i : ℂ) ^ 2) / (4 * (((θ i + c : ℝ) : ℂ) + (t - (c : ℂ))))) =
      ∑ i : Fin p, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + t)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [ha (θ i)]
  have hpow : (∏ i : Fin p, ((((θ i + c : ℝ) : ℂ) + (t - (c : ℂ))) ^ (n i / 2 : ℕ))⁻¹) =
      ∏ i : Fin p, (((θ i : ℂ) + t) ^ (n i / 2 : ℕ))⁻¹ :=
    Finset.prod_congr rfl fun i _ ↦ by rw [ha (θ i)]
  have hpair :
      ((finiteBranchCutPairs (fun i ↦ θ i + c) n).map
          fun ab ↦ pairInvSqrt ab.1 ab.2 (t - (c : ℂ))).prod =
        ((finiteBranchCutPairs θ n).map fun ab ↦ pairInvSqrt ab.1 ab.2 t).prod := by
    rw [finiteBranchCutPairs_def, finiteBranchCutPairs_def, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun q _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [pairInvSqrt_def, pairInvSqrt_def, ha (θ q.1), ha (θ q.2)]
  have hunb :
      ((unboundedBranchCutStart (fun i ↦ θ i + c) n).elim 1 fun d ↦
          Complex.exp (-(1 / 2 : ℂ) * Complex.log ((d : ℂ) + (t - (c : ℂ))))) =
        (unboundedBranchCutStart θ n).elim 1 fun d ↦
          Complex.exp (-(1 / 2 : ℂ) * Complex.log ((d : ℂ) + t)) := by
    rw [unboundedBranchCutStart_def, unboundedBranchCutStart_def]
    cases oddTail (oddIndices n) with
    | none => rfl
    | some k => simp only [Option.map_some, Option.elim_some, ha (θ k)]
  rw [hsum, hpow, hpair, hunb]

private lemma oddIndices_fin3_ones : oddIndices (fun _ : Fin 3 ↦ 1) = [0, 1, 2] := by
  rw [oddIndices_def]; decide

private lemma oddIndices_fin3_vec : oddIndices (![1, 1, 1] : Fin 3 → ℕ) = [0, 1, 2] := by
  rw [oddIndices_def]; decide

private lemma evenIndices_fin3_ones : evenIndices (fun _ : Fin 3 ↦ 1) = [] := by
  rw [evenIndices_def]; decide

private lemma kent_sphere_notMem_singularSet {θ₀ α r : ℝ} (hr_lo : α / 2 < r)
    (hr_hi : r < α) {n : Fin 3 → ℕ} (hodd : oddIndices n = [0, 1, 2]) {z : ℂ}
    (hz : ‖z - (-(θ₀ + α / 2 : ℝ) : ℂ)‖ = r) :
    z ∉ integrandSingularSet ![θ₀, θ₀ + α, θ₀ + 2 * α] n := by
  intro hzs
  rw [integrandSingularSet_def, branchCutSegments_def, finiteBranchCutPairs_def,
    unboundedBranchCutStart_def, hodd, pairAdjacent_cons_cons, pairAdjacent_singleton,
    oddTail_cons_cons, oddTail_singleton, List.map_cons, List.map_nil, Option.map_some,
    Option.elim_some] at hzs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hzs
  have hnorm (x : ℝ) : ‖(x : ℂ) - (-(θ₀ + α / 2 : ℝ) : ℂ)‖ = |x + (θ₀ + α / 2)| := by
    rw [sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  rcases hzs with (hfin | hunb) | ⟨i, rfl⟩
  · simp only [List.mem_singleton, iUnion_iUnion_eq_left] at hfin
    rcases hfin with ⟨x, hx, rfl⟩
    rw [hnorm] at hz
    have hle : |x + (θ₀ + α / 2)| ≤ α / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  · rcases hunb with ⟨x, hx, rfl⟩
    rw [hnorm, abs_of_neg (by linarith [mem_Iic.mp hx])] at hz
    linarith [mem_Iic.mp hx]
  · rw [show -(![θ₀, θ₀ + α, θ₀ + 2 * α] i : ℂ) = ((-![θ₀, θ₀ + α, θ₀ + 2 * α] i : ℝ) : ℂ)
      from by push_cast; rfl, hnorm] at hz
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hz
      rw [abs_of_pos (by linarith)] at hz; linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hz
      rw [abs_of_neg (by linarith)] at hz; linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val] at hz
      rw [abs_of_neg (by linarith)] at hz; linarith

private lemma kent_circleCycle_isIn {α r : ℝ} (hα : 0 < α) (hr_lo : α / 2 < r) (hr_hi : r < α) :
    TauCeti.Contour.Cycle.IsIn (TauCeti.Contour.circleCycle (-(α / 2 + 1 : ℂ)) r)
      ((integrandSingularSet ![1, 1 + α, 1 + 2 * α] (fun _ ↦ 1))ᶜ) := by
  rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle,
    abs_of_pos (lt_trans (half_pos hα) hr_lo)]
  intro z hz
  rw [Metric.mem_sphere, Complex.dist_eq] at hz
  refine kent_sphere_notMem_singularSet hr_lo hr_hi oddIndices_fin3_ones ?_
  rw [show (-(1 + α / 2 : ℝ) : ℂ) = -(α / 2 + 1 : ℂ) by push_cast; ring]
  exact hz

private lemma kent_circleCycle_winding_eq {α r δ ν : ℝ} (hα : 0 < α) (hr_lo : α / 2 < r)
    (hr_hi : r < α) (hδ0 : 0 < δ) (hδ : δ < α) (hν : 0 < ν) :
    let θ' : Fin 3 → ℝ := ![1, 1 + α, 1 + 2 * α]
    ∀ z ∈ integrandSingularSet θ' (fun _ ↦ 1),
      TauCeti.Contour.Cycle.windingNumber z (finiteCutCycleSum θ' (fun _ ↦ 1) δ ν) =
        TauCeti.Contour.Cycle.windingNumber z
          (TauCeti.Contour.circleCycle (-(α / 2 + 1 : ℂ)) r) := by
  intro θ' z hz
  have hθ' : StrictMono θ' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [θ'] <;> linarith
  have hsep : ∀ d : ℝ, d < α → ∀ i j : Fin 3, i ≠ j → d < |θ' i - θ' j| := fun d hd i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [θ'] <;>
      first | (rw [abs_of_pos (by linarith)]; linarith) | (rw [abs_of_neg (by linarith)]; linarith)
  have hsep_r := hsep (α / 2) (by linarith)
  have hsep_d := hsep δ hδ
  have htype0 : typeOnePoleCycleSum θ' (fun _ ↦ 1) (α / 2) = 0 := by
    simp [typeOnePoleCycleSum_def, typeOnePoleCycles_def, typeOnePoles_def, evenIndices_fin3_ones]
  have hunb_eq : unboundedBranchCutSet θ' (fun _ ↦ 1) =
      ((↑) : ℝ → ℂ) '' Iic (-(1 + 2 * α)) := by
    rw [unboundedBranchCutSet_def, unboundedBranchCutStart_def, oddIndices_fin3_ones,
      oddTail_cons_cons, oddTail_singleton, Option.map_some, Option.elim_some]
    simp [θ']
  have hdist_r (x : ℝ) : dist (x : ℂ) (-(α / 2 + 1 : ℂ)) = |x + (α / 2 + 1)| := by
    rw [Complex.dist_eq, sub_neg_eq_add,
      show (α / 2 + 1 : ℂ) = ((α / 2 + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have hr_pos : 0 < r := lt_trans (half_pos hα) hr_lo
  by_cases hunb : z ∈ unboundedBranchCutSet θ' (fun _ ↦ 1)
  · have hL := windingNumber_sum_cycles_eq_zero (ν := ν) hθ' (fun _ ↦ 1) (half_pos hα) hsep_r
      hδ0 hsep_d hunb
    rw [htype0, add_zero] at hL
    rw [hunb_eq] at hunb
    rcases hunb with ⟨x, hx, rfl⟩
    have hdist : r < dist (x : ℂ) (-(α / 2 + 1 : ℂ)) := by
      rw [hdist_r, abs_of_neg (by linarith [mem_Iic.mp hx])]; linarith [mem_Iic.mp hx]
    rw [hL, TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr_pos.le hdist]
  · have hL := windingNumber_sum_cycles_eq_one hθ' (fun _ ↦ 1) (half_pos hα) hsep_r hδ0 hsep_d hν
      ⟨hz, hunb⟩
    rw [htype0, add_zero] at hL
    rw [integrandSingularSet_def, branchCutSegments_def, ← unboundedBranchCutSet_def,
      finiteBranchCutPairs_def, oddIndices_fin3_ones, pairAdjacent_cons_cons,
      pairAdjacent_singleton] at hz
    simp only [θ', List.map_cons, List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
      List.mem_singleton, iUnion_iUnion_eq_left] at hz
    rcases hz with (⟨x, hx, rfl⟩ | hz_unb) | ⟨i, rfl⟩
    · have hle : |x + (α / 2 + 1)| ≤ α / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hL, TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by rw [hdist_r]; linarith)]
    · exact (hunb hz_unb).elim
    · have hi2 : i ≠ 2 := fun hi ↦ hunb (by
        rw [hunb_eq, hi]; exact ⟨-(1 + 2 * α), le_rfl, by simp⟩)
      have hdist : dist (-(θ' i : ℂ)) (-(α / 2 + 1 : ℂ)) < r := by
        rw [show -(θ' i : ℂ) = ((-θ' i : ℝ) : ℂ) by push_cast; rfl, hdist_r]
        fin_cases i
        · simp only [θ', Fin.zero_eta, Matrix.cons_val_zero]
          rw [abs_of_pos (by linarith)]; linarith
        · simp only [θ', Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [abs_of_neg (by linarith)]; linarith
        · exact absurd rfl hi2
      rw [hL, TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hdist]

private lemma kent_circleCycle_integral_eq {α r : ℝ} (γ₂ : ℝ) :
    TauCeti.Contour.Cycle.integral
        (fun t ↦ branchCutIntegrand ![1, 1 + α, 1 + 2 * α] (fun _ ↦ 1) ![0, γ₂, 0] t *
          Complex.exp t)
        (TauCeti.Contour.circleCycle (-(α / 2 + 1 : ℂ)) r) =
      (r : ℂ) * Complex.I * Complex.exp (-1) * Complex.exp (-(α / 2 : ℂ)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (r * Complex.exp (Complex.I * u) + Complex.I * u) *
            branchCutIntegrand ![0, α, 2 * α] ![1, 1, 1] ![0, γ₂, 0]
              (-(α / 2 : ℂ) + r * Complex.exp (Complex.I * u)) := by
  rw [TauCeti.Contour.Cycle.integral_circleCycle, circleIntegral.eq_1,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [deriv_circleMap, circleMap_zero, smul_eq_mul]
  have hmap : circleMap (-(α / 2 + 1 : ℂ)) r u =
      (-(α / 2 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) - ((1 : ℝ) : ℂ) := by
    rw [circleMap]; push_cast; ring_nf
  have hθ : (![1, 1 + α, 1 + 2 * α] : Fin 3 → ℝ) =
      fun i : Fin 3 ↦ (![0, α, 2 * α] : Fin 3 → ℝ) i + 1 := by
    ext i; fin_cases i <;> simp <;> ring
  have hn : (fun _ : Fin 3 ↦ (1 : ℕ)) = ![1, 1, 1] := by ext i; fin_cases i <;> rfl
  rw [hmap, hθ, branchCutIntegrand_add_sub, hn]
  have hexp : Complex.exp ((-(α / 2 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) -
        ((1 : ℝ) : ℂ)) =
      Complex.exp (-1) * Complex.exp (-(α / 2 : ℂ)) *
        Complex.exp ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ)) + Complex.I * (u : ℂ)) =
      Complex.exp ((r : ℂ) * Complex.exp (Complex.I * (u : ℂ))) *
        Complex.exp ((u : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp, hexp2]; ring

private lemma kent_vertical_edge_tendsto_zero {α : ℝ} (hα : 0 < α) (γ₂ : ℝ) :
    let θ' : Fin 3 → ℝ := ![1, 1 + α, 1 + 2 * α]
    let γ : Fin 3 → ℝ := ![0, γ₂, 0]
    let x_split : ℝ := -(1 + 2 * α) + α / 2
    let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θ' (fun _ ↦ 1) γ t * Complex.exp t
    Tendsto (fun ν : ℝ ↦ Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro θ' γ x_split f
  let C : ℝ := Real.exp (∑ i : Fin 3, γ i ^ 2 / (4 * (α / 2))) *
    (α / 2) ^ (-((∑ _ : Fin 3, ((1 : ℕ) : ℝ)) / 2)) * Real.exp x_split
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ ν : ℝ, 0 < ν →
      ‖Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (2 * ν) := by
    intro ν hν
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := -ν) (b := ν)
      (C := C) ?_).trans_eq (by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos two_pos hν)])
    have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae] with y hy _
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp, show ((x_split : ℂ) + (y : ℂ) * Complex.I).re = x_split by simp]
    have hnb := norm_branchCutIntegrand_le_of_norm_add_ge θ' (fun _ ↦ 1) γ (half_pos hα)
      (by simpa using hy : ((x_split : ℂ) + (y : ℂ) * Complex.I).im ≠ 0) fun i ↦ by
      refine le_trans ?_ (by
        simpa using Complex.abs_re_le_norm ((θ' i : ℂ) + ((x_split : ℂ) + (y : ℂ) * Complex.I)))
      fin_cases i
      · simp only [θ', x_split, Fin.zero_eta, Matrix.cons_val_zero]
        rw [abs_of_neg (by linarith)]; linarith
      · simp only [θ', x_split, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_of_neg (by linarith)]; linarith
      · simp only [θ', x_split, Fin.reduceFinMk, Matrix.cons_val]
        rw [abs_of_pos (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
  have hlim0 : Tendsto (fun ν : ℝ ↦ C * (2 * ν)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (Continuous.continuousAt (by fun_prop) :
        ContinuousAt (fun ν : ℝ ↦ C * (2 * ν)) 0).tendsto)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun _ hν ↦ hbound _ hν) hlim0)

private lemma kent_norm_integrand_le {α : ℝ} (hα : 0 < α) (γ₂ : ℝ) {x y : ℝ}
    (hx : x ≤ -(1 + 2 * α) + α / 2) (hxne : 1 + 2 * α + x ≠ 0) (hy : y ≠ 0) :
    ‖branchCutIntegrand ![1, 1 + α, 1 + 2 * α] (fun _ ↦ 1) ![0, γ₂, 0]
        ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (α / 2)⁻¹ * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) := by
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im ≠ 0 := by simpa using hy
  rw [norm_branchCutIntegrand_of_im_ne_zero ![1, 1 + α, 1 + 2 * α] (fun _ ↦ 1) ![0, γ₂, 0] him,
    Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Nat.cast_one,
    Complex.zero_re, zero_add, add_zero]
  have hquad_re : (((γ₂ : ℂ) ^ 2) / (4 * (((1 + α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)))).re
      ≤ 0 := by
    let w : ℂ := 4 * (((1 + α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I))
    have hw : w.re < 0 := by simp [w]; linarith
    rw [show ((γ₂ : ℂ) ^ 2) = ((γ₂ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ₂) hw.le)
      (Complex.normSq_nonneg w)
  have hexp : Real.exp
      ((((γ₂ : ℂ) ^ 2) / (4 * (((1 + α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)))).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr hquad_re
  have hre0 : α / 2 ≤ ‖((1 : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have hre : |1 + x| ≤ ‖((1 : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
      simpa using Complex.abs_re_le_norm (((1 : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I))
    exact le_trans (by rw [abs_of_neg (by linarith)]; linarith) hre
  have hre1 : α / 2 ≤ ‖((1 + α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have hre : |1 + α + x| ≤ ‖((1 + α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
      simpa [add_assoc] using
        Complex.abs_re_le_norm (((1 + α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I))
    exact le_trans (by rw [abs_of_neg (by linarith)]; linarith) hre
  have hre2 : |1 + 2 * α + x| ≤ ‖((1 + 2 * α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
    simpa [add_assoc] using
      Complex.abs_re_le_norm (((1 + 2 * α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I))
  have hf0 := Real.rpow_le_rpow_of_nonpos (half_pos hα) hre0 (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  have hf1 := Real.rpow_le_rpow_of_nonpos (half_pos hα) hre1 (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  have hf2 := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hxne) hre2 (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  have hsq : (α / 2) ^ (-(1 / 2 : ℝ)) * (α / 2) ^ (-(1 / 2 : ℝ)) = (α / 2)⁻¹ := by
    rw [← Real.rpow_add (half_pos hα), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  calc Real.exp (((γ₂ : ℂ) ^ 2 / (4 * (((1 + α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)))).re) *
        (‖(1 : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) *
          ‖((1 + α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)) *
          ‖((1 + 2 * α : ℝ) : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ (-(1 / 2 : ℝ)))
      ≤ 1 * ((α / 2) ^ (-(1 / 2 : ℝ)) * (α / 2) ^ (-(1 / 2 : ℝ)) *
          |1 + 2 * α + x| ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul (by push_cast at hexp ⊢; exact hexp)
          (mul_le_mul (mul_le_mul (by simpa using hf0) hf1 (by positivity) (by positivity)) hf2
            (by positivity) (by positivity))
          (by positivity) zero_le_one
    _ = (α / 2)⁻¹ * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) := by rw [one_mul, hsq]

private lemma integrableOn_abs_add_rpow_neg_half (c a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |c + x| ^ (-(1 / 2 : ℝ))) (Ioc a b) := by
  let M : ℝ := max |c + a| |c + b|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hp : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Icc 0 M) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hn : IntegrableOn (fun u : ℝ ↦ (-u) ^ (-(1 / 2 : ℝ))) (Icc (-M) 0) := by
    have h := hp.comp_neg
    rwa [show (-Icc 0 M : Set ℝ) = Icc (-M) 0 from by
      ext u; simp only [Set.mem_neg, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
        linarith] at h
  have habs : IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Icc (-M) M) := by
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hM) hM]
    refine IntegrableOn.union
      (hn.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu; rw [abs_of_nonpos hu.2]))
      (hp.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu; rw [abs_of_nonneg hu.1]))
  refine (((habs.integrable_indicator measurableSet_Icc).comp_add_right c).integrableOn
    (s := Icc a b) |>.mono_set Ioc_subset_Icc_self).congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  have hx' := Ioc_subset_Icc_self hx
  have h1 : x + c ≤ M := by
    rcases le_total 0 (x + c) with hxc | hxc
    · exact (by linarith [hx'.2] : x + c ≤ c + b).trans ((le_abs_self _).trans (le_max_right _ _))
    · exact hxc.trans hM
  have h2 : -M ≤ x + c := by
    rcases le_total (x + c) 0 with hxc | hxc
    · have : -(x + c) ≤ M := (by linarith [hx'.1] : -(x + c) ≤ -(c + a)).trans
        ((neg_le_abs _).trans (le_max_left _ _))
      linarith
    · exact (neg_nonpos.mpr hM).trans hxc
  dsimp only
  rw [Set.indicator_of_mem (show x + c ∈ Icc (-M) M from ⟨h2, h1⟩), add_comm x c]

private lemma kent_repar_integrableOn {α : ℝ} (hα : 0 < α) (γ₂ : ℝ) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
        Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2))) (Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2) / Real.sqrt (2 * α ^ 2)) (Ioi 0) :=
    (((integrable_exp_neg_mul_sq one_pos).integrableOn (s := Ioi 0)).div_const
      (Real.sqrt (2 * α ^ 2))).congr (Eventually.of_forall fun u ↦ by simp)
  refine hdom.mono' ?_ ?_
  · have hn : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) :=
      Continuous.rexp (Continuous.sub (by fun_prop) (continuous_const.div (by fun_prop)
        fun u ↦ by positivity))
    exact (ContinuousOn.div hn.continuousOn (Continuous.continuousOn (by fun_prop))
      fun u _ ↦ (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u])).ne').aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u]))

private lemma kent_unbounded_pt (α γ₂ u : ℝ) (hu : 0 < u) :
    (2 * u) *
        (Real.exp (-(1 + 2 * α) - u ^ 2) *
            Real.exp (γ₂ ^ 2 / (4 * (1 + α + (-(1 + 2 * α) - u ^ 2)))) /
          Real.sqrt (-∏ i : Fin 3,
            ((![1, 1 + α, 1 + 2 * α] : Fin 3 → ℝ) i + (-(1 + 2 * α) - u ^ 2)))) =
      2 * Real.exp (-1 - 2 * α) *
        (Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
          Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2))) := by
  have hprod : -∏ i : Fin 3,
      ((![1, 1 + α, 1 + 2 * α] : Fin 3 → ℝ) i + (-(1 + 2 * α) - u ^ 2)) =
      u ^ 2 * ((α + u ^ 2) * (2 * α + u ^ 2)) := by
    rw [Fin.prod_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsqrt : Real.sqrt (-∏ i : Fin 3,
      ((![1, 1 + α, 1 + 2 * α] : Fin 3 → ℝ) i + (-(1 + 2 * α) - u ^ 2))) =
      u * Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2)) := by
    rw [hprod, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le]
  have hexp : Real.exp (-(1 + 2 * α) - u ^ 2) *
        Real.exp (γ₂ ^ 2 / (4 * (1 + α + (-(1 + 2 * α) - u ^ 2)))) =
      Real.exp (-1 - 2 * α) * Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [show 4 * (1 + α + (-(1 + 2 * α) - u ^ 2)) = -(4 * (α + u ^ 2)) by ring, div_neg]; ring
  rw [hsqrt, hexp]; field_simp [hu.ne']

private lemma kent_unbounded_image (α : ℝ) :
    (fun u : ℝ ↦ -(1 + 2 * α) - u ^ 2) '' Ioi 0 = Iio (-(1 + 2 * α)) := by
  ext x; simp only [mem_image, mem_Ioi, mem_Iio]
  exact ⟨fun ⟨u, hu, he⟩ ↦ by nlinarith, fun hx ↦ ⟨Real.sqrt (-(1 + 2 * α) - x),
    Real.sqrt_pos.mpr (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩⟩

private lemma kent_unbounded_integrableOn {α : ℝ} (hα : 0 < α) (γ₂ : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
        Real.sqrt (-∏ i : Fin 3, ((![1, 1 + α, 1 + 2 * α] : Fin 3 → ℝ) i + x)))
      (Iio (-(1 + 2 * α))) := by
  rw [← kent_unbounded_image α]
  refine (MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    (f := fun u : ℝ ↦ -(1 + 2 * α) - u ^ 2) (f' := fun u ↦ -(2 * u)) (s := Ioi 0)
    measurableSet_Ioi
    (fun u _ ↦ by simpa using (((hasDerivAt_pow 2 u).const_sub (-(1 + 2 * α))).hasDerivWithinAt))
    (fun _ hu _ hv huv ↦ by nlinarith [hu.out, hv.out])
    (g := fun x : ℝ ↦ Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
      Real.sqrt (-∏ i : Fin 3, ((![1, 1 + α, 1 + 2 * α] : Fin 3 → ℝ) i + x)))).mpr ?_
  refine ((kent_repar_integrableOn hα γ₂).const_mul (2 * Real.exp (-1 - 2 * α))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [neg_neg, smul_eq_mul]
  exact (kent_unbounded_pt α γ₂ u hu).symm

private lemma kent_unbounded_repar {α : ℝ} (γ₂ : ℝ) :
    (∫ x in Iio (-(1 + 2 * α)),
        Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
          Real.sqrt (-∏ i : Fin 3, ((![1, 1 + α, 1 + 2 * α] : Fin 3 → ℝ) i + x))) =
      2 * Real.exp (-1 - 2 * α) *
        ∫ u in Ioi (0 : ℝ),
          Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
            Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2)) := by
  rw [← kent_unbounded_image α,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ by simpa using (((hasDerivAt_pow 2 u).const_sub (-(1 + 2 * α))).hasDerivWithinAt))
      (fun u hu v hv huv ↦ by
        have hsq : u ^ 2 = v ^ 2 := by linarith
        exact (sq_eq_sq₀ hu.out.le hv.out.le).mp hsq),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [abs_of_neg (neg_lt_zero.mpr (mul_pos two_pos hu)), neg_neg, smul_eq_mul,
    kent_unbounded_pt α γ₂ u hu]

private lemma kent_tendsto_add_mul_I_cpow_neg_half {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun ν : ℝ ↦ ((a : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((if a < 0 then -Complex.I else (1 : ℂ)) *
        ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hslit : ((-a : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [ha_neg])
    have hu_cont : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ))) ((-a : ℝ) : ℂ) :=
      ((differentiableAt_id (𝕜 := ℂ)).cpow_const hslit).continuousAt
    have hu_lim : Tendsto
        (fun ν : ℝ ↦ (((-a : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (((-a : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)))) :=
      hu_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (Continuous.continuousAt (by fun_prop) :
          ContinuousAt (fun ν : ℝ ↦ ((-a : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) 0).tendsto))
    have hrew : ∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ),
        ((a : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
          (((-a : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * (-Complex.I) := by
      filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      let u : ℂ := ((-a : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I
      have hu_im : u.im < 0 := by simp [u, hν]
      have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_im
      have hw_eq : (a : ℂ) + (ν : ℂ) * Complex.I = -u := by dsimp [u]; push_cast; ring
      have hw_ne : (a : ℂ) + (ν : ℂ) * Complex.I ≠ 0 := hw_eq ▸ neg_ne_zero.mpr hu_ne
      have hlog : Complex.log ((a : ℂ) + (ν : ℂ) * Complex.I) =
          Complex.log u + (Real.pi : ℂ) * Complex.I := by
        apply Complex.ext
        · rw [hw_eq, Complex.add_re, Complex.log_re, Complex.log_re, norm_neg]; simp
        · rw [Complex.log_im, Complex.add_im, Complex.log_im, hw_eq,
            Complex.arg_neg_eq_arg_add_pi_of_im_neg hu_im]; simp
      rw [Complex.cpow_def_of_ne_zero hw_ne, hlog, add_mul, Complex.exp_add,
        ← Complex.cpow_def_of_ne_zero hu_ne]
      congr 1
      rw [show (Real.pi : ℂ) * Complex.I * -(1 / 2 : ℂ) =
        (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
    have hval : ((-a : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (-Complex.I) =
        (if a < 0 then -Complex.I else (1 : ℂ)) * ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      simp only [ha_neg, ↓reduceIte, abs_of_neg ha_neg]
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (neg_pos.mpr ha_neg).le]
      ring
    exact hval ▸ ((hu_lim.mul_const (-Complex.I)).congr' (EventuallyEq.symm hrew))
  · have hslit : (a : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [ha_pos])
    have ha_cont : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ))) (a : ℂ) :=
      ((differentiableAt_id (𝕜 := ℂ)).cpow_const hslit).continuousAt
    have hlim : Tendsto (fun ν : ℝ ↦ ((a : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℂ) ^ (-(1 / 2 : ℂ)))) :=
      ha_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (Continuous.continuousAt (by fun_prop) :
          ContinuousAt (fun ν : ℝ ↦ (a : ℂ) + (ν : ℂ) * Complex.I) 0).tendsto))
    have hval : (a : ℂ) ^ (-(1 / 2 : ℂ)) =
        (if a < 0 then -Complex.I else (1 : ℂ)) * ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      simp only [not_lt.mpr ha_pos.le, ↓reduceIte, one_mul, abs_of_pos ha_pos]
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ha_pos.le]
    exact hval ▸ hlim

private lemma kent_quad_exp_tendsto {a : ℝ} (ha : a ≠ 0) (γ₂ : ℝ) :
    Tendsto
      (fun ν : ℝ ↦ Complex.exp ((γ₂ : ℂ) ^ 2 / (4 * ((a : ℂ) + (ν : ℂ) * Complex.I))))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.exp (γ₂ ^ 2 / (4 * a)) : ℝ) : ℂ)) := by
  have hden : (4 : ℂ) * ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    simp [ha]
  have hc : ContinuousAt
      (fun ν : ℝ ↦ Complex.exp ((γ₂ : ℂ) ^ 2 / (4 * ((a : ℂ) + (ν : ℂ) * Complex.I)))) 0 :=
    ContinuousAt.cexp (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))) hden)
  rw [show ((Real.exp (γ₂ ^ 2 / (4 * a)) : ℝ) : ℂ) =
      Complex.exp ((γ₂ : ℂ) ^ 2 / (4 * ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) by
    rw [Complex.ofReal_exp]; push_cast; simp]
  exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto

private lemma kent_branchCut_factor_eq {α γ₂ x ν : ℝ} (hν : ν ≠ 0) :
    branchCutIntegrand ![1, 1 + α, 1 + 2 * α] (fun _ ↦ 1) ![0, γ₂, 0]
        ((x : ℂ) + (ν : ℂ) * Complex.I) * Complex.exp ((x : ℂ) + (ν : ℂ) * Complex.I) =
      Complex.exp ((γ₂ : ℂ) ^ 2 /
          (4 * (((1 + α + x : ℝ) : ℂ) + (ν : ℂ) * Complex.I))) *
        ((((1 + x : ℝ) : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
          ((((1 + α + x : ℝ) : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
            (((1 + 2 * α + x : ℝ) : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))) *
        Complex.exp ((x : ℂ) + (ν : ℂ) * Complex.I) := by
  rw [branchCutIntegrand_eq_naiveIntegrand_of_im_ne_zero ![1, 1 + α, 1 + 2 * α] (fun _ ↦ 1)
      ![0, γ₂, 0] (by simpa using hν),
    naiveIntegrand_def, Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_one]
  rw [div_eq_mul_inv _ (_ * _ * _), mul_inv, mul_inv]
  have hcp (a : ℝ) : (((a : ℂ) + ((x : ℂ) + (ν : ℂ) * Complex.I)) ^ ((1 : ℂ) / 2))⁻¹ =
      (((a + x : ℝ) : ℂ) + (ν : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
    rw [← Complex.cpow_neg]
    congr 1; push_cast; ring
  rw [hcp 1, hcp (1 + α), hcp (1 + 2 * α)]
  simp only [zero_div, zero_add, add_zero]
  push_cast
  simp only [add_assoc]
  ring

private lemma kent_pointwise_jump_tendsto {α : ℝ} (hα : 0 < α) {γ₂ x : ℝ}
    (hx : x ≤ -(1 + 2 * α) + α / 2) (h2 : 1 + 2 * α + x ≠ 0) :
    let θ' : Fin 3 → ℝ := ![1, 1 + α, 1 + 2 * α]
    let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θ' (fun _ ↦ 1) ![0, γ₂, 0] t * Complex.exp t
    Tendsto (fun ν : ℝ ↦ f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (if x < -(1 + 2 * α) then
        (2 * Complex.I : ℂ) *
          ((Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
            Real.sqrt (-∏ i : Fin 3, (θ' i + x)) : ℝ) : ℂ)
      else 0)) := by
  intro θ' f
  have hθ' : StrictMono θ' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [θ'] <;> linarith
  have h1a : 1 + α + x < 0 := by linarith
  have h0a : 1 + x < 0 := by linarith
  have hrew : ∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ),
      f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I) =
        2 * Complex.I * ((f ((x : ℂ) + (ν : ℂ) * Complex.I)).im : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
    simpa [f] using branchCutIntegrand_mul_cexp_sub_conj hθ' (fun _ ↦ 1) ![0, γ₂, 0] 1 x ν hν.ne'
  have hexp_lim : Tendsto (fun ν : ℝ ↦ Complex.exp ((x : ℂ) + (ν : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.exp x : ℝ) : ℂ)) := by
    rw [show ((Real.exp x : ℝ) : ℂ) = Complex.exp ((x : ℂ) + (0 : ℝ) * Complex.I) by
      rw [Complex.ofReal_exp]; simp]
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.continuousAt (by fun_prop) :
        ContinuousAt (fun ν : ℝ ↦ Complex.exp ((x : ℂ) + (ν : ℂ) * Complex.I)) 0).tendsto
  have hf_lim := (((kent_quad_exp_tendsto h1a.ne γ₂).mul
    ((kent_tendsto_add_mul_I_cpow_neg_half h0a.ne).mul
      ((kent_tendsto_add_mul_I_cpow_neg_half h1a.ne).mul
        (kent_tendsto_add_mul_I_cpow_neg_half h2)))).mul hexp_lim).congr'
    (EventuallyEq.symm (by
      filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      exact kent_branchCut_factor_eq hν.ne'))
  have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hf_lim
  by_cases hxc : x < -(1 + 2 * α)
  · have h2n : 1 + 2 * α + x < 0 := by linarith
    have hpos_prod : 0 < -(1 + x) * (-(1 + α + x) * -(1 + 2 * α + x)) :=
      mul_pos (neg_pos.mpr h0a) (mul_pos (neg_pos.mpr h1a) (neg_pos.mpr h2n))
    have hsqrt : |1 + x| ^ (-(1 / 2 : ℝ)) *
        (|1 + α + x| ^ (-(1 / 2 : ℝ)) * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ))) =
        (Real.sqrt (-∏ i : Fin 3, (θ' i + x)))⁻¹ := by
      rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        ← Real.mul_rpow (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        abs_of_neg h0a, abs_of_neg h1a, abs_of_neg h2n, Fin.prod_univ_three]
      simp only [θ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show -((1 + x) * (1 + α + x) * (1 + 2 * α + x)) =
          -(1 + x) * (-(1 + α + x) * -(1 + 2 * α + x)) by ring,
        Real.rpow_neg hpos_prod.le, Real.sqrt_eq_rpow]
    have him_val : ((((Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) : ℝ) : ℂ) *
        ((-Complex.I * ((|1 + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((-Complex.I * ((|1 + α + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (-Complex.I * ((|1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))) *
        ((Real.exp x : ℝ) : ℂ))).im =
        Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
          Real.sqrt (-∏ i : Fin 3, (θ' i + x)) := by
      have hI3 : (-Complex.I) * ((-Complex.I) * (-Complex.I)) = Complex.I := by
        calc (-Complex.I) * ((-Complex.I) * (-Complex.I))
            = -((Complex.I * Complex.I) * Complex.I) := by ring
          _ = Complex.I := by simp [Complex.I_mul_I]
      have hmul : ((Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) : ℝ) : ℂ) *
          ((-Complex.I * ((|1 + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            ((-Complex.I * ((|1 + α + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
              (-Complex.I * ((|1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))) *
          ((Real.exp x : ℝ) : ℂ) =
          ((Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
            Real.sqrt (-∏ i : Fin 3, (θ' i + x)) : ℝ) : ℂ) * Complex.I := by
        calc _ = ((Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) *
              (|1 + x| ^ (-(1 / 2 : ℝ)) * (|1 + α + x| ^ (-(1 / 2 : ℝ)) *
                |1 + 2 * α + x| ^ (-(1 / 2 : ℝ)))) * Real.exp x : ℝ) : ℂ) *
              ((-Complex.I) * ((-Complex.I) * (-Complex.I))) := by push_cast; ring
          _ = _ := by rw [hI3, hsqrt]; push_cast; rw [div_eq_mul_inv]; ring
      rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
    simp only [h0a, h1a, h2n, ↓reduceIte, him_val] at him_lim
    simp only [hxc, ↓reduceIte]
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_lim).const_mul
      (2 * Complex.I)).congr' (EventuallyEq.symm hrew)
  · have h2p : ¬(1 + 2 * α + x < 0) := not_lt.mpr (lt_of_le_of_ne (by linarith) h2.symm).le
    have him0 : ((((Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) : ℝ) : ℂ) *
        ((-Complex.I * ((|1 + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((-Complex.I * ((|1 + α + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            ((1 : ℂ) * ((|1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))) *
        ((Real.exp x : ℝ) : ℂ))).im = 0 := by
      have hreal : ((Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) : ℝ) : ℂ) *
          ((-Complex.I * ((|1 + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            ((-Complex.I * ((|1 + α + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
              ((1 : ℂ) * ((|1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))) *
          ((Real.exp x : ℝ) : ℂ) =
          ((-(Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) * |1 + x| ^ (-(1 / 2 : ℝ)) *
            |1 + α + x| ^ (-(1 / 2 : ℝ)) * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) *
            Real.exp x) : ℝ) : ℂ) := by
        calc _ = ((Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) * |1 + x| ^ (-(1 / 2 : ℝ)) *
              |1 + α + x| ^ (-(1 / 2 : ℝ)) * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) *
              Real.exp x : ℝ) : ℂ) * ((-Complex.I) * (-Complex.I)) := by push_cast; ring
          _ = _ := by rw [neg_mul_neg, Complex.I_mul_I]; push_cast; ring
      rw [hreal, Complex.ofReal_im]
    simp only [h0a, h1a, h2p, ↓reduceIte, him0] at him_lim
    simp only [hxc, ↓reduceIte]
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_lim).const_mul
      (2 * Complex.I)).congr' (EventuallyEq.symm hrew)

private lemma kent_unbounded_jump_tendsto {α : ℝ} (hα : 0 < α) (γ₂ : ℝ) :
    let θ' : Fin 3 → ℝ := ![1, 1 + α, 1 + 2 * α]
    let x_split : ℝ := -(1 + 2 * α) + α / 2
    let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θ' (fun _ ↦ 1) ![0, γ₂, 0] t * Complex.exp t
    Tendsto
      (fun ν : ℝ ↦ ∫ x in Iic x_split,
        (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * Complex.I : ℂ) *
        ((2 * Real.exp (-1 - 2 * α) * ∫ u in Ioi (0 : ℝ),
          Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
            Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2)) : ℝ) : ℂ))) := by
  intro θ' x_split f
  have hθ' : StrictMono θ' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [θ'] <;> linarith
  let A : ℝ := -(2 + 2 * α)
  let B : ℝ → ℝ := fun x ↦
    if x ≤ A then 2 * (α / 2)⁻¹ * Real.exp x
    else 2 * Real.exp x_split * (α / 2)⁻¹ * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ))
  have hB_int : IntegrableOn B (Iic x_split) := by
    rw [(Iic_union_Ioc_eq_Iic (by dsimp [A, x_split]; linarith : A ≤ x_split)).symm]
    refine IntegrableOn.union ?_ ?_
    · have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (-A)).comp_neg
      rw [show (-Ioi (-A) : Set ℝ) = Iio A from by ext x; simp] at hi
      have hi2 : IntegrableOn (fun x : ℝ ↦ 2 * (α / 2)⁻¹ * Real.exp x) (Iic A) := by
        refine ((hi.congr_set_ae Iio_ae_eq_Iic.symm).const_mul (2 * (α / 2)⁻¹)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
        simp [neg_mul]
      refine hi2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      simp [B, mem_Iic.mp hx]
    · refine ((integrableOn_abs_add_rpow_neg_half (1 + 2 * α) A x_split).const_mul
        (2 * Real.exp x_split * (α / 2)⁻¹)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp [B, not_le.mpr hx.1]
  have hae : ∀ᵐ x : ℝ ∂volume, 1 + 2 * α + x ≠ 0 := by
    rw [ae_iff, show {x : ℝ | ¬(1 + 2 * α + x ≠ 0)} = {-(1 + 2 * α)} by
      ext x; simp [add_eq_zero_iff_eq_neg'], Real.volume_singleton]
  let target : ℝ → ℂ := (Iio (-(1 + 2 * α))).indicator fun x ↦
    (2 * Complex.I : ℂ) *
      ((Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
        Real.sqrt (-∏ i : Fin 3, (θ' i + x)) : ℝ) : ℂ)
  have hcont_h : ∀ {ν : ℝ}, ν ≠ 0 → Continuous fun x : ℝ ↦
      f ((x : ℂ) + (ν : ℂ) * Complex.I) := fun {ν} hν ↦
    continuousOn_univ.mp
      (((branchCutIntegrand_differentiableOn hθ' (fun _ ↦ 1) ![0, γ₂, 0]).mul
        Complex.differentiable_exp.differentiableOn).continuousOn.comp
        (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (ν : ℂ) * Complex.I).continuousOn
        fun x _ ↦ notMem_integrandSingularSet_of_im_ne_zero (by simpa using hν))
  have hlim : Tendsto
      (fun ν : ℝ ↦ ∫ x in Iic x_split,
        (f ((x : ℂ) + (ν : ℂ) * Complex.I) - f ((x : ℂ) - (ν : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Iic x_split, target x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      have hc2 : Continuous fun x : ℝ ↦ f ((x : ℂ) - (ν : ℂ) * Complex.I) :=
        (hcont_h (neg_ne_zero.mpr hν.ne')).congr fun x ↦ by
          rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      exact ((hcont_h hν.ne').sub hc2).aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
      filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae] with x hx hne
      have hf_le : ∀ {σ : ℝ}, σ ≠ 0 →
          ‖f ((x : ℂ) + (σ : ℂ) * Complex.I)‖ ≤
            Real.exp x * ((α / 2)⁻¹ * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ))) := fun {σ} hσ ↦ by
        dsimp only [f]
        rw [norm_mul, Complex.norm_exp, show ((x : ℂ) + (σ : ℂ) * Complex.I).re = x by simp,
          mul_comm]
        exact mul_le_mul_of_nonneg_left
          (kent_norm_integrand_le hα γ₂ (mem_Iic.mp hx) hne hσ) (Real.exp_pos _).le
      have h1 := hf_le hν.ne'
      have h2 : ‖f ((x : ℂ) - (ν : ℂ) * Complex.I)‖ ≤
          Real.exp x * ((α / 2)⁻¹ * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ))) := by
        simpa [sub_eq_add_neg] using hf_le (neg_ne_zero.mpr hν.ne')
      by_cases hxA : x ≤ A
      · have hge1 : 1 ≤ |1 + 2 * α + x| := by
          rw [abs_of_neg (by dsimp [A] at hxA; linarith)]; dsimp [A] at hxA; linarith
        have hrp : |1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 (by norm_num)
        have hb1 : Real.exp x * ((α / 2)⁻¹ * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ))) ≤
            (α / 2)⁻¹ * Real.exp x := by
          rw [mul_comm (Real.exp x)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (inv_nonneg.mpr (half_pos hα).le) hrp) (Real.exp_pos _).le
        simp only [B, hxA, ↓reduceIte]
        exact (norm_sub_le _ _).trans (by linarith)
      · have hb2 : Real.exp x * ((α / 2)⁻¹ * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ))) ≤
            Real.exp x_split * (α / 2)⁻¹ * |1 + 2 * α + x| ^ (-(1 / 2 : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mem_Iic.mp hx)) (by positivity)
        simp only [B, hxA, ↓reduceIte]
        exact (norm_sub_le _ _).trans (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae] with x hx hne
      simpa [target, Set.indicator_apply] using
        kent_pointwise_jump_tendsto hα (mem_Iic.mp hx) hne (γ₂ := γ₂)
  have htarget_eq : (∫ x in Iic x_split, target x) =
      (2 * Complex.I : ℂ) *
        ((2 * Real.exp (-1 - 2 * α) * ∫ u in Ioi (0 : ℝ),
          Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
            Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2)) : ℝ) : ℂ) := by
    have hinter : Iic x_split ∩ Iio (-(1 + 2 * α)) = Iio (-(1 + 2 * α)) :=
      inter_eq_right.mpr fun x hx ↦ mem_Iic.mpr (by dsimp [x_split]; linarith [mem_Iio.mp hx])
    dsimp only [target]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Iio, hinter, integral_const_mul,
      show (∫ x in Iio (-(1 + 2 * α)),
          ((Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
            Real.sqrt (-∏ i : Fin 3, (θ' i + x)) : ℝ) : ℂ)) =
        ((∫ x in Iio (-(1 + 2 * α)),
          Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
            Real.sqrt (-∏ i : Fin 3, (θ' i + x)) : ℝ) : ℂ) from by
        simpa using Complex.ofRealCLM.integral_comp_comm (kent_unbounded_integrableOn hα γ₂),
      show (∫ x in Iio (-(1 + 2 * α)), Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
          Real.sqrt (-∏ i : Fin 3, (θ' i + x))) =
        ∫ x in Iio (-(1 + 2 * α)), Real.exp x * Real.exp (γ₂ ^ 2 / (4 * (1 + α + x))) /
          Real.sqrt (-∏ i : Fin 3, ((![1, 1 + α, 1 + 2 * α] : Fin 3 → ℝ) i + x)) from rfl,
      kent_unbounded_repar γ₂]
  exact htarget_eq ▸ hlim

/-- **Repaired Kent distribution (`p = 3`) normalizing constant**
(`Univariate_integral_reduced.tex:1086-1110`): for `θ = ![θ₁, θ₁ + α, θ₁ + 2 * α]` (`α > 0`),
`γ = ![0, γ₂, 0]`, and circular contour radius `α / 2 < r < α` enclosing the finite cut `[-α, 0]`,
`fisherBinghamConst (Matrix.diagonal θ) (WithLp.toLp 2 ![0, γ₂, 0]) / (2 * exp (-θ₁) * √π)`
equals `(r * exp (-α / 2) / 2) * ∫₀^{2π} Re(exp (r e^{iu} + iu) branchCutIntegrand ...) du`
minus `2 * exp (-2α) * ∫₀^∞ exp (-u² - γ₂² / (4(α + u²))) / √((α + u²)(2α + u²)) du`. -/
theorem kent_p3_const_repaired (θ₁ : ℝ) {α : ℝ} (hα : 0 < α) (γ₂ : ℝ) {r : ℝ}
    (hr_lo : α / 2 < r) (hr_hi : r < α) :
    let θ : Fin 3 → ℝ := ![θ₁, θ₁ + α, θ₁ + 2 * α]
    fisherBinghamConst (Matrix.diagonal θ) (WithLp.toLp 2 ![0, γ₂, 0]) /
        (2 * Real.exp (-θ₁) * Real.sqrt Real.pi) =
      (r * Real.exp (-(α / 2)) / 2) *
        (∫ u in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (r * Complex.exp (Complex.I * u) + Complex.I * u) *
            branchCutIntegrand ![0, α, 2 * α] ![1, 1, 1] ![0, γ₂, 0]
              (-(α / 2 : ℂ) + r * Complex.exp (Complex.I * u))).re) -
      2 * Real.exp (-2 * α) *
        ∫ u in Ioi (0 : ℝ),
          Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
            Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2)) := by
  intro θ
  let γ : Fin 3 → ℝ := ![0, γ₂, 0]
  let c : ℝ := 1 - θ₁
  let θ' : Fin 3 → ℝ := ![1, 1 + α, 1 + 2 * α]
  have hθ'_eq : (fun i : Fin 3 ↦ θ i + c) = θ' := by
    ext i; fin_cases i <;> simp [θ, θ', c] <;> ring
  have hθ'_pos : ∀ i : Fin 3, 0 < θ i + c := fun i ↦ by
    change 0 < (fun j ↦ θ j + c) i
    rw [hθ'_eq]; fin_cases i <;> simp [θ'] <;> linarith
  have hθ'_pos' : ∀ i : Fin 3, 0 < θ' i := fun i ↦ hθ'_eq ▸ hθ'_pos i
  have hθ' : StrictMono θ' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [θ'] <;> linarith
  have hθ'_pt : ∀ i : Fin 3, θ i + c = θ' i := fun i ↦ congrFun hθ'_eq i
  have hshift := fisherBinghamConst_shift_eq_chiSquaredLinCombPDFReal_one θ hθ'_pos
    (fun _ : Fin 3 ↦ Nat.one_pos) γ
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at hshift
  rw [hθ'_eq, fisherBinghamConst_sigma_fin_one θ γ] at hshift
  simp only [hθ'_pt] at hshift
  have hsum3 : (∑ _ : Fin 3, (1 : ℝ)) / 2 = 3 / 2 := by norm_num
  have hpi3 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hkap_inv : Real.exp (∑ i : Fin 3, γ i ^ 2 / (4 * θ' i)) /
      (∏ i : Fin 3, θ' i ^ ((1 : ℝ) / 2)) = (kappa θ' (fun _ ↦ 1) γ)⁻¹ := by
    rw [kappa_def]
    simp only [Nat.cast_one]
    rw [Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
  rw [hsum3, hpi3, hkap_inv] at hshift
  have hc_exp : Real.exp c = Real.exp 1 * Real.exp (-θ₁) := by
    rw [← Real.exp_add]; congr 1
  have hfb_eq : fisherBinghamConst (Matrix.diagonal θ) (WithLp.toLp 2 γ) /
      (2 * Real.exp (-θ₁) * Real.sqrt Real.pi) =
      Real.exp 1 * Real.pi * (kappa θ' (fun _ ↦ 1) γ)⁻¹ *
        chiSquaredLinCombPDFReal θ' (fun _ ↦ 1) γ 1 := by
    rw [hshift, hc_exp]; field_simp [(Real.exp_pos _).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  let f : ℂ → ℂ := fun t ↦ branchCutIntegrand θ' (fun _ ↦ 1) γ t * Complex.exp t
  let x_split : ℝ := -(1 + 2 * α) + α / 2
  have hc_unb : unboundedBranchCutStart θ' (fun _ ↦ 1) = some (1 + 2 * α) := by
    rw [unboundedBranchCutStart_def, oddIndices_fin3_ones, oddTail_cons_cons, oddTail_singleton]
    simp [θ']
  have hx_hi : ∀ i : Fin 3, θ' i < 1 + 2 * α → x_split < -(θ' i) := fun i hi ↦ by
    fin_cases i <;> dsimp [θ', x_split] at hi ⊢ <;> linarith
  have hsep : ∀ i j : Fin 3, i ≠ j → α / 2 < |θ' i - θ' j| := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [θ'] <;>
      first | (rw [abs_of_pos (by linarith)]; linarith) | (rw [abs_of_neg (by linarith)]; linarith)
  have htype0 : typeOnePoleCycleSum θ' (fun _ ↦ 1) (α / 2) = 0 := by
    simp [typeOnePoleCycleSum_def, typeOnePoleCycles_def, typeOnePoles_def, evenIndices_fin3_ones]
  let C_circ : ℂ := TauCeti.Contour.Cycle.integral f
    (TauCeti.Contour.circleCycle (-(α / 2 + 1 : ℂ)) r)
  have hconst : ∀ ν : ℝ, 0 < ν →
      ((chiSquaredLinCombPDFReal θ' (fun _ ↦ 1) γ 1 : ℝ) : ℂ) =
        ((kappa θ' (fun _ ↦ 1) γ : ℂ) / (2 * Real.pi * Complex.I)) *
          (C_circ - (∫ x in Iic x_split, (f ((x : ℂ) + (ν : ℂ) * Complex.I) -
            f ((x : ℂ) - (ν : ℂ) * Complex.I))) +
            Complex.I • ∫ y in (-ν)..ν, f ((x_split : ℂ) + (y : ℂ) * Complex.I)) := by
    intro ν hν
    have h1 := theorem_one_pdf_odd (by decide : 0 < 3) hθ' hθ'_pos' (fun _ ↦ Nat.one_pos) γ
      one_pos hc_unb (by dsimp [x_split]; linarith) hx_hi (half_pos hα) hsep (half_pos hα) hsep hν
    have hf_diff : DifferentiableOn ℂ f ((integrandSingularSet θ' (fun _ ↦ 1))ᶜ) :=
      (branchCutIntegrand_differentiableOn hθ' (fun _ ↦ 1) γ).mul
        Complex.differentiable_exp.differentiableOn
    have hswap : TauCeti.Contour.Cycle.integral f (finiteCutCycleSum θ' (fun _ ↦ 1) (α / 2) ν) =
        C_circ :=
      TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq isOpen_univ
        (isClosed_integrandSingularSet θ' (fun _ ↦ 1)) (hf_diff.mono fun _ h ↦ h.2)
        (TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
          ⟨trivial, TauCeti.Contour.Cycle.isIn_iff.mp
            (isIn_finiteCutCycleSum hθ' (fun _ ↦ 1) (half_pos hα) hsep hν) hz⟩)
        (TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
          ⟨trivial, TauCeti.Contour.Cycle.isIn_iff.mp (kent_circleCycle_isIn hα hr_lo hr_hi) hz⟩)
        (TauCeti.Contour.Cycle.isNullHomologous_univ _)
        (TauCeti.Contour.Cycle.isNullHomologous_univ _)
        (kent_circleCycle_winding_eq hα hr_lo hr_hi (half_pos hα) (by linarith) hν)
    simpa only [f, htype0, add_zero, hswap, Complex.ofReal_one, one_mul] using h1
  have hjump := kent_unbounded_jump_tendsto hα γ₂
  have hvert := kent_vertical_edge_tendsto_zero hα γ₂
  dsimp only at hjump hvert
  have hlim := (((tendsto_const_nhds (x := C_circ)).sub hjump).add hvert).const_mul
    ((kappa θ' (fun _ ↦ 1) γ : ℂ) / (2 * Real.pi * Complex.I))
  rw [add_zero] at hlim
  have heq := tendsto_nhds_unique
    ((tendsto_const_nhds (x := ((chiSquaredLinCombPDFReal θ' (fun _ ↦ 1) γ 1 : ℝ) : ℂ))
      (f := 𝓝[>] (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun _ hν ↦ hconst _ hν))
    hlim
  have hcirc := kent_circleCycle_integral_eq (α := α) (r := r) γ₂
  change C_circ = _ at hcirc
  rw [hcirc] at heq
  let I_circ : ℂ := ∫ u in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (r * Complex.exp (Complex.I * u) + Complex.I * u) *
      branchCutIntegrand ![0, α, 2 * α] ![1, 1, 1] ![0, γ₂, 0]
        (-(α / 2 : ℂ) + r * Complex.exp (Complex.I * u))
  let I_unb : ℝ := ∫ u in Ioi (0 : ℝ),
    Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
      Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2))
  have hkap_ne : (kappa θ' (fun _ ↦ 1) γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappa_pos hθ'_pos' (fun _ ↦ 1) γ).ne'
  have hmulC := congrArg (((Real.exp 1 * Real.pi : ℝ) : ℂ) *
    (kappa θ' (fun _ ↦ 1) γ : ℂ)⁻¹ * ·) heq
  have hLHS : ((Real.exp 1 * Real.pi : ℝ) : ℂ) * (kappa θ' (fun _ ↦ 1) γ : ℂ)⁻¹ *
      ((chiSquaredLinCombPDFReal θ' (fun _ ↦ 1) γ 1 : ℝ) : ℂ) =
      ((fisherBinghamConst (Matrix.diagonal θ) (WithLp.toLp 2 γ) /
        (2 * Real.exp (-θ₁) * Real.sqrt Real.pi) : ℝ) : ℂ) := by
    rw [hfb_eq]; push_cast; ring
  have hexp1 : Complex.exp 1 * Complex.exp (-1) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hRHS : ((Real.exp 1 * Real.pi : ℝ) : ℂ) * (kappa θ' (fun _ ↦ 1) γ : ℂ)⁻¹ *
      (((kappa θ' (fun _ ↦ 1) γ : ℂ) / (2 * Real.pi * Complex.I)) *
        ((r : ℂ) * Complex.I * Complex.exp (-1) * Complex.exp (-(α / 2 : ℂ)) * I_circ -
          (2 * Complex.I : ℂ) * ((2 * Real.exp (-1 - 2 * α) * I_unb : ℝ) : ℂ))) =
      ((r * Real.exp (-(α / 2)) / 2 : ℝ) : ℂ) * I_circ -
        ((2 * Real.exp (-2 * α) * I_unb : ℝ) : ℂ) := by
    have hpre : ((Real.exp 1 * Real.pi : ℝ) : ℂ) * (kappa θ' (fun _ ↦ 1) γ : ℂ)⁻¹ *
        ((kappa θ' (fun _ ↦ 1) γ : ℂ) / (2 * Real.pi * Complex.I)) =
        Complex.exp 1 / (2 * Complex.I) := by
      push_cast; field_simp [hkap_ne, Real.pi_ne_zero, Complex.I_ne_zero]
    have hexp_2a : Complex.exp (-1 - 2 * (α : ℂ)) =
        Complex.exp (-1) * Complex.exp (-2 * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [← mul_assoc, hpre, mul_sub]
    calc Complex.exp 1 / (2 * Complex.I) *
          ((r : ℂ) * Complex.I * Complex.exp (-1) * Complex.exp (-(α / 2 : ℂ)) * I_circ) -
        Complex.exp 1 / (2 * Complex.I) *
          ((2 * Complex.I : ℂ) * ((2 * Real.exp (-1 - 2 * α) * I_unb : ℝ) : ℂ))
      _ = (Complex.exp 1 * Complex.exp (-1)) * (Complex.I / (2 * Complex.I)) *
            ((r : ℂ) * Complex.exp (-(α / 2 : ℂ)) * I_circ) -
          (Complex.exp 1 * Complex.exp (-1)) * ((2 * Complex.I) / (2 * Complex.I)) *
            (2 * Complex.exp (-2 * (α : ℂ)) * (I_unb : ℂ)) := by
          push_cast; rw [hexp_2a]; ring
      _ = _ := by
          have hIhalf : Complex.I / (2 * Complex.I) = 1 / 2 := by field_simp [Complex.I_ne_zero]
          rw [hexp1, div_self (mul_ne_zero two_ne_zero Complex.I_ne_zero), hIhalf]
          push_cast; ring
  rw [hLHS, hRHS] at hmulC
  have hre := congrArg Complex.re hmulC
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  have hcirc_int : IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (r * Complex.exp (Complex.I * u) + Complex.I * u) *
        branchCutIntegrand ![0, α, 2 * α] ![1, 1, 1] ![0, γ₂, 0]
          (-(α / 2 : ℂ) + r * Complex.exp (Complex.I * u))) volume 0 (2 * Real.pi) := by
    have hθ₀ : StrictMono (![0, α, 2 * α] : Fin 3 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp <;> linarith
    refine ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      (ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
        ((branchCutIntegrand_differentiableOn hθ₀ ![1, 1, 1] ![0, γ₂, 0]).continuousOn.comp
          (Continuous.continuousOn (by fun_prop)) fun u _ ↦ by
          have hmem := kent_sphere_notMem_singularSet hr_lo hr_hi oddIndices_fin3_vec (by
            have hsub : -(α / 2 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * u) -
                (-(0 + α / 2 : ℝ) : ℂ) = (r : ℂ) * Complex.exp (Complex.I * u) := by
              push_cast; ring
            rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (lt_trans (half_pos hα) hr_lo), mul_comm Complex.I,
              Complex.norm_exp_ofReal_mul_I, mul_one])
          rwa [show (![0, 0 + α, 0 + 2 * α] : Fin 3 → ℝ) = ![0, α, 2 * α] by
            ext i; fin_cases i <;> simp] at hmem))
  have hre_int := Complex.reCLM.intervalIntegral_comp_comm hcirc_int
  simp only [Complex.reCLM_apply] at hre_int
  change ∫ u in (0 : ℝ)..(2 * Real.pi), _ = I_circ.re at hre_int
  rw [hre, hre_int]

private lemma kent_printed_poly_im (u : ℝ) :
    ((-(1 : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * u)) *
      ((1 : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * u)) *
      ((3 : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * u))).im =
      (3 / 2 : ℝ) * Real.sin u * (9 * Real.cos u ^ 2 + 9 * Real.cos u - 13 / 4) := by
  have hexp : Complex.exp (Complex.I * (u : ℂ)) =
      (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring_nf
  linear_combination (-(27 / 8 : ℝ)) * Real.sin u * Real.sin_sq_add_cos_sq u

private lemma finite_kent_printed_slit_exceptions :
    ({u ∈ Icc (0 : ℝ) (2 * Real.pi) |
      Real.sin u = 0 ∨ 9 * Real.cos u ^ 2 + 9 * Real.cos u - 13 / 4 = 0}).Finite := by
  have hsin : ({u ∈ Icc (0 : ℝ) (2 * Real.pi) | Real.sin u = 0}).Finite := by
    refine (Set.Finite.insert 0 (Set.Finite.insert Real.pi
      (Set.finite_singleton (2 * Real.pi)))).subset fun u ⟨huI, hsu⟩ ↦ ?_
    rcases eq_or_lt_of_le huI.1 with rfl | hu0
    · exact Or.inl rfl
    · rcases lt_trichotomy u Real.pi with hup | rfl | hup
      · exact absurd hsu (Real.sin_pos_of_mem_Ioo ⟨hu0, hup⟩).ne'
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le huI.2 with hu2p | hu2p
        · exact Or.inr (Or.inr hu2p)
        · have hsp : 0 < Real.sin (u - Real.pi) :=
            Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          rw [Real.sin_sub_pi] at hsp; linarith
  have hcos_sub : ∀ c : ℝ, ({u ∈ Icc (0 : ℝ) (2 * Real.pi) | Real.cos u = c}).Finite := fun c ↦ by
    have h1 : ({u ∈ Icc (0 : ℝ) Real.pi | Real.cos u = c}).Subsingleton := fun x hx y hy ↦
      Real.strictAntiOn_cos.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
    have h2 : ({u ∈ Icc Real.pi (2 * Real.pi) | Real.cos u = c}).Subsingleton := fun x hx y hy ↦ by
      have heq := Real.strictAntiOn_cos.injOn
        (⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩ : 2 * Real.pi - x ∈ Icc 0 Real.pi)
        (⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩ : 2 * Real.pi - y ∈ Icc 0 Real.pi)
        (by rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hx.2, hy.2])
      linarith
    refine (h1.finite.union h2.finite).subset fun u hu ↦ ?_
    rcases le_total u Real.pi with hup | hup
    · exact Or.inl ⟨⟨hu.1.1, hup⟩, hu.2⟩
    · exact Or.inr ⟨⟨hup, hu.1.2⟩, hu.2⟩
  have hquad : ({u ∈ Icc (0 : ℝ) (2 * Real.pi) |
      9 * Real.cos u ^ 2 + 9 * Real.cos u - 13 / 4 = 0}).Finite := by
    refine ((hcos_sub (-1 / 2 + Real.sqrt (11 / 18))).union
      (hcos_sub (-1 / 2 - Real.sqrt (11 / 18)))).subset fun u hu ↦ ?_
    have hsq : (Real.cos u + 1 / 2) ^ 2 = (Real.sqrt (11 / 18)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; linarith [hu.2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact Or.inl ⟨hu.1, by linarith⟩
    · exact Or.inr ⟨hu.1, by linarith⟩
  exact (hsin.union hquad).subset fun u hu ↦ by
    rcases hu.2 with h | h
    · exact Or.inl ⟨hu.1, h⟩
    · exact Or.inr ⟨hu.1, h⟩

/-- **Concrete disproof of the printed Kent `p = 3` formula**
(`Univariate_integral_reduced.tex:1103-1104`) at `θ₁ = 0, α = 2, γ₂ = 0, r = 3 / 2`: all
standing assumptions (`0 < α`, `α / 2 < r < α`) hold, conjugation symmetry `u ↦ 2 * π - u` forces
the printed `Im` integral over `[0, 2π]` to vanish identically, making the printed RHS strictly
negative while the true LHS is strictly positive. -/
theorem kent_p3_printed_disproof :
    let θ₁ : ℝ := 0
    let α : ℝ := 2
    let γ₂ : ℝ := 0
    let r : ℝ := 3 / 2
    let θ : Fin 3 → ℝ := ![θ₁, θ₁ + α, θ₁ + 2 * α]
    let lhs : ℝ :=
      fisherBinghamConst (Matrix.diagonal θ) (WithLp.toLp 2 ![0, γ₂, 0]) /
        (2 * Real.exp (-θ₁) * Real.sqrt Real.pi)
    let printedCircle : ℝ :=
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp
            ((γ₂ : ℂ) ^ 2 / (4 * ((α / 2 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * u))) +
              (r : ℂ) * Complex.exp (Complex.I * u)) /
          Complex.sqrt
            ((-(α / 2 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * u)) *
              ((α / 2 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * u)) *
              ((3 * α / 2 : ℂ) + (r : ℂ) * Complex.exp (Complex.I * u)))).im
    let printedRHS : ℝ :=
      (-(r * Real.exp (-(α / 2))) / (2 * Real.pi)) * printedCircle -
        2 * Real.exp (-(2 * α)) *
          ∫ u in Ioi (0 : ℝ),
            Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
              Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2))
    0 < α ∧ α / 2 < r ∧ r < α ∧
      printedCircle = 0 ∧ printedRHS < 0 ∧ 0 < lhs ∧ lhs ≠ printedRHS := by
  intro θ₁ α γ₂ r θ lhs printedCircle printedRHS
  have hstand : 0 < α ∧ α / 2 < r ∧ r < α := by dsimp [α, r]; norm_num
  let P : ℝ → ℂ := fun u ↦
    (-(1 : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * u)) *
      ((1 : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * u)) *
      ((3 : ℂ) + ((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * u))
  let F : ℝ → ℂ := fun u ↦
    Complex.exp (((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * u)) / Complex.sqrt (P u)
  have hprinted_eq : printedCircle = ∫ u in (0 : ℝ)..(2 * Real.pi), (F u).im := by
    dsimp [printedCircle, F, P, γ₂, α, r]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    norm_num
  have hexp_conj (u : ℝ) : Complex.exp (Complex.I * ((2 * Real.pi - u : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (u : ℂ))) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      show Complex.I * ((2 * Real.pi - u : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I + (-Complex.I * (u : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hP_conj (u : ℝ) : P (2 * Real.pi - u) = starRingEnd ℂ (P u) := by
    simp only [P, map_mul, map_add, map_neg, map_one, map_ofNat, Complex.conj_ofReal, hexp_conj]
  let S₀ : Set ℝ := {u ∈ Icc (0 : ℝ) (2 * Real.pi) |
    Real.sin u = 0 ∨ 9 * Real.cos u ^ 2 + 9 * Real.cos u - 13 / 4 = 0}
  have hnot : ∀ᵐ u : ℝ ∂volume, u ∉ S₀ :=
    ae_iff.mpr (by
      simp only [not_not, Set.ofPred_mem_eq]
      exact finite_kent_printed_slit_exceptions.measure_zero volume)
  have hae_neg :
      ∀ᵐ u : ℝ ∂volume, u ∈ Ι 0 (2 * Real.pi) → (F (2 * Real.pi - u)).im = -(F u).im := by
    filter_upwards [hnot] with u hu hI
    rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hI
    have him_ne : (P u).im ≠ 0 := by
      rw [kent_printed_poly_im]
      intro him0
      apply hu
      refine ⟨Ioc_subset_Icc_self hI, ?_⟩
      rcases mul_eq_zero.mp him0 with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr h2
    have hsqrt_conj :
        Complex.sqrt (P (2 * Real.pi - u)) = starRingEnd ℂ (Complex.sqrt (P u)) := by
      have hhalf : (2⁻¹ : ℂ) = starRingEnd ℂ (2⁻¹ : ℂ) := by rw [map_inv₀, map_ofNat]
      rw [hP_conj, Complex.sqrt, Complex.sqrt,
        Complex.conj_cpow (P u) (2⁻¹ : ℂ) (Complex.slitPlane_arg_ne_pi (Or.inr him_ne)),
        ← hhalf]
    have hexp_c :
        Complex.exp (((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi - u : ℝ) : ℂ))) =
        starRingEnd ℂ (Complex.exp (((3 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, hexp_conj]
    have hF_conj : F (2 * Real.pi - u) = starRingEnd ℂ (F u) := by
      dsimp only [F]; rw [hexp_c, hsqrt_conj, ← map_div₀]
    rw [hF_conj, Complex.conj_im]
  have hcirc_zero : printedCircle = 0 := by
    rw [hprinted_eq]
    have hsym := intervalIntegral.integral_comp_sub_left (fun u ↦ (F u).im) (a := 0)
      (b := 2 * Real.pi) (2 * Real.pi)
    simp only [sub_zero, sub_self] at hsym
    have hneg : (∫ u in (0 : ℝ)..(2 * Real.pi), (F u).im) =
        -∫ u in (0 : ℝ)..(2 * Real.pi), (F u).im :=
      hsym.symm.trans ((intervalIntegral.integral_congr_ae hae_neg).trans
        intervalIntegral.integral_neg)
    linarith
  have hunb_pos : 0 < ∫ u in Ioi (0 : ℝ),
      Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
        Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2)) := by
    let g : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2 - γ₂ ^ 2 / (4 * (α + u ^ 2))) /
      Real.sqrt ((α + u ^ 2) * (2 * α + u ^ 2))
    change 0 < ∫ u in Ioi (0 : ℝ), g u
    have hg_pos : ∀ u : ℝ, 0 < g u := fun u ↦
      div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by dsimp [α]; nlinarith [sq_nonneg u]))
    have hcont : ContinuousOn g (Icc 0 1) := ContinuousOn.div
      (Continuous.rexp (Continuous.sub (by fun_prop) (continuous_const.div (by fun_prop)
        fun u ↦ by dsimp [α]; positivity))).continuousOn
      (Continuous.continuousOn (by fun_prop))
      fun u _ ↦ (Real.sqrt_pos.mpr (by dsimp [α]; nlinarith [sq_nonneg u])).ne'
    have h01_pos : 0 < ∫ u in (0 : ℝ)..1, g u :=
      intervalIntegral.integral_pos zero_lt_one hcont (fun u _ ↦ (hg_pos u).le)
        ⟨0, left_mem_Icc.mpr zero_le_one, hg_pos 0⟩
    have hle : (∫ u in (0 : ℝ)..1, g u) ≤ ∫ u in Ioi (0 : ℝ), g u := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.setIntegral_mono_set (kent_repar_integrableOn hstand.1 γ₂)
        (ae_of_all _ fun u ↦ (hg_pos u).le) (Filter.Eventually.of_forall fun _ hu ↦ hu.1)
    linarith
  have hRHS_neg : printedRHS < 0 := by
    dsimp only [printedRHS, γ₂]
    rw [hcirc_zero, mul_zero, zero_sub]
    dsimp only [γ₂] at hunb_pos
    exact neg_lt_zero.mpr (mul_pos (mul_pos two_pos (Real.exp_pos _)) hunb_pos)
  have hLHS_pos : 0 < lhs := div_pos (fisherBinghamConst_pos _ _)
    (mul_pos (mul_pos two_pos (Real.exp_pos _)) (Real.sqrt_pos.mpr Real.pi_pos))
  exact ⟨hstand.1, hstand.2.1, hstand.2.2, hcirc_zero, hRHS_neg, hLHS_pos, ne_of_gt (by linarith)⟩

end KentApplications

end Papers.arxiv_2305_07434
