module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.DataMatrixSVD
public import Papers.arxiv_2304_13239.EvenOddIsometry
public import PaperLib.Analysis.Spectral.JacobiOperator.ConfiningOperators

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Jacobi Operators `opEven`, `opOdd`, `wholeLineSSQVOp` and `Lemma 2` (`lemEvenOdd`)

This module formalizes Section 3 (`Lemma 2`, `lemEvenOdd`) of Rimerman and Strawn,
*Numerical Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*
(`arXiv:2304.13239`, `numericalAndrews.tex`), using standard Lean axioms:

1. **Jacobi coefficients (`jacobiAEven`, `jacobiBEven`, `jacobiAOdd`, `jacobiBOdd`)**: the
   half-line Jacobi entries for the even sector (`a_0 = -√2`, `a_n = -1`, `b_n = α n² + 2`) and
   odd sector (`a_n = -1`, `b_n = α (n + 1)² + 2`), together with coercivity `b_n → +∞`.
2. **Operators (`opEven`, `opOdd`, `wholeLineSSQVOp`)**: the half-line Jacobi operators `B_α^E`
   and `B_α^O` on `ℓ²(ℕ; ℂ)`, the whole-line operator `B_α` defined as the unitary conjugate of
   `B_α^E ⊕ B_α^O` under `evenOddIsometry.symm`, its explicit weighted domain and tridiagonal
   action, self-adjointness, compact resolvent, strict positivity, and simple disjoint spectra.
3. **`Lemma 2` (`lemEvenOdd_quadForm`, `lemEvenOdd`)**: spectral quadratic-form membership and
   exact quadratic-form factorization of `spatialSpectralQuadForm α f` into `wholeLineSSQVOp α` and
   `opEven α ⊕ opOdd α` for every `f : AddCircle.Sobolev 1 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace LinearPMap Real

namespace Papers.arxiv_2304_13239

/-! ### Jacobi Operators `opEven`, `opOdd`, `wholeLineSSQVOp` (`Lemma 2`) -/

section Lemma2

/-- Off-diagonal sequence for the even Jacobi operator `B_α^E`:
`a_0 = -√2`, `a_n = -1` for `n ≥ 1`. -/
def jacobiAEven : ℕ → ℝ := fun n ↦ if n = 0 then -Real.sqrt 2 else -1

theorem jacobiAEven_def : jacobiAEven = fun n ↦ if n = 0 then -Real.sqrt 2 else -1 := by
  unfold jacobiAEven; rfl

@[simp]
theorem jacobiAEven_zero : jacobiAEven 0 = -Real.sqrt 2 := by unfold jacobiAEven; rfl

@[simp]
theorem jacobiAEven_succ (n : ℕ) : jacobiAEven (n + 1) = -1 := by unfold jacobiAEven; rfl

theorem jacobiAEven_ne_zero (n : ℕ) : jacobiAEven n ≠ 0 := by
  cases n with
  | zero => rw [jacobiAEven_zero]; exact neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  | succ _ => rw [jacobiAEven_succ]; norm_num

theorem abs_jacobiAEven_le (n : ℕ) : |jacobiAEven n| ≤ Real.sqrt 2 := by
  cases n with
  | zero => rw [jacobiAEven_zero, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
  | succ _ =>
    rw [jacobiAEven_succ, abs_neg, abs_one]
    exact Real.one_le_sqrt.mpr (by norm_num)

/-- Diagonal sequence for `B_α^E`: `b_n = α n² + 2`. -/
def jacobiBEven (α : ℝ) : ℕ → ℝ := fun n ↦ α * (n : ℝ) ^ 2 + 2

theorem jacobiBEven_def (α : ℝ) : jacobiBEven α = fun n : ℕ ↦ α * (n : ℝ) ^ 2 + 2 := by
  unfold jacobiBEven; rfl

@[simp]
theorem jacobiBEven_apply (α : ℝ) (n : ℕ) : jacobiBEven α n = α * (n : ℝ) ^ 2 + 2 := by
  unfold jacobiBEven; rfl

theorem tendsto_jacobiBEven {α : ℝ} (hα : 0 < α) : Tendsto (jacobiBEven α) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - 2) / α)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [jacobiBEven_apply]
  have h1 : (M - 2) / α < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have h2 : M - 2 < α * (n : ℝ) := (div_lt_iff₀' hα).mp h1
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | zero => simp
    | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith

/-- Off-diagonal sequence for the odd Jacobi operator `B_α^O`: constant `-1`. -/
def jacobiAOdd : ℕ → ℝ := fun _ ↦ -1

theorem jacobiAOdd_def : jacobiAOdd = fun _ ↦ -1 := by unfold jacobiAOdd; rfl

@[simp]
theorem jacobiAOdd_apply (n : ℕ) : jacobiAOdd n = -1 := by unfold jacobiAOdd; rfl

theorem jacobiAOdd_ne_zero (n : ℕ) : jacobiAOdd n ≠ 0 := by rw [jacobiAOdd_apply]; norm_num

theorem abs_jacobiAOdd_le (n : ℕ) : |jacobiAOdd n| ≤ 1 := by rw [jacobiAOdd_apply]; norm_num

/-- Diagonal sequence for `B_α^O`: `b_n = α (n + 1)² + 2`. -/
def jacobiBOdd (α : ℝ) : ℕ → ℝ := fun n ↦ α * ((n + 1 : ℕ) : ℝ) ^ 2 + 2

theorem jacobiBOdd_def (α : ℝ) :
    jacobiBOdd α = fun n : ℕ ↦ α * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 := by
  unfold jacobiBOdd; rfl

@[simp]
theorem jacobiBOdd_apply (α : ℝ) (n : ℕ) :
    jacobiBOdd α n = α * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 := by
  unfold jacobiBOdd; rfl

theorem tendsto_jacobiBOdd {α : ℝ} (hα : 0 < α) : Tendsto (jacobiBOdd α) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_jacobiBEven hα) M
  exact ⟨N, fun n hn ↦ by simpa [jacobiBOdd_apply, jacobiBEven_apply] using hN (n + 1) (by omega)⟩

/-- The even-sector half-line Jacobi operator `B_α^E` on `ℓ²(ℕ; ℂ)`. -/
def opEven (α : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)

theorem opEven_def (α : ℝ) :
    opEven α = JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α) := by
  unfold opEven; rfl

/-- The odd-sector half-line Jacobi operator `B_α^O` on `ℓ²(ℕ; ℂ)`. -/
def opOdd (α : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)

theorem opOdd_def (α : ℝ) :
    opOdd α = JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α) := by
  unfold opOdd; rfl

/-- The whole-line tridiagonal operator `B_α` on `ℓ²(ℤ; ℂ)`, defined as the unitary conjugate of
`B_α^E ⊕ B_α^O` under `evenOddIsometry.symm`. -/
def wholeLineSSQVOp (α : ℝ) : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearPMap.unitaryConj evenOddIsometry.symm (prodDirectOp (opEven α) (opOdd α))

theorem wholeLineSSQVOp_def (α : ℝ) :
    wholeLineSSQVOp α =
      LinearPMap.unitaryConj evenOddIsometry.symm (prodDirectOp (opEven α) (opOdd α)) := by
  unfold wholeLineSSQVOp; rfl

theorem mem_wholeLineSSQVOp_domain_iff (α : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ψ ∈ (wholeLineSSQVOp α).domain ↔
      Memℓp (fun k : ℤ ↦ (α * (k : ℝ) ^ 2 + 2) • ψ k) 2 := by
  rw [wholeLineSSQVOp_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, mem_prodDirectOp_domain, opEven_def, opOdd_def,
    JacobiOperator.maximalHalfLineJacobi_domain_eq_diagLpOp (C := Real.sqrt 2)
      jacobiAEven (jacobiBEven α) abs_jacobiAEven_le,
    JacobiOperator.maximalHalfLineJacobi_domain_eq_diagLpOp (C := 1)
      jacobiAOdd (jacobiBOdd α) abs_jacobiAOdd_le,
    LinearPMap.mem_diagLpOp_domain, LinearPMap.mem_diagLpOp_domain]
  let w : ℤ → ℝ := fun k ↦ α * (k : ℝ) ^ 2 + 2
  have hE0 : ∀ k : ℕ,
      (jacobiBEven α (k + 1) : ℂ) * (evenOddIsometry ψ).fst (k + 1) =
        ((w ((k + 1 : ℕ) : ℤ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ) +
          (w (-((k + 1 : ℕ) : ℤ)) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ))) / (Real.sqrt 2 : ℂ) := by
    intro k
    have hw : w ((k + 1 : ℕ) : ℤ) = w (-((k + 1 : ℕ) : ℤ)) := by
      dsimp only [w]; push_cast; ring
    have hwE : jacobiBEven α (k + 1) = w ((k + 1 : ℕ) : ℤ) := by
      rw [jacobiBEven_apply]; dsimp only [w]; push_cast; ring
    rw [evenOddIsometry_fst_succ, hwE, ← hw]; ring
  have hO0 : ∀ k : ℕ,
      (jacobiBOdd α k : ℂ) * (evenOddIsometry ψ).snd k =
        (Complex.I / (Real.sqrt 2 : ℂ)) *
          ((w ((k + 1 : ℕ) : ℤ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ) -
            (w (-((k + 1 : ℕ) : ℤ)) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ))) := by
    intro k
    have hw : w ((k + 1 : ℕ) : ℤ) = w (-((k + 1 : ℕ) : ℤ)) := by
      dsimp only [w]; push_cast; ring
    have hwO : jacobiBOdd α k = w ((k + 1 : ℕ) : ℤ) := by
      rw [jacobiBOdd_apply]; dsimp only [w]; push_cast; ring
    rw [evenOddIsometry_snd, hwO, ← hw]; ring
  have hw_pos : ∀ k : ℕ,
      ‖((α * ((((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) + 2 : ℝ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ)‖ ^ 2 =
        ‖(w ((k + 1 : ℕ) : ℤ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ)‖ ^ 2 := fun k ↦ by
    dsimp only [w]
  have hw_neg : ∀ k : ℕ,
      ‖((α * (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2) + 2 : ℝ) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ))‖ ^ 2 =
        ‖(w (-((k + 1 : ℕ) : ℤ)) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ))‖ ^ 2 := fun k ↦ by
    dsimp only [w]
  rw [memℓp_gen_iff (p := 2) (by norm_num), memℓp_gen_iff (p := 2) (by norm_num),
    memℓp_gen_iff (p := 2) (by norm_num), summable_int_iff_pairs]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.real_smul]
  constructor
  · rintro ⟨hEs, hOs⟩
    have hEs' : Summable (fun k : ℕ ↦
        ‖((w ((k + 1 : ℕ) : ℤ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ) +
            (w (-((k + 1 : ℕ) : ℤ)) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ))) /
          (Real.sqrt 2 : ℂ)‖ ^ 2) :=
      ((summable_nat_add_iff 1).mpr hEs).congr fun k ↦ by rw [← hE0 k]
    have hOs' : Summable (fun k : ℕ ↦
        ‖(Complex.I / (Real.sqrt 2 : ℂ)) *
          ((w ((k + 1 : ℕ) : ℤ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ) -
            (w (-((k + 1 : ℕ) : ℤ)) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ)))‖ ^ 2) :=
      hOs.congr fun k ↦ by rw [← hO0 k]
    have hsum := (hEs'.add hOs').congr fun k ↦ parallelogram_pair_sq _ _
    exact ⟨(hsum.of_nonneg_of_le (fun _ ↦ by positivity)
          fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)).congr fun k ↦ (hw_pos k).symm,
      (hsum.of_nonneg_of_le (fun _ ↦ by positivity)
          fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).congr fun k ↦ (hw_neg k).symm⟩
  · rintro ⟨hpos, hneg⟩
    have hpos' : Summable (fun k : ℕ ↦ ‖(w ((k + 1 : ℕ) : ℤ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ)‖ ^ 2) :=
      hpos.congr hw_pos
    have hneg' : Summable (fun k : ℕ ↦
        ‖(w (-((k + 1 : ℕ) : ℤ)) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ))‖ ^ 2) :=
      hneg.congr hw_neg
    have hpair : Summable (fun k : ℕ ↦
        ‖((w ((k + 1 : ℕ) : ℤ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ) +
            (w (-((k + 1 : ℕ) : ℤ)) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ))) / (Real.sqrt 2 : ℂ)‖ ^ 2 +
          ‖(Complex.I / (Real.sqrt 2 : ℂ)) *
            ((w ((k + 1 : ℕ) : ℤ) : ℂ) * ψ ((k + 1 : ℕ) : ℤ) -
              (w (-((k + 1 : ℕ) : ℤ)) : ℂ) * ψ (-((k + 1 : ℕ) : ℤ)))‖ ^ 2) :=
      (hpos'.add hneg').congr fun k ↦ (parallelogram_pair_sq _ _).symm
    refine ⟨?_, ?_⟩
    · rw [← summable_nat_add_iff 1]
      exact (hpair.of_nonneg_of_le (fun _ ↦ by positivity)
        fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)).congr fun k ↦ by rw [← hE0 k]
    · exact (hpair.of_nonneg_of_le (fun _ ↦ by positivity)
        fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).congr fun k ↦ by rw [← hO0 k]

private lemma opEven_apply (α : ℝ) (u : (opEven α).domain) (n : ℕ) :
    opEven α u n =
      JacobiOperator.halfLineFormalDiff jacobiAEven (jacobiBEven α) (u : ℕ → ℂ) n := by
  dsimp only [opEven] at u ⊢
  exact JacobiOperator.maximalHalfLineJacobi_apply jacobiAEven (jacobiBEven α) u n

private lemma opOdd_apply (α : ℝ) (u : (opOdd α).domain) (n : ℕ) :
    opOdd α u n =
      JacobiOperator.halfLineFormalDiff jacobiAOdd (jacobiBOdd α) (u : ℕ → ℂ) n := by
  dsimp only [opOdd] at u ⊢
  exact JacobiOperator.maximalHalfLineJacobi_apply jacobiAOdd (jacobiBOdd α) u n

theorem wholeLineSSQVOp_apply (α : ℝ) (ψ : (wholeLineSSQVOp α).domain) (k : ℤ) :
    wholeLineSSQVOp α ψ k =
      -(ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k + 1) +
        ((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k -
        (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k - 1) := by
  have hdom : (ψ : lp (fun _ : ℤ ↦ ℂ) 2) ∈
      (LinearPMap.unitaryConj evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α))).domain := by
    dsimp only [wholeLineSSQVOp] at ψ; exact ψ.2
  have hprod : evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2) ∈
      (prodDirectOp (opEven α) (opOdd α)).domain := by
    have h := hdom
    rwa [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm] at h
  have hdef : (wholeLineSSQVOp α ψ : lp (fun _ : ℤ ↦ ℂ) 2) =
      evenOddIsometry.symm (prodDirectOp (opEven α) (opOdd α)
        ⟨evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2), hprod⟩) := by
    have h := LinearPMap.unitaryConj_apply evenOddIsometry.symm
      (prodDirectOp (opEven α) (opOdd α)) ⟨(ψ : lp (fun _ : ℤ ↦ ℂ) 2), hdom⟩
    have h' : (⟨evenOddIsometry.symm.symm (ψ : lp (fun _ : ℤ ↦ ℂ) 2),
        (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
          (A := prodDirectOp (opEven α) (opOdd α))).mp hdom⟩ :
        (prodDirectOp (opEven α) (opOdd α)).domain) =
        ⟨evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2), hprod⟩ :=
      Subtype.ext (by simp)
    change (wholeLineSSQVOp α ψ : lp (fun _ : ℤ ↦ ℂ) 2) = _ at h
    rwa [h'] at h
  have hdef_k : wholeLineSSQVOp α ψ k =
      evenOddIsometry.symm (prodDirectOp (opEven α) (opOdd α)
        ⟨evenOddIsometry (ψ : lp (fun _ : ℤ ↦ ℂ) 2), hprod⟩) k :=
    congrArg (fun z : lp (fun _ : ℤ ↦ ℂ) 2 ↦ z k) hdef
  rw [hdef_k]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  cases k with
  | ofNat n =>
    have hpos : Int.ofNat n = (n : ℤ) := rfl
    rw [hpos]
    cases n with
    | zero =>
      change evenOddIsometry.symm _ (0 : ℤ) =
        -(ψ : lp (fun _ : ℤ ↦ ℂ) 2) ((0 : ℤ) + 1) +
          ((α * ((0 : ℤ) : ℝ) ^ 2 + 2 : ℝ) : ℂ) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) 0 -
          (ψ : lp (fun _ : ℤ ↦ ℂ) 2) ((0 : ℤ) - 1)
      rw [evenOddIsometry_symm_zero, prodDirectOp_apply_fst, opEven_apply,
        JacobiOperator.halfLineFormalDiff_zero]
      simp only [evenOddIsometry_fst_zero, evenOddIsometry_fst_succ, jacobiAEven_zero,
        jacobiBEven_apply, Complex.ofReal_neg, zero_add, zero_sub]
      field_simp [hrt2]; push_cast; ring
    | succ m =>
      change evenOddIsometry.symm _ ((m + 1 : ℕ) : ℤ) = _
      rw [evenOddIsometry_symm_nat_succ, prodDirectOp_apply_fst, prodDirectOp_apply_snd,
        opEven_apply, opOdd_apply]
      cases m with
      | zero =>
        rw [JacobiOperator.halfLineFormalDiff_succ, JacobiOperator.halfLineFormalDiff_zero]
        simp only [evenOddIsometry_fst_zero, evenOddIsometry_fst_succ, evenOddIsometry_snd,
          jacobiAEven_zero, jacobiAEven_succ, jacobiBEven_apply, jacobiAOdd_apply,
          jacobiBOdd_apply, Complex.ofReal_neg]
        push_cast; field_simp [hrt2]; ring_nf; rw [hsq2, Complex.I_sq]; ring
      | succ r =>
        rw [JacobiOperator.halfLineFormalDiff_succ, JacobiOperator.halfLineFormalDiff_succ]
        simp only [evenOddIsometry_fst_succ, evenOddIsometry_snd, jacobiAEven_succ,
          jacobiBEven_apply, jacobiAOdd_apply, jacobiBOdd_apply, Complex.ofReal_neg]
        push_cast; field_simp [hrt2]; ring_nf; rw [hsq2, Complex.I_sq]; ring
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, evenOddIsometry_symm_neg_succ, prodDirectOp_apply_fst, prodDirectOp_apply_snd,
      opEven_apply, opOdd_apply]
    cases m with
    | zero =>
      rw [JacobiOperator.halfLineFormalDiff_succ, JacobiOperator.halfLineFormalDiff_zero]
      simp only [evenOddIsometry_fst_zero, evenOddIsometry_fst_succ, evenOddIsometry_snd,
        jacobiAEven_zero, jacobiAEven_succ, jacobiBEven_apply, jacobiAOdd_apply,
        jacobiBOdd_apply, Complex.ofReal_neg]
      push_cast; field_simp [hrt2]; ring_nf; rw [hsq2, Complex.I_sq]; ring
    | succ r =>
      rw [JacobiOperator.halfLineFormalDiff_succ, JacobiOperator.halfLineFormalDiff_succ]
      simp only [evenOddIsometry_fst_succ, evenOddIsometry_snd, jacobiAEven_succ,
        jacobiBEven_apply, jacobiAOdd_apply, jacobiBOdd_apply, Complex.ofReal_neg]
      push_cast; field_simp [hrt2]; ring_nf; rw [hsq2, Complex.I_sq]; ring

theorem isSelfAdjoint_opEven (α : ℝ) : IsSelfAdjoint (opEven α) := by
  rw [opEven_def]
  exact JacobiOperator.isSelfAdjoint_maximalHalfLineJacobi_of_bounded (jacobiBEven α)
    (C := Real.sqrt 2) abs_jacobiAEven_le

theorem isSelfAdjoint_opOdd (α : ℝ) : IsSelfAdjoint (opOdd α) := by
  rw [opOdd_def]
  exact JacobiOperator.isSelfAdjoint_maximalHalfLineJacobi_of_bounded (jacobiBOdd α)
    (C := 1) abs_jacobiAOdd_le

theorem isSelfAdjoint_wholeLineSSQVOp (α : ℝ) : IsSelfAdjoint (wholeLineSSQVOp α) := by
  rw [wholeLineSSQVOp_def]
  exact LinearPMap.isSelfAdjoint_unitaryConj
    (isSelfAdjoint_prodDirectOp (isSelfAdjoint_opEven α) (isSelfAdjoint_opOdd α))

theorem hasCompactResolvent_opEven {α : ℝ} (hα : 0 < α) : (opEven α).HasCompactResolvent := by
  rw [opEven_def]
  exact JacobiOperator.hasCompactResolvent_maximalHalfLineJacobi_of_bounded_of_tendsto
    (C := Real.sqrt 2) abs_jacobiAEven_le (tendsto_jacobiBEven hα)

theorem hasCompactResolvent_opOdd {α : ℝ} (hα : 0 < α) : (opOdd α).HasCompactResolvent := by
  rw [opOdd_def]
  exact JacobiOperator.hasCompactResolvent_maximalHalfLineJacobi_of_bounded_of_tendsto
    (C := 1) abs_jacobiAOdd_le (tendsto_jacobiBOdd hα)

theorem hasCompactResolvent_wholeLineSSQVOp {α : ℝ} (hα : 0 < α) :
    (wholeLineSSQVOp α).HasCompactResolvent := by
  have hc := hasCompactResolvent_prodDirectOp (isSelfAdjoint_opEven α) (isSelfAdjoint_opOdd α)
    (hasCompactResolvent_opEven hα) (hasCompactResolvent_opOdd hα)
  obtain ⟨z, hz, hcomp⟩ := LinearPMap.hasCompactResolvent_def.mp hc
  let U := evenOddIsometry.symm
  let A := prodDirectOp (opEven α) (opOdd α)
  let R : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    U.toLinearIsometry.toContinuousLinearMap ∘L A.resolvent z ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap
  have hR : ∀ w, R w = U (A.resolvent z (U.symm w)) := fun _ ↦ rfl
  have hRA := LinearPMap.isResolventAt_resolvent hz
  have hres : (wholeLineSSQVOp α).IsResolventAt z R := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [wholeLineSSQVOp]
      rw [LinearPMap.mem_unitaryConj_domain_iff, hR, LinearIsometryEquiv.symm_apply_apply]
      exact hRA.mem_domain (U.symm y)
    · have hdom : R y ∈ (LinearPMap.unitaryConj U A).domain := by
        rw [LinearPMap.mem_unitaryConj_domain_iff, hR, LinearIsometryEquiv.symm_apply_apply]
        exact hRA.mem_domain (U.symm y)
      have huc := LinearPMap.unitaryConj_apply U A ⟨R y, hdom⟩
      change (wholeLineSSQVOp α ⟨R y, hdom⟩ : lp (fun _ : ℤ ↦ ℂ) 2) = _ at huc
      rw [huc]
      have hR_eq : U.symm (R y) = A.resolvent z (U.symm y) := by
        rw [hR, LinearIsometryEquiv.symm_apply_apply]
      change z • R y - _ = y
      calc z • R y - U (A ⟨U.symm (⟨R y, hdom⟩ : (LinearPMap.unitaryConj U A).domain),
            (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := A)).mp hdom⟩)
          = z • U (A.resolvent z (U.symm y)) -
              U (A ⟨A.resolvent z (U.symm y), hRA.mem_domain (U.symm y)⟩) :=
            congrArg₂ (· - ·) (congrArg (z • ·) (hR y))
              (congrArg (fun x : A.domain ↦ U (A x)) (Subtype.ext hR_eq))
        _ = U (z • A.resolvent z (U.symm y) -
              A ⟨A.resolvent z (U.symm y), hRA.mem_domain (U.symm y)⟩) := by
            rw [map_sub, map_smul]
        _ = y := by rw [hRA.smul_sub_apply (U.symm y), LinearIsometryEquiv.apply_symm_apply]
    · have hx' : (x : lp (fun _ : ℤ ↦ ℂ) 2) ∈ (LinearPMap.unitaryConj U A).domain := by
        dsimp only [wholeLineSSQVOp] at x; exact x.2
      have hxA : U.symm (x : lp (fun _ : ℤ ↦ ℂ) 2) ∈ A.domain :=
        (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := A)).mp hx'
      have huc := LinearPMap.unitaryConj_apply U A ⟨(x : lp (fun _ : ℤ ↦ ℂ) 2), hx'⟩
      change (wholeLineSSQVOp α x : lp (fun _ : ℤ ↦ ℂ) 2) = _ at huc
      rw [huc]
      have harg : U.symm (z • (x : lp (fun _ : ℤ ↦ ℂ) 2) -
          U (A ⟨U.symm (x : lp (fun _ : ℤ ↦ ℂ) 2), hxA⟩)) =
          z • U.symm (x : lp (fun _ : ℤ ↦ ℂ) 2) -
            A ⟨U.symm (x : lp (fun _ : ℤ ↦ ℂ) 2), hxA⟩ := by
        rw [map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
      rw [hR, harg, hRA.apply_smul_sub ⟨U.symm (x : lp (fun _ : ℤ ↦ ℂ) 2), hxA⟩,
        LinearIsometryEquiv.apply_symm_apply]
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hres.mem_resolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres]
  exact (hcomp.comp_clm U.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
    U.toLinearIsometry.toContinuousLinearMap

private lemma summable_alpha_sq_norm_of_mem_domain {α : ℝ} (hα : 0 ≤ α)
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ∈ (wholeLineSSQVOp α).domain) :
    Summable (fun k : ℤ ↦ α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2) := by
  rw [mem_wholeLineSSQVOp_domain_iff] at hψ
  have hw := (memℓp_gen_iff (by norm_num)).mp hψ
  have hv := summable_lp_norm_sq_z ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.real_smul] at hw
  refine ((hw.add hv).mul_left (1 / 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hle : α * (k : ℝ) ^ 2 ≤ ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hmul : α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 ≤
      ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k‖ * ‖ψ k‖ := by
    calc α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2
        ≤ ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ)‖ * ‖ψ k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k‖ * ‖ψ k‖ := by
          rw [norm_mul]; ring
  have hcs : ‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k‖ * ‖ψ k‖ ≤
      (1 / 2) * (‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k‖ ^ 2 + ‖ψ k‖ ^ 2) := by
    nlinarith [sq_nonneg (‖((α * (k : ℝ) ^ 2 + 2 : ℝ) : ℂ) * ψ k‖ - ‖ψ k‖)]
  exact hmul.trans hcs

theorem re_inner_wholeLineSSQVOp_eq {α : ℝ} (hα : 0 ≤ α)
    (ψ : (wholeLineSSQVOp α).domain) :
    RCLike.re ⟪(ψ : lp (fun _ : ℤ ↦ ℂ) 2), wholeLineSSQVOp α ψ⟫_ℂ =
      ∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) k‖ ^ 2 +
        ∑' k : ℤ, ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k + 1) - (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k‖ ^ 2 := by
  have hs_αc : Summable (fun k : ℤ ↦
      ((α * (k : ℝ) ^ 2 * ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) k‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr (summable_alpha_sq_norm_of_mem_domain hα ψ.2)
  have hs_lap := summable_laplacian_z (ψ : lp (fun _ : ℤ ↦ ℂ) 2)
  have hinner :
      ⟪(ψ : lp (fun _ : ℤ ↦ ℂ) 2), wholeLineSSQVOp α ψ⟫_ℂ =
        (∑' k : ℤ, ((α * (k : ℝ) ^ 2 * ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) k‖ ^ 2 : ℝ) : ℂ)) +
          ∑' k : ℤ, star ((ψ : lp (fun _ : ℤ ↦ ℂ) 2) k) *
            (-(ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k + 1) + 2 * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k -
              (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k - 1)) := by
    rw [lp.inner_eq_tsum, ← hs_αc.tsum_add hs_lap]
    refine tsum_congr fun k ↦ ?_
    rw [RCLike.inner_apply, ← Complex.star_def, wholeLineSSQVOp_apply]
    have hnorm : ((‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) k‖ ^ 2 : ℝ) : ℂ) =
        star ((ψ : lp (fun _ : ℤ ↦ ℂ) 2) k) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [Complex.ofReal_mul, hnorm]
    push_cast; ring
  rw [hinner, ← tsum_lp_diff_sq_eq (ψ : lp (fun _ : ℤ ↦ ℂ) 2), ← Complex.ofReal_tsum,
    ← Complex.ofReal_add, RCLike.re_to_complex, Complex.ofReal_re]

theorem hasLowerBound_wholeLineSSQVOp {α : ℝ} (hα : 0 ≤ α) :
    (wholeLineSSQVOp α).HasLowerBound 0 := by
  rw [LinearPMap.hasLowerBound_def]
  intro ψ
  rw [zero_mul, re_inner_wholeLineSSQVOp_eq hα ψ]
  exact add_nonneg (tsum_nonneg fun _ ↦ by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)

theorem hasLowerBound_opEven {α : ℝ} (hα : 0 ≤ α) : (opEven α).HasLowerBound 0 := by
  rw [LinearPMap.hasLowerBound_def]
  intro u
  have hprod : (prodDirectOp (opEven α) (opOdd α)).HasLowerBound 0 := by
    rw [← LinearPMap.hasLowerBound_unitaryConj_iff evenOddIsometry.symm]
    exact hasLowerBound_wholeLineSSQVOp hα
  have hu := hprod.le_re_inner ⟨WithLp.toLp 2 ((u : lp (fun _ : ℕ ↦ ℂ) 2), 0),
    mem_prodDirectOp_domain.mpr ⟨u.2, (opOdd α).domain.zero_mem⟩⟩
  simpa [prodDirectOp_apply_toLp, WithLp.prod_inner_apply] using hu

theorem hasLowerBound_opOdd {α : ℝ} (hα : 0 ≤ α) : (opOdd α).HasLowerBound α := by
  rw [opOdd_def]
  refine JacobiOperator.hasLowerBound_maximalHalfLineJacobi_of_diag_sub (jacobiBOdd α)
    (C := 1) abs_jacobiAOdd_le fun n ↦ ?_
  cases n with
  | zero => simp; linarith
  | succ k =>
    simp only [jacobiBOdd_apply, jacobiAOdd_apply, abs_neg, abs_one, Nat.succ_ne_zero,
      ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hge : (1 : ℝ) ≤ ((k : ℝ) + 1 + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith

theorem exists_isOrderedEigenbasis_opEven {α : ℝ} (hα : 0 < α) :
    ∃ (e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (lam : ℕ → ℝ),
      (opEven α).IsOrderedEigenbasis e lam := by
  rw [opEven_def]
  exact JacobiOperator.exists_isOrderedEigenbasis_maximalHalfLineJacobi
    (C := Real.sqrt 2) abs_jacobiAEven_le (tendsto_jacobiBEven hα)

theorem exists_isOrderedEigenbasis_opOdd {α : ℝ} (hα : 0 < α) :
    ∃ (e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (lam : ℕ → ℝ),
      (opOdd α).IsOrderedEigenbasis e lam := by
  rw [opOdd_def]
  exact JacobiOperator.exists_isOrderedEigenbasis_maximalHalfLineJacobi
    (C := 1) abs_jacobiAOdd_le (tendsto_jacobiBOdd hα)

private lemma not_finiteDimensional_lpZ : ¬ FiniteDimensional ℂ (lp (fun _ : ℤ ↦ ℂ) 2) := by
  intro hfin
  let n := Module.finrank ℂ (lp (fun _ : ℤ ↦ ℂ) 2) + 1
  let v : Fin n → lp (fun _ : ℤ ↦ ℂ) 2 := fun i ↦ lpZBasis (i : ℤ)
  have hortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij; simp [v]
    · dsimp only [v]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      have h := orthonormal_iff_ite.mp lpZBasis.orthonormal (i : ℤ) (j : ℤ)
      rwa [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by simpa [Fin.ext_iff] using hij))] at h
  have hle := hortho.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

theorem exists_isOrderedEigenbasis_wholeLineSSQVOp {α : ℝ} (hα : 0 < α) :
    ∃ (e : HilbertBasis ℕ ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) (lam : ℕ → ℝ),
      (wholeLineSSQVOp α).IsOrderedEigenbasis e lam :=
  LinearPMap.exists_isOrderedEigenbasis not_finiteDimensional_lpZ
    (isSelfAdjoint_wholeLineSSQVOp α) (hasCompactResolvent_wholeLineSSQVOp hα)
    (hasLowerBound_wholeLineSSQVOp hα.le)

theorem strictMono_sortedEigenvalue_opEven {α : ℝ} (hα : 0 < α) :
    StrictMono (opEven α).sortedEigenvalue := by
  rw [opEven_def]
  exact JacobiOperator.strictMono_maximalHalfLineJacobi_sortedEigenvalue
    jacobiAEven_ne_zero abs_jacobiAEven_le (tendsto_jacobiBEven hα)

theorem strictMono_sortedEigenvalue_opOdd {α : ℝ} (hα : 0 < α) :
    StrictMono (opOdd α).sortedEigenvalue := by
  rw [opOdd_def]
  exact JacobiOperator.strictMono_maximalHalfLineJacobi_sortedEigenvalue
    jacobiAOdd_ne_zero abs_jacobiAOdd_le (tendsto_jacobiBOdd hα)

theorem ne_sortedEigenvalue_opEven_opOdd {α : ℝ} (hα : 0 < α) (j k : ℕ) :
    (opEven α).sortedEigenvalue j ≠ (opOdd α).sortedEigenvalue k := by
  rw [opEven_def, opOdd_def]
  exact JacobiOperator.ne_sortedEigenvalue_prependHalfLineJacobi
    (jacobiAEven_ne_zero 0) jacobiAEven_succ (fun _ ↦ rfl)
    jacobiAOdd_ne_zero (C := 1) abs_jacobiAOdd_le (tendsto_jacobiBOdd hα) j k

private lemma eq_zero_of_wholeLineSSQVOp_eigenvalue_nonpos {α : ℝ} (hα : 0 ≤ α)
    {μ : ℝ} (hμ : μ ≤ 0) (ψ : (wholeLineSSQVOp α).domain)
    (hψ : wholeLineSSQVOp α ψ = (μ : ℂ) • (ψ : lp (fun _ : ℤ ↦ ℂ) 2)) :
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) = 0 := by
  have hre : RCLike.re ⟪(ψ : lp (fun _ : ℤ ↦ ℂ) 2), wholeLineSSQVOp α ψ⟫_ℂ =
      μ * ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 := by
    rw [hψ, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    norm_cast
  rw [re_inner_wholeLineSSQVOp_eq hα ψ] at hre
  have h1 : 0 ≤ ∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) k‖ ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have h2 : 0 ≤ ∑' k : ℤ, ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k + 1) -
      (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have h3 : μ * ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg _)
  have hdiff0 : ∑' k : ℤ, ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k + 1) -
      (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k‖ ^ 2 = 0 := by linarith
  have hdiff : ∀ k : ℤ,
      (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k + 1) = (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k := fun k ↦ by
    have hz := le_antisymm
      (hdiff0 ▸ (summable_lp_diff_sq (ψ : lp (fun _ : ℤ ↦ ℂ) 2)).le_tsum k fun _ _ ↦ sq_nonneg _)
      (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  have hconst : ∀ k : ℤ, (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k = (ψ : lp (fun _ : ℤ ↦ ℂ) 2) 0 := fun k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hdiff n).trans ih
    | pred n ih =>
      have h := hdiff (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  have hc0 : (ψ : lp (fun _ : ℤ ↦ ℂ) 2) 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hsumm : Summable (fun _ : ℤ ↦ ‖(ψ : lp (fun _ : ℤ ↦ ℂ) 2) 0‖ ^ 2) :=
      (summable_lp_norm_sq_z (ψ : lp (fun _ : ℤ ↦ ℂ) 2)).congr fun k ↦ by rw [hconst k]
    exact hpos.ne' (tendsto_nhds_unique tendsto_const_nhds hsumm.tendsto_cofinite_zero)
  ext k; rw [hconst k, hc0]; rfl

theorem sortedEigenvalue_opEven_pos {α : ℝ} (hα : 0 < α) (k : ℕ) :
    0 < (opEven α).sortedEigenvalue k := by
  obtain ⟨e, lam, he⟩ := exists_isOrderedEigenbasis_opEven hα
  rw [he.sortedEigenvalue_eq (isSelfAdjoint_opEven α).isFormalAdjoint]
  by_contra! hle
  let w : lp (fun _ : ℤ ↦ ℂ) 2 := evenOddIsometry.symm (WithLp.toLp 2 (e k, 0))
  have hprod_dom : WithLp.toLp 2 (e k, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) ∈
      (prodDirectOp (opEven α) (opOdd α)).domain :=
    mem_prodDirectOp_domain.mpr ⟨he.mem_domain k, (opOdd α).domain.zero_mem⟩
  have hw_dom : w ∈ (wholeLineSSQVOp α).domain := by
    dsimp only [wholeLineSSQVOp]
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm]
    simpa [w] using hprod_dom
  have hwe : wholeLineSSQVOp α ⟨w, hw_dom⟩ = (lam k : ℂ) • w := by
    have hw_dom' : w ∈ (LinearPMap.unitaryConj evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α))).domain := by
      dsimp only [wholeLineSSQVOp] at hw_dom; exact hw_dom
    have h0 := LinearPMap.unitaryConj_apply evenOddIsometry.symm
      (prodDirectOp (opEven α) (opOdd α)) ⟨w, hw_dom'⟩
    have heq_dom : (⟨evenOddIsometry.symm.symm w,
        (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
          (A := prodDirectOp (opEven α) (opOdd α))).mp hw_dom'⟩ :
        (prodDirectOp (opEven α) (opOdd α)).domain) =
        ⟨WithLp.toLp 2 (e k, (0 : lp (fun _ : ℕ ↦ ℂ) 2)), hprod_dom⟩ :=
      Subtype.ext (by simp [w])
    rw [heq_dom] at h0
    have hprod := prodDirectOp_apply_toLp (⟨e k, he.mem_domain k⟩ : (opEven α).domain)
      (⟨0, (opOdd α).domain.zero_mem⟩ : (opOdd α).domain)
    change (prodDirectOp (opEven α) (opOdd α)
        ⟨WithLp.toLp 2 (e k, (0 : lp (fun _ : ℕ ↦ ℂ) 2)), hprod_dom⟩ :
        WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) = _ at hprod
    have hzero : (opOdd α ⟨0, (opOdd α).domain.zero_mem⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = 0 :=
      (opOdd α).map_zero
    rw [hprod, he.apply_eq k, hzero] at h0
    change (wholeLineSSQVOp α ⟨w, hw_dom⟩ : lp (fun _ : ℤ ↦ ℂ) 2) = _ at h0 ⊢
    rw [h0]
    have hsmul : WithLp.toLp 2 ((lam k : ℂ) • e k, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) =
        (lam k : ℂ) • WithLp.toLp 2 (e k, (0 : lp (fun _ : ℕ ↦ ℂ) 2)) := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_smul, Prod.smul_mk, smul_zero]
    rw [hsmul, map_smul]
  have hw0 := eq_zero_of_wholeLineSSQVOp_eigenvalue_nonpos hα.le hle ⟨w, hw_dom⟩ hwe
  change w = 0 at hw0
  have hnorm := evenOddIsometry.symm.norm_map (WithLp.toLp 2 (e k, (0 : lp (fun _ : ℕ ↦ ℂ) 2)))
  change ‖w‖ = ‖WithLp.toLp 2 (e k, (0 : lp (fun _ : ℕ ↦ ℂ) 2))‖ at hnorm
  rw [hw0, norm_zero, WithLp.norm_toLp_fst, e.orthonormal.1 k] at hnorm
  exact zero_ne_one hnorm

theorem sortedEigenvalue_opOdd_ge {α : ℝ} (hα : 0 < α) (k : ℕ) :
    α ≤ (opOdd α).sortedEigenvalue k := by
  obtain ⟨e, lam, he⟩ := exists_isOrderedEigenbasis_opOdd hα
  rw [he.sortedEigenvalue_eq (isSelfAdjoint_opOdd α).isFormalAdjoint]
  have hlb := (hasLowerBound_opOdd hα.le).le_re_inner ⟨e k, he.mem_domain k⟩
  rw [he.apply_eq k, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 k] at hlb
  simpa using hlb

theorem sortedEigenvalue_opOdd_pos {α : ℝ} (hα : 0 < α) (k : ℕ) :
    0 < (opOdd α).sortedEigenvalue k :=
  lt_of_lt_of_le hα (sortedEigenvalue_opOdd_ge hα k)

theorem sortedEigenvalue_wholeLineSSQVOp_pos {α : ℝ} (hα : 0 < α) (k : ℕ) :
    0 < (wholeLineSSQVOp α).sortedEigenvalue k := by
  obtain ⟨e, lam, he⟩ := exists_isOrderedEigenbasis_wholeLineSSQVOp hα
  rw [he.sortedEigenvalue_eq (isSelfAdjoint_wholeLineSSQVOp α).isFormalAdjoint]
  by_contra! hle
  have h0 := eq_zero_of_wholeLineSSQVOp_eigenvalue_nonpos hα.le hle ⟨e k, he.mem_domain k⟩
    (he.apply_eq k)
  change e k = 0 at h0
  have hnorm := e.orthonormal.1 k
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- **Lemma 2 (`lemEvenOdd`, spectral part)**: for every `α > 0`, `opEven α`, `opOdd α`, and
`wholeLineSSQVOp α` are self-adjoint, bounded below (`≥ 0` / `≥ α`), have compact resolvent,
and have strictly positive discrete spectra; moreover `opEven α` and `opOdd α` have simple,
pairwise disjoint spectra. -/
theorem lemEvenOdd_spectral {α : ℝ} (hα : 0 < α) :
    IsSelfAdjoint (opEven α) ∧ IsSelfAdjoint (opOdd α) ∧ IsSelfAdjoint (wholeLineSSQVOp α) ∧
      (opEven α).HasLowerBound 0 ∧ (opOdd α).HasLowerBound α ∧
        (wholeLineSSQVOp α).HasLowerBound 0 ∧
      (opEven α).HasCompactResolvent ∧ (opOdd α).HasCompactResolvent ∧
        (wholeLineSSQVOp α).HasCompactResolvent ∧
      StrictMono (opEven α).sortedEigenvalue ∧ StrictMono (opOdd α).sortedEigenvalue ∧
      (∀ j k : ℕ, (opEven α).sortedEigenvalue j ≠ (opOdd α).sortedEigenvalue k) ∧
      (∀ k : ℕ, 0 < (opEven α).sortedEigenvalue k) ∧
      (∀ k : ℕ, 0 < (opOdd α).sortedEigenvalue k) ∧
      (∀ k : ℕ, 0 < (wholeLineSSQVOp α).sortedEigenvalue k) :=
  ⟨isSelfAdjoint_opEven α, isSelfAdjoint_opOdd α, isSelfAdjoint_wholeLineSSQVOp α,
    hasLowerBound_opEven hα.le, hasLowerBound_opOdd hα.le, hasLowerBound_wholeLineSSQVOp hα.le,
    hasCompactResolvent_opEven hα, hasCompactResolvent_opOdd hα,
    hasCompactResolvent_wholeLineSSQVOp hα, strictMono_sortedEigenvalue_opEven hα,
    strictMono_sortedEigenvalue_opOdd hα, ne_sortedEigenvalue_opEven_opOdd hα,
    sortedEigenvalue_opEven_pos hα, sortedEigenvalue_opOdd_pos hα,
    sortedEigenvalue_wholeLineSSQVOp_pos hα⟩

theorem spatialSpectralQuadForm_eq_re_inner {α : ℝ} (hα : 0 ≤ α) (f : AddCircle.Sobolev 1 1)
    (hmem : fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f) ∈
      (wholeLineSSQVOp α).domain) :
    let ψ := fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)
    let ψE := (evenOddIsometry ψ).fst
    let ψO := (evenOddIsometry ψ).snd
    ∃ (hE : ψE ∈ (opEven α).domain) (hO : ψO ∈ (opOdd α).domain),
      spatialSpectralQuadForm α f =
        RCLike.re ⟪ψ, wholeLineSSQVOp α ⟨ψ, hmem⟩⟫_ℂ ∧
      RCLike.re ⟪ψ, wholeLineSSQVOp α ⟨ψ, hmem⟩⟫_ℂ =
        RCLike.re ⟪ψE, opEven α ⟨ψE, hE⟩⟫_ℂ + RCLike.re ⟪ψO, opOdd α ⟨ψO, hO⟩⟫_ℂ := by
  intro ψ ψE ψO
  have hprod : evenOddIsometry ψ ∈ (prodDirectOp (opEven α) (opOdd α)).domain := by
    have h := hmem
    rwa [wholeLineSSQVOp_def, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm] at h
  obtain ⟨hE, hO⟩ := mem_prodDirectOp_domain.mp hprod
  refine ⟨hE, hO, ?_, ?_⟩
  · rw [spatialSpectralQuadForm_eq_h1Energy, re_inner_wholeLineSSQVOp_eq hα ⟨ψ, hmem⟩]
    simp [ψ]
  · have h1 : ⟪ψ, wholeLineSSQVOp α ⟨ψ, hmem⟩⟫_ℂ =
        ⟪evenOddIsometry ψ, prodDirectOp (opEven α) (opOdd α) ⟨evenOddIsometry ψ, hprod⟩⟫_ℂ := by
      have hmem' : ψ ∈ (LinearPMap.unitaryConj evenOddIsometry.symm
          (prodDirectOp (opEven α) (opOdd α))).domain := by
        dsimp only [wholeLineSSQVOp] at hmem; exact hmem
      have huc := LinearPMap.unitaryConj_apply evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α)) ⟨ψ, hmem'⟩
      have heq_dom : (⟨evenOddIsometry.symm.symm ψ,
          (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
            (A := prodDirectOp (opEven α) (opOdd α))).mp hmem'⟩ :
          (prodDirectOp (opEven α) (opOdd α)).domain) = ⟨evenOddIsometry ψ, hprod⟩ :=
        Subtype.ext (by simp)
      change (wholeLineSSQVOp α ⟨ψ, hmem⟩ : lp (fun _ : ℤ ↦ ℂ) 2) = _ at huc
      rw [heq_dom] at huc
      rw [huc]
      simpa only [LinearIsometryEquiv.symm_apply_apply] using
        evenOddIsometry.symm.inner_map_map (evenOddIsometry ψ)
          (prodDirectOp (opEven α) (opOdd α) ⟨evenOddIsometry ψ, hprod⟩)
    rw [h1, WithLp.prod_inner_apply]
    simp [prodDirectOp_apply_fst, prodDirectOp_apply_snd, ψE, ψO]

private def truncSeqZ (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (N : ℕ) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun k : ℤ ↦ if k.natAbs ≤ N then ψ k else 0, by
    refine memℓp_of_summable_norm_sq_int ?_
    refine (summable_lp_norm_sq_z ψ).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    split_ifs <;> simp⟩

private lemma truncSeqZ_mem_domain (α : ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (N : ℕ) :
    truncSeqZ ψ N ∈ (wholeLineSSQVOp α).domain := by
  rw [mem_wholeLineSSQVOp_domain_iff]
  refine memℓp_of_summable_norm_sq_int ?_
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk ↦ ?_
  have hgt : ¬ k.natAbs ≤ N := by rw [Finset.mem_Icc] at hk; omega
  simp [truncSeqZ, hgt]

private lemma tendsto_truncSeqZ (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    Tendsto (fun N : ℕ ↦ truncSeqZ ψ N) atTop (𝓝 ψ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Tendsto (fun s : Finset ℤ ↦ ∑ k ∈ s, ‖ψ k‖ ^ 2) atTop
      (𝓝 (∑' k : ℤ, ‖ψ k‖ ^ 2)) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using
      (summable_lp_norm_sq_z ψ).hasSum
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hsum (Metric.ball_mem_nhds _ (sq_pos_of_pos hε)))
  refine ⟨S.sup Int.natAbs, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖truncSeqZ ψ n - ψ‖ ^ 2 < ε ^ 2 := by
    rw [lp_norm_sq_eq_tsum_int]
    have htail : ∑' k : ℤ, ‖(truncSeqZ ψ n - ψ) k‖ ^ 2 =
        (∑' k : ℤ, ‖ψ k‖ ^ 2) - ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖ψ k‖ ^ 2 := by
      have hpart : ∀ k : ℤ,
          ‖(truncSeqZ ψ n - ψ) k‖ ^ 2 +
            (if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then ‖ψ k‖ ^ 2 else 0) = ‖ψ k‖ ^ 2 := fun k ↦ by
        simp only [lp.coeFn_sub, Pi.sub_apply, truncSeqZ, Finset.mem_Icc]
        by_cases hk : k.natAbs ≤ n
        · have hk' : -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ) := by omega
          simp [hk, hk']
        · have hk' : ¬(-(n : ℤ) ≤ k ∧ k ≤ (n : ℤ)) := by omega
          simp [hk, hk']
      have hsub1 : Summable (fun k : ℤ ↦ ‖(truncSeqZ ψ n - ψ) k‖ ^ 2) :=
        summable_lp_norm_sq_z _
      have hsub2 : Summable (fun k : ℤ ↦
          if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then ‖ψ k‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun k hk ↦ by simp [hk]
      have hsum_eq := hsub1.tsum_add hsub2
      simp_rw [hpart] at hsum_eq
      have h2_eq :
          (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then ‖ψ k‖ ^ 2 else 0) =
            ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖ψ k‖ ^ 2 := by
        rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun k hk ↦ by simp [hk])]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [h2_eq] at hsum_eq
      linarith
    have hS_sub : S ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := fun k hk ↦ by
      rw [Finset.mem_Icc]; have := (Finset.le_sup (f := Int.natAbs) hk).trans hn; omega
    have hnear := hS (Finset.Icc (-(n : ℤ)) (n : ℤ)) hS_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      ((summable_lp_norm_sq_z ψ).sum_le_tsum _ fun _ _ ↦ sq_nonneg _)), neg_sub] at hnear
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

private lemma tendsto_spectralQuadForm_of_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} {e : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (hA : A.IsFormalAdjoint A) (he : A.IsOrderedEigenbasis e lam)
    (hlam_nn : ∀ m : ℕ, 0 ≤ lam m) {x : ℕ → H} {x₀ : H}
    (hx_dom : ∀ N : ℕ, x N ∈ A.domain) (hx_lim : Tendsto x atTop (𝓝 x₀))
    {C : ℝ} (hx_bdd : ∀ N : ℕ, RCLike.re ⟪x N, A ⟨x N, hx_dom N⟩⟫_ℂ ≤ C)
    {tail : ℕ → ℝ} (htail_lim : Tendsto tail atTop (𝓝 0))
    (hdiff_bdd : ∀ M N : ℕ, M ≤ N →
      RCLike.re ⟪x N - x M, A ⟨x N - x M, A.domain.sub_mem (hx_dom N) (hx_dom M)⟩⟫_ℂ ≤
        tail M) :
    A.MemQuadFormDomain x₀ ∧
      Tendsto (fun M : ℕ ↦ RCLike.re ⟪x M, A ⟨x M, hx_dom M⟩⟫_ℂ) atTop
        (𝓝 (A.spectralQuadForm x₀)) := by
  have hmem_of : ∀ {y : H} {yseq : ℕ → H} (hy_dom : ∀ N, yseq N ∈ A.domain)
      (hy_lim : Tendsto yseq atTop (𝓝 y)) {B : ℝ}
      (hy_bdd : ∀ᶠ N in atTop, RCLike.re ⟪yseq N, A ⟨yseq N, hy_dom N⟩⟫_ℂ ≤ B),
      A.MemQuadFormDomain y ∧
        Summable (fun m : ℕ ↦ |lam m| * ‖e.repr y m‖ ^ 2) ∧
        A.spectralQuadForm y ≤ B := by
    intro y yseq hy_dom hy_lim B hy_bdd
    have hpartial : ∀ K : ℕ, ∑ m ∈ Finset.range K, lam m * ‖e.repr y m‖ ^ 2 ≤ B := fun K ↦ by
      have hlim : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range K, lam m * ‖e.repr (yseq N) m‖ ^ 2)
          atTop (𝓝 (∑ m ∈ Finset.range K, lam m * ‖e.repr y m‖ ^ 2)) := by
        induction K with
        | zero => simp
        | succ K ih =>
          simp only [Finset.sum_range_succ]
          refine ih.add (tendsto_const_nhds.mul ?_)
          have hcomp : Continuous (fun z : H ↦ ‖e.repr z K‖ ^ 2) :=
            (((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 K).continuous.comp
              e.repr.continuous).norm).pow 2
          exact (hcomp.tendsto y).comp hy_lim
      have hle : ∀ᶠ N in atTop,
          ∑ m ∈ Finset.range K, lam m * ‖e.repr (yseq N) m‖ ^ 2 ≤ B := by
        filter_upwards [hy_bdd] with N hN
        have hq := A.spectralQuadForm_eq_re_inner hA he (hy_dom N)
        have hmemN := A.memQuadFormDomain_of_mem_domain hA he (hy_dom N)
        rw [A.spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he hmemN] at hq
        have hs : Summable (fun m : ℕ ↦ lam m * ‖e.repr (yseq N) m‖ ^ 2) := by
          have hdom : Summable (fun m ↦ (1 / 2 : ℝ) * (‖e.repr (yseq N) m‖ ^ 2 +
              ‖e.repr (A ⟨yseq N, hy_dom N⟩) m‖ ^ 2)) :=
            ((summable_lp_norm_sq_nat (e.repr (yseq N))).add
              (summable_lp_norm_sq_nat (e.repr (A ⟨yseq N, hy_dom N⟩)))).mul_left _
          exact hdom.of_nonneg_of_le (fun m ↦ mul_nonneg (hlam_nn m) (sq_nonneg _)) fun m ↦ by
            rw [he.repr_apply hA ⟨yseq N, hy_dom N⟩ m, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow]
            have hle_abs : lam m ≤ |lam m| := le_abs_self _
            nlinarith [sq_nonneg (|lam m| - 1), sq_nonneg ‖e.repr (yseq N) m‖]
        exact (hs.sum_le_tsum _ fun m _ ↦ mul_nonneg (hlam_nn m) (sq_nonneg _)).trans
          (hq ▸ hN)
      exact le_of_tendsto hlim hle
    have hsum : Summable (fun m : ℕ ↦ |lam m| * ‖e.repr y m‖ ^ 2) :=
      (summable_of_sum_range_le (fun m ↦ mul_nonneg (hlam_nn m) (sq_nonneg _)) hpartial).congr
        fun m ↦ by rw [abs_of_nonneg (hlam_nn m)]
    have hmem : A.MemQuadFormDomain y := A.memQuadFormDomain_of_isOrderedEigenbasis he hsum
    refine ⟨hmem, hsum, ?_⟩
    rw [A.spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he hmem]
    exact (hsum.congr fun m ↦ by rw [abs_of_nonneg (hlam_nn m)]).tsum_le_of_sum_range_le hpartial
  obtain ⟨hx₀_mem, hx₀_sum, _⟩ := hmem_of hx_dom hx_lim (Filter.Eventually.of_forall hx_bdd)
  have hx_sum : ∀ M : ℕ, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (x M) m‖ ^ 2) := fun M ↦
    (hmem_of (fun _ ↦ hx_dom M) tendsto_const_nhds
      (Filter.Eventually.of_forall fun _ ↦ hx_bdd M)).2.1
  have htail_mem : ∀ M : ℕ, A.MemQuadFormDomain (x₀ - x M) ∧
      Summable (fun m : ℕ ↦ |lam m| * ‖e.repr (x₀ - x M) m‖ ^ 2) ∧
      A.spectralQuadForm (x₀ - x M) ≤ tail M := fun M ↦
    hmem_of (fun N ↦ A.domain.sub_mem (hx_dom N) (hx_dom M)) (hx_lim.sub tendsto_const_nhds)
      (Filter.eventually_atTop.mpr ⟨M, fun N hMN ↦ hdiff_bdd M N hMN⟩)
  let S : ∀ u : H, Summable (fun m : ℕ ↦ |lam m| * ‖e.repr u m‖ ^ 2) → lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun u hu ↦
      ⟨fun m : ℕ ↦ (Real.sqrt (lam m) : ℂ) * e.repr u m, memℓp_of_summable_norm_sq_nat <|
        hu.congr fun m ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (hlam_nn m), abs_of_nonneg (hlam_nn m)]⟩
  have hS_norm_sq : ∀ (u : H) (hu : Summable (fun m : ℕ ↦ |lam m| * ‖e.repr u m‖ ^ 2))
      (hqu : A.MemQuadFormDomain u),
      ‖S u hu‖ ^ 2 = A.spectralQuadForm u := fun u hu hqu ↦ by
    rw [lp_norm_sq_eq_tsum_nat, A.spectralQuadForm_eq_tsum_of_isOrderedEigenbasis hA he hqu]
    refine tsum_congr fun m ↦ ?_
    change ‖(Real.sqrt (lam m) : ℂ) * e.repr u m‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hlam_nn m)]
  have hS_sub : ∀ M : ℕ,
      S x₀ hx₀_sum - S (x M) (hx_sum M) = S (x₀ - x M) (htail_mem M).2.1 := fun M ↦ by
    ext m
    change (Real.sqrt (lam m) : ℂ) * e.repr x₀ m - (Real.sqrt (lam m) : ℂ) * e.repr (x M) m =
      (Real.sqrt (lam m) : ℂ) * e.repr (x₀ - x M) m
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, mul_sub]
  have hS_sq_tend :
      Tendsto (fun M : ℕ ↦ ‖S (x M) (hx_sum M) - S x₀ hx₀_sum‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun M ↦ ?_) htail_lim
    rw [norm_sub_rev, hS_sub M, hS_norm_sq _ (htail_mem M).2.1 (htail_mem M).1]
    exact (htail_mem M).2.2
  have hS_lim : Tendsto (fun M : ℕ ↦ S (x M) (hx_sum M)) atTop (𝓝 (S x₀ hx₀_sum)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt :
        Tendsto (fun M : ℕ ↦ Real.sqrt (‖S (x M) (hx_sum M) - S x₀ hx₀_sum‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hS_sq_tend
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  refine ⟨hx₀_mem, ?_⟩
  have hnorm_lim := (hS_lim.norm).pow 2
  rw [hS_norm_sq x₀ hx₀_sum hx₀_mem] at hnorm_lim
  refine hnorm_lim.congr fun M ↦ ?_
  rw [hS_norm_sq (x M) (hx_sum M) (A.memQuadFormDomain_of_mem_domain hA he (hx_dom M)),
    A.spectralQuadForm_eq_re_inner hA he (hx_dom M)]

private lemma tendsto_tsum_tail_zero {g : ℤ → ℝ} (hg : Summable g) (hgn : ∀ k : ℤ, 0 ≤ g k) :
    Tendsto (fun M : ℕ ↦ ∑' k : ℤ, if M < k.natAbs then g k else 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Tendsto (fun s : Finset ℤ ↦ ∑ k ∈ s, g k) atTop (𝓝 (∑' k : ℤ, g k)) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hg.hasSum
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hsum (Metric.ball_mem_nhds _ hε))
  refine ⟨S.sup Int.natAbs, fun M hM ↦ ?_⟩
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hpart : ∀ k : ℤ,
      (if M < k.natAbs then g k else 0) + (if k ∈ I then g k else 0) = g k := fun k ↦ by
    simp only [I, Finset.mem_Icc]
    by_cases hk : M < k.natAbs
    · have hk' : ¬(-(M : ℤ) ≤ k ∧ k ≤ (M : ℤ)) := by omega
      simp [hk, hk']
    · have hk' : -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) := by omega
      simp [hk, hk']
  have hs1 : Summable (fun k : ℤ ↦ if M < k.natAbs then g k else 0) :=
    hg.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hgn k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hgn k])
  have hs2 : Summable (fun k : ℤ ↦ if k ∈ I then g k else 0) :=
    summable_of_ne_finset_zero (s := I) fun k hk ↦ by simp [hk]
  have hsum_eq := hs1.tsum_add hs2
  simp_rw [hpart] at hsum_eq
  have h2_eq : (∑' k : ℤ, if k ∈ I then g k else 0) = ∑ k ∈ I, g k := by
    rw [tsum_eq_sum (s := I) (fun k hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  rw [h2_eq] at hsum_eq
  have htail_eq :
      (∑' k : ℤ, if M < k.natAbs then g k else 0) = (∑' k : ℤ, g k) - ∑ k ∈ I, g k := by
    linarith
  have hS_sub : S ⊆ I := fun k hk ↦ by
    rw [Finset.mem_Icc]; have := (Finset.le_sup (f := Int.natAbs) hk).trans hM; omega
  have hnear := hS I hS_sub
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hnear
  rw [Real.dist_eq, sub_zero, htail_eq,
    abs_of_nonneg (sub_nonneg.mpr (hg.sum_le_tsum I fun k _ ↦ hgn k))]
  exact lt_of_le_of_lt (le_abs_self _) hnear

private lemma summable_alpha_sq_norm_of_sobolev {α : ℝ} (f : AddCircle.Sobolev 1 1) :
    Summable (fun k : ℤ ↦ α * (k : ℝ) ^ 2 * ‖f.coeff k‖ ^ 2) := by
  have hs := (AddCircle.Sobolev.hasSum_norm_sq (AddCircle.Sobolev.derivCLM 1 f)).summable
  simp only [AddCircle.Sobolev.derivWeightSq_zero_order, mul_one, one_mul,
    AddCircle.Sobolev.coeff_derivCLM, Complex.ofReal_one, div_one] at hs
  refine (hs.mul_left (α / (4 * Real.pi ^ 2))).congr fun k ↦ ?_
  have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_sq :
      ‖2 * (Real.pi : ℂ) * Complex.I * (k : ℤ)‖ ^ 2 = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, h2pi, Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow,
      sq_abs]
    ring
  rw [norm_mul, mul_pow, hnorm_sq]
  have hpi0 : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hpi0]

private lemma re_inner_wholeLineSSQVOp_eq_even_add_odd {α : ℝ}
    {u : lp (fun _ : ℤ ↦ ℂ) 2} (hu : u ∈ (wholeLineSSQVOp α).domain) :
    let uE := (evenOddIsometry u).fst
    let uO := (evenOddIsometry u).snd
    ∃ (huE : uE ∈ (opEven α).domain) (huO : uO ∈ (opOdd α).domain),
      RCLike.re ⟪u, wholeLineSSQVOp α ⟨u, hu⟩⟫_ℂ =
        RCLike.re ⟪uE, opEven α ⟨uE, huE⟩⟫_ℂ + RCLike.re ⟪uO, opOdd α ⟨uO, huO⟩⟫_ℂ := by
  intro uE uO
  have hprod : evenOddIsometry u ∈ (prodDirectOp (opEven α) (opOdd α)).domain := by
    have h := hu
    rwa [wholeLineSSQVOp_def, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm] at h
  obtain ⟨huE, huO⟩ := mem_prodDirectOp_domain.mp hprod
  refine ⟨huE, huO, ?_⟩
  have h1 : ⟪u, wholeLineSSQVOp α ⟨u, hu⟩⟫_ℂ =
      ⟪evenOddIsometry u, prodDirectOp (opEven α) (opOdd α) ⟨evenOddIsometry u, hprod⟩⟫_ℂ := by
    have hu' : u ∈ (LinearPMap.unitaryConj evenOddIsometry.symm
        (prodDirectOp (opEven α) (opOdd α))).domain := by
      dsimp only [wholeLineSSQVOp] at hu; exact hu
    have huc := LinearPMap.unitaryConj_apply evenOddIsometry.symm
      (prodDirectOp (opEven α) (opOdd α)) ⟨u, hu'⟩
    have heq_dom : (⟨evenOddIsometry.symm.symm u,
        (LinearPMap.mem_unitaryConj_domain_iff (U := evenOddIsometry.symm)
          (A := prodDirectOp (opEven α) (opOdd α))).mp hu'⟩ :
        (prodDirectOp (opEven α) (opOdd α)).domain) = ⟨evenOddIsometry u, hprod⟩ :=
      Subtype.ext (by simp)
    change (wholeLineSSQVOp α ⟨u, hu⟩ : lp (fun _ : ℤ ↦ ℂ) 2) = _ at huc
    rw [heq_dom] at huc
    rw [huc]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      evenOddIsometry.symm.inner_map_map (evenOddIsometry u)
        (prodDirectOp (opEven α) (opOdd α) ⟨evenOddIsometry u, hprod⟩)
  rw [h1, WithLp.prod_inner_apply]
  simp [prodDirectOp_apply_fst, prodDirectOp_apply_snd, uE, uO]

private lemma re_inner_wholeLineSSQVOp_le_sum {α : ℝ} (hα : 0 ≤ α)
    {u : lp (fun _ : ℤ ↦ ℂ) 2} (hu : u ∈ (wholeLineSSQVOp α).domain)
    {g : ℤ → ℝ} (hga : Summable (fun k : ℤ ↦ α * (k : ℝ) ^ 2 * g k)) (hg : Summable g)
    (hle : ∀ k : ℤ, ‖u k‖ ^ 2 ≤ g k) :
    RCLike.re ⟪u, wholeLineSSQVOp α ⟨u, hu⟩⟫_ℂ ≤
      (∑' k : ℤ, α * (k : ℝ) ^ 2 * g k) + 4 * ∑' k : ℤ, g k := by
  rw [re_inner_wholeLineSSQVOp_eq hα ⟨u, hu⟩]
  have h1 : ∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖u k‖ ^ 2 ≤ ∑' k : ℤ, α * (k : ℝ) ^ 2 * g k :=
    (summable_alpha_sq_norm_of_mem_domain hα hu).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (hle k) (by positivity)) hga
  have h2_le : ∀ k : ℤ, ‖u (k + 1) - u k‖ ^ 2 ≤ 2 * ‖u (k + 1)‖ ^ 2 + 2 * ‖u k‖ ^ 2 := fun k ↦ by
    have htri : ‖u (k + 1) - u k‖ ^ 2 ≤ (‖u (k + 1)‖ + ‖u k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    nlinarith [sq_nonneg (‖u (k + 1)‖ - ‖u k‖)]
  have hu0 := summable_lp_norm_sq_z u
  have hu1 : Summable (fun k : ℤ ↦ ‖u (k + 1)‖ ^ 2) := (Equiv.addRight (1 : ℤ)).summable_iff.mpr hu0
  have h2 : ∑' k : ℤ, ‖u (k + 1) - u k‖ ^ 2 ≤ 4 * ∑' k : ℤ, g k := by
    calc ∑' k : ℤ, ‖u (k + 1) - u k‖ ^ 2
        ≤ ∑' k : ℤ, (2 * ‖u (k + 1)‖ ^ 2 + 2 * ‖u k‖ ^ 2) :=
          (summable_lp_diff_sq u).tsum_le_tsum h2_le ((hu1.mul_left 2).add (hu0.mul_left 2))
      _ = 2 * (∑' k : ℤ, ‖u (k + 1)‖ ^ 2) + 2 * (∑' k : ℤ, ‖u k‖ ^ 2) := by
          rw [(hu1.mul_left 2).tsum_add (hu0.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ = 4 * ∑' k : ℤ, ‖u k‖ ^ 2 := by
          have hshift : ∑' k : ℤ, ‖u (k + 1)‖ ^ 2 = ∑' k : ℤ, ‖u k‖ ^ 2 :=
            (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ ↦ ‖u k‖ ^ 2)
          rw [hshift]; ring
      _ ≤ 4 * ∑' k : ℤ, g k :=
          mul_le_mul_of_nonneg_left (hu0.tsum_le_tsum hle hg) (by norm_num)
  linarith

/-- **Lemma 2 (`lemEvenOdd`, quadratic-form part)**: for every `α > 0` and
`f : AddCircle.Sobolev 1 1`, letting `ψ := fourierSeqCLM f` and `(ψE, ψO) := evenOddIsometry ψ`,
we have `ψ ∈ dom(q_{B_α})`, `ψE ∈ dom(q_{B_α^E})`, `ψO ∈ dom(q_{B_α^O})`, and
`spatialSpectralQuadForm α f = q_{B_α}(ψ) = q_{B_α^E}(ψE) + q_{B_α^O}(ψO)`. -/
theorem lemEvenOdd_quadForm {α : ℝ} (hα : 0 < α) (f : AddCircle.Sobolev 1 1) :
    let ψ := fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)
    let ψE := (evenOddIsometry ψ).fst
    let ψO := (evenOddIsometry ψ).snd
    (wholeLineSSQVOp α).MemQuadFormDomain ψ ∧
      (opEven α).MemQuadFormDomain ψE ∧
      (opOdd α).MemQuadFormDomain ψO ∧
      spatialSpectralQuadForm α f = (wholeLineSSQVOp α).spectralQuadForm ψ ∧
      (wholeLineSSQVOp α).spectralQuadForm ψ =
        (opEven α).spectralQuadForm ψE + (opOdd α).spectralQuadForm ψO := by
  intro ψ ψE ψO
  let xZ : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 := fun N ↦ truncSeqZ ψ N
  let xE : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦ (evenOddIsometry (xZ N)).fst
  let xO : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦ (evenOddIsometry (xZ N)).snd
  have hxZ_dom : ∀ N : ℕ, xZ N ∈ (wholeLineSSQVOp α).domain := fun N ↦
    truncSeqZ_mem_domain α ψ N
  have hxE_dom : ∀ N : ℕ, xE N ∈ (opEven α).domain := fun N ↦
    (re_inner_wholeLineSSQVOp_eq_even_add_odd (hxZ_dom N)).choose
  have hxO_dom : ∀ N : ℕ, xO N ∈ (opOdd α).domain := fun N ↦
    (re_inner_wholeLineSSQVOp_eq_even_add_odd (hxZ_dom N)).choose_spec.choose
  have hre_split : ∀ N : ℕ,
      RCLike.re ⟪xZ N, wholeLineSSQVOp α ⟨xZ N, hxZ_dom N⟩⟫_ℂ =
        RCLike.re ⟪xE N, opEven α ⟨xE N, hxE_dom N⟩⟫_ℂ +
          RCLike.re ⟪xO N, opOdd α ⟨xO N, hxO_dom N⟩⟫_ℂ := fun N ↦
    (re_inner_wholeLineSSQVOp_eq_even_add_odd (hxZ_dom N)).choose_spec.choose_spec
  have hxZ_lim : Tendsto xZ atTop (𝓝 ψ) := tendsto_truncSeqZ ψ
  have hxE_lim : Tendsto xE atTop (𝓝 ψE) :=
    ((WithLp.fstL 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).continuous.comp
      evenOddIsometry.continuous).continuousAt.tendsto.comp hxZ_lim
  have hxO_lim : Tendsto xO atTop (𝓝 ψO) :=
    ((WithLp.sndL 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).continuous.comp
      evenOddIsometry.continuous).continuousAt.tendsto.comp hxZ_lim
  have hs_l2 : Summable (fun k : ℤ ↦ ‖ψ k‖ ^ 2) := summable_lp_norm_sq_z ψ
  have hs_alpha : Summable (fun k : ℤ ↦ α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2) := by
    simpa only [ψ, fourierSeqCLM_apply, AddCircle.Sobolev.coeff_inclusion] using
      summable_alpha_sq_norm_of_sobolev f
  let C : ℝ := (∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2) + 4 * ∑' k : ℤ, ‖ψ k‖ ^ 2
  let tail : ℕ → ℝ := fun M ↦
    (∑' k : ℤ, if M < k.natAbs then α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 else 0) +
      4 * ∑' k : ℤ, if M < k.natAbs then ‖ψ k‖ ^ 2 else 0
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    simpa [tail] using (tendsto_tsum_tail_zero hs_alpha (fun _ ↦ by positivity)).add
      ((tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_tsum_tail_zero hs_l2 (fun _ ↦ sq_nonneg _)))
  have hxZ_bdd : ∀ N : ℕ, RCLike.re ⟪xZ N, wholeLineSSQVOp α ⟨xZ N, hxZ_dom N⟩⟫_ℂ ≤ C :=
    fun N ↦ re_inner_wholeLineSSQVOp_le_sum hα.le (hxZ_dom N) hs_alpha hs_l2 fun k ↦ by
      dsimp only [xZ, truncSeqZ]; split_ifs <;> simp
  have hxZ_diff_bdd : ∀ M N : ℕ, M ≤ N →
      RCLike.re ⟪xZ N - xZ M, wholeLineSSQVOp α
        ⟨xZ N - xZ M, (wholeLineSSQVOp α).domain.sub_mem (hxZ_dom N) (hxZ_dom M)⟩⟫_ℂ ≤
          tail M := by
    intro M N hMN
    let gM : ℤ → ℝ := fun k ↦ if M < k.natAbs then ‖ψ k‖ ^ 2 else 0
    have hgaM : Summable (fun k : ℤ ↦ α * (k : ℝ) ^ 2 * gM k) :=
      hs_alpha.of_nonneg_of_le (fun k ↦ by dsimp only [gM]; split_ifs <;> positivity)
        fun k ↦ by
          dsimp only [gM]
          split_ifs
          · exact le_rfl
          · rw [mul_zero]; positivity
    have hgM : Summable gM :=
      hs_l2.of_nonneg_of_le (fun k ↦ by dsimp only [gM]; split_ifs <;> positivity)
        fun k ↦ by dsimp only [gM]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    have hleM : ∀ k : ℤ, ‖(xZ N - xZ M) k‖ ^ 2 ≤ gM k := fun k ↦ by
      simp only [lp.coeFn_sub, Pi.sub_apply, xZ, truncSeqZ, gM]
      by_cases hkN : k.natAbs ≤ N <;> by_cases hkM : k.natAbs ≤ M
      · have hnot : ¬ M < k.natAbs := by omega
        simp [hkN, hkM, hnot]
      · have hlt : M < k.natAbs := by omega
        simp [hkN, hkM, hlt]
      · omega
      · have hlt : M < k.natAbs := by omega
        simp [hkN, hkM, hlt]
    have hbd := re_inner_wholeLineSSQVOp_le_sum hα.le
      ((wholeLineSSQVOp α).domain.sub_mem (hxZ_dom N) (hxZ_dom M)) hgaM hgM hleM
    have heq_ga : (fun k : ℤ ↦ α * (k : ℝ) ^ 2 * gM k) =
        fun k : ℤ ↦ if M < k.natAbs then α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 else 0 := by
      ext k; dsimp only [gM]; split_ifs <;> ring
    simpa only [tail, heq_ga] using hbd
  have hxE_bdd : ∀ N : ℕ, RCLike.re ⟪xE N, opEven α ⟨xE N, hxE_dom N⟩⟫_ℂ ≤ C := fun N ↦ by
    have hO_nn : 0 ≤ RCLike.re ⟪xO N, opOdd α ⟨xO N, hxO_dom N⟩⟫_ℂ :=
      le_trans (by positivity) ((hasLowerBound_opOdd hα.le).le_re_inner ⟨xO N, hxO_dom N⟩)
    linarith [hre_split N, hxZ_bdd N]
  have hxO_bdd : ∀ N : ℕ, RCLike.re ⟪xO N, opOdd α ⟨xO N, hxO_dom N⟩⟫_ℂ ≤ C := fun N ↦ by
    have hE_nn : 0 ≤ RCLike.re ⟪xE N, opEven α ⟨xE N, hxE_dom N⟩⟫_ℂ := by
      simpa using (hasLowerBound_opEven hα.le).le_re_inner ⟨xE N, hxE_dom N⟩
    linarith [hre_split N, hxZ_bdd N]
  have hdiff_split : ∀ M N : ℕ,
      RCLike.re ⟪xZ N - xZ M, wholeLineSSQVOp α
          ⟨xZ N - xZ M, (wholeLineSSQVOp α).domain.sub_mem (hxZ_dom N) (hxZ_dom M)⟩⟫_ℂ =
        RCLike.re ⟪xE N - xE M, opEven α
          ⟨xE N - xE M, (opEven α).domain.sub_mem (hxE_dom N) (hxE_dom M)⟩⟫_ℂ +
        RCLike.re ⟪xO N - xO M, opOdd α
          ⟨xO N - xO M, (opOdd α).domain.sub_mem (hxO_dom N) (hxO_dom M)⟩⟫_ℂ := fun M N ↦ by
    have hsp := re_inner_wholeLineSSQVOp_eq_even_add_odd
      ((wholeLineSSQVOp α).domain.sub_mem (hxZ_dom N) (hxZ_dom M))
    obtain ⟨hE', hO', heq⟩ := hsp
    have heqE : (evenOddIsometry (xZ N - xZ M)).fst = xE N - xE M := by
      ext m; simp [xE, map_sub]
    have heqO : (evenOddIsometry (xZ N - xZ M)).snd = xO N - xO M := by
      ext m; simp [xO, map_sub]
    have hsubE : (⟨(evenOddIsometry (xZ N - xZ M)).fst, hE'⟩ : (opEven α).domain) =
        ⟨xE N - xE M, (opEven α).domain.sub_mem (hxE_dom N) (hxE_dom M)⟩ :=
      Subtype.ext heqE
    have hsubO : (⟨(evenOddIsometry (xZ N - xZ M)).snd, hO'⟩ : (opOdd α).domain) =
        ⟨xO N - xO M, (opOdd α).domain.sub_mem (hxO_dom N) (hxO_dom M)⟩ :=
      Subtype.ext heqO
    have hE_eq : RCLike.re ⟪(evenOddIsometry (xZ N - xZ M)).fst, opEven α
        ⟨(evenOddIsometry (xZ N - xZ M)).fst, hE'⟩⟫_ℂ =
        RCLike.re ⟪xE N - xE M, opEven α
          ⟨xE N - xE M, (opEven α).domain.sub_mem (hxE_dom N) (hxE_dom M)⟩⟫_ℂ :=
      congrArg RCLike.re (congrArg₂ (inner ℂ) heqE
        (congrArg (fun z : (opEven α).domain ↦ (opEven α z : lp (fun _ : ℕ ↦ ℂ) 2)) hsubE))
    have hO_eq : RCLike.re ⟪(evenOddIsometry (xZ N - xZ M)).snd, opOdd α
        ⟨(evenOddIsometry (xZ N - xZ M)).snd, hO'⟩⟫_ℂ =
        RCLike.re ⟪xO N - xO M, opOdd α
          ⟨xO N - xO M, (opOdd α).domain.sub_mem (hxO_dom N) (hxO_dom M)⟩⟫_ℂ :=
      congrArg RCLike.re (congrArg₂ (inner ℂ) heqO
        (congrArg (fun z : (opOdd α).domain ↦ (opOdd α z : lp (fun _ : ℕ ↦ ℂ) 2)) hsubO))
    rw [heq, hE_eq, hO_eq]
  have hxE_diff_bdd : ∀ M N : ℕ, M ≤ N →
      RCLike.re ⟪xE N - xE M, opEven α
        ⟨xE N - xE M, (opEven α).domain.sub_mem (hxE_dom N) (hxE_dom M)⟩⟫_ℂ ≤ tail M :=
    fun M N hMN ↦ by
      have hO_nn : 0 ≤ RCLike.re ⟪xO N - xO M, opOdd α
          ⟨xO N - xO M, (opOdd α).domain.sub_mem (hxO_dom N) (hxO_dom M)⟩⟫_ℂ :=
        le_trans (by positivity) ((hasLowerBound_opOdd hα.le).le_re_inner _)
      linarith [hdiff_split M N, hxZ_diff_bdd M N hMN]
  have hxO_diff_bdd : ∀ M N : ℕ, M ≤ N →
      RCLike.re ⟪xO N - xO M, opOdd α
        ⟨xO N - xO M, (opOdd α).domain.sub_mem (hxO_dom N) (hxO_dom M)⟩⟫_ℂ ≤ tail M :=
    fun M N hMN ↦ by
      have hE_nn : 0 ≤ RCLike.re ⟪xE N - xE M, opEven α
          ⟨xE N - xE M, (opEven α).domain.sub_mem (hxE_dom N) (hxE_dom M)⟩⟫_ℂ := by
        simpa using (hasLowerBound_opEven hα.le).le_re_inner
          ⟨xE N - xE M, (opEven α).domain.sub_mem (hxE_dom N) (hxE_dom M)⟩
      linarith [hdiff_split M N, hxZ_diff_bdd M N hMN]
  obtain ⟨eZ, lamZ, heZ⟩ := exists_isOrderedEigenbasis_wholeLineSSQVOp hα
  obtain ⟨eE, lamE, heE⟩ := exists_isOrderedEigenbasis_opEven hα
  obtain ⟨eO, lamO, heO⟩ := exists_isOrderedEigenbasis_opOdd hα
  have hlamZ_nn : ∀ m : ℕ, 0 ≤ lamZ m := fun m ↦ by
    have hlb := (hasLowerBound_wholeLineSSQVOp hα.le).le_re_inner ⟨eZ m, heZ.mem_domain m⟩
    rw [heZ.apply_eq m, inner_smul_right, inner_self_eq_norm_sq_to_K, eZ.orthonormal.1 m] at hlb
    simpa using hlb
  have hlamE_nn : ∀ m : ℕ, 0 ≤ lamE m := fun m ↦ by
    have hlb := (hasLowerBound_opEven hα.le).le_re_inner ⟨eE m, heE.mem_domain m⟩
    rw [heE.apply_eq m, inner_smul_right, inner_self_eq_norm_sq_to_K, eE.orthonormal.1 m] at hlb
    simpa using hlb
  have hlamO_nn : ∀ m : ℕ, 0 ≤ lamO m := fun m ↦ by
    have hlb := (hasLowerBound_opOdd hα.le).le_re_inner ⟨eO m, heO.mem_domain m⟩
    rw [heO.apply_eq m, inner_smul_right, inner_self_eq_norm_sq_to_K, eO.orthonormal.1 m] at hlb
    have hhlb : α ≤ lamO m := by simpa using hlb
    linarith
  obtain ⟨hmemZ, htendZ⟩ := tendsto_spectralQuadForm_of_approx
    (isSelfAdjoint_wholeLineSSQVOp α).isFormalAdjoint heZ hlamZ_nn hxZ_dom hxZ_lim
    hxZ_bdd htail_lim hxZ_diff_bdd
  obtain ⟨hmemE, htendE⟩ := tendsto_spectralQuadForm_of_approx
    (isSelfAdjoint_opEven α).isFormalAdjoint heE hlamE_nn hxE_dom hxE_lim
    hxE_bdd htail_lim hxE_diff_bdd
  obtain ⟨hmemO, htendO⟩ := tendsto_spectralQuadForm_of_approx
    (isSelfAdjoint_opOdd α).isFormalAdjoint heO hlamO_nn hxO_dom hxO_lim
    hxO_bdd htail_lim hxO_diff_bdd
  have htend_spatial :
      Tendsto (fun N : ℕ ↦ RCLike.re ⟪xZ N, wholeLineSSQVOp α ⟨xZ N, hxZ_dom N⟩⟫_ℂ) atTop
        (𝓝 (spatialSpectralQuadForm α f)) := by
    have ht1 : Tendsto (fun N : ℕ ↦ ∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖xZ N k‖ ^ 2) atTop
        (𝓝 (∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖f.coeff k‖ ^ 2)) := by
      have hdiff_t1 : ∀ N : ℕ,
          (∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖f.coeff k‖ ^ 2) -
              (∑' k : ℤ, α * (k : ℝ) ^ 2 * ‖xZ N k‖ ^ 2) =
            ∑' k : ℤ, if N < k.natAbs then α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 else 0 := fun N ↦ by
        have hpart : ∀ k : ℤ,
            α * (k : ℝ) ^ 2 * ‖xZ N k‖ ^ 2 +
                (if N < k.natAbs then α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 else 0) =
              α * (k : ℝ) ^ 2 * ‖f.coeff k‖ ^ 2 := fun k ↦ by
          have hcoeff : ψ k = f.coeff k := by simp [ψ]
          dsimp only [xZ, truncSeqZ]
          by_cases hk : k.natAbs ≤ N
          · have hnot : ¬ N < k.natAbs := by omega
            simp [hk, hnot, hcoeff]
          · have hlt : N < k.natAbs := by omega
            simp [hk, hlt, hcoeff]
        have hs1 := summable_alpha_sq_norm_of_mem_domain hα.le (hxZ_dom N)
        have hs2 : Summable (fun k : ℤ ↦
            if N < k.natAbs then α * (k : ℝ) ^ 2 * ‖ψ k‖ ^ 2 else 0) :=
          hs_alpha.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
            fun k ↦ by split_ifs <;> [exact le_rfl; positivity]
        have hsum_eq := hs1.tsum_add hs2
        simp_rw [hpart] at hsum_eq
        linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
        (tendsto_tsum_tail_zero hs_alpha (fun _ ↦ by positivity)) ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hd := hN₀ N hN
      rw [Real.dist_eq, sub_zero, ← hdiff_t1 N, abs_sub_comm] at hd
      exact hd
    have ht2 : Tendsto (fun N : ℕ ↦ ∑' k : ℤ, ‖xZ N (k + 1) - xZ N k‖ ^ 2) atTop
        (𝓝 (∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2)) := by
      have hs_diff : Summable (fun k : ℤ ↦ ‖ψ (k + 1) - ψ k‖ ^ 2) := summable_lp_diff_sq ψ
      have hs_d2 : Summable (fun k : ℤ ↦ 2 * (‖ψ (k + 1)‖ ^ 2 + ‖ψ k‖ ^ 2)) :=
        (((Equiv.addRight (1 : ℤ)).summable_iff.mpr hs_l2).add hs_l2).mul_left 2
      let gdiff : ℤ → ℝ := fun k ↦ ‖ψ (k + 1) - ψ k‖ ^ 2 + 2 * (‖ψ (k + 1)‖ ^ 2 + ‖ψ k‖ ^ 2)
      have hs_gdiff : Summable gdiff := hs_diff.add hs_d2
      have htail_lim2 :
          Tendsto (fun N : ℕ ↦ ∑' k : ℤ, if N - 1 < k.natAbs then gdiff k else 0) atTop
            (𝓝 0) :=
        (tendsto_tsum_tail_zero hs_gdiff (fun _ ↦ by positivity)).comp
          (tendsto_sub_atTop_nat 1)
      have hdist_le : ∀ N : ℕ, 1 ≤ N →
          dist (∑' k : ℤ, ‖xZ N (k + 1) - xZ N k‖ ^ 2)
              (∑' k : ℤ, ‖f.coeff (k + 1) - f.coeff k‖ ^ 2) ≤
            ∑' k : ℤ, if N - 1 < k.natAbs then gdiff k else 0 := fun N hN1 ↦ by
        have hψ_coeff : ∀ k : ℤ, ψ k = f.coeff k := fun k ↦ by simp [ψ]
        simp_rw [← hψ_coeff]
        have hdiff_sub :
            (∑' k : ℤ, ‖xZ N (k + 1) - xZ N k‖ ^ 2) - ∑' k : ℤ, ‖ψ (k + 1) - ψ k‖ ^ 2 =
              ∑' k : ℤ, (‖xZ N (k + 1) - xZ N k‖ ^ 2 - ‖ψ (k + 1) - ψ k‖ ^ 2) :=
          ((summable_lp_diff_sq (xZ N)).tsum_sub hs_diff).symm
        have hdom : ∀ k : ℤ,
            ‖‖xZ N (k + 1) - xZ N k‖ ^ 2 - ‖ψ (k + 1) - ψ k‖ ^ 2‖ ≤
              if N - 1 < k.natAbs then gdiff k else 0 := fun k ↦ by
          by_cases hk : k.natAbs ≤ N - 1
          · have hnot : ¬ N - 1 < k.natAbs := by omega
            have hk0 : k.natAbs ≤ N := by omega
            have hk1 : (k + 1).natAbs ≤ N := by omega
            simp [xZ, truncSeqZ, hk0, hk1, hnot]
          · have hlt : N - 1 < k.natAbs := by omega
            simp only [hlt, ↓reduceIte, Real.norm_eq_abs]
            have hx_tri : ‖xZ N (k + 1) - xZ N k‖ ^ 2 ≤
                2 * (‖ψ (k + 1)‖ ^ 2 + ‖ψ k‖ ^ 2) := by
              have h1 : ‖xZ N (k + 1)‖ ≤ ‖ψ (k + 1)‖ := by
                dsimp only [xZ, truncSeqZ]; split_ifs <;> simp
              have h2 : ‖xZ N k‖ ≤ ‖ψ k‖ := by
                dsimp only [xZ, truncSeqZ]; split_ifs <;> simp
              have htri : ‖xZ N (k + 1) - xZ N k‖ ^ 2 ≤ (‖xZ N (k + 1)‖ + ‖xZ N k‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
              nlinarith [sq_nonneg (‖xZ N (k + 1)‖ - ‖xZ N k‖),
                mul_self_le_mul_self (norm_nonneg _) h1,
                mul_self_le_mul_self (norm_nonneg _) h2]
            rw [abs_sub_le_iff]
            dsimp only [gdiff]
            constructor <;>
              linarith [sq_nonneg ‖xZ N (k + 1) - xZ N k‖, sq_nonneg ‖ψ (k + 1) - ψ k‖]
        have hs_t : Summable (fun k : ℤ ↦ if N - 1 < k.natAbs then gdiff k else 0) :=
          hs_gdiff.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
            fun k ↦ by split_ifs <;> [exact le_rfl; positivity]
        rw [Real.dist_eq, hdiff_sub]
        exact (norm_tsum_le_tsum_norm ((summable_lp_diff_sq (xZ N)).sub hs_diff).norm).trans
          (((summable_lp_diff_sq (xZ N)).sub hs_diff).norm.tsum_le_tsum hdom hs_t)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail_lim2 ε hε
      refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
      have hd := hN₁ N ((le_max_left _ _).trans hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (tsum_nonneg fun k ↦ by split_ifs <;> positivity)] at hd
      exact (hdist_le N ((le_max_right _ _).trans hN)).trans_lt hd
    rw [spatialSpectralQuadForm_eq_h1Energy]
    exact (ht1.add ht2).congr fun N ↦ (re_inner_wholeLineSSQVOp_eq hα.le ⟨xZ N, hxZ_dom N⟩).symm
  refine ⟨hmemZ, hmemE, hmemO, ?_, ?_⟩
  · exact tendsto_nhds_unique htend_spatial htendZ
  · exact tendsto_nhds_unique htendZ ((htendE.add htendO).congr fun N ↦ (hre_split N).symm)

/-- **Lemma 2 (`lemEvenOdd`)**: combined spectral and quadratic-form theorem for
`wholeLineSSQVOp α`, `opEven α`, and `opOdd α` for every `α > 0`. -/
theorem lemEvenOdd {α : ℝ} (hα : 0 < α) :
    (∀ f : AddCircle.Sobolev 1 1,
      let ψ := fourierSeqCLM (AddCircle.Sobolev.inclusion (Nat.zero_le 1) f)
      let ψE := (evenOddIsometry ψ).fst
      let ψO := (evenOddIsometry ψ).snd
      (wholeLineSSQVOp α).MemQuadFormDomain ψ ∧
        (opEven α).MemQuadFormDomain ψE ∧
        (opOdd α).MemQuadFormDomain ψO ∧
        spatialSpectralQuadForm α f = (wholeLineSSQVOp α).spectralQuadForm ψ ∧
        (wholeLineSSQVOp α).spectralQuadForm ψ =
          (opEven α).spectralQuadForm ψE + (opOdd α).spectralQuadForm ψO) ∧
      IsSelfAdjoint (opEven α) ∧ IsSelfAdjoint (opOdd α) ∧ IsSelfAdjoint (wholeLineSSQVOp α) ∧
      (opEven α).HasLowerBound 0 ∧ (opOdd α).HasLowerBound α ∧
        (wholeLineSSQVOp α).HasLowerBound 0 ∧
      (opEven α).HasCompactResolvent ∧ (opOdd α).HasCompactResolvent ∧
        (wholeLineSSQVOp α).HasCompactResolvent ∧
      StrictMono (opEven α).sortedEigenvalue ∧ StrictMono (opOdd α).sortedEigenvalue ∧
      (∀ j k : ℕ, (opEven α).sortedEigenvalue j ≠ (opOdd α).sortedEigenvalue k) ∧
      (∀ k : ℕ, 0 < (opEven α).sortedEigenvalue k) ∧
      (∀ k : ℕ, 0 < (opOdd α).sortedEigenvalue k) ∧
      (∀ k : ℕ, 0 < (wholeLineSSQVOp α).sortedEigenvalue k) :=
  ⟨lemEvenOdd_quadForm hα, lemEvenOdd_spectral hα⟩

end Lemma2

end Papers.arxiv_2304_13239
