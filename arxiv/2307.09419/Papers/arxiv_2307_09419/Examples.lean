module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. A. Sakran, "On the Approximate
   Solution of Integral Equations with Logarithmic Kernels Using the Third Kind of Chebyshev
   Polynomials", arXiv:2307.09419 (2023-07-18), https://arxiv.org/abs/2307.09419.
   Original paper copyright (c) 2023 M. R. A. Sakran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2307_09419.Defs
public import Papers.arxiv_2307_09419.LogIntegrals
public import Papers.arxiv_2307_09419.LobattoMoments
public import Papers.arxiv_2307_09419.Scheme
public import Papers.arxiv_2307_09419.LocalConsistency

import Papers.arxiv_2307_09419.GlobalConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Solutions, Example Convergence, and Section 3 Errata Counterexamples (`arXiv:2307.09419`)

Formalizes the exact analytical solutions and convergence instantiations from Section 4 and
explicit Lean counterexamples on genuine mathematical carriers documenting the Section 3
discrepancies in M. R. A. Sakran, *On the Approximate Solution of Integral Equations with
Logarithmic Kernels Using the Third Kind of Chebyshev Polynomials* (`arXiv:2307.09419v1`). All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Exact solutions and convergence instantiations (Section 4):
  `Papers.«arxiv-2307.09419».example_4_1_sol`,
  `Papers.«arxiv-2307.09419».example_4_2_sol`,
  `Papers.«arxiv-2307.09419».example_4_2_linear_sol`,
  `Papers.«arxiv-2307.09419».example_4_2_convergence_uniformMesh`,
  `Papers.«arxiv-2307.09419».example_4_2_convergence_gradedMesh`.
* Section 3 errata counterexamples:
  `Papers.«arxiv-2307.09419».errata_log_le_one_not_abs`,
  `Papers.«arxiv-2307.09419».errata_rho_drop_kernel`,
  `Papers.«arxiv-2307.09419».errata_omega_missing_binom`,
  `Papers.«arxiv-2307.09419».errata_lemma3_3_uncorrected_c_nu1`,
  `Papers.«arxiv-2307.09419».errata_lemma3_3_uncorrected_c_nu2`,
  `Papers.«arxiv-2307.09419».errata_h_le_inv_N`,
  `Papers.«arxiv-2307.09419».errata_theorem3_1_uncorrected_scheme`.

## Source correspondence

* `main.tex` (`arXiv:2307.09419v1`):
  - Section 4, Example 4.1 (Eq. (40), lines 362–366): `example_4_1_sol`.
  - Section 4, Example 4.2 (Eq. (41), lines 381–385) and its linear Volterra reformulation:
    `example_4_2_sol`, `example_4_2_linear_sol`.
  - Section 3 errata counterexamples (lines 208–226, Eq. (32) on line 283, lines 285–359):
    `errata_log_le_one_not_abs`, `errata_rho_drop_kernel`, `errata_omega_missing_binom`,
    `errata_lemma3_3_uncorrected_c_nu1`, `errata_lemma3_3_uncorrected_c_nu2`,
    `errata_h_le_inv_N`, `errata_theorem3_1_uncorrected_scheme`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_09419

open scoped Polynomial

/-! ### Section 1: Exact Analytical Solutions -/

section ExactSolutions

private lemma intervalIntegrable_log_sub_mul_poly (x : ℝ) (q : ℝ[X]) :
    IntervalIntegrable (fun s ↦ Real.log (x - s) * q.eval s) MeasureTheory.volume 0 x := by
  let p : ℝ[X] := q.comp (Polynomial.C x - Polynomial.X)
  have hp : IntervalIntegrable (fun t ↦ Real.log (1 * t) * p.eval t) MeasureTheory.volume 0 x :=
    intervalIntegrable_log_mul_poly 1 0 x p
  have hcomp : IntervalIntegrable (fun s ↦ Real.log (1 * (x - s)) * p.eval (x - s))
      MeasureTheory.volume 0 x := by
    simpa [sub_self, sub_zero] using (hp.comp_sub_left x).symm
  refine hcomp.congr_ae (MeasureTheory.ae_of_all _ fun s ↦ ?_)
  simp [p]

private lemma intervalIntegrable_log_one_mul_pow (b : ℝ) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (1 * t) * t ^ k) MeasureTheory.volume 0 b := by
  have heq : (fun t : ℝ ↦ Real.log (1 * t) * t ^ k) =
      fun t ↦ Real.log (1 * t) * (Polynomial.X ^ k : ℝ[X]).eval t := by
    ext t
    simp
  rw [heq]
  exact intervalIntegrable_log_mul_poly 1 0 b (Polynomial.X ^ k)

private lemma integral_log_sub_mul_poly (x : ℝ) (q : ℝ[X]) :
    ∫ s in (0 : ℝ)..x, Real.log (x - s) * q.eval s =
      ∫ t in (0 : ℝ)..x, Real.log (1 * t) * (q.comp (Polynomial.C x - Polynomial.X)).eval t := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 * t) * (q.comp (Polynomial.C x - Polynomial.X)).eval t
  have heq : (fun s : ℝ ↦ Real.log (x - s) * q.eval s) = fun s ↦ g (x - s) := by
    ext s
    simp [g]
  rw [heq, intervalIntegral.integral_comp_sub_left g x, sub_self, sub_zero]

private lemma integral_log_mul_id {b : ℝ} (hb : 0 < b) :
    ∫ t in (0 : ℝ)..b, Real.log (1 * t) * t =
      (1 / 2 : ℝ) * b ^ 2 * Real.log b - (1 / 4 : ℝ) * b ^ 2 := by
  have h := integral_log_mul_pow 1 b zero_lt_one hb 1
  simp only [Nat.cast_one, one_mul, pow_one] at h
  have heq : (fun t : ℝ ↦ Real.log (1 * t) * t) = fun t ↦ Real.log t * t := by
    ext t
    rw [one_mul]
  rw [heq, h]
  ring

private lemma integral_log_mul_sub {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, Real.log (1 * t) * (x - t) =
      (1 / 2 : ℝ) * x ^ 2 * Real.log x - (3 / 4 : ℝ) * x ^ 2 := by
  have heq : (fun t : ℝ ↦ Real.log (1 * t) * (x - t)) =
      fun t ↦ x * (Real.log (1 * t) * t ^ 0) - Real.log (1 * t) * t ^ 1 := by
    ext t
    ring
  have hi0 := intervalIntegrable_log_one_mul_pow x 0
  have hi1 := intervalIntegrable_log_one_mul_pow x 1
  rw [heq, intervalIntegral.integral_sub (hi0.const_mul x) hi1,
    intervalIntegral.integral_const_mul, integral_log_mul_pow 1 x zero_lt_one hx 0,
    integral_log_mul_pow 1 x zero_lt_one hx 1]
  simp only [Nat.cast_zero, zero_add, pow_one, one_mul, Nat.cast_one]
  ring

private lemma integral_log_sub_mul_id {x : ℝ} (hx : 0 < x) :
    ∫ s in (0 : ℝ)..x, Real.log (x - s) * s =
      (1 / 2 : ℝ) * x ^ 2 * Real.log x - (3 / 4 : ℝ) * x ^ 2 := by
  have h1 : (fun s : ℝ ↦ Real.log (x - s) * s) =
      fun s ↦ Real.log (x - s) * Polynomial.X.eval s := by
    ext s
    simp
  rw [h1, integral_log_sub_mul_poly]
  have h2 : (fun t : ℝ ↦ Real.log (1 * t) *
        (Polynomial.X.comp (Polynomial.C x - Polynomial.X)).eval t) =
      fun t ↦ Real.log (1 * t) * (x - t) := by
    ext t
    simp
  rw [h2, integral_log_mul_sub hx]

/-- Exact solution `y(x) = √x` to the nonlinear logarithmic Volterra integral equation
`y(x) = (3 / 4) x² - (1 / 2) x² log x + √x + ∫_0^x log(x - s) y(s)² ds` on `[0, X]`. -/
theorem example_4_1_sol {X : ℝ} (hX : 0 ≤ X) :
    IsLogVolterraSol X
      (fun x ↦ (3 / 4 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * x ^ 2 * Real.log x + Real.sqrt x)
      (fun _ _ z ↦ z ^ 2) Real.sqrt := by
  rw [isLogVolterraSol_iff]
  refine ⟨hX, Real.continuous_sqrt.continuousOn, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have heqOn : Set.EqOn (fun s ↦ Real.log (x - s) * Real.sqrt s ^ 2)
        (fun s ↦ Real.log (x - s) * Polynomial.X.eval s) (Set.uIcc 0 x) := by
      intro s hs
      rw [Set.uIcc_of_le hx_pos.le] at hs
      dsimp only
      rw [Real.sq_sqrt hs.1, Polynomial.eval_X]
    have hint_poly : IntervalIntegrable (fun s ↦ Real.log (x - s) * Polynomial.X.eval s)
        MeasureTheory.volume 0 x :=
      intervalIntegrable_log_sub_mul_poly x Polynomial.X
    have hint : IntervalIntegrable (fun s ↦ Real.log (x - s) * Real.sqrt s ^ 2)
        MeasureTheory.volume 0 x :=
      hint_poly.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (MeasureTheory.ae_of_all _ fun s hs ↦
          (heqOn (Set.uIoc_subset_uIcc hs)).symm))
    have hval : ∫ s in (0 : ℝ)..x, Real.log (x - s) * Real.sqrt s ^ 2 =
        (1 / 2 : ℝ) * x ^ 2 * Real.log x - (3 / 4 : ℝ) * x ^ 2 := by
      rw [intervalIntegral.integral_congr heqOn]
      simpa only [Polynomial.eval_X] using integral_log_sub_mul_id hx_pos
    refine ⟨hint, ?_⟩
    rw [hval]
    ring

/-- Exact solution `y(x) = x` to the logarithmic Volterra integral equation
`y(x) = (1 / 4) x² - (1 / 2) x² log x + x + ∫_0^x log(x - s) (x - y(s)) ds` on `[0, X]`. -/
theorem example_4_2_sol {X : ℝ} (hX : 0 ≤ X) :
    IsLogVolterraSol X
      (fun x ↦ (1 / 4 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * x ^ 2 * Real.log x + x)
      (fun x _ z ↦ x - z) id := by
  rw [isLogVolterraSol_iff]
  refine ⟨hX, continuous_id.continuousOn, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have hfun : (fun s : ℝ ↦ Real.log (x - s) * (x - id s)) =
        fun s ↦ Real.log (x - s) * (Polynomial.C x - Polynomial.X).eval s := by
      ext s
      simp
    have hint : IntervalIntegrable (fun s ↦ Real.log (x - s) * (x - id s))
        MeasureTheory.volume 0 x := by
      rw [hfun]
      exact intervalIntegrable_log_sub_mul_poly x (Polynomial.C x - Polynomial.X)
    have hval : ∫ s in (0 : ℝ)..x, Real.log (x - s) * (x - id s) =
        (1 / 2 : ℝ) * x ^ 2 * Real.log x - (1 / 4 : ℝ) * x ^ 2 := by
      rw [hfun, integral_log_sub_mul_poly]
      have harg : (fun t : ℝ ↦ Real.log (1 * t) *
            ((Polynomial.C x - Polynomial.X).comp (Polynomial.C x - Polynomial.X)).eval t) =
          fun t ↦ Real.log (1 * t) * t := by
        ext t
        simp
      rw [harg, integral_log_mul_id hx_pos]
    refine ⟨hint, ?_⟩
    rw [hval]
    dsimp [id]
    ring

/-- Exact solution `y(x) = x` to the linear reformulation
`y(x) = x + (1 / 2) x² log x - (3 / 4) x² + ∫_0^x log(x - s) (-y(s)) ds` on `[0, X]`. -/
theorem example_4_2_linear_sol {X : ℝ} (hX : 0 ≤ X) :
    IsLinearLogVolterraSol X
      (fun x ↦ x + (1 / 2 : ℝ) * x ^ 2 * Real.log x - (3 / 4 : ℝ) * x ^ 2)
      (fun _ _ ↦ -1) id := by
  rw [isLinearLogVolterraSol_iff]
  refine ⟨hX, continuous_id.continuousOn, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have hfun : (fun s : ℝ ↦ Real.log (x - s) * (-1 * id s)) =
        fun s ↦ Real.log (x - s) * (-Polynomial.X).eval s := by
      ext s
      simp
    have hint : IntervalIntegrable (fun s ↦ Real.log (x - s) * (-1 * id s))
        MeasureTheory.volume 0 x := by
      rw [hfun]
      exact intervalIntegrable_log_sub_mul_poly x (-Polynomial.X)
    have hval : ∫ s in (0 : ℝ)..x, Real.log (x - s) * (-1 * id s) =
        -(1 / 2 : ℝ) * x ^ 2 * Real.log x + (3 / 4 : ℝ) * x ^ 2 := by
      have heq : (fun s : ℝ ↦ Real.log (x - s) * (-1 * id s)) =
          fun s ↦ -(Real.log (x - s) * s) := by
        ext s
        simp [id]
      rw [heq, intervalIntegral.integral_neg, integral_log_sub_mul_id hx_pos]
      ring
    refine ⟨hint, ?_⟩
    rw [hval]
    dsimp [id]
    ring

/-- Order-`O(N ^ (-ν))` uniform-mesh convergence and unique solvability of the repaired
product-integration scheme on the linear reformulation of Example 4.2 (`y(x) = x`, `K(x, s) = -1`)
on `[0, X]` (`0 < X`) for any collocation degree `1 ≤ ν` (including `ν = 4` in Table 3). -/
theorem example_4_2_convergence_uniformMesh {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν) :
    let f : ℝ → ℝ := fun x ↦ x + (1 / 2 : ℝ) * x ^ 2 * Real.log x - (3 / 4 : ℝ) * x ^ 2
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ (-1 : ℝ)
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ (N : ℕ) (hN : 1 ≤ N), N₀ ≤ N →
      (∃! u : Fin (uniformMesh hX N hN).N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol (uniformMesh hX N hN) ν f K u ∧
          ∀ i : Fin (uniformMesh hX N hN).N, ∀ j, ν < j → u i j = 0) ∧
      ∀ u : Fin (uniformMesh hX N hN).N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol (uniformMesh hX N hN) ν f K u →
          maxCollocError (uniformMesh hX N hN) ν id u ≤ C * ((N : ℝ) ^ ν)⁻¹ :=
  convergence_uniformMesh hX hν (example_4_2_linear_sol hX.le) contDiffOn_id
    (show ContDiffOn ℝ ν (fun _ : ℝ × ℝ ↦ (-1 : ℝ)) (Set.Icc 0 X ×ˢ Set.Icc 0 X) from
      contDiffOn_const)

/-- Order-`O(N ^ (-ν))` graded-mesh convergence and unique solvability of the repaired
product-integration scheme on the linear reformulation of Example 4.2 (`y(x) = x`, `K(x, s) = -1`)
on `[0, X]` (`0 < X`) for any `1 ≤ ν` and grading exponent `1 ≤ r`. -/
theorem example_4_2_convergence_gradedMesh {X : ℝ} (hX : 0 < X) {ν : ℕ} (hν : 1 ≤ ν)
    {r : ℝ} (hr : 1 ≤ r) :
    let f : ℝ → ℝ := fun x ↦ x + (1 / 2 : ℝ) * x ^ 2 * Real.log x - (3 / 4 : ℝ) * x ^ 2
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ (-1 : ℝ)
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C > 0, ∀ (N : ℕ) (hN : 1 ≤ N), N₀ ≤ N →
      (∃! u : Fin (gradedMesh hX r hr N hN).N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol (gradedMesh hX r hr N hN) ν f K u ∧
          ∀ i : Fin (gradedMesh hX r hr N hN).N, ∀ j, ν < j → u i j = 0) ∧
      ∀ u : Fin (gradedMesh hX r hr N hN).N → ℕ → ℝ,
        IsProductIntLinearChebyshevVIESol (gradedMesh hX r hr N hN) ν f K u →
          maxCollocError (gradedMesh hX r hr N hN) ν id u ≤ C * ((N : ℝ) ^ ν)⁻¹ :=
  convergence_gradedMesh hX hν (example_4_2_linear_sol hX.le) contDiffOn_id
    (show ContDiffOn ℝ ν (fun _ : ℝ × ℝ ↦ (-1 : ℝ)) (Set.Icc 0 X ×ˢ Set.Icc 0 X) from
      contDiffOn_const) hr

end ExactSolutions

/-! ### Section 2: Counterexamples to Section 3 Error Arguments -/

section ErrataCounterexamples

/-- Counterexample showing that `X ≤ Real.exp 1` does not imply `|log(x_{ij} - s)| ≤ 1` or allow
replacing `log(x_{ij} - s) * K(x_{ij}, s) * e₀(s)` by `K * e₀` or `k₀ |e₀|`. -/
theorem errata_log_le_one_not_abs :
    let X : ℝ := Real.exp (-2)
    let P : MeshPartition X := uniformMesh (Real.exp_pos (-2)) 2 (by omega)
    let i₁ : Fin P.N := ⟨1, by simp [P]⟩
    let i₀ : Fin P.N := ⟨0, by simp [P]⟩
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let k₀ : ℝ := 1
    let e₀ : ℝ → ℝ := fun _ ↦ -1
    X ≤ Real.exp 1 ∧
      (∀ x s : ℝ, |K x s| ≤ k₀) ∧
      ∫ s in (P.x i₀.castSucc)..(P.x i₀.succ),
        Real.log (P.collocPoint 1 i₁ 1 - s) * K (P.collocPoint 1 i₁ 1) s * e₀ s >
        P.step i₀ * ∫ v in (0 : ℝ)..1,
          K (P.collocPoint 1 i₁ 1) (P.x i₀.castSucc + v * P.step i₀) *
            e₀ (P.x i₀.castSucc + v * P.step i₀) ∧
      |∫ s in (P.x i₀.castSucc)..(P.x i₀.succ),
        Real.log (P.collocPoint 1 i₁ 1 - s) * K (P.collocPoint 1 i₁ 1) s * e₀ s| >
        k₀ * (P.step i₀ * ∫ v in (0 : ℝ)..1, |e₀ (P.x i₀.castSucc + v * P.step i₀)|) := by
  intro X P i₁ i₀ K k₀ e₀
  have hX_pos : 0 < X := Real.exp_pos (-2)
  have hX_le : X ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
  have hK : ∀ x s : ℝ, |K x s| ≤ k₀ := fun _ _ ↦ by simp [K, k₀]
  have hx0 : P.x i₀.castSucc = 0 := by
    simp [P, i₀]
  have hx1 : P.x i₀.succ = X / 2 := by
    simp [P, i₀]
    ring
  have hstep : P.step i₀ = X / 2 := by
    rw [MeshPartition.step_def, hx1, hx0, sub_zero]
  have hcol : P.collocPoint 1 i₁ 1 = X := by
    rw [MeshPartition.collocPoint_self P le_rfl i₁]
    have hsucc : i₁.succ = Fin.last P.N := Fin.ext (by simp [i₁, P])
    rw [hsucc, P.x_last]
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (X - s) * 1 * (-1)) (Set.Icc 0 (X / 2)) := by
    have hsub : ContinuousOn (fun s : ℝ ↦ X - s) (Set.Icc 0 (X / 2)) :=
      (continuous_const.sub continuous_id).continuousOn
    have hne : ∀ s ∈ Set.Icc (0 : ℝ) (X / 2), X - s ≠ 0 := fun s hs ↦ by linarith [hs.2]
    exact ((hsub.log hne).mul continuousOn_const).mul continuousOn_const
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.log (X - s) * 1 * (-1))
      MeasureTheory.volume 0 (X / 2) :=
    hcont.intervalIntegrable_of_Icc (by positivity)
  have hle_on : ∀ s ∈ Set.Icc (0 : ℝ) (X / 2), (2 : ℝ) ≤ Real.log (X - s) * 1 * (-1) := by
    intro s hs
    have hs_pos : 0 < X - s := by linarith [hs.2]
    have hs_le : X - s ≤ Real.exp (-2) := by linarith [hs.1]
    have hlog : Real.log (X - s) ≤ -2 := by
      calc Real.log (X - s) ≤ Real.log (Real.exp (-2)) := Real.log_le_log hs_pos hs_le
        _ = -2 := Real.log_exp (-2)
    linarith
  have hI_ge : X ≤ ∫ s in (0 : ℝ)..(X / 2), Real.log (X - s) * 1 * (-1) := by
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ X / 2)
      intervalIntegrable_const hint hle_on
    simpa [smul_eq_mul, show (X / 2) * (2 : ℝ) = X by ring] using hmono
  have hlhs_eq :
      ∫ s in (P.x i₀.castSucc)..(P.x i₀.succ),
        Real.log (P.collocPoint 1 i₁ 1 - s) * K (P.collocPoint 1 i₁ 1) s * e₀ s =
      ∫ s in (0 : ℝ)..(X / 2), Real.log (X - s) * 1 * (-1) := by
    rw [hx0, hx1, hcol]
  have hrhs1 : P.step i₀ * ∫ v in (0 : ℝ)..1,
        K (P.collocPoint 1 i₁ 1) (P.x i₀.castSucc + v * P.step i₀) *
          e₀ (P.x i₀.castSucc + v * P.step i₀) = -(X / 2) := by
    rw [hstep]
    simp [K, e₀]
  have hrhs2 : k₀ * (P.step i₀ * ∫ v in (0 : ℝ)..1, |e₀ (P.x i₀.castSucc + v * P.step i₀)|) =
      X / 2 := by
    rw [hstep]
    simp [k₀, e₀]
  refine ⟨hX_le, hK, ?_, ?_⟩
  · rw [hlhs_eq, hrhs1]
    linarith
  · rw [hlhs_eq, hrhs2, abs_of_nonneg (hX_pos.le.trans hI_ge)]
    linarith

/-- Counterexample showing that `|K(x, s)| ≤ 1` on `[0, 1] × [0, 1]` does not imply
`|∫_0^1 log(1 - s) K(1, s) d(s) ds| ≤ |∫_0^1 log(1 - s) d(s) ds|`. -/
theorem errata_rho_drop_kernel :
    let K : ℝ → ℝ → ℝ := fun _ s ↦ 2 * s - 1
    let d : ℝ → ℝ := fun s ↦ 4 * s - 3
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |K x s| ≤ 1) ∧
      ∫ s in (0 : ℝ)..1, Real.log (1 - s) * d s = 0 ∧
      |∫ s in (0 : ℝ)..1, Real.log (1 - s) * (K 1 s * d s)| = 7 / 18 ∧
      |∫ s in (0 : ℝ)..1, Real.log (1 - s) * (K 1 s * d s)| >
        1 * |∫ s in (0 : ℝ)..1, Real.log (1 - s) * d s| := by
  intro K d
  have hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |K x s| ≤ 1 := by
    intro _ _ s hs
    rw [abs_le]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hi0 := intervalIntegrable_log_one_mul_pow 1 0
  have hi1 := intervalIntegrable_log_one_mul_pow 1 1
  have hi2 := intervalIntegrable_log_one_mul_pow 1 2
  have hpow0 : ∫ t in (0 : ℝ)..1, Real.log (1 * t) * t ^ 0 = -1 := by
    rw [integral_log_mul_pow 1 1 zero_lt_one zero_lt_one 0]
    simp
  have hpow1 : ∫ t in (0 : ℝ)..1, Real.log (1 * t) * t ^ 1 = -(1 / 4 : ℝ) := by
    rw [integral_log_mul_pow 1 1 zero_lt_one zero_lt_one 1]
    simp; norm_num
  have hpow2 : ∫ t in (0 : ℝ)..1, Real.log (1 * t) * t ^ 2 = -(1 / 9 : ℝ) := by
    rw [integral_log_mul_pow 1 1 zero_lt_one zero_lt_one 2]
    simp; norm_num
  have hd_eq : ∫ s in (0 : ℝ)..1, Real.log (1 - s) * d s = 0 := by
    have hpoly : (fun s : ℝ ↦ Real.log (1 - s) * d s) =
        fun s ↦ Real.log (1 - s) * ((4 * Polynomial.X - 3 : ℝ[X]).eval s) := by
      ext s
      simp [d]
    rw [hpoly, integral_log_sub_mul_poly]
    have heq : (fun t : ℝ ↦ Real.log (1 * t) *
          (((4 * Polynomial.X - 3 : ℝ[X]).comp (Polynomial.C 1 - Polynomial.X)).eval t)) =
        fun t ↦ Real.log (1 * t) * t ^ 0 - 4 * (Real.log (1 * t) * t ^ 1) := by
      ext t
      simp
      ring
    rw [heq, intervalIntegral.integral_sub hi0 (hi1.const_mul 4),
      intervalIntegral.integral_const_mul, hpow0, hpow1]
    norm_num
  have hKd_eq : |∫ s in (0 : ℝ)..1, Real.log (1 - s) * (K 1 s * d s)| = 7 / 18 := by
    have hpoly : (fun s : ℝ ↦ Real.log (1 - s) * (K 1 s * d s)) =
        fun s ↦ Real.log (1 - s) *
          (((2 * Polynomial.X - 1) * (4 * Polynomial.X - 3) : ℝ[X]).eval s) := by
      ext s
      simp [K, d]
    rw [hpoly, integral_log_sub_mul_poly]
    have heq : (fun t : ℝ ↦ Real.log (1 * t) *
          ((((2 * Polynomial.X - 1) * (4 * Polynomial.X - 3) : ℝ[X]).comp
            (Polynomial.C 1 - Polynomial.X)).eval t)) =
        fun t ↦ (Real.log (1 * t) * t ^ 0 - 6 * (Real.log (1 * t) * t ^ 1)) +
          8 * (Real.log (1 * t) * t ^ 2) := by
      ext t
      simp
      ring
    rw [heq, intervalIntegral.integral_add (hi0.sub (hi1.const_mul 6)) (hi2.const_mul 8),
      intervalIntegral.integral_sub hi0 (hi1.const_mul 6),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hpow0, hpow1, hpow2]
    norm_num
  refine ⟨hK, hd_eq, hKd_eq, ?_⟩
  rw [hd_eq, hKd_eq]
  norm_num

/-- Counterexample showing that the formula for `Ω(n)` without binomial coefficients `C(n, ℓ)`
disagrees with `∫_0^β log(h t) (β - t)^n dt` at `n = 2, h = 1, β = 1`. -/
theorem errata_omega_missing_binom :
    ∫ t in (0 : ℝ)..1, Real.log (1 * t) * (1 - t) ^ 2 = -(11 / 18 : ℝ) ∧
      (1 : ℝ) ^ (2 + 1) * ∑ ℓ ∈ Finset.range (2 + 1),
        ((-1 : ℝ) ^ ℓ / ((ℓ : ℝ) + 1) ^ 2) * (((ℓ : ℝ) + 1) * Real.log (1 * 1) - 1) =
        -(31 / 36 : ℝ) ∧
      -(11 / 18 : ℝ) ≠ -(31 / 36 : ℝ) := by
  have hi0 := intervalIntegrable_log_one_mul_pow 1 0
  have hi1 := intervalIntegrable_log_one_mul_pow 1 1
  have hi2 := intervalIntegrable_log_one_mul_pow 1 2
  have hpow0 : ∫ t in (0 : ℝ)..1, Real.log (1 * t) * t ^ 0 = -1 := by
    rw [integral_log_mul_pow 1 1 zero_lt_one zero_lt_one 0]
    simp
  have hpow1 : ∫ t in (0 : ℝ)..1, Real.log (1 * t) * t ^ 1 = -(1 / 4 : ℝ) := by
    rw [integral_log_mul_pow 1 1 zero_lt_one zero_lt_one 1]
    simp; norm_num
  have hpow2 : ∫ t in (0 : ℝ)..1, Real.log (1 * t) * t ^ 2 = -(1 / 9 : ℝ) := by
    rw [integral_log_mul_pow 1 1 zero_lt_one zero_lt_one 2]
    simp; norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · have heq : (fun t : ℝ ↦ Real.log (1 * t) * (1 - t) ^ 2) =
        fun t ↦ (Real.log (1 * t) * t ^ 0 - 2 * (Real.log (1 * t) * t ^ 1)) +
          Real.log (1 * t) * t ^ 2 := by
      ext t
      ring
    rw [heq, intervalIntegral.integral_add (hi0.sub (hi1.const_mul 2)) hi2,
      intervalIntegral.integral_sub hi0 (hi1.const_mul 2),
      intervalIntegral.integral_const_mul, hpow0, hpow1, hpow2]
    norm_num
  · norm_num [Finset.sum_range_succ]

private lemma bWeight_one_one : bWeight 1 1 = 0 := by
  have hsum := sum_bWeight_one_ne_one.1
  rw [Finset.sum_range_succ, Finset.sum_range_one, bWeight_zero, zero_add] at hsum
  exact hsum

private lemma cMatrixEntry_one_one {h : ℝ} (hh : 0 < h) : cMatrixEntry 1 h 1 1 = -1 := by
  rw [cMatrixEntry_def]
  simp only [Nat.cast_one, Finset.sum_range_succ]
  rw [chebLobattoEta_self le_rfl, chebLobattoNode_self le_rfl,
    Polynomial.Chebyshev.V_eval_one, Polynomial.Chebyshev.V_eval_one]
  have hm0 := logChebMoment_zero hh (by norm_num : (-1 : ℝ) < 1)
  have hm1 := logChebMoment_one hh (by norm_num : (-1 : ℝ) < 1)
  dsimp only at hm0 hm1
  rw [hm0, hm1]
  norm_num
  ring

private lemma cMatrixEntry_two_two_one {h : ℝ} (hh : 0 < h) :
    cMatrixEntry 2 h 2 1 = (5 / 6 : ℝ) * Real.log h - 11 / 18 := by
  rw [cMatrixEntry_def]
  have heta1 : chebLobattoEta 2 1 = 0 := by
    rw [chebLobattoEta_def]
    norm_num
  have hnode1 : chebLobattoNode 2 1 = 0 := by
    rw [chebLobattoNode_eq_neg_eta, heta1, neg_zero]
  simp only [Finset.sum_range_succ]
  rw [chebLobattoEta_self (by omega : 1 ≤ 2), heta1, hnode1]
  have hm0 := logChebMoment_zero hh (by norm_num : (-1 : ℝ) < 1)
  have hm1 := logChebMoment_one hh (by norm_num : (-1 : ℝ) < 1)
  have hm2 := logChebMoment_two hh (by norm_num : (-1 : ℝ) < 1)
  dsimp only at hm0 hm1 hm2
  rw [hm0, hm1, hm2]
  simp only [Polynomial.Chebyshev.V_zero, Polynomial.Chebyshev.V_one, Polynomial.Chebyshev.V_two,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_pow]
  norm_num
  ring

private lemma cMatrixEntry_two_two_two {h : ℝ} (hh : 0 < h) :
    cMatrixEntry 2 h 2 2 = (1 / 6 : ℝ) * Real.log h - 7 / 18 := by
  rw [cMatrixEntry_def]
  simp only [Finset.sum_range_succ]
  rw [chebLobattoEta_self (by omega : 1 ≤ 2), chebLobattoNode_self (by omega : 1 ≤ 2),
    Polynomial.Chebyshev.V_eval_one, Polynomial.Chebyshev.V_eval_one,
    Polynomial.Chebyshev.V_eval_one]
  have hm0 := logChebMoment_zero hh (by norm_num : (-1 : ℝ) < 1)
  have hm1 := logChebMoment_one hh (by norm_num : (-1 : ℝ) < 1)
  have hm2 := logChebMoment_two hh (by norm_num : (-1 : ℝ) < 1)
  dsimp only at hm0 hm1 hm2
  rw [hm0, hm1, hm2]
  norm_num
  ring

/-- Counterexample showing that at `ν = 1`, the local quadrature residual using `cMatrixEntry`
grows as `h |log h|` rather than `O(h)`. -/
theorem errata_lemma3_3_uncorrected_c_nu1 (P_const : ℝ) :
    ∃ h : ℝ, ∃ hh : 0 < h, h < 1 ∧
      let P := uniformMesh hh 1 le_rfl
      let y : ℝ → ℝ := fun _ ↦ 1
      let f : ℝ → ℝ := fun _ ↦ 1
      let K : ℝ → ℝ → ℝ := fun _ _ ↦ 0
      let u : Fin P.N → ℕ → ℝ := fun _ _ ↦ 1
      IsLinearLogVolterraSol h f K y ∧
        IsDiscreteLinearChebyshevVIESol P 1 f K u ∧
        |(∫ s in (0 : ℝ)..h, Real.log (h - s) * y s) -
          h * ∑ k ∈ Finset.range 2, cMatrixEntry 1 h 1 k * u ⟨0, P.one_le_N⟩ k| >
          P_const * h ^ 1 := by
  let h : ℝ := Real.exp (-(max P_const 0 + 1))
  have hh : 0 < h := Real.exp_pos _
  have hh1 : h < 1 := Real.exp_lt_one_iff.mpr (by linarith [le_max_right P_const 0])
  refine ⟨h, hh, hh1, ?_⟩
  intro P y f K u
  have hPN : P.N = 1 := uniformMesh_N hh 1 le_rfl
  have hsol : IsLinearLogVolterraSol h f K y :=
    isLinearLogVolterraSol_zero_kernel hh.le continuousOn_const
  have hdisc : IsDiscreteLinearChebyshevVIESol P 1 f K u := by
    rw [isDiscreteLinearChebyshevVIESol_iff]
    refine ⟨rfl, fun i hi ↦ ?_, fun i j _ _ ↦ ?_⟩
    · have hiN : (i : ℕ) < P.N := i.isLt
      omega
    · simp [f, K, u]
  have hint_eq : ∫ s in (0 : ℝ)..h, Real.log (h - s) * y s = h * (Real.log h - 1) := by
    have hpoly : (fun s : ℝ ↦ Real.log (h - s) * y s) =
        fun s ↦ Real.log (h - s) * (1 : ℝ[X]).eval s := by
      ext s
      simp [y]
    rw [hpoly, integral_log_sub_mul_poly]
    have hpow0 := integral_log_mul_pow 1 h zero_lt_one hh 0
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul, pow_one] at hpow0
    simpa [Polynomial.C_1] using hpow0
  have hsum_eq : ∑ k ∈ Finset.range 2, cMatrixEntry 1 h 1 k * u ⟨0, P.one_le_N⟩ k = -1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, cMatrixEntry_zero_col,
      cMatrixEntry_one_one hh]
    simp [u]
  have hlog : Real.log h = -(max P_const 0 + 1) := Real.log_exp _
  have hdiff : |(∫ s in (0 : ℝ)..h, Real.log (h - s) * y s) -
        h * ∑ k ∈ Finset.range 2, cMatrixEntry 1 h 1 k * u ⟨0, P.one_le_N⟩ k| =
      (max P_const 0 + 1) * h := by
    rw [hint_eq, hsum_eq, show h * (Real.log h - 1) - h * (-1) = h * Real.log h by ring,
      hlog, abs_mul, abs_of_pos hh, abs_neg, abs_of_nonneg (by linarith [le_max_right P_const 0])]
    ring
  refine ⟨hsol, hdisc, ?_⟩
  rw [hdiff, pow_one]
  nlinarith [le_max_left P_const 0]

/-- Counterexample showing that at `ν = 2`, the local quadrature residual using `cMatrixEntry`
grows as `h² |log h|` rather than `O(h²)`. -/
theorem errata_lemma3_3_uncorrected_c_nu2 (P_const : ℝ) :
    ∃ h : ℝ, ∃ hh : 0 < h, h < 1 ∧
      let P := uniformMesh hh 1 le_rfl
      let y : ℝ → ℝ := id
      let f : ℝ → ℝ := id
      let K : ℝ → ℝ → ℝ := fun _ _ ↦ 0
      let u : Fin P.N → ℕ → ℝ := fun _ k ↦ chebLobattoBeta 2 k * h
      IsLinearLogVolterraSol h f K y ∧
        IsDiscreteLinearChebyshevVIESol P 2 f K u ∧
        |(∫ s in (0 : ℝ)..h, Real.log (h - s) * y s) -
          h * ∑ k ∈ Finset.range 3, cMatrixEntry 2 h 2 k * u ⟨0, P.one_le_N⟩ k| >
          P_const * h ^ 2 := by
  let h : ℝ := Real.exp (-(12 * max P_const 0 + 2))
  have hh : 0 < h := Real.exp_pos _
  have hh1 : h < 1 := Real.exp_lt_one_iff.mpr (by linarith [le_max_right P_const 0])
  refine ⟨h, hh, hh1, ?_⟩
  intro P y f K u
  have hPN : P.N = 1 := uniformMesh_N hh 1 le_rfl
  have hsol : IsLinearLogVolterraSol h f K y :=
    isLinearLogVolterraSol_zero_kernel hh.le continuous_id.continuousOn
  have hdisc : IsDiscreteLinearChebyshevVIESol P 2 f K u := by
    rw [isDiscreteLinearChebyshevVIESol_iff]
    refine ⟨by simp [f, u], fun i hi ↦ ?_, fun i j _ _ ↦ ?_⟩
    · have hiN : (i : ℕ) < P.N := i.isLt
      omega
    · have hi0 : i = ⟨0, P.one_le_N⟩ := Fin.ext (by have hiN := i.isLt; omega)
      subst hi0
      have hcol : P.collocPoint 2 ⟨0, P.one_le_N⟩ j = chebLobattoBeta 2 j * h := by
        have h0 : (⟨0, P.one_le_N⟩ : Fin P.N).castSucc = 0 := by ext; rfl
        have h1 : (⟨0, P.one_le_N⟩ : Fin P.N).succ = Fin.last P.N := by
          ext; simp [hPN]
        rw [MeshPartition.collocPoint_def, MeshPartition.step_def, h0, h1,
          P.x_zero, P.x_last, sub_zero, zero_add]
      simp [f, K, u, hcol]
  have hint_eq : ∫ s in (0 : ℝ)..h, Real.log (h - s) * y s =
      (1 / 2 : ℝ) * h ^ 2 * Real.log h - (3 / 4 : ℝ) * h ^ 2 :=
    integral_log_sub_mul_id hh
  have hβ1 : chebLobattoBeta 2 1 = 1 / 2 := by
    rw [chebLobattoBeta_def]
    norm_num
  have hsum_eq : ∑ k ∈ Finset.range 3, cMatrixEntry 2 h 2 k * u ⟨0, P.one_le_N⟩ k =
      ((7 / 12 : ℝ) * Real.log h - 25 / 36) * h := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      cMatrixEntry_zero_col, cMatrixEntry_two_two_one hh, cMatrixEntry_two_two_two hh]
    dsimp only [u]
    rw [hβ1, chebLobattoBeta_self (by omega : 1 ≤ 2)]
    ring
  have hlog : Real.log h = -(12 * max P_const 0 + 2) := Real.log_exp _
  have hpos_fac : 0 ≤ max P_const 0 + 1 / 9 := by linarith [le_max_right P_const 0]
  have hdiff : |(∫ s in (0 : ℝ)..h, Real.log (h - s) * y s) -
        h * ∑ k ∈ Finset.range 3, cMatrixEntry 2 h 2 k * u ⟨0, P.one_le_N⟩ k| =
      (max P_const 0 + 1 / 9) * h ^ 2 := by
    rw [hint_eq, hsum_eq]
    have halg : (1 / 2 : ℝ) * h ^ 2 * Real.log h - (3 / 4 : ℝ) * h ^ 2 -
          h * (((7 / 12 : ℝ) * Real.log h - 25 / 36) * h) =
        (-(1 / 12 : ℝ) * Real.log h - 1 / 18) * h ^ 2 := by ring
    rw [halg, hlog, show -(1 / 12 : ℝ) * -(12 * max P_const 0 + 2) - 1 / 18 =
        max P_const 0 + 1 / 9 by ring, abs_mul, abs_of_nonneg hpos_fac,
      abs_of_nonneg (sq_nonneg h)]
  refine ⟨hsol, hdisc, ?_⟩
  rw [hdiff]
  nlinarith [sq_pos_of_pos hh, le_max_left P_const 0]

/-- Counterexample showing that `hMax ≤ (N : ℝ)⁻¹` fails on `[0, 2]` for every `N ≥ 1`. -/
theorem errata_h_le_inv_N (N : ℕ) (hN : 1 ≤ N) :
    (uniformMesh (by norm_num : (0 : ℝ) < 2) N hN).hMax > (N : ℝ)⁻¹ := by
  rw [uniformMesh_hMax]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  rw [div_eq_mul_inv]
  linarith

/-- Failure of order-`O(N⁻¹)` convergence at `ν = 1` for the uncorrected discrete scheme
`IsDiscreteLinearChebyshevVIESol` on the linear reformulation of the identity-solution example
(`b_{1,0} = b_{1,1} = 0` and `c_{1,0} = 0, c_{1,1} = -1`). -/
theorem errata_theorem3_1_uncorrected_scheme (N : ℕ) (hN : 8 ≤ N)
    (u : Fin (uniformMesh zero_lt_one N (by omega)).N → ℕ → ℝ)
    (hu : IsDiscreteLinearChebyshevVIESol (uniformMesh zero_lt_one N (by omega)) 1
      (fun x ↦ x + (1 / 2 : ℝ) * x ^ 2 * Real.log x - (3 / 4 : ℝ) * x ^ 2)
      (fun _ _ ↦ (-1 : ℝ)) u) :
    (5 / 7 : ℝ) ≤ |id ((uniformMesh zero_lt_one N (by omega)).collocPoint 1
      ⟨N - 1, by simp; omega⟩ 1) - u ⟨N - 1, by simp; omega⟩ 1| := by
  let P : MeshPartition 1 := uniformMesh zero_lt_one N (by omega)
  let f : ℝ → ℝ := fun x ↦ x + (1 / 2 : ℝ) * x ^ 2 * Real.log x - (3 / 4 : ℝ) * x ^ 2
  let i : Fin P.N := ⟨N - 1, by simp [P]; omega⟩
  have hP_N : P.N = N := uniformMesh_N zero_lt_one N (by omega)
  have hcol : P.collocPoint 1 i 1 = 1 := by
    rw [MeshPartition.collocPoint_self P le_rfl i]
    have hsucc : i.succ = Fin.last P.N := Fin.ext (by simp [i, hP_N]; omega)
    rw [hsucc, P.x_last]
  have hstep : P.step i = 1 / (N : ℝ) := uniformMesh_step zero_lt_one N (by omega) i
  have heq_raw := (isDiscreteLinearChebyshevVIESol_iff P 1 f (fun _ _ ↦ (-1 : ℝ)) u).mp hu
  have heq := heq_raw.2.2 i 1 le_rfl le_rfl
  have hhist : ∑ l : Fin P.N, (if (l : ℕ) < (i : ℕ) then
      P.step l * ∑ m ∈ Finset.range (1 + 1),
        bWeight 1 m * Real.log (P.collocPoint 1 i 1 - P.collocPoint 1 l m) *
          ((-1 : ℝ) * u l m)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    split_ifs
    · rw [Finset.sum_range_succ, Finset.sum_range_one, bWeight_zero, bWeight_one_one]
      ring
    · rfl
  have hloc : ∑ m ∈ Finset.range (1 + 1),
      cMatrixEntry 1 (P.step i) 1 m * ((-1 : ℝ) * u i m) = u i 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, cMatrixEntry_zero_col,
      cMatrixEntry_one_one (P.step_pos i)]
    ring
  have hf1 : f 1 = 1 / 4 := by
    dsimp only [f]
    norm_num
  rw [hhist, hloc, hcol, hf1, hstep] at heq
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmul : ((N : ℝ) - 1) * (4 * u i 1) = (N : ℝ) := by
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have h1 : (N : ℝ) * u i 1 = (N : ℝ) / 4 + u i 1 := by
      calc (N : ℝ) * u i 1 = (N : ℝ) * ((1 / 4 + 0) + 1 / (N : ℝ) * u i 1) := by rw [← heq]
        _ = (N : ℝ) / 4 + u i 1 := by field_simp [hN_ne]; ring
    linarith
  have hle_two_sevenths : u i 1 ≤ 2 / 7 := by
    have hN_sub_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hbound : ((N : ℝ) - 1) * (4 * u i 1) ≤ ((N : ℝ) - 1) * (8 / 7 : ℝ) := by
      rw [hmul]
      linarith
    have h4 : 4 * u i 1 ≤ 8 / 7 := le_of_mul_le_mul_left hbound hN_sub_pos
    linarith
  have htarget : |id ((uniformMesh zero_lt_one N (by omega)).collocPoint 1
      ⟨N - 1, by simp; omega⟩ 1) - u ⟨N - 1, by simp; omega⟩ 1| = |1 - u i 1| := by
    have hcol' : P.collocPoint 1 i 1 = 1 := hcol
    simpa [P, i, id_eq] using congrArg abs (congrArg (fun z ↦ z - u i 1) hcol')
  rw [htarget]
  exact (by linarith : (5 / 7 : ℝ) ≤ 1 - u i 1).trans (le_abs_self _)

end ErrataCounterexamples

end Papers.arxiv_2307_09419
