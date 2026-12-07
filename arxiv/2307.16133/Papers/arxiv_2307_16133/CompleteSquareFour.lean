module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16133.CompleteSquareGraphs

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deterministic Spatial Search on `K_2 □ Q_2` and `K_4 □ Q_2`

Provides direct deterministic `O(1)`-query spatial search schedules on the two small even
complete-square graphs:

* `K_2 □ Q_2` (`completeSquareGraph_two_search`, `p = 7`): 2-step `1/√2` preparation plus
  `long_one_step_inv_sqrt_two` at `t = π / 12`.
* `K_4 □ Q_2` (`completeSquareGraph_four_search`): 5-step preparation into `span{e₀, e₁, e₃}` via
  two 1D intermediate-value solves, followed by `lemma1_dual_of_bounded_away_from_inv_sqrt_two`
  (`δ = 1/20`) at `t = π / 2`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum SimpleGraph

namespace Papers.arxiv_2307_16133

section SmallEvenCompleteSquare

/-- Decidable adjacency instance for `completeSquareGraph n`. -/
local instance instDecidableRelCompleteSquareGraphFour (n : ℕ) :
    DecidableRel (completeSquareGraph n).Adj := fun p q ↦ by
  simp only [completeSquareGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
  infer_instance

/-- Extract `‖v‖ = 1` from `⟪v, v⟫_ℂ = 1`. -/
theorem norm_eq_one_of_inner_self {V : Type*} [Fintype V]
    {v : EuclideanSpace ℂ V} (hv : ⟪v, v⟫_ℂ = 1) : ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K] at hv
    change (‖v‖ : ℂ) ^ 2 = (1 : ℂ) at hv
    rw [← Complex.ofReal_pow] at hv
    exact_mod_cast hv
  nlinarith only [hsq, norm_nonneg v]

private lemma continuous_one_sub_exp_neg_I :
    Continuous (fun θ : ℝ ↦ 1 - Complex.exp (-Complex.I * (θ : ℂ))) := by
  continuity

private lemma normSq_ofReal_add_I (x y : ℝ) :
    Complex.normSq ((x : ℂ) + Complex.I * (y : ℂ)) = x ^ 2 + y ^ 2 := by
  rw [Complex.normSq_apply]
  simp [pow_two]

/-- Given `‖dot‖² = ‖dot - u‖²`, find `θ : ℝ` satisfying `(1 - e^{-i θ}) * dot = u`. -/
theorem exists_phase_kill_coord {dot u : ℂ} (hnorm : ‖dot‖ ^ 2 = ‖dot - u‖ ^ 2) :
    ∃ θ : ℝ, (1 - Complex.exp (-Complex.I * (θ : ℂ))) * dot = u := by
  by_cases hu : u = 0
  · refine ⟨0, ?_⟩; simp [hu]
  · have hdot_ne : dot ≠ 0 := by
      intro hd
      rw [hd, norm_zero, zero_pow (by norm_num), zero_sub, norm_neg, eq_comm,
        sq_eq_zero_iff] at hnorm
      exact hu (norm_eq_zero.mp hnorm)
    have hneq : ‖dot‖ = ‖dot - u‖ := by nlinarith [norm_nonneg dot, norm_nonneg (dot - u)]
    obtain ⟨φ, hφ⟩ := exists_phase_between_of_norm_eq hdot_ne hneq
    refine ⟨-φ, ?_⟩
    rw [show -Complex.I * ((-φ : ℝ) : ℂ) = Complex.I * (φ : ℂ) by push_cast; ring,
      sub_mul, one_mul, ← hφ]
    ring

/-- Unit norm of `altWalkProd H m θ t (ket m)` for Hermitian `H`. -/
theorem norm_altWalkProd_ket {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (m : V) {p : ℕ} (θ t : Fin p → ℝ) :
    ‖Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m)‖ = 1 := by
  rw [norm_toEuclideanLin_of_unitary (altWalkProd_unitary hH m θ t).2, norm_ket]

/-- `lapMatrix ℂ` of `completeSquareGraph n` is Hermitian. -/
theorem completeSquareGraph_lapMatrix_herm (n : ℕ) [DecidableRel (completeSquareGraph n).Adj] :
    ((completeSquareGraph n).lapMatrix ℂ).IsHermitian := by
  rw [← lapMatrix_real_map_ofReal (completeSquareGraph n)]
  ext a b
  simp [Matrix.conjTranspose_apply, ((completeSquareGraph n).isSymm_lapMatrix ℝ).apply a b]

private lemma cs2_frame_step {w : Fin 4 → ℝ}
    (hw_sq : (w 0 : ℂ) ^ 2 = 1 / 8 ∧ (w 1 : ℂ) ^ 2 = 3 / 8 ∧
      (w 2 : ℂ) ^ 2 = 3 / 8 ∧ (w 3 : ℂ) ^ 2 = 1 / 8) :
    evalFrameProd ![0, 2, 4, 6] w ![Real.pi, Real.pi] ![Real.pi / 2, Real.pi / 4]
        (fun j ↦ (w j : ℂ)) =
      fun j ↦ (w j : ℂ) * ![2, 0, 0, -2 * Complex.I] j := by
  let vals : Fin 4 → ℤ := ![0, 2, 4, 6]
  have hval : (vals 0 : ℂ) = 0 ∧ (vals 1 : ℂ) = 2 ∧ (vals 2 : ℂ) = 4 ∧ (vals 3 : ℂ) = 6 := by
    simp [vals]
  have he1_1 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 1 : ℂ)) = -Complex.I := by
    rw [hval.2.1, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 2 =
      -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have he1_2 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 2 : ℂ)) = -1 := by
    rw [hval.2.2.1, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 4 =
      -Complex.I * (Real.pi : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have he1_3 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 3 : ℂ)) = Complex.I := by
    rw [hval.2.2.2, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 6 =
      -Complex.I * ((Real.pi + Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
      Real.cos_add, Real.sin_add]; simp
  have he2_1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 1 : ℂ)) = -1 := by
    rw [hval.2.1, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 2 =
      -Complex.I * (Real.pi : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have he2_2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 2 : ℂ)) = 1 := by
    rw [hval.2.2.1, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 4 =
      -Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have he2_3 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 3 : ℂ)) = -1 := by
    rw [hval.2.2.2, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 6 =
      -Complex.I * ((3 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
      show 3 * Real.pi = 2 * Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add]; simp
  have hcpi : 1 - Complex.exp (-Complex.I * (Real.pi : ℂ)) = 2 := by
    rw [exp_neg_I_real, Real.cos_pi, Real.sin_pi]; push_cast; norm_num
  let u₁ : Fin 4 → ℂ :=
    ![3 / 2 + Complex.I / 2, 1 / 2 - Complex.I / 2,
      -1 / 2 + Complex.I / 2, 1 / 2 + 3 * Complex.I / 2]
  have hstep1 : evalFrameStep vals w Real.pi (Real.pi / 4) (fun j ↦ (w j : ℂ)) =
      fun j ↦ (w j : ℂ) * u₁ j := by
    have hdot0 : (∑ l : Fin 4, (w l : ℂ) * ((w l : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals l : ℂ)))) =
        -1 / 4 - Complex.I / 4 := by
      rw [Fin.sum_univ_four]
      simp_rw [show ∀ l : Fin 4, (w l : ℂ) * ((w l : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals l : ℂ))) =
          (w l : ℂ) ^ 2 * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
            (vals l : ℂ)) by intro l; ring]
      rw [hw_sq.1, hw_sq.2.1, hw_sq.2.2.1, hw_sq.2.2.2, hval.1, mul_zero, Complex.exp_zero,
        he1_1, he1_2, he1_3]
      ring
    ext j; rw [evalFrameStep_apply, hdot0, hcpi]
    match j with
    | 0 => rw [hval.1, mul_zero, Complex.exp_zero, show u₁ 0 = 3 / 2 + Complex.I / 2 from rfl]
           ring
    | 1 => rw [he1_1, show u₁ 1 = 1 / 2 - Complex.I / 2 from rfl]; ring
    | 2 => rw [he1_2, show u₁ 2 = -1 / 2 + Complex.I / 2 from rfl]; ring
    | 3 => rw [he1_3, show u₁ 3 = 1 / 2 + 3 * Complex.I / 2 from rfl]; ring
  rw [evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_zero]
  change evalFrameStep vals w Real.pi (Real.pi / 2)
    (evalFrameStep vals w Real.pi (Real.pi / 4) (fun j ↦ (w j : ℂ))) = _
  rw [hstep1]
  have hdot1 : (∑ l : Fin 4, (w l : ℂ) * ((w l : ℂ) * u₁ l *
      Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals l : ℂ)))) =
      -1 / 4 + Complex.I / 4 := by
    rw [Fin.sum_univ_four]
    have hterm : ∀ l : Fin 4, (w l : ℂ) * ((w l : ℂ) * u₁ l *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals l : ℂ))) =
        (w l : ℂ) ^ 2 * (u₁ l * Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          (vals l : ℂ))) := fun l ↦ by ring
    rw [hterm 0, hterm 1, hterm 2, hterm 3, hw_sq.1, hw_sq.2.1, hw_sq.2.2.1, hw_sq.2.2.2,
      hval.1, mul_zero, Complex.exp_zero, he2_1, he2_2, he2_3,
      show u₁ 0 = 3 / 2 + Complex.I / 2 from rfl, show u₁ 1 = 1 / 2 - Complex.I / 2 from rfl,
      show u₁ 2 = -1 / 2 + Complex.I / 2 from rfl, show u₁ 3 = 1 / 2 + 3 * Complex.I / 2 from rfl]
    ring
  ext j; rw [evalFrameStep_apply, hdot1, hcpi]
  match j with
  | 0 => rw [hval.1, mul_zero, Complex.exp_zero, show u₁ 0 = 3 / 2 + Complex.I / 2 from rfl]
         change _ = (w 0 : ℂ) * 2; ring
  | 1 => rw [he2_1, show u₁ 1 = 1 / 2 - Complex.I / 2 from rfl]
         change _ = (w 1 : ℂ) * 0; ring
  | 2 => rw [he2_2, show u₁ 2 = -1 / 2 + Complex.I / 2 from rfl]
         change _ = (w 2 : ℂ) * 0; ring
  | 3 => rw [he2_3, show u₁ 3 = 1 / 2 + 3 * Complex.I / 2 from rfl]
         change _ = (w 3 : ℂ) * (-2 * Complex.I); ring

/-- **Deterministic `p = 7` spatial search on `K_2 □ Q_2`**: prepares `(e₀ - i e₃) / √2` in 2 steps
and resolves the `1 / √2` overlap in 1 step via `long_one_step_inv_sqrt_two` at `t = π / 12`. -/
theorem completeSquareGraph_two_search :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 10 * Real.sqrt ((4 * 2 : ℕ) : ℝ) ∧
      ∀ m : Fin 2 × (Fin 2 × Fin 2),
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((completeSquareGraph 2).lapMatrix ℂ) m θ t)
          (uniformState (Fin 2 × (Fin 2 × Fin 2)))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨lam, hlam, hmem, -, hP⟩ := lapMatrix_completeSquareGraph_eigenvalues (n := 2) (by omega)
  simp only [Nat.cast_ofNat] at hmem hP
  let vals : Fin 4 → ℤ := ![0, 2, 4, 6]
  have hinj : Function.Injective vals := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [vals] at hab <;> rfl
  have hcov : ∀ i : Fin 2 × (Fin 2 × Fin 2), ∃ j : Fin 4, lam i = vals j := fun i ↦ by
    rcases hmem i with h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  have hc0 : (Finset.univ.filter fun i : Fin 2 × (Fin 2 × Fin 2) ↦ lam i = vals 0).card = 1 := by
    rw [hP (· = vals 0)]; simp [vals]
  have hc1 : (Finset.univ.filter fun i : Fin 2 × (Fin 2 × Fin 2) ↦ lam i = vals 1).card = 3 := by
    rw [hP (· = vals 1)]; simp [vals]
  have hc2 : (Finset.univ.filter fun i : Fin 2 × (Fin 2 × Fin 2) ↦ lam i = vals 2).card = 3 := by
    rw [hP (· = vals 2)]; simp [vals]
  have hc3 : (Finset.univ.filter fun i : Fin 2 × (Fin 2 × Fin 2) ↦ lam i = vals 3).card = 1 := by
    rw [hP (· = vals 3)]; simp [vals]
  have hpos : ∀ j : Fin 4,
      0 < (Finset.univ.filter fun i : Fin 2 × (Fin 2 × Fin 2) ↦ lam i = vals j).card :=
    fun j ↦ by fin_cases j <;> simp [hc0, hc1, hc2, hc3]
  let m₀ : Fin 2 × (Fin 2 × Fin 2) := (0, (0, 0))
  obtain ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩ := vt_eigenbasis_frame
    (connected_completeSquareGraph (n := 2) (by omega))
    (isVertexTransitive_completeSquareGraph 2) hlam vals hinj rfl hcov hpos m₀
  let w : Fin 4 → ℝ := fun j ↦ Real.sqrt
    (((Finset.univ.filter fun i : Fin 2 × (Fin 2 × Fin 2) ↦ lam i = vals j).card : ℝ) /
      (Fintype.card (Fin 2 × (Fin 2 × Fin 2)) : ℝ))
  have hw_sq : (w 0 : ℂ) ^ 2 = 1 / 8 ∧ (w 1 : ℂ) ^ 2 = 3 / 8 ∧
      (w 2 : ℂ) ^ 2 = 3 / 8 ∧ (w 3 : ℂ) ^ 2 = 1 / 8 := by
    have hs : ∀ a : ℕ, (Real.sqrt ((a : ℝ) / 8) : ℂ) ^ 2 = (a : ℂ) / 8 := fun a ↦ by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    simp only [w, hc0, hc1, hc2, hc3, Fintype.card_prod, Fintype.card_fin]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [simpa using hs 1; simpa using hs 3;
      simpa using hs 3; simpa using hs 1]
  have hw03 : (w 0 : ℂ) * 2 = ((Real.sqrt 2)⁻¹ : ℂ) ∧
      (w 3 : ℂ) * (-2 * Complex.I) = (-Complex.I) * ((Real.sqrt 2)⁻¹ : ℂ) := by
    have h8 : Real.sqrt (1 / 8 : ℝ) = (Real.sqrt 2)⁻¹ / 2 := by
      have hp : (1 / 8 : ℝ) = ((Real.sqrt 2)⁻¹ / 2) ^ 2 := by
        rw [div_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hp, Real.sqrt_sq (by positivity)]
    have hw0_eq : w 0 = (Real.sqrt 2)⁻¹ / 2 := by
      simp only [w, hc0, Fintype.card_prod, Fintype.card_fin]; norm_num [h8]
    have hw3_eq : w 3 = (Real.sqrt 2)⁻¹ / 2 := by
      simp only [w, hc3, Fintype.card_prod, Fintype.card_fin]; norm_num [h8]
    rw [hw0_eq, hw3_eq]; constructor <;> [push_cast; push_cast] <;> ring
  change ket m₀ = ∑ j : Fin 4, (w j : ℂ) • e j at hket
  let θ₂ : Fin 2 → ℝ := ![Real.pi, Real.pi]
  let t₂ : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 4]
  have heval := vt_altWalkProd_frame horth hwalk hket θ₂ t₂ (fun j ↦ (w j : ℂ))
  have hres := cs2_frame_step hw_sq
  rw [← hket, hres] at heval
  let e₁ := e 0
  let e₂ := (-Complex.I) • e 3
  let w₀ := ((Real.sqrt 2)⁻¹ : ℂ) • e₁ + ((Real.sqrt 2)⁻¹ : ℂ) • e₂
  have he₁_norm : ‖e₁‖ = 1 := by
    refine norm_eq_one_of_inner_self ?_
    simpa [e₁] using horth 0 0
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine norm_eq_one_of_inner_self ?_
    simpa using horth 3 3
  have horth_12 : ⟪e₁, e₂⟫_ℂ = 0 := by
    dsimp [e₁, e₂]; rw [inner_smul_right, horth 0 3]; simp
  have hw₀_eq : w₀ = Matrix.toEuclideanLin
      (altWalkProd ((completeSquareGraph 2).lapMatrix ℂ) m₀ θ₂ t₂) (ket m₀) := by
    rw [heval, Fin.sum_univ_four]
    dsimp only
    have hm0 : (![2, 0, 0, -2 * Complex.I] : Fin 4 → ℂ) 0 = 2 := rfl
    have hm1 : (![2, 0, 0, -2 * Complex.I] : Fin 4 → ℂ) 1 = 0 := rfl
    have hm2 : (![2, 0, 0, -2 * Complex.I] : Fin 4 → ℂ) 2 = 0 := rfl
    have hm3 : (![2, 0, 0, -2 * Complex.I] : Fin 4 → ℂ) 3 = -2 * Complex.I := rfl
    rw [hm0, hm1, hm2, hm3]
    simp only [mul_zero, zero_smul, add_zero, hw03.1, hw03.2]
    simp only [w₀, e₁, e₂, smul_smul]; ring_nf
  have hw₀_alt : w₀ = Complex.exp (-Complex.I * (0 : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd ((completeSquareGraph 2).lapMatrix ℂ) m₀ θ₂ t₂)
        (ket m₀) := by
    simpa [Complex.exp_zero] using hw₀_eq
  let W := walkOp ((completeSquareGraph 2).lapMatrix ℂ) (Real.pi / 12)
  have hWe₁ : Matrix.toEuclideanLin W e₁ = e₁ := by
    dsimp [W, e₁]; rw [hwalk 0 (Real.pi / 12)]; simp [vals]
  have hWe₂ : Matrix.toEuclideanLin W e₂ = (-Complex.I) • e₂ := by
    dsimp [W, e₂]
    rw [map_smul, hwalk 3 (Real.pi / 12)]
    have hexp : Complex.exp (-Complex.I * ((Real.pi / 12 : ℝ) : ℂ) * (vals 3 : ℂ)) =
        -Complex.I := by
      rw [show (vals 3 : ℂ) = 6 by simp [vals],
        show -Complex.I * ((Real.pi / 12 : ℝ) : ℂ) * 6 =
          -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]
      simp
    rw [hexp]
  have hlong := long_one_step_inv_sqrt_two he₁_norm he₂_norm horth_12 rfl hWe₁ hWe₂
  have hlong' : e 0 = Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
      Matrix.toEuclideanLin
        (finProd fun _ : Fin 1 ↦ phaseOp w₀ (-(Real.pi / 2)) *
          walkOp ((completeSquareGraph 2).lapMatrix ℂ) (Real.pi / 12)) w₀ := by
    simpa [finProd_one, W, e₁, e₂, w₀] using hlong
  obtain ⟨θ', t', he0_flat⟩ :=
    flatten_step_var (completeSquareGraph_lapMatrix_herm 2) hw₀_alt hlong'
  have he0_flat' : e 0 = Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd ((completeSquareGraph 2).lapMatrix ℂ) m₀ θ' t')
        (ket m₀) := by
    simpa [add_zero] using he0_flat
  obtain ⟨γ, θ_f, t_f, hsearch⟩ :=
    vt_search_of_e0_prep (isVertexTransitive_completeSquareGraph 2) m₀ hsgn hunif he0_flat'
  refine ⟨7, γ, θ_f, t_f, ?_, hsearch⟩
  have hsq2_le : (2 : ℝ) ≤ Real.sqrt ((4 * 2 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; norm_num
  norm_num at hsq2_le ⊢; linarith

/-- Scaled coordinate step for `K_4 □ Q_2` (`vals = ![0, 2, 4, 6, 8]`, weights squared
`[1/16, 2/16, 4/16, 6/16, 3/16]`). -/
private noncomputable def cs4UStep (θ t : ℝ) (u : Fin 5 → ℂ) : Fin 5 → ℂ :=
  let up : Fin 5 → ℂ := fun j ↦ u j *
    Complex.exp (-Complex.I * (t : ℂ) * ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) j : ℂ))
  let dot : ℂ :=
    (1 / 16 : ℂ) * up 0 + (2 / 16 : ℂ) * up 1 + (4 / 16 : ℂ) * up 2 +
      (6 / 16 : ℂ) * up 3 + (3 / 16 : ℂ) * up 4
  let c : ℂ := 1 - Complex.exp (-Complex.I * (θ : ℂ))
  fun j ↦ up j - c * dot

private lemma cs4_evalFrameStep_eq {w : Fin 5 → ℝ}
    (hw_sq : (w 0 : ℂ) ^ 2 = 1 / 16 ∧ (w 1 : ℂ) ^ 2 = 2 / 16 ∧
      (w 2 : ℂ) ^ 2 = 4 / 16 ∧ (w 3 : ℂ) ^ 2 = 6 / 16 ∧ (w 4 : ℂ) ^ 2 = 3 / 16)
    (θ t : ℝ) (u : Fin 5 → ℂ) :
    evalFrameStep ![0, 2, 4, 6, 8] w θ t (fun j ↦ (w j : ℂ) * u j) =
      fun j ↦ (w j : ℂ) * cs4UStep θ t u j := by
  ext j; rw [evalFrameStep_apply]; dsimp only [cs4UStep]
  rw [Fin.sum_univ_five]
  have hterm : ∀ l : Fin 5, (w l : ℂ) * ((w l : ℂ) * u l *
      Complex.exp (-Complex.I * (t : ℂ) * ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) l : ℂ))) =
      (w l : ℂ) ^ 2 * (u l * Complex.exp (-Complex.I * (t : ℂ) *
        ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) l : ℂ))) := fun l ↦ by ring
  rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4,
    hw_sq.1, hw_sq.2.1, hw_sq.2.2.1, hw_sq.2.2.2.1, hw_sq.2.2.2.2]
  ring

/-- 5-step frame helper for `K_4 □ Q_2` (`vals = ![0, 2, 4, 6, 8]`): produces
`![a₀, a₁, 0, a₃, 0]` with `1 / 2 + 1 / 20 ≤ ‖a₀‖²`. -/
private lemma cs4_frame_step {w : Fin 5 → ℝ}
    (hw_sq : (w 0 : ℂ) ^ 2 = 1 / 16 ∧ (w 1 : ℂ) ^ 2 = 2 / 16 ∧
      (w 2 : ℂ) ^ 2 = 4 / 16 ∧ (w 3 : ℂ) ^ 2 = 6 / 16 ∧ (w 4 : ℂ) ^ 2 = 3 / 16)
    (hw0 : w 0 = 1 / 4) :
    ∃ (θ₁ θ₂ θ₃ θ₄ : ℝ) (a₀ a₁ a₃ : ℂ),
      (1 / 2 + 1 / 20 : ℝ) ≤ ‖a₀‖ ^ 2 ∧
      evalFrameProd ![0, 2, 4, 6, 8] w ![θ₄, θ₃, θ₂, θ₁, Real.pi]
          ![Real.pi / 2, Real.pi / 4, Real.pi / 8, Real.pi / 4, Real.pi / 8]
          (fun j ↦ (w j : ℂ)) =
        ![a₀, a₁, 0, a₃, 0] := by
  let ph8 : Fin 5 → ℂ
    | 0 => 1
    | 1 => (1 - Complex.I) / (Real.sqrt 2 : ℂ)
    | 2 => -Complex.I
    | 3 => (-1 - Complex.I) / (Real.sqrt 2 : ℂ)
    | 4 => -1
  let ph4 : Fin 5 → ℂ
    | 0 => 1
    | 1 => -Complex.I
    | 2 => -1
    | 3 => Complex.I
    | 4 => 1
  let ph2 : Fin 5 → ℂ
    | 0 => 1
    | 1 => -1
    | 2 => 1
    | 3 => -1
    | 4 => 1
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hph8 : ∀ j : Fin 5,
      Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) *
        ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) j : ℂ)) = ph8 j := fun j ↦ by
    match j with
    | 0 => simp [ph8]
    | 1 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 1 : ℂ) = 2 by rfl,
        show -Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * 2 =
          -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      dsimp only [ph8]; push_cast; field_simp; ring_nf; simp only [hs2]; ring
    | 2 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 2 : ℂ) = 4 by rfl,
        show -Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * 4 =
          -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]
      simp [ph8]
    | 3 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 3 : ℂ) = 6 by rfl,
        show -Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * 6 =
          -Complex.I * ((Real.pi - Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      dsimp only [ph8]; push_cast; field_simp; ring_nf; simp only [hs2]; ring
    | 4 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 4 : ℂ) = 8 by rfl,
        show -Complex.I * ((Real.pi / 8 : ℝ) : ℂ) * 8 =
          -Complex.I * (Real.pi : ℂ) by push_cast; ring, exp_neg_I_real]
      simp [ph8]
  have hph4 : ∀ j : Fin 5,
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
        ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) j : ℂ)) = ph4 j := fun j ↦ by
    match j with
    | 0 => simp [ph4]
    | 1 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 1 : ℂ) = 2 by rfl,
        show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 2 =
          -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]
      simp [ph4]
    | 2 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 2 : ℂ) = 4 by rfl,
        show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 4 =
          -Complex.I * (Real.pi : ℂ) by push_cast; ring, exp_neg_I_real]
      simp [ph4]
    | 3 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 3 : ℂ) = 6 by rfl,
        show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 6 =
          -Complex.I * ((Real.pi + Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
        Real.cos_add, Real.sin_add]
      simp [ph4]
    | 4 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 4 : ℂ) = 8 by rfl,
        show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 8 =
          -Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]
      simp [ph4]
  have hph2 : ∀ j : Fin 5,
      Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) j : ℂ)) = ph2 j := fun j ↦ by
    match j with
    | 0 => simp [ph2]
    | 1 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 1 : ℂ) = 2 by rfl,
        show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 2 =
          -Complex.I * (Real.pi : ℂ) by push_cast; ring, exp_neg_I_real]
      simp [ph2]
    | 2 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 2 : ℂ) = 4 by rfl,
        show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 4 =
          -Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]
      simp [ph2]
    | 3 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 3 : ℂ) = 6 by rfl,
        show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 6 =
          -Complex.I * ((3 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
        show 3 * Real.pi = 2 * Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add]
      simp [ph2]
    | 4 =>
      rw [show ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 4 : ℂ) = 8 by rfl,
        show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 8 =
          -Complex.I * ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
        show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add, Real.sin_add]
      simp [ph2]
  let u₁ : Fin 5 → ℂ := cs4UStep Real.pi (Real.pi / 8) (fun _ ↦ 1)
  let u₁_val : Fin 5 → ℂ
    | 0 => 5 / 4 + (Real.sqrt 2 : ℂ) / 4 + Complex.I * (1 / 2 + (Real.sqrt 2 : ℂ) / 2)
    | 1 => 1 / 4 + 3 * (Real.sqrt 2 : ℂ) / 4 + Complex.I / 2
    | 2 => 1 / 4 + (Real.sqrt 2 : ℂ) / 4 + Complex.I * (-1 / 2 + (Real.sqrt 2 : ℂ) / 2)
    | 3 => 1 / 4 - (Real.sqrt 2 : ℂ) / 4 + Complex.I / 2
    | 4 => -3 / 4 + (Real.sqrt 2 : ℂ) / 4 + Complex.I * (1 / 2 + (Real.sqrt 2 : ℂ) / 2)
  have hu₁_eq : ∀ j : Fin 5, u₁ j = u₁_val j := fun j ↦ by
    have hc_pi : (1 - Complex.exp (-Complex.I * (Real.pi : ℂ))) = 2 := by
      rw [exp_neg_I_real, Real.cos_pi, Real.sin_pi]; push_cast; norm_num
    dsimp only [u₁, cs4UStep]; simp_rw [hph8]; rw [hc_pi]
    dsimp only [ph8, u₁_val]
    match j with
    | 0 => field_simp; ring_nf; simp only [hs2]; ring
    | 1 => field_simp; ring_nf; simp only [hs2]; ring
    | 2 => field_simp; ring_nf; simp only [hs2]; ring
    | 3 => field_simp; ring_nf; simp only [hs2]; ring
    | 4 => field_simp; ring_nf; simp only [hs2]; ring
  let dot₁ : ℂ := -1 / 4 + Complex.I * (5 - 3 * (Real.sqrt 2 : ℂ)) / 16
  let u₂fn : ℝ → (Fin 5 → ℂ) := fun θ₁ ↦ cs4UStep θ₁ (Real.pi / 4) u₁
  have hdot₁_val : ∀ θ₁ : ℝ,
      (1 / 16 : ℂ) * (u₁ 0 *
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 0 : ℂ))) +
      (2 / 16 : ℂ) * (u₁ 1 *
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 1 : ℂ))) +
      (4 / 16 : ℂ) * (u₁ 2 *
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 2 : ℂ))) +
      (6 / 16 : ℂ) * (u₁ 3 *
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 3 : ℂ))) +
      (3 / 16 : ℂ) * (u₁ 4 *
        Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 4 : ℂ))) =
        dot₁ := fun _ ↦ by
    simp_rw [hph4, hu₁_eq]; dsimp only [ph4, u₁_val, dot₁]
    ring_nf; simp only [Complex.I_sq]; ring
  let dot₂fn : ℝ → ℂ := fun θ₁ ↦
    (1 / 16 : ℂ) * (u₂fn θ₁ 0 * 1) +
    (2 / 16 : ℂ) * (u₂fn θ₁ 1 * ((1 - Complex.I) / (Real.sqrt 2 : ℂ))) +
    (4 / 16 : ℂ) * (u₂fn θ₁ 2 * (-Complex.I)) +
    (6 / 16 : ℂ) * (u₂fn θ₁ 3 * ((-1 - Complex.I) / (Real.sqrt 2 : ℂ))) +
    (3 / 16 : ℂ) * (u₂fn θ₁ 4 * (-1))
  let tgt₂fn : ℝ → ℂ := fun θ₁ ↦ -(Complex.I * u₂fn θ₁ 2 + u₂fn θ₁ 4) / 2
  let f₁ : ℝ → ℝ := fun θ₁ ↦ ‖dot₂fn θ₁‖ ^ 2 - ‖dot₂fn θ₁ - tgt₂fn θ₁‖ ^ 2
  have hu₂_cs : ∀ (θ₁ : ℝ) (j : Fin 5), u₂fn θ₁ j =
      ph4 j * u₁ j -
        (1 - (Real.cos θ₁ : ℂ) + Complex.I * (Real.sin θ₁ : ℂ)) * dot₁ := fun θ₁ j ↦ by
    dsimp only [u₂fn, cs4UStep]
    rw [show (1 / 16 : ℂ) * _ + _ + _ + _ + _ = dot₁ from hdot₁_val θ₁, exp_neg_I_real, hph4]
    ring
  have hdot₂_cs : ∀ θ₁ : ℝ, dot₂fn θ₁ =
      (9 / 64 - (Real.sqrt 2 : ℂ) / 16 +
        Complex.I * (-9 / 128 - 3 * (Real.sqrt 2 : ℂ) / 64)) +
      (Real.cos θ₁ : ℂ) * (1 / 64 + (Real.sqrt 2 : ℂ) / 16 +
        Complex.I * (9 / 128 + 3 * (Real.sqrt 2 : ℂ) / 64)) +
      (Real.sin θ₁ : ℂ) * (9 / 128 + 3 * (Real.sqrt 2 : ℂ) / 64 +
        Complex.I * (-1 / 64 - (Real.sqrt 2 : ℂ) / 16)) := fun θ₁ ↦ by
    dsimp only [dot₂fn]
    rw [hu₂_cs θ₁ 0, hu₂_cs θ₁ 1, hu₂_cs θ₁ 2, hu₂_cs θ₁ 3, hu₂_cs θ₁ 4]
    simp_rw [hu₁_eq]; dsimp only [ph4, u₁_val, dot₁]
    field_simp; ring_nf; simp only [Complex.I_sq, hI3, hs2]; ring
  have htgt₂_cs : ∀ θ₁ : ℝ, tgt₂fn θ₁ =
      (11 / 32 - 9 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (-3 / 32 - 7 * (Real.sqrt 2 : ℂ) / 32)) +
      (Real.cos θ₁ : ℂ) * (9 / 32 - 3 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (-1 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32)) +
      (Real.sin θ₁ : ℂ) * (-1 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (-9 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32)) := fun θ₁ ↦ by
    dsimp only [tgt₂fn]
    rw [hu₂_cs θ₁ 2, hu₂_cs θ₁ 4]
    simp_rw [hu₁_eq]; dsimp only [ph4, u₁_val, dot₁]
    ring_nf; simp only [Complex.I_sq, hI3]; ring
  have hf₁_cont : Continuous f₁ := by
    have hcos : Continuous (fun θ : ℝ ↦ (Real.cos θ : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_cos
    have hsin : Continuous (fun θ : ℝ ↦ (Real.sin θ : ℂ)) :=
      Complex.continuous_ofReal.comp Real.continuous_sin
    have hd : Continuous dot₂fn := by
      rw [show dot₂fn = fun θ₁ ↦
          (9 / 64 - (Real.sqrt 2 : ℂ) / 16 +
            Complex.I * (-9 / 128 - 3 * (Real.sqrt 2 : ℂ) / 64)) +
          (Real.cos θ₁ : ℂ) * (1 / 64 + (Real.sqrt 2 : ℂ) / 16 +
            Complex.I * (9 / 128 + 3 * (Real.sqrt 2 : ℂ) / 64)) +
          (Real.sin θ₁ : ℂ) * (9 / 128 + 3 * (Real.sqrt 2 : ℂ) / 64 +
            Complex.I * (-1 / 64 - (Real.sqrt 2 : ℂ) / 16)) from funext hdot₂_cs]
      exact (continuous_const.add (hcos.mul continuous_const)).add (hsin.mul continuous_const)
    have ht : Continuous tgt₂fn := by
      rw [show tgt₂fn = fun θ₁ ↦
          (11 / 32 - 9 * (Real.sqrt 2 : ℂ) / 32 +
            Complex.I * (-3 / 32 - 7 * (Real.sqrt 2 : ℂ) / 32)) +
          (Real.cos θ₁ : ℂ) * (9 / 32 - 3 * (Real.sqrt 2 : ℂ) / 32 +
            Complex.I * (-1 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32)) +
          (Real.sin θ₁ : ℂ) * (-1 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32 +
            Complex.I * (-9 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32)) from funext htgt₂_cs]
      exact (continuous_const.add (hcos.mul continuous_const)).add (hsin.mul continuous_const)
    exact (hd.norm.pow 2).sub ((hd.sub ht).norm.pow 2)
  have hs2R : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hf₁_3pi4 : f₁ (3 * Real.pi / 4) < 0 := by
    have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2) / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]; ring
    have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hd2 : dot₂fn (3 * Real.pi / 4) =
        1 / 8 - 9 * (Real.sqrt 2 : ℂ) / 256 +
          Complex.I * (-23 / 128 - 23 * (Real.sqrt 2 : ℂ) / 256) := by
      rw [hdot₂_cs, hcos, hsin]; push_cast; ring_nf; simp only [hs2]; ring
    have hdiff : dot₂fn (3 * Real.pi / 4) - tgt₂fn (3 * Real.pi / 4) =
        -13 / 32 + 103 * (Real.sqrt 2 : ℂ) / 256 +
          Complex.I * (-11 / 128 + 65 * (Real.sqrt 2 : ℂ) / 256) := by
      rw [hdot₂_cs, htgt₂_cs, hcos, hsin]; push_cast; ring_nf; simp only [hs2]; ring
    dsimp only [f₁]
    rw [hdiff, hd2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring_nf; simp only [hs2R]; nlinarith
  have hf₁_pi : 0 < f₁ Real.pi := by
    have hd2 : dot₂fn Real.pi =
        1 / 8 - (Real.sqrt 2 : ℂ) / 8 +
          Complex.I * (-9 / 64 - 3 * (Real.sqrt 2 : ℂ) / 32) := by
      rw [hdot₂_cs, Real.cos_pi, Real.sin_pi]; push_cast; ring
    have hdiff : dot₂fn Real.pi - tgt₂fn Real.pi =
        1 / 16 + (Real.sqrt 2 : ℂ) / 16 +
          Complex.I * (-5 / 64 + 7 * (Real.sqrt 2 : ℂ) / 32) := by
      rw [hdot₂_cs, htgt₂_cs, Real.cos_pi, Real.sin_pi]; push_cast; ring
    dsimp only [f₁]
    rw [hdiff, hd2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring_nf; simp only [hs2R]; nlinarith
  have h3pi4_le_pi : 3 * Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ :=
    intermediate_value_Icc h3pi4_le_pi hf₁_cont.continuousOn ⟨hf₁_3pi4.le, hf₁_pi.le⟩
  have hdot₂_eq : (1 / 16 : ℂ) * (u₂fn θ₁ 0 *
      Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) *
        ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 0 : ℂ))) +
      (2 / 16 : ℂ) * (u₂fn θ₁ 1 *
        Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 1 : ℂ))) +
      (4 / 16 : ℂ) * (u₂fn θ₁ 2 *
        Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 2 : ℂ))) +
      (6 / 16 : ℂ) * (u₂fn θ₁ 3 *
        Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 3 : ℂ))) +
      (3 / 16 : ℂ) * (u₂fn θ₁ 4 *
        Complex.exp (-Complex.I * ((Real.pi / 8 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 4 : ℂ))) = dot₂fn θ₁ := by
    simp_rw [hph8]; dsimp only [ph8, dot₂fn]
  obtain ⟨θ₂, hθ₂⟩ := exists_phase_kill_coord (by linarith [hθ₁_eq] :
    ‖dot₂fn θ₁‖ ^ 2 = ‖dot₂fn θ₁ - tgt₂fn θ₁‖ ^ 2)
  let u₃ : Fin 5 → ℂ := cs4UStep θ₂ (Real.pi / 8) (u₂fn θ₁)
  have hu₃_24 : u₃ 2 + u₃ 4 = 0 := by
    dsimp only [u₃, cs4UStep]; rw [hdot₂_eq, hθ₂, hph8 2, hph8 4]; dsimp [ph8, tgt₂fn]; ring
  let u₄fn : ℝ → (Fin 5 → ℂ) := fun θ₃ ↦ cs4UStep θ₃ (Real.pi / 4) u₃
  let dot₄fn : ℝ → ℂ := fun θ₃ ↦
    (1 / 16 : ℂ) * (u₄fn θ₃ 0 * 1) + (2 / 16 : ℂ) * (u₄fn θ₃ 1 * (-1)) +
    (4 / 16 : ℂ) * (u₄fn θ₃ 2 * 1) + (6 / 16 : ℂ) * (u₄fn θ₃ 3 * (-1)) +
    (3 / 16 : ℂ) * (u₄fn θ₃ 4 * 1)
  let f₂ : ℝ → ℝ := fun θ₃ ↦ ‖dot₄fn θ₃‖ ^ 2 - ‖dot₄fn θ₃ - u₄fn θ₃ 2‖ ^ 2
  have hf₂_cont : Continuous f₂ := by
    have hu4c : ∀ j : Fin 5, Continuous (fun θ₃ ↦ u₄fn θ₃ j) := fun _ ↦
      continuous_const.sub (continuous_one_sub_exp_neg_I.mul continuous_const)
    have hd4 : Continuous dot₄fn := by
      dsimp only [dot₄fn]
      refine Continuous.add (Continuous.add (Continuous.add (Continuous.add ?_ ?_) ?_) ?_) ?_
      · exact continuous_const.mul ((hu4c 0).mul continuous_const)
      · exact continuous_const.mul ((hu4c 1).mul continuous_const)
      · exact continuous_const.mul ((hu4c 2).mul continuous_const)
      · exact continuous_const.mul ((hu4c 3).mul continuous_const)
      · exact continuous_const.mul ((hu4c 4).mul continuous_const)
    exact (hd4.norm.pow 2).sub ((hd4.sub (hu4c 2)).norm.pow 2)
  let c : ℝ := Real.cos θ₁
  let s : ℝ := Real.sin θ₁
  have hc_bd : -1 ≤ c ∧ c ≤ -(Real.sqrt 2)⁻¹ := by
    refine ⟨Real.neg_one_le_cos θ₁, ?_⟩
    rw [show -(Real.sqrt 2)⁻¹ = Real.cos (3 * Real.pi / 4) by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four, inv_eq_one_div, div_eq_mul_inv]
      have h : Real.sqrt 2 ^ 2 = 2 := hs2R; field_simp; linarith]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], h3pi4_le_pi⟩
      ⟨by linarith [hθ₁_mem.1, Real.pi_pos], hθ₁_mem.2⟩ hθ₁_mem.1
  have hs_bd : 0 ≤ s ∧ s ≤ (Real.sqrt 2)⁻¹ := by
    have h0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ₁_mem.1, Real.pi_pos]) hθ₁_mem.2
    have hinv_nn : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
    have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, hs2R, one_div]
    have hc_neg : (Real.sqrt 2)⁻¹ ≤ -c := by linarith only [hc_bd.2]
    have hc_sq : 1 / 2 ≤ c ^ 2 := by nlinarith only [hc_neg, hinv_nn, hinv_sq]
    have hs_sq : s ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
      linarith only [hc_sq, hinv_sq, Real.cos_sq_add_sin_sq θ₁]
    exact ⟨h0, by nlinarith only [h0, hinv_nn, hs_sq]⟩
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have hcs_sum : 1 ≤ -c + s := by
    have hinv_nn : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
    have hc_neg : 0 ≤ -c := by linarith only [hc_bd.2, hinv_nn]
    have hmul : 0 ≤ 2 * (-c) * s := by nlinarith only [hc_neg, hs_bd.1]
    have hsq : 1 ≤ (-c + s) ^ 2 := by
      calc (1 : ℝ) = c ^ 2 + s ^ 2 := hcs_sq.symm
        _ ≤ c ^ 2 + s ^ 2 + 2 * (-c) * s := by linarith only [hmul]
        _ = (-c + s) ^ 2 := by ring
    nlinarith only [hsq, hc_neg, hs_bd.1]
  have hs2_hi : Real.sqrt 2 < 14143 / 10000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu₂_theta : ∀ j : Fin 5, u₂fn θ₁ j =
      ph4 j * u₁ j -
        (1 - (c : ℂ) + Complex.I * (s : ℂ)) * dot₁ := fun j ↦ by
    simpa [c, s] using hu₂_cs θ₁ j
  have hu₃_eq : ∀ j : Fin 5, u₃ j = ph8 j * u₂fn θ₁ j - tgt₂fn θ₁ := fun j ↦ by
    dsimp only [u₃, cs4UStep]; rw [hdot₂_eq, hθ₂, hph8]; ring
  let u₃_val : Fin 5 → ℂ := fun j ↦ match j with
    | 0 => (37 / 32 + 17 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (9 / 32 + 29 * (Real.sqrt 2 : ℂ) / 32)) +
      (c : ℂ) * (-17 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (11 / 32 - 9 * (Real.sqrt 2 : ℂ) / 32)) +
      (s : ℂ) * (11 / 32 - 9 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (17 / 32 - 3 * (Real.sqrt 2 : ℂ) / 32))
    | 1 => (-29 / 32 + 3 * (Real.sqrt 2 : ℂ) / 8 +
        Complex.I * (-15 / 32 - 7 * (Real.sqrt 2 : ℂ) / 16)) +
      (c : ℂ) * (-15 / 32 + (Real.sqrt 2 : ℂ) / 8 +
        Complex.I * (-5 / 32 + 3 * (Real.sqrt 2 : ℂ) / 16)) +
      (s : ℂ) * (-5 / 32 + 3 * (Real.sqrt 2 : ℂ) / 16 +
        Complex.I * (15 / 32 - (Real.sqrt 2 : ℂ) / 8))
    | 2 => (-5 / 32 - (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (3 / 32 + 15 * (Real.sqrt 2 : ℂ) / 32)) +
      (c : ℂ) * (1 / 32 - 3 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (9 / 32 - 3 * (Real.sqrt 2 : ℂ) / 32)) +
      (s : ℂ) * (9 / 32 - 3 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (-1 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32))
    | 3 => (-13 / 32 + 3 * (Real.sqrt 2 : ℂ) / 8 +
        Complex.I * (5 / 32 + 3 * (Real.sqrt 2 : ℂ) / 8)) +
      (c : ℂ) * (-15 / 32 + 3 * (Real.sqrt 2 : ℂ) / 8 +
        Complex.I * (7 / 32 - (Real.sqrt 2 : ℂ) / 8)) +
      (s : ℂ) * (7 / 32 - (Real.sqrt 2 : ℂ) / 8 +
        Complex.I * (15 / 32 - 3 * (Real.sqrt 2 : ℂ) / 8))
    | 4 => (5 / 32 + (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (-3 / 32 - 15 * (Real.sqrt 2 : ℂ) / 32)) +
      (c : ℂ) * (-1 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (-9 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32)) +
      (s : ℂ) * (-9 / 32 + 3 * (Real.sqrt 2 : ℂ) / 32 +
        Complex.I * (1 / 32 - 3 * (Real.sqrt 2 : ℂ) / 32))
  have hu₃_val : ∀ j : Fin 5, u₃ j = u₃_val j := fun j ↦ by
    rw [hu₃_eq j, htgt₂_cs θ₁, hu₂_theta j, hu₁_eq j]
    match j with
    | 0 => dsimp only [ph4, ph8, u₁_val, u₃_val, dot₁, c, s]; push_cast
           ring_nf; simp only [Complex.I_sq]; ring
    | 1 => dsimp only [ph4, ph8, u₁_val, u₃_val, dot₁, c, s]; push_cast
           field_simp; ring_nf; simp only [Complex.I_sq, hI3, hs2]; ring
    | 2 => dsimp only [ph4, ph8, u₁_val, u₃_val, dot₁, c, s]; push_cast
           ring_nf; simp only [Complex.I_sq, hI3]; ring
    | 3 => dsimp only [ph4, ph8, u₁_val, u₃_val, dot₁, c, s]; push_cast
           field_simp; ring_nf; simp only [Complex.I_sq, hI3, hs2]; ring
    | 4 => dsimp only [ph4, ph8, u₁_val, u₃_val, dot₁, c, s]; push_cast
           ring_nf; simp only [Complex.I_sq]; ring
  have hdot4_0 : dot₄fn 0 =
      (((33 / 128 + 31 * Real.sqrt 2 / 128) + (7 / 128 - 3 * Real.sqrt 2 / 128) * c +
          (1 / 64 - 13 * Real.sqrt 2 / 128) * s : ℝ) : ℂ) +
      Complex.I * (((1 / 64 - 31 * Real.sqrt 2 / 128) + (1 / 64 - 13 * Real.sqrt 2 / 128) * c +
          (-7 / 128 + 3 * Real.sqrt 2 / 128) * s : ℝ) : ℂ) := by
    have hc0 : (1 - Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) = 0 := by simp
    have hu4_0 : ∀ j : Fin 5, u₄fn 0 j = ph4 j * u₃ j := fun j ↦ by
      dsimp only [u₄fn, cs4UStep]; rw [hc0, zero_mul, sub_zero, hph4]; ring
    dsimp only [dot₄fn]
    rw [hu4_0 0, hu4_0 1, hu4_0 2, hu4_0 3, hu4_0 4,
      hu₃_val 0, hu₃_val 1, hu₃_val 2, hu₃_val 3, hu₃_val 4]
    dsimp only [ph4, u₃_val]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hdot₄_const : ∀ θ₃ : ℝ, dot₄fn θ₃ = dot₄fn 0 := fun θ₃ ↦ by
    dsimp only [dot₄fn, u₄fn, cs4UStep]
    simp_rw [hph4]
    dsimp only [ph4]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_mul, sub_zero]
    ring
  have hf₂_eq0 : f₂ 0 = (-89 + 159 * Real.sqrt 2) / 1024 +
      ((305 - 103 * Real.sqrt 2) / 1024) * c +
      ((-25 - 23 * Real.sqrt 2) / 256) * s := by
    have hc0 : (1 - Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) = 0 := by simp
    have hu4_2 : u₄fn 0 2 = -u₃ 2 := by
      dsimp only [u₄fn, cs4UStep]; rw [hc0, zero_mul, sub_zero, hph4 2]; dsimp [ph4]; ring
    have hdiff4_0 : dot₄fn 0 - u₄fn 0 2 =
        (((13 / 128 + 27 * Real.sqrt 2 / 128) + (11 / 128 - 15 * Real.sqrt 2 / 128) * c +
            (19 / 64 - 25 * Real.sqrt 2 / 128) * s : ℝ) : ℂ) +
        Complex.I * (((7 / 64 + 29 * Real.sqrt 2 / 128) + (19 / 64 - 25 * Real.sqrt 2 / 128) * c +
            (-11 / 128 + 15 * Real.sqrt 2 / 128) * s : ℝ) : ℂ) := by
      rw [hdot4_0, hu4_2, hu₃_val 2]; dsimp only [u₃_val]; push_cast; ring
    dsimp only [f₂]
    rw [hdiff4_0, hdot4_0, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      normSq_ofReal_add_I, normSq_ofReal_add_I]
    ring_nf; simp only [hs2R, show s ^ 2 = 1 - c ^ 2 by linarith]; ring
  have hf₂_eq_pi2 : f₂ (Real.pi / 2) = (357 + 247 * Real.sqrt 2) / 2048 +
      ((243 + 33 * Real.sqrt 2) / 2048) * c +
      ((-58 - 21 * Real.sqrt 2) / 512) * s := by
    have hcpi2 : (1 - Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = 1 + Complex.I := by
      rw [exp_neg_I_real]; simp
    have hdot34 : ((1 / 16 : ℂ) * (u₃ 0 * ph4 0) + (2 / 16 : ℂ) * (u₃ 1 * ph4 1) +
        (4 / 16 : ℂ) * (u₃ 2 * ph4 2) + (6 / 16 : ℂ) * (u₃ 3 * ph4 3) +
        (3 / 16 : ℂ) * (u₃ 4 * ph4 4)) =
        (3 / 128 - 19 * (Real.sqrt 2 : ℂ) / 128 +
          Complex.I * (-1 / 16 - 7 * (Real.sqrt 2 : ℂ) / 128)) +
        (c : ℂ) * (-19 / 128 + 15 * (Real.sqrt 2 : ℂ) / 128 +
          Complex.I * (-7 / 32 + 19 * (Real.sqrt 2 : ℂ) / 128)) +
        (s : ℂ) * (-7 / 32 + 19 * (Real.sqrt 2 : ℂ) / 128 +
          Complex.I * (19 / 128 - 15 * (Real.sqrt 2 : ℂ) / 128)) := by
      rw [hu₃_val 0, hu₃_val 1, hu₃_val 2, hu₃_val 3, hu₃_val 4]
      dsimp only [ph4, u₃_val]; ring_nf; simp only [Complex.I_sq]; ring
    have hdiff4_pi2 : dot₄fn (Real.pi / 2) - u₄fn (Real.pi / 2) 2 =
        (((3 / 16 + 15 * Real.sqrt 2 / 128) + (5 / 32 - 19 * Real.sqrt 2 / 128) * c +
            (-9 / 128 + 9 * Real.sqrt 2 / 128) * s : ℝ) : ℂ) +
        Complex.I * (((9 / 128 + 3 * Real.sqrt 2 / 128) + (-9 / 128 + 9 * Real.sqrt 2 / 128) * c +
            (-5 / 32 + 19 * Real.sqrt 2 / 128) * s : ℝ) : ℂ) := by
      have hu4_pi2_2 : u₄fn (Real.pi / 2) 2 = -u₃ 2 - (1 + Complex.I) *
          ((1 / 16 : ℂ) * (u₃ 0 * ph4 0) + (2 / 16 : ℂ) * (u₃ 1 * ph4 1) +
            (4 / 16 : ℂ) * (u₃ 2 * ph4 2) + (6 / 16 : ℂ) * (u₃ 3 * ph4 3) +
            (3 / 16 : ℂ) * (u₃ 4 * ph4 4)) := by
        dsimp only [u₄fn, cs4UStep]; simp_rw [hph4]; rw [hcpi2]; dsimp [ph4]; ring
      rw [hdot₄_const, hdot4_0, hu4_pi2_2, hdot34, hu₃_val 2]
      dsimp only [u₃_val]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
    dsimp only [f₂]
    rw [hdiff4_pi2, hdot₄_const, hdot4_0, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      normSq_ofReal_add_I, normSq_ofReal_add_I]
    ring_nf; simp only [hs2R, show s ^ 2 = 1 - c ^ 2 by linarith]; ring
  have hf₂_0 : f₂ 0 < 0 := by
    rw [hf₂_eq0]
    have hc_hi : (-89 + 159 * Real.sqrt 2) / 1024 < 1327 / 10000 := by linarith only [hs2_hi]
    have hk_lo : (1555 / 10000 : ℝ) < (305 - 103 * Real.sqrt 2) / 1024 := by linarith only [hs2_hi]
    have hs_hi : (-25 - 23 * Real.sqrt 2) / 256 < -(2247 / 10000 : ℝ) := by linarith only [hlo]
    have hinv_nn : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
    have hc_nonpos : c ≤ 0 := by linarith only [hc_bd.2, hinv_nn]
    nlinarith only [hc_nonpos, hs_bd.1, hcs_sum, hc_hi, hk_lo, hs_hi]
  have hf₂_pi2 : 0 < f₂ (Real.pi / 2) := by
    rw [hf₂_eq_pi2]
    have hc_lo : (3448 / 10000 : ℝ) < (357 + 247 * Real.sqrt 2) / 2048 := by linarith only [hlo]
    have hk_hi : (243 + 33 * Real.sqrt 2) / 2048 < 1415 / 10000 := by linarith only [hs2_hi]
    have hk_pos : 0 ≤ (243 + 33 * Real.sqrt 2) / 2048 := by positivity
    have hs_lo : -(1714 / 10000 : ℝ) < (-58 - 21 * Real.sqrt 2) / 512 := by linarith only [hs2_hi]
    have hs_inv : (Real.sqrt 2)⁻¹ < 7072 / 10000 := by
      rw [inv_eq_one_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith only [hlo]
    nlinarith only [hc_bd.1, hs_bd.1, hs_bd.2, hc_lo, hk_hi, hk_pos, hs_lo, hs_inv]
  obtain ⟨θ₃, -, hθ₃_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hf₂_cont.continuousOn ⟨hf₂_0.le, hf₂_pi2.le⟩
  have hdot₄_eq : (1 / 16 : ℂ) * (u₄fn θ₃ 0 *
      Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 0 : ℂ))) +
      (2 / 16 : ℂ) * (u₄fn θ₃ 1 *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 1 : ℂ))) +
      (4 / 16 : ℂ) * (u₄fn θ₃ 2 *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 2 : ℂ))) +
      (6 / 16 : ℂ) * (u₄fn θ₃ 3 *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 3 : ℂ))) +
      (3 / 16 : ℂ) * (u₄fn θ₃ 4 *
        Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
          ((![0, 2, 4, 6, 8] : Fin 5 → ℤ) 4 : ℂ))) = dot₄fn θ₃ := by
    simp_rw [hph2]; rfl
  obtain ⟨θ₄, hθ₄⟩ := exists_phase_kill_coord (by linarith [hθ₃_eq] :
    ‖dot₄fn θ₃‖ ^ 2 = ‖dot₄fn θ₃ - u₄fn θ₃ 2‖ ^ 2)
  let u₅ : Fin 5 → ℂ := cs4UStep θ₄ (Real.pi / 2) (u₄fn θ₃)
  have hu₄_24 : u₄fn θ₃ 2 = u₄fn θ₃ 4 := by
    dsimp only [u₄fn, cs4UStep]
    rw [hph4 2, hph4 4]; dsimp only [ph4]
    linear_combination -hu₃_24
  have hu₅_2 : u₅ 2 = 0 := by
    dsimp only [u₅, cs4UStep]; rw [hdot₄_eq, hθ₄, hph2 2]; dsimp only [ph2]; simp
  have hu₅_4 : u₅ 4 = 0 := by
    dsimp only [u₅, cs4UStep]; rw [hdot₄_eq, hθ₄, hph2 4, hu₄_24]; dsimp only [ph2]; simp
  have hu₅_0 : u₅ 0 = u₂fn θ₁ 0 + u₂fn θ₁ 4 := by
    dsimp only [u₅, cs4UStep]
    rw [hdot₄_eq, hθ₄, hph2 0]
    dsimp only [ph2]
    rw [mul_one]
    have hu4_0 : u₄fn θ₃ 0 = u₃ 0 - (1 - Complex.exp (-Complex.I * (θ₃ : ℂ))) *
        ((1 / 16 : ℂ) * (u₃ 0 * 1) + (2 / 16 : ℂ) * (u₃ 1 * (-Complex.I)) +
          (4 / 16 : ℂ) * (u₃ 2 * (-1)) + (6 / 16 : ℂ) * (u₃ 3 * Complex.I) +
          (3 / 16 : ℂ) * (u₃ 4 * 1)) := by
      dsimp only [u₄fn, cs4UStep]; simp_rw [hph4]; dsimp only [ph4]; ring
    have hu4_2 : u₄fn θ₃ 2 = -u₃ 2 - (1 - Complex.exp (-Complex.I * (θ₃ : ℂ))) *
        ((1 / 16 : ℂ) * (u₃ 0 * 1) + (2 / 16 : ℂ) * (u₃ 1 * (-Complex.I)) +
          (4 / 16 : ℂ) * (u₃ 2 * (-1)) + (6 / 16 : ℂ) * (u₃ 3 * Complex.I) +
          (3 / 16 : ℂ) * (u₃ 4 * 1)) := by
      dsimp only [u₄fn, cs4UStep]; simp_rw [hph4]; dsimp only [ph4]; ring_nf
    rw [hu4_0, hu4_2]
    have h02 : u₃ 0 + u₃ 2 = u₂fn θ₁ 0 + u₂fn θ₁ 4 := by
      rw [hu₃_eq 0, hu₃_eq 2]; dsimp [ph8, tgt₂fn]; ring
    linear_combination h02
  let a₀ : ℂ := (w 0 : ℂ) * u₅ 0
  let a₁ : ℂ := (w 1 : ℂ) * u₅ 1
  let a₃ : ℂ := (w 3 : ℂ) * u₅ 3
  refine ⟨θ₁, θ₂, θ₃, θ₄, a₀, a₁, a₃, ?_, ?_⟩
  · dsimp [a₀]; rw [hu₅_0]
    have hw0C : (w 0 : ℂ) = 1 / 4 := by rw [hw0]; push_cast; rfl
    have hsum : u₂fn θ₁ 0 + u₂fn θ₁ 4 =
        ((1 + (Real.sqrt 2 : ℂ) / 2) - (1 / 2 : ℂ) * c +
          ((5 - 3 * (Real.sqrt 2 : ℂ)) / 8) * s) +
        Complex.I * (((3 + 11 * (Real.sqrt 2 : ℂ)) / 8) +
          ((5 - 3 * (Real.sqrt 2 : ℂ)) / 8) * c + (1 / 2 : ℂ) * s) := by
      rw [hu₂_theta 0, hu₂_theta 4, hu₁_eq 0, hu₁_eq 4]
      dsimp [ph4, u₁_val, dot₁]; ring_nf; simp only [Complex.I_sq]; ring
    have hsum_cast : (w 0 : ℂ) * (u₂fn θ₁ 0 + u₂fn θ₁ 4) =
        (((1 / 4 + Real.sqrt 2 / 8) - 1 / 8 * c +
          ((5 - 3 * Real.sqrt 2) / 32) * s : ℝ) : ℂ) +
        Complex.I * (((3 + 11 * Real.sqrt 2) / 32 +
          ((5 - 3 * Real.sqrt 2) / 32) * c + 1 / 8 * s : ℝ) : ℂ) := by
      rw [hw0C, hsum]; push_cast; ring
    have hre_val : ((w 0 : ℂ) * (u₂fn θ₁ 0 + u₂fn θ₁ 4)).re =
        (1 / 4 + Real.sqrt 2 / 8) - 1 / 8 * c + ((5 - 3 * Real.sqrt 2) / 32) * s := by
      rw [hsum_cast]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring
    have him_val : ((w 0 : ℂ) * (u₂fn θ₁ 0 + u₂fn θ₁ 4)).im =
        (3 + 11 * Real.sqrt 2) / 32 + ((5 - 3 * Real.sqrt 2) / 32) * c + 1 / 8 * s := by
      rw [hsum_cast]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]; ring
    have hcoeff_pos : 0 ≤ (5 - 3 * Real.sqrt 2) / 32 := by linarith only [hs2_hi]
    have hc_neg_half : c ≤ -(Real.sqrt 2 / 2) := by
      have heq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by field_simp; linarith only [hs2R]
      linarith only [hc_bd.2, heq]
    have hre_ge : (1 / 2 : ℝ) ≤ ((w 0 : ℂ) * (u₂fn θ₁ 0 + u₂fn θ₁ 4)).re := by
      rw [hre_val]; nlinarith only [hc_neg_half, hcoeff_pos, hs_bd.1, hlo]
    have him_ge : (11 / 20 : ℝ) ≤ ((w 0 : ℂ) * (u₂fn θ₁ 0 + u₂fn θ₁ 4)).im := by
      rw [him_val]; nlinarith only [hc_bd.1, hcoeff_pos, hs_bd.1, hlo]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith only [hre_ge, him_ge]
  · rw [evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_succ,
      evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_zero]
    have hs1 : evalFrameStep ![0, 2, 4, 6, 8] w Real.pi (Real.pi / 8) (fun j ↦ (w j : ℂ)) =
        fun j ↦ (w j : ℂ) * u₁ j := by
      simpa using cs4_evalFrameStep_eq hw_sq Real.pi (Real.pi / 8) (fun _ ↦ 1)
    have hs2' : evalFrameStep ![0, 2, 4, 6, 8] w θ₁ (Real.pi / 4) (fun j ↦ (w j : ℂ) * u₁ j) =
        fun j ↦ (w j : ℂ) * u₂fn θ₁ j :=
      cs4_evalFrameStep_eq hw_sq θ₁ (Real.pi / 4) u₁
    have hs3 : evalFrameStep ![0, 2, 4, 6, 8] w θ₂ (Real.pi / 8)
        (fun j ↦ (w j : ℂ) * u₂fn θ₁ j) = fun j ↦ (w j : ℂ) * u₃ j :=
      cs4_evalFrameStep_eq hw_sq θ₂ (Real.pi / 8) (u₂fn θ₁)
    have hs4 : evalFrameStep ![0, 2, 4, 6, 8] w θ₃ (Real.pi / 4) (fun j ↦ (w j : ℂ) * u₃ j) =
        fun j ↦ (w j : ℂ) * u₄fn θ₃ j :=
      cs4_evalFrameStep_eq hw_sq θ₃ (Real.pi / 4) u₃
    have hs5 : evalFrameStep ![0, 2, 4, 6, 8] w θ₄ (Real.pi / 2)
        (fun j ↦ (w j : ℂ) * u₄fn θ₃ j) = fun j ↦ (w j : ℂ) * u₅ j :=
      cs4_evalFrameStep_eq hw_sq θ₄ (Real.pi / 2) (u₄fn θ₃)
    change evalFrameStep ![0, 2, 4, 6, 8] w θ₄ (Real.pi / 2)
      (evalFrameStep ![0, 2, 4, 6, 8] w θ₃ (Real.pi / 4)
        (evalFrameStep ![0, 2, 4, 6, 8] w θ₂ (Real.pi / 8)
          (evalFrameStep ![0, 2, 4, 6, 8] w θ₁ (Real.pi / 4)
            (evalFrameStep ![0, 2, 4, 6, 8] w Real.pi (Real.pi / 8) (fun j ↦ (w j : ℂ)))))) =
      ![a₀, a₁, 0, a₃, 0]
    rw [hs1, hs2', hs3, hs4, hs5]
    ext j
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => simp [hu₅_2]
    | 3 => rfl
    | 4 => simp [hu₅_4]

/-- **Deterministic `O(1)` spatial search on `K_4 □ Q_2`**: 5-step preparation into
`span{e₀, e₁, e₃}` via `cs4_frame_step` with `|⟨w₀ | e₀⟩|² ≥ 1/2 + 1/20`, followed by
`lemma1_dual_of_bounded_away_from_inv_sqrt_two` at `t = π/2` and `flatten_step_var`. -/
theorem completeSquareGraph_four_search :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 40000 * Real.sqrt ((4 * 4 : ℕ) : ℝ) ∧
      ∀ m : Fin 4 × (Fin 2 × Fin 2),
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((completeSquareGraph 4).lapMatrix ℂ) m θ t)
          (uniformState (Fin 4 × (Fin 2 × Fin 2)))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨lam, hlam, hmem, -, hP⟩ := lapMatrix_completeSquareGraph_eigenvalues (n := 4) (by omega)
  simp only [Nat.cast_ofNat] at hmem hP
  let vals : Fin 5 → ℤ := ![0, 2, 4, 6, 8]
  have hinj : Function.Injective vals := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [vals] at hab <;> rfl
  have hcov : ∀ i : Fin 4 × (Fin 2 × Fin 2), ∃ j : Fin 5, lam i = vals j := fun i ↦ by
    rcases hmem i with h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, by simpa [vals] using h⟩
  have hc0 : (Finset.univ.filter fun i : Fin 4 × (Fin 2 × Fin 2) ↦ lam i = vals 0).card = 1 := by
    rw [hP (· = vals 0)]; simp [vals]
  have hc1 : (Finset.univ.filter fun i : Fin 4 × (Fin 2 × Fin 2) ↦ lam i = vals 1).card = 2 := by
    rw [hP (· = vals 1)]; simp [vals]
  have hc2 : (Finset.univ.filter fun i : Fin 4 × (Fin 2 × Fin 2) ↦ lam i = vals 2).card = 4 := by
    rw [hP (· = vals 2)]; simp [vals]
  have hc3 : (Finset.univ.filter fun i : Fin 4 × (Fin 2 × Fin 2) ↦ lam i = vals 3).card = 6 := by
    rw [hP (· = vals 3)]; simp [vals]
  have hc4 : (Finset.univ.filter fun i : Fin 4 × (Fin 2 × Fin 2) ↦ lam i = vals 4).card = 3 := by
    rw [hP (· = vals 4)]; simp [vals]
  have hpos : ∀ j : Fin 5,
      0 < (Finset.univ.filter fun i : Fin 4 × (Fin 2 × Fin 2) ↦ lam i = vals j).card :=
    fun j ↦ by fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4]
  let m₀ : Fin 4 × (Fin 2 × Fin 2) := (0, (0, 0))
  obtain ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩ := vt_eigenbasis_frame
    (connected_completeSquareGraph (n := 4) (by omega))
    (isVertexTransitive_completeSquareGraph 4) hlam vals hinj rfl hcov hpos m₀
  let w : Fin 5 → ℝ := fun j ↦ Real.sqrt
    (((Finset.univ.filter fun i : Fin 4 × (Fin 2 × Fin 2) ↦ lam i = vals j).card : ℝ) /
      (Fintype.card (Fin 4 × (Fin 2 × Fin 2)) : ℝ))
  have hw_sq : (w 0 : ℂ) ^ 2 = 1 / 16 ∧ (w 1 : ℂ) ^ 2 = 2 / 16 ∧
      (w 2 : ℂ) ^ 2 = 4 / 16 ∧ (w 3 : ℂ) ^ 2 = 6 / 16 ∧ (w 4 : ℂ) ^ 2 = 3 / 16 := by
    have hs : ∀ a : ℕ, (Real.sqrt ((a : ℝ) / 16) : ℂ) ^ 2 = (a : ℂ) / 16 := fun a ↦ by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    simp only [w, hc0, hc1, hc2, hc3, hc4, Fintype.card_prod, Fintype.card_fin]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [simpa using hs 1; simpa using hs 2;
      simpa using hs 4; simpa using hs 6; simpa using hs 3]
  have hw0 : w 0 = 1 / 4 := by
    simp only [w, hc0, Fintype.card_prod, Fintype.card_fin]
    rw [show ((1 : ℕ) : ℝ) / ((4 * (2 * 2) : ℕ) : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  change ket m₀ = ∑ j : Fin 5, (w j : ℂ) • e j at hket
  obtain ⟨θ₁, θ₂, θ₃, θ₄, a₀, a₁, a₃, ha₀_bd, hres⟩ := cs4_frame_step hw_sq hw0
  let θ₅ : Fin 5 → ℝ := ![θ₄, θ₃, θ₂, θ₁, Real.pi]
  let t₅ : Fin 5 → ℝ := ![Real.pi / 2, Real.pi / 4, Real.pi / 8, Real.pi / 4, Real.pi / 8]
  have heval := vt_altWalkProd_frame horth hwalk hket θ₅ t₅ (fun j ↦ (w j : ℂ))
  rw [← hket, hres] at heval
  let w₀ := a₀ • e 0 + a₁ • e 1 + a₃ • e 3
  have hw₀_eq : w₀ = Complex.exp (-Complex.I * (0 : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd ((completeSquareGraph 4).lapMatrix ℂ) m₀ θ₅ t₅)
        (ket m₀) := by
    rw [heval, Fin.sum_univ_five]
    have hv0 : (![a₀, a₁, 0, a₃, 0] : Fin 5 → ℂ) 0 = a₀ := rfl
    have hv1 : (![a₀, a₁, 0, a₃, 0] : Fin 5 → ℂ) 1 = a₁ := rfl
    have hv2 : (![a₀, a₁, 0, a₃, 0] : Fin 5 → ℂ) 2 = 0 := rfl
    have hv3 : (![a₀, a₁, 0, a₃, 0] : Fin 5 → ℂ) 3 = a₃ := rfl
    have hv4 : (![a₀, a₁, 0, a₃, 0] : Fin 5 → ℂ) 4 = 0 := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    simp only [zero_smul, add_zero, mul_zero, Complex.exp_zero, one_smul]
    simp [w₀, add_assoc]
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [hw₀_eq, mul_zero, Complex.exp_zero, one_smul,
      norm_altWalkProd_ket (completeSquareGraph_lapMatrix_herm 4) m₀ θ₅ t₅]
  have he0_norm : ‖e 0‖ = 1 := by
    refine norm_eq_one_of_inner_self ?_
    simpa using horth 0 0
  have hinner_0 : ⟪e 0, w₀⟫_ℂ = a₀ := by
    dsimp [w₀]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      horth 0 0, horth 0 1, horth 0 3]
    simp
  have hinner_eq : ‖⟪w₀, e 0⟫_ℂ‖ = ‖a₀‖ := by
    rw [← inner_conj_symm, Complex.norm_conj, hinner_0]
  have hpos_0 : 0 < ‖⟪w₀, e 0⟫_ℂ‖ := by
    rw [hinner_eq]
    have hsq : (1 / 2 : ℝ) < ‖a₀‖ ^ 2 := by linarith
    by_contra hle; push Not at hle
    have : ‖a₀‖ = 0 := le_antisymm hle (norm_nonneg a₀)
    rw [this] at hsq; norm_num at hsq
  have haway : (1 / 20 : ℝ) ≤ |‖⟪w₀, e 0⟫_ℂ‖ ^ 2 - 1 / 2| := by
    rw [hinner_eq, abs_of_nonneg (by linarith)]; linarith
  let R := walkOp ((completeSquareGraph 4).lapMatrix ℂ) (Real.pi / 2)
  have hR_e0 : Matrix.toEuclideanLin R (e 0) = e 0 := by
    dsimp [R]; rw [hwalk 0 (Real.pi / 2)]; simp [vals]
  have hR_w0 : Matrix.toEuclideanLin R w₀ = (2 * ⟪e 0, w₀⟫_ℂ) • e 0 - w₀ := by
    have h1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 1 : ℂ)) = -1 := by
      rw [show (vals 1 : ℂ) = 2 by simp [vals],
        show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 2 = -Complex.I * (Real.pi : ℂ) by
          push_cast; ring, exp_neg_I_real]; simp
    have h3 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 3 : ℂ)) = -1 := by
      rw [show (vals 3 : ℂ) = 6 by simp [vals],
        show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 6 =
          -Complex.I * ((3 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real,
        show 3 * Real.pi = 2 * Real.pi + Real.pi by ring, Real.cos_add, Real.sin_add]; simp
    dsimp [R, w₀]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hwalk 0 (Real.pi / 2),
      hwalk 1 (Real.pi / 2), hwalk 3 (Real.pi / 2)]
    rw [show (vals 0 : ℂ) = 0 by simp [vals], show (vals 1 : ℂ) = 2 by simp [vals],
      show (vals 3 : ℂ) = 6 by simp [vals]]
    have h1' : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 2) = -1 := by
      simpa [vals] using h1
    have h3' : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 6) = -1 := by
      simpa [vals] using h3
    rw [mul_zero, Complex.exp_zero, one_smul, h1', h3', hinner_0]; module
  obtain ⟨p'', γ'', θ'', -, hp''_bd, he0_reach⟩ :=
    lemma1_dual_of_bounded_away_from_inv_sqrt_two hw₀_norm he0_norm hpos_0 (δ := 1 / 20)
      (by norm_num) haway hR_e0 hR_w0
  obtain ⟨θ', t', he0_flat⟩ :=
    flatten_step_var (completeSquareGraph_lapMatrix_herm 4) hw₀_eq he0_reach
  have he0_flat' : e 0 = Complex.exp (-Complex.I * (γ'' : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd ((completeSquareGraph 4).lapMatrix ℂ) m₀ θ' t')
        (ket m₀) := by
    simpa [add_zero] using he0_flat
  obtain ⟨γ, θ_f, t_f, hsearch⟩ :=
    vt_search_of_e0_prep (isVertexTransitive_completeSquareGraph 4) m₀ hsgn hunif he0_flat'
  refine ⟨p'' * (2 * 5 + 1) + 5, γ, θ_f, t_f, ?_, hsearch⟩
  have ha0_lo : (1 / 2 : ℝ) ≤ ‖⟪w₀, e 0⟫_ℂ‖ := by
    rw [hinner_eq]; nlinarith [norm_nonneg a₀]
  have h2p_bd : ((2 * p'' + 1 : ℕ) : ℝ) ≤ (Real.pi / (3 * (1 / 20 : ℝ)) + 5) / (1 / 2 : ℝ) := by
    refine le_trans hp''_bd (div_le_div_of_nonneg_left (by positivity) (by norm_num) ha0_lo)
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hsq16 : Real.sqrt ((4 * 4 : ℕ) : ℝ) = 4 := by
    rw [show ((4 * 4 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq16]
  have hcast : ((p'' * (2 * 5 + 1) + 5 : ℕ) : ℝ) = 11 * (p'' : ℝ) + 5 := by push_cast; ring
  have hcast2 : ((2 * p'' + 1 : ℕ) : ℝ) = 2 * (p'' : ℝ) + 1 := by push_cast; ring
  rw [hcast]; rw [hcast2] at h2p_bd
  norm_num at h2p_bd ⊢
  linarith

end SmallEvenCompleteSquare

end Papers.arxiv_2307_16133
