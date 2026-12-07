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

public import Papers.arxiv_2307_16133.CompleteSquareFour

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Universal Deterministic Search on Complete-Square Graphs `K_n □ Q_2` (`0 < n`)

Completes the deterministic spatial search construction (`O(√(4n))` steps, probability `1`) for all
remaining even `n ≥ 6` on `K_n □ Q_2` and exports `completeSquareGraph_deterministic_search` for
every `0 < n` (`main.tex:378`):

* `8 ∣ n` (`completeSquareGraph_div8_search`): 2-step `Q_2` preparation lifted via
  `completeGraph_walkOp_eq_self_of_exp_eq_one` and `boxProd_completeGraph_stage2`.
* `n = 6` (`completeSquareGraph_six_search`): 3-step `Q_2` preparation at `t = ±π/3`, lifted to
  `K_6 □ Q_2` and finished via `twoDim_reach_of_unitary_bounded` (`ε = 1/4`) + Stage 2.
* `n ≥ 10` even (`8 ∤ n`, `completeSquareGraph_even_ge10_search`): 3-step `Q_2` preparation at
  `t₀ = 2πk/n ∈ [π/10, π/5]`, lifted to `K_n □ Q_2` and finished via
  `twoDim_reach_of_unitary_bounded` (`ε = 1/2000`) + Stage 2.
* `completeSquareGraph_deterministic_search`: unified theorem for all `0 < n` combining odd `n`
  (`CompleteSquareGraphs`), `n = 2, 4` (`CompleteSquareFour`), and even `n ≥ 6`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum SimpleGraph

namespace Papers.arxiv_2307_16133

section EvenHelpers

/-- Decidable adjacency instance for `squareGraph`. -/
local instance instDecidableRelSquareGraphEven :
    DecidableRel squareGraph.Adj := fun p q ↦ by
  simp only [squareGraph, rookGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
  infer_instance

/-- Decidable adjacency instance for `completeSquareGraph n`. -/
local instance instDecidableRelCompleteSquareGraphEven (n : ℕ) :
    DecidableRel (completeSquareGraph n).Adj := fun p q ↦ by
  simp only [completeSquareGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
  infer_instance

private lemma squareGraph_lapMatrix_herm :
    (squareGraph.lapMatrix ℂ).IsHermitian := by
  rw [← lapMatrix_real_map_ofReal squareGraph]
  ext a b
  simp [Matrix.conjTranspose_apply, (squareGraph.isSymm_lapMatrix ℝ).apply a b]

/-- Sum of squared norms of an orthonormal expansion. -/
private lemma norm_sq_sum_orthonormal {V : Type*} [Fintype V] {k : ℕ}
    {e : Fin k → EuclideanSpace ℂ V}
    (horth : ∀ j₁ j₂, ⟪e j₁, e j₂⟫_ℂ = if j₁ = j₂ then 1 else 0) (z : Fin k → ℂ) :
    ‖∑ j : Fin k, z j • e j‖ ^ 2 = ∑ j : Fin k, ‖z j‖ ^ 2 := by
  have hinner : ⟪∑ j : Fin k, z j • e j, ∑ j : Fin k, z j • e j⟫_ℂ =
      ∑ j : Fin k, (‖z j‖ ^ 2 : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right, horth j]
    simp [mul_ite, Complex.conj_mul']
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hinner' : ((‖∑ j : Fin k, z j • e j‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j : Fin k, ‖z j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simpa using hinner
  exact Complex.ofReal_injective hinner'

/-- Canonical 3-state eigenspace frame on `Q_2` (`vals = ![0, 2, 4]`,
`w = ![1/2, (√2)⁻¹, 1/2]`). -/
private lemma squareGraph_eigenbasis_frame :
    ∃ (e : Fin 3 → EuclideanSpace ℂ (Fin 2 × Fin 2)) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) ∧
      (∀ j₁ j₂, ⟪e j₁, e j₂⟫_ℂ = if j₁ = j₂ then 1 else 0) ∧
      (∀ j t, Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t) (e j) =
        Complex.exp (-Complex.I * (t : ℂ) *
          ((![0, 2, 4] : Fin 3 → ℤ) j : ℂ)) • e j) ∧
      (uniformState (Fin 2 × Fin 2) = (sgn : ℂ) • e 0) ∧
      (ket ((0 : Fin 2), (0 : Fin 2)) =
        ∑ j : Fin 3, ((![1 / 2, (Real.sqrt 2)⁻¹, 1 / 2] : Fin 3 → ℝ) j : ℂ) • e j) := by
  obtain ⟨lam, hlam, hmem, hP⟩ := lapMatrix_squareGraph_eigenvalues
  let vals : Fin 3 → ℤ := ![0, 2, 4]
  have hinj : Function.Injective vals := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [vals] at hab <;> rfl
  have hcov : ∀ i : Fin 2 × Fin 2, ∃ j : Fin 3, lam i = vals j := fun i ↦ by
    rcases hmem i with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have hc0 : (Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals 0).card = 1 := by
    rw [hP (· = vals 0)]; simp [vals]
  have hc1 : (Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals 1).card = 2 := by
    rw [hP (· = vals 1)]; simp [vals]
  have hc2 : (Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals 2).card = 1 := by
    rw [hP (· = vals 2)]; simp [vals]
  have hpos : ∀ j : Fin 3,
      0 < (Finset.univ.filter fun i : Fin 2 × Fin 2 ↦ lam i = vals j).card := fun j ↦ by
    fin_cases j <;> simp [hc0, hc1, hc2]
  obtain ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩ := vt_eigenbasis_frame
    connected_squareGraph isVertexTransitive_squareGraph hlam vals hinj rfl hcov hpos (0, 0)
  refine ⟨e, sgn, hsgn, horth, hwalk, hunif, ?_⟩
  rw [hket]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  rw [Fintype.card_prod, Fintype.card_fin]
  match j with
  | 0 =>
    rw [hc0]
    have hq : ((1 : ℕ) : ℝ) / ((2 * 2 : ℕ) : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hq, Real.sqrt_sq (by norm_num)]; rfl
  | 1 =>
    rw [hc1]
    have hq : ((2 : ℕ) : ℝ) / ((2 * 2 : ℕ) : ℝ) = (Real.sqrt 2)⁻¹ ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hq, Real.sqrt_sq (by positivity)]; rfl
  | 2 =>
    rw [hc2]
    have hq : ((1 : ℕ) : ℝ) / ((2 * 2 : ℕ) : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hq, Real.sqrt_sq (by norm_num)]; rfl

/-- Absorb `uniformState = (sgn : ℂ) • e₀` (`sgn = ±1`) into a single phase shift `γ` or `γ + π`. -/
private lemma absorb_sgn_phase {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} {m : V} {e₀ : EuclideanSpace ℂ V} {sgn γ : ℝ} {p : ℕ}
    {θ t : Fin p → ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hunif : uniformState V = (sgn : ℂ) • e₀)
    (he₀ : e₀ = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m)) :
    ∃ γ' : ℝ, uniformState V = Complex.exp (-Complex.I * (γ' : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m) := by
  rcases hsgn with rfl | rfl
  · exact ⟨γ, by rw [hunif, he₀]; simp⟩
  · refine ⟨γ + Real.pi, ?_⟩
    rw [hunif, he₀, smul_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    have hexp : Complex.exp (-Complex.I * ((γ + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (-Complex.I * (γ : ℂ)) := by
      rw [show -Complex.I * ((γ + Real.pi : ℝ) : ℂ) =
        -Complex.I * (γ : ℂ) + -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
    rw [hexp]

/-- Lift a `Q_2` 2D-subspace preparation (`w₀ = a₀ • e 0 + a₁ • e idx`) into `K_n □ Q_2`, finish
with `twoDim_reach_of_unitary_bounded` at `walkOp t_w` + `flatten_step_var` +
`boxProd_completeGraph_stage2` + `vt_search_of_single_vertex`. -/
private lemma completeSquareGraph_lift_2dim_and_stage2 {n : ℕ} (hn4 : 4 ≤ n)
    {e : Fin 3 → EuclideanSpace ℂ (Fin 2 × Fin 2)} {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (horth : ∀ j₁ j₂, ⟪e j₁, e j₂⟫_ℂ = if j₁ = j₂ then 1 else 0)
    (hwalk : ∀ j t, Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t) (e j) =
      Complex.exp (-Complex.I * (t : ℂ) * ((![0, 2, 4] : Fin 3 → ℤ) j : ℂ)) • e j)
    (hunif : uniformState (Fin 2 × Fin 2) = (sgn : ℂ) • e 0)
    {p₀ : ℕ} {γ₀ : ℝ} {θ₀ t₀ : Fin p₀ → ℝ}
    (ht₀_fix : ∀ k : Fin p₀,
      Complex.exp (-Complex.I * (t₀ k : ℂ) * (n : ℂ)) = 1)
    {w₀ : EuclideanSpace ℂ (Fin 2 × Fin 2)} {idx : Fin 3} (hidx : idx ≠ 0)
    {a₀ a₁ : ℂ} (hw₀ : w₀ = a₀ • e 0 + a₁ • e idx) (hw₀_norm : ‖w₀‖ = 1)
    (hprep : w₀ = Complex.exp (-Complex.I * (γ₀ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) (0, 0) θ₀ t₀) (ket (0, 0)))
    {t_w ε : ℝ} (hε : 0 < ε)
    (ht_w_fix : Complex.exp (-Complex.I * (t_w : ℂ) * (n : ℂ)) = 1)
    (hlo : ε ≤ ‖⟪w₀, Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t_w) w₀⟫_ℂ‖)
    (hhi : ‖⟪w₀, Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t_w) w₀⟫_ℂ‖ ≤ 1 - ε) :
    ∃ (p'' p₂ : ℕ) (γ : ℝ)
      (θ t : Fin (p₂ * (2 * (p'' * (2 * p₀ + 1) + p₀) + 1) +
        (p'' * (2 * p₀ + 1) + p₀)) → ℝ),
      (p'' : ℝ) ≤ Real.pi / (2 * min (Real.sqrt (2 * ε)) ε) + 3 ∧
      1 ≤ p₂ ∧
      ((2 * p₂ + 1 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ) ∧
      ∀ m : Fin n × (Fin 2 × Fin 2),
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((completeSquareGraph n).lapMatrix ℂ) m θ t)
          (uniformState (Fin n × (Fin 2 × Fin 2)))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  have hn : 0 < n := by omega
  let m₀ : Fin n := ⟨0, hn⟩
  let b₀ : Fin 2 × Fin 2 := (0, 0)
  have hfix : ∀ k : Fin p₀,
      Matrix.toEuclideanLin (walkOp ((⊤ : SimpleGraph (Fin n)).lapMatrix ℂ) (t₀ k)) (ket m₀) =
        ket m₀ := fun k ↦
    completeGraph_walkOp_eq_self_of_exp_eq_one hn (t₀ k) (ht₀_fix k) (ket m₀)
  have hfix_w :
      Matrix.toEuclideanLin (walkOp ((⊤ : SimpleGraph (Fin n)).lapMatrix ℂ) t_w) (ket m₀) =
        ket m₀ :=
    completeGraph_walkOp_eq_self_of_exp_eq_one hn t_w ht_w_fix (ket m₀)
  let G := completeSquareGraph n
  have hG_herm : (G.lapMatrix ℂ).IsHermitian := completeSquareGraph_lapMatrix_herm n
  let e₀P := kronVecC (ket m₀) (e 0)
  let e₁P := kronVecC (ket m₀) (e idx)
  let w₀P := kronVecC (ket m₀) w₀
  have hket_norm : ‖ket m₀‖ = 1 := by simp [norm_ket]
  have he_norm : ∀ j, ‖e j‖ = 1 := fun j ↦ by
    refine norm_eq_one_of_inner_self ?_
    simpa using horth j j
  have he₀P_norm : ‖e₀P‖ = 1 := by simp [e₀P, norm_kronVecC, hket_norm, he_norm 0]
  have he₁P_norm : ‖e₁P‖ = 1 := by simp [e₁P, norm_kronVecC, hket_norm, he_norm idx]
  have horthP : ⟪e₀P, e₁P⟫_ℂ = 0 := by
    simp [e₀P, e₁P, inner_kronVecC, horth 0 idx, hidx.symm]
  have hw₀P_eq : w₀P = a₀ • e₀P + a₁ • e₁P := by
    simp [w₀P, e₀P, e₁P, hw₀, kronVecC_add_right, kronVecC_smul_right]
  have hw₀P_norm : ‖w₀P‖ = 1 := by simp [w₀P, norm_kronVecC, hket_norm, hw₀_norm]
  let W := walkOp (G.lapMatrix ℂ) t_w
  have hW₁ : Wᴴ * W = 1 := walkOp_conjTranspose_mul hG_herm t_w
  have hW₂ : W * Wᴴ = 1 := walkOp_mul_conjTranspose hG_herm t_w
  let z : ℂ := Complex.exp (-Complex.I * (t_w : ℂ) *
    ((![0, 2, 4] : Fin 3 → ℤ) idx : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [show -Complex.I * (t_w : ℂ) * ((![0, 2, 4] : Fin 3 → ℤ) idx : ℂ) =
      ((-(t_w * ((![0, 2, 4] : Fin 3 → ℤ) idx : ℝ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hWe₀P : Matrix.toEuclideanLin W e₀P = e₀P := by
    dsimp [W, G, e₀P]
    rw [toEuclideanLin_walkOp_boxProd_kronVecC, hfix_w, hwalk 0 t_w]; simp [Complex.exp_zero]
  have hWe₁P : Matrix.toEuclideanLin W e₁P = z • e₁P := by
    dsimp [W, G, e₁P, z]
    rw [toEuclideanLin_walkOp_boxProd_kronVecC, hfix_w, hwalk idx t_w, kronVecC_smul_right]
  have hinner_eq : ⟪w₀P, Matrix.toEuclideanLin W w₀P⟫_ℂ =
      ⟪w₀, Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t_w) w₀⟫_ℂ := by
    dsimp [W, G, w₀P]
    rw [toEuclideanLin_walkOp_boxProd_kronVecC, hfix_w, inner_kronVecC]
    have hkk : ⟪ket m₀, ket m₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_ket]; simp
    rw [hkk, one_mul]
  rw [← hinner_eq] at hlo hhi
  obtain ⟨p'', γ'', θ'', hp''_bd, he₀_reach⟩ := twoDim_reach_of_unitary_bounded
    he₀P_norm he₁P_norm horthP hw₀P_eq hw₀P_norm hW₁ hW₂ hz_norm hWe₀P hWe₁P hε hlo hhi
  have hA_lift : w₀P = Complex.exp (-Complex.I * (γ₀ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) (m₀, b₀) θ₀ t₀) (ket (m₀, b₀)) := by
    dsimp [w₀P, G, b₀]
    rw [toEuclideanLin_altWalkProd_boxProd_first_fixed (⊤ : SimpleGraph (Fin n)) squareGraph
      m₀ (0, 0) θ₀ t₀ hfix, ← kronVecC_smul_right, ← hprep]
  obtain ⟨θ₁, t₁, he₀_flat⟩ := flatten_step_var hG_herm hA_lift he₀_reach
  have hunif_P : kronVecC (ket m₀) (uniformState (Fin 2 × Fin 2)) = (sgn : ℂ) • e₀P := by
    dsimp [e₀P]; rw [hunif, kronVecC_smul_right]; simp
  obtain ⟨γ₁, hstage1⟩ : ∃ γ₁ : ℝ,
      kronVecC (ket m₀) (uniformState (Fin 2 × Fin 2)) =
        Complex.exp (-Complex.I * (γ₁ : ℂ)) •
          Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) (m₀, b₀) θ₁ t₁) (ket (m₀, b₀)) := by
    rcases hsgn with rfl | rfl
    · exact ⟨γ'' + γ₀, by rw [hunif_P, he₀_flat]; simp⟩
    · refine ⟨(γ'' + γ₀) + Real.pi, ?_⟩
      rw [hunif_P, he₀_flat, smul_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      rw [show -Complex.I * ((γ'' + γ₀ + Real.pi : ℝ) : ℂ) =
        -Complex.I * ((γ'' + γ₀ : ℝ) : ℂ) + -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have hstage2_ex := boxProd_completeGraph_stage2 squareGraph hn4 m₀ b₀ (by convert hstage1)
  obtain ⟨p₂, γ₂, θ₂, t₂, hp₂_ge, hp₂_bd, hstage2⟩ := hstage2_ex
  obtain ⟨γ_f, θ_f, t_f, hsearch⟩ :=
    vt_search_of_single_vertex (isVertexTransitive_completeSquareGraph n) (m₀, b₀) hstage2
  exact ⟨p'', p₂, γ_f, θ_f, t_f, hp''_bd, hp₂_ge, hp₂_bd, hsearch⟩

end EvenHelpers

section EvenCompleteSquareGe6

/-- Decidable adjacency instance for `squareGraph`. -/
local instance instDecidableRelSquareGraphEven' :
    DecidableRel squareGraph.Adj := fun p q ↦ by
  simp only [squareGraph, rookGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
  infer_instance

/-- Decidable adjacency instance for `completeSquareGraph n`. -/
local instance instDecidableRelCompleteSquareGraphEven' (n : ℕ) :
    DecidableRel (completeSquareGraph n).Adj := fun p q ↦ by
  simp only [completeSquareGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
  infer_instance

/-- Frame helper for `Q_2` (`vals = ![0, 2, 4]`): 2 steps `(t = ![π/2, π/4], θ = ![π/2, -π/2])`
prepare `e 0`. -/
private lemma squareGraph_two_step_prep_frame {w : Fin 3 → ℝ}
    (hw0 : w 0 = 1 / 2) (hw1 : w 1 = (Real.sqrt 2)⁻¹) (hw2 : w 2 = 1 / 2) :
    evalFrameProd ![0, 2, 4] w ![Real.pi / 2, -(Real.pi / 2)] ![Real.pi / 2, Real.pi / 4]
      (fun j ↦ (w j : ℂ)) = ![1, 0, 0] := by
  let vals : Fin 3 → ℤ := ![0, 2, 4]
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs2i : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, hs2]; norm_num
  have hwC : (w 0 : ℂ) = 1 / 2 ∧ (w 1 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ ∧ (w 2 : ℂ) = 1 / 2 :=
    ⟨by rw [hw0]; norm_num, by rw [hw1]; push_cast; rfl, by rw [hw2]; norm_num⟩
  have hval : (vals 0 : ℂ) = 0 ∧ (vals 1 : ℂ) = 2 ∧ (vals 2 : ℂ) = 4 := by simp [vals]
  have he1_1 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 1 : ℂ)) = -Complex.I := by
    rw [hval.2.1, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 2 =
      -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have he1_2 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (vals 2 : ℂ)) = -1 := by
    rw [hval.2.2, show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 4 =
      -Complex.I * (Real.pi : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have he2_1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 1 : ℂ)) = -1 := by
    rw [hval.2.1, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 2 =
      -Complex.I * (Real.pi : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have he2_2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (vals 2 : ℂ)) = 1 := by
    rw [hval.2.2, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 4 =
      -Complex.I * ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, exp_neg_I_real]; simp
  have hc1 : 1 - Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = 1 - Complex.I := by
    rw [exp_neg_I_real]; simp
  have hc2 : 1 - Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = 1 + Complex.I := by
    rw [exp_neg_I_real]; simp
  let v₁ : Fin 3 → ℂ := ![3 / 4 + Complex.I / 4,
    (1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ)), -(1 / 4) + Complex.I / 4]
  have hstep1 : evalFrameStep vals w (-(Real.pi / 2)) (Real.pi / 4) (fun j ↦ (w j : ℂ)) = v₁ := by
    ext j; rw [evalFrameStep_apply]; rw [Fin.sum_univ_three]
    rw [hval.1, mul_zero, Complex.exp_zero, he1_1, he1_2, hc1, hwC.1, hwC.2.1, hwC.2.2]
    match j with
    | 0 =>
      rw [hval.1, mul_zero, Complex.exp_zero, hwC.1, show v₁ 0 = 3 / 4 + Complex.I / 4 from rfl]
      ring_nf; simp only [hs2i, Complex.I_sq]; ring
    | 1 => rw [he1_1, hwC.2.1, show v₁ 1 = (1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ)) from rfl]
           field_simp; ring_nf; simp only [hs2, Complex.I_sq]; ring
    | 2 => rw [he1_2, hwC.2.2, show v₁ 2 = -(1 / 4) + Complex.I / 4 from rfl]
           ring_nf; simp only [hs2i, Complex.I_sq]; ring
  rw [evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_zero]
  change evalFrameStep vals w (Real.pi / 2) (Real.pi / 2)
    (evalFrameStep vals w (-(Real.pi / 2)) (Real.pi / 4) (fun j ↦ (w j : ℂ))) = ![1, 0, 0]
  rw [hstep1]; ext j; rw [evalFrameStep_apply]; rw [Fin.sum_univ_three]
  rw [hval.1, mul_zero, Complex.exp_zero, he2_1, he2_2, hc2, hwC.1, hwC.2.1, hwC.2.2,
    show v₁ 0 = 3 / 4 + Complex.I / 4 from rfl,
    show v₁ 1 = (1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ)) from rfl,
    show v₁ 2 = -(1 / 4) + Complex.I / 4 from rfl]
  match j with
  | 0 => rw [hval.1, mul_zero, Complex.exp_zero, hwC.1, show v₁ 0 = 3 / 4 + Complex.I / 4 from rfl]
         change _ = 1; ring_nf; simp only [hs2i, Complex.I_sq]; ring
  | 1 => rw [he2_1, hwC.2.1, show v₁ 1 = (1 - Complex.I) / (2 * (Real.sqrt 2 : ℂ)) from rfl]
         change _ = 0; field_simp; ring_nf; simp only [hs2, Complex.I_sq]; ring
  | 2 => rw [he2_2, hwC.2.2, show v₁ 2 = -(1 / 4) + Complex.I / 4 from rfl]
         change _ = 0; ring_nf; simp only [hs2i, Complex.I_sq]; ring

/-- **Deterministic `O(√(4n))` spatial search on `K_n □ Q_2` for `8 ∣ n` (`n ≥ 8`)**:
lifts the exact 2-step `Q_2` uniform-state preparation at times `π/2, π/4` across `K_n`
and runs Stage 2 (`boxProd_completeGraph_stage2`). -/
theorem completeSquareGraph_div8_search {n : ℕ} (hn8 : 8 ≤ n) (hdvd : 8 ∣ n) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 10 * Real.sqrt ((4 * n : ℕ) : ℝ) ∧
      ∀ m : Fin n × (Fin 2 × Fin 2),
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((completeSquareGraph n).lapMatrix ℂ) m θ t)
          (uniformState (Fin n × (Fin 2 × Fin 2)))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩ := squareGraph_eigenbasis_frame
  let θ_Q : Fin 2 → ℝ := ![Real.pi / 2, -(Real.pi / 2)]
  let t_Q : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 4]
  have heval := vt_altWalkProd_frame horth hwalk hket θ_Q t_Q
    (fun j ↦ ((![1 / 2, (Real.sqrt 2)⁻¹, 1 / 2] : Fin 3 → ℝ) j : ℂ))
  have hres := squareGraph_two_step_prep_frame
    (w := ![1 / 2, (Real.sqrt 2)⁻¹, 1 / 2]) rfl rfl rfl
  rw [← hket, hres] at heval
  have he0 : e 0 = Complex.exp (-Complex.I * (0 : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) (0, 0) θ_Q t_Q)
        (ket ((0 : Fin 2), (0 : Fin 2))) := by
    rw [heval, Fin.sum_univ_three]
    change e 0 = _ • ((1 : ℂ) • e 0 + (0 : ℂ) • e 1 + (0 : ℂ) • e 2)
    simp only [one_smul, zero_smul, add_zero, mul_zero, Complex.exp_zero]
  obtain ⟨γ_Q, hQ_unif⟩ := absorb_sgn_phase hsgn hunif he0
  obtain ⟨q, hnq⟩ := hdvd
  have hn : 0 < n := by omega
  let m₀ : Fin n := ⟨0, hn⟩
  have hfix : ∀ k : Fin 2,
      Matrix.toEuclideanLin (walkOp ((⊤ : SimpleGraph (Fin n)).lapMatrix ℂ) (t_Q k)) (ket m₀) =
        ket m₀ := fun k ↦ by
    refine completeGraph_walkOp_eq_self_of_exp_eq_one hn (t_Q k) ?_ (ket m₀)
    have hexp : ∀ m : ℕ, Complex.exp (-Complex.I * ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ)) = 1 :=
      fun m ↦ by
        rw [show -Complex.I * ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) =
          -((m : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring, Complex.exp_neg,
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
    match k with
    | 0 =>
      rw [show -Complex.I * (t_Q 0 : ℂ) * (n : ℂ) =
        -Complex.I * ((2 * ((2 * q : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) by
        dsimp [t_Q]; rw [hnq]; push_cast; ring]
      exact hexp (2 * q)
    | 1 =>
      rw [show -Complex.I * (t_Q 1 : ℂ) * (n : ℂ) =
        -Complex.I * ((2 * ((q : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) by
        dsimp [t_Q]; rw [hnq]; push_cast; ring]
      exact hexp q
  have hstage1 : kronVecC (ket m₀) (uniformState (Fin 2 × Fin 2)) =
      Complex.exp (-Complex.I * (γ_Q : ℂ)) •
        Matrix.toEuclideanLin
          (altWalkProd ((completeSquareGraph n).lapMatrix ℂ) (m₀, (0, 0)) θ_Q t_Q)
          (ket (m₀, (0, 0))) := by
    rw [toEuclideanLin_altWalkProd_boxProd_first_fixed (⊤ : SimpleGraph (Fin n)) squareGraph
      m₀ (0, 0) θ_Q t_Q hfix, ← kronVecC_smul_right, ← hQ_unif]
  have hstage2_ex :=
    boxProd_completeGraph_stage2 squareGraph (by omega) m₀ (0, 0) (by convert hstage1)
  obtain ⟨p₂, γ', θ', t', -, hp₂_bd, hstage2⟩ := hstage2_ex
  obtain ⟨γ_f, θ_f, t_f, hsearch⟩ :=
    vt_search_of_single_vertex (isVertexTransitive_completeSquareGraph n) (m₀, (0, 0)) hstage2
  refine ⟨p₂ * (2 * 2 + 1) + 2, γ_f, θ_f, t_f, ?_, hsearch⟩
  have hsq4n : Real.sqrt ((4 * n : ℕ) : ℝ) = 2 * Real.sqrt (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
    linarith
  have hbd' : 2 * (p₂ : ℝ) + 1 ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := by exact_mod_cast hp₂_bd
  rw [hsq4n]
  have hlen : ((p₂ * (2 * 2 + 1) + 2 : ℕ) : ℝ) = 5 * (p₂ : ℝ) + 2 := by push_cast; ring
  rw [hlen]; nlinarith

/-- Frame helper for `n = 6` (`K_6 □ Q_2`): 3 steps on `Q_2` at `t = ![π/3, -(π/3), π/3]`,
`θ = ![θ₂, π, θ₀]`, produce `![a₀, 0, a₂]` with `‖a₀‖² = ‖a₂‖²`. -/
private lemma squareGraph_n6_prep_frame {w : Fin 3 → ℝ}
    (hw0 : w 0 = 1 / 2) (hw1 : w 1 = (Real.sqrt 2)⁻¹) (hw2 : w 2 = 1 / 2) :
    ∃ (θ₀ θ₂ : ℝ) (a₀ a₂ : ℂ),
      ‖a₀‖ ^ 2 = ‖a₂‖ ^ 2 ∧
      evalFrameProd ![0, 2, 4] w ![θ₂, Real.pi, θ₀] ![Real.pi / 3, -(Real.pi / 3), Real.pi / 3]
        (fun j ↦ (w j : ℂ)) = ![a₀, 0, a₂] := by
  let vals : Fin 3 → ℤ := ![0, 2, 4]
  have hvals0 : vals 0 = 0 := rfl
  have hvals1 : vals 1 = 2 := rfl
  have hvals2 : vals 2 = 4 := rfl
  let ω : ℂ := Complex.exp (-Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by
    have hω_val : ω = -1 / 2 - Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
      dsimp [ω]; rw [exp_neg_I_real, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    rw [hω_val]; ring_nf; simp only [Complex.I_sq]
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    rw [h3]; ring
  have hω2 : ω ^ 2 = -ω - 1 := by linear_combination hω_sq
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = ω ^ 3 - 1 + 1 := by ring
      _ = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = 1 := by rw [hω_sq, mul_zero, zero_add]
  have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
  have hwC : (w 0 : ℂ) = 1 / 2 ∧ (w 1 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ ∧ (w 2 : ℂ) = 1 / 2 :=
    ⟨by rw [hw0]; norm_num, by rw [hw1]; push_cast; rfl, by rw [hw2]; norm_num⟩
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs2i : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, hs2]; norm_num
  have hph_p : ∀ j : Fin 3, Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ) * (vals j : ℂ)) =
      (![1, ω, ω ^ 2] : Fin 3 → ℂ) j := fun j ↦ by
    match j with
    | 0 => rw [hvals0]; simp
    | 1 =>
      rw [hvals1, show (![1, ω, ω ^ 2] : Fin 3 → ℂ) 1 = ω from rfl]
      dsimp [ω]; congr 1; push_cast; ring
    | 2 =>
      rw [hvals2, show (![1, ω, ω ^ 2] : Fin 3 → ℂ) 2 = ω ^ 2 from rfl]
      dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hph_n : ∀ j : Fin 3, Complex.exp (-Complex.I * ((-(Real.pi / 3) : ℝ) : ℂ) * (vals j : ℂ)) =
      (![1, ω ^ 2, ω] : Fin 3 → ℂ) j := fun j ↦ by
    match j with
    | 0 => rw [hvals0]; simp
    | 1 =>
      have hωb : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) = ω ^ 2 := by
        have hmul : ω * Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) = 1 := by
          dsimp [ω]; rw [← Complex.exp_add]; simp
        calc Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))
            = ω ^ 3 * Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
              rw [hω3, one_mul]
          _ = ω ^ 2 * (ω * Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) := by ring
          _ = ω ^ 2 := by rw [hmul, mul_one]
      rw [hvals1, show (![1, ω ^ 2, ω] : Fin 3 → ℂ) 1 = ω ^ 2 from rfl, ← hωb]
      congr 1; push_cast; ring
    | 2 =>
      rw [hvals2, show (![1, ω ^ 2, ω] : Fin 3 → ℂ) 2 = ω from rfl]
      dsimp [ω]
      rw [show -Complex.I * ((-(Real.pi / 3) : ℝ) : ℂ) * ((4 : ℤ) : ℂ) =
        -Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hc_pi : (1 - Complex.exp (-Complex.I * (Real.pi : ℂ))) = 2 := by
    rw [exp_neg_I_real, Real.cos_pi, Real.sin_pi]; push_cast; norm_num
  let f : ℝ → ℝ := fun θ₀ ↦
    let c₀ : ℂ := 1 - Complex.exp (-Complex.I * (θ₀ : ℂ))
    ‖-ω * (1 + 7 * c₀ / 8) / 4‖ ^ 2 - ‖-ω * (1 + 7 * c₀ / 8) / 4 - (-ω * (1 + c₀ / 8))‖ ^ 2
  have hf_cont : Continuous f := by dsimp [f]; continuity
  have hωn : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [show -Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) =
      ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hf0 : f 0 = -1 / 2 := by
    dsimp [f]
    simp only [mul_zero, Complex.exp_zero, sub_self, zero_div, add_zero, mul_one]
    have h1 : ‖-ω / 4‖ = 1 / 4 := by
      rw [show -ω / 4 = (-(1 / 4 : ℂ)) * ω by ring, norm_mul, hωn, mul_one, norm_neg]; norm_num
    have h2 : ‖-ω / 4 - -ω‖ = 3 / 4 := by
      rw [show -ω / 4 - -ω = (3 / 4 : ℂ) * ω by ring, norm_mul, hωn, mul_one]; norm_num
    rw [h1, h2]; norm_num
  have hfpi : f Real.pi = 5 / 32 := by
    dsimp [f]; rw [hc_pi]
    have h1 : ‖-ω * (1 + 7 * (2 : ℂ) / 8) / 4‖ = 11 / 16 := by
      rw [show -ω * (1 + 7 * (2 : ℂ) / 8) / 4 = (-(11 / 16 : ℂ)) * ω by ring,
        norm_mul, hωn, mul_one, norm_neg]; norm_num
    have h2 : ‖-ω * (1 + 7 * (2 : ℂ) / 8) / 4 - (-ω * (1 + (2 : ℂ) / 8))‖ = 9 / 16 := by
      rw [show -ω * (1 + 7 * (2 : ℂ) / 8) / 4 - (-ω * (1 + (2 : ℂ) / 8)) =
        (9 / 16 : ℂ) * ω by ring, norm_mul, hωn, mul_one]; norm_num
    rw [h1, h2]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f Real.pi) := by rw [hf0, hfpi]; constructor <;> norm_num
  obtain ⟨θ₀, -, hθ₀_eq⟩ := intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn hmem
  let c₀ : ℂ := 1 - Complex.exp (-Complex.I * (θ₀ : ℂ))
  let u₁ : Fin 3 → ℂ := fun j ↦ (![1, ω, ω ^ 2] : Fin 3 → ℂ) j - c₀ * ω / 4
  have hp_v0 : (![1, ω, ω ^ 2] : Fin 3 → ℂ) 0 = 1 := rfl
  have hp_v1 : (![1, ω, ω ^ 2] : Fin 3 → ℂ) 1 = ω := rfl
  have hp_v2 : (![1, ω, ω ^ 2] : Fin 3 → ℂ) 2 = ω ^ 2 := rfl
  have hn_v0 : (![1, ω ^ 2, ω] : Fin 3 → ℂ) 0 = 1 := rfl
  have hn_v1 : (![1, ω ^ 2, ω] : Fin 3 → ℂ) 1 = ω ^ 2 := rfl
  have hn_v2 : (![1, ω ^ 2, ω] : Fin 3 → ℂ) 2 = ω := rfl
  have hstep1 : evalFrameStep vals w θ₀ (Real.pi / 3) (fun j ↦ (w j : ℂ)) =
      fun j ↦ (w j : ℂ) * u₁ j := by
    have hdot0 : (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ) * (vals l : ℂ)))) = ω / 4 := by
      rw [Fin.sum_univ_three]; simp_rw [hph_p, hwC.1, hwC.2.1, hwC.2.2]
      rw [hp_v0, hp_v1, hp_v2]
      calc (1 / 2 : ℂ) * ((1 / 2 : ℂ) * 1) + (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ω) +
            (1 / 2 : ℂ) * ((1 / 2 : ℂ) * ω ^ 2)
          = 1 / 4 + ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * ω + (1 / 4) * ω ^ 2 := by ring
        _ = 1 / 4 + (1 / 2) * ω + (1 / 4) * (-ω - 1) := by rw [hs2i, hω2]
        _ = ω / 4 := by ring
    ext j; rw [evalFrameStep_apply]; rw [hdot0, hph_p]
    change _ = (w j : ℂ) * ((![1, ω, ω ^ 2] : Fin 3 → ℂ) j - c₀ * ω / 4)
    dsimp [c₀]; ring
  let u₂ : Fin 3 → ℂ := fun j ↦
    (![1, ω ^ 2, ω] : Fin 3 → ℂ) j * u₁ j - 2 * (1 - c₀ / 16)
  have hstep2 : evalFrameStep vals w Real.pi (-(Real.pi / 3)) (fun j ↦ (w j : ℂ) * u₁ j) =
      fun j ↦ (w j : ℂ) * u₂ j := by
    have hdot1 : (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) * u₁ l *
        Complex.exp (-Complex.I * ((-(Real.pi / 3) : ℝ) : ℂ) * (vals l : ℂ)))) =
        1 - c₀ / 16 := by
      rw [Fin.sum_univ_three]; simp_rw [hph_n, hwC.1, hwC.2.1, hwC.2.2]
      dsimp [u₁]
      calc (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 - c₀ * ω / 4) * 1) +
            (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (ω - c₀ * ω / 4) * ω ^ 2) +
            (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (ω ^ 2 - c₀ * ω / 4) * ω)
          = 1 / 4 * (1 - c₀ * ω / 4) +
            ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * (ω ^ 3 - c₀ / 4 * ω ^ 3) +
            1 / 4 * (ω ^ 3 - c₀ / 4 * ω ^ 2) := by ring
        _ = 1 / 4 * (1 - c₀ * ω / 4) + 1 / 2 * (1 - c₀ / 4 * 1) +
            1 / 4 * (1 - c₀ / 4 * (-ω - 1)) := by rw [hs2i, hω3, hω2]
        _ = 1 - c₀ / 16 := by ring
    ext j; rw [evalFrameStep_apply]; rw [hdot1, hph_n, hc_pi]
    change _ = (w j : ℂ) * ((![1, ω ^ 2, ω] : Fin 3 → ℂ) j * u₁ j - 2 * (1 - c₀ / 16))
    ring
  let zp2_u : Fin 3 → ℂ := fun j ↦ (![1, ω, ω ^ 2] : Fin 3 → ℂ) j * u₂ j
  have hdot2 : (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) * zp2_u l)) =
      -ω * (1 + 7 * c₀ / 8) / 4 := by
    rw [Fin.sum_univ_three]; simp_rw [hwC.1, hwC.2.1, hwC.2.2]; dsimp [zp2_u, u₂, u₁]
    calc (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 * (1 * (1 - c₀ * ω / 4) - 2 * (1 - c₀ / 16)))) +
          (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ *
            (ω * (ω ^ 2 * (ω - c₀ * ω / 4) - 2 * (1 - c₀ / 16)))) +
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (ω ^ 2 * (ω * (ω ^ 2 - c₀ * ω / 4) - 2 * (1 - c₀ / 16))))
        = 1 / 4 * (1 - c₀ * ω / 4 - 2 * (1 - c₀ / 16)) +
          ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * (ω ^ 4 - c₀ / 4 * ω ^ 4 - 2 * (1 - c₀ / 16) * ω) +
          1 / 4 * (ω ^ 5 - c₀ / 4 * ω ^ 4 - 2 * (1 - c₀ / 16) * ω ^ 2) := by ring
      _ = 1 / 4 * (1 - c₀ * ω / 4 - 2 * (1 - c₀ / 16)) +
          1 / 2 * (ω - c₀ / 4 * ω - 2 * (1 - c₀ / 16) * ω) +
          1 / 4 * (ω * ω ^ 4 - c₀ / 4 * ω - 2 * (1 - c₀ / 16) * (-ω - 1)) := by
            rw [hs2i, show ω ^ 5 = ω * ω ^ 4 by ring, hω4, hω2]
      _ = 1 / 4 * (1 - c₀ * ω / 4 - 2 * (1 - c₀ / 16)) +
          1 / 2 * (ω - c₀ / 4 * ω - 2 * (1 - c₀ / 16) * ω) +
          1 / 4 * ((-ω - 1) - c₀ / 4 * ω - 2 * (1 - c₀ / 16) * (-ω - 1)) := by
            rw [hω4, ← sq, hω2]
      _ = -ω * (1 + 7 * c₀ / 8) / 4 := by ring
  have hzp1 : zp2_u 1 = -ω * (1 + c₀ / 8) := by
    dsimp [zp2_u, u₂, u₁]
    calc ω * (ω ^ 2 * (ω - c₀ * ω / 4) - 2 * (1 - c₀ / 16))
        = ω ^ 4 - c₀ / 4 * ω ^ 4 - 2 * (1 - c₀ / 16) * ω := by ring
      _ = ω - c₀ / 4 * ω - 2 * (1 - c₀ / 16) * ω := by rw [hω4]
      _ = -ω * (1 + c₀ / 8) := by ring
  have hnorm_kill : ‖-ω * (1 + 7 * c₀ / 8) / 4‖ ^ 2 =
      ‖-ω * (1 + 7 * c₀ / 8) / 4 - zp2_u 1‖ ^ 2 := by
    rw [hzp1]; dsimp [f] at hθ₀_eq; linarith [hθ₀_eq]
  obtain ⟨θ₂, hθ₂⟩ := exists_phase_kill_coord hnorm_kill
  let a₀ : ℂ := (ω - 1) / 2 * (1 - c₀ / 8)
  let a₂ : ℂ := (ω - ω ^ 2) / 2 * (1 - c₀ / 8)
  refine ⟨θ₀, θ₂, a₀, a₂, ?_, ?_⟩
  · have hnorm_w : ‖ω - 1‖ ^ 2 = ‖ω - ω ^ 2‖ ^ 2 := by
      have hω_val : ω = -1 / 2 - Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
        dsimp [ω]; rw [exp_neg_I_real, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
        push_cast; ring
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hω_val]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, pow_two]
      have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, h3]; norm_num
    dsimp [a₀, a₂]
    simp only [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, div_pow]
    rw [hnorm_w]
  · rw [evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_zero]
    change evalFrameStep vals w θ₂ (Real.pi / 3)
      (evalFrameStep vals w Real.pi (-(Real.pi / 3))
        (evalFrameStep vals w θ₀ (Real.pi / 3) (fun j ↦ (w j : ℂ)))) = ![a₀, 0, a₂]
    rw [hstep1, hstep2]
    ext j; rw [evalFrameStep_apply]
    have hsum : (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) * u₂ l *
        Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ) * (vals l : ℂ)))) =
        -ω * (1 + 7 * c₀ / 8) / 4 := by
      rw [← hdot2]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hph_p]; dsimp [zp2_u]; ring
    rw [hsum, hθ₂, hph_p]
    match j with
    | 0 =>
      rw [hwC.1, hp_v0, show (![a₀, 0, a₂] : Fin 3 → ℂ) 0 = a₀ from rfl, mul_one, hzp1]
      dsimp [u₂, u₁, a₀]; ring
    | 1 =>
      rw [hp_v1, show (![a₀, 0, a₂] : Fin 3 → ℂ) 1 = 0 from rfl]
      have h1 : (w 1 : ℂ) * u₂ 1 * ω = (w 1 : ℂ) * zp2_u 1 := by
        dsimp [zp2_u]; ring
      rw [h1]; ring
    | 2 =>
      rw [hwC.2.2, hp_v2, show (![a₀, 0, a₂] : Fin 3 → ℂ) 2 = a₂ from rfl, hzp1]
      dsimp [u₂, u₁, a₂]
      calc (1 / 2 : ℂ) * (ω * (ω ^ 2 - c₀ * ω / 4) - 2 * (1 - c₀ / 16)) * ω ^ 2 -
            -ω * (1 + c₀ / 8) * (1 / 2 : ℂ)
          = 1 / 2 * (ω * ω ^ 4 - c₀ / 4 * ω ^ 4 - 2 * (1 - c₀ / 16) * ω ^ 2 +
            ω * (1 + c₀ / 8)) := by ring
        _ = 1 / 2 * (ω ^ 2 - c₀ / 4 * ω - 2 * (1 - c₀ / 16) * ω ^ 2 +
            ω * (1 + c₀ / 8)) := by rw [hω4, ← sq]
        _ = (ω - ω ^ 2) / 2 * (1 - c₀ / 8) := by ring

/-- **Deterministic `O(1)` spatial search on `K_6 □ Q_2`**: prepares `a₀ • e₀ + a₂ • e₂` (`‖a₀‖² =
‖a₂‖² = 1/2`) in 3 steps on `Q_2` at times `±π/3`, lifts to `K_6 □ Q_2`, and finishes via
`twoDim_reach_of_unitary_bounded` (`ε = 1/4`) and Stage 2. -/
theorem completeSquareGraph_six_search :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 40000 * Real.sqrt ((4 * 6 : ℕ) : ℝ) ∧
      ∀ m : Fin 6 × (Fin 2 × Fin 2),
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((completeSquareGraph 6).lapMatrix ℂ) m θ t)
          (uniformState (Fin 6 × (Fin 2 × Fin 2)))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩ := squareGraph_eigenbasis_frame
  obtain ⟨θ₀, θ₂, a₀, a₂, hnorm_eq, hframe⟩ :=
    squareGraph_n6_prep_frame (w := ![1 / 2, (Real.sqrt 2)⁻¹, 1 / 2]) rfl rfl rfl
  let θ_Q : Fin 3 → ℝ := ![θ₂, Real.pi, θ₀]
  let t_Q : Fin 3 → ℝ := ![Real.pi / 3, -(Real.pi / 3), Real.pi / 3]
  have heval := vt_altWalkProd_frame horth hwalk hket θ_Q t_Q
    (fun j ↦ ((![1 / 2, (Real.sqrt 2)⁻¹, 1 / 2] : Fin 3 → ℝ) j : ℂ))
  rw [← hket, hframe] at heval
  let w₀ := a₀ • e 0 + a₂ • e 2
  have hw₀_eq : w₀ = Complex.exp (-Complex.I * (0 : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) (0, 0) θ_Q t_Q)
        (ket (0, 0)) := by
    rw [heval, Fin.sum_univ_three]
    rw [show (![a₀, 0, a₂] : Fin 3 → ℂ) 0 = a₀ from rfl,
      show (![a₀, 0, a₂] : Fin 3 → ℂ) 1 = 0 from rfl,
      show (![a₀, 0, a₂] : Fin 3 → ℂ) 2 = a₂ from rfl]
    simp [w₀]
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [hw₀_eq, mul_zero, Complex.exp_zero, one_smul,
      norm_altWalkProd_ket squareGraph_lapMatrix_herm (0, 0) θ_Q t_Q]
  have ha_sum : ‖a₀‖ ^ 2 + ‖a₂‖ ^ 2 = 1 := by
    have h := norm_sq_sum_orthonormal horth ![a₀, 0, a₂]
    have hw_sum : (∑ j : Fin 3, ![a₀, 0, a₂] j • e j) = w₀ := by
      rw [Fin.sum_univ_three]
      rw [show (![a₀, 0, a₂] : Fin 3 → ℂ) 0 = a₀ from rfl,
        show (![a₀, 0, a₂] : Fin 3 → ℂ) 1 = 0 from rfl,
        show (![a₀, 0, a₂] : Fin 3 → ℂ) 2 = a₂ from rfl]
      simp [w₀]
    rw [hw_sum, hw₀_norm, one_pow, Fin.sum_univ_three] at h
    rw [show (![a₀, 0, a₂] : Fin 3 → ℂ) 0 = a₀ from rfl,
      show (![a₀, 0, a₂] : Fin 3 → ℂ) 1 = 0 from rfl,
      show (![a₀, 0, a₂] : Fin 3 → ℂ) 2 = a₂ from rfl, norm_zero] at h
    linarith
  have ha₀_sq : ‖a₀‖ ^ 2 = 1 / 2 := by linarith
  have ha₂_sq : ‖a₂‖ ^ 2 = 1 / 2 := by linarith
  have ht_fix : ∀ r : ℝ, (r = Real.pi / 3 ∨ r = -(Real.pi / 3)) →
      Complex.exp (-Complex.I * (r : ℂ) * (6 : ℂ)) = 1 := fun r hr ↦ by
    rcases hr with rfl | rfl
    · rw [show -Complex.I * ((Real.pi / 3 : ℝ) : ℂ) * 6 = -(2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    · rw [show -Complex.I * ((-(Real.pi / 3) : ℝ) : ℂ) * 6 = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
  have htQ_fix : ∀ k : Fin 3, Complex.exp (-Complex.I * (t_Q k : ℂ) * (6 : ℂ)) = 1 := fun k ↦ by
    match k with
    | 0 => exact ht_fix (Real.pi / 3) (Or.inl rfl)
    | 1 => exact ht_fix (-(Real.pi / 3)) (Or.inr rfl)
    | 2 => exact ht_fix (Real.pi / 3) (Or.inl rfl)
  have hov : ‖⟪w₀, Matrix.toEuclideanLin
      (walkOp (squareGraph.lapMatrix ℂ) (Real.pi / 3)) w₀⟫_ℂ‖ = 1 / 2 := by
    dsimp [w₀]
    rw [map_add, map_smul, map_smul, hwalk 0 (Real.pi / 3), hwalk 2 (Real.pi / 3),
      inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, horth 0 0, horth 0 2, horth 2 0, horth 2 2,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    have hv0 : ((![0, 2, 4] : Fin 3 → ℤ) 0 : ℂ) = 0 := by norm_num
    have hv2 : ((![0, 2, 4] : Fin 3 → ℤ) 2 : ℂ) = 4 := by norm_num
    have hconj0 : starRingEnd ℂ a₀ * a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
    have hconj2 : starRingEnd ℂ a₂ * a₂ = ((‖a₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hv0, hv2, mul_zero, Complex.exp_zero, one_mul,
      show a₀ * starRingEnd ℂ a₀ +
          a₂ * (Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ) * 4) * starRingEnd ℂ a₂) =
          (starRingEnd ℂ a₀ * a₀) +
            (starRingEnd ℂ a₂ * a₂) *
              Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ) * 4) by ring,
      hconj0, hconj2, ha₀_sq, ha₂_sq]
    have h1pe : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ) * 4) =
        (1 / 2 : ℂ) * (1 + Complex.exp (-Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))) := by
      have hexp_eq : -Complex.I * ((Real.pi / 3 : ℝ) : ℂ) * 4 =
          -Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp_eq]; push_cast; ring
    rw [h1pe, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hexp_val : Complex.exp (-Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) =
        -1 / 2 + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
      rw [exp_neg_I_real, show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring,
        Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    have hnorm1 : ‖1 + Complex.exp (-Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))‖ = 1 := by
      rw [hexp_val, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, pow_two]
      have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [h3]; norm_num
    rw [hnorm1, mul_one]
  obtain ⟨p'', p₂, γ, θ, t, hp''_bd, -, hp₂_bd, hsearch⟩ :=
    completeSquareGraph_lift_2dim_and_stage2 (n := 6) (by omega) hsgn horth hwalk hunif htQ_fix
      (idx := 2) (by decide) rfl hw₀_norm hw₀_eq (ε := 1 / 4) (by norm_num)
      (ht_fix (Real.pi / 3) (Or.inl rfl)) (by rw [hov]; norm_num) (by rw [hov]; norm_num)
  refine ⟨p₂ * (2 * (p'' * (2 * 3 + 1) + 3) + 1) + (p'' * (2 * 3 + 1) + 3), γ, θ, t, ?_, hsearch⟩
  have hp''_le : (p'' : ℝ) ≤ 10 := by
    have hmin : min (Real.sqrt (2 * (1 / 4 : ℝ))) (1 / 4 : ℝ) = 1 / 4 := by
      apply min_eq_right
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hpi_eq : Real.pi / (2 * (1 / 4 : ℝ)) + 3 = 2 * Real.pi + 3 := by ring
    rw [hmin, hpi_eq] at hp''_bd
    linarith [Real.pi_lt_d2]
  have hp₂_le : (p₂ : ℝ) ≤ 4 := by
    have hsq6 : Real.sqrt (6 : ℝ) ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : 2 * (p₂ : ℝ) + 1 ≤ (5 / 2 : ℝ) * Real.sqrt (6 : ℝ) := by exact_mod_cast hp₂_bd
    linarith
  have hsq24 : (4 : ℝ) ≤ Real.sqrt ((4 * 6 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; norm_num
  have hcast : ((p₂ * (2 * (p'' * (2 * 3 + 1) + 3) + 1) + (p'' * (2 * 3 + 1) + 3) : ℕ) : ℝ) =
      (p₂ : ℝ) * (14 * (p'' : ℝ) + 7) + (7 * (p'' : ℝ) + 3) := by push_cast; ring
  have hp2_nn : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg _
  have hp''_nn : (0 : ℝ) ≤ (p'' : ℝ) := Nat.cast_nonneg _
  have hm : (p₂ : ℝ) * (14 * (p'' : ℝ) + 7) ≤ 4 * (14 * 10 + 7) := by
    nlinarith only [hp₂_le, hp''_le, hp2_nn, hp''_nn]
  rw [hcast]
  linarith only [hm, hp''_le, hsq24]

/-- IVT helper for `squareGraph_even_ge10_prep_frame`: finds `θ₀ ∈ [π/3, π]` balancing the
coordinate magnitudes for `3/10 ≤ c₂ ≤ 81/100` and `s₂² = 1 - c₂²`. -/
private lemma squareGraph_even_ge10_prep_iv {c₂ s₂ : ℝ}
    (hc₂_lo : 3 / 10 ≤ c₂) (hc₂_hi : c₂ ≤ 81 / 100) (hs₂_sq : s₂ ^ 2 = 1 - c₂ ^ 2) :
    ∃ θ₀ ∈ Set.Icc (Real.pi / 3) Real.pi,
      let c₀ : ℂ := 1 - Complex.exp (-Complex.I * (θ₀ : ℂ))
      ‖Complex.I * (1 - c₀ * ((1 + (c₂ : ℂ)) ^ 2 / 4))‖ ^ 2 =
        ‖c₀ * (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))) / 4‖ ^ 2 := by
  let f : ℝ → ℝ := fun θ₀ ↦
    let c₀ : ℂ := 1 - Complex.exp (-Complex.I * (θ₀ : ℂ))
    ‖Complex.I * (1 - c₀ * ((1 + (c₂ : ℂ)) ^ 2 / 4))‖ ^ 2 -
      ‖c₀ * (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))) / 4‖ ^ 2
  have hf_cont : Continuous f := by dsimp [f]; continuity
  have hdiff_normSq : Complex.normSq (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))) =
      (1 - c₂ ^ 2) * (5 + 8 * c₂ + 3 * c₂ ^ 2) := by
    rw [Complex.normSq_apply]
    have hre1 : (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))).re = -(s₂ ^ 2) := by
      simp [pow_two]
    have him1 : (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))).im =
        2 * s₂ * (1 + c₂) := by simp [pow_two]
    change (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))).re *
        (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))).re +
      (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))).im *
        (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))).im = _
    rw [hre1, him1]
    calc (-(s₂ ^ 2)) * (-(s₂ ^ 2)) + (2 * s₂ * (1 + c₂)) * (2 * s₂ * (1 + c₂))
        = s₂ ^ 2 * (s₂ ^ 2 + 4 * (1 + c₂) ^ 2) := by ring
      _ = (1 - c₂ ^ 2) * (5 + 8 * c₂ + 3 * c₂ ^ 2) := by rw [hs₂_sq]; ring
  have hf_pi3 : 0 < f (Real.pi / 3) := by
    dsimp [f]
    have hc0_val : 1 - Complex.exp (-Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) =
        1 / 2 + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
      rw [exp_neg_I_real, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
    rw [hc0_val]
    have hnorm1 : ‖Complex.I * (1 - (1 / 2 + Complex.I * ((Real.sqrt 3 : ℂ) / 2)) *
        ((1 + (c₂ : ℂ)) ^ 2 / 4))‖ ^ 2 =
        1 - (1 + c₂) ^ 2 / 4 + ((1 + c₂) ^ 2 / 4) ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        pow_two]
      ring_nf; rw [h3]; ring
    have hnorm2 : ‖(1 / 2 + Complex.I * ((Real.sqrt 3 : ℂ) / 2)) *
        (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))) / 4‖ ^ 2 =
        (1 - c₂ ^ 2) * (5 + 8 * c₂ + 3 * c₂ ^ 2) / 16 := by
      rw [norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, div_pow, mul_pow,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      have hc0n : Complex.normSq (1 / 2 + Complex.I * ((Real.sqrt 3 : ℂ) / 2)) = 1 := by
        rw [Complex.normSq_apply]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        simp only [Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im]
        ring_nf; rw [h3]; norm_num
      rw [hc0n, hdiff_normSq]; norm_num
    rw [hnorm1, hnorm2]
    have heq : 1 - (1 + c₂) ^ 2 / 4 + ((1 + c₂) ^ 2 / 4) ^ 2 -
        (1 - c₂ ^ 2) * (5 + 8 * c₂ + 3 * c₂ ^ 2) / 16 =
        ((2 - c₂) * (1 - c₂) + c₂ ^ 3 * (3 + c₂)) / 4 := by ring
    rw [heq]; nlinarith [hc₂_lo, hc₂_hi]
  have hf_pi : f Real.pi < 0 := by
    dsimp [f]
    have hc0_val : 1 - Complex.exp (-Complex.I * (Real.pi : ℂ)) = 2 := by
      rw [exp_neg_I_real, Real.cos_pi, Real.sin_pi]; push_cast; norm_num
    rw [hc0_val]
    have hnorm1 : ‖Complex.I * (1 - (2 : ℂ) * ((1 + (c₂ : ℂ)) ^ 2 / 4))‖ ^ 2 =
        (1 - (1 + c₂) ^ 2 / 2) ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hre : 1 - (2 : ℂ) * ((1 + (c₂ : ℂ)) ^ 2 / 4) =
          (((1 - (1 + c₂) ^ 2 / 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm2 : ‖(2 : ℂ) * (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))) / 4‖ ^ 2 =
        (1 - c₂ ^ 2) * (5 + 8 * c₂ + 3 * c₂ ^ 2) / 4 := by
      rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖(4 : ℂ)‖ = 4 by norm_num,
        div_pow, mul_pow, ← Complex.normSq_eq_norm_sq, hdiff_normSq]
      norm_num; ring
    rw [hnorm1, hnorm2]
    have heq : (1 - (1 + c₂) ^ 2 / 2) ^ 2 -
        (1 - c₂ ^ 2) * (5 + 8 * c₂ + 3 * c₂ ^ 2) / 4 =
        -(1 - c₂ ^ 2) * (1 + 3 * c₂) + c₂ ^ 4 := by ring
    rw [heq]
    by_cases hmid : c₂ ≤ 3 / 5
    · nlinarith [hc₂_lo, sq_nonneg c₂, sq_nonneg (c₂ ^ 2)]
    · have hc6 : 3 / 5 ≤ c₂ := by linarith
      have h1mc : 3439 / 10000 ≤ 1 - c₂ ^ 2 := by nlinarith [hc₂_hi]
      have h3c : 14 / 5 ≤ 1 + 3 * c₂ := by linarith
      have hc4 : c₂ ^ 4 ≤ (81 / 100 : ℝ) ^ 4 := by
        have hsq : c₂ ^ 2 ≤ (81 / 100 : ℝ) ^ 2 := by nlinarith [hc₂_lo, hc₂_hi]
        nlinarith [sq_nonneg c₂]
      nlinarith
  have hpi_le : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Icc' hpi_le hf_cont.continuousOn
    ⟨hf_pi.le, hf_pi3.le⟩
  exact ⟨θ₀, hθ₀_mem, by dsimp [f] at hθ₀_eq; linarith [hθ₀_eq]⟩

/-- Frame helper for `n ≥ 10` even (`8 ∤ n`): 3 steps on `Q_2` at `t = ![0, -t₀, t₀]`,
`θ = ![θ₂, -π/2, θ₀]` for `t₀ ∈ [π/10, π/5]`, prepare `a₀ • e₀ + a₁ • e₁` with
`1/10 ≤ ‖a₀‖²` and `1/10 ≤ ‖a₁‖²`. -/
private lemma squareGraph_even_ge10_prep_frame {w : Fin 3 → ℝ}
    (hw0 : w 0 = 1 / 2) (hw1 : w 1 = (Real.sqrt 2)⁻¹) (hw2 : w 2 = 1 / 2)
    {t₀ : ℝ} (ht₀_lo : Real.pi / 10 ≤ t₀) (ht₀_hi : t₀ ≤ Real.pi / 5) :
    ∃ (θ₀ θ₂ : ℝ) (a₀ a₁ : ℂ),
      (1 / 10 : ℝ) ≤ ‖a₀‖ ^ 2 ∧ (1 / 10 : ℝ) ≤ ‖a₁‖ ^ 2 ∧
      evalFrameProd ![0, 2, 4] w ![θ₂, -(Real.pi / 2), θ₀] ![0, -t₀, t₀]
        (fun j ↦ (w j : ℂ)) = ![a₀, a₁, 0] := by
  let vals : Fin 3 → ℤ := ![0, 2, 4]
  have hvals0 : vals 0 = 0 := rfl
  have hvals1 : vals 1 = 2 := rfl
  have hvals2 : vals 2 = 4 := rfl
  let c₂ : ℝ := Real.cos (2 * t₀)
  let s₂ : ℝ := Real.sin (2 * t₀)
  let z : ℂ := (c₂ : ℂ) - Complex.I * (s₂ : ℂ)
  let zb : ℂ := (c₂ : ℂ) + Complex.I * (s₂ : ℂ)
  have hc₂_bd : 3 / 10 ≤ c₂ ∧ c₂ ≤ 81 / 100 := by
    have hcos5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
    have hcos25 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, hcos5]
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [h5]; ring
    have h5_lo : (223 / 100 : ℝ) ≤ Real.sqrt 5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h5_hi : Real.sqrt 5 ≤ 224 / 100 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpi5 : 0 ≤ Real.pi / 5 := by positivity
    have h2pi5 : 2 * Real.pi / 5 ≤ Real.pi := by linarith [Real.pi_pos]
    have ht_mem : 2 * t₀ ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hpi5_mem : Real.pi / 5 ∈ Set.Icc 0 Real.pi := ⟨hpi5, by linarith [Real.pi_pos]⟩
    have h2pi5_mem : 2 * Real.pi / 5 ∈ Set.Icc 0 Real.pi := ⟨by positivity, h2pi5⟩
    have hanti := Real.strictAntiOn_cos.antitoneOn
    have hc_le : c₂ ≤ Real.cos (Real.pi / 5) := hanti hpi5_mem ht_mem (by linarith)
    have hc_ge : Real.cos (2 * Real.pi / 5) ≤ c₂ := hanti ht_mem h2pi5_mem (by linarith)
    rw [hcos5] at hc_le; rw [hcos25] at hc_ge
    constructor <;> linarith
  have hs₂_sq : s₂ ^ 2 = 1 - c₂ ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (2 * t₀)
    change c₂ ^ 2 + s₂ ^ 2 = 1 at h; linarith
  have hs₂_sqC : (s₂ : ℂ) ^ 2 = 1 - (c₂ : ℂ) ^ 2 := by exact_mod_cast hs₂_sq
  have hwC : (w 0 : ℂ) = 1 / 2 ∧ (w 1 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ ∧ (w 2 : ℂ) = 1 / 2 :=
    ⟨by rw [hw0]; norm_num, by rw [hw1]; push_cast; rfl, by rw [hw2]; norm_num⟩
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs2i : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, hs2]; norm_num
  have hz_eq : Complex.exp (-Complex.I * ((2 * t₀ : ℝ) : ℂ)) = z := by rw [exp_neg_I_real]
  have hzb_eq : Complex.exp (Complex.I * ((2 * t₀ : ℝ) : ℂ)) = zb := by
    have h : Complex.I * ((2 * t₀ : ℝ) : ℂ) = -Complex.I * ((-2 * t₀ : ℝ) : ℂ) := by
      push_cast; ring
    rw [h, exp_neg_I_real, show -2 * t₀ = -(2 * t₀) by ring, Real.cos_neg, Real.sin_neg]
    dsimp [zb, c₂, s₂]; push_cast; ring
  have hph_p : ∀ j : Fin 3, Complex.exp (-Complex.I * (t₀ : ℂ) * (vals j : ℂ)) =
      (![1, z, z ^ 2] : Fin 3 → ℂ) j := fun j ↦ by
    match j with
    | 0 => rw [hvals0]; simp
    | 1 =>
      rw [hvals1, show (![1, z, z ^ 2] : Fin 3 → ℂ) 1 = z from rfl, ← hz_eq]
      congr 1; push_cast; ring
    | 2 =>
      rw [hvals2, show (![1, z, z ^ 2] : Fin 3 → ℂ) 2 = z ^ 2 from rfl, ← hz_eq,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  have hph_n : ∀ j : Fin 3, Complex.exp (-Complex.I * ((-t₀ : ℝ) : ℂ) * (vals j : ℂ)) =
      (![1, zb, zb ^ 2] : Fin 3 → ℂ) j := fun j ↦ by
    match j with
    | 0 => rw [hvals0]; simp
    | 1 =>
      rw [hvals1, show (![1, zb, zb ^ 2] : Fin 3 → ℂ) 1 = zb from rfl, ← hzb_eq]
      congr 1; push_cast; ring
    | 2 =>
      rw [hvals2, show (![1, zb, zb ^ 2] : Fin 3 → ℂ) 2 = zb ^ 2 from rfl, ← hzb_eq,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  have hc1 : 1 - Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = 1 - Complex.I := by
    rw [exp_neg_I_real]; simp
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := squareGraph_even_ge10_prep_iv hc₂_bd.1 hc₂_bd.2 hs₂_sq
  let c₀ : ℂ := 1 - Complex.exp (-Complex.I * (θ₀ : ℂ))
  let u₁ : Fin 3 → ℂ := fun j ↦ (![1, z, z ^ 2] : Fin 3 → ℂ) j - c₀ * (1 + z) ^ 2 / 4
  have hz_v0 : (![1, z, z ^ 2] : Fin 3 → ℂ) 0 = 1 := rfl
  have hz_v1 : (![1, z, z ^ 2] : Fin 3 → ℂ) 1 = z := rfl
  have hz_v2 : (![1, z, z ^ 2] : Fin 3 → ℂ) 2 = z ^ 2 := rfl
  have hzb_v0 : (![1, zb, zb ^ 2] : Fin 3 → ℂ) 0 = 1 := rfl
  have hzb_v1 : (![1, zb, zb ^ 2] : Fin 3 → ℂ) 1 = zb := rfl
  have hzb_v2 : (![1, zb, zb ^ 2] : Fin 3 → ℂ) 2 = zb ^ 2 := rfl
  have hzzb : z * zb = 1 := by
    calc z * zb = (c₂ : ℂ) ^ 2 - (Complex.I * (s₂ : ℂ)) ^ 2 := by dsimp [z, zb]; ring
      _ = (c₂ : ℂ) ^ 2 + (s₂ : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      _ = 1 := by rw [hs₂_sqC]; ring
  have hzzb_sum : z + zb = 2 * (c₂ : ℂ) := by dsimp [z, zb]; ring
  have hzb_sub : zb - z = 2 * Complex.I * (s₂ : ℂ) := by dsimp [z, zb]; ring
  have hprod_1p : (1 + z) * (1 + zb) = 2 * (1 + (c₂ : ℂ)) := by
    calc (1 + z) * (1 + zb) = 1 + (z + zb) + z * zb := by ring
      _ = 1 + 2 * (c₂ : ℂ) + 1 := by rw [hzzb_sum, hzzb]
      _ = 2 * (1 + (c₂ : ℂ)) := by ring
  have hstep1 : evalFrameStep vals w θ₀ t₀ (fun j ↦ (w j : ℂ)) =
      fun j ↦ (w j : ℂ) * u₁ j := by
    have hdot0 : (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) *
        Complex.exp (-Complex.I * (t₀ : ℂ) * (vals l : ℂ)))) = (1 + z) ^ 2 / 4 := by
      rw [Fin.sum_univ_three]; simp_rw [hph_p, hwC.1, hwC.2.1, hwC.2.2]
      rw [hz_v0, hz_v1, hz_v2]
      calc (1 / 2 : ℂ) * ((1 / 2 : ℂ) * 1) +
            (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * z) +
            (1 / 2 : ℂ) * ((1 / 2 : ℂ) * z ^ 2)
          = 1 / 4 + ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * z + 1 / 4 * z ^ 2 := by ring
        _ = (1 + z) ^ 2 / 4 := by rw [hs2i]; ring
    ext j; rw [evalFrameStep_apply]; rw [hdot0, hph_p]
    change _ = (w j : ℂ) * ((![1, z, z ^ 2] : Fin 3 → ℂ) j - c₀ * (1 + z) ^ 2 / 4)
    dsimp [c₀]; ring
  let dot₁ : ℂ := 1 - c₀ * ((1 + (c₂ : ℂ)) ^ 2 / 4)
  let u₂ : Fin 3 → ℂ := fun j ↦ (![1, zb, zb ^ 2] : Fin 3 → ℂ) j * u₁ j - (1 - Complex.I) * dot₁
  have hdot1_aux : (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) * u₁ l *
      Complex.exp (-Complex.I * ((-t₀ : ℝ) : ℂ) * (vals l : ℂ)))) = dot₁ := by
    rw [Fin.sum_univ_three]; simp_rw [hph_n, hwC.1, hwC.2.1, hwC.2.2]; dsimp [u₁]
    calc (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 - c₀ * (1 + z) ^ 2 / 4) * 1) +
          (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (z - c₀ * (1 + z) ^ 2 / 4) * zb) +
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (z ^ 2 - c₀ * (1 + z) ^ 2 / 4) * zb ^ 2)
        = 1 / 4 + ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * (z * zb) + 1 / 4 * (z * zb) ^ 2 -
          c₀ * ((1 + z) ^ 2 / 4) *
            (1 / 4 + ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) * zb + 1 / 4 * zb ^ 2) := by ring
      _ = 1 / 4 + 1 / 2 * 1 + 1 / 4 * 1 ^ 2 -
          c₀ * (((1 + z) * (1 + zb)) ^ 2 / 16) := by
            rw [hs2i, hzzb]; ring
      _ = dot₁ := by rw [hprod_1p]; dsimp [dot₁]; ring
  have hstep2 : evalFrameStep vals w (-(Real.pi / 2)) (-t₀) (fun j ↦ (w j : ℂ) * u₁ j) =
      fun j ↦ (w j : ℂ) * u₂ j := by
    ext j; rw [evalFrameStep_apply]; rw [hdot1_aux, hph_n, hc1]
    change _ = (w j : ℂ) * ((![1, zb, zb ^ 2] : Fin 3 → ℂ) j * u₁ j - (1 - Complex.I) * dot₁)
    ring
  have hdot2 : (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) * u₂ l *
      Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (vals l : ℂ)))) = Complex.I * dot₁ := by
    have hsum_u₂ : (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) * u₂ l * 1)) =
        (∑ l : Fin 3, (w l : ℂ) * ((w l : ℂ) * u₁ l *
          Complex.exp (-Complex.I * ((-t₀ : ℝ) : ℂ) * (vals l : ℂ)))) -
          (1 - Complex.I) * dot₁ * (∑ l : Fin 3, (w l : ℂ) * (w l : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hph_n]; dsimp [u₂]; ring
    have hw_sum1 : (∑ l : Fin 3, (w l : ℂ) * (w l : ℂ)) = 1 := by
      rw [Fin.sum_univ_three, hwC.1, hwC.2.1, hwC.2.2]
      calc (1 / 2 : ℂ) * (1 / 2 : ℂ) + (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (1 / 2 : ℂ) * (1 / 2 : ℂ)
          = 1 / 2 + (Real.sqrt 2 : ℂ)⁻¹ ^ 2 := by ring
        _ = 1 := by rw [hs2i]; ring
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    rw [hsum_u₂, hdot1_aux, hw_sum1, mul_one]; ring
  have hdiff2 : Complex.I * dot₁ - u₂ 2 =
      c₀ * (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))) / 4 := by
    dsimp [u₂, u₁, dot₁]
    have h1 : zb * (1 + z) = 1 + zb := by rw [mul_add, mul_one, mul_comm zb z, hzzb]; ring
    have h2 : (zb * (1 + z)) ^ 2 = ((1 + (c₂ : ℂ)) + Complex.I * (s₂ : ℂ)) ^ 2 := by
      rw [h1]; dsimp [zb]; ring
    calc Complex.I * (1 - c₀ * ((1 + (c₂ : ℂ)) ^ 2 / 4)) -
          (zb ^ 2 * (z ^ 2 - c₀ * (1 + z) ^ 2 / 4) -
            (1 - Complex.I) * (1 - c₀ * ((1 + (c₂ : ℂ)) ^ 2 / 4)))
        = 1 - (z * zb) ^ 2 + c₀ * ((zb * (1 + z)) ^ 2 - (1 + (c₂ : ℂ)) ^ 2) / 4 := by ring
      _ = 1 - 1 ^ 2 + c₀ * (((1 + (c₂ : ℂ)) + Complex.I * (s₂ : ℂ)) ^ 2 -
            (1 + (c₂ : ℂ)) ^ 2) / 4 := by rw [hzzb, h2]
      _ = c₀ * ((Complex.I * (s₂ : ℂ)) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))) / 4 := by
            ring
      _ = c₀ * (-(s₂ : ℂ) ^ 2 + 2 * Complex.I * (s₂ : ℂ) * (1 + (c₂ : ℂ))) / 4 := by
            rw [mul_pow, Complex.I_sq]; ring
  have hnorm_kill : ‖Complex.I * dot₁‖ ^ 2 = ‖Complex.I * dot₁ - u₂ 2‖ ^ 2 := by
    rw [hdiff2]; simpa only [dot₁, c₀] using hθ₀_eq
  obtain ⟨θ₂, hθ₂⟩ := exists_phase_kill_coord hnorm_kill
  let a₀ : ℂ := Complex.I / 2 * (s₂ : ℂ) * (1 + (c₂ : ℂ)) * c₀
  let a₁ : ℂ := c₀ * (1 + (c₂ : ℂ)) * (zb - 1) / (2 * (Real.sqrt 2 : ℂ))
  have hc0_normSq : ‖c₀‖ ^ 2 = 2 * (1 - Real.cos θ₀) := by
    dsimp [c₀]; rw [exp_neg_I_real, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hcs := Real.cos_sq_add_sin_sq θ₀
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring_nf; linarith
  have hcos_le : Real.cos θ₀ ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ₀_mem.1, Real.pi_pos], hθ₀_mem.2⟩ hθ₀_mem.1
  have hc0_lo : 1 ≤ ‖c₀‖ ^ 2 := by linarith
  refine ⟨θ₀, θ₂, a₀, a₁, ?_, ?_, ?_⟩
  · have ha₀_sq : ‖a₀‖ ^ 2 = (1 / 4 : ℝ) * (1 - c₂ ^ 2) * (1 + c₂) ^ 2 * ‖c₀‖ ^ 2 := by
      dsimp [a₀]
      rw [show (1 + (c₂ : ℂ)) = ((1 + c₂ : ℝ) : ℂ) by push_cast; rfl]
      rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_I,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_real,
        mul_pow, mul_pow, mul_pow]
      simp only [Real.norm_eq_abs, sq_abs]; rw [hs₂_sq]; ring
    rw [ha₀_sq]
    have h1 : 1 - c₂ ^ 2 ≥ 34 / 100 := by nlinarith [hc₂_bd.2]
    have h2 : (1 + c₂) ^ 2 ≥ 169 / 100 := by nlinarith [hc₂_bd.1]
    have h12 : (34 / 100 : ℝ) * (169 / 100) ≤ (1 - c₂ ^ 2) * (1 + c₂) ^ 2 := by
      nlinarith only [h1, h2]
    have h123 : (1 / 4 : ℝ) * ((34 / 100 : ℝ) * (169 / 100)) * 1 ≤
        (1 / 4 : ℝ) * ((1 - c₂ ^ 2) * (1 + c₂) ^ 2) * ‖c₀‖ ^ 2 := by
      nlinarith only [h12, hc0_lo]
    linarith only [h123]
  · have hzb1_sq : ‖zb - 1‖ ^ 2 = 2 * (1 - c₂) := by
      dsimp [zb]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
      ring_nf; rw [hs₂_sq]; ring
    have ha₁_sq : ‖a₁‖ ^ 2 = (1 / 4 : ℝ) * ‖c₀‖ ^ 2 * (1 + c₂) ^ 2 * (1 - c₂) := by
      dsimp [a₁]
      rw [show (1 + (c₂ : ℂ)) = ((1 + c₂ : ℝ) : ℂ) by push_cast; rfl]
      rw [norm_div, norm_mul, norm_mul, norm_mul,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, mul_pow, mul_pow,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), hzb1_sq]
      ring
    rw [ha₁_sq]
    have h1 : 1 - c₂ ^ 2 ≥ 34 / 100 := by nlinarith [hc₂_bd.2]
    have h2 : 1 + c₂ ≥ 13 / 10 := by linarith [hc₂_bd.1]
    have h12 : (34 / 100 : ℝ) * (13 / 10) ≤ (1 - c₂ ^ 2) * (1 + c₂) := by
      nlinarith only [h1, h2]
    have h123 : (1 / 4 : ℝ) * ((34 / 100 : ℝ) * (13 / 10)) * 1 ≤
        (1 / 4 : ℝ) * ((1 - c₂ ^ 2) * (1 + c₂)) * ‖c₀‖ ^ 2 := by
      nlinarith only [h12, hc0_lo]
    have heq : (1 / 4 : ℝ) * ‖c₀‖ ^ 2 * (1 + c₂) ^ 2 * (1 - c₂) =
        (1 / 4 : ℝ) * ((1 - c₂ ^ 2) * (1 + c₂)) * ‖c₀‖ ^ 2 := by ring
    rw [heq]; linarith only [h123]
  · rw [evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_succ, evalFrameProd_zero]
    change evalFrameStep vals w θ₂ 0
      (evalFrameStep vals w (-(Real.pi / 2)) (-t₀)
        (evalFrameStep vals w θ₀ t₀ (fun j ↦ (w j : ℂ)))) = ![a₀, a₁, 0]
    rw [hstep1, hstep2]
    ext j; rw [evalFrameStep_apply]; rw [hdot2, hθ₂]
    match j with
    | 0 =>
      rw [hwC.1, show (![a₀, a₁, 0] : Fin 3 → ℂ) 0 = a₀ from rfl]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      dsimp [u₂, u₁, a₀]
      calc (1 / 2 : ℂ) * (1 * (1 - c₀ * (1 + z) ^ 2 / 4) - (1 - Complex.I) * dot₁) -
            (zb ^ 2 * (z ^ 2 - c₀ * (1 + z) ^ 2 / 4) - (1 - Complex.I) * dot₁) * (1 / 2 : ℂ)
          = 1 / 2 * (1 - (z * zb) ^ 2 + (zb * (1 + z) + (1 + z)) * (zb * (1 + z) - (1 + z)) *
              c₀ / 4) := by ring
        _ = 1 / 2 * (1 - 1 ^ 2 + (zb * (1 + z) + (1 + z)) * (zb * (1 + z) - (1 + z)) *
              c₀ / 4) := by rw [hzzb]
        _ = 1 / 2 * ((1 + z + (1 + zb)) * ((zb - z) + (z * zb - 1)) * c₀ / 4) := by
              rw [show zb * (1 + z) = zb * 1 + zb * z by ring,
                show zb * z = z * zb by ring, hzzb]; ring
        _ = 1 / 2 * ((2 * (1 + (c₂ : ℂ))) * (2 * Complex.I * (s₂ : ℂ)) * c₀ / 4) := by
              rw [hzzb, hzb_sub]
              have hsum' : 1 + z + (1 + zb) = 2 * (1 + (c₂ : ℂ)) := by
                linear_combination hzzb_sum
              rw [hsum']; ring
        _ = Complex.I / 2 * (s₂ : ℂ) * (1 + (c₂ : ℂ)) * c₀ := by ring
    | 1 =>
      rw [hwC.2.1, show (![a₀, a₁, 0] : Fin 3 → ℂ) 1 = a₁ from rfl]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      dsimp [u₂, u₁, a₁]
      calc (Real.sqrt 2 : ℂ)⁻¹ * (zb * (z - c₀ * (1 + z) ^ 2 / 4) - (1 - Complex.I) * dot₁) -
            (zb ^ 2 * (z ^ 2 - c₀ * (1 + z) ^ 2 / 4) - (1 - Complex.I) * dot₁) *
              (Real.sqrt 2 : ℂ)⁻¹
          = (Real.sqrt 2 : ℂ)⁻¹ * (z * zb - (z * zb) ^ 2 +
              c₀ * (zb - 1) * ((1 + z) * (zb * (1 + z))) / 4) := by ring
        _ = (Real.sqrt 2 : ℂ)⁻¹ * (1 - 1 ^ 2 +
              c₀ * (zb - 1) * ((1 + z) * (1 + zb)) / 4) := by
              rw [hzzb, show zb * (1 + z) = zb + zb * z by ring,
                show zb * z = z * zb by ring, hzzb]; ring
        _ = (Real.sqrt 2 : ℂ)⁻¹ * (c₀ * (zb - 1) * (2 * (1 + (c₂ : ℂ))) / 4) := by
              rw [hprod_1p]; ring
        _ = c₀ * (1 + (c₂ : ℂ)) * (zb - 1) / (2 * (Real.sqrt 2 : ℂ)) := by ring
    | 2 =>
      rw [hwC.2.2, show (![a₀, a₁, 0] : Fin 3 → ℂ) 2 = 0 from rfl]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      ring

/-- **Deterministic `O(√(4n))` spatial search on `K_n □ Q_2` for all even `n ≥ 10` (`8 ∤ n`)**:
uses walk time `t₀ = 2πk/n ∈ [π/10, π/5]` (`k = if n < 20 then 1 else n / 10`), prepares
`a₀ • e₀ + a₁ • e₁` in 3 steps on `Q_2`, lifts to `K_n □ Q_2`, and runs
`twoDim_reach_of_unitary_bounded` (`ε = 1/2000`) + Stage 2. -/
theorem completeSquareGraph_even_ge10_search {n : ℕ} (hn10 : 10 ≤ n) (_ : n % 2 = 0) :
    ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
      (p : ℝ) ≤ 40000 * Real.sqrt ((4 * n : ℕ) : ℝ) ∧
      ∀ m : Fin n × (Fin 2 × Fin 2),
        let ψ := Matrix.toEuclideanLin
          (altSearchProd ((completeSquareGraph n).lapMatrix ℂ) m θ t)
          (uniformState (Fin n × (Fin 2 × Fin 2)))
        ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  let k : ℕ := if n < 20 then 1 else n / 10
  let t₀ : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hk_bd : 10 * k ≤ n ∧ n ≤ 20 * k := by
    dsimp [k]; split_ifs with hlt
    · omega
    · have hk2 : 2 ≤ n / 10 := by omega
      have hdiv : 10 * (n / 10) ≤ n ∧ n < 10 * (n / 10) + 10 := by omega
      omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht₀_lo : Real.pi / 10 ≤ t₀ := by
    dsimp [t₀]; rw [div_le_div_iff₀ (by norm_num) hn_pos]
    have h20 : (n : ℝ) ≤ 20 * (k : ℝ) := by exact_mod_cast hk_bd.2
    nlinarith [Real.pi_pos]
  have ht₀_hi : t₀ ≤ Real.pi / 5 := by
    dsimp [t₀]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have h10 : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_bd.1
    nlinarith [Real.pi_pos]
  obtain ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩ := squareGraph_eigenbasis_frame
  obtain ⟨θ₀, θ₂, a₀, a₁, ha₀_lo, ha₁_lo, hframe⟩ :=
    squareGraph_even_ge10_prep_frame (w := ![1 / 2, (Real.sqrt 2)⁻¹, 1 / 2])
      rfl rfl rfl ht₀_lo ht₀_hi
  let θ_Q : Fin 3 → ℝ := ![θ₂, -(Real.pi / 2), θ₀]
  let t_Q : Fin 3 → ℝ := ![0, -t₀, t₀]
  have heval := vt_altWalkProd_frame horth hwalk hket θ_Q t_Q
    (fun j ↦ ((![1 / 2, (Real.sqrt 2)⁻¹, 1 / 2] : Fin 3 → ℝ) j : ℂ))
  rw [← hket, hframe] at heval
  let w₀ := a₀ • e 0 + a₁ • e 1
  have hw₀_eq : w₀ = Complex.exp (-Complex.I * (0 : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (squareGraph.lapMatrix ℂ) (0, 0) θ_Q t_Q)
        (ket (0, 0)) := by
    rw [heval, Fin.sum_univ_three]
    rw [show (![a₀, a₁, 0] : Fin 3 → ℂ) 0 = a₀ from rfl,
      show (![a₀, a₁, 0] : Fin 3 → ℂ) 1 = a₁ from rfl,
      show (![a₀, a₁, 0] : Fin 3 → ℂ) 2 = 0 from rfl]
    simp [w₀]
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [hw₀_eq, mul_zero, Complex.exp_zero, one_smul,
      norm_altWalkProd_ket squareGraph_lapMatrix_herm (0, 0) θ_Q t_Q]
  have ha_sum : ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 = 1 := by
    have h := norm_sq_sum_orthonormal horth ![a₀, a₁, 0]
    have hw_sum : (∑ j : Fin 3, ![a₀, a₁, 0] j • e j) = w₀ := by
      rw [Fin.sum_univ_three]
      rw [show (![a₀, a₁, 0] : Fin 3 → ℂ) 0 = a₀ from rfl,
        show (![a₀, a₁, 0] : Fin 3 → ℂ) 1 = a₁ from rfl,
        show (![a₀, a₁, 0] : Fin 3 → ℂ) 2 = 0 from rfl]
      simp [w₀]
    rw [hw_sum, hw₀_norm, one_pow, Fin.sum_univ_three] at h
    rw [show (![a₀, a₁, 0] : Fin 3 → ℂ) 0 = a₀ from rfl,
      show (![a₀, a₁, 0] : Fin 3 → ℂ) 1 = a₁ from rfl,
      show (![a₀, a₁, 0] : Fin 3 → ℂ) 2 = 0 from rfl, norm_zero] at h
    linarith
  have ht_fix : ∀ r : ℝ, (r = 0 ∨ r = -t₀ ∨ r = t₀) →
      Complex.exp (-Complex.I * (r : ℂ) * (n : ℂ)) = 1 := fun r hr ↦ by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases hr with rfl | rfl | rfl
    · simp
    · rw [show -Complex.I * ((-t₀ : ℝ) : ℂ) * (n : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp [t₀]; push_cast; field_simp [hnC],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    · rw [show -Complex.I * (t₀ : ℂ) * (n : ℂ) =
        -((k : ℂ) * (2 * Real.pi * Complex.I)) by
        dsimp [t₀]; push_cast; field_simp [hnC],
        Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  have htQ_fix : ∀ j : Fin 3, Complex.exp (-Complex.I * (t_Q j : ℂ) * (n : ℂ)) = 1 := fun j ↦ by
    match j with
    | 0 => exact ht_fix 0 (Or.inl rfl)
    | 1 => exact ht_fix (-t₀) (Or.inr (Or.inl rfl))
    | 2 => exact ht_fix t₀ (Or.inr (Or.inr rfl))
  have hov_sq : ‖⟪w₀, Matrix.toEuclideanLin
      (walkOp (squareGraph.lapMatrix ℂ) t₀) w₀⟫_ℂ‖ ^ 2 =
      1 - 4 * ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 * Real.sin t₀ ^ 2 := by
    have hinner : ⟪w₀, Matrix.toEuclideanLin
        (walkOp (squareGraph.lapMatrix ℂ) t₀) w₀⟫_ℂ =
        ((‖a₀‖ ^ 2 : ℝ) : ℂ) + ((‖a₁‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (t₀ : ℂ) * 2) := by
      dsimp [w₀]
      rw [map_add, map_smul, map_smul, hwalk 0 t₀, hwalk 1 t₀, inner_add_left,
        inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, horth 0 0, horth 0 1, horth 1 0, horth 1 1,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      have hv0 : ((![0, 2, 4] : Fin 3 → ℤ) 0 : ℂ) = 0 := by norm_num
      have hv1 : ((![0, 2, 4] : Fin 3 → ℤ) 1 : ℂ) = 2 := by norm_num
      have hconj0 : starRingEnd ℂ a₀ * a₀ = ((‖a₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      have hconj1 : starRingEnd ℂ a₁ * a₁ = ((‖a₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hv0, hv1, mul_zero, Complex.exp_zero, one_mul,
        show a₀ * starRingEnd ℂ a₀ +
            a₁ * (Complex.exp (-Complex.I * (t₀ : ℂ) * 2) * starRingEnd ℂ a₁) =
            (starRingEnd ℂ a₀ * a₀) + (starRingEnd ℂ a₁ * a₁) *
              Complex.exp (-Complex.I * (t₀ : ℂ) * 2) by ring,
        hconj0, hconj1]
    rw [hinner, show -Complex.I * (t₀ : ℂ) * 2 = -Complex.I * ((2 * t₀ : ℝ) : ℂ) by push_cast; ring,
      exp_neg_I_real, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (((‖a₀‖ ^ 2 : ℝ) : ℂ) + ((‖a₁‖ ^ 2 : ℝ) : ℂ) *
        ((Real.cos (2 * t₀) : ℂ) - Complex.I * (Real.sin (2 * t₀) : ℂ))).re =
        ‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 * Real.cos (2 * t₀) := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have him : (((‖a₀‖ ^ 2 : ℝ) : ℂ) + ((‖a₁‖ ^ 2 : ℝ) : ℂ) *
        ((Real.cos (2 * t₀) : ℂ) - Complex.I * (Real.sin (2 * t₀) : ℂ))).im =
        -(‖a₁‖ ^ 2 * Real.sin (2 * t₀)) := by
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_sub]
      ring
    have hcs2 : Real.cos (2 * t₀) ^ 2 + Real.sin (2 * t₀) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (2 * t₀)
    have htrig : Real.cos (2 * t₀) = 1 - 2 * Real.sin t₀ ^ 2 := by
      rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq t₀]
    rw [hre, him]
    calc (‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 * Real.cos (2 * t₀)) * (‖a₀‖ ^ 2 + ‖a₁‖ ^ 2 * Real.cos (2 * t₀)) +
          (-(‖a₁‖ ^ 2 * Real.sin (2 * t₀))) * (-(‖a₁‖ ^ 2 * Real.sin (2 * t₀)))
        = (‖a₀‖ ^ 2) ^ 2 + 2 * ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 * Real.cos (2 * t₀) +
          (‖a₁‖ ^ 2) ^ 2 * (Real.cos (2 * t₀) ^ 2 + Real.sin (2 * t₀) ^ 2) := by ring
      _ = (‖a₀‖ ^ 2) ^ 2 + 2 * ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 * (1 - 2 * Real.sin t₀ ^ 2) +
          (‖a₁‖ ^ 2) ^ 2 * 1 := by rw [hcs2, htrig]
      _ = (‖a₀‖ ^ 2 + ‖a₁‖ ^ 2) ^ 2 - 4 * ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 * Real.sin t₀ ^ 2 := by ring
      _ = 1 - 4 * ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 * Real.sin t₀ ^ 2 := by rw [ha_sum, one_pow]
  have hsin_lo : (1 / 5 : ℝ) ≤ Real.sin t₀ := by
    have ht₀_le_pi2 : t₀ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have h1 : 2 / Real.pi * t₀ ≤ Real.sin t₀ :=
      Real.mul_le_sin (by linarith [Real.pi_pos]) ht₀_le_pi2
    have h2 : (1 / 5 : ℝ) ≤ 2 / Real.pi * t₀ := by
      calc (1 / 5 : ℝ) = (2 / Real.pi) * (Real.pi / 10) := by
            field_simp [Real.pi_pos.ne']; ring
        _ ≤ (2 / Real.pi) * t₀ := mul_le_mul_of_nonneg_left ht₀_lo (by positivity)
    linarith
  have hov_lo : (1 / 2000 : ℝ) ≤
      ‖⟪w₀, Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t₀) w₀⟫_ℂ‖ := by
    have hprod_le : 4 * ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 ≤ 1 := by
      nlinarith only [ha_sum, sq_nonneg (‖a₀‖ ^ 2 - ‖a₁‖ ^ 2)]
    have hsin_le_t : Real.sin t₀ ≤ 7 / 10 :=
      le_trans (Real.sin_le (by linarith [Real.pi_pos])) (by linarith [Real.pi_lt_d2])
    have hsin_sq_le : Real.sin t₀ ^ 2 ≤ 49 / 100 := by
      nlinarith only [hsin_lo, hsin_le_t]
    have hsq : (1 / 2000 : ℝ) ^ 2 ≤
        ‖⟪w₀, Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t₀) w₀⟫_ℂ‖ ^ 2 := by
      rw [hov_sq]
      nlinarith only [hprod_le, hsin_sq_le, sq_nonneg (Real.sin t₀)]
    nlinarith only [hsq, norm_nonneg (⟪w₀, Matrix.toEuclideanLin
      (walkOp (squareGraph.lapMatrix ℂ) t₀) w₀⟫_ℂ)]
  have hov_hi :
      ‖⟪w₀, Matrix.toEuclideanLin (walkOp (squareGraph.lapMatrix ℂ) t₀) w₀⟫_ℂ‖ ≤ 1 - 1 / 2000 := by
    have hprod_ge : 9 / 25 ≤ 4 * ‖a₀‖ ^ 2 * ‖a₁‖ ^ 2 := by
      nlinarith only [ha₀_lo, ha₁_lo, ha_sum]
    have hsin_sq : (1 / 25 : ℝ) ≤ Real.sin t₀ ^ 2 := by
      nlinarith only [hsin_lo]
    have hsq : ‖⟪w₀, Matrix.toEuclideanLin
        (walkOp (squareGraph.lapMatrix ℂ) t₀) w₀⟫_ℂ‖ ^ 2 ≤ (1 - 1 / 2000 : ℝ) ^ 2 := by
      rw [hov_sq]
      nlinarith only [hprod_ge, hsin_sq]
    nlinarith only [hsq, norm_nonneg (⟪w₀, Matrix.toEuclideanLin
      (walkOp (squareGraph.lapMatrix ℂ) t₀) w₀⟫_ℂ)]
  obtain ⟨p'', p₂, γ, θ, t, hp''_bd, -, hp₂_bd, hsearch⟩ :=
    completeSquareGraph_lift_2dim_and_stage2 (n := n) (by omega) hsgn horth hwalk hunif htQ_fix
      (idx := 1) (by decide) rfl hw₀_norm hw₀_eq (ε := 1 / 2000) (by norm_num)
      (ht_fix t₀ (Or.inr (Or.inr rfl))) hov_lo hov_hi
  refine ⟨p₂ * (2 * (p'' * (2 * 3 + 1) + 3) + 1) + (p'' * (2 * 3 + 1) + 3), γ, θ, t, ?_, hsearch⟩
  have hp''_le : (p'' : ℝ) ≤ 4000 := by
    have hmin : min (Real.sqrt (2 * (1 / 2000 : ℝ))) (1 / 2000 : ℝ) = 1 / 2000 := by
      apply min_eq_right
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hpi_eq : Real.pi / (2 * (1 / 2000 : ℝ)) + 3 = 1000 * Real.pi + 3 := by ring
    rw [hmin, hpi_eq] at hp''_bd
    linarith [Real.pi_lt_d2]
  have hsq4n : Real.sqrt ((4 * n : ℕ) : ℝ) = 2 * Real.sqrt (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq_ge3 : (3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    linarith
  have h2p2 : 2 * (p₂ : ℝ) + 1 ≤ (5 / 2 : ℝ) * Real.sqrt (n : ℝ) := by exact_mod_cast hp₂_bd
  have hcast : ((p₂ * (2 * (p'' * (2 * 3 + 1) + 3) + 1) + (p'' * (2 * 3 + 1) + 3) : ℕ) : ℝ) =
      (p₂ : ℝ) * (14 * (p'' : ℝ) + 7) + (7 * (p'' : ℝ) + 3) := by push_cast; ring
  rw [hcast, hsq4n]
  have h1 : (p₂ : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt (n : ℝ) := by linarith
  have h2 : 14 * (p'' : ℝ) + 7 ≤ 56007 := by linarith
  have h3 : 7 * (p'' : ℝ) + 3 ≤ 28003 := by linarith
  have hp2_nn : (0 : ℝ) ≤ (p₂ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Universal deterministic `O(√(4n))` spatial search on ALL Complete-Square graphs
`K_n □ Q_2` (`0 < n`)**: covers both odd (`completeSquareGraph_odd_deterministic_search`) and
all even `n ≥ 2` (`n = 2`, `n = 4`, `n = 6`, `8 ∣ n`, and `n ≥ 10` even). -/
theorem completeSquareGraph_deterministic_search :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n →
      ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
        (p : ℝ) ≤ C * Real.sqrt ((4 * n : ℕ) : ℝ) ∧
        ∀ m : Fin n × (Fin 2 × Fin 2),
          let ψ := Matrix.toEuclideanLin
            (altSearchProd ((completeSquareGraph n).lapMatrix ℂ) m θ t)
            (uniformState (Fin n × (Fin 2 × Fin 2)))
          ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  obtain ⟨C_odd, hC_odd_pos, hodd⟩ := completeSquareGraph_odd_deterministic_search
  refine ⟨max C_odd 40000, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun {n} hn ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd_n
  · have hmax : (40000 : ℝ) ≤ max C_odd 40000 := le_max_right _ _
    have hsq_nn : (0 : ℝ) ≤ Real.sqrt ((4 * n : ℕ) : ℝ) := Real.sqrt_nonneg _
    by_cases hn2 : n = 2
    · subst hn2
      obtain ⟨p, γ, θ, t, hp, hs⟩ := completeSquareGraph_two_search
      exact ⟨p, γ, θ, t, le_trans hp (by nlinarith), fun m ↦ by convert hs m⟩
    · by_cases hn4 : n = 4
      · subst hn4
        obtain ⟨p, γ, θ, t, hp, hs⟩ := completeSquareGraph_four_search
        exact ⟨p, γ, θ, t, le_trans hp (mul_le_mul_of_nonneg_right hmax hsq_nn),
          fun m ↦ by convert hs m⟩
      · by_cases hn6 : n = 6
        · subst hn6
          obtain ⟨p, γ, θ, t, hp, hs⟩ := completeSquareGraph_six_search
          exact ⟨p, γ, θ, t, le_trans hp (mul_le_mul_of_nonneg_right hmax hsq_nn), hs⟩
        · by_cases hdvd8 : 8 ∣ n
          · have hn8 : 8 ≤ n := by omega
            obtain ⟨p, γ, θ, t, hp, hs⟩ := completeSquareGraph_div8_search hn8 hdvd8
            exact ⟨p, γ, θ, t, le_trans hp (by nlinarith), hs⟩
          · have hn10 : 10 ≤ n := by omega
            obtain ⟨p, γ, θ, t, hp, hs⟩ := completeSquareGraph_even_ge10_search hn10 heven
            exact ⟨p, γ, θ, t, le_trans hp (mul_le_mul_of_nonneg_right hmax hsq_nn), hs⟩
  · obtain ⟨p, γ, θ, t, hp, hs⟩ := hodd hn hodd_n
    have hmax : C_odd ≤ max C_odd 40000 := le_max_left _ _
    exact ⟨p, γ, θ, t, le_trans hp (mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg _)),
      fun m ↦ by convert hs m⟩

end EvenCompleteSquareGe6

end Papers.arxiv_2307_16133
