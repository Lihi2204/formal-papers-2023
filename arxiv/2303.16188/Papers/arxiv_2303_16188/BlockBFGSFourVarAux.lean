module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.BlockBFGSConvergence

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Auxiliary Four-Variable Recurrence Lemmas for Block BFGS and Block DFP

This module provides the generic four-variable sequence definitions, measurability, $L^2$,
infinite-product Fubini contraction, and coupled sequence recurrence lemmas used by
`BlockBFGSFourVar` to establish Theorem 5.5 of Chengchang Liu, Cheng Chen, and Luo Luo,
*Symmetric Rank-$k$ Methods*,
`arXiv:2303.16188v7`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16188.bqnQ`, `bqnHess`, `bqnDelta`, `bqnLam`, `bqnLseq`, `bqnRseq`, `bqnW`,
  `bqnResW`, `bqnResP`, `bqnPsi`, `bqnPhi`, `bqnV`, `bqnUSeq`: generic block quasi-Newton
  four-variable sequences and residual quantities.
- `Papers.arxiv_2303_16188.bqn_fubini_step`, `bqn_seq_base_bounds`, `bqn_psi_V_succ`,
  `bqn_phi_succ2`, `bqn_U_succ`: infinite-product Fubini integration and recursive sequence
  bounds.

## Source correspondence

- Section 5 (`symmetric-rank-k-preprint.tex`, lines 1152–1167) and Appendix E
  (`symmetric-rank-k-preprint.tex`, lines 1854–1961): Theorem 5.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

/-! ### 1. Auxiliary Elementary, Measurability, `L²`, and Infinite-Product Fubini Lemmas -/

private lemma extend_prefix_ok {α : Type*} {P : α → Prop} {t : ℕ}
    (w : Finset.range t → α) (u : α) (hw : ∀ i, P (w i)) (hu : P u) :
    ∃ U : ℕ → α, (Finset.range t).restrict U = w ∧ U t = u ∧ ∀ s : ℕ, P (U s) := by
  refine ⟨fun s ↦ if hs : s < t then w ⟨s, Finset.mem_range.mpr hs⟩ else u, ?_, ?_, ?_⟩
  · ext ⟨s, hs⟩
    have hlt : s < t := Finset.mem_range.mp hs
    change (if hs' : s < t then w ⟨s, Finset.mem_range.mpr hs'⟩ else u) = w ⟨s, hs⟩
    split_ifs; rfl
  · simp
  · intro s; dsimp only; split_ifs
    · exact hw _
    · exact hu

private lemma exp_neg_two_mul_one_add_sq_le_one {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-2 * x) * (1 + x) ^ 2 ≤ 1 := by
  have h1 : (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
    have he : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    exact (pow_le_pow_left₀ (by linarith) he 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  calc Real.exp (-2 * x) * (1 + x) ^ 2
      ≤ Real.exp (-2 * x) * Real.exp (2 * x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma exp_neg_two_mul_one_add_half_le_one {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-2 * x) * (1 + x / 2) ≤ 1 := by
  have h1 : 1 + x / 2 ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  calc Real.exp (-2 * x) * (1 + x / 2)
      ≤ Real.exp (-2 * x) * Real.exp (2 * x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Measurable functions bounded almost everywhere in `[0, B]` on a probability space are
Bochner integrable. -/
theorem integrable_of_ae_bdd_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (B : ℝ) (hg : Measurable g)
    (hB : ∀ᵐ ω ∂μ, 0 ≤ g ω ∧ g ω ≤ B) : Integrable g μ := by
  refine (integrable_const B).mono' hg.aestronglyMeasurable ?_
  filter_upwards [hB] with ω ⟨h0, h1⟩
  rwa [Real.norm_of_nonneg h0]

/-- Constant scalar multiples preserve square integrability. -/
theorem integrable_const_mul_sq_bqn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (c : ℝ) (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) :
    Integrable (fun ω ↦ (c * X ω) ^ 2) μ :=
  (hX2.const_mul (c ^ 2)).congr (ae_of_all _ fun ω ↦ by dsimp only; ring)

/-- Pulling a nonnegative scalar factor out of an `L²` norm. -/
theorem sqrt_integral_const_mul_sq_bqn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    √(∫ ω, (c * X ω) ^ 2 ∂μ) = c * √(∫ ω, X ω ^ 2 ∂μ) := by
  rw [show (fun ω ↦ (c * X ω) ^ 2) = fun ω ↦ c ^ 2 * X ω ^ 2 from funext fun _ ↦ by ring,
    integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Sums of square-integrable measurable functions are square integrable. -/
theorem integrable_add_sq_bqn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → ℝ} (hX : Measurable X) (hZ : Measurable Z)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ) :
    Integrable (fun ω ↦ (X ω + Z ω) ^ 2) μ := by
  have hXZ := integrable_mul_of_sq_bqn hX hZ hX2 hZ2
  exact ((hX2.add (hXZ.const_mul 2)).add hZ2).congr
    (ae_of_all _ fun ω ↦ by dsimp only [Pi.add_apply]; ring)

private lemma measurable_matrix_transpose_bqn {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {V : Ω → Matrix (Fin m) (Fin n) ℝ} (hV : Measurable V) :
    Measurable (fun ω ↦ (V ω)ᵀ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (Matrix.measurable_apply (i := j) (j := i)).comp hV

/-- Measurability of the `A`-weighted norm of `(A⁻¹ - G⁻¹) g`. -/
theorem measurable_whitenedInv_res {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {A G : Ω → Matrix (Fin d) (Fin d) ℝ} {g : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hG : Measurable G) (hg : Measurable g) :
    Measurable (fun ω ↦
      weightedNorm (A ω) (toEuclideanCLM (𝕜 := ℝ) ((A ω)⁻¹ - (G ω)⁻¹) (g ω))) :=
  measurable_weightedNorm_comp hA (measurable_toEuclideanCLM_apply
    ((TauCeti.measurable_matrix_inv.comp hA).sub (TauCeti.measurable_matrix_inv.comp hG)) hg)

private lemma measurable_whitenedProj_res {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ}
    {g : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hV : Measurable V) (hg : Measurable g) :
    Measurable (fun ω ↦ weightedNorm (A ω) (toEuclideanCLM (𝕜 := ℝ)
      ((A ω)⁻¹ - V ω * ((V ω)ᵀ * A ω * V ω)⁻¹ * (V ω)ᵀ) (g ω))) := by
  have hVt := measurable_matrix_transpose_bqn hV
  have hVtA := TauCeti.measurable_matrix_mul.comp (hVt.prodMk hA)
  have hgram := TauCeti.measurable_matrix_mul.comp (hVtA.prodMk hV)
  have hVinv := TauCeti.measurable_matrix_mul.comp
    (hV.prodMk (TauCeti.measurable_matrix_inv.comp hgram))
  have hproj := TauCeti.measurable_matrix_mul.comp (hVinv.prodMk hVt)
  exact measurable_weightedNorm_comp hA (measurable_toEuclideanCLM_apply
    ((TauCeti.measurable_matrix_inv.comp hA).sub hproj) hg)

/-- One-step infinite-product Fubini conditioning bound on `stdGaussianSeqMeasure`. -/
theorem bqn_fubini_step {d k : ℕ} (hkd : k ≤ d) (m : ℕ)
    {Φ : (Finset.range m → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ → ℝ}
    {g rhs : (ℕ → Matrix (Fin d) (Fin k) ℝ) → ℝ} {B : ℝ}
    (hΦ_meas : Measurable Φ) (hB_nn : 0 ≤ B)
    (hΦ_eval : ∀ U, Φ ((Finset.range m).restrict U, U m) = g U)
    (hg_bdd : ∀ U, (∀ s, IsUnit ((U s)ᵀ * U s)) → 0 ≤ g U ∧ g U ≤ B)
    (hrhs_int : Integrable rhs (stdGaussianSeqMeasure d k))
    (hinner : ∀ U, (∀ s, IsUnit ((U s)ᵀ * U s)) →
      ∫ u, Φ ((Finset.range m).restrict U, u) ∂(stdGaussianMatrix d k) ≤ rhs U) :
    Integrable g (stdGaussianSeqMeasure d k) ∧
      ∫ U, g U ∂(stdGaussianSeqMeasure d k) ≤ ∫ U, rhs U ∂(stdGaussianSeqMeasure d k) := by
  have hΦ_bdd : ∀ w u, (∀ i, IsUnit ((w i)ᵀ * w i)) → IsUnit (uᵀ * u) →
      0 ≤ Φ (w, u) ∧ Φ (w, u) ≤ B := fun w u hw hu ↦ by
    obtain ⟨U, hres, hUt, hU⟩ :=
      extend_prefix_ok (P := fun V : Matrix (Fin d) (Fin k) ℝ ↦ IsUnit (Vᵀ * V)) w u hw hu
    rw [← hres, ← hUt, hΦ_eval U]
    exact hg_bdd U hU
  obtain ⟨hInt_lhs, hInt_rhs, hEq⟩ := integral_restrict_eval_infinitePi_ae
    (stdGaussianMatrix d k) m hΦ_meas (ae_isUnit_transpose_mul_stdGaussianMatrix hkd) hB_nn hΦ_bdd
  rw [← stdGaussianSeqMeasure_def] at hInt_lhs hInt_rhs hEq
  have hgf : g = fun U ↦ Φ ((Finset.range m).restrict U, U m) :=
    funext fun U ↦ (hΦ_eval U).symm
  rw [hgf]
  refine ⟨hInt_lhs, hEq.trans_le (integral_mono_ae hInt_rhs hrhs_int ?_)⟩
  exact (ae_forall_stdGaussianSeq hkd).mono fun U hU ↦ hinner U hU

/-- Exponential upper bound for nonnegative sequences satisfying geometric-increment growth. -/
theorem geom_exp_bound {a ρ : ℝ} {U_seq : ℕ → ℝ} (ha : 0 ≤ a)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hU_nn : ∀ n, 0 ≤ U_seq n)
    (hstep : ∀ n, U_seq (n + 1) ≤ (1 + a * ρ ^ (n + 1)) * U_seq n) (n : ℕ) :
    U_seq n ≤ U_seq 0 * Real.exp (a * ρ / (1 - ρ)) := by
  have hind : ∀ m, U_seq m ≤ U_seq 0 * Real.exp (∑ j ∈ Finset.range m, a * ρ ^ (j + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hexp : 1 + a * ρ ^ (m + 1) ≤ Real.exp (a * ρ ^ (m + 1)) := by
        linarith [Real.add_one_le_exp (a * ρ ^ (m + 1))]
      calc U_seq (m + 1)
          ≤ (1 + a * ρ ^ (m + 1)) * U_seq m := hstep m
        _ ≤ Real.exp (a * ρ ^ (m + 1)) *
              (U_seq 0 * Real.exp (∑ j ∈ Finset.range m, a * ρ ^ (j + 1))) :=
            mul_le_mul hexp ih (hU_nn m) (Real.exp_nonneg _)
        _ = U_seq 0 * Real.exp (∑ j ∈ Finset.range (m + 1), a * ρ ^ (j + 1)) := by
            rw [Finset.sum_range_succ, Real.exp_add]; ring
  have hsum : ∑ j ∈ Finset.range n, a * ρ ^ (j + 1) ≤ a * ρ / (1 - ρ) := by
    have hfac : ∑ j ∈ Finset.range n, a * ρ ^ (j + 1) =
        (a * ρ) * ∑ j ∈ Finset.range n, ρ ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hfac, geom_sum_eq hρ1.ne]
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hgeo : (ρ ^ n - 1) / (ρ - 1) ≤ 1 / (1 - ρ) := by
      rw [show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0.le n]) h1m.le
    calc (a * ρ) * ((ρ ^ n - 1) / (ρ - 1))
        ≤ (a * ρ) * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hgeo (mul_nonneg ha hρ0.le)
      _ = a * ρ / (1 - ρ) := by ring
  exact (hind n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (hU_nn 0))

/-! ### 2. Generic Four-Variable Proof for Block Quasi-Newton Updates -/

section GenericFourVar

section BqnDefs

/-- Per-step contraction base `q = 1 - k / (d * condNumber L μ)` for randomized block updates. -/
def bqnQ (d k : ℕ) (L μ : ℝ) : ℝ :=
  1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)

/-- Definitional equation for `bqnQ`. -/
theorem bqnQ_def (d k : ℕ) (L μ : ℝ) :
    bqnQ d k L μ = 1 - (k : ℝ) / ((d : ℝ) * condNumber L μ) := by rw [bqnQ]

variable {d k : ℕ}
  (upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
    Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ)
  (f : EuclideanSpace ℝ (Fin d) → ℝ) (L μ M : ℝ)
  (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ)

/-- Hessian at step `s` along a generic block quasi-Newton trajectory `bqnState`. -/
def bqnHess (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix f (bqnState upd f M x₀ G₀ U s).1

/-- Definitional equation for `bqnHess`. -/
theorem bqnHess_def (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnHess upd f M x₀ G₀ s U = hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 := by rw [bqnHess]

/-- BFGS measure `σ_{H_s}(G_s)` at step `s` along `bqnState`. -/
def bqnDelta (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  bfgsMeasure (bqnHess upd f M x₀ G₀ s U) (bqnState upd f M x₀ G₀ U s).2

/-- Definitional equation for `bqnDelta`. -/
theorem bqnDelta_def (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnDelta upd f M x₀ G₀ s U =
      bfgsMeasure (bqnHess upd f M x₀ G₀ s U) (bqnState upd f M x₀ G₀ U s).2 := by rw [bqnDelta]

/-- Newton decrement `λ(x_s)` at step `s` along `bqnState`. -/
def bqnLam (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  newtonDecrement f (bqnState upd f M x₀ G₀ U s).1

/-- Definitional equation for `bqnLam`. -/
theorem bqnLam_def (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnLam upd f M x₀ G₀ s U = newtonDecrement f (bqnState upd f M x₀ G₀ U s).1 := by rw [bqnLam]

/-- Scaled Newton decrement `M * λ(x_s)` at step `s` along `bqnState`. -/
def bqnLseq (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  M * bqnLam upd f M x₀ G₀ s U

/-- Definitional equation for `bqnLseq`. -/
theorem bqnLseq_def (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnLseq upd f M x₀ G₀ s U = M * bqnLam upd f M x₀ G₀ s U := by rw [bqnLseq]

/-- Scaled local step length `M * ‖x_{s+1} - x_s‖_{x_s}` at step `s`. -/
def bqnRseq (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  M * localNorm f (bqnState upd f M x₀ G₀ U s).1
    ((bqnState upd f M x₀ G₀ U (s + 1)).1 - (bqnState upd f M x₀ G₀ U s).1)

/-- Definitional equation for `bqnRseq`. -/
theorem bqnRseq_def (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnRseq upd f M x₀ G₀ s U =
      M * localNorm f (bqnState upd f M x₀ G₀ U s).1
        ((bqnState upd f M x₀ G₀ U (s + 1)).1 - (bqnState upd f M x₀ G₀ U s).1) := by rw [bqnRseq]

/-- Exponential pathwise weight `exp (-2 ∑_{j < s} r_j)` at step `s`. -/
def bqnW (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  Real.exp (-2 * ∑ j ∈ Finset.range s, bqnRseq upd f M x₀ G₀ j U)

/-- Definitional equation for `bqnW`. -/
theorem bqnW_def (s : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnW upd f M x₀ G₀ s U =
      Real.exp (-2 * ∑ j ∈ Finset.range s, bqnRseq upd f M x₀ G₀ j U) := by rw [bqnW]

/-- Whitened inverse residual norm `‖(H_{n+1}⁻¹ - G_{n+1}⁻¹) ∇f(x_{n+1})‖_{H_{n+1}}`. -/
def bqnResW (n : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  weightedNorm (bqnHess upd f M x₀ G₀ (n + 1) U)
    (toEuclideanCLM (𝕜 := ℝ)
      ((bqnHess upd f M x₀ G₀ (n + 1) U)⁻¹ - (bqnState upd f M x₀ G₀ U (n + 1)).2⁻¹)
      (gradient f (bqnState upd f M x₀ G₀ U (n + 1)).1))

/-- Definitional equation for `bqnResW`. -/
theorem bqnResW_def (n : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnResW upd f M x₀ G₀ n U =
      weightedNorm (bqnHess upd f M x₀ G₀ (n + 1) U)
        (toEuclideanCLM (𝕜 := ℝ)
          ((bqnHess upd f M x₀ G₀ (n + 1) U)⁻¹ - (bqnState upd f M x₀ G₀ U (n + 1)).2⁻¹)
          (gradient f (bqnState upd f M x₀ G₀ U (n + 1)).1)) := by rw [bqnResW]

/-- Whitened projection residual norm along `U n`. -/
def bqnResP (n : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  weightedNorm (bqnHess upd f M x₀ G₀ (n + 1) U)
    (toEuclideanCLM (𝕜 := ℝ)
      ((bqnHess upd f M x₀ G₀ (n + 1) U)⁻¹ -
        U n * ((U n)ᵀ * bqnHess upd f M x₀ G₀ (n + 1) U * U n)⁻¹ * (U n)ᵀ)
      (gradient f (bqnState upd f M x₀ G₀ U (n + 1)).1))

/-- Definitional equation for `bqnResP`. -/
theorem bqnResP_def (n : ℕ) (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    bqnResP upd f M x₀ G₀ n U =
      weightedNorm (bqnHess upd f M x₀ G₀ (n + 1) U)
        (toEuclideanCLM (𝕜 := ℝ)
          ((bqnHess upd f M x₀ G₀ (n + 1) U)⁻¹ -
            U n * ((U n)ᵀ * bqnHess upd f M x₀ G₀ (n + 1) U * U n)⁻¹ * (U n)ᵀ)
          (gradient f (bqnState upd f M x₀ G₀ U (n + 1)).1)) := by rw [bqnResP]

/-- First scalar recurrence variable `Ψ_m`. -/
def bqnPsi (m : ℕ) : ℝ :=
  (∫ U, bqnW upd f M x₀ G₀ m U *
      (bqnDelta upd f M x₀ G₀ m U + 2 * (d : ℝ) * bqnLseq upd f M x₀ G₀ m U)
    ∂(stdGaussianSeqMeasure d k)) / (bqnQ d k L μ) ^ m

/-- Definitional equation for `bqnPsi`. -/
theorem bqnPsi_def (m : ℕ) :
    bqnPsi upd f L μ M x₀ G₀ m =
      (∫ U, bqnW upd f M x₀ G₀ m U *
          (bqnDelta upd f M x₀ G₀ m U + 2 * (d : ℝ) * bqnLseq upd f M x₀ G₀ m U)
        ∂(stdGaussianSeqMeasure d k)) / (bqnQ d k L μ) ^ m := by rw [bqnPsi]

/-- Second scalar recurrence variable `Φ_m`. -/
def bqnPhi (m : ℕ) : ℝ :=
  (∫ U, bqnW upd f M x₀ G₀ (m + 1) U * bqnLseq upd f M x₀ G₀ (m + 1) U
    ∂(stdGaussianSeqMeasure d k)) / (bqnQ d k L μ) ^ (m + 1)

/-- Definitional equation for `bqnPhi`. -/
theorem bqnPhi_def (m : ℕ) :
    bqnPhi upd f L μ M x₀ G₀ m =
      (∫ U, bqnW upd f M x₀ G₀ (m + 1) U * bqnLseq upd f M x₀ G₀ (m + 1) U
        ∂(stdGaussianSeqMeasure d k)) / (bqnQ d k L μ) ^ (m + 1) := by rw [bqnPhi]

/-- Third scalar recurrence variable `V_m`. -/
def bqnV (m : ℕ) : ℝ :=
  √(∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * bqnDelta upd f M x₀ G₀ (m + 1) U) ^ 2
    ∂(stdGaussianSeqMeasure d k)) / (√(bqnQ d k L μ)) ^ (m + 1)

/-- Definitional equation for `bqnV`. -/
theorem bqnV_def (m : ℕ) :
    bqnV upd f L μ M x₀ G₀ m =
      √(∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * bqnDelta upd f M x₀ G₀ (m + 1) U) ^ 2
        ∂(stdGaussianSeqMeasure d k)) / (√(bqnQ d k L μ)) ^ (m + 1) := by rw [bqnV]

/-- Fourth scalar recurrence variable `U_m`. -/
def bqnUSeq (m : ℕ) : ℝ :=
  √(∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * bqnLseq upd f M x₀ G₀ (m + 1) U) ^ 2
    ∂(stdGaussianSeqMeasure d k)) / (√(bqnQ d k L μ)) ^ (m + 1)

/-- Definitional equation for `bqnUSeq`. -/
theorem bqnUSeq_def (m : ℕ) :
    bqnUSeq upd f L μ M x₀ G₀ m =
      √(∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * bqnLseq upd f M x₀ G₀ (m + 1) U) ^ 2
        ∂(stdGaussianSeqMeasure d k)) / (√(bqnQ d k L μ)) ^ (m + 1) := by rw [bqnUSeq]

end BqnDefs

/-- Prefix measurability of `(x_{m+1}, H_{m+1}, \tilde{G}_m, W_{m+1})` for `bqnState`. -/
theorem bqn_prefix_meas_tuple {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd_meas : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V →
      Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    let P := (Finset.range m → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ
    let x1 : P → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ qnNextPoint f (bqnPrefixState upd f M x₀ G₀ m p.1).1
        (bqnPrefixState upd f M x₀ G₀ m p.1).2
    Measurable x1 ∧
      Measurable (fun p : P ↦ hessianMatrix f (x1 p)) ∧
      Measurable (fun p : P ↦ qnScaledEst f M (bqnPrefixState upd f M x₀ G₀ m p.1).1
        (bqnPrefixState upd f M x₀ G₀ m p.1).2) ∧
      Measurable (fun p : P ↦ Real.exp (-2 * bqnPrefixStepSum upd f M x₀ G₀ m p.1)) := by
  intro P x1
  have hpm : Measurable fun p : P ↦ bqnPrefixState upd f M x₀ G₀ m p.1 :=
    (measurable_bqnPrefixState hupd_meas f M x₀ G₀ m).comp measurable_fst
  have hx1 : Measurable x1 := measurable_qnNextPoint_bqn (f := f) hpm.fst hpm.snd
  exact ⟨hx1, (measurable_hessianMatrix_bqn f).comp hx1,
    measurable_qnScaledEst_bqn (f := f) (M := M) hpm.fst hpm.snd,
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_bqnPrefixStepSum hupd_meas f M x₀ G₀ m).comp measurable_fst))⟩

/-- Pathwise bounds on weights, BFGS measures, step lengths, and whitened residuals. -/
theorem bqn_pathwise_step_props {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd_loewner : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
      A.PosDef → G.PosDef → 1 ≤ η → A ≤ G → G ≤ η • A → IsUnit (Vᵀ * V) →
      A ≤ upd G A V ∧ upd G A V ≤ η • A)
    (hupd_secant : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
      A.PosDef → G.PosDef → IsUnit (Vᵀ * V) → upd G A V * V = A * V)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hd : 2 ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    {U : ℕ → Matrix (Fin d) (Fin k) ℝ} (hU : ∀ s, IsUnit ((U s)ᵀ * U s))
    (hlin : ∀ s : ℕ, hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ≤
      (bqnState upd f M x₀ G₀ U s).2 ∧
      (bqnState upd f M x₀ G₀ U s).2 ≤
        (3 * η₀ / 2) • hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ∧
      newtonDecrement f (bqnState upd f M x₀ G₀ U s).1 ≤
        (1 - 1 / (2 * η₀)) ^ s * newtonDecrement f x₀) (s : ℕ) :
    let G_tilde := qnScaledEst f M
      (bqnState upd f M x₀ G₀ U s).1 (bqnState upd f M x₀ G₀ U s).2
    (0 < bqnW upd f M x₀ G₀ s U ∧ bqnW upd f M x₀ G₀ s U ≤ 1 ∧
      1 / bqnW upd f M x₀ G₀ s U ≤ bfgsWInv d η₀ ∧
      bqnW upd f M x₀ G₀ (s + 1) U =
        Real.exp (-2 * bqnRseq upd f M x₀ G₀ s U) * bqnW upd f M x₀ G₀ s U ∧
      bqnW upd f M x₀ G₀ (s + 1) U ≤ bqnW upd f M x₀ G₀ s U ∧
      bqnW upd f M x₀ G₀ (s + 1) U * (1 + bqnRseq upd f M x₀ G₀ s U) ^ 2 ≤
        bqnW upd f M x₀ G₀ s U ∧
      bqnW upd f M x₀ G₀ (s + 1) U * (1 + bqnRseq upd f M x₀ G₀ s U / 2) ≤
        bqnW upd f M x₀ G₀ s U) ∧
    (0 ≤ bqnDelta upd f M x₀ G₀ s U ∧
      bqnDelta upd f M x₀ G₀ s U ≤ (d : ℝ) * (3 * η₀ / 2 - 1) ∧
      0 ≤ bqnRseq upd f M x₀ G₀ s U ∧
      bqnRseq upd f M x₀ G₀ s U ≤ bqnLseq upd f M x₀ G₀ s U ∧
      bqnLseq upd f M x₀ G₀ s U ≤ bfgsL0 d η₀ * bfgsRho d η₀ ^ s) ∧
    (bqnHess upd f M x₀ G₀ (s + 1) U ≤ G_tilde ∧
      0 ≤ bfgsMeasure (bqnHess upd f M x₀ G₀ (s + 1) U) G_tilde ∧
      bqnW upd f M x₀ G₀ (s + 1) U * bfgsMeasure (bqnHess upd f M x₀ G₀ (s + 1) U) G_tilde ≤
        bqnW upd f M x₀ G₀ s U *
          (bqnDelta upd f M x₀ G₀ s U + 2 * (d : ℝ) * bqnLseq upd f M x₀ G₀ s U)) ∧
    (bqnResW upd f M x₀ G₀ s U ≤ bqnLam upd f M x₀ G₀ (s + 1) U ∧
      bqnResP upd f M x₀ G₀ s U ≤ bqnLam upd f M x₀ G₀ (s + 1) U ∧
      bqnResW upd f M x₀ G₀ s U ≤
        bqnDelta upd f M x₀ G₀ (s + 1) U * bqnResP upd f M x₀ G₀ s U) := by
  intro G_tilde
  let st := bqnState upd f M x₀ G₀ U
  let H := fun j ↦ hessianMatrix f (st j).1
  let δ := fun j ↦ bfgsMeasure (H j) (st j).2
  let Lseq := fun j ↦ M * newtonDecrement f (st j).1
  let Rseq := fun j ↦ M * localNorm f (st j).1 ((st (j + 1)).1 - (st j).1)
  let W := fun j ↦ Real.exp (-2 * ∑ i ∈ Finset.range j, Rseq i)
  have hf := hL.differentiable
  have hst1 : ∀ j, (st (j + 1)).1 = qnNextPoint f (st j).1 (st j).2 :=
    fun j ↦ bqnState_succ_fst upd f M x₀ G₀ U j
  have hst2 : ∀ j, (st (j + 1)).2 = upd (qnScaledEst f M (st j).1 (st j).2) (H (j + 1)) (U j) :=
    fun j ↦ bqnState_succ_snd upd f M x₀ G₀ U j
  have hW_rho := bqn_pathwise_W_rho_bounds hupd_loewner h2f hL hμ hSC hd hη₀ hinit hG₀_lo
    hG₀_hi hU hlin
  have hR_nn : ∀ j, 0 ≤ Rseq j := fun j ↦ mul_nonneg hSC.nonneg (localNorm_nonneg f _ _)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range s, Rseq i := Finset.sum_nonneg fun i _ ↦ hR_nn i
  have hW_pos : 0 < W s := Real.exp_pos _
  have hW_le1 : W s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hWinv : 1 / W s ≤ bfgsWInv d η₀ := by
    rw [one_div, show (W s)⁻¹ = Real.exp (2 * ∑ i ∈ Finset.range s, Rseq i) by
      dsimp only [W]; rw [← Real.exp_neg]; congr 1; ring]
    exact (hW_rho s s).1
  have hW_succ : W (s + 1) = Real.exp (-2 * Rseq s) * W s := by
    dsimp only [W]; rw [Finset.sum_range_succ, mul_add, Real.exp_add, mul_comm]
  have hW_anti : W (s + 1) ≤ W s := by
    rw [hW_succ]
    exact mul_le_of_le_one_left hW_pos.le (Real.exp_le_one_iff.mpr (by linarith [hR_nn s]))
  have hW_sq : W (s + 1) * (1 + Rseq s) ^ 2 ≤ W s := by
    rw [hW_succ, show Real.exp (-2 * Rseq s) * W s * (1 + Rseq s) ^ 2 =
      W s * (Real.exp (-2 * Rseq s) * (1 + Rseq s) ^ 2) by ring]
    exact mul_le_of_le_one_right hW_pos.le (exp_neg_two_mul_one_add_sq_le_one (hR_nn s))
  have hW_half : W (s + 1) * (1 + Rseq s / 2) ≤ W s := by
    rw [hW_succ, show Real.exp (-2 * Rseq s) * W s * (1 + Rseq s / 2) =
      W s * (Real.exp (-2 * Rseq s) * (1 + Rseq s / 2)) by ring]
    exact mul_le_of_le_one_right hW_pos.le (exp_neg_two_mul_one_add_half_le_one (hR_nn s))
  have hH_pd : ∀ j, (H j).PosDef := fun j ↦ posDef_hessianMatrix hf hμ (h2f (st j).1)
  have hδ_nn : 0 ≤ δ s := bfgsMeasure_nonneg (hH_pd s) (hlin s).1
  have hδ_hi : δ s ≤ (d : ℝ) * (3 * η₀ / 2 - 1) :=
    bfgsMeasure_le_card_mul_sub_one (hH_pd s) (hlin s).2.1
  have hR_le_L : Rseq s ≤ Lseq s := by
    have hq := (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlin s).1).2.1
    rw [← hst1 s] at hq
    exact mul_le_mul_of_nonneg_left hq hSC.nonneg
  have hL_le : Lseq s ≤ bfgsL0 d η₀ * bfgsRho d η₀ ^ s := (hW_rho s s).2
  have hsc := strong_selfConcordant_bfgs_bounds hf h2f hμ hSC (by linarith) (hlin s).1
    (hlin s).2.1 (x_plus := (st (s + 1)).1)
  have hr_comm : localNorm f (st s).1 ((st s).1 - (st (s + 1)).1) =
      localNorm f (st s).1 ((st (s + 1)).1 - (st s).1) := localNorm_sub_comm f _ _ _
  have hGt_eq : G_tilde =
      (1 + M * localNorm f (st s).1 ((st s).1 - (st (s + 1)).1)) • (st s).2 := by
    dsimp only [G_tilde]; rw [qnScaledEst_def, hr_comm, ← hst1 s]
  have hGt_lo : H (s + 1) ≤ G_tilde := by rw [hGt_eq]; exact hsc.1.1
  have hGt_sig_nn : 0 ≤ bfgsMeasure (H (s + 1)) G_tilde := bfgsMeasure_nonneg (hH_pd (s + 1)) hGt_lo
  have hGt_sig_le : W (s + 1) * bfgsMeasure (H (s + 1)) G_tilde ≤
      W s * (δ s + 2 * (d : ℝ) * Lseq s) := by
    have h1 : bfgsMeasure (H (s + 1)) G_tilde ≤
        (1 + Rseq s) ^ 2 * (δ s + 2 * (d : ℝ) * Rseq s) := by
      rw [hGt_eq, hr_comm]
      have h2 := hsc.2
      rw [hr_comm] at h2
      simpa only [H, δ, Rseq, st, mul_assoc] using h2
    have h2 : δ s + 2 * (d : ℝ) * Rseq s ≤ δ s + 2 * (d : ℝ) * Lseq s :=
      add_le_add_right (mul_le_mul_of_nonneg_left hR_le_L (by positivity)) _
    have h3 : 0 ≤ δ s + 2 * (d : ℝ) * Lseq s :=
      add_nonneg hδ_nn
        (mul_nonneg (by positivity) (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)))
    calc W (s + 1) * bfgsMeasure (H (s + 1)) G_tilde
        ≤ W (s + 1) * ((1 + Rseq s) ^ 2 * (δ s + 2 * (d : ℝ) * Lseq s)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
            (Real.exp_nonneg _)
      _ = (W (s + 1) * (1 + Rseq s) ^ 2) * (δ s + 2 * (d : ℝ) * Lseq s) := by ring
      _ ≤ W s * (δ s + 2 * (d : ℝ) * Lseq s) := mul_le_mul_of_nonneg_right hW_sq h3
  have hGt_pd : G_tilde.PosDef := by
    simpa only [add_sub_cancel] using (hH_pd (s + 1)).add_posSemidef (Matrix.le_iff.mp hGt_lo)
  have hsec : (st (s + 1)).2 * U s = H (s + 1) * U s := by
    rw [hst2 s]
    exact hupd_secant (hH_pd (s + 1)) hGt_pd (hU s)
  let S1 := CFC.sqrt (H (s + 1))
  let v1 := toEuclideanCLM (𝕜 := ℝ) (S1 * (H (s + 1))⁻¹) (gradient f (st (s + 1)).1)
  have hv1_norm : ‖v1‖ = newtonDecrement f (st (s + 1)).1 :=
    (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlin (s + 1)).1).1
  have hproj_le : ‖toEuclideanCLM (𝕜 := ℝ)
      (1 - (S1 * U s) * ((S1 * U s)ᵀ * (S1 * U s))⁻¹ * (S1 * U s)ᵀ) v1‖ ≤
      newtonDecrement f (st (s + 1)).1 := by
    rw [← hv1_norm]
    exact (ContinuousLinearMap.le_opNorm _ v1).trans
      ((mul_le_mul_of_nonneg_right
        (opNorm_toEuclideanCLM_one_sub_whitenedProj_le_one (hH_pd (s + 1)) (hU s))
        (norm_nonneg v1)).trans_eq (one_mul _))
  obtain ⟨hW_le_P, hW_le_δP⟩ := norm_one_sub_whitenedInv_le_proj (hH_pd (s + 1))
    (hlin (s + 1)).1 hsec v1
  have hrewW := norm_one_sub_whitenedInv_eq_weightedNorm (hH_pd (s + 1))
    (G := (st (s + 1)).2) (gradient f (st (s + 1)).1)
  have hrewP := norm_one_sub_whitenedProj_eq_weightedNorm (hH_pd (s + 1))
    (U s) (gradient f (st (s + 1)).1)
  dsimp only at hW_le_P hW_le_δP hrewW hrewP
  dsimp only [bqnW, bqnRseq, bqnDelta, bqnLseq, bqnHess, bqnResW, bqnResP, bqnLam]
  refine ⟨⟨hW_pos, hW_le1, hWinv, hW_succ, hW_anti, hW_sq, hW_half⟩,
    ⟨hδ_nn, hδ_hi, hR_nn s, hR_le_L, hL_le⟩, ⟨hGt_lo, hGt_sig_nn, hGt_sig_le⟩,
    ⟨hrewW.symm.trans_le (hW_le_P.trans hproj_le), hrewP.symm.trans_le hproj_le,
      hrewW.symm.trans_le (hW_le_δP.trans_eq (by rw [hrewP]))⟩⟩

/-- Positivity and identity relations for the block quasi-Newton recurrence parameters. -/
theorem bqn_params_bounds {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ η₀ : ℝ}
    (hL : IsLSmooth f L) (hμ : IsMuStronglyConvex f μ)
    (hd : 2 ≤ d) (hk_lt : k < d) (hη₀ : 1 ≤ η₀) :
    μ ≤ L ∧ 0 < bqnQ d k L μ ∧ 0 < √(bqnQ d k L μ) ∧
      √(bqnQ d k L μ) ^ 2 = bqnQ d k L μ ∧
      0 ≤ whitenedProjL2Coeff d k L μ ∧
      0 ≤ whitenedProjL2Coeff d k L μ / √(bqnQ d k L μ) ∧
      √(bqnQ d k L μ) * whitenedProjL2Coeff d k L μ =
        bqnQ d k L μ * (whitenedProjL2Coeff d k L μ / √(bqnQ d k L μ)) ∧
      1 ≤ bfgsWInv d η₀ ∧ 0 < bfgsRho d η₀ ∧ bfgsRho d η₀ < 1 ∧ 0 < bfgsL0 d η₀ := by
  have hd_pos : 0 < d := by omega
  obtain ⟨hμL, hϰ_ge⟩ := one_le_condNumber hd_pos hL hμ
  have hq_pos : 0 < bqnQ d k L μ := by
    have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hkd_r : (k : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hk_lt
    have hden_pos : 0 < (d : ℝ) * condNumber L μ := by positivity
    have hfrac_lt : (k : ℝ) / ((d : ℝ) * condNumber L μ) < 1 :=
      (div_lt_one hden_pos).mpr (by nlinarith)
    dsimp only [bqnQ]; linarith
  have hsq_pos : 0 < √(bqnQ d k L μ) := Real.sqrt_pos.mpr hq_pos
  have hsq_sq : √(bqnQ d k L μ) ^ 2 = bqnQ d k L μ := Real.sq_sqrt hq_pos.le
  have hcL2_nn : 0 ≤ whitenedProjL2Coeff d k L μ :=
    whitenedProjL2Coeff_nonneg d k hμ.pos hμL
  have hsq_cL2 : √(bqnQ d k L μ) * whitenedProjL2Coeff d k L μ =
      bqnQ d k L μ * (whitenedProjL2Coeff d k L μ / √(bqnQ d k L μ)) := by
    rw [mul_div_assoc', eq_div_iff hsq_pos.ne',
      show √(bqnQ d k L μ) * whitenedProjL2Coeff d k L μ * √(bqnQ d k L μ) =
        √(bqnQ d k L μ) ^ 2 * whitenedProjL2Coeff d k L μ by ring,
      hsq_sq, mul_comm]
  exact ⟨hμL, hq_pos, hsq_pos, hsq_sq, hcL2_nn, div_nonneg hcL2_nn hsq_pos.le, hsq_cL2,
    bfgsWInv_ge_one hd hη₀, bfgsRho_pos hd hη₀, bfgsRho_lt_one hη₀, bfgsL0_pos hd hη₀⟩

/-- Joint measurability of all `bqn*` sequences on the infinite Gaussian trajectory space. -/
theorem bqn_seq_meas {d k : ℕ}
    {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hupd_meas : ∀ {Ω : Type} [MeasurableSpace Ω]
      {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
      Measurable G → Measurable A → Measurable V →
      Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ : Matrix (Fin d) (Fin d) ℝ) :
    (∀ s, Measurable (fun U ↦ bqnState upd f M x₀ G₀ U s)) ∧
      (∀ s, Measurable (bqnHess upd f M x₀ G₀ s)) ∧
      (∀ s, Measurable (bqnDelta upd f M x₀ G₀ s)) ∧
      (∀ s, Measurable (bqnLam upd f M x₀ G₀ s)) ∧
      (∀ s, Measurable (bqnLseq upd f M x₀ G₀ s)) ∧
      (∀ s, Measurable (bqnRseq upd f M x₀ G₀ s)) ∧
      (∀ s, Measurable (bqnW upd f M x₀ G₀ s)) ∧
      (∀ n, Measurable (bqnResW upd f M x₀ G₀ n)) ∧
      (∀ n, Measurable (bqnResP upd f M x₀ G₀ n)) := by
  have hm_st : ∀ s, Measurable (fun U ↦ bqnState upd f M x₀ G₀ U s) :=
    fun s ↦ measurable_bqnState hupd_meas f M x₀ G₀ s
  have hm_H : ∀ s, Measurable (bqnHess upd f M x₀ G₀ s) :=
    fun s ↦ (measurable_hessianMatrix_bqn f).comp (hm_st s).fst
  have hm_δ : ∀ s, Measurable (bqnDelta upd f M x₀ G₀ s) :=
    fun s ↦ measurable_bfgsMeasure_comp (hm_H s) (hm_st s).snd
  have hm_lam : ∀ s, Measurable (bqnLam upd f M x₀ G₀ s) :=
    fun s ↦ measurable_newtonDecrement_comp_bqn (hm_st s).fst
  have hm_L : ∀ s, Measurable (bqnLseq upd f M x₀ G₀ s) :=
    fun s ↦ measurable_const.mul (hm_lam s)
  have hm_R : ∀ s, Measurable (bqnRseq upd f M x₀ G₀ s) := fun s ↦
    measurable_const.mul (measurable_localNorm_comp_bqn (hm_st s).fst
      ((hm_st (s + 1)).fst.sub (hm_st s).fst))
  have hm_W : ∀ s, Measurable (bqnW upd f M x₀ G₀ s) := fun s ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum (Finset.range s) fun j _ ↦ hm_R j))
  have hm_resW : ∀ n, Measurable (bqnResW upd f M x₀ G₀ n) := fun n ↦
    measurable_whitenedInv_res (hm_H (n + 1)) (hm_st (n + 1)).snd
      ((measurable_gradient_bqn f).comp (hm_st (n + 1)).fst)
  have hm_resP : ∀ n, Measurable (bqnResP upd f M x₀ G₀ n) := fun n ↦
    measurable_whitenedProj_res (hm_H (n + 1)) (measurable_pi_apply n)
      ((measurable_gradient_bqn f).comp (hm_st (n + 1)).fst)
  exact ⟨hm_st, hm_H, hm_δ, hm_lam, hm_L, hm_R, hm_W, hm_resW, hm_resP⟩

section BqnFourVarAux

variable {d k : ℕ}
  {upd : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
    Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
  (hupd_meas : ∀ {Ω : Type} [MeasurableSpace Ω]
    {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {V : Ω → Matrix (Fin d) (Fin k) ℝ},
    Measurable G → Measurable A → Measurable V →
    Measurable (fun ω ↦ upd (G ω) (A ω) (V ω)))
  (hupd_loewner : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
    A.PosDef → G.PosDef → 1 ≤ η → A ≤ G → G ≤ η • A → IsUnit (Vᵀ * V) →
    A ≤ upd G A V ∧ upd G A V ≤ η • A)
  (hupd_secant : ∀ {G A : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin d) (Fin k) ℝ},
    A.PosDef → G.PosDef → IsUnit (Vᵀ * V) → upd G A V * V = A * V)
  (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
  (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
  (hd : 2 ≤ d) (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
  (hinit : M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)))
  (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
  (hlin : ∀ U : ℕ → Matrix (Fin d) (Fin k) ℝ, (∀ s, IsUnit ((U s)ᵀ * U s)) →
    ∀ s : ℕ, hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ≤ (bqnState upd f M x₀ G₀ U s).2 ∧
      (bqnState upd f M x₀ G₀ U s).2 ≤
        (3 * η₀ / 2) • hessianMatrix f (bqnState upd f M x₀ G₀ U s).1 ∧
      newtonDecrement f (bqnState upd f M x₀ G₀ U s).1 ≤
        (1 - 1 / (2 * η₀)) ^ s * newtonDecrement f x₀)

include hupd_loewner hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hlin

/-- Uniform pointwise bounds on weighted BFGS measures, decrements, and whitened residuals. -/
theorem bqn_pointwise_bdd :
    ∀ (U : ℕ → Matrix (Fin d) (Fin k) ℝ), (∀ s, IsUnit ((U s)ᵀ * U s)) →
    (∀ s, 0 ≤ bqnW upd f M x₀ G₀ s U * bqnDelta upd f M x₀ G₀ s U ∧
      bqnW upd f M x₀ G₀ s U * bqnDelta upd f M x₀ G₀ s U ≤ (d : ℝ) * (3 * η₀ / 2 - 1)) ∧
    (∀ s, 0 ≤ bqnW upd f M x₀ G₀ s U * bqnLseq upd f M x₀ G₀ s U ∧
      bqnW upd f M x₀ G₀ s U * bqnLseq upd f M x₀ G₀ s U ≤ bfgsL0 d η₀ * bfgsRho d η₀ ^ s) ∧
    (∀ m, 0 ≤ bqnW upd f M x₀ G₀ (m + 1) U * M * bqnResW upd f M x₀ G₀ m U ∧
      bqnW upd f M x₀ G₀ (m + 1) U * M * bqnResW upd f M x₀ G₀ m U ≤
        bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1)) ∧
    (∀ m, 0 ≤ bqnW upd f M x₀ G₀ (m + 1) U * M * bqnResP upd f M x₀ G₀ m U ∧
      bqnW upd f M x₀ G₀ (m + 1) U * M * bqnResP upd f M x₀ G₀ m U ≤
        bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1)) := by
  intro U hU
  have hpw := fun s ↦ bqn_pathwise_step_props hupd_loewner hupd_secant h2f hL hμ hSC hd hη₀ hinit
    hG₀_lo hG₀_hi hU (hlin U hU) s
  refine ⟨fun s ↦ ⟨mul_nonneg (hpw s).1.1.le (hpw s).2.1.1,
      (mul_le_of_le_one_left (hpw s).2.1.1 (hpw s).1.2.1).trans (hpw s).2.1.2.1⟩,
    fun s ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hL_nn : 0 ≤ bqnLseq upd f M x₀ G₀ s U := mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)
    exact ⟨mul_nonneg (hpw s).1.1.le hL_nn,
      (mul_le_of_le_one_left hL_nn (hpw s).1.2.1).trans (hpw s).2.1.2.2.2.2⟩
  · have hres_nn : 0 ≤ bqnResW upd f M x₀ G₀ m U := weightedNorm_nonneg _ _
    exact ⟨mul_nonneg (mul_nonneg (Real.exp_nonneg _) hSC.nonneg) hres_nn, by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg hSC.nonneg hres_nn) (hpw (m + 1)).1.2.1).trans
        ((mul_le_mul_of_nonneg_left (hpw m).2.2.2.1 hSC.nonneg).trans
          (hpw (m + 1)).2.1.2.2.2.2)⟩
  · have hres_nn : 0 ≤ bqnResP upd f M x₀ G₀ m U := weightedNorm_nonneg _ _
    exact ⟨mul_nonneg (mul_nonneg (Real.exp_nonneg _) hSC.nonneg) hres_nn, by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg hSC.nonneg hres_nn) (hpw (m + 1)).1.2.1).trans
        ((mul_le_mul_of_nonneg_left (hpw m).2.2.2.2.1 hSC.nonneg).trans
          (hpw (m + 1)).2.1.2.2.2.2)⟩

include hk_lt

/-- Pathwise one-step Newton decrement and weighted decrement inequalities at step `m + 2`. -/
theorem bqn_Mstep_and_WL_step_pw (m : ℕ) :
    (∀ {U}, (∀ s, IsUnit ((U s)ᵀ * U s)) →
      bqnLseq upd f M x₀ G₀ (m + 2) U ≤
        (1 + bqnRseq upd f M x₀ G₀ (m + 1) U / 2) *
          (M * bqnResW upd f M x₀ G₀ m U + bqnRseq upd f M x₀ G₀ (m + 1) U ^ 2 / 2)) ∧
    (∀ᵐ U ∂(stdGaussianSeqMeasure d k),
      bqnW upd f M x₀ G₀ (m + 2) U * bqnLseq upd f M x₀ G₀ (m + 2) U ≤
        (1 + bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1) / 2) *
          (bqnW upd f M x₀ G₀ (m + 1) U * M * bqnResW upd f M x₀ G₀ m U +
            (bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1) / 2) *
              (bqnW upd f M x₀ G₀ (m + 1) U * bqnLseq upd f M x₀ G₀ (m + 1) U))) := by
  have hf := hL.differentiable; have hρ := bfgsRho_pos hd hη₀; have hL0 := bfgsL0_pos hd hη₀
  have hMstep : ∀ {U}, (∀ s, IsUnit ((U s)ᵀ * U s)) →
      bqnLseq upd f M x₀ G₀ (m + 2) U ≤
        (1 + bqnRseq upd f M x₀ G₀ (m + 1) U / 2) *
          (M * bqnResW upd f M x₀ G₀ m U + bqnRseq upd f M x₀ G₀ (m + 1) U ^ 2 / 2) := by
    intro U hU
    have hH1_pd := posDef_hessianMatrix hf hμ (h2f (bqnState upd f M x₀ G₀ U (m + 1)).1)
    have hdec := (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlin U hU (m + 1)).1).2.2
    rw [← bqnState_succ_fst upd f M x₀ G₀ U (m + 1),
      norm_one_sub_whitenedInv_eq_weightedNorm hH1_pd
        (gradient f (bqnState upd f M x₀ G₀ U (m + 1)).1)] at hdec
    exact (mul_le_mul_of_nonneg_left hdec hSC.nonneg).trans_eq (by
      dsimp only [bqnLseq, bqnLam, bqnRseq, bqnResW, bqnHess]; ring)
  refine ⟨hMstep, (ae_forall_stdGaussianSeq hk_lt.le).mono fun U hU ↦ ?_⟩
  have hp1 := bqn_pathwise_step_props hupd_loewner hupd_secant h2f hL hμ hSC hd hη₀ hinit
    hG₀_lo hG₀_hi hU (hlin U hU) (m + 1)
  have hR_le := hp1.2.1.2.2.2.1.trans hp1.2.1.2.2.2.2
  have hR2_le : bqnRseq upd f M x₀ G₀ (m + 1) U ^ 2 / 2 ≤
      (bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1) / 2) * bqnLseq upd f M x₀ G₀ (m + 1) U := by
    have hmul := mul_le_mul hR_le hp1.2.1.2.2.2.1 hp1.2.1.2.2.1 (by positivity)
    linarith [sq (bqnRseq upd f M x₀ G₀ (m + 1) U)]
  have hL_le : bqnLseq upd f M x₀ G₀ (m + 2) U ≤
      (1 + bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1) / 2) *
        (M * bqnResW upd f M x₀ G₀ m U +
          (bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1) / 2) * bqnLseq upd f M x₀ G₀ (m + 1) U) :=
    (hMstep hU).trans (mul_le_mul (by linarith) (add_le_add_right hR2_le _)
      (add_nonneg (mul_nonneg hSC.nonneg (weightedNorm_nonneg _ _))
        (div_nonneg (sq_nonneg _) zero_le_two)) (by positivity))
  exact (mul_le_mul hp1.1.2.2.2.2.1 hL_le
    (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _)) hp1.1.1.le).trans_eq (by ring)

include hupd_meas

/-- Bochner integrability and `L²` integrability of all `bqn*` weighted sequences. -/
theorem bqn_seq_integrable :
    let μ_seq := stdGaussianSeqMeasure d k
    let W := bqnW upd f M x₀ G₀; let δ := bqnDelta upd f M x₀ G₀
    let Lseq := bqnLseq upd f M x₀ G₀; let resW := bqnResW upd f M x₀ G₀
    let resP := bqnResP upd f M x₀ G₀
    (∀ s, Integrable (fun U ↦ W s U * δ s U) μ_seq) ∧
      (∀ s, Integrable (fun U ↦ W s U * Lseq s U) μ_seq) ∧
      (∀ s, Integrable (fun U ↦ (W s U * δ s U) ^ 2) μ_seq) ∧
      (∀ s, Integrable (fun U ↦ (W s U * Lseq s U) ^ 2) μ_seq) ∧
      (∀ s, Integrable (fun U ↦ W s U * (δ s U + 2 * (d : ℝ) * Lseq s U)) μ_seq) ∧
      (∀ s, Integrable (fun U ↦ (W s U * (δ s U + 2 * (d : ℝ) * Lseq s U)) ^ 2) μ_seq) ∧
      (∀ m, Integrable (fun U ↦ W (m + 1) U * M * resW m U) μ_seq) ∧
      (∀ m, Integrable (fun U ↦ (W (m + 1) U * M * resW m U) ^ 2) μ_seq) ∧
      (∀ m, Integrable (fun U ↦ (W (m + 1) U * M * resP m U) ^ 2) μ_seq) := by
  intro μ_seq W δ Lseq resW resP
  obtain ⟨_, _, hm_δ, _, hm_L, _, hm_W, hm_resW, hm_resP⟩ := bqn_seq_meas hupd_meas f M x₀ G₀
  have hP_all : ∀ᵐ U ∂μ_seq, ∀ s, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hbdd := bqn_pointwise_bdd hupd_loewner hupd_secant h2f hL hμ hSC hd hη₀ hinit
    hG₀_lo hG₀_hi hlin
  have mk_sq {g : (ℕ → Matrix (Fin d) (Fin k) ℝ) → ℝ} {B : ℝ}
      (hm : Measurable g) (hb : ∀ᵐ U ∂μ_seq, 0 ≤ g U ∧ g U ≤ B) :
      Integrable (fun U ↦ g U ^ 2) μ_seq :=
    integrable_of_ae_bdd_nonneg (B ^ 2) (hm.pow_const 2)
      (hb.mono fun _ h ↦ ⟨sq_nonneg _, pow_le_pow_left₀ h.1 h.2 2⟩)
  have hWδ : ∀ s, Integrable (fun U ↦ W s U * δ s U) μ_seq := fun s ↦
    integrable_of_ae_bdd_nonneg ((d : ℝ) * (3 * η₀ / 2 - 1)) ((hm_W s).mul (hm_δ s))
      (hP_all.mono fun U hU ↦ (hbdd U hU).1 s)
  have hWL : ∀ s, Integrable (fun U ↦ W s U * Lseq s U) μ_seq := fun s ↦
    integrable_of_ae_bdd_nonneg (bfgsL0 d η₀ * bfgsRho d η₀ ^ s) ((hm_W s).mul (hm_L s))
      (hP_all.mono fun U hU ↦ (hbdd U hU).2.1 s)
  have hWδ2 := fun s ↦ mk_sq ((hm_W s).mul (hm_δ s)) (hP_all.mono fun U hU ↦ (hbdd U hU).1 s)
  have hWL2 := fun s ↦ mk_sq ((hm_W s).mul (hm_L s)) (hP_all.mono fun U hU ↦ (hbdd U hU).2.1 s)
  refine ⟨hWδ, hWL, hWδ2, hWL2,
    fun s ↦ ((hWδ s).add ((hWL s).const_mul (2 * (d : ℝ)))).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring),
    fun s ↦ (integrable_add_sq_bqn ((hm_W s).mul (hm_δ s))
      (measurable_const.mul ((hm_W s).mul (hm_L s))) (hWδ2 s)
      (integrable_const_mul_sq_bqn (2 * (d : ℝ)) (hWL2 s))).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring),
    fun m ↦ integrable_of_ae_bdd_nonneg (bfgsL0 d η₀ * bfgsRho d η₀ ^ (m + 1))
      (((hm_W (m + 1)).mul measurable_const).mul (hm_resW m))
      (hP_all.mono fun U hU ↦ (hbdd U hU).2.2.1 m),
    fun m ↦ mk_sq (((hm_W (m + 1)).mul measurable_const).mul (hm_resW m))
      (hP_all.mono fun U hU ↦ (hbdd U hU).2.2.1 m),
    fun m ↦ mk_sq (((hm_W (m + 1)).mul measurable_const).mul (hm_resP m))
      (hP_all.mono fun U hU ↦ (hbdd U hU).2.2.2 m)⟩

private lemma bqn_fubini_resP2 (m : ℕ) :
    ∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * M * bqnResP upd f M x₀ G₀ m U) ^ 2
        ∂(stdGaussianSeqMeasure d k) ≤
      bqnQ d k L μ * ∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * bqnLseq upd f M x₀ G₀ (m + 1) U) ^ 2
        ∂(stdGaussianSeqMeasure d k) := by
  have hf := hL.differentiable; let q := bqnQ d k L μ
  let W := bqnW upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀; let resP := bqnResP upd f M x₀ G₀
  have hWL2_int := (bqn_seq_integrable hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt
    hη₀ hinit hG₀_lo hG₀_hi hlin).2.2.2.1
  have hbdd := bqn_pointwise_bdd hupd_loewner hupd_secant h2f hL hμ hSC hd hη₀ hinit
    hG₀_lo hG₀_hi hlin
  obtain ⟨hx1, hH1, _, hW1⟩ := bqn_prefix_meas_tuple hupd_meas f M x₀ G₀ m
  let ΦP : (Finset.range m → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ → ℝ :=
    fun p ↦
      let pm := bqnPrefixState upd f M x₀ G₀ m p.1
      let x1 := qnNextPoint f pm.1 pm.2; let H1 := hessianMatrix f x1
      (Real.exp (-2 * bqnPrefixStepSum upd f M x₀ G₀ m p.1) * M *
        weightedNorm H1 (toEuclideanCLM (𝕜 := ℝ)
          (H1⁻¹ - p.2 * (p.2ᵀ * H1 * p.2)⁻¹ * p.2ᵀ) (gradient f x1))) ^ 2
  have hΦP_meas : Measurable ΦP := ((hW1.mul measurable_const).mul
    (measurable_whitenedProj_res hH1 measurable_snd
      ((measurable_gradient_bqn f).comp hx1))).pow_const 2
  refine ((bqn_fubini_step hk_lt.le m hΦP_meas (sq_nonneg _)
    (fun U ↦ by
      dsimp only [ΦP, W, resP, bqnW, bqnResP, bqnHess, bqnRseq]
      rw [← bqnState_eq_prefix upd f M x₀ G₀ U m, bqnPrefixStepSum_eq upd f M x₀ G₀ U m,
        ← bqnState_succ_fst upd f M x₀ G₀ U m])
    (fun U hU ↦ ⟨sq_nonneg _, pow_le_pow_left₀ ((hbdd U hU).2.2.2 m).1 ((hbdd U hU).2.2.2 m).2 2⟩)
    ((hWL2_int (m + 1)).const_mul q) fun U hU ↦ ?_).2).trans_eq (integral_const_mul q _)
  let st1 := bqnState upd f M x₀ G₀ U (m + 1); let H1 := bqnHess upd f M x₀ G₀ (m + 1) U
  have hH1_pd := posDef_hessianMatrix hf hμ (h2f st1.1)
  have hH1_b := hessianMatrix_bounds hL hμ (h2f st1.1)
  let S1 := CFC.sqrt H1; let v1 := toEuclideanCLM (𝕜 := ℝ) (S1 * H1⁻¹) (gradient f st1.1)
  have hv1_norm : ‖v1‖ = bqnLam upd f M x₀ G₀ (m + 1) U :=
    (quasiNewton_step_whitenedInv_bound hf h2f hμ hSC (hlin U hU (m + 1)).1).1
  rw [(integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only [ΦP, W, bqnW, bqnRseq, H1, bqnHess, st1, v1, S1]
      rw [← bqnState_eq_prefix upd f M x₀ G₀ U m, bqnPrefixStepSum_eq upd f M x₀ G₀ U m,
        ← bqnState_succ_fst upd f M x₀ G₀ U m,
        ← norm_one_sub_whitenedProj_eq_weightedNorm hH1_pd, mul_pow])).trans
    (integral_const_mul _ _)]
  have hpr := integral_norm_sq_one_sub_whitenedProj_le hμ.pos hH1_b.1 hH1_b.2 hk_lt.le v1
  dsimp only at hpr
  exact (mul_le_mul_of_nonneg_left hpr (sq_nonneg _)).trans_eq (by
    rw [hv1_norm]; dsimp only [q, bqnQ, W, Lseq, bqnW, bqnRseq, bqnLseq]; ring)

/-- Second recurrence inequality for `bqnPhi`: `Φ_{m+1}` via `V_m * U_m` and `Φ_m`. -/
theorem bqn_phi_succ2 (hV_nn : ∀ m, 0 ≤ bqnV upd f L μ M x₀ G₀ m) (m : ℕ) :
    let q := bqnQ d k L μ; let W_inv := bfgsWInv d η₀
    let ρ := bfgsRho d η₀; let L0 := bfgsL0 d η₀
    let phi := bqnPhi upd f L μ M x₀ G₀; let V := bqnV upd f L μ M x₀ G₀
    let U_seq := bqnUSeq upd f L μ M x₀ G₀
    phi (m + 1) ≤ (1 + L0 * ρ ^ (m + 1) / 2) *
      (W_inv * V m * U_seq m / √q + (L0 * ρ ^ (m + 1) / 2) * phi m / q) := by
  intro q W_inv ρ L0 phi V U_seq
  let μ_seq := stdGaussianSeqMeasure d k; let W := bqnW upd f M x₀ G₀
  let δ := bqnDelta upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀
  let resW := bqnResW upd f M x₀ G₀; let resP := bqnResP upd f M x₀ G₀
  obtain ⟨_, hq_pos, hsq_pos, hsq_sq, _, _, _, _, hρ_pos, _, hL0_pos⟩ :=
    bqn_params_bounds hL hμ hd hk_lt hη₀
  change 0 < q at hq_pos; change 0 < √q at hsq_pos; change √q ^ 2 = q at hsq_sq
  change 0 < ρ at hρ_pos; change 0 < L0 at hL0_pos
  obtain ⟨_, hWL_int, hWδ2_int, _, _, _, hWMresW_int, _, hWMresP2_int⟩ :=
    bqn_seq_integrable hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit
      hG₀_lo hG₀_hi hlin
  obtain ⟨_, _, hm_δ, _, _, _, hm_W, _, hm_resP⟩ := bqn_seq_meas hupd_meas f M x₀ G₀
  have hP_all : ∀ᵐ U ∂μ_seq, ∀ s, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hpw := fun {U : ℕ → Matrix (Fin d) (Fin k) ℝ} hU s ↦ bqn_pathwise_step_props hupd_loewner
    hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hU (hlin U hU) s
  have hphi_eq : ∫ U, W (m + 1) U * Lseq (m + 1) U ∂μ_seq = q ^ (m + 1) * phi m := by
    dsimp only [phi, bqnPhi]; exact (mul_div_cancel₀ _ (pow_pos hq_pos (m + 1)).ne').symm
  have h1 := integral_mono_ae (hWL_int (m + 2))
    (((hWMresW_int m).add ((hWL_int (m + 1)).const_mul _)).const_mul _)
    (bqn_Mstep_and_WL_step_pw hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit
      hG₀_lo hG₀_hi hlin m).2
  rw [integral_const_mul] at h1; dsimp only [Pi.add_apply] at h1
  rw [integral_add (hWMresW_int m) ((hWL_int (m + 1)).const_mul _),
    integral_const_mul, hphi_eq] at h1
  have hXZ_int := integrable_mul_of_sq_bqn ((hm_W (m + 1)).mul (hm_δ (m + 1)))
    (((hm_W (m + 1)).mul measurable_const).mul (hm_resP m)) (hWδ2_int (m + 1)) (hWMresP2_int m)
  have hres_pw : ∀ᵐ U ∂μ_seq, W (m + 1) U * M * resW m U ≤
      W_inv * ((W (m + 1) U * δ (m + 1) U) * (W (m + 1) U * M * resP m U)) :=
    hP_all.mono fun U hU ↦ by
      have hp := hpw hU m; have hp1 := hpw hU (m + 1)
      have hW_ne : W (m + 1) U ≠ 0 := hp1.1.1.ne'
      have hnn := mul_nonneg (mul_nonneg hp1.1.1.le hp1.2.1.1)
        (mul_nonneg (mul_nonneg hp1.1.1.le hSC.nonneg) (weightedNorm_nonneg _ _ : 0 ≤ resP m U))
      calc W (m + 1) U * M * resW m U
          ≤ W (m + 1) U * M * (δ (m + 1) U * resP m U) :=
            mul_le_mul_of_nonneg_left hp.2.2.2.2.2 (mul_nonneg hp1.1.1.le hSC.nonneg)
        _ = (1 / W (m + 1) U) * ((W (m + 1) U * δ (m + 1) U) * (W (m + 1) U * M * resP m U)) := by
            field_simp [hW_ne]
        _ ≤ W_inv * ((W (m + 1) U * δ (m + 1) U) * (W (m + 1) U * M * resP m U)) :=
            mul_le_mul_of_nonneg_right hp1.1.2.2.1 hnn
  have hfP := bqn_fubini_resP2 hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit
    hG₀_lo hG₀_hi hlin m
  change _ ≤ q * _ at hfP
  have hU_eq_m : √(∫ U, (W (m + 1) U * Lseq (m + 1) U) ^ 2 ∂μ_seq) = √q ^ (m + 1) * U_seq m := by
    dsimp only [U_seq, bqnUSeq]
    exact (mul_div_cancel₀ _ (pow_pos hsq_pos (m + 1)).ne').symm
  have hcs := (integral_mul_le_sqrt_mul_sqrt_bqn (hWδ2_int (m + 1)) (hWMresP2_int m)
    hXZ_int).trans (mul_le_mul (le_of_eq (by dsimp only [V, bqnV]; exact
        (mul_div_cancel₀ _ (pow_pos hsq_pos (m + 1)).ne').symm))
      ((Real.sqrt_le_sqrt hfP).trans_eq (by rw [Real.sqrt_mul hq_pos.le, hU_eq_m]))
      (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hsq_pos.le _) (hV_nn m)))
  have hres_le : ∫ U, W (m + 1) U * M * resW m U ∂μ_seq ≤
      q ^ (m + 2) * (W_inv * V m * U_seq m / √q) := by
    refine (((integral_mono_ae (hWMresW_int m) (hXZ_int.const_mul W_inv) hres_pw).trans
      (le_of_eq (integral_const_mul W_inv _))).trans
        (mul_le_mul_of_nonneg_left hcs (by linarith))).trans_eq ?_
    have hsq_pow : √q ^ (m + 1) * √q ^ (m + 1) = q ^ (m + 1) := by rw [← mul_pow, ← sq, hsq_sq]
    have hq_eq : q ^ (m + 2) / √q = q ^ (m + 1) * √q := by
      rw [div_eq_iff hsq_pos.ne', mul_assoc, ← sq, hsq_sq, pow_succ]
    rw [show W_inv * ((√q ^ (m + 1) * V m) * (√q * (√q ^ (m + 1) * U_seq m))) =
        (√q ^ (m + 1) * √q ^ (m + 1)) * √q * (W_inv * V m * U_seq m) by ring,
      hsq_pow, ← hq_eq]; ring
  have hterm2 : (L0 * ρ ^ (m + 1) / 2) * (q ^ (m + 1) * phi m) =
      q ^ (m + 2) * ((L0 * ρ ^ (m + 1) / 2) * phi m / q) := by
    rw [pow_succ]; field_simp [hq_pos.ne']; ring
  have h2 : ∫ U, W (m + 2) U * Lseq (m + 2) U ∂μ_seq ≤ q ^ (m + 2) * ((1 + L0 * ρ ^ (m + 1) / 2) *
      (W_inv * V m * U_seq m / √q + (L0 * ρ ^ (m + 1) / 2) * phi m / q)) :=
    (h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add hres_le (le_of_eq hterm2)) (by positivity))).trans_eq (by ring)
  change (∫ U, W (m + 2) U * Lseq (m + 2) U ∂μ_seq) / q ^ (m + 2) ≤ _
  exact (div_le_div_of_nonneg_right h2 (pow_nonneg hq_pos.le _)).trans_eq
    (mul_div_cancel_left₀ _ (pow_pos hq_pos (m + 2)).ne')

/-- Recursive `L²` inequality for `bqnUSeq`: `U_{m+1}` via `V_m` and `U_m`. -/
theorem bqn_U_succ (hV_nn : ∀ m, 0 ≤ bqnV upd f L μ M x₀ G₀ m) (m : ℕ) :
    let q := bqnQ d k L μ; let W_inv := bfgsWInv d η₀
    let ρ := bfgsRho d η₀; let L0 := bfgsL0 d η₀
    let V := bqnV upd f L μ M x₀ G₀; let U_seq := bqnUSeq upd f L μ M x₀ G₀
    U_seq (m + 1) ≤ (1 + L0 * ρ ^ (m + 1) / 2) *
      (W_inv * L0 * ρ ^ (m + 1) * V m + (L0 * ρ ^ (m + 1) / 2) * U_seq m) / √q := by
  intro q W_inv ρ L0 V U_seq
  let μ_seq := stdGaussianSeqMeasure d k; let W := bqnW upd f M x₀ G₀
  let δ := bqnDelta upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀
  let resW := bqnResW upd f M x₀ G₀
  obtain ⟨_, _, hsq_pos, _, _, _, _, hW_ge1, hρ_pos, _, hL0_pos⟩ :=
    bqn_params_bounds hL hμ hd hk_lt hη₀
  change 0 < √q at hsq_pos; change 1 ≤ W_inv at hW_ge1; change 0 < ρ at hρ_pos
  change 0 < L0 at hL0_pos
  obtain ⟨_, _, hWδ2_int, hWL2_int, _, _, _, _, _⟩ := bqn_seq_integrable hupd_meas hupd_loewner
    hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin
  obtain ⟨_, _, hm_δ, _, hm_L, _, hm_W, _, _⟩ := bqn_seq_meas hupd_meas f M x₀ G₀
  have hP_all : ∀ᵐ U ∂μ_seq, ∀ s, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hpw := fun {U : ℕ → Matrix (Fin d) (Fin k) ℝ} hU s ↦ bqn_pathwise_step_props hupd_loewner
    hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hU (hlin U hU) s
  let c1 : ℝ := L0 * ρ ^ (m + 1); let c2 : ℝ := L0 * ρ ^ (m + 1) / 2
  have hsq_pw : ∀ᵐ U ∂μ_seq, (W (m + 2) U * Lseq (m + 2) U) ^ 2 ≤
      ((1 + c2) * (c1 * (W (m + 1) U * δ (m + 1) U) +
        c2 * (W (m + 1) U * Lseq (m + 1) U))) ^ 2 := by
    filter_upwards [hP_all, (bqn_Mstep_and_WL_step_pw hupd_loewner hupd_secant h2f hL hμ hSC hd
      hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin m).2] with U hU hstep
    have hp := hpw hU m; have hp1 := hpw hU (m + 1)
    have hres_le : M * resW m U ≤ c1 * δ (m + 1) U :=
      (mul_le_mul_of_nonneg_left
        (hp.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hp.2.2.2.2.1 hp1.2.1.1)) hSC.nonneg).trans
        ((by dsimp [Lseq, bqnLseq]; ring : _ = Lseq (m + 1) U * δ (m + 1) U).trans_le
          (mul_le_mul_of_nonneg_right hp1.2.1.2.2.2.2 hp1.2.1.1))
    have hlin_le : W (m + 2) U * Lseq (m + 2) U ≤
        (1 + c2) * (c1 * (W (m + 1) U * δ (m + 1) U) + c2 * (W (m + 1) U * Lseq (m + 1) U)) := by
      refine hstep.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hres_le hp1.1.1.le).trans_eq (by ring)
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _))) hlin_le 2
  have hX2 := integrable_const_mul_sq_bqn c1 (hWδ2_int (m + 1))
  have hZ2 := integrable_const_mul_sq_bqn c2 (hWL2_int (m + 1))
  have hsum2 := integrable_const_mul_sq_bqn (1 + c2) (integrable_add_sq_bqn
    (measurable_const.mul ((hm_W (m + 1)).mul (hm_δ (m + 1))))
    (measurable_const.mul ((hm_W (m + 1)).mul (hm_L (m + 1)))) hX2 hZ2)
  have hmink := sqrt_integral_add_sq_le (measurable_const.mul ((hm_W (m + 1)).mul (hm_δ (m + 1))))
    (measurable_const.mul ((hm_W (m + 1)).mul (hm_L (m + 1)))) hX2 hZ2
  dsimp only [Pi.mul_apply] at hmink
  have h1 := (Real.sqrt_le_sqrt (integral_mono_ae (hWL2_int (m + 2)) hsum2 hsq_pw)).trans_eq
    (sqrt_integral_const_mul_sq_bqn (by positivity))
  rw [sqrt_integral_const_mul_sq_bqn (by positivity),
    sqrt_integral_const_mul_sq_bqn (by positivity),
    show √(∫ U, (W (m + 1) U * δ (m + 1) U) ^ 2 ∂μ_seq) = √q ^ (m + 1) * V m from by
      dsimp only [V, bqnV]; exact (mul_div_cancel₀ _ (pow_pos hsq_pos (m + 1)).ne').symm,
    show √(∫ U, (W (m + 1) U * Lseq (m + 1) U) ^ 2 ∂μ_seq) = √q ^ (m + 1) * U_seq m from by
      dsimp only [U_seq, bqnUSeq]; exact (mul_div_cancel₀ _ (pow_pos hsq_pos (m + 1)).ne').symm]
    at hmink
  have hW_term : c1 * V m ≤ W_inv * c1 * V m :=
    (le_mul_of_one_le_left (mul_nonneg (by positivity) (hV_nn m)) hW_ge1).trans_eq (by ring)
  have hsq_le : √(∫ U, (W (m + 2) U * Lseq (m + 2) U) ^ 2 ∂μ_seq) ≤
      (1 + c2) * (√q ^ (m + 1) * (W_inv * c1 * V m + c2 * U_seq m)) :=
    ((h1.trans (mul_le_mul_of_nonneg_left hmink (by positivity))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hW_term le_rfl) (pow_nonneg hsq_pos.le _))
        (by positivity))
  change √(∫ U, (W (m + 2) U * Lseq (m + 2) U) ^ 2 ∂μ_seq) / √q ^ (m + 2) ≤ _
  rw [pow_succ, ← div_div]
  exact (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hsq_le (pow_nonneg hsq_pos.le _)) hsq_pos.le).trans_eq (by
      rw [← mul_assoc, mul_comm (1 + c2), mul_assoc,
        mul_div_cancel_left₀ _ (pow_pos hsq_pos (m + 1)).ne']; dsimp only [c1, c2]; ring)

section BqnSigma

variable
  (hupd_sigma1 : ∀ {G A : Matrix (Fin d) (Fin d) ℝ},
    μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A → A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) →
    A ≤ G → ∫ V, bfgsMeasure A (upd G A V) ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * bfgsMeasure A G)
  (hupd_sigma2 : ∀ {G A : Matrix (Fin d) (Fin d) ℝ},
    μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A → A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) →
    A ≤ G → ∫ V, bfgsMeasure A (upd G A V) ^ 2 ∂(stdGaussianMatrix d k) ≤
      whitenedProjL2Coeff d k L μ ^ 2 * bfgsMeasure A G ^ 2)

include hupd_sigma1 hupd_sigma2

private lemma bqn_fubini_delta (m : ℕ) :
    (∫ U, bqnW upd f M x₀ G₀ (m + 1) U * bqnDelta upd f M x₀ G₀ (m + 1) U
        ∂(stdGaussianSeqMeasure d k) ≤
      bqnQ d k L μ * ∫ U, bqnW upd f M x₀ G₀ m U *
        (bqnDelta upd f M x₀ G₀ m U + 2 * (d : ℝ) * bqnLseq upd f M x₀ G₀ m U)
        ∂(stdGaussianSeqMeasure d k)) ∧
    (∫ U, (bqnW upd f M x₀ G₀ (m + 1) U * bqnDelta upd f M x₀ G₀ (m + 1) U) ^ 2
        ∂(stdGaussianSeqMeasure d k) ≤
      whitenedProjL2Coeff d k L μ ^ 2 * ∫ U, (bqnW upd f M x₀ G₀ m U *
        (bqnDelta upd f M x₀ G₀ m U + 2 * (d : ℝ) * bqnLseq upd f M x₀ G₀ m U)) ^ 2
        ∂(stdGaussianSeqMeasure d k)) := by
  have hf := hL.differentiable; let q := bqnQ d k L μ; let cL2 := whitenedProjL2Coeff d k L μ
  let W := bqnW upd f M x₀ G₀; let δ := bqnDelta upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀
  obtain ⟨_, hq_pos, _, _, _, _, _, _, _, _, _⟩ := bqn_params_bounds hL hμ hd hk_lt hη₀
  obtain ⟨_, _, _, _, hW_tot_int, hW_tot2_int, _, _, _⟩ := bqn_seq_integrable hupd_meas
    hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin
  have hbdd := bqn_pointwise_bdd hupd_loewner hupd_secant h2f hL hμ hSC hd hη₀ hinit
    hG₀_lo hG₀_hi hlin
  have hpw := fun {U : ℕ → Matrix (Fin d) (Fin k) ℝ} hU s ↦ bqn_pathwise_step_props hupd_loewner
    hupd_secant h2f hL hμ hSC hd hη₀ hinit hG₀_lo hG₀_hi hU (hlin U hU) s
  let Bδ : ℝ := (d : ℝ) * (3 * η₀ / 2 - 1)
  have hBδ_nn : 0 ≤ Bδ := by dsimp [Bδ]; nlinarith
  obtain ⟨_, hH1, hGt, hW1⟩ := bqn_prefix_meas_tuple hupd_meas f M x₀ G₀ m
  let Φ0 : (Finset.range m → Matrix (Fin d) (Fin k) ℝ) × Matrix (Fin d) (Fin k) ℝ → ℝ :=
    fun p ↦
      let pm := bqnPrefixState upd f M x₀ G₀ m p.1
      let H1 := hessianMatrix f (qnNextPoint f pm.1 pm.2)
      Real.exp (-2 * bqnPrefixStepSum upd f M x₀ G₀ m p.1) *
        bfgsMeasure H1 (upd (qnScaledEst f M pm.1 pm.2) H1 p.2)
  have hΦ0_meas : Measurable Φ0 :=
    hW1.mul (measurable_bfgsMeasure_comp hH1 (hupd_meas hGt hH1 measurable_snd))
  have hΦ0_eq : ∀ U, Φ0 ((Finset.range m).restrict U, U m) = W (m + 1) U * δ (m + 1) U := fun U ↦ by
    dsimp only [Φ0, W, δ, bqnW, bqnDelta, bqnHess, bqnRseq]
    rw [← bqnState_eq_prefix upd f M x₀ G₀ U m, bqnPrefixStepSum_eq upd f M x₀ G₀ U m,
      ← bqnState_succ_fst upd f M x₀ G₀ U m, ← bqnState_succ_snd upd f M x₀ G₀ U m]
  have hΦ0_pt : ∀ U u, Φ0 ((Finset.range m).restrict U, u) =
      W (m + 1) U * bfgsMeasure (bqnHess upd f M x₀ G₀ (m + 1) U)
        (upd (qnScaledEst f M (bqnState upd f M x₀ G₀ U m).1
          (bqnState upd f M x₀ G₀ U m).2) (bqnHess upd f M x₀ G₀ (m + 1) U) u) := fun U u ↦ by
    dsimp only [Φ0, W, bqnW, bqnRseq, bqnHess]
    rw [← bqnState_eq_prefix upd f M x₀ G₀ U m, bqnPrefixStepSum_eq upd f M x₀ G₀ U m,
      ← bqnState_succ_fst upd f M x₀ G₀ U m]
  constructor
  · refine ((bqn_fubini_step hk_lt.le m hΦ0_meas hBδ_nn hΦ0_eq
      (fun U hU ↦ (hbdd U hU).1 (m + 1)) ((hW_tot_int m).const_mul q) fun U hU ↦ ?_).2).trans_eq
        (integral_const_mul q _)
    have hp := hpw hU m
    have hH1_b := hessianMatrix_bounds hL hμ (h2f (bqnState upd f M x₀ G₀ U (m + 1)).1)
    have hσ1 := hupd_sigma1 hH1_b.1 hH1_b.2 hp.2.2.1.1; change _ ≤ q * _ at hσ1
    rw [(integral_congr_ae (ae_of_all _ (hΦ0_pt U))).trans (integral_const_mul _ _)]
    calc W (m + 1) U * ∫ u, bfgsMeasure (bqnHess upd f M x₀ G₀ (m + 1) U) _
            ∂(stdGaussianMatrix d k)
        ≤ W (m + 1) U * (q * bfgsMeasure (bqnHess upd f M x₀ G₀ (m + 1) U) _) :=
          mul_le_mul_of_nonneg_left hσ1 (Real.exp_nonneg _)
      _ = q * (W (m + 1) U * bfgsMeasure (bqnHess upd f M x₀ G₀ (m + 1) U) _) := by ring
      _ ≤ q * (W m U * (δ m U + 2 * (d : ℝ) * Lseq m U)) :=
          mul_le_mul_of_nonneg_left hp.2.2.1.2.2 hq_pos.le
  · refine ((bqn_fubini_step hk_lt.le m (Φ := fun p ↦ Φ0 p ^ 2) (hΦ0_meas.pow_const 2)
      (sq_nonneg Bδ) (fun U ↦ by rw [hΦ0_eq])
      (fun U hU ↦ ⟨sq_nonneg _,
        pow_le_pow_left₀ ((hbdd U hU).1 (m + 1)).1 ((hbdd U hU).1 (m + 1)).2 2⟩)
      ((hW_tot2_int m).const_mul (cL2 ^ 2)) fun U hU ↦ ?_).2).trans_eq
        (integral_const_mul (cL2 ^ 2) _)
    have hp := hpw hU m
    have hH1_b := hessianMatrix_bounds hL hμ (h2f (bqnState upd f M x₀ G₀ U (m + 1)).1)
    rw [(integral_congr_ae (ae_of_all _ fun u ↦ by
      rw [hΦ0_pt U u, mul_pow])).trans (integral_const_mul _ _)]
    calc W (m + 1) U ^ 2 * ∫ u, bfgsMeasure (bqnHess upd f M x₀ G₀ (m + 1) U) _ ^ 2
            ∂(stdGaussianMatrix d k)
        ≤ W (m + 1) U ^ 2 * (cL2 ^ 2 * bfgsMeasure (bqnHess upd f M x₀ G₀ (m + 1) U) _ ^ 2) :=
          mul_le_mul_of_nonneg_left (hupd_sigma2 hH1_b.1 hH1_b.2 hp.2.2.1.1) (sq_nonneg _)
      _ = cL2 ^ 2 * (W (m + 1) U * bfgsMeasure (bqnHess upd f M x₀ G₀ (m + 1) U) _) ^ 2 := by ring
      _ ≤ cL2 ^ 2 * (W m U * (δ m U + 2 * (d : ℝ) * Lseq m U)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) hp.2.2.1.2.1) hp.2.2.1.2.2 2)
            (sq_nonneg cL2)

/-- Nonnegativity, base cases, and geometric upper bounds for the four recurrence variables. -/
theorem bqn_seq_base_bounds :
    let q := bqnQ d k L μ; let γ := whitenedProjL2Coeff d k L μ / √q
    let ρ := bfgsRho d η₀; let L0 := bfgsL0 d η₀
    let psi := bqnPsi upd f L μ M x₀ G₀; let phi := bqnPhi upd f L μ M x₀ G₀
    let V := bqnV upd f L μ M x₀ G₀; let U_seq := bqnUSeq upd f L μ M x₀ G₀
    (∀ m, 0 ≤ phi m) ∧ (∀ m, 0 ≤ V m) ∧ (∀ m, 0 ≤ U_seq m) ∧
    psi 0 ≤ (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 ∧
    (∀ m, phi m ≤ L0 * (ρ / q) ^ (m + 1)) ∧ phi 0 ≤ ρ * L0 / q ∧
    V 0 ≤ γ * ((d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0) ∧
    U_seq 0 ≤ ρ * L0 / √q ∧ (∀ m, U_seq m ≤ L0 * (ρ / √q) ^ (m + 1)) := by
  intro q γ ρ L0 psi phi V U_seq
  have hf := hL.differentiable; let μ_seq := stdGaussianSeqMeasure d k
  let cL2 := whitenedProjL2Coeff d k L μ; let W := bqnW upd f M x₀ G₀
  let δ := bqnDelta upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀
  obtain ⟨_, hq_pos, hsq_pos, _, hcL2_nn, _, _, _, _, _, _⟩ := bqn_params_bounds hL hμ hd hk_lt hη₀
  obtain ⟨_, hWL_int, _, hWL2_int, _, _, _, _, _⟩ := bqn_seq_integrable hupd_meas
    hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin
  have hP_all : ∀ᵐ U ∂μ_seq, ∀ s, IsUnit ((U s)ᵀ * U s) := ae_forall_stdGaussianSeq hk_lt.le
  have hbdd := bqn_pointwise_bdd hupd_loewner hupd_secant h2f hL hμ hSC hd hη₀ hinit
    hG₀_lo hG₀_hi hlin
  have htot0_le : bfgsMeasure (hessianMatrix f x₀) G₀ + 2 * (d : ℝ) * (M * newtonDecrement f x₀) ≤
      (d : ℝ) * (η₀ - 1) + 2 * (d : ℝ) * L0 := by
    have hδ0 := bfgsMeasure_le_card_mul_sub_one (posDef_hessianMatrix hf hμ (h2f x₀)) hG₀_hi
    have hL0_le : M * newtonDecrement f x₀ ≤ L0 := by
      dsimp [L0]; rw [bfgsL0_def, mul_right_comm]; exact hinit
    linarith [mul_le_mul_of_nonneg_left hL0_le (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]
  have hphi_geo : ∀ m, phi m ≤ L0 * (ρ / q) ^ (m + 1) := fun m ↦ by
    have hint_le : ∫ U, W (m + 1) U * Lseq (m + 1) U ∂μ_seq ≤ L0 * ρ ^ (m + 1) :=
      (integral_mono_ae (hWL_int (m + 1)) (integrable_const (L0 * ρ ^ (m + 1)))
        (hP_all.mono fun U hU ↦ ((hbdd U hU).2.1 (m + 1)).2)).trans (by simp [probReal_univ])
    dsimp only [phi, bqnPhi]; rw [div_pow, mul_div_assoc']
    exact div_le_div_of_nonneg_right hint_le (pow_nonneg hq_pos.le _)
  have hU_geo : ∀ m, U_seq m ≤ L0 * (ρ / √q) ^ (m + 1) := fun m ↦ by
    have hint_le : ∫ U, (W (m + 1) U * Lseq (m + 1) U) ^ 2 ∂μ_seq ≤ (L0 * ρ ^ (m + 1)) ^ 2 :=
      (integral_mono_ae (hWL2_int (m + 1)) (integrable_const ((L0 * ρ ^ (m + 1)) ^ 2))
        (hP_all.mono fun U hU ↦
          pow_le_pow_left₀ ((hbdd U hU).2.1 (m + 1)).1 ((hbdd U hU).2.1 (m + 1)).2 2)).trans
        (by simp [probReal_univ])
    dsimp only [U_seq, bqnUSeq]; rw [div_pow, mul_div_assoc']
    exact div_le_div_of_nonneg_right
      ((Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq (by positivity)))
      (pow_nonneg hsq_pos.le _)
  refine ⟨fun _ ↦ div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f _))) (pow_nonneg hq_pos.le _),
    fun _ ↦ div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hsq_pos.le _),
    fun _ ↦ div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hsq_pos.le _), ?_, hphi_geo,
    by simpa [pow_one, mul_div_assoc, mul_comm] using hphi_geo 0, ?_,
    by simpa [pow_one, mul_div_assoc, mul_comm] using hU_geo 0, hU_geo⟩
  · dsimp only [psi, bqnPsi]; rw [pow_zero, div_one, show (fun U ↦ W 0 U * (δ 0 U +
        2 * (d : ℝ) * Lseq 0 U)) = fun _ ↦ bfgsMeasure (hessianMatrix f x₀) G₀ +
        2 * (d : ℝ) * (M * newtonDecrement f x₀) from funext fun _ ↦ by
      simp [W, δ, Lseq, bqnW, bqnDelta, bqnHess, bqnLseq, bqnLam, bqnState_zero],
      integral_const, probReal_univ, one_smul]
    exact htot0_le
  · have h0 : ∫ U, (W 0 U * (δ 0 U + 2 * (d : ℝ) * Lseq 0 U)) ^ 2 ∂μ_seq =
        (bfgsMeasure (hessianMatrix f x₀) G₀ + 2 * (d : ℝ) * (M * newtonDecrement f x₀)) ^ 2 := by
      rw [show (fun U ↦ (W 0 U * (δ 0 U + 2 * (d : ℝ) * Lseq 0 U)) ^ 2) = fun _ ↦
          (bfgsMeasure (hessianMatrix f x₀) G₀ + 2 * (d : ℝ) * (M * newtonDecrement f x₀)) ^ 2
        from funext fun _ ↦ by
          simp [W, δ, Lseq, bqnW, bqnDelta, bqnHess, bqnLseq, bqnLam, bqnState_zero],
        integral_const, probReal_univ, one_smul]
    have htot_nn := add_nonneg (bfgsMeasure_nonneg (posDef_hessianMatrix hf hμ (h2f x₀)) hG₀_lo)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
        (mul_nonneg hSC.nonneg (newtonDecrement_nonneg f x₀)))
    have hfub0 := (bqn_fubini_delta hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀
      hinit hG₀_lo hG₀_hi hlin hupd_sigma1 hupd_sigma2 0).2
    have hsq := ((Real.sqrt_le_sqrt (h0 ▸ hfub0)).trans_eq
      (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hcL2_nn htot_nn)])).trans
      (mul_le_mul_of_nonneg_left htot0_le hcL2_nn)
    dsimp only [V, bqnV, γ, cL2]; rw [pow_one, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsq hsq_pos.le

/-- Recursive inequalities for `bqnPsi` (`Ψ_{m+1} ≤ Ψ_m + 2 d Φ_m`) and `bqnV`. -/
theorem bqn_psi_V_succ :
    let q := bqnQ d k L μ; let γ := whitenedProjL2Coeff d k L μ / √q
    let psi := bqnPsi upd f L μ M x₀ G₀; let phi := bqnPhi upd f L μ M x₀ G₀
    let V := bqnV upd f L μ M x₀ G₀; let U_seq := bqnUSeq upd f L μ M x₀ G₀
    (∀ m, psi (m + 1) ≤ psi m + 2 * (d : ℝ) * phi m) ∧
    (∀ m, V (m + 1) ≤ γ * (V m + 2 * (d : ℝ) * U_seq m)) := by
  intro q γ psi phi V U_seq
  let μ_seq := stdGaussianSeqMeasure d k; let cL2 := whitenedProjL2Coeff d k L μ
  let W := bqnW upd f M x₀ G₀; let δ := bqnDelta upd f M x₀ G₀; let Lseq := bqnLseq upd f M x₀ G₀
  obtain ⟨_, hq_pos, hsq_pos, _, hcL2_nn, _, _, _, _, _, _⟩ := bqn_params_bounds hL hμ hd hk_lt hη₀
  obtain ⟨hWδ_int, hWL_int, hWδ2_int, hWL2_int, _, _, _, _, _⟩ := bqn_seq_integrable hupd_meas
    hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin
  obtain ⟨_, _, hm_δ, _, hm_L, _, hm_W, _, _⟩ := bqn_seq_meas hupd_meas f M x₀ G₀
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · have hsplit : ∫ U, W (m + 1) U * (δ (m + 1) U + 2 * (d : ℝ) * Lseq (m + 1) U) ∂μ_seq =
        (∫ U, W (m + 1) U * δ (m + 1) U ∂μ_seq) +
          2 * (d : ℝ) * ∫ U, W (m + 1) U * Lseq (m + 1) U ∂μ_seq := by
      rw [show (fun U ↦ W (m + 1) U * (δ (m + 1) U + 2 * (d : ℝ) * Lseq (m + 1) U)) = fun U ↦
          W (m + 1) U * δ (m + 1) U + (2 * (d : ℝ)) * (W (m + 1) U * Lseq (m + 1) U)
        from funext fun _ ↦ by ring,
        integral_add (hWδ_int (m + 1)) ((hWL_int (m + 1)).const_mul _), integral_const_mul]
    have hf1 := (bqn_fubini_delta hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC hd hk_lt hη₀
      hinit hG₀_lo hG₀_hi hlin hupd_sigma1 hupd_sigma2 m).1
    dsimp only [psi, phi, bqnPsi, bqnPhi]; rw [hsplit, add_div, pow_succ, mul_div_assoc]
    refine add_le_add ?_ le_rfl
    rw [div_le_div_iff₀ (mul_pos (pow_pos hq_pos m) hq_pos) (pow_pos hq_pos m)]
    nlinarith [hf1, pow_pos hq_pos m]
  · have hmink := sqrt_integral_add_sq_le ((hm_W (m + 1)).mul (hm_δ (m + 1)))
      (measurable_const.mul ((hm_W (m + 1)).mul (hm_L (m + 1))))
      (hWδ2_int (m + 1)) (integrable_const_mul_sq_bqn (2 * (d : ℝ)) (hWL2_int (m + 1)))
    dsimp only [Pi.mul_apply] at hmink
    have h1 := Real.sqrt_le_sqrt ((bqn_fubini_delta hupd_meas hupd_loewner hupd_secant h2f hL hμ hSC
      hd hk_lt hη₀ hinit hG₀_lo hG₀_hi hlin hupd_sigma1 hupd_sigma2 (m + 1)).2)
    rw [Real.sqrt_mul (sq_nonneg cL2), Real.sqrt_sq hcL2_nn,
      show (fun U ↦ (W (m + 1) U * (δ (m + 1) U + 2 * (d : ℝ) * Lseq (m + 1) U)) ^ 2) = fun U ↦
        (W (m + 1) U * δ (m + 1) U + 2 * (d : ℝ) * (W (m + 1) U * Lseq (m + 1) U)) ^ 2
      from funext fun _ ↦ by ring] at h1
    have hsq_le := h1.trans (mul_le_mul_of_nonneg_left
      (hmink.trans_eq (by rw [sqrt_integral_const_mul_sq_bqn (by positivity)])) hcL2_nn)
    dsimp only [V, U_seq, bqnV, bqnUSeq]; rw [pow_succ, ← div_div]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsq_le
      (pow_nonneg hsq_pos.le _)) hsq_pos.le).trans_eq (by dsimp [γ, cL2]; ring)

end BqnSigma

end BqnFourVarAux

end GenericFourVar

end Papers.arxiv_2303_16188
