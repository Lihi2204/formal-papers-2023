module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srivathsan Amruth, Xin Yee Lam, "A Foray
   into Parallel Optimisation Algorithms for High Dimension Low Sample Space Generalized
   Distance Weighted Discrimination problems", arXiv:2305.12019v1,
   https://arxiv.org/abs/2305.12019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12019.SgsAdmmOperators
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lyapunov Descent and Discrete Gronwall Estimates for Inexact sGS-ADMM

This module establishes the discrete Gronwall energy bound (`gronwall_tail_ind`,
`gronwall_energy_bound`), the one-step Lyapunov descent inequality (`lyapunov_one_step`), and the
summable dissipation bound (`lyapunov_asymptotics`) used in the proof of **Theorem 1**
(`algorithm1_convergence`, Section 3.1, lines 810–812 of Amruth and Lam, `arXiv:2305.12019v1`).

## Source correspondence

Read against `HDLSS_DWD.tex` (`arXiv:2305.12019v1`, Section 3.1):
* `Theorem 1` (lines 810–812) and Chen–Sun–Toh `[CST]`: `lyapunov_one_step` and
  `lyapunov_asymptotics`.
-/

public section

namespace Papers.arxiv_2305_12019

open Filter Finset Matrix Real Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

private lemma sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1), Real.sqrt_nonneg x]

private lemma amgm_sqrt_mul {η x : ℝ} (hx : 0 ≤ x) : η * Real.sqrt x ≤ (1 / 4) * x + η ^ 2 := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 2 * η)]

/-- Discrete Gronwall tail bound for nonnegative sequences satisfying
`E(k + 1) ≤ (1 + 4 η_k) E(k) + 3 η_k`. -/
theorem gronwall_tail_ind {E η : ℕ → ℝ} (K₀ : ℕ)
    (hE_nn : ∀ k, 0 ≤ E k) (hη_nn : ∀ k, 0 ≤ η k)
    (hstep : ∀ k ≥ K₀, E (k + 1) ≤ (1 + 4 * η k) * E k + 3 * η k) (m : ℕ) :
    E (K₀ + m) ≤
      Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i)) *
        (E K₀ + 3 * ∑ i ∈ Finset.range m, η (K₀ + i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hk := hstep (K₀ + m) (Nat.le_add_right K₀ m)
    have hexp1 : 1 + 4 * η (K₀ + m) ≤ Real.exp (4 * η (K₀ + m)) := by
      linarith [Real.add_one_le_exp (4 * η (K₀ + m))]
    have hexp_ge1 : 1 ≤ Real.exp (4 * η (K₀ + m)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (hη_nn _))
    have hS_ge1 : 1 ≤ Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hη_nn _))
    have hQ_nn : 0 ≤ E K₀ + 3 * ∑ i ∈ Finset.range m, η (K₀ + i) := by
      have := hE_nn K₀
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) ↦ hη_nn (K₀ + i)
      positivity
    rw [← Nat.add_assoc, Finset.sum_range_succ, mul_add (4 : ℝ), Real.exp_add]
    calc E (K₀ + m + 1)
        ≤ (1 + 4 * η (K₀ + m)) * E (K₀ + m) + 3 * η (K₀ + m) := hk
      _ ≤ Real.exp (4 * η (K₀ + m)) * E (K₀ + m) + 3 * η (K₀ + m) := by
          gcongr; exact hE_nn _
      _ ≤ Real.exp (4 * η (K₀ + m)) *
            (Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i)) *
              (E K₀ + 3 * ∑ i ∈ Finset.range m, η (K₀ + i))) +
            3 * η (K₀ + m) := by gcongr
      _ ≤ Real.exp (4 * η (K₀ + m)) *
            (Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i)) *
              (E K₀ + 3 * ∑ i ∈ Finset.range m, η (K₀ + i))) +
            Real.exp (4 * η (K₀ + m)) *
              (Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i)) * (3 * η (K₀ + m))) := by
          have h3 : 0 ≤ 3 * η (K₀ + m) := mul_nonneg (by norm_num) (hη_nn _)
          have hprod_ge1 : 1 ≤ Real.exp (4 * η (K₀ + m)) *
              Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i)) :=
            one_le_mul_of_one_le_of_one_le hexp_ge1 hS_ge1
          have hmul : 1 * (3 * η (K₀ + m)) ≤
              (Real.exp (4 * η (K₀ + m)) *
                Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i))) * (3 * η (K₀ + m)) :=
            mul_le_mul_of_nonneg_right hprod_ge1 h3
          linarith only [hmul]
      _ = Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i)) * Real.exp (4 * η (K₀ + m)) *
            (E K₀ + 3 * (∑ i ∈ Finset.range m, η (K₀ + i) + η (K₀ + m))) := by ring

/-- Global uniform upper bound from `gronwall_tail_ind` when `η` is summable. -/
theorem gronwall_energy_bound {E η : ℕ → ℝ} (K₀ : ℕ)
    (hE_nn : ∀ k, 0 ≤ E k) (hη_nn : ∀ k, 0 ≤ η k) (hη_sum : Summable η)
    (hstep : ∀ k ≥ K₀, E (k + 1) ≤ (1 + 4 * η k) * E k + 3 * η k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, E k ≤ M := by
  obtain ⟨Sη, hSη⟩ := hη_sum
  have hSη_nn : 0 ≤ Sη := hSη.nonneg hη_nn
  let Mtail : ℝ := Real.exp (4 * Sη) * (E K₀ + 3 * Sη)
  have hMtail_nn : 0 ≤ Mtail := by
    have := hE_nn K₀
    positivity
  let Mhead : ℝ := ∑ j ∈ Finset.range (K₀ + 1), E j
  have hMhead_nn : 0 ≤ Mhead := Finset.sum_nonneg fun j _ ↦ hE_nn j
  refine ⟨Mhead + Mtail, add_nonneg hMhead_nn hMtail_nn, fun k ↦ ?_⟩
  rcases lt_or_ge k K₀ with hk | hk
  · have hmem : k ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun j _ ↦ hE_nn j) hmem).trans (le_add_of_nonneg_right hMtail_nn)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hsum1 : ∑ i ∈ Finset.range m, η (K₀ + i) ≤ Sη := by
      calc ∑ i ∈ Finset.range m, η (K₀ + i)
          = ∑ j ∈ (Finset.range m).image (fun i ↦ K₀ + i), η j := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
        _ ≤ Sη := sum_le_hasSum _ (fun j _ ↦ hη_nn j) hSη
    have hQ_nn : 0 ≤ E K₀ + 3 * ∑ i ∈ Finset.range m, η (K₀ + i) := by
      have := hE_nn K₀
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) ↦ hη_nn (K₀ + i)
      positivity
    calc E (K₀ + m)
        ≤ Real.exp (4 * ∑ i ∈ Finset.range m, η (K₀ + i)) *
            (E K₀ + 3 * ∑ i ∈ Finset.range m, η (K₀ + i)) :=
          gronwall_tail_ind K₀ hE_nn hη_nn hstep m
      _ ≤ Mtail := by dsimp only [Mtail]; gcongr
      _ ≤ Mhead + Mtail := le_add_of_nonneg_left hMhead_nn

/-- One-step Lyapunov descent inequality for inexact sGS-ADMM relative to a reformulated KKT
point `(r*, ξ*, w*, u*, β*; α*, ρ*)`. -/
theorem lyapunov_one_step {d n : ℕ} {q C : ℝ} (hq : 0 < q)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ}
    {y : Fin n → ℝ} {μ σ τ : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ) (hτ₀ : 0 < τ)
    {Shat : WithLp 2 (AlgoX₁ d × AlgoX₂ n) →L[ℝ] WithLp 2 (AlgoX₁ d × AlgoX₂ n)}
    (hShat_sa : IsSelfAdjoint Shat)
    {r ξ α : ℕ → Fin n → ℝ} {w u ρ : ℕ → EuclideanSpace ℝ (Fin d)} {β : ℕ → ℝ}
    {δSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n)}
    (hr_pos : ∀ k : ℕ, ∀ i : Fin n, 0 < r (k + 1) i)
    (hu_upd : ∀ k : ℕ, u (k + 1) = step2UpdateU σ μ (w (k + 1)) (ρ k))
    (hξ_upd : ∀ k : ℕ,
      ξ (k + 1) = step2UpdateXi C σ e Z y (r (k + 1)) (w (k + 1)) (β (k + 1)) (α k))
    (hα_upd : ∀ k : ℕ,
      α (k + 1) = step3UpdateAlpha Z y σ τ (r (k + 1)) (w (k + 1)) (β (k + 1)) (ξ (k + 1)) (α k))
    (hρ_upd : ∀ k : ℕ, ρ (k + 1) = step3UpdateRho (μ • 1) σ τ (w (k + 1)) (u (k + 1)) (ρ k))
    (hpert_eq : ∀ k : ℕ,
      Shat (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1))) -
        WithLp.toLp 2 (WithLp.toLp 2 (w k, β k), WithLp.toLp 2 (r k))) +
        WithLp.toLp 2 (0, WithLp.toLp 2 (fun i ↦ -(q / (r (k + 1) i) ^ (q + 1)))) =
        (algoJointA Z y μ).adjoint
          (WithLp.toLp 2 (WithLp.toLp 2 (α k), ρ k) -
            σ • (algoJointA Z y μ
              (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1)))) -
              WithLp.toLp 2 (-WithLp.toLp 2 (ξ k), μ • u k))) + δSeq k)
    {rS ξS : Fin n → ℝ} {wS uS : EuclideanSpace ℝ (Fin d)} {βS : ℝ}
    {αS : Fin n → ℝ} {ρS : EuclideanSpace ℝ (Fin d)}
    (hkk : IsReformulatedKKT q C e Z (μ • 1) y rS ξS wS uS βS αS ρS) (k : ℕ) :
    let A := algoJointA Z y μ
    let xSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
      fun m ↦ WithLp.toLp 2 (WithLp.toLp 2 (w m, β m), WithLp.toLp 2 (r m))
    let ySeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (-WithLp.toLp 2 (ξ m), μ • u m)
    let zSeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (WithLp.toLp 2 (α m), ρ m)
    let dSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n) := fun m ↦ xSeq (m + 1) - xSeq m
    let rAdmm : ℕ → AlgoY d n := fun m ↦ A (xSeq m) - ySeq m
    let xS : WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
      WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS)
    let yS : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξS, μ • uS)
    let zS : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 αS, ρS)
    let cR : ℝ := (1 + τ - τ ^ 2) * σ
    let φ : ℕ → ℝ := fun m ↦
      (1 / (τ * σ)) * ‖zSeq (m + 1) - zS‖ ^ 2 +
        ⟪xSeq (m + 1) - xS, Shat (xSeq (m + 1) - xS)⟫ +
        σ * ‖ySeq (m + 1) - yS‖ ^ 2 +
        (1 - τ) ^ 2 * σ * ‖rAdmm (m + 1)‖ ^ 2
    ⟪dSeq (k + 1), Shat (dSeq (k + 1))⟫ +
      σ * ‖(ySeq (k + 2) - ySeq (k + 1)) + (1 - τ) • rAdmm (k + 1)‖ ^ 2 +
      cR * ‖rAdmm (k + 2)‖ ^ 2 + φ (k + 1) ≤
      φ k + 2 * ⟪δSeq (k + 1), xSeq (k + 2) - xS⟫ := by
  dsimp only
  set A := algoJointA Z y μ
  set xSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
    fun m ↦ WithLp.toLp 2 (WithLp.toLp 2 (w m, β m), WithLp.toLp 2 (r m))
  set ySeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (-WithLp.toLp 2 (ξ m), μ • u m)
  set zSeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (WithLp.toLp 2 (α m), ρ m)
  set dSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n) := fun m ↦ xSeq (m + 1) - xSeq m
  set rAdmm : ℕ → AlgoY d n := fun m ↦ A (xSeq m) - ySeq m
  set gradP : ℕ → AlgoX₂ n := fun m ↦ WithLp.toLp 2 (fun i ↦ -(q / (r m i) ^ (q + 1)))
  set xS : WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
    WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS)
  set yS : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξS, μ • uS)
  set zS : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 αS, ρS)
  set gradPS : AlgoX₂ n := WithLp.toLp 2 (fun i ↦ -(q / (rS i) ^ (q + 1)))
  have hkk' := hkk
  rw [isReformulatedKKT_def, isReformulatedFeasible_iff_isPrimalFeasible hμ,
    isPrimalFeasible_def] at hkk
  rcases hkk with ⟨⟨hwuS, hfeas_eq, _, _, hrS_pos⟩, hyαS, _, _, _, hgrad_rS, hstat_wS, _⟩
  have hDρS : (μ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ ρS.ofLp = μ • ρS.ofLp := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hDρS] at hstat_wS
  have hz_succ : ∀ m : ℕ, zSeq (m + 1) = zSeq m - (τ * σ) • rAdmm (m + 1) := by
    intro m
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply WithLp.ofLp_injective 2; ext i
      have hi := congr_fun (hα_upd m) i
      rw [step3UpdateAlpha_apply] at hi
      simp only [zSeq, rAdmm, A, algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply, xSeq, ySeq,
        WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg,
        WithLp.ofLp_add, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul] at hi ⊢
      linarith
    · apply WithLp.ofLp_injective 2; ext j
      have hj := congr_fun (congr_arg WithLp.ofLp (hρ_upd m)) j
      rw [step3UpdateRho_def] at hj
      simp only [zSeq, rAdmm, A, algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply, xSeq, ySeq,
        WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_sub, WithLp.ofLp_smul,
        WithLp.ofLp_add, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, add_zero,
        Pi.sub_apply, Pi.smul_apply, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_eq_mul] at hj ⊢
      linarith
  have hAxS : A xS = yS := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply WithLp.ofLp_injective 2; ext i
      have hi := hfeas_eq i
      simp only [A, algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply, xS, yS, WithLp.toLp_fst,
        WithLp.toLp_snd, WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_neg,
        Pi.add_apply, Pi.neg_apply]
      rw [WithLp.ofLp_toLp]
      linarith
    · simp only [A, algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply, xS, yS, WithLp.toLp_fst,
        WithLp.toLp_snd, WithLp.ofLp_add, Prod.snd_add, add_zero, hwuS]
  have hkktM : WithLp.toLp 2 (0, gradPS) = A.adjoint zS := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hLHS : ⟪u, WithLp.toLp 2 (0, gradPS)⟫ = ∑ i : Fin n, αS i * (-u.snd.ofLp i) := by
      rw [WithLp.prod_inner_apply]
      change ⟪u.fst, (0 : AlgoX₁ d)⟫ + ⟪u.snd, gradPS⟫ = _
      rw [inner_zero_right, zero_add, PiLp.inner_apply]
      simp only [gradPS, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hgrad_rS i]; ring
    have hRHS : ⟪A u, zS⟫ =
        (∑ i : Fin n, αS i * ((Zᵀ *ᵥ (WithLp.fst u.fst).ofLp) i +
          WithLp.snd u.fst * y i + -u.snd.ofLp i)) +
        ⟪μ • WithLp.fst u.fst, ρS⟫ := by
      simp only [A, zS, algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply]
      rw [WithLp.prod_inner_apply, PiLp.inner_apply]
      simp only [WithLp.ofLp_add, WithLp.ofLp_neg, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Pi.neg_apply, add_zero, RCLike.inner_apply, conj_trivial]
    have hd1 : (∑ i : Fin n, αS i * ((Zᵀ *ᵥ (WithLp.fst u.fst).ofLp) i +
          WithLp.snd u.fst * y i + -u.snd.ofLp i)) =
        (∑ j : Fin d, (WithLp.fst u.fst).ofLp j * (Z *ᵥ αS) j) +
          WithLp.snd u.fst * (∑ i : Fin n, y i * αS i) +
          ∑ i : Fin n, αS i * (-u.snd.ofLp i) := by
      have hsplit : ∀ i : Fin n, αS i * ((Zᵀ *ᵥ (WithLp.fst u.fst).ofLp) i +
            WithLp.snd u.fst * y i + -u.snd.ofLp i) =
          αS i * (Zᵀ *ᵥ (WithLp.fst u.fst).ofLp) i +
            WithLp.snd u.fst * (y i * αS i) + αS i * (-u.snd.ofLp i) := fun _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hd2 : ⟪μ • WithLp.fst u.fst, ρS⟫ =
        ∑ j : Fin d, (WithLp.fst u.fst).ofLp j * (μ • ρS.ofLp) j := by
      rw [PiLp.inner_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hstat_dot : ∑ j : Fin d, (WithLp.fst u.fst).ofLp j * (Z *ᵥ αS + μ • ρS.ofLp) j = 0 := by
      rw [hstat_wS]; simp
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at hstat_dot
    rw [hLHS, hRHS, hd1, hd2, hyαS, mul_zero, add_zero]
    linarith only [hstat_dot]
  set x_e₁ := xSeq (k + 1) - xS
  set x_e₂ := xSeq (k + 2) - xS
  set d₂ := dSeq (k + 1)
  set z_e₁ := zSeq (k + 1) - zS
  set z_e₂ := zSeq (k + 2) - zS
  set r₁ := rAdmm (k + 1)
  set r₂ := rAdmm (k + 2)
  set Δy₂ := ySeq (k + 2) - ySeq (k + 1)
  have herr2 : Shat d₂ + WithLp.toLp 2 (0, gradP (k + 2) - gradPS) =
      A.adjoint (z_e₁ - σ • r₂ - σ • Δy₂) + δSeq (k + 1) := by
    have hgp : (WithLp.toLp 2 (0, gradP (k + 2) - gradPS) :
          WithLp 2 (AlgoX₁ d × AlgoX₂ n)) =
        WithLp.toLp 2 (0, gradP (k + 2)) - WithLp.toLp 2 (0, gradPS) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [WithLp.ofLp_sub]
    have hAz : A.adjoint (z_e₁ - σ • r₂ - σ • Δy₂) =
        A.adjoint (zSeq (k + 1) - σ • (A (xSeq (k + 2)) - ySeq (k + 1))) - A.adjoint zS := by
      rw [← map_sub]; congr 1
      dsimp only [z_e₁, r₂, rAdmm, Δy₂]; module
    have hp1 : Shat d₂ + WithLp.toLp 2 (0, gradP (k + 2)) =
        A.adjoint (zSeq (k + 1) - σ • (A (xSeq (k + 2)) - ySeq (k + 1))) + δSeq (k + 1) :=
      hpert_eq (k + 1)
    rw [hgp, hAz, ← hkktM, ← add_sub_assoc, hp1]
    abel
  have hgrad_mono : 0 ≤ ⟪WithLp.toLp 2 (0, gradP (k + 2) - gradPS), x_e₂⟫ := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]
    simp only [x_e₂, xSeq, xS, gradP, gradPS, WithLp.ofLp_sub, Prod.snd_sub,
      Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    rw [inner_zero_left, zero_add]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mul_comm]
    exact barrier_grad_mono hq (hr_pos (k + 1) i) (hrS_pos i)
  have hmono : 0 ≤ -⟪z_e₁, A x_e₂⟫ + ⟪z_e₁, r₂⟫ + σ * ⟪r₂, A x_e₂⟫ - σ * ‖r₂‖ ^ 2 := by
    have hm := dwd_step2_mono hσ hμ hkk' (hu_upd (k + 1)) (hξ_upd (k + 1))
    dsimp only at hm
    have hvec : -(zSeq (k + 1) - σ • r₂) + zS = -z_e₁ + σ • r₂ := by dsimp only [z_e₁]; abel
    have hy_e : ySeq (k + 2) - yS = A x_e₂ - r₂ := by
      dsimp only [x_e₂, r₂, rAdmm]; rw [map_sub, hAxS]; abel
    rw [hvec, hy_e, inner_add_left, inner_neg_left, real_inner_smul_left,
      inner_sub_right z_e₁, inner_sub_right r₂, real_inner_self_eq_norm_sq] at hm
    linarith only [hm]
  have hx_ip : ⟪x_e₂, Shat d₂⟫ ≤
      ⟪z_e₁, r₂⟫ - σ * ‖r₂‖ ^ 2 - σ * ⟪Δy₂, A x_e₂⟫ + ⟪δSeq (k + 1), x_e₂⟫ := by
    have hip := congr_arg (fun v ↦ ⟪x_e₂, v⟫) herr2
    rw [inner_add_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (z_e₁ - σ • r₂ - σ • Δy₂) (A x_e₂),
      inner_sub_left (z_e₁ - σ • r₂) (σ • Δy₂) (A x_e₂),
      inner_sub_left z_e₁ (σ • r₂) (A x_e₂),
      real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (WithLp.toLp 2 (0, gradP (k + 2) - gradPS)) x_e₂,
      real_inner_comm (δSeq (k + 1)) x_e₂] at hip
    linarith only [hip, hgrad_mono, hmono]
  have hy_pol : -2 * σ * ⟪Δy₂, A x_e₂⟫ =
      -2 * σ * ⟪Δy₂, r₂⟫ - σ * ‖ySeq (k + 2) - yS‖ ^ 2 +
        σ * ‖ySeq (k + 1) - yS‖ ^ 2 - σ * ‖Δy₂‖ ^ 2 := by
    have hAx : A x_e₂ = r₂ + (ySeq (k + 2) - yS) := by
      dsimp only [x_e₂, r₂, rAdmm]; rw [map_sub, hAxS]; abel
    have hpol : ‖ySeq (k + 1) - yS‖ ^ 2 = ‖(ySeq (k + 2) - yS) - Δy₂‖ ^ 2 := by
      congr 1; dsimp only [Δy₂]; abel_nf
    rw [hAx, inner_add_right, hpol, norm_sub_sq_real (ySeq (k + 2) - yS) Δy₂,
      real_inner_comm Δy₂ (ySeq (k + 2) - yS)]
    ring
  have hz_step : z_e₂ = z_e₁ - (τ * σ) • r₂ := by
    dsimp only [z_e₂, z_e₁, r₂]; rw [hz_succ (k + 1)]; abel
  have hnorm_z : (1 / (τ * σ)) * ‖z_e₁‖ ^ 2 - (1 / (τ * σ)) * ‖z_e₂‖ ^ 2 =
      2 * ⟪z_e₁, r₂⟫ - τ * σ * ‖r₂‖ ^ 2 := by
    rw [hz_step, norm_sub_sq_real z_e₁ ((τ * σ) • r₂), norm_smul,
      Real.norm_of_nonneg (mul_pos hτ₀ hσ).le, real_inner_smul_right]
    field_simp [(mul_pos hτ₀ hσ).ne']; ring
  have hS_pol : 2 * ⟪x_e₂, Shat d₂⟫ = ⟪x_e₂, Shat x_e₂⟫ - ⟪x_e₁, Shat x_e₁⟫ + ⟪d₂, Shat d₂⟫ := by
    have hd : d₂ = x_e₂ - x_e₁ := by dsimp only [d₂, dSeq, x_e₁, x_e₂]; abel
    have hcomm : ⟪x_e₁, Shat x_e₂⟫ = ⟪x_e₂, Shat x_e₁⟫ := by
      rw [real_inner_comm (Shat x_e₂) x_e₁, ← ContinuousLinearMap.adjoint_inner_right,
        hShat_sa.adjoint_eq]
    rw [hd, map_sub]
    simp only [inner_sub_left, inner_sub_right]
    rw [hcomm]; ring
  have hc2 := dwd_step2_consec_mono hσ hμ (hu_upd k) (hξ_upd k) (hu_upd (k + 1)) (hξ_upd (k + 1))
  dsimp only at hc2
  have hc2' : 0 ≤ σ * ⟪Δy₂, r₂⟫ - (1 - τ) * σ * ⟪Δy₂, r₁⟫ := by
    have hdiff_z : (zSeq (k + 1) - σ • r₂) - (zSeq k - σ • r₁) =
        -((σ • r₂) - ((1 - τ) * σ) • r₁) := by
      rw [hz_succ k]; module
    have hy_neg : ySeq (k + 1) - ySeq (k + 2) = -Δy₂ := by dsimp only [Δy₂]; abel
    rw [hdiff_z, hy_neg, inner_neg_left, inner_neg_right, neg_neg, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm Δy₂ r₂,
      real_inner_comm Δy₂ r₁] at hc2
    linarith only [hc2]
  have hy_norm_sq : σ * ‖Δy₂ + (1 - τ) • r₁‖ ^ 2 =
      σ * ‖Δy₂‖ ^ 2 + 2 * (1 - τ) * σ * ⟪Δy₂, r₁⟫ + (1 - τ) ^ 2 * σ * ‖r₁‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    ring
  have hr2_split : (2 - τ) * σ * ‖r₂‖ ^ 2 =
      ((1 + τ - τ ^ 2) * σ) * ‖r₂‖ ^ 2 + ((1 - τ) ^ 2 * σ) * ‖r₂‖ ^ 2 := by ring
  linarith only [hx_ip, hy_pol, hnorm_z, hS_pol, hc2', hy_norm_sq, hr2_split]

private lemma gronwall_step_of_quad {d_k p_k p_k1 e_k : ℝ}
    (hd : 0 ≤ d_k) (hpk : 0 ≤ p_k) (hpk1 : 0 ≤ p_k1) (he0 : 0 ≤ e_k) (he1 : e_k ≤ 1 / 4)
    (hq : (3 / 4) * d_k + (1 - e_k) * p_k1 ≤ p_k + e_k) :
    p_k1 ≤ (1 + 4 * e_k) * p_k + 3 * e_k := by
  have hq1 : (1 - e_k) * p_k1 ≤ p_k + e_k := by linarith only [hq, hd]
  have hinv : 1 ≤ (1 - e_k) * (1 + 2 * e_k) := by nlinarith only [he0, he1]
  have hmul := mul_le_mul_of_nonneg_right hq1 (by linarith only [he0] : 0 ≤ 1 + 2 * e_k)
  nlinarith only [he0, he1, hinv, hmul, hpk, hpk1]

private lemma tele_step_of_quad {d_j p_j p_j1 e_j M_E : ℝ}
    (hpj1_le : p_j1 ≤ M_E) (hej : 0 ≤ e_j)
    (hq : (3 / 4) * d_j + (1 - e_j) * p_j1 ≤ p_j + e_j) :
    (3 / 4) * d_j ≤ p_j - p_j1 + (1 + M_E) * e_j := by
  nlinarith only [hq, hpj1_le, hej]

private lemma sum_bound_of_tele {sD p0 pm sE tE M_E : ℝ}
    (hsum1 : (3 / 4) * sD ≤ p0 - pm + (1 + M_E) * sE)
    (hη_bound : sE ≤ tE) (hpm_nn : 0 ≤ pm) (hM_E_nn : 0 ≤ M_E) :
    sD ≤ (4 / 3) * (p0 + (1 + M_E) * tE) := by
  nlinarith only [hsum1, hη_bound, hpm_nn, hM_E_nn]

private lemma coerc_err_bound {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {A : X →L[ℝ] Y} {Shat₀ Shat : X →L[ℝ] X}
    {σ cPos cR Dk φk1 : ℝ} (hσ : 0 < σ) (hcPos : 0 < cPos) (hcR : 0 < cR)
    (hDk : 0 ≤ Dk) (hφk1 : 0 ≤ φk1)
    (hcoerc : ∀ x, cPos * ‖x‖ ^ 2 ≤ σ * ‖A x‖ ^ 2 + ⟪x, Shat₀ x⟫)
    (hShat_le : ∀ x, ⟪x, Shat₀ x⟫ ≤ ⟪x, Shat x⟫)
    (hShat_psd : ∀ x, 0 ≤ ⟪x, Shat x⟫)
    {x2 xS : X} {y2 yS : Y} (hAxS : A xS = yS)
    (hD : cR * ‖A x2 - y2‖ ^ 2 ≤ Dk)
    (hφ_y : σ * ‖y2 - yS‖ ^ 2 ≤ φk1)
    (hφ_S : ⟪x2 - xS, Shat (x2 - xS)⟫ ≤ φk1) :
    ‖x2 - xS‖ ≤ (Real.sqrt (σ / cPos) * Real.sqrt (1 / cR)) * Real.sqrt Dk +
      (Real.sqrt (σ / cPos) * Real.sqrt (1 / σ) + Real.sqrt (1 / cPos)) * Real.sqrt φk1 := by
  have hsq_le_mul : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a ^ 2 ≤ c * b → a ≤ Real.sqrt c * Real.sqrt b := by
    intro a b c ha hb hc hsq
    have h1 : a ^ 2 ≤ (Real.sqrt c * Real.sqrt b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hb]; exact hsq
    have hprod_nn : 0 ≤ Real.sqrt c * Real.sqrt b :=
      mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg b)
    nlinarith only [ha, h1, hprod_nn]
  have hr_le : ‖A x2 - y2‖ ≤ Real.sqrt (1 / cR) * Real.sqrt Dk := by
    apply hsq_le_mul (norm_nonneg _) hDk (by positivity)
    rw [one_div_mul_eq_div, le_div_iff₀ hcR]; linarith only [hD]
  have hy_le : ‖y2 - yS‖ ≤ Real.sqrt (1 / σ) * Real.sqrt φk1 := by
    apply hsq_le_mul (norm_nonneg _) hφk1 (by positivity)
    rw [one_div_mul_eq_div, le_div_iff₀ hσ]; linarith only [hφ_y]
  have hS_le : Real.sqrt ⟪x2 - xS, Shat (x2 - xS)⟫ ≤ Real.sqrt φk1 :=
    Real.sqrt_le_sqrt hφ_S
  have hAx_le : ‖A (x2 - xS)‖ ≤
      Real.sqrt (1 / cR) * Real.sqrt Dk + Real.sqrt (1 / σ) * Real.sqrt φk1 := by
    have heq : A (x2 - xS) = (A x2 - y2) + (y2 - yS) := by
      rw [map_sub, hAxS]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hr_le hy_le)
  set B1 : ℝ := Real.sqrt (1 / cR) * Real.sqrt Dk + Real.sqrt (1 / σ) * Real.sqrt φk1
  set B2 : ℝ := ⟪x2 - xS, Shat (x2 - xS)⟫
  have hB1_nn : 0 ≤ B1 := by positivity
  have hB2_nn : 0 ≤ B2 := hShat_psd _
  have hc0 := hcoerc (x2 - xS)
  have hs0 := hShat_le (x2 - xS)
  have hA2 : σ * ‖A (x2 - xS)‖ ^ 2 ≤ σ * B1 ^ 2 :=
    mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB1_nn])) hσ.le
  have h1 : cPos * ‖x2 - xS‖ ^ 2 ≤ σ * B1 ^ 2 + B2 := by
    linarith only [hc0, hs0, hA2]
  have h2 : ‖x2 - xS‖ ^ 2 ≤ (σ / cPos) * B1 ^ 2 + (1 / cPos) * B2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hcPos]
    linarith only [h1]
  have h3 : (Real.sqrt (σ / cPos) * B1 + Real.sqrt (1 / cPos) * Real.sqrt B2) ^ 2 =
      (σ / cPos) * B1 ^ 2 + (1 / cPos) * B2 +
        2 * Real.sqrt (σ / cPos) * B1 * Real.sqrt (1 / cPos) * Real.sqrt B2 := by
    calc (Real.sqrt (σ / cPos) * B1 + Real.sqrt (1 / cPos) * Real.sqrt B2) ^ 2
        = Real.sqrt (σ / cPos) ^ 2 * B1 ^ 2 + Real.sqrt (1 / cPos) ^ 2 * Real.sqrt B2 ^ 2 +
          2 * Real.sqrt (σ / cPos) * B1 * Real.sqrt (1 / cPos) * Real.sqrt B2 := by ring
      _ = (σ / cPos) * B1 ^ 2 + (1 / cPos) * B2 +
          2 * Real.sqrt (σ / cPos) * B1 * Real.sqrt (1 / cPos) * Real.sqrt B2 := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hB2_nn]
  have hcross : 0 ≤ 2 * Real.sqrt (σ / cPos) * B1 * Real.sqrt (1 / cPos) * Real.sqrt B2 := by
    positivity
  have hnorm_le : ‖x2 - xS‖ ≤
      Real.sqrt (σ / cPos) * B1 + Real.sqrt (1 / cPos) * Real.sqrt B2 := by
    have hnn1 : 0 ≤ ‖x2 - xS‖ := norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt (σ / cPos) * B1 + Real.sqrt (1 / cPos) * Real.sqrt B2 := by
      positivity
    nlinarith only [h2, h3, hcross, hnn1, hnn2]
  have hfinal : Real.sqrt (σ / cPos) * B1 + Real.sqrt (1 / cPos) * Real.sqrt φk1 =
      (Real.sqrt (σ / cPos) * Real.sqrt (1 / cR)) * Real.sqrt Dk +
      (Real.sqrt (σ / cPos) * Real.sqrt (1 / σ) + Real.sqrt (1 / cPos)) * Real.sqrt φk1 := by
    dsimp only [B1]; ring
  have hsqrt_le : Real.sqrt (1 / cPos) * Real.sqrt B2 ≤
      Real.sqrt (1 / cPos) * Real.sqrt φk1 :=
    mul_le_mul_of_nonneg_left hS_le (Real.sqrt_nonneg (1 / cPos))
  linarith only [hnorm_le, hsqrt_le, hfinal]

/-- Uniform energy upper bound, Gronwall recursion step, and summable dissipation for the
Lyapunov functional centered at any reformulated KKT point. -/
theorem lyapunov_asymptotics {d n : ℕ} {q C : ℝ} (hq : 0 < q)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {T : Matrix (Fin d) (Fin d) ℝ}
    {y : Fin n → ℝ} {μ σ τ cPos Cδ : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ) (hτ₀ : 0 < τ)
    (hτ₁ : τ < (1 + Real.sqrt 5) / 2) (hcPos : 0 < cPos) (hCδ : 0 ≤ Cδ)
    {ε : ℕ → ℝ} (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hcoerc : ∀ x : WithLp 2 (AlgoX₁ d × AlgoX₂ n),
      cPos * ‖x‖ ^ 2 ≤ σ * ‖algoJointA Z y μ x‖ ^ 2 +
        ⟪x, Optimization.sgsProxOp
          (algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ)))
          (σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))) x⟫)
    (hM_psd : ∀ x : WithLp 2 (AlgoX₁ d × AlgoX₂ n), 0 ≤ ⟪x, @algoBlockM d n T σ x⟫)
    {Shat : WithLp 2 (AlgoX₁ d × AlgoX₂ n) →L[ℝ] WithLp 2 (AlgoX₁ d × AlgoX₂ n)}
    (hShat_def : Shat = @algoBlockM d n T σ +
      Optimization.sgsProxOp
        (algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ)))
        (σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))))
    (hShat_sa : IsSelfAdjoint Shat) (hShat_psd : ∀ x, 0 ≤ ⟪x, Shat x⟫)
    {r ξ α : ℕ → Fin n → ℝ} {w u ρ : ℕ → EuclideanSpace ℝ (Fin d)} {β : ℕ → ℝ}
    {δSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n)}
    (hδ_norm : ∀ k, ‖δSeq k‖ ≤ Cδ * ε k)
    (hr_pos : ∀ k : ℕ, ∀ i : Fin n, 0 < r (k + 1) i)
    (hu_upd : ∀ k : ℕ, u (k + 1) = step2UpdateU σ μ (w (k + 1)) (ρ k))
    (hξ_upd : ∀ k : ℕ,
      ξ (k + 1) = step2UpdateXi C σ e Z y (r (k + 1)) (w (k + 1)) (β (k + 1)) (α k))
    (hα_upd : ∀ k : ℕ,
      α (k + 1) = step3UpdateAlpha Z y σ τ (r (k + 1)) (w (k + 1)) (β (k + 1)) (ξ (k + 1)) (α k))
    (hρ_upd : ∀ k : ℕ, ρ (k + 1) = step3UpdateRho (μ • 1) σ τ (w (k + 1)) (u (k + 1)) (ρ k))
    (hpert_eq : ∀ k : ℕ,
      Shat (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1))) -
        WithLp.toLp 2 (WithLp.toLp 2 (w k, β k), WithLp.toLp 2 (r k))) +
        WithLp.toLp 2 (0, WithLp.toLp 2 (fun i ↦ -(q / (r (k + 1) i) ^ (q + 1)))) =
        (algoJointA Z y μ).adjoint
          (WithLp.toLp 2 (WithLp.toLp 2 (α k), ρ k) -
            σ • (algoJointA Z y μ
              (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1)))) -
              WithLp.toLp 2 (-WithLp.toLp 2 (ξ k), μ • u k))) + δSeq k)
    {rS ξS : Fin n → ℝ} {wS uS : EuclideanSpace ℝ (Fin d)} {βS : ℝ}
    {αS : Fin n → ℝ} {ρS : EuclideanSpace ℝ (Fin d)}
    (hkk : IsReformulatedKKT q C e Z (μ • 1) y rS ξS wS uS βS αS ρS) :
    let A := algoJointA Z y μ
    let xSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
      fun m ↦ WithLp.toLp 2 (WithLp.toLp 2 (w m, β m), WithLp.toLp 2 (r m))
    let ySeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (-WithLp.toLp 2 (ξ m), μ • u m)
    let zSeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (WithLp.toLp 2 (α m), ρ m)
    let dSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n) := fun m ↦ xSeq (m + 1) - xSeq m
    let rAdmm : ℕ → AlgoY d n := fun m ↦ A (xSeq m) - ySeq m
    let xS : WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
      WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS)
    let yS : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξS, μ • uS)
    let zS : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 αS, ρS)
    let cR : ℝ := (1 + τ - τ ^ 2) * σ
    let φ : ℕ → ℝ := fun m ↦
      (1 / (τ * σ)) * ‖zSeq (m + 1) - zS‖ ^ 2 +
        ⟪xSeq (m + 1) - xS, Shat (xSeq (m + 1) - xS)⟫ +
        σ * ‖ySeq (m + 1) - yS‖ ^ 2 +
        (1 - τ) ^ 2 * σ * ‖rAdmm (m + 1)‖ ^ 2
    let D : ℕ → ℝ := fun m ↦
      ⟪dSeq (m + 1), Shat (dSeq (m + 1))⟫ +
        σ * ‖(ySeq (m + 2) - ySeq (m + 1)) + (1 - τ) • rAdmm (m + 1)‖ ^ 2 +
        cR * ‖rAdmm (m + 2)‖ ^ 2
    ∃ (M_E : ℝ) (η : ℕ → ℝ) (K₀ : ℕ),
      0 ≤ M_E ∧ (∀ k, φ k ≤ M_E) ∧ (∀ k, 0 ≤ η k) ∧ Summable η ∧
      (∀ k ≥ K₀, φ (k + 1) ≤ (1 + 4 * η k) * φ k + 3 * η k) ∧
      Summable D := by
  dsimp only
  have hcR : 0 < (1 + τ - τ ^ 2) * σ := mul_pos (golden_quad_pos_dwd hτ₀ hτ₁) hσ
  have hAxS : algoJointA Z y μ
      (WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS)) =
      WithLp.toLp 2 (-WithLp.toLp 2 ξS, μ • uS) := by
    have hkk' := hkk
    rw [isReformulatedKKT_def, isReformulatedFeasible_iff_isPrimalFeasible hμ,
      isPrimalFeasible_def] at hkk'
    rcases hkk' with ⟨⟨hwuS, hfeas_eq, _⟩, _⟩
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply WithLp.ofLp_injective 2; ext i
      have hi := hfeas_eq i
      simp only [algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_neg,
        Pi.add_apply, Pi.neg_apply]
      linarith
    · simp only [algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, WithLp.ofLp_add, Prod.snd_add, add_zero, hwuS]
  have hlyap_raw : ∀ k : ℕ,
      ⟪(WithLp.toLp 2 (WithLp.toLp 2 (w (k + 2), β (k + 2)), WithLp.toLp 2 (r (k + 2))) :
          WithLp 2 (AlgoX₁ d × AlgoX₂ n)) -
          WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1))),
        Shat (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 2), β (k + 2)), WithLp.toLp 2 (r (k + 2))) -
          WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1))))⟫ +
        σ * ‖(WithLp.toLp 2 (-WithLp.toLp 2 (ξ (k + 2)), μ • u (k + 2)) : AlgoY d n) -
          WithLp.toLp 2 (-WithLp.toLp 2 (ξ (k + 1)), μ • u (k + 1)) +
          (1 - τ) • (algoJointA Z y μ
            (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1)))) -
            WithLp.toLp 2 (-WithLp.toLp 2 (ξ (k + 1)), μ • u (k + 1)))‖ ^ 2 +
        ((1 + τ - τ ^ 2) * σ) * ‖algoJointA Z y μ
          (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 2), β (k + 2)), WithLp.toLp 2 (r (k + 2)))) -
          WithLp.toLp 2 (-WithLp.toLp 2 (ξ (k + 2)), μ • u (k + 2))‖ ^ 2 +
        ((1 / (τ * σ)) * ‖(WithLp.toLp 2 (WithLp.toLp 2 (α (k + 2)), ρ (k + 2)) : AlgoY d n) -
            WithLp.toLp 2 (WithLp.toLp 2 αS, ρS)‖ ^ 2 +
          ⟪(WithLp.toLp 2 (WithLp.toLp 2 (w (k + 2), β (k + 2)), WithLp.toLp 2 (r (k + 2))) :
              WithLp 2 (AlgoX₁ d × AlgoX₂ n)) -
              WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS),
            Shat (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 2), β (k + 2)), WithLp.toLp 2 (r (k + 2))) -
              WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS))⟫ +
          σ * ‖(WithLp.toLp 2 (-WithLp.toLp 2 (ξ (k + 2)), μ • u (k + 2)) : AlgoY d n) -
              WithLp.toLp 2 (-WithLp.toLp 2 ξS, μ • uS)‖ ^ 2 +
          (1 - τ) ^ 2 * σ * ‖algoJointA Z y μ
            (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 2), β (k + 2)), WithLp.toLp 2 (r (k + 2)))) -
            WithLp.toLp 2 (-WithLp.toLp 2 (ξ (k + 2)), μ • u (k + 2))‖ ^ 2) ≤
        ((1 / (τ * σ)) * ‖(WithLp.toLp 2 (WithLp.toLp 2 (α (k + 1)), ρ (k + 1)) : AlgoY d n) -
            WithLp.toLp 2 (WithLp.toLp 2 αS, ρS)‖ ^ 2 +
          ⟪(WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1))) :
              WithLp 2 (AlgoX₁ d × AlgoX₂ n)) -
              WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS),
            Shat (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1))) -
              WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS))⟫ +
          σ * ‖(WithLp.toLp 2 (-WithLp.toLp 2 (ξ (k + 1)), μ • u (k + 1)) : AlgoY d n) -
              WithLp.toLp 2 (-WithLp.toLp 2 ξS, μ • uS)‖ ^ 2 +
          (1 - τ) ^ 2 * σ * ‖algoJointA Z y μ
            (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1)))) -
            WithLp.toLp 2 (-WithLp.toLp 2 (ξ (k + 1)), μ • u (k + 1))‖ ^ 2) +
        2 * ⟪δSeq (k + 1),
          (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 2), β (k + 2)), WithLp.toLp 2 (r (k + 2))) :
            WithLp 2 (AlgoX₁ d × AlgoX₂ n)) -
            WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS)⟫ :=
    lyapunov_one_step hq hμ hσ hτ₀ hShat_sa hr_pos hu_upd hξ_upd hα_upd hρ_upd hpert_eq hkk
  let A := algoJointA Z y μ
  let xSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n) := fun m ↦
    WithLp.toLp 2 (WithLp.toLp 2 (w m, β m), WithLp.toLp 2 (r m))
  let ySeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (-WithLp.toLp 2 (ξ m), μ • u m)
  let zSeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (WithLp.toLp 2 (α m), ρ m)
  let xS : WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
    WithLp.toLp 2 (WithLp.toLp 2 (wS, βS), WithLp.toLp 2 rS)
  let yS : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξS, μ • uS)
  let zS : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 αS, ρS)
  let cR : ℝ := (1 + τ - τ ^ 2) * σ
  let φ : ℕ → ℝ := fun m ↦
    (1 / (τ * σ)) * ‖zSeq (m + 1) - zS‖ ^ 2 +
      ⟪xSeq (m + 1) - xS, Shat (xSeq (m + 1) - xS)⟫ +
      σ * ‖ySeq (m + 1) - yS‖ ^ 2 +
      (1 - τ) ^ 2 * σ * ‖A (xSeq (m + 1)) - ySeq (m + 1)‖ ^ 2
  let D : ℕ → ℝ := fun m ↦
    ⟪xSeq (m + 2) - xSeq (m + 1), Shat (xSeq (m + 2) - xSeq (m + 1))⟫ +
      σ * ‖(ySeq (m + 2) - ySeq (m + 1)) + (1 - τ) • (A (xSeq (m + 1)) - ySeq (m + 1))‖ ^ 2 +
      cR * ‖A (xSeq (m + 2)) - ySeq (m + 2)‖ ^ 2
  have hlyap_all : ∀ k : ℕ, D k + φ (k + 1) ≤ φ k + 2 * ⟪δSeq (k + 1), xSeq (k + 2) - xS⟫ :=
    hlyap_raw
  have hφ_nn : ∀ m, 0 ≤ φ m := fun m ↦ by
    dsimp only [φ]
    have h1 : 0 ≤ (1 / (τ * σ)) * ‖zSeq (m + 1) - zS‖ ^ 2 := by positivity
    have h2 : 0 ≤ ⟪xSeq (m + 1) - xS, Shat (xSeq (m + 1) - xS)⟫ := hShat_psd _
    have h3 : 0 ≤ σ * ‖ySeq (m + 1) - yS‖ ^ 2 := by positivity
    have h4 : 0 ≤ (1 - τ) ^ 2 * σ * ‖A (xSeq (m + 1)) - ySeq (m + 1)‖ ^ 2 := by positivity
    linarith only [h1, h2, h3, h4]
  have hD_nn : ∀ m, 0 ≤ D m := fun m ↦ by
    dsimp only [D]
    have h1 := hShat_psd (xSeq (m + 2) - xSeq (m + 1))
    have h2 : 0 ≤ σ * ‖(ySeq (m + 2) - ySeq (m + 1)) +
        (1 - τ) • (A (xSeq (m + 1)) - ySeq (m + 1))‖ ^ 2 := by positivity
    have h3 : 0 ≤ cR * ‖A (xSeq (m + 2)) - ySeq (m + 2)‖ ^ 2 := by positivity
    linarith only [h1, h2, h3]
  let C_D : ℝ := Real.sqrt (σ / cPos) * Real.sqrt (1 / cR)
  let C_E : ℝ := Real.sqrt (σ / cPos) * Real.sqrt (1 / σ) + Real.sqrt (1 / cPos)
  have hC_D_nn : 0 ≤ C_D := by positivity
  have hC_E_nn : 0 ≤ C_E := by positivity
  have hShat_le : ∀ x : WithLp 2 (AlgoX₁ d × AlgoX₂ n),
      ⟪x, Optimization.sgsProxOp
        (algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ)))
        (σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))) x⟫ ≤ ⟪x, Shat x⟫ := by
    intro x
    rw [hShat_def, add_apply, inner_add_right]
    have hm := hM_psd x
    linarith only [hm]
  have hx_bound : ∀ k : ℕ,
      ‖xSeq (k + 2) - xS‖ ≤ C_D * Real.sqrt (D k) + C_E * Real.sqrt (φ (k + 1)) := by
    intro k
    refine coerc_err_bound (y2 := ySeq (k + 2)) hσ hcPos hcR (hD_nn k) (hφ_nn (k + 1))
      hcoerc hShat_le hShat_psd hAxS ?_ ?_ ?_
    · dsimp only [D]
      have hs1 := hShat_psd (xSeq (k + 2) - xSeq (k + 1))
      have hs2 : 0 ≤ σ * ‖(ySeq (k + 2) - ySeq (k + 1)) +
          (1 - τ) • (A (xSeq (k + 1)) - ySeq (k + 1))‖ ^ 2 := by positivity
      linarith only [hs1, hs2]
    · dsimp only [φ]
      have hs1 := hShat_psd (xSeq (k + 2) - xS)
      have hs2 : 0 ≤ (1 / (τ * σ)) * ‖zSeq (k + 2) - zS‖ ^ 2 := by positivity
      have hs3 : 0 ≤ (1 - τ) ^ 2 * σ * ‖A (xSeq (k + 2)) - ySeq (k + 2)‖ ^ 2 := by positivity
      linarith only [hs1, hs2, hs3]
    · dsimp only [φ]
      have hs1 : 0 ≤ (1 / (τ * σ)) * ‖zSeq (k + 2) - zS‖ ^ 2 := by positivity
      have hs2 : 0 ≤ σ * ‖ySeq (k + 2) - yS‖ ^ 2 := by positivity
      have hs3 : 0 ≤ (1 - τ) ^ 2 * σ * ‖A (xSeq (k + 2)) - ySeq (k + 2)‖ ^ 2 := by positivity
      linarith only [hs1, hs2, hs3]
  let η : ℕ → ℝ := fun k ↦
    (2 * C_D * (Cδ * ε (k + 1))) ^ 2 + 2 * C_E * (Cδ * ε (k + 1))
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by
    dsimp only [η]; have := hε_nn (k + 1); positivity
  have hε_shift : Summable (fun k ↦ ε (k + 1)) := (summable_nat_add_iff 1).mpr hε_sum
  have hη_sum : Summable η := by
    have hε_t0 : Tendsto (fun k ↦ ε (k + 1)) atTop (𝓝 0) := hε_shift.tendsto_atTop_zero
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hε_t0.eventually (Iic_mem_nhds zero_lt_one))
    have hsq_sum : Summable (fun k ↦ (2 * C_D * (Cδ * ε (k + 1))) ^ 2) := by
      rw [← summable_nat_add_iff K₁]
      refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff K₁).mpr (hε_shift.mul_left ((2 * C_D * Cδ) ^ 2)))
      have h1 : 0 ≤ ε (k + K₁ + 1) := hε_nn _
      have h2 : ε (k + K₁ + 1) ≤ 1 := hK₁ (k + K₁) (Nat.le_add_left K₁ k)
      have heq : (2 * C_D * (Cδ * ε (k + K₁ + 1))) ^ 2 =
          (2 * C_D * Cδ) ^ 2 * (ε (k + K₁ + 1) ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    exact hsq_sum.add ((hε_shift.mul_left Cδ).mul_left (2 * C_E))
  have h_quad : ∀ k : ℕ, (3 / 4) * D k + (1 - η k) * φ (k + 1) ≤ φ k + η k := by
    intro k
    have hlyap : D k + φ (k + 1) ≤ φ k + 2 * ⟪δSeq (k + 1), xSeq (k + 2) - xS⟫ :=
      hlyap_all k
    have hip : 2 * ⟪δSeq (k + 1), xSeq (k + 2) - xS⟫ ≤
        (1 / 4) * D k + η k * (1 + φ (k + 1)) := by
      have h1 : 2 * ⟪δSeq (k + 1), xSeq (k + 2) - xS⟫ ≤
          2 * ‖δSeq (k + 1)‖ * ‖xSeq (k + 2) - xS‖ := by
        have hcs := real_inner_le_norm (δSeq (k + 1)) (xSeq (k + 2) - xS)
        linarith
      have h2 : 2 * ‖δSeq (k + 1)‖ * ‖xSeq (k + 2) - xS‖ ≤
          (2 * C_D * (Cδ * ε (k + 1))) * Real.sqrt (D k) +
          (2 * C_E * (Cδ * ε (k + 1))) * Real.sqrt (φ (k + 1)) := by
        have hδ := hδ_norm (k + 1)
        have hx := hx_bound k
        have hε1 : 0 ≤ 2 * (Cδ * ε (k + 1)) := by have := hε_nn (k + 1); positivity
        have h3 : 2 * ‖δSeq (k + 1)‖ * ‖xSeq (k + 2) - xS‖ ≤
            2 * (Cδ * ε (k + 1)) * (C_D * Real.sqrt (D k) + C_E * Real.sqrt (φ (k + 1))) := by
          gcongr
        linarith
      have h3 : (2 * C_D * (Cδ * ε (k + 1))) * Real.sqrt (D k) ≤
          (1 / 4) * D k + (2 * C_D * (Cδ * ε (k + 1))) ^ 2 := amgm_sqrt_mul (hD_nn k)
      have h4 : (2 * C_E * (Cδ * ε (k + 1))) * Real.sqrt (φ (k + 1)) ≤
          (2 * C_E * (Cδ * ε (k + 1))) * (1 + φ (k + 1)) :=
        mul_le_mul_of_nonneg_left (sqrt_le_one_add (hφ_nn (k + 1)))
          (by have := hε_nn (k + 1); positivity)
      have h5 : (2 * C_D * (Cδ * ε (k + 1))) ^ 2 ≤
          (2 * C_D * (Cδ * ε (k + 1))) ^ 2 * (1 + φ (k + 1)) := by
        nlinarith [sq_nonneg (2 * C_D * (Cδ * ε (k + 1))), hφ_nn (k + 1)]
      have hη_eq : η k = (2 * C_D * (Cδ * ε (k + 1))) ^ 2 + 2 * C_E * (Cδ * ε (k + 1)) := rfl
      linarith only [h1, h2, h3, h4, h5, hη_eq]
    linarith only [hlyap, hip]
  have hη_t0 : Tendsto η atTop (𝓝 0) := hη_sum.tendsto_atTop_zero
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hη_t0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have hstep_gronwall : ∀ k ≥ K₀, φ (k + 1) ≤ (1 + 4 * η k) * φ k + 3 * η k := fun k hk ↦
    gronwall_step_of_quad (hD_nn k) (hφ_nn k) (hφ_nn (k + 1)) (hη_nn k) (hK₀ k hk) (h_quad k)
  obtain ⟨M_E, hM_E_nn, hφ_le⟩ := gronwall_energy_bound K₀ hφ_nn hη_nn hη_sum hstep_gronwall
  have hD_sum : Summable D := by
    refine summable_of_sum_range_le (c := (4 / 3) * (φ 0 + (1 + M_E) * ∑' i, η i))
      hD_nn fun m ↦ ?_
    have hsum1 : ∑ j ∈ Finset.range m, (3 / 4) * D j ≤
        ∑ j ∈ Finset.range m, (φ j - φ (j + 1) + (1 + M_E) * η j) :=
      Finset.sum_le_sum fun j _ ↦
        tele_step_of_quad (hφ_le (j + 1)) (hη_nn j) (h_quad j)
    have hrhs : ∑ j ∈ Finset.range m, (φ j - φ (j + 1) + (1 + M_E) * η j) =
        φ 0 - φ m + (1 + M_E) * ∑ j ∈ Finset.range m, η j := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' φ m, ← Finset.mul_sum]
    rw [← Finset.mul_sum, hrhs] at hsum1
    exact sum_bound_of_tele hsum1 (hη_sum.sum_le_tsum _ fun j _ ↦ hη_nn j)
      (hφ_nn m) hM_E_nn
  exact ⟨M_E, η, K₀, hM_E_nn, hφ_le, hη_nn, hη_sum, hstep_gronwall, hD_sum⟩

end

end Papers.arxiv_2305_12019
