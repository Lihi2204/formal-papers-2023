module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01971.Problem
public import Papers.arxiv_2310_01971.SQPAlgorithm
public import Papers.arxiv_2310_01971.SQPSubproblemAndMerit
public import Papers.arxiv_2310_01971.SequentialOptimality

import PaperLib.Optimization.Conic.LorentzJordan

/-!
# Infinitely Many V- or O-Iterates Convergence of Algorithm 3 (`main.tex:1474`)

Formalization of the infinitely-many V/O-iterate convergence branch of Section 5.2
(`main.tex`, line 1474) of Fukuda and Okabe (`arXiv:2310.01971`):

Under Assumption (d) alone (`I_{0, ε_{φ m}}(x^{φ m + 1}) = I_0(x^*)` and
`I_{B, ε_{φ m}}(x^{φ m + 1}) = I_B(x^*)` eventually), any accumulation point `x^*` along an
infinite subsequence of V- or O-iterates of Algorithm 3 (`alg:sqp`) is feasible and satisfies
`IsAKKT2`. The proof avoids any boundedness assumption on the multipliers by applying a
Schur-complement bound on `I_B(x^*) \ I_{BB, ε_k}` (`dotProduct_akkt2_soc_schur_le`,
`sqpHessianApprox_quadratic_le_akkt2Matrix_schur`) and invoking `isAKKT2_of_jordan_and_posSemidef`.

## Main declarations

In `Papers.«arxiv-2310.01971».SocpProblem`:
- `IsSqpAKKT2Seq.isAKKT2_of_infinitelyMany_VO`

## Source correspondence

Anchored to `main.tex`: Theorem 5.2 (lines 1458–1478), infinitely
many V- or O-iterates branch (line 1474).

## Formalization notes

None (see `Papers/arxiv-2310.01971/SQPRefutation.lean` and `README.md#formalization-notes` for the
overall
refutation of Theorem 5.2 in the finite V/O-iterates branch).
-/

public section

namespace Papers.arxiv_2310_01971

open Filter Set Matrix Optimization ProperCone
open scoped Topology BigOperators InnerProductSpace

namespace SocpProblem

section InfiniteVOConvergence

private lemma tendsto_zero_of_antitone_halving {a : ℕ → ℝ} (h0 : ∀ k, 0 ≤ a k)
    (hant : Antitone a) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hhalf : ∀ m, a (φ m + 1) ≤ (1 / 2 : ℝ) * a (φ m)) : Tendsto a atTop (𝓝 0) := by
  have hpow : ∀ m, a (φ m) ≤ (1 / 2 : ℝ) ^ m * a (φ 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      calc a (φ (m + 1)) ≤ a (φ m + 1) := hant (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self m)))
        _ ≤ (1 / 2 : ℝ) * a (φ m) := hhalf m
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * a (φ 0)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) * a (φ 0) := by ring
  have hsub : Tendsto (fun m ↦ (1 / 2 : ℝ) ^ m * a (φ 0)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (a (φ 0))
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε; obtain ⟨M, hM⟩ := hsub ε hε
  refine ⟨φ M, fun k hk ↦ ?_⟩
  have hM' := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (h0 (φ 0)))] at hM'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k)]
  exact (hant hk).trans_lt ((hpow M).trans_lt hM')

private lemma exists_subseq_or_of_forall {P Q : ℕ → Prop} (h : ∀ m, P m ∨ Q m) :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, P (ψ j)) ∨
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, Q (ψ j)) := by
  by_cases hinf : ∀ N : ℕ, ∃ m > N, P m
  · choose step hgt hP using fun N ↦ hinf N
    refine Or.inl ⟨Nat.rec (step 0) (fun _ prev ↦ step prev),
      strictMono_nat_of_lt_succ fun m ↦ hgt _, fun m ↦ ?_⟩
    cases m with | zero => exact hP 0 | succ m => exact hP _
  · push Not at hinf; obtain ⟨N, hN⟩ := hinf
    refine Or.inr ⟨fun j ↦ N + 1 + j, strictMono_nat_of_lt_succ fun _ ↦ by omega,
      fun j ↦ (h (N + 1 + j)).resolve_left (hN _ (by omega))⟩

private lemma tendsto_of_add_mul_tendsto_zero {κ : ℝ} (hκ : 0 < κ) {a b : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (h : Tendsto (fun j ↦ a j + κ * b j) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  refine ⟨squeeze_zero ha (fun j ↦ by linarith [mul_nonneg hκ.le (hb j)]) h, ?_⟩
  have hmul := squeeze_zero (fun j ↦ mul_nonneg hκ.le (hb j)) (fun j ↦ by linarith [ha j]) h
  simpa [hκ.ne'] using hmul.const_mul κ⁻¹

private lemma dotProduct_vecMulVec_mulVec_self_sq {m : ℕ} (v w : Fin m → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec v v *ᵥ w) = (v ⬝ᵥ w) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w v, sq]

private lemma dotProduct_transpose_mulVec_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma socBoundaryTilde_dot_lorentzSignature_sq {m : ℕ} (g u : Fin (m + 1) → ℝ) :
    (socBoundaryTilde g ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u)) ^ 2 =
      (‖WithLp.toLp 2 (socTail g)‖ * u 0 - socTail g ⬝ᵥ socTail u) ^ 2 := by
  rw [dotProduct_eq_head_add_socTail, socBoundaryTilde_zero, lorentzSignature_mulVec_zero,
    socTail_socBoundaryTilde, socTail_lorentzSignature_mulVec, dotProduct_neg, ← sub_eq_add_neg]

private lemma unit_socTail_dot_self_sq {m : ℕ} {g : EuclideanSpace ℝ (Fin (m + 1))}
    (hr : 0 < ‖WithLp.toLp 2 (socTail g.ofLp)‖) :
    let w₀ := ‖WithLp.toLp 2 (socTail g.ofLp)‖⁻¹ • socTail g.ofLp
    w₀ ⬝ᵥ w₀ = 1 := by
  intro w₀
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← norm_toLp_socTail_sq g.ofLp]
  field_simp [hr.ne']

private lemma sq_dotProduct_le_of_unit_tail {m : ℕ} {w v : Fin m → ℝ} (hw : w ⬝ᵥ w = 1) :
    (w ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 v)) 2
  rw [show ⟪WithLp.toLp 2 w, WithLp.toLp 2 v⟫_ℝ = w ⬝ᵥ v by
      simp [PiLp.inner_apply, dotProduct, mul_comm],
    mul_pow, show ‖WithLp.toLp 2 w‖ ^ 2 = 1 by rw [PiLp.norm_sq_eq_of_L2]; simpa [dotProduct, sq],
    show ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v by rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq],
    one_mul, sq_abs] at hsq
  exact hsq

private lemma dotProduct_akkt2_soc_schur_le {m : ℕ} {g : EuclideanSpace ℝ (Fin (m + 1))}
    (hr : 0 < ‖WithLp.toLp 2 (socTail g.ofLp)‖)
    {ρinv c φ : ℝ} (hc : 0 ≤ c) (hφ : 0 < φ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    let rVal := ‖WithLp.toLp 2 (socTail g.ofLp)‖
    let γ := ρinv + c ^ 2 / (2 * φ * rVal ^ 2)
    let gTilde := Matrix.lorentzSignature m *ᵥ socBoundaryTilde g.ofLp
    ρinv * (gTilde ⬝ᵥ u.ofLp) ^ 2 ≤
      -c * (u.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp)) +
        γ * (gTilde ⬝ᵥ u.ofLp) ^ 2 + φ * ‖u‖ ^ 2 := by
  intro rVal γ gTilde
  set w₀ := rVal⁻¹ • socTail g.ofLp
  set t := w₀ ⬝ᵥ socTail u.ofLp
  set s := socTail u.ofLp ⬝ᵥ socTail u.ofLp - t ^ 2
  have hw₀ : w₀ ⬝ᵥ w₀ = 1 := unit_socTail_dot_self_sq hr
  have hs_nn : 0 ≤ s := sub_nonneg.mpr (sq_dotProduct_le_of_unit_tail hw₀)
  have hgt_sq : (gTilde ⬝ᵥ u.ofLp) ^ 2 = rVal ^ 2 * (u.ofLp 0 - t) ^ 2 := by
    dsimp [gTilde]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.lorentzSignature_transpose m,
      Matrix.vecMul_transpose, dotProduct_comm,
      socBoundaryTilde_dot_lorentzSignature_sq g.ofLp u.ofLp]
    have htail_dot : socTail g.ofLp ⬝ᵥ socTail u.ofLp = rVal * t := by
      have hg : socTail g.ofLp = rVal • w₀ := by
        dsimp [w₀, rVal]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [hg, smul_dotProduct, smul_eq_mul]
    rw [htail_dot, ← mul_sub, mul_pow]
  have hlor : u.ofLp ⬝ᵥ (Matrix.lorentzSignature m *ᵥ u.ofLp) = u.ofLp 0 ^ 2 - (t ^ 2 + s) := by
    rw [dotProduct_eq_head_add_socTail, lorentzSignature_mulVec_zero,
      socTail_lorentzSignature_mulVec, dotProduct_neg]; dsimp [s, t]; ring
  have hnorm : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + (t ^ 2 + s) := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs]
    have hst : ∑ j : Fin m, u.ofLp j.succ ^ 2 = t ^ 2 + s := by
      dsimp [s]; simp [dotProduct, socTail_apply, sq]
    linarith
  rw [hgt_sq, hlor, hnorm]
  have hcancel : γ * (rVal ^ 2 * (u.ofLp 0 - t) ^ 2) -
      ρinv * (rVal ^ 2 * (u.ofLp 0 - t) ^ 2) = (c ^ 2 / (2 * φ)) * (u.ofLp 0 - t) ^ 2 := by
    dsimp [γ]
    rw [add_mul, add_sub_cancel_left]
    have hr2 : (rVal ^ 2)⁻¹ * rVal ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')
    calc (c ^ 2 / (2 * φ * rVal ^ 2)) * (rVal ^ 2 * (u.ofLp 0 - t) ^ 2)
        = (c ^ 2 / (2 * φ)) * ((rVal ^ 2)⁻¹ * rVal ^ 2) * (u.ofLp 0 - t) ^ 2 := by ring
      _ = (c ^ 2 / (2 * φ)) * (u.ofLp 0 - t) ^ 2 := by rw [hr2, mul_one]
  have hsq_id : (c ^ 2 / (2 * φ)) * (u.ofLp 0 - t) ^ 2 - c * (u.ofLp 0 ^ 2 - (t ^ 2 + s)) +
      φ * (u.ofLp 0 ^ 2 + (t ^ 2 + s)) =
      (φ / 2) * ((u.ofLp 0 + t) - (c / φ) * (u.ofLp 0 - t)) ^ 2 +
        (φ / 2) * (u.ofLp 0 - t) ^ 2 + (φ + c) * s := by
    field_simp [hφ.ne']; ring
  linarith [show 0 ≤ (φ / 2) * ((u.ofLp 0 + t) - (c / φ) * (u.ofLp 0 - t)) ^ 2 +
    (φ / 2) * (u.ofLp 0 - t) ^ 2 + (φ + c) * s by positivity]

private lemma sqpHessianApprox_quadratic_le_akkt2Matrix_schur {n p r : ℕ} {d : Fin r → ℕ}
    (P : SocpProblem n p r d) (xStar x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (ρ ε δ φ : ℝ)
    (heq0 : P.epsZeroActiveSet x ε = P.zeroActiveSet xStar)
    (heqB : P.epsBdPosActiveSet x ε = P.bdPosActiveSet xStar)
    (hω : ∀ i, ω i ∈ euclideanLorentz (d i))
    (hr_pos : ∀ i ∈ P.bdPosActiveSet xStar,
      0 < ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖)
    (hφ : 0 < φ) (dVec : EuclideanSpace ℝ (Fin n)) :
    let γ : Fin r → ℝ := by
      classical
      exact fun i ↦ if i ∈ P.bdPosActiveSet xStar ∧ i ∉ P.epsBdBothActiveSet x ω ε then
        1 / ρ + (ω i 0 / P.socCon i x 0) ^ 2 /
          (2 * φ * ‖WithLp.toLp 2 (socTail (P.socCon i x).ofLp)‖ ^ 2)
      else 1 / ρ
    let δ' : ℝ := by
      classical
      exact δ + ∑ i : Fin r,
        if i ∈ P.bdPosActiveSet xStar ∧ i ∉ P.epsBdBothActiveSet x ω ε then
          φ * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 else 0
    dVec.ofLp ⬝ᵥ ((P.sqpHessianApprox x μ ω ρ ε + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        dVec.ofLp) ≤
      dVec.ofLp ⬝ᵥ (P.akkt2Matrix xStar x μ ω (fun _ ↦ 1 / ρ) (fun _ ↦ 1 / ρ) γ δ' *ᵥ
        dVec.ofLp) := by
  classical
  intro γ δ'
  rw [P.sqpHessianApprox_eq x μ ω ρ ε, P.dotProduct_akkt2Matrix_mulVec]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have heq_eq : ∑ j : Fin p, (1 / ρ) * (dVec.ofLp ⬝ᵥ
      (Matrix.vecMulVec ((jacobianMatrix P.eqCon x).row j)
        ((jacobianMatrix P.eqCon x).row j) *ᵥ dVec.ofLp)) =
      ∑ j : Fin p, (1 / ρ) * ((fderiv ℝ P.eqCon x dVec).ofLp j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [dotProduct_vecMulVec_mulVec_self_sq]; congr 2
      change (jacobianMatrix P.eqCon x *ᵥ dVec.ofLp) j = (fderiv ℝ P.eqCon x dVec).ofLp j
      rw [jacobianMatrix_mulVec]
  have hzero_eq : ∑ i : Fin r, (dVec.ofLp ⬝ᵥ ((if i ∈ P.epsZeroActiveSet x ε then
      (1 / ρ) • ((jacobianMatrix (P.socCon i) x)ᵀ * jacobianMatrix (P.socCon i) x) else 0) *ᵥ
        dVec.ofLp)) = ∑ i : Fin r, (if i ∈ P.zeroActiveSet xStar then 1 / ρ else 0) *
        ‖fderiv ℝ (P.socCon i) x dVec‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heq0]; by_cases hi0 : i ∈ P.zeroActiveSet xStar
    · simp only [hi0, ↓reduceIte, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_apply, jacobianMatrix_mulVec,
        PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
    · simp [hi0]
  have hbd_rank1 : ∑ i : Fin r, dVec.ofLp ⬝ᵥ ((if i ∈ P.epsBdPosActiveSet x ε then
        (1 / ρ) • Matrix.vecMulVec ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp))
          ((jacobianMatrix (P.socCon i) x)ᵀ *ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp)) else 0) *ᵥ
        dVec.ofLp) = ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then 1 / ρ else 0) *
        (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heqB]; by_cases hiB : i ∈ P.bdPosActiveSet xStar
    · simp only [hiB, ↓reduceIte, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1; rw [dotProduct_vecMulVec_mulVec_self_sq]; congr 1
      rw [dotProduct_comm, dotProduct_transpose_mulVec_apply, jacobianMatrix_mulVec,
        ← Matrix.lorentzSignature_transpose (d i), dotProduct_transpose_mulVec_apply,
        Matrix.lorentzSignature_transpose, dotProduct_comm]
    · simp [hiB]
  have hdelta_eq : δ * (dVec.ofLp ⬝ᵥ dVec.ofLp) = δ * ‖dVec‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  rw [heq_eq, hzero_eq, hbd_rank1, hdelta_eq, P.sigmaTermAt_eq, Matrix.neg_mulVec,
    Matrix.sum_mulVec, dotProduct_neg, dotProduct_sum]
  have hδ'_expand : δ' * ‖dVec‖ ^ 2 = δ * ‖dVec‖ ^ 2 +
      ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar ∧ i ∉ P.epsBdBothActiveSet x ω ε then
        φ * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 else 0) * ‖dVec‖ ^ 2 := by
    dsimp only [δ']; rw [add_mul, Finset.sum_mul]
  rw [hδ'_expand]
  have hbd_le : -∑ i : Fin r, dVec.ofLp ⬝ᵥ ((if i ∈ P.epsBdBothActiveSet x ω ε then
        (ω i 0 / P.socCon i x 0) • ((jacobianMatrix (P.socCon i) x)ᵀ *
          Matrix.lorentzSignature (d i) * jacobianMatrix (P.socCon i) x) else 0) *ᵥ dVec.ofLp) +
      ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then 1 / ρ else 0) *
        (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ^ 2 ≤
      -∑ i : Fin r, dVec.ofLp ⬝ᵥ ((if i ∈ P.bdPosActiveSet xStar then
        (ω i 0 / P.socCon i x 0) • ((jacobianMatrix (P.socCon i) x)ᵀ *
          Matrix.lorentzSignature (d i) * jacobianMatrix (P.socCon i) x) else 0) *ᵥ dVec.ofLp) +
      ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar then γ i else 0) *
        (socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
          (Matrix.lorentzSignature (d i) *ᵥ (fderiv ℝ (P.socCon i) x dVec).ofLp)) ^ 2 +
      ∑ i : Fin r, (if i ∈ P.bdPosActiveSet xStar ∧ i ∉ P.epsBdBothActiveSet x ω ε then
        φ * ‖fderiv ℝ (P.socCon i) x‖ ^ 2 else 0) * ‖dVec‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hiB : i ∈ P.bdPosActiveSet xStar
    · have hiB' : i ∈ P.epsBdPosActiveSet x ε := by rwa [heqB]
      by_cases hiBB : i ∈ P.epsBdBothActiveSet x ω ε
      · simp only [hiB, hiBB, not_true_eq_false, and_false, ↓reduceIte, zero_mul, add_zero, γ,
          le_rfl]
      · simp only [hiB, hiBB, not_false_eq_true, and_self, ↓reduceIte, Matrix.zero_mulVec,
          dotProduct_zero, neg_zero, zero_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, γ]
        rw [mem_epsBdPosActiveSet_iff] at hiB'
        have hg0 : 0 < P.socCon i x 0 := hiB'.2
        have hω0 : 0 ≤ ω i 0 := (norm_nonneg _).trans (mem_euclideanLorentz_iff.mp (hω i))
        set uVec := fderiv ℝ (P.socCon i) x dVec
        have hlor_term : dVec.ofLp ⬝ᵥ (((jacobianMatrix (P.socCon i) x)ᵀ *
            Matrix.lorentzSignature (d i) * jacobianMatrix (P.socCon i) x) *ᵥ dVec.ofLp) =
            uVec.ofLp ⬝ᵥ (Matrix.lorentzSignature (d i) *ᵥ uVec.ofLp) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_apply,
            jacobianMatrix_mulVec, dotProduct_comm (Matrix.lorentzSignature (d i) *ᵥ _) _]
        rw [hlor_term]
        have hsch := dotProduct_akkt2_soc_schur_le (hr_pos i hiB) (ρinv := 1 / ρ)
          (div_nonneg hω0 hg0.le) hφ uVec
        dsimp only at hsch
        have hgt_eq : (Matrix.lorentzSignature (d i) *ᵥ socBoundaryTilde (P.socCon i x).ofLp) ⬝ᵥ
            uVec.ofLp = socBoundaryTilde (P.socCon i x).ofLp ⬝ᵥ
            (Matrix.lorentzSignature (d i) *ᵥ uVec.ofLp) := by
          rw [← Matrix.lorentzSignature_transpose (d i), Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, Matrix.lorentzSignature_transpose, dotProduct_comm]
        rw [hgt_eq] at hsch
        have hlip : ‖uVec‖ ^ 2 ≤ ‖fderiv ℝ (P.socCon i) x‖ ^ 2 * ‖dVec‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ (P.socCon i) x).le_opNorm dVec) 2
        have hφ_le := mul_le_mul_of_nonneg_left hlip hφ.le
        rw [← mul_assoc] at hφ_le
        linarith
    · have hiB' : i ∉ P.epsBdPosActiveSet x ε := by rwa [heqB]
      have hiBB : i ∉ P.epsBdBothActiveSet x ω ε :=
        fun h ↦ hiB' ((mem_epsBdBothActiveSet_iff P).mp h).1
      simp only [hiB, hiBB, false_and, ↓reduceIte, Matrix.zero_mulVec, dotProduct_zero, neg_zero,
        zero_mul, add_zero, γ, le_rfl]
  linarith

variable {n p r : ℕ} {d : Fin r → ℕ}

/-- If Algorithm 3 (`alg:sqp`) generates infinitely many V- or O-iterates along `φ` and
Assumption (d) holds along the accumulating V/O subsequence `x^{φ m + 1} → x^*`, then `x^*` is
feasible and satisfies `IsAKKT2` (`main.tex:1474`). -/
theorem IsSqpAKKT2Seq.isAKKT2_of_infinitelyMany_VO {P : SocpProblem n p r d}
    (hP : P.IsC2) (seq : P.IsSqpAKKT2Seq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hVO : ∀ m, seq.kind (φ m) = .V ∨ seq.kind (φ m) = .O)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun m ↦ seq.xSeq (φ m + 1)) atTop (𝓝 xStar))
    (hAssumpD : ∀ᶠ m in atTop,
      P.epsZeroActiveSet (seq.xSeq (φ m + 1)) (seq.εSeq (φ m)) = P.zeroActiveSet xStar ∧
      P.epsBdPosActiveSet (seq.xSeq (φ m + 1)) (seq.εSeq (φ m)) = P.bdPosActiveSet xStar) :
    P.IsFeasible xStar ∧ P.IsAKKT2 xStar := by
  classical
  have hbranch : ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun j ↦ P.feasViolation (seq.xSeq (φ (ψ j) + 1))) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ P.akkt2OptimalityMeasure (seq.xSeq (φ (ψ j) + 1))
        (seq.μBarSeq (φ (ψ j) + 1)) (seq.ωBarSeq (φ (ψ j) + 1))
        (seq.ρSeq (φ (ψ j))) (seq.εSeq (φ (ψ j)))) atTop (𝓝 0) := by
    rcases exists_subseq_or_of_forall hVO with ⟨ψ, hψ, hV⟩ | ⟨ψ, hψ, hO⟩
    · have hφ_lim : Tendsto seq.φSeq atTop (𝓝 0) :=
        tendsto_zero_of_antitone_halving (fun k ↦ (seq.phi_psi_gamma_pos k).1.le)
          seq.phi_antitone (hφ.comp hψ) fun j ↦ by
            have h1 := congrArg (fun t ↦ t.2.2.1) (seq.hvomf ((φ ∘ ψ) j))
            rw [vomfUpdate_def, ← seq.kind_def ((φ ∘ ψ) j)] at h1
            dsimp only [Function.comp_apply] at h1
            change seq.φSeq ((φ ∘ ψ) j + 1) = _ at h1
            rw [h1, Function.comp_apply, hV j]
      have hΦ_le : ∀ j, P.vomfPhi seq.κ (seq.xSeq (φ (ψ j) + 1)) (seq.μBarSeq (φ (ψ j) + 1))
          (seq.ωBarSeq (φ (ψ j) + 1)) (seq.ρSeq (φ (ψ j))) (seq.εSeq (φ (ψ j))) ≤
          (1 / 2 : ℝ) * seq.φSeq (φ (ψ j)) := fun j ↦ by
        by_cases h1 : P.vomfPhi seq.κ (seq.xSeq (φ (ψ j) + 1)) (seq.μBarSeq (φ (ψ j) + 1))
            (seq.ωBarSeq (φ (ψ j) + 1)) (seq.ρSeq (φ (ψ j))) (seq.εSeq (φ (ψ j))) ≤
            (1 / 2 : ℝ) * seq.φSeq (φ (ψ j))
        · exact h1
        · have hk := hV j
          rw [IsSqpAKKT2Seq.kind_def, vomfKind_def] at hk
          rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim] at hk; split_ifs at hk
      have hΦ_lim : Tendsto (fun j ↦ P.vomfPhi seq.κ (seq.xSeq (φ (ψ j) + 1))
          (seq.μBarSeq (φ (ψ j) + 1)) (seq.ωBarSeq (φ (ψ j) + 1))
          (seq.ρSeq (φ (ψ j))) (seq.εSeq (φ (ψ j)))) atTop (𝓝 0) := by
        have h1 := (hφ_lim.comp (hφ.comp hψ).tendsto_atTop).const_mul (1 / 2 : ℝ)
        rw [mul_zero] at h1
        exact squeeze_zero (fun j ↦ by
          rw [vomfPhi_apply]; exact add_nonneg (P.feasViolation_nonneg _)
            (mul_nonneg seq.hκ.1.le (P.akkt2OptimalityMeasure_nonneg _ _ _ _ _))) hΦ_le h1
      obtain ⟨hrV, hrO⟩ := tendsto_of_add_mul_tendsto_zero seq.hκ.1
        (fun _ ↦ P.feasViolation_nonneg _) (fun _ ↦ P.akkt2OptimalityMeasure_nonneg _ _ _ _ _)
        (hΦ_lim.congr fun j ↦ vomfPhi_apply _ _ _ _ _ _ _)
      exact ⟨ψ, hψ, hrV, hrO⟩
    · have hψ_lim : Tendsto seq.ψSeq atTop (𝓝 0) :=
        tendsto_zero_of_antitone_halving (fun k ↦ (seq.phi_psi_gamma_pos k).2.1.le)
          seq.psi_antitone (hφ.comp hψ) fun j ↦ by
            have h2 := congrArg (fun t ↦ t.2.2.2.1) (seq.hvomf ((φ ∘ ψ) j))
            rw [vomfUpdate_def, ← seq.kind_def ((φ ∘ ψ) j)] at h2
            dsimp only [Function.comp_apply] at h2
            change seq.ψSeq ((φ ∘ ψ) j + 1) = _ at h2
            rw [h2, Function.comp_apply, hO j]
      have hΨ_le : ∀ j, P.vomfPsi seq.κ (seq.xSeq (φ (ψ j) + 1)) (seq.μBarSeq (φ (ψ j) + 1))
          (seq.ωBarSeq (φ (ψ j) + 1)) (seq.ρSeq (φ (ψ j))) (seq.εSeq (φ (ψ j))) ≤
          (1 / 2 : ℝ) * seq.ψSeq (φ (ψ j)) := fun j ↦ by
        by_cases h2 : P.vomfPsi seq.κ (seq.xSeq (φ (ψ j) + 1)) (seq.μBarSeq (φ (ψ j) + 1))
            (seq.ωBarSeq (φ (ψ j) + 1)) (seq.ρSeq (φ (ψ j))) (seq.εSeq (φ (ψ j))) ≤
            (1 / 2 : ℝ) * seq.ψSeq (φ (ψ j))
        · exact h2
        · have hk := hO j
          rw [IsSqpAKKT2Seq.kind_def, vomfKind_def] at hk
          by_cases h1 : P.vomfPhi seq.κ (seq.xSeq (φ (ψ j) + 1)) (seq.μBarSeq (φ (ψ j) + 1))
              (seq.ωBarSeq (φ (ψ j) + 1)) (seq.ρSeq (φ (ψ j))) (seq.εSeq (φ (ψ j))) ≤
              (1 / 2 : ℝ) * seq.φSeq (φ (ψ j))
          · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim] at hk; cases hk
          · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
              ite_eq_right_iff.mpr fun h ↦ (h2 h).elim] at hk; split_ifs at hk
      have hΨ_lim : Tendsto (fun j ↦ P.vomfPsi seq.κ (seq.xSeq (φ (ψ j) + 1))
          (seq.μBarSeq (φ (ψ j) + 1)) (seq.ωBarSeq (φ (ψ j) + 1))
          (seq.ρSeq (φ (ψ j))) (seq.εSeq (φ (ψ j)))) atTop (𝓝 0) := by
        have h1 := (hψ_lim.comp (hφ.comp hψ).tendsto_atTop).const_mul (1 / 2 : ℝ)
        rw [mul_zero] at h1
        exact squeeze_zero (fun j ↦ by
          rw [vomfPsi_apply]; exact add_nonneg (mul_nonneg seq.hκ.1.le (P.feasViolation_nonneg _))
            (P.akkt2OptimalityMeasure_nonneg _ _ _ _ _)) hΨ_le h1
      obtain ⟨hrO, hrV⟩ := tendsto_of_add_mul_tendsto_zero seq.hκ.1
        (fun _ ↦ P.akkt2OptimalityMeasure_nonneg _ _ _ _ _) (fun _ ↦ P.feasViolation_nonneg _)
        (hΨ_lim.congr fun j ↦ by rw [vomfPsi_apply, add_comm])
      exact ⟨ψ, hψ, hrV, hrO⟩
  obtain ⟨ψ, hψ, hrV, hrO⟩ := hbranch
  let kSub : ℕ → ℕ := fun j ↦ φ (ψ j)
  let xSub : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ seq.xSeq (kSub j + 1)
  let μSub : ℕ → EuclideanSpace ℝ (Fin p) := fun j ↦ seq.μBarSeq (kSub j + 1)
  let ωSub : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) :=
    fun j ↦ seq.ωBarSeq (kSub j + 1)
  have hxSub : Tendsto xSub atTop (𝓝 xStar) := hx.comp hψ.tendsto_atTop
  have hQ_lim : Tendsto (fun j ↦ P.feasibilityMeasure (xSub j)) atTop (𝓝 0) := by
    dsimp only [xSub, kSub]
    have hsq : Tendsto (fun j ↦ (1 / 2 : ℝ) * P.feasViolation (seq.xSeq (φ (ψ j) + 1)) ^ 2)
        atTop (𝓝 0) := by
      have h1 := (hrV.pow 2).const_mul (1 / 2 : ℝ)
      rw [zero_pow (by norm_num), mul_zero] at h1; exact h1
    exact squeeze_zero (fun _ ↦ P.feasibilityMeasure_nonneg _) (fun j ↦ by
      linarith [P.two_mul_feasibilityMeasure_le_feasViolation_sq (seq.xSeq (φ (ψ j) + 1))]) hsq
  have hFeas : P.IsFeasible xStar :=
    (P.feasibilityMeasure_eq_zero_iff_isFeasible xStar).mp (tendsto_nhds_unique
      ((HasGradientAt.continuousAt (P.hasGradientAt_feasibilityMeasure hP xStar)).tendsto.comp
        hxSub) hQ_lim)
  have hLgrad_norm : Tendsto (fun j ↦ ‖P.lagrangianGrad (xSub j) (μSub j) (ωSub j)‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (P.akkt2OptimalityMeasure_bounds _ _ _ _ _).1)
      hrO
  have hJordan_norm : ∀ i : Fin r,
      Tendsto (fun j ↦ ‖WithLp.toLp 2 (socJordanMul (P.socCon i (xSub j)).ofLp
        (ωSub j i).ofLp)‖) atTop (𝓝 0) := fun i ↦
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (P.akkt2OptimalityMeasure_bounds _ _ _ _ _).2.1 i) hrO
  have hJordan_lim : ∀ i : Fin r,
      Tendsto (fun j ↦ socJordanMul (P.socCon i (xSub j)).ofLp (ωSub j i).ofLp) atTop (𝓝 0) :=
    fun i ↦ tendsto_pi_nhds.mpr fun l ↦
      (PiLp.continuous_apply 2 _ l).tendsto 0 |>.comp
        (tendsto_zero_iff_norm_tendsto_zero.mpr (hJordan_norm i))
  let δSub : ℕ → ℝ := fun j ↦ negPartQuadForm (P.sqpHessianApprox (xSub j) (μSub j) (ωSub j)
    (seq.ρSeq (kSub j)) (seq.εSeq (kSub j)))
  have hδ_lim : Tendsto δSub atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ negPartQuadForm_nonneg _)
      (fun j ↦ (P.akkt2OptimalityMeasure_bounds _ _ _ _ _).2.2) hrO
  let φReg : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  have hφReg_pos : ∀ j, 0 < φReg j := fun j ↦ by dsimp [φReg]; positivity
  have hφReg_lim : Tendsto φReg atTop (𝓝 0) := by
    simpa [φReg, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let δ'Sub : ℕ → ℝ := fun j ↦ δSub j + ∑ i : Fin r,
    if i ∈ P.bdPosActiveSet xStar ∧
      i ∉ P.epsBdBothActiveSet (xSub j) (ωSub j) (seq.εSeq (kSub j)) then
      φReg j * ‖fderiv ℝ (P.socCon i) (xSub j)‖ ^ 2 else 0
  have hδ'_lim : Tendsto δ'Sub atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun j ↦ ∑ i : Fin r,
        if i ∈ P.bdPosActiveSet xStar ∧
          i ∉ P.epsBdBothActiveSet (xSub j) (ωSub j) (seq.εSeq (kSub j)) then
          φReg j * ‖fderiv ℝ (P.socCon i) (xSub j)‖ ^ 2 else 0) atTop (𝓝 0) := by
      conv_rhs => rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin r)))]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hfderiv_lim : Tendsto (fun j ↦ ‖fderiv ℝ (P.socCon i) (xSub j)‖ ^ 2) atTop
          (𝓝 (‖fderiv ℝ (P.socCon i) xStar‖ ^ 2)) :=
        ((continuous_norm.pow 2).comp
          ((hP.2.2 i).continuous_fderiv (by norm_num))).tendsto xStar |>.comp hxSub
      have hterm_lim : Tendsto (fun j ↦ φReg j * ‖fderiv ℝ (P.socCon i) (xSub j)‖ ^ 2)
          atTop (𝓝 0) := by simpa using hφReg_lim.mul hfderiv_lim
      refine squeeze_zero (fun j ↦ by split_ifs <;> positivity) (fun j ↦ ?_) hterm_lim
      by_cases hcond : i ∈ P.bdPosActiveSet xStar ∧
          i ∉ P.epsBdBothActiveSet (xSub j) (ωSub j) (seq.εSeq (kSub j))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        exact mul_nonneg (hφReg_pos j).le (sq_nonneg ‖fderiv ℝ (P.socCon i) (xSub j)‖)
    simpa only [δ'Sub, add_zero] using hδ_lim.add hsum_lim
  have hr_ev : ∀ᶠ j in atTop, ∀ i ∈ P.bdPosActiveSet xStar,
      0 < ‖WithLp.toLp 2 (socTail (P.socCon i (xSub j)).ofLp)‖ := by
    rw [Filter.eventually_all (ι := Fin r)]; intro i
    by_cases hiB : i ∈ P.bdPosActiveSet xStar
    · exact (P.eventually_pos_of_mem_bdPosActiveSet hxSub hiB
        (hP.continuous_socCon i).continuousAt).mono fun j hj _ ↦ hj.2
    · exact Eventually.of_forall fun _ h ↦ absurd h hiB
  let γSub : ℕ → Fin r → ℝ := fun j i ↦
    if i ∈ P.bdPosActiveSet xStar ∧
      i ∉ P.epsBdBothActiveSet (xSub j) (ωSub j) (seq.εSeq (kSub j)) then
      1 / seq.ρSeq (kSub j) + ((ωSub j i).ofLp 0 / (P.socCon i (xSub j)).ofLp 0) ^ 2 /
        (2 * φReg j * ‖WithLp.toLp 2 (socTail (P.socCon i (xSub j)).ofLp)‖ ^ 2)
    else 1 / seq.ρSeq (kSub j)
  have hpsd : P.IsSecondOrderPosSemidefSeqAt xStar xSub μSub ωSub := by
    refine ⟨fun j _ ↦ 1 / seq.ρSeq (kSub j), fun j _ ↦ 1 / seq.ρSeq (kSub j), γSub, δ'Sub,
      fun j ↦ add_nonneg (negPartQuadForm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity), hδ'_lim, ?_⟩
    filter_upwards [hψ.tendsto_atTop.eventually hAssumpD, hr_ev] with j ⟨heq0, heqB⟩ hr_pos dVec
    have hquad := neg_negPartQuadForm_mul_norm_sq_le
      (P.sqpHessianApprox (xSub j) (μSub j) (ωSub j) (seq.ρSeq (kSub j)) (seq.εSeq (kSub j))) dVec
    have hdom := sqpHessianApprox_quadratic_le_akkt2Matrix_schur P xStar (xSub j) (μSub j)
      (ωSub j) (seq.ρSeq (kSub j)) (seq.εSeq (kSub j)) (δSub j) (φReg j) heq0 heqB
      (fun i ↦ seq.omegaBar_succ_mem_cone (kSub j) i) hr_pos (hφReg_pos j) dVec
    have hquad' : 0 ≤ dVec.ofLp ⬝ᵥ
        ((P.sqpHessianApprox (xSub j) (μSub j) (ωSub j) (seq.ρSeq (kSub j)) (seq.εSeq (kSub j)) +
          δSub j • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ dVec.ofLp) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, show dVec.ofLp ⬝ᵥ dVec.ofLp = ‖dVec‖ ^ 2 by
          rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]]
      linarith
    exact hquad'.trans hdom
  exact ⟨hFeas, P.isAKKT2_of_jordan_and_posSemidef hP hFeas hxSub
    (fun j i ↦ seq.omegaBar_succ_mem_cone (kSub j) i)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hLgrad_norm) hJordan_lim hpsd⟩

end InfiniteVOConvergence

end SocpProblem

end Papers.arxiv_2310_01971
