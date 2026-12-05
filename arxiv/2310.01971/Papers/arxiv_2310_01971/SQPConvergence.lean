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

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2310_01971.Problem
public import Papers.arxiv_2310_01971.SQPAlgorithm
public import Papers.arxiv_2310_01971.SQPSubproblemAndMerit

import PaperLib.Optimization.Conic.LorentzJordan
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite V/O-Iterates Analysis of Algorithm 3 (`[YA22, Theorems 5 & 6]`, `main.tex:1474`)

Formalization of the finite V/O-iterate branch of Section 5.2
(`main.tex`, line 1474) of Fukuda and Okabe (`arXiv:2310.01971`):

1. **M-iterate feasibility stationarity (`[YA22, Theorem 6]`)**:
   `IsSqpAKKT2Seq.isStationaryFeasibilityMeasure_of_M_clusterPt` proves `∇Q(x^*) = 0` at any
   accumulation point `x^*` along an infinite M-iterate subsequence whenever only finitely many V-
   or O-iterates occur.
2. **Infinitely many M-iterates when V/O-iterates are finite (`[YA22, Theorem 5]`)**:
   via `sqpSubproblem_descent_bounds`, `half_norm_proj_sq_descent`, and Armijo uniform-continuity
   step-size bounding via `intervalIntegral`, `IsSqpAKKT2Seq.infinitelyMany_M_of_finitelyMany_VO`
   proves directly from Assumptions (a)–(b) that finitely many V/O-iterates force infinitely many
   M-iterates.

## Main declarations

In `Papers.arxiv_2310_01971.SocpProblem`:
- `IsSqpAKKT2Seq.isStationaryFeasibilityMeasure_of_M_clusterPt`
- `IsSqpAKKT2Seq.infinitelyMany_M_of_finitelyMany_VO`

## Source correspondence

Anchored to `main.tex`: Theorem 5.2 (lines 1458–1478), finite
V/O-iterates branch citing `[YA22, Theorems 5 & 6]` (line 1474).

## Formalization notes

None in the two `[YA22]` helper conclusions proved here; see
`Papers/arxiv-2310.01971/SQPRefutation.lean` and `README.md#formalization-notes` for the refutation
of Theorem 5.2
as a whole.
-/

public section

namespace Papers.arxiv_2310_01971

open Filter MeasureTheory Set Matrix Optimization ProperCone
open scoped Topology BigOperators InnerProductSpace Gradient

namespace SocpProblem

section FiniteVOMFAnalysis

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

private lemma dotProduct_transpose_mulVec_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : Fin m → ℝ) (v : Fin k → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma norm_le_sqrt_card_mul_of_mem_Icc {m : ℕ} (v : EuclideanSpace ℝ (Fin m))
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ j, -B ≤ v.ofLp j ∧ v.ofLp j ≤ B) :
    ‖v‖ ≤ Real.sqrt m * B := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt m * B) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ j : Fin m, ‖v.ofLp j‖ ^ 2
        ≤ ∑ _j : Fin m, B ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          exact sq_le_sq.mpr (by rw [abs_of_nonneg hB, abs_le]; exact hv j)
      _ = (m : ℝ) * B ^ 2 := by simp
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_rho_sqpMeritGrad_sub_feasibilityMeasure_grad_le {n p r : ℕ} {d : Fin r → ℕ}
    (P : SocpProblem n p r d) (hP : P.IsC2)
    {ρ : ℝ} (hρ : 0 < ρ) {μ : EuclideanSpace ℝ (Fin p)} {Mμ : ℝ} (hμ : ‖μ‖ ≤ Mμ)
    {ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))} {Mω : Fin r → ℝ}
    (hω : ∀ i, ‖ω i‖ ≤ Mω i) (x : EuclideanSpace ℝ (Fin n)) :
    ‖ρ • P.sqpMeritGrad ρ μ ω x - gradient P.feasibilityMeasure x‖ ≤
      ρ * (‖gradient P.obj x‖ + ‖fderiv ℝ P.eqCon x‖ * Mμ +
        ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) x‖ * Mω i) := by
  rw [sqpMeritGrad_apply, (P.hasGradientAt_feasibilityMeasure hP x).gradient]
  have hident : ρ • (gradient P.obj x -
        (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x) -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x))) -
      ((fderiv ℝ P.eqCon x).adjoint (P.eqCon x) -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (-(P.socCon i x)))) =
      ρ • gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (ρ • μ) -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i x) -
           (euclideanLorentz (d i)).proj (-(P.socCon i x))) := by
    rw [smul_sub, smul_sub, Finset.smul_sum, ← map_smul, smul_sub, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul, map_sub]
    have hsum_id : ∑ i : Fin r, ρ • (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x)) =
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i x)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← map_smul, ← properCone_proj_smul_of_pos (euclideanLorentz (d i)) hρ,
          smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    rw [hsum_id]; simp only [Finset.sum_sub_distrib, map_sub]; abel
  rw [hident]
  calc ‖ρ • gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (ρ • μ) -
        ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i x) -
           (euclideanLorentz (d i)).proj (-(P.socCon i x)))‖
      ≤ ‖ρ • gradient P.obj x‖ + ‖(fderiv ℝ P.eqCon x).adjoint (ρ • μ)‖ +
        ∑ i : Fin r, ‖(fderiv ℝ (P.socCon i) x).adjoint
          ((euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i x) -
           (euclideanLorentz (d i)).proj (-(P.socCon i x)))‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
    _ ≤ ρ * ‖gradient P.obj x‖ + ‖fderiv ℝ P.eqCon x‖ * (ρ * Mμ) +
        ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) x‖ * (ρ * Mω i) := by
        refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
        · rw [norm_smul, Real.norm_of_nonneg hρ.le]
        · calc ‖(fderiv ℝ P.eqCon x).adjoint (ρ • μ)‖
              ≤ ‖(fderiv ℝ P.eqCon x).adjoint‖ * ‖ρ • μ‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ P.eqCon x‖ * (ρ * ‖μ‖) := by
                rw [ContinuousLinearMap.adjoint.norm_map, norm_smul, Real.norm_of_nonneg hρ.le]
            _ ≤ ‖fderiv ℝ P.eqCon x‖ * (ρ * Mμ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ hρ.le) (norm_nonneg _)
        · have hproj_lip : ‖(euclideanLorentz (d i)).proj (ρ • ω i - P.socCon i x) -
              (euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ≤ ρ * Mω i := by
            have h1 := (euclideanLorentz (d i)).lipschitzWith_one_proj.dist_le_mul
              (ρ • ω i - P.socCon i x) (-(P.socCon i x))
            rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add, sub_add_cancel, norm_smul,
              Real.norm_of_nonneg hρ.le, NNReal.coe_one, one_mul] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (hω i) hρ.le)
          calc ‖(fderiv ℝ (P.socCon i) x).adjoint _‖
              ≤ ‖(fderiv ℝ (P.socCon i) x).adjoint‖ * _ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ (P.socCon i) x‖ * _ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ ‖fderiv ℝ (P.socCon i) x‖ * (ρ * Mω i) :=
                mul_le_mul_of_nonneg_left hproj_lip (norm_nonneg _)
    _ = ρ * (‖gradient P.obj x‖ + ‖fderiv ℝ P.eqCon x‖ * Mμ +
          ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) x‖ * Mω i) := by
        rw [mul_add, mul_add, Finset.mul_sum]
        refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- If Algorithm 3 generates finitely many V/O-iterates and infinitely many M-iterates along `φ`
with accumulation point `x^*` along `x^{φ m + 1}`, then `∇Q(x^*) = 0` (`[YA22, Thm. 6]`). -/
theorem IsSqpAKKT2Seq.isStationaryFeasibilityMeasure_of_M_clusterPt {n p r : ℕ} {d : Fin r → ℕ}
    {P : SocpProblem n p r d} (hP : P.IsC2) (seq : P.IsSqpAKKT2Seq)
    (hfinVO : ∃ K₀ : ℕ, ∀ k ≥ K₀, seq.kind k = .M ∨ seq.kind k = .F)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hM : ∀ m, seq.kind (φ m) = .M)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun m ↦ seq.xSeq (φ m + 1)) atTop (𝓝 xStar)) :
    P.IsStationaryFeasibilityMeasure xStar := by
  obtain ⟨K₀, hK₀⟩ := hfinVO
  have hM_grad : ∀ m, ‖P.sqpMeritGrad (seq.ρSeq (φ m)) (seq.μSeq (φ m)) (seq.ωSeq (φ m))
      (seq.xSeq (φ m + 1))‖ ≤ seq.γSeq (φ m) := fun m ↦ by
    by_cases h3 : ‖P.sqpMeritGrad (seq.ρSeq (φ m)) (seq.μSeq (φ m)) (seq.ωSeq (φ m))
        (seq.xSeq (φ m + 1))‖ ≤ seq.γSeq (φ m)
    · exact h3
    · have hk := hM m
      rw [IsSqpAKKT2Seq.kind_def, vomfKind_def] at hk
      split_ifs at hk
  have hγ_lim : Tendsto seq.γSeq atTop (𝓝 0) :=
    tendsto_zero_of_antitone_halving (fun k ↦ (seq.phi_psi_gamma_pos k).2.2.le)
      seq.gamma_antitone hφ fun m ↦ by
        have h3 := congrArg (fun t ↦ t.2.2.2.2) (seq.hvomf (φ m))
        rw [vomfUpdate_def, ← seq.kind_def (φ m), hM m] at h3
        exact h3.le
  have hρ_lim : Tendsto seq.ρSeq atTop (𝓝 0) :=
    tendsto_zero_of_antitone_halving (fun k ↦ (seq.rho_pos k).le)
      seq.rho_antitone hφ fun m ↦ by
        rw [seq.hrho (φ m), ite_eq_left_iff.mpr fun h ↦ (h (hM_grad m)).elim]
        ring_nf; exact le_rfl
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hφ.tendsto_atTop (eventually_ge_atTop K₀))
  let k₀ := φ m₀
  have hbox_all : ∀ k ≥ k₀ + 1,
      (∀ j, -seq.μMax ≤ (seq.μSeq k).ofLp j ∧ (seq.μSeq k).ofLp j ≤ seq.μMax) ∧
      (∀ i l, -seq.ωMax ≤ (seq.ωSeq k i).ofLp l ∧ (seq.ωSeq k i).ofLp l ≤ seq.ωMax) := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction t with
    | zero =>
      have h1 := congrArg (fun u ↦ u.1) (seq.hvomf k₀)
      have h2 := congrArg (fun u ↦ u.2.1) (seq.hvomf k₀)
      rw [vomfUpdate_def, ← seq.kind_def k₀, hM m₀] at h1 h2
      dsimp only at h1 h2
      rw [h1, h2]
      exact ⟨fun j ↦ mem_projBoxEq seq.hμMax.le _ j, fun i l ↦ projBoxSoc_mem_box seq.hωMax.le _ l⟩
    | succ t ih =>
      have hK : K₀ ≤ φ m₀ := hm₀ m₀ le_rfl
      have hge : k₀ + 1 + t ≥ K₀ := by dsimp only [k₀]; omega
      have h1 := congrArg (fun u ↦ u.1) (seq.hvomf (k₀ + 1 + t))
      have h2 := congrArg (fun u ↦ u.2.1) (seq.hvomf (k₀ + 1 + t))
      rw [vomfUpdate_def, ← seq.kind_def (k₀ + 1 + t)] at h1 h2
      dsimp only at h1 h2
      rw [show k₀ + 1 + (t + 1) = k₀ + 1 + t + 1 by omega]
      rcases hK₀ (k₀ + 1 + t) hge with hM' | hF'
      · rw [hM'] at h1 h2; rw [h1, h2]
        exact ⟨fun j ↦ mem_projBoxEq seq.hμMax.le _ j,
          fun i l ↦ projBoxSoc_mem_box seq.hωMax.le _ l⟩
      · rw [hF'] at h1 h2; rw [h1, h2]; exact ih (by omega)
  have hμ_bdd : ∀ m ≥ m₀ + 1, ‖seq.μSeq (φ m)‖ ≤ Real.sqrt p * seq.μMax := fun m hm ↦
    norm_le_sqrt_card_mul_of_mem_Icc _ seq.hμMax.le
      (hbox_all (φ m) (Nat.succ_le_of_lt (hφ (by omega)))).1
  have hω_bdd : ∀ m ≥ m₀ + 1, ∀ i : Fin r, ‖seq.ωSeq (φ m) i‖ ≤ Real.sqrt (d i + 1) * seq.ωMax :=
    fun m hm i ↦ by
      simpa using norm_le_sqrt_card_mul_of_mem_Icc _ seq.hωMax.le
        ((hbox_all (φ m) (Nat.succ_le_of_lt (hφ (by omega)))).2 i)
  let xSub : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ seq.xSeq (φ m + 1)
  have hQ_grad_lim : Tendsto (fun m ↦ gradient P.feasibilityMeasure (xSub m)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hfobj_lim : Tendsto (fun m ↦ ‖gradient P.obj (xSub m)‖) atTop
        (𝓝 (‖gradient P.obj xStar‖)) :=
      (continuous_norm.comp
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hP.1.continuous_fderiv (by norm_num)))).tendsto xStar |>.comp hx
    have hDeq_lim : Tendsto (fun m ↦ ‖fderiv ℝ P.eqCon (xSub m)‖) atTop
        (𝓝 (‖fderiv ℝ P.eqCon xStar‖)) :=
      (continuous_norm.comp (hP.2.1.continuous_fderiv (by norm_num))).tendsto xStar |>.comp hx
    have hDsoc_lim : ∀ i : Fin r, Tendsto (fun m ↦ ‖fderiv ℝ (P.socCon i) (xSub m)‖) atTop
        (𝓝 (‖fderiv ℝ (P.socCon i) xStar‖)) := fun i ↦
      (continuous_norm.comp ((hP.2.2 i).continuous_fderiv (by norm_num))).tendsto xStar |>.comp hx
    have hsum_lim : Tendsto (fun m ↦ ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) (xSub m)‖ *
        (Real.sqrt (d i + 1) * seq.ωMax)) atTop
        (𝓝 (∑ i : Fin r, ‖fderiv ℝ (P.socCon i) xStar‖ * (Real.sqrt (d i + 1) * seq.ωMax))) := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | @insert i s ha ih =>
        simp only [Finset.sum_insert ha]; exact ((hDsoc_lim i).mul_const _).add ih
    have hfac_lim := (hfobj_lim.add (hDeq_lim.mul_const (Real.sqrt p * seq.μMax))).add hsum_lim
    have hdiff_lim : Tendsto (fun m ↦ seq.ρSeq (φ m) *
        (‖gradient P.obj (xSub m)‖ + ‖fderiv ℝ P.eqCon (xSub m)‖ * (Real.sqrt p * seq.μMax) +
          ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) (xSub m)‖ * (Real.sqrt (d i + 1) * seq.ωMax)))
        atTop (𝓝 0) := by
      have h1 := (hρ_lim.comp hφ.tendsto_atTop).mul hfac_lim
      rw [Function.comp_def, zero_mul] at h1; exact h1
    have hdiff_lim' := squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨m₀ + 1, fun m hm ↦
        norm_rho_sqpMeritGrad_sub_feasibilityMeasure_grad_le P hP (seq.rho_pos (φ m))
          (hμ_bdd m hm) (hω_bdd m hm) (xSub m)⟩) hdiff_lim
    have hscaled_rhs : Tendsto (fun m ↦ seq.ρSeq (φ m) * seq.γSeq (φ m)) atTop (𝓝 0) := by
      have h1 := (hρ_lim.comp hφ.tendsto_atTop).mul (hγ_lim.comp hφ.tendsto_atTop)
      rw [Function.comp_def, Function.comp_def, zero_mul] at h1; exact h1
    have hscaled_lim := squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_smul (seq.ρSeq (φ m))
        (P.sqpMeritGrad (seq.ρSeq (φ m)) (seq.μSeq (φ m)) (seq.ωSeq (φ m)) (xSub m)),
        Real.norm_of_nonneg (seq.rho_pos (φ m)).le]
      exact mul_le_mul_of_nonneg_left (hM_grad m) (seq.rho_pos (φ m)).le) hscaled_rhs
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa only [add_zero] using hscaled_lim.add hdiff_lim')
    calc ‖gradient P.feasibilityMeasure (xSub m)‖
        = ‖(seq.ρSeq (φ m) • P.sqpMeritGrad (seq.ρSeq (φ m)) (seq.μSeq (φ m)) (seq.ωSeq (φ m))
            (xSub m)) -
           (seq.ρSeq (φ m) • P.sqpMeritGrad (seq.ρSeq (φ m)) (seq.μSeq (φ m)) (seq.ωSeq (φ m))
            (xSub m) - gradient P.feasibilityMeasure (xSub m))‖ := by
          rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  rw [isStationaryFeasibilityMeasure_iff]
  exact tendsto_nhds_unique
    ((P.continuous_gradient_feasibilityMeasure hP).tendsto xStar |>.comp hx) hQ_grad_lim

private lemma dotProduct_mulVec_eq_sum_eigenvalues {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (dVec : EuclideanSpace ℝ (Fin m)) :
    dVec.ofLp ⬝ᵥ (A *ᵥ dVec.ofLp) =
      ∑ i : Fin m, hA.eigenvalues i * ⟪hA.eigenvectorBasis i, dVec⟫_ℝ ^ 2 ∧
    ‖dVec‖ ^ 2 = ∑ i : Fin m, ⟪hA.eigenvectorBasis i, dVec⟫_ℝ ^ 2 := by
  set b := hA.eigenvectorBasis
  have hrepr : dVec = ∑ i : Fin m, ⟪b i, dVec⟫_ℝ • b i := (b.sum_repr' dVec).symm
  have hnorm : ‖dVec‖ ^ 2 = ∑ i : Fin m, ⟪b i, dVec⟫_ℝ ^ 2 := by
    have hnorm' : ⟪∑ i : Fin m, ⟪b i, dVec⟫_ℝ • b i, dVec⟫_ℝ = ∑ i : Fin m, ⟪b i, dVec⟫_ℝ ^ 2 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, sq]
    rwa [← hrepr, real_inner_self_eq_norm_sq] at hnorm'
  have hquad : dVec.ofLp ⬝ᵥ (A *ᵥ dVec.ofLp) =
      ∑ i : Fin m, hA.eigenvalues i * ⟪b i, dVec⟫_ℝ ^ 2 := by
    have hmul : A *ᵥ dVec.ofLp =
        ∑ i : Fin m, (⟪b i, dVec⟫_ℝ * hA.eigenvalues i) • (b i).ofLp := by
      conv_lhs => rw [hrepr]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev : A *ᵥ (b i).ofLp = hA.eigenvalues i • (b i).ofLp := hA.mulVec_eigenvectorBasis i
      rw [hev, smul_smul]
    have hinner : dVec.ofLp ⬝ᵥ (A *ᵥ dVec.ofLp) =
        ⟪dVec, ∑ i : Fin m, (⟪b i, dVec⟫_ℝ * hA.eigenvalues i) • b i⟫_ℝ := by
      rw [hmul, PiLp.inner_apply]
      simp [dotProduct, mul_comm]
    rw [hinner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm dVec (b i)]
    ring
  exact ⟨hquad, hnorm⟩

private lemma dotProduct_mulVec_ge_of_eigenvalues_ge {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : ∀ i, c ≤ hA.eigenvalues i)
    (dVec : EuclideanSpace ℝ (Fin m)) :
    c * ‖dVec‖ ^ 2 ≤ dVec.ofLp ⬝ᵥ (A *ᵥ dVec.ofLp) := by
  obtain ⟨hquad, hnorm⟩ := dotProduct_mulVec_eq_sum_eigenvalues hA dVec
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

private lemma dotProduct_mulVec_le_of_eigenvalues_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : ∀ i, hA.eigenvalues i ≤ c)
    (dVec : EuclideanSpace ℝ (Fin m)) :
    dVec.ofLp ⬝ᵥ (A *ᵥ dVec.ofLp) ≤ c * ‖dVec‖ ^ 2 := by
  obtain ⟨hquad, hnorm⟩ := dotProduct_mulVec_eq_sum_eigenvalues hA dVec
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

private lemma half_norm_proj_sq_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ProperCone ℝ E) (a b : E) :
    (1 / 2 : ℝ) * ‖K.proj b‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖K.proj a‖ ^ 2 + ⟪K.proj a, b - a⟫_ℝ + (1 / 2 : ℝ) * ‖b - a‖ ^ 2 := by
  have h1 : ⟪b - K.proj b, K.proj b⟫_ℝ = 0 := K.inner_sub_proj_self b
  have h2 : ⟪a - K.proj a, K.proj b⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]
    exact ProperCone.mem_polar_iff.mp (K.sub_proj_mem_polar a) (K.proj b) (K.proj_mem b)
  have hid : K.proj a + (b - a) = K.proj b + ((b - K.proj b) - (a - K.proj a)) := by abel
  have hsq1 : ‖K.proj a + (b - a)‖ ^ 2 =
      ‖K.proj a‖ ^ 2 + 2 * ⟪K.proj a, b - a⟫_ℝ + ‖b - a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      real_inner_comm (b - a) (K.proj a)]
    ring
  have hsq2 : ‖K.proj b + ((b - K.proj b) - (a - K.proj a))‖ ^ 2 =
      ‖K.proj b‖ ^ 2 + 2 * ⟪K.proj b, (b - K.proj b) - (a - K.proj a)⟫_ℝ +
        ‖(b - K.proj b) - (a - K.proj a)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      real_inner_comm ((b - K.proj b) - (a - K.proj a)) (K.proj b)]
    ring
  have hinner : ⟪K.proj b, (b - K.proj b) - (a - K.proj a)⟫_ℝ = -⟪a - K.proj a, K.proj b⟫_ℝ := by
    have h1' : ⟪K.proj b, b - K.proj b⟫_ℝ = 0 := by rwa [real_inner_comm]
    rw [inner_sub_right, h1', zero_sub, real_inner_comm]
  rw [hid] at hsq1
  linarith [sq_nonneg ‖(b - K.proj b) - (a - K.proj a)‖]

private lemma continuous_sqpMeritGrad {n p r : ℕ} {d : Fin r → ℕ} {P : SocpProblem n p r d}
    (hP : P.IsC2) (ρ : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) :
    Continuous (P.sqpMeritGrad ρ μ ω) := by
  have heq : P.sqpMeritGrad ρ μ ω = fun x ↦ gradient P.obj x -
      (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x) -
      ∑ i : Fin r, (fderiv ℝ (P.socCon i) x).adjoint
        ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x)) :=
    funext fun x ↦ P.sqpMeritGrad_apply ρ μ ω x
  rw [heq]
  have hgrad : Continuous (gradient P.obj) := by
    rw [show gradient P.obj = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ P.obj x) by
      ext x v; rfl]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hP.1.continuous_fderiv (by norm_num))
  have hadjEq : Continuous (fun x ↦ (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x)) :=
    (ContinuousLinearMap.adjoint.continuous.comp
      (hP.2.1.continuous_fderiv (by norm_num))).clm_apply
      (continuous_const.sub (hP.continuous_eqCon.const_smul ρ⁻¹))
  have hadjSoc : ∀ i : Fin r, Continuous (fun x ↦ (fderiv ℝ (P.socCon i) x).adjoint
      ((euclideanLorentz (d i)).proj (ω i - ρ⁻¹ • P.socCon i x))) := fun i ↦
    (ContinuousLinearMap.adjoint.continuous.comp
      ((hP.2.2 i).continuous_fderiv (by norm_num))).clm_apply
      ((euclideanLorentz (d i)).lipschitzWith_one_proj.continuous.comp
        (continuous_const.sub ((hP.continuous_socCon i).const_smul ρ⁻¹)))
  exact (hgrad.sub hadjEq).sub (continuous_finsetSum _ fun i _ ↦ hadjSoc i)

private lemma sqpSubproblem_descent_bounds {n p r : ℕ} {d : Fin r → ℕ} {P : SocpProblem n p r d}
    {x : EuclideanSpace ℝ (Fin n)} {μ : EuclideanSpace ℝ (Fin p)}
    {ω : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    {M : Matrix (Fin n) (Fin n) ℝ} {ρ ν₁ L : ℝ} (hρ : 0 < ρ) (hν₁ : 0 < ν₁) (hL : 0 < L)
    (hM_lo : ∀ ξ : EuclideanSpace ℝ (Fin n), ν₁ * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp))
    (hM_hi : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) + ρ⁻¹ * ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) x ξ‖ ^ 2 ≤
        L * ‖ξ‖ ^ 2)
    {pVec : EuclideanSpace ℝ (Fin n)} {χ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (hfeas : (pVec, χ) ∈ P.sqpSubproblemFeasible x ω ρ)
    (hmin : ∀ ξ χ', (ξ, χ') ∈ P.sqpSubproblemFeasible x ω ρ →
      P.sqpSubproblemObj x μ M ρ pVec χ ≤ P.sqpSubproblemObj x μ M ρ ξ χ') :
    ‖pVec‖ ≤ (2 / ν₁) * ‖P.sqpMeritGrad ρ μ ω x‖ ∧
      ⟪P.sqpMeritGrad ρ μ ω x, pVec⟫_ℝ ≤ -(1 / (2 * L)) * ‖P.sqpMeritGrad ρ μ ω x‖ ^ 2 := by
  let t : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) := fun i ↦ ω i - ρ⁻¹ • P.socCon i x
  let projT : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) :=
    fun i ↦ (euclideanLorentz (d i)).proj (t i)
  have hfeas_of : ∀ (ξ : EuclideanSpace ℝ (Fin n))
      (χ' : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))),
      (∀ i, χ' i = (euclideanLorentz (d i)).proj (t i - ρ⁻¹ • fderiv ℝ (P.socCon i) x ξ)) →
      (ξ, χ') ∈ P.sqpSubproblemFeasible x ω ρ := fun ξ χ' hχ' ↦ by
    rw [mem_sqpSubproblemFeasible_iff]
    refine ⟨fun i ↦ by dsimp only; rw [hχ' i]; exact (euclideanLorentz (d i)).proj_mem _,
      fun i ↦ ?_⟩
    set u := t i - ρ⁻¹ • fderiv ℝ (P.socCon i) x ξ
    have hpol := (euclideanLorentz (d i)).sub_proj_mem_polar u
    rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
      (isSelfDual_euclideanLorentz (d i)).innerDual_eq] at hpol
    have heq : fderiv ℝ (P.socCon i) x ξ + ρ • (χ' i - (ω i - ρ⁻¹ • P.socCon i x)) =
        ρ • (-(u - (euclideanLorentz (d i)).proj u)) := by
      simp only [u, t, hχ' i, smul_neg, smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      module
    rw [heq]; exact (euclideanLorentz (d i)).smul_mem hpol hρ.le
  have h0_feas : (0, projT) ∈ P.sqpSubproblemFeasible x ω ρ :=
    hfeas_of 0 projT fun i ↦ by simp [projT]
  have hq0 : P.sqpSubproblemObj x μ M ρ pVec χ ≤ P.sqpSubproblemObj x μ M ρ 0 projT :=
    hmin 0 projT h0_feas
  rw [mem_sqpSubproblemFeasible_iff] at hfeas
  have hcore : ⟪P.sqpMeritGrad ρ μ ω x, pVec⟫_ℝ + (1 / 2 : ℝ) * (pVec.ofLp ⬝ᵥ (M *ᵥ pVec.ofLp)) +
      (ρ / 2 : ℝ) * ∑ i : Fin r, ‖χ i - projT i‖ ^ 2 ≤
      P.sqpSubproblemObj x μ M ρ pVec χ - P.sqpSubproblemObj x μ M ρ 0 projT := by
    have hgrad_inner : ⟪P.sqpMeritGrad ρ μ ω x, pVec⟫_ℝ =
        ⟪gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x), pVec⟫_ℝ -
          ∑ i : Fin r, ⟪projT i, fderiv ℝ (P.socCon i) x pVec⟫_ℝ := by
      rw [sqpMeritGrad_apply, inner_sub_left, sum_inner]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
    have hsum_cone : ∑ i : Fin r, (-⟪projT i, fderiv ℝ (P.socCon i) x pVec⟫_ℝ +
        (ρ / 2 : ℝ) * (‖χ i - projT i‖ ^ 2 - ‖χ i‖ ^ 2 + ‖projT i‖ ^ 2)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hsq : ‖χ i - projT i‖ ^ 2 - ‖χ i‖ ^ 2 + ‖projT i‖ ^ 2 =
          -2 * ⟪projT i, χ i - projT i⟫_ℝ := by
        have hcomm : ⟪χ i, projT i⟫_ℝ = ⟪projT i, χ i⟫_ℝ := real_inner_comm _ _
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, hcomm]
        ring
      rw [hsq, show -⟪projT i, fderiv ℝ (P.socCon i) x pVec⟫_ℝ +
            (ρ / 2 : ℝ) * (-2 * ⟪projT i, χ i - projT i⟫_ℝ) =
          -⟪projT i, fderiv ℝ (P.socCon i) x pVec + ρ • (χ i - projT i)⟫_ℝ by
        rw [inner_add_right, inner_smul_right]; ring]
      have hid : fderiv ℝ (P.socCon i) x pVec + ρ • (χ i - projT i) =
          (fderiv ℝ (P.socCon i) x pVec + ρ • (χ i - t i)) + ρ • (t i - projT i) := by
        module
      have hzero : ⟪projT i, t i - projT i⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (euclideanLorentz (d i)).inner_sub_proj_self (t i)
      rw [hid, inner_add_right, inner_smul_right, hzero, mul_zero, add_zero]
      have hz_mem : fderiv ℝ (P.socCon i) x pVec + ρ • (χ i - t i) ∈ euclideanLorentz (d i) :=
        hfeas.2 i
      have hpol : -(fderiv ℝ (P.socCon i) x pVec + ρ • (χ i - t i)) ∈
          (euclideanLorentz (d i)).polar := by
        rw [ProperCone.mem_polar_iff_neg_mem_innerDual,
          (isSelfDual_euclideanLorentz (d i)).innerDual_eq, neg_neg]
        exact hz_mem
      have hnn := ProperCone.mem_polar_iff.mp hpol (projT i)
        ((euclideanLorentz (d i)).proj_mem (t i))
      rw [inner_neg_right] at hnn; linarith
    rw [sqpSubproblemObj_apply, sqpSubproblemObj_apply, inner_zero_right, WithLp.ofLp_zero,
      Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, zero_add, hgrad_inner]
    have hdiff_eq : (⟪gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x),
          pVec⟫_ℝ - ∑ i : Fin r, ⟪projT i, fderiv ℝ (P.socCon i) x pVec⟫_ℝ +
          (1 / 2 : ℝ) * (pVec.ofLp ⬝ᵥ (M *ᵥ pVec.ofLp)) +
          (ρ / 2 : ℝ) * ∑ i : Fin r, ‖χ i - projT i‖ ^ 2) -
        (⟪gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x), pVec⟫_ℝ +
          (1 / 2 : ℝ) * (pVec.ofLp ⬝ᵥ (M *ᵥ pVec.ofLp)) + (ρ / 2 : ℝ) * ∑ i : Fin r, ‖χ i‖ ^ 2 -
          (ρ / 2 : ℝ) * ∑ i : Fin r, ‖projT i‖ ^ 2) =
        ∑ i : Fin r, (-⟪projT i, fderiv ℝ (P.socCon i) x pVec⟫_ℝ +
          (ρ / 2 : ℝ) * (‖χ i - projT i‖ ^ 2 - ‖χ i‖ ^ 2 + ‖projT i‖ ^ 2)) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, Finset.mul_sum]
      ring
    linarith
  have hp_norm : ‖pVec‖ ≤ (2 / ν₁) * ‖P.sqpMeritGrad ρ μ ω x‖ := by
    by_cases hp0 : pVec = 0
    · rw [hp0, norm_zero]; positivity
    · have hquad_nn := hM_lo pVec
      have hsum_nn : 0 ≤ (ρ / 2 : ℝ) * ∑ i : Fin r, ‖χ i - projT i‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hcs : -⟪P.sqpMeritGrad ρ μ ω x, pVec⟫_ℝ ≤ ‖P.sqpMeritGrad ρ μ ω x‖ * ‖pVec‖ := by
        have h1 := abs_le.mp (abs_real_inner_le_norm (P.sqpMeritGrad ρ μ ω x) pVec)
        linarith [h1.1]
      have hsq : (1 / 2 : ℝ) * ν₁ * ‖pVec‖ ^ 2 ≤ ‖P.sqpMeritGrad ρ μ ω x‖ * ‖pVec‖ := by
        linarith
      have hpos : 0 < ‖pVec‖ := norm_pos_iff.mpr hp0
      have hmul : (1 / 2 : ℝ) * ν₁ * ‖pVec‖ ≤ ‖P.sqpMeritGrad ρ μ ω x‖ := by
        nlinarith [sq_nonneg ‖pVec‖]
      rw [div_mul_eq_mul_div, le_div_iff₀ hν₁]
      linarith
  let ξ : EuclideanSpace ℝ (Fin n) := -(1 / L) • P.sqpMeritGrad ρ μ ω x
  let χξ : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) :=
    fun i ↦ (euclideanLorentz (d i)).proj (t i - ρ⁻¹ • fderiv ℝ (P.socCon i) x ξ)
  have hξ_feas : (ξ, χξ) ∈ P.sqpSubproblemFeasible x ω ρ := hfeas_of ξ χξ fun _ ↦ rfl
  have hqξ : P.sqpSubproblemObj x μ M ρ pVec χ ≤ P.sqpSubproblemObj x μ M ρ ξ χξ :=
    hmin ξ χξ hξ_feas
  have hdesc_le : P.sqpSubproblemObj x μ M ρ ξ χξ - P.sqpSubproblemObj x μ M ρ 0 projT ≤
      ⟪P.sqpMeritGrad ρ μ ω x, ξ⟫_ℝ + (L / 2 : ℝ) * ‖ξ‖ ^ 2 := by
    have hcone_desc : (ρ / 2 : ℝ) * ∑ i : Fin r, (‖χξ i‖ ^ 2 - ‖projT i‖ ^ 2) ≤
        -∑ i : Fin r, ⟪projT i, fderiv ℝ (P.socCon i) x ξ⟫_ℝ +
          ((ρ⁻¹ / 2 : ℝ) * ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) x ξ‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hd := half_norm_proj_sq_descent (euclideanLorentz (d i)) (t i)
        (t i - ρ⁻¹ • fderiv ℝ (P.socCon i) x ξ)
      rw [show (t i - ρ⁻¹ • fderiv ℝ (P.socCon i) x ξ) - t i =
          -(ρ⁻¹ • fderiv ℝ (P.socCon i) x ξ) by abel, inner_neg_right, inner_smul_right,
        norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_pow] at hd
      have hmul := mul_le_mul_of_nonneg_left hd hρ.le
      have hr1 : ρ * (-(ρ⁻¹ * ⟪projT i, fderiv ℝ (P.socCon i) x ξ⟫_ℝ)) =
          -⟪projT i, fderiv ℝ (P.socCon i) x ξ⟫_ℝ := by field_simp [hρ.ne']
      have hr2 : ρ * ((1 / 2 : ℝ) * ((ρ⁻¹) ^ 2 * ‖fderiv ℝ (P.socCon i) x ξ‖ ^ 2)) =
          (ρ⁻¹ / 2 : ℝ) * ‖fderiv ℝ (P.socCon i) x ξ‖ ^ 2 := by field_simp [hρ.ne']
      have h3 : (ρ / 2 : ℝ) * (‖χξ i‖ ^ 2 - ‖projT i‖ ^ 2) =
          ρ * ((1 / 2 : ℝ) * ‖χξ i‖ ^ 2 - (1 / 2 : ℝ) * ‖projT i‖ ^ 2) := by ring
      rw [h3]; dsimp only [χξ, projT]; linarith
    have hgrad_ξ : ⟪P.sqpMeritGrad ρ μ ω x, ξ⟫_ℝ =
        ⟪gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x), ξ⟫_ℝ -
          ∑ i : Fin r, ⟪projT i, fderiv ℝ (P.socCon i) x ξ⟫_ℝ := by
      rw [sqpMeritGrad_apply, inner_sub_left, sum_inner]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [sqpSubproblemObj_apply, sqpSubproblemObj_apply, inner_zero_right, WithLp.ofLp_zero,
      Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, zero_add]
    have hdiff_obj : P.sqpSubproblemObj x μ M ρ ξ χξ - P.sqpSubproblemObj x μ M ρ 0 projT =
        ⟪gradient P.obj x - (fderiv ℝ P.eqCon x).adjoint (μ - ρ⁻¹ • P.eqCon x), ξ⟫_ℝ +
          (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp)) +
          (ρ / 2 : ℝ) * ∑ i : Fin r, (‖χξ i‖ ^ 2 - ‖projT i‖ ^ 2) := by
      rw [sqpSubproblemObj_apply, sqpSubproblemObj_apply, inner_zero_right, WithLp.ofLp_zero,
        Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, zero_add,
        Finset.sum_sub_distrib]; ring
    have hM_half := mul_le_mul_of_nonneg_left (hM_hi ξ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [sqpSubproblemObj_apply, sqpSubproblemObj_apply, inner_zero_right, WithLp.ofLp_zero,
      Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, zero_add] at hdiff_obj
    linarith
  have hξ_val : ⟪P.sqpMeritGrad ρ μ ω x, ξ⟫_ℝ + (L / 2 : ℝ) * ‖ξ‖ ^ 2 =
      -(1 / (2 * L)) * ‖P.sqpMeritGrad ρ μ ω x‖ ^ 2 := by
    dsimp only [ξ]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L), mul_pow]
    field_simp [hL.ne']; ring
  have hquad_nn : 0 ≤ (1 / 2 : ℝ) * (pVec.ofLp ⬝ᵥ (M *ᵥ pVec.ofLp)) :=
    mul_nonneg (by norm_num) ((mul_nonneg hν₁.le (sq_nonneg _)).trans (hM_lo pVec))
  have hsum_nn : 0 ≤ (ρ / 2 : ℝ) * ∑ i : Fin r, ‖χ i - projT i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨hp_norm, by linarith⟩

/-- If Algorithm 3 generates only finitely many V- or O-iterates and Assumptions (a)–(b) hold
(`[YA22, Theorems 5 & 6]`, `main.tex:1474`), then Algorithm 3 generates infinitely many
M-iterates. -/
theorem IsSqpAKKT2Seq.infinitelyMany_M_of_finitelyMany_VO {n p r : ℕ} {d : Fin r → ℕ}
    {P : SocpProblem n p r d} (hP : P.IsC2) (seq : P.IsSqpAKKT2Seq)
    (hfinVO : ∃ K₀ : ℕ, ∀ k ≥ K₀, seq.kind k = .M ∨ seq.kind k = .F)
    (hAssumpA : ∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧ ∀ k, seq.xSeq k ∈ S)
    (hAssumpB : ∃ ν₁ ν₂ : ℝ, 0 < ν₁ ∧ 0 < ν₂ ∧
      (∀ k (hM : (seq.MSeq k).IsHermitian) i, ν₁ ≤ hM.eigenvalues i) ∧
      (∀ k (hH : (seq.HSeq k).IsHermitian) i, hH.eigenvalues i ≤ ν₂)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, seq.kind (φ m) = .M := by
  obtain ⟨K₀, hK₀⟩ := hfinVO
  obtain ⟨S, hS_comp, hxS⟩ := hAssumpA
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hM_eig, hH_eig⟩ := hAssumpB
  have hM_herm : ∀ k, (seq.MSeq k).IsHermitian := fun k ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact seq.isSymm_MSeq k
  have hH_herm : ∀ k, (seq.HSeq k).IsHermitian := fun k ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact seq.hHsym k
  have hM_lo : ∀ k (ξ : EuclideanSpace ℝ (Fin n)),
      ν₁ * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (seq.MSeq k *ᵥ ξ.ofLp) := fun k ξ ↦
    dotProduct_mulVec_ge_of_eigenvalues_ge (hM_herm k) (hM_eig k (hM_herm k)) ξ
  have hH_hi : ∀ k (ξ : EuclideanSpace ℝ (Fin n)),
      ξ.ofLp ⬝ᵥ (seq.HSeq k *ᵥ ξ.ofLp) ≤ ν₂ * ‖ξ‖ ^ 2 := fun k ξ ↦
    dotProduct_mulVec_le_of_eigenvalues_le (hH_herm k) (hH_eig k (hH_herm k)) ξ
  have hinfM : ∀ N : ℕ, ∃ k > N, seq.kind k = .M := by
    intro N; by_contra! hnoM
    let K₁ := max K₀ (N + 1)
    have hallF : ∀ k ≥ K₁, seq.kind k = .F := fun k hk ↦
      (hK₀ k ((le_max_left _ _).trans hk)).resolve_left
        (hnoM k ((lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _)).trans_le hk))
    let ρbar := seq.ρSeq K₁
    let μbar := seq.μSeq K₁
    let ωbar := seq.ωSeq K₁
    let γbar := seq.γSeq K₁
    have hρbar_pos : 0 < ρbar := seq.rho_pos K₁
    have hγbar_pos : 0 < γbar := (seq.phi_psi_gamma_pos K₁).2.2
    have hconst : ∀ t : ℕ, seq.ρSeq (K₁ + t) = ρbar ∧ seq.μSeq (K₁ + t) = μbar ∧
        seq.ωSeq (K₁ + t) = ωbar ∧ seq.γSeq (K₁ + t) = γbar := by
      intro t; induction t with
      | zero => exact ⟨rfl, rfl, rfl, rfl⟩
      | succ t ih =>
        have hkF := hallF (K₁ + t) (by omega)
        have hgt : γbar < ‖P.sqpMeritGrad ρbar μbar ωbar (seq.xSeq (K₁ + t + 1))‖ := by
          by_contra! hle
          have hk' := hkF
          rw [IsSqpAKKT2Seq.kind_def, vomfKind_def, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2] at hk'
          split_ifs at hk'
        have h1 := congrArg (fun u ↦ u.1) (seq.hvomf (K₁ + t))
        have h2 := congrArg (fun u ↦ u.2.1) (seq.hvomf (K₁ + t))
        have h3 := congrArg (fun u ↦ u.2.2.2.2) (seq.hvomf (K₁ + t))
        rw [vomfUpdate_def, ← seq.kind_def (K₁ + t), hkF] at h1 h2 h3
        dsimp only at h1 h2 h3
        have hρ_eq : seq.ρSeq (K₁ + t + 1) = ρbar := by
          rw [seq.hrho (K₁ + t), ih.1, ih.2.1, ih.2.2.1, ih.2.2.2,
            ite_eq_right_iff.mpr fun hle ↦ (hgt.not_ge hle).elim]
        refine ⟨by rw [← add_assoc]; exact hρ_eq,
          by rw [← add_assoc, h1, ih.2.1],
          by rw [← add_assoc, h2, ih.2.2.1],
          by rw [← add_assoc, h3, ih.2.2.2]⟩
    have hconst' : ∀ k ≥ K₁, seq.ρSeq k = ρbar ∧ seq.μSeq k = μbar ∧
        seq.ωSeq k = ωbar ∧ seq.γSeq k = γbar := fun k hk ↦ by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk; exact hconst t
    have hgrad_gt : ∀ k ≥ K₁ + 1, γbar < ‖P.sqpMeritGrad ρbar μbar ωbar (seq.xSeq k)‖ := by
      intro k hk
      obtain ⟨k', hk', rfl⟩ : ∃ k' ≥ K₁, k = k' + 1 := ⟨k - 1, by omega, by omega⟩
      have hkF := hallF k' hk'
      have hc := hconst' k' hk'
      by_contra! hle
      rw [IsSqpAKKT2Seq.kind_def, vomfKind_def, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at hkF
      split_ifs at hkF
    let F := P.sqpMerit ρbar μbar ωbar
    let g := P.sqpMeritGrad ρbar μbar ωbar
    have hg_cont : Continuous g := continuous_sqpMeritGrad hP ρbar μbar ωbar
    have ⟨C_eq, hC_eq_nn, hC_eq⟩ : ∃ C ≥ 0, ∀ x ∈ S, ‖fderiv ℝ P.eqCon x‖ ≤ C := by
      obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn
        (hP.2.1.continuous_fderiv (by norm_num)).continuousOn
      exact ⟨max 0 C, le_max_left _ _, fun x hx ↦ (hC x hx).trans (le_max_right _ _)⟩
    have hC_soc_ex : ∀ i : Fin r, ∃ C ≥ 0, ∀ x ∈ S, ‖fderiv ℝ (P.socCon i) x‖ ≤ C := fun i ↦ by
      obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn
        ((hP.2.2 i).continuous_fderiv (by norm_num)).continuousOn
      exact ⟨max 0 C, le_max_left _ _, fun x hx ↦ (hC x hx).trans (le_max_right _ _)⟩
    choose C_soc hC_soc_nn hC_soc using hC_soc_ex
    have ⟨G_max, hG_nn, hG_max⟩ : ∃ C ≥ 0, ∀ x ∈ S, ‖g x‖ ≤ C := by
      obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hg_cont.continuousOn
      exact ⟨max 0 C, le_max_left _ _, fun x hx ↦ (hC x hx).trans (le_max_right _ _)⟩
    have ⟨R_S, hR_S_nn, hR_S⟩ : ∃ C ≥ 0, ∀ x ∈ S, ‖x‖ ≤ C := by
      obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn continuous_id.continuousOn
      exact ⟨max 0 C, le_max_left _ _, fun x hx ↦ (hC x hx).trans (le_max_right _ _)⟩
    let L : ℝ := ν₂ + ρbar⁻¹ * C_eq ^ 2 + ρbar⁻¹ * ∑ i : Fin r, C_soc i ^ 2
    have hL_pos : 0 < L := by
      have h1 : 0 ≤ ρbar⁻¹ * C_eq ^ 2 := by positivity
      have h2 : 0 ≤ ρbar⁻¹ * ∑ i : Fin r, C_soc i ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hρbar_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hM_hi : ∀ k ≥ K₁ + 1, ∀ ξ : EuclideanSpace ℝ (Fin n),
        ξ.ofLp ⬝ᵥ (seq.MSeq k *ᵥ ξ.ofLp) +
          ρbar⁻¹ * ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) (seq.xSeq k) ξ‖ ^ 2 ≤ L * ‖ξ‖ ^ 2 := by
      intro k hk ξ
      have hc := hconst' k (by omega)
      have hMeq : ξ.ofLp ⬝ᵥ (seq.MSeq k *ᵥ ξ.ofLp) = ξ.ofLp ⬝ᵥ (seq.HSeq k *ᵥ ξ.ofLp) +
          ρbar⁻¹ * ‖fderiv ℝ P.eqCon (seq.xSeq k) ξ‖ ^ 2 := by
        rw [seq.hM_eq k, hc.1, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_apply,
          jacobianMatrix_mulVec, PiLp.norm_sq_eq_of_L2]
        simp [dotProduct, sq]
      have hHe := hH_hi k ξ
      have heq_b : ‖fderiv ℝ P.eqCon (seq.xSeq k) ξ‖ ^ 2 ≤ C_eq ^ 2 * ‖ξ‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (((fderiv ℝ P.eqCon (seq.xSeq k)).le_opNorm ξ).trans
            (mul_le_mul_of_nonneg_right (hC_eq _ (hxS k)) (norm_nonneg _))) 2
      have hsoc_b : ∑ i : Fin r, ‖fderiv ℝ (P.socCon i) (seq.xSeq k) ξ‖ ^ 2 ≤
          (∑ i : Fin r, C_soc i ^ 2) * ‖ξ‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (((fderiv ℝ (P.socCon i) (seq.xSeq k)).le_opNorm ξ).trans
            (mul_le_mul_of_nonneg_right (hC_soc i _ (hxS k)) (norm_nonneg _))) 2
      have h1 := mul_le_mul_of_nonneg_left heq_b (inv_nonneg.mpr hρbar_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hsoc_b (inv_nonneg.mpr hρbar_pos.le)
      dsimp only [L]; nlinarith
    let R_p : ℝ := (2 / ν₁) * G_max
    have hR_p_nn : 0 ≤ R_p := by positivity
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (R_S + R_p)
    have hB_uc : UniformContinuousOn g B :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
        (R_S + R_p)).uniformContinuousOn_of_continuous hg_cont.continuousOn
    let η : ℝ := (1 - seq.τ) * ν₁ * γbar / (4 * L)
    have hη_pos : 0 < η := by
      have h1 : 0 < 1 - seq.τ := sub_pos.mpr seq.hτ.2
      positivity
    rw [Metric.uniformContinuousOn_iff] at hB_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hB_uc η hη_pos
    obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos (by positivity : 0 < R_p + 1))
      seq.hβ.2
    have hj₀_mul : seq.β ^ j₀ * R_p < δ := by
      have h1 : seq.β ^ j₀ * (R_p + 1) < δ := (lt_div_iff₀ (by positivity : 0 < R_p + 1)).mp hj₀
      have h2 : seq.β ^ j₀ * R_p ≤ seq.β ^ j₀ * (R_p + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg seq.hβ.1.le _)
      exact h2.trans_lt h1
    let c : ℝ := seq.τ * (seq.β ^ j₀) * (γbar ^ 2 / (2 * L))
    have hc_pos : 0 < c := by
      have hbp : 0 < seq.β ^ j₀ := pow_pos seq.hβ.1 j₀
      have htp : 0 < seq.τ := seq.hτ.1
      positivity
    have hdec : ∀ k ≥ K₁ + 1, F (seq.xSeq (k + 1)) ≤ F (seq.xSeq k) - c := by
      intro k hk
      have hc := hconst' k (by omega)
      have hne0 : ‖P.sqpMeritGrad (seq.ρSeq k) (seq.μSeq k) (seq.ωSeq k) (seq.xSeq k)‖ ≠ 0 := by
        rw [hc.1, hc.2.1, hc.2.2.1]
        exact ((hγbar_pos).trans (hgrad_gt k hk)).ne'
      rcases seq.hstep k with
        ⟨h0, _⟩ | ⟨_, _, _, pVec, ℓ, hfeas, hmin, _, hstep_eq, harm, hmin_ℓ, hx_next⟩
      · exact (hne0 h0).elim
      · rw [hc.1, hc.2.2.1] at hfeas
        rw [hc.1, hc.2.1, hc.2.2.1] at hmin harm hmin_ℓ
        obtain ⟨hp_le, hΔ_le⟩ := sqpSubproblem_descent_bounds hρbar_pos hν₁ hL_pos
          (hM_lo k) (hM_hi k hk) hfeas hmin
        have hp_bound : ‖pVec‖ ≤ R_p := hp_le.trans
          (mul_le_mul_of_nonneg_left (hG_max _ (hxS k)) (by positivity))
        have hg_gt := hgrad_gt k hk
        have hΔ_lt : ⟪g (seq.xSeq k), pVec⟫_ℝ ≤ -(1 / (2 * L)) * γbar ^ 2 := by
          have hsq : γbar ^ 2 ≤ ‖g (seq.xSeq k)‖ ^ 2 :=
            pow_le_pow_left₀ hγbar_pos.le hg_gt.le 2
          nlinarith [show (0 : ℝ) < 1 / (2 * L) by positivity]
        have hℓ_le : ℓ ≤ j₀ := by
          by_contra! hj₀_lt
          let α : ℝ := seq.β ^ j₀
          have hα_pos : 0 < α := pow_pos seq.hβ.1 j₀
          have hF_diff : F (seq.xSeq k + α • pVec) - F (seq.xSeq k) -
              α * ⟪g (seq.xSeq k), pVec⟫_ℝ =
              ∫ t in (0 : ℝ)..α, ⟪g (seq.xSeq k + t • pVec) - g (seq.xSeq k), pVec⟫_ℝ := by
            let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ seq.xSeq k + t • pVec
            have hderiv : ∀ t ∈ uIcc (0 : ℝ) α,
                HasDerivAt (F ∘ γ) (⟪g (γ t), pVec⟫_ℝ) t := fun t _ ↦ by
              have hγ : HasDerivAt γ pVec t :=
                (((hasDerivAt_id t).smul_const pVec).const_add (seq.xSeq k)).congr_deriv
                  (one_smul ℝ pVec)
              have hF :=
                (P.hasGradientAt_sqpMerit hP hρbar_pos μbar ωbar (γ t)).hasFDerivAt.comp_hasDerivAt
                  t hγ
              rw [InnerProductSpace.toDual_apply_apply] at hF
              exact hF
            have hint1 : IntervalIntegrable (fun t ↦ ⟪g (γ t), pVec⟫_ℝ) volume 0 α :=
              (Continuous.inner
                (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
                continuous_const).intervalIntegrable 0 α
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
            have hint2 : IntervalIntegrable (fun _ : ℝ ↦ ⟪g (seq.xSeq k), pVec⟫_ℝ) volume 0 α :=
              intervalIntegrable_const
            have hcon : ∫ _t in (0 : ℝ)..α, ⟪g (seq.xSeq k), pVec⟫_ℝ =
                α * ⟪g (seq.xSeq k), pVec⟫_ℝ := by
              simp [intervalIntegral.integral_const, smul_eq_mul]
            have hF0 : (F ∘ γ) 0 = F (seq.xSeq k) := by simp [γ]
            have hFα : (F ∘ γ) α = F (seq.xSeq k + α • pVec) := rfl
            rw [← hFα, ← hF0, ← hftc, ← hcon, ← intervalIntegral.integral_sub hint1 hint2]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp only [inner_sub_left, γ]
          have hint_le : ∫ t in (0 : ℝ)..α, ⟪g (seq.xSeq k + t • pVec) - g (seq.xSeq k), pVec⟫_ℝ ≤
              α * ((1 - seq.τ) * (-⟪g (seq.xSeq k), pVec⟫_ℝ)) := by
            have hpt : ∀ t ∈ Icc (0 : ℝ) α,
                ⟪g (seq.xSeq k + t • pVec) - g (seq.xSeq k), pVec⟫_ℝ ≤
                  (1 - seq.τ) * (-⟪g (seq.xSeq k), pVec⟫_ℝ) := fun t ht ↦ by
              have hxB : seq.xSeq k ∈ B := by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact (hR_S _ (hxS k)).trans (by linarith)
              have hxtB : seq.xSeq k + t • pVec ∈ B := by
                rw [Metric.mem_closedBall, dist_zero_right]
                have ht_le1 : t ≤ 1 := ht.2.trans (pow_le_one₀ seq.hβ.1.le seq.hβ.2.le)
                calc ‖seq.xSeq k + t • pVec‖ ≤ ‖seq.xSeq k‖ + ‖t • pVec‖ := norm_add_le _ _
                  _ = ‖seq.xSeq k‖ + t * ‖pVec‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
                  _ ≤ R_S + 1 * R_p := add_le_add (hR_S _ (hxS k))
                      (mul_le_mul ht_le1 hp_bound (norm_nonneg _) zero_le_one)
                  _ = R_S + R_p := by ring
              have hdist : dist (seq.xSeq k + t • pVec) (seq.xSeq k) < δ := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
                exact (mul_le_mul ht.2 hp_bound (norm_nonneg _) hα_pos.le).trans_lt hj₀_mul
              have hgd : ‖g (seq.xSeq k + t • pVec) - g (seq.xSeq k)‖ < η :=
                by simpa [dist_eq_norm] using hδ _ hxtB _ hxB hdist
              have h1 : ⟪g (seq.xSeq k + t • pVec) - g (seq.xSeq k), pVec⟫_ℝ ≤ η * ‖pVec‖ :=
                (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgd.le (norm_nonneg _))
              have h2 : η * ‖pVec‖ ≤ (1 - seq.τ) * (1 / (2 * L)) * γbar * ‖g (seq.xSeq k)‖ := by
                have hτ_nn : 0 ≤ 1 - seq.τ := (sub_pos.mpr seq.hτ.2).le
                have hmul := mul_le_mul_of_nonneg_left hp_le hη_pos.le
                have hsimp : η * ((2 / ν₁) * ‖g (seq.xSeq k)‖) =
                    (1 - seq.τ) * (1 / (2 * L)) * γbar * ‖g (seq.xSeq k)‖ := by
                  dsimp only [η]; field_simp [hν₁.ne', hL_pos.ne']; ring
                linarith
              have h3 : (1 - seq.τ) * (1 / (2 * L)) * γbar * ‖g (seq.xSeq k)‖ ≤
                  (1 - seq.τ) * (1 / (2 * L) * ‖g (seq.xSeq k)‖ ^ 2) := by
                have hτ_nn : 0 ≤ 1 - seq.τ := (sub_pos.mpr seq.hτ.2).le
                have hle : γbar ≤ ‖g (seq.xSeq k)‖ := hg_gt.le
                calc (1 - seq.τ) * (1 / (2 * L)) * γbar * ‖g (seq.xSeq k)‖
                    ≤ (1 - seq.τ) * (1 / (2 * L)) * ‖g (seq.xSeq k)‖ * ‖g (seq.xSeq k)‖ := by
                      gcongr
                  _ = (1 - seq.τ) * (1 / (2 * L) * ‖g (seq.xSeq k)‖ ^ 2) := by ring
              have h4 : (1 - seq.τ) * (1 / (2 * L) * ‖g (seq.xSeq k)‖ ^ 2) ≤
                  (1 - seq.τ) * (-⟪g (seq.xSeq k), pVec⟫_ℝ) := by
                have hτ_nn : 0 ≤ 1 - seq.τ := (sub_pos.mpr seq.hτ.2).le
                exact mul_le_mul_of_nonneg_left (by linarith) hτ_nn
              linarith
            have hmono := intervalIntegral.integral_mono_on hα_pos.le
              ((Continuous.inner ((hg_cont.comp (continuous_const.add
                (continuous_id.smul continuous_const))).sub continuous_const)
                continuous_const).intervalIntegrable 0 α)
              (intervalIntegrable_const (μ := volume)) hpt
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
            linarith
          have harm_j₀ : F (seq.xSeq k + α • pVec) ≤
              F (seq.xSeq k) + seq.τ * α * ⟪g (seq.xSeq k), pVec⟫_ℝ := by linarith
          exact (hmin_ℓ j₀ hj₀_lt).not_ge harm_j₀
        have hstep_ge : seq.β ^ j₀ ≤ seq.stepSeq k := by
          rw [hstep_eq]
          exact pow_le_pow_of_le_one seq.hβ.1.le seq.hβ.2.le hℓ_le
        have hτs : seq.τ * (seq.stepSeq k) * ⟪g (seq.xSeq k), pVec⟫_ℝ ≤
            seq.τ * (seq.β ^ j₀) * (-(1 / (2 * L)) * γbar ^ 2) := by
          have h1 : seq.τ * (seq.stepSeq k) * ⟪g (seq.xSeq k), pVec⟫_ℝ ≤
              seq.τ * (seq.stepSeq k) * (-(1 / (2 * L)) * γbar ^ 2) :=
            mul_le_mul_of_nonneg_left hΔ_lt (mul_nonneg seq.hτ.1.le
              (by rw [hstep_eq]; exact pow_nonneg seq.hβ.1.le _))
          have h2 : seq.τ * (seq.stepSeq k) * (-(1 / (2 * L)) * γbar ^ 2) ≤
              seq.τ * (seq.β ^ j₀) * (-(1 / (2 * L)) * γbar ^ 2) := by
            have hneg : -(1 / (2 * L)) * γbar ^ 2 ≤ 0 := by
              have : 0 ≤ (1 / (2 * L)) * γbar ^ 2 := by positivity
              linarith
            exact mul_le_mul_of_nonpos_right
              (mul_le_mul_of_nonneg_left hstep_ge seq.hτ.1.le) hneg
          exact h1.trans h2
        rw [hx_next]
        change F (seq.xSeq k + seq.stepSeq k • pVec) ≤ F (seq.xSeq k) - c
        change F (seq.xSeq k + seq.stepSeq k • pVec) ≤
          F (seq.xSeq k) + seq.τ * seq.stepSeq k * ⟪g (seq.xSeq k), pVec⟫_ℝ at harm
        have hring : seq.τ * (seq.β ^ j₀) * (-(1 / (2 * L)) * γbar ^ 2) = -c := by
          dsimp only [c]; ring
        linarith [harm, hτs, hring]
    have hF_cont : Continuous F := by
      have hFeq : F = fun x ↦ P.obj x + (1 / (2 * ρbar)) * ‖ρbar • μbar - P.eqCon x‖ ^ 2 +
          (1 / (2 * ρbar)) * ∑ i : Fin r,
            ‖(euclideanLorentz (d i)).proj (ρbar • ωbar i - P.socCon i x)‖ ^ 2 :=
        funext fun x ↦ P.sqpMerit_apply ρbar μbar ωbar x
      rw [hFeq]
      refine (hP.continuous_obj.add
        (((continuous_const.sub hP.continuous_eqCon).norm.pow 2).const_mul (1 / (2 * ρbar)))).add
        (Continuous.const_mul ?_ (1 / (2 * ρbar)))
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((euclideanLorentz (d i)).lipschitzWith_one_proj.continuous.comp
          (continuous_const.sub (hP.continuous_socCon i))).norm.pow 2).add ih
    obtain ⟨B_lo, hB_lo⟩ := hS_comp.bddBelow_image hF_cont.continuousOn
    have hstep_dec : ∀ m : ℕ, F (seq.xSeq (K₁ + 1 + m)) ≤ F (seq.xSeq (K₁ + 1)) - m * c := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hdec (K₁ + 1 + m) (by omega)
        rw [show K₁ + 1 + (m + 1) = K₁ + 1 + m + 1 by omega]; push_cast; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((F (seq.xSeq (K₁ + 1)) - B_lo) / c)
    have h1 := hB_lo ⟨seq.xSeq (K₁ + 1 + m), hxS _, rfl⟩
    have h2 := hstep_dec m
    have h3 : F (seq.xSeq (K₁ + 1)) - B_lo < m * c := (div_lt_iff₀ hc_pos).mp hm
    linarith
  choose step hgt hM_step using fun N ↦ hinfM N
  refine ⟨Nat.rec (step 0) (fun _ prev ↦ step prev),
    strictMono_nat_of_lt_succ fun m ↦ hgt _, fun m ↦ ?_⟩
  cases m with | zero => exact hM_step 0 | succ m => exact hM_step _

end FiniteVOMFAnalysis

end SocpProblem

end Papers.arxiv_2310_01971
