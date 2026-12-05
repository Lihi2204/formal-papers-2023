module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Kereta, B. Jin, "On the Convergence of
   Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces", arXiv:2302.05197
   (v1), https://arxiv.org/abs/2302.05197. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05197.ExactConvergence

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence Analysis for the Generalised Kaczmarz Model

This module formalizes Section 3.2 of Z. Kereta and B. Jin, *On the Convergence of Stochastic
Gradient Descent for Linear Inverse Problems in Banach Spaces* (`arXiv:2302.05197v1`):
- Uniform pointwise boundedness of Bregman distances and iterates for the generalized Kaczmarz
  scheme with `1 < q ≤ 2` (`lem:bounded_q_kaczmarz`),
- Almost sure and `L^1` convergence of generalized Kaczmarz SGD (`thm:L1_q_Kaczmarz_convergence`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2302_05197

section GeneralizedKaczmarz

private lemma rpow_average_le {N : ℕ} [NeZero N] {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a : Fin N → ℝ) (ha : ∀ j : Fin N, 0 ≤ a j) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, a j ^ θ ≤ ((N : ℝ)⁻¹ * ∑ j : Fin N, a j) ^ θ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set A : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, a j
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ ha j)
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  · rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
    · have hsum0 : ∑ j : Fin N, a j = 0 := by
        have h := congrArg (fun x ↦ (N : ℝ) * x) hA0.symm
        dsimp only [A] at h
        rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, mul_zero] at h
      have haj0 : ∀ j : Fin N, a j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ ha i)).mp hsum0 j (Finset.mem_univ j)
      simp [haj0, Real.zero_rpow hθ_pos.ne', ← hA0]
    · have htangent : ∀ t : ℝ, 0 ≤ t → t ^ θ ≤ 1 + θ * (t - 1) := by
        intro t ht
        have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith : 0 ≤ 1 - θ)
          ht zero_le_one (by ring : θ + (1 - θ) = 1)
        rw [Real.one_rpow, mul_one] at hgm
        linarith
      have hratio_sum : (N : ℝ)⁻¹ * ∑ j : Fin N, (a j / A) ^ θ ≤ 1 := by
        have hterm : ∀ j : Fin N, (a j / A) ^ θ ≤ 1 + θ * (a j / A - 1) := fun j ↦
          htangent (a j / A) (div_nonneg (ha j) hA_pos.le)
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.sum_div] at hsum
        have hsum_a : ∑ j : Fin N, a j = (N : ℝ) * A := by
          dsimp only [A]
          field_simp
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_a,
          mul_div_cancel_right₀ (N : ℝ) hA_pos.ne', mul_one] at hsum
        have hrhs_eq : (N : ℝ) + θ * ((N : ℝ) - N) = N := by ring
        rw [hrhs_eq] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
        rwa [inv_mul_cancel₀ hN_pos.ne'] at hmul
      have hrew : (N : ℝ)⁻¹ * ∑ j : Fin N, a j ^ θ =
          A ^ θ * ((N : ℝ)⁻¹ * ∑ j : Fin N, (a j / A) ^ θ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.div_rpow (ha j) hA_pos.le]
        have hA_ne : A ^ θ ≠ 0 := (Real.rpow_pos_of_pos hA_pos θ).ne'
        field_simp
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left hratio_sum (Real.rpow_nonneg hA_pos.le θ)).trans_eq
        (mul_one _)

variable {N : ℕ} [NeZero N] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedSpace.IsSmoothNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Uniform pointwise boundedness of generalized Kaczmarz iterates** (`lem:bounded_q_kaczmarz`):
for `1 < q ≤ 2`, `1 < p^* ≤ 2`, and any single-valued selection `jY` of `J_q^Y` on an arbitrary
normed space `Y`, if `L_max^{p^*} (G_{p^*} / p^*) μ_{k+1}^{p^* - 1} ≤ 1` for all `k` and
`∑_{k=0}^∞ μ_{k+1}^{p^*} < ∞`, then for every `k` and every `ω`:
`B_p(x_k(ω), x†) ≤ B_p(x_0, x†) + L_max^{p^*} (G_{p^*} / p^*) ∑_{j=0}^∞ μ_{j+1}^{p^*}`
and `(x_k)` is uniformly bounded. -/
theorem bounded_q_kaczmarz {p q G : ℝ} (hp : 1 < p)
    (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hX : NormedSpace.IsPConvex X p)
    [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xHat : X) (hx : ∀ i : Fin N, A i xHat = y i)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hμ_bound : ∀ k, maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
      μ (k + 1) ^ (Real.conjExponent p - 1) ≤ 1)
    (hμ_qStar : Summable (fun k ↦ μ (k + 1) ^ Real.conjExponent p))
    (x₀ : X) {Ω : Type*} (idx : ℕ → Ω → Fin N) :
    (∀ k : ℕ, ∀ ω : Ω,
      bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat ≤
        bregman p x₀ xHat +
          maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
            ∑' j : ℕ, μ (j + 1) ^ Real.conjExponent p) ∧
    (∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ∀ ω : Ω, ‖sgdIterates p jY A y μ x₀ idx k ω‖ ≤ R) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hG_pos : 0 < G := hG.1
  set pStar : ℝ := Real.conjExponent p
  set qStar : ℝ := Real.conjExponent q
  have hpq : p.HolderConjugate pStar := Real.HolderConjugate.conjExponent hp
  have hqq : q.HolderConjugate qStar := Real.HolderConjugate.conjExponent hq1
  have hpStar_pos : 0 < pStar := hpq.symm.pos
  have hqStar_pos : 0 < qStar := hqq.symm.pos
  by_cases hsub : Subsingleton X
  · refine ⟨fun k ω ↦ ?_, ⟨‖xHat‖, norm_nonneg _, fun k ω ↦ ?_⟩⟩
    · rw [Subsingleton.elim (sgdIterates p jY A y μ x₀ idx k ω) xHat, bregman_self]
      exact add_nonneg (bregman_nonneg hp x₀ xHat)
        (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg A) _)
            (div_nonneg hG_pos.le hpStar_pos.le))
          (tsum_nonneg fun j ↦ Real.rpow_nonneg (hμ_nonneg _) _))
    · rw [Subsingleton.elim (sgdIterates p jY A y μ x₀ idx k ω) xHat]
  have hnontriv : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  have hpStar2 : pStar ≤ 2 := by
    obtain ⟨C, hC⟩ := NormedSpace.isPConvex_iff.mp hX
    have hp2 : 2 ≤ p := hC.two_le_of_nontrivial hp.le
    have hinv_p : p⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp2
    have hinv_pStar : (2 : ℝ)⁻¹ ≤ pStar⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
    exact le_of_not_gt fun hlt ↦ by
      linarith [(inv_lt_inv₀ hpStar_pos (by positivity : (0 : ℝ) < 2)).mpr hlt]
  have hqStar_ge2 : 2 ≤ qStar := by
    have hq_ne : q ≠ 0 := by linarith
    have hqStar_ne : qStar ≠ 0 := by linarith
    have hinv := hqq.inv_add_inv_eq_one
    have hle : (2 : ℝ)⁻¹ ≤ q⁻¹ := inv_anti₀ hq_pos hq2
    have hqStar_inv : qStar⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith
    exact le_of_not_gt fun hlt ↦ by
      linarith [(inv_lt_inv₀ (by positivity : (0 : ℝ) < 2) hqStar_pos).mpr hlt]
  set θ : ℝ := pStar / qStar
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_one : θ ≤ 1 := (div_le_one (by linarith)).mpr (hpStar2.trans hqStar_ge2)
  have hexp_pq : (q - 1) * pStar = q * θ := by
    have hq_ne : q ≠ 0 := by linarith
    have hqStar_ne : qStar ≠ 0 := by linarith
    have hconj := hqq.inv_add_inv_eq_one
    have hq1_eq : (q - 1) / q = qStar⁻¹ := by
      field_simp [hq_ne, hqStar_ne] at hconj ⊢
      linarith
    calc
      (q - 1) * pStar = q * ((q - 1) / q) * pStar := by
        field_simp
      _ = q * qStar⁻¹ * pStar := by rw [hq1_eq]
      _ = q * θ := by
        dsimp only [θ]
        ring
  set C₀ : ℝ := maxBlockNorm A ^ pStar * (G / pStar)
  have hC₀_nonneg : 0 ≤ C₀ :=
    mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg A) _) (div_nonneg hG_pos.le hpStar_pos.le)
  have hstep_single : ∀ j : ℕ, ∀ ω : Ω,
      bregman p (sgdIterates p jY A y μ x₀ idx (j + 1) ω) xHat ≤
        bregman p (sgdIterates p jY A y μ x₀ idx j ω) xHat + C₀ * μ (j + 1) ^ pStar := by
    intro j ω
    set xj : X := sgdIterates p jY A y μ x₀ idx j ω
    set ij : Fin N := idx (j + 1) ω
    have hdesc := bregman_sgdStep_le hp hG jY A y (μ (j + 1)) ij xj xHat
    rw [abs_of_nonneg (hμ_nonneg (j + 1))] at hdesc
    set a : ℝ := ‖A ij xj - y ij‖ ^ q
    have ha_nonneg : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) q
    have hpair : (stochGrad jY A y ij xj) (xj - xHat) = a := by
      rw [stochGrad_apply_sub hq1 hjY A y ij xj xHat (hx ij), blockObj_def]
      dsimp only [a]
      rw [mul_div_cancel₀ _ hq_pos.ne']
    have hgnorm : ‖stochGrad jY A y ij xj‖ ^ pStar ≤ maxBlockNorm A ^ pStar * a ^ θ := by
      have h1 := norm_stochGrad_le hq1 hjY A y ij xj
      have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 hpStar_pos.le
      rw [Real.mul_rpow (maxBlockNorm_nonneg A) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), hexp_pq, Real.rpow_mul (norm_nonneg _)] at hpow
      exact hpow
    have hterm_le :
        G / pStar * μ (j + 1) ^ pStar * ‖stochGrad jY A y ij xj‖ ^ pStar ≤
          C₀ * μ (j + 1) ^ pStar * a ^ θ := by
      have h1 := mul_le_mul_of_nonneg_left hgnorm
        (mul_nonneg (div_nonneg hG_pos.le hpStar_pos.le)
          (Real.rpow_nonneg (hμ_nonneg (j + 1)) pStar))
      refine h1.trans_eq ?_
      dsimp only [C₀]
      ring
    have hdiff_le : -μ (j + 1) * a + C₀ * μ (j + 1) ^ pStar * a ^ θ ≤ C₀ * μ (j + 1) ^ pStar := by
      rcases le_total 1 a with ha1 | ha1
      · have haθ : a ^ θ ≤ a := Real.rpow_le_self_of_one_le ha1 hθ_le_one
        have h1 : C₀ * μ (j + 1) ^ pStar * a ^ θ ≤ C₀ * μ (j + 1) ^ pStar * a :=
          mul_le_mul_of_nonneg_left haθ
            (mul_nonneg hC₀_nonneg (Real.rpow_nonneg (hμ_nonneg _) pStar))
        have hmu_eq : μ (j + 1) ^ pStar = μ (j + 1) * μ (j + 1) ^ (pStar - 1) := by
          rcases eq_or_lt_of_le (hμ_nonneg (j + 1)) with h0 | hpos
          · rw [← h0, Real.zero_rpow hpStar_pos.ne', zero_mul]
          · rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (pStar - 1) ≠ 0),
              add_sub_cancel]
        have hrew : C₀ * μ (j + 1) ^ pStar * a =
            (C₀ * μ (j + 1) ^ (pStar - 1)) * (μ (j + 1) * a) := by
          rw [hmu_eq]
          ring
        have hcoef : (C₀ * μ (j + 1) ^ (pStar - 1)) * (μ (j + 1) * a) ≤ 1 * (μ (j + 1) * a) :=
          mul_le_mul_of_nonneg_right (hμ_bound j) (mul_nonneg (hμ_nonneg _) ha_nonneg)
        have hrhs_nonneg : 0 ≤ C₀ * μ (j + 1) ^ pStar :=
          mul_nonneg hC₀_nonneg (Real.rpow_nonneg (hμ_nonneg _) pStar)
        linarith
      · have haθ : a ^ θ ≤ 1 := Real.rpow_le_one ha_nonneg ha1 hθ_pos.le
        have h1 : C₀ * μ (j + 1) ^ pStar * a ^ θ ≤ C₀ * μ (j + 1) ^ pStar * 1 :=
          mul_le_mul_of_nonneg_left haθ
            (mul_nonneg hC₀_nonneg (Real.rpow_nonneg (hμ_nonneg _) pStar))
        have h2 : 0 ≤ μ (j + 1) * a := mul_nonneg (hμ_nonneg _) ha_nonneg
        linarith
    change bregman p (sgdStep p jY A y (μ (j + 1)) ij xj) xHat ≤
      bregman p xj xHat + C₀ * μ (j + 1) ^ pStar
    rw [hpair] at hdesc
    linarith
  have hpartial : ∀ k : ℕ, ∀ ω : Ω,
      bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat ≤
        bregman p x₀ xHat + C₀ * ∑ j ∈ Finset.range k, μ (j + 1) ^ pStar := by
    intro k ω
    induction k with
    | zero =>
      rw [sgdIterates_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep_single k ω, ih]
  set B_sup : ℝ := bregman p x₀ xHat + C₀ * ∑' j : ℕ, μ (j + 1) ^ pStar
  have hbreg_unif : ∀ k : ℕ, ∀ ω : Ω,
      bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat ≤ B_sup := by
    intro k ω
    refine (hpartial k ω).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left
      (hμ_qStar.sum_le_tsum (Finset.range k) fun j _ ↦ Real.rpow_nonneg (hμ_nonneg _) pStar)
      hC₀_nonneg
  refine ⟨hbreg_unif, ?_⟩
  set R : ℝ := ((2 * (p / (p - 1))) ^ p * max (‖xHat‖ ^ p) B_sup) ^ ((1 : ℝ) / p)
  refine ⟨R, Real.rpow_nonneg (by positivity) _, fun k ω ↦ ?_⟩
  have hcoer := bregman_coercivity hp (hbreg_unif k ω)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hcoer
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / p)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow

/-- **Almost sure and `L^1` convergence of the generalized Kaczmarz SGD scheme**
(`thm:L1_q_Kaczmarz_convergence`): for `1 < q ≤ 2`, `1 < p^* ≤ 2`, and any single-valued selection
`jY` of `J_q^Y` on an arbitrary normed space `Y`, if `∑_{k=1}^∞ μ_k = ∞`,
`∑_{k=1}^∞ μ_k^{p^*} < ∞`, and `L_max^{p^*} (G_{p^*} / p^*) μ_{k+1}^{p^* - 1} ≤ 1` for all `k`:
1. `(x_k)` converges almost surely to a solution of `A x = y` and
   `ℙ(lim_{k→∞} inf_{\tilde{x} ∈ X_{min}} ‖x_k - \tilde{x}‖ = 0) = 1`;
2. If `J_p^X(x_0) ∈ closure (range A^*)`, then `B_p(x_k, x†) → 0` a.s. and
   `lim_{k→∞} 𝔼[B_p(x_k, x†)] = 0`. -/
theorem convergence_q_kaczmarz (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p q G : ℝ} (hp : 1 < p) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hX : NormedSpace.IsPConvex X p)
    [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP q w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xDagger : X) (hxDagger : IsMinNormSolution (kaczmarzOp r A) (WithLp.toLp r y) xDagger)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_div : ¬ Summable (fun k ↦ μ (k + 1)))
    (hμ_qStar : Summable (fun k ↦ μ (k + 1) ^ Real.conjExponent p))
    (hμ_bound : ∀ k, maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
      μ (k + 1) ^ (Real.conjExponent p - 1) ≤ 1)
    (x₀ : X) {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k))
    (h_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (idx (k + 1)) inferInstance) (ℱ k) prob)
    (h_unif : ∀ k (j : Fin N), prob (idx (k + 1) ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹) :
    (∀ᵐ ω ∂prob,
      ∃ xHat : X, (∀ i : Fin N, A i xHat = y i) ∧
        Tendsto (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω) atTop (𝓝 xHat)) ∧
    prob {ω : Ω |
      Tendsto (fun k ↦ sInf {d : ℝ | ∃ xTilde : X,
        (∀ i : Fin N, A i xTilde = y i) ∧ d = ‖sgdIterates p jY A y μ x₀ idx k ω - xTilde‖})
        atTop (𝓝 0)} = 1 ∧
    (NormedSpace.dualityMapP p x₀ ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
        StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
          Set (StrongDual ℝ X)) →
      (∀ᵐ ω ∂prob,
        Tendsto (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω) atTop (𝓝 xDagger)) ∧
      Tendsto (fun k ↦ ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob)
        atTop (𝓝 0)) := by
  have hxDagger_sol : ∀ i : Fin N, A i xDagger = y i := fun i ↦ by
    simpa using congrArg (fun z ↦ z i) hxDagger.1
  by_cases hsub : Subsingleton X
  · have hconst : ∀ (k : ℕ) (ω : Ω), sgdIterates p jY A y μ x₀ idx k ω = xDagger :=
      fun _ _ ↦ Subsingleton.elim _ _
    refine ⟨Eventually.of_forall fun ω ↦ ⟨xDagger, hxDagger_sol, ?_, ?_⟩, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · simp only [hconst, bregman_self]
      exact tendsto_const_nhds
    · simp only [hconst]
      exact tendsto_const_nhds
    · have hS_eq : {ω : Ω | Tendsto (fun k ↦ sInf {d : ℝ | ∃ xTilde : X,
          (∀ i : Fin N, A i xTilde = y i) ∧ d = ‖sgdIterates p jY A y μ x₀ idx k ω - xTilde‖})
          atTop (𝓝 0)} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hs_eq : ∀ k : ℕ, sInf {d : ℝ | ∃ xTilde : X,
            (∀ i : Fin N, A i xTilde = y i) ∧
              d = ‖sgdIterates p jY A y μ x₀ idx k ω - xTilde‖} = 0 := fun k ↦ by
          refine le_antisymm ?_ ?_
          · refine csInf_le ⟨0, fun d ⟨_, _, hd⟩ ↦ hd ▸ norm_nonneg _⟩ ?_
            exact ⟨xDagger, hxDagger_sol, by simp [hconst]⟩
          · refine le_csInf ⟨0, xDagger, hxDagger_sol, by simp [hconst]⟩ ?_
            rintro d ⟨_, _, rfl⟩
            exact norm_nonneg _
        simp_rw [hs_eq]
        exact tendsto_const_nhds
      rw [hS_eq, measure_univ]
    · exact Eventually.of_forall fun ω ↦ by
        simp only [hconst, bregman_self]
        exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    · simp only [hconst, bregman_self, integral_zero]
      exact tendsto_const_nhds
  have hnontriv : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hG_pos : 0 < G := hG.1
  set pStar : ℝ := Real.conjExponent p
  set qStar : ℝ := Real.conjExponent q
  have hpq : p.HolderConjugate pStar := Real.HolderConjugate.conjExponent hp
  have hqq : q.HolderConjugate qStar := Real.HolderConjugate.conjExponent hq1
  have hpStar_pos : 0 < pStar := hpq.symm.pos
  have hqStar_pos : 0 < qStar := hqq.symm.pos
  have hpStar2 : pStar ≤ 2 := by
    obtain ⟨C, hC⟩ := NormedSpace.isPConvex_iff.mp hX
    have hp2 : 2 ≤ p := hC.two_le_of_nontrivial hp.le
    have hinv_p : p⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp2
    have hinv_pStar : (2 : ℝ)⁻¹ ≤ pStar⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
    exact le_of_not_gt fun hlt ↦ by
      linarith [(inv_lt_inv₀ hpStar_pos (by positivity : (0 : ℝ) < 2)).mpr hlt]
  have hqStar_ge2 : 2 ≤ qStar := by
    have hq_ne : q ≠ 0 := by linarith
    have hqStar_ne : qStar ≠ 0 := by linarith
    have hinv := hqq.inv_add_inv_eq_one
    have hle : (2 : ℝ)⁻¹ ≤ q⁻¹ := inv_anti₀ hq_pos hq2
    have hqStar_inv : qStar⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith
    exact le_of_not_gt fun hlt ↦ by
      linarith [(inv_lt_inv₀ (by positivity : (0 : ℝ) < 2) hqStar_pos).mpr hlt]
  set θ : ℝ := pStar / qStar
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_one : θ ≤ 1 := (div_le_one (by linarith)).mpr (hpStar2.trans hqStar_ge2)
  have hexp_pq : (q - 1) * pStar = q * θ := by
    have hq_ne : q ≠ 0 := by linarith
    have hqStar_ne : qStar ≠ 0 := by linarith
    have hconj := hqq.inv_add_inv_eq_one
    have hq1_eq : (q - 1) / q = qStar⁻¹ := by
      field_simp [hq_ne, hqStar_ne] at hconj ⊢
      linarith
    calc
      (q - 1) * pStar = q * ((q - 1) / q) * pStar := by field_simp
      _ = q * qStar⁻¹ * pStar := by rw [hq1_eq]
      _ = q * θ := by
        dsimp only [θ]
        ring
  obtain ⟨hbreg_bdd_all, R, hR_nonneg, hx_bdd_all⟩ :=
    bounded_q_kaczmarz hp hq1 hq2 hX hG hjY A y xDagger hxDagger_sol μ
      hμ_nonneg hμ_bound hμ_qStar x₀ idx
  set M_Ψ : ℝ := (maxBlockNorm A * (R + ‖xDagger‖)) ^ q / q
  have hΨ_nonneg : 0 ≤ M_Ψ :=
    div_nonneg
      (Real.rpow_nonneg (mul_nonneg (maxBlockNorm_nonneg A) (add_nonneg hR_nonneg (norm_nonneg _)))
        _)
      hq_pos.le
  have hΨ_bdd : ∀ k : ℕ, ∀ ω : Ω, totalObj q A y (sgdIterates p jY A y μ x₀ idx k ω) ≤ M_Ψ := by
    intro k ω
    have hblock : ∀ j : Fin N,
        blockObj q A y j (sgdIterates p jY A y μ x₀ idx k ω) ≤ M_Ψ := fun j ↦ by
      rw [blockObj_def]
      dsimp only [M_Ψ]
      refine div_le_div_of_nonneg_right ?_ hq_pos.le
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le
      rw [← hxDagger_sol j, ← map_sub]
      calc
        ‖A j (sgdIterates p jY A y μ x₀ idx k ω - xDagger)‖
          ≤ ‖A j‖ * ‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖ := (A j).le_opNorm _
        _ ≤ maxBlockNorm A * (R + ‖xDagger‖) :=
            mul_le_mul (norm_le_maxBlockNorm A j)
              ((norm_sub_le _ _).trans (add_le_add (hx_bdd_all k ω) le_rfl))
              (norm_nonneg _) (maxBlockNorm_nonneg A)
    rw [totalObj_def]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    exact (div_le_iff₀ hN_pos).mpr ((Finset.sum_le_sum fun j _ ↦ hblock j).trans_eq (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]))
  set stepFn : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p jY A y (μ (m + 1)) i x
  let V : ℕ → Ω → ℝ := fun k ω ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger
  let β : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let D : ℕ → Ω → ℝ := fun k ω ↦ q * μ (k + 1) * totalObj q A y (sgdIterates p jY A y μ x₀ idx k ω)
  set c_q : ℝ := maxBlockNorm A ^ pStar * q ^ θ * (G / pStar) * M_Ψ ^ θ
  have hc_q_nonneg : 0 ≤ c_q :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg A) _) (Real.rpow_nonneg hq_pos.le _))
        (div_nonneg hG_pos.le hpStar_pos.le))
      (Real.rpow_nonneg hΨ_nonneg _)
  let ξ : ℕ → Ω → ℝ := fun k _ ↦ c_q * μ (k + 1) ^ pStar
  have hV_adp : StronglyAdapted ℱ V := fun k ↦ by
    have hrew : V k = fun ω ↦ bregman p (pathEval stepFn x₀ k (pathPrefix idx k ω)) xDagger := by
      ext ω
      dsimp only [V]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    exact stronglyMeasurable_comp_pathPrefix idx k
      (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
      (fun σ ↦ bregman p (pathEval stepFn x₀ k σ) xDagger)
  have hβ_adp : StronglyAdapted ℱ β := fun _ ↦ stronglyMeasurable_const
  have hD_adp : StronglyAdapted ℱ D := fun k ↦ by
    have hrew : D k = fun ω ↦
        q * μ (k + 1) * totalObj q A y (pathEval stepFn x₀ k (pathPrefix idx k ω)) := by
      ext ω
      dsimp only [D]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    exact stronglyMeasurable_comp_pathPrefix idx k
      (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
      (fun σ ↦ q * μ (k + 1) * totalObj q A y (pathEval stepFn x₀ k σ))
  have hξ_adp : StronglyAdapted ℱ ξ := fun _ ↦ stronglyMeasurable_const
  have hV_int : ∀ k, Integrable (V k) prob := fun k ↦ by
    have hrew : V k = fun ω ↦ bregman p (pathEval stepFn x₀ k (pathPrefix idx k ω)) xDagger := by
      ext ω
      dsimp only [V]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx k
      (fun σ ↦ ‖bregman p (pathEval stepFn x₀ k σ) xDagger‖)
    exact Integrable.of_bound
      ((stronglyMeasurable_comp_pathPrefix idx k
        (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
        (fun σ ↦ bregman p (pathEval stepFn x₀ k σ) xDagger)).mono (ℱ.le k)).aestronglyMeasurable
      B (Eventually.of_forall hB)
  have hcond_le : ∀ k,
      prob[V (k + 1) | ℱ k] ≤ᵐ[prob] fun ω ↦ (1 + β k ω) * V k ω - D k ω + ξ k ω := by
    intro k
    let H : X → Fin N → ℝ := fun x j ↦
      bregman p x xDagger - μ (k + 1) * (stochGrad jY A y j x) (x - xDagger) +
        G / pStar * μ (k + 1) ^ pStar * ‖stochGrad jY A y j x‖ ^ pStar
    have hpwise : ∀ ω : Ω,
        V (k + 1) ω ≤ H (pathEval stepFn x₀ k (pathPrefix idx k ω)) (idx (k + 1) ω) := by
      intro ω
      have hpath := congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx k) ω
      dsimp only [V, H]
      rw [← hpath]
      have hdesc := bregman_sgdStep_le hp hG jY A y (μ (k + 1)) (idx (k + 1) ω)
        (sgdIterates p jY A y μ x₀ idx k ω) xDagger
      rwa [abs_of_nonneg (hμ_nonneg (k + 1))] at hdesc
    have hH_int :
        Integrable (fun ω ↦ H (pathEval stepFn x₀ k (pathPrefix idx k ω)) (idx (k + 1) ω))
          prob := by
      let H' : (Fin k → Fin N) × Fin N → ℝ := fun ⟨σ, j⟩ ↦ H (pathEval stepFn x₀ k σ) j
      obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx (k + 1)
        (fun σ ↦ ‖H (pathEval stepFn x₀ k fun m ↦ σ (Fin.castSucc m)) (σ ⟨k, Nat.lt_succ_self k⟩)‖)
      have hm1 : Measurable[ℱ (k + 1)] (pathPrefix idx k) :=
        measurable_pathPrefix idx k
          (fun m hm ↦ (h_adap m).mono (ℱ.mono (hm.trans (Nat.le_succ k))) le_rfl)
      have hm2 : Measurable[ℱ (k + 1)] (idx (k + 1)) := h_adap (k + 1)
      have hm_pair : Measurable (fun ω ↦ H' (pathPrefix idx k ω, idx (k + 1) ω)) :=
        (measurable_of_finite H').comp ((hm1.prodMk hm2).mono (ℱ.le (k + 1)) le_rfl)
      refine Integrable.of_bound hm_pair.stronglyMeasurable.aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ ?_)
      have hBω := hB ω
      have hsub_eq :
          (fun m : Fin k ↦ pathPrefix idx (k + 1) ω (Fin.castSucc m)) = pathPrefix idx k ω := rfl
      have hlast_eq : pathPrefix idx (k + 1) ω ⟨k, Nat.lt_succ_self k⟩ = idx (k + 1) ω := rfl
      rwa [hsub_eq, hlast_eq] at hBω
    have hmono := MeasureTheory.condExp_mono (m := ℱ k) (hV_int (k + 1)) hH_int
      (Eventually.of_forall hpwise)
    have hce := condExp_comp_pathPrefix ℱ prob idx h_adap h_indep h_unif k
      (fun σ j ↦ H (pathEval stepFn x₀ k σ) j)
    filter_upwards [hmono, hce] with ω hω1 hω2
    refine hω1.trans (hω2.le.trans ?_)
    set xk : X := pathEval stepFn x₀ k (pathPrefix idx k ω)
    have hxk_eq : xk = sgdIterates p jY A y μ x₀ idx k ω :=
      (congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx k) ω).symm
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hsum1 : (∑ j : Fin N, bregman p xk xDagger) = (N : ℝ) * bregman p xk xDagger := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum2 : (∑ j : Fin N, μ (k + 1) * (stochGrad jY A y j xk) (xk - xDagger)) =
        (N : ℝ) * (q * μ (k + 1) * totalObj q A y xk) := by
      have hterm : ∀ j : Fin N, μ (k + 1) * (stochGrad jY A y j xk) (xk - xDagger) =
          q * μ (k + 1) * blockObj q A y j xk := fun j ↦ by
        rw [stochGrad_apply_sub hq1 hjY A y j xk xDagger (hxDagger_sol j)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [totalObj_def]
      field_simp
    have hsum3_aux :
        (N : ℝ)⁻¹ * ∑ j : Fin N, G / pStar * μ (k + 1) ^ pStar * ‖stochGrad jY A y j xk‖ ^ pStar ≤
          maxBlockNorm A ^ pStar * q ^ θ * (G / pStar) * μ (k + 1) ^ pStar *
            totalObj q A y xk ^ θ := by
      have hterm : ∀ j : Fin N, ‖stochGrad jY A y j xk‖ ^ pStar ≤
          maxBlockNorm A ^ pStar * (q * blockObj q A y j xk) ^ θ := fun j ↦ by
        have h1 := norm_stochGrad_le hq1 hjY A y j xk
        have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 hpStar_pos.le
        rw [Real.mul_rpow (maxBlockNorm_nonneg A) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), hexp_pq, Real.rpow_mul (norm_nonneg _)] at hpow
        have hblock : q * blockObj q A y j xk = ‖A j xk - y j‖ ^ q := by
          rw [blockObj_def, mul_div_cancel₀ _ hq_pos.ne']
        rwa [hblock]
      have hle_sum :
          (∑ j : Fin N, G / pStar * μ (k + 1) ^ pStar * ‖stochGrad jY A y j xk‖ ^ pStar) ≤
            ∑ j : Fin N, G / pStar * μ (k + 1) ^ pStar *
              (maxBlockNorm A ^ pStar * (q * blockObj q A y j xk) ^ θ) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j)
          (mul_nonneg (div_nonneg hG_pos.le hpStar_pos.le) (Real.rpow_nonneg (hμ_nonneg _) pStar))
      have hjensen := rpow_average_le hθ_pos.le hθ_le_one
        (fun j : Fin N ↦ q * blockObj q A y j xk)
        (fun j ↦ mul_nonneg hq_pos.le (blockObj_nonneg hq_pos.le A y j xk))
      have havg_eq :
          (N : ℝ)⁻¹ * ∑ j : Fin N, q * blockObj q A y j xk = q * totalObj q A y xk := by
        rw [← Finset.mul_sum, totalObj_def]
        ring
      rw [havg_eq, Real.mul_rpow hq_pos.le (totalObj_nonneg hq_pos.le A y xk)] at hjensen
      have hmul_j :
          (N : ℝ)⁻¹ * ∑ j : Fin N, G / pStar * μ (k + 1) ^ pStar *
            (maxBlockNorm A ^ pStar * (q * blockObj q A y j xk) ^ θ) =
            maxBlockNorm A ^ pStar * (G / pStar) * μ (k + 1) ^ pStar *
              ((N : ℝ)⁻¹ * ∑ j : Fin N, (q * blockObj q A y j xk) ^ θ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hcoef_nn :
          0 ≤ maxBlockNorm A ^ pStar * (G / pStar) * μ (k + 1) ^ pStar :=
        mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg A) pStar)
            (div_nonneg hG_pos.le hpStar_pos.le))
          (Real.rpow_nonneg (hμ_nonneg (k + 1)) pStar)
      calc
        (N : ℝ)⁻¹ * ∑ j : Fin N, G / pStar * μ (k + 1) ^ pStar * ‖stochGrad jY A y j xk‖ ^ pStar
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, G / pStar * μ (k + 1) ^ pStar *
              (maxBlockNorm A ^ pStar * (q * blockObj q A y j xk) ^ θ) :=
            mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hN_pos.le)
        _ = maxBlockNorm A ^ pStar * (G / pStar) * μ (k + 1) ^ pStar *
              ((N : ℝ)⁻¹ * ∑ j : Fin N, (q * blockObj q A y j xk) ^ θ) := hmul_j
        _ ≤ maxBlockNorm A ^ pStar * (G / pStar) * μ (k + 1) ^ pStar *
              (q ^ θ * totalObj q A y xk ^ θ) :=
            mul_le_mul_of_nonneg_left hjensen hcoef_nn
        _ = maxBlockNorm A ^ pStar * q ^ θ * (G / pStar) * μ (k + 1) ^ pStar *
              totalObj q A y xk ^ θ := by ring
    have hrem :
        maxBlockNorm A ^ pStar * q ^ θ * (G / pStar) * μ (k + 1) ^ pStar *
            totalObj q A y xk ^ θ ≤ ξ k ω := by
      have hpow_Ψ : totalObj q A y xk ^ θ ≤ M_Ψ ^ θ :=
        Real.rpow_le_rpow (totalObj_nonneg hq_pos.le A y xk)
          (hxk_eq ▸ hΨ_bdd k ω) hθ_pos.le
      have hcoef_nn :
          0 ≤ maxBlockNorm A ^ pStar * q ^ θ * (G / pStar) * μ (k + 1) ^ pStar :=
        mul_nonneg
          (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg A) pStar)
              (Real.rpow_nonneg hq_pos.le θ))
            (div_nonneg hG_pos.le hpStar_pos.le))
          (Real.rpow_nonneg (hμ_nonneg (k + 1)) pStar)
      dsimp only [ξ, c_q]
      calc
        maxBlockNorm A ^ pStar * q ^ θ * (G / pStar) * μ (k + 1) ^ pStar * totalObj q A y xk ^ θ
          ≤ maxBlockNorm A ^ pStar * q ^ θ * (G / pStar) * μ (k + 1) ^ pStar * M_Ψ ^ θ :=
            mul_le_mul_of_nonneg_left hpow_Ψ hcoef_nn
        _ = maxBlockNorm A ^ pStar * q ^ θ * (G / pStar) * M_Ψ ^ θ * μ (k + 1) ^ pStar := by ring
    have havg : (N : ℝ)⁻¹ * ∑ j : Fin N, H xk j ≤
        V k ω - D k ω + ξ k ω := by
      dsimp only [H]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1, hsum2, mul_add, mul_sub]
      rw [← mul_assoc (N : ℝ)⁻¹ (N : ℝ) (bregman p xk xDagger), inv_mul_cancel₀ hN_pos.ne', one_mul,
        ← mul_assoc (N : ℝ)⁻¹ (N : ℝ) (q * μ (k + 1) * totalObj q A y xk),
        inv_mul_cancel₀ hN_pos.ne', one_mul]
      have hVxk : V k ω = bregman p xk xDagger := by
        dsimp only [V]
        rw [hxk_eq]
      have hDxk : D k ω = q * μ (k + 1) * totalObj q A y xk := by
        dsimp only [D]
        rw [hxk_eq]
      linarith [hsum3_aux, hrem]
    dsimp only [β]
    linarith
  have hasm : MeasureTheory.IsAlmostSupermartingale V β D ξ ℱ prob :=
    MeasureTheory.isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, hβ_adp, hD_adp, hξ_adp, hV_int,
        fun k ↦ Eventually.of_forall fun ω ↦ bregman_nonneg hp _ _,
        fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl,
        fun k ↦ Eventually.of_forall fun ω ↦
          mul_nonneg (mul_nonneg hq_pos.le (hμ_nonneg _))
            (totalObj_nonneg (q := q) hq_pos.le A y _),
        fun k ↦ Eventually.of_forall fun ω ↦
          mul_nonneg hc_q_nonneg (Real.rpow_nonneg (hμ_nonneg _) _),
        hcond_le⟩
  have hβ_sum : ∀ᵐ ω ∂prob, Summable (fun k ↦ β k ω) :=
    Eventually.of_forall fun _ ↦ summable_zero
  have hξ_sum : ∀ᵐ ω ∂prob, Summable (fun k ↦ ξ k ω) :=
    Eventually.of_forall fun _ ↦ (hμ_qStar.const_smul c_q).congr fun k ↦ by
      simp [ξ, smul_eq_mul, mul_comm]
  obtain ⟨hD_sum_ae, _⟩ := hasm.ae_summable_and_exists_tendsto hβ_sum hξ_sum
  have hae_path : ∀ᵐ ω ∂prob,
      (∃ xHat : X, (∀ i : Fin N, A i xHat = y i) ∧
        Tendsto (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xHat) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω) atTop (𝓝 xHat)) ∧
      (NormedSpace.dualityMapP p x₀ ∈
        closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp r A) :
          StrongDual ℝ (PiLp r (fun _ : Fin N ↦ Y)) →L[ℝ] StrongDual ℝ X).range :
            Set (StrongDual ℝ X)) →
        Tendsto (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω) atTop (𝓝 xDagger)) := by
    filter_upwards [hD_sum_ae] with ω hD_sum
    have hV_bdd :
        BddAbove (Set.range (fun k ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger)) :=
      ⟨bregman p x₀ xDagger + maxBlockNorm A ^ pStar * (G / pStar) * ∑' j : ℕ, μ (j + 1) ^ pStar,
        fun b hb ↦ by
          obtain ⟨k, rfl⟩ := hb
          exact hbreg_bdd_all k ω⟩
    have hobj_sum :
        Summable (fun k ↦ μ (k + 1) * totalObj q A y (sgdIterates p jY A y μ x₀ idx k ω)) := by
      have h1 : Summable (fun k ↦ q⁻¹ * (q * μ (k + 1) *
          totalObj q A y (sgdIterates p jY A y μ x₀ idx k ω))) := hD_sum.mul_left q⁻¹
      exact h1.congr fun k ↦ by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
    exact pathwise_sgd_convergence r hp hq1 hX hjY A y xDagger hxDagger
      μ hμ_nonneg hμ_div hμ_qStar (fun k ↦ idx k ω) (fun k ↦ sgdIterates p jY A y μ x₀ idx k ω)
      (fun _ ↦ rfl) hV_bdd hobj_sum
  refine ⟨hae_path.mono (fun _ h ↦ h.1), ?_, fun hx₀ ↦ ?_⟩
  · set S : Set Ω := {ω : Ω |
      Tendsto (fun k ↦ sInf {d : ℝ | ∃ xTilde : X,
        (∀ i : Fin N, A i xTilde = y i) ∧ d = ‖sgdIterates p jY A y μ x₀ idx k ω - xTilde‖})
        atTop (𝓝 0)}
    have hae_S : ∀ᵐ ω ∂prob, ω ∈ S := by
      filter_upwards [hae_path] with ω ⟨⟨xHat, hxHat_sol, _, hxHat_lim⟩, _⟩
      have hnorm_lim : Tendsto (fun k ↦ ‖sgdIterates p jY A y μ x₀ idx k ω - xHat‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hxHat_lim
      refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hnorm_lim
      · refine le_csInf
          ⟨‖sgdIterates p jY A y μ x₀ idx k ω - xDagger‖, xDagger, hxDagger_sol, rfl⟩ ?_
        rintro d ⟨_, _, rfl⟩
        exact norm_nonneg _
      · refine csInf_le ⟨0, fun d ⟨_, _, hd⟩ ↦ hd ▸ norm_nonneg _⟩ ?_
        exact ⟨xHat, hxHat_sol, rfl⟩
    have hS_null : prob Sᶜ = 0 := ae_iff.mp hae_S
    refine le_antisymm prob_le_one ?_
    have huniv : prob Set.univ ≤ prob S + prob Sᶜ :=
      (measure_mono (fun ω _ ↦ em (ω ∈ S))).trans (measure_union_le S Sᶜ)
    rw [measure_univ, hS_null, add_zero] at huniv
    exact huniv
  · have hae_xD := hae_path.mono (fun _ h ↦ h.2 hx₀)
    refine ⟨hae_xD, ?_⟩
    have hmeas_breg : ∀ k : ℕ,
        AEStronglyMeasurable
          (fun ω ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger) prob :=
      fun k ↦ by
        have hrew : (fun ω ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger) =
            fun ω ↦ bregman p (pathEval stepFn x₀ k (pathPrefix idx k ω)) xDagger := by
          ext ω
          rw [sgdIterates_eq_pathEval]
        rw [hrew]
        exact ((stronglyMeasurable_comp_pathPrefix idx k
          (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
          (fun σ ↦ bregman p (pathEval stepFn x₀ k σ) xDagger)).mono
          (ℱ.le k)).aestronglyMeasurable
    have hdom := tendsto_integral_of_dominated_convergence
      (fun _ : Ω ↦ bregman p x₀ xDagger +
        maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
          ∑' j : ℕ, μ (j + 1) ^ Real.conjExponent p)
      hmeas_breg
      (integrable_const _)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (bregman_nonneg hp _ _)]
        exact hbreg_bdd_all k ω)
      (hae_xD.mono fun _ h ↦ h.1)
    simpa only [integral_zero] using hdom

end GeneralizedKaczmarz

end Papers.arxiv_2302_05197
