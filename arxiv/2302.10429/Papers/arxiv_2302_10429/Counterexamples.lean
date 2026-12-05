module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v1), https://arxiv.org/abs/2302.10429v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10429.CounterexampleCarriers

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local-Drift and Unrepaired Convergence Counterexamples for `arXiv:2302.10429v1`

Self-contained counterexample witnesses on `EuclideanSpace ℝ (Fin 1)` for Discrepancies 3 and 4
of `arXiv:2302.10429v1`, building on `Papers.arxiv_2302_10429.CounterexampleCarriers`:

3. **Local-drift step contraction (`a = 1`) and local-offset bound**:
   - Setting `a = 1` in `(1 + a)(1 - η_l / λ)^2 + (1 + 1 / a) 16 η_l^2 L^2 ≤ 1 - η_l / λ` fails
     whenever `0 ≤ η_l < λ / 2`.
   - On linear heterogeneous smooth clients `F_0(x) = ⟪e_0, x⟫`, `F_1(x) = -⟪e_0, x⟫`
     (`L = 1 / 10000`, `σ_g = 1`, `σ_l = 0`) with `λ = 1, K = 10000, η_l = 1 / 10000`, the round-`0`
     weighted local offset satisfies `c^0 ≥ 1 / 18 > 8 / 625`, exceeding the stated `a = 1` bound.
4. **Unrepaired main convergence bound**:
   - On `F_0(x) = ‖x‖^2 / 2` (`L = 1, F^* = 0, σ_g = 0, σ_l = 1`) with `K = 1, α = 1, ρ = 0`,
     `λ = η_l = 1 / 1000`, and `T = 10 ^ 8` over `Fin T → Bool`, all hypotheses of
     `\label{convergence1}` hold while the time-averaged expected squared gradient norm exceeds
     `((T - 1) / T) * λ^2`, strictly violating the displayed right-hand side due to the omitted
     `O(L λ^2 σ_l^2)` mini-batch variance contribution from `E_t ‖z^{t+1} - z^t‖^2`.

## Main declarations

* Local-drift counterexamples: `not_local_drift_step_contraction_at_one`, `heteroLinearClient`,
  `isSmoothClientFamily_heteroLinearClient`, `hasBoundedHeterogeneity_heteroLinearClient`,
  `heteroDetGrad1`, `heteroDetGrad2`, `counterexample_local_drift_offset_bound`.
* Main-bound counterexample: `tapeNoiseVec`, `tapeGrad1`, `tapeGrad2`,
  `norm_gradient_zSeq_tape_sq_ge`, `counterexample_unrepaired_main_convergence`.

## Source correspondence

* `text/appendix.tex:587, 603-606`:
  `not_local_drift_step_contraction_at_one`, `counterexample_local_drift_offset_bound`.
* `text/convergence_analysis.tex:29-38` and
  `text/appendix.tex:658-660`:
  `norm_gradient_zSeq_tape_sq_ge`, `counterexample_unrepaired_main_convergence`.

## Formalization notes

Verifies concrete counterexamples on `EuclideanSpace ℝ (Fin 1)` for Discrepancies 3 and 4 in
`arXiv:2302.10429v1`: (3) Young parameter `a = 1` in the local-drift recursion, and (4) omitted
`O(L λ^2 σ_l^2)` mini-batch variance term in `\label{convergence1}`.
-/

public section

namespace Papers.arxiv_2302_10429

open MeasureTheory
open scoped RealInnerProductSpace

private lemma norm_smul_unitBasisVec_sq (c : ℝ) : ‖c • unitBasisVec‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, norm_unitBasisVec, mul_one, Real.norm_eq_abs, sq_abs]

/-! ### Discrepancy 3: Local-drift Young parameter `a = 1` and local-offset bound -/

/-- For Young parameter `a = 1`, the local-drift contraction inequality
`(1 + a) * (1 - η_l / lam)^2 + (1 + 1 / a) * 16 * η_l^2 * L^2 ≤ 1 - η_l / lam` fails whenever
`0 < lam` and `0 ≤ η_l < lam / 2` (in particular for `η_l = lam / K` with `K ≥ 3`). -/
theorem not_local_drift_step_contraction_at_one (η_l lam L : ℝ)
    (hlam : 0 < lam) (hη0 : 0 ≤ η_l) (hη_lt : η_l < lam / 2) :
    ¬ ((1 + (1 : ℝ)) * (1 - η_l / lam) ^ 2 + (1 + 1 / (1 : ℝ)) * 16 * η_l ^ 2 * L ^ 2 ≤
      1 - η_l / lam) := by
  have hr0 : 0 ≤ η_l / lam := div_nonneg hη0 hlam.le
  have hr_half : η_l / lam < 1 / 2 := by rw [div_lt_iff₀ hlam]; linarith
  have hsq : 0 ≤ η_l ^ 2 * L ^ 2 := by positivity
  intro hle; nlinarith

/-- Two-client linear heterogeneous family `F_0(x) = ⟪e_0, x⟫`, `F_1(x) = -⟪e_0, x⟫` on
`EuclideanSpace ℝ (Fin 1)` whose global average `TauCeti.finiteSumObj heteroLinearClient` is `0`. -/
@[expose] noncomputable def heteroLinearClient (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ⟪(if i = 0 then (1 : ℝ) else -1) • unitBasisVec, x⟫
theorem heteroLinearClient_def : heteroLinearClient = fun i x ↦
    ⟪(if i = 0 then (1 : ℝ) else -1) • unitBasisVec, x⟫ := rfl
@[simp, grind =] theorem heteroLinearClient_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    heteroLinearClient i x = ⟪(if i = 0 then (1 : ℝ) else -1) • unitBasisVec, x⟫ := rfl

/-- Global average objective `TauCeti.finiteSumObj heteroLinearClient` vanishes identically. -/
@[simp, grind =] theorem finiteSumObj_heteroLinearClient (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.finiteSumObj heteroLinearClient x = 0 := by
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
  simp [heteroLinearClient_apply, inner_neg_left]

/-- Exact constant gradient `∇F_i(x) = ± e_0` of `heteroLinearClient i`. -/
@[simp, grind =] theorem gradient_heteroLinearClient (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (heteroLinearClient i) x = (if i = 0 then (1 : ℝ) else -1) • unitBasisVec :=
  HasGradientAt.gradient
    (innerSL ℝ ((if i = 0 then (1 : ℝ) else -1) • unitBasisVec)).hasFDerivAt

/-- `L`-smoothness of `heteroLinearClient` for every nonnegative constant `0 ≤ L`. -/
theorem isSmoothClientFamily_heteroLinearClient {L : ℝ} (hL : 0 ≤ L) :
    IsSmoothClientFamily L heteroLinearClient := by
  rw [isSmoothClientFamily_iff]; refine ⟨hL, fun i ↦ ?_⟩
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  have hd : Differentiable ℝ (heteroLinearClient i) :=
    (innerSL ℝ ((if i = 0 then (1 : ℝ) else -1) • unitBasisVec)).differentiable
  refine ⟨hL, hd, fun x y ↦ ?_⟩
  simp only [gradient_heteroLinearClient, sub_self, norm_zero]
  exact mul_nonneg hL (norm_nonneg _)

/-- Global gradient `∇F(x) = 0` of `TauCeti.finiteSumObj heteroLinearClient`. -/
@[simp, grind =] theorem gradient_finiteSumObj_heteroLinearClient
    (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (TauCeti.finiteSumObj heteroLinearClient) x = 0 := by
  rw [(isSmoothClientFamily_heteroLinearClient zero_le_one).gradient_finiteSumObj, Fin.sum_univ_two]
  simp [gradient_heteroLinearClient, neg_smul]

/-- Bounded inter-client gradient heterogeneity `σ_g = 1` for `heteroLinearClient`. -/
theorem hasBoundedHeterogeneity_heteroLinearClient :
    HasBoundedHeterogeneity 1 heteroLinearClient := by
  refine hasBoundedHeterogeneity_of_pointwise zero_le_one fun i x ↦ ?_
  rw [gradient_heteroLinearClient, gradient_finiteSumObj_heteroLinearClient, sub_zero, norm_smul,
    norm_unitBasisVec, mul_one, Real.norm_eq_abs]
  fin_cases i <;> norm_num

/-- Closed-loop deterministic base gradient sequence on `heteroLinearClient`. -/
@[expose] noncomputable def heteroDetGrad1 (η_l : ℝ) (K : ℕ) :
    ℕ → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  oracleGrad1 η_l 1 0 0 K 0
    (fun _ i _ x ↦ gradient (heteroLinearClient i) x)
    (fun _ i _ x ↦ gradient (heteroLinearClient i) x)
theorem heteroDetGrad1_def (η_l : ℝ) (K : ℕ) : heteroDetGrad1 η_l K =
    oracleGrad1 η_l 1 0 0 K 0
      (fun _ i _ x ↦ gradient (heteroLinearClient i) x)
      (fun _ i _ x ↦ gradient (heteroLinearClient i) x) := rfl

/-- Closed-loop deterministic perturbation gradient sequence on `heteroLinearClient`. -/
@[expose] noncomputable def heteroDetGrad2 (η_l : ℝ) (K : ℕ) :
    ℕ → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  oracleGrad2 η_l 1 0 0 K 0
    (fun _ i _ x ↦ gradient (heteroLinearClient i) x)
    (fun _ i _ x ↦ gradient (heteroLinearClient i) x)
theorem heteroDetGrad2_def (η_l : ℝ) (K : ℕ) : heteroDetGrad2 η_l K =
    oracleGrad2 η_l 1 0 0 K 0
      (fun _ i _ x ↦ gradient (heteroLinearClient i) x)
      (fun _ i _ x ↦ gradient (heteroLinearClient i) x) := rfl

@[simp, grind =] theorem heteroDetGrad1_apply (η_l : ℝ) (K t : ℕ) (i : Fin 2) (k : ℕ) :
    heteroDetGrad1 η_l K t i k = (if i = 0 then (1 : ℝ) else -1) • unitBasisVec := by
  rw [heteroDetGrad1_def, oracleGrad1_def, gradient_heteroLinearClient]
@[simp, grind =] theorem heteroDetGrad2_apply (η_l : ℝ) (K t : ℕ) (i : Fin 2) (k : ℕ) :
    heteroDetGrad2 η_l K t i k = (if i = 0 then (1 : ℝ) else -1) • unitBasisVec := by
  rw [heteroDetGrad2_def, oracleGrad2_def, gradient_heteroLinearClient]

private lemma counterexample_local_drift_offset_bound_aux (K N : ℕ)
    (hK_def : K = 10000) (hN_def : N = 5000) :
    let L : ℝ := 1 / 10000
    let η_l : ℝ := 1 / 10000
    let lam : ℝ := 1
    let g1 := heteroDetGrad1 η_l K
    let g2 := heteroDetGrad2 η_l K
    let γ := proxWeightSum η_l lam K
    let c0 := (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ k ∈ Finset.range K, (proxWeight η_l lam K k / γ) *
      ‖fedSpeedLocal η_l lam 0 K 0 g1 g2 0 i k - fedSpeedGlobal η_l lam 0 K 0 g1 g2 0‖ ^ 2
    let z0 := zSeq η_l lam 0 K 0 g1 g2 0
    let rhsStated := 4 * (1 + 1 / (1 : ℝ)) * η_l ^ 2 * (K : ℝ) *
      (16 * (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 +
        48 * ‖gradient (TauCeti.finiteSumObj heteroLinearClient) z0‖ ^ 2 +
        (1 / ((2 : ℝ) * γ)) * ∑ i : Fin 2,
          (‖fedSpeedProxControl η_l lam 0 K 0 g1 g2 0 i‖ ^ 2 -
            ‖fedSpeedProxControl η_l lam 0 K 0 g1 g2 1 i‖ ^ 2))
    0 < L ∧ 0 < η_l ∧ η_l ≤ lam ∧ lam / η_l ≤ (K : ℝ) ∧
      η_l ≤ 1 / (Real.sqrt (320 * (1 + 1 / (1 : ℝ)) * (K : ℝ)) * L) ∧
      1 / 2 ≤ 1 - 24 * lam ^ 2 * L ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2 ∧
      IsSmoothClientFamily L heteroLinearClient ∧ HasBoundedHeterogeneity 1 heteroLinearClient ∧
      (1 / 18 : ℝ) ≤ c0 ∧ rhsStated ≤ 8 / 625 ∧ ¬ (c0 ≤ rhsStated) := by
  set η_l : ℝ := 1 / 10000
  set γ := proxWeightSum η_l 1 K
  have hη : 0 < η_l := by norm_num [η_l]
  have hle : η_l ≤ 1 := by norm_num [η_l]
  have hK_real : (K : ℝ) = 10000 := by subst hK_def; norm_num
  have hN_real : (N : ℝ) = 5000 := by subst hN_def; norm_num
  have hK_ge : (1 : ℝ) / η_l ≤ (K : ℝ) := by rw [hK_real]; norm_num [η_l]
  have hγ_pos : 0 < γ := proxWeightSum_pos hη zero_lt_one hle (by omega)
  have hstep_le : η_l ≤ 1 / (Real.sqrt (320 * (1 + 1 / (1 : ℝ)) * (K : ℝ)) * (1 / 10000)) := by
    have hsqrt_le : Real.sqrt (320 * (1 + 1 / (1 : ℝ)) * (K : ℝ)) ≤ 3200 := by
      rw [hK_real, Real.sqrt_le_left (by norm_num)]; norm_num
    have hden_pos : 0 < Real.sqrt (320 * (1 + 1 / (1 : ℝ)) * (K : ℝ)) * (1 / 10000) :=
      mul_pos (Real.sqrt_pos.2 (by rw [hK_real]; norm_num)) (by norm_num)
    rw [le_div_iff₀ hden_pos]
    change (1 / 10000 : ℝ) * (Real.sqrt (320 * (1 + 1 / (1 : ℝ)) * (K : ℝ)) * (1 / 10000)) ≤ 1
    linarith [hsqrt_le]
  have hP_cond : 1 / 2 ≤ 1 - 24 * (1 : ℝ) ^ 2 * (1 / 10000 : ℝ) ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2 := by
    have htr := one_sub_two_mul_proxWeightSum_div_sq_le_one hη zero_lt_one hle hK_ge
    rw [div_pow] at htr
    have hrew : 24 * (1 : ℝ) ^ 2 * (1 / 10000 : ℝ) ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2 =
        24 * (1 / 10000 : ℝ) ^ 2 * ((1 - 2 * γ) ^ 2 / γ ^ 2) := by ring
    rw [hrew]; nlinarith
  have hoff_norm : ∀ (i : Fin 2) (k : ℕ),
      ‖fedSpeedLocal η_l 1 0 K 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0 i k -
        fedSpeedGlobal η_l 1 0 K 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0‖ ^ 2 =
        (1 - (1 - η_l) ^ k) ^ 2 := fun i k ↦ by
    rw [fedSpeedLocal_def, localLoop_sub_init_eq]
    have hsub : ∑ j ∈ Finset.range k, (1 - η_l / 1) ^ (k - 1 - j) •
        (quasiGrad 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0 i j -
          fedSpeedProxControl η_l 1 0 K 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0 i) =
        (∑ j ∈ Finset.range k, (1 - η_l / 1) ^ (k - 1 - j)) •
          ((if i = 0 then (1 : ℝ) else -1) • unitBasisVec) := by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ ↦ by simp [quasiGrad_apply]
    rw [hsub, smul_smul, smul_smul]
    have hpw : -η_l * ∑ j ∈ Finset.range k, (1 - η_l / 1) ^ (k - 1 - j) =
        -(1 - (1 - η_l) ^ k) := by
      have hp := proxWeightSum_eq η_l 1 k
      rw [proxWeightSum_def] at hp; simp only [proxWeight_def, div_one] at hp ⊢
      rw [← Finset.mul_sum] at hp; linarith
    have hsq : (if i = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by fin_cases i <;> norm_num
    rw [hpw, norm_smul_unitBasisVec_sq, mul_pow, hsq, mul_one, neg_sq]
  have hqN : (1 - η_l) ^ N ≤ (2 / 3 : ℝ) := by
    set q : ℝ := 1 - η_l
    have hq_pos : 0 < q := by norm_num [q, η_l]
    have hinv_eq : q⁻¹ = 1 + 1 / 9999 := by norm_num [q, η_l]
    have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 9999) N
    rw [← hinv_eq, inv_pow, hN_real] at hbern
    have hgt : (3 / 2 : ℝ) ≤ (q ^ N)⁻¹ :=
      (by norm_num : (3 / 2 : ℝ) ≤ 1 + 5000 * (1 / 9999 : ℝ)).trans hbern
    have hanti := (inv_le_inv₀ (inv_pos.2 (pow_pos hq_pos N)) (by norm_num : (0 : ℝ) < 3 / 2)).2 hgt
    rw [inv_inv] at hanti; exact hanti.trans_eq (by norm_num)
  have hK_split : K = N + N := by omega
  have hhalf_wt : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.range N, proxWeight η_l 1 K (N + m) / γ := by
    have hsplit : γ = (∑ m ∈ Finset.range N, proxWeight η_l 1 K m) +
        ∑ m ∈ Finset.range N, proxWeight η_l 1 K (N + m) := by
      rw [show γ = ∑ k ∈ Finset.range K, proxWeight η_l 1 K k from proxWeightSum_def η_l 1 K,
        show Finset.range K = Finset.range (N + N) from congrArg Finset.range hK_split]
      exact Finset.sum_range_add (proxWeight η_l 1 K) N N
    have hcmp : ∑ m ∈ Finset.range N, proxWeight η_l 1 K m ≤
        ∑ m ∈ Finset.range N, proxWeight η_l 1 K (N + m) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_lt : m < N := Finset.mem_range.1 hm
      have hexp : K - 1 - m = (K - 1 - (N + m)) + N := by omega
      have hq1 : (1 - η_l / 1) ^ N ≤ 1 := by rw [div_one]; exact hqN.trans (by norm_num)
      rw [proxWeight_def, proxWeight_def, hexp, pow_add, ← mul_assoc]
      exact mul_le_of_le_one_right (proxWeight_nonneg hη.le zero_lt_one hle K (N + m)) hq1
    rw [← Finset.sum_div, le_div_iff₀ hγ_pos]; linarith
  have hc0 : (1 / 18 : ℝ) ≤ (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ k ∈ Finset.range K,
      (proxWeight η_l 1 K k / γ) *
        ‖fedSpeedLocal η_l 1 0 K 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0 i k -
          fedSpeedGlobal η_l 1 0 K 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0‖ ^ 2 := by
    simp_rw [hoff_norm, Fin.sum_univ_two]
    have havg : (2 : ℝ)⁻¹ * ((∑ k ∈ Finset.range K, (proxWeight η_l 1 K k / γ) *
          (1 - (1 - η_l) ^ k) ^ 2) +
        ∑ k ∈ Finset.range K, (proxWeight η_l 1 K k / γ) * (1 - (1 - η_l) ^ k) ^ 2) =
        ∑ k ∈ Finset.range K, (proxWeight η_l 1 K k / γ) * (1 - (1 - η_l) ^ k) ^ 2 := by ring
    rw [havg, show Finset.range K = Finset.range (N + N) from congrArg Finset.range hK_split,
      Finset.sum_range_add (fun k ↦ (proxWeight η_l 1 K k / γ) * (1 - (1 - η_l) ^ k) ^ 2) N N]
    have hfirst_nn : 0 ≤ ∑ k ∈ Finset.range N,
        (proxWeight η_l 1 K k / γ) * (1 - (1 - η_l) ^ k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (div_nonneg (proxWeight_nonneg hη.le zero_lt_one hle K k) hγ_pos.le) (sq_nonneg _)
    have hsecond_ge : (1 / 9 : ℝ) * (∑ m ∈ Finset.range N, proxWeight η_l 1 K (N + m) / γ) ≤
        ∑ m ∈ Finset.range N,
          (proxWeight η_l 1 K (N + m) / γ) * (1 - (1 - η_l) ^ (N + m)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
      have hq_le : (1 - η_l) ^ (N + m) ≤ (2 / 3 : ℝ) :=
        (pow_le_pow_of_le_one (by norm_num [η_l]) (by norm_num [η_l])
          (Nat.le_add_right N m)).trans hqN
      have hsq_ge : (1 / 9 : ℝ) ≤ (1 - (1 - η_l) ^ (N + m)) ^ 2 := by nlinarith
      have hwt_nn : 0 ≤ proxWeight η_l 1 K (N + m) / γ :=
        div_nonneg (proxWeight_nonneg hη.le zero_lt_one hle K (N + m)) hγ_pos.le
      nlinarith
    linarith
  have hrhs_le : 4 * (1 + 1 / (1 : ℝ)) * η_l ^ 2 * (K : ℝ) *
      (16 * (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 +
        48 * ‖gradient (TauCeti.finiteSumObj heteroLinearClient)
          (zSeq η_l 1 0 K 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0)‖ ^ 2 +
        (1 / ((2 : ℝ) * γ)) * ∑ i : Fin 2,
          (‖fedSpeedProxControl η_l 1 0 K 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0 i‖ ^ 2 -
            ‖fedSpeedProxControl η_l 1 0 K 0
              (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 1 i‖ ^ 2)) ≤ 8 / 625 := by
    have hdiff_np : (1 / ((2 : ℝ) * γ)) * ∑ i : Fin 2,
        (‖fedSpeedProxControl η_l 1 0 K 0 (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 0 i‖ ^ 2 -
          ‖fedSpeedProxControl η_l 1 0 K 0
            (heteroDetGrad1 η_l K) (heteroDetGrad2 η_l K) 1 i‖ ^ 2) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ ↦ ?_)
      rw [fedSpeedProxControl_zero, norm_zero, zero_pow two_ne_zero, zero_sub, neg_nonpos]
      exact sq_nonneg _
    rw [gradient_finiteSumObj_heteroLinearClient, norm_zero, hK_real]
    have hfac : 0 ≤ 4 * (1 + 1 / (1 : ℝ)) * η_l ^ 2 * 10000 := by norm_num [η_l]
    have hub : 4 * (1 + 1 / (1 : ℝ)) * η_l ^ 2 * 10000 *
        (16 * (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + 48 * (0 : ℝ) ^ 2 + 0) = 8 / 625 := by norm_num [η_l]
    nlinarith
  refine ⟨by norm_num, hη, hle, hK_ge, hstep_le, hP_cond,
    isSmoothClientFamily_heteroLinearClient (by norm_num),
    hasBoundedHeterogeneity_heteroLinearClient, hc0, hrhs_le, ?_⟩; linarith

/-- Trajectory counterexample for the `a = 1` local-offset bound: on `heteroLinearClient` with
`L = 1 / 10000 > 0`, `σ_g = 1`, `σ_l = 0`, `lam = 1`, `K = 10000`, `η_l = 1 / 10000`, all step-size
and `P ≤ 2` constraints hold, yet the round-`0` weighted local offset `c^0` satisfies
`c^0 ≥ 1 / 18 > 8 / 625`, strictly exceeding the stated `a = 1` bound. -/
theorem counterexample_local_drift_offset_bound :
    let L : ℝ := 1 / 10000
    let η_l : ℝ := 1 / 10000
    let lam : ℝ := 1
    let K : ℕ := 10000
    let g1 := heteroDetGrad1 η_l K
    let g2 := heteroDetGrad2 η_l K
    let γ := proxWeightSum η_l lam K
    let c0 := (2 : ℝ)⁻¹ * ∑ i : Fin 2, ∑ k ∈ Finset.range K, (proxWeight η_l lam K k / γ) *
      ‖fedSpeedLocal η_l lam 0 K 0 g1 g2 0 i k - fedSpeedGlobal η_l lam 0 K 0 g1 g2 0‖ ^ 2
    let z0 := zSeq η_l lam 0 K 0 g1 g2 0
    let rhsStated := 4 * (1 + 1 / (1 : ℝ)) * η_l ^ 2 * (K : ℝ) *
      (16 * (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 +
        48 * ‖gradient (TauCeti.finiteSumObj heteroLinearClient) z0‖ ^ 2 +
        (1 / ((2 : ℝ) * γ)) * ∑ i : Fin 2,
          (‖fedSpeedProxControl η_l lam 0 K 0 g1 g2 0 i‖ ^ 2 -
            ‖fedSpeedProxControl η_l lam 0 K 0 g1 g2 1 i‖ ^ 2))
    0 < L ∧ 0 < η_l ∧ η_l ≤ lam ∧ lam / η_l ≤ (K : ℝ) ∧
      η_l ≤ 1 / (Real.sqrt (320 * (1 + 1 / (1 : ℝ)) * (K : ℝ)) * L) ∧
      1 / 2 ≤ 1 - 24 * lam ^ 2 * L ^ 2 * (1 - 2 * γ) ^ 2 / γ ^ 2 ∧
      IsSmoothClientFamily L heteroLinearClient ∧ HasBoundedHeterogeneity 1 heteroLinearClient ∧
      (1 / 18 : ℝ) ≤ c0 ∧ rhsStated ≤ 8 / 625 ∧ ¬ (c0 ≤ rhsStated) :=
  counterexample_local_drift_offset_bound_aux 10000 5000 rfl rfl

/-! ### Discrepancy 4: Unrepaired main convergence inequality -/

/-- Round-`r` Rademacher noise vector on tape `ω : Fin T → Bool` (`0` for `r ≥ T`). -/
@[expose] noncomputable def tapeNoiseVec {T : ℕ} (ω : Fin T → Bool) (r : ℕ) :
    EuclideanSpace ℝ (Fin 1) :=
  if hr : r < T then rademacherSign (ω ⟨r, hr⟩) • unitBasisVec else 0
theorem tapeNoiseVec_def {T : ℕ} (ω : Fin T → Bool) (r : ℕ) :
    tapeNoiseVec ω r = if hr : r < T then rademacherSign (ω ⟨r, hr⟩) • unitBasisVec else 0 := rfl
@[simp, grind =] theorem tapeNoiseVec_of_lt {T : ℕ} (ω : Fin T → Bool) {r : ℕ} (hr : r < T) :
    tapeNoiseVec ω r = rademacherSign (ω ⟨r, hr⟩) • unitBasisVec := by
  simp [tapeNoiseVec_def, hr]
@[simp, grind =] theorem tapeNoiseVec_of_ge {T : ℕ} (ω : Fin T → Bool) {r : ℕ} (hr : T ≤ r) :
    tapeNoiseVec ω r = 0 := by simp [tapeNoiseVec_def, hr]

/-- Closed-loop base stochastic gradient sequence on `quadClient` driven by `tapeNoiseVec ω` at
`η_l = lam, α = 1, ρ = 0, K = 1, x0 = 0`. -/
@[expose] noncomputable def tapeGrad1 (lam : ℝ) (T : ℕ) (ω : Fin T → Bool) :
    ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  oracleGrad1 lam lam 1 0 1 0
    (fun r i _ x ↦ gradient (quadClient i) x + tapeNoiseVec ω r)
    (fun r i _ x ↦ gradient (quadClient i) x + tapeNoiseVec ω r)
theorem tapeGrad1_def (lam : ℝ) (T : ℕ) (ω : Fin T → Bool) : tapeGrad1 lam T ω =
    oracleGrad1 lam lam 1 0 1 0
      (fun r i _ x ↦ gradient (quadClient i) x + tapeNoiseVec ω r)
      (fun r i _ x ↦ gradient (quadClient i) x + tapeNoiseVec ω r) := rfl

/-- Closed-loop perturbation stochastic gradient sequence driven by `tapeNoiseVec ω`. -/
@[expose] noncomputable def tapeGrad2 (lam : ℝ) (T : ℕ) (ω : Fin T → Bool) :
    ℕ → Fin 1 → ℕ → EuclideanSpace ℝ (Fin 1) :=
  oracleGrad2 lam lam 1 0 1 0
    (fun r i _ x ↦ gradient (quadClient i) x + tapeNoiseVec ω r)
    (fun r i _ x ↦ gradient (quadClient i) x + tapeNoiseVec ω r)
theorem tapeGrad2_def (lam : ℝ) (T : ℕ) (ω : Fin T → Bool) : tapeGrad2 lam T ω =
    oracleGrad2 lam lam 1 0 1 0
      (fun r i _ x ↦ gradient (quadClient i) x + tapeNoiseVec ω r)
      (fun r i _ x ↦ gradient (quadClient i) x + tapeNoiseVec ω r) := rfl

@[simp, grind =] theorem tapeGrad1_apply (lam : ℝ) (T : ℕ) (ω : Fin T → Bool)
    (r : ℕ) (i : Fin 1) (k : ℕ) : tapeGrad1 lam T ω r i k = gradient (quadClient i)
      (fedSpeedLocal lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k) +
      tapeNoiseVec ω r := oracleGrad1_def lam lam 1 0 1 0 _ _ r i k
@[simp, grind =] theorem tapeGrad2_apply (lam : ℝ) (T : ℕ) (ω : Fin T → Bool)
    (r : ℕ) (i : Fin 1) (k : ℕ) : tapeGrad2 lam T ω r i k = gradient (quadClient i)
      (fedSpeedExtraPoint lam lam 1 0 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k) +
      tapeNoiseVec ω r := oracleGrad2_def lam lam 1 0 1 0 _ _ r i k

private def swapTapeBit {T : ℕ} (s : Fin T) : (Fin T → Bool) ≃ (Fin T → Bool) where
  toFun ω j := if j = s then !ω j else ω j
  invFun ω j := if j = s then !ω j else ω j
  left_inv ω := by ext j; by_cases h : j = s <;> simp [h]
  right_inv ω := by ext j; by_cases h : j = s <;> simp [h]

private lemma tapeNoiseVec_swapTapeBit_self {T : ℕ} (ω : Fin T → Bool) {r : ℕ} (hr : r < T) :
    tapeNoiseVec (swapTapeBit ⟨r, hr⟩ ω) r = -tapeNoiseVec ω r := by
  rw [tapeNoiseVec_of_lt _ hr, tapeNoiseVec_of_lt _ hr]
  simp [swapTapeBit, neg_smul]

private lemma tapeNoiseVec_eq_of_lt {T : ℕ} {ω₁ ω₂ : Fin T → Bool} {t : ℕ}
    (hag : ∀ j : Fin T, (j : ℕ) < t → ω₁ j = ω₂ j) {r : ℕ} (hr : r < t) :
    tapeNoiseVec ω₁ r = tapeNoiseVec ω₂ r := by
  by_cases hrT : r < T
  · simp [tapeNoiseVec_of_lt _ hrT, hag ⟨r, hrT⟩ hr]
  · simp [tapeNoiseVec_of_ge _ (not_lt.1 hrT)]

private lemma partialRun_tape_congr (lam : ℝ) {T : ℕ} (t : ℕ) {ω₁ ω₂ : Fin T → Bool}
    (hag : ∀ j : Fin T, (j : ℕ) < t → ω₁ j = ω₂ j) :
    fedSpeedPartialRun lam lam 1 1 (fun _ ↦ Finset.univ) 0
      (tapeGrad1 lam T ω₁) (tapeGrad2 lam T ω₁) t =
    fedSpeedPartialRun lam lam 1 1 (fun _ ↦ Finset.univ) 0
      (tapeGrad1 lam T ω₂) (tapeGrad2 lam T ω₂) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hrun := ih fun j hj ↦ hag j (Nat.lt_succ_of_lt hj)
    have hglob : fedSpeedGlobal lam lam 1 1 0 (tapeGrad1 lam T ω₁) (tapeGrad2 lam T ω₁) t =
        fedSpeedGlobal lam lam 1 1 0 (tapeGrad1 lam T ω₂) (tapeGrad2 lam T ω₂) t :=
      congrArg Prod.fst hrun
    have hq0 : ∀ i : Fin 1, quasiGrad 1 (tapeGrad1 lam T ω₁) (tapeGrad2 lam T ω₁) t i 0 =
        quasiGrad 1 (tapeGrad1 lam T ω₂) (tapeGrad2 lam T ω₂) t i 0 := fun i ↦ by
      simp [quasiGrad_apply, tapeGrad2_apply, fedSpeedExtraPoint_apply, hglob,
        tapeNoiseVec_eq_of_lt hag (Nat.lt_succ_self t)]
    rw [fedSpeedPartialRun_succ, fedSpeedPartialRun_succ, hrun,
      fedSpeedPartialRound_def, fedSpeedPartialRound_def]
    simp only [localLoop_succ, localLoop_zero, hq0]

private lemma zSeq_tape_congr (lam : ℝ) {T : ℕ} (t : ℕ) {ω₁ ω₂ : Fin T → Bool}
    (hag : ∀ j : Fin T, (j : ℕ) < t → ω₁ j = ω₂ j) :
    zSeq lam lam 1 1 0 (tapeGrad1 lam T ω₁) (tapeGrad2 lam T ω₁) t =
      zSeq lam lam 1 1 0 (tapeGrad1 lam T ω₂) (tapeGrad2 lam T ω₂) t := by
  have hu : ∀ s ≤ t, uSeq lam lam 1 1 0 (tapeGrad1 lam T ω₁) (tapeGrad2 lam T ω₁) s =
      uSeq lam lam 1 1 0 (tapeGrad1 lam T ω₂) (tapeGrad2 lam T ω₂) s := by
    intro s hs; cases s with
    | zero => rfl
    | succ s =>
      have hrun := partialRun_tape_congr lam s fun j hj ↦
        hag j (lt_of_lt_of_le (Nat.lt_succ_of_lt hj) hs)
      have hglob : fedSpeedGlobal lam lam 1 1 0 (tapeGrad1 lam T ω₁) (tapeGrad2 lam T ω₁) s =
          fedSpeedGlobal lam lam 1 1 0 (tapeGrad1 lam T ω₂) (tapeGrad2 lam T ω₂) s :=
        congrArg Prod.fst hrun
      have hprox : fedSpeedProxControl lam lam 1 1 0 (tapeGrad1 lam T ω₁) (tapeGrad2 lam T ω₁) s =
          fedSpeedProxControl lam lam 1 1 0 (tapeGrad1 lam T ω₂) (tapeGrad2 lam T ω₂) s :=
        congrArg Prod.snd hrun
      simp only [uSeq_succ, fedSpeedLocal_succ, fedSpeedLocal_zero, hglob, hprox, quasiGrad_apply,
        sub_self, zero_smul, tapeGrad2_apply, fedSpeedExtraPoint_apply,
        tapeNoiseVec_eq_of_lt hag (lt_of_lt_of_le (Nat.lt_succ_self s) hs)]
  cases t with
  | zero => rfl
  | succ t => rw [zSeq_succ, zSeq_succ, hu (t + 1) le_rfl, hu t (Nat.le_succ t)]

private lemma tapeNoiseVec_integral_eq_zero {T : ℕ} (r : ℕ) :
    ∫ ω, tapeNoiseVec ω r ∂coinTapeMeasure T = 0 := by
  by_cases hr : r < T
  · rw [integral_coinTapeMeasure_eq_avg]
    set s := ∑ ω : Fin T → Bool, tapeNoiseVec ω r
    have hflip : s = -s := by
      dsimp only [s]; conv_lhs => rw [← Equiv.sum_comp (swapTapeBit ⟨r, hr⟩)]
      simp_rw [tapeNoiseVec_swapTapeBit_self _ hr, Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • s = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 hflip
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, smul_zero]
  · simp [tapeNoiseVec_of_ge _ (not_lt.1 hr)]

private lemma tapeNoiseVec_integral_norm_sq_le {T : ℕ} (r : ℕ) :
    ∫ ω, ‖tapeNoiseVec ω r‖ ^ 2 ∂coinTapeMeasure T ≤ 1 := by
  rw [integral_coinTapeMeasure_eq_avg]; simp only [smul_eq_mul]
  rw [inv_mul_le_iff₀ (pow_pos zero_lt_two T), mul_one]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun ω _ ↦ ?_).trans_eq ?_
  · by_cases hr : r < T
    · rw [tapeNoiseVec_of_lt ω hr, norm_smul_unitBasisVec_sq, sq_rademacherSign]
    · rw [tapeNoiseVec_of_ge ω (not_lt.1 hr), norm_zero]; norm_num
  · simp [Finset.sum_const, Fintype.card_fin, Fintype.card_bool]

/-- For every nonzero `lam` and every round `r < T`, the expected squared global gradient norm at
`z^{r+1}` on `coinTapeMeasure T` is at least `lam ^ 2`. -/
theorem norm_gradient_zSeq_tape_sq_ge {lam : ℝ} (hlam : lam ≠ 0) {T r : ℕ} (hr : r < T) :
    lam ^ 2 ≤ ∫ ω, ‖gradient (TauCeti.finiteSumObj quadClient)
      (zSeq lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) (r + 1))‖ ^ 2
      ∂coinTapeMeasure T := by
  have hγ : proxWeightSum lam lam 1 = 1 := by rw [proxWeightSum_eq, div_self hlam]; norm_num
  let A : (Fin T → Bool) → EuclideanSpace ℝ (Fin 1) := fun ω ↦
    zSeq lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r -
      lam • fedSpeedGlobal lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r
  have hstep : ∀ ω : Fin T → Bool,
      zSeq lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) (r + 1) =
        A ω - lam • tapeNoiseVec ω r := fun ω ↦ by
    rw [zSeq_succ_eq Nat.one_pos hlam (by linarith), Fin.sum_univ_one, Finset.sum_range_one,
      Nat.cast_one, inv_one, one_smul, proxWeight_succ_self, div_self hlam, hγ, div_one, one_smul]
    simp only [A, quasiGrad_apply, sub_self, zero_smul, zero_add, one_smul, tapeGrad2_apply,
      fedSpeedExtraPoint_apply, add_zero, gradient_quadClient, fedSpeedLocal_zero, smul_add]; abel
  have hA_swap : ∀ ω : Fin T → Bool, A (swapTapeBit ⟨r, hr⟩ ω) = A ω := fun ω ↦ by
    have hag : ∀ j : Fin T, (j : ℕ) < r → swapTapeBit ⟨r, hr⟩ ω j = ω j := fun j hj ↦ by
      have hne : j ≠ ⟨r, hr⟩ := fun heq ↦ by subst heq; exact Nat.lt_irrefl _ hj
      simp [swapTapeBit, hne]
    have hglob : fedSpeedGlobal lam lam 1 1 0
        (tapeGrad1 lam T (swapTapeBit ⟨r, hr⟩ ω)) (tapeGrad2 lam T (swapTapeBit ⟨r, hr⟩ ω)) r =
        fedSpeedGlobal lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r :=
      congrArg Prod.fst (partialRun_tape_congr lam r hag)
    simp only [A, zSeq_tape_congr lam r hag, hglob]
  rw [integral_coinTapeMeasure_eq_avg]; simp only [gradient_finiteSumObj_quadClient, smul_eq_mul]
  set S := ∑ ω : Fin T → Bool,
    ‖zSeq lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) (r + 1)‖ ^ 2
  have h2S : 2 * ((2 ^ T : ℝ) * lam ^ 2) ≤ 2 * S := by
    have hswap : S = ∑ ω : Fin T → Bool, ‖A ω + lam • tapeNoiseVec ω r‖ ^ 2 := by
      dsimp only [S]; conv_lhs => rw [← Equiv.sum_comp (swapTapeBit ⟨r, hr⟩)]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [hstep, hA_swap, tapeNoiseVec_swapTapeBit_self ω hr, smul_neg, sub_neg_eq_add]
    have hid : S = ∑ ω : Fin T → Bool, ‖A ω - lam • tapeNoiseVec ω r‖ ^ 2 :=
      Finset.sum_congr rfl fun ω _ ↦ by rw [hstep]
    have h2S_eq : 2 * S = ∑ ω : Fin T → Bool,
        (‖A ω + lam • tapeNoiseVec ω r‖ ^ 2 + ‖A ω - lam • tapeNoiseVec ω r‖ ^ 2) := by
      rw [Finset.sum_add_distrib]; linarith [hswap, hid]
    rw [h2S_eq]
    refine le_trans ?_ (Finset.sum_le_sum (f := fun _ ↦ 2 * lam ^ 2) fun ω _ ↦ ?_)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    · rw [parallelogram_law_with_norm (𝕜 := ℝ), tapeNoiseVec_of_lt ω hr, smul_smul,
        norm_smul_unitBasisVec_sq, mul_pow, sq_rademacherSign, mul_one]
      linarith [sq_nonneg ‖A ω‖]
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos zero_lt_two T)]; linarith

private lemma counterexample_unrepaired_main_convergence_aux (T : ℕ) (hT_def : T = 10 ^ 8) :
    let L : ℝ := 1
    let σ_g : ℝ := 0
    let σ_l : ℝ := 1
    let α : ℝ := 1
    let ρ : ℝ := 0
    let K : ℕ := 1
    let lam : ℝ := 1 / 1000
    let η_l : ℝ := 1 / 1000
    let μ := coinTapeMeasure T
    let κ : ℝ := 1 / 2 - 3 * α ^ 2 * L ^ 2 * ρ ^ 2 - 1536 * η_l ^ 2 * L ^ 2 * (K : ℝ)
    let Φ : ℝ := (1 / κ) * (32 * lam * η_l ^ 2 * L ^ 2 * (K : ℝ) * (16 * σ_g ^ 2 + σ_l ^ 2) +
      lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (3 * σ_g ^ 2 + σ_l ^ 2))
    let z := fun ω t ↦ zSeq η_l lam α K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) t
    let gHat0 := fun ω i ↦
      fedSpeedProxControl η_l lam α K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) 1 i
    let lhs : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 1 T,
      ∫ ω, ‖gradient (TauCeti.finiteSumObj quadClient) (z ω t)‖ ^ 2 ∂μ
    let rhs : ℝ := 2 * ((∫ ω, TauCeti.finiteSumObj quadClient (z ω 1) ∂μ) - 0) / (lam * κ * T) +
      (64 * η_l * L ^ 2 * (K : ℝ)) / (κ * 1 * T) * (∑ i : Fin 1, ∫ ω, ‖gHat0 ω i‖ ^ 2 ∂μ) +
      (32 * lam ^ 2 * L ^ 2) / (κ * T) * (∫ ω, ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, gHat0 ω i‖ ^ 2 ∂μ) + Φ
    IsSmoothClientFamily L quadClient ∧ HasBoundedHeterogeneity σ_g quadClient ∧
      (∀ x, 0 ≤ TauCeti.finiteSumObj quadClient x) ∧ IsProbabilityMeasure μ ∧
      (∀ r i k, ∫ ω, (tapeGrad1 lam T ω r i k - gradient (quadClient i)
        (fedSpeedLocal η_l lam α K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k)) ∂μ = 0) ∧
      (∀ r i k, ∫ ω, (tapeGrad2 lam T ω r i k - gradient (quadClient i)
        (fedSpeedExtraPoint η_l lam α ρ K 0
          (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k)) ∂μ = 0) ∧
      (∀ r i k, ∫ ω, ‖tapeGrad1 lam T ω r i k - gradient (quadClient i)
        (fedSpeedLocal η_l lam α K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k)‖ ^ 2 ∂μ ≤
          σ_l ^ 2) ∧
      (∀ r i k, ∫ ω, ‖tapeGrad2 lam T ω r i k - gradient (quadClient i)
        (fedSpeedExtraPoint η_l lam α ρ K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k)‖ ^ 2 ∂μ ≤
          σ_l ^ 2) ∧
      ρ ≤ 1 / (Real.sqrt 6 * α * L) ∧
      η_l ≤ min (1 / (32 * Real.sqrt (3 * (K : ℝ)) * L)) (2 * lam) ∧
      (K : ℝ) ≥ lam / η_l ∧ 0 < κ ∧
      (∀ ω, TauCeti.finiteSumObj quadClient (z ω 1) = (1 / 2) * lam ^ 2) ∧
      ¬ (lhs ≤ rhs) := by
  set lam : ℝ := 1 / 1000
  have hlam_ne : lam ≠ 0 := by norm_num [lam]
  have hT_pos : 0 < T := by omega
  have hT_real : (T : ℝ) = 10 ^ 8 := by subst hT_def; norm_num
  have hprob : IsProbabilityMeasure (coinTapeMeasure T) := isProbabilityMeasure_coinTapeMeasure T
  have hγ : proxWeightSum lam lam 1 = 1 := by rw [proxWeightSum_eq, div_self hlam_ne]; norm_num
  have hη_min : lam ≤ min (1 / (32 * Real.sqrt (3 * (1 : ℕ)) * 1)) (2 * lam) := by
    refine le_min ?_ (by norm_num [lam])
    have hs : Real.sqrt (3 * (1 : ℕ)) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpos : 0 < 32 * Real.sqrt (3 * (1 : ℕ)) * 1 :=
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))) zero_lt_one
    rw [le_div_iff₀ hpos]
    calc lam * (32 * Real.sqrt (3 * (1 : ℕ)) * 1)
        ≤ (1 / 1000 : ℝ) * (32 * 2 * 1) := by rw [show lam = 1 / 1000 from rfl]; gcongr
      _ ≤ 1 := by norm_num
  have hz1_pt : ∀ ω : Fin T → Bool,
      TauCeti.finiteSumObj quadClient
        (zSeq lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) 1) = (1 / 2) * lam ^ 2 := by
    intro ω
    rw [zSeq_succ_eq Nat.one_pos hlam_ne (by linarith), zSeq_zero, Fin.sum_univ_one,
      Finset.sum_range_one, Nat.cast_one, inv_one, one_smul, proxWeight_succ_self, div_self hlam_ne,
      hγ, div_one, one_smul, zero_sub]
    simp [quasiGrad_apply, tapeGrad2_apply, fedSpeedExtraPoint_apply, tapeNoiseVec_of_lt ω hT_pos,
      smul_smul, norm_smul_unitBasisVec_sq, mul_pow, div_eq_inv_mul]
  have hg0_pt : ∀ ω : Fin T → Bool,
      ‖fedSpeedProxControl lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) 1 0‖ ^ 2 = 1 := by
    intro ω
    rw [fedSpeedProxControl_succ_eq, Finset.sum_range_one, hγ, fedSpeedProxControl_zero, smul_zero,
      zero_add, proxWeight_succ_self, div_self hlam_ne, one_smul]
    simp [quasiGrad_apply, tapeGrad2_apply, fedSpeedExtraPoint_apply, tapeNoiseVec_of_lt ω hT_pos,
      norm_smul_unitBasisVec_sq]
  have hlhs_ge : ((T - 1 : ℝ) / T) * lam ^ 2 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 1 T,
      ∫ ω, ‖gradient (TauCeti.finiteSumObj quadClient)
        (zSeq lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) t)‖ ^ 2
        ∂coinTapeMeasure T := by
    have hsum_ge : ((T - 1 : ℕ) : ℝ) * lam ^ 2 ≤ ∑ t ∈ Finset.Ico 1 T,
        ∫ ω, ‖gradient (TauCeti.finiteSumObj quadClient)
          (zSeq lam lam 1 1 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) t)‖ ^ 2
          ∂coinTapeMeasure T := by
      refine le_trans (by simp [Finset.sum_const, nsmul_eq_mul])
        (Finset.sum_le_sum (f := fun _ ↦ lam ^ 2) fun t ht ↦ ?_)
      obtain ⟨ht1, htT⟩ := Finset.mem_Ico.1 ht
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht1
      exact norm_gradient_zSeq_tape_sq_ge hlam_ne (by omega)
    rw [Nat.cast_sub hT_pos, Nat.cast_one] at hsum_ge
    have hT_rpos : (0 : ℝ) < T := Nat.cast_pos.2 hT_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hT_rpos]
    exact hsum_ge.trans_eq (by rw [inv_mul_eq_div, div_mul_cancel₀ _ hT_rpos.ne'])
  refine ⟨isSmoothClientFamily_quadClient, hasBoundedHeterogeneity_quadClient,
    finiteSumObj_quadClient_nonneg, hprob,
    fun r i k ↦ by simp [tapeGrad1_apply, tapeNoiseVec_integral_eq_zero],
    fun r i k ↦ by simp [tapeGrad2_apply, tapeNoiseVec_integral_eq_zero],
    fun r i k ↦ by simp [tapeGrad1_apply, tapeNoiseVec_integral_norm_sq_le],
    fun r i k ↦ by simp [tapeGrad2_apply, tapeNoiseVec_integral_norm_sq_le],
    by positivity, hη_min, by norm_num [lam], by norm_num [lam], hz1_pt, ?_⟩
  have hint_const : ∀ c : ℝ, (∫ _ : Fin T → Bool, c ∂coinTapeMeasure T) = c := fun c ↦ by
    rw [integral_coinTapeMeasure_eq_avg, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, smul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, inv_mul_cancel_left₀ (pow_ne_zero T two_ne_zero)]
  simp_rw [Fin.sum_univ_one, inv_one, one_smul, hz1_pt, hg0_pt, hint_const]
  intro hle_bad
  have hcomb := hlhs_ge.trans hle_bad
  rw [hT_real] at hcomb
  norm_num [lam] at hcomb

/-- Counterexample witness to the unrepaired main convergence inequality on `quadClient`
(`L = 1, F^* = 0, σ_g = 0, σ_l = 1`) at `K = 1, α = 1, ρ = 0, lam = η_l = 1 / 1000, T = 10 ^ 8`:
all smoothness, heterogeneity, unbiasedness, unit-variance, and step-size hypotheses hold, yet the
time-averaged expected squared gradient norm strictly exceeds the displayed right-hand side. -/
theorem counterexample_unrepaired_main_convergence :
    let L : ℝ := 1
    let σ_g : ℝ := 0
    let σ_l : ℝ := 1
    let α : ℝ := 1
    let ρ : ℝ := 0
    let K : ℕ := 1
    let lam : ℝ := 1 / 1000
    let η_l : ℝ := 1 / 1000
    let T : ℕ := 10 ^ 8
    let μ := coinTapeMeasure T
    let κ : ℝ := 1 / 2 - 3 * α ^ 2 * L ^ 2 * ρ ^ 2 - 1536 * η_l ^ 2 * L ^ 2 * (K : ℝ)
    let Φ : ℝ := (1 / κ) * (32 * lam * η_l ^ 2 * L ^ 2 * (K : ℝ) * (16 * σ_g ^ 2 + σ_l ^ 2) +
      lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (3 * σ_g ^ 2 + σ_l ^ 2))
    let z := fun ω t ↦ zSeq η_l lam α K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) t
    let gHat0 := fun ω i ↦
      fedSpeedProxControl η_l lam α K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) 1 i
    let lhs : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 1 T,
      ∫ ω, ‖gradient (TauCeti.finiteSumObj quadClient) (z ω t)‖ ^ 2 ∂μ
    let rhs : ℝ := 2 * ((∫ ω, TauCeti.finiteSumObj quadClient (z ω 1) ∂μ) - 0) / (lam * κ * T) +
      (64 * η_l * L ^ 2 * (K : ℝ)) / (κ * 1 * T) * (∑ i : Fin 1, ∫ ω, ‖gHat0 ω i‖ ^ 2 ∂μ) +
      (32 * lam ^ 2 * L ^ 2) / (κ * T) * (∫ ω, ‖(1 : ℝ)⁻¹ • ∑ i : Fin 1, gHat0 ω i‖ ^ 2 ∂μ) + Φ
    IsSmoothClientFamily L quadClient ∧ HasBoundedHeterogeneity σ_g quadClient ∧
      (∀ x, 0 ≤ TauCeti.finiteSumObj quadClient x) ∧ IsProbabilityMeasure μ ∧
      (∀ r i k, ∫ ω, (tapeGrad1 lam T ω r i k - gradient (quadClient i)
        (fedSpeedLocal η_l lam α K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k)) ∂μ = 0) ∧
      (∀ r i k, ∫ ω, (tapeGrad2 lam T ω r i k - gradient (quadClient i)
        (fedSpeedExtraPoint η_l lam α ρ K 0
          (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k)) ∂μ = 0) ∧
      (∀ r i k, ∫ ω, ‖tapeGrad1 lam T ω r i k - gradient (quadClient i)
        (fedSpeedLocal η_l lam α K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k)‖ ^ 2 ∂μ ≤
          σ_l ^ 2) ∧
      (∀ r i k, ∫ ω, ‖tapeGrad2 lam T ω r i k - gradient (quadClient i)
        (fedSpeedExtraPoint η_l lam α ρ K 0 (tapeGrad1 lam T ω) (tapeGrad2 lam T ω) r i k)‖ ^ 2 ∂μ ≤
          σ_l ^ 2) ∧
      ρ ≤ 1 / (Real.sqrt 6 * α * L) ∧
      η_l ≤ min (1 / (32 * Real.sqrt (3 * (K : ℝ)) * L)) (2 * lam) ∧
      (K : ℝ) ≥ lam / η_l ∧ 0 < κ ∧
      (∀ ω, TauCeti.finiteSumObj quadClient (z ω 1) = (1 / 2) * lam ^ 2) ∧
      ¬ (lhs ≤ rhs) :=
  counterexample_unrepaired_main_convergence_aux (10 ^ 8) rfl

end Papers.arxiv_2302_10429
