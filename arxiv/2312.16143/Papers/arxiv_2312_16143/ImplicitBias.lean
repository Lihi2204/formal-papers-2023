module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.Discretization
public import Papers.arxiv_2312_16143.OrderPotential
public import Papers.arxiv_2312_16143.WithoutReplacement
public import Papers.arxiv_2312_16143.UniversalMobius
public import Papers.arxiv_2312_16143.OperatorCovariance
public import Papers.arxiv_2312_16143.WithReplacement
public import Papers.arxiv_2312_16143.ImplicitBiasOps

/-!
# Hilbert-Space Implicit Bias of SGD Without Replacement (`theo:SGD_bias_eta` & `theo:intro`)

This module proves the Hilbert-space trajectory bias theorems from Pierfrancesco Beneventano,
*"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`), without
`[FiniteDimensional]`:

- `wrExpectation_sgdSubGdLinApprox_approx`: quantitative covariance expansion for
  `sgdSubGdLinApprox` separating `biasMainSum` and `hessPairBiasTerm`,
- `theo_SGD_bias_eta_quadratic`: exact quadratic-loss trajectory comparison against both
  `gdEpoch` and `withRepExpectation (sgdEpoch)`,
- `theo_SGD_bias_eta`, `theo_SGD_bias_eta_vs_withRep`: general `C^3` trajectory comparison
  theorems with `O(η³ k³ M₃ G² max(ρ,1)^{3k} + (n/(n-k))^k k! k |η| G ((1+3|η|M₂)^{k-1}-1)/(n-k)²)`
  error bounds,
- `theo_intro`: stationary-point specialization (`∇L(D, θ) = 0`) where `hessPairBiasTerm = 0`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator)

/-! ### Main theorems (`theo:SGD_bias_eta` and `theo:intro`) -/

section MainTheorems

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Core covariance approximation of `wrExpectation` for `sgdSubGdLinApprox` in an arbitrary real
Hilbert space `E`, separating gradient-Hessian drift (`biasMainSum`) and Hessian-Hessian drift
(`hessPairBiasTerm`) with explicit `O(|η| * k! * k * G * ((1 + 3|η|M₂)^{k-1} - 1) / (n - k)^2)`
error bound. -/
theorem wrExpectation_sgdSubGdLinApprox_approx
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k b : ℕ}
    (hb : 1 ≤ b) (hkD : k < D.card) (hkb : k * b ≤ D.card) (θ : E)
    (hL : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ)
    {M₂ G : ℝ} (hM₂ : 0 ≤ M₂) (hG : 0 ≤ G)
    (hHess : ∀ z ∈ D, ‖hessianOperator (L z) θ‖ ≤ M₂)
    (hGrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G) :
    ‖wrExpectation D k b (fun B => sgdSubGdLinApprox L η D B θ) -
        (biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)‖ ≤
      ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
        ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
          ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 := by
  classical
  have hD_pos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (D.card : ℝ) - k := by
    have : (k + 1 : ℝ) ≤ D.card := by exact_mod_cast hkD
    linarith
  by_cases hk2 : k < 2
  · have hIcc : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
    have hrng : Finset.range (k - 1) = ∅ := by rw [show k - 1 = 0 by omega]; rfl
    have hmain0 : biasMainSum L η D k θ = 0 := by simp [biasMainSum_def, hrng]
    have hpair0 : hessPairBiasTerm L η D k θ = 0 := by simp [hessPairBiasTerm_def, hIcc]
    have hlin0 : wrExpectation D k b (fun B => sgdSubGdLinApprox L η D B θ) = 0 := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have h0 : ∀ B : Fin 0 → Finset Z, sgdSubGdLinApprox L η D B θ = 0 := fun B => by
          simp [sgdSubGdLinApprox_def, sgdLinApprox_def]
        simp [h0, wrExpectation_const hkb]
      · have hI0 : (Finset.Iio (0 : Fin 1)) = ∅ := by ext i; simp
        have hB0 : ∀ B : Fin 1 → Finset Z,
            sgdSubGdLinApprox L η D B θ =
              -η • (gradient (batchLoss L (B 0)) θ - gradient (batchLoss L D) θ) := fun B => by
          simp [sgdSubGdLinApprox_def, sgdLinApprox_def, hI0, smul_sub]
        have hrew : (fun B : Fin 1 → Finset Z => sgdSubGdLinApprox L η D B θ) =
            fun B => -η • gradient (batchLoss L (B 0)) θ - (-η • gradient (batchLoss L D) θ) :=
          funext fun B => by rw [hB0 B, smul_sub]
        rw [hrew, wrExpectation_sub, wrExpectation_smul, wrExpectation_const hkb]
        have hg_exp : wrExpectation D 1 b (fun B => gradient (batchLoss L (B 0)) θ) =
            gradient (batchLoss L D) θ := by
          have hsub : ∀ B ∈ withoutReplacementSchedules D 1 b,
              gradient (batchLoss L (B 0)) θ = empAvg (B 0) (fun z => gradient (L z) θ) :=
            fun B hB => gradient_batchLoss L (B 0) θ fun z hz =>
              (hL z (((mem_withoutReplacementSchedules.mp hB).1 0).1 hz)).differentiableAt
                (by norm_num)
          rw [wrExpectation_def, empAvg_def, Finset.sum_congr rfl hsub, ← empAvg_def,
            ← wrExpectation_def, wrExpectation_empAvg_batch hb hkb 0,
            gradient_batchLoss L D θ fun z hz => (hL z hz).differentiableAt (by norm_num)]
        rw [hg_exp, sub_self]
    rw [hlin0, hmain0, hpair0, add_zero, sub_self, norm_zero]
    have hge1 : 1 ≤ (1 + 3 * |η| * M₂) ^ (k - 1) :=
      one_le_pow₀ (by linarith [abs_nonneg η, mul_nonneg (abs_nonneg η) hM₂])
    have hsub : 0 ≤ (1 + 3 * |η| * M₂) ^ (k - 1) - 1 := sub_nonneg.mpr hge1
    positivity
  · have hk_pos : 0 < k := by omega
    have hD_diff : ∀ z ∈ D, DifferentiableAt ℝ (L z) θ := fun z hz =>
      (hL z hz).differentiableAt (by norm_num)
    let Hbar : E →L[ℝ] E := hessianOperator (batchLoss L D) θ
    let gbar : E := gradient (batchLoss L D) θ
    let A : Z → E →L[ℝ] E := fun z => -η • hessianOperator (L z) θ
    let v : Z → E := fun z => η • gradient (L z) θ
    let Abar : E →L[ℝ] E := empAvg D A
    let vbar : E := empAvg D v
    let dA : Z → E →L[ℝ] E := fun z => A z - Abar
    let dv : Z → E := fun z => v z - vbar
    have hAbar_eq : Abar = -η • Hbar := by
      dsimp only [Abar, A, Hbar]
      rw [hessian_batchLoss L D θ hL, empAvg_smul]
    have hvbar_eq : vbar = η • gbar := by
      dsimp only [vbar, v, gbar]
      rw [gradient_batchLoss L D θ hD_diff, empAvg_smul]
    have hA_bound : ∀ z ∈ D, ‖A z‖ ≤ |η| * M₂ := fun z hz => by
      dsimp only [A]; rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul_of_nonneg_left (hHess z hz) (abs_nonneg η)
    have hv_bound : ∀ z ∈ D, ‖v z‖ ≤ |η| * G := fun z hz => by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hGrad z hz) (abs_nonneg η)
    let wrTerm : ℕ → E := fun m => wrExpectation D k b fun B =>
      hessNegProd L η B θ 1 m (η • gradient (batchLoss L (B ⟨0, hk_pos⟩)) θ)
    let gdTerm : ℕ → E := fun m =>
      hessNegProd L η (fun _ : Fin k => D) θ 1 m (η • gbar)
    let covTerm : ℕ → E := fun m =>
      ((D.card : ℝ) - 1)⁻¹ •
        ∑ i : Fin ((m - 1) + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
          empAvg D fun x =>
            clmVecProd (fun q : Fin (m - 1) =>
              if q.castSucc = i ∨ q.castSucc = j then dA x else Abar)
              (if Fin.last (m - 1) = i ∨ Fin.last (m - 1) = j then dv x else vbar)
    have hwr_eq : wrExpectation D k b (fun B => sgdLinApprox L η B θ) =
        - ∑ m ∈ Finset.Icc 1 k, (Nat.choose k m : ℝ) • wrTerm m := by
      rw [← wrExpectation_shuffle_eq D k b (fun B => sgdLinApprox L η B θ)]
      have hshuf : ∀ B : Fin k → Finset Z,
          (shuffleExpectation k fun σ => sgdLinApprox L η (B ∘ σ) θ) =
            - ∑ m ∈ Finset.Icc 1 k, (Nat.choose k m : ℝ) •
              shuffleExpectation k fun σ =>
                hessNegProd L η (B ∘ σ) θ 1 m
                  (η • gradient (batchLoss L (B (σ ⟨0, hk_pos⟩))) θ) := fun B => by
        rw [sgdLinApprox_eq_prod_hess L η B θ]
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_; congr 1
        refine congrArg (shuffleExpectation k) (funext fun σ => ?_)
        simp only [hk_pos, ↓reduceDIte]
      simp_rw [hshuf]
      rw [wrExpectation_def, empAvg_def, Finset.sum_neg_distrib, smul_neg, neg_inj,
        Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [← Finset.smul_sum]
      rw [smul_comm ((withoutReplacementSchedules D k b).card : ℝ)⁻¹, ← empAvg_def,
        ← wrExpectation_def]
      congr 1
      exact wrExpectation_shuffle_eq D k b (fun B =>
        hessNegProd L η B θ 1 m (η • gradient (batchLoss L (B ⟨0, hk_pos⟩)) θ))
    have hgd_eq : sgdLinApprox L η (fun _ : Fin k => D) θ =
        - ∑ m ∈ Finset.Icc 1 k, (Nat.choose k m : ℝ) • gdTerm m := by
      have hconst : (fun _ : Equiv.Perm (Fin k) => sgdLinApprox L η (fun _ : Fin k => D) θ) =
          fun (σ : Equiv.Perm (Fin k)) => sgdLinApprox L η ((fun _ : Fin k => D) ∘ σ) θ := rfl
      rw [← shuffleExpectation_const k (sgdLinApprox L η (fun _ : Fin k => D) θ), hconst,
        sgdLinApprox_eq_prod_hess L η _ θ]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      have hif : (fun σ : Equiv.Perm (Fin k) => if h : 0 < k then
            hessNegProd L η ((fun _ : Fin k => D) ∘ σ) θ 1 m
              (η • gradient (batchLoss L D) θ) else 0) = fun _ => gdTerm m :=
        funext fun σ => by simp only [hk_pos, ↓reduceDIte]; rfl
      rw [hif, shuffleExpectation_const]
    have hm1_eq : wrTerm 1 = gdTerm 1 := by
      dsimp only [wrTerm, gdTerm]
      simp only [hessNegProd_self, one_apply_eq_self]
      have hsub : ∀ B ∈ withoutReplacementSchedules D k b,
          η • gradient (batchLoss L (B ⟨0, hk_pos⟩)) θ =
            empAvg (B ⟨0, hk_pos⟩) (fun z => η • gradient (L z) θ) := fun B hB => by
        rw [gradient_batchLoss L _ θ fun z hz =>
          hD_diff z (((mem_withoutReplacementSchedules.mp hB).1 ⟨0, hk_pos⟩).1 hz), empAvg_smul]
      rw [wrExpectation_def, empAvg_def, Finset.sum_congr rfl hsub, ← empAvg_def,
        ← wrExpectation_def, wrExpectation_empAvg_batch hb hkb ⟨0, hk_pos⟩,
        empAvg_smul, ← gradient_batchLoss L D θ hD_diff]
    have hlin_diff : wrExpectation D k b (fun B => sgdSubGdLinApprox L η D B θ) =
        - ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) • (wrTerm m - gdTerm m) := by
      simp_rw [sgdSubGdLinApprox_def, wrExpectation_sub, wrExpectation_const hkb, hwr_eq, hgd_eq]
      rw [show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) from by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), hm1_eq]
      simp only [Nat.choose_one_right, Finset.sum_sub_distrib, smul_sub]
      abel
    have hm_approx : ∀ m ∈ Finset.Icc 2 k,
        ‖(wrTerm m - gdTerm m) + covTerm m‖ ≤
          ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
            ((m.factorial : ℝ) * (3 * (|η| * M₂)) ^ (m - 1) * (3 * (|η| * G))) /
            ((D.card : ℝ) - k) ^ 2 := fun m hm => by
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      let ι : Fin ((m - 1) + 1) ↪ Fin k :=
        { toFun := fun j => if hj : j.1 < m - 1 then ⟨m - 1 - j.1, by omega⟩ else ⟨0, hk_pos⟩
          inj' := fun a b h => by
            by_cases ha : a.1 < m - 1 <;> by_cases hb' : b.1 < m - 1
            · simp only [ha, hb', ↓reduceDIte, Fin.mk.injEq] at h; ext; omega
            · simp only [ha, hb', ↓reduceDIte, Fin.mk.injEq] at h; omega
            · simp only [ha, hb', ↓reduceDIte, Fin.mk.injEq] at h; omega
            · ext; have ha' := a.isLt; have hb'' := b.isLt; omega }
      have hι_last : ι (Fin.last (m - 1)) = ⟨0, hk_pos⟩ := by simp [ι]
      have hι_cast : ∀ j : Fin (m - 1), ι j.castSucc = ⟨m - 1 - j.1, by omega⟩ := fun j => by
        simp [ι, j.isLt]
      have hwr_bridge : wrTerm m = wrTupleExpectation D ((m - 1) + 1) (fun z =>
          clmVecProd (fun j : Fin (m - 1) => A (z j.castSucc))
            (v (z (Fin.last (m - 1))))) := by
        dsimp only [wrTerm]
        have hcongr_B : ∀ B ∈ withoutReplacementSchedules D k b,
            hessNegProd L η B θ 1 m (η • gradient (batchLoss L (B ⟨0, hk_pos⟩)) θ) =
              (List.ofFn fun j : Fin (m - 1) => empAvg (B (ι j.castSucc)) A).prod
                (empAvg (B (ι (Fin.last (m - 1)))) v) := fun B hB => by
          rw [hessNegProd_eq_clmVecProd_of_batchLoss L η (by omega) hmk B θ, clmVecProd_def,
            hι_last]
          congr 1
          · exact congrArg List.prod (congrArg List.ofFn (funext fun j => by
              rw [hι_cast j, hessian_batchLoss L _ θ fun z hz =>
                hL z (((mem_withoutReplacementSchedules.mp hB).1 _).1 hz), ← empAvg_smul]))
          · rw [gradient_batchLoss L _ θ fun z hz =>
              hD_diff z (((mem_withoutReplacementSchedules.mp hB).1 _).1 hz), ← empAvg_smul]
        rw [wrExpectation_def, empAvg_def, Finset.sum_congr rfl hcongr_B, ← empAvg_def,
          ← wrExpectation_def, wrExpectation_clm_prod_apply_empAvg hb hkb ι (fun _ => A) v]
        refine congrArg (wrTupleExpectation D ((m - 1) + 1)) (funext fun z => ?_)
        rw [clmVecProd_def]
      have hgd_bridge : gdTerm m = clmVecProd (fun _ : Fin (m - 1) => Abar) vbar := by
        dsimp only [gdTerm]
        rw [hessNegProd_eq_clmVecProd_of_batchLoss L η (by omega) hmk _ θ, clmVecProd_def,
          clmVecProd_def]
        congr 1
        · exact congrArg List.prod (congrArg List.ofFn (funext fun _ => hAbar_eq.symm))
        · exact hvbar_eq.symm
      have hrk : (m - 1) + 1 ≤ k := by omega
      have hcov := wrTupleExpectation_clmVecProd_approx_cov_mul hrk hkD (fun _ : Fin (m - 1) => A)
        v (mul_nonneg (abs_nonneg η) hM₂) (mul_nonneg (abs_nonneg η) hG) (fun _ => hA_bound)
        hv_bound
      dsimp only at hcov
      rw [show ((m - 1) + 1).factorial = m.factorial by rw [show m - 1 + 1 = m by omega]] at hcov
      rw [hwr_bridge, hgd_bridge]
      convert hcov using 2
      simp only [covTerm, dA, Abar, dv, vbar]
      abel
    have hcov_split : (∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) • covTerm m) =
        biasMainSum L η D k θ + hessPairBiasTerm L η D k θ := by
      let main_m : ℕ → E := fun m =>
        ∑ p : Fin (m - 1), empAvg D fun x =>
          clmVecProd (fun q : Fin (m - 1) => if q = p then dA x else Abar) (dv x)
      let pair_m : ℕ → E := fun m =>
        ∑ p : Fin (m - 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
          empAvg D fun x =>
            clmVecProd (fun s : Fin (m - 1) => if s = p ∨ s = q then dA x else Abar) vbar
      have hcov_m : ∀ m ∈ Finset.Icc 2 k,
          covTerm m = ((D.card : ℝ) - 1)⁻¹ • (main_m m + pair_m m) := fun m _ => by
        dsimp only [covTerm, main_m, pair_m]
        congr 1
        let F_ij : Fin ((m - 1) + 1) → Fin ((m - 1) + 1) → E := fun i j => empAvg D fun x =>
          clmVecProd (fun q : Fin (m - 1) =>
            if q.castSucc = i ∨ q.castSucc = j then dA x else Abar)
            (if Fin.last (m - 1) = i ∨ Fin.last (m - 1) = j then dv x else vbar)
        have hsum_cast : (∑ i : Fin ((m - 1) + 1),
              ∑ j ∈ Finset.univ.filter (fun j => i < j), F_ij i j) =
            ∑ p : Fin (m - 1), (F_ij p.castSucc (Fin.last (m - 1)) +
              ∑ q ∈ Finset.univ.filter (fun q : Fin (m - 1) => p < q),
                F_ij p.castSucc q.castSucc) := by
          rw [Fin.sum_univ_castSucc]
          have hlast : ∑ j ∈ Finset.univ.filter (fun j : Fin ((m - 1) + 1) =>
              Fin.last (m - 1) < j), F_ij (Fin.last (m - 1)) j = 0 := by
            have hf : Finset.univ.filter (fun j : Fin ((m - 1) + 1) =>
                Fin.last (m - 1) < j) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun j _ =>
                not_lt_of_ge (Fin.le_last j)
            simp [hf]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hl_mem : Fin.last (m - 1) ∈ Finset.univ.filter
              (fun j : Fin ((m - 1) + 1) => p.castSucc < j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last p⟩
          rw [← Finset.add_sum_erase _ _ hl_mem]
          congr 1
          refine (Finset.sum_bij (fun (q : Fin (m - 1)) _ => q.castSucc)
            (fun q hq => Finset.mem_erase.mpr
              ⟨(Fin.castSucc_lt_last q).ne,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hq).2⟩⟩)
            (fun _ _ _ _ h => Fin.castSucc_injective (m - 1) h)
            (fun j hj => by
              rw [Finset.mem_erase, Finset.mem_filter] at hj
              obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr hj.1
              exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.castSucc_lt_castSucc_iff.mp hj.2.2⟩, rfl⟩)
            (fun _ _ => rfl)).symm
        rw [hsum_cast, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun p _ => congrArg (empAvg D) (funext fun x => ?_)
          congr 1
          · ext1 q
            have hne1 : q.castSucc ≠ Fin.last (m - 1) := (Fin.castSucc_lt_last q).ne
            simp only [hne1, or_false, Fin.castSucc_inj]
          · have hne_p : Fin.last (m - 1) ≠ p.castSucc := (Fin.castSucc_lt_last p).ne'
            simp [hne_p]
        · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
            refine congrArg (empAvg D) (funext fun x => ?_)
            congr 1
            · ext1 s; simp only [Fin.castSucc_inj]
            · have hnep : Fin.last (m - 1) ≠ p.castSucc := (Fin.castSucc_lt_last p).ne'
              have hneq : Fin.last (m - 1) ≠ q.castSucc := (Fin.castSucc_lt_last q).ne'
              simp [hnep, hneq]
      have hemp_clm : ∀ (T : E →L[ℝ] E) (f : Z → E),
          empAvg D (fun z => T (f z)) = T (empAvg D f) := fun T f => by
        simp [empAvg_def, map_smul, map_sum]
      have hmain_sum : ((D.card : ℝ) - 1)⁻¹ •
            ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) • main_m m =
          biasMainSum L η D k θ := by
        have hmain_term : ∀ m ∈ Finset.Icc 2 k, main_m m = -η ^ 2 •
            ∑ i ∈ Finset.range (m - 1), ((-η • Hbar) ^ i)
              (empGradHessCov D ((-η • Hbar) ^ (m - 2 - i)) L θ) := fun m _ => by
          dsimp only [main_m]
          rw [← Fin.sum_univ_eq_sum_range (fun i => ((-η • Hbar) ^ i)
              (empGradHessCov D ((-η • Hbar) ^ (m - 2 - i)) L θ)), Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hrep : ∀ x, clmVecProd (fun q : Fin (m - 1) => if q = p then dA x else Abar)
              (dv x) = -η ^ 2 • ((-η • Hbar) ^ p.1)
                ((hessianOperator (L x) θ - Hbar) (((-η • Hbar) ^ (m - 2 - p.1))
                  (gradient (L x) θ - gbar))) := fun x => by
            rw [clmVecProd_one_rep Abar (dA x) p (dv x),
              show m - 1 - 1 - p.1 = m - 2 - p.1 by omega]
            dsimp only [dA, A, dv, v]
            rw [hAbar_eq, hvbar_eq, ← smul_sub, ← smul_sub]
            simp only [sub_apply, smul_apply, neg_apply, map_smul, map_neg, smul_neg, neg_smul,
              smul_smul]
            congr 2
            ring
          simp_rw [hrep, empAvg_smul]
          rw [hemp_clm, ← empGradHessCov_def]
        have hswap :
            (∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) •
              ∑ i ∈ Finset.range (m - 1), ((-η • Hbar) ^ i)
                (empGradHessCov D ((-η • Hbar) ^ (m - 2 - i)) L θ)) =
            ∑ i ∈ Finset.range (k - 1), ((-η • Hbar) ^ i)
              (empGradHessCov D (hessWeightSum (-η • Hbar) k i) L θ) := by
          simp_rw [Finset.smul_sum, Finset.sum_sigma']
          have hbij :
              (∑ p ∈ (Finset.Icc 2 k).sigma (fun m => Finset.range (m - 1)),
                (Nat.choose k p.1 : ℝ) • ((-η • Hbar) ^ p.2)
                  (empGradHessCov D ((-η • Hbar) ^ (p.1 - 2 - p.2)) L θ)) =
              ∑ q ∈ (Finset.range (k - 1)).sigma (fun i => Finset.Icc (i + 2) k),
                ((-η • Hbar) ^ q.1)
                  (empGradHessCov D ((Nat.choose k q.2 : ℝ) •
                    (-η • Hbar) ^ (q.2 - q.1 - 2)) L θ) :=
            Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
              (fun p hp => by
                rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
                refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
                all_goals dsimp only; omega)
              (fun p₁ _ p₂ _ h => by
                cases p₁; cases p₂
                simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
                simp [h.1, h.2])
              (fun q hq => by
                rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
                refine ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
                  Finset.mem_range.mpr ?_⟩, rfl⟩
                all_goals dsimp only; omega)
              (fun p _ => by
                dsimp only
                rw [empGradHessCov_smul, map_smul, Nat.sub_right_comm p.1 2 p.2])
          rw [hbij]
          refine (Finset.sum_sigma' (Finset.range (k - 1)) (fun i => Finset.Icc (i + 2) k)
            (fun i h => ((-η • Hbar) ^ i)
              (empGradHessCov D ((Nat.choose k h : ℝ) • (-η • Hbar) ^ (h - i - 2)) L θ))).symm
            |>.trans ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← map_sum, ← empGradHessCov_sum, ← hessWeightSum_def]
        rw [Finset.sum_congr rfl fun m hm => by rw [hmain_term m hm, smul_comm],
          ← Finset.smul_sum, hswap, smul_smul, mul_neg, ← neg_mul, ← smul_smul,
          biasMainSum_def]
      have hpair_sum : ((D.card : ℝ) - 1)⁻¹ •
            ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) • pair_m m =
          hessPairBiasTerm L η D k θ := by
        have hpair_term : ∀ m ∈ Finset.Icc 2 k, pair_m m =
            ∑ i : Fin (m - 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
              η ^ 3 • ((-η • Hbar) ^ i.1)
                (empAvg D fun z =>
                  (hessianOperator (L z) θ - Hbar)
                    (((-η • Hbar) ^ (j.1 - i.1 - 1))
                      ((hessianOperator (L z) θ - Hbar)
                        (((-η • Hbar) ^ (m - 2 - j.1)) gbar)))) := fun m _ => by
          dsimp only [pair_m]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq => ?_
          have hpq : p < q := (Finset.mem_filter.mp hq).2
          have hrep : ∀ x,
              clmVecProd (fun s : Fin (m - 1) => if s = p ∨ s = q then dA x else Abar) vbar =
                η ^ 3 • ((-η • Hbar) ^ p.1) ((hessianOperator (L x) θ - Hbar)
                  (((-η • Hbar) ^ (q.1 - p.1 - 1)) ((hessianOperator (L x) θ - Hbar)
                    (((-η • Hbar) ^ (m - 2 - q.1)) gbar)))) := fun x => by
            rw [clmVecProd_two_rep Abar (dA x) hpq vbar,
              show m - 1 - 1 - q.1 = m - 2 - q.1 by omega]
            dsimp only [dA, A]
            rw [hAbar_eq, hvbar_eq, ← smul_sub]
            simp only [smul_apply, neg_apply, map_smul, map_neg, smul_neg, neg_smul, neg_neg,
              smul_smul]
            congr 1; ring
          simp_rw [hrep, empAvg_smul]
          rw [hemp_clm]
        rw [Finset.sum_congr rfl fun m hm => by rw [hpair_term m hm],
          hessPairBiasTerm_def]
      have hcov_m' : ∀ m ∈ Finset.Icc 2 k,
          (Nat.choose k m : ℝ) • covTerm m =
            (Nat.choose k m : ℝ) • ((D.card : ℝ) - 1)⁻¹ • (main_m m + pair_m m) :=
        fun m hm => congrArg ((Nat.choose k m : ℝ) • ·) (hcov_m m hm)
      rw [Finset.sum_congr rfl hcov_m']
      simp_rw [smul_comm _ ((D.card : ℝ) - 1)⁻¹, smul_add, Finset.sum_add_distrib,
        ← Finset.smul_sum]
      rw [hmain_sum, hpair_sum]
    have hdiff_eq :
        wrExpectation D k b (fun B => sgdSubGdLinApprox L η D B θ) -
          (biasMainSum L η D k θ + hessPairBiasTerm L η D k θ) =
        - ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) • ((wrTerm m - gdTerm m) + covTerm m) := by
      rw [hlin_diff, ← hcov_split]
      simp_rw [smul_add, Finset.sum_add_distrib]
      abel
    rw [hdiff_eq, norm_neg]
    calc
      ‖∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) • ((wrTerm m - gdTerm m) + covTerm m)‖
          ≤ ∑ m ∈ Finset.Icc 2 k, ‖(Nat.choose k m : ℝ) • ((wrTerm m - gdTerm m) + covTerm m)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) *
            (((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
              ((m.factorial : ℝ) * (3 * (|η| * M₂)) ^ (m - 1) * (3 * (|η| * G))) /
              ((D.card : ℝ) - k) ^ 2) := Finset.sum_le_sum fun m hm => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hm_approx m hm) (Nat.cast_nonneg _)
      _ = ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k / ((D.card : ℝ) - k) ^ 2 *
            ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) * (m.factorial : ℝ) *
              (3 * (|η| * M₂)) ^ (m - 1) * (3 * (|η| * G)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
      _ ≤ ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k / ((D.card : ℝ) - k) ^ 2 *
            ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
              ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) := by
            gcongr
            exact binomial_remainder_sum_le k hM₂ hG
      _ = _ := by ring

/-- Exact trajectory expectation theorem (`theo:SGD_bias_eta`) for quadratic losses: both
`gdEpoch` and `withRepExpectation (sgdEpoch)` agree with each other, and `wrExpectation (sgdEpoch)`
equals `gdEpoch + biasMainSum + hessPairBiasTerm` up to `O(|η| k! k G ((1+3|η|M₂)^{k-1}-1)/(n-k)²)`.
-/
theorem theo_SGD_bias_eta_quadratic
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k b : ℕ}
    (hb : 1 ≤ b) (hkD : k < D.card) (hkb : k * b ≤ D.card) (θ : E)
    (hD : ∀ z ∈ D, ContDiff ℝ 2 (L z) ∧ ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ)
    {M₂ G : ℝ} (hM₂ : 0 ≤ M₂) (hG : 0 ≤ G)
    (hHess : ∀ z ∈ D, ‖hessianOperator (L z) θ‖ ≤ M₂)
    (hGrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G) :
    ‖wrExpectation D k b (fun B => sgdEpoch L η B θ) -
        (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)‖ ≤
      ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
        ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
          ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 ∧
      ‖wrExpectation D k b (fun B => sgdEpoch L η B θ) -
        (withRepExpectation D k b (fun B => sgdEpoch L η B θ) +
          biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)‖ ≤
      ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
        ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
          ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 := by
  have hcongr_B : ∀ B ∈ withoutReplacementSchedules D k b,
      sgdEpoch L η B θ - gdEpoch L η D k θ = sgdSubGdLinApprox L η D B θ := fun B hB =>
    sgdEpoch_sub_gdEpoch_eq_of_quadratic L η D B θ
      (fun i z hz => hD z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz)) hD
  have heq_lin : wrExpectation D k b (fun B => sgdEpoch L η B θ) - gdEpoch L η D k θ =
      wrExpectation D k b (fun B => sgdSubGdLinApprox L η D B θ) := by
    rw [← wrExpectation_const hkb (gdEpoch L η D k θ), ← wrExpectation_sub,
      wrExpectation_def, empAvg_def, Finset.sum_congr rfl hcongr_B, ← empAvg_def,
      ← wrExpectation_def]
  have hbound := wrExpectation_sgdSubGdLinApprox_approx L η D hb hkD hkb θ
    (fun z hz => (hD z hz).1.contDiffAt) hM₂ hG hHess hGrad
  have hgd_bound :
      ‖wrExpectation D k b (fun B => sgdEpoch L η B θ) -
        (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)‖ ≤
      ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
        ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
          ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 := by
    rw [show wrExpectation D k b (fun B => sgdEpoch L η B θ) -
        (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ) =
        (wrExpectation D k b (fun B => sgdEpoch L η B θ) - gdEpoch L η D k θ) -
          (biasMainSum L η D k θ + hessPairBiasTerm L η D k θ) by abel, heq_lin]
    exact hbound
  have hwr_with : withRepExpectation D k b (fun B => sgdEpoch L η B θ) = gdEpoch L η D k θ := by
    by_cases hk0 : k = 0
    · subst hk0
      have hne : (withReplacementSchedules D 0 b).Nonempty :=
        ⟨Fin.elim0, mem_withReplacementSchedules.mpr fun i => i.elim0⟩
      simp only [sgdEpoch_zero, gdEpoch_zero]
      exact empAvg_const (withReplacementSchedules D 0 b) hne θ
    · exact withRepExpectation_sgdEpoch_eq_gdEpoch_of_quadratic L η k hb
        ((Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hk0)).trans hkb) θ hD
  refine ⟨hgd_bound, ?_⟩
  rw [hwr_with]
  exact hgd_bound

/-- General `C^3` trajectory expectation theorem (`theo:SGD_bias_eta`) comparing without-replacement
mini-batch SGD with full-batch GD in an arbitrary real Hilbert space `E`. -/
theorem theo_SGD_bias_eta
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k b : ℕ}
    (hb : 1 ≤ b) (hkD : k < D.card) (hkb : k * b ≤ D.card) (θ : E)
    {ρ M₂ M₃ G : ℝ} (hρ : 0 ≤ ρ) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x)
    (hHess : ∀ z ∈ D, ‖hessianOperator (L z) θ‖ ≤ M₂)
    (hgrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G)
    (hHessB : ∀ B ∈ D.powersetCard b, ‖1 - η • hessianOperator (batchLoss L B) θ‖ ≤ ρ)
    (hHessD : ‖1 - η • hessianOperator (batchLoss L D) θ‖ ≤ ρ)
    (hThird : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G) :
    ‖wrExpectation D k b (fun B => sgdEpoch L η B θ) -
        (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)‖ ≤
      4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) +
        ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
          ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
            ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 := by
  have hθ_mem : θ ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, ρ ^ j :=
      Finset.sum_nonneg fun _ _ => pow_nonneg hρ _
    exact Metric.mem_closedBall_self (by positivity)
  have hL2 : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) θ := fun z hz => (hL z hz θ hθ_mem).of_le (by norm_num)
  have hcov := wrExpectation_sgdSubGdLinApprox_approx L η D hb hkD hkb θ hL2 hM₂ hG hHess hgrad
  have hS := withoutReplacementSchedules_nonempty hkb
  have hS_pos : (0 : ℝ) < (withoutReplacementSchedules D k b).card := Nat.cast_pos.mpr hS.card_pos
  have htay :
      ‖wrExpectation D k b (fun B => (sgdEpoch L η B θ - gdEpoch L η D k θ) -
          sgdSubGdLinApprox L η D B θ)‖ ≤
        4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) := by
    rw [wrExpectation_def, empAvg_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (g := fun _ => 4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k)) fun B hB =>
      sgdEpoch_sub_gdEpoch_approx L η D B θ
        (fun i => ((mem_withoutReplacementSchedules.mp hB).1 i).1)
        hρ hM₃ hG hL hgrad
        (fun i => hHessB (B i) (Finset.mem_powersetCard.mpr
          ((mem_withoutReplacementSchedules.mp hB).1 i)))
        hHessD hThird hsmall)) (inv_nonneg.mpr hS_pos.le)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
  rw [show wrExpectation D k b (fun B => sgdEpoch L η B θ) -
      (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ) =
      wrExpectation D k b (fun B => (sgdEpoch L η B θ - gdEpoch L η D k θ) -
          sgdSubGdLinApprox L η D B θ) +
        (wrExpectation D k b (fun B => sgdSubGdLinApprox L η D B θ) -
          (biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)) by
    rw [wrExpectation_sub, wrExpectation_sub, wrExpectation_const hkb]; abel]
  exact (norm_add_le _ _).trans (add_le_add htay hcov)

/-- General `C^3` trajectory expectation theorem (`theo:SGD_bias_eta`) comparing without-replacement
mini-batch SGD with with-replacement mini-batch SGD. -/
theorem theo_SGD_bias_eta_vs_withRep
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k b : ℕ}
    (hk : 1 ≤ k) (hb : 1 ≤ b) (hkD : k < D.card) (hkb : k * b ≤ D.card) (θ : E)
    {ρ M₂ M₃ G : ℝ} (hρ : 0 ≤ ρ) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x)
    (hHess : ∀ z ∈ D, ‖hessianOperator (L z) θ‖ ≤ M₂)
    (hgrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G)
    (hHessB : ∀ B ∈ D.powersetCard b, ‖1 - η • hessianOperator (batchLoss L B) θ‖ ≤ ρ)
    (hHessD : ‖1 - η • hessianOperator (batchLoss L D) θ‖ ≤ ρ)
    (hThird : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G) :
    ‖wrExpectation D k b (fun B => sgdEpoch L η B θ) -
        (withRepExpectation D k b (fun B => sgdEpoch L η B θ) +
          biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)‖ ≤
      8 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) +
        ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
          ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
            ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 := by
  have hbD : b ≤ D.card := (Nat.le_mul_of_pos_left b hk).trans hkb
  have hgd := theo_SGD_bias_eta L η D hb hkD hkb θ hρ hM₂ hM₃ hG hL hHess hgrad hHessB hHessD
    hThird hsmall
  have hwith := withRepExpectation_sgdEpoch_sub_gdEpoch_approx L η D k hb hbD θ hρ hM₃ hG hL hgrad
    hHessB hHessD hThird hsmall
  rw [withRepExpectation_sub, withRepExpectation_const hbD] at hwith
  rw [show wrExpectation D k b (fun B => sgdEpoch L η B θ) -
      (withRepExpectation D k b (fun B => sgdEpoch L η B θ) +
        biasMainSum L η D k θ + hessPairBiasTerm L η D k θ) =
      (wrExpectation D k b (fun B => sgdEpoch L η B θ) -
          (gdEpoch L η D k θ + biasMainSum L η D k θ + hessPairBiasTerm L η D k θ)) -
        (withRepExpectation D k b (fun B => sgdEpoch L η B θ) - gdEpoch L η D k θ) by abel]
  refine (norm_sub_le _ _).trans ((add_le_add hgd hwith).trans_eq ?_)
  ring

/-- Stationary-point specialization (`theo:intro`): when `gradient (batchLoss L D) θ = 0`, the
Hessian-Hessian drift vanishes and the difference between without-replacement SGD and full-batch GD
is given purely by the preconditioned weighted-covariance gradient drift (`biasMainSum`). -/
theorem theo_intro
    (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k b : ℕ}
    (hb : 1 ≤ b) (hkD : k < D.card) (hkb : k * b ≤ D.card) (θ : E)
    (hstat : gradient (batchLoss L D) θ = 0)
    {ρ M₂ M₃ G : ℝ} (hρ : 0 ≤ ρ) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x)
    (hHess : ∀ z ∈ D, ‖hessianOperator (L z) θ‖ ≤ M₂)
    (hgrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G)
    (hHessB : ∀ B ∈ D.powersetCard b, ‖1 - η • hessianOperator (batchLoss L B) θ‖ ≤ ρ)
    (hHessD : ‖1 - η • hessianOperator (batchLoss L D) θ‖ ≤ ρ)
    (hThird : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G) :
    ‖wrExpectation D k b (fun B => sgdEpoch L η B θ) -
        (gdEpoch L η D k θ + biasMainSum L η D k θ)‖ ≤
      4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) +
        ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
          ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * G *
            ((1 + 3 * |η| * M₂) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 := by
  have h := theo_SGD_bias_eta L η D hb hkD hkb θ hρ hM₂ hM₃ hG hL hHess hgrad hHessB hHessD
    hThird hsmall
  rwa [hessPairBiasTerm_eq_zero_of_gradient_eq_zero L η D k θ hstat, add_zero] at h

end MainTheorems

end Papers.arxiv_2312_16143
