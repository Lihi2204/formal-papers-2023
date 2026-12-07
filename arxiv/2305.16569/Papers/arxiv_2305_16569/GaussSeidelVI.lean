module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Ernest K. Ryu, "Accelerating
   Value Iteration with Anchoring", arXiv:2305.16569 (v2), https://arxiv.org/abs/2305.16569v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import PaperLib.Probability.Decision.MarkovDecisionProcess.GaussSeidel
public import Papers.arxiv_2305_16569.Defs
public import Papers.arxiv_2305_16569.BellmanConsistency

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Gauss--Seidel Anchored Value Iteration: Contraction, Comparison, and `thm::GS-Anc-VI`

Formalization of Section 6 (`sec::GS-Anc-VI`) and Appendix F (`AnchoredVI.tex:690–733`,
`1784–1982`) of Lee and Ryu (`arXiv:2305.16569v2`) under standard Lean axioms, covering both
state-value (`V`) and state-action (`Q`) spaces for arbitrary complete coordinate sweep orderings
and canonical `Fin n` sweeps (`gaussSeidelFin`).

## Main declarations

- `Papers.arxiv_2305_16569.fact_GS_opt_V`,
  `Papers.arxiv_2305_16569.fact_GS_antiOpt_V`,
  `Papers.arxiv_2305_16569.fact_GS_opt_Q`,
  `Papers.arxiv_2305_16569.fact_GS_antiOpt_Q`,
  `Papers.arxiv_2305_16569.fact_GS_opt_V_fin`,
  `Papers.arxiv_2305_16569.fact_GS_antiOpt_V_fin`: Gauss--Seidel $\gamma$-contraction and
  fixed-point coincidence (`Fact lem::GS`, Puterman Theorem 6.3.4 / Bertsekas Proposition 1.3.2).
- `Papers.arxiv_2305_16569.lem_GS_Anc_VIC_H1_V`,
  `Papers.arxiv_2305_16569.lem_GS_Anc_VIC_H1_Q`,
  `Papers.arxiv_2305_16569.lem_GS_Anc_VIC_H2_V`,
  `Papers.arxiv_2305_16569.lem_GS_Anc_VIC_H2_Q`: Gauss--Seidel linear comparison lemmas
  (`lem::GS-Anc-VIC-H1`, `lem::GS-Anc-VIC-H2`).
- `Papers.arxiv_2305_16569.lem_GS_Anc_VIC_V`,
  `Papers.arxiv_2305_16569.lem_GS_Anc_VIC_Q`,
  `Papers.arxiv_2305_16569.lem_Inital_cond_2_V`,
  `Papers.arxiv_2305_16569.lem_Inital_cond_2_Q`: operator sandwich bounds and monotone
  initialization chains (`lem::GS-Anc-VIC`, `lem::Inital_cond_2`).
- `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate1_V`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate2_up_V`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate2_down_V`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate1_V_fin`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate2_up_V_fin`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate2_down_V_fin`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate1_Q`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate2_up_Q`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VI_rate2_down_Q`: `thm::GS-Anc-VI` general
  and monotone-initialization Bellman-residual convergence rates, plus distance-to-solution bounds.
- `Papers.arxiv_2305_16569.thm_GS_Anc_VIE_V`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VIE_V_fin`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VIE_Q`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VIE_rand_V`,
  `Papers.arxiv_2305_16569.thm_GS_Anc_VIE_rand_Q`: Gauss--Seidel `Anc-VI` convergence rates for
  the deterministic and randomized Bellman consistency operators (`AnchoredVI.tex:730`).

## Source correspondence

- `AnchoredVI.tex` (`arXiv:2305.16569v2`):
  - `Fact lem::GS` (`L699–L701`, `L1793–L1795`): `fact_GS_opt_V`, `fact_GS_antiOpt_V`,
    `fact_GS_opt_Q`, `fact_GS_antiOpt_Q`, `fact_GS_opt_V_fin`, `fact_GS_antiOpt_V_fin`.
  - `lem::GS-Anc-VIC-H1` (`L1799–L1842`): `lem_GS_Anc_VIC_H1_V`, `lem_GS_Anc_VIC_H1_Q`.
  - `lem::GS-Anc-VIC-H2` (`L1804–L1869`): `lem_GS_Anc_VIC_H2_V`, `lem_GS_Anc_VIC_H2_Q`.
  - `lem::GS-Anc-VIC` (`L1871–L1933`): `lem_GS_Anc_VIC_V`, `lem_GS_Anc_VIC_Q`.
  - `lem::Inital_cond_2` (`L1957–L1962`): `lem_Inital_cond_2_V`, `lem_Inital_cond_2_Q`.
  - `thm::GS-Anc-VI` (`L710–L727`, `L1935–L1981`): `thm_GS_Anc_VI_rate1_V`,
    `thm_GS_Anc_VI_rate2_up_V`, `thm_GS_Anc_VI_rate2_down_V`, `thm_GS_Anc_VI_rate1_V_fin`,
    `thm_GS_Anc_VI_rate2_up_V_fin`, `thm_GS_Anc_VI_rate2_down_V_fin`, `thm_GS_Anc_VI_rate1_Q`,
    `thm_GS_Anc_VI_rate2_up_Q`, `thm_GS_Anc_VI_rate2_down_Q`.
  - Bellman consistency remark (`L730`): `thm_GS_Anc_VIE_V`, `thm_GS_Anc_VIE_V_fin`,
    `thm_GS_Anc_VIE_Q`, `thm_GS_Anc_VIE_rand_V`, `thm_GS_Anc_VIE_rand_Q`.

## Formalization notes

None for the statements of Section 6 and Appendix F (`AnchoredVI.tex:690–733`, `1784–1982`).
-/

public section

noncomputable section

open ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2305_16569

/-! ### Private Helpers for Finite-Space Norms, Linear Operators, and Inductions -/

private lemma linearMap_mono_nonneg {ι : Type*} (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hM : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v) {u v : ι → ℝ} (huv : u ≤ v) : M u ≤ M v := fun i ↦ by
  have hdiff : (0 : ℝ) ≤ M (v - u) i := hM (v - u) (fun j ↦ sub_nonneg.mpr (huv j)) i
  rw [map_sub, Pi.sub_apply] at hdiff
  linarith

private lemma revCompLM_nonneg {ι : Type*} (L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
    (hL : ∀ l (v : ι → ℝ), 0 ≤ v → 0 ≤ L l v) (i k : ℕ) (v : ι → ℝ) (hv : 0 ≤ v) :
    0 ≤ revCompLM L i k v := by
  induction k with
  | zero =>
    by_cases hi : i = 0
    · subst hi; rw [revCompLM_zero_zero]; exact hL 0 v hv
    · rw [revCompLM_of_lt L (by omega)]; simpa using hv
  | succ m ih =>
    by_cases him : i ≤ m + 1
    · rw [revCompLM_succ L him, LinearMap.comp_apply]; exact hL (m + 1) _ ih
    · rw [revCompLM_of_lt L (by omega)]; simpa using hv

private lemma revCompLM_nonpos {ι : Type*} (L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
    (hL : ∀ l (v : ι → ℝ), 0 ≤ v → 0 ≤ L l v) (i k : ℕ) (v : ι → ℝ) (hv : v ≤ 0) :
    revCompLM L i k v ≤ 0 := by
  have h := revCompLM_nonneg L hL i k (-v) (fun j ↦ neg_nonneg.mpr (hv j))
  rw [map_neg] at h
  exact fun j ↦ neg_nonneg.mp (h j)

private lemma pi_norm_le_max_of_le_of_le {ι : Type*} [Fintype ι] {a b₁ b₂ : ι → ℝ}
    (h₁ : b₁ ≤ a) (h₂ : a ≤ b₂) : ‖a‖ ≤ max ‖b₁‖ ‖b₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg b₁))).mpr fun i ↦ ?_
  have hb₁ : -‖b₁‖ ≤ b₁ i := by
    have hn : |b₁ i| ≤ ‖b₁‖ := Real.norm_eq_abs (b₁ i) ▸ norm_le_pi_norm b₁ i
    linarith [(abs_le.mp hn).1]
  have hb₂ : b₂ i ≤ ‖b₂‖ := by
    have hn : |b₂ i| ≤ ‖b₂‖ := Real.norm_eq_abs (b₂ i) ▸ norm_le_pi_norm b₂ i
    linarith [(abs_le.mp hn).2]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h₁ i, le_max_left ‖b₁‖ ‖b₂‖],
    by linarith [h₂ i, le_max_right ‖b₁‖ ‖b₂‖]⟩

private lemma pi_norm_le_of_nonneg_le {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : ‖a‖ ≤ ‖b‖ :=
  (pi_norm_le_max_of_le_of_le ha hab).trans (by simp)

private lemma pi_norm_le_of_le_nonpos {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : a ≤ 0) (hba : b ≤ a) : ‖a‖ ≤ ‖b‖ :=
  (pi_norm_le_max_of_le_of_le hba ha).trans (by simp)

private lemma le_fixedPoint_of_le_pi {ι : Type*} [Fintype ι] {T : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : ι → ℝ} (hv : v ≤ T v) :
    v ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, v ≤ T^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ hv.trans (hmono ih)
  exact fun i ↦ ge_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n i

private lemma fixedPoint_le_of_pi_le {ι : Type*} [Fintype ι] {T : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : ι → ℝ} (hv : T v ≤ v) :
    hf.fixedPoint T ≤ v := by
  have hiter : ∀ n : ℕ, T^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ (hmono ih).trans hv
  exact fun i ↦ le_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n i

private def stepPMFLM {X Y : Type*} [Fintype Y] (K : X → PMF Y) (γ : ℝ) (φ : Y → X) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := γ * ∑ y : Y, (K x y).toReal * v (φ y)
  map_add' _ _ := by ext; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma stepPMFLM_nonneg {X Y : Type*} [Fintype Y] (K : X → PMF Y) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (φ : Y → X) (v : X → ℝ) (hv : 0 ≤ v) : 0 ≤ stepPMFLM K γ φ v := fun _ ↦
  mul_nonneg hγ₀ (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hv (φ y)))

private lemma norm_stepPMFLM_le {X Y : Type*} [Fintype X] [Fintype Y] (K : X → PMF Y) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (φ : Y → X) (v : X → ℝ) : ‖stepPMFLM K γ φ v‖ ≤ γ * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg v))).mpr fun x ↦ by
    rw [Real.norm_eq_abs, stepPMFLM, LinearMap.coe_mk, AddHom.coe_mk, abs_mul, abs_of_nonneg hγ₀]
    have hsum : ∑ y : Y, |(K x y).toReal * v (φ y)| ≤ ∑ y : Y, (K x y).toReal * ‖v‖ :=
      Finset.sum_le_sum fun y _ ↦ by
        simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using mul_le_mul_of_nonneg_left
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm v _) ENNReal.toReal_nonneg
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (hsum.trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]))) hγ₀

private lemma exists_gaussSeidelLM_le_sub_mixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T T_hat : (ι → ℝ) → (ι → ℝ)} (order : List ι) (hord : ∀ i : ι, i ∈ order)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (α : ℝ) (u u' w : ι → ℝ) (hw : T_hat w = w)
    (hstep : ∀ (i : ι) (x x' : ι → ℝ), ∃ M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v) ∧ (∀ v : ι → ℝ, ‖M v‖ ≤ γ * ‖v‖) ∧
      M (x - (1 - α) • x' - α • w) i ≤ T x i - (1 - α) * T x' i - α * T_hat w i) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : ι → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧
      L (u - (1 - α) • u' - α • w) ≤
        gaussSeidelSweep T order u - (1 - α) • gaussSeidelSweep T order u' -
          α • gaussSeidelSweep T_hat order w := by
  have hfold : ∀ l : List ι, ∃ ops : List (ι × ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))), ops.map Prod.fst = l ∧
      (∀ p ∈ ops, (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ p.2 v) ∧ (∀ v : ι → ℝ, ‖p.2 v‖ ≤ γ * ‖v‖)) ∧
      gaussSeidelLM ops (u - (1 - α) • u' - α • w) ≤
        gaussSeidelSweep T l u - (1 - α) • gaussSeidelSweep T l u' - α • w := fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | append_singleton init i ih =>
      obtain ⟨ops, hmap, hops, hle⟩ := ih
      obtain ⟨M, hMnn, hMnorm, hMle⟩ :=
        hstep i (gaussSeidelSweep T init u) (gaussSeidelSweep T init u')
      have hMle' : M (gaussSeidelSweep T init u - (1 - α) • gaussSeidelSweep T init u' - α • w) i ≤
          T (gaussSeidelSweep T init u) i - (1 - α) * T (gaussSeidelSweep T init u') i -
            α * w i := by
        simpa only [congr_fun hw i] using hMle
      refine ⟨ops ++ [(i, M)], by simp [hmap], fun p hp ↦ (List.mem_append.mp hp).elim (hops p)
        fun h ↦ by simp only [List.mem_singleton] at h; subst h; exact ⟨hMnn, hMnorm⟩, ?_⟩
      rw [gaussSeidelSweep_snoc, gaussSeidelSweep_snoc, gaussSeidelLM_snoc, LinearMap.comp_apply]
      exact le_gaussSeidelStep_aff_sub hMnn α hle hMle'
  obtain ⟨ops, hmap, hops, hle⟩ := hfold order
  have hcov : ∀ i : ι, ∃ M, (i, M) ∈ ops := fun i ↦ by
    obtain ⟨p, hp, hpi⟩ := List.mem_map.mp (hmap.symm ▸ hord i)
    exact ⟨p.2, hpi ▸ hp⟩
  refine ⟨gaussSeidelLM ops, gaussSeidelLM_nonneg fun p hp ↦ (hops p hp).1,
    norm_gaussSeidelLM_le hγ₀ hγ₁ (fun p hp ↦ (hops p hp).2) hcov, ?_⟩
  simpa only [gaussSeidelSweep_eq_self order hw] using hle

private lemma ancVI_negOp {ι : Type*} (T : (ι → ℝ) → (ι → ℝ)) (γ : ℝ) (U₀ : ι → ℝ) (k : ℕ) :
    ancVI (fun v ↦ -T (-v)) γ (-U₀) k = -ancVI T γ U₀ k := by
  induction k with
  | zero => simp [ancVI_zero]
  | succ m ih =>
    rw [ancVI_succ, ancVI_succ, ih, neg_neg]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring

private lemma gs_ancVI_upper_abstract {ι : Type*} [Fintype ι]
    (T T_ref : (ι → ℝ) → (ι → ℝ)) (γ : ℝ) (U₀ U_ref : ι → ℝ) (hfix : T_ref U_ref = U_ref)
    (hH1 : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ u u' : ι → ℝ,
      ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
        (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ L v) ∧ (∀ v : ι → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧
        T u - (1 - α) • T u' - α • T_ref U_ref ≤ L (u - (1 - α) • u' - α • U_ref)) :
    ∃ L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ l (v : ι → ℝ), 0 ≤ v → 0 ≤ L l v) ∧
      (∀ l (v : ι → ℝ), ‖L l v‖ ≤ γ * ‖v‖) ∧
      ∀ k : ℕ,
        T (ancVI T γ U₀ k) - ancVI T γ U₀ k ≤
          (∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k (U₀ - U_ref)) -
            ancBeta γ k • (U₀ - U_ref) +
            ancProd γ 1 k • revCompLM L 0 k (U₀ - U_ref) := by
  let U := ancVI T γ U₀
  let uPrev : ℕ → (ι → ℝ) | 0 => U₀ | m + 1 => U m
  let ex (l : ℕ) := hH1 (ancBeta γ l) (ancBeta_pos γ l).le (ancBeta_le_one γ l) (U l) (uPrev l)
  let L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := fun l ↦ (ex l).choose
  have hLnn : ∀ l (v : ι → ℝ), 0 ≤ v → 0 ≤ L l v := fun l ↦ (ex l).choose_spec.1
  have hLnorm : ∀ l (v : ι → ℝ), ‖L l v‖ ≤ γ * ‖v‖ := fun l ↦ (ex l).choose_spec.2.1
  have hLle : ∀ l, T (U l) - (1 - ancBeta γ l) • T (uPrev l) - ancBeta γ l • T_ref U_ref ≤
      L l (U l - (1 - ancBeta γ l) • uPrev l - ancBeta γ l • U_ref) := fun l ↦
    (ex l).choose_spec.2.2
  refine ⟨L, hLnn, hLnorm, fun k ↦ ?_⟩
  let d : ι → ℝ := U₀ - U_ref
  induction k with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ancBeta_zero, ancProd_of_lt (by omega),
      revCompLM_zero_zero, zero_sub, one_smul, one_smul]
    have h0 := hLle 0
    dsimp only [U, uPrev] at h0 ⊢
    rw [ancVI_zero]
    simp only [ancVI_zero, ancBeta_zero, sub_self, zero_smul, sub_zero, one_smul, hfix] at h0
    intro j
    have hj := h0 j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hj ⊢
    linarith
  | succ m ih =>
    let β := ancBeta γ (m + 1)
    have hstep := hLle (m + 1)
    have harg : U (m + 1) - (1 - β) • U m - β • U_ref = β • d + (1 - β) • (T (U m) - U m) := by
      change ancVI T γ U₀ (m + 1) - (1 - β) • U m - β • U_ref = _
      rw [ancVI_succ]
      dsimp only [β, U, d]
      simp only [smul_sub]
      abel
    change T (U (m + 1)) - (1 - β) • T (U m) - β • T_ref U_ref ≤
      L (m + 1) (U (m + 1) - (1 - β) • U m - β • U_ref) at hstep
    rw [harg, map_add, map_smul, map_smul] at hstep
    have hmono : L (m + 1) (T (U m) - U m) ≤
        L (m + 1) ((∑ i ∈ Finset.Icc 1 m,
          (ancCoeff γ i * ancProd γ (i + 1) m) • revCompLM L i m d) -
            ancBeta γ m • d + ancProd γ 1 m • revCompLM L 0 m d) :=
      linearMap_mono_nonneg (L (m + 1)) (hLnn (m + 1)) ih
    have h1b : 0 ≤ 1 - β := one_sub_ancBeta_nonneg γ (m + 1)
    have htri : (1 - β) • L (m + 1) ((∑ i ∈ Finset.Icc 1 m,
        (ancCoeff γ i * ancProd γ (i + 1) m) • revCompLM L i m d) -
          ancBeta γ m • d + ancProd γ 1 m • revCompLM L 0 m d) =
        (∑ i ∈ Finset.Icc 1 m,
          (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L i (m + 1) d) -
          ((1 - β) * ancBeta γ m) • L (m + 1) d +
          ancProd γ 1 (m + 1) • revCompLM L 0 (m + 1) d := by
      rw [map_add, map_sub, map_sum, map_smul, map_smul, smul_add, smul_sub, Finset.smul_sum,
        smul_smul, smul_smul, ← ancProd_succ γ (by omega), ← LinearMap.comp_apply,
        ← revCompLM_succ L (Nat.zero_le (m + 1))]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [map_smul, smul_smul, ← LinearMap.comp_apply,
        ← revCompLM_succ L (Nat.le_trans hi.2 (Nat.le_succ m))]
      congr 1
      rw [ancProd_succ γ (by omega)]
      change (1 - β) * (ancCoeff γ i * ancProd γ (i + 1) m) =
        ancCoeff γ i * ((1 - β) * ancProd γ (i + 1) m)
      ring
    have hsplit : ∑ i ∈ Finset.Icc 1 (m + 1),
        (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L i (m + 1) d =
        (∑ i ∈ Finset.Icc 1 m,
          (ancCoeff γ i * ancProd γ (i + 1) (m + 1)) • revCompLM L i (m + 1) d) +
          (β • L (m + 1) d - ((1 - β) * ancBeta γ m) • L (m + 1) d) := by
      rw [Finset.sum_Icc_succ_top (by omega), ancProd_of_lt (by omega), mul_one, revCompLM_self,
        ancCoeff_def, Nat.add_sub_cancel, sub_smul, mul_comm (ancBeta γ m) (1 - ancBeta γ (m + 1))]
    have hid : T (U (m + 1)) - U (m + 1) =
        (T (U (m + 1)) - (1 - β) • T (U m) - β • T_ref U_ref) - β • d := by
      have hu : U (m + 1) = β • U₀ + (1 - β) • T (U m) := ancVI_succ T γ U₀ m
      rw [hfix]
      dsimp only [β, d]
      conv_lhs => rhs; rw [hu]
      simp only [smul_sub]
      abel
    intro j
    have hj1 := hstep j
    have hj2 := mul_le_mul_of_nonneg_left (hmono j) h1b
    have hj3 := congr_fun htri j
    have hj4 := congr_fun hsplit j
    have hj5 := congr_fun hid j
    dsimp only [β, U, d] at hj1 hj2 hj3 hj4 hj5
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj1 hj2 hj3 hj4 hj5 ⊢
    linarith

private lemma gs_ancVI_sandwich_abstract {ι : Type*} [Fintype ι]
    (T T_hat : (ι → ℝ) → (ι → ℝ)) (γ : ℝ) (U₀ U_star U_hat_star : ι → ℝ)
    (hfix : T U_star = U_star) (hfix_hat : T_hat U_hat_star = U_hat_star)
    (hH1 : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ u u' : ι → ℝ,
      ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
        (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ L v) ∧ (∀ v : ι → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧
        T u - (1 - α) • T u' - α • T U_star ≤ L (u - (1 - α) • u' - α • U_star))
    (hH2 : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ u u' : ι → ℝ,
      ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
        (∀ v : ι → ℝ, 0 ≤ v → 0 ≤ L v) ∧ (∀ v : ι → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧
        L (u - (1 - α) • u' - α • U_hat_star) ≤ T u - (1 - α) • T u' - α • T_hat U_hat_star) :
    let U := ancVI T γ U₀
    ∃ L Lhat : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ l (v : ι → ℝ), 0 ≤ v → 0 ≤ L l v) ∧ (∀ l (v : ι → ℝ), ‖L l v‖ ≤ γ * ‖v‖) ∧
      (∀ l (v : ι → ℝ), 0 ≤ v → 0 ≤ Lhat l v) ∧ (∀ l (v : ι → ℝ), ‖Lhat l v‖ ≤ γ * ‖v‖) ∧
      (∀ k : ℕ,
        T (U k) - U k ≤
          (∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k (U₀ - U_star)) -
            ancBeta γ k • (U₀ - U_star) +
            ancProd γ 1 k • revCompLM L 0 k (U₀ - U_star)) ∧
      (∀ k : ℕ,
        (∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM Lhat i k (U₀ - U_hat_star)) -
            ancBeta γ k • (U₀ - U_hat_star) +
            ancProd γ 1 k • revCompLM Lhat 0 k (U₀ - U_hat_star) ≤
          T (U k) - U k) := by
  intro U
  obtain ⟨L, hLnn, hLnorm, hLle⟩ := gs_ancVI_upper_abstract T T γ U₀ U_star hfix hH1
  let T_neg : (ι → ℝ) → (ι → ℝ) := fun v ↦ -T (-v)
  let T_hat_neg : (ι → ℝ) → (ι → ℝ) := fun v ↦ -T_hat (-v)
  have hfix_neg : T_hat_neg (-U_hat_star) = -U_hat_star := by
    dsimp only [T_hat_neg]
    rw [neg_neg, hfix_hat]
  obtain ⟨Lhat, hLhnn, hLhnorm, hLhge⟩ :=
    gs_ancVI_upper_abstract T_neg T_hat_neg γ (-U₀) (-U_hat_star) hfix_neg
      fun α hα₀ hα₁ u u' ↦ by
        obtain ⟨Lhat, hnn, hnorm, hle⟩ := hH2 α hα₀ hα₁ (-u) (-u')
        refine ⟨Lhat, hnn, hnorm, fun i ↦ ?_⟩
        have hi := hle i
        have hneg_arg : -u - (1 - α) • (-u') - α • U_hat_star =
            -(u - (1 - α) • u' - α • (-U_hat_star)) := by ext j; simp; ring
        rw [hneg_arg, map_neg, Pi.neg_apply] at hi
        simp only [T_neg, T_hat_neg, neg_neg, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
          smul_eq_mul] at hi ⊢
        linarith
  refine ⟨L, Lhat, hLnn, hLnorm, hLhnn, hLhnorm, hLle, fun k i ↦ ?_⟩
  have hk := hLhge k i
  have hneg_d : -U₀ - (-U_hat_star) = -(U₀ - U_hat_star) := by ext j; simp; ring
  have hanc : ancVI T_neg γ (-U₀) k = -U k := ancVI_negOp T γ U₀ k
  rw [hneg_d, hanc] at hk
  simp only [T_neg, neg_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, map_neg, mul_neg, Finset.sum_neg_distrib] at hk ⊢
  linarith

private lemma lem_Inital_cond_2_abstract {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) → (ι → ℝ)) {γ : ℝ} {hγ₀ : 0 ≤ γ}
    (hTmono : Monotone T) (hTc : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T)
    {U_star U_hat_star : ι → ℝ} (hfp : hTc.fixedPoint T = U_star) (hfix : T U_star = U_star)
    (hanti_le : U_hat_star ≤ U_star) (U₀ : ι → ℝ) :
    let U := ancVI T γ U₀
    (U₀ ≤ T U₀ →
      (∀ k, 1 ≤ k →
        U (k - 1) ≤ U k ∧ U k ≤ T (U (k - 1)) ∧ T (U (k - 1)) ≤ T (U k) ∧ T (U k) ≤ U_star) ∧
      (∀ k, U₀ ≤ U k ∧ U k ≤ T (U k) ∧ T (U k) ≤ U_star ∧ U k ≤ U_star)) ∧
    (T U₀ ≤ U₀ →
      (∀ k, 1 ≤ k →
        U k ≤ U (k - 1) ∧ T (U (k - 1)) ≤ U k ∧ T (U k) ≤ T (U (k - 1)) ∧ U_star ≤ T (U k)) ∧
      (∀ k, U k ≤ U₀ ∧ T (U k) ≤ U k ∧ U_star ≤ T (U k) ∧ U_star ≤ U k ∧
        U_hat_star ≤ U₀)) := by
  intro U
  refine ⟨fun hup ↦ ?_, fun hdown ↦ ?_⟩
  · have hchain := ancVI_monotone_chain_up (fun (f : ι → ℝ) i ↦ f i)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) T (fun _ _ h i ↦ hTmono h i) γ hup
    have h0_le : U₀ ≤ U_star := hfp ▸ le_fixedPoint_of_le_pi hTmono hTc hup
    have hinv := ancVI_le_fixedPoint_of_le (fun (f : ι → ℝ) i ↦ f i)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) T (fun _ _ h i ↦ hTmono h i) γ hfix h0_le
    refine ⟨fun k hk ↦ ⟨fun i ↦ (hchain.1 k hk i).1, fun i ↦ (hchain.1 k hk i).2.1,
        fun i ↦ (hchain.1 k hk i).2.2, hinv.1 k⟩,
      fun k ↦ ⟨hchain.2.1 k, hchain.2.2 k, hinv.1 k, hinv.2 k⟩⟩
  · have hchain := ancVI_monotone_chain_down (fun (f : ι → ℝ) i ↦ f i)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) T (fun _ _ h i ↦ hTmono h i) γ hdown
    have hle_0 : U_star ≤ U₀ := hfp ▸ fixedPoint_le_of_pi_le hTmono hTc hdown
    have hinv := fixedPoint_le_ancVI_of_ge (fun (f : ι → ℝ) i ↦ f i)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) T (fun _ _ h i ↦ hTmono h i) γ hfix hle_0
    exact ⟨fun k hk ↦ ⟨fun i ↦ (hchain.1 k hk i).1, fun i ↦ (hchain.1 k hk i).2.1,
        fun i ↦ (hchain.1 k hk i).2.2, hinv.1 k⟩,
      fun k ↦ ⟨hchain.2.1 k, hchain.2.2 k, hinv.1 k, hinv.2 k, hanti_le.trans hle_0⟩⟩

private def ancGSPrefix {ι : Type*} (L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (γ : ℝ)
    (d : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d) -
    ancBeta γ k • d

private def ancGSTail {ι : Type*} (L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (γ : ℝ)
    (d : ι → ℝ) (k : ℕ) : ι → ℝ :=
  ancProd γ 1 k • revCompLM L 0 k d

private lemma norm_ancGSPrefix_le {ι : Type*} [Fintype ι]
    (L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hL : ∀ l (v : ι → ℝ), ‖L l v‖ ≤ γ * ‖v‖) (d : ι → ℝ) (k : ℕ) :
    ‖ancGSPrefix L γ d k‖ ≤ rateCoeff₂ γ k * ‖d‖ := by
  have hsum :
      ‖∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d‖ ≤
        (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by
    calc ‖∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d‖
        ≤ ∑ i ∈ Finset.Icc 1 k,
            ‖(ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Icc 1 k,
            (|ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ancProd_nonneg γ (i + 1) k)]
          have hrev := norm_revCompLM_apply_le L hγ₀.le (fun l _ v ↦ hL l v) (i := i) (k := k) d
          rw [show k + 1 - i = k - i + 1 by omega] at hrev
          calc (|ancCoeff γ i| * ancProd γ (i + 1) k) * ‖revCompLM L i k d‖
              ≤ (|ancCoeff γ i| * ancProd γ (i + 1) k) * (γ ^ (k - i + 1) * ‖d‖) :=
                mul_le_mul_of_nonneg_left hrev
                  (mul_nonneg (abs_nonneg _) (ancProd_nonneg γ (i + 1) k))
            _ = (|ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ := by ring
      _ = (∑ i ∈ Finset.Icc 1 k,
            |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ :=
          (Finset.sum_mul _ _ _).symm
  have hbeta : ‖ancBeta γ k • d‖ = ancBeta γ k * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ancBeta_pos γ k).le]
  calc ‖ancGSPrefix L γ d k‖
      ≤ ‖∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k d‖ +
          ‖ancBeta γ k • d‖ := norm_sub_le _ _
    _ ≤ (∑ i ∈ Finset.Icc 1 k,
          |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖d‖ +
          ancBeta γ k * ‖d‖ := add_le_add hsum hbeta.le
    _ = rateCoeff₂ γ k * ‖d‖ := by rw [← add_mul, rateCoeff₂_eq_sum hγ₀ hγ₁ k]

private lemma norm_ancGSTail_le {ι : Type*} [Fintype ι]
    (L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {γ : ℝ} (hγ₀ : 0 < γ)
    (hL : ∀ l (v : ι → ℝ), ‖L l v‖ ≤ γ * ‖v‖) (d : ι → ℝ) (k : ℕ) :
    ‖ancGSTail L γ d k‖ ≤ (γ ^ (k + 1) * ancProd γ 1 k) * ‖d‖ := by
  rw [ancGSTail, norm_smul, Real.norm_of_nonneg (ancProd_nonneg γ 1 k)]
  have hrev := norm_revCompLM_apply_le L hγ₀.le (fun l _ v ↦ hL l v) (i := 0) (k := k) d
  rw [Nat.sub_zero] at hrev
  calc ancProd γ 1 k * ‖revCompLM L 0 k d‖
      ≤ ancProd γ 1 k * (γ ^ (k + 1) * ‖d‖) :=
        mul_le_mul_of_nonneg_left hrev (ancProd_nonneg γ 1 k)
    _ = (γ ^ (k + 1) * ancProd γ 1 k) * ‖d‖ := by ring

private lemma norm_ancGSPrefix_add_ancGSTail_le {ι : Type*} [Fintype ι]
    (L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hL : ∀ l (v : ι → ℝ), ‖L l v‖ ≤ γ * ‖v‖) (d : ι → ℝ) (k : ℕ) :
    ‖ancGSPrefix L γ d k + ancGSTail L γ d k‖ ≤ rateCoeff₁ γ k * ‖d‖ := by
  calc ‖ancGSPrefix L γ d k + ancGSTail L γ d k‖
      ≤ ‖ancGSPrefix L γ d k‖ + ‖ancGSTail L γ d k‖ := norm_add_le _ _
    _ ≤ rateCoeff₂ γ k * ‖d‖ + (γ ^ (k + 1) * ancProd γ 1 k) * ‖d‖ :=
        add_le_add (norm_ancGSPrefix_le L hγ₀ hγ₁ hL d k) (norm_ancGSTail_le L hγ₀ hL d k)
    _ = rateCoeff₁ γ k * ‖d‖ := by
        rw [← add_mul, ← rateCoeff₂_eq_sum hγ₀ hγ₁ k, rateCoeff₁_eq_sum hγ₀ hγ₁ k]

private lemma gs_ancVI_rate1_abstract {ι : Type*} [Fintype ι]
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {L Lhat : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))}
    (hLnorm : ∀ l (v : ι → ℝ), ‖L l v‖ ≤ γ * ‖v‖)
    (hLhnorm : ∀ l (v : ι → ℝ), ‖Lhat l v‖ ≤ γ * ‖v‖)
    {res d₁ d₂ : ι → ℝ} {k : ℕ}
    (hup : res ≤ ancGSPrefix L γ d₁ k + ancGSTail L γ d₁ k)
    (hlow : ancGSPrefix Lhat γ d₂ k + ancGSTail Lhat γ d₂ k ≤ res) :
    ‖res‖ ≤ rateCoeff₁ γ k * max ‖d₁‖ ‖d₂‖ := by
  have hnorm := pi_norm_le_max_of_le_of_le hlow hup
  have hB1 := norm_ancGSPrefix_add_ancGSTail_le L hγ₀ hγ₁ hLnorm d₁ k
  have hB2 := norm_ancGSPrefix_add_ancGSTail_le Lhat hγ₀ hγ₁ hLhnorm d₂ k
  calc ‖res‖
      ≤ max (rateCoeff₁ γ k * ‖d₂‖) (rateCoeff₁ γ k * ‖d₁‖) := hnorm.trans (max_le_max hB2 hB1)
    _ = rateCoeff₁ γ k * max ‖d₂‖ ‖d₁‖ :=
        (mul_max_of_nonneg _ _ (rateCoeff₁_nonneg hγ₀.le hγ₁ k)).symm
    _ = rateCoeff₁ γ k * max ‖d₁‖ ‖d₂‖ := by rw [max_comm]

private lemma gs_ancVI_rate2_up_abstract {ι : Type*} [Fintype ι]
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {L : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))}
    (hLnn : ∀ l (v : ι → ℝ), 0 ≤ v → 0 ≤ L l v) (hLnorm : ∀ l (v : ι → ℝ), ‖L l v‖ ≤ γ * ‖v‖)
    {res d : ι → ℝ} {k : ℕ} (hnn : 0 ≤ res) (hd : d ≤ 0)
    (hup : res ≤ ancGSPrefix L γ d k + ancGSTail L γ d k) :
    ‖res‖ ≤ rateCoeff₂ γ k * ‖d‖ := by
  have htail : ancGSTail L γ d k ≤ 0 := fun i ↦
    mul_nonpos_of_nonneg_of_nonpos (ancProd_nonneg γ 1 k) (revCompLM_nonpos L hLnn 0 k d hd i)
  have hle : res ≤ ancGSPrefix L γ d k := fun i ↦ by
    have hi := hup i
    have ht := htail i
    rw [Pi.add_apply] at hi
    rw [Pi.zero_apply] at ht
    linarith
  exact (pi_norm_le_of_nonneg_le hnn hle).trans (norm_ancGSPrefix_le L hγ₀ hγ₁ hLnorm d k)

private lemma gs_ancVI_rate2_down_abstract {ι : Type*} [Fintype ι]
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {Lhat : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))}
    (hLhnn : ∀ l (v : ι → ℝ), 0 ≤ v → 0 ≤ Lhat l v)
    (hLhnorm : ∀ l (v : ι → ℝ), ‖Lhat l v‖ ≤ γ * ‖v‖)
    {res d : ι → ℝ} {k : ℕ} (hnp : res ≤ 0) (hd : 0 ≤ d)
    (hlow : ancGSPrefix Lhat γ d k + ancGSTail Lhat γ d k ≤ res) :
    ‖res‖ ≤ rateCoeff₂ γ k * ‖d‖ := by
  have htail : 0 ≤ ancGSTail Lhat γ d k := fun i ↦
    mul_nonneg (ancProd_nonneg γ 1 k) (revCompLM_nonneg Lhat hLhnn 0 k d hd i)
  have hge : ancGSPrefix Lhat γ d k ≤ res := fun i ↦ by
    have hi := hlow i
    have ht := htail i
    rw [Pi.add_apply] at hi
    rw [Pi.zero_apply] at ht
    linarith
  exact (pi_norm_le_of_le_nonpos hnp hge).trans (norm_ancGSPrefix_le Lhat hγ₀ hγ₁ hLhnorm d k)

/-! ### Section 1: Classical Gauss--Seidel Contraction & Fixed-Point Theorems (`Fact lem::GS`) -/

/-- `Fact lem::GS` (`AnchoredVI.tex:699–701`, Puterman Theorem 6.3.4), $V$-space optimality:
for $0 \le \gamma < 1$, `gaussSeidelSweep (optBellmanOp P r γ) order` is a $\gamma$-contraction
with the same unique fixed point `optValue P r hγ₀ hγ₁` as `optBellmanOp P r γ`. -/
theorem fact_GS_opt_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (gaussSeidelSweep (optBellmanOp P r γ) order) ∧
      (∀ u v : S → ℝ, ‖gaussSeidelSweep (optBellmanOp P r γ) order u -
          gaussSeidelSweep (optBellmanOp P r γ) order v‖ ≤ γ * ‖u - v‖) ∧
      (contractingWith_gaussSeidelSweep hγ₀ hγ₁ (norm_optBellmanOp_sub_le P r hγ₀)
        order hord).fixedPoint (gaussSeidelSweep (optBellmanOp P r γ) order) =
        optValue P r hγ₀ hγ₁ ∧
      (∀ v : S → ℝ, gaussSeidelSweep (optBellmanOp P r γ) order v = v ↔
        v = optValue P r hγ₀ hγ₁) := by
  refine ⟨contractingWith_gaussSeidelSweep hγ₀ hγ₁ (norm_optBellmanOp_sub_le P r hγ₀) order hord,
    norm_gaussSeidelSweep_sub_le hγ₀ hγ₁.le (norm_optBellmanOp_sub_le P r hγ₀) order hord,
    gaussSeidelSweep_optBellmanOp_fixedPoint_eq P r hγ₀ hγ₁ order hord, fun v ↦ ?_⟩
  rw [gaussSeidelSweep_fixedPoint_iff hγ₀ hγ₁ (norm_optBellmanOp_sub_le P r hγ₀) order hord]
  exact ⟨fun h ↦ optValue_unique P r hγ₀ hγ₁ h, fun h ↦ h ▸ optBellmanOp_optValue P r hγ₀ hγ₁⟩

/-- `Fact lem::GS` (`AnchoredVI.tex:1793–1795`, Bertsekas Proposition 1.3.2), $V$-space
anti-optimality: for $0 \le \gamma < 1$, `gaussSeidelSweep (antiOptBellmanOp P r γ) order` is a
$\gamma$-contraction with fixed point `antiOptValue P r hγ₀ hγ₁`. -/
theorem fact_GS_antiOpt_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (gaussSeidelSweep (antiOptBellmanOp P r γ) order) ∧
      (∀ u v : S → ℝ, ‖gaussSeidelSweep (antiOptBellmanOp P r γ) order u -
          gaussSeidelSweep (antiOptBellmanOp P r γ) order v‖ ≤ γ * ‖u - v‖) ∧
      (contractingWith_gaussSeidelSweep hγ₀ hγ₁ (norm_antiOptBellmanOp_sub_le P r hγ₀)
        order hord).fixedPoint (gaussSeidelSweep (antiOptBellmanOp P r γ) order) =
        antiOptValue P r hγ₀ hγ₁ ∧
      (∀ v : S → ℝ, gaussSeidelSweep (antiOptBellmanOp P r γ) order v = v ↔
        v = antiOptValue P r hγ₀ hγ₁) := by
  refine ⟨contractingWith_gaussSeidelSweep hγ₀ hγ₁
      (norm_antiOptBellmanOp_sub_le P r hγ₀) order hord,
    norm_gaussSeidelSweep_sub_le hγ₀ hγ₁.le (norm_antiOptBellmanOp_sub_le P r hγ₀) order hord,
    gaussSeidelSweep_antiOptBellmanOp_fixedPoint_eq P r hγ₀ hγ₁ order hord, fun v ↦ ?_⟩
  rw [gaussSeidelSweep_fixedPoint_iff hγ₀ hγ₁ (norm_antiOptBellmanOp_sub_le P r hγ₀) order hord]
  exact ⟨fun h ↦ antiOptValue_unique P r hγ₀ hγ₁ h,
    fun h ↦ h ▸ antiOptBellmanOp_antiOptValue P r hγ₀ hγ₁⟩

/-- `Fact lem::GS` (`AnchoredVI.tex:699–701`), $Q$-space optimality:
`gaussSeidelSweep (optQBellmanOp P r γ) order` is a $\gamma$-contraction with fixed point
`optQValue P r hγ₀ hγ₁`. -/
theorem fact_GS_opt_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (gaussSeidelSweep (optQBellmanOp P r γ) order) ∧
      (∀ u v : S × A → ℝ, ‖gaussSeidelSweep (optQBellmanOp P r γ) order u -
          gaussSeidelSweep (optQBellmanOp P r γ) order v‖ ≤ γ * ‖u - v‖) ∧
      (contractingWith_gaussSeidelSweep hγ₀ hγ₁ (norm_optQBellmanOp_sub_le P r hγ₀)
        order hord).fixedPoint (gaussSeidelSweep (optQBellmanOp P r γ) order) =
        optQValue P r hγ₀ hγ₁ ∧
      (∀ Q : S × A → ℝ, gaussSeidelSweep (optQBellmanOp P r γ) order Q = Q ↔
        Q = optQValue P r hγ₀ hγ₁) := by
  refine ⟨contractingWith_gaussSeidelSweep hγ₀ hγ₁ (norm_optQBellmanOp_sub_le P r hγ₀) order hord,
    norm_gaussSeidelSweep_sub_le hγ₀ hγ₁.le (norm_optQBellmanOp_sub_le P r hγ₀) order hord,
    gaussSeidelSweep_optQBellmanOp_fixedPoint_eq P r hγ₀ hγ₁ order hord, fun Q ↦ ?_⟩
  rw [gaussSeidelSweep_fixedPoint_iff hγ₀ hγ₁ (norm_optQBellmanOp_sub_le P r hγ₀) order hord]
  exact ⟨fun h ↦ optQValue_unique P r hγ₀ hγ₁ h, fun h ↦ h ▸ optQBellmanOp_optQValue P r hγ₀ hγ₁⟩

/-- `Fact lem::GS` (`AnchoredVI.tex:1793–1795`), $Q$-space anti-optimality:
`gaussSeidelSweep (antiOptQBellmanOp P r γ) order` is a $\gamma$-contraction with fixed point
`antiOptQValue P r hγ₀ hγ₁`. -/
theorem fact_GS_antiOpt_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (gaussSeidelSweep (antiOptQBellmanOp P r γ) order) ∧
      (∀ u v : S × A → ℝ, ‖gaussSeidelSweep (antiOptQBellmanOp P r γ) order u -
          gaussSeidelSweep (antiOptQBellmanOp P r γ) order v‖ ≤ γ * ‖u - v‖) ∧
      (contractingWith_gaussSeidelSweep hγ₀ hγ₁ (norm_antiOptQBellmanOp_sub_le P r hγ₀)
        order hord).fixedPoint (gaussSeidelSweep (antiOptQBellmanOp P r γ) order) =
        antiOptQValue P r hγ₀ hγ₁ ∧
      (∀ Q : S × A → ℝ, gaussSeidelSweep (antiOptQBellmanOp P r γ) order Q = Q ↔
        Q = antiOptQValue P r hγ₀ hγ₁) := by
  refine ⟨contractingWith_gaussSeidelSweep hγ₀ hγ₁
      (norm_antiOptQBellmanOp_sub_le P r hγ₀) order hord,
    norm_gaussSeidelSweep_sub_le hγ₀ hγ₁.le (norm_antiOptQBellmanOp_sub_le P r hγ₀) order hord,
    gaussSeidelSweep_antiOptQBellmanOp_fixedPoint_eq P r hγ₀ hγ₁ order hord, fun Q ↦ ?_⟩
  rw [gaussSeidelSweep_fixedPoint_iff hγ₀ hγ₁ (norm_antiOptQBellmanOp_sub_le P r hγ₀) order hord]
  exact ⟨fun h ↦ antiOptQValue_unique P r hγ₀ hγ₁ h,
    fun h ↦ h ▸ antiOptQBellmanOp_antiOptQValue P r hγ₀ hγ₁⟩

/-- Canonical `Fin n` version of `fact_GS_opt_V` for `gaussSeidelFin (optBellmanOp P r γ)`. -/
theorem fact_GS_opt_V_fin {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (P : Fin n → A → PMF (Fin n)) (r : Fin n → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (gaussSeidelFin (optBellmanOp P r γ)) ∧
      (∀ u v : Fin n → ℝ, ‖gaussSeidelFin (optBellmanOp P r γ) u -
          gaussSeidelFin (optBellmanOp P r γ) v‖ ≤ γ * ‖u - v‖) ∧
      (contractingWith_gaussSeidelFin hγ₀ hγ₁
        (norm_optBellmanOp_sub_le P r hγ₀)).fixedPoint (gaussSeidelFin (optBellmanOp P r γ)) =
        optValue P r hγ₀ hγ₁ ∧
      (∀ v : Fin n → ℝ, gaussSeidelFin (optBellmanOp P r γ) v = v ↔
        v = optValue P r hγ₀ hγ₁) := by
  refine ⟨contractingWith_gaussSeidelFin hγ₀ hγ₁ (norm_optBellmanOp_sub_le P r hγ₀),
    norm_gaussSeidelFin_sub_le hγ₀ hγ₁.le (norm_optBellmanOp_sub_le P r hγ₀),
    optValue_def P r hγ₀ hγ₁ ▸ gaussSeidelFin_fixedPoint_eq hγ₀ hγ₁
      (norm_optBellmanOp_sub_le P r hγ₀) (contractingWith_optBellmanOp P r hγ₀ hγ₁), fun v ↦ ?_⟩
  rw [gaussSeidelFin_fixedPoint_iff hγ₀ hγ₁ (norm_optBellmanOp_sub_le P r hγ₀)]
  exact ⟨fun h ↦ optValue_unique P r hγ₀ hγ₁ h, fun h ↦ h ▸ optBellmanOp_optValue P r hγ₀ hγ₁⟩

/-- Canonical `Fin n` version of `fact_GS_antiOpt_V` for
`gaussSeidelFin (antiOptBellmanOp P r γ)`. -/
theorem fact_GS_antiOpt_V_fin {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (P : Fin n → A → PMF (Fin n)) (r : Fin n → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (gaussSeidelFin (antiOptBellmanOp P r γ)) ∧
      (∀ u v : Fin n → ℝ, ‖gaussSeidelFin (antiOptBellmanOp P r γ) u -
          gaussSeidelFin (antiOptBellmanOp P r γ) v‖ ≤ γ * ‖u - v‖) ∧
      (contractingWith_gaussSeidelFin hγ₀ hγ₁
        (norm_antiOptBellmanOp_sub_le P r hγ₀)).fixedPoint
          (gaussSeidelFin (antiOptBellmanOp P r γ)) = antiOptValue P r hγ₀ hγ₁ ∧
      (∀ v : Fin n → ℝ, gaussSeidelFin (antiOptBellmanOp P r γ) v = v ↔
        v = antiOptValue P r hγ₀ hγ₁) := by
  refine ⟨contractingWith_gaussSeidelFin hγ₀ hγ₁ (norm_antiOptBellmanOp_sub_le P r hγ₀),
    norm_gaussSeidelFin_sub_le hγ₀ hγ₁.le (norm_antiOptBellmanOp_sub_le P r hγ₀),
    antiOptValue_def P r hγ₀ hγ₁ ▸ gaussSeidelFin_fixedPoint_eq hγ₀ hγ₁
      (norm_antiOptBellmanOp_sub_le P r hγ₀) (contractingWith_antiOptBellmanOp P r hγ₀ hγ₁),
    fun v ↦ ?_⟩
  rw [gaussSeidelFin_fixedPoint_iff hγ₀ hγ₁ (norm_antiOptBellmanOp_sub_le P r hγ₀)]
  exact ⟨fun h ↦ antiOptValue_unique P r hγ₀ hγ₁ h,
    fun h ↦ h ▸ antiOptBellmanOp_antiOptValue P r hγ₀ hγ₁⟩

/-! ### Section 2: Gauss--Seidel Linear Comparison Lemmas (`H1`, `H2`) -/

/-- `lem::GS-Anc-VIC-H1` (`AnchoredVI.tex:1799–1842`), $V$-space: for $0 \le \gamma < 1$ and
$0 \le \alpha \le 1$, there exists a nonnegative $\gamma$-contractive linear operator `L` such
that `T_GS^* u - (1 - α) • T_GS^* u' - α • T_GS^* V^* ≤ L (u - (1 - α) • u' - α • V^*)`. -/
theorem lem_GS_Anc_VIC_H1_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (u u' : S → ℝ) :
    ∃ L : (S → ℝ) →ₗ[ℝ] (S → ℝ), (∀ v : S → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : S → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧
      gaussSeidelSweep (optBellmanOp P r γ) order u -
          (1 - α) • gaussSeidelSweep (optBellmanOp P r γ) order u' -
          α • gaussSeidelSweep (optBellmanOp P r γ) order (optValue P r hγ₀ hγ₁) ≤
        L (u - (1 - α) • u' - α • optValue P r hγ₀ hγ₁) := by
  simpa only [gaussSeidelSweep_eq_self order (optBellmanOp_optValue P r hγ₀ hγ₁)] using
    exists_gaussSeidelLM_sub_le_optBellmanOp P r hγ₀ hγ₁ order hord hα₀ hα₁ u u'

/-- `lem::GS-Anc-VIC-H1` (`AnchoredVI.tex:1799–1842`), $Q$-space: for $0 \le \gamma < 1$ and
$0 \le \alpha \le 1$, there exists a nonnegative $\gamma$-contractive linear operator `L` such
that `T_GS^* Q - (1 - α) • T_GS^* Q' - α • T_GS^* Q^* ≤ L (Q - (1 - α) • Q' - α • Q^*)`. -/
theorem lem_GS_Anc_VIC_H1_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (Q Q' : S × A → ℝ) :
    ∃ L : (S × A → ℝ) →ₗ[ℝ] (S × A → ℝ), (∀ v : S × A → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : S × A → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧
      gaussSeidelSweep (optQBellmanOp P r γ) order Q -
          (1 - α) • gaussSeidelSweep (optQBellmanOp P r γ) order Q' -
          α • gaussSeidelSweep (optQBellmanOp P r γ) order (optQValue P r hγ₀ hγ₁) ≤
        L (Q - (1 - α) • Q' - α • optQValue P r hγ₀ hγ₁) := by
  simpa only [gaussSeidelSweep_eq_self order (optQBellmanOp_optQValue P r hγ₀ hγ₁)] using
    exists_gaussSeidelLM_sub_le_optQBellmanOp P r hγ₀ hγ₁ order hord hα₀ hα₁ Q Q'

/-- `lem::GS-Anc-VIC-H2` (`AnchoredVI.tex:1804–1860`), $V$-space: for $0 \le \gamma < 1$ and
$0 \le \alpha \le 1$, there exists a nonnegative $\gamma$-contractive linear operator `Lhat` such
that `Lhat (u - (1 - α) • u' - α • hatV^*) ≤ T_GS^* u - (1 - α) • T_GS^* u' - α • hatT_GS^* hatV^*`.
Proved directly via `le_gaussSeidelStep_aff_sub` and `gaussSeidelLM`. -/
theorem lem_GS_Anc_VIC_H2_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (u u' : S → ℝ) :
    ∃ L : (S → ℝ) →ₗ[ℝ] (S → ℝ), (∀ v : S → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : S → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧
      L (u - (1 - α) • u' - α • antiOptValue P r hγ₀ hγ₁) ≤
        gaussSeidelSweep (optBellmanOp P r γ) order u -
          (1 - α) • gaussSeidelSweep (optBellmanOp P r γ) order u' -
          α • gaussSeidelSweep (antiOptBellmanOp P r γ) order (antiOptValue P r hγ₀ hγ₁) := by
  refine exists_gaussSeidelLM_le_sub_mixed order hord hγ₀ hγ₁.le α u u'
    (antiOptValue P r hγ₀ hγ₁) (antiOptBellmanOp_antiOptValue P r hγ₀ hγ₁) fun s x x' ↦ ?_
  let d := greedyPolicy P r γ x'
  let w := antiOptValue P r hγ₀ hγ₁
  refine ⟨stepPMFLM (fun s' ↦ P s' (d s')) γ id, stepPMFLM_nonneg _ hγ₀ id,
    norm_stepPMFLM_le _ hγ₀ id, ?_⟩
  have hid : stepPMFLM (fun s' ↦ P s' (d s')) γ id (x - (1 - α) • x' - α • w) s =
      bellmanActionVal P r γ x s (d s) - (1 - α) * bellmanActionVal P r γ x' s (d s) -
        α * bellmanActionVal P r γ w s (d s) := by
    simp only [stepPMFLM, LinearMap.coe_mk, AddHom.coe_mk, id_eq, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, bellmanActionVal_def]
    have hs : ∑ s' : S, (P s (d s) s').toReal * (x s' - (1 - α) * x' s' - α * w s') =
        (∑ s' : S, (P s (d s) s').toReal * x s') -
          (1 - α) * (∑ s' : S, (P s (d s) s').toReal * x' s') -
          α * (∑ s' : S, (P s (d s) s').toReal * w s') := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (1 - α), mul_left_comm _ α,
        ← Finset.mul_sum]
    rw [hs]
    ring
  have h1 : bellmanActionVal P r γ x s (d s) ≤ optBellmanOp P r γ x s :=
    bellmanActionVal_le_optBellmanOp P r γ x s (d s)
  have h2 : bellmanActionVal P r γ x' s (d s) = optBellmanOp P r γ x' s := by
    rw [optBellmanOp_apply, ← bellmanActionVal_greedyPolicy P r γ x' s]
  have h3 : antiOptBellmanOp P r γ w s ≤ bellmanActionVal P r γ w s (d s) :=
    antiOptBellmanOp_le_bellmanActionVal P r γ w s (d s)
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  rw [hid]
  nlinarith

/-- `lem::GS-Anc-VIC-H2` (`AnchoredVI.tex:1804–1869`), $Q$-space: for $0 \le \gamma < 1$ and
$0 \le \alpha \le 1$, there exists a nonnegative $\gamma$-contractive linear operator `Lhat` such
that `Lhat (Q - (1 - α) • Q' - α • hatQ^*) ≤ T_GS^* Q - (1 - α) • T_GS^* Q' - α • hatT_GS^* hatQ^*`.
Proved directly via `le_gaussSeidelStep_aff_sub` and `gaussSeidelLM`. -/
theorem lem_GS_Anc_VIC_H2_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (Q Q' : S × A → ℝ) :
    ∃ L : (S × A → ℝ) →ₗ[ℝ] (S × A → ℝ), (∀ v : S × A → ℝ, 0 ≤ v → 0 ≤ L v) ∧
      (∀ v : S × A → ℝ, ‖L v‖ ≤ γ * ‖v‖) ∧
      L (Q - (1 - α) • Q' - α • antiOptQValue P r hγ₀ hγ₁) ≤
        gaussSeidelSweep (optQBellmanOp P r γ) order Q -
          (1 - α) • gaussSeidelSweep (optQBellmanOp P r γ) order Q' -
          α • gaussSeidelSweep (antiOptQBellmanOp P r γ) order (antiOptQValue P r hγ₀ hγ₁) := by
  refine exists_gaussSeidelLM_le_sub_mixed order hord hγ₀ hγ₁.le α Q Q'
    (antiOptQValue P r hγ₀ hγ₁) (antiOptQBellmanOp_antiOptQValue P r hγ₀ hγ₁) fun sa x x' ↦ ?_
  let d := greedyDetQPolicy x'
  let w := antiOptQValue P r hγ₀ hγ₁
  refine ⟨stepPMFLM (fun p : S × A ↦ P p.1 p.2) γ (fun s' ↦ (s', d s')),
    stepPMFLM_nonneg _ hγ₀ _, norm_stepPMFLM_le _ hγ₀ _, ?_⟩
  have hid : stepPMFLM (fun p : S × A ↦ P p.1 p.2) γ (fun s' ↦ (s', d s'))
      (x - (1 - α) • x' - α • w) sa =
      policyQBellmanOp P r γ d x sa - (1 - α) * policyQBellmanOp P r γ d x' sa -
        α * policyQBellmanOp P r γ d w sa := by
    simp only [stepPMFLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, policyQBellmanOp_apply, bellmanActionVal_def]
    have hs : ∑ s' : S, (P sa.1 sa.2 s').toReal *
          (x (s', d s') - (1 - α) * x' (s', d s') - α * w (s', d s')) =
        (∑ s' : S, (P sa.1 sa.2 s').toReal * x (s', d s')) -
          (1 - α) * (∑ s' : S, (P sa.1 sa.2 s').toReal * x' (s', d s')) -
          α * (∑ s' : S, (P sa.1 sa.2 s').toReal * w (s', d s')) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (1 - α), mul_left_comm _ α,
        ← Finset.mul_sum]
    rw [hs]
    ring
  have h1 : policyQBellmanOp P r γ d x sa ≤ optQBellmanOp P r γ x sa :=
    policyQBellmanOp_le_optQBellmanOp P r hγ₀ d x sa
  have h2 : policyQBellmanOp P r γ d x' sa = optQBellmanOp P r γ x' sa := by
    rw [policyQBellmanOp_eq_optQBellmanOp_of_isGreedyDetQPolicy P r γ
      (isGreedyDetQPolicy_greedyDetQPolicy x')]
  have h3 : antiOptQBellmanOp P r γ w sa ≤ policyQBellmanOp P r γ d w sa :=
    antiOptQBellmanOp_le_policyQBellmanOp P r hγ₀ d w sa
  have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  rw [hid]
  nlinarith

/-! ### Section 3: Operator Sandwich (`lem::GS-Anc-VIC`) & Monotone Chain (`lem::Inital_cond_2`) -/

/-- `lem::GS-Anc-VIC` (`AnchoredVI.tex:1871–1933`), $V$-space: upper and lower operator-product
sandwich bounds on `T_GS^* (U k) - U k` for `U := ancVI T_GS^* γ V₀` with $0 < \gamma < 1$. -/
theorem lem_GS_Anc_VIC_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) (V₀ : S → ℝ) :
    let T := gaussSeidelSweep (optBellmanOp P r γ) order
    let U := ancVI T γ V₀
    let V_star := optValue P r hγ₀.le hγ₁
    let V_hat_star := antiOptValue P r hγ₀.le hγ₁
    ∃ L Lhat : ℕ → ((S → ℝ) →ₗ[ℝ] (S → ℝ)),
      (∀ l (v : S → ℝ), 0 ≤ v → 0 ≤ L l v) ∧ (∀ l (v : S → ℝ), ‖L l v‖ ≤ γ * ‖v‖) ∧
      (∀ l (v : S → ℝ), 0 ≤ v → 0 ≤ Lhat l v) ∧ (∀ l (v : S → ℝ), ‖Lhat l v‖ ≤ γ * ‖v‖) ∧
      (∀ k : ℕ,
        T (U k) - U k ≤
          (∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k (V₀ - V_star)) -
            ancBeta γ k • (V₀ - V_star) +
            ancProd γ 1 k • revCompLM L 0 k (V₀ - V_star)) ∧
      (∀ k : ℕ,
        (∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM Lhat i k (V₀ - V_hat_star)) -
            ancBeta γ k • (V₀ - V_hat_star) +
            ancProd γ 1 k • revCompLM Lhat 0 k (V₀ - V_hat_star) ≤
          T (U k) - U k) :=
  gs_ancVI_sandwich_abstract (gaussSeidelSweep (optBellmanOp P r γ) order)
    (gaussSeidelSweep (antiOptBellmanOp P r γ) order) γ V₀
    (optValue P r hγ₀.le hγ₁) (antiOptValue P r hγ₀.le hγ₁)
    (gaussSeidelSweep_eq_self order (optBellmanOp_optValue P r hγ₀.le hγ₁))
    (gaussSeidelSweep_eq_self order (antiOptBellmanOp_antiOptValue P r hγ₀.le hγ₁))
    (fun _ hα₀ hα₁ ↦ lem_GS_Anc_VIC_H1_V P r hγ₀.le hγ₁ order hord hα₀ hα₁)
    (fun _ hα₀ hα₁ ↦ lem_GS_Anc_VIC_H2_V P r hγ₀.le hγ₁ order hord hα₀ hα₁)

/-- `lem::GS-Anc-VIC` (`AnchoredVI.tex:1871–1933`), $Q$-space: upper and lower operator-product
sandwich bounds on `T_GS^* (U k) - U k` for `U := ancVI T_GS^* γ Q₀` with $0 < \gamma < 1$. -/
theorem lem_GS_Anc_VIC_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) (Q₀ : S × A → ℝ) :
    let T := gaussSeidelSweep (optQBellmanOp P r γ) order
    let U := ancVI T γ Q₀
    let Q_star := optQValue P r hγ₀.le hγ₁
    let Q_hat_star := antiOptQValue P r hγ₀.le hγ₁
    ∃ L Lhat : ℕ → ((S × A → ℝ) →ₗ[ℝ] (S × A → ℝ)),
      (∀ l (v : S × A → ℝ), 0 ≤ v → 0 ≤ L l v) ∧ (∀ l (v : S × A → ℝ), ‖L l v‖ ≤ γ * ‖v‖) ∧
      (∀ l (v : S × A → ℝ), 0 ≤ v → 0 ≤ Lhat l v) ∧
      (∀ l (v : S × A → ℝ), ‖Lhat l v‖ ≤ γ * ‖v‖) ∧
      (∀ k : ℕ,
        T (U k) - U k ≤
          (∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM L i k (Q₀ - Q_star)) -
            ancBeta γ k • (Q₀ - Q_star) +
            ancProd γ 1 k • revCompLM L 0 k (Q₀ - Q_star)) ∧
      (∀ k : ℕ,
        (∑ i ∈ Finset.Icc 1 k,
            (ancCoeff γ i * ancProd γ (i + 1) k) • revCompLM Lhat i k (Q₀ - Q_hat_star)) -
            ancBeta γ k • (Q₀ - Q_hat_star) +
            ancProd γ 1 k • revCompLM Lhat 0 k (Q₀ - Q_hat_star) ≤
          T (U k) - U k) :=
  gs_ancVI_sandwich_abstract (gaussSeidelSweep (optQBellmanOp P r γ) order)
    (gaussSeidelSweep (antiOptQBellmanOp P r γ) order) γ Q₀
    (optQValue P r hγ₀.le hγ₁) (antiOptQValue P r hγ₀.le hγ₁)
    (gaussSeidelSweep_eq_self order (optQBellmanOp_optQValue P r hγ₀.le hγ₁))
    (gaussSeidelSweep_eq_self order (antiOptQBellmanOp_antiOptQValue P r hγ₀.le hγ₁))
    (fun _ hα₀ hα₁ ↦ lem_GS_Anc_VIC_H1_Q P r hγ₀.le hγ₁ order hord hα₀ hα₁)
    (fun _ hα₀ hα₁ ↦ lem_GS_Anc_VIC_H2_Q P r hγ₀.le hγ₁ order hord hα₀ hα₁)

/-- `lem::Inital_cond_2` (`AnchoredVI.tex:1957–1962`), $V$-space: monotone initialization chains
for `ancVI (gaussSeidelSweep (optBellmanOp P r γ) order) γ V₀` when $0 \le \gamma < 1$. -/
theorem lem_Inital_cond_2_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) (V₀ : S → ℝ) :
    let T := gaussSeidelSweep (optBellmanOp P r γ) order
    let U := ancVI T γ V₀
    let V_star := optValue P r hγ₀ hγ₁
    (V₀ ≤ T V₀ →
      (∀ k, 1 ≤ k →
        U (k - 1) ≤ U k ∧ U k ≤ T (U (k - 1)) ∧ T (U (k - 1)) ≤ T (U k) ∧ T (U k) ≤ V_star) ∧
      (∀ k, V₀ ≤ U k ∧ U k ≤ T (U k) ∧ T (U k) ≤ V_star ∧ U k ≤ V_star)) ∧
    (T V₀ ≤ V₀ →
      (∀ k, 1 ≤ k →
        U k ≤ U (k - 1) ∧ T (U (k - 1)) ≤ U k ∧ T (U k) ≤ T (U (k - 1)) ∧ V_star ≤ T (U k)) ∧
      (∀ k, U k ≤ V₀ ∧ T (U k) ≤ U k ∧ V_star ≤ T (U k) ∧ V_star ≤ U k ∧
        antiOptValue P r hγ₀ hγ₁ ≤ V₀)) :=
  lem_Inital_cond_2_abstract (gaussSeidelSweep (optBellmanOp P r γ) order)
    (gaussSeidelSweep_mono (optBellmanOp_mono P r hγ₀) order)
    (contractingWith_gaussSeidelSweep hγ₀ hγ₁ (norm_optBellmanOp_sub_le P r hγ₀) order hord)
    (gaussSeidelSweep_optBellmanOp_fixedPoint_eq P r hγ₀ hγ₁ order hord)
    (gaussSeidelSweep_eq_self order (optBellmanOp_optValue P r hγ₀ hγ₁))
    (antiOptValue_le_optValue P r hγ₀ hγ₁) V₀

/-- `lem::Inital_cond_2` (`AnchoredVI.tex:1957–1962`), $Q$-space: monotone initialization chains
for `ancVI (gaussSeidelSweep (optQBellmanOp P r γ) order) γ Q₀` when $0 \le \gamma < 1$. -/
theorem lem_Inital_cond_2_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) (Q₀ : S × A → ℝ) :
    let T := gaussSeidelSweep (optQBellmanOp P r γ) order
    let U := ancVI T γ Q₀
    let Q_star := optQValue P r hγ₀ hγ₁
    (Q₀ ≤ T Q₀ →
      (∀ k, 1 ≤ k →
        U (k - 1) ≤ U k ∧ U k ≤ T (U (k - 1)) ∧ T (U (k - 1)) ≤ T (U k) ∧ T (U k) ≤ Q_star) ∧
      (∀ k, Q₀ ≤ U k ∧ U k ≤ T (U k) ∧ T (U k) ≤ Q_star ∧ U k ≤ Q_star)) ∧
    (T Q₀ ≤ Q₀ →
      (∀ k, 1 ≤ k →
        U k ≤ U (k - 1) ∧ T (U (k - 1)) ≤ U k ∧ T (U k) ≤ T (U (k - 1)) ∧ Q_star ≤ T (U k)) ∧
      (∀ k, U k ≤ Q₀ ∧ T (U k) ≤ U k ∧ Q_star ≤ T (U k) ∧ Q_star ≤ U k ∧
        antiOptQValue P r hγ₀ hγ₁ ≤ Q₀)) :=
  lem_Inital_cond_2_abstract (gaussSeidelSweep (optQBellmanOp P r γ) order)
    (gaussSeidelSweep_mono (optQBellmanOp_mono P r hγ₀) order)
    (contractingWith_gaussSeidelSweep hγ₀ hγ₁ (norm_optQBellmanOp_sub_le P r hγ₀) order hord)
    (gaussSeidelSweep_optQBellmanOp_fixedPoint_eq P r hγ₀ hγ₁ order hord)
    (gaussSeidelSweep_eq_self order (optQBellmanOp_optQValue P r hγ₀ hγ₁))
    (antiOptQValue_le_optQValue P r hγ₀ hγ₁) Q₀

/-! ### Section 4: `thm::GS-Anc-VI`, Distance Bounds, and `Fin n` Variants -/

/-- `thm::GS-Anc-VI` (`AnchoredVI.tex:710–719`, `1935–1954`), $V$-space general rate:
for $0 < \gamma < 1$, the Gauss--Seidel `Anc-VI` Bellman residual satisfies
`‖T_GS^* (U k) - U k‖ ≤ rateCoeff₁ γ k * max ‖V₀ - V^*‖ ‖V₀ - hatV^*‖`. -/
theorem thm_GS_Anc_VI_rate1_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) (V₀ : S → ℝ) (k : ℕ) :
    ‖gaussSeidelSweep (optBellmanOp P r γ) order
        (ancVI (gaussSeidelSweep (optBellmanOp P r γ) order) γ V₀ k) -
        ancVI (gaussSeidelSweep (optBellmanOp P r γ) order) γ V₀ k‖ ≤
      rateCoeff₁ γ k *
        max ‖V₀ - optValue P r hγ₀.le hγ₁‖ ‖V₀ - antiOptValue P r hγ₀.le hγ₁‖ := by
  obtain ⟨_, _, _, hLnorm, _, hLhnorm, hup, hlow⟩ :=
    lem_GS_Anc_VIC_V P r hγ₀ hγ₁ order hord V₀
  exact gs_ancVI_rate1_abstract hγ₀ hγ₁ hLnorm hLhnorm (hup k) (hlow k)

/-- `thm::GS-Anc-VI` (`AnchoredVI.tex:720–727`, `1966–1974`), $V$-space monotone-up rate:
if `V₀ ≤ T_GS^* V₀`, then `‖T_GS^* (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖V₀ - V^*‖`. -/
theorem thm_GS_Anc_VI_rate2_up_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) {V₀ : S → ℝ}
    (hinit : V₀ ≤ gaussSeidelSweep (optBellmanOp P r γ) order V₀) (k : ℕ) :
    ‖gaussSeidelSweep (optBellmanOp P r γ) order
        (ancVI (gaussSeidelSweep (optBellmanOp P r γ) order) γ V₀ k) -
        ancVI (gaussSeidelSweep (optBellmanOp P r γ) order) γ V₀ k‖ ≤
      rateCoeff₂ γ k * ‖V₀ - optValue P r hγ₀.le hγ₁‖ := by
  obtain ⟨_, _, hLnn, hLnorm, _, _, hup, _⟩ := lem_GS_Anc_VIC_V P r hγ₀ hγ₁ order hord V₀
  have hchain := (lem_Inital_cond_2_V P r hγ₀.le hγ₁ order hord V₀).1 hinit
  refine gs_ancVI_rate2_up_abstract hγ₀ hγ₁ hLnn hLnorm
    (fun s ↦ sub_nonneg.mpr ((hchain.2 k).2.1 s))
    (fun s ↦ sub_nonpos.mpr (by have h := (hchain.2 0).2.2.2; rw [ancVI_zero] at h; exact h s))
    (hup k)

/-- `thm::GS-Anc-VI` (`AnchoredVI.tex:720–727`, `1975–1981`), $V$-space monotone-down rate:
if `T_GS^* V₀ ≤ V₀`, then `‖T_GS^* (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖V₀ - hatV^*‖`. -/
theorem thm_GS_Anc_VI_rate2_down_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) {V₀ : S → ℝ}
    (hinit : gaussSeidelSweep (optBellmanOp P r γ) order V₀ ≤ V₀) (k : ℕ) :
    ‖gaussSeidelSweep (optBellmanOp P r γ) order
        (ancVI (gaussSeidelSweep (optBellmanOp P r γ) order) γ V₀ k) -
        ancVI (gaussSeidelSweep (optBellmanOp P r γ) order) γ V₀ k‖ ≤
      rateCoeff₂ γ k * ‖V₀ - antiOptValue P r hγ₀.le hγ₁‖ := by
  obtain ⟨_, _, _, _, hLhnn, hLhnorm, _, hlow⟩ :=
    lem_GS_Anc_VIC_V P r hγ₀ hγ₁ order hord V₀
  have hchain := (lem_Inital_cond_2_V P r hγ₀.le hγ₁ order hord V₀).2 hinit
  exact gs_ancVI_rate2_down_abstract hγ₀ hγ₁ hLhnn hLhnorm
    (fun s ↦ sub_nonpos.mpr ((hchain.2 k).2.1 s))
    (fun s ↦ sub_nonneg.mpr ((hchain.2 0).2.2.2.2 s)) (hlow k)

/-- Canonical `Fin n` version of `thm_GS_Anc_VI_rate1_V` for
`gaussSeidelFin (optBellmanOp P r γ)`. -/
theorem thm_GS_Anc_VI_rate1_V_fin {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (P : Fin n → A → PMF (Fin n)) (r : Fin n → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (V₀ : Fin n → ℝ) (k : ℕ) :
    ‖gaussSeidelFin (optBellmanOp P r γ) (ancVI (gaussSeidelFin (optBellmanOp P r γ)) γ V₀ k) -
        ancVI (gaussSeidelFin (optBellmanOp P r γ)) γ V₀ k‖ ≤
      rateCoeff₁ γ k *
        max ‖V₀ - optValue P r hγ₀.le hγ₁‖ ‖V₀ - antiOptValue P r hγ₀.le hγ₁‖ := by
  rw [gaussSeidelFin_def]
  exact thm_GS_Anc_VI_rate1_V P r hγ₀ hγ₁ (List.finRange n) List.mem_finRange V₀ k

/-- Canonical `Fin n` version of `thm_GS_Anc_VI_rate2_up_V` for
`gaussSeidelFin (optBellmanOp P r γ)`. -/
theorem thm_GS_Anc_VI_rate2_up_V_fin {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (P : Fin n → A → PMF (Fin n)) (r : Fin n → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {V₀ : Fin n → ℝ} (hinit : V₀ ≤ gaussSeidelFin (optBellmanOp P r γ) V₀) (k : ℕ) :
    ‖gaussSeidelFin (optBellmanOp P r γ) (ancVI (gaussSeidelFin (optBellmanOp P r γ)) γ V₀ k) -
        ancVI (gaussSeidelFin (optBellmanOp P r γ)) γ V₀ k‖ ≤
      rateCoeff₂ γ k * ‖V₀ - optValue P r hγ₀.le hγ₁‖ := by
  rw [gaussSeidelFin_def] at hinit ⊢
  exact thm_GS_Anc_VI_rate2_up_V P r hγ₀ hγ₁ (List.finRange n) List.mem_finRange hinit k

/-- Canonical `Fin n` version of `thm_GS_Anc_VI_rate2_down_V` for
`gaussSeidelFin (optBellmanOp P r γ)`. -/
theorem thm_GS_Anc_VI_rate2_down_V_fin {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (P : Fin n → A → PMF (Fin n)) (r : Fin n → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {V₀ : Fin n → ℝ} (hinit : gaussSeidelFin (optBellmanOp P r γ) V₀ ≤ V₀) (k : ℕ) :
    ‖gaussSeidelFin (optBellmanOp P r γ) (ancVI (gaussSeidelFin (optBellmanOp P r γ)) γ V₀ k) -
        ancVI (gaussSeidelFin (optBellmanOp P r γ)) γ V₀ k‖ ≤
      rateCoeff₂ γ k * ‖V₀ - antiOptValue P r hγ₀.le hγ₁‖ := by
  rw [gaussSeidelFin_def] at hinit ⊢
  exact thm_GS_Anc_VI_rate2_down_V P r hγ₀ hγ₁ (List.finRange n) List.mem_finRange hinit k

/-- `thm::GS-Anc-VI` (`AnchoredVI.tex:710–719`, `1935–1954`), $Q$-space general rate:
for $0 < \gamma < 1$, `‖T_GS^* (U k) - U k‖ ≤ rateCoeff₁ γ k * max ‖Q₀ - Q^*‖ ‖Q₀ - hatQ^*‖`. -/
theorem thm_GS_Anc_VI_rate1_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) (Q₀ : S × A → ℝ) (k : ℕ) :
    ‖gaussSeidelSweep (optQBellmanOp P r γ) order
        (ancVI (gaussSeidelSweep (optQBellmanOp P r γ) order) γ Q₀ k) -
        ancVI (gaussSeidelSweep (optQBellmanOp P r γ) order) γ Q₀ k‖ ≤
      rateCoeff₁ γ k *
        max ‖Q₀ - optQValue P r hγ₀.le hγ₁‖ ‖Q₀ - antiOptQValue P r hγ₀.le hγ₁‖ := by
  obtain ⟨_, _, _, hLnorm, _, hLhnorm, hup, hlow⟩ :=
    lem_GS_Anc_VIC_Q P r hγ₀ hγ₁ order hord Q₀
  exact gs_ancVI_rate1_abstract hγ₀ hγ₁ hLnorm hLhnorm (hup k) (hlow k)

/-- `thm::GS-Anc-VI` (`AnchoredVI.tex:720–727`, `1966–1974`), $Q$-space monotone-up rate:
if `Q₀ ≤ T_GS^* Q₀`, then `‖T_GS^* (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖Q₀ - Q^*‖`. -/
theorem thm_GS_Anc_VI_rate2_up_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) {Q₀ : S × A → ℝ}
    (hinit : Q₀ ≤ gaussSeidelSweep (optQBellmanOp P r γ) order Q₀) (k : ℕ) :
    ‖gaussSeidelSweep (optQBellmanOp P r γ) order
        (ancVI (gaussSeidelSweep (optQBellmanOp P r γ) order) γ Q₀ k) -
        ancVI (gaussSeidelSweep (optQBellmanOp P r γ) order) γ Q₀ k‖ ≤
      rateCoeff₂ γ k * ‖Q₀ - optQValue P r hγ₀.le hγ₁‖ := by
  obtain ⟨_, _, hLnn, hLnorm, _, _, hup, _⟩ := lem_GS_Anc_VIC_Q P r hγ₀ hγ₁ order hord Q₀
  have hchain := (lem_Inital_cond_2_Q P r hγ₀.le hγ₁ order hord Q₀).1 hinit
  refine gs_ancVI_rate2_up_abstract hγ₀ hγ₁ hLnn hLnorm
    (fun sa ↦ sub_nonneg.mpr ((hchain.2 k).2.1 sa))
    (fun sa ↦ sub_nonpos.mpr (by have h := (hchain.2 0).2.2.2; rw [ancVI_zero] at h; exact h sa))
    (hup k)

/-- `thm::GS-Anc-VI` (`AnchoredVI.tex:720–727`, `1975–1981`), $Q$-space monotone-down rate:
if `T_GS^* Q₀ ≤ Q₀`, then `‖T_GS^* (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖Q₀ - hatQ^*‖`. -/
theorem thm_GS_Anc_VI_rate2_down_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) {Q₀ : S × A → ℝ}
    (hinit : gaussSeidelSweep (optQBellmanOp P r γ) order Q₀ ≤ Q₀) (k : ℕ) :
    ‖gaussSeidelSweep (optQBellmanOp P r γ) order
        (ancVI (gaussSeidelSweep (optQBellmanOp P r γ) order) γ Q₀ k) -
        ancVI (gaussSeidelSweep (optQBellmanOp P r γ) order) γ Q₀ k‖ ≤
      rateCoeff₂ γ k * ‖Q₀ - antiOptQValue P r hγ₀.le hγ₁‖ := by
  obtain ⟨_, _, _, _, hLhnn, hLhnorm, _, hlow⟩ :=
    lem_GS_Anc_VIC_Q P r hγ₀ hγ₁ order hord Q₀
  have hchain := (lem_Inital_cond_2_Q P r hγ₀.le hγ₁ order hord Q₀).2 hinit
  exact gs_ancVI_rate2_down_abstract hγ₀ hγ₁ hLhnn hLhnorm
    (fun sa ↦ sub_nonpos.mpr ((hchain.2 k).2.1 sa))
    (fun sa ↦ sub_nonneg.mpr ((hchain.2 0).2.2.2.2 sa)) (hlow k)

/-- Distance-to-solution bound (`AnchoredVI.tex:429`) for Gauss--Seidel `Anc-VI`, $V$-space. -/
theorem thm_GS_Anc_VI_dist_le_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (order : List S) (hord : ∀ s : S, s ∈ order) (V₀ : S → ℝ) (k : ℕ) :
    ‖ancVI (gaussSeidelSweep (optBellmanOp P r γ) order) γ V₀ k - optValue P r hγ₀.le hγ₁‖ ≤
      distCoeff γ k * ‖V₀ - optValue P r hγ₀.le hγ₁‖ :=
  norm_ancVI_sub_fixedPoint_le hγ₀ hγ₁
    (gaussSeidelSweep_eq_self order (optBellmanOp_optValue P r hγ₀.le hγ₁))
    (norm_gaussSeidelSweep_sub_le hγ₀.le hγ₁.le (norm_optBellmanOp_sub_le P r hγ₀.le) order hord)
    k

/-- Canonical `Fin n` version of `thm_GS_Anc_VI_dist_le_V` for
`gaussSeidelFin (optBellmanOp P r γ)`. -/
theorem thm_GS_Anc_VI_dist_le_V_fin {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (P : Fin n → A → PMF (Fin n)) (r : Fin n → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (V₀ : Fin n → ℝ) (k : ℕ) :
    ‖ancVI (gaussSeidelFin (optBellmanOp P r γ)) γ V₀ k - optValue P r hγ₀.le hγ₁‖ ≤
      distCoeff γ k * ‖V₀ - optValue P r hγ₀.le hγ₁‖ := by
  rw [gaussSeidelFin_def]
  exact thm_GS_Anc_VI_dist_le_V P r hγ₀ hγ₁ (List.finRange n) List.mem_finRange V₀ k

/-- Distance-to-solution bound (`AnchoredVI.tex:429`) for Gauss--Seidel `Anc-VI`, $Q$-space. -/
theorem thm_GS_Anc_VI_dist_le_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] [Nonempty A] (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order) (Q₀ : S × A → ℝ)
    (k : ℕ) :
    ‖ancVI (gaussSeidelSweep (optQBellmanOp P r γ) order) γ Q₀ k - optQValue P r hγ₀.le hγ₁‖ ≤
      distCoeff γ k * ‖Q₀ - optQValue P r hγ₀.le hγ₁‖ :=
  norm_ancVI_sub_fixedPoint_le hγ₀ hγ₁
    (gaussSeidelSweep_eq_self order (optQBellmanOp_optQValue P r hγ₀.le hγ₁))
    (norm_gaussSeidelSweep_sub_le hγ₀.le hγ₁.le (norm_optQBellmanOp_sub_le P r hγ₀.le) order hord)
    k

/-! ### Section 5: Bellman Consistency Gauss--Seidel `Anc-VI` (`AnchoredVI.tex:730`) -/

private lemma gaussSeidelSweep_affine_sub {ι : Type*} [DecidableEq ι]
    (T : (ι → ℝ) → (ι → ℝ)) (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hT : ∀ u v : ι → ℝ, T u - T v = M (u - v)) (order : List ι) (u v : ι → ℝ) :
    gaussSeidelSweep T order u - gaussSeidelSweep T order v =
      gaussSeidelLM (order.map (fun i ↦ (i, M))) (u - v) := by
  induction order using List.reverseRecOn with
  | nil => simp
  | append_singleton init i ih =>
    rw [gaussSeidelSweep_snoc, gaussSeidelSweep_snoc, List.map_append, List.map_cons,
      List.map_nil, gaussSeidelLM_snoc, LinearMap.comp_apply]
    ext j
    simp only [Pi.sub_apply, gaussSeidelStep_apply, coordUpdateLM_apply]
    split_ifs with hji
    · subst hji
      rw [← ih]
      exact congr_fun (hT _ _) j
    · exact congr_fun ih j

private lemma pow_smul_clm_nonneg {ι : Type*}
    (P : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hP : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ P v)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) {v : ι → ℝ} (hv : 0 ≤ v) : 0 ≤ (((γ • P) ^ n) v) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply]
    intro i
    exact mul_nonneg hγ (hP _ ih i)

private lemma pow_smul_clm_nonpos {ι : Type*}
    (P : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hP : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ P v)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) {v : ι → ℝ} (hv : v ≤ 0) : (((γ • P) ^ n) v) ≤ 0 := by
  have h := pow_smul_clm_nonneg P hP hγ n (v := -v) (fun i ↦ neg_nonneg.mpr (hv i))
  rw [map_neg] at h
  exact fun i ↦ neg_nonneg.mp (h i)

private lemma norm_pow_smul_clm_le {ι : Type*} [Fintype ι]
    (P : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hP : ∀ v : ι → ℝ, ‖P v‖ ≤ ‖v‖)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) (v : ι → ℝ) : ‖((γ • P) ^ n) v‖ ≤ γ ^ n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      smul_apply, norm_smul, Real.norm_of_nonneg hγ]
    calc γ * ‖P (((γ • P) ^ n) v)‖
        ≤ γ * ‖((γ • P) ^ n) v‖ := mul_le_mul_of_nonneg_left (hP _) hγ
      _ ≤ γ * (γ ^ n * ‖v‖) := mul_le_mul_of_nonneg_left ih hγ
      _ = γ ^ (n + 1) * ‖v‖ := by rw [pow_succ', mul_assoc]

private lemma gs_ancVIE_rates_abstract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : (ι → ℝ) → (ι → ℝ)) (M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hT_aff : ∀ u v : ι → ℝ, T u - T v = M (u - v))
    (hM_nn : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ M v)
    (hM_norm : ∀ v : ι → ℝ, ‖M v‖ ≤ γ * ‖v‖)
    (order : List ι) (hord : ∀ i : ι, i ∈ order)
    (U₀ U_star : ι → ℝ) (hfix : T U_star = U_star) (k : ℕ) :
    let T_GS := gaussSeidelSweep T order
    let U := ancVI T_GS γ U₀
    ‖T_GS (U k) - U k‖ ≤ rateCoeff₁ γ k * ‖U₀ - U_star‖ ∧
    ((U₀ ≤ T_GS U₀ ∨ T_GS U₀ ≤ U₀) → ‖T_GS (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖U₀ - U_star‖) := by
  intro T_GS U
  have hT_mono : Monotone T := fun u v huv i ↦ by
    have h0 := hM_nn (v - u) (fun j ↦ sub_nonneg.mpr (huv j)) i
    have hsub := congr_fun (hT_aff v u) i
    rw [Pi.zero_apply] at h0
    rw [Pi.sub_apply] at hsub
    linarith
  have hT_lip : ∀ u v : ι → ℝ, ‖T u - T v‖ ≤ γ * ‖u - v‖ := fun u v ↦ by
    rw [hT_aff u v]; exact hM_norm (u - v)
  have hGS_mono : Monotone T_GS := gaussSeidelSweep_mono hT_mono order
  have hGS_c : ContractingWith (⟨γ, hγ₀.le⟩ : ℝ≥0) T_GS :=
    contractingWith_gaussSeidelSweep hγ₀.le hγ₁ hT_lip order hord
  have hGS_fix : T_GS U_star = U_star := gaussSeidelSweep_eq_self order hfix
  have hfp : hGS_c.fixedPoint T_GS = U_star := (hGS_c.fixedPoint_unique hGS_fix).symm
  let ops := order.map (fun i ↦ (i, M))
  let L_GS := gaussSeidelLM ops
  have hL_nn : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ L_GS v := gaussSeidelLM_nonneg fun p hp ↦ by
    simp only [ops, List.mem_map] at hp
    rcases hp with ⟨i, _, rfl⟩
    exact hM_nn
  have hcov : ∀ i : ι, ∃ N, (i, N) ∈ ops := fun i ↦
    ⟨M, List.mem_map.mpr ⟨i, hord i, rfl⟩⟩
  have hL_norm : ∀ v : ι → ℝ, ‖L_GS v‖ ≤ γ * ‖v‖ :=
    norm_gaussSeidelLM_le hγ₀.le hγ₁.le (fun p hp ↦ by
      simp only [ops, List.mem_map] at hp
      rcases hp with ⟨i, _, rfl⟩
      exact hM_norm) hcov
  let P_lin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := γ⁻¹ • L_GS
  have hP_norm_lin : ∀ v : ι → ℝ, ‖P_lin v‖ ≤ 1 * ‖v‖ := fun v ↦ by
    rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ₀.le), one_mul]
    calc γ⁻¹ * ‖L_GS v‖ ≤ γ⁻¹ * (γ * ‖v‖) := mul_le_mul_of_nonneg_left (hL_norm v) (by positivity)
      _ = ‖v‖ := by field_simp [hγ₀.ne']
  let P_GS : (ι → ℝ) →L[ℝ] (ι → ℝ) := P_lin.mkContinuous 1 hP_norm_lin
  have hP_nn : ∀ v : ι → ℝ, 0 ≤ v → 0 ≤ P_GS v := fun v hv i ↦ by
    change 0 ≤ (γ⁻¹ • L_GS) v i
    exact mul_nonneg (inv_nonneg.mpr hγ₀.le) (hL_nn v hv i)
  have hP_norm : ∀ v : ι → ℝ, ‖P_GS v‖ ≤ ‖v‖ := fun v ↦ by
    simpa only [P_GS, LinearMap.mkContinuous_apply, one_mul] using hP_norm_lin v
  have hGS_aff : ∀ u v : ι → ℝ, T_GS u - T_GS v = γ • P_GS (u - v) := fun u v ↦ by
    rw [gaussSeidelSweep_affine_sub T M hT_aff order u v]
    ext i
    change L_GS (u - v) i = γ * (γ⁻¹ * L_GS (u - v) i)
    field_simp [hγ₀.ne']
  have hid := ancVIE_identity_abstract P_GS T_GS γ hGS_aff (U₀ := U₀) hGS_fix k
  let pre : ι → ℝ :=
    (∑ i ∈ Finset.Icc 1 k,
      (ancCoeff γ i * ancProd γ (i + 1) k) • ((γ • P_GS) ^ (k - i + 1)) (U₀ - U_star)) -
      ancBeta γ k • (U₀ - U_star)
  have hpre_norm : ‖pre‖ ≤ rateCoeff₂ γ k * ‖U₀ - U_star‖ := by
    have hsum : ‖∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) •
        ((γ • P_GS) ^ (k - i + 1)) (U₀ - U_star)‖ ≤
        (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) *
          ‖U₀ - U_star‖ := by
      calc ‖∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) •
              ((γ • P_GS) ^ (k - i + 1)) (U₀ - U_star)‖
          ≤ ∑ i ∈ Finset.Icc 1 k, ‖(ancCoeff γ i * ancProd γ (i + 1) k) •
              ((γ • P_GS) ^ (k - i + 1)) (U₀ - U_star)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.Icc 1 k,
              (|ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖U₀ - U_star‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ancProd_nonneg γ (i + 1) k)]
            calc (|ancCoeff γ i| * ancProd γ (i + 1) k) *
                    ‖((γ • P_GS) ^ (k - i + 1)) (U₀ - U_star)‖
                ≤ (|ancCoeff γ i| * ancProd γ (i + 1) k) *
                    (γ ^ (k - i + 1) * ‖U₀ - U_star‖) :=
                  mul_le_mul_of_nonneg_left
                    (norm_pow_smul_clm_le P_GS hP_norm hγ₀.le (k - i + 1) (U₀ - U_star))
                    (mul_nonneg (abs_nonneg _) (ancProd_nonneg γ (i + 1) k))
              _ = (|ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) * ‖U₀ - U_star‖ := by
                  ring
        _ = (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) *
              ‖U₀ - U_star‖ := (Finset.sum_mul _ _ _).symm
    have hbeta : ‖ancBeta γ k • (U₀ - U_star)‖ = ancBeta γ k * ‖U₀ - U_star‖ := by
      rw [norm_smul, Real.norm_of_nonneg (ancBeta_pos γ k).le]
    calc ‖pre‖
        ≤ ‖∑ i ∈ Finset.Icc 1 k, (ancCoeff γ i * ancProd γ (i + 1) k) •
              ((γ • P_GS) ^ (k - i + 1)) (U₀ - U_star)‖ + ‖ancBeta γ k • (U₀ - U_star)‖ :=
            norm_sub_le _ _
      _ ≤ (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) *
              ‖U₀ - U_star‖ + ancBeta γ k * ‖U₀ - U_star‖ := add_le_add hsum hbeta.le
      _ = rateCoeff₂ γ k * ‖U₀ - U_star‖ := by rw [← add_mul, rateCoeff₂_eq_sum hγ₀ hγ₁ k]
  refine ⟨?_, fun hinit ↦ ?_⟩
  · have htail : ‖ancProd γ 1 k • ((γ • P_GS) ^ (k + 1)) (U₀ - U_star)‖ ≤
        (γ ^ (k + 1) * ancProd γ 1 k) * ‖U₀ - U_star‖ := by
      rw [norm_smul, Real.norm_of_nonneg (ancProd_nonneg γ 1 k)]
      calc ancProd γ 1 k * ‖((γ • P_GS) ^ (k + 1)) (U₀ - U_star)‖
          ≤ ancProd γ 1 k * (γ ^ (k + 1) * ‖U₀ - U_star‖) :=
            mul_le_mul_of_nonneg_left
              (norm_pow_smul_clm_le P_GS hP_norm hγ₀.le (k + 1) (U₀ - U_star))
              (ancProd_nonneg γ 1 k)
        _ = (γ ^ (k + 1) * ancProd γ 1 k) * ‖U₀ - U_star‖ := by ring
    rw [hid]
    calc ‖pre + ancProd γ 1 k • ((γ • P_GS) ^ (k + 1)) (U₀ - U_star)‖
        ≤ ‖pre‖ + ‖ancProd γ 1 k • ((γ • P_GS) ^ (k + 1)) (U₀ - U_star)‖ := norm_add_le _ _
      _ ≤ rateCoeff₂ γ k * ‖U₀ - U_star‖ + (γ ^ (k + 1) * ancProd γ 1 k) * ‖U₀ - U_star‖ :=
          add_le_add hpre_norm htail
      _ = rateCoeff₁ γ k * ‖U₀ - U_star‖ := by
          rw [← add_mul, ← rateCoeff₂_eq_sum hγ₀ hγ₁ k, rateCoeff₁_eq_sum hγ₀ hγ₁ k]
  · rcases hinit with hup | hdown
    · have hchain := ancVI_monotone_chain_up (fun (f : ι → ℝ) i ↦ f i)
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) T_GS (fun _ _ h i ↦ hGS_mono h i) γ hup
      have hU0_le : U₀ ≤ U_star := hfp ▸ le_fixedPoint_of_le_pi hGS_mono hGS_c hup
      have hnn : 0 ≤ T_GS (U k) - U k := fun i ↦ sub_nonneg.mpr (hchain.2.2 k i)
      have htail : ancProd γ 1 k • ((γ • P_GS) ^ (k + 1)) (U₀ - U_star) ≤ 0 := fun i ↦
        mul_nonpos_of_nonneg_of_nonpos (ancProd_nonneg γ 1 k)
          (pow_smul_clm_nonpos P_GS hP_nn hγ₀.le (k + 1)
            (fun j ↦ sub_nonpos.mpr (hU0_le j)) i)
      have hle : T_GS (U k) - U k ≤ pre := fun i ↦ by
        have hi := congr_fun hid i
        have ht := htail i
        rw [Pi.add_apply] at hi
        rw [Pi.zero_apply] at ht
        dsimp only [pre, U] at hi ⊢
        linarith
      exact (pi_norm_le_of_nonneg_le hnn hle).trans hpre_norm
    · have hchain := ancVI_monotone_chain_down (fun (f : ι → ℝ) i ↦ f i)
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) T_GS (fun _ _ h i ↦ hGS_mono h i) γ hdown
      have hle_U0 : U_star ≤ U₀ := hfp ▸ fixedPoint_le_of_pi_le hGS_mono hGS_c hdown
      have hnp : T_GS (U k) - U k ≤ 0 := fun i ↦ sub_nonpos.mpr (hchain.2.2 k i)
      have htail : 0 ≤ ancProd γ 1 k • ((γ • P_GS) ^ (k + 1)) (U₀ - U_star) := fun i ↦
        mul_nonneg (ancProd_nonneg γ 1 k)
          (pow_smul_clm_nonneg P_GS hP_nn hγ₀.le (k + 1)
            (fun j ↦ sub_nonneg.mpr (hle_U0 j)) i)
      have hge : pre ≤ T_GS (U k) - U k := fun i ↦ by
        have hi := congr_fun hid i
        have ht := htail i
        rw [Pi.add_apply] at hi
        rw [Pi.zero_apply] at ht
        dsimp only [pre, U] at hi ⊢
        linarith
      exact (pi_norm_le_of_le_nonpos hnp hge).trans hpre_norm

/-- Gauss--Seidel `Anc-VI` convergence rates for the randomized policy Bellman consistency operator
(`AnchoredVI.tex:730`), $V$-space: both the general `rateCoeff₁` bound and the
monotone-initialization `rateCoeff₂` bound for $0 < \gamma < 1$. -/
theorem thm_GS_Anc_VIE_rand_V {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (order : List S) (hord : ∀ s : S, s ∈ order) (V₀ : S → ℝ) (k : ℕ) :
    let T_GS := gaussSeidelSweep (randPolicyBellmanOp P r γ π) order
    let U := ancVI T_GS γ V₀
    let V_pi := randPolicyValue P r hγ₀.le hγ₁ π
    ‖T_GS (U k) - U k‖ ≤ rateCoeff₁ γ k * ‖V₀ - V_pi‖ ∧
    ((V₀ ≤ T_GS V₀ ∨ T_GS V₀ ≤ V₀) → ‖T_GS (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖V₀ - V_pi‖) := by
  let M : (S → ℝ) →ₗ[ℝ] (S → ℝ) := {
    toFun := fun v s ↦ γ * ∑ a : A, (π s a).toReal * ∑ s' : S, (P s a s').toReal * v s'
    map_add' := fun u v ↦ by
      ext s
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c v ↦ by
      ext s
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  have haff : ∀ u v : S → ℝ,
      randPolicyBellmanOp P r γ π u - randPolicyBellmanOp P r γ π v = M (u - v) := fun u v ↦ by
    ext s
    simp only [Pi.sub_apply, randPolicyBellmanOp_apply, bellmanActionVal_def, M, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub, show r s a + γ * ∑ s' : S, (P s a s').toReal * u s' -
        (r s a + γ * ∑ s' : S, (P s a s').toReal * v s') =
        γ * ∑ s' : S, (P s a s').toReal * (u s' - v s') by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg (γ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)]
    ring
  have hnn : ∀ v : S → ℝ, 0 ≤ v → 0 ≤ M v := fun v hv s ↦
    mul_nonneg hγ₀.le (Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hv s')))
  have hnorm : ∀ v : S → ℝ, ‖M v‖ ≤ γ * ‖v‖ := fun v ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀.le (norm_nonneg v))).mpr fun s ↦ by
      rw [Real.norm_eq_abs]
      change |γ * ∑ a : A, (π s a).toReal * ∑ s' : S, (P s a s').toReal * v s'| ≤ γ * ‖v‖
      rw [abs_mul, abs_of_nonneg hγ₀.le]
      refine mul_le_mul_of_nonneg_left ?_ hγ₀.le
      calc |∑ a : A, (π s a).toReal * ∑ s' : S, (P s a s').toReal * v s'|
          ≤ ∑ a : A, |(π s a).toReal * ∑ s' : S, (P s a s').toReal * v s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : A, (π s a).toReal * ‖v‖ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            calc |∑ s' : S, (P s a s').toReal * v s'|
                ≤ ∑ s' : S, |(P s a s').toReal * v s'| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ s' : S, (P s a s').toReal * ‖v‖ := by
                  refine Finset.sum_le_sum fun s' _ ↦ ?_
                  simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
                    mul_le_mul_of_nonneg_left
                      (Real.norm_eq_abs _ ▸ norm_le_pi_norm v s') ENNReal.toReal_nonneg
              _ = ‖v‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ = ‖v‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  exact gs_ancVIE_rates_abstract (randPolicyBellmanOp P r γ π) M hγ₀ hγ₁ haff hnn hnorm order
    hord V₀ (randPolicyValue P r hγ₀.le hγ₁ π)
    (randPolicyBellmanOp_randPolicyValue P r hγ₀.le hγ₁ π) k

/-- Gauss--Seidel `Anc-VI` convergence rates for the deterministic policy Bellman consistency
operator `policyBellmanOp` (`AnchoredVI.tex:730`), $V$-space. -/
theorem thm_GS_Anc_VIE_V {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (d : S → A) (order : List S) (hord : ∀ s : S, s ∈ order) (V₀ : S → ℝ) (k : ℕ) :
    let T_GS := gaussSeidelSweep (policyBellmanOp P r γ d) order
    let U := ancVI T_GS γ V₀
    let V_d := policyValue P r hγ₀.le hγ₁ d
    ‖T_GS (U k) - U k‖ ≤ rateCoeff₁ γ k * ‖V₀ - V_d‖ ∧
    ((V₀ ≤ T_GS V₀ ∨ T_GS V₀ ≤ V₀) → ‖T_GS (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖V₀ - V_d‖) := by
  let M := stepPMFLM (fun s ↦ P s (d s)) γ id
  have haff : ∀ u v : S → ℝ,
      policyBellmanOp P r γ d u - policyBellmanOp P r γ d v = M (u - v) := fun u v ↦ by
    ext s
    simp only [Pi.sub_apply, policyBellmanOp_apply, bellmanActionVal_def, M, stepPMFLM,
      LinearMap.coe_mk, AddHom.coe_mk, id_eq]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (γ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  exact gs_ancVIE_rates_abstract (policyBellmanOp P r γ d) M hγ₀ hγ₁ haff
    (stepPMFLM_nonneg _ hγ₀.le id) (norm_stepPMFLM_le _ hγ₀.le id) order hord V₀
    (policyValue P r hγ₀.le hγ₁ d) (policyBellmanOp_policyValue P r hγ₀.le hγ₁ d) k

/-- Canonical `Fin n` version of `thm_GS_Anc_VIE_V` for
`gaussSeidelFin (policyBellmanOp P r γ d)`. -/
theorem thm_GS_Anc_VIE_V_fin {n : ℕ} {A : Type*}
    (P : Fin n → A → PMF (Fin n)) (r : Fin n → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (d : Fin n → A) (V₀ : Fin n → ℝ) (k : ℕ) :
    let T_GS := gaussSeidelFin (policyBellmanOp P r γ d)
    let U := ancVI T_GS γ V₀
    let V_d := policyValue P r hγ₀.le hγ₁ d
    ‖T_GS (U k) - U k‖ ≤ rateCoeff₁ γ k * ‖V₀ - V_d‖ ∧
    ((V₀ ≤ T_GS V₀ ∨ T_GS V₀ ≤ V₀) → ‖T_GS (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖V₀ - V_d‖) := by
  simpa only [gaussSeidelFin_def] using
    thm_GS_Anc_VIE_V P r hγ₀ hγ₁ d (List.finRange n) List.mem_finRange V₀ k

/-- Gauss--Seidel `Anc-VI` convergence rates for the randomized policy action-value Bellman
consistency operator (`AnchoredVI.tex:730`), $Q$-space: both the general `rateCoeff₁` bound and
the monotone-initialization `rateCoeff₂` bound for $0 < \gamma < 1$. -/
theorem thm_GS_Anc_VIE_rand_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order)
    (Q₀ : S × A → ℝ) (k : ℕ) :
    let T_GS := gaussSeidelSweep (randPolicyQBellmanOp P r γ π) order
    let U := ancVI T_GS γ Q₀
    let Q_pi := randPolicyQValue P r hγ₀.le hγ₁ π
    ‖T_GS (U k) - U k‖ ≤ rateCoeff₁ γ k * ‖Q₀ - Q_pi‖ ∧
    ((Q₀ ≤ T_GS Q₀ ∨ T_GS Q₀ ≤ Q₀) → ‖T_GS (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖Q₀ - Q_pi‖) := by
  let M : (S × A → ℝ) →ₗ[ℝ] (S × A → ℝ) := γ • saTransitionOp P π
  have haff : ∀ u v : S × A → ℝ,
      randPolicyQBellmanOp P r γ π u - randPolicyQBellmanOp P r γ π v = M (u - v) := fun u v ↦ by
    rw [randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp,
      randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp]
    simp only [M, LinearMap.smul_apply, map_sub]
    abel
  have hnn : ∀ v : S × A → ℝ, 0 ≤ v → 0 ≤ M v := fun v hv sa ↦ by
    change 0 ≤ γ * saTransitionOp P π v sa
    have h0 := saTransitionOp_mono P π hv sa
    rw [map_zero, Pi.zero_apply] at h0
    exact mul_nonneg hγ₀.le h0
  have hnorm : ∀ v : S × A → ℝ, ‖M v‖ ≤ γ * ‖v‖ := fun v ↦ by
    change ‖γ • saTransitionOp P π v‖ ≤ γ * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg hγ₀.le]
    exact mul_le_mul_of_nonneg_left (norm_saTransitionOp_le P π v) hγ₀.le
  exact gs_ancVIE_rates_abstract (randPolicyQBellmanOp P r γ π) M hγ₀ hγ₁ haff hnn hnorm order
    hord Q₀ (randPolicyQValue P r hγ₀.le hγ₁ π)
    (randPolicyQBellmanOp_randPolicyQValue P r hγ₀.le hγ₁ π) k

/-- Gauss--Seidel `Anc-VI` convergence rates for the deterministic policy action-value Bellman
consistency operator `policyQBellmanOp` (`AnchoredVI.tex:730`), $Q$-space. -/
theorem thm_GS_Anc_VIE_Q {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (d : S → A) (order : List (S × A)) (hord : ∀ sa : S × A, sa ∈ order)
    (Q₀ : S × A → ℝ) (k : ℕ) :
    let T_GS := gaussSeidelSweep (policyQBellmanOp P r γ d) order
    let U := ancVI T_GS γ Q₀
    let Q_d := detPolicyQValue P r hγ₀.le hγ₁ d
    ‖T_GS (U k) - U k‖ ≤ rateCoeff₁ γ k * ‖Q₀ - Q_d‖ ∧
    ((Q₀ ≤ T_GS Q₀ ∨ T_GS Q₀ ≤ Q₀) → ‖T_GS (U k) - U k‖ ≤ rateCoeff₂ γ k * ‖Q₀ - Q_d‖) := by
  have hfun : randPolicyQBellmanOp P r γ (fun s ↦ PMF.pure (d s)) = policyQBellmanOp P r γ d :=
    funext (randPolicyQBellmanOp_pure P r γ d)
  simpa only [hfun, randPolicyQValue_pure] using
    thm_GS_Anc_VIE_rand_Q P r hγ₀ hγ₁ (fun s ↦ PMF.pure (d s)) order hord Q₀ k

end Papers.arxiv_2305_16569
