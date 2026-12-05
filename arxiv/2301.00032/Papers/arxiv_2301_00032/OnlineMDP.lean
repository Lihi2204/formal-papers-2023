module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00032.BellmanDefs
public import Papers.arxiv_2301_00032.MarkovChainConditioning

/-!
# Online MDP Reformulation: Posterior Disintegration and Loss Reduction

This module formalizes Section 4.1.1 and Appendix H of `arXiv:2301.00032v1` (*Bayesian Learning
for Dynamic Inference*, Aolin Xu and Peng Guan): deterministic estimate reconstruction from
observed pairs, exact Bayesian disintegration of the online trajectory law, almost-everywhere
agreement between the recursive belief filter `onlinePi` and the regular conditional posterior
`onlineCondPosterior`, Lemma 6 (`lm:cond_ind_W_onLDI`), and Theorem 4 (`th:loss_onLDI`).

## Main declarations

* `Papers.«arxiv-2301.00032».onlineEstFromZ`: deterministic measurable map reconstructing all
  round estimates $\widehat{Y}^n$ from observed pairs $Z^n = (X_j, Y_j)_{j < n}$.
* `Papers.«arxiv-2301.00032».compProd_map_onlineZAll_onlineBelief`,
  `Papers.«arxiv-2301.00032».compProd_map_onlineZPrefix_onlineBelief`, and
  `Papers.«arxiv-2301.00032».onlinePi_ae_eq_onlineCondPosterior`: posterior disintegration of
  $(Z^{i-1}, W)$ and almost-everywhere identity $\pi_i = \mathbb{P}[W \in \cdot \mid Z^{i-1}]$.
* `Papers.«arxiv-2301.00032».online_condIndepFun_W_obs_est`: Lemma 6 (`lm:cond_ind_W_onLDI`),
  conditional independence of $W$ and $(X_i, \widehat{Y}^i)$ given $Z^{i-1}$.
* `Papers.«arxiv-2301.00032».onlineRoundCondPrefix`,
  `Papers.«arxiv-2301.00032».online_condExp_roundLoss_ae_eq`,
  `Papers.«arxiv-2301.00032».onlineInferenceLoss_eq_onlineReducedLoss`, and
  `Papers.«arxiv-2301.00032».onlineInferenceLoss_eq_condPosterior_loss`: Theorem 4
  (`th:loss_onLDI`), equivalence of original and posterior-reduced online inference loss.

## Source correspondence

* `BL_DI_v1.tex`, Section 4 (`sec:online`), Lemma 6 (`lm:cond_ind_W_onLDI`, lines 585–587),
  Theorem 4 (`th:loss_onLDI`, lines 602–611), and Appendix H (`appd:th:loss_onLDI`, lines
  1061–1077).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-! ### Deterministic estimate reconstruction and `W × Z^n` trajectory representation -/

section EstimateReconstruction

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Reconstructs all $n$ estimates $\widehat{Y}^n$ of an `OnlineStrategy` recursively as a
deterministic function of the observed pairs $Z^n = (X_j, Y_j)_{j < n}$. -/
def onlineEstFromZ :
    ∀ {n : ℕ}, OnlineStrategy X Y YHat n → (Fin n → X × Y) → (Fin n → YHat)
  | 0, _, _ => Fin.elim0
  | k + 1, ψ, z =>
      let prev := onlineEstFromZ ψ.init (Fin.init z)
      Fin.snoc (α := fun _ ↦ YHat) prev
        (ψ.estimator (Fin.last k) (Fin.init z, prev, (z (Fin.last k)).1))

@[simp]
lemma onlineEstFromZ_zero (ψ : OnlineStrategy X Y YHat 0) (z : Fin 0 → X × Y) :
    onlineEstFromZ ψ z = Fin.elim0 := by
  rfl

lemma onlineEstFromZ_succ {k : ℕ} (ψ : OnlineStrategy X Y YHat (k + 1))
    (z : Fin (k + 1) → X × Y) :
    onlineEstFromZ ψ z =
      Fin.snoc (α := fun _ ↦ YHat) (onlineEstFromZ ψ.init (Fin.init z))
        (ψ.estimator (Fin.last k)
          (Fin.init z, onlineEstFromZ ψ.init (Fin.init z), (z (Fin.last k)).1)) := by
  rfl

@[simp]
lemma onlineEstFromZ_snoc {k : ℕ} (ψ : OnlineStrategy X Y YHat (k + 1))
    (z : Fin k → X × Y) (xy : X × Y) :
    onlineEstFromZ ψ (Fin.snoc (α := fun _ ↦ X × Y) z xy) =
      Fin.snoc (α := fun _ ↦ YHat) (onlineEstFromZ ψ.init z)
        (ψ.estimator (Fin.last k) (z, onlineEstFromZ ψ.init z, xy.1)) := by
  simp [onlineEstFromZ_succ]

@[fun_prop]
theorem measurable_onlineEstFromZ :
    ∀ {n : ℕ} (ψ : OnlineStrategy X Y YHat n), Measurable (onlineEstFromZ ψ)
  | 0, _ => Measurable.of_eval fun j ↦ Fin.elim0 j
  | k + 1, ψ => by
      have hinit : Measurable (Fin.init : (Fin (k + 1) → X × Y) → (Fin k → X × Y)) :=
        Measurable.of_eval fun j : Fin k ↦ measurable_pi_apply j.castSucc
      have hprev : Measurable (fun z : Fin (k + 1) → X × Y ↦
          onlineEstFromZ ψ.init (Fin.init z)) :=
        (measurable_onlineEstFromZ ψ.init).comp hinit
      have hlast : Measurable (fun z : Fin (k + 1) → X × Y ↦
          ψ.estimator (Fin.last k)
            (Fin.init z, onlineEstFromZ ψ.init (Fin.init z), (z (Fin.last k)).1)) :=
        (ψ.measurable_estimator (Fin.last k)).comp <|
          hinit.prodMk (hprev.prodMk (measurable_fst.comp (measurable_pi_apply (Fin.last k))))
      refine Measurable.of_eval fun i ↦ ?_
      refine Fin.lastCases ?_ ?_ i
      · simp only [onlineEstFromZ_succ, Fin.snoc_last]
        exact hlast
      · intro j
        simp only [onlineEstFromZ_succ, Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp hprev

lemma onlineEstFromZ_take {n : ℕ} (k : ℕ) (hk : k ≤ n) (ψ : OnlineStrategy X Y YHat n)
    (z : Fin n → X × Y) :
    onlineEstFromZ (ψ.take k hk) (fun j : Fin k ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) =
      fun j : Fin k ↦ onlineEstFromZ ψ z ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ := by
  induction n with
  | zero =>
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      funext j
      exact Fin.elim0 j
  | succ r ih =>
      rcases Nat.of_le_succ hk with hle | rfl
      · have htake : ψ.take k hk = ψ.init.take k hle := by
          ext i p
          simp
        have hz : (fun j : Fin k ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) =
            fun j : Fin k ↦ Fin.init z ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ := rfl
        rw [htake, hz, ih hle ψ.init (Fin.init z)]
        funext j
        have hj : (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin (r + 1)) =
            (⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ : Fin r).castSucc := rfl
        rw [hj, onlineEstFromZ_succ, Fin.snoc_castSucc]
      · have htake : ψ.take (r + 1) hk = ψ := by
          ext i p
          simp
        have hz : (fun j : Fin (r + 1) ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) = z := rfl
        rw [htake, hz]

/-- Deterministic embedding of $(W, Z^n)$ into `OnlineSample W X Y YHat n` via `onlineEstFromZ`. -/
private def onlineLiftEst {n : ℕ} (ψ : OnlineStrategy X Y YHat n)
    (wz : W × (Fin n → X × Y)) : OnlineSample W X Y YHat n :=
  (wz.1, fun j ↦ ((wz.2 j).1, (wz.2 j).2, onlineEstFromZ ψ wz.2 j))

private lemma measurable_onlineLiftEst {n : ℕ} (ψ : OnlineStrategy X Y YHat n) :
    Measurable (onlineLiftEst (W := W) ψ) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun j ↦ ?_)
  exact (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
    ((measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
      ((measurable_pi_apply j).comp ((measurable_onlineEstFromZ ψ).comp measurable_snd)))

/-- Next-observation kernel on `Fin n → X × Y` using reconstructed estimates. -/
private def onlineNextObsZKernel (P_X1 : Measure X) :
    ∀ {n : ℕ}, OnlineStrategy X Y YHat n → (Fin n → Kernel (X × YHat) X) →
      Kernel (Fin n → X × Y) X
  | 0, _, _ => Kernel.const _ P_X1
  | k + 1, ψ, K_X =>
      (K_X (Fin.last k)).comap
        (fun z : Fin (k + 1) → X × Y ↦
          ((z (Fin.last k)).1, onlineEstFromZ ψ z (Fin.last k)))
        ((measurable_fst.comp (measurable_pi_apply (Fin.last k))).prodMk
          ((measurable_pi_apply (Fin.last k)).comp (measurable_onlineEstFromZ ψ)))

private instance instIsMarkovKernelOnlineNextObsZKernel {n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin n → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    IsMarkovKernel (onlineNextObsZKernel P_X1 ψ K_X) := by
  cases n with
  | zero =>
      dsimp [onlineNextObsZKernel]
      infer_instance
  | succ k =>
      dsimp [onlineNextObsZKernel]
      infer_instance

private lemma onlineNextObsKernel_onlineLiftEst {n : ℕ} (P_X1 : Measure X)
    (ψ : OnlineStrategy X Y YHat n) (K_X : Fin n → Kernel (X × YHat) X)
    (wz : W × (Fin n → X × Y)) :
    onlineNextObsKernel P_X1 K_X (onlineLiftEst ψ wz) =
      onlineNextObsZKernel P_X1 ψ K_X wz.2 := by
  cases n with
  | zero => simp [onlineNextObsZKernel]
  | succ k => simp [onlineLiftEst, onlineNextObsZKernel]

/-- One-step `(X × Y)` kernel on `W × (Fin n → X × Y)` generating the next observed pair. -/
private def onlineWZStepKernel {n : ℕ} (P_X1 : Measure X)
    (ψ : OnlineStrategy X Y YHat n) (K_X : Fin n → Kernel (X × YHat) X)
    (P_YXW : Kernel (X × W) Y) :
    Kernel (W × (Fin n → X × Y)) (X × Y) :=
  ((onlineNextObsZKernel P_X1 ψ K_X).comap Prod.snd measurable_snd) ⊗ₖ
    (P_YXW.comap (fun p : (W × (Fin n → X × Y)) × X ↦ (p.2, p.1.1))
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))

private instance instIsMarkovKernelOnlineWZStepKernel {n : ℕ} (P_X1 : Measure X)
    [IsProbabilityMeasure P_X1] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin n → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] :
    IsMarkovKernel (onlineWZStepKernel (W := W) P_X1 ψ K_X P_YXW) := by
  unfold onlineWZStepKernel
  infer_instance

private lemma onlineWZStepKernel_apply {n : ℕ} (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (ψ : OnlineStrategy X Y YHat n) (K_X : Fin n → Kernel (X × YHat) X)
    [∀ i, IsMarkovKernel (K_X i)] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (wz : W × (Fin n → X × Y)) :
    onlineWZStepKernel P_X1 ψ K_X P_YXW wz =
      (onlineNextObsZKernel P_X1 ψ K_X wz.2) ⊗ₘ
        P_YXW.comap (fun x : X ↦ (x, wz.1)) (measurable_id.prodMk measurable_const) := by
  unfold onlineWZStepKernel
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  rfl

private lemma measurable_snocWZ {n : ℕ} :
    Measurable (fun p : (W × (Fin n → X × Y)) × (X × Y) ↦
      (p.1.1, Fin.snoc (α := fun _ ↦ X × Y) p.1.2 p.2)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i ↦ ?_)
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

/-- Joint measure of `(W, Z^n)` prior to attaching deterministic estimates. -/
private def onlineWZMeasure (P_W : Measure W) (P_X1 : Measure X) (P_YXW : Kernel (X × W) Y) :
    ∀ {n : ℕ}, OnlineStrategy X Y YHat n →
      (Fin (n - 1) → Kernel (X × YHat) X) → Measure (W × (Fin n → X × Y))
  | 0, _, _ => P_W.map (fun w : W ↦ (w, Fin.elim0))
  | n + 1, ψ, K_X =>
      let ν_prev := onlineWZMeasure P_W P_X1 P_YXW ψ.init
        (fun j : Fin (n - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩)
      (ν_prev ⊗ₘ onlineWZStepKernel P_X1 ψ.init K_X P_YXW).map
        (fun p ↦ (p.1.1, Fin.snoc (α := fun _ ↦ X × Y) p.1.2 p.2))

private instance instIsProbabilityMeasureOnlineWZMeasure {n : ℕ} (P_W : Measure W)
    [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    IsProbabilityMeasure (onlineWZMeasure P_W P_X1 P_YXW ψ K_X) := by
  induction n with
  | zero =>
      dsimp [onlineWZMeasure]
      have hm : Measurable (fun w : W ↦ (w, (Fin.elim0 : Fin 0 → X × Y))) :=
        measurable_id.prodMk (Measurable.of_eval fun j ↦ Fin.elim0 j)
      exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  | succ k ih =>
      dsimp [onlineWZMeasure]
      have _ := ih ψ.init
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
      exact (Measure.isProbabilityMeasure_map_iff measurable_snocWZ.aemeasurable).2 inferInstance

/-- Exact pushforward representation: `onlineMeasure` is the pushforward of `onlineWZMeasure`
along the deterministic estimate-reconstruction map `onlineLiftEst ψ`. -/
private theorem onlineMeasure_eq_map_onlineWZMeasure {n : ℕ} (P_W : Measure W)
    [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    onlineMeasure P_W P_X1 P_YXW ψ K_X =
      (onlineWZMeasure P_W P_X1 P_YXW ψ K_X).map (onlineLiftEst ψ) := by
  induction n with
  | zero =>
      rw [onlineMeasure_zero]
      dsimp [onlineWZMeasure]
      have hm0 : Measurable (fun w : W ↦ (w, (Fin.elim0 : Fin 0 → X × Y))) :=
        measurable_id.prodMk (Measurable.of_eval fun j ↦ Fin.elim0 j)
      rw [Measure.map_map (measurable_onlineLiftEst ψ) hm0]
      congr 1
      funext w
      exact Prod.ext rfl (funext fun j ↦ Fin.elim0 j)
  | succ k ih =>
      let K_prev : Fin (k - 1) → Kernel (X × YHat) X :=
        fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩
      let ν_prev := onlineWZMeasure P_W P_X1 P_YXW ψ.init K_prev
      have _ : IsProbabilityMeasure ν_prev := instIsProbabilityMeasureOnlineWZMeasure
        P_W P_X1 P_YXW ψ.init K_prev
      have ih_prev := ih ψ.init K_prev
      have hsnoc_triple : Measurable (fun p : OnlineSample W X Y YHat k × (X × Y × YHat) ↦
          (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2)) := by
        refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i ↦ ?_)
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          exact measurable_snd
        · intro j
          simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
      rw [onlineMeasure_succ, ih_prev]
      dsimp [onlineWZMeasure]
      rw [Measure.map_map (measurable_onlineLiftEst ψ) measurable_snocWZ]
      ext s hs
      rw [Measure.map_apply hsnoc_triple hs,
        Measure.map_apply ((measurable_onlineLiftEst ψ).comp measurable_snocWZ) hs,
        Measure.compProd_apply (hsnoc_triple hs),
        Measure.compProd_apply (((measurable_onlineLiftEst ψ).comp measurable_snocWZ) hs),
        lintegral_map (Kernel.measurable_kernel_prodMk_left (hsnoc_triple hs))
          (measurable_onlineLiftEst ψ.init)]
      refine lintegral_congr fun wz ↦ ?_
      rw [onlineStepKernel_apply, onlineWZStepKernel_apply, onlineNextObsKernel_onlineLiftEst,
        Measure.compProd_apply ((hsnoc_triple hs).preimage measurable_prodMk_left),
        Measure.compProd_apply
          ((((measurable_onlineLiftEst ψ).comp measurable_snocWZ) hs).preimage
            measurable_prodMk_left)]
      refine lintegral_congr fun x ↦ ?_
      rw [onlineYZKernel_apply]
      have hT : MeasurableSet
          (Prod.mk x ⁻¹' (Prod.mk (onlineLiftEst ψ.init wz) ⁻¹'
            ((fun p : OnlineSample W X Y YHat k × (X × Y × YHat) ↦
              (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2)) ⁻¹' s))) :=
        ((hsnoc_triple hs).preimage measurable_prodMk_left).preimage measurable_prodMk_left
      rw [Measure.prod_apply hT]
      refine (lintegral_congr (g := (Prod.mk x ⁻¹' (Prod.mk wz ⁻¹'
          ((onlineLiftEst ψ ∘ fun p : (W × (Fin k → X × Y)) × (X × Y) ↦
            (p.1.1, Fin.snoc (α := fun _ ↦ X × Y) p.1.2 p.2)) ⁻¹' s))).indicator 1)
          fun y ↦ ?_).trans ?_
      · rw [Measure.dirac_apply' _ (hT.preimage measurable_prodMk_left)]
        have hpt :
            ((onlineLiftEst ψ.init wz).1,
              Fin.snoc (α := fun _ ↦ X × Y × YHat) (onlineLiftEst ψ.init wz).2
                (x, y,
                  ψ.estimator (Fin.last k)
                    (fun j : Fin (Fin.last k).1 ↦
                        (((onlineLiftEst ψ.init wz).2 j).1, ((onlineLiftEst ψ.init wz).2 j).2.1),
                      fun j : Fin (Fin.last k).1 ↦ ((onlineLiftEst ψ.init wz).2 j).2.2, x))) =
              onlineLiftEst ψ (wz.1, Fin.snoc (α := fun _ ↦ X × Y) wz.2 (x, y)) := by
          refine Prod.ext rfl (funext fun i ↦ ?_)
          refine Fin.lastCases ?_ ?_ i
          · simp [onlineLiftEst]
          · intro j
            simp only [onlineLiftEst, Fin.snoc_castSucc, onlineEstFromZ_snoc]
        by_cases hmem : onlineLiftEst ψ (wz.1, Fin.snoc (α := fun _ ↦ X × Y) wz.2 (x, y)) ∈ s
        · have h2 : y ∈ Prod.mk x ⁻¹' (Prod.mk wz ⁻¹'
              ((onlineLiftEst ψ ∘ fun p : (W × (Fin k → X × Y)) × (X × Y) ↦
                (p.1.1, Fin.snoc (α := fun _ ↦ X × Y) p.1.2 p.2)) ⁻¹' s)) := hmem
          refine (Set.indicator_of_mem ?_ 1).trans (Set.indicator_of_mem h2 1).symm
          simp only [mem_preimage]
          exact hpt.symm ▸ hmem
        · have h2 : y ∉ Prod.mk x ⁻¹' (Prod.mk wz ⁻¹'
              ((onlineLiftEst ψ ∘ fun p : (W × (Fin k → X × Y)) × (X × Y) ↦
                (p.1.1, Fin.snoc (α := fun _ ↦ X × Y) p.1.2 p.2)) ⁻¹' s)) := hmem
          refine (Set.indicator_of_notMem ?_ 1).trans (Set.indicator_of_notMem h2 1).symm
          simp only [mem_preimage]
          exact hpt.symm ▸ hmem
      · rw [lintegral_indicator_one
          (((((measurable_onlineLiftEst ψ).comp measurable_snocWZ) hs).preimage
            measurable_prodMk_left).preimage measurable_prodMk_left)]
        rfl

/-- Under `onlineMeasure`, the full estimate sequence `(onlineYHat j ω)_{j < n}` agrees almost
everywhere with `onlineEstFromZ ψ (onlineZAll ω)` whenever `YHat` is standard Borel. -/
theorem onlineYHat_ae_eq_onlineEstFromZ [StandardBorelSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    (fun ω ↦ fun j : Fin n ↦ onlineYHat j ω)
      =ᵐ[onlineMeasure P_W P_X1 P_YXW ψ K_X]
      (fun ω ↦ onlineEstFromZ ψ (onlineZAll ω)) := by
  have hm_lhs : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      fun j : Fin n ↦ onlineYHat j ω) :=
    Measurable.of_eval fun j ↦ measurable_onlineYHat j
  have hm_rhs : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      onlineEstFromZ ψ (onlineZAll ω)) :=
    (measurable_onlineEstFromZ ψ).comp measurable_onlineZAll
  have hmeas_eq : MeasurableSet {ω : OnlineSample W X Y YHat n |
      (fun j : Fin n ↦ onlineYHat j ω) = onlineEstFromZ ψ (onlineZAll ω)} :=
    measurableSet_eq_fun hm_lhs hm_rhs
  rw [Filter.EventuallyEq, ae_iff, onlineMeasure_eq_map_onlineWZMeasure]
  change ((onlineWZMeasure P_W P_X1 P_YXW ψ K_X).map (onlineLiftEst ψ))
      {ω : OnlineSample W X Y YHat n |
        (fun j : Fin n ↦ onlineYHat j ω) = onlineEstFromZ ψ (onlineZAll ω)}ᶜ = 0
  rw [Measure.map_apply (measurable_onlineLiftEst ψ) hmeas_eq.compl]
  have hempty : onlineLiftEst (W := W) ψ ⁻¹' {ω : OnlineSample W X Y YHat n |
      (fun j : Fin n ↦ onlineYHat j ω) = onlineEstFromZ ψ (onlineZAll ω)}ᶜ = ∅ := by
    ext wz
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    funext j
    simp only [onlineYHat_apply, onlineLiftEst]
    congr 1
    funext r
    simp
  rw [hempty, measure_empty]

end EstimateReconstruction

/-! ### Posterior disintegration and `onlinePi =ᵐ onlineCondPosterior` -/

section PosteriorDisintegration

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- One-step Tonelli + `jointYWKernel` identity for `onlineWZStepKernel` when `ν` disintegrates
via `onlineBelief P_W P_YXW k`. -/
private lemma lintegral_onlineWZStep_eq [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {k : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat k)
    (K_X : Fin k → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)]
    {ν : Measure (W × (Fin k → X × Y))} [IsProbabilityMeasure ν]
    (hν : (ν.map Prod.snd) ⊗ₘ
        ((TauCeti.Probability.samplingKernel W).comap
          (onlineBelief P_W P_YXW k) (measurable_onlineBelief P_W P_YXW k)) =
      ν.map Prod.swap)
    {F : (Fin k → X × Y) × X × Y × W → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (p.1.2, p.2.1, p.2.2, p.1.1) ∂ (ν ⊗ₘ onlineWZStepKernel P_X1 ψ K_X P_YXW) =
      ∫⁻ z, ∫⁻ x, ∫⁻ yw, F (z, x, yw.1, yw.2)
        ∂ jointYWKernel P_YXW (onlineBelief P_W P_YXW k z, x)
        ∂ onlineNextObsZKernel P_X1 ψ K_X z ∂ (ν.map Prod.snd) := by
  have _ : IsProbabilityMeasure (ν.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let κX := onlineNextObsZKernel P_X1 ψ K_X
  have hFp : Measurable (fun p : (W × (Fin k → X × Y)) × (X × Y) ↦
      F (p.1.2, p.2.1, p.2.2, p.1.1)) :=
    hF.comp <| ((measurable_snd.comp measurable_fst)).prodMk <|
      (measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))
  rw [Measure.lintegral_compProd hFp]
  have hstep : ∀ wz : W × (Fin k → X × Y),
      (∫⁻ xy, F (wz.2, xy.1, xy.2, wz.1) ∂ onlineWZStepKernel P_X1 ψ K_X P_YXW wz) =
      ∫⁻ x, ∫⁻ y, F (wz.2, x, y, wz.1) ∂ P_YXW (x, wz.1) ∂ κX wz.2 := by
    intro wz
    rw [onlineWZStepKernel_apply, Measure.lintegral_compProd]
    · rfl
    · exact hF.comp (measurable_const.prodMk
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  simp_rw [hstep]
  have hinner_meas : Measurable (fun zw : (Fin k → X × Y) × W ↦
      ∫⁻ x, ∫⁻ y, F (zw.1, x, y, zw.2) ∂ P_YXW (x, zw.2) ∂ κX zw.1) := by
    have hm1 : Measurable (fun p : ((Fin k → X × Y) × W) × X ↦
        ∫⁻ y, F (p.1.1, p.2, y, p.1.2) ∂ P_YXW (p.2, p.1.2)) := by
      let ηY : Kernel (((Fin k → X × Y) × W) × X) Y :=
        P_YXW.comap (fun p ↦ (p.2, p.1.2))
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      exact Measurable.lintegral_kernel_prod_right' (κ := ηY) <|
        hF.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk
            (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).comp measurable_fst))))
    exact Measurable.lintegral_kernel_prod_right' (κ := κX.comap Prod.fst measurable_fst) hm1
  have hswap : (∫⁻ wz, ∫⁻ x, ∫⁻ y, F (wz.2, x, y, wz.1) ∂ P_YXW (x, wz.1) ∂ κX wz.2 ∂ ν) =
      ∫⁻ zw, ∫⁻ x, ∫⁻ y, F (zw.1, x, y, zw.2) ∂ P_YXW (x, zw.2) ∂ κX zw.1 ∂ (ν.map Prod.swap) := by
    rw [lintegral_map hinner_meas measurable_swap]
    rfl
  rw [hswap, ← hν, Measure.lintegral_compProd hinner_meas]
  refine lintegral_congr fun z ↦ ?_
  have hwx_meas : Measurable (fun wx : W × X ↦
      ∫⁻ y, F (z, wx.2, y, wx.1) ∂ P_YXW (wx.2, wx.1)) := by
    let ηY : Kernel (W × X) Y := P_YXW.comap Prod.swap measurable_swap
    exact Measurable.lintegral_kernel_prod_right' (κ := ηY) <|
      hF.comp (measurable_const.prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  simp only [Kernel.comap_apply, TauCeti.Probability.samplingKernel_apply]
  rw [lintegral_lintegral_swap hwx_meas.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hyw_meas : Measurable (fun yw : Y × W ↦ F (z, x, yw.1, yw.2)) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  symm
  rw [jointYWKernel_apply, lintegral_map hyw_meas measurable_swap,
    Measure.lintegral_compProd
      (f := fun a : W × Y ↦ F (z, x, a.swap.1, a.swap.2)) (hyw_meas.comp measurable_swap)]
  rfl

private theorem compProd_onlineWZMeasure_onlineBelief [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    ((onlineWZMeasure P_W P_X1 P_YXW ψ K_X).map Prod.snd) ⊗ₘ
        ((TauCeti.Probability.samplingKernel W).comap
          (onlineBelief P_W P_YXW n) (measurable_onlineBelief P_W P_YXW n)) =
      (onlineWZMeasure P_W P_X1 P_YXW ψ K_X).map Prod.swap := by
  induction n with
  | zero =>
      dsimp [onlineWZMeasure]
      have hm0 : Measurable (fun w : W ↦ (w, (Fin.elim0 : Fin 0 → X × Y))) :=
        measurable_id.prodMk (Measurable.of_eval fun j ↦ Fin.elim0 j)
      rw [Measure.map_map measurable_snd hm0, Measure.map_map measurable_swap hm0]
      have _ : IsProbabilityMeasure (P_W.map (Prod.snd ∘ fun w : W ↦
          (w, (Fin.elim0 : Fin 0 → X × Y)))) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_snd.comp hm0).aemeasurable).2
          inferInstance
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.compProd_apply hs,
        Measure.map_apply (measurable_swap.comp hm0) hs,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_snd.comp hm0)]
      simp only [Function.comp_apply, Kernel.comap_apply, onlineBelief_zero,
        TauCeti.Probability.samplingKernel_apply, Measure.coe_toProbabilityMeasure,
        lintegral_const, measure_univ, mul_one]
      rfl
  | succ k ih =>
      let K_prev : Fin (k - 1) → Kernel (X × YHat) X :=
        fun j ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩
      let ν_k := onlineWZMeasure P_W P_X1 P_YXW ψ.init K_prev
      have _ : IsProbabilityMeasure ν_k :=
        instIsProbabilityMeasureOnlineWZMeasure P_W P_X1 P_YXW ψ.init K_prev
      let κB (m : ℕ) : Kernel (Fin m → X × Y) W :=
        (TauCeti.Probability.samplingKernel W).comap
          (onlineBelief P_W P_YXW m) (measurable_onlineBelief P_W P_YXW m)
      have ih_k : (ν_k.map Prod.snd) ⊗ₘ κB k = ν_k.map Prod.swap := ih ψ.init K_prev
      dsimp [onlineWZMeasure]
      have _ : IsProbabilityMeasure
          ((ν_k ⊗ₘ onlineWZStepKernel P_X1 ψ.init K_X P_YXW).map
            (fun p ↦ (p.1.1, Fin.snoc (α := fun _ ↦ X × Y) p.1.2 p.2))) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_snocWZ (W := W)).aemeasurable).2
          inferInstance
      have _ : IsProbabilityMeasure
          (((ν_k ⊗ₘ onlineWZStepKernel P_X1 ψ.init K_X P_YXW).map
            (fun p ↦ (p.1.1, Fin.snoc (α := fun _ ↦ X × Y) p.1.2 p.2))).map Prod.snd) :=
        (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
      refine Measure.ext fun s hs ↦ ?_
      have hsnoc_meas : Measurable (fun q : (Fin k → X × Y) × X × Y ↦
          Fin.snoc (α := fun _ ↦ X × Y) q.1 (q.2.1, q.2.2)) := by
        refine Measurable.of_eval fun i ↦ ?_
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          exact measurable_snd
        · intro j
          simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply j).comp measurable_fst
      let g : (Fin (k + 1) → X × Y) → ℝ≥0∞ := fun z' ↦ κB (k + 1) z' (Prod.mk z' ⁻¹' s)
      have hg_meas : Measurable g := Kernel.measurable_kernel_prodMk_left hs
      have hF₁ : Measurable (fun q : (Fin k → X × Y) × X × Y × W ↦
          g (Fin.snoc (α := fun _ ↦ X × Y) q.1 (q.2.1, q.2.2.1))) :=
        hg_meas.comp (hsnoc_meas.comp
          (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
      have hF₂ : Measurable (fun q : (Fin k → X × Y) × X × Y × W ↦
          s.indicator (1 : ((Fin (k + 1) → X × Y) × W) → ℝ≥0∞)
            (Fin.snoc (α := fun _ ↦ X × Y) q.1 (q.2.1, q.2.2.1), q.2.2.2)) :=
        (measurable_const.indicator hs).comp <|
          (hsnoc_meas.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))
      rw [Measure.compProd_apply hs,
        Measure.map_map measurable_snd (measurable_snocWZ (W := W)),
        lintegral_map hg_meas (measurable_snd.comp (measurable_snocWZ (W := W))),
        Measure.map_apply measurable_swap hs,
        Measure.map_apply (measurable_snocWZ (W := W)) (measurable_swap hs),
        ← lintegral_indicator_one ((measurable_snocWZ (W := W)) (measurable_swap hs))]
      change (∫⁻ p, g (Fin.snoc (α := fun _ ↦ X × Y) p.1.2 (p.2.1, p.2.2))
          ∂ (ν_k ⊗ₘ onlineWZStepKernel P_X1 ψ.init K_X P_YXW)) =
        ∫⁻ p, s.indicator 1 (Fin.snoc (α := fun _ ↦ X × Y) p.1.2 (p.2.1, p.2.2), p.1.1)
          ∂ (ν_k ⊗ₘ onlineWZStepKernel P_X1 ψ.init K_X P_YXW)
      rw [lintegral_onlineWZStep_eq P_W P_X1 P_YXW ψ.init K_X ih_k hF₁,
        lintegral_onlineWZStep_eq P_W P_X1 P_YXW ψ.init K_X ih_k hF₂]
      refine lintegral_congr fun z ↦ lintegral_congr fun x ↦ ?_
      dsimp only
      let π := onlineBelief P_W P_YXW k z
      have hyw_meas : Measurable (fun yw : Y × W ↦
          s.indicator (1 : ((Fin (k + 1) → X × Y) × W) → ℝ≥0∞)
            (Fin.snoc (α := fun _ ↦ X × Y) z (x, yw.1), yw.2)) :=
        (measurable_const.indicator hs).comp <|
          (hsnoc_meas.comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_fst))).prodMk measurable_snd
      have hg_y : Measurable (fun y : Y ↦ g (Fin.snoc (α := fun _ ↦ X × Y) z (x, y))) :=
        hg_meas.comp (hsnoc_meas.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))
      conv_rhs =>
        rw [← compProd_fst_bayesUpdate P_YXW π x, Measure.lintegral_compProd hyw_meas]
      rw [← lintegral_map hg_y measurable_fst, ← Kernel.fst_apply]
      refine lintegral_congr fun y ↦ ?_
      symm
      change ∫⁻ w, s.indicator 1 (Fin.snoc (α := fun _ ↦ X × Y) z (x, y), w)
          ∂ (jointYWKernel P_YXW).condKernel ((π, x), y) =
        g (Fin.snoc (α := fun _ ↦ X × Y) z (x, y))
      rw [← bayesUpdate_toMeasure P_YXW π x y]
      have hbel : bayesUpdate P_YXW (π, x, y) =
          onlineBelief P_W P_YXW (k + 1) (Fin.snoc (α := fun _ ↦ X × Y) z (x, y)) := by
        simp [π]
      rw [hbel]
      have hsec : (fun w : W ↦
          s.indicator (1 : ((Fin (k + 1) → X × Y) × W) → ℝ≥0∞)
            (Fin.snoc (α := fun _ ↦ X × Y) z (x, y), w)) =
          (Prod.mk (Fin.snoc (α := fun _ ↦ X × Y) z (x, y)) ⁻¹' s).indicator 1 := rfl
      rw [hsec, lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
      simp [g, κB, TauCeti.Probability.samplingKernel_apply]

/-- **Fundamental Online Disintegration Theorem (full trajectory).**
Under `onlineMeasure`, the joint law of `(onlineZAll ω, onlineW ω)` disintegrates over `onlineZAll`
via the recursive Bayes filter `onlineBelief P_W P_YXW n`. -/
theorem compProd_map_onlineZAll_onlineBelief [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ i, IsMarkovKernel (K_X i)] :
    ((onlineMeasure P_W P_X1 P_YXW ψ K_X).map onlineZAll) ⊗ₘ
        ((TauCeti.Probability.samplingKernel W).comap
          (onlineBelief P_W P_YXW n) (measurable_onlineBelief P_W P_YXW n)) =
      (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (fun ω ↦ (onlineZAll ω, onlineW ω)) := by
  rw [onlineMeasure_eq_map_onlineWZMeasure,
    Measure.map_map measurable_onlineZAll (measurable_onlineLiftEst ψ),
    Measure.map_map (measurable_onlineZAll.prodMk measurable_onlineW) (measurable_onlineLiftEst ψ)]
  have h1 : onlineZAll ∘ onlineLiftEst (W := W) ψ = Prod.snd := by
    funext wz
    funext j
    simp [onlineLiftEst]
  have h2 : (fun ω ↦ (onlineZAll ω, onlineW ω)) ∘ onlineLiftEst (W := W) ψ = Prod.swap := by
    funext wz
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · simp [onlineLiftEst]
    · simp [onlineLiftEst]
  rw [h1, h2]
  exact compProd_onlineWZMeasure_onlineBelief P_W P_X1 P_YXW ψ K_X

/-- **Prefix Online Disintegration Theorem.**
For every round `i : Fin n`, the joint law of `(onlineZPrefix i ω, onlineW ω)` under `onlineMeasure`
disintegrates via `onlineBelief P_W P_YXW i.1`. -/
theorem compProd_map_onlineZPrefix_onlineBelief [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) :
    ((onlineMeasure P_W P_X1 P_YXW ψ K_X).map (onlineZPrefix i)) ⊗ₘ
        ((TauCeti.Probability.samplingKernel W).comap
          (onlineBelief P_W P_YXW i.1) (measurable_onlineBelief P_W P_YXW i.1)) =
      (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (fun ω ↦ (onlineZPrefix i ω, onlineW ω)) := by
  have hi_le : i.1 ≤ n := Nat.le_of_lt i.2
  let proj : OnlineSample W X Y YHat n → OnlineSample W X Y YHat i.1 :=
    fun ω ↦ (ω.1, fun j : Fin i.1 ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hi_le⟩)
  have hproj : Measurable proj :=
    measurable_fst.prodMk (Measurable.of_eval fun j : Fin i.1 ↦
      (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hi_le⟩ : Fin n)).comp measurable_snd)
  have hZ : onlineZPrefix i = onlineZAll ∘ proj := by
    funext ω
    funext j
    simp [proj]
  have hZW : (fun ω : OnlineSample W X Y YHat n ↦ (onlineZPrefix i ω, onlineW ω)) =
      (fun ω' : OnlineSample W X Y YHat i.1 ↦ (onlineZAll ω', onlineW ω')) ∘ proj := by
    funext ω
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · simp [proj]
    · simp [proj]
  rw [hZW, hZ, ← Measure.map_map measurable_onlineZAll hproj,
    ← Measure.map_map (measurable_onlineZAll.prodMk measurable_onlineW) hproj,
    map_take_onlineMeasure i.1 hi_le P_W P_X1 P_YXW ψ K_X]
  exact compProd_map_onlineZAll_onlineBelief P_W P_X1 P_YXW (ψ.take i.1 hi_le) _

private lemma measurableSet_diag_probabilityMeasure [MeasurableSpace.CountablyGenerated W] :
    MeasurableSet {pq : ProbabilityMeasure W × ProbabilityMeasure W | pq.1 = pq.2} := by
  let seq : ℕ → Set W := MeasurableSpace.natGeneratingSequence W
  let S : Finset ℕ → Set W := fun t ↦ ⋂ m ∈ t, seq m
  have hS_meas : ∀ t : Finset ℕ, MeasurableSet (S t) := fun t ↦
    MeasurableSet.biInter t.countable_toSet fun m _ ↦
      MeasurableSpace.measurableSet_natGeneratingSequence m
  have hpi : IsPiSystem (range S) := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ -
    refine ⟨t₁ ∪ t₂, ?_⟩
    ext w
    simp only [S, mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun m hm ↦ h m (Or.inl hm), fun m hm ↦ h m (Or.inr hm)⟩,
      fun ⟨h₁, h₂⟩ m hm ↦ hm.elim (h₁ m) (h₂ m)⟩
  have hgen : ‹MeasurableSpace W› = MeasurableSpace.generateFrom (range S) := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence W]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨m, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨{m}, by simp [S, seq]⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, rfl⟩
      exact hS_meas t
  have hset : {pq : ProbabilityMeasure W × ProbabilityMeasure W | pq.1 = pq.2} =
      ⋂ t : Finset ℕ, {pq | (pq.1 : Measure W) (S t) = (pq.2 : Measure W) (S t)} := by
    ext ⟨p, q⟩
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h _ ↦ by rw [h], fun h ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
    refine ext_of_generate_finite (range S) hgen hpi ?_ (by simp)
    rintro _ ⟨t, rfl⟩
    exact h t
  rw [hset]
  refine MeasurableSet.iInter fun t ↦ ?_
  exact measurableSet_eq_fun
    (((Measure.measurable_coe (hS_meas t)).comp measurable_subtype_coe).comp measurable_fst)
    (((Measure.measurable_coe (hS_meas t)).comp measurable_subtype_coe).comp measurable_snd)

/-- **Almost-everywhere posterior identity (`onlinePi =ᵐ onlineCondPosterior`).**
In every round `i : Fin n`, the recursive belief filter $\pi_i(\omega)$ agrees almost everywhere
under `onlineMeasure` with the regular conditional distribution
$\mathbb{P}[W \in \cdot \mid Z^{i-1}]$. -/
theorem onlinePi_ae_eq_onlineCondPosterior [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) :
    onlinePi P_W P_YXW i =ᵐ[onlineMeasure P_W P_X1 P_YXW ψ K_X]
      onlineCondPosterior P_W P_X1 P_YXW ψ K_X i := by
  let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
  let κB : Kernel (Fin i.1 → X × Y) W :=
    (TauCeti.Probability.samplingKernel W).comap
      (onlineBelief P_W P_YXW i.1) (measurable_onlineBelief P_W P_YXW i.1)
  have hcd : condDistrib onlineW (onlineZPrefix i) μ =ᵐ[μ.map (onlineZPrefix i)] κB :=
    condDistrib_ae_eq_of_measure_eq_compProd (measurable_onlineZPrefix i).aemeasurable
      measurable_onlineW.aemeasurable
      (compProd_map_onlineZPrefix_onlineBelief P_W P_X1 P_YXW ψ K_X i).symm
  have hpm : (fun z ↦ onlineBelief P_W P_YXW i.1 z) =ᵐ[μ.map (onlineZPrefix i)]
      (fun z ↦ (condDistrib onlineW (onlineZPrefix i) μ).probabilityMeasure z) := by
    filter_upwards [hcd] with z hz
    apply ProbabilityMeasure.toMeasure_injective
    rw [Kernel.probabilityMeasure_toMeasure, hz]
    simp [κB, TauCeti.Probability.samplingKernel_apply]
  have hmeas_set : MeasurableSet {z : Fin i.1 → X × Y |
      onlineBelief P_W P_YXW i.1 z =
        (condDistrib onlineW (onlineZPrefix i) μ).probabilityMeasure z} :=
    measurableSet_diag_probabilityMeasure.preimage
      ((measurable_onlineBelief P_W P_YXW i.1).prodMk
        (Kernel.measurable_probabilityMeasure _))
  have hae := (ae_map_iff (measurable_onlineZPrefix i).aemeasurable hmeas_set).mp hpm
  filter_upwards [hae] with ω hω
  apply ProbabilityMeasure.toMeasure_injective
  rw [onlineCondPosterior_toMeasure, onlinePi_apply, hω, Kernel.probabilityMeasure_toMeasure]

end PosteriorDisintegration

/-! ### Round-`i` disintegration, Lemma 6 (`lm:cond_ind_W_onLDI`),
and Theorem 4 (`th:loss_onLDI`) -/

section RoundDisintegrationAndLoss

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

private lemma norm_probReal_le_one {V : Type*} [MeasurableSpace V] (μ : Measure V)
    [IsProbabilityMeasure μ] (A : Set V) : ‖μ.real A‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma condExp_preimage_eq_kernel_real {Ω U V : Type*} [mΩ : MeasurableSpace Ω]
    [mU : MeasurableSpace U] [MeasurableSpace V] {P : Measure Ω} [IsFiniteMeasure P]
    {u : Ω → U} {v : Ω → V} (hu : Measurable u) (hv : Measurable v)
    (κ : Kernel U V) [IsMarkovKernel κ]
    (hκ : (P.map u) ⊗ₘ κ = P.map (fun ω ↦ (u ω, v ω)))
    {A : Set V} (hA : MeasurableSet A) :
    P⟦v ⁻¹' A | mU.comap u⟧ =ᵐ[P] fun ω ↦ (κ (u ω)).real A := by
  have hmeas_comap : Measurable[mU.comap u] (fun ω ↦ (κ (u ω)).real A) :=
    ((Kernel.measurable_coe κ hA).comp (Measurable.of_comap_le le_rfl)).ennreal_toReal
  have hg_int : Integrable (fun ω ↦ (κ (u ω)).real A) P :=
    Integrable.of_bound (hmeas_comap.mono hu.comap_le le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ norm_probReal_le_one (κ (u ω)) A)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hu.comap_le
    ((integrable_const (1 : ℝ)).indicator (hv hA))
    (fun _ _ _ ↦ hg_int.integrableOn) ?_
    hmeas_comap.stronglyMeasurable.aestronglyMeasurable).symm
  rintro s ⟨C, hC, rfl⟩ _
  have hlin : ∫⁻ ω in u ⁻¹' C, κ (u ω) A ∂P = (P.map (fun ω ↦ (u ω, v ω))) (C ×ˢ A) := by
    rw [← hκ, Measure.compProd_apply_prod hC hA, Measure.restrict_map hu hC,
      lintegral_map (Kernel.measurable_coe κ hA) hu]
  have h1 : ∫ ω in u ⁻¹' C, (κ (u ω)).real A ∂P =
      (P.map (fun ω ↦ (u ω, v ω))).real (C ×ˢ A) := by
    simp only [measureReal_def, ← hlin]
    exact integral_toReal ((Kernel.measurable_coe κ hA).comp hu).aemeasurable
      (Eventually.of_forall fun ω ↦ measure_lt_top (κ (u ω)) A)
  rw [h1, integral_indicator_const _ (hv hA), smul_eq_mul, mul_one,
    measureReal_restrict_apply (hv hA), measureReal_def,
    Measure.map_apply (hu.prodMk hv) (hC.prod hA), mk_preimage_prod, inter_comm]
  rfl

/-- Deterministic estimates `(YHat_j)_{j ≤ i}` reconstructed from `(Z^{i-1}, X_i)`. -/
private def onlineEstThrough {n : ℕ} (ψ : OnlineStrategy X Y YHat n) (i : Fin n)
    (zx : (Fin i.1 → X × Y) × X) : Fin (i.1 + 1) → YHat :=
  let prev := onlineEstFromZ (ψ.take i.1 (Nat.le_of_lt i.2)) zx.1
  Fin.snoc (α := fun _ ↦ YHat) prev (ψ.estimator i (zx.1, prev, zx.2))

private lemma measurable_onlineEstThrough {n : ℕ} (ψ : OnlineStrategy X Y YHat n) (i : Fin n) :
    Measurable (onlineEstThrough ψ i) := by
  have hprev : Measurable (fun zx : (Fin i.1 → X × Y) × X ↦
      onlineEstFromZ (ψ.take i.1 (Nat.le_of_lt i.2)) zx.1) :=
    (measurable_onlineEstFromZ _).comp measurable_fst
  have hlast : Measurable (fun zx : (Fin i.1 → X × Y) × X ↦
      ψ.estimator i (zx.1, onlineEstFromZ (ψ.take i.1 (Nat.le_of_lt i.2)) zx.1, zx.2)) :=
    (ψ.measurable_estimator i).comp (measurable_fst.prodMk (hprev.prodMk measurable_snd))
  refine Measurable.of_eval fun r ↦ ?_
  refine Fin.lastCases ?_ ?_ r
  · simp only [onlineEstThrough, Fin.snoc_last]
    exact hlast
  · intro j
    simp only [onlineEstThrough, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp hprev

/-- Single-round `lintegral` disintegration at round `i : Fin n` under `onlineMeasure`. -/
private lemma lintegral_onlineRound_eq [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n)
    {Φ : (Fin i.1 → X × Y) × (Fin (i.1 + 1) → YHat) × X × Y × W → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (onlineZPrefix i ω,
        (fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω),
        onlineX i ω, onlineY i ω, onlineW ω)
      ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X =
      ∫⁻ z, ∫⁻ x, ∫⁻ yw, Φ (z, onlineEstThrough ψ i (z, x), x, yw.1, yw.2)
        ∂ jointYWKernel P_YXW (onlineBelief P_W P_YXW i.1 z, x)
        ∂ onlineNextObsZKernel P_X1 (ψ.take i.1 (Nat.le_of_lt i.2))
            (fun j : Fin i.1 ↦ K_X ⟨j.1, by omega⟩) z
        ∂ ((onlineMeasure P_W P_X1 P_YXW ψ K_X).map (onlineZPrefix i)) := by
  let ψ_s := ψ.take (i.1 + 1) i.2
  let K_s : Fin i.1 → Kernel (X × YHat) X := fun j ↦ K_X ⟨j.1, by omega⟩
  let proj : OnlineSample W X Y YHat n → OnlineSample W X Y YHat (i.1 + 1) :=
    fun ω ↦ (ω.1, fun j : Fin (i.1 + 1) ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)
  have hproj : Measurable proj :=
    measurable_fst.prodMk (Measurable.of_eval fun j : Fin (i.1 + 1) ↦
      (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ : Fin n)).comp measurable_snd)
  let tupleS : OnlineSample W X Y YHat (i.1 + 1) →
      (Fin i.1 → X × Y) × (Fin (i.1 + 1) → YHat) × X × Y × W :=
    fun ω' ↦ (onlineZPrefix (Fin.last i.1) ω', (fun j ↦ onlineYHat j ω'),
      onlineX (Fin.last i.1) ω', onlineY (Fin.last i.1) ω', onlineW ω')
  have htupleS : Measurable tupleS :=
    (measurable_onlineZPrefix _).prodMk <|
      (Measurable.of_eval fun j ↦ measurable_onlineYHat j).prodMk <|
        (measurable_onlineX _).prodMk ((measurable_onlineY _).prodMk measurable_onlineW)
  have hLHS_map : ∫⁻ ω, Φ (onlineZPrefix i ω,
        (fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω),
        onlineX i ω, onlineY i ω, onlineW ω)
      ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X =
      ∫⁻ ω', Φ (tupleS ω') ∂ onlineMeasure P_W P_X1 P_YXW ψ_s K_s := by
    have hmap : (onlineMeasure P_W P_X1 P_YXW ψ K_X).map proj =
        onlineMeasure P_W P_X1 P_YXW ψ_s K_s :=
      map_take_onlineMeasure (i.1 + 1) i.2 P_W P_X1 P_YXW ψ K_X
    rw [← hmap, lintegral_map (f := fun ω' ↦ Φ (tupleS ω')) (hΦ.comp htupleS) hproj]
    refine lintegral_congr fun ω ↦ congr_arg Φ ?_
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_)
      (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> simp [tupleS, proj]
  rw [hLHS_map, onlineMeasure_eq_map_onlineWZMeasure,
    lintegral_map (f := fun ω' ↦ Φ (tupleS ω')) (hΦ.comp htupleS) (measurable_onlineLiftEst ψ_s)]
  let K_prev : Fin (i.1 - 1) → Kernel (X × YHat) X :=
    fun j ↦ K_s ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le i.1 1)⟩
  let ν_i := onlineWZMeasure P_W P_X1 P_YXW ψ_s.init K_prev
  have _ : IsProbabilityMeasure ν_i :=
    instIsProbabilityMeasureOnlineWZMeasure P_W P_X1 P_YXW ψ_s.init K_prev
  have hν_i := compProd_onlineWZMeasure_onlineBelief P_W P_X1 P_YXW ψ_s.init K_prev
  dsimp [onlineWZMeasure]
  rw [lintegral_map (f := fun p ↦ Φ (tupleS (onlineLiftEst ψ_s p)))
    ((hΦ.comp htupleS).comp (measurable_onlineLiftEst ψ_s)) (measurable_snocWZ (W := W))]
  have hψ_init : ψ_s.init = ψ.take i.1 (Nat.le_of_lt i.2) := by
    ext r p
    simp [ψ_s]
  let F : (Fin i.1 → X × Y) × X × Y × W → ℝ≥0∞ :=
    fun q ↦ Φ (q.1, onlineEstThrough ψ i (q.1, q.2.1), q.2.1, q.2.2.1, q.2.2.2)
  have hF : Measurable F :=
    hΦ.comp <| measurable_fst.prodMk <|
      ((measurable_onlineEstThrough ψ i).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk <|
        (measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hpt : ∀ p : (W × (Fin i.1 → X × Y)) × (X × Y),
      Φ (tupleS (onlineLiftEst ψ_s (p.1.1, Fin.snoc (α := fun _ ↦ X × Y) p.1.2 p.2))) =
        F (p.1.2, p.2.1, p.2.2, p.1.1) := by
    intro ⟨⟨w, z⟩, ⟨x, y⟩⟩
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext j
      simp only [tupleS, onlineLiftEst, onlineZPrefix_apply]
      change ((Fin.snoc (α := fun _ ↦ X × Y) z (x, y) j.castSucc).1,
          (Fin.snoc (α := fun _ ↦ X × Y) z (x, y) j.castSucc).2) = z j
      simp
    · funext r
      refine Fin.lastCases ?_ ?_ r
      · simp [tupleS, onlineLiftEst, onlineEstThrough, hψ_init, ψ_s]
      · intro j
        simp [tupleS, onlineLiftEst, onlineEstThrough, hψ_init]
    · simp [tupleS, onlineLiftEst]
    · simp [tupleS, onlineLiftEst]
    · simp [tupleS, onlineLiftEst]
  simp_rw [hpt]
  rw [lintegral_onlineWZStep_eq P_W P_X1 P_YXW ψ_s.init K_s hν_i hF]
  have hmapZ : ν_i.map Prod.snd =
      (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (onlineZPrefix i) := by
    have hi_le : i.1 ≤ n := Nat.le_of_lt i.2
    let proj0 : OnlineSample W X Y YHat n → OnlineSample W X Y YHat i.1 :=
      fun ω ↦ (ω.1, fun j : Fin i.1 ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hi_le⟩)
    have hproj0 : Measurable proj0 :=
      measurable_fst.prodMk (Measurable.of_eval fun j : Fin i.1 ↦
        (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hi_le⟩ : Fin n)).comp measurable_snd)
    have hZ0 : onlineZPrefix i = onlineZAll ∘ proj0 := by
      funext ω
      funext j
      simp [proj0]
    have hK : K_prev = fun j : Fin (i.1 - 1) ↦
        K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right hi_le 1)⟩ := rfl
    rw [hZ0, ← Measure.map_map measurable_onlineZAll hproj0,
      map_take_onlineMeasure i.1 hi_le P_W P_X1 P_YXW ψ K_X,
      onlineMeasure_eq_map_onlineWZMeasure,
      Measure.map_map measurable_onlineZAll (measurable_onlineLiftEst _), ← hψ_init, ← hK]
    congr 1
    funext wz
    funext j
    simp [onlineLiftEst]
  rw [hmapZ, hψ_init]

/-- **Lemma 6 (`lm:cond_ind_W_onLDI`, stronger prefix-inclusive form).**
In round `i : Fin n`, the parameter $W$ and the triple $(Z^{i-1}, X_i, \widehat{Y}^i)$ are
conditionally independent given $Z^{i-1}$ under `onlineMeasure`. -/
theorem online_condIndepFun_W_prefix_obs_est [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) :
    CondIndepFun (MeasurableSpace.comap (onlineZPrefix i) inferInstance)
      (measurable_onlineZPrefix i).comap_le onlineW
      (fun ω ↦ (onlineZPrefix i ω, onlineX i ω,
        fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X) := by
  let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
  let Z_i := onlineZPrefix (W := W) (X := X) (Y := Y) (YHat := YHat) i
  let G_i : OnlineSample W X Y YHat n →
      (Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat) :=
    fun ω ↦ (Z_i ω, onlineX i ω,
      fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω)
  have hZ : Measurable Z_i := measurable_onlineZPrefix i
  have hG : Measurable G_i :=
    hZ.prodMk ((measurable_onlineX i).prodMk
      (Measurable.of_eval fun j ↦ measurable_onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩))
  let κB : Kernel (Fin i.1 → X × Y) W :=
    (TauCeti.Probability.samplingKernel W).comap
      (onlineBelief P_W P_YXW i.1) (measurable_onlineBelief P_W P_YXW i.1)
  let κX := onlineNextObsZKernel P_X1 (ψ.take i.1 (Nat.le_of_lt i.2))
    (fun j : Fin i.1 ↦ K_X ⟨j.1, by omega⟩)
  let γ : (Fin i.1 → X × Y) × X → (Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat) :=
    fun zx ↦ (zx.1, zx.2, onlineEstThrough ψ i zx)
  have hγ : Measurable γ :=
    measurable_fst.prodMk (measurable_snd.prodMk (measurable_onlineEstThrough ψ i))
  let κG : Kernel (Fin i.1 → X × Y) ((Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat)) :=
    (Kernel.id ×ₖ κX).map γ
  have _ : IsMarkovKernel κG := Kernel.IsMarkovKernel.map _ hγ
  have _ : IsProbabilityMeasure (μ.map Z_i) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hjoint : (μ.map Z_i) ⊗ₘ (κB ×ₖ κG) = μ.map (fun ω ↦ (Z_i ω, (onlineW ω, G_i ω))) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.compProd_apply hs, Measure.map_apply (hZ.prodMk (measurable_onlineW.prodMk hG)) hs,
      ← lintegral_indicator_one ((hZ.prodMk (measurable_onlineW.prodMk hG)) hs)]
    let Φ : (Fin i.1 → X × Y) × (Fin (i.1 + 1) → YHat) × X × Y × W → ℝ≥0∞ :=
      fun q ↦ s.indicator 1 (q.1, (q.2.2.2.2, (q.1, q.2.2.1, q.2.1)))
    have hΦ : Measurable Φ :=
      (measurable_const.indicator hs).comp <| measurable_fst.prodMk <|
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_fst.prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_fst.comp measurable_snd)))
    change (∫⁻ z, (κB ×ₖ κG) z (Prod.mk z ⁻¹' s) ∂ (μ.map Z_i)) =
      ∫⁻ ω, Φ (Z_i ω, (fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω),
        onlineX i ω, onlineY i ω, onlineW ω) ∂μ
    rw [lintegral_onlineRound_eq P_W P_X1 P_YXW ψ K_X i hΦ]
    refine lintegral_congr fun z ↦ ?_
    have hsec : MeasurableSet (Prod.mk z ⁻¹' s) := hs.preimage measurable_prodMk_left
    have hκG_z : κG z = (κX z).map (fun x ↦ γ (z, x)) := by
      rw [Kernel.map_apply _ hγ, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hγ measurable_prodMk_left]
      rfl
    have h_ind_w : ∀ x0 : X,
        (∫⁻ yw, Φ (z, onlineEstThrough ψ i (z, x0), x0, yw.1, yw.2)
          ∂ jointYWKernel P_YXW (onlineBelief P_W P_YXW i.1 z, x0)) =
        ∫⁻ w, s.indicator 1 (z, (w, γ (z, x0))) ∂ (κB z) := by
      intro x0
      have hw_meas : Measurable (fun w : W ↦
          s.indicator (1 : ((Fin i.1 → X × Y) × W ×
            ((Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat))) → ℝ≥0∞)
            (z, (w, γ (z, x0)))) :=
        (measurable_const.indicator hs).comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      have hΦ_eq : (fun yw : Y × W ↦ Φ (z, onlineEstThrough ψ i (z, x0), x0, yw.1, yw.2)) =
          fun yw : Y × W ↦ s.indicator 1 (z, (yw.2, γ (z, x0))) := rfl
      rw [jointYWKernel_apply, hΦ_eq,
        lintegral_map (f := fun yw : Y × W ↦ s.indicator 1 (z, (yw.2, γ (z, x0))))
          (hw_meas.comp measurable_snd) measurable_swap]
      change (∫⁻ wy : W × Y, s.indicator 1 (z, (wy.1, γ (z, x0)))
          ∂ ((onlineBelief P_W P_YXW i.1 z : Measure W) ⊗ₘ
            P_YXW.comap (fun w : W ↦ (x0, w)) (measurable_const.prodMk measurable_id))) = _
      rw [Measure.lintegral_compProd
          (f := fun wy : W × Y ↦ s.indicator 1 (z, (wy.1, γ (z, x0))))
          (hw_meas.comp measurable_fst)]
      simp [κB, TauCeti.Probability.samplingKernel_apply]
    have houter_meas : Measurable (fun g0 : (Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat) ↦
        ∫⁻ w, (Prod.swap ⁻¹' (Prod.mk z ⁻¹' s)).indicator (fun _ ↦ 1) (g0, w) ∂ (κB z)) :=
      Measurable.lintegral_kernel_prod_right' (κ := Kernel.const _ (κB z))
        (measurable_const.indicator (measurable_swap hsec))
    rw [Kernel.prod_apply, hκG_z, ← Measure.prod_swap,
      Measure.map_apply measurable_swap hsec,
      ← lintegral_indicator_one (measurable_swap hsec)]
    change (∫⁻ a, (Prod.swap ⁻¹' (Prod.mk z ⁻¹' s)).indicator (fun _ ↦ 1) a
        ∂ ((κX z).map (fun x ↦ γ (z, x))).prod (κB z)) = _
    rw [lintegral_prod _ (measurable_const.indicator (measurable_swap hsec)).aemeasurable,
      lintegral_map
        (f := fun g0 ↦ ∫⁻ w, (Prod.swap ⁻¹' (Prod.mk z ⁻¹' s)).indicator (fun _ ↦ 1) (g0, w)
          ∂ (κB z))
        houter_meas (by fun_prop : Measurable fun x ↦ γ (z, x))]
    refine lintegral_congr fun x ↦ ?_
    rw [h_ind_w x]
    rfl
  have hκB : (μ.map Z_i) ⊗ₘ κB = μ.map (fun ω ↦ (Z_i ω, onlineW ω)) :=
    compProd_map_onlineZPrefix_onlineBelief P_W P_X1 P_YXW ψ K_X i
  have hκG : (μ.map Z_i) ⊗ₘ κG = μ.map (fun ω ↦ (Z_i ω, G_i ω)) := by
    refine Measure.ext fun s hs ↦ ?_
    let m_proj : (Fin i.1 → X × Y) × W ×
        ((Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat)) →
        (Fin i.1 → X × Y) × ((Fin i.1 → X × Y) × X × (Fin (i.1 + 1) → YHat)) :=
      fun p ↦ (p.1, p.2.2)
    have hm_proj : Measurable m_proj :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hrhs := congr_arg (fun ν : Measure _ ↦ ν (m_proj ⁻¹' s)) hjoint
    rw [Measure.map_apply (hZ.prodMk (measurable_onlineW.prodMk hG)) (hm_proj hs),
      Measure.compProd_apply (hm_proj hs)] at hrhs
    have hpre_eq : (fun ω ↦ (Z_i ω, onlineW ω, G_i ω)) ⁻¹' (m_proj ⁻¹' s) =
        (fun ω ↦ (Z_i ω, G_i ω)) ⁻¹' s := rfl
    rw [hpre_eq] at hrhs
    rw [Measure.compProd_apply hs, Measure.map_apply (hZ.prodMk hG) hs, ← hrhs]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply]
    have hprod_pre : Prod.mk z ⁻¹' (m_proj ⁻¹' s) = univ ×ˢ (Prod.mk z ⁻¹' s) := by
      ext ⟨w, g⟩; simp [m_proj]
    rw [hprod_pre, Measure.prod_prod, measure_univ, one_mul]
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_onlineW hG]
  intro s t hs ht
  have hW_ce := condExp_preimage_eq_kernel_real hZ measurable_onlineW κB hκB hs
  have hG_ce := condExp_preimage_eq_kernel_real hZ hG κG hκG ht
  have hWG_ce := condExp_preimage_eq_kernel_real hZ (measurable_onlineW.prodMk hG)
    (κB ×ₖ κG) hjoint (hs.prod ht)
  have hinter : onlineW ⁻¹' s ∩ G_i ⁻¹' t = (fun ω ↦ (onlineW ω, G_i ω)) ⁻¹' (s ×ˢ t) := rfl
  rw [hinter]
  filter_upwards [hW_ce, hG_ce, hWG_ce] with ω h1 h2 h3
  rw [h1, h2, h3, Kernel.prod_apply, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]

/-- **Lemma 6 (`lm:cond_ind_W_onLDI`).**
In online learning for dynamic inference, in round `i : Fin n`, the kernel parameter $W$ is
conditionally independent of the current observation $X_i$ and the estimates $\widehat{Y}^i$ up to
round $i$ given the past observations $Z^{i-1}$. -/
theorem online_condIndepFun_W_obs_est [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace YHat] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) :
    CondIndepFun (MeasurableSpace.comap (onlineZPrefix i) inferInstance)
      (measurable_onlineZPrefix i).comap_le onlineW
      (fun ω ↦ (onlineX i ω,
        fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X) :=
  (online_condIndepFun_W_prefix_obs_est P_W P_X1 P_YXW ψ K_X i).comp
    measurable_id measurable_snd

/-- Conditioning tuple $(Z^{i-1}, \widehat{Y}^{i-1}, X_i)$ of Theorem 4's proof (Appendix H). -/
def onlineRoundCondPrefix {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    (Fin i.1 → X × Y) × (Fin i.1 → YHat) × X :=
  (onlineZPrefix i ω, fun j : Fin i.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω, onlineX i ω)

@[fun_prop]
lemma measurable_onlineRoundCondPrefix {n : ℕ} (i : Fin n) :
    Measurable (onlineRoundCondPrefix (W := W) (X := X) (Y := Y) (YHat := YHat) i) :=
  (measurable_onlineZPrefix i).prodMk <|
    (Measurable.of_eval fun j : Fin i.1 ↦
      measurable_onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩).prodMk (measurable_onlineX i)

omit [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] in
/-- Definitional unfolding of `onlineRoundCondPrefix`. -/
lemma onlineRoundCondPrefix_def {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    onlineRoundCondPrefix i ω =
      (onlineZPrefix i ω, fun j : Fin i.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω,
        onlineX i ω) := by
  rfl

omit [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] in
/-- First projection of `onlineRoundCondPrefix`. -/
lemma onlineRoundCondPrefix_fst {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    (onlineRoundCondPrefix i ω).1 = onlineZPrefix i ω := by
  rfl

omit [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] in
/-- Observation component of `onlineRoundCondPrefix`. -/
lemma onlineRoundCondPrefix_snd_snd {n : ℕ} (i : Fin n) (ω : OnlineSample W X Y YHat n) :
    (onlineRoundCondPrefix i ω).2.2 = onlineX i ω := by
  rfl

private theorem compProd_map_onlineRoundCondPrefix_onlineY [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) :
    ((onlineMeasure P_W P_X1 P_YXW ψ K_X).map (onlineRoundCondPrefix i)) ⊗ₘ
        ((jointYWKernel P_YXW).fst.comap
          (fun h : (Fin i.1 → X × Y) × (Fin i.1 → YHat) × X ↦
            (onlineBelief P_W P_YXW i.1 h.1, h.2.2))
          (((measurable_onlineBelief P_W P_YXW i.1).comp measurable_fst).prodMk
            (measurable_snd.comp measurable_snd))) =
      (onlineMeasure P_W P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (onlineRoundCondPrefix i ω, onlineY i ω)) := by
  let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
  let H_i := onlineRoundCondPrefix (W := W) (X := X) (Y := Y) (YHat := YHat) i
  have hH : Measurable H_i := measurable_onlineRoundCondPrefix i
  have _ : IsProbabilityMeasure (μ.map H_i) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  let ηY : Kernel ((Fin i.1 → X × Y) × (Fin i.1 → YHat) × X) Y :=
    (jointYWKernel P_YXW).fst.comap
      (fun h ↦ (onlineBelief P_W P_YXW i.1 h.1, h.2.2))
      (((measurable_onlineBelief P_W P_YXW i.1).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  refine Measure.ext fun s hs ↦ ?_
  let g : (Fin i.1 → X × Y) × (Fin i.1 → YHat) × X → ℝ≥0∞ := fun h ↦ ηY h (Prod.mk h ⁻¹' s)
  have hg : Measurable g := Kernel.measurable_kernel_prodMk_left hs
  have hinit_meas : Measurable (Fin.init : (Fin (i.1 + 1) → YHat) → (Fin i.1 → YHat)) :=
    Measurable.of_eval fun j : Fin i.1 ↦ measurable_pi_apply j.castSucc
  let Φ₁ : (Fin i.1 → X × Y) × (Fin (i.1 + 1) → YHat) × X × Y × W → ℝ≥0∞ :=
    fun q ↦ g (q.1, Fin.init q.2.1, q.2.2.1)
  have hΦ₁ : Measurable Φ₁ :=
    hg.comp (measurable_fst.prodMk ((hinit_meas.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  let Φ₂ : (Fin i.1 → X × Y) × (Fin (i.1 + 1) → YHat) × X × Y × W → ℝ≥0∞ :=
    fun q ↦ s.indicator 1 ((q.1, Fin.init q.2.1, q.2.2.1), q.2.2.2.1)
  have hΦ₂ : Measurable Φ₂ :=
    (measurable_const.indicator hs).comp <|
      (measurable_fst.prodMk ((hinit_meas.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  rw [Measure.compProd_apply hs, lintegral_map hg hH,
    Measure.map_apply (hH.prodMk (measurable_onlineY i)) hs,
    ← lintegral_indicator_one ((hH.prodMk (measurable_onlineY i)) hs)]
  have h1 : (∫⁻ ω, g (H_i ω) ∂μ) =
      ∫⁻ ω, Φ₁ (onlineZPrefix i ω,
        (fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω),
        onlineX i ω, onlineY i ω, onlineW ω) ∂μ := rfl
  have h2 : (∫⁻ ω, ((fun ω ↦ (H_i ω, onlineY i ω)) ⁻¹' s).indicator 1 ω ∂μ) =
      ∫⁻ ω, Φ₂ (onlineZPrefix i ω,
        (fun j : Fin (i.1 + 1) ↦ onlineYHat ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω),
        onlineX i ω, onlineY i ω, onlineW ω) ∂μ := rfl
  rw [h1, h2, lintegral_onlineRound_eq P_W P_X1 P_YXW ψ K_X i hΦ₁,
    lintegral_onlineRound_eq P_W P_X1 P_YXW ψ K_X i hΦ₂]
  refine lintegral_congr fun z ↦ lintegral_congr fun x ↦ ?_
  dsimp only [Φ₁, Φ₂, g, ηY]
  let h0 := (z, Fin.init (onlineEstThrough ψ i (z, x)), x)
  simp only [lintegral_const, measure_univ, mul_one, Kernel.comap_apply, Kernel.fst_apply]
  rw [Measure.map_apply measurable_fst (hs.preimage measurable_prodMk_left),
    ← lintegral_indicator_one (measurable_fst (hs.preimage measurable_prodMk_left))]
  rfl

private lemma round_real_fn_ae_eq {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n) {F : (Fin i.1 → X × Y) × X × Y × YHat → ℝ} (hF : Measurable F) :
    (fun ω ↦ F (onlineZPrefix i ω, onlineX i ω, onlineY i ω, onlineYHat i ω))
      =ᵐ[onlineMeasure P_W P_X1 P_YXW ψ K_X]
      (fun ω ↦ F (onlineZPrefix i ω, onlineX i ω, onlineY i ω,
        ψ.estimator i (onlineRoundCondPrefix i ω))) := by
  have hm1 : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      F (onlineZPrefix i ω, onlineX i ω, onlineY i ω, onlineYHat i ω)) :=
    hF.comp ((measurable_onlineZPrefix i).prodMk ((measurable_onlineX i).prodMk
      ((measurable_onlineY i).prodMk (measurable_onlineYHat i))))
  have hm2 : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      F (onlineZPrefix i ω, onlineX i ω, onlineY i ω,
        ψ.estimator i (onlineRoundCondPrefix i ω))) :=
    hF.comp ((measurable_onlineZPrefix i).prodMk ((measurable_onlineX i).prodMk
      ((measurable_onlineY i).prodMk
        ((ψ.measurable_estimator i).comp (measurable_onlineRoundCondPrefix i)))))
  have hmeas_eq : MeasurableSet {ω : OnlineSample W X Y YHat n |
      F (onlineZPrefix i ω, onlineX i ω, onlineY i ω, onlineYHat i ω) =
        F (onlineZPrefix i ω, onlineX i ω, onlineY i ω,
          ψ.estimator i (onlineRoundCondPrefix i ω))} :=
    measurableSet_eq_fun hm1 hm2
  rw [Filter.EventuallyEq, ae_iff, onlineMeasure_eq_map_onlineWZMeasure]
  change ((onlineWZMeasure P_W P_X1 P_YXW ψ K_X).map (onlineLiftEst ψ))
      {ω : OnlineSample W X Y YHat n |
        F (onlineZPrefix i ω, onlineX i ω, onlineY i ω, onlineYHat i ω) =
          F (onlineZPrefix i ω, onlineX i ω, onlineY i ω,
            ψ.estimator i (onlineRoundCondPrefix i ω))}ᶜ = 0
  rw [Measure.map_apply (measurable_onlineLiftEst ψ) hmeas_eq.compl]
  have hempty : onlineLiftEst (W := W) ψ ⁻¹' {ω : OnlineSample W X Y YHat n |
      F (onlineZPrefix i ω, onlineX i ω, onlineY i ω, onlineYHat i ω) =
        F (onlineZPrefix i ω, onlineX i ω, onlineY i ω,
          ψ.estimator i (onlineRoundCondPrefix i ω))}ᶜ = ∅ := by
    ext ⟨w, z⟩
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    simp only [onlineLiftEst, onlineRoundCondPrefix, onlineYHat_apply, onlineX_apply]
    -- Show `onlineEstFromZ ψ z i = ψ.estimator i (...)` by taking the `(i.1 + 1)` prefix
    have htake := congr_fun (onlineEstFromZ_take (i.1 + 1) i.2 ψ z) (Fin.last i.1)
    have hi_eq : (⟨(Fin.last i.1).1, Nat.lt_of_lt_of_le (Fin.last i.1).2 i.2⟩ : Fin n) = i :=
      Fin.ext rfl
    rw [hi_eq] at htake
    rw [← htake, onlineEstFromZ_succ, Fin.snoc_last]
    have hinit_take : (ψ.take (i.1 + 1) i.2).init = ψ.take i.1 (Nat.le_of_lt i.2) := by
      ext r p
      simp
    have hz_init : Fin.init (fun j : Fin (i.1 + 1) ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩) =
        fun j : Fin i.1 ↦ z ⟨j.1, Nat.lt_trans j.2 i.2⟩ := rfl
    rw [hinit_take, hz_init, OnlineStrategy.take_estimator]
    have hprev_take := onlineEstFromZ_take i.1 (Nat.le_of_lt i.2) ψ z
    have hZ_eq : onlineZPrefix i (w, fun j ↦ ((z j).1, (z j).2, onlineEstFromZ ψ z j)) =
        fun j : Fin i.1 ↦ z ⟨j.1, Nat.lt_trans j.2 i.2⟩ :=
      funext fun j ↦ by simp
    rw [← hprev_take, hZ_eq]
    rfl
  rw [hempty, measure_empty]

private lemma integral_jointYWKernel_fst_loss
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (π : ProbabilityMeasure W) (x : X) (yhat : YHat)
    (hInt : Integrable (fun y : Y ↦ ℓ (x, y, yhat)) ((jointYWKernel P_YXW).fst (π, x))) :
    ∫ y, ℓ (x, y, yhat) ∂ (jointYWKernel P_YXW).fst (π, x) =
      posteriorExpectedLoss P_YXW ℓ π x yhat := by
  have hy : Measurable (fun y : Y ↦ ℓ (x, y, yhat)) :=
    hℓ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  rw [Kernel.fst_apply, jointYWKernel_apply, Measure.map_map measurable_fst measurable_swap] at hInt
  have hcomp : (Prod.fst ∘ (Prod.swap : W × Y → Y × W)) = Prod.snd := rfl
  rw [hcomp, integrable_map_measure hy.aestronglyMeasurable measurable_snd.aemeasurable] at hInt
  rw [Kernel.fst_apply, jointYWKernel_apply, Measure.map_map measurable_fst measurable_swap,
    hcomp, integral_map measurable_snd.aemeasurable hy.aestronglyMeasurable]
  exact (posteriorExpectedLoss_eq_integral_compProd P_YXW π x yhat hInt).symm

/-- **Conditional expectation identity for single-round online loss (Appendix H,
Eqs. `eq:pf_onLDI_loss_1`–`eq:pf_onLDI_loss_2`).**
Conditioning the round-`i` loss $\ell(X_i, Y_i, \widehat{Y}_i)$ on $(Z^{i-1}, \widehat{Y}^{i-1},
X_i)$ yields $\tilde{\ell}(\pi_i, X_i, \widehat{Y}_i)$ almost everywhere under `onlineMeasure`. -/
theorem online_condExp_roundLoss_ae_eq [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n)
    (hInt : Integrable (fun ω ↦ ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X)) :
    (onlineMeasure P_W P_X1 P_YXW ψ K_X)[fun ω ↦ ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω) |
        MeasurableSpace.comap (onlineRoundCondPrefix i) inferInstance]
      =ᵐ[onlineMeasure P_W P_X1 P_YXW ψ K_X]
      fun ω ↦ posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW i ω)
        (onlineX i ω) (onlineYHat i ω) := by
  let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
  let H_i := onlineRoundCondPrefix (W := W) (X := X) (Y := Y) (YHat := YHat) i
  have hH : Measurable H_i := measurable_onlineRoundCondPrefix i
  have _ : IsProbabilityMeasure (μ.map H_i) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  let ηY : Kernel ((Fin i.1 → X × Y) × (Fin i.1 → YHat) × X) Y :=
    (jointYWKernel P_YXW).fst.comap
      (fun h ↦ (onlineBelief P_W P_YXW i.1 h.1, h.2.2))
      (((measurable_onlineBelief P_W P_YXW i.1).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  have hdis := compProd_map_onlineRoundCondPrefix_onlineY P_W P_X1 P_YXW ψ K_X i
  have hae_f := round_real_fn_ae_eq P_W P_X1 P_YXW ψ K_X i
    (F := fun q ↦ ℓ (q.2.1, q.2.2.1, q.2.2.2)) (hℓ.comp measurable_snd)
  have hae_g := round_real_fn_ae_eq P_W P_X1 P_YXW ψ K_X i
    (F := fun q ↦ posteriorExpectedLoss P_YXW ℓ (onlineBelief P_W P_YXW i.1 q.1) q.2.1 q.2.2.2)
    ((measurable_posteriorExpectedLoss P_YXW hℓ).comp
      (((measurable_onlineBelief P_W P_YXW i.1).comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  let Φ : ((Fin i.1 → X × Y) × (Fin i.1 → YHat) × X) × Y → ℝ :=
    fun hy ↦ ℓ (hy.1.2.2, hy.2, ψ.estimator i hy.1)
  have hΦ_meas : Measurable Φ :=
    hℓ.comp (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
      (measurable_snd.prodMk ((ψ.measurable_estimator i).comp measurable_fst)))
  have hInt_det : Integrable (fun ω ↦ Φ (H_i ω, onlineY i ω)) μ := hInt.congr hae_f
  have hInt_cp : Integrable Φ ((μ.map H_i) ⊗ₘ ηY) := by
    rw [hdis, integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hH.prodMk (measurable_onlineY i)).aemeasurable]
    exact hInt_det
  have hae_slice : ∀ᵐ h ∂ (μ.map H_i), Integrable (fun y ↦ Φ (h, y)) (ηY h) :=
    (Measure.integrable_compProd_iff hΦ_meas.aestronglyMeasurable).mp hInt_cp |>.1
  let G_det : ((Fin i.1 → X × Y) × (Fin i.1 → YHat) × X) → ℝ :=
    fun h ↦ posteriorExpectedLoss P_YXW ℓ (onlineBelief P_W P_YXW i.1 h.1) h.2.2 (ψ.estimator i h)
  have hG_meas : Measurable G_det :=
    (measurable_posteriorExpectedLoss P_YXW hℓ).comp <|
      ((measurable_onlineBelief P_W P_YXW i.1).comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_snd).prodMk (ψ.measurable_estimator i))
  have hae_G_eq : (fun h ↦ ∫ y, Φ (h, y) ∂ ηY h) =ᵐ[μ.map H_i] G_det := by
    filter_upwards [hae_slice] with h hh
    exact integral_jointYWKernel_fst_loss P_YXW hℓ (onlineBelief P_W P_YXW i.1 h.1)
      h.2.2 (ψ.estimator i h) hh
  have hG_int_map : Integrable G_det (μ.map H_i) :=
    (hInt_cp.integral_compProd).congr hae_G_eq
  have hG_int : Integrable (fun ω ↦ G_det (H_i ω)) μ :=
    (integrable_map_measure hG_meas.aestronglyMeasurable hH.aemeasurable).mp hG_int_map
  have hG_sm : StronglyMeasurable[MeasurableSpace.comap H_i inferInstance]
      (fun ω ↦ G_det (H_i ω)) :=
    (hG_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hce_det : μ[fun ω ↦ Φ (H_i ω, onlineY i ω) |
      MeasurableSpace.comap H_i inferInstance] =ᵐ[μ] fun ω ↦ G_det (H_i ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hH.comap_le hInt_det
      (fun _ _ _ ↦ hG_int.integrableOn) ?_ hG_sm.aestronglyMeasurable).symm
    rintro s ⟨E, hE, rfl⟩ _
    have hLHS : ∫ ω in H_i ⁻¹' E, G_det (H_i ω) ∂μ = ∫ h in E, G_det h ∂(μ.map H_i) := by
      rw [← integral_indicator (hH hE), ← integral_indicator hE,
        integral_map hH.aemeasurable (hG_meas.indicator hE).aestronglyMeasurable]
      rfl
    have hRHS : ∫ ω in H_i ⁻¹' E, Φ (H_i ω, onlineY i ω) ∂μ =
        ∫ hy in E ×ˢ univ, Φ hy ∂((μ.map H_i) ⊗ₘ ηY) := by
      have hpre : H_i ⁻¹' E = (fun ω ↦ (H_i ω, onlineY i ω)) ⁻¹' (E ×ˢ univ) := by
        ext ω
        simp
      rw [hdis, hpre, ← integral_indicator ((hH.prodMk (measurable_onlineY i))
          (hE.prod MeasurableSet.univ)),
        ← integral_indicator (hE.prod MeasurableSet.univ),
        integral_map (hH.prodMk (measurable_onlineY i)).aemeasurable
          (hΦ_meas.indicator (hE.prod MeasurableSet.univ)).aestronglyMeasurable]
      rfl
    rw [hLHS, hRHS, Measure.setIntegral_compProd hE MeasurableSet.univ hInt_cp.integrableOn]
    refine setIntegral_congr_ae hE ?_
    filter_upwards [hae_G_eq] with h hh _
    simpa using hh.symm
  have hae_g' : (fun ω ↦ G_det (H_i ω)) =ᵐ[μ] fun ω ↦
      posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW i ω) (onlineX i ω) (onlineYHat i ω) := by
    filter_upwards [hae_g] with ω hω
    simpa only [G_det, H_i, onlineRoundCondPrefix, onlinePi_apply] using hω.symm
  exact (condExp_congr_ae hae_f).trans (hce_det.trans hae_g')

/-- Single-round integrability of `posteriorExpectedLoss` from integrability of `ℓ` under
`onlineMeasure`. -/
theorem integrable_online_posteriorExpectedLoss [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n)
    (hInt : Integrable (fun ω ↦ ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X)) :
    Integrable (fun ω ↦ posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW i ω)
        (onlineX i ω) (onlineYHat i ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X) :=
  integrable_condExp.congr (online_condExp_roundLoss_ae_eq P_W P_X1 P_YXW hℓ ψ K_X i hInt)

/-- Single-round expectation identity $\mathbb{E}[\ell(X_i, Y_i, \widehat{Y}_i)] =
\mathbb{E}[\tilde{\ell}(\pi_i, X_i, \widehat{Y}_i)]$. -/
theorem integral_online_roundLoss_eq [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (i : Fin n)
    (hInt : Integrable (fun ω ↦ ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X)) :
    (∫ ω, ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω)
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) =
      ∫ ω, posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW i ω)
        (onlineX i ω) (onlineYHat i ω)
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X := by
  rw [← integral_condExp (measurable_onlineRoundCondPrefix i).comap_le]
  exact integral_congr_ae (online_condExp_roundLoss_ae_eq P_W P_X1 P_YXW hℓ ψ K_X i hInt)

/-- **Theorem 4 (`th:loss_onLDI`, integrable form).**
For any online-learned estimation strategy $\psi^n$ with round-wise integrable losses, its original
inference loss equals the posterior-reduced online loss $J(\psi^n)$. -/
theorem onlineInferenceLoss_eq_onlineReducedLoss [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (hInt : ∀ i : Fin n, Integrable (fun ω ↦ ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X)) :
    onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X =
      onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  rw [onlineInferenceLoss_def, onlineReducedLoss_def,
    MeasureTheory.integral_finsetSum _ (fun i _ ↦ hInt i),
    MeasureTheory.integral_finsetSum _ (fun i _ ↦
      integrable_online_posteriorExpectedLoss P_W P_X1 P_YXW hℓ ψ K_X i (hInt i))]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_online_roundLoss_eq P_W P_X1 P_YXW hℓ ψ K_X i (hInt i)

/-- **Theorem 4 (`th:loss_onLDI`, bounded-loss form).**
Under a uniform bound $|\ell(q)| \le M$, `onlineInferenceLoss` equals `onlineReducedLoss` for every
online-learned estimation strategy $\psi^n$. -/
theorem onlineInferenceLoss_eq_onlineReducedLoss_of_bdd [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X =
      onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  obtain ⟨M, hM⟩ := hbdd
  refine onlineInferenceLoss_eq_onlineReducedLoss P_W P_X1 P_YXW hℓ ψ K_X fun i ↦ ?_
  have hm : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω)) :=
    hℓ.comp ((measurable_onlineX i).prodMk
      ((measurable_onlineY i).prodMk (measurable_onlineYHat i)))
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM _)

/-- **Theorem 4 (`th:loss_onLDI`, regular conditional posterior form).**
Equivalent formulation of Theorem 4 written directly in terms of
$\pi_i(\cdot) = \mathbb{P}[W \in \cdot \mid Z^{i-1}]$ (`onlineCondPosterior`). -/
theorem onlineInferenceLoss_eq_condPosterior_loss [StandardBorelSpace W] [Nonempty W]
    [StandardBorelSpace Y] {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (hInt : ∀ i : Fin n, Integrable (fun ω ↦ ℓ (onlineX i ω, onlineY i ω, onlineYHat i ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X)) :
    onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X =
      ∫ ω, (∑ i : Fin n,
          posteriorExpectedLoss P_YXW ℓ (onlineCondPosterior P_W P_X1 P_YXW ψ K_X i ω)
            (onlineX i ω) (onlineYHat i ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X := by
  rw [onlineInferenceLoss_eq_onlineReducedLoss P_W P_X1 P_YXW hℓ ψ K_X hInt,
    onlineReducedLoss_def]
  have hae_all : ∀ i : Fin n,
      (fun ω ↦ posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW i ω)
          (onlineX i ω) (onlineYHat i ω))
        =ᵐ[onlineMeasure P_W P_X1 P_YXW ψ K_X]
        (fun ω ↦ posteriorExpectedLoss P_YXW ℓ (onlineCondPosterior P_W P_X1 P_YXW ψ K_X i ω)
          (onlineX i ω) (onlineYHat i ω)) := by
    intro i
    filter_upwards [onlinePi_ae_eq_onlineCondPosterior P_W P_X1 P_YXW ψ K_X i] with ω hω
    rw [hω]
  refine integral_congr_ae ?_
  have hlist : ∀ᵐ ω ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X,
      ∀ i : Fin n,
        posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW i ω) (onlineX i ω) (onlineYHat i ω) =
          posteriorExpectedLoss P_YXW ℓ (onlineCondPosterior P_W P_X1 P_YXW ψ K_X i ω)
            (onlineX i ω) (onlineYHat i ω) :=
    ae_all_iff.mpr hae_all
  filter_upwards [hlist] with ω hω
  exact Finset.sum_congr rfl fun i _ ↦ hω i

end RoundDisintegrationAndLoss

end Papers.arxiv_2301_00032

