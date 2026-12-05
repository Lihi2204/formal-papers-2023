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

public import Papers.arxiv_2301_00032.OfflineMarkov

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynamic Programming for Bayesian Offline Learning in Dynamic Inference

This module formalizes Section 3.2 and Appendix G of `arXiv:2301.00032v1` (*Bayesian Learning for
Dynamic Inference*, Aolin Xu and Peng Guan):

* **Loss-to-go rollout and self-recursion**: equivalence between `offlineLossToGo` and
  `offlineMarkovTailVal` (`offlineLossToGo_eq_offlineMarkovTailVal`), self-recursive Bellman-style
  identities (`offlineLossToGo_of_last`, `offlineLossToGo_of_lt`), measurability and uniform
  boundedness (`measurable_offlineLossToGo`, `abs_offlineLossToGo_le`), and expected initial
  loss-to-go (`offlineInferenceLoss_markov_eq_integral_lossToGo`).
* **Theorem 3 (`th:opt_dp_LDI`)**: backward-induction measurability and attainment of
  `offlineOptV`/`offlineOptQ` from `IsOfflineBellmanOptimal`
  (`measurable_abs_le_offlineOptV_of_bellmanOptimal`), dominance $V_{m,i}(\pi, x; \psi_m^n) \ge
  V^*_{m,i}(\pi, x)$ (`offlineOptV_le_offlineLossToGo`), equality when matching $\psi^*_m$ from
  round $i$ onward (`offlineLossToGo_eq_offlineOptV_of_eq`), and global `IsLeast` optimality
  (`isLeast_offlineInferenceLoss_of_bellmanOptimal`).
* **Corollary 1 (`BL_DI_v1.tex:549-555`)**: round-$i$ tail subproblem optimality for any initial
  distribution $P_{X_i}$ (`corollary1_isLeast_offlineTailLoss`).
* **Countable and finite $\widehat{\mathsf{Y}}$**: unconditional measurability and dominance for
  countable $\widehat{\mathsf{Y}}$ (`measurable_offlineOptV_of_countable`,
  `offlineOptV_le_offlineLossToGo_of_countable`), explicit measurable $\arg\min$ selector existence
  and global optimality for finite $\widehat{\mathsf{Y}}$ (`exists_offlineBellmanOptimal_of_finite`,
  `corollary_finite_offlineBellmanOptimal_isLeast`).

## Source correspondence

* `BL_DI_v1.tex`, Section 3.2 (`BL_DI_v1.tex:476-555`, Theorem 3 `th:opt_dp_LDI`, Corollary 1), and
  Appendix G (`appd:th:opt_dp_LDI`, lines 1022–1059).

## Formalization notes

See `Papers/arxiv-2301.00032/README.md` (`## Formalization Notes`) for attainment conditions
(`IsOfflineBellmanOptimal` or finite $\widehat{\mathsf{Y}}$) over non-compact estimate spaces
$\widehat{\mathsf{Y}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-! ### Auxiliary measure-theoretic and rollout helpers -/

section Helpers

private lemma map_prodMap_compProd' {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A C) [IsMarkovKernel κ] (η : Kernel B D) [IsMarkovKernel η]
    {f : A → B} {g : C → D} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ a, (κ a).map g = η (f a)) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ η := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  ext s hs
  rw [Measure.map_apply (hf.prodMap hg) hs, Measure.compProd_apply (hs.preimage (hf.prodMap hg)),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  refine lintegral_congr fun a ↦ ?_
  rw [← hfg a, Measure.map_apply hg (hs.preimage measurable_prodMk_left)]; rfl

private lemma map_z_x0_offlineMeasure {W Z X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]
    {m n : ℕ} (hn : 0 < n) (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OfflineStrategy Z X YHat m n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K_X a)] :
    (offlineMeasure P_W P_ZW P_X1 P_YXW ψ K_X).map
        (fun ω ↦ (offlineZ ω, offlineX ⟨0, hn⟩ ω)) = (P_ZW ∘ₘ P_W).prod P_X1 := by
  let proj : OfflineSample W Z X Y YHat m 1 → (Fin m → Z) × X :=
    fun ω ↦ (ω.2.1, (ω.2.2 0).1)
  have hproj : Measurable proj :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
  have htake_meas : Measurable (fun ω : OfflineSample W Z X Y YHat m n ↦
      (ω.1, ω.2.1, fun j : Fin 1 ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun j : Fin 1 ↦
        (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩ : Fin n)).comp
          (measurable_snd.comp measurable_snd)))
  have hcomp : (fun ω : OfflineSample W Z X Y YHat m n ↦
      (offlineZ ω, offlineX ⟨0, hn⟩ ω)) =
      proj ∘ fun ω ↦ (ω.1, ω.2.1, fun j : Fin 1 ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩) := by
    funext ω; simp [proj]
  rw [hcomp, ← Measure.map_map hproj htake_meas,
    map_take_offlineMeasure 1 hn P_W P_ZW P_X1 P_YXW ψ K_X, offlineMeasure_succ]
  have hsnoc : Measurable (fun p : OfflineSample W Z X Y YHat m 0 × (X × Y × YHat) ↦
      (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk <|
      ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk <|
        Measurable.of_eval fun j : Fin 1 ↦ by
          have hj : j = Fin.last 0 := Subsingleton.elim j (Fin.last 0)
          subst hj
          simpa only [Fin.snoc_last] using measurable_snd
  rw [Measure.map_map hproj hsnoc]
  have hprod_map : proj ∘ (fun p : OfflineSample W Z X Y YHat m 0 × (X × Y × YHat) ↦
      (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) =
      Prod.map offlineZ Prod.fst := by
    funext ⟨ω₀, t⟩
    dsimp [proj]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    rw [offlineZ_apply]
  rw [hprod_map]
  have _ : IsProbabilityMeasure (offlineMeasure (Y := Y) P_W P_ZW P_X1 P_YXW
      ((ψ.take 1 hn).init)
      (fun j : Fin (0 - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.zero_le _)⟩)) :=
    instIsProbabilityMeasureOfflineMeasure P_W P_ZW P_X1 P_YXW _ _
  have hstep_fst : ∀ ω₀, ((offlineStepKernel P_X1
      (fun j : Fin 0 ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right hn 1)⟩)
      P_YXW ((ψ.take 1 hn).estimator (Fin.last 0))
      ((ψ.take 1 hn).measurable_estimator (Fin.last 0)) ω₀).map Prod.fst) = P_X1 := fun ω₀ ↦ by
    rw [offlineStepKernel_apply, ← Measure.fst, Measure.fst_compProd, offlineNextObsKernel_zero,
      Kernel.const_apply]
  rw [map_prodMap_compProd' _ _ (Kernel.const (Fin m → Z) P_X1)
      measurable_offlineZ measurable_fst hstep_fst,
    Measure.compProd_const]
  congr 1
  rw [offlineMeasure_zero,
    Measure.map_map measurable_offlineZ
      (measurable_fst.prodMk (measurable_snd.prodMk (Measurable.of_eval fun j ↦ Fin.elim0 j))),
    show (offlineZ (W := W) (Z := Z) (X := X) (Y := Y) (YHat := YHat) (m := m) (n := 0) ∘
        fun wz : W × (Fin m → Z) ↦ (wz.1, wz.2, Fin.elim0)) = Prod.snd by
      funext wz; simp [offlineZ_apply],
    ← Measure.snd]
  exact Measure.snd_compProd P_W P_ZW

end Helpers

/-! ### Loss-to-go rollout identity, self-recursion, and initial expected risk -/

section LossToGoRollout

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

private def unitZeroKernel : Kernel W (Fin 0 → Unit) :=
  Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const

private lemma unitZeroKernel_def :
    (unitZeroKernel (W := W)) = Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const := rfl

private instance instIsMarkovKernelUnitZeroKernel :
    IsMarkovKernel (unitZeroKernel (W := W)) := by
  rw [unitZeroKernel_def]; infer_instance

private lemma unitZeroKernel_apply (w : W) :
    (unitZeroKernel (W := W)) w = Measure.dirac Fin.elim0 := by
  rw [unitZeroKernel_def, Kernel.deterministic_apply]

private lemma offlinePosterior_unitZero [StandardBorelSpace W] [Nonempty W]
    (π : ProbabilityMeasure W) (z : Fin 0 → Unit) :
    offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) z = π := by
  have hz : z = Fin.elim0 := Subsingleton.elim z Fin.elim0
  subst hz
  apply ProbabilityMeasure.toMeasure_injective
  rw [offlinePosterior_toMeasure]
  have hcomp : unitZeroKernel (W := W) ∘ₘ (π : Measure W) = Measure.dirac Fin.elim0 := by
    ext s hs
    rw [Measure.bind_apply hs (unitZeroKernel (W := W)).aemeasurable]
    simp only [unitZeroKernel_apply, lintegral_const, measure_univ, mul_one]
  have hdis := compProd_posterior_eq_map_swap (μ := (π : Measure W)) (κ := unitZeroKernel)
  rw [hcomp] at hdis
  ext s hs
  have h1 := congr_arg (fun μ : Measure ((Fin 0 → Unit) × W) ↦ μ (univ ×ˢ s)) hdis
  rw [Measure.compProd_apply_prod MeasurableSet.univ hs, setLIntegral_univ,
    lintegral_dirac' Fin.elim0 (Kernel.measurable_coe _ hs),
    Measure.map_apply measurable_swap (MeasurableSet.univ.prod hs),
    show Prod.swap ⁻¹' (univ ×ˢ s) = s ×ˢ univ by ext ⟨w, z⟩; simp,
    Measure.compProd_apply_prod hs MeasurableSet.univ] at h1
  simpa [unitZeroKernel_apply] using h1

private lemma map_offlineMeasure_unitZero [StandardBorelSpace W] [Nonempty W]
    (π : ProbabilityMeasure W) (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] :
    ∀ (k : ℕ) (φ : MarkovOfflineStrategy W X YHat k)
      (K : Fin (k - 1) → Kernel (X × YHat) X) [∀ a, IsMarkovKernel (K a)],
      (offlineMeasure (π : Measure W) unitZeroKernel P_X1 P_YXW
          (φ.toOfflineStrategy (π : Measure W) unitZeroKernel) K).map
          (fun ω ↦ (ω.1, ω.2.2)) =
        onlineMeasure (π : Measure W) P_X1 P_YXW (φ.atFixedBelief π) K
  | 0, φ, K, _ => by
      have hmeas0 : Measurable (fun wz : W × (Fin 0 → Unit) ↦
          (wz.1, wz.2, (Fin.elim0 : Fin 0 → X × Y × YHat))) :=
        measurable_fst.prodMk (measurable_snd.prodMk (Measurable.of_eval fun j ↦ Fin.elim0 j))
      have hproj0 : Measurable (fun ω : OfflineSample W Unit X Y YHat 0 0 ↦ (ω.1, ω.2.2)) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      rw [offlineMeasure_zero, Measure.map_map hproj0 hmeas0, onlineMeasure_zero]
      have hcomp0 : (fun ω : OfflineSample W Unit X Y YHat 0 0 ↦ (ω.1, ω.2.2)) ∘
          (fun wz : W × (Fin 0 → Unit) ↦ (wz.1, wz.2, (Fin.elim0 : Fin 0 → X × Y × YHat))) =
          (fun w : W ↦ (w, (Fin.elim0 : Fin 0 → X × Y × YHat))) ∘ Prod.fst := rfl
      have hmeas_elim : Measurable (fun w : W ↦ (w, (Fin.elim0 : Fin 0 → X × Y × YHat))) :=
        measurable_id.prodMk (Measurable.of_eval fun j ↦ Fin.elim0 j)
      rw [hcomp0, ← Measure.map_map hmeas_elim measurable_fst, ← Measure.fst, Measure.fst_compProd]
  | k + 1, φ, K, hK => by
      let K_init : Fin (k - 1) → Kernel (X × YHat) X :=
        fun j ↦ K ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩
      have _ : ∀ a, IsMarkovKernel (K_init a) := fun a ↦ by dsimp [K_init]; infer_instance
      have hinit_off :
          (φ.toOfflineStrategy (π : Measure W) unitZeroKernel).init =
            φ.init.toOfflineStrategy (π : Measure W) unitZeroKernel := by
        ext j p
        simp [OfflineStrategy.init_estimator, MarkovOfflineStrategy.toOfflineStrategy_estimator,
          MarkovOfflineStrategy.init_estimator]
      have hinit_on : (φ.atFixedBelief (Y := Y) π).init = φ.init.atFixedBelief π := by
        ext j p
        simp [OnlineStrategy.init_estimator, MarkovOfflineStrategy.atFixedBelief_estimator,
          MarkovOfflineStrategy.init_estimator]
      have ih := map_offlineMeasure_unitZero π P_X1 P_YXW k φ.init K_init
      have hproj : Measurable (fun ω : OfflineSample W Unit X Y YHat 0 k ↦ (ω.1, ω.2.2)) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      have hproj1 : Measurable (fun ω : OfflineSample W Unit X Y YHat 0 (k + 1) ↦
          (ω.1, ω.2.2)) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      have hsnoc_off : Measurable (fun p :
          OfflineSample W Unit X Y YHat 0 k × (X × Y × YHat) ↦
          (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) :=
        (measurable_fst.comp measurable_fst).prodMk <|
          ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk <|
            Measurable.of_eval (Fin.lastCases (by simp [measurable_snd]) fun j ↦ by
              simp only [Fin.snoc_castSucc]
              exact (measurable_pi_apply j).comp
                ((measurable_snd.comp measurable_snd).comp measurable_fst))
      have hsnoc_on : Measurable (fun p : OnlineSample W X Y YHat k × (X × Y × YHat) ↦
          (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2)) :=
        (measurable_fst.comp measurable_fst).prodMk <|
          Measurable.of_eval (Fin.lastCases (by simp [measurable_snd]) fun j ↦ by
            simp only [Fin.snoc_castSucc]
            exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
      have hstep : ∀ ω : OfflineSample W Unit X Y YHat 0 k,
          (offlineStepKernel P_X1 K P_YXW
              ((φ.toOfflineStrategy (π : Measure W) unitZeroKernel).estimator (Fin.last k))
              ((φ.toOfflineStrategy (π : Measure W) unitZeroKernel).measurable_estimator
                (Fin.last k)) ω) =
            onlineStepKernel P_X1 K P_YXW ((φ.atFixedBelief (Y := Y) π).estimator (Fin.last k))
              ((φ.atFixedBelief (Y := Y) π).measurable_estimator (Fin.last k)) (ω.1, ω.2.2) := by
        intro ω
        rw [offlineStepKernel_apply, onlineStepKernel_apply]
        have hobs : offlineNextObsKernel P_X1 K ω = onlineNextObsKernel P_X1 K (ω.1, ω.2.2) := by
          cases k <;> simp
        rw [hobs]
        congr 1
        refine Kernel.ext fun x ↦ ?_
        rw [offlineYZKernel_apply, onlineYZKernel_apply]
        simp only [MarkovOfflineStrategy.toOfflineStrategy_estimator,
          MarkovOfflineStrategy.atFixedBelief_estimator,
          offlinePosterior_unitZero, Fin.val_last]
        congr 4
        exact Fin.snoc_last (α := fun _ ↦ X) x _
      rw [offlineMeasure_succ, onlineMeasure_succ, Measure.map_map hproj1 hsnoc_off,
        show (fun ω : OfflineSample W Unit X Y YHat 0 (k + 1) ↦ (ω.1, ω.2.2)) ∘
            (fun p : OfflineSample W Unit X Y YHat 0 k × (X × Y × YHat) ↦
              (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) =
          (fun q : OnlineSample W X Y YHat k × (X × Y × YHat) ↦
            (q.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) q.1.2 q.2)) ∘
            Prod.map (fun ω ↦ (ω.1, ω.2.2)) id from rfl,
        ← Measure.map_map hsnoc_on (hproj.prodMap measurable_id)]
      have _ : IsProbabilityMeasure (offlineMeasure (π : Measure W) unitZeroKernel P_X1 P_YXW
          (φ.toOfflineStrategy (π : Measure W) unitZeroKernel).init K_init) :=
        instIsProbabilityMeasureOfflineMeasure _ _ _ _ _ _
      rw [map_prodMap_compProd' _ _
        (onlineStepKernel P_X1 K P_YXW ((φ.atFixedBelief (Y := Y) π).estimator (Fin.last k))
          ((φ.atFixedBelief (Y := Y) π).measurable_estimator (Fin.last k)))
        hproj measurable_id (fun ω ↦ by rw [Measure.map_id, hstep ω]),
        hinit_off, hinit_on, ih]

private lemma offlineLossToGo_eq_offlineReducedLoss {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    offlineLossToGo P_YXW K_X ℓ ψ i π x =
      offlineReducedLoss (π : Measure W) (unitZeroKernel (W := W)) (Measure.dirac x) P_YXW ℓ
        ((ψ.dropFrom i).toOfflineStrategy (π : Measure W) unitZeroKernel)
        (subproblemKernels K_X i) := by
  let k := n - i.1
  let ψ_tail := ψ.dropFrom i
  let μ := offlineMeasure (π : Measure W) (unitZeroKernel (W := W)) (Measure.dirac x) P_YXW
    (ψ_tail.toOfflineStrategy (π : Measure W) unitZeroKernel) (subproblemKernels K_X i)
  have hmap_on := map_offlineMeasure_unitZero π (Measure.dirac x) P_YXW k ψ_tail
    (subproblemKernels K_X i)
  have hsum_meas : Measurable (fun ω : OnlineSample W X Y YHat k ↦
      ∑ d : Fin k, ℓ (onlineX d ω, onlineY d ω, onlineYHat d ω)) :=
    Finset.measurable_sum _ fun d _ ↦ hℓ.comp ((measurable_onlineX d).prodMk
      ((measurable_onlineY d).prodMk (measurable_onlineYHat d)))
  have hproj_meas : Measurable (fun ω : OfflineSample W Unit X Y YHat 0 k ↦ (ω.1, ω.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [offlineLossToGo_def, onlineInferenceLoss_def, ← hmap_on,
    integral_map hproj_meas.aemeasurable hsum_meas.aestronglyMeasurable]
  have hloss_eq : (∫ ω : OfflineSample W Unit X Y YHat 0 k,
      ∑ d : Fin k, ℓ (onlineX d (ω.1, ω.2.2), onlineY d (ω.1, ω.2.2),
        onlineYHat d (ω.1, ω.2.2)) ∂ μ) =
      offlineInferenceLoss (π : Measure W) (unitZeroKernel (W := W)) (Measure.dirac x) P_YXW ℓ
        (ψ_tail.toOfflineStrategy (π : Measure W) unitZeroKernel) (subproblemKernels K_X i) := by
    rw [offlineInferenceLoss_def]
    simp_rw [onlineX_apply, onlineY_apply, onlineYHat_apply, ← offlineX_apply, ← offlineY_apply,
      ← offlineYHat_apply]
    rfl
  rw [hloss_eq,
    offlineInferenceLoss_eq_offlineReducedLoss_of_bdd (π : Measure W) (unitZeroKernel (W := W))
      (Measure.dirac x) P_YXW hℓ hbdd _ (subproblemKernels K_X i)]

/-- Equality between the conditional expected loss-to-go `offlineLossToGo` (`BL_DI_v1.tex`,
Eq. `eq:def_Vmi`) and the backward Markov rollout value `offlineMarkovTailVal`. -/
theorem offlineLossToGo_eq_offlineMarkovTailVal {n : ℕ}
    [StandardBorelSpace W] [Nonempty W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    offlineLossToGo P_YXW K_X ℓ ψ i π x =
      offlineMarkovTailVal P_YXW ℓ (n - i.1 - 1) (subproblemKernels K_X i)
        (fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩) π x := by
  let k := n - i.1
  have hk_pos : 0 < k := Nat.sub_pos_of_lt i.2
  let r := k - 1
  have hrk : r + 1 = k := Nat.sub_add_cancel hk_pos
  let ψ_tail := ψ.dropFrom i
  let μ := offlineMeasure (π : Measure W) (unitZeroKernel (W := W)) (Measure.dirac x) P_YXW
    (ψ_tail.toOfflineStrategy (π : Measure W) unitZeroKernel) (subproblemKernels K_X i)
  rw [offlineLossToGo_eq_offlineReducedLoss P_YXW K_X hℓ hbdd ψ i π x, offlineReducedLoss_def]
  let φ_rem : Fin (r + 1) → ProbabilityMeasure W × X → YHat :=
    fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩
  have hsum_eq : ∀ ω : OfflineSample W Unit X Y YHat 0 k,
      (∑ d : Fin k, posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
        (offlineX d ω) (offlineYHat d ω)) =
      ∑ d : Fin (r + 1), posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
        (offlineX ⟨0 + d.1, by omega⟩ ω) (offlineYHat ⟨0 + d.1, by omega⟩ ω) :=
    fun ω ↦ Fintype.sum_equiv (finCongr hrk.symm) _ _ fun d ↦ by simp
  refine (integral_congr_ae (Eventually.of_forall hsum_eq)).trans ?_
  rw [integral_offline_tailSum_eq_markovTailVal (π : Measure W) (unitZeroKernel (W := W))
    (Measure.dirac x) P_YXW hℓ hbdd (ψ_tail.toOfflineStrategy (π : Measure W) unitZeroKernel)
    (subproblemKernels K_X i) r 0 (by omega) (subproblemKernels K_X i) φ_rem (fun a ↦ by simp)
    (fun d ↦ ψ.measurable_estimator _)
    (fun d j hj p ↦ by
      simp only [MarkovOfflineStrategy.toOfflineStrategy_estimator,
        MarkovOfflineStrategy.dropFrom_estimator, ψ_tail]
      congr 1; exact Fin.ext (by dsimp at hj ⊢; omega))]
  have hpost : ∀ ω : OfflineSample W Unit X Y YHat 0 k,
      offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω) = π :=
    fun ω ↦ offlinePosterior_unitZero π (offlineZ ω)
  simp_rw [hpost]
  have hx0 : μ.map (offlineX ⟨0, hk_pos⟩) = Measure.dirac x := by
    have hzx := map_z_x0_offlineMeasure hk_pos (π : Measure W) (unitZeroKernel (W := W))
      (Measure.dirac x) P_YXW (ψ_tail.toOfflineStrategy (π : Measure W) unitZeroKernel)
      (subproblemKernels K_X i)
    have hsnd := congr_arg (Measure.map Prod.snd) hzx
    rw [Measure.map_map measurable_snd (measurable_offlineZ.prodMk (measurable_offlineX _)),
      Measure.map_snd_prod,
      show Prod.snd ∘ (fun ω : OfflineSample W Unit X Y YHat 0 k ↦
          (offlineZ ω, offlineX ⟨0, hk_pos⟩ ω)) = offlineX ⟨0, hk_pos⟩ from rfl,
      measure_univ, one_smul] at hsnd
    exact hsnd
  have htail_meas : Measurable (fun x' : X ↦
      offlineMarkovTailVal P_YXW ℓ r (subproblemKernels K_X i) φ_rem π x') :=
    (measurable_offlineMarkovTailVal P_YXW hℓ r (subproblemKernels K_X i) φ_rem
      fun d ↦ ψ.measurable_estimator _).comp (measurable_const.prodMk measurable_id)
  rw [← integral_map (measurable_offlineX ⟨0, hk_pos⟩).aemeasurable
      htail_meas.aestronglyMeasurable, hx0,
    integral_dirac' _ x htail_meas.stronglyMeasurable]

/-- Joint measurability of `offlineLossToGo` in `(π, x) : ProbabilityMeasure W × X`. -/
theorem measurable_offlineLossToGo {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n) :
    Measurable (fun p : ProbabilityMeasure W × X ↦
      offlineLossToGo P_YXW K_X ℓ ψ i p.1 p.2) := by
  have hmeas := measurable_offlineMarkovTailVal P_YXW hℓ (n - i.1 - 1) (subproblemKernels K_X i)
    (fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩) (fun d ↦ ψ.measurable_estimator _)
  have heq : (fun p : ProbabilityMeasure W × X ↦
        offlineMarkovTailVal P_YXW ℓ (n - i.1 - 1) (subproblemKernels K_X i)
          (fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩) p.1 p.2) =
      fun p ↦ offlineLossToGo P_YXW K_X ℓ ψ i p.1 p.2 :=
    funext fun p ↦ (offlineLossToGo_eq_offlineMarkovTailVal P_YXW K_X hℓ hbdd ψ i p.1 p.2).symm
  rwa [← heq]

/-- Uniform bound $|V_{m,i}(\pi, x; \psi_m^n)| \le (n - i) M$ from $|\ell| \le M$. -/
theorem abs_offlineLossToGo_le {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    |offlineLossToGo P_YXW K_X ℓ ψ i π x| ≤ ((n - i.1 : ℕ) : ℝ) * M := by
  rw [offlineLossToGo_eq_offlineMarkovTailVal P_YXW K_X hℓ ⟨M, hM⟩ ψ i π x]
  have hle := abs_offlineMarkovTailVal_le P_YXW hM hM0 (n - i.1 - 1) (subproblemKernels K_X i)
    (fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩) π x
  refine hle.trans_eq ?_
  congr 1
  exact congrArg Nat.cast (Nat.sub_add_cancel (Nat.sub_pos_of_lt i.2))

private lemma map_x0_yhat0_unitZero {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    (offlineMeasure (π : Measure W) (unitZeroKernel (W := W)) (Measure.dirac x) P_YXW
        ((ψ.dropFrom i).toOfflineStrategy (π : Measure W) unitZeroKernel)
        (subproblemKernels K_X i)).map
        (fun ω ↦ (offlineX ⟨0, Nat.sub_pos_of_lt i.2⟩ ω,
          offlineYHat ⟨0, Nat.sub_pos_of_lt i.2⟩ ω)) =
      Measure.dirac (x, ψ.estimator i (π, x)) := by
  let k := n - i.1
  have hk_pos : 0 < k := Nat.sub_pos_of_lt i.2
  let ψ_off := (ψ.dropFrom i).toOfflineStrategy (π : Measure W) unitZeroKernel
  let proj : OfflineSample W Unit X Y YHat 0 1 → X × YHat :=
    fun u ↦ ((u.2.2 0).1, (u.2.2 0).2.2)
  have hproj : Measurable proj :=
    (measurable_fst.comp ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_snd).comp
        ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
  have htake_meas : Measurable (fun ω : OfflineSample W Unit X Y YHat 0 k ↦
      (ω.1, ω.2.1, fun j : Fin 1 ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk_pos⟩)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun j : Fin 1 ↦
        (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hk_pos⟩ : Fin k)).comp
          (measurable_snd.comp measurable_snd)))
  have hcomp : (fun ω : OfflineSample W Unit X Y YHat 0 k ↦
      (offlineX ⟨0, hk_pos⟩ ω, offlineYHat ⟨0, hk_pos⟩ ω)) =
      proj ∘ fun ω ↦ (ω.1, ω.2.1, fun j : Fin 1 ↦ ω.2.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hk_pos⟩) := by
    funext ω; simp [proj]
  rw [hcomp, ← Measure.map_map hproj htake_meas,
    map_take_offlineMeasure 1 hk_pos (π : Measure W) unitZeroKernel (Measure.dirac x) P_YXW
      ψ_off (subproblemKernels K_X i), offlineMeasure_succ]
  have hsnoc : Measurable (fun p : OfflineSample W Unit X Y YHat 0 0 × (X × Y × YHat) ↦
      (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk <|
      ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk <|
        Measurable.of_eval fun j : Fin 1 ↦ by
          have hj : j = Fin.last 0 := Subsingleton.elim j (Fin.last 0)
          subst hj
          simpa only [Fin.snoc_last] using measurable_snd
  rw [Measure.map_map hproj hsnoc]
  have hmap_snoc : proj ∘ (fun p : OfflineSample W Unit X Y YHat 0 0 × (X × Y × YHat) ↦
      (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2.2 p.2)) =
      fun p ↦ (p.2.1, p.2.2.2) := by
    funext ⟨ω₀, t⟩
    dsimp [proj]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  rw [hmap_snoc]
  let K0 : Fin 0 → Kernel (X × YHat) X :=
    fun j ↦ (subproblemKernels K_X i) ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le_sub_right hk_pos 1)⟩
  let μ₀ := offlineMeasure (Y := Y) (π : Measure W) unitZeroKernel (Measure.dirac x) P_YXW
    (ψ_off.take 1 hk_pos).init K0
  have _ : IsProbabilityMeasure μ₀ :=
    instIsProbabilityMeasureOfflineMeasure (π : Measure W) unitZeroKernel (Measure.dirac x)
      P_YXW _ _
  let κ₀ := offlineStepKernel (Measure.dirac x) K0 P_YXW
    ((ψ_off.take 1 hk_pos).estimator (Fin.last 0))
    ((ψ_off.take 1 hk_pos).measurable_estimator (Fin.last 0))
  have hstep_dirac : ∀ ω₀, (κ₀ ω₀).map (fun t : X × Y × YHat ↦ (t.1, t.2.2)) =
      Measure.dirac (x, ψ.estimator i (π, x)) := by
    intro ω₀
    have hg : Measurable (fun t : X × Y × YHat ↦ (t.1, t.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    ext s hs
    rw [Measure.map_apply hg hs, offlineStepKernel_apply, Measure.compProd_apply (hs.preimage hg),
      offlineNextObsKernel_zero, Kernel.const_apply,
      lintegral_dirac' x (Kernel.measurable_kernel_prodMk_left (hs.preimage hg)),
      offlineYZKernel_apply]
    have hpre : Prod.mk x ⁻¹' ((fun t : X × Y × YHat ↦ (t.1, t.2.2)) ⁻¹' s) =
        univ ×ˢ {yhat : YHat | (x, yhat) ∈ s} := by ext ⟨y, yhat⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
    simp only [ψ_off, OfflineStrategy.take_estimator,
      MarkovOfflineStrategy.toOfflineStrategy_estimator,
      MarkovOfflineStrategy.dropFrom_estimator, offlinePosterior_unitZero]
    change (Measure.dirac (ψ.estimator i (π, Fin.snoc (α := fun _ ↦ X) (fun j ↦ (ω₀.2.2 j).1) x
        (Fin.last 0)))) {yhat : YHat | (x, yhat) ∈ s} = _
    rw [Fin.snoc_last (α := fun _ ↦ X),
      show {yhat : YHat | (x, yhat) ∈ s} = Prod.mk x ⁻¹' s from rfl,
      Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left),
      Measure.dirac_apply' _ hs]
    rfl
  have hm_pair : Measurable (fun t : X × Y × YHat ↦ (t.1, t.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  ext s hs
  change (Measure.map ((fun t : X × Y × YHat ↦ (t.1, t.2.2)) ∘ Prod.snd) (μ₀ ⊗ₘ κ₀)) s = _
  rw [Measure.map_apply (hm_pair.comp measurable_snd) hs,
    Measure.compProd_apply (hs.preimage (hm_pair.comp measurable_snd))]
  have hlin : (∫⁻ ω₀, κ₀ ω₀ (Prod.mk ω₀ ⁻¹'
        (((fun t : X × Y × YHat ↦ (t.1, t.2.2)) ∘ Prod.snd) ⁻¹' s)) ∂ μ₀) =
      ∫⁻ _ : OfflineSample W Unit X Y YHat 0 0,
        Measure.dirac (x, ψ.estimator i (π, x)) s ∂ μ₀ := by
    refine lintegral_congr fun ω₀ ↦ ?_
    rw [← hstep_dirac ω₀, Measure.map_apply hm_pair hs]
    rfl
  rw [hlin, lintegral_const, measure_univ, mul_one]

/-- Terminal self-recursion for `offlineLossToGo` in the final round $i + 1 = n$. -/
theorem offlineLossToGo_of_last {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOfflineStrategy W X YHat n) {i : Fin n} (hi : i.1 + 1 = n)
    (π : ProbabilityMeasure W) (x : X) :
    offlineLossToGo P_YXW K_X ℓ ψ i π x =
      posteriorExpectedLoss P_YXW ℓ π x (ψ.estimator i (π, x)) := by
  let k := n - i.1
  have hk1 : k = 1 := by omega
  have hk_pos : 0 < k := Nat.sub_pos_of_lt i.2
  rw [offlineLossToGo_eq_offlineReducedLoss P_YXW K_X hℓ hbdd ψ i π x, offlineReducedLoss_def]
  have hsum1 : ∀ ω : OfflineSample W Unit X Y YHat 0 k,
      (∑ d : Fin k, posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
        (offlineX d ω) (offlineYHat d ω)) =
      posteriorExpectedLoss P_YXW ℓ π (offlineX ⟨0, hk_pos⟩ ω) (offlineYHat ⟨0, hk_pos⟩ ω) := by
    intro ω
    rw [Fintype.sum_equiv (finCongr hk1) _ (fun d : Fin 1 ↦ posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
        (offlineX ⟨d.1, by omega⟩ ω) (offlineYHat ⟨d.1, by omega⟩ ω))
      fun d ↦ by congr 2]
    rw [Fin.sum_univ_one, offlinePosterior_unitZero]
    rfl
  refine (integral_congr_ae (Eventually.of_forall hsum1)).trans ?_
  have hF_meas : Measurable (fun p : X × YHat ↦ posteriorExpectedLoss P_YXW ℓ π p.1 p.2) :=
    (measurable_posteriorExpectedLoss P_YXW hℓ).comp (measurable_const.prodMk measurable_id)
  rw [← integral_map ((measurable_offlineX _).prodMk (measurable_offlineYHat _)).aemeasurable
      hF_meas.aestronglyMeasurable,
    map_x0_yhat0_unitZero P_YXW K_X ψ i π x,
    integral_dirac' _ (x, ψ.estimator i (π, x)) hF_meas.stronglyMeasurable]

/-- One-step Bellman self-recursion for `offlineLossToGo` (`BL_DI_v1.tex`,
Eq. `eq:pf_LDI_V_recur_1`) when $i + 1 < n$. -/
theorem offlineLossToGo_of_lt {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOfflineStrategy W X YHat n) {i : Fin n} (hi : i.1 + 1 < n)
    (π : ProbabilityMeasure W) (x : X) :
    offlineLossToGo P_YXW K_X ℓ ψ i π x =
      posteriorExpectedLoss P_YXW ℓ π x (ψ.estimator i (π, x)) +
        ∫ x', offlineLossToGo P_YXW K_X ℓ ψ ⟨i.1 + 1, hi⟩ π x'
          ∂ K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ (x, ψ.estimator i (π, x)) := by
  let k := n - i.1
  have hk_pos : 0 < k := Nat.sub_pos_of_lt i.2
  have hk2 : 1 < k := by omega
  let i' : Fin n := ⟨i.1 + 1, hi⟩
  let r' := n - i'.1 - 1
  have hkr : r' + 2 = k := by dsimp [k, r', i']; omega
  let ψ_tail := ψ.dropFrom i
  let μ := offlineMeasure (π : Measure W) (unitZeroKernel (W := W)) (Measure.dirac x) P_YXW
    (ψ_tail.toOfflineStrategy (π : Measure W) unitZeroKernel) (subproblemKernels K_X i)
  rw [offlineLossToGo_eq_offlineReducedLoss P_YXW K_X hℓ hbdd ψ i π x, offlineReducedLoss_def]
  have hsplit : ∀ ω : OfflineSample W Unit X Y YHat 0 k,
      (∑ d : Fin k, posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
        (offlineX d ω) (offlineYHat d ω)) =
      posteriorExpectedLoss P_YXW ℓ π (offlineX ⟨0, hk_pos⟩ ω) (offlineYHat ⟨0, hk_pos⟩ ω) +
        ∑ d : Fin (r' + 1), posteriorExpectedLoss P_YXW ℓ
          (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
          (offlineX ⟨1 + d.1, by omega⟩ ω) (offlineYHat ⟨1 + d.1, by omega⟩ ω) := by
    intro ω
    rw [Fintype.sum_equiv (finCongr hkr.symm) _ (fun d : Fin (r' + 2) ↦
        posteriorExpectedLoss P_YXW ℓ
          (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
          (offlineX ⟨d.1, by omega⟩ ω) (offlineYHat ⟨d.1, by omega⟩ ω))
      fun d ↦ by simp]
    rw [Fin.sum_univ_succ, offlinePosterior_unitZero]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun d _ ↦ ?_)
    congr 2 <;> exact Fin.ext (by dsimp; omega)
  have ⟨M₀, hM₀⟩ := hbdd
  let M := |M₀|
  have hM : ∀ q, |ℓ q| ≤ M := fun q ↦ (hM₀ q).trans (le_abs_self _)
  have hInt0 : Integrable (fun ω : OfflineSample W Unit X Y YHat 0 k ↦
      posteriorExpectedLoss P_YXW ℓ π (offlineX ⟨0, hk_pos⟩ ω) (offlineYHat ⟨0, hk_pos⟩ ω))
      μ :=
    Integrable.of_bound
      (((measurable_posteriorExpectedLoss P_YXW hℓ).comp
        (measurable_const.prodMk ((measurable_offlineX _).prodMk
          (measurable_offlineYHat _)))).aestronglyMeasurable)
      M (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_posteriorExpectedLoss_le P_YXW hM _ _ _)
  have hInt_tail : Integrable (fun ω : OfflineSample W Unit X Y YHat 0 k ↦
      ∑ d : Fin (r' + 1), posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
        (offlineX ⟨1 + d.1, by omega⟩ ω) (offlineYHat ⟨1 + d.1, by omega⟩ ω)) μ :=
    integrable_finsetSum _ fun d _ ↦ Integrable.of_bound
      (((measurable_posteriorExpectedLoss P_YXW hℓ).comp
        (((measurable_offlinePosterior (π : Measure W)
          (unitZeroKernel (W := W))).comp measurable_offlineZ).prodMk
          ((measurable_offlineX _).prodMk (measurable_offlineYHat _)))).aestronglyMeasurable)
      M (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_posteriorExpectedLoss_le P_YXW hM _ _ _)
  refine (integral_congr_ae (Eventually.of_forall hsplit)).trans ?_
  rw [integral_add hInt0 hInt_tail]
  have hhead : (∫ ω, posteriorExpectedLoss P_YXW ℓ π (offlineX ⟨0, hk_pos⟩ ω)
      (offlineYHat ⟨0, hk_pos⟩ ω) ∂ μ) =
      posteriorExpectedLoss P_YXW ℓ π x (ψ.estimator i (π, x)) := by
    have hF_meas : Measurable (fun p : X × YHat ↦ posteriorExpectedLoss P_YXW ℓ π p.1 p.2) :=
      (measurable_posteriorExpectedLoss P_YXW hℓ).comp (measurable_const.prodMk measurable_id)
    rw [← integral_map ((measurable_offlineX _).prodMk (measurable_offlineYHat _)).aemeasurable
        hF_meas.aestronglyMeasurable,
      map_x0_yhat0_unitZero P_YXW K_X ψ i π x,
      integral_dirac' _ (x, ψ.estimator i (π, x)) hF_meas.stronglyMeasurable]
  let φ_rem : Fin (r' + 1) → ProbabilityMeasure W × X → YHat :=
    fun d ↦ ψ.estimator ⟨i'.1 + d.1, by omega⟩
  have htail_eq :
      (∫ ω, (∑ d : Fin (r' + 1), posteriorExpectedLoss P_YXW ℓ
          (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω))
          (offlineX ⟨1 + d.1, by omega⟩ ω) (offlineYHat ⟨1 + d.1, by omega⟩ ω)) ∂ μ) =
        ∫ ω, offlineLossToGo P_YXW K_X ℓ ψ i' π (offlineX ⟨1, hk2⟩ ω) ∂ μ := by
    rw [integral_offline_tailSum_eq_markovTailVal (π : Measure W) (unitZeroKernel (W := W))
      (Measure.dirac x) P_YXW hℓ hbdd (ψ_tail.toOfflineStrategy (π : Measure W) unitZeroKernel)
      (subproblemKernels K_X i) r' 1 (by dsimp [r', k, i']; omega) (subproblemKernels K_X i') φ_rem
      (fun a ↦ by
        simp only [subproblemKernels_apply]
        congr 1; exact Fin.ext (by dsimp [i']; omega))
      (fun d ↦ ψ.measurable_estimator _)
      (fun d j hj p ↦ by
        simp only [MarkovOfflineStrategy.toOfflineStrategy_estimator,
          MarkovOfflineStrategy.dropFrom_estimator, ψ_tail, φ_rem]
        congr 1; exact Fin.ext (by dsimp [i'] at hj ⊢; omega))]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [offlinePosterior_unitZero,
      ← offlineLossToGo_eq_offlineMarkovTailVal P_YXW K_X hℓ hbdd ψ i' π (offlineX ⟨1, hk2⟩ ω)]
  have hx1_map : μ.map (offlineX ⟨1, hk2⟩) =
      K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ (x, ψ.estimator i (π, x)) := by
    have hcp := congr_arg (Measure.map Prod.snd)
      (compProd_offline_stateAction_nextObs (i := 0) hk2 (π : Measure W)
        (unitZeroKernel (W := W)) (Measure.dirac x) P_YXW
        (ψ_tail.toOfflineStrategy (π : Measure W) unitZeroKernel) (subproblemKernels K_X i))
    have hm1 : Measurable (fun ω : OfflineSample W Unit X Y YHat 0 k ↦
        (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω),
          (offlineX ⟨0, hk_pos⟩ ω, offlineYHat ⟨0, hk_pos⟩ ω))) :=
      ((measurable_offlinePosterior (π : Measure W)
        (unitZeroKernel (W := W))).comp measurable_offlineZ).prodMk
        ((measurable_offlineX _).prodMk (measurable_offlineYHat _))
    rw [Measure.map_map measurable_snd (hm1.prodMk (measurable_offlineX _)),
      ← Measure.snd, Measure.snd_compProd] at hcp
    have hmap_sa : μ.map (fun ω ↦
        (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω),
          (offlineX ⟨0, hk_pos⟩ ω, offlineYHat ⟨0, hk_pos⟩ ω))) =
        Measure.dirac (π, (x, ψ.estimator i (π, x))) := by
      have hfac : (fun ω : OfflineSample W Unit X Y YHat 0 k ↦
          (offlinePosterior (π : Measure W) (unitZeroKernel (W := W)) (offlineZ ω),
            (offlineX ⟨0, hk_pos⟩ ω, offlineYHat ⟨0, hk_pos⟩ ω))) =
          Prod.mk π ∘ fun ω ↦ (offlineX ⟨0, hk_pos⟩ ω, offlineYHat ⟨0, hk_pos⟩ ω) := by
        funext ω; simp only [offlinePosterior_unitZero]; rfl
      rw [hfac, ← Measure.map_map measurable_prodMk_left
          ((measurable_offlineX _).prodMk (measurable_offlineYHat _)),
        map_x0_yhat0_unitZero P_YXW K_X ψ i π x, Measure.map_dirac' measurable_prodMk_left _]
    rw [hmap_sa, Measure.dirac_bind
      (Kernel.measurable ((subproblemKernels K_X i ⟨0, Nat.lt_sub_of_add_lt hk2⟩).comap
        Prod.snd measurable_snd))] at hcp
    have hcp' : ((subproblemKernels K_X i ⟨0, Nat.lt_sub_of_add_lt hk2⟩).comap Prod.snd
        measurable_snd) (π, (x, ψ.estimator i (π, x))) = μ.map (offlineX ⟨1, hk2⟩) := hcp
    rw [← hcp']
    simp only [Kernel.comap_apply, subproblemKernels_apply, add_zero]
  have hV'_meas : Measurable (fun x' : X ↦ offlineLossToGo P_YXW K_X ℓ ψ i' π x') :=
    (measurable_offlineLossToGo P_YXW K_X hℓ hbdd ψ i').comp (measurable_const.prodMk measurable_id)
  rw [hhead, htail_eq, ← integral_map (measurable_offlineX ⟨1, hk2⟩).aemeasurable
    hV'_meas.aestronglyMeasurable, hx1_map]

/-- Expected initial loss-to-go identity for a Markov offline strategy (`BL_DI_v1.tex`, Section
3.2): $J(\bar\psi_m^n) = \mathbb{E}[V_{m,1}(\pi_m, X_1; \bar\psi_m^n)]$. -/
theorem offlineInferenceLoss_markov_eq_integral_lossToGo {m n : ℕ} (hn : 0 < n)
    [StandardBorelSpace W] [Nonempty W]
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOfflineStrategy W X YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ (ψ.toOfflineStrategy P_W P_ZW) K_X =
      ∫ p, offlineLossToGo P_YXW K_X ℓ ψ ⟨0, hn⟩ (offlinePosterior P_W P_ZW p.1) p.2
        ∂ ((P_ZW ∘ₘ P_W).prod P_X1) := by
  let i0 : Fin n := ⟨0, hn⟩
  let φ_rem : Fin (n - 1 + 1) → ProbabilityMeasure W × X → YHat :=
    fun d ↦ ψ.estimator ⟨0 + d.1, by omega⟩
  rw [offlineInferenceLoss_eq_offlineReducedLoss_of_bdd P_W P_ZW P_X1 P_YXW hℓ hbdd _ K_X,
    offlineReducedLoss_def]
  have hsum : ∀ ω : OfflineSample W Z X Y YHat m n,
      (∑ j : Fin n, posteriorExpectedLoss P_YXW ℓ (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX j ω) (offlineYHat j ω)) =
      ∑ d : Fin (n - 1 + 1), posteriorExpectedLoss P_YXW ℓ
        (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX ⟨0 + d.1, by omega⟩ ω)
        (offlineYHat ⟨0 + d.1, by omega⟩ ω) :=
    fun ω ↦ Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hn).symm) _ _ fun d ↦ by simp
  simp_rw [hsum]
  rw [integral_offline_tailSum_eq_markovTailVal P_W P_ZW P_X1 P_YXW hℓ hbdd
    (ψ.toOfflineStrategy P_W P_ZW) K_X (n - 1) 0 (by omega)
    (subproblemKernels K_X i0) φ_rem
    (fun a ↦ by simp [subproblemKernels_apply, i0])
    (fun d ↦ ψ.measurable_estimator _)
    (fun d j hj p ↦ by
      simp only [MarkovOfflineStrategy.toOfflineStrategy_estimator, φ_rem]
      congr 1; exact Fin.ext (by dsimp at hj ⊢; omega))]
  have hzx := map_z_x0_offlineMeasure hn P_W P_ZW P_X1 P_YXW (ψ.toOfflineStrategy P_W P_ZW) K_X
  have hL_meas : Measurable (fun p : (Fin m → Z) × X ↦
      offlineLossToGo P_YXW K_X ℓ ψ i0 (offlinePosterior P_W P_ZW p.1) p.2) :=
    (measurable_offlineLossToGo P_YXW K_X hℓ hbdd ψ i0).comp
      (((measurable_offlinePosterior P_W P_ZW).comp measurable_fst).prodMk measurable_snd)
  have h_ae : (fun ω : OfflineSample W Z X Y YHat m n ↦
      offlineMarkovTailVal P_YXW ℓ (n - 1) (subproblemKernels K_X i0) φ_rem
        (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX ⟨0, hn⟩ ω)) =
      fun ω ↦ offlineLossToGo P_YXW K_X ℓ ψ i0 (offlinePosterior P_W P_ZW (offlineZ ω))
        (offlineX ⟨0, hn⟩ ω) := by
    funext ω
    exact (offlineLossToGo_eq_offlineMarkovTailVal P_YXW K_X hℓ hbdd ψ i0
      (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX ⟨0, hn⟩ ω)).symm
  change (∫ ω, offlineMarkovTailVal P_YXW ℓ (n - 1) (subproblemKernels K_X i0) φ_rem
      (offlinePosterior P_W P_ZW (offlineZ ω)) (offlineX ⟨0, hn⟩ ω)
      ∂ offlineMeasure P_W P_ZW P_X1 P_YXW (ψ.toOfflineStrategy P_W P_ZW) K_X) = _
  rw [h_ae, ← hzx,
    integral_map (measurable_offlineZ.prodMk (measurable_offlineX i0)).aemeasurable
      hL_meas.aestronglyMeasurable]

end LossToGoRollout

/-! ### Theorem 3 (`th:opt_dp_LDI`) and Corollary 1 -/

section OfflineDynamicProgramming

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

private lemma measurable_offlineOptQ_of_last {n : ℕ}
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {i : Fin n} (hi : i.1 + 1 = n) :
    Measurable (fun p : (ProbabilityMeasure W × X) × YHat ↦
      offlineOptQ P_YXW K_X ℓ i p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ProbabilityMeasure W × X) × YHat ↦
        posteriorExpectedLoss P_YXW ℓ p.1.1 p.1.2 p.2) =
      fun p ↦ offlineOptQ P_YXW K_X ℓ i p.1.1 p.1.2 p.2 :=
    funext fun p ↦ (offlineOptQ_of_last P_YXW K_X ℓ hi p.1.1 p.1.2 p.2).symm
  rw [← heq]
  exact (measurable_posteriorExpectedLoss P_YXW hℓ).comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma measurable_offlineOptQ_of_lt {n : ℕ}
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {i : Fin n} (hi : i.1 + 1 < n)
    (hV'_meas : Measurable (fun p : ProbabilityMeasure W × X ↦
      offlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ p.1 p.2)) :
    Measurable (fun p : (ProbabilityMeasure W × X) × YHat ↦
      offlineOptQ P_YXW K_X ℓ i p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ProbabilityMeasure W × X) × YHat ↦
        posteriorExpectedLoss P_YXW ℓ p.1.1 p.1.2 p.2 +
          ∫ x', offlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ p.1.1 x'
            ∂ K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ (p.1.2, p.2)) =
      fun p ↦ offlineOptQ P_YXW K_X ℓ i p.1.1 p.1.2 p.2 :=
    funext fun p ↦ (offlineOptQ_of_lt P_YXW K_X ℓ hi p.1.1 p.1.2 p.2).symm
  rw [← heq]
  let κ : Kernel ((ProbabilityMeasure W × X) × YHat) X :=
    (K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩).comap (fun p ↦ (p.1.2, p.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable (fun q : ((ProbabilityMeasure W × X) × YHat) × X ↦
      offlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ q.1.1.1 q.2) :=
    hV'_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have h1 : Measurable (fun p : (ProbabilityMeasure W × X) × YHat ↦
      posteriorExpectedLoss P_YXW ℓ p.1.1 p.1.2 p.2) :=
    (measurable_posteriorExpectedLoss P_YXW hℓ).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h1.add (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private lemma abs_offlineOptQ_of_lt_le {n : ℕ}
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} {M C : ℝ} (hM : ∀ q, |ℓ q| ≤ M)
    {i : Fin n} (hi : i.1 + 1 < n) (π : ProbabilityMeasure W) (x : X)
    (hV'_bdd : ∀ x', |offlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ π x'| ≤ C) (yhat : YHat) :
    |offlineOptQ P_YXW K_X ℓ i π x yhat| ≤ M + C := by
  rw [offlineOptQ_of_lt P_YXW K_X ℓ hi π x yhat]
  have h1 := abs_posteriorExpectedLoss_le P_YXW hM π x yhat
  have h2 : |∫ x', offlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ π x'
      ∂ K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ (x, yhat)| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C)
      (Eventually.of_forall fun x' ↦ by rw [Real.norm_eq_abs]; exact hV'_bdd x')).trans ?_
    simp
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma measurable_abs_le_offlineOptV_aux {n : ℕ} [Nonempty YHat]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M)
    {ψ_star : MarkovOfflineStrategy W X YHat n}
    (hopt : IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star) :
    ∀ (k : ℕ) (i : Fin n), n - 1 - i.1 = k →
      Measurable (fun p : (ProbabilityMeasure W × X) × YHat ↦
        offlineOptQ P_YXW K_X ℓ i p.1.1 p.1.2 p.2) ∧
      (∀ π x yhat, |offlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((k + 1 : ℕ) : ℝ) * M) ∧
      (∀ π x, offlineOptV P_YXW K_X ℓ i π x =
        offlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x))) ∧
      Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptV P_YXW K_X ℓ i p.1 p.2) ∧
      (∀ π x, |offlineOptV P_YXW K_X ℓ i π x| ≤ ((k + 1 : ℕ) : ℝ) * M)
  | 0, i, hik => by
      have hi : i.1 + 1 = n := by omega
      have hQ_meas := measurable_offlineOptQ_of_last P_YXW K_X hℓ hi
      have hQ_bdd : ∀ π x yhat, |offlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((0 + 1 : ℕ) : ℝ) * M := by
        intro π x yhat
        rw [offlineOptQ_of_last P_YXW K_X ℓ hi π x yhat]
        exact (abs_posteriorExpectedLoss_le P_YXW hM π x yhat).trans_eq (by norm_num)
      have hV_eq : ∀ π x, offlineOptV P_YXW K_X ℓ i π x =
          offlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x)) := fun π x ↦ by
        rw [offlineOptV_def]
        refine le_antisymm (ciInf_le ⟨-(((0 + 1 : ℕ) : ℝ) * M), ?_⟩ _)
          (le_ciInf ((isOfflineBellmanOptimal_iff _ _ _ _).1 hopt i π x))
        rintro _ ⟨yhat, rfl⟩
        exact neg_le_of_abs_le (hQ_bdd π x yhat)
      have hV_meas : Measurable (fun p : ProbabilityMeasure W × X ↦
          offlineOptV P_YXW K_X ℓ i p.1 p.2) := by
        have heq : (fun p : ProbabilityMeasure W × X ↦
              offlineOptQ P_YXW K_X ℓ i p.1 p.2 (ψ_star.estimator i p)) =
            fun p ↦ offlineOptV P_YXW K_X ℓ i p.1 p.2 :=
          funext fun p ↦ (hV_eq p.1 p.2).symm
        rw [← heq]
        exact hQ_meas.comp (measurable_id.prodMk (ψ_star.measurable_estimator i))
      have hV_bdd : ∀ π x, |offlineOptV P_YXW K_X ℓ i π x| ≤ ((0 + 1 : ℕ) : ℝ) * M := fun π x ↦ by
        rw [hV_eq]; exact hQ_bdd π x _
      exact ⟨hQ_meas, hQ_bdd, hV_eq, hV_meas, hV_bdd⟩
  | k + 1, i, hik => by
      have hi : i.1 + 1 < n := by omega
      let i' : Fin n := ⟨i.1 + 1, hi⟩
      obtain ⟨_, _, _, hV'_meas, hV'_bdd⟩ :=
        measurable_abs_le_offlineOptV_aux P_YXW K_X hℓ hM hM0 hopt k i' (by dsimp [i']; omega)
      have hQ_meas := measurable_offlineOptQ_of_lt P_YXW K_X hℓ hi hV'_meas
      have hQ_bdd : ∀ π x yhat,
          |offlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((k + 1 + 1 : ℕ) : ℝ) * M := by
        intro π x yhat
        refine (abs_offlineOptQ_of_lt_le P_YXW K_X hM hi π x (hV'_bdd π) yhat).trans_eq ?_
        push_cast; ring
      have hV_eq : ∀ π x, offlineOptV P_YXW K_X ℓ i π x =
          offlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x)) := fun π x ↦ by
        rw [offlineOptV_def]
        refine le_antisymm (ciInf_le ⟨-(((k + 1 + 1 : ℕ) : ℝ) * M), ?_⟩ _)
          (le_ciInf ((isOfflineBellmanOptimal_iff _ _ _ _).1 hopt i π x))
        rintro _ ⟨yhat, rfl⟩
        exact neg_le_of_abs_le (hQ_bdd π x yhat)
      have hV_meas : Measurable (fun p : ProbabilityMeasure W × X ↦
          offlineOptV P_YXW K_X ℓ i p.1 p.2) := by
        have heq : (fun p : ProbabilityMeasure W × X ↦
              offlineOptQ P_YXW K_X ℓ i p.1 p.2 (ψ_star.estimator i p)) =
            fun p ↦ offlineOptV P_YXW K_X ℓ i p.1 p.2 :=
          funext fun p ↦ (hV_eq p.1 p.2).symm
        rw [← heq]
        exact hQ_meas.comp (measurable_id.prodMk (ψ_star.measurable_estimator i))
      have hV_bdd : ∀ π x, |offlineOptV P_YXW K_X ℓ i π x| ≤ ((k + 1 + 1 : ℕ) : ℝ) * M :=
        fun π x ↦ by rw [hV_eq]; exact hQ_bdd π x _
      exact ⟨hQ_meas, hQ_bdd, hV_eq, hV_meas, hV_bdd⟩

/-- Backward-induction measurability, uniform boundedness, and attainment of `offlineOptQ` and
`offlineOptV` from any Bellman-optimal selector `IsOfflineBellmanOptimal` (for arbitrary nonempty
`YHat`). -/
theorem measurable_abs_le_offlineOptV_of_bellmanOptimal {n : ℕ} [Nonempty YHat]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOfflineStrategy W X YHat n}
    (hopt : IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star) (i : Fin n) :
    let M := |Classical.choose hbdd|
    Measurable (fun p : (ProbabilityMeasure W × X) × YHat ↦
        offlineOptQ P_YXW K_X ℓ i p.1.1 p.1.2 p.2) ∧
      (∀ π x, offlineOptV P_YXW K_X ℓ i π x =
        offlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x))) ∧
      Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptV P_YXW K_X ℓ i p.1 p.2) ∧
      (∀ π x, |offlineOptV P_YXW K_X ℓ i π x| ≤ ((n - i.1 : ℕ) : ℝ) * M) := by
  have hM : ∀ q, |ℓ q| ≤ |Classical.choose hbdd| :=
    fun q ↦ (Classical.choose_spec hbdd q).trans (le_abs_self _)
  obtain ⟨hQm, -, hVe, hVm, hVb⟩ :=
    measurable_abs_le_offlineOptV_aux P_YXW K_X hℓ hM (abs_nonneg _) hopt (n - 1 - i.1) i rfl
  refine ⟨hQm, hVe, hVm, fun π x ↦ (hVb π x).trans_eq ?_⟩
  congr 1; exact congrArg Nat.cast (by omega)

private lemma offlineOptV_le_offlineLossToGo_aux {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    [Nonempty YHat] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M)
    (hV_meas : ∀ j : Fin n,
      Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptV P_YXW K_X ℓ j p.1 p.2))
    {C : ℝ} (hV_bdd : ∀ (j : Fin n) (π : ProbabilityMeasure W) (x : X),
      |offlineOptV P_YXW K_X ℓ j π x| ≤ C) :
    ∀ (k : ℕ) (i : Fin n), n - 1 - i.1 = k →
      ∀ (ψ : MarkovOfflineStrategy W X YHat n) (π : ProbabilityMeasure W) (x : X),
        offlineOptV P_YXW K_X ℓ i π x ≤ offlineLossToGo P_YXW K_X ℓ ψ i π x
  | 0, i, hik, ψ, π, x => by
      have hi : i.1 + 1 = n := by omega
      rw [offlineLossToGo_of_last P_YXW K_X hℓ ⟨M, hM⟩ ψ hi π x,
        ← offlineOptQ_of_last P_YXW K_X ℓ hi π x (ψ.estimator i (π, x)), offlineOptV_def]
      refine ciInf_le ⟨-M, ?_⟩ (ψ.estimator i (π, x))
      rintro _ ⟨yhat, rfl⟩
      dsimp only
      rw [offlineOptQ_of_last P_YXW K_X ℓ hi π x yhat]
      exact neg_le_of_abs_le (abs_posteriorExpectedLoss_le P_YXW hM π x yhat)
  | k + 1, i, hik, ψ, π, x => by
      have hi : i.1 + 1 < n := by omega
      let i' : Fin n := ⟨i.1 + 1, hi⟩
      have ih : ∀ x', offlineOptV P_YXW K_X ℓ i' π x' ≤
          offlineLossToGo P_YXW K_X ℓ ψ i' π x' :=
        fun x' ↦ offlineOptV_le_offlineLossToGo_aux P_YXW K_X hℓ hM hM0 hV_meas hV_bdd
          k i' (by dsimp [i']; omega) ψ π x'
      let κ := K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ (x, ψ.estimator i (π, x))
      have hIntV : Integrable (fun x' ↦ offlineOptV P_YXW K_X ℓ i' π x') κ :=
        Integrable.of_bound ((hV_meas i').comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
          (Eventually.of_forall fun x' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd i' π x')
      have hIntL : Integrable (fun x' ↦ offlineLossToGo P_YXW K_X ℓ ψ i' π x') κ :=
        Integrable.of_bound
          ((measurable_offlineLossToGo P_YXW K_X hℓ ⟨M, hM⟩ ψ i').comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (((n - i'.1 : ℕ) : ℝ) * M)
          (Eventually.of_forall fun x' ↦ by
            rw [Real.norm_eq_abs]
            exact abs_offlineLossToGo_le P_YXW K_X hℓ hM hM0 ψ i' π x')
      have hmono := integral_mono hIntV hIntL ih
      have hQle : offlineOptQ P_YXW K_X ℓ i π x (ψ.estimator i (π, x)) ≤
          offlineLossToGo P_YXW K_X ℓ ψ i π x := by
        rw [offlineOptQ_of_lt P_YXW K_X ℓ hi π x (ψ.estimator i (π, x)),
          offlineLossToGo_of_lt P_YXW K_X hℓ ⟨M, hM⟩ ψ hi π x]
        exact add_le_add le_rfl hmono
      have hQ_bdd : BddBelow (Set.range fun yhat ↦ offlineOptQ P_YXW K_X ℓ i π x yhat) := by
        refine ⟨-(M + C), ?_⟩
        rintro _ ⟨yhat, rfl⟩
        dsimp only
        exact neg_le_of_abs_le
          (abs_offlineOptQ_of_lt_le P_YXW K_X hM hi π x (hV_bdd i' π) yhat)
      rw [offlineOptV_def]
      exact (ciInf_le hQ_bdd (ψ.estimator i (π, x))).trans hQle

/-- General dominance helper assuming measurability and boundedness of `offlineOptV`. -/
theorem offlineOptV_le_offlineLossToGo_of_measurable {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    [Nonempty YHat] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (hV_meas : ∀ j : Fin n,
      Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptV P_YXW K_X ℓ j p.1 p.2))
    (hV_bdd : ∃ C : ℝ, ∀ (j : Fin n) (π : ProbabilityMeasure W) (x : X),
      |offlineOptV P_YXW K_X ℓ j π x| ≤ C)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    offlineOptV P_YXW K_X ℓ i π x ≤ offlineLossToGo P_YXW K_X ℓ ψ i π x := by
  have hM : ∀ q, |ℓ q| ≤ |Classical.choose hbdd| :=
    fun q ↦ (Classical.choose_spec hbdd q).trans (le_abs_self _)
  exact offlineOptV_le_offlineLossToGo_aux P_YXW K_X hℓ hM (abs_nonneg _) hV_meas
    (Classical.choose_spec hV_bdd) (n - 1 - i.1) i rfl ψ π x

/-- **Theorem 3 (`th:opt_dp_LDI`, loss-to-go lower bound)**: for any Markov offline-learned
strategy $\psi_m^n$ and any Bellman-optimal selector $\psi^*_m$, $V_{m,i}(\pi, x; \psi_m^n) \ge
V^*_{m,i}(\pi, x)$ for all $\pi \in \Delta$, $x \in \mathsf{X}$, and rounds $i$
(`BL_DI_v1.tex`, Eq. `eq:opt_V_dp_LDI`). -/
theorem offlineOptV_le_offlineLossToGo {n : ℕ} [StandardBorelSpace W] [Nonempty W] [Nonempty YHat]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOfflineStrategy W X YHat n}
    (hopt : IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    offlineOptV P_YXW K_X ℓ i π x ≤ offlineLossToGo P_YXW K_X ℓ ψ i π x := by
  have hM : ∀ q, |ℓ q| ≤ |Classical.choose hbdd| :=
    fun q ↦ (Classical.choose_spec hbdd q).trans (le_abs_self _)
  have hV_meas : ∀ j : Fin n,
      Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptV P_YXW K_X ℓ j p.1 p.2) :=
    fun j ↦ (measurable_abs_le_offlineOptV_of_bellmanOptimal P_YXW K_X hℓ hbdd hopt j).2.2.1
  have hV_bdd : ∃ C : ℝ, ∀ (j : Fin n) (π : ProbabilityMeasure W) (x : X),
      |offlineOptV P_YXW K_X ℓ j π x| ≤ C := by
    refine ⟨(n : ℝ) * |Classical.choose hbdd|, fun j π x ↦ ?_⟩
    refine ((measurable_abs_le_offlineOptV_of_bellmanOptimal P_YXW K_X hℓ hbdd hopt j).2.2.2
      π x).trans ?_
    gcongr
    exact_mod_cast Nat.sub_le n j.1
  exact offlineOptV_le_offlineLossToGo_of_measurable P_YXW K_X hℓ hbdd hV_meas hV_bdd ψ i π x

private lemma offlineLossToGo_eq_offlineOptV_aux {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    [Nonempty YHat] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOfflineStrategy W X YHat n}
    (hopt : IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (ψ : MarkovOfflineStrategy W X YHat n) (π : ProbabilityMeasure W) :
    ∀ (k : ℕ) (i : Fin n), n - 1 - i.1 = k →
      (∀ (j : Fin n), i.1 ≤ j.1 → ∀ x', ψ.estimator j (π, x') = ψ_star.estimator j (π, x')) →
      ∀ x, offlineLossToGo P_YXW K_X ℓ ψ i π x = offlineOptV P_YXW K_X ℓ i π x
  | 0, i, hik, heq, x => by
      have hi : i.1 + 1 = n := by omega
      have hVe := (measurable_abs_le_offlineOptV_of_bellmanOptimal P_YXW K_X hℓ hbdd hopt i).2.1
      rw [offlineLossToGo_of_last P_YXW K_X hℓ hbdd ψ hi π x, heq i le_rfl x, hVe π x,
        offlineOptQ_of_last P_YXW K_X ℓ hi π x _]
  | k + 1, i, hik, heq, x => by
      have hi : i.1 + 1 < n := by omega
      let i' : Fin n := ⟨i.1 + 1, hi⟩
      have hVe := (measurable_abs_le_offlineOptV_of_bellmanOptimal P_YXW K_X hℓ hbdd hopt i).2.1
      have ih : ∀ x', offlineLossToGo P_YXW K_X ℓ ψ i' π x' = offlineOptV P_YXW K_X ℓ i' π x' :=
        fun x' ↦ offlineLossToGo_eq_offlineOptV_aux P_YXW K_X hℓ hbdd hopt ψ π k i'
          (by dsimp [i']; omega) (fun j hj x'' ↦ heq j (by dsimp [i'] at hj; omega) x'') x'
      rw [offlineLossToGo_of_lt P_YXW K_X hℓ hbdd ψ hi π x, heq i le_rfl x, hVe π x,
        offlineOptQ_of_lt P_YXW K_X ℓ hi π x (ψ_star.estimator i (π, x))]
      congr 1
      exact integral_congr_ae (Eventually.of_forall ih)

/-- **Theorem 3 (`th:opt_dp_LDI`, loss-to-go equality)**: if a Markov strategy $\psi_m^n$ agrees
with a Bellman-optimal selector $\psi^*_m$ from round $i$ onward, then
$V_{m,i}(\pi, x; \psi_m^n) = V^*_{m,i}(\pi, x)$ (`BL_DI_v1.tex:507`). -/
theorem offlineLossToGo_eq_offlineOptV_of_eq {n : ℕ} [StandardBorelSpace W] [Nonempty W]
    [Nonempty YHat] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOfflineStrategy W X YHat n}
    (hopt : IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (heq : ∀ (j : Fin n), i.1 ≤ j.1 → ∀ π' x',
      ψ.estimator j (π', x') = ψ_star.estimator j (π', x'))
    (π : ProbabilityMeasure W) (x : X) :
    offlineLossToGo P_YXW K_X ℓ ψ i π x = offlineOptV P_YXW K_X ℓ i π x :=
  offlineLossToGo_eq_offlineOptV_aux P_YXW K_X hℓ hbdd hopt ψ π (n - 1 - i.1) i rfl
    (fun j hj x' ↦ heq j hj π x') x

/-- **Theorem 3 (`th:opt_dp_LDI`, global optimality)**: under `IsOfflineBellmanOptimal`, the
induced offline strategy $\psi^*_m$ attains the minimum of `offlineInferenceLoss` over all general
offline-learned strategies $\psi_m^n$, with minimum value $\mathbb{E}[V^*_{m,1}(\pi_m, X_1)]$
(`BL_DI_v1.tex:500-508`). -/
theorem isLeast_offlineInferenceLoss_of_bellmanOptimal {m n : ℕ} (hn : 0 < n)
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ψ_star : MarkovOfflineStrategy W X YHat n}
    (hopt : IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star) :
    let v_opt := ∫ p, offlineOptV P_YXW K_X ℓ ⟨0, hn⟩ (offlinePosterior P_W P_ZW p.1) p.2
      ∂ ((P_ZW ∘ₘ P_W).prod P_X1)
    IsLeast (Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
      offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) v_opt ∧
    offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_star.toOfflineStrategy P_W P_ZW) K_X =
      v_opt := by
  intro v_opt
  have hach : offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_star.toOfflineStrategy P_W P_ZW) K_X =
      v_opt := by
    rw [offlineInferenceLoss_markov_eq_integral_lossToGo hn P_W P_ZW P_X1 P_YXW hℓ hbdd ψ_star K_X]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    exact offlineLossToGo_eq_offlineOptV_of_eq P_YXW K_X hℓ hbdd hopt ψ_star ⟨0, hn⟩
      (fun _ _ _ _ ↦ rfl) _ _
  refine ⟨⟨⟨ψ_star.toOfflineStrategy P_W P_ZW, hach⟩, ?_⟩, hach⟩
  rintro _ ⟨ψ, rfl⟩
  obtain ⟨ψ_bar, hmarkov_le⟩ :=
    exists_markov_offlineInferenceLoss_le P_W P_ZW P_X1 P_YXW hℓ hbdd ψ K_X
  refine le_trans ?_ hmarkov_le
  rw [offlineInferenceLoss_markov_eq_integral_lossToGo hn P_W P_ZW P_X1 P_YXW hℓ hbdd ψ_bar K_X]
  have hM : ∀ q, |ℓ q| ≤ |Classical.choose hbdd| :=
    fun q ↦ (Classical.choose_spec hbdd q).trans (le_abs_self _)
  obtain ⟨-, -, hVm, hVb⟩ :=
    measurable_abs_le_offlineOptV_of_bellmanOptimal P_YXW K_X hℓ hbdd hopt ⟨0, hn⟩
  let ν := (P_ZW ∘ₘ P_W).prod P_X1
  have hpost_meas : Measurable (fun p : (Fin m → Z) × X ↦
      (offlinePosterior P_W P_ZW p.1, p.2)) :=
    ((measurable_offlinePosterior P_W P_ZW).comp measurable_fst).prodMk measurable_snd
  have hIntV : Integrable (fun p : (Fin m → Z) × X ↦
      offlineOptV P_YXW K_X ℓ ⟨0, hn⟩ (offlinePosterior P_W P_ZW p.1) p.2) ν :=
    Integrable.of_bound (hVm.comp hpost_meas).aestronglyMeasurable
      ((n : ℝ) * |Classical.choose hbdd|)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; simpa using hVb (offlinePosterior P_W P_ZW p.1) p.2)
  have hIntL : Integrable (fun p : (Fin m → Z) × X ↦
      offlineLossToGo P_YXW K_X ℓ ψ_bar ⟨0, hn⟩ (offlinePosterior P_W P_ZW p.1) p.2) ν :=
    Integrable.of_bound
      ((measurable_offlineLossToGo P_YXW K_X hℓ hbdd ψ_bar ⟨0, hn⟩).comp
        hpost_meas).aestronglyMeasurable
      ((n : ℝ) * |Classical.choose hbdd|)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        simpa using abs_offlineLossToGo_le P_YXW K_X hℓ hM (abs_nonneg _) ψ_bar ⟨0, hn⟩
          (offlinePosterior P_W P_ZW p.1) p.2)
  exact integral_mono hIntV hIntL fun p ↦
    offlineOptV_le_offlineLossToGo P_YXW K_X hℓ hbdd hopt ψ_bar ⟨0, hn⟩
      (offlinePosterior P_W P_ZW p.1) p.2

private lemma offlineOptQ_subproblem {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) :
    ∀ (r : ℕ) (k : Fin (n - i.1)), n - i.1 - 1 - k.1 = r →
      ∀ π x yhat,
        offlineOptQ P_YXW (subproblemKernels K_X i) ℓ k π x yhat =
          offlineOptQ P_YXW K_X ℓ ⟨i.1 + k.1, by omega⟩ π x yhat
  | 0, k, hrk, π, x, yhat => by
      rw [offlineOptQ_of_last P_YXW (subproblemKernels K_X i) ℓ (by omega) π x yhat,
        offlineOptQ_of_last P_YXW K_X ℓ (by dsimp; omega) π x yhat]
  | r + 1, k, hrk, π, x, yhat => by
      have hk : k.1 + 1 < n - i.1 := by omega
      have hik : (i.1 + k.1) + 1 < n := by omega
      rw [offlineOptQ_of_lt P_YXW (subproblemKernels K_X i) ℓ hk π x yhat,
        offlineOptQ_of_lt P_YXW K_X ℓ hik π x yhat]
      congr 1
      rw [subproblemKernels_apply K_X i ⟨k.1, Nat.lt_sub_of_add_lt hk⟩]
      refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
      rw [offlineOptV_def, offlineOptV_def]
      refine iInf_congr fun yhat' ↦ ?_
      exact offlineOptQ_subproblem P_YXW K_X ℓ i r ⟨k.1 + 1, hk⟩ (by dsimp; omega)
        π x' yhat'

private lemma isOfflineBellmanOptimal_dropFrom {n : ℕ}
    (P_YXW : Kernel (X × W) Y) (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) {ψ_star : MarkovOfflineStrategy W X YHat n}
    (hopt : IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star) :
    IsOfflineBellmanOptimal P_YXW (subproblemKernels K_X i) ℓ (ψ_star.dropFrom i) := by
  rw [isOfflineBellmanOptimal_iff]
  intro k π x yhat
  rw [MarkovOfflineStrategy.dropFrom_estimator,
    offlineOptQ_subproblem P_YXW K_X ℓ i (n - i.1 - 1 - k.1) k rfl,
    offlineOptQ_subproblem P_YXW K_X ℓ i (n - i.1 - 1 - k.1) k rfl]
  exact (isOfflineBellmanOptimal_iff _ _ _ _).1 hopt ⟨i.1 + k.1, by omega⟩ π x yhat

/-- **Corollary 1 (`BL_DI_v1.tex:549-555`)**: for any round $i$ and any round-$i$ observation
distribution $P_{X_i}$, the tail Bellman strategy $(\psi^*_{m,i}, \ldots, \psi^*_{m,n})$ minimizes
the expected tail inference loss from round $i$ onward with minimum $\mathbb{E}[V^*_{m,i}(\pi_m,
X_i)]$. -/
theorem corollary1_isLeast_offlineTailLoss {m n : ℕ}
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace YHat] [Nonempty YHat]
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ψ_star : MarkovOfflineStrategy W X YHat n}
    (hopt : IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (i : Fin n) (P_Xi : Measure X) [IsProbabilityMeasure P_Xi] :
    let v_opt := ∫ p, offlineOptV P_YXW K_X ℓ i (offlinePosterior P_W P_ZW p.1) p.2
      ∂ ((P_ZW ∘ₘ P_W).prod P_Xi)
    IsLeast (Set.range fun ψ_tail : OfflineStrategy Z X YHat m (n - i.1) ↦
      offlineInferenceLoss P_W P_ZW P_Xi P_YXW ℓ ψ_tail (subproblemKernels K_X i)) v_opt ∧
    offlineInferenceLoss P_W P_ZW P_Xi P_YXW ℓ
        ((ψ_star.dropFrom i).toOfflineStrategy P_W P_ZW) (subproblemKernels K_X i) =
      v_opt := by
  intro v_opt
  dsimp only [v_opt]
  have hres := isLeast_offlineInferenceLoss_of_bellmanOptimal (Nat.sub_pos_of_lt i.2)
    P_W P_ZW P_Xi P_YXW hℓ hbdd (subproblemKernels K_X i)
    (isOfflineBellmanOptimal_dropFrom P_YXW K_X ℓ i hopt)
  dsimp only at hres
  simpa only [offlineOptV_subproblem_zero] using hres

end OfflineDynamicProgramming

/-! ### Countable and finite action spaces $\widehat{\mathsf{Y}}$ -/

section CountableAndFiniteYHat

variable {W Z X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]

private lemma measurable_abs_le_offlineOptV_countable_aux {n : ℕ} [Countable YHat] [Nonempty YHat]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M) :
    ∀ (k : ℕ) (i : Fin n), n - 1 - i.1 = k →
      Measurable (fun p : (ProbabilityMeasure W × X) × YHat ↦
        offlineOptQ P_YXW K_X ℓ i p.1.1 p.1.2 p.2) ∧
      (∀ π x yhat, |offlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((k + 1 : ℕ) : ℝ) * M) ∧
      Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptV P_YXW K_X ℓ i p.1 p.2) ∧
      (∀ π x, |offlineOptV P_YXW K_X ℓ i π x| ≤ ((k + 1 : ℕ) : ℝ) * M)
  | 0, i, hik => by
      have hi : i.1 + 1 = n := by omega
      have hQ_meas := measurable_offlineOptQ_of_last P_YXW K_X hℓ hi
      have hQ_bdd : ∀ π x yhat, |offlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((0 + 1 : ℕ) : ℝ) * M := by
        intro π x yhat
        rw [offlineOptQ_of_last P_YXW K_X ℓ hi π x yhat]
        exact (abs_posteriorExpectedLoss_le P_YXW hM π x yhat).trans_eq (by norm_num)
      have hV_meas : Measurable (fun p : ProbabilityMeasure W × X ↦
          offlineOptV P_YXW K_X ℓ i p.1 p.2) := by
        simp_rw [offlineOptV_def]
        exact Measurable.iInf fun yhat ↦ hQ_meas.comp (measurable_id.prodMk measurable_const)
      have hV_bdd : ∀ π x, |offlineOptV P_YXW K_X ℓ i π x| ≤ ((0 + 1 : ℕ) : ℝ) * M := fun π x ↦ by
        rw [offlineOptV_def]
        refine abs_le.mpr ⟨le_ciInf fun yhat ↦ neg_le_of_abs_le (hQ_bdd π x yhat), ?_⟩
        obtain ⟨y₀⟩ := ‹Nonempty YHat›
        exact (ciInf_le ⟨-(((0 + 1 : ℕ) : ℝ) * M), by
          rintro _ ⟨y, rfl⟩; exact neg_le_of_abs_le (hQ_bdd π x y)⟩ y₀).trans
          (le_of_abs_le (hQ_bdd π x y₀))
      exact ⟨hQ_meas, hQ_bdd, hV_meas, hV_bdd⟩
  | k + 1, i, hik => by
      have hi : i.1 + 1 < n := by omega
      let i' : Fin n := ⟨i.1 + 1, hi⟩
      obtain ⟨_, _, hV'_meas, hV'_bdd⟩ :=
        measurable_abs_le_offlineOptV_countable_aux P_YXW K_X hℓ hM hM0 k i'
          (by dsimp [i']; omega)
      have hQ_meas := measurable_offlineOptQ_of_lt P_YXW K_X hℓ hi hV'_meas
      have hQ_bdd : ∀ π x yhat,
          |offlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((k + 1 + 1 : ℕ) : ℝ) * M := by
        intro π x yhat
        refine (abs_offlineOptQ_of_lt_le P_YXW K_X hM hi π x (hV'_bdd π) yhat).trans_eq ?_
        push_cast; ring
      have hV_meas : Measurable (fun p : ProbabilityMeasure W × X ↦
          offlineOptV P_YXW K_X ℓ i p.1 p.2) := by
        simp_rw [offlineOptV_def]
        exact Measurable.iInf fun yhat ↦ hQ_meas.comp (measurable_id.prodMk measurable_const)
      have hV_bdd : ∀ π x, |offlineOptV P_YXW K_X ℓ i π x| ≤ ((k + 1 + 1 : ℕ) : ℝ) * M := by
        intro π x; rw [offlineOptV_def]
        refine abs_le.mpr ⟨le_ciInf fun yhat ↦ neg_le_of_abs_le (hQ_bdd π x yhat), ?_⟩
        obtain ⟨y₀⟩ := ‹Nonempty YHat›
        exact (ciInf_le ⟨-(((k + 1 + 1 : ℕ) : ℝ) * M), by
          rintro _ ⟨y, rfl⟩; exact neg_le_of_abs_le (hQ_bdd π x y)⟩ y₀).trans
          (le_of_abs_le (hQ_bdd π x y₀))
      exact ⟨hQ_meas, hQ_bdd, hV_meas, hV_bdd⟩

/-- Unconditional joint measurability and boundedness of `offlineOptV` when $\widehat{\mathsf{Y}}$
is countable and nonempty. -/
theorem measurable_offlineOptV_of_countable {n : ℕ} [Countable YHat] [Nonempty YHat]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (i : Fin n) :
    let M := |Classical.choose hbdd|
    Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptV P_YXW K_X ℓ i p.1 p.2) ∧
      (∀ π x, |offlineOptV P_YXW K_X ℓ i π x| ≤ ((n - i.1 : ℕ) : ℝ) * M) := by
  have hM : ∀ q, |ℓ q| ≤ |Classical.choose hbdd| :=
    fun q ↦ (Classical.choose_spec hbdd q).trans (le_abs_self _)
  obtain ⟨-, -, hVm, hVb⟩ :=
    measurable_abs_le_offlineOptV_countable_aux P_YXW K_X hℓ hM (abs_nonneg _) (n - 1 - i.1) i rfl
  refine ⟨hVm, fun π x ↦ (hVb π x).trans_eq ?_⟩
  congr 1; exact congrArg Nat.cast (by omega)

/-- Unconditional loss-to-go lower bound $V_{m,i}(\pi, x; \psi_m^n) \ge V^*_{m,i}(\pi, x)$ for
countable nonempty $\widehat{\mathsf{Y}}$ without assuming existence of an optimal selector. -/
theorem offlineOptV_le_offlineLossToGo_of_countable {n : ℕ}
    [StandardBorelSpace W] [Nonempty W] [Countable YHat] [Nonempty YHat]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    offlineOptV P_YXW K_X ℓ i π x ≤ offlineLossToGo P_YXW K_X ℓ ψ i π x := by
  have hV_meas : ∀ j : Fin n,
      Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptV P_YXW K_X ℓ j p.1 p.2) :=
    fun j ↦ (measurable_offlineOptV_of_countable P_YXW K_X hℓ hbdd j).1
  have hV_bdd : ∃ C : ℝ, ∀ (j : Fin n) (π : ProbabilityMeasure W) (x : X),
      |offlineOptV P_YXW K_X ℓ j π x| ≤ C := by
    refine ⟨(n : ℝ) * |Classical.choose hbdd|, fun j π x ↦ ?_⟩
    refine ((measurable_offlineOptV_of_countable P_YXW K_X hℓ hbdd j).2 π x).trans ?_
    gcongr
    exact_mod_cast Nat.sub_le n j.1
  exact offlineOptV_le_offlineLossToGo_of_measurable P_YXW K_X hℓ hbdd hV_meas hV_bdd ψ i π x

private def argminFin {α : Type*} : ∀ {N : ℕ}, (Fin (N + 1) → α → ℝ) → α → Fin (N + 1)
  | 0, _, _ => 0
  | _ + 1, g, a =>
      let j := argminFin (fun k ↦ g k.succ) a
      if g 0 a ≤ g j.succ a then 0 else j.succ

private lemma argminFin_le {α : Type*} :
    ∀ {N : ℕ} (g : Fin (N + 1) → α → ℝ) (a : α) (k : Fin (N + 1)),
      g (argminFin g a) a ≤ g k a
  | 0, g, a, k => by fin_cases k; exact le_rfl
  | N + 1, g, a, k => by
      dsimp only [argminFin]
      set j := argminFin (fun r ↦ g r.succ) a
      have ih : ∀ r : Fin (N + 1), g j.succ a ≤ g r.succ a :=
        fun r ↦ argminFin_le (fun r' ↦ g r'.succ) a r
      split_ifs with h
      · refine Fin.cases le_rfl (fun r ↦ h.trans (ih r)) k
      · exact Fin.cases (lt_of_not_ge h).le ih k

private lemma measurable_argminFin {α : Type*} [MeasurableSpace α] :
    ∀ {N : ℕ} (g : Fin (N + 1) → α → ℝ), (∀ k, Measurable (g k)) →
      Measurable (argminFin g)
  | 0, _, _ => measurable_const
  | N + 1, g, hg => by
      dsimp only [argminFin]
      have hj : Measurable (argminFin (fun r ↦ g r.succ)) :=
        measurable_argminFin (fun r ↦ g r.succ) fun r ↦ hg r.succ
      have hgj : Measurable (fun a ↦ g (argminFin (fun r ↦ g r.succ) a).succ a) := by
        intro s hs
        have hpre : (fun a ↦ g (argminFin (fun r ↦ g r.succ) a).succ a) ⁻¹' s =
            ⋃ r : Fin (N + 1),
              {a | argminFin (fun r' ↦ g r'.succ) a = r} ∩ {a | g r.succ a ∈ s} := by
          ext a; simp [eq_comm]
        rw [hpre]
        exact MeasurableSet.iUnion fun r ↦
          (hj (measurableSet_singleton r)).inter ((hg r.succ) hs)
      have hcond : MeasurableSet {a | g 0 a ≤ g (argminFin (fun r ↦ g r.succ) a).succ a} :=
        measurableSet_le (hg 0) hgj
      have hsucc : Measurable (Fin.succ : Fin (N + 1) → Fin (N + 2)) :=
        fun s _ ↦ (Set.toFinite (Fin.succ ⁻¹' s)).measurableSet
      exact Measurable.ite hcond measurable_const (hsucc.comp hj)

/-- Existence of a measurable Bellman-optimal Markov strategy `ψ_star` whenever `YHat` is finite and
nonempty (without requiring `[StandardBorelSpace YHat]` or `[MeasurableSingletonClass YHat]`). -/
theorem exists_offlineBellmanOptimal_of_finite {n : ℕ}
    [Finite YHat] [Nonempty YHat]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) :
    ∃ ψ_star : MarkovOfflineStrategy W X YHat n,
      IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star := by
  let _ : Fintype YHat := Fintype.ofFinite YHat
  let e : YHat ≃ Fin (Fintype.card YHat) := Fintype.equivFin YHat
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := YHat))
  let e' : YHat ≃ Fin (N + 1) := e.trans (finCongr hN)
  have hM : ∀ q, |ℓ q| ≤ |Classical.choose hbdd| :=
    fun q ↦ (Classical.choose_spec hbdd q).trans (le_abs_self _)
  have he'_symm_meas : Measurable e'.symm :=
    fun s _ ↦ (Set.toFinite (e'.symm ⁻¹' s)).measurableSet
  have hQ_meas : ∀ (i : Fin n) (yhat : YHat),
      Measurable (fun p : ProbabilityMeasure W × X ↦ offlineOptQ P_YXW K_X ℓ i p.1 p.2 yhat) :=
    fun i yhat ↦ (measurable_abs_le_offlineOptV_countable_aux P_YXW K_X hℓ hM (abs_nonneg _)
      (n - 1 - i.1) i rfl).1.comp (measurable_id.prodMk measurable_const)
  let ψ_star : MarkovOfflineStrategy W X YHat n :=
    { estimator i p := e'.symm (argminFin (fun k q ↦
        offlineOptQ P_YXW K_X ℓ i q.1 q.2 (e'.symm k)) p)
      measurable_estimator i :=
        he'_symm_meas.comp (measurable_argminFin _ fun k ↦ hQ_meas i (e'.symm k)) }
  refine ⟨ψ_star, (isOfflineBellmanOptimal_iff _ _ _ _).2 fun i π x yhat ↦ ?_⟩
  have hmin := argminFin_le (fun k (q : ProbabilityMeasure W × X) ↦
    offlineOptQ P_YXW K_X ℓ i q.1 q.2 (e'.symm k)) (π, x) (e' yhat)
  simpa [ψ_star] using hmin

/-- Unconditional global dynamic-programming optimality for finite nonempty $\widehat{\mathsf{Y}}$
with measurable singletons: combines `exists_offlineBellmanOptimal_of_finite` and Theorem 3. -/
theorem corollary_finite_offlineBellmanOptimal_isLeast {m n : ℕ} (hn : 0 < n)
    [StandardBorelSpace W] [Nonempty W]
    [Finite YHat] [MeasurableSingletonClass YHat] [Nonempty YHat]
    (P_W : Measure W) [IsProbabilityMeasure P_W]
    (P_ZW : Kernel W (Fin m → Z)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    let v_opt := ∫ p, offlineOptV P_YXW K_X ℓ ⟨0, hn⟩ (offlinePosterior P_W P_ZW p.1) p.2
      ∂ ((P_ZW ∘ₘ P_W).prod P_X1)
    ∃ ψ_star : MarkovOfflineStrategy W X YHat n,
      IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star ∧
      IsLeast (Set.range fun ψ : OfflineStrategy Z X YHat m n ↦
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ ψ K_X) v_opt ∧
      offlineInferenceLoss P_W P_ZW P_X1 P_YXW ℓ (ψ_star.toOfflineStrategy P_W P_ZW) K_X =
        v_opt := by
  intro v_opt
  dsimp only [v_opt]
  have _ : DiscreteMeasurableSpace YHat := ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  have _ : StandardBorelSpace YHat := inferInstance
  obtain ⟨ψ_star, hopt⟩ := exists_offlineBellmanOptimal_of_finite P_YXW K_X hℓ hbdd
  obtain ⟨hle, heq⟩ :=
    isLeast_offlineInferenceLoss_of_bellmanOptimal hn P_W P_ZW P_X1 P_YXW hℓ hbdd K_X hopt
  exact ⟨ψ_star, hopt, hle, heq⟩

end CountableAndFiniteYHat

end Papers.arxiv_2301_00032
