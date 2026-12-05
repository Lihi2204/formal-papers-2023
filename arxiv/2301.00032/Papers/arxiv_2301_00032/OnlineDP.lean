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

public import Papers.arxiv_2301_00032.OnlineMarkov
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bayesian Learning for Dynamic Inference: Online Dynamic Programming

This module formalizes Section 4.2 and Appendix N of `arXiv:2301.00032v1` (*Bayesian Learning for
Dynamic Inference*, Aolin Xu and Peng Guan): round-0 observation marginal, rollout identification
and backward recursion for `onlineLossToGo`, Theorem 6 (`th:opt_dp_onLDI`), Corollary 2
(subproblem tail optimality at fixed `(π, P_Xi)`, `P_π.prod P_Xi`-averaged optimality, and
prefix-conditioned trajectory optimality), and unconditional measurability and existence of
Bellman-optimal policies for countable and finite estimate spaces $\widehat{\mathsf{Y}}$.

## Source correspondence

* `BL_DI_v1.tex`, Section 4.2 (`BL_DI_v1.tex:804-897`), Eqs. `eq:dp_onLDI_V`–`eq:def_Vi_on`,
  Theorem 6 (`th:opt_dp_onLDI`, lines 828–836), Corollary 2 (lines 891–897), and Appendix N
  (`appd:th:opt_dp_onLDI`).

## Formalization notes

None in this module; see `Papers/arxiv-2301.00032/README.md` (`## Formalization Notes`) for
non-attainment counterexamples when $\widehat{\mathsf{Y}}$ is non-compact.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

section Helpers

private lemma exists_nonneg_bound {α : Type*} {f : α → ℝ} (h : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M :=
  let ⟨M₀, hM₀⟩ := h; ⟨|M₀|, abs_nonneg M₀, fun x ↦ (hM₀ x).trans (le_abs_self M₀)⟩

private lemma integrable_of_meas_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma abs_integral_markov_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact hC x)).trans (by simp)

private lemma abs_ciInf_le_of_abs_le {ι : Type*} [Nonempty ι] {f : ι → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : |⨅ a, f a| ≤ C :=
  abs_le.mpr ⟨le_ciInf fun a ↦ (abs_le.mp (hf a)).1,
    (ciInf_le ⟨-C, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (hf a)).1⟩
      (Classical.arbitrary ι)).trans (abs_le.mp (hf _)).2⟩

private lemma probabilityMeasure_toProbabilityMeasure_coe {W : Type*} [MeasurableSpace W]
    (π : ProbabilityMeasure W) : (π : Measure W).toProbabilityMeasure = π :=
  ProbabilityMeasure.toMeasure_injective (Measure.coe_toProbabilityMeasure (π : Measure W))

private lemma isMarkovKernel_remKernels {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] (i : Fin n) (d : Fin (n - 1 - i.1)) :
    IsMarkovKernel (remKernels K_X i d) := by
  rw [remKernels_apply]; infer_instance

private lemma measurable_ciInf_of_bdd {α ι : Type*} [MeasurableSpace α] [Countable ι]
    [Nonempty ι] (f : ι → α → ℝ) (hf : ∀ a, Measurable (f a))
    (hbdd : ∀ x, BddBelow (range fun a ↦ f a x)) : Measurable fun x ↦ ⨅ a, f a x := by
  refine measurable_of_Ici fun c ↦ ?_
  have hpre : (fun x ↦ ⨅ a, f a x) ⁻¹' Ici c = ⋂ a : ι, (f a) ⁻¹' Ici c := by
    ext x; simp only [mem_preimage, mem_Ici, mem_iInter, le_ciInf_iff (hbdd x)]
  rw [hpre]; exact MeasurableSet.iInter fun a ↦ (hf a) measurableSet_Ici

private lemma measurable_onlineOptQ_comp {W X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] {n : ℕ}
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
    {ℓ : X × Y × YHat → ℝ} (hℓ : Measurable ℓ) (i : Fin n)
    (g : ProbabilityMeasure W × X → YHat) (hg : Measurable g)
    (hV1 : ∀ hi : i.1 + 1 < n, Measurable (fun s : ProbabilityMeasure W × X ↦
      onlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ s.1 s.2)) :
    Measurable (fun s : ProbabilityMeasure W × X ↦
      onlineOptQ P_YXW K_X ℓ i s.1 s.2 (g s)) := by
  by_cases hi : i.1 + 1 < n
  · let κ : Kernel (ProbabilityMeasure W × X) (ProbabilityMeasure W × X) :=
      (onlineBeliefObsKernel P_YXW (K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩)).comap
        (fun s ↦ (s, g s)) (measurable_id.prodMk hg)
    have heq : (fun s : ProbabilityMeasure W × X ↦ onlineOptQ P_YXW K_X ℓ i s.1 s.2 (g s)) =
        fun s ↦ posteriorExpectedLoss P_YXW ℓ s.1 s.2 (g s) +
          ∫ s', onlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ s'.1 s'.2 ∂ κ s := funext fun s ↦ by
      rw [onlineOptQ_of_lt P_YXW K_X ℓ hi]; rfl
    rw [heq]
    exact ((measurable_posteriorExpectedLoss P_YXW hℓ).comp
      (measurable_fst.prodMk (measurable_snd.prodMk hg))).add
      (((hV1 hi).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
        (κ := κ)).measurable
  · have heq : (fun s : ProbabilityMeasure W × X ↦ onlineOptQ P_YXW K_X ℓ i s.1 s.2 (g s)) =
        fun s ↦ posteriorExpectedLoss P_YXW ℓ s.1 s.2 (g s) :=
      funext fun s ↦ onlineOptQ_of_last P_YXW K_X ℓ (by omega) s.1 s.2 (g s)
    rw [heq]
    exact (measurable_posteriorExpectedLoss P_YXW hℓ).comp
      (measurable_fst.prodMk (measurable_snd.prodMk hg))

end Helpers

/-! ### Round-0 Marginal, Tail-Value Identification, and Loss-to-Go Recursion -/

section TailRolloutAndLossToGo

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- For any horizon `0 < n` and any online strategy `ψ`, pushing `onlineMeasure` forward along
the round-`0` observation `onlineX ⟨0, hn⟩` recovers `P_X1`. -/
theorem map_onlineX_zero_onlineMeasure {n : ℕ} (hn : 0 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW] (ψ : OnlineStrategy X Y YHat n)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)] :
    (onlineMeasure P_W P_X1 P_YXW ψ K_X).map (onlineX ⟨0, hn⟩) = P_X1 := by
  let proj1 : OnlineSample W X Y YHat n → OnlineSample W X Y YHat 1 :=
    fun ω ↦ (ω.1, fun j : Fin 1 ↦ ω.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩)
  have hproj1 : Measurable proj1 := measurable_fst.prodMk (Measurable.of_eval fun j : Fin 1 ↦
    (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩ : Fin n)).comp measurable_snd)
  let snoc0 : OnlineSample W X Y YHat 0 × (X × Y × YHat) → OnlineSample W X Y YHat 1 :=
    fun p ↦ (p.1.1, Fin.snoc (α := fun _ ↦ X × Y × YHat) p.1.2 p.2)
  have hsnoc0 : Measurable snoc0 := (measurable_fst.comp measurable_fst).prodMk
    (Measurable.of_eval <| Fin.lastCases
      (by simp only [Fin.snoc_last]; exact measurable_snd) fun j ↦ Fin.elim0 j)
  have hfst : onlineX (0 : Fin 1) ∘ snoc0 = fun p ↦ p.2.1 := by
    funext p; dsimp [snoc0]
    rw [onlineX_apply, show (0 : Fin 1) = Fin.last 0 from rfl]; dsimp only; rw [Fin.snoc_last]
  rw [show onlineX ⟨0, hn⟩ = onlineX (0 : Fin 1) ∘ proj1 from by funext ω; simp [proj1],
    ← Measure.map_map (measurable_onlineX (0 : Fin 1)) hproj1,
    map_take_onlineMeasure 1 hn P_W P_X1 P_YXW ψ K_X, onlineMeasure_succ]
  change (Measure.map snoc0 (_ ⊗ₘ _)).map (onlineX (0 : Fin 1)) = P_X1
  rw [Measure.map_map (measurable_onlineX (0 : Fin 1)) hsnoc0, hfst]
  have hf_m : Measurable (fun p : OnlineSample W X Y YHat 0 × (X × Y × YHat) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  ext s hs
  rw [Measure.map_apply hf_m hs, Measure.compProd_apply (hf_m hs)]
  refine (lintegral_congr fun ω0 ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  rw [show Prod.mk ω0 ⁻¹'
        ((fun p : OnlineSample W X Y YHat 0 × (X × Y × YHat) ↦ p.2.1) ⁻¹' s) =
      Prod.fst ⁻¹' s from rfl,
    ← Measure.map_apply measurable_fst hs, onlineStepKernel_apply, ← Measure.fst,
    Measure.fst_compProd, onlineNextObsKernel_zero, Kernel.const_apply]

section

variable [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
variable {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
variable (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
variable {ℓ : X × Y × YHat → ℝ}

private lemma integrable_online_roundPostLoss
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (j : Fin n) :
    Integrable (fun ω ↦ posteriorExpectedLoss P_YXW ℓ
        (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X) :=
  integrable_of_meas_abs_le ((measurable_posteriorExpectedLoss P_YXW hℓ).comp
    ((measurable_onlinePi P_W P_YXW j).prodMk ((measurable_onlineX j).prodMk
      (measurable_onlineYHat j)))) fun _ ↦ abs_posteriorExpectedLoss_le P_YXW hM _ _ _

section

variable [StandardBorelSpace X] [StandardBorelSpace YHat]

private lemma integral_subproblem_round0_eq (hℓ : Measurable ℓ)
    (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    let ψ_sub := (ψ.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW
    let K_sub := subproblemKernels K_X i
    let j0 : Fin (n - i.1) := ⟨0, Nat.sub_pos_of_lt i.2⟩
    (∫ ω, posteriorExpectedLoss P_YXW ℓ (onlinePi (π : Measure W) P_YXW j0 ω)
        (onlineX j0 ω) (onlineYHat j0 ω)
        ∂ onlineMeasure (π : Measure W) (Measure.dirac x) P_YXW ψ_sub K_sub) =
      posteriorExpectedLoss P_YXW ℓ π x (ψ.estimator i (π, x)) := by
  intro ψ_sub K_sub j0
  let μ_sub := onlineMeasure (π : Measure W) (Measure.dirac x) P_YXW ψ_sub K_sub
  have hae : (fun ω ↦ posteriorExpectedLoss P_YXW ℓ
        (onlinePi (π : Measure W) P_YXW j0 ω) (onlineX j0 ω) (onlineYHat j0 ω)) =ᵐ[μ_sub]
      fun ω ↦ posteriorExpectedLoss P_YXW ℓ π (onlineX j0 ω)
        (ψ.estimator i (π, onlineX j0 ω)) := by
    filter_upwards [onlineYHat_ae_eq_estimator (π : Measure W) (Measure.dirac x) P_YXW
      ψ_sub K_sub j0] with ω hω
    have hpi : onlinePi (π : Measure W) P_YXW j0 ω = π := by simp [onlinePi_apply, j0]
    have h0 : onlineBelief (π : Measure W) P_YXW j0.1 (onlineZPrefix j0 ω) = π := by simp [j0]
    rw [hpi, hω]
    simp only [ψ_sub, MarkovOnlineStrategy.toOnlineStrategy_estimator,
      MarkovOnlineStrategy.dropFrom_estimator, h0]
    rw [show (⟨i.1 + j0.1, by omega⟩ : Fin n) = i from Fin.ext (by simp [j0])]
  have hm : Measurable (fun x' : X ↦
      posteriorExpectedLoss P_YXW ℓ π x' (ψ.estimator i (π, x'))) :=
    (measurable_posteriorExpectedLoss P_YXW hℓ).comp
      (measurable_const.prodMk (measurable_id.prodMk
        ((ψ.measurable_estimator i).comp (measurable_const.prodMk measurable_id))))
  rw [integral_congr_ae hae,
    ← integral_map (measurable_onlineX j0).aemeasurable hm.aestronglyMeasurable,
    map_onlineX_zero_onlineMeasure (Nat.sub_pos_of_lt i.2) (π : Measure W) (Measure.dirac x)
      P_YXW ψ_sub K_sub, integral_dirac]

/-- Terminal equation for `onlineLossToGo` at the last round (`i.1 + 1 = n`). -/
theorem onlineLossToGo_last (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOnlineStrategy W X YHat n) {i : Fin n} (hi : i.1 + 1 = n)
    (π : ProbabilityMeasure W) (x : X) :
    onlineLossToGo P_YXW K_X ℓ ψ i π x =
      posteriorExpectedLoss P_YXW ℓ π x (ψ.estimator i (π, x)) := by
  let ψ_sub := (ψ.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW
  let K_sub := subproblemKernels K_X i
  let j0 : Fin (n - i.1) := ⟨0, Nat.sub_pos_of_lt i.2⟩
  have hsum1 : ∀ ω : OnlineSample W X Y YHat (n - i.1),
      (∑ j : Fin (n - i.1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi (π : Measure W) P_YXW j ω) (onlineX j ω) (onlineYHat j ω)) =
      posteriorExpectedLoss P_YXW ℓ (onlinePi (π : Measure W) P_YXW j0 ω)
        (onlineX j0 ω) (onlineYHat j0 ω) := fun ω ↦ by
    rw [← Equiv.sum_comp (finCongr (by omega : 1 = n - i.1)), Fin.sum_univ_one]
    exact congrArg (fun idx ↦ posteriorExpectedLoss P_YXW ℓ
      (onlinePi (π : Measure W) P_YXW idx ω) (onlineX idx ω) (onlineYHat idx ω)) (Fin.ext rfl)
  rw [onlineLossToGo_def, onlineInferenceLoss_eq_onlineReducedLoss_of_bdd (π : Measure W)
      (Measure.dirac x) P_YXW hℓ hbdd, onlineReducedLoss_def]
  change (∫ ω, (∑ j : Fin (n - i.1), posteriorExpectedLoss P_YXW ℓ
      (onlinePi (π : Measure W) P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      ∂ onlineMeasure (π : Measure W) (Measure.dirac x) P_YXW ψ_sub K_sub) = _
  simp_rw [hsum1]; exact integral_subproblem_round0_eq P_YXW K_X hℓ ψ i π x

/-- Exact identification of `onlineLossToGo` with `onlineMarkovTailVal` on the remaining tail
kernels and estimators. -/
theorem onlineLossToGo_eq_onlineMarkovTailVal (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    onlineLossToGo P_YXW K_X ℓ ψ i π x =
      onlineMarkovTailVal P_YXW ℓ (n - 1 - i.1) (remKernels K_X i)
        (fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩) π x := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  let ψ_sub := (ψ.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW
  let K_sub := subproblemKernels K_X i
  let k := n - 1 - i.1
  let φ_rem : Fin (k + 1) → ProbabilityMeasure W × X → YHat :=
    fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩
  have hφ_rem : ∀ d, Measurable (φ_rem d) := fun d ↦ ψ.measurable_estimator _
  have _ := isMarkovKernel_remKernels K_X i
  have htail := integral_online_tailSum_eq_markovTailVal (π : Measure W) (Measure.dirac x) P_YXW
    hℓ hM hM0 ψ_sub K_sub k 0 (by dsimp [k]; omega) (remKernels K_X i) φ_rem hφ_rem
    (fun d ↦ by simp only [remKernels_apply, subproblemKernels_apply, K_sub]
                exact congrArg K_X (Fin.ext (by dsimp; omega)))
    (fun d j hj p ↦ by
      simp only [ψ_sub, MarkovOnlineStrategy.toOnlineStrategy_estimator,
        MarkovOnlineStrategy.dropFrom_estimator, φ_rem]
      exact congrArg (fun idx ↦ ψ.estimator idx
        (onlineBelief (π : Measure W) P_YXW j.1 p.1, p.2.2))
        (Fin.ext (by dsimp; rw [hj]; omega)))
  have hsum : ∀ ω : OnlineSample W X Y YHat (n - i.1),
      (∑ j : Fin (n - i.1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi (π : Measure W) P_YXW j ω) (onlineX j ω) (onlineYHat j ω)) =
      ∑ d : Fin (k + 1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi (π : Measure W) P_YXW ⟨0 + d.1, by omega⟩ ω)
        (onlineX ⟨0 + d.1, by omega⟩ ω) (onlineYHat ⟨0 + d.1, by omega⟩ ω) := fun ω ↦
    Fintype.sum_equiv (finCongr (by dsimp [k]; omega : n - i.1 = k + 1)) _ _ fun d ↦ by
      congr 2 <;> exact Fin.ext (by simp)
  have hpi0 : ∀ ω : OnlineSample W X Y YHat (n - i.1),
      onlinePi (π : Measure W) P_YXW ⟨0, Nat.sub_pos_of_lt i.2⟩ ω = π :=
    fun ω ↦ by simp [onlinePi_apply]
  have hv_meas : Measurable (fun x' : X ↦
      onlineMarkovTailVal P_YXW ℓ k (remKernels K_X i) φ_rem π x') :=
    (measurable_onlineMarkovTailVal P_YXW hℓ k (remKernels K_X i) φ_rem hφ_rem).comp
      (measurable_const.prodMk measurable_id)
  rw [onlineLossToGo_def, onlineInferenceLoss_eq_onlineReducedLoss_of_bdd (π : Measure W)
    (Measure.dirac x) P_YXW hℓ ⟨M, hM⟩, onlineReducedLoss_def]
  change (∫ ω, (∑ j : Fin (n - i.1), posteriorExpectedLoss P_YXW ℓ
    (onlinePi (π : Measure W) P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
    ∂ onlineMeasure (π : Measure W) (Measure.dirac x) P_YXW ψ_sub K_sub) = _
  simp_rw [hsum]; rw [htail]; simp_rw [hpi0]
  rw [← integral_map (measurable_onlineX ⟨0, Nat.sub_pos_of_lt i.2⟩).aemeasurable
      hv_meas.aestronglyMeasurable,
    map_onlineX_zero_onlineMeasure (Nat.sub_pos_of_lt i.2) (π : Measure W) (Measure.dirac x)
      P_YXW ψ_sub K_sub, integral_dirac]

/-- Joint measurability of `(π, x) ↦ onlineLossToGo P_YXW K_X ℓ ψ i π x`. -/
@[fun_prop]
theorem measurable_onlineLossToGo (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n) :
    Measurable (fun s : ProbabilityMeasure W × X ↦
      onlineLossToGo P_YXW K_X ℓ ψ i s.1 s.2) := by
  have _ := isMarkovKernel_remKernels K_X i
  have heq : (fun s : ProbabilityMeasure W × X ↦ onlineLossToGo P_YXW K_X ℓ ψ i s.1 s.2) =
      fun s ↦ onlineMarkovTailVal P_YXW ℓ (n - 1 - i.1) (remKernels K_X i)
        (fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩) s.1 s.2 :=
    funext fun s ↦ onlineLossToGo_eq_onlineMarkovTailVal P_YXW K_X hℓ hbdd ψ i s.1 s.2
  rw [heq]
  exact measurable_onlineMarkovTailVal P_YXW hℓ (n - 1 - i.1) (remKernels K_X i)
    (fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩) fun d ↦ ψ.measurable_estimator _

/-- Uniform bound on `onlineLossToGo` in terms of remaining rounds `n - i.1` and loss bound `M`. -/
theorem abs_onlineLossToGo_le (hℓ : Measurable ℓ) {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M)
    (hM0 : 0 ≤ M) (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    |onlineLossToGo P_YXW K_X ℓ ψ i π x| ≤ ((n - i.1 : ℕ) : ℝ) * M := by
  have _ := isMarkovKernel_remKernels K_X i
  rw [onlineLossToGo_eq_onlineMarkovTailVal P_YXW K_X hℓ ⟨M, hM⟩ ψ i π x]
  exact (abs_onlineMarkovTailVal_le P_YXW hM hM0 (n - 1 - i.1) (remKernels K_X i)
    (fun d ↦ ψ.estimator ⟨i.1 + d.1, by omega⟩) π x).trans_eq
    (by rw [show n - 1 - i.1 + 1 = n - i.1 by omega])

private lemma integral_tailSum_markov_eq_onlineLossToGo
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (ψ_mark : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (hmatch_mark : ∀ j : Fin n, i.1 ≤ j.1 → ∀ p,
      ψ.estimator j p = ψ_mark.estimator j (onlineBelief P_W P_YXW j.1 p.1, p.2.2)) :
    (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1),
        posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) =
      ∫ ω, onlineLossToGo P_YXW K_X ℓ ψ_mark i (onlinePi P_W P_YXW i ω) (onlineX i ω)
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  let k := n - 1 - i.1
  let φ_rem : Fin (k + 1) → ProbabilityMeasure W × X → YHat :=
    fun d ↦ ψ_mark.estimator ⟨i.1 + d.1, by omega⟩
  have _ := isMarkovKernel_remKernels K_X i
  have hfilt : ∀ ω : OnlineSample W X Y YHat n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1), posteriorExpectedLoss P_YXW ℓ
          (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω)) =
        ∑ d : Fin (k + 1), posteriorExpectedLoss P_YXW ℓ
          (onlinePi P_W P_YXW ⟨i.1 + d.1, by omega⟩ ω)
          (onlineX ⟨i.1 + d.1, by omega⟩ ω) (onlineYHat ⟨i.1 + d.1, by omega⟩ ω) := fun ω ↦
    (Finset.sum_bij (fun (d : Fin (k + 1)) _ ↦ (⟨i.1 + d.1, by omega⟩ : Fin n))
      (fun _ _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1 - i.1, by dsimp [k]; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      fun _ _ ↦ rfl).symm
  simp_rw [hfilt]
  rw [integral_online_tailSum_eq_markovTailVal P_W P_X1 P_YXW hℓ hM hM0 ψ K_X k i.1
    (by dsimp [k]; omega) (remKernels K_X i) φ_rem (fun d ↦ ψ_mark.measurable_estimator _)
    (fun d ↦ by simp [remKernels_apply])
    (fun d j hj p ↦ by
      rw [hmatch_mark j (by omega) p]
      exact congrArg (fun idx ↦ ψ_mark.estimator idx
        (onlineBelief P_W P_YXW j.1 p.1, p.2.2)) (Fin.ext (by dsimp; rw [hj])))]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    (onlineLossToGo_eq_onlineMarkovTailVal P_YXW K_X hℓ ⟨M, hM⟩ ψ_mark i _ _).symm)

/-- Expresses `onlineInferenceLoss` of a Markov online strategy as the `P_X1`-expectation of
round-`0` `onlineLossToGo`. -/
theorem onlineInferenceLoss_markov_eq_integral_onlineLossToGo (hn : 0 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOnlineStrategy W X YHat n) :
    onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ.toOnlineStrategy P_W P_YXW) K_X =
      ∫ x, onlineLossToGo P_YXW K_X ℓ ψ ⟨0, hn⟩ P_W.toProbabilityMeasure x ∂ P_X1 := by
  let i0 : Fin n := ⟨0, hn⟩
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ i0.1 ≤ j.1) = Finset.univ := by
    ext j; simp [i0]
  have hpi0 : ∀ ω : OnlineSample W X Y YHat n,
      onlinePi P_W P_YXW i0 ω = P_W.toProbabilityMeasure := fun ω ↦ by
    simp [onlinePi_apply, i0]
  rw [onlineInferenceLoss_eq_onlineReducedLoss_of_bdd P_W P_X1 P_YXW hℓ hbdd, onlineReducedLoss_def]
  have hroll := integral_tailSum_markov_eq_onlineLossToGo P_YXW K_X P_W P_X1 hℓ hbdd
    (ψ.toOnlineStrategy P_W P_YXW) ψ i0 (fun j _ p ↦ by simp)
  rw [hfilt] at hroll; rw [hroll]; simp_rw [hpi0]
  have hm : Measurable (fun x : X ↦
      onlineLossToGo P_YXW K_X ℓ ψ i0 P_W.toProbabilityMeasure x) :=
    (measurable_onlineLossToGo P_YXW K_X hℓ hbdd ψ i0).comp (measurable_const.prodMk measurable_id)
  rw [← integral_map (measurable_onlineX i0).aemeasurable hm.aestronglyMeasurable,
    map_onlineX_zero_onlineMeasure hn P_W P_X1 P_YXW _ K_X]

private lemma integral_online_nextState_eq {i : ℕ} (hi : i + 1 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (ψ : OnlineStrategy X Y YHat n) {v : ProbabilityMeasure W × X → ℝ}
    (hv_meas : Measurable v) {C : ℝ} (hv_bdd : ∀ s, |v s| ≤ C) :
    let μ := onlineMeasure P_W P_X1 P_YXW ψ K_X
    (∫ ω, v (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω) ∂μ) =
      ∫ ω, ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)
        ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω),
          ψ.estimator ⟨i, by omega⟩ (onlineRoundCondPrefix ⟨i, by omega⟩ ω)) ∂μ := by
  intro μ
  let sa_i : OnlineSample W X Y YHat n → (ProbabilityMeasure W × X) × YHat := fun ω ↦
    ((onlinePi P_W P_YXW ⟨i, by omega⟩ ω, onlineX ⟨i, by omega⟩ ω), onlineYHat ⟨i, by omega⟩ ω)
  have hsa_meas : Measurable sa_i := by fun_prop
  have hnext_meas : Measurable (fun ω : OnlineSample W X Y YHat n ↦
      (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω)) := by fun_prop
  have _ : IsProbabilityMeasure (μ.map sa_i) :=
    (Measure.isProbabilityMeasure_map_iff hsa_meas.aemeasurable).mpr inferInstance
  let κ := onlineBeliefObsKernel P_YXW (K_X ⟨i, Nat.lt_sub_of_add_lt hi⟩)
  calc
    (∫ ω, v (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω) ∂μ)
      = ∫ p, v p.2 ∂ μ.map (fun ω ↦ (sa_i ω,
          (onlinePi P_W P_YXW ⟨i + 1, hi⟩ ω, onlineX ⟨i + 1, hi⟩ ω))) :=
          (integral_map (hsa_meas.prodMk hnext_meas).aemeasurable
            (hv_meas.comp measurable_snd).aestronglyMeasurable).symm
    _ = ∫ p, v p.2 ∂ ((μ.map sa_i) ⊗ₘ κ) := by
          rw [compProd_online_stateAction_nextState hi P_W P_X1 P_YXW ψ K_X]
    _ = ∫ sa, (∫ s', v s' ∂ κ sa) ∂ μ.map sa_i :=
          Measure.integral_compProd (integrable_of_meas_abs_le (hv_meas.comp measurable_snd)
            fun p ↦ hv_bdd p.2)
    _ = ∫ ω, (∫ s', v s' ∂ κ (sa_i ω)) ∂μ :=
          integral_map hsa_meas.aemeasurable
            ((hv_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
              (κ := κ)).aestronglyMeasurable
    _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [onlineYHat_ae_eq_estimator P_W P_X1 P_YXW ψ K_X ⟨i, by omega⟩] with ω hω
          dsimp [sa_i]; rw [hω, onlineRoundCondPrefix_def]

/-- Recursive Bellman evaluation identity for `onlineLossToGo` when `i.1 + 1 < n`. -/
theorem onlineLossToGo_step (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (ψ : MarkovOnlineStrategy W X YHat n) {i : Fin n} (hi : i.1 + 1 < n)
    (π : ProbabilityMeasure W) (x : X) :
    onlineLossToGo P_YXW K_X ℓ ψ i π x =
      posteriorExpectedLoss P_YXW ℓ π x (ψ.estimator i (π, x)) +
        ∫ s', onlineLossToGo P_YXW K_X ℓ ψ ⟨i.1 + 1, hi⟩ s'.1 s'.2
          ∂ onlineBeliefObsKernel P_YXW (K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩)
              ((π, x), ψ.estimator i (π, x)) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  let ψ_sub := (ψ.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW
  let K_sub := subproblemKernels K_X i
  let μ_sub := onlineMeasure (π : Measure W) (Measure.dirac x) P_YXW ψ_sub K_sub
  let j0 : Fin (n - i.1) := ⟨0, Nat.sub_pos_of_lt i.2⟩
  let k := n - 1 - (i.1 + 1)
  have hsum : ∀ ω : OnlineSample W X Y YHat (n - i.1),
      (∑ j : Fin (n - i.1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi (π : Measure W) P_YXW j ω) (onlineX j ω) (onlineYHat j ω)) =
      posteriorExpectedLoss P_YXW ℓ (onlinePi (π : Measure W) P_YXW j0 ω)
          (onlineX j0 ω) (onlineYHat j0 ω) +
        ∑ d : Fin (k + 1), posteriorExpectedLoss P_YXW ℓ
          (onlinePi (π : Measure W) P_YXW ⟨1 + d.1, by omega⟩ ω)
          (onlineX ⟨1 + d.1, by omega⟩ ω) (onlineYHat ⟨1 + d.1, by omega⟩ ω) := fun ω ↦ by
    rw [← Equiv.sum_comp (finCongr (by dsimp [k]; omega : k + 1 + 1 = n - i.1)), Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun d _ ↦ ?_)
    congr 3 <;> exact Fin.ext (by simp [Nat.add_comm 1])
  let i1 : Fin n := ⟨i.1 + 1, hi⟩
  let φ_rem : Fin (k + 1) → ProbabilityMeasure W × X → YHat :=
    fun d ↦ ψ.estimator ⟨i.1 + 1 + d.1, by omega⟩
  have _ := isMarkovKernel_remKernels K_X i1
  have htail := integral_online_tailSum_eq_markovTailVal (π : Measure W) (Measure.dirac x) P_YXW
    hℓ hM hM0 ψ_sub K_sub k 1 (by dsimp [k]; omega) (remKernels K_X i1) φ_rem
    (fun d ↦ ψ.measurable_estimator _)
    (fun d ↦ by simp only [remKernels_apply, subproblemKernels_apply, K_sub, i1]
                exact congrArg K_X (Fin.ext (by dsimp; omega)))
    (fun d j hj p ↦ by
      simp only [ψ_sub, MarkovOnlineStrategy.toOnlineStrategy_estimator,
        MarkovOnlineStrategy.dropFrom_estimator, φ_rem]
      exact congrArg (fun idx ↦ ψ.estimator idx
        (onlineBelief (π : Measure W) P_YXW j.1 p.1, p.2.2))
        (Fin.ext (by dsimp; rw [hj]; omega)))
  let v : ProbabilityMeasure W × X → ℝ := fun s ↦ onlineLossToGo P_YXW K_X ℓ ψ i1 s.1 s.2
  have hv_meas : Measurable v := measurable_onlineLossToGo P_YXW K_X hℓ ⟨M, hM⟩ ψ i1
  have htail_v : (∫ ω, onlineMarkovTailVal P_YXW ℓ k (remKernels K_X i1) φ_rem
        (onlinePi (π : Measure W) P_YXW ⟨1, by omega⟩ ω) (onlineX ⟨1, by omega⟩ ω) ∂μ_sub) =
      ∫ ω, v (onlinePi (π : Measure W) P_YXW ⟨1, by omega⟩ ω, onlineX ⟨1, by omega⟩ ω) ∂μ_sub :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      (onlineLossToGo_eq_onlineMarkovTailVal P_YXW K_X hℓ ⟨M, hM⟩ ψ i1 _ _).symm)
  have hnext := integral_online_nextState_eq P_YXW K_sub (i := 0) (by omega : 0 + 1 < n - i.1)
    (π : Measure W) (Measure.dirac x) ψ_sub hv_meas
    fun s ↦ abs_onlineLossToGo_le P_YXW K_X hℓ hM hM0 ψ i1 s.1 s.2
  let K0 := K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩
  let G : X → ℝ := fun x' ↦
    ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW K0 ((π, x'), ψ.estimator i (π, x'))
  have hG_meas : Measurable G :=
    ((hv_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ :=
      (onlineBeliefObsKernel P_YXW K0).comap (fun x' : X ↦ ((π, x'), ψ.estimator i (π, x')))
        ((measurable_const.prodMk measurable_id).prodMk
          ((ψ.measurable_estimator i).comp (measurable_const.prodMk measurable_id))))).measurable
  have hnext_eq : (∫ ω, ∫ s', v s' ∂ onlineBeliefObsKernel P_YXW
        (K_sub ⟨0, Nat.lt_sub_of_add_lt (by omega : 0 + 1 < n - i.1)⟩)
        ((onlinePi (π : Measure W) P_YXW ⟨0, by omega⟩ ω, onlineX ⟨0, by omega⟩ ω),
          ψ_sub.estimator ⟨0, by omega⟩ (onlineRoundCondPrefix ⟨0, by omega⟩ ω)) ∂μ_sub) = G x := by
    have hpt : ∀ ω : OnlineSample W X Y YHat (n - i.1),
        (∫ s', v s' ∂ onlineBeliefObsKernel P_YXW
          (K_sub ⟨0, Nat.lt_sub_of_add_lt (by omega : 0 + 1 < n - i.1)⟩)
          ((onlinePi (π : Measure W) P_YXW ⟨0, by omega⟩ ω, onlineX ⟨0, by omega⟩ ω),
            ψ_sub.estimator ⟨0, by omega⟩ (onlineRoundCondPrefix ⟨0, by omega⟩ ω))) =
        G (onlineX j0 ω) := fun ω ↦ by
      have hK0 : K_sub ⟨0, Nat.lt_sub_of_add_lt (by omega : 0 + 1 < n - i.1)⟩ = K0 := by
        simp [K_sub, K0]
      have hpi0 : onlinePi (π : Measure W) P_YXW ⟨0, by omega⟩ ω = π := by simp [onlinePi_apply]
      have hψ0 : ψ_sub.estimator ⟨0, by omega⟩ (onlineRoundCondPrefix ⟨0, by omega⟩ ω) =
          ψ.estimator i (π, onlineX j0 ω) := by
        simp only [ψ_sub, MarkovOnlineStrategy.toOnlineStrategy_estimator,
          MarkovOnlineStrategy.dropFrom_estimator, onlineRoundCondPrefix_fst,
          onlineRoundCondPrefix_snd_snd, onlineBelief_zero,
          probabilityMeasure_toProbabilityMeasure_coe]
        exact congrArg (fun idx ↦ ψ.estimator idx (π, onlineX j0 ω)) (Fin.ext (by simp))
      rw [hK0, hpi0, hψ0]
    simp_rw [hpt]
    rw [← integral_map (measurable_onlineX j0).aemeasurable hG_meas.aestronglyMeasurable,
      map_onlineX_zero_onlineMeasure (Nat.sub_pos_of_lt i.2) (π : Measure W) (Measure.dirac x)
        P_YXW ψ_sub K_sub, integral_dirac]
  rw [onlineLossToGo_def, onlineInferenceLoss_eq_onlineReducedLoss_of_bdd (π : Measure W)
      (Measure.dirac x) P_YXW hℓ ⟨M, hM⟩, onlineReducedLoss_def]
  change (∫ ω, (∑ j : Fin (n - i.1), posteriorExpectedLoss P_YXW ℓ
      (onlinePi (π : Measure W) P_YXW j ω) (onlineX j ω) (onlineYHat j ω)) ∂μ_sub) = _
  simp_rw [hsum]
  rw [integral_add (integrable_online_roundPostLoss P_YXW K_sub (π : Measure W) (Measure.dirac x)
        hℓ hM ψ_sub j0)
      (integrable_finsetSum _ fun _ _ ↦ integrable_online_roundPostLoss P_YXW K_sub (π : Measure W)
        (Measure.dirac x) hℓ hM ψ_sub _),
    integral_subproblem_round0_eq P_YXW K_X hℓ ψ i π x, htail, htail_v]
  simpa only [Nat.zero_add] using congrArg (posteriorExpectedLoss P_YXW ℓ π x _ + ·)
    (hnext.trans hnext_eq)

end

end

end TailRolloutAndLossToGo

/-! ### Theorem 6 (`th:opt_dp_onLDI`): Dynamic Programming Optimality -/

section Theorem6DynamicProgramming

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat] [StandardBorelSpace W] [Nonempty W]
  [StandardBorelSpace Y]

/-- Under `IsOnlineBellmanOptimal`, $V^*_i(\pi, x) = Q^*_i(\pi, x, \psi^*_i(\pi, x))$. -/
theorem onlineOptV_eq_onlineOptQ_of_bellmanOptimal [Nonempty YHat] {n : ℕ}
    {P_YXW : Kernel (X × W) Y} [IsMarkovKernel P_YXW]
    {K_X : Fin (n - 1) → Kernel (X × YHat) X} {ℓ : X × Y × YHat → ℝ}
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    onlineOptV P_YXW K_X ℓ i π x =
      onlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x)) := by
  rw [isOnlineBellmanOptimal_iff] at hopt; rw [onlineOptV_def]
  exact le_antisymm (ciInf_le ⟨_, by rintro _ ⟨y, rfl⟩; exact hopt i π x y⟩ _)
    (le_ciInf fun y ↦ hopt i π x y)

section

variable {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
variable (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
variable {ℓ : X × Y × YHat → ℝ} [Nonempty YHat]

private lemma abs_onlineOptQ_and_V_le_aux {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M) :
    ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 = d →
      (∀ π x yhat, |onlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((d + 1 : ℕ) : ℝ) * M) ∧
        (∀ π x, |onlineOptV P_YXW K_X ℓ i π x| ≤ ((d + 1 : ℕ) : ℝ) * M)
  | 0, i, hd => by
      have hQ : ∀ π x yhat, |onlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((0 + 1 : ℕ) : ℝ) * M :=
        fun π x yhat ↦ by
          rw [onlineOptQ_of_last P_YXW K_X ℓ (by omega)]
          exact (abs_posteriorExpectedLoss_le P_YXW hM π x yhat).trans_eq (by simp)
      exact ⟨hQ, fun π x ↦ by rw [onlineOptV_def]; exact abs_ciInf_le_of_abs_le (hQ π x)⟩
  | d + 1, i, hd => by
      have hi : i.1 + 1 < n := by omega
      have ih := abs_onlineOptQ_and_V_le_aux hM hM0 d ⟨i.1 + 1, hi⟩ (by dsimp; omega)
      have hQ : ∀ π x yhat,
          |onlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((d + 1 + 1 : ℕ) : ℝ) * M := fun π x yhat ↦ by
        rw [onlineOptQ_of_lt P_YXW K_X ℓ hi]
        refine ((abs_add_le _ _).trans (add_le_add (abs_posteriorExpectedLoss_le P_YXW hM π x yhat)
          (abs_integral_markov_le fun s' : ProbabilityMeasure W × X ↦ ih.2 s'.1 s'.2))).trans_eq ?_
        push_cast; ring
      exact ⟨hQ, fun π x ↦ by rw [onlineOptV_def]; exact abs_ciInf_le_of_abs_le (hQ π x)⟩

/-- Unconditional uniform bound on `onlineOptQ` for arbitrary `[Nonempty YHat]`. -/
theorem abs_onlineOptQ_le {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    |onlineOptQ P_YXW K_X ℓ i π x yhat| ≤ ((n - i.1 : ℕ) : ℝ) * M := by
  have h := (abs_onlineOptQ_and_V_le_aux P_YXW K_X hM hM0 (n - 1 - i.1) i rfl).1 π x yhat
  rwa [show n - 1 - i.1 + 1 = n - i.1 by omega] at h

/-- Unconditional uniform bound on `onlineOptV` for arbitrary `[Nonempty YHat]`. -/
theorem abs_onlineOptV_le {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    |onlineOptV P_YXW K_X ℓ i π x| ≤ ((n - i.1 : ℕ) : ℝ) * M := by
  have h := (abs_onlineOptQ_and_V_le_aux P_YXW K_X hM hM0 (n - 1 - i.1) i rfl).2 π x
  rwa [show n - 1 - i.1 + 1 = n - i.1 by omega] at h

private lemma bddBelow_range_onlineOptQ {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    BddBelow (range fun yhat ↦ onlineOptQ P_YXW K_X ℓ i π x yhat) :=
  ⟨-(((n - i.1 : ℕ) : ℝ) * M), by
    rintro _ ⟨y, rfl⟩; exact neg_le_of_abs_le (abs_onlineOptQ_le P_YXW K_X hM hM0 i π x y)⟩

private lemma measurable_onlineOptV_of_bellmanOptimal_aux (hℓ : Measurable ℓ)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) :
    ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 = d →
      Measurable (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ i s.1 s.2)
  | 0, i, hd => by
      have heq : (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ i s.1 s.2) =
          fun s ↦ onlineOptQ P_YXW K_X ℓ i s.1 s.2 (ψ_star.estimator i s) :=
        funext fun s ↦ onlineOptV_eq_onlineOptQ_of_bellmanOptimal hopt i s.1 s.2
      rw [heq]
      exact measurable_onlineOptQ_comp P_YXW K_X hℓ i (ψ_star.estimator i)
        (ψ_star.measurable_estimator i) fun hi ↦ absurd hi (by omega)
  | d + 1, i, hd => by
      have heq : (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ i s.1 s.2) =
          fun s ↦ onlineOptQ P_YXW K_X ℓ i s.1 s.2 (ψ_star.estimator i s) :=
        funext fun s ↦ onlineOptV_eq_onlineOptQ_of_bellmanOptimal hopt i s.1 s.2
      rw [heq]
      exact measurable_onlineOptQ_comp P_YXW K_X hℓ i (ψ_star.estimator i)
        (ψ_star.measurable_estimator i) fun _ ↦
          measurable_onlineOptV_of_bellmanOptimal_aux hℓ hopt d _ (by dsimp; omega)

/-- Under `IsOnlineBellmanOptimal`, `onlineOptV` is jointly measurable in `(π, x)` for any
`[MeasurableSpace YHat] [Nonempty YHat]`. -/
theorem measurable_onlineOptV_of_bellmanOptimal (hℓ : Measurable ℓ)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (i : Fin n) :
    Measurable (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ i s.1 s.2) :=
  measurable_onlineOptV_of_bellmanOptimal_aux P_YXW K_X hℓ hopt (n - 1 - i.1) i rfl

/-- Backward-induction summary under `IsOnlineBellmanOptimal`: attainment of `onlineOptQ`,
measurability of `onlineOptV`, and uniform bound `≤ (n - i.1) * M`. -/
theorem measurable_abs_le_onlineOptV_of_bellmanOptimal (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (i : Fin n) :
    (∀ π x, onlineOptV P_YXW K_X ℓ i π x =
        onlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x))) ∧
      Measurable (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ i s.1 s.2) ∧
      (∀ π x, |onlineOptV P_YXW K_X ℓ i π x| ≤ ((n - i.1 : ℕ) : ℝ) * M) :=
  ⟨fun π x ↦ onlineOptV_eq_onlineOptQ_of_bellmanOptimal hopt i π x,
    measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt i,
    fun π x ↦ abs_onlineOptV_le P_YXW K_X hM hM0 i π x⟩

section

variable [StandardBorelSpace X] [StandardBorelSpace YHat]

private lemma onlineOptV_le_onlineLossToGo_of_measurable_aux (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M) (ψ : MarkovOnlineStrategy W X YHat n) :
    ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 = d →
      (∀ j : Fin n, i.1 ≤ j.1 →
        Measurable (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ j s.1 s.2)) →
      (∀ π x, onlineOptV P_YXW K_X ℓ i π x ≤ onlineLossToGo P_YXW K_X ℓ ψ i π x) ∧
      ((∀ j : Fin n, i.1 ≤ j.1 → ∀ π' x',
        onlineOptQ P_YXW K_X ℓ j π' x' (ψ.estimator j (π', x')) =
          onlineOptV P_YXW K_X ℓ j π' x') →
        ∀ π x, onlineLossToGo P_YXW K_X ℓ ψ i π x = onlineOptV P_YXW K_X ℓ i π x)
  | 0, i, hd, _ => by
      have hi : i.1 + 1 = n := by omega
      refine ⟨fun π x ↦ ?_, fun heq π x ↦ ?_⟩
      · rw [onlineLossToGo_last P_YXW K_X hℓ ⟨M, hM⟩ ψ hi,
          ← onlineOptQ_of_last P_YXW K_X ℓ hi π x (ψ.estimator i (π, x)), onlineOptV_def]
        exact ciInf_le (bddBelow_range_onlineOptQ P_YXW K_X hM hM0 i π x) _
      · rw [onlineLossToGo_last P_YXW K_X hℓ ⟨M, hM⟩ ψ hi,
          ← onlineOptQ_of_last P_YXW K_X ℓ hi π x (ψ.estimator i (π, x))]
        exact heq i le_rfl π x
  | d + 1, i, hd, hV_meas => by
      have hi : i.1 + 1 < n := by omega
      have ih := onlineOptV_le_onlineLossToGo_of_measurable_aux hℓ hM hM0 ψ d
        ⟨i.1 + 1, hi⟩ (by dsimp; omega) (fun j hj ↦ hV_meas j (by dsimp at hj; omega))
      refine ⟨fun π x ↦ ?_, fun heq π x ↦ ?_⟩
      · have hle_Q : onlineOptQ P_YXW K_X ℓ i π x (ψ.estimator i (π, x)) ≤
            onlineLossToGo P_YXW K_X ℓ ψ i π x := by
          rw [onlineOptQ_of_lt P_YXW K_X ℓ hi, onlineLossToGo_step P_YXW K_X hℓ ⟨M, hM⟩ ψ hi]
          exact add_le_add le_rfl (integral_mono
            (integrable_of_meas_abs_le (hV_meas ⟨i.1 + 1, hi⟩ (by dsimp; omega))
              fun s' ↦ abs_onlineOptV_le P_YXW K_X hM hM0 ⟨i.1 + 1, hi⟩ s'.1 s'.2)
            (integrable_of_meas_abs_le
              (measurable_onlineLossToGo P_YXW K_X hℓ ⟨M, hM⟩ ψ ⟨i.1 + 1, hi⟩)
              fun s' ↦ abs_onlineLossToGo_le P_YXW K_X hℓ hM hM0 ψ ⟨i.1 + 1, hi⟩ s'.1 s'.2)
            fun s' ↦ ih.1 s'.1 s'.2)
        rw [onlineOptV_def]
        exact (ciInf_le (bddBelow_range_onlineOptQ P_YXW K_X hM hM0 i π x) _).trans hle_Q
      · rw [onlineLossToGo_step P_YXW K_X hℓ ⟨M, hM⟩ ψ hi]
        have hint : (∫ s' : ProbabilityMeasure W × X,
              onlineLossToGo P_YXW K_X ℓ ψ ⟨i.1 + 1, hi⟩ s'.1 s'.2
              ∂ onlineBeliefObsKernel P_YXW (K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩)
                ((π, x), ψ.estimator i (π, x))) =
            ∫ s' : ProbabilityMeasure W × X,
              onlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ s'.1 s'.2
              ∂ onlineBeliefObsKernel P_YXW (K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩)
                ((π, x), ψ.estimator i (π, x)) :=
          integral_congr_ae (Eventually.of_forall fun s' ↦
            ih.2 (fun j hj ↦ heq j (by dsimp at hj; omega)) s'.1 s'.2)
        rw [hint, ← onlineOptQ_of_lt P_YXW K_X ℓ hi]; exact heq i le_rfl π x

/-- Backward-induction optimality helper assuming measurability of `onlineOptV` at rounds
`j ≥ i`: proves both `onlineOptV ≤ onlineLossToGo` and equality whenever `ψ` achieves the
round-wise Bellman minimum on `j ≥ i`. -/
theorem onlineOptV_le_onlineLossToGo_of_measurable (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (hV_meas : ∀ j : Fin n, i.1 ≤ j.1 →
      Measurable (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ j s.1 s.2)) :
    (∀ π x, onlineOptV P_YXW K_X ℓ i π x ≤ onlineLossToGo P_YXW K_X ℓ ψ i π x) ∧
      ((∀ j : Fin n, i.1 ≤ j.1 → ∀ π' x',
        onlineOptQ P_YXW K_X ℓ j π' x' (ψ.estimator j (π', x')) =
          onlineOptV P_YXW K_X ℓ j π' x') →
        ∀ π x, onlineLossToGo P_YXW K_X ℓ ψ i π x = onlineOptV P_YXW K_X ℓ i π x) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  exact onlineOptV_le_onlineLossToGo_of_measurable_aux P_YXW K_X hℓ hM hM0 ψ (n - 1 - i.1)
    i rfl hV_meas

/-- **Theorem 6 (`th:opt_dp_onLDI`, loss-to-go inequality, `BL_DI_v1.tex:828-836`)**:
whenever a Bellman-optimal Markov online strategy exists, for every Markov online strategy `ψ`
and every round `i`, `V^*_i(π, x) ≤ V_i(π, x; ψ)`. -/
theorem onlineOptV_le_onlineLossToGo (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    onlineOptV P_YXW K_X ℓ i π x ≤ onlineLossToGo P_YXW K_X ℓ ψ i π x :=
  (onlineOptV_le_onlineLossToGo_of_measurable P_YXW K_X hℓ hbdd ψ i
    fun j _ ↦ measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt j).1 π x

/-- **Theorem 6 (`th:opt_dp_onLDI`, loss-to-go equality, `BL_DI_v1.tex:828-836`)**:
if `ψ` agrees with a Bellman-optimal strategy `ψ_star` on all rounds `j ≥ i`, then
`V_i(π, x; ψ) = V^*_i(π, x)`. -/
theorem onlineLossToGo_eq_onlineOptV_of_eq (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (heq : ∀ j : Fin n, i.1 ≤ j.1 → ∀ π' x', ψ.estimator j (π', x') = ψ_star.estimator j (π', x'))
    (π : ProbabilityMeasure W) (x : X) :
    onlineLossToGo P_YXW K_X ℓ ψ i π x = onlineOptV P_YXW K_X ℓ i π x :=
  (onlineOptV_le_onlineLossToGo_of_measurable P_YXW K_X hℓ hbdd ψ i
      fun j _ ↦ measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt j).2
    (fun j hj π' x' ↦ by rw [heq j hj π' x', onlineOptV_eq_onlineOptQ_of_bellmanOptimal hopt])
    π x

/-- Exact attainment of `onlineOptV` by a Bellman-optimal Markov online strategy `ψ_star`. -/
theorem onlineLossToGo_eq_onlineOptV_of_bellmanOptimal (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) {ψ_star : MarkovOnlineStrategy W X YHat n}
    (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    onlineLossToGo P_YXW K_X ℓ ψ_star i π x = onlineOptV P_YXW K_X ℓ i π x :=
  onlineLossToGo_eq_onlineOptV_of_eq P_YXW K_X hℓ hbdd hopt ψ_star i (fun _ _ _ _ ↦ rfl) π x

/-- Under `IsOnlineBellmanOptimal`, the `onlineInferenceLoss` of `ψ_star` equals the
`P_X1`-expectation of round-`0` optimal value `V^*_0(P_W, x)`. -/
theorem onlineInferenceLoss_bellmanOptimal_eq (hn : 0 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) :
    onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ_star.toOnlineStrategy P_W P_YXW) K_X =
      ∫ x, onlineOptV P_YXW K_X ℓ ⟨0, hn⟩ P_W.toProbabilityMeasure x ∂ P_X1 := by
  rw [onlineInferenceLoss_markov_eq_integral_onlineLossToGo P_YXW K_X hn P_W P_X1 hℓ hbdd]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    onlineLossToGo_eq_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hbdd hopt ⟨0, hn⟩
      P_W.toProbabilityMeasure x)

/-- **Theorem 6 (`th:opt_dp_onLDI`, global optimality, `BL_DI_v1.tex:828-836`)**:
if `ψ_star` is Bellman-optimal, then `∫ x, V^*_0(P_W, x) ∂ P_X1` is the least
`onlineInferenceLoss` over all history-dependent online strategies `OnlineStrategy X Y YHat n`. -/
theorem isLeast_onlineInferenceLoss_of_bellmanOptimal (hn : 0 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) :
    IsLeast
      (Set.range fun ψ : OnlineStrategy X Y YHat n ↦ onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X)
      (∫ x, onlineOptV P_YXW K_X ℓ ⟨0, hn⟩ P_W.toProbabilityMeasure x ∂ P_X1) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  rw [isLeast_markov_onlineInferenceLoss_iff P_W P_X1 P_YXW hℓ ⟨M, hM⟩ K_X]
  refine ⟨⟨ψ_star, onlineInferenceLoss_bellmanOptimal_eq P_YXW K_X hn P_W P_X1 hℓ ⟨M, hM⟩ hopt⟩, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  dsimp only
  rw [onlineInferenceLoss_markov_eq_integral_onlineLossToGo P_YXW K_X hn P_W P_X1 hℓ ⟨M, hM⟩]
  exact integral_mono
    (integrable_of_meas_abs_le
      ((measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt ⟨0, hn⟩).comp
        (measurable_const.prodMk measurable_id))
      fun x ↦ abs_onlineOptV_le P_YXW K_X hM hM0 ⟨0, hn⟩ _ x)
    (integrable_of_meas_abs_le
      ((measurable_onlineLossToGo P_YXW K_X hℓ ⟨M, hM⟩ ψ ⟨0, hn⟩).comp
        (measurable_const.prodMk measurable_id))
      fun x ↦ abs_onlineLossToGo_le P_YXW K_X hℓ hM hM0 ψ ⟨0, hn⟩ _ x)
    fun x ↦ onlineOptV_le_onlineLossToGo P_YXW K_X hℓ ⟨M, hM⟩ hopt ψ ⟨0, hn⟩ _ x

/-- Explicit optimality inequality: a Bellman-optimal Markov online strategy achieves
`onlineInferenceLoss` no larger than any general `OnlineStrategy`. -/
theorem onlineInferenceLoss_bellmanOptimal_le (hn : 0 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (ψ : OnlineStrategy X Y YHat n) :
    onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ_star.toOnlineStrategy P_W P_YXW) K_X ≤
      onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  rw [onlineInferenceLoss_bellmanOptimal_eq P_YXW K_X hn P_W P_X1 hℓ hbdd hopt]
  exact (isLeast_onlineInferenceLoss_of_bellmanOptimal P_YXW K_X hn P_W P_X1 hℓ hbdd hopt).2
    ⟨ψ, rfl⟩

end

end

end Theorem6DynamicProgramming

/-! ### Corollary 2: Tail Optimality from Round `i` Onward -/

section Corollary2TailOptimality

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

section

variable [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]

private lemma onlineOptQ_subproblem_aux {n : ℕ}
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ) (i : Fin n) :
    ∀ (rem : ℕ) (d : Fin (n - i.1)), n - 1 - (i.1 + d.1) = rem →
      ∀ (π : ProbabilityMeasure W) (x : X) (yhat : YHat),
        onlineOptQ P_YXW (subproblemKernels K_X i) ℓ d π x yhat =
          onlineOptQ P_YXW K_X ℓ ⟨i.1 + d.1, by omega⟩ π x yhat
  | 0, d, hrem, π, x, yhat => by
      rw [onlineOptQ_of_last _ _ _ (by omega), onlineOptQ_of_last _ _ _ (by dsimp; omega)]
  | rem + 1, d, hrem, π, x, yhat => by
      have hd_lt : d.1 + 1 < n - i.1 := by omega
      have hj_lt : (⟨i.1 + d.1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
      rw [onlineOptQ_of_lt _ _ _ hd_lt, onlineOptQ_of_lt _ _ _ hj_lt]
      have hK : subproblemKernels K_X i ⟨d.1, Nat.lt_sub_of_add_lt hd_lt⟩ =
          K_X ⟨(⟨i.1 + d.1, by omega⟩ : Fin n).1, Nat.lt_sub_of_add_lt hj_lt⟩ := by
        simp only [subproblemKernels_apply]
      rw [hK]
      refine congrArg (posteriorExpectedLoss P_YXW ℓ π x yhat + ·)
        (integral_congr_ae (Eventually.of_forall fun s' ↦ ?_))
      dsimp only; rw [onlineOptV_def, onlineOptV_def]
      refine iInf_congr fun yhat' ↦ (onlineOptQ_subproblem_aux P_YXW K_X ℓ i rem
        ⟨d.1 + 1, hd_lt⟩ (by dsimp; omega) s'.1 s'.2 yhat').trans ?_
      exact congrArg (fun idx ↦ onlineOptQ P_YXW K_X ℓ idx s'.1 s'.2 yhat')
        (Fin.ext (by dsimp; omega))

/-- General subproblem invariance of `onlineOptQ`: round `d` of the `(n - i)`-round subproblem
equals round `i + d` of the `n`-round problem. -/
theorem onlineOptQ_subproblem {n : ℕ}
    (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (d : Fin (n - i.1)) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    onlineOptQ P_YXW (subproblemKernels K_X i) ℓ d π x yhat =
      onlineOptQ P_YXW K_X ℓ ⟨i.1 + d.1, by omega⟩ π x yhat :=
  onlineOptQ_subproblem_aux P_YXW K_X ℓ i (n - 1 - (i.1 + d.1)) d rfl π x yhat

/-- Bellman optimality restricts to every tail subproblem via `dropFrom`. -/
theorem IsOnlineBellmanOptimal.dropFrom {n : ℕ}
    {P_YXW : Kernel (X × W) Y} [IsMarkovKernel P_YXW]
    {K_X : Fin (n - 1) → Kernel (X × YHat) X} {ℓ : X × Y × YHat → ℝ}
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (i : Fin n) :
    IsOnlineBellmanOptimal P_YXW (subproblemKernels K_X i) ℓ (ψ_star.dropFrom i) := by
  rw [isOnlineBellmanOptimal_iff] at hopt ⊢
  intro d π x yhat
  rw [MarkovOnlineStrategy.dropFrom_estimator, onlineOptQ_subproblem, onlineOptQ_subproblem]
  exact hopt ⟨i.1 + d.1, by omega⟩ π x yhat

/-- Replaces rounds `≥ i` of an `OnlineStrategy` by a belief-Markov strategy `ψ_mark` while
keeping all prefix estimators `< i` unchanged. -/
def OnlineStrategy.replaceTailWithMarkov {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n) (i : Fin n) (ψ_mark : MarkovOnlineStrategy W X YHat n) :
    OnlineStrategy X Y YHat n where
  estimator j :=
    if i.1 ≤ j.1 then fun p ↦ ψ_mark.estimator j (onlineBelief P_W P_YXW j.1 p.1, p.2.2)
    else ψ.estimator j
  measurable_estimator j := by
    by_cases h : i.1 ≤ j.1
    · simp only [h, ↓reduceIte]
      exact (ψ_mark.measurable_estimator j).comp
        (((measurable_onlineBelief P_W P_YXW j.1).comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))
    · simp only [h, ↓reduceIte]; exact ψ.measurable_estimator j

lemma OnlineStrategy.replaceTailWithMarkov_estimator {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n) (i j : Fin n) (ψ_mark : MarkovOnlineStrategy W X YHat n) :
    (ψ.replaceTailWithMarkov P_W P_YXW i ψ_mark).estimator j =
      if i.1 ≤ j.1 then fun p ↦ ψ_mark.estimator j (onlineBelief P_W P_YXW j.1 p.1, p.2.2)
      else ψ.estimator j := by
  rfl

@[simp]
lemma OnlineStrategy.replaceTailWithMarkov_estimator_of_lt {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n) {i j : Fin n} (hj : j.1 < i.1)
    (ψ_mark : MarkovOnlineStrategy W X YHat n) :
    (ψ.replaceTailWithMarkov P_W P_YXW i ψ_mark).estimator j = ψ.estimator j := by
  rw [OnlineStrategy.replaceTailWithMarkov_estimator]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_gt hj)

@[simp]
lemma OnlineStrategy.replaceTailWithMarkov_estimator_of_le {n : ℕ}
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    (ψ : OnlineStrategy X Y YHat n) {i j : Fin n} (hj : i.1 ≤ j.1)
    (ψ_mark : MarkovOnlineStrategy W X YHat n) (p : (Fin j.1 → X × Y) × (Fin j.1 → YHat) × X) :
    (ψ.replaceTailWithMarkov P_W P_YXW i ψ_mark).estimator j p =
      ψ_mark.estimator j (onlineBelief P_W P_YXW j.1 p.1, p.2.2) := by
  rw [OnlineStrategy.replaceTailWithMarkov_estimator]; simp only [hj, ↓reduceIte]

end

section

variable [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
variable {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
variable (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
variable {ℓ : X × Y × YHat → ℝ}

private lemma online_tailInferenceLoss_eq_tailReducedLoss
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n) (i : Fin n) :
    (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1),
        ℓ (onlineX j ω, onlineY j ω, onlineYHat j ω))
      ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) =
    ∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X := by
  have hInt : ∀ j : Fin n, Integrable (fun ω ↦ ℓ (onlineX j ω, onlineY j ω, onlineYHat j ω))
      (onlineMeasure P_W P_X1 P_YXW ψ K_X) := fun j ↦
    integrable_of_meas_abs_le (hℓ.comp ((measurable_onlineX j).prodMk
      ((measurable_onlineY j).prodMk (measurable_onlineYHat j)))) fun _ ↦ hM _
  rw [integral_finsetSum _ (fun j _ ↦ hInt j),
    integral_finsetSum _ (fun j _ ↦
      integrable_online_roundPostLoss P_YXW K_X P_W P_X1 hℓ hM ψ j)]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_online_roundLoss_eq P_W P_X1 P_YXW hℓ ψ K_X j (hInt j)

private lemma online_prefixSum_eq_of_eq_lt
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (ψ₁ ψ₂ : OnlineStrategy X Y YHat n)
    (i : Fin n) (h : ∀ j : Fin n, j.1 < i.1 → ψ₁.estimator j = ψ₂.estimator j) :
    (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      ∂ onlineMeasure P_W P_X1 P_YXW ψ₁ K_X) =
    ∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), posteriorExpectedLoss P_YXW ℓ
        (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
      ∂ onlineMeasure P_W P_X1 P_YXW ψ₂ K_X := by
  rw [integral_finsetSum _ (fun j _ ↦
        integrable_online_roundPostLoss P_YXW K_X P_W P_X1 hℓ hM ψ₁ j),
    integral_finsetSum _ (fun j _ ↦
      integrable_online_roundPostLoss P_YXW K_X P_W P_X1 hℓ hM ψ₂ j)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  let g : ((Fin j.1 → X × Y) × X × YHat) → ℝ :=
    fun t ↦ posteriorExpectedLoss P_YXW ℓ (onlineBelief P_W P_YXW j.1 t.1) t.2.1 t.2.2
  have hg : Measurable g := (measurable_posteriorExpectedLoss P_YXW hℓ).comp
    (((measurable_onlineBelief P_W P_YXW j.1).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  let tup : OnlineSample W X Y YHat n → (Fin j.1 → X × Y) × X × YHat :=
    fun ω ↦ (onlineZPrefix j ω, onlineX j ω, onlineYHat j ω)
  have hmap : ∀ ψ : OnlineStrategy X Y YHat n,
      (∫ ω, posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω)
          (onlineX j ω) (onlineYHat j ω) ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) =
        ∫ t, g t ∂ (onlineMeasure P_W P_X1 P_YXW ψ K_X).map tup := fun ψ ↦ by
    simpa only [g, tup, onlinePi_apply] using
      (integral_map (by fun_prop : Measurable tup).aemeasurable hg.aestronglyMeasurable).symm
  rw [hmap ψ₁, hmap ψ₂, map_online_roundTuple_eq_of_eq_lt P_W P_X1 P_YXW ψ₁ ψ₂ K_X hj h]

private lemma onlineReducedLoss_split_at
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (ψ₀ : OnlineStrategy X Y YHat n)
    (i : Fin n) :
    onlineReducedLoss P_W P_X1 P_YXW ℓ ψ₀ K_X =
      (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), posteriorExpectedLoss
          P_YXW ℓ (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ₀ K_X) +
      (∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1), posteriorExpectedLoss
          P_YXW ℓ (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω))
        ∂ onlineMeasure P_W P_X1 P_YXW ψ₀ K_X) := by
  rw [onlineReducedLoss_def]
  have hpart : ∀ ω : OnlineSample W X Y YHat n,
      (∑ j : Fin n, posteriorExpectedLoss P_YXW ℓ (onlinePi P_W P_YXW j ω) (onlineX j ω)
          (onlineYHat j ω)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), posteriorExpectedLoss P_YXW ℓ
          (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1), posteriorExpectedLoss P_YXW ℓ
          (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω)) := fun ω ↦ by
    simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ j.1 < i.1) fun j ↦ posteriorExpectedLoss P_YXW ℓ
        (onlinePi P_W P_YXW j ω) (onlineX j ω) (onlineYHat j ω)).symm
  simp_rw [hpart]
  exact integral_add
    (integrable_finsetSum _ fun j _ ↦
      integrable_online_roundPostLoss P_YXW K_X P_W P_X1 hℓ hM ψ₀ j)
    (integrable_finsetSum _ fun j _ ↦
      integrable_online_roundPostLoss P_YXW K_X P_W P_X1 hℓ hM ψ₀ j)

section

variable [StandardBorelSpace X] [StandardBorelSpace YHat] [Nonempty YHat]

/-- **Corollary 2 (`BL_DI_v1.tex:891-897`, tail attainment at fixed belief `π` and `P_Xi`)**:
from any belief `π` and initial observation distribution `P_Xi`, `(ψ_star.dropFrom i)` achieves
`∫ x, V^*_i(π, x) ∂ P_Xi`. -/
theorem corollary2_onlineTailLoss_bellmanOptimal_eq (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) {ψ_star : MarkovOnlineStrategy W X YHat n}
    (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) (i : Fin n) (π : ProbabilityMeasure W)
    (P_Xi : Measure X) [IsProbabilityMeasure P_Xi] :
    onlineInferenceLoss (π : Measure W) P_Xi P_YXW ℓ
        ((ψ_star.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW) (subproblemKernels K_X i) =
      ∫ x, onlineOptV P_YXW K_X ℓ i π x ∂ P_Xi := by
  refine (onlineInferenceLoss_bellmanOptimal_eq P_YXW (subproblemKernels K_X i)
    (Nat.sub_pos_of_lt i.2) (π : Measure W) P_Xi hℓ hbdd (hopt.dropFrom i)).trans
    (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  rw [probabilityMeasure_toProbabilityMeasure_coe, onlineOptV_subproblem_zero]

/-- **Corollary 2 (`BL_DI_v1.tex:891-897`, subproblem tail optimality)**:
for any round `i`, belief `π`, and initial distribution `P_Xi`, `∫ x, V^*_i(π, x) ∂ P_Xi` is
the least `(n - i)`-round tail `onlineInferenceLoss` over all `OnlineStrategy X Y YHat (n - i)`,
attained by `(ψ_star.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW`. -/
theorem corollary2_isLeast_onlineTailLoss (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) {ψ_star : MarkovOnlineStrategy W X YHat n}
    (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) (i : Fin n) (π : ProbabilityMeasure W)
    (P_Xi : Measure X) [IsProbabilityMeasure P_Xi] :
    IsLeast
      (Set.range fun ψ_tail : OnlineStrategy X Y YHat (n - i.1) ↦
        onlineInferenceLoss (π : Measure W) P_Xi P_YXW ℓ ψ_tail (subproblemKernels K_X i))
      (∫ x, onlineOptV P_YXW K_X ℓ i π x ∂ P_Xi) := by
  have hL := isLeast_onlineInferenceLoss_of_bellmanOptimal P_YXW (subproblemKernels K_X i)
    (Nat.sub_pos_of_lt i.2) (π : Measure W) P_Xi hℓ hbdd (hopt.dropFrom i)
  have hv : (∫ x, onlineOptV P_YXW (subproblemKernels K_X i) ℓ
        ⟨0, Nat.sub_pos_of_lt i.2⟩ (π : Measure W).toProbabilityMeasure x ∂ P_Xi) =
      ∫ x, onlineOptV P_YXW K_X ℓ i π x ∂ P_Xi := integral_congr_ae (Eventually.of_forall fun x ↦ by
    rw [probabilityMeasure_toProbabilityMeasure_coe, onlineOptV_subproblem_zero])
  rwa [hv] at hL

/-- **Corollary 2 (`P_π.prod P_Xi` averaged attainment)**: averaging the tail inference loss of
`ψ_star.dropFrom i` over any belief distribution `P_π` equals
`∫ p, V^*_i(p.1, p.2) ∂ (P_π.prod P_Xi)`. -/
theorem corollary2_prod_bellmanOptimal_eq (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) {ψ_star : MarkovOnlineStrategy W X YHat n}
    (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) (i : Fin n)
    (P_π : Measure (ProbabilityMeasure W)) [IsProbabilityMeasure P_π]
    (P_Xi : Measure X) [IsProbabilityMeasure P_Xi] :
    (∫ π : ProbabilityMeasure W, onlineInferenceLoss (π : Measure W) P_Xi P_YXW ℓ
        ((ψ_star.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW)
        (subproblemKernels K_X i) ∂ P_π) =
      ∫ p, onlineOptV P_YXW K_X ℓ i p.1 p.2 ∂ (P_π.prod P_Xi) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  rw [MeasureTheory.integral_prod _
    (integrable_of_meas_abs_le (measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt i)
      fun p ↦ abs_onlineOptV_le P_YXW K_X hM hM0 i p.1 p.2)]
  exact integral_congr_ae (Eventually.of_forall fun π ↦
    corollary2_onlineTailLoss_bellmanOptimal_eq P_YXW K_X hℓ ⟨M, hM⟩ hopt i π P_Xi)

/-- **Corollary 2 (`P_π.prod P_Xi` averaged `IsLeast` over Markov tail strategies)**:
`∫ p, V^*_i(p.1, p.2) ∂ (P_π.prod P_Xi)` is the least `P_π`-averaged tail loss over all
`MarkovOnlineStrategy W X YHat (n - i.1)`. -/
theorem corollary2_prod_isLeast_markovTailLoss (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) {ψ_star : MarkovOnlineStrategy W X YHat n}
    (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) (i : Fin n)
    (P_π : Measure (ProbabilityMeasure W)) [IsProbabilityMeasure P_π]
    (P_Xi : Measure X) [IsProbabilityMeasure P_Xi] :
    IsLeast
      (Set.range fun ψ_tail : MarkovOnlineStrategy W X YHat (n - i.1) ↦
        ∫ π : ProbabilityMeasure W, onlineInferenceLoss (π : Measure W) P_Xi P_YXW ℓ
          (ψ_tail.toOnlineStrategy (π : Measure W) P_YXW) (subproblemKernels K_X i) ∂ P_π)
      (∫ p, onlineOptV P_YXW K_X ℓ i p.1 p.2 ∂ (P_π.prod P_Xi)) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  refine ⟨⟨ψ_star.dropFrom i,
    corollary2_prod_bellmanOptimal_eq P_YXW K_X hℓ ⟨M, hM⟩ hopt i P_π P_Xi⟩, ?_⟩
  rintro _ ⟨ψ_tail, rfl⟩
  have hV_int : Integrable (fun p : ProbabilityMeasure W × X ↦
      onlineOptV P_YXW K_X ℓ i p.1 p.2) (P_π.prod P_Xi) :=
    integrable_of_meas_abs_le (measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt i)
      fun p ↦ abs_onlineOptV_le P_YXW K_X hM hM0 i p.1 p.2
  have hL_int : Integrable (fun p : ProbabilityMeasure W × X ↦
      onlineLossToGo P_YXW (subproblemKernels K_X i) ℓ ψ_tail ⟨0, Nat.sub_pos_of_lt i.2⟩
        p.1 p.2) (P_π.prod P_Xi) :=
    integrable_of_meas_abs_le
      (measurable_onlineLossToGo P_YXW (subproblemKernels K_X i) hℓ ⟨M, hM⟩ ψ_tail _)
      fun p ↦ abs_onlineLossToGo_le P_YXW (subproblemKernels K_X i) hℓ hM hM0 ψ_tail _ p.1 p.2
  have h_eq : (∫ π : ProbabilityMeasure W, onlineInferenceLoss (π : Measure W) P_Xi P_YXW ℓ
        (ψ_tail.toOnlineStrategy (π : Measure W) P_YXW) (subproblemKernels K_X i) ∂ P_π) =
      ∫ p, onlineLossToGo P_YXW (subproblemKernels K_X i) ℓ ψ_tail
        ⟨0, Nat.sub_pos_of_lt i.2⟩ p.1 p.2 ∂ (P_π.prod P_Xi) := by
    rw [MeasureTheory.integral_prod _ hL_int]
    exact integral_congr_ae (Eventually.of_forall fun π ↦ by
      simpa only [probabilityMeasure_toProbabilityMeasure_coe] using
        onlineInferenceLoss_markov_eq_integral_onlineLossToGo P_YXW (subproblemKernels K_X i)
          (Nat.sub_pos_of_lt i.2) (π : Measure W) P_Xi hℓ ⟨M, hM⟩ ψ_tail)
  dsimp only; rw [h_eq]
  refine integral_mono hV_int hL_int fun p ↦ ?_
  rw [← onlineOptV_subproblem_zero P_YXW K_X ℓ i p.1 p.2]
  exact onlineOptV_le_onlineLossToGo P_YXW (subproblemKernels K_X i) hℓ ⟨M, hM⟩
    (hopt.dropFrom i) ψ_tail ⟨0, Nat.sub_pos_of_lt i.2⟩ p.1 p.2

/-- **Corollary 2 (`P_π.prod P_Xi` lower bound over integrable belief-indexed strategies)**:
for any integrable family `Ψ : ProbabilityMeasure W → OnlineStrategy X Y YHat (n - i.1)`,
its `P_π`-averaged tail inference loss is at least `∫ p, V^*_i(p.1, p.2) ∂ (P_π.prod P_Xi)`. -/
theorem corollary2_prod_le (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) {ψ_star : MarkovOnlineStrategy W X YHat n}
    (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star) (i : Fin n)
    (P_π : Measure (ProbabilityMeasure W)) [IsProbabilityMeasure P_π]
    (P_Xi : Measure X) [IsProbabilityMeasure P_Xi]
    (Ψ : ProbabilityMeasure W → OnlineStrategy X Y YHat (n - i.1))
    (hInt : Integrable (fun π : ProbabilityMeasure W ↦ onlineInferenceLoss (π : Measure W) P_Xi
      P_YXW ℓ (Ψ π) (subproblemKernels K_X i)) P_π) :
    ∫ p, onlineOptV P_YXW K_X ℓ i p.1 p.2 ∂ (P_π.prod P_Xi) ≤
      ∫ π : ProbabilityMeasure W, onlineInferenceLoss (π : Measure W) P_Xi P_YXW ℓ (Ψ π)
        (subproblemKernels K_X i) ∂ P_π := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  have hV_int : Integrable (fun p : ProbabilityMeasure W × X ↦
      onlineOptV P_YXW K_X ℓ i p.1 p.2) (P_π.prod P_Xi) :=
    integrable_of_meas_abs_le (measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt i)
      fun p ↦ abs_onlineOptV_le P_YXW K_X hM hM0 i p.1 p.2
  rw [MeasureTheory.integral_prod _ hV_int]
  exact integral_mono hV_int.integral_prod_left hInt fun π ↦
    (corollary2_isLeast_onlineTailLoss P_YXW K_X hℓ ⟨M, hM⟩ hopt i π P_Xi).2 ⟨Ψ π, rfl⟩

private lemma exists_markov_tail_replace_le
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n)
    (i : Fin n) :
    ∃ ψ' : OnlineStrategy X Y YHat n,
      (∀ j : Fin n, j.1 < i.1 → ψ'.estimator j = ψ.estimator j) ∧
      (∀ j : Fin n, i.1 ≤ j.1 → ∃ φ_j : ProbabilityMeasure W × X → YHat, Measurable φ_j ∧
        ∀ p, ψ'.estimator j p = φ_j (onlineBelief P_W P_YXW j.1 p.1, p.2.2)) ∧
      onlineReducedLoss P_W P_X1 P_YXW ℓ ψ' K_X ≤ onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  have hstep : ∀ m : ℕ, m ≤ n - i.1 →
      ∃ ψ' : OnlineStrategy X Y YHat n,
        (∀ j : Fin n, j.1 < i.1 → ψ'.estimator j = ψ.estimator j) ∧
        (∀ j : Fin n, n - m ≤ j.1 → ∃ φ_j : ProbabilityMeasure W × X → YHat, Measurable φ_j ∧
          ∀ p, ψ'.estimator j p = φ_j (onlineBelief P_W P_YXW j.1 p.1, p.2.2)) ∧
        onlineReducedLoss P_W P_X1 P_YXW ℓ ψ' K_X ≤ onlineReducedLoss P_W P_X1 P_YXW ℓ ψ K_X := by
    intro m hm
    induction m with
    | zero => exact ⟨ψ, fun _ _ ↦ rfl, fun j hj ↦ absurd hj (by omega), le_rfl⟩
    | succ m ih =>
        obtain ⟨ψ_m, hpre_m, hmark_m, hle_m⟩ := ih (Nat.le_of_succ_le hm)
        let r : Fin n := ⟨n - (m + 1), by omega⟩
        obtain ⟨φ_r, hφ_r, hle_r⟩ := exists_markov_replaceAt_onlineReducedLoss_le P_W P_X1 P_YXW
          hℓ hbdd ψ_m K_X r (fun j hj ↦ hmark_m j (by dsimp [r] at hj; omega))
        refine ⟨ψ_m.replaceAtMarkov P_W P_YXW r φ_r hφ_r, fun j hj ↦ ?_, fun j hj ↦ ?_,
          hle_r.trans hle_m⟩
        · have hjr : j ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp [r] at this; omega
          rw [OnlineStrategy.replaceAtMarkov_estimator_ne P_W P_YXW ψ_m hjr φ_r hφ_r]
          exact hpre_m j hj
        · by_cases hjr : j = r
          · subst hjr; exact ⟨φ_r, hφ_r, fun p ↦ by simp⟩
          · have hne : j.1 ≠ r.1 := fun h ↦ hjr (Fin.ext h); dsimp [r] at hne
            obtain ⟨φ_j, hφ_j, hspec_j⟩ := hmark_m j (by omega)
            exact ⟨φ_j, hφ_j, fun p ↦ by
              rw [OnlineStrategy.replaceAtMarkov_estimator_ne P_W P_YXW ψ_m hjr φ_r hφ_r]
              exact hspec_j p⟩
  obtain ⟨ψ', hpre, hmark, hle⟩ := hstep (n - i.1) le_rfl
  exact ⟨ψ', hpre, fun j hj ↦ hmark j (by omega), hle⟩

/-- **Corollary 2 (`BL_DI_v1.tex:891-897`, prefix-conditioned full-trajectory form)**:
fixing any prefix strategy up to round `i` (`ψ_j` for `j < i`), the minimum expected tail loss
`E[∑_{j=i}^{n-1} ℓ(X_j, Y_j, \widehat{Y}_j)]` over all extensions agreeing with `ψ` strictly
before round `i` equals `E[V^*_i(π_i, X_i)]`, attained by replacing rounds `≥ i` with `ψ_star`. -/
theorem corollary2_isLeast_prefixTailLoss
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    {ψ_star : MarkovOnlineStrategy W X YHat n} (hopt : IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star)
    (ψ : OnlineStrategy X Y YHat n) (i : Fin n) :
    IsLeast
      (Set.range fun ψ' : {ψ' : OnlineStrategy X Y YHat n //
          ∀ j : Fin n, j.1 < i.1 → ψ'.estimator j = ψ.estimator j} ↦
        ∫ ω, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1),
            ℓ (onlineX j ω, onlineY j ω, onlineYHat j ω))
          ∂ onlineMeasure P_W P_X1 P_YXW ψ'.1 K_X)
      (∫ ω, onlineOptV P_YXW K_X ℓ i (onlinePi P_W P_YXW i ω) (onlineX i ω)
        ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  have hV_marg : ∀ ψ₁ : OnlineStrategy X Y YHat n,
      (∀ j : Fin n, j.1 < i.1 → ψ₁.estimator j = ψ.estimator j) →
      (∫ ω, onlineOptV P_YXW K_X ℓ i (onlinePi P_W P_YXW i ω) (onlineX i ω)
          ∂ onlineMeasure P_W P_X1 P_YXW ψ₁ K_X) =
        ∫ ω, onlineOptV P_YXW K_X ℓ i (onlinePi P_W P_YXW i ω) (onlineX i ω)
          ∂ onlineMeasure P_W P_X1 P_YXW ψ K_X := fun ψ₁ hpre ↦ by
    let g : ((Fin i.1 → X × Y) × (Fin i.1 → YHat) × X) → ℝ :=
      fun h ↦ onlineOptV P_YXW K_X ℓ i (onlineBelief P_W P_YXW i.1 h.1) h.2.2
    have hg : Measurable g := (measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt i).comp
      (((measurable_onlineBelief P_W P_YXW i.1).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
    let rcp : OnlineSample W X Y YHat n → (Fin i.1 → X × Y) × (Fin i.1 → YHat) × X :=
      fun ω ↦ (onlineZPrefix i ω, fun j : Fin i.1 ↦ onlineYHat ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω,
        onlineX i ω)
    have hcomp : ∀ ψ₀ : OnlineStrategy X Y YHat n,
        (∫ ω, onlineOptV P_YXW K_X ℓ i (onlinePi P_W P_YXW i ω) (onlineX i ω)
            ∂ onlineMeasure P_W P_X1 P_YXW ψ₀ K_X) =
          ∫ h, g h ∂ (onlineMeasure P_W P_X1 P_YXW ψ₀ K_X).map rcp := fun ψ₀ ↦ by
      simpa only [g, rcp, onlinePi_apply] using
        (integral_map (by fun_prop : Measurable rcp).aemeasurable hg.aestronglyMeasurable).symm
    rw [hcomp ψ₁, hcomp ψ, map_onlineCondPrefix_eq_of_eq_lt P_W P_X1 P_YXW ψ₁ ψ K_X i hpre]
  refine ⟨⟨⟨ψ.replaceTailWithMarkov P_W P_YXW i ψ_star,
      fun j hj ↦ ψ.replaceTailWithMarkov_estimator_of_lt P_W P_YXW hj ψ_star⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [online_tailInferenceLoss_eq_tailReducedLoss P_YXW K_X P_W P_X1 hℓ hM,
      integral_tailSum_markov_eq_onlineLossToGo P_YXW K_X P_W P_X1 hℓ ⟨M, hM⟩ _ ψ_star i
        (fun j hj p ↦ ψ.replaceTailWithMarkov_estimator_of_le P_W P_YXW hj ψ_star p),
      integral_congr_ae (Eventually.of_forall fun ω ↦
        onlineLossToGo_eq_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ ⟨M, hM⟩ hopt i _ _)]
    exact hV_marg _ fun j hj ↦ ψ.replaceTailWithMarkov_estimator_of_lt P_W P_YXW hj ψ_star
  · rintro _ ⟨⟨ψ₁, hψ₁_pre⟩, rfl⟩
    dsimp only; rw [online_tailInferenceLoss_eq_tailReducedLoss P_YXW K_X P_W P_X1 hℓ hM]
    obtain ⟨ψ', hψ'_pre, hψ'_mark, hred_le⟩ :=
      exists_markov_tail_replace_le P_YXW K_X P_W P_X1 hℓ ⟨M, hM⟩ ψ₁ i
    have hpre_eq := online_prefixSum_eq_of_eq_lt P_YXW K_X P_W P_X1 hℓ hM ψ' ψ₁ i hψ'_pre
    rw [onlineReducedLoss_split_at P_YXW K_X P_W P_X1 hℓ hM ψ' i,
      onlineReducedLoss_split_at P_YXW K_X P_W P_X1 hℓ hM ψ₁ i, hpre_eq] at hred_le
    let ψ_mark : MarkovOnlineStrategy W X YHat n :=
      { estimator := fun j ↦
          if h : i.1 ≤ j.1 then (hψ'_mark j h).choose else fun _ ↦ Classical.arbitrary YHat
        measurable_estimator := fun j ↦ by
          by_cases h : i.1 ≤ j.1
          · simp only [h, ↓reduceDIte]; exact (hψ'_mark j h).choose_spec.1
          · simp only [h, ↓reduceDIte]; exact measurable_const }
    have htail_eq := integral_tailSum_markov_eq_onlineLossToGo P_YXW K_X P_W P_X1 hℓ ⟨M, hM⟩
      ψ' ψ_mark i (fun j hj p ↦ by
        simp only [ψ_mark, hj, ↓reduceDIte]; exact (hψ'_mark j hj).choose_spec.2 p)
    have hV_le : (∫ ω, onlineOptV P_YXW K_X ℓ i (onlinePi P_W P_YXW i ω) (onlineX i ω)
          ∂ onlineMeasure P_W P_X1 P_YXW ψ' K_X) ≤
        ∫ ω, onlineLossToGo P_YXW K_X ℓ ψ_mark i (onlinePi P_W P_YXW i ω) (onlineX i ω)
          ∂ onlineMeasure P_W P_X1 P_YXW ψ' K_X :=
      integral_mono
        (integrable_of_meas_abs_le
          ((measurable_onlineOptV_of_bellmanOptimal P_YXW K_X hℓ hopt i).comp
            ((measurable_onlinePi P_W P_YXW i).prodMk (measurable_onlineX i)))
          fun _ ↦ abs_onlineOptV_le P_YXW K_X hM hM0 i _ _)
        (integrable_of_meas_abs_le
          ((measurable_onlineLossToGo P_YXW K_X hℓ ⟨M, hM⟩ ψ_mark i).comp
            ((measurable_onlinePi P_W P_YXW i).prodMk (measurable_onlineX i)))
          fun _ ↦ abs_onlineLossToGo_le P_YXW K_X hℓ hM hM0 ψ_mark i _ _)
        fun ω ↦ onlineOptV_le_onlineLossToGo P_YXW K_X hℓ ⟨M, hM⟩ hopt ψ_mark i _ _
    rw [← hV_marg ψ' (fun j hj ↦ (hψ'_pre j hj).trans (hψ₁_pre j hj))]
    exact hV_le.trans (htail_eq.symm.trans_le (le_of_add_le_add_left hred_le))

end

end

end Corollary2TailOptimality

/-! ### Countable and Finite Estimate-Space Unconditional Optimality -/

section CountableAndFiniteYHat

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat] [StandardBorelSpace W] [Nonempty W]
  [StandardBorelSpace Y] {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
  (K_X : Fin (n - 1) → Kernel (X × YHat) X) [∀ j, IsMarkovKernel (K_X j)]
  {ℓ : X × Y × YHat → ℝ}

section

variable [Countable YHat] [Nonempty YHat]

private lemma measurable_onlineOptQ_and_V_of_countable_aux (hℓ : Measurable ℓ)
    {M : ℝ} (hM : ∀ q, |ℓ q| ≤ M) (hM0 : 0 ≤ M) :
    ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 = d →
      (∀ yhat : YHat, Measurable (fun s : ProbabilityMeasure W × X ↦
        onlineOptQ P_YXW K_X ℓ i s.1 s.2 yhat)) ∧
      Measurable (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ i s.1 s.2)
  | 0, i, hd => by
      have hQ : ∀ yhat : YHat, Measurable (fun s : ProbabilityMeasure W × X ↦
          onlineOptQ P_YXW K_X ℓ i s.1 s.2 yhat) := fun yhat ↦
        measurable_onlineOptQ_comp P_YXW K_X hℓ i (fun _ ↦ yhat) measurable_const
          fun hi ↦ absurd hi (by omega)
      refine ⟨hQ, ?_⟩; simp_rw [onlineOptV_def]
      exact measurable_ciInf_of_bdd _ hQ
        fun s ↦ bddBelow_range_onlineOptQ P_YXW K_X hM hM0 i s.1 s.2
  | d + 1, i, hd => by
      have hV1 : Measurable (fun s : ProbabilityMeasure W × X ↦
          onlineOptV P_YXW K_X ℓ ⟨i.1 + 1, by omega⟩ s.1 s.2) :=
        (measurable_onlineOptQ_and_V_of_countable_aux hℓ hM hM0 d
          ⟨i.1 + 1, by omega⟩ (by dsimp; omega)).2
      have hQ : ∀ yhat : YHat, Measurable (fun s : ProbabilityMeasure W × X ↦
          onlineOptQ P_YXW K_X ℓ i s.1 s.2 yhat) := fun yhat ↦
        measurable_onlineOptQ_comp P_YXW K_X hℓ i (fun _ ↦ yhat) measurable_const fun _ ↦ hV1
      refine ⟨hQ, ?_⟩; simp_rw [onlineOptV_def]
      exact measurable_ciInf_of_bdd _ hQ
        fun s ↦ bddBelow_range_onlineOptQ P_YXW K_X hM hM0 i s.1 s.2

/-- Unconditional joint measurability of `(π, x) ↦ onlineOptQ P_YXW K_X ℓ i π x yhat` when
`YHat` is countable. -/
theorem measurable_onlineOptQ_of_countable (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (i : Fin n) (yhat : YHat) :
    Measurable (fun s : ProbabilityMeasure W × X ↦ onlineOptQ P_YXW K_X ℓ i s.1 s.2 yhat) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  exact (measurable_onlineOptQ_and_V_of_countable_aux P_YXW K_X hℓ hM hM0 (n - 1 - i.1) i rfl).1
    yhat

/-- Unconditional joint measurability of `(π, x) ↦ onlineOptV P_YXW K_X ℓ i π x` when `YHat` is
countable and nonempty (without assuming a Bellman-optimal selector exists). -/
theorem measurable_onlineOptV_of_countable (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M)
    (i : Fin n) :
    Measurable (fun s : ProbabilityMeasure W × X ↦ onlineOptV P_YXW K_X ℓ i s.1 s.2) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  exact (measurable_onlineOptQ_and_V_of_countable_aux P_YXW K_X hℓ hM hM0 (n - 1 - i.1) i rfl).2

section

variable [StandardBorelSpace X] [StandardBorelSpace YHat]

/-- Unconditional loss-to-go lower bound `V^*_i(π, x) ≤ V_i(π, x; ψ)` for countable nonempty
`YHat` (without assuming attainment of Bellman minima). -/
theorem onlineOptV_le_onlineLossToGo_of_countable (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    onlineOptV P_YXW K_X ℓ i π x ≤ onlineLossToGo P_YXW K_X ℓ ψ i π x :=
  (onlineOptV_le_onlineLossToGo_of_measurable P_YXW K_X hℓ hbdd ψ i
    fun j _ ↦ measurable_onlineOptV_of_countable P_YXW K_X hℓ hbdd j).1 π x

/-- Unconditional global lower bound `∫ x, V^*_0(P_W, x) ∂ P_X1 ≤ onlineInferenceLoss ... ψ`
for every `OnlineStrategy` when `YHat` is countable and nonempty. -/
theorem onlineOptV_le_onlineInferenceLoss_of_countable (hn : 0 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) (ψ : OnlineStrategy X Y YHat n) :
    ∫ x, onlineOptV P_YXW K_X ℓ ⟨0, hn⟩ P_W.toProbabilityMeasure x ∂ P_X1 ≤
      onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound hbdd
  obtain ⟨ψ_bar, hle_bar⟩ := exists_markov_onlineInferenceLoss_le P_W P_X1 P_YXW hℓ ⟨M, hM⟩ ψ K_X
  refine le_trans ?_ hle_bar
  rw [onlineInferenceLoss_markov_eq_integral_onlineLossToGo P_YXW K_X hn P_W P_X1 hℓ ⟨M, hM⟩]
  exact integral_mono
    (integrable_of_meas_abs_le
      ((measurable_onlineOptV_of_countable P_YXW K_X hℓ ⟨M, hM⟩ ⟨0, hn⟩).comp
        (measurable_const.prodMk measurable_id))
      fun x ↦ abs_onlineOptV_le P_YXW K_X hM hM0 ⟨0, hn⟩ _ x)
    (integrable_of_meas_abs_le
      ((measurable_onlineLossToGo P_YXW K_X hℓ ⟨M, hM⟩ ψ_bar ⟨0, hn⟩).comp
        (measurable_const.prodMk measurable_id))
      fun x ↦ abs_onlineLossToGo_le P_YXW K_X hℓ hM hM0 ψ_bar ⟨0, hn⟩ _ x)
    fun x ↦ onlineOptV_le_onlineLossToGo_of_countable P_YXW K_X hℓ ⟨M, hM⟩ ψ_bar ⟨0, hn⟩ _ x

end

end

section

variable [Finite YHat] [Nonempty YHat]

/-- Unconditional existence of a Bellman-optimal Markov online strategy when `YHat` is finite and
nonempty. -/
theorem exists_onlineBellmanOptimal_of_finite (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) :
    ∃ ψ_star : MarkovOnlineStrategy W X YHat n,
      IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star := by
  let _ : Fintype YHat := Fintype.ofFinite YHat
  let _ : Countable YHat := Finite.to_countable
  classical
  let N := Fintype.card YHat
  let e : Fin N ≃ YHat := (Fintype.equivFin YHat).symm
  have hpick : ∀ i : Fin n, ∃ g : ProbabilityMeasure W × X → YHat, Measurable g ∧
      ∀ π x yhat, onlineOptQ P_YXW K_X ℓ i π x (g (π, x)) ≤
        onlineOptQ P_YXW K_X ℓ i π x yhat := fun i ↦ by
    let f : Fin N → ProbabilityMeasure W × X → ℝ :=
      fun m s ↦ onlineOptQ P_YXW K_X ℓ i s.1 s.2 (e m)
    have hf : ∀ m, Measurable (f m) :=
      fun m ↦ measurable_onlineOptQ_of_countable P_YXW K_X hℓ hbdd i (e m)
    let g : ℕ → ProbabilityMeasure W × X → YHat :=
      fun k _ ↦ if hk : k < N then e ⟨k, hk⟩ else Classical.arbitrary YHat
    let p : ℕ → ProbabilityMeasure W × X → Prop :=
      fun k s ↦ ∃ hk : k < N, ∀ m : Fin N, f ⟨k, hk⟩ s ≤ f m s
    have hp : ∀ k, MeasurableSet {s | p k s} := fun k ↦ by
      by_cases hk : k < N
      · have hset : {s | p k s} = ⋂ m : Fin N, {s | f ⟨k, hk⟩ s ≤ f m s} := by
          ext s; simp [p, hk]
        rw [hset]; exact MeasurableSet.iInter fun m ↦ measurableSet_le (hf ⟨k, hk⟩) (hf m)
      · have hset : {s | p k s} = ∅ := by ext s; simp [p, hk]
        rw [hset]; exact MeasurableSet.empty
    have hex : ∀ s, ∃ k, p k s := fun s ↦ by
      obtain ⟨m, _, hm⟩ := Finset.univ.exists_min_image (fun m : Fin N ↦ f m s) Finset.univ_nonempty
      exact ⟨m.1, m.2, fun r ↦ hm r (Finset.mem_univ r)⟩
    refine ⟨fun s ↦ g (Nat.find (hex s)) s,
      Measurable.find (f := g) (fun _ ↦ measurable_const) hp hex, fun π x yhat ↦ ?_⟩
    obtain ⟨hk, hmin⟩ := Nat.find_spec (hex (π, x))
    dsimp only [g]; split_ifs
    exact (hmin (e.symm yhat)).trans_eq (by simp [f, e])
  exact ⟨⟨fun i ↦ (hpick i).choose, fun i ↦ (hpick i).choose_spec.1⟩,
    (isOnlineBellmanOptimal_iff _ _ _ _).mpr fun i π x yhat ↦ (hpick i).choose_spec.2 π x yhat⟩

/-- Unconditional global dynamic-programming optimality for finite nonempty `YHat` with
measurable singletons: a Bellman-optimal Markov online strategy exists and attains
`IsLeast` of `onlineInferenceLoss` over all `OnlineStrategy X Y YHat n`. -/
theorem corollary_finite_onlineBellmanOptimal_isLeast [StandardBorelSpace X]
    [MeasurableSingletonClass YHat] (hn : 0 < n)
    (P_W : Measure W) [IsProbabilityMeasure P_W] (P_X1 : Measure X) [IsProbabilityMeasure P_X1]
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ q, |ℓ q| ≤ M) :
    ∃ ψ_star : MarkovOnlineStrategy W X YHat n,
      IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star ∧
      onlineInferenceLoss P_W P_X1 P_YXW ℓ (ψ_star.toOnlineStrategy P_W P_YXW) K_X =
        ∫ x, onlineOptV P_YXW K_X ℓ ⟨0, hn⟩ P_W.toProbabilityMeasure x ∂ P_X1 ∧
      IsLeast
        (Set.range fun ψ : OnlineStrategy X Y YHat n ↦
          onlineInferenceLoss P_W P_X1 P_YXW ℓ ψ K_X)
        (∫ x, onlineOptV P_YXW K_X ℓ ⟨0, hn⟩ P_W.toProbabilityMeasure x ∂ P_X1) := by
  have _ : Countable YHat := Finite.to_countable
  have _ : DiscreteMeasurableSpace YHat := inferInstance
  have _ : StandardBorelSpace YHat := inferInstance
  obtain ⟨ψ_star, hopt⟩ := exists_onlineBellmanOptimal_of_finite P_YXW K_X hℓ hbdd
  exact ⟨ψ_star, hopt,
    onlineInferenceLoss_bellmanOptimal_eq P_YXW K_X hn P_W P_X1 hℓ hbdd hopt,
    isLeast_onlineInferenceLoss_of_bellmanOptimal P_YXW K_X hn P_W P_X1 hℓ hbdd hopt⟩

end

end CountableAndFiniteYHat

end Papers.arxiv_2301_00032
