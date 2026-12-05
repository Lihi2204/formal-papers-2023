module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13116.AchievabilityQ1
public import Papers.arxiv_2305_13116.RealismEquivalence

import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Achievability Code Construction and Finite-Common-Randomness Region Inclusion

This module formalizes Section IV-C (`Achievability/Q_2 and P_1_2/*.tex`) of `arXiv:2305.13116v1`:

1. Total-variation lemmas (`lemma_get_expectation_out_of_TV`, `lemma_TV_joint_to_TV_marginal`,
   `lemma_TV_same_channel`, `lemma_TV_due_to_M_and_hatM`).
2. Construction of the intermediate distribution `q2Law` ($Q^{(2)}$) replacing $M'$ with
   $\hat{M}'$ in the generation of $Y^n$, and total-variation closeness to `q1Law`
   ($\|Q^{(1)} - Q^{(2)}\|_{TV} \le \varepsilon$).
3. Extraction of the $(n, R + \varepsilon, R_c)$ D-code `inducedDCode` inducing $P^{(1)}$, with
   total-variation bounds against $Q^{(2)}$, $Q^{(1)}$, and $p_X^{\otimes n}$.
4. Diagonalization across vanishing $\varepsilon_k$ combined with
   `remark_existence_of_prop_to_perfect_realism_dCode` to prove
   `singleLetterRegionD_subset_closure_achievableSetDPerfect`:
   $\mathcal{S}_D(p_{X,Z}, d) \subseteq \overline{\mathcal{A}_{D,\mathrm{perf}}(p_{X,Z}, d)}$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

universe u

section TotalVariationLemmas

/-- **Expectation out of total variation** (`TV_Q_1.tex:6-10`,
`\label{lemma:get_expectation_out_of_TV}`): for a common marginal $\Pi_W$ and two Markov
channels $\Pi_{L|W}, \Gamma_{L|W}$,
$\|\Pi_W \Pi_{L|W} - \Pi_W \Gamma_{L|W}\|_{TV} =
\mathbb{E}_{\Pi_W}[\|\Pi_{L|W} - \Gamma_{L|W}\|_{TV}]$. -/
theorem lemma_get_expectation_out_of_TV {𝒲 ℒ : Type*}
    [MeasurableSpace 𝒲] [MeasurableSpace ℒ]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒲 ℒ]
    (πW : Measure 𝒲) [IsFiniteMeasure πW]
    (πLW γLW : Kernel 𝒲 ℒ) [IsMarkovKernel πLW] [IsMarkovKernel γLW] :
    probTvDist (πW ⊗ₘ πLW) (πW ⊗ₘ γLW) = ∫ w, probTvDist (πLW w) (γLW w) ∂πW :=
  probTvDist_compProd_right πW πLW γLW

/-- **Joint-to-marginal total-variation inequality** (`lemmas_Q_2.tex:4-8`,
`\label{lemma:TV_joint_to_TV_marginal}`):
$\|\Pi_W - \Gamma_W\|_{TV} \le \|\Pi_{W,L} - \Gamma_{W,L}\|_{TV}$. -/
theorem lemma_TV_joint_to_TV_marginal {𝒲 ℒ : Type*}
    [MeasurableSpace 𝒲] [MeasurableSpace ℒ]
    (π γ : Measure (𝒲 × ℒ)) :
    probTvDist π.fst γ.fst ≤ probTvDist π γ :=
  probTvDist_fst_le

/-- **Same-channel total-variation invariance** (`lemmas_Q_2.tex:9-13`,
`\label{lemma:TV_same_channel}`):
$\|\Pi_W \Pi_{L|W} - \Gamma_W \Pi_{L|W}\|_{TV} = \|\Pi_W - \Gamma_W\|_{TV}$. -/
theorem lemma_TV_same_channel {𝒲 ℒ : Type*}
    [MeasurableSpace 𝒲] [MeasurableSpace ℒ]
    (πW γW : Measure 𝒲) [IsFiniteMeasure πW] (h : πW Set.univ = γW Set.univ)
    (πLW : Kernel 𝒲 ℒ) [IsMarkovKernel πLW] :
    probTvDist (πW ⊗ₘ πLW) (γW ⊗ₘ πLW) = probTvDist πW γW :=
  probTvDist_compProd_left πW γW h πLW

/-- **Coupling total-variation bound from disagreement probability** (`lemmas_Q_2.tex:19-21`,
`\label{lemma:TV_due_to_M_and_hatM}`): if $P_{UWL}$ satisfies $P(U \ne W) \le \eta$, then
$\|P_{UL} - P_{WL}\|_{TV} \le \eta$. -/
theorem lemma_TV_due_to_M_and_hatM {𝒰 ℒ : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace ℒ]
    (P : Measure (𝒰 × 𝒰 × ℒ)) [IsFiniteMeasure P] {η : ℝ}
    (h : P.real {q | q.1 ≠ q.2.1} ≤ η) :
    probTvDist (P.map fun q ↦ (q.1, q.2.2)) (P.map fun q ↦ (q.2.1, q.2.2)) ≤ η :=
  (probTvDist_map_pair_le_measureReal_ne measurable_fst measurable_snd.fst
    measurable_snd.snd).trans h

end TotalVariationLemmas

section Q2AndCodeConstruction

variable {𝓧 𝓩 𝒱 : Type*}
  [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
  [MeasurableSpace 𝒱]

/-- Intermediate distribution $Q^{(2)}$ (`Comparison_Q_2_Q_1.tex:9-14`), sharing the
$(M, M', J, X^n, Z^n, \hat{M}')$ marginal of $Q^{(1)}$ and generating $Y^n$ via
$\prod_{t=1}^n p_{Y \mid Z, V}(\cdot \mid Z_t, c_t(M, \hat{M}', J))$. -/
def q2Law (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ) {R Rc R' ε : ℝ}
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R')) :
    Measure (Q1Sample 𝓧 𝓩 n R Rc R' ε) :=
  (((q1Law p n cb decM').map
      (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω))) ⊗ₘ
    ((productKernel (slKernelY_ZV p) n).comap
      (fun q : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
          ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R') ↦
        fun t : Fin n ↦ (q.2.1.2 t, cb q.1.1 q.2.2 q.1.2.2 t))
      (measurable_pi_iff.mpr fun t ↦
        ((measurable_pi_apply t).comp measurable_snd.fst.snd).prodMk
          ((Measurable.of_discrete : Measurable
            fun q : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
                Fin (msgCard n R') ↦
              cb q.1.1 q.2 q.1.2.2 t).comp (measurable_fst.prodMk measurable_snd.snd))))).map
    fun q ↦ ((q.1.1, (q.1.2.1.1, q.1.2.1.2, q.2)), q.1.2.2)

theorem q2Law_def (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ) {R Rc R' ε : ℝ}
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R')) :
    q2Law p n cb decM' =
      (((q1Law p n cb decM').map
          (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω))) ⊗ₘ
        ((productKernel (slKernelY_ZV p) n).comap
          (fun q : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
              ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R') ↦
            fun t : Fin n ↦ (q.2.1.2 t, cb q.1.1 q.2.2 q.1.2.2 t))
          (measurable_pi_iff.mpr fun t ↦
            ((measurable_pi_apply t).comp measurable_snd.fst.snd).prodMk
              ((Measurable.of_discrete : Measurable
                fun q : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
                    Fin (msgCard n R') ↦
                  cb q.1.1 q.2 q.1.2.2 t).comp
                (measurable_fst.prodMk measurable_snd.snd))))).map
        fun q ↦ ((q.1.1, (q.1.2.1.1, q.1.2.1.2, q.2)), q.1.2.2) := (rfl)

theorem isProbabilityMeasure_q2Law (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) {R Rc R' ε : ℝ}
    [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')] [NeZero (msgCard n Rc)]
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    IsProbabilityMeasure (q2Law p n cb decM') := by
  have hq1 : IsProbabilityMeasure (q1Law p n cb decM') :=
    isProbabilityMeasure_q1Law p n cb decM' hdec
  have hpre : IsProbabilityMeasure ((q1Law p n cb decM').map
      (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω))) :=
    ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
  rw [q2Law_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩

/-- Total-variation bound between $Q^{(1)}$ and $Q^{(2)}$ (`Comparison_Q_2_Q_1.tex:17-24`,
`\label{eq:TV_Q_1_Q_2}`):
$\|Q^{(1)}_{M', M, J, X^n, Z^n, Y^n} - Q^{(2)}_{\hat{M}', M, J, X^n, Z^n, Y^n}\|_{TV}
\le Q^{(1)}(\hat{M}' \ne M')$. -/
theorem probTvDist_q1Law_q2Law_le (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) {R Rc R' ε : ℝ}
    [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')] [NeZero (msgCard n Rc)]
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    probTvDist
      ((q1Law p n cb decM').map fun ω ↦ (q1M' ω, q1M ω, q1J ω, q1X ω, q1Z ω, q1Y ω))
      ((q2Law p n cb decM').map fun ω ↦ (q1M'Hat ω, q1M ω, q1J ω, q1X ω, q1Z ω, q1Y ω)) ≤
      (q1Law p n cb decM').real {ω | q1M'Hat ω ≠ q1M' ω} := by
  have hq1 := isProbabilityMeasure_q1Law p n cb decM' hdec
  let L : Q1Sample 𝓧 𝓩 n R Rc R' ε →
      Fin (msgCard n (R + ε)) × Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩) :=
    fun ω ↦ (q1M ω, q1J ω, q1X ω, q1Z ω)
  have hL : Measurable L :=
    measurable_q1M.prodMk (measurable_q1J.prodMk (measurable_q1X.prodMk measurable_q1Z))
  let κY : Kernel (Fin (msgCard n R') ×
      Fin (msgCard n (R + ε)) × Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) (Fin n → 𝓧) :=
    (productKernel (slKernelY_ZV p) n).comap
      (fun q ↦ fun t : Fin n ↦ (q.2.2.2.2 t, cb q.2.1 q.1 q.2.2.1 t))
      (measurable_pi_iff.mpr fun t ↦
        ((measurable_pi_apply t).comp measurable_snd.snd.snd.snd).prodMk
          ((Measurable.of_discrete : Measurable
            fun q : Fin (msgCard n R') × Fin (msgCard n (R + ε)) × Fin (msgCard n Rc) ↦
              cb q.2.1 q.1 q.2.2 t).comp
            (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))))
  have hκY : IsMarkovKernel κY := by dsimp only [κY]; infer_instance
  let ψ₁ : ((Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
      ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R')) →
      Fin (msgCard n R') ×
        Fin (msgCard n (R + ε)) × Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩) :=
    fun q ↦ (q.1.2.1, q.1.1, q.1.2.2, q.2.1.1, q.2.1.2)
  let ψ₂ : ((Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
      ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R')) →
      Fin (msgCard n R') ×
        Fin (msgCard n (R + ε)) × Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩) :=
    fun q ↦ (q.2.2, q.1.1, q.1.2.2, q.2.1.1, q.2.1.2)
  have hψ₁ : Measurable ψ₁ := by fun_prop
  have hψ₂ : Measurable ψ₂ := by fun_prop
  have hQ1_eq : (q1Law p n cb decM').map (fun ω ↦ ((q1M' ω, L ω), q1Y ω)) =
      ((q1Law p n cb decM').map (fun ω ↦ (q1M' ω, L ω))) ⊗ₘ κY := by
    have hdis := q1Law_map_prod_Y_eq_compProd p n cb decM' hdec
    have hm1 : (q1Law p n cb decM').map (fun ω ↦ ((q1M' ω, L ω), q1Y ω)) =
        ((q1Law p n cb decM').map
          (fun ω ↦ (((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω), q1Y ω))).map
          (Prod.map ψ₁ id) := by
      rw [Measure.map_map (hψ₁.prodMap measurable_id) (by fun_prop)]; rfl
    have hm2 : ((q1Law p n cb decM').map
          (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω))).map ψ₁ =
        (q1Law p n cb decM').map (fun ω ↦ (q1M' ω, L ω)) := by
      rw [Measure.map_map hψ₁ (by fun_prop)]; rfl
    rw [hm1, hdis, ← hm2]
    exact map_prodMap_compProd_comap_id _ κY hψ₁
  have hQ2_eq : (q2Law p n cb decM').map (fun ω ↦ ((q1M'Hat ω, L ω), q1Y ω)) =
      ((q1Law p n cb decM').map (fun ω ↦ (q1M'Hat ω, L ω))) ⊗ₘ κY := by
    have hpre : IsProbabilityMeasure ((q1Law p n cb decM').map
        (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
    have hm1 : (q2Law p n cb decM').map (fun ω ↦ ((q1M'Hat ω, L ω), q1Y ω)) =
        (((q1Law p n cb decM').map
          (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω))) ⊗ₘ
          (κY.comap ψ₂ hψ₂)).map (Prod.map ψ₂ id) := by
      rw [q2Law_def, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext q
      simp only [Function.comp_apply, ψ₂, L, q1M'Hat_apply, q1M_apply, q1J_apply, q1X_apply,
        q1Z_apply, q1Y_apply]
      rfl
    have hm2 : ((q1Law p n cb decM').map
          (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω))).map ψ₂ =
        (q1Law p n cb decM').map (fun ω ↦ (q1M'Hat ω, L ω)) := by
      rw [Measure.map_map hψ₂ (by fun_prop)]; rfl
    rw [hm1, map_prodMap_compProd_comap_id _ κY hψ₂, hm2]
  have huniv : ((q1Law p n cb decM').map (fun ω ↦ (q1M' ω, L ω))) Set.univ =
      ((q1Law p n cb decM').map (fun ω ↦ (q1M'Hat ω, L ω))) Set.univ := by
    rw [Measure.map_apply (measurable_q1M'.prodMk hL) .univ,
      Measure.map_apply (measurable_q1M'Hat.prodMk hL) .univ, preimage_univ, preimage_univ]
  have htv_chan : probTvDist
      ((q1Law p n cb decM').map (fun ω ↦ ((q1M' ω, L ω), q1Y ω)))
      ((q2Law p n cb decM').map (fun ω ↦ ((q1M'Hat ω, L ω), q1Y ω))) =
      probTvDist
        ((q1Law p n cb decM').map (fun ω ↦ (q1M' ω, L ω)))
        ((q1Law p n cb decM').map (fun ω ↦ (q1M'Hat ω, L ω))) := by
    rw [hQ1_eq, hQ2_eq]
    exact lemma_TV_same_channel _ _ huniv κY
  have htv_pair : probTvDist
      ((q1Law p n cb decM').map (fun ω ↦ (q1M' ω, L ω)))
      ((q1Law p n cb decM').map (fun ω ↦ (q1M'Hat ω, L ω))) ≤
      (q1Law p n cb decM').real {ω | q1M'Hat ω ≠ q1M' ω} := by
    let P3 := (q1Law p n cb decM').map (fun ω ↦ (q1M' ω, q1M'Hat ω, L ω))
    have hP3 : IsProbabilityMeasure P3 :=
      ⟨by rw [Measure.map_apply (measurable_q1M'.prodMk (measurable_q1M'Hat.prodMk hL)) .univ,
        preimage_univ, measure_univ]⟩
    have hmA : P3.map (fun q ↦ (q.1, q.2.2)) =
        (q1Law p n cb decM').map (fun ω ↦ (q1M' ω, L ω)) := by
      rw [Measure.map_map (measurable_fst.prodMk measurable_snd.snd)
        (measurable_q1M'.prodMk (measurable_q1M'Hat.prodMk hL))]; rfl
    have hmB : P3.map (fun q ↦ (q.2.1, q.2.2)) =
        (q1Law p n cb decM').map (fun ω ↦ (q1M'Hat ω, L ω)) := by
      rw [Measure.map_map (measurable_snd.fst.prodMk measurable_snd.snd)
        (measurable_q1M'.prodMk (measurable_q1M'Hat.prodMk hL))]; rfl
    have hne : P3.real {q | q.1 ≠ q.2.1} =
        (q1Law p n cb decM').real {ω | q1M'Hat ω ≠ q1M' ω} := by
      have hm_diag : MeasurableSet
          {q : Fin (msgCard n R') × Fin (msgCard n R') ×
            (Fin (msgCard n (R + ε)) × Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) |
            q.1 ≠ q.2.1} :=
        measurableSet_diagonal.compl.preimage (measurable_fst.prodMk measurable_snd.fst)
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_q1M'.prodMk (measurable_q1M'Hat.prodMk hL)) hm_diag]
      congr 2; ext ω; simp [ne_comm]
    rw [← hmA, ← hmB]
    exact lemma_TV_due_to_M_and_hatM P3 hne.le
  let proj : (Fin (msgCard n R') ×
      Fin (msgCard n (R + ε)) × Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) × (Fin n → 𝓧) →
      Fin (msgCard n R') × Fin (msgCard n (R + ε)) × Fin (msgCard n Rc) ×
        (Fin n → 𝓧) × (Fin n → 𝓩) × (Fin n → 𝓧) :=
    fun q ↦ (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2, q.2)
  have hproj : Measurable proj := by fun_prop
  have hp1 : ((q1Law p n cb decM').map (fun ω ↦ ((q1M' ω, L ω), q1Y ω))).map proj =
      (q1Law p n cb decM').map fun ω ↦ (q1M' ω, q1M ω, q1J ω, q1X ω, q1Z ω, q1Y ω) := by
    rw [Measure.map_map hproj ((measurable_q1M'.prodMk hL).prodMk measurable_q1Y)]; rfl
  have hp2 : ((q2Law p n cb decM').map (fun ω ↦ ((q1M'Hat ω, L ω), q1Y ω))).map proj =
      (q2Law p n cb decM').map fun ω ↦ (q1M'Hat ω, q1M ω, q1J ω, q1X ω, q1Z ω, q1Y ω) := by
    rw [Measure.map_map hproj ((measurable_q1M'Hat.prodMk hL).prodMk measurable_q1Y)]; rfl
  rw [← hp1, ← hp2]
  exact (probTvDist_map_le hproj _ _).trans (htv_chan.trans_le htv_pair)

/-- The $(n, R + \varepsilon, R_c)$ D-code induced by `q1Law` and `q2Law`
(`P_1_near_perfect_realism.tex:4-13`): its encoder is the conditional distribution
$Q^{(1)}_{M \mid X^n, J}$ and its decoder evaluates $\hat{M}' = \mathrm{dec}(Z^n, J, M)$ and
samples $Y^n \sim \prod_{t=1}^n p_{Y \mid Z, V}(\cdot \mid Z_t, c_t(M, \hat{M}', J))$. -/
@[expose] def inducedDCode (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hR' : 0 ≤ R') (hε : 0 < ε)
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    DCode 𝓧 𝓩 n (R + ε) Rc :=
  have := neZero_msgCard n (add_nonneg hR hε.le)
  have := neZero_msgCard n hR'
  have := neZero_msgCard n hRc
  have : Nonempty (Fin (msgCard n (R + ε))) := ⟨⟨0, pos_msgCard n (add_nonneg hR hε.le)⟩⟩
  have : IsProbabilityMeasure (q1Law p n cb decM') :=
    isProbabilityMeasure_q1Law p n cb decM' hdec
  { enc := condDistrib q1M (fun ω : Q1Sample 𝓧 𝓩 n R Rc R' ε ↦ (q1X ω, q1J ω)) (q1Law p n cb decM')
    dec :=
      (productKernel (slKernelY_ZV p) n).comap
        (fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
          fun t : Fin n ↦ (q.1 t, cb q.2.2 (decM' q.1 q.2.1 q.2.2) q.2.1 t))
        (measurable_pi_iff.mpr fun t ↦
          ((measurable_pi_apply t).comp measurable_fst).prodMk
            ((Measurable.of_discrete : Measurable
              fun q : Fin (msgCard n R') × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
                cb q.2.2 q.1 q.2.1 t).comp
              (hdec.prodMk measurable_snd)))
    isMarkov_enc := instIsMarkovKernelCondDistrib
    isMarkov_dec := inferInstance }

theorem inducedDCode_enc (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hR' : 0 ≤ R') (hε : 0 < ε)
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2)
    [Nonempty (Fin (msgCard n (R + ε)))] [IsProbabilityMeasure (q1Law p n cb decM')] :
    (inducedDCode p n hR hRc hR' hε cb decM' hdec).enc =
      condDistrib q1M (fun ω : Q1Sample 𝓧 𝓩 n R Rc R' ε ↦ (q1X ω, q1J ω))
        (q1Law p n cb decM') :=
  rfl

theorem inducedDCode_dec (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hR' : 0 ≤ R') (hε : 0 < ε)
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    (inducedDCode p n hR hRc hR' hε cb decM' hdec).dec =
      (productKernel (slKernelY_ZV p) n).comap
        (fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
          fun t : Fin n ↦ (q.1 t, cb q.2.2 (decM' q.1 q.2.1 q.2.2) q.2.1 t))
        (measurable_pi_iff.mpr fun t ↦
          ((measurable_pi_apply t).comp measurable_fst).prodMk
            ((Measurable.of_discrete : Measurable
              fun q : Fin (msgCard n R') × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
                cb q.2.2 q.1 q.2.1 t).comp
              (hdec.prodMk measurable_snd))) :=
  rfl

private lemma q1Law_map_JXZ_M_eq_compProd (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧))
    [IsProbabilityMeasure p] (n : ℕ) {R Rc R' ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (hR' : 0 ≤ R') (hε : 0 < ε) (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    let Q1 := q1Law p n cb decM'
    let enc := (inducedDCode p n hR hRc hR' hε cb decM' hdec).enc
    Q1.map (fun ω ↦ ((q1J ω, (q1X ω, q1Z ω)), q1M ω)) =
      (Q1.map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω)))) ⊗ₘ
        (enc.comap (fun p : Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩) ↦ (p.2.1, p.1))
          (measurable_snd.fst.prodMk measurable_fst)) := by
  have := neZero_msgCard n (add_nonneg hR hε.le)
  have := neZero_msgCard n hR'
  have := neZero_msgCard n hRc
  have : Nonempty (Fin (msgCard n (R + ε))) := ⟨⟨0, pos_msgCard n (add_nonneg hR hε.le)⟩⟩
  have hQ1 : IsProbabilityMeasure (q1Law p n cb decM') :=
    isProbabilityMeasure_q1Law p n cb decM' hdec
  intro Q1 enc
  have hind : q1Z ⟂ᵢ[(fun ω ↦ (q1X ω, q1J ω)),
      (measurable_q1X.prodMk measurable_q1J); Q1] q1M :=
    ((q1Law_condIndepFun_MM'_Z p n cb decM' hdec).comp measurable_fst measurable_id).symm
  have hae := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    measurable_q1M measurable_q1Z (measurable_q1X.prodMk measurable_q1J)).mp hind
  have hcomp1 : Q1.map (fun ω ↦ (((q1X ω, q1J ω), q1Z ω), q1M ω)) =
      (Q1.map (fun ω ↦ ((q1X ω, q1J ω), q1Z ω))) ⊗ₘ enc.prodMkRight (Fin n → 𝓩) := by
    rw [show enc = condDistrib q1M (fun ω ↦ (q1X ω, q1J ω)) Q1 from
      inducedDCode_enc p n hR hRc hR' hε cb decM' hdec]
    rw [← Measure.compProd_congr hae, compProd_map_condDistrib
      ((measurable_q1X.prodMk measurable_q1J).prodMk measurable_q1Z).aemeasurable
      measurable_q1M.aemeasurable]
  let φ : ((Fin n → 𝓧) × Fin (msgCard n Rc)) × (Fin n → 𝓩) →
      Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩) :=
    fun p ↦ (p.1.2, (p.1.1, p.2))
  have hφ : Measurable φ := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
  have hcomap : (enc.comap (fun p : Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩) ↦
      (p.2.1, p.1)) (measurable_snd.fst.prodMk measurable_fst)).comap φ hφ =
      enc.prodMkRight (Fin n → 𝓩) := by
    ext p s hs; rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.prodMkRight_apply]
  have hmL : Q1.map (fun ω ↦ ((q1J ω, (q1X ω, q1Z ω)), q1M ω)) =
      (Q1.map (fun ω ↦ (((q1X ω, q1J ω), q1Z ω), q1M ω))).map (Prod.map φ id) := by
    rw [Measure.map_map (hφ.prodMap measurable_id) (by fun_prop)]; rfl
  have hmR : (Q1.map (fun ω ↦ ((q1X ω, q1J ω), q1Z ω))).map φ =
      Q1.map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))) := by
    rw [Measure.map_map hφ (by fun_prop)]; rfl
  rw [hmL, hcomp1, ← hcomap, map_prodMap_compProd_comap_id, hmR]

private lemma q2Law_map_JXZ_M_Y_eq
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hR' : 0 ≤ R') (hε : 0 < ε)
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    let c := inducedDCode p n hR hRc hR' hε cb decM' hdec
    let Q1 := q1Law p n cb decM'
    let Q2 := q2Law p n cb decM'
    let κ₁ : Kernel (Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩))
        (Fin (msgCard n (R + ε))) :=
      c.enc.comap (fun p ↦ (p.2.1, p.1)) (measurable_snd.fst.prodMk measurable_fst)
    let κ₂ : Kernel ((Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) ×
        Fin (msgCard n (R + ε))) (Fin n → 𝓧) :=
      c.dec.comap (fun q ↦ (q.1.2.2, q.1.1, q.2))
        (measurable_fst.snd.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
    Q2.map (fun ω ↦ (((q1J ω, (q1X ω, q1Z ω)), q1M ω), q1Y ω)) =
      ((Q1.map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω)))) ⊗ₘ κ₁) ⊗ₘ κ₂ := by
  have := neZero_msgCard n (add_nonneg hR hε.le)
  have := neZero_msgCard n hR'
  have := neZero_msgCard n hRc
  have hQ1 : IsProbabilityMeasure (q1Law p n cb decM') :=
    isProbabilityMeasure_q1Law p n cb decM' hdec
  intro c Q1 Q2 κ₁ κ₂
  let preProj : Q1Sample 𝓧 𝓩 n R Rc R' ε →
      (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
        ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R') :=
    fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω)
  have hpreProj : Measurable preProj := by fun_prop
  let φ : ((Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
      ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R')) →
      (Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n (R + ε)) :=
    fun q ↦ ((q.1.2.2, (q.2.1.1, q.2.1.2)), q.1.1)
  have hφ : Measurable φ := by fun_prop
  let κY2 : Kernel ((Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
      ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R')) (Fin n → 𝓧) :=
    (productKernel (slKernelY_ZV p) n).comap
      (fun q : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
          ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R') ↦
        fun t : Fin n ↦ (q.2.1.2 t, cb q.1.1 q.2.2 q.1.2.2 t))
      (measurable_pi_iff.mpr fun t ↦
        ((measurable_pi_apply t).comp measurable_snd.fst.snd).prodMk
          ((Measurable.of_discrete : Measurable
            fun q : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
                Fin (msgCard n R') ↦
              cb q.1.1 q.2 q.1.2.2 t).comp
            (measurable_fst.prodMk measurable_snd.snd)))
  have hmL : Q2.map (fun ω ↦ (((q1J ω, (q1X ω, q1Z ω)), q1M ω), q1Y ω)) =
      ((Q1.map preProj) ⊗ₘ κY2).map (Prod.map φ id) := by
    have hq2 : Q2 =
        ((Q1.map preProj) ⊗ₘ κY2).map
          fun q ↦ ((q.1.1, (q.1.2.1.1, q.1.2.1.2, q.2)), q.1.2.2) :=
      q2Law_def p n cb decM'
    have hm_q2 : Measurable
        (fun q : ((Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
            ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R')) × (Fin n → 𝓧) ↦
          ((q.1.1, (q.1.2.1.1, q.1.2.1.2, q.2)), q.1.2.2)) :=
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.fst.prodMk
        (measurable_fst.snd.fst.snd.prodMk measurable_snd))).prodMk measurable_fst.snd.snd
    have hm_out : Measurable
        (fun ω : Q1Sample 𝓧 𝓩 n R Rc R' ε ↦
          (((q1J ω, (q1X ω, q1Z ω)), q1M ω), q1Y ω)) := by
      fun_prop
    rw [hq2, Measure.map_map hm_out hm_q2]
    refine Measure.map_congr (.of_forall fun q ↦ ?_)
    simp only [Function.comp_apply, φ, q1J_apply, q1X_apply, q1Z_apply, q1M_apply, q1Y_apply]
    rfl
  have hmR : (Q1.map preProj).map φ =
      (Q1.map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω)))) ⊗ₘ κ₁ := by
    rw [Measure.map_map hφ hpreProj]
    exact q1Law_map_JXZ_M_eq_compProd p n hR hRc hR' hε cb decM' hdec
  have hae_kern : κY2 =ᵐ[Q1.map preProj] κ₂.comap φ hφ := by
    have hset : MeasurableSet
        {q : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
          ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R') |
          q.2.2 = decM' q.2.1.2 q.1.2.2 q.1.1} :=
      measurableSet_eq_fun measurable_snd.snd
        (hdec.comp (measurable_snd.fst.snd.prodMk
          (measurable_fst.snd.snd.prodMk measurable_fst.fst)))
    have hae_q : ∀ᵐ q ∂(Q1.map preProj), q.2.2 = decM' q.2.1.2 q.1.2.2 q.1.1 := by
      rw [ae_map_iff hpreProj.aemeasurable hset]
      exact (q1Law_ae_mHat_eq p n cb decM' hdec).mono fun ω hω ↦ hω
    filter_upwards [hae_q] with q hq
    ext s hs
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply]
    simp only [c, inducedDCode_dec, Kernel.comap_apply, φ, hq]
  have hpre : IsProbabilityMeasure (Q1.map preProj) :=
    ⟨by rw [Measure.map_apply hpreProj .univ, preimage_univ, measure_univ]⟩
  rw [hmL, Measure.compProd_congr hae_kern, map_prodMap_compProd_comap_id, hmR]

omit [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓩] [Nonempty 𝓩] in
private lemma dCodeLaw_map_JXZ_M_Y_eq (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {n : ℕ} {R Rc : ℝ} (hRc : 0 ≤ Rc) (c : DCode 𝓧 𝓩 n R Rc) :
    let κ₁ : Kernel (Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) (Fin (msgCard n R)) :=
      c.enc.comap (fun p ↦ (p.2.1, p.1)) (measurable_snd.fst.prodMk measurable_fst)
    let κ₂ : Kernel ((Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R))
        (Fin n → 𝓧) :=
      c.dec.comap (fun q ↦ (q.1.2.2, q.1.1, q.2))
        (measurable_fst.snd.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
    (dCodeLaw pXZ c).map (fun ω ↦ (((codeJ ω, (codeX ω, codeZ ω)), codeM ω), codeY ω)) =
      (((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)) ⊗ₘ κ₁) ⊗ₘ κ₂ := by
  have := neZero_msgCard n hRc
  intro κ₁ κ₂
  let e₁ : ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n Rc) ≃ᵐ
      Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩) :=
    MeasurableEquiv.prodComm
  have hbase : (((srcProdLaw pXZ n).prod (uniformFinMeasure (msgCard n Rc))) ⊗ₘ
      (c.toEDCode.enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).map
      (Prod.map (e₁ : _ → _) id) =
      ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)) ⊗ₘ κ₁ := by
    have hcomap : (c.toEDCode.enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) =
        κ₁.comap e₁ e₁.measurable := by
      ext p s hs; rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply]; rfl
    have hprod : ((srcProdLaw pXZ n).prod (uniformFinMeasure (msgCard n Rc))).map e₁ =
        (uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n) :=
      Measure.prod_swap
    rw [hcomap, map_prodMap_compProd_comap_id, hprod]
  have hcomap2 : (c.toEDCode.dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))) =
      κ₂.comap (Prod.map (e₁ : _ → _) id) (e₁.measurable.prodMap measurable_id) := by
    ext q s hs; rw [Kernel.comap_apply, Kernel.comap_apply]; rfl
  have hmL : (dCodeLaw pXZ c).map (fun ω ↦ (((codeJ ω, (codeX ω, codeZ ω)), codeM ω), codeY ω)) =
      (dCodeLaw pXZ c).map (Prod.map (Prod.map (e₁ : _ → _) id) id) := by
    refine Measure.map_congr (.of_forall fun ω ↦ ?_)
    simp [e₁, codeJ_apply, codeX_apply, codeZ_apply, codeM_apply, codeY_apply]
    rfl
  rw [hmL, dCodeLaw_def, edCodeLaw_def, codeJointLaw_def, hcomap2,
    map_prodMap_compProd_comap_id, hbase]

/-- Total-variation bound between $P^{(1)}_{X^n, Y^n}$ (`inducedDCode`) and $Q^{(2)}_{X^n, Y^n}$
(`P_1_near_perfect_realism.tex:16-22`, `\label{eq:TV_P_1_Q_2}`). -/
theorem probTvDist_dCodeLaw_q2Law_XY_le (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsProbabilityMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hR' : 0 ≤ R') (hε : 0 < ε)
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    let c := inducedDCode p n hR hRc hR' hε cb decM' hdec
    probTvDist
      ((dCodeLaw pXZ c).map fun ω ↦ (codeX ω, codeY ω))
      ((q2Law p n cb decM').map fun ω ↦ (q1X ω, q1Y ω)) ≤
      probTvDist
        ((q1Law p n cb decM').map fun ω ↦ (q1J ω, (q1X ω, q1Z ω)))
        ((uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)) := by
  have := neZero_msgCard n (add_nonneg hR hε.le)
  have := neZero_msgCard n hR'
  have := neZero_msgCard n hRc
  have hQ1 : IsProbabilityMeasure (q1Law p n cb decM') :=
    isProbabilityMeasure_q1Law p n cb decM' hdec
  intro c
  let κ₁ : Kernel (Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) (Fin (msgCard n (R + ε))) :=
    c.enc.comap (fun p ↦ (p.2.1, p.1)) (measurable_snd.fst.prodMk measurable_fst)
  let κ₂ : Kernel ((Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) ×
      Fin (msgCard n (R + ε))) (Fin n → 𝓧) :=
    c.dec.comap (fun q ↦ (q.1.2.2, q.1.1, q.2))
      (measurable_fst.snd.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  let μP := (uniformFinMeasure (msgCard n Rc)).prod (srcProdLaw pXZ n)
  let μQ := (q1Law p n cb decM').map fun ω ↦ (q1J ω, (q1X ω, q1Z ω))
  have hμQ : IsProbabilityMeasure μQ :=
    ⟨by rw [Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩
  have huniv : (μP ⊗ₘ κ₁) Set.univ = (μQ ⊗ₘ κ₁) Set.univ := by
    rw [Measure.compProd_apply_univ, Measure.compProd_apply_univ, measure_univ, measure_univ]
  have huniv0 : μP Set.univ = μQ Set.univ := by rw [measure_univ, measure_univ]
  have htv_full : probTvDist
      ((dCodeLaw pXZ c).map fun ω ↦ (((codeJ ω, (codeX ω, codeZ ω)), codeM ω), codeY ω))
      ((q2Law p n cb decM').map fun ω ↦ (((q1J ω, (q1X ω, q1Z ω)), q1M ω), q1Y ω)) =
      probTvDist μQ μP := by
    rw [dCodeLaw_map_JXZ_M_Y_eq pXZ hRc c,
      q2Law_map_JXZ_M_Y_eq p n hR hRc hR' hε cb decM' hdec,
      lemma_TV_same_channel _ _ huniv κ₂,
      lemma_TV_same_channel _ _ huniv0 κ₁,
      probTvDist_comm]
  let proj : ((Fin (msgCard n Rc) × (Fin n → 𝓧) × (Fin n → 𝓩)) ×
      Fin (msgCard n (R + ε))) × (Fin n → 𝓧) → (Fin n → 𝓧) × (Fin n → 𝓧) :=
    fun q ↦ (q.1.1.2.1, q.2)
  have hproj : Measurable proj := measurable_fst.fst.snd.fst.prodMk measurable_snd
  have hp1 : ((dCodeLaw pXZ c).map fun ω ↦
      (((codeJ ω, (codeX ω, codeZ ω)), codeM ω), codeY ω)).map proj =
      (dCodeLaw pXZ c).map fun ω ↦ (codeX ω, codeY ω) := by
    rw [Measure.map_map hproj (by fun_prop)]; rfl
  have hp2 : ((q2Law p n cb decM').map fun ω ↦
      (((q1J ω, (q1X ω, q1Z ω)), q1M ω), q1Y ω)).map proj =
      (q2Law p n cb decM').map fun ω ↦ (q1X ω, q1Y ω) := by
    rw [Measure.map_map hproj (by fun_prop)]; rfl
  rw [← hp1, ← hp2]
  exact (probTvDist_map_le hproj _ _).trans_eq htv_full

end Q2AndCodeConstruction

section FixedEpsilonAndDiagonalization

private def castRateDCode {𝓧 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {n : ℕ} {R₁ R₂ Rc : ℝ} (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) (c₀ : DCode 𝓧 𝓩 n R₁ Rc) :
    DCode 𝓧 𝓩 n R₂ Rc :=
  let k₁ := msgCard n R₁
  let k₂ := msgCard n R₂
  have hk₁_pos : 0 < k₁ := pos_msgCard n hR₁
  have hk_le : k₁ ≤ k₂ := msgCard_mono n hle
  let emb : Fin k₁ → Fin k₂ := Fin.castLE hk_le
  let proj : Fin k₂ → Fin k₁ := fun m ↦ if h : m.val < k₁ then ⟨m.val, h⟩ else ⟨0, hk₁_pos⟩
  { enc := c₀.enc.map emb
    dec := c₀.dec.comap (fun q ↦ (q.1, q.2.1, proj q.2.2))
      (measurable_fst.prodMk (measurable_snd.fst.prodMk
        ((Measurable.of_discrete (f := proj)).comp measurable_snd.snd)))
    isMarkov_enc := Kernel.IsMarkovKernel.map _ Measurable.of_discrete
    isMarkov_dec := inferInstance }

private lemma dCodeLaw_castRateDCode_map_XY {𝓧 𝓩 : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] {n : ℕ} {R₁ R₂ Rc : ℝ}
    (hR₁ : 0 ≤ R₁) (hRc : 0 ≤ Rc) (hle : R₁ ≤ R₂) (c₀ : DCode 𝓧 𝓩 n R₁ Rc) :
    (dCodeLaw pXZ (castRateDCode hR₁ hle c₀)).map (fun ω ↦ (codeX ω, codeY ω)) =
      (dCodeLaw pXZ c₀).map (fun ω ↦ (codeX ω, codeY ω)) := by
  have := neZero_msgCard n hRc
  let k₁ := msgCard n R₁
  let k₂ := msgCard n R₂
  have hk₁_pos : 0 < k₁ := pos_msgCard n hR₁
  have hk_le : k₁ ≤ k₂ := msgCard_mono n hle
  let emb : Fin k₁ → Fin k₂ := Fin.castLE hk_le
  let proj : Fin k₂ → Fin k₁ := fun m ↦ if h : m.val < k₁ then ⟨m.val, h⟩ else ⟨0, hk₁_pos⟩
  have hproj_emb : ∀ m : Fin k₁, proj (emb m) = m := fun m ↦
    Fin.ext (by simp [proj, emb, m.isLt])
  let φ₁ : ((((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n Rc)) × Fin k₁) →
      ((((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n Rc)) × Fin k₂) :=
    Prod.map id emb
  have hφ₁ : Measurable φ₁ :=
    measurable_fst.prodMk ((Measurable.of_discrete (f := emb)).comp measurable_snd)
  have henc_toEDCode : ∀ {R' : ℝ} (d₀ : DCode 𝓧 𝓩 n R' Rc),
      d₀.toEDCode.enc =
        d₀.enc.comap (fun p ↦ (p.1, p.2.2)) (measurable_fst.prodMk measurable_snd.snd) :=
    fun _ ↦ rfl
  have hdec_toEDCode : ∀ {R' : ℝ} (d₀ : DCode 𝓧 𝓩 n R' Rc), d₀.toEDCode.dec = d₀.dec :=
    fun _ ↦ rfl
  let η₁ : Kernel ((((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n Rc))) (Fin k₁) :=
    c₀.toEDCode.enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let η₂ : Kernel ((((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n Rc)) × Fin k₂)
      (Fin n → 𝓧) :=
    (castRateDCode hR₁ hle c₀).toEDCode.dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have henc_eq : ((castRateDCode hR₁ hle c₀).toEDCode.enc.comap (fun p ↦ (p.1.1, p.1.2, p.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))) =
      η₁.map emb := by
    ext p s hs
    rw [Kernel.comap_apply, Kernel.map_apply _ Measurable.of_discrete, Kernel.comap_apply,
      henc_toEDCode, Kernel.comap_apply]
    dsimp only [castRateDCode, η₁]
    rw [Kernel.map_apply _ Measurable.of_discrete, henc_toEDCode, Kernel.comap_apply]
  have hcomap_η₂ : η₂.comap φ₁ hφ₁ =
      c₀.toEDCode.dec.comap (fun q ↦ (q.1.1.2, q.1.2, q.2))
        (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)) := by
    ext q s hs
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply,
      hdec_toEDCode, hdec_toEDCode]
    dsimp only [castRateDCode]
    rw [Kernel.comap_apply]
    exact congrArg (fun m ↦ (c₀.dec (q.1.1.2, q.1.2, m)) s) (hproj_emb q.2)
  have hμ_map : (((srcProdLaw pXZ n).prod (uniformFinMeasure (msgCard n Rc))) ⊗ₘ
      (η₁.map emb)) =
      (((srcProdLaw pXZ n).prod (uniformFinMeasure (msgCard n Rc))) ⊗ₘ η₁).map φ₁ := by
    ext s hs
    rw [Measure.map_apply hφ₁ hs, Measure.compProd_apply hs, Measure.compProd_apply (hφ₁ hs)]
    refine lintegral_congr fun a ↦ ?_
    rw [Kernel.map_apply _ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurable_prodMk_left hs)]
    rfl
  have hd1 : dCodeLaw pXZ (castRateDCode hR₁ hle c₀) =
      ((((srcProdLaw pXZ n).prod (uniformFinMeasure (msgCard n Rc))) ⊗ₘ η₁).map φ₁) ⊗ₘ η₂ := by
    rw [dCodeLaw_def, edCodeLaw_def, codeJointLaw_def, henc_eq, hμ_map]
  have hd2 : dCodeLaw pXZ (castRateDCode hR₁ hle c₀) =
      (dCodeLaw pXZ c₀).map (Prod.map φ₁ id) := by
    symm
    rw [dCodeLaw_def, edCodeLaw_def, codeJointLaw_def, ← hcomap_η₂,
      map_prodMap_compProd_comap_id, ← hd1]
  rw [hd2, Measure.map_map (measurable_codeX.prodMk measurable_codeY) (hφ₁.prodMap measurable_id)]
  refine Measure.map_congr (.of_forall fun ω ↦ ?_)
  simp [φ₁, codeX_apply, codeY_apply]

private lemma dCodeLaw_castRateDCode_map_Y {𝓧 𝓩 : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ] {n : ℕ} {R₁ R₂ Rc : ℝ}
    (hR₁ : 0 ≤ R₁) (hRc : 0 ≤ Rc) (hle : R₁ ≤ R₂) (c₀ : DCode 𝓧 𝓩 n R₁ Rc) :
    (dCodeLaw pXZ (castRateDCode hR₁ hle c₀)).map codeY = (dCodeLaw pXZ c₀).map codeY := by
  have h1 : (dCodeLaw pXZ (castRateDCode hR₁ hle c₀)).map codeY =
      ((dCodeLaw pXZ (castRateDCode hR₁ hle c₀)).map fun ω ↦ (codeX ω, codeY ω)).map
        Prod.snd := by
    rw [Measure.map_map measurable_snd (measurable_codeX.prodMk measurable_codeY)]; rfl
  have h2 : (dCodeLaw pXZ c₀).map codeY =
      ((dCodeLaw pXZ c₀).map fun ω ↦ (codeX ω, codeY ω)).map Prod.snd := by
    rw [Measure.map_map measurable_snd (measurable_codeX.prodMk measurable_codeY)]; rfl
  rw [h1, dCodeLaw_castRateDCode_map_XY pXZ hR₁ hRc hle c₀, ← h2]

private lemma exists_good_dCode_of_eps {𝓧 𝓩 𝒱 : Type*}
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱]
    {pXZ : Measure (𝓧 × 𝓩)} {p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)} [IsProbabilityMeasure p]
    (hp : InSingleLetterDomainD pXZ 𝒱 p)
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) {R Rc Δ ε : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hR_mi : have : Nonempty 𝒱 := ⟨(nonempty_of_isProbabilityMeasure p).some.2.2.1⟩
      condMutualInfoRV slX slV slZ p ≤ ENNReal.ofReal (R * Real.log 2))
    (hRc_mi : mutualInfoRV slY slV p ≤
      ENNReal.ofReal ((R + Rc) * Real.log 2) + mutualInfoRV slZ slV p)
    (hΔ_le : ∫⁻ q, ENNReal.ofReal (d (slX q) (slY q)) ∂p ≤ ENNReal.ofReal Δ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (c : DCode 𝓧 𝓩 n (R + ε) Rc)
        (Q : Measure ((Fin n → 𝓧) × (Fin n → 𝓧))),
        IsProbabilityMeasure Q ∧
        ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂Q ≤ ENNReal.ofReal (Δ + ε / 2) ∧
        probTvDist ((dCodeLaw pXZ c).map fun ω ↦ (codeX ω, codeY ω)) Q ≤ ε ∧
        probTvDist ((dCodeLaw pXZ c).map codeY) (Measure.pi fun _ : Fin n ↦ pXZ.fst) ≤ 2 * ε := by
  have hpXZ : IsProbabilityMeasure pXZ := by rw [← hp.map_XZ]; infer_instance
  obtain ⟨N₀, hN₀⟩ := exists_good_codebook hp hd hR hRc hΔ (half_pos hε) hR_mi hRc_mi hΔ_le
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨cb, decM', hdec, hdist, hy_tv, hjxz_tv, herr⟩ := hN₀ n hn
  let R' := virtualRate p (ε / 2)
  have hR' : 0 ≤ R' := virtualRate_nonneg p (ε / 2)
  have := neZero_msgCard n (add_nonneg hR (half_pos hε).le)
  have := neZero_msgCard n hR'
  have := neZero_msgCard n hRc
  have hQ1 : IsProbabilityMeasure (q1Law p n cb decM') :=
    isProbabilityMeasure_q1Law p n cb decM' hdec
  have hQ2 : IsProbabilityMeasure (q2Law p n cb decM') :=
    isProbabilityMeasure_q2Law p n cb decM' hdec
  let c₀ : DCode 𝓧 𝓩 n (R + ε / 2) Rc :=
    inducedDCode p n hR hRc hR' (half_pos hε) cb decM' hdec
  let c : DCode 𝓧 𝓩 n (R + ε) Rc :=
    castRateDCode (add_nonneg hR (half_pos hε).le) (by linarith) c₀
  let Q : Measure ((Fin n → 𝓧) × (Fin n → 𝓧)) :=
    (q1Law p n cb decM').map fun ω ↦ (q1X ω, q1Y ω)
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (measurable_q1X.prodMk measurable_q1Y) .univ, preimage_univ,
      measure_univ]⟩
  have htv_p1_q1 : probTvDist ((dCodeLaw pXZ c₀).map fun ω ↦ (codeX ω, codeY ω)) Q ≤ ε := by
    let projXY : Fin (msgCard n R') × Fin (msgCard n (R + ε / 2)) × Fin (msgCard n Rc) ×
        (Fin n → 𝓧) × (Fin n → 𝓩) × (Fin n → 𝓧) → (Fin n → 𝓧) × (Fin n → 𝓧) :=
      fun q ↦ (q.2.2.2.1, q.2.2.2.2.2)
    have htv12 : probTvDist Q ((q2Law p n cb decM').map fun ω ↦ (q1X ω, q1Y ω)) ≤ ε / 2 := by
      have hp1 : ((q1Law p n cb decM').map fun ω ↦
          (q1M' ω, q1M ω, q1J ω, q1X ω, q1Z ω, q1Y ω)).map projXY = Q := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      have hp2 : ((q2Law p n cb decM').map fun ω ↦
          (q1M'Hat ω, q1M ω, q1J ω, q1X ω, q1Z ω, q1Y ω)).map projXY =
          (q2Law p n cb decM').map fun ω ↦ (q1X ω, q1Y ω) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [← hp1, ← hp2]
      exact (probTvDist_map_le (by fun_prop : Measurable projXY) _ _).trans
        ((probTvDist_q1Law_q2Law_le p n cb decM' hdec).trans herr)
    have htv_p1_q2 :=
      (probTvDist_dCodeLaw_q2Law_XY_le pXZ p n hR hRc hR' (half_pos hε) cb decM' hdec).trans
        hjxz_tv
    have htri := probTvDist_triangle
      ((dCodeLaw pXZ c₀).map fun ω ↦ (codeX ω, codeY ω))
      ((q2Law p n cb decM').map fun ω ↦ (q1X ω, q1Y ω)) Q
    rw [probTvDist_comm] at htv12
    linarith
  refine ⟨c, Q, hQ_prob, ?_, ?_, ?_⟩
  · have hm : Measurable fun xy : (Fin n → 𝓧) × (Fin n → 𝓧) ↦
        ENNReal.ofReal (seqDistortion d n xy.1 xy.2) :=
      (measurable_seqDistortion hd n).ennreal_ofReal
    rw [lintegral_map hm (measurable_q1X.prodMk measurable_q1Y)]
    exact hdist
  · rw [dCodeLaw_castRateDCode_map_XY pXZ _ hRc]
    exact htv_p1_q1
  · have htv_Y : probTvDist ((dCodeLaw pXZ c₀).map codeY) ((q1Law p n cb decM').map q1Y) ≤ ε := by
      have h1 : ((dCodeLaw pXZ c₀).map fun ω ↦ (codeX ω, codeY ω)).snd =
          (dCodeLaw pXZ c₀).map codeY := by
        rw [Measure.snd, Measure.map_map measurable_snd (measurable_codeX.prodMk measurable_codeY)]
        rfl
      have h2 : Q.snd = (q1Law p n cb decM').map q1Y := by
        rw [Measure.snd, Measure.map_map measurable_snd (measurable_q1X.prodMk measurable_q1Y)]; rfl
      rw [← h1, ← h2, ← Measure.fst_map_swap, ← Measure.fst_map_swap]
      exact (lemma_TV_joint_to_TV_marginal _ _).trans
        ((probTvDist_map_le measurable_swap _ _).trans htv_p1_q1)
    have htri := probTvDist_triangle
      ((dCodeLaw pXZ c₀).map codeY) ((q1Law p n cb decM').map q1Y)
      (Measure.pi fun _ : Fin n ↦ pXZ.fst)
    rw [dCodeLaw_castRateDCode_map_Y pXZ _ hRc]
    linarith

private def dummyDCode (𝓧 𝓩 : Type*) [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (x₀ : 𝓧) (n : ℕ) {R Rc : ℝ} (hR : 0 ≤ R) (_hRc : 0 ≤ Rc) : DCode 𝓧 𝓩 n R Rc where
  enc := Kernel.const _ (Measure.dirac ⟨0, pos_msgCard n hR⟩)
  dec := Kernel.const _ (Measure.dirac fun _ ↦ x₀)
  isMarkov_enc := inferInstance
  isMarkov_dec := inferInstance

private lemma diagThreshold_strictMono (N₀ : ℕ → ℕ) :
    StrictMono (Nat.rec (N₀ 0) (fun k prev ↦ max (prev + 1) (N₀ (k + 1)))) :=
  strictMono_nat_of_lt_succ fun k ↦ by dsimp only; omega

private lemma diagThreshold_ge (N₀ : ℕ → ℕ) (k : ℕ) :
    N₀ k ≤ Nat.rec (N₀ 0) (fun j prev ↦ max (prev + 1) (N₀ (j + 1))) k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

/-- **Single-letter achievability inclusion for finite common randomness**
(`P_1_near_perfect_realism.tex:28-32`): under uniform integrability of `(d, p_X)` on Polish
alphabets, $\mathcal{S}_D(p_{X,Z}, d) \subseteq \overline{\mathcal{A}_{D,\mathrm{perf}}(p_{X,Z},
d)}$.
-/
theorem singleLetterRegionD_subset_closure_achievableSetDPerfect {𝓧 𝓩 : Type u}
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] [PolishSpace 𝓧]
    [TopologicalSpace 𝓩] [MeasurableSpace 𝓩] [BorelSpace 𝓩] [PolishSpace 𝓩]
    (pXZ : Measure (𝓧 × 𝓩)) [IsProbabilityMeasure pXZ]
    {d : 𝓧 → 𝓧 → ℝ} (hd : IsDistortionMeasure d) (hui : IsUniformlyIntegrable d pXZ.fst) :
    singleLetterRegionD pXZ d ⊆ closure (achievableSetDPerfect pXZ d) := by
  classical
  rintro ⟨R, Rc, Δ⟩ hmem
  rw [mem_singleLetterRegionD_iff] at hmem
  rcases hmem with ⟨hR, hRc, hΔ, 𝒱, _, _, _, _, p, hp, hR_mi, hRc_mi, hΔ_le⟩
  have hx₀ : 𝓧 := (nonempty_of_isProbabilityMeasure pXZ).some.1
  have hz₀ : 𝓩 := (nonempty_of_isProbabilityMeasure pXZ).some.2
  have : Nonempty 𝓧 := ⟨hx₀⟩
  have : Nonempty 𝓩 := ⟨hz₀⟩
  have hshifted : ∀ δ : ℝ, 0 < δ → (R + δ, Rc, Δ + δ) ∈ achievableSetDPerfect pXZ d := by
    intro δ hδ
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hδ
    let eps : ℕ → ℝ := fun k ↦ 1 / ((k + k₀ + 1 : ℕ) : ℝ)
    have heps_pos : ∀ k, 0 < eps k := fun k ↦ by positivity
    have heps_le : ∀ k, eps k ≤ δ := fun k ↦ by
      have h1 : (k₀ : ℝ) + 1 ≤ ((k + k₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact (one_div_le_one_div_of_le (by positivity) h1).trans hk₀.le
    have heps_ten : Tendsto eps atTop (𝓝 0) := by
      have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hshift : Tendsto (fun k : ℕ ↦ k + k₀) atTop atTop :=
        Filter.tendsto_add_atTop_nat k₀
      refine (hsub.comp hshift).congr fun k ↦ ?_
      simp [eps, Nat.cast_add, add_assoc]
    have hstep : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ (c : DCode 𝓧 𝓩 n (R + eps k) Rc)
          (Q : Measure ((Fin n → 𝓧) × (Fin n → 𝓧))),
          IsProbabilityMeasure Q ∧
          ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂Q ≤
            ENNReal.ofReal (Δ + eps k / 2) ∧
          probTvDist ((dCodeLaw pXZ c).map fun ω ↦ (codeX ω, codeY ω)) Q ≤ eps k ∧
          probTvDist ((dCodeLaw pXZ c).map codeY) (Measure.pi fun _ : Fin n ↦ pXZ.fst) ≤
            2 * eps k := by
      intro k
      have := hp.isProbabilityMeasure
      exact exists_good_dCode_of_eps hp hd hR hRc hΔ (heps_pos k) hR_mi hRc_mi hΔ_le
    choose N₀ hN₀ using hstep
    let M : ℕ → ℕ := Nat.rec (N₀ 0) (fun k prev ↦ max (prev + 1) (N₀ (k + 1)))
    have hM_smono : StrictMono M := diagThreshold_strictMono N₀
    have hM_ge_id : ∀ k, k ≤ M k := hM_smono.id_le
    have hM_ge_N₀ : ∀ k, N₀ k ≤ M k := diagThreshold_ge N₀
    let kOf : ℕ → ℕ := fun n ↦
      (@Finset.filter ℕ (fun k ↦ M k ≤ n) (fun k ↦ Nat.decLe (M k) n)
        (Finset.range (n + 1))).sup id
    have hkOf_le : ∀ n, M 0 ≤ n → M (kOf n) ≤ n := by
      intro n hn
      let S :=
        @Finset.filter ℕ (fun k ↦ M k ≤ n) (fun k ↦ Nat.decLe (M k) n) (Finset.range (n + 1))
      have h0 : 0 ∈ S :=
        (@Finset.mem_filter ℕ (fun k ↦ M k ≤ n) (fun k ↦ Nat.decLe (M k) n)
          (Finset.range (n + 1)) 0).mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩
      obtain ⟨k_max, hk_max_mem, hk_max_eq⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
      change M (S.sup id) ≤ n
      rw [hk_max_eq]
      exact ((@Finset.mem_filter ℕ (fun k ↦ M k ≤ n) (fun k ↦ Nat.decLe (M k) n)
        (Finset.range (n + 1)) k_max).mp hk_max_mem).2
    have hkOf_ten : Tendsto kOf atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      refine ⟨M K, fun n hn ↦ ?_⟩
      have hK_mem : K ∈
          @Finset.filter ℕ (fun k ↦ M k ≤ n) (fun k ↦ Nat.decLe (M k) n)
            (Finset.range (n + 1)) :=
        (@Finset.mem_filter ℕ (fun k ↦ M k ≤ n) (fun k ↦ Nat.decLe (M k) n)
          (Finset.range (n + 1)) K).mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hM_ge_id K).trans hn)), hn⟩
      exact Finset.le_sup (f := id) hK_mem
    have hchoice : ∀ n : ℕ, ∃ (c : DCode 𝓧 𝓩 n (R + δ) Rc)
        (Q : Measure ((Fin n → 𝓧) × (Fin n → 𝓧))),
        IsProbabilityMeasure Q ∧
        (M 0 ≤ n →
          ∫⁻ q, ENNReal.ofReal (seqDistortion d n q.1 q.2) ∂Q ≤
            ENNReal.ofReal (Δ + eps (kOf n) / 2) ∧
          probTvDist ((dCodeLaw pXZ c).map fun ω ↦ (codeX ω, codeY ω)) Q ≤ eps (kOf n) ∧
          probTvDist ((dCodeLaw pXZ c).map codeY) (Measure.pi fun _ : Fin n ↦ pXZ.fst) ≤
            2 * eps (kOf n)) := by
      intro n
      cases hdecM : Nat.decLe (M 0) n with
      | isFalse hn_M =>
        refine ⟨dummyDCode 𝓧 𝓩 hx₀ n (add_nonneg hR hδ.le) hRc,
          (Measure.pi fun _ : Fin n ↦ pXZ.fst).prod (Measure.pi fun _ : Fin n ↦ pXZ.fst),
          inferInstance, fun h ↦ absurd h hn_M⟩
      | isTrue hn_M =>
        obtain ⟨c₀, Q, hQ, hdist_n, htv1_n, htv2_n⟩ :=
          hN₀ (kOf n) n ((hM_ge_N₀ (kOf n)).trans (hkOf_le n hn_M))
        refine ⟨castRateDCode (add_nonneg hR (heps_pos (kOf n)).le)
          (by linarith [heps_le (kOf n)]) c₀, Q, hQ, fun _ ↦ ⟨hdist_n, ?_, ?_⟩⟩
        · rwa [dCodeLaw_castRateDCode_map_XY pXZ _ hRc]
        · rwa [dCodeLaw_castRateDCode_map_Y pXZ _ hRc]
    choose c Q hQ hbounds using hchoice
    refine mem_achievableSetDPerfect_iff.mpr
      (remark_existence_of_prop_to_perfect_realism_dCode pXZ d hd hui
        (add_nonneg hR hδ.le) hRc (add_nonneg hΔ hδ.le) c Q ?_ ?_ ?_)
    · refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Filter.eventually_ge_atTop (M 0)] with n hn
      exact (hbounds n hn).1.trans (ENNReal.ofReal_le_ofReal (by linarith [heps_le (kOf n)]))
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (heps_ten.comp hkOf_ten) (.of_forall fun _ ↦ probTvDist_nonneg _ _) ?_
      filter_upwards [Filter.eventually_ge_atTop (M 0)] with n hn
      exact (hbounds n hn).2.1
    · have h2eps : Tendsto (fun n ↦ 2 * eps (kOf n)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (heps_ten.comp hkOf_ten)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2eps
        (.of_forall fun _ ↦ probTvDist_nonneg _ _) ?_
      filter_upwards [Filter.eventually_ge_atTop (M 0)] with n hn
      exact (hbounds n hn).2.2
  rw [Metric.mem_closure_iff]
  intro η hη
  refine ⟨(R + η / 2, Rc, Δ + η / 2), hshifted (η / 2) (half_pos hη), ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [dist_self, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hη),
    max_lt_iff]
  refine ⟨by linarith, ⟨by linarith, by linarith⟩⟩

end FixedEpsilonAndDiagonalization

end Papers.arxiv_2305_13116
