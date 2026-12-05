module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.PrivateChainAndStarLDP

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Private 1-Bit Local Differential Privacy Star Entropy Estimation and Errata Witnesses

Formalization of the sequentially interactive $1$-bit $\alpha$-locally differentially private
Shannon entropy estimation protocol for star-structured distributions from Section 5.4 and
Appendix D of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed (*Private and
Communication-Efficient Algorithms for Entropy Estimation*, `arXiv:2305.07751v1`), together with
joint intended-domain non-vacuity witnesses and formal Lean counterexamples for the source
discrepancies in Algorithms `\ref{alg:ternary}`, `\ref{alg:markov_chain}`, and `\ref{alg:star}`.

## Main declarations

- **Private star entropy estimator (repaired Algorithm `\ref{alg:star}` & Theorem
  `\ref{thm:star}`)**:
  `Papers.arxiv_2305_07751.starCenterBatchSamples`,
  `Papers.arxiv_2305_07751.privateStarEst`,
  `Papers.arxiv_2305_07751.privateStarMeasure`,
  `Papers.arxiv_2305_07751.privateStarTranscriptChannel`,
  `Papers.arxiv_2305_07751.PrivateStarUserAdj`,
  `Papers.arxiv_2305_07751.privateStar_isPureDP`,
  `Papers.arxiv_2305_07751.privateStar_guarantee_of_margin`,
  `Papers.arxiv_2305_07751.privateStar_guarantee`,
  `Papers.arxiv_2305_07751.privateStarTotalSamples`,
  `Papers.arxiv_2305_07751.privateStar_totalSamples_le`,
  `Papers.arxiv_2305_07751.privateStar_totalSamples_bound`.
- **Non-vacuity witnesses & source discrepancy counterexamples**:
  `Papers.arxiv_2305_07751.chainWitnessDist`,
  `Papers.arxiv_2305_07751.isProbDist_chainWitnessDist`,
  `Papers.arxiv_2305_07751.isTreeStructured_chainWitnessDist`,
  `Papers.arxiv_2305_07751.chainWitnessDist_margin`,
  `Papers.arxiv_2305_07751.chainWitnessDist_privateChain_nonvacuous`,
  `Papers.arxiv_2305_07751.chainWitnessDist_privateStar_nonvacuous`,
  `Papers.arxiv_2305_07751.buggyTernaryMidpoint_counterexample`,
  `Papers.arxiv_2305_07751.buggyChainBaseOrder`,
  `Papers.arxiv_2305_07751.buggyChainBaseOrder_wrong_graph`,
  `Papers.arxiv_2305_07751.buggyStarStep_eps_tie`.

## Source correspondence

- Section 5.3 & Appendix C: see
  `Papers.arxiv_2305_07751.PrivateChainAndStarLDP`.
- Section 5.4 & Appendix D:
  `privateStarEst`, `privateStarMeasure`, `privateStar_isPureDP`, `privateStar_guarantee`,
  `privateStar_totalSamples_bound`.

## Formalization Notes

- In `arxiv.tex` (`v1`), Theorems `\ref{thm:markov_chain}` and `\ref{thm:star}` inherit the
  un-logged private entropy rate $O(1/\varepsilon^2)$ from Theorem `\ref{thm:privateshannon}`, and
  the final Chow–Liu step evaluates $2d - 1$ terms ($d$ marginals plus $d - 1$ edges) with
  unscaled accuracy $\varepsilon$ and confidence $\delta$. Rescaling the Chow–Liu inner accuracy
  to $\varepsilon / 2$, structure-recovery accuracy to $\gamma / 3$ (chains) and $\gamma / 5$
  (stars), and union-bound confidence parameters to $\delta / (3d)$, $\delta / (3d^2)$, and
  $\delta / (3d^3)$ yields $\ge 1 - \delta$ success probability with additive error
  $\le \varepsilon d$ and sample complexity
  $O(d \log d \cdot (\log(1/\varepsilon))^2 \log(d/\delta) / (\alpha^2 \varepsilon^2))$ for chains
  (`privateChain_totalSamples_bound`) and
  $O(d \cdot (\log(1/\varepsilon))^2 \log(d/\delta) / (\alpha^2 \varepsilon^2))$ for stars
  (`privateStar_totalSamples_bound`).
- See `buggyTernaryMidpoint_counterexample`, `buggyChainBaseOrder_wrong_graph`, and
  `buggyStarStep_eps_tie` for formal Lean counterexamples to the un-repaired subroutines in
  `arxiv.tex` (`v1`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Private Star Entropy Estimator (`alg:star`, `thm:star`) -/

section PrivateStarEstimation

private scoped instance measurableSingletonClass_pi_star {ι : Type*} [Finite ι] {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (ι → α) := by
  cases nonempty_fintype ι
  refine ⟨fun g ↦ ?_⟩
  have heq : ({g} : Set (ι → α)) = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' {g i} := by
    ext f; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton (g i))

/-- Per-batch sample count for star-center pair MI queries in `privateStarEst`. -/
def starCenterBatchSamples (d c : ℕ) (α γ δ : ℝ) : ℕ :=
  privateMISampleCountPerBatch c α (γ / 5) (δ / (3 * (d : ℝ) ^ 2))

private lemma starCenter_union_bound_aux {d c nStar : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α γ δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 5 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p)
    (hn : privateMISampleCountPerBatch c α (γ / 5) (δ / (3 * (d : ℝ) ^ 2)) ≤ nStar) :
    let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    1 - δ / 3 ≤ ((PMF.uniformFintype (Fin d)).toMeasure.prod
      (Measure.pi fun uv : Fin d × Fin d ↦
        rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2) nStar)).real
      {x : Fin d × (Fin d × Fin d → MITranscript c nStar) |
        ∀ uv : Fin d × Fin d,
          |rademacherMutualInfoEst c α nStar (x.2 uv) -
            (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
              (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal| ≤ γ / 5} := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd2_pos : (0 : ℝ) < 3 * (d : ℝ) ^ 2 := by positivity
  have hd1_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let μPairs := Measure.pi fun uv : Fin d × Fin d ↦
    rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2) nStar
  let GoodPairs : Set (Fin d × Fin d → MITranscript c nStar) :=
    {ω | ∀ uv : Fin d × Fin d,
      |rademacherMutualInfoEst c α nStar (ω uv) -
        (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
          (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal| ≤ γ / 5}
  have hsub : GoodPairsᶜ = ⋃ uv : Fin d × Fin d,
      {ω | γ / 5 < |rademacherMutualInfoEst c α nStar (ω uv) -
        (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
          (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal|} := by
    ext ω
    simp only [GoodPairs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion]
  have hcoord : ∀ uv : Fin d × Fin d,
      μPairs.real {ω | γ / 5 <
        |rademacherMutualInfoEst c α nStar (ω uv) -
          (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
            (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal|} ≤
        δ / (3 * (d : ℝ) ^ 2) := fun uv ↦ by
    have hmp := measurePreserving_eval (fun uv' : Fin d × Fin d ↦
      rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv'.1 uv'.2) nStar) uv
    have hpre : {ω : Fin d × Fin d → MITranscript c nStar | γ / 5 <
        |rademacherMutualInfoEst c α nStar (ω uv) -
          (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
            (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal|} =
        (Function.eval uv) ⁻¹' {x | γ / 5 <
          |rademacherMutualInfoEst c α nStar x -
            (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
              (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal|} := by
      ext ω; rfl
    rw [hpre, hmp.measureReal_preimage (measurableSet_of_countable_cs _).nullMeasurableSet,
      show {x | γ / 5 < |rademacherMutualInfoEst c α nStar x -
        (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
          (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal|} =
        {x | |rademacherMutualInfoEst c α nStar x -
          (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
            (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal| ≤ γ / 5}ᶜ from by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le],
      measureReal_compl (measurableSet_of_countable_cs _), probReal_univ]
    have hg : 1 - δ / (3 * (d : ℝ) ^ 2) ≤
        (rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2) nStar).real
          {x | |rademacherMutualInfoEst c α nStar x -
            (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
              (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal| ≤ γ / 5} := by
      rw [← finiteMutualInfo_csPairMarginalFin hp uv.1 uv.2]
      exact privateMutualInfo_guarantee_of_le hc hα₀ hα₁ (by positivity) (by linarith)
        (div_pos hδ₀ hd2_pos) ((div_lt_one hd2_pos).mpr (by nlinarith))
        (isProbDist_csPairMarginalFin hp uv.1 uv.2) hn
    linarith
  have hunion : μPairs.real GoodPairsᶜ ≤ δ / 3 := by
    rw [hsub]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ uv : Fin d × Fin d, μPairs.real _
        ≤ ∑ _ : Fin d × Fin d, (δ / (3 * (d : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun uv _ ↦ hcoord uv
      _ = ((d * d : ℕ) : ℝ) * (δ / (3 * (d : ℝ) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
      _ = δ / 3 := by push_cast; field_simp [hd_pos.ne']
  have hPairs : 1 - δ / 3 ≤ μPairs.real GoodPairs := by
    have hc := measureReal_compl (μ := μPairs) (measurableSet_of_countable_cs GoodPairs)
    rw [probReal_univ] at hc
    linarith
  have hprod_eq : {x : Fin d × (Fin d × Fin d → MITranscript c nStar) |
      ∀ uv : Fin d × Fin d,
        |rademacherMutualInfoEst c α nStar (x.2 uv) -
          (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
            (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal| ≤ γ / 5} =
      Set.univ ×ˢ GoodPairs := by
    ext ⟨i₀, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, GoodPairs]
  rw [hprod_eq, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
    ← Measure.real_def, probReal_univ, one_mul]
  exact hPairs

private lemma star_edge_sum_eq {d : ℕ} {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : (Fin d → α) → ℝ} (hp : IsProbDist p)
    {T : SimpleGraph (Fin d)} {cStar : Fin d} (hStar : IsStarGraph T cStar) (root : Fin d) :
    (∑ v ∈ Finset.univ.erase cStar,
        (mutualInfoRV (fun x : Fin d → α ↦ x v)
          (fun x : Fin d → α ↦ x cStar) hp.toPMF.toMeasure).toReal) =
      ∑ v ∈ Finset.univ.erase root,
        (mutualInfoRV (fun x : Fin d → α ↦ x v)
          (fun x : Fin d → α ↦ x (hStar.isTree.treeParent root v)) hp.toPMF.toMeasure).toReal := by
  classical
  let P := hp.toPMF.toMeasure
  let mi : Sym2 (Fin d) → ℝ := Sym2.lift
    ⟨fun u v ↦ (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v) P).toReal,
     fun u v ↦ congrArg ENNReal.toReal
       (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)⟩
  have hmi_mk : ∀ u v : Fin d, mi s(u, v) =
      (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v) P).toReal := fun _ _ ↦ rfl
  have h1 : (∑ v ∈ Finset.univ.erase cStar,
      (mutualInfoRV (fun x : Fin d → α ↦ x v) (fun x : Fin d → α ↦ x cStar) P).toReal) =
      ∑ e ∈ T.edgeFinset, mi e := by
    let f : Fin d → Sym2 (Fin d) := fun v ↦ s(v, cStar)
    have hf_mem : ∀ v ∈ Finset.univ.erase cStar, f v ∈ T.edgeFinset := fun v hv ↦ by
      rw [mem_edgeFinset]
      exact (hStar v cStar).mpr (Or.inr ⟨rfl, (Finset.mem_erase.mp hv).1⟩)
    have hf_inj : ∀ u ∈ Finset.univ.erase cStar, ∀ v ∈ Finset.univ.erase cStar,
        f u = f v → u = v := fun u hu v hv huv ↦ by
      rcases Sym2.eq_iff.mp huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd rfl (Finset.mem_erase.mp hu).1
    have hf_surj : ∀ e ∈ T.edgeFinset, ∃ v, ∃ (_ : v ∈ Finset.univ.erase cStar), f v = e :=
      fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, hStar a b] at he
          rcases he with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
          · exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩, Sym2.eq_swap⟩
          · exact ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩
    exact Finset.sum_bij (fun v _ ↦ f v) hf_mem hf_inj hf_surj
      fun v _ ↦ (hmi_mk v cStar).symm
  have h2 : (∑ v ∈ Finset.univ.erase root,
      (mutualInfoRV (fun x : Fin d → α ↦ x v)
        (fun x : Fin d → α ↦ x (hStar.isTree.treeParent root v)) P).toReal) =
      ∑ e ∈ T.edgeFinset, mi e := by
    let g : Fin d → Sym2 (Fin d) := fun v ↦ s(v, hStar.isTree.treeParent root v)
    have hg_mem : ∀ v ∈ Finset.univ.erase root, g v ∈ T.edgeFinset := fun v hv ↦ by
      rw [mem_edgeFinset]
      exact (hStar.isTree.isChild_treeParent (Finset.mem_erase.mp hv).1).adj.symm
    have hg_inj : ∀ u ∈ Finset.univ.erase root, ∀ v ∈ Finset.univ.erase root,
        g u = g v → u = v := fun u hu v hv huv ↦ by
      have hur := (Finset.mem_erase.mp hu).1
      have hvr := (Finset.mem_erase.mp hv).1
      rcases Sym2.eq_iff.mp huv with ⟨rfl, _⟩ | ⟨huv1, huv2⟩
      · rfl
      · have hlu := hStar.isTree.vertexLength_treeParent_add_one hur
        have hlv := hStar.isTree.vertexLength_treeParent_add_one hvr
        rw [← huv1, ← huv2] at hlv
        omega
    have hg_surj : ∀ e ∈ T.edgeFinset, ∃ v, ∃ (_ : v ∈ Finset.univ.erase root), g v = e :=
      fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          rcases (hStar.isTree.adj_iff_isChild_or_isChild (o := root)).mp
              (T.mem_edgeFinset.mp he) with hab | hba
          · exact ⟨b, Finset.mem_erase.mpr ⟨hab.ne_root, Finset.mem_univ _⟩, by
              dsimp [g]; rw [hStar.isTree.isAncestor_treeParent_of_isChild hab]; exact Sym2.eq_swap⟩
          · exact ⟨a, Finset.mem_erase.mpr ⟨hba.ne_root, Finset.mem_univ _⟩,
              by dsimp [g]; rw [hStar.isTree.isAncestor_treeParent_of_isChild hba]⟩
    exact Finset.sum_bij (fun v _ ↦ g v) hg_mem hg_inj hg_surj
      fun v _ ↦ (hmi_mk v (hStar.isTree.treeParent root v)).symm
  exact h1.trans h2.symm

/-- **Private star entropy estimator** (repaired Algorithm `\ref{alg:star}`): starting from random
vertex `i₀ : Fin d`, recovers the star center `cHat = repairedStarCenter starMIEst i₀` and
evaluates the Chow–Liu formula over all leaves `v ≠ cHat`. -/
def privateStarEst (d c : ℕ) (α γ ε δ : ℝ)
    (z : ((Fin d × (Fin d × Fin d → MITranscript c (starCenterBatchSamples d c α γ δ))) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → RademacherObs c))) ×
      (Fin d × Fin d → MITranscript c (treeEdgeBatchSamples d c α ε δ))) : ℝ :=
  let nStar := starCenterBatchSamples d c α γ δ
  let nMarg := treeMargBatchSamples d c α ε δ
  let nEdge := treeEdgeBatchSamples d c α ε δ
  let starMIEst : Fin d → Fin d → ℝ :=
    fun u v ↦ rademacherMutualInfoEst c α nStar (z.1.1.2 (u, v))
  let cHat := repairedStarCenter starMIEst z.1.1.1
  let sHat := ∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)
  let wHat := ∑ v ∈ Finset.univ.erase cHat, rademacherMutualInfoEst c α nEdge (z.2 (v, cHat))
  sHat - wHat

/-- Joint probability measure over initial vertex selection and all private 1-bit $\alpha$-LDP
transcript batches of `privateStarEst`. -/
def privateStarMeasure {d c : ℕ} [NeZero d] (α γ ε δ : ℝ) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) :=
  (((PMF.uniformFintype (Fin d)).toMeasure.prod
      (Measure.pi fun uv : Fin d × Fin d ↦
        rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2)
          (starCenterBatchSamples d c α γ δ))).prod
    (Measure.pi fun v : Fin d ↦
      rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v)
        (treeMargBatchSamples d c α ε δ))).prod
    (Measure.pi fun uv : Fin d × Fin d ↦
      rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2)
        (treeEdgeBatchSamples d c α ε δ))

instance privateStarMeasure_isProbabilityMeasure {d c : ℕ} [NeZero d] (α γ ε δ : ℝ)
    {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (privateStarMeasure α γ ε δ hp) := by
  dsimp only [privateStarMeasure]; infer_instance

/-- Full user-level transcript channel of `privateStarEst` across all star-recovery, marginal,
and Chow–Liu edge batches, where every user transmits a single bit (`HasCommBits (Y := Bool) 1`). -/
def privateStarTranscriptChannel (d c : ℕ) (α γ ε δ : ℝ)
    (S : ((Fin d × Fin d →
        (Fin (starCenterBatchSamples d c α γ δ) → Fin c) ×
        (Fin (starCenterBatchSamples d c α γ δ) → Fin c) ×
        (Fin (starCenterBatchSamples d c α γ δ) → Fin (c * c))) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → Fin c))) ×
      (Fin d × Fin d →
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin (c * c))))
    (T : ((Fin d × Fin d → MITranscript c (starCenterBatchSamples d c α γ δ)) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → RademacherObs c))) ×
      (Fin d × Fin d → MITranscript c (treeEdgeBatchSamples d c α ε δ))) : ℝ :=
  ((∏ uv : Fin d × Fin d,
      rademacherMultiBatchChannel 3 ![c, c, c * c] α
        (starCenterBatchSamples d c α γ δ)
        (vec3 (S.1.1 uv).1 (S.1.1 uv).2.1 (S.1.1 uv).2.2)
        (vec3 (T.1.1 uv).1 (T.1.1 uv).2.1 (T.1.1 uv).2.2)) *
    (∏ v : Fin d,
      rademacherProdChannel c α (treeMargBatchSamples d c α ε δ) (S.1.2 v) (T.1.2 v))) *
    (∏ uv : Fin d × Fin d,
      rademacherMultiBatchChannel 3 ![c, c, c * c] α
        (treeEdgeBatchSamples d c α ε δ)
        (vec3 (S.2 uv).1 (S.2 uv).2.1 (S.2 uv).2.2)
        (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2))

/-- Single-user replacement adjacency across all user batches of `privateStarTranscriptChannel`. -/
def PrivateStarUserAdj (d c : ℕ) (α γ ε δ : ℝ)
    (S S' : ((Fin d × Fin d →
        (Fin (starCenterBatchSamples d c α γ δ) → Fin c) ×
        (Fin (starCenterBatchSamples d c α γ δ) → Fin c) ×
        (Fin (starCenterBatchSamples d c α γ δ) → Fin (c * c))) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → Fin c))) ×
      (Fin d × Fin d →
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin (c * c)))) : Prop :=
  (S.1.2 = S'.1.2 ∧ S.2 = S'.2 ∧ ∃ uv₀ : Fin d × Fin d,
    (∀ uv, uv ≠ uv₀ → S.1.1 uv = S'.1.1 uv) ∧
      MultiBatchAdjacent ![c, c, c * c] (starCenterBatchSamples d c α γ δ)
        (vec3 (S.1.1 uv₀).1 (S.1.1 uv₀).2.1 (S.1.1 uv₀).2.2)
        (vec3 (S'.1.1 uv₀).1 (S'.1.1 uv₀).2.1 (S'.1.1 uv₀).2.2)) ∨
  (S.1.1 = S'.1.1 ∧ S.2 = S'.2 ∧ ∃ v₀ : Fin d,
    (∀ v, v ≠ v₀ → S.1.2 v = S'.1.2 v) ∧ AdjacentDatasets (S.1.2 v₀) (S'.1.2 v₀)) ∨
  (S.1 = S'.1 ∧ ∃ uv₀ : Fin d × Fin d,
    (∀ uv, uv ≠ uv₀ → S.2 uv = S'.2 uv) ∧
      MultiBatchAdjacent ![c, c, c * c] (treeEdgeBatchSamples d c α ε δ)
        (vec3 (S.2 uv₀).1 (S.2 uv₀).2.1 (S.2 uv₀).2.2)
        (vec3 (S'.2 uv₀).1 (S'.2 uv₀).2.1 (S'.2 uv₀).2.2))

/-- **Pure $\alpha$-local differential privacy of `privateStarEst`**: uses $1$-bit communication per
user (`HasCommBits (Y := Bool) 1`) and satisfies pure $\alpha$-DP under single-user replacement. -/
theorem privateStar_isPureDP (d c : ℕ) {α : ℝ} (hα : 0 ≤ α) (γ ε δ : ℝ) :
    HasCommBits (Y := Bool) 1 ∧
    IsPureDP (PrivateStarUserAdj d c α γ ε δ) (privateStarTranscriptChannel d c α γ ε δ) α := by
  let nS := starCenterBatchSamples d c α γ δ
  let nM := treeMargBatchSamples d c α ε δ
  let nE := treeEdgeBatchSamples d c α ε δ
  have hKS := rademacherMultiBatchChannel_isDiscreteMarkovKernel 3 ![c, c, c * c] α nS
  have hKM := rademacherProdChannel_isDiscreteMarkovKernel c α nM
  have hKE := rademacherMultiBatchChannel_isDiscreteMarkovKernel 3 ![c, c, c * c] α nE
  have hDPS := rademacherMultiBatchChannel_isPureDP 3 ![c, c, c * c] hα nS
  have hDPM := rademacherProdChannel_isPureDP c hα nM
  have hDPE := rademacherMultiBatchChannel_isPureDP 3 ![c, c, c * c] hα nE
  refine ⟨hasCommBits_bool, ?_⟩
  rw [isPureDP_iff_pointwise]
  rintro S S' (⟨h12, h2, uv₀, hrest, hadj⟩ | ⟨h11, h2, v₀, hrest, hadj⟩ | ⟨h1, uv₀, hrest, hadj⟩) T
  · simp_rw [privateStarTranscriptChannel, h12, h2]
    have hM_nn : 0 ≤ ∏ v : Fin d, rademacherProdChannel c α nM (S'.1.2 v) (T.1.2 v) :=
      Finset.prod_nonneg fun v _ ↦ hKM.nonneg _ _
    have hE_nn : 0 ≤ ∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
        (vec3 (S'.2 uv).1 (S'.2 uv).2.1 (S'.2 uv).2.2)
        (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2) :=
      Finset.prod_nonneg fun uv _ ↦ hKE.nonneg _ _
    have hS_le : (∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nS
          (vec3 (S.1.1 uv).1 (S.1.1 uv).2.1 (S.1.1 uv).2.2)
          (vec3 (T.1.1 uv).1 (T.1.1 uv).2.1 (T.1.1 uv).2.2)) ≤
        Real.exp α * ∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nS
          (vec3 (S'.1.1 uv).1 (S'.1.1 uv).2.1 (S'.1.1 uv).2.2)
          (vec3 (T.1.1 uv).1 (T.1.1 uv).2.1 (T.1.1 uv).2.2) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ uv₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ uv₀),
        Finset.prod_congr rfl fun uv huv ↦ by rw [hrest uv (Finset.ne_of_mem_erase huv)]]
      have hr_nn : 0 ≤ ∏ uv ∈ Finset.univ.erase uv₀,
          rademacherMultiBatchChannel 3 ![c, c, c * c] α nS
            (vec3 (S'.1.1 uv).1 (S'.1.1 uv).2.1 (S'.1.1 uv).2.2)
            (vec3 (T.1.1 uv).1 (T.1.1 uv).2.1 (T.1.1 uv).2.2) :=
        Finset.prod_nonneg fun uv _ ↦ hKS.nonneg _ _
      calc _ ≤ (Real.exp α * rademacherMultiBatchChannel 3 ![c, c, c * c] α nS
                (vec3 (S'.1.1 uv₀).1 (S'.1.1 uv₀).2.1 (S'.1.1 uv₀).2.2)
                (vec3 (T.1.1 uv₀).1 (T.1.1 uv₀).2.1 (T.1.1 uv₀).2.2)) * _ :=
              mul_le_mul_of_nonneg_right (hDPS.pointwise hadj _) hr_nn
        _ = _ := by ring
    calc _ ≤ ((Real.exp α * _) * _) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS_le hM_nn) hE_nn
      _ = _ := by ring
  · simp_rw [privateStarTranscriptChannel, h11, h2]
    have hS_nn : 0 ≤ ∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nS
        (vec3 (S'.1.1 uv).1 (S'.1.1 uv).2.1 (S'.1.1 uv).2.2)
        (vec3 (T.1.1 uv).1 (T.1.1 uv).2.1 (T.1.1 uv).2.2) :=
      Finset.prod_nonneg fun uv _ ↦ hKS.nonneg _ _
    have hE_nn : 0 ≤ ∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
        (vec3 (S'.2 uv).1 (S'.2 uv).2.1 (S'.2 uv).2.2)
        (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2) :=
      Finset.prod_nonneg fun uv _ ↦ hKE.nonneg _ _
    have hM_le : (∏ v : Fin d, rademacherProdChannel c α nM (S.1.2 v) (T.1.2 v)) ≤
        Real.exp α * ∏ v : Fin d, rademacherProdChannel c α nM (S'.1.2 v) (T.1.2 v) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
        Finset.prod_congr rfl fun v hv ↦ by rw [hrest v (Finset.ne_of_mem_erase hv)]]
      have hr_nn : 0 ≤ ∏ v ∈ Finset.univ.erase v₀,
          rademacherProdChannel c α nM (S'.1.2 v) (T.1.2 v) :=
        Finset.prod_nonneg fun v _ ↦ hKM.nonneg _ _
      calc _ ≤ (Real.exp α * rademacherProdChannel c α nM (S'.1.2 v₀) (T.1.2 v₀)) * _ :=
              mul_le_mul_of_nonneg_right (hDPM.pointwise hadj _) hr_nn
        _ = _ := by ring
    calc _ ≤ (_ * (Real.exp α * _)) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hS_nn) hE_nn
      _ = _ := by ring
  · simp_rw [privateStarTranscriptChannel, h1]
    have hSM_nn : 0 ≤ (∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nS
          (vec3 (S'.1.1 uv).1 (S'.1.1 uv).2.1 (S'.1.1 uv).2.2)
          (vec3 (T.1.1 uv).1 (T.1.1 uv).2.1 (T.1.1 uv).2.2)) *
        (∏ v : Fin d, rademacherProdChannel c α nM (S'.1.2 v) (T.1.2 v)) :=
      mul_nonneg (Finset.prod_nonneg fun uv _ ↦ hKS.nonneg _ _)
        (Finset.prod_nonneg fun v _ ↦ hKM.nonneg _ _)
    have hE_le : (∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
          (vec3 (S.2 uv).1 (S.2 uv).2.1 (S.2 uv).2.2)
          (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2)) ≤
        Real.exp α * ∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
          (vec3 (S'.2 uv).1 (S'.2 uv).2.1 (S'.2 uv).2.2)
          (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ uv₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ uv₀),
        Finset.prod_congr rfl fun uv huv ↦ by rw [hrest uv (Finset.ne_of_mem_erase huv)]]
      have hr_nn : 0 ≤ ∏ uv ∈ Finset.univ.erase uv₀,
          rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
            (vec3 (S'.2 uv).1 (S'.2 uv).2.1 (S'.2 uv).2.2)
            (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2) :=
        Finset.prod_nonneg fun uv _ ↦ hKE.nonneg _ _
      calc _ ≤ (Real.exp α * rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
                (vec3 (S'.2 uv₀).1 (S'.2 uv₀).2.1 (S'.2 uv₀).2.2)
                (vec3 (T.2 uv₀).1 (T.2 uv₀).2.1 (T.2 uv₀).2.2)) * _ :=
              mul_le_mul_of_nonneg_right (hDPE.pointwise hadj _) hr_nn
        _ = _ := by ring
    calc _ ≤ _ * (Real.exp α * _) := mul_le_mul_of_nonneg_left hE_le hSM_nn
      _ = _ := by ring

private lemma privateStar_guarantee_of_margin_aux {d c nStar nMarg nEdge : ℕ}
    (hd : 1 ≤ d) (hc : 2 ≤ c) {α γ ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 5 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {p : (Fin d → Fin c) → ℝ} {T : SimpleGraph (Fin d)} {cStar : Fin d}
    (hStar : IsStarGraph T cStar) {root : Fin d}
    (hTS : IsTreeStructured p T hStar.isTree root)
    (hMargin : ∀ i j k : Fin d, i ≠ j → j ≠ k → i ≠ k →
      |(mutualInfoRV (fun x : Fin d → Fin c ↦ x i) (fun x : Fin d → Fin c ↦ x j)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → Fin c ↦ x j) (fun x : Fin d → Fin c ↦ x k)
          hTS.1.toPMF.toMeasure).toReal| ≥ γ)
    (hnS : privateMISampleCountPerBatch c α (γ / 5) (δ / (3 * (d : ℝ) ^ 2)) ≤ nStar)
    (hnM : privateEntropySampleCount c α (ε / 2) (δ / (3 * (d : ℝ))) ≤ nMarg)
    (hnE : privateMISampleCountPerBatch c α (ε / 2) (δ / (3 * (d : ℝ) ^ 2)) ≤ nEdge) :
    let _ : NeZero d := ⟨by omega⟩
    1 - δ ≤ ((((PMF.uniformFintype (Fin d)).toMeasure.prod
        (Measure.pi fun uv : Fin d × Fin d ↦
          rademacherMutualInfoMeasure c α
            (isProbDist_csPairMarginalFin hTS.1 uv.1 uv.2) nStar)).prod
      (Measure.pi fun v : Fin d ↦
        rademacherSampleMeasure c α (isProbDist_nodeMarginal hTS.1 v) nMarg)).prod
      (Measure.pi fun uv : Fin d × Fin d ↦
        rademacherMutualInfoMeasure c α
          (isProbDist_csPairMarginalFin hTS.1 uv.1 uv.2) nEdge)).real
      {z | |(∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)) -
        (∑ v ∈ Finset.univ.erase (repairedStarCenter (fun u v' ↦
            rademacherMutualInfoEst c α nStar (z.1.1.2 (u, v'))) z.1.1.1),
          rademacherMutualInfoEst c α nEdge
            (z.2 (v, repairedStarCenter (fun u v' ↦
              rademacherMutualInfoEst c α nStar (z.1.1.2 (u, v'))) z.1.1.1))) -
        finiteShannonEntropy p| ≤ ε * (d : ℝ)} := by
  classical
  let _ : NeZero d := ⟨by omega⟩
  have hp : IsProbDist p := hTS.1
  let μStar := (PMF.uniformFintype (Fin d)).toMeasure.prod
    (Measure.pi fun uv : Fin d × Fin d ↦
      rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2) nStar)
  let μMarg := Measure.pi fun v : Fin d ↦
    rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v) nMarg
  let μEdge := Measure.pi fun uv : Fin d × Fin d ↦
    rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2) nEdge
  let GoodStar : Set (Fin d × (Fin d × Fin d → MITranscript c nStar)) :=
    {x | ∀ uv : Fin d × Fin d,
      |rademacherMutualInfoEst c α nStar (x.2 uv) -
        (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
          (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal| ≤ γ / 5}
  let GoodMarg : Set (Fin d → (Fin nMarg → RademacherObs c)) :=
    {ω | ∀ v : Fin d, |rademacherEntropyEst c α nMarg (ω v) -
      finiteShannonEntropy (nodeMarginal p v)| ≤ ε / 2}
  let GoodEdge : Set (Fin d × Fin d → MITranscript c nEdge) :=
    {ω | ∀ uv : Fin d × Fin d,
      |rademacherMutualInfoEst c α nEdge (ω uv) -
        (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
          (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal| ≤ ε / 2}
  have hGoodStar := starCenter_union_bound_aux hd hc hα₀ hα₁ hγ₀ hγ₁ hδ₀ hδ₁ hp hnS
  have hGoodMarg := treeMarg_union_bound_aux hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁ hp hnM
  have hGoodEdge := treeEdge_union_bound_aux hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁ hp hnE
  have h12 := union_two_compl_le_cs μStar μMarg (measurableSet_of_countable_cs GoodStar)
    (measurableSet_of_countable_cs GoodMarg) hGoodStar hGoodMarg
  have h123 := union_two_compl_le_cs (μStar.prod μMarg) μEdge
    ((measurableSet_of_countable_cs GoodStar).prod (measurableSet_of_countable_cs GoodMarg))
    (measurableSet_of_countable_cs GoodEdge) h12 hGoodEdge
  have hprob : 1 - δ ≤ ((μStar.prod μMarg).prod μEdge).real
      ((GoodStar ×ˢ GoodMarg) ×ˢ GoodEdge) := by linarith
  refine hprob.trans (measureReal_mono fun z hz ↦ ?_)
  rcases hz with ⟨⟨hS, hM⟩, hE⟩
  simp only [Set.mem_ofPred_eq] at hS hM hE ⊢
  let starMIEst : Fin d → Fin d → ℝ := fun u v ↦
    rademacherMutualInfoEst c α nStar (z.1.1.2 (u, v))
  have hstar_lt : ∀ u v : Fin d, u ≠ v →
      |starMIEst u v - (mutualInfoRV (fun y : Fin d → Fin c ↦ y u)
        (fun y : Fin d → Fin c ↦ y v) hp.toPMF.toMeasure).toReal| < γ / 4 :=
    fun u v _ ↦ (hS (u, v)).trans_lt (by linarith)
  set cHat := repairedStarCenter starMIEst z.1.1.1
  have hcl := hTS.shannonEntropy_eq_sum_sub_sum_mutualInfo
  have hedge_sum := star_edge_sum_eq hp hStar root
  have hedge_eq : (∑ v ∈ Finset.univ.erase cHat,
      (mutualInfoRV (fun y : Fin d → Fin c ↦ y v)
        (fun y : Fin d → Fin c ↦ y cHat) hp.toPMF.toMeasure).toReal) =
      ∑ v ∈ Finset.univ.erase cStar,
        (mutualInfoRV (fun y : Fin d → Fin c ↦ y v)
          (fun y : Fin d → Fin c ↦ y cStar) hp.toPMF.toMeasure).toReal := by
    by_cases hd2 : d ≤ 2
    · rcases Nat.lt_trichotomy d 2 with hd1 | rfl | hd2'
      · let _ : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr (by omega)
        rw [Subsingleton.elim cHat cStar]
      · have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨x, hx⟩ ↦ by
          rcases x with _ | _ | _ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
        have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by
          ext x; rcases hfin2 x with rfl | rfl <;> simp
        have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by
          ext x; rcases hfin2 x with rfl | rfl <;> simp
        have hc_eq : ∀ u : Fin 2,
            (∑ v ∈ Finset.univ.erase u,
              (mutualInfoRV (fun y : Fin 2 → Fin c ↦ y v)
                (fun y : Fin 2 → Fin c ↦ y u) hp.toPMF.toMeasure).toReal) =
            (mutualInfoRV (fun y : Fin 2 → Fin c ↦ y 0)
              (fun y : Fin 2 → Fin c ↦ y 1) hp.toPMF.toMeasure).toReal := by
          intro u
          rcases hfin2 u with rfl | rfl
          · rw [herase0, Finset.sum_singleton]
            exact congrArg ENNReal.toReal (mutualInfoRV_comm
              Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
          · rw [herase1, Finset.sum_singleton]
        rw [hc_eq cHat, hc_eq cStar]
      · exact absurd hd2 (not_le_of_gt hd2')
    · rw [show cHat = cStar from
        repairedStarCenter_correct (by omega) hStar hTS hγ₀ hMargin starMIEst hstar_lt z.1.1.1]
  have hs_err : |(∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)) -
      ∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)| ≤ (d : ℝ) * (ε / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v : Fin d,
          |rademacherEntropyEst c α nMarg (z.1.2 v) - finiteShannonEntropy (nodeMarginal p v)|
        ≤ ∑ _ : Fin d, (ε / 2) := Finset.sum_le_sum fun v _ ↦ hM v
      _ = (d : ℝ) * (ε / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hw_err : |(∑ v ∈ Finset.univ.erase cHat,
        rademacherMutualInfoEst c α nEdge (z.2 (v, cHat))) -
      ∑ v ∈ Finset.univ.erase cHat,
        (mutualInfoRV (fun y : Fin d → Fin c ↦ y v)
          (fun y : Fin d → Fin c ↦ y cHat) hp.toPMF.toMeasure).toReal| ≤
      ((d - 1 : ℕ) : ℝ) * (ε / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ Finset.univ.erase cHat,
          |rademacherMutualInfoEst c α nEdge (z.2 (v, cHat)) -
            (mutualInfoRV (fun y : Fin d → Fin c ↦ y v)
              (fun y : Fin d → Fin c ↦ y cHat) hp.toPMF.toMeasure).toReal|
        ≤ ∑ _ ∈ Finset.univ.erase cHat, (ε / 2) :=
          Finset.sum_le_sum fun v _ ↦ hE (v, cHat)
      _ = ((Finset.univ.erase cHat).card : ℝ) * (ε / 2) := by simp [nsmul_eq_mul]
      _ = ((d - 1 : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ cHat), Finset.card_univ, Fintype.card_fin]
  have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
  have htot : (d : ℝ) * (ε / 2) + ((d - 1 : ℕ) : ℝ) * (ε / 2) ≤ ε * (d : ℝ) := by
    nlinarith
  have hid : (∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)) -
      (∑ v ∈ Finset.univ.erase cHat,
        rademacherMutualInfoEst c α nEdge (z.2 (v, cHat))) -
      finiteShannonEntropy p =
      ((∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)) -
        ∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)) -
      ((∑ v ∈ Finset.univ.erase cHat,
          rademacherMutualInfoEst c α nEdge (z.2 (v, cHat))) -
        ∑ v ∈ Finset.univ.erase cHat,
          (mutualInfoRV (fun y : Fin d → Fin c ↦ y v)
            (fun y : Fin d → Fin c ↦ y cHat) hp.toPMF.toMeasure).toReal) := by
    rw [hcl, ← hedge_sum, ← hedge_eq]
    ring
  rw [hid]
  exact (abs_sub _ _).trans (by linarith)

/-- **Accuracy guarantee for `privateStarEst` (repaired Theorem `\ref{thm:star}`,
general margin `γ`)**: for $d \ge 1$, $c \ge 2$, $\alpha \in (0, 1)$, $\gamma \in (0, 5/2]$,
$\varepsilon \in (0, 1/2]$, $\delta \in (0, 1)$, and any star-structured distribution `p` with
MI-difference margin $\ge \gamma$,
$\Pr[|\mathrm{privateStarEst} - H(p)| \le \varepsilon d] \ge 1 - \delta$. -/
theorem privateStar_guarantee_of_margin {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α γ ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 5 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {p : (Fin d → Fin c) → ℝ} {T : SimpleGraph (Fin d)} {cStar : Fin d}
    (hStar : IsStarGraph T cStar) {root : Fin d}
    (hTS : IsTreeStructured p T hStar.isTree root)
    (hMargin : ∀ i j k : Fin d, i ≠ j → j ≠ k → i ≠ k →
      |(mutualInfoRV (fun x : Fin d → Fin c ↦ x i) (fun x : Fin d → Fin c ↦ x j)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → Fin c ↦ x j) (fun x : Fin d → Fin c ↦ x k)
          hTS.1.toPMF.toMeasure).toReal| ≥ γ) :
    let _ : NeZero d := ⟨by omega⟩
    1 - δ ≤ (privateStarMeasure α γ ε δ hTS.1).real
      {z | |privateStarEst d c α γ ε δ z - finiteShannonEntropy p| ≤ ε * (d : ℝ)} :=
  privateStar_guarantee_of_margin_aux hd hc hα₀ hα₁ hγ₀ hγ₁ hε₀ hε₁ hδ₀ hδ₁
    hStar hTS hMargin le_rfl le_rfl le_rfl

/-- **Accuracy guarantee for `privateStarEst` (repaired Theorem `\ref{thm:star}`, diagonal case
`γ = ε`)**: for $d \ge 1$, $c \ge 2$, $\alpha \in (0, 1)$, $\varepsilon \in (0, 1/2]$,
$\delta \in (0, 1)$, and any star-structured distribution `p` with
$|I(X_i; X_j) - I(X_j; X_k)| \ge \varepsilon$,
$\Pr[|\mathrm{privateStarEst} - H(p)| \le \varepsilon d] \ge 1 - \delta$. -/
theorem privateStar_guarantee {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ}
    {T : SimpleGraph (Fin d)} {cStar : Fin d} (hStar : IsStarGraph T cStar)
    {root : Fin d} (hTS : IsTreeStructured p T hStar.isTree root)
    (hMargin : ∀ i j k : Fin d, i ≠ j → j ≠ k → i ≠ k →
      |(mutualInfoRV (fun x : Fin d → Fin c ↦ x i) (fun x : Fin d → Fin c ↦ x j)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → Fin c ↦ x j) (fun x : Fin d → Fin c ↦ x k)
          hTS.1.toPMF.toMeasure).toReal| ≥ ε) :
    let _ : NeZero d := ⟨by omega⟩
    1 - δ ≤ (privateStarMeasure α ε ε δ hTS.1).real
      {z | |privateStarEst d c α ε ε δ z - finiteShannonEntropy p| ≤ ε * (d : ℝ)} :=
  privateStar_guarantee_of_margin hd hc hα₀ hα₁ hε₀ (by linarith) hε₀ hε₁ hδ₀ hδ₁
    hStar hTS hMargin

/-- Total number of 1-bit $\alpha$-LDP user samples requested by `privateStarEst`. -/
def privateStarTotalSamples (d c : ℕ) (α γ ε δ : ℝ) : ℕ :=
  d * treeMargBatchSamples d c α ε δ + (d - 1) * 3 * treeEdgeBatchSamples d c α ε δ +
    3 * starCenterBatchSamples d c α γ δ * repairedStarQueries d

/-- Worst-case deterministic sample bound for `privateStarTotalSamples`. -/
theorem privateStar_totalSamples_le (d c : ℕ) (α γ ε δ : ℝ) :
    privateStarTotalSamples d c α γ ε δ ≤
      d * treeMargBatchSamples d c α ε δ + (d - 1) * 3 * treeEdgeBatchSamples d c α ε δ +
        6 * d * starCenterBatchSamples d c α γ δ := by
  rw [privateStarTotalSamples]
  have hq := repairedStarQueries_le d
  have h1 : 3 * starCenterBatchSamples d c α γ δ * repairedStarQueries d ≤
      3 * starCenterBatchSamples d c α γ δ * (2 * d) := Nat.mul_le_mul_left _ hq
  have h2 : 3 * starCenterBatchSamples d c α γ δ * (2 * d) =
      6 * d * starCenterBatchSamples d c α γ δ := by ring
  omega

/-- **Closed-form sample complexity bound for `privateStarEst` (Theorem `\ref{thm:star}`)**:
for $d \ge 1$, $c \ge 2$, $\alpha \in (0, 1)$, $\varepsilon \in (0, 1/2]$, $\delta \in (0, 1)$,
`privateStarEst` uses at most
$$10^8 \cdot \frac{d \, c^4 \, (\log(2c/\varepsilon))^2 \,
\log(2cd/\delta)}{\alpha^2 \varepsilon^2}$$
$1$-bit $\alpha$-LDP samples, scaling as $\tilde{O}(d \log(d/\delta) / (\alpha^2 \varepsilon^2))$
without a $\log d$ search factor. -/
theorem privateStar_totalSamples_bound {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (privateStarTotalSamples d c α ε ε δ : ℝ) ≤
      (10 : ℝ) ^ 8 * (d : ℝ) * (c : ℝ) ^ 4 *
        (Real.log (2 * (c : ℝ) / ε)) ^ 2 * Real.log (2 * (c : ℝ) * (d : ℝ) / δ) /
        (α ^ 2 * ε ^ 2) := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc2 : 2 ≤ c * c := by nlinarith
  set Lε := Real.log (2 * (c : ℝ) / ε)
  set Lδ := Real.log (2 * (c : ℝ) * (d : ℝ) / δ)
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hLε_ge : 1 ≤ Lε := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by rw [le_div_iff₀ hε₀]; nlinarith)
  have hLδ_ge : 1 ≤ Lδ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by rw [le_div_iff₀ hδ₀]; nlinarith)
  have hnM := treeMargBatchSamples_bound hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁
  have hnE := treeEdgeBatchSamples_bound hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁
  have hnS : (starCenterBatchSamples d c α ε δ : ℝ) ≤
      14745600 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2) := by
    have hd2_pos : (0 : ℝ) < 3 * (d : ℝ) ^ 2 := by positivity
    have hd2_ge : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_ge
    have hc2_cast : ((c * c : ℕ) : ℝ) = (c : ℝ) ^ 2 := by push_cast; ring
    have h1 : (starCenterBatchSamples d c α ε δ : ℝ) ≤
        1024 * ((c : ℝ) ^ 2) ^ 2 *
          (Real.log (2 * (c : ℝ) ^ 2 / (ε / 5 / 3))) ^ 2 *
          Real.log (2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3)) /
          (α ^ 2 * (ε / 5 / 3) ^ 2) := by
      rw [← hc2_cast]
      dsimp only [starCenterBatchSamples]
      rw [privateMISampleCountPerBatch_def]
      exact privateEntropySampleCount_bound_cs hc2 hα₀ hα₁ (by positivity) (by linarith)
        (div_pos (div_pos hδ₀ hd2_pos) (by positivity))
        ((div_lt_one (by positivity)).mpr
          ((div_lt_one hd2_pos).mpr (by linarith) |>.trans (by norm_num)))
    have hε41 : ε ^ 4 ≤ ε := pow_le_of_le_one hε₀.le (by linarith) (by norm_num)
    have hδ41 : δ ^ 4 ≤ δ := pow_le_of_le_one hδ₀.le hδ₁.le (by norm_num)
    have hcd_ge : (2 : ℝ) ≤ (c : ℝ) * (d : ℝ) := by nlinarith
    have hcd24 : (c : ℝ) ^ 2 * (d : ℝ) ^ 2 ≤ (c : ℝ) ^ 4 * (d : ℝ) ^ 4 := by
      calc (c : ℝ) ^ 2 * (d : ℝ) ^ 2 = ((c : ℝ) * (d : ℝ)) ^ 2 := by ring
        _ ≤ ((c : ℝ) * (d : ℝ)) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ = (c : ℝ) ^ 4 * (d : ℝ) ^ 4 := by ring
    have hle1 : Real.log (2 * (c : ℝ) ^ 2 / (ε / 5 / 3)) ≤ 4 * Lε := by
      have harg : 2 * (c : ℝ) ^ 2 / (ε / 5 / 3) ≤ (2 * (c : ℝ) / ε) ^ 4 := by
        have hid : 2 * (c : ℝ) ^ 2 / (ε / 5 / 3) = 30 * (c : ℝ) ^ 2 / ε := by ring
        rw [hid, div_pow]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hε41
        calc 30 * (c : ℝ) ^ 2 ≤ 16 * (c : ℝ) ^ 2 * 4 := by linarith
          _ ≤ 16 * (c : ℝ) ^ 2 * (c : ℝ) ^ 2 := by gcongr; nlinarith
          _ = (2 * (c : ℝ)) ^ 4 := by ring
      have h2 := Real.log_le_log (by positivity) harg
      rwa [Real.log_pow] at h2
    have hle2 : Real.log (2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3)) ≤ 4 * Lδ := by
      have harg : 2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3) ≤
          (2 * (c : ℝ) * (d : ℝ) / δ) ^ 4 := by
        have hid : 2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3) =
            18 * ((c : ℝ) ^ 2 * (d : ℝ) ^ 2) / δ := by
          field_simp [hδ₀.ne']; ring
        rw [hid, div_pow]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hδ41
        have h18 : (18 : ℝ) ≤ 16 * ((c : ℝ) * (d : ℝ)) := by linarith
        calc 18 * ((c : ℝ) ^ 2 * (d : ℝ) ^ 2)
            ≤ (16 * ((c : ℝ) * (d : ℝ))) * ((c : ℝ) ^ 2 * (d : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right h18 (by positivity)
          _ = 16 * ((c : ℝ) * (d : ℝ)) ^ 3 := by ring
          _ ≤ 16 * ((c : ℝ) * (d : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by linarith) (by norm_num)) (by norm_num)
          _ = (2 * (c : ℝ) * (d : ℝ)) ^ 4 := by ring
      have h2 := Real.log_le_log (by positivity) harg
      rwa [Real.log_pow] at h2
    have hden : α ^ 2 * (ε / 5 / 3) ^ 2 = α ^ 2 * ε ^ 2 / 225 := by ring
    rw [hden, div_div_eq_mul_div] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hc2_ge : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have hlog1_nn : 0 ≤ Real.log (2 * (c : ℝ) ^ 2 / (ε / 5 / 3)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      linarith
    have hden2_pos : 0 < δ / (3 * (d : ℝ) ^ 2) / 3 := by positivity
    have hden2 : δ / (3 * (d : ℝ) ^ 2) / 3 ≤ 1 := by
      rw [div_le_iff₀ (by positivity), div_le_iff₀ hd2_pos]
      linarith
    have hlog2_nn : 0 ≤ Real.log (2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hden2_pos]
      linarith
    calc 1024 * ((c : ℝ) ^ 2) ^ 2 *
          (Real.log (2 * (c : ℝ) ^ 2 / (ε / 5 / 3))) ^ 2 *
          Real.log (2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3)) * 225
        ≤ 1024 * ((c : ℝ) ^ 2) ^ 2 * (4 * Lε) ^ 2 * (4 * Lδ) * 225 := by gcongr
      _ = 14745600 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ := by ring
  have hbase : (privateStarTotalSamples d c α ε ε δ : ℝ) ≤
      (d : ℝ) * (treeMargBatchSamples d c α ε δ : ℝ) +
        (d : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) +
        6 * (d : ℝ) * (starCenterBatchSamples d c α ε δ : ℝ) := by
    have hle : (privateStarTotalSamples d c α ε ε δ : ℝ) ≤
        (d : ℝ) * (treeMargBatchSamples d c α ε δ : ℝ) +
          ((d - 1 : ℕ) : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) +
          6 * (d : ℝ) * (starCenterBatchSamples d c α ε δ : ℝ) := by
      exact_mod_cast privateStar_totalSamples_le d c α ε ε δ
    have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have h1 : ((d - 1 : ℕ) : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) ≤
        (d : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) := by gcongr
    linarith
  have hc24 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hden_pos : 0 < α ^ 2 * ε ^ 2 := by positivity
  have hM4 : (d : ℝ) * (treeMargBatchSamples d c α ε δ : ℝ) ≤
      (d : ℝ) * (32768 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) := by
    refine le_trans (mul_le_mul_of_nonneg_left hnM (by positivity)) ?_
    rw [mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right (by gcongr) hden_pos.le
  have hE4 : (d : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) ≤
      (d : ℝ) * 3 * (1327104 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) :=
    mul_le_mul_of_nonneg_left hnE (by positivity)
  have hS4 : 6 * (d : ℝ) * (starCenterBatchSamples d c α ε δ : ℝ) ≤
      6 * (d : ℝ) * (14745600 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) :=
    mul_le_mul_of_nonneg_left hnS (by positivity)
  have hsum_eq : (d : ℝ) * (32768 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) +
      (d : ℝ) * 3 * (1327104 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) +
      6 * (d : ℝ) * (14745600 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) =
      92487680 * ((d : ℝ) * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) := by ring
  have hcoef : (92487680 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
  have hfin := mul_le_mul_of_nonneg_right hcoef
    (by positivity : 0 ≤ (d : ℝ) * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2))
  have hfin_eq : (10 : ℝ) ^ 8 * ((d : ℝ) * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) =
      (10 : ℝ) ^ 8 * (d : ℝ) * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2) := by ring
  linarith

end PrivateStarEstimation

/-! ### 2. Concrete Non-Vacuity Witnesses and Source Discrepancy Counterexamples -/

section WitnessesAndErrata

/-- Non-degenerate 3-variable binary Markov chain $X_0 \to X_1 \to X_2$ on `Fin 3 → Fin 2`
with uniform initial bit and step persistence probabilities $7/8$ and $3/4$. -/
def chainWitnessDist (x : Fin 3 → Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (if x 0 = x 1 then 7 / 8 else 1 / 8) * (if x 1 = x 2 then 3 / 4 else 1 / 4)

@[simp]
lemma chainWitnessDist_apply (x : Fin 3 → Fin 2) :
    chainWitnessDist x =
      (1 / 2 : ℝ) * (if x 0 = x 1 then 7 / 8 else 1 / 8) * (if x 1 = x 2 then 3 / 4 else 1 / 4) :=
  rfl

private def fin3Fin2Equiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun x := (x 0, x 1, x 2)
  invFun t i := match i with
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- `chainWitnessDist` is a valid probability distribution on `Fin 3 → Fin 2`. -/
theorem isProbDist_chainWitnessDist : IsProbDist chainWitnessDist := by
  refine isProbDist_iff.2 ⟨fun x ↦ by dsimp [chainWitnessDist]; split_ifs <;> positivity, ?_⟩
  rw [← fin3Fin2Equiv.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  simp only [fin3Fin2Equiv, Equiv.coe_fn_symm_mk, chainWitnessDist_apply, Fin.sum_univ_two]
  norm_num

private lemma nodeMarginal_chainWitnessDist (v : Fin 3) (a : Fin 2) :
    nodeMarginal chainWitnessDist v a = 1 / 2 := by
  rw [nodeMarginal_apply, ← fin3Fin2Equiv.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  fin_cases v <;> fin_cases a <;>
    simp [fin3Fin2Equiv, chainWitnessDist_apply, Fin.sum_univ_two] <;> norm_num

private lemma pairMarginal_chainWitnessDist_10 (a b : Fin 2) :
    pairMarginal chainWitnessDist 1 0 a b =
      (1 / 2 : ℝ) * (if b = a then 7 / 8 else 1 / 8) := by
  rw [pairMarginal_apply, ← fin3Fin2Equiv.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;>
    simp [fin3Fin2Equiv, chainWitnessDist_apply, Fin.sum_univ_two] <;> norm_num

private lemma pairMarginal_chainWitnessDist_21 (a b : Fin 2) :
    pairMarginal chainWitnessDist 2 1 a b =
      (1 / 2 : ℝ) * (if b = a then 3 / 4 else 1 / 4) := by
  rw [pairMarginal_apply, ← fin3Fin2Equiv.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;>
    simp [fin3Fin2Equiv, chainWitnessDist_apply, Fin.sum_univ_two] <;> norm_num

private lemma pairMarginal_chainWitnessDist_02 (a b : Fin 2) :
    pairMarginal chainWitnessDist 0 2 a b =
      (1 / 2 : ℝ) * (if a = b then 11 / 16 else 5 / 16) := by
  rw [pairMarginal_apply, ← fin3Fin2Equiv.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;>
    simp [fin3Fin2Equiv, chainWitnessDist_apply, Fin.sum_univ_two] <;> norm_num

/-- `chainWitnessDist` is tree-structured on `SimpleGraph.pathGraph 3` (which is both a chain
graph `isChainGraph_pathGraph 3` and a star graph centered at `1`). -/
theorem isTreeStructured_chainWitnessDist :
    IsTreeStructured chainWitnessDist (SimpleGraph.pathGraph 3) (isTree_pathGraph 3) 0 := by
  refine ⟨isProbDist_chainWitnessDist, fun x ↦ ?_⟩
  have h1 : (isTree_pathGraph 3).treeParent 0 1 = 0 := by
    rcases ((isTree_pathGraph 3).adj_iff_isChild_or_isChild (o := 0)).mp
        ((pathGraph_adj (n := 3) (u := 0) (v := 1)).mpr (by decide)) with h01 | h10
    · exact (isTree_pathGraph 3).isAncestor_treeParent_of_isChild h01
    · exact absurd rfl h10.ne_root
  have h2 : (isTree_pathGraph 3).treeParent 0 2 = 1 := by
    rcases ((isTree_pathGraph 3).adj_iff_isChild_or_isChild (o := 0)).mp
        ((pathGraph_adj (n := 3) (u := 1) (v := 2)).mpr (by decide)) with h12 | h21
    · exact (isTree_pathGraph 3).isAncestor_treeParent_of_isChild h12
    · have hp1 := (isTree_pathGraph 3).isAncestor_treeParent_of_isChild h21
      rw [h1] at hp1
      exact absurd hp1 (by decide)
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [herase, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), h1, h2,
    nodeMarginal_chainWitnessDist 0 (x 0), nodeMarginal_chainWitnessDist 1 (x 1),
    pairMarginal_chainWitnessDist_10 (x 1) (x 0),
    pairMarginal_chainWitnessDist_21 (x 2) (x 1), chainWitnessDist_apply]
  split_ifs <;> norm_num at *

private lemma log_le_of_le_sq (q : ℝ) {x : ℝ} (hx : 0 < x) (hq : 0 < q) (hxq : x ≤ q ^ 2) :
    Real.log x ≤ 2 * (q - 1) := by
  have h1 : Real.log x ≤ Real.log (q ^ 2) := Real.log_le_log hx hxq
  rw [Real.log_pow, Nat.cast_ofNat] at h1
  linarith [Real.log_le_sub_one_of_pos hq]

private lemma log_ge_of_sq_le (r : ℝ) {x : ℝ} (hr : 0 < r) (hrx : r ^ 2 ≤ x) :
    2 * (1 - 1 / r) ≤ Real.log x := by
  have h1 : Real.log (r ^ 2) ≤ Real.log x := Real.log_le_log (sq_pos_of_pos hr) hrx
  rw [Real.log_pow, Nat.cast_ofNat] at h1
  have h2 := Real.one_sub_inv_le_log_of_pos hr
  rw [← one_div] at h2
  linarith

private lemma shannonEntropy_chainWitnessDist_coord (v : Fin 3) :
    shannonEntropyRVReal (fun x : Fin 3 → Fin 2 ↦ x v)
      isProbDist_chainWitnessDist.toPMF.toMeasure = Real.log 2 := by
  rw [shannonEntropyRVReal_eq_finiteShannonEntropy_of_push isProbDist_chainWitnessDist
    (fun x : Fin 3 → Fin 2 ↦ x v) (fun a ↦ nodeMarginal chainWitnessDist v a)
    (fun a ↦ by simp [nodeMarginal_apply, eq_comm]),
    finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_two,
    nodeMarginal_chainWitnessDist v 0, nodeMarginal_chainWitnessDist v 1]
  simp only [Real.negMulLog_def]
  rw [one_div, Real.log_inv]
  ring

private lemma mutualInfo_chainWitnessDist_01 :
    (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0) (fun x : Fin 3 → Fin 2 ↦ x 1)
      isProbDist_chainWitnessDist.toPMF.toMeasure).toReal =
      2 * Real.log 2 + (7 / 8 : ℝ) * Real.log (7 / 16) + (1 / 8 : ℝ) * Real.log (1 / 16) := by
  let P := isProbDist_chainWitnessDist.toPMF.toMeasure
  have hmi := toReal_mutualInfoRV_eq_add_sub_joint
    (U := fun x : Fin 3 → Fin 2 ↦ x 0) (V := fun x : Fin 3 → Fin 2 ↦ x 1) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have h01 : shannonEntropyRVReal (fun x : Fin 3 → Fin 2 ↦ (x 0, x 1)) P =
      -((7 / 8 : ℝ) * Real.log (7 / 16) + (1 / 8 : ℝ) * Real.log (1 / 16)) := by
    rw [shannonEntropyRVReal_eq_finiteShannonEntropy_of_push isProbDist_chainWitnessDist
      (fun x : Fin 3 → Fin 2 ↦ (x 0, x 1))
      (fun ab ↦ pairMarginal chainWitnessDist 1 0 ab.2 ab.1)
      (fun ab ↦ by simp [pairMarginal_apply, Prod.ext_iff, and_comm]),
      finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, pairMarginal_chainWitnessDist_10, ↓reduceIte,
      zero_ne_one, one_ne_zero, Real.negMulLog_def]
    rw [show (1 / 2 : ℝ) * (7 / 8) = 7 / 16 by norm_num,
      show (1 / 2 : ℝ) * (1 / 8) = 1 / 16 by norm_num]
    ring
  rw [shannonEntropy_chainWitnessDist_coord 0, shannonEntropy_chainWitnessDist_coord 1, h01] at hmi
  linarith

private lemma mutualInfo_chainWitnessDist_12 :
    (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 1) (fun x : Fin 3 → Fin 2 ↦ x 2)
      isProbDist_chainWitnessDist.toPMF.toMeasure).toReal =
      2 * Real.log 2 + (3 / 4 : ℝ) * Real.log (3 / 8) + (1 / 4 : ℝ) * Real.log (1 / 8) := by
  let P := isProbDist_chainWitnessDist.toPMF.toMeasure
  have hmi := toReal_mutualInfoRV_eq_add_sub_joint
    (U := fun x : Fin 3 → Fin 2 ↦ x 1) (V := fun x : Fin 3 → Fin 2 ↦ x 2) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have h12 : shannonEntropyRVReal (fun x : Fin 3 → Fin 2 ↦ (x 1, x 2)) P =
      -((3 / 4 : ℝ) * Real.log (3 / 8) + (1 / 4 : ℝ) * Real.log (1 / 8)) := by
    rw [shannonEntropyRVReal_eq_finiteShannonEntropy_of_push isProbDist_chainWitnessDist
      (fun x : Fin 3 → Fin 2 ↦ (x 1, x 2))
      (fun ab ↦ pairMarginal chainWitnessDist 2 1 ab.2 ab.1)
      (fun ab ↦ by simp [pairMarginal_apply, Prod.ext_iff, and_comm]),
      finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, pairMarginal_chainWitnessDist_21, ↓reduceIte,
      zero_ne_one, one_ne_zero, Real.negMulLog_def]
    rw [show (1 / 2 : ℝ) * (3 / 4) = 3 / 8 by norm_num,
      show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num]
    ring
  rw [shannonEntropy_chainWitnessDist_coord 1, shannonEntropy_chainWitnessDist_coord 2, h12] at hmi
  linarith

private lemma mutualInfo_chainWitnessDist_02 :
    (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0) (fun x : Fin 3 → Fin 2 ↦ x 2)
      isProbDist_chainWitnessDist.toPMF.toMeasure).toReal =
      2 * Real.log 2 + (11 / 16 : ℝ) * Real.log (11 / 32) +
        (5 / 16 : ℝ) * Real.log (5 / 32) := by
  let P := isProbDist_chainWitnessDist.toPMF.toMeasure
  have hmi := toReal_mutualInfoRV_eq_add_sub_joint
    (U := fun x : Fin 3 → Fin 2 ↦ x 0) (V := fun x : Fin 3 → Fin 2 ↦ x 2) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have h02 : shannonEntropyRVReal (fun x : Fin 3 → Fin 2 ↦ (x 0, x 2)) P =
      -((11 / 16 : ℝ) * Real.log (11 / 32) + (5 / 16 : ℝ) * Real.log (5 / 32)) := by
    rw [shannonEntropyRVReal_eq_finiteShannonEntropy_of_push isProbDist_chainWitnessDist
      (fun x : Fin 3 → Fin 2 ↦ (x 0, x 2))
      (fun ab ↦ pairMarginal chainWitnessDist 0 2 ab.1 ab.2)
      (fun ab ↦ by simp [pairMarginal_apply, Prod.ext_iff]),
      finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, pairMarginal_chainWitnessDist_02, ↓reduceIte,
      zero_ne_one, one_ne_zero, Real.negMulLog_def]
    rw [show (1 / 2 : ℝ) * (11 / 16) = 11 / 32 by norm_num,
      show (1 / 2 : ℝ) * (5 / 16) = 5 / 32 by norm_num]
    ring
  rw [shannonEntropy_chainWitnessDist_coord 0, shannonEntropy_chainWitnessDist_coord 2, h02] at hmi
  linarith

private lemma chainWitnessDist_mi_gap_12_02 :
    (1 / 100 : ℝ) ≤
      (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 1) (fun x : Fin 3 → Fin 2 ↦ x 2)
        isProbDist_chainWitnessDist.toPMF.toMeasure).toReal -
      (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0) (fun x : Fin 3 → Fin 2 ↦ x 2)
        isProbDist_chainWitnessDist.toPMF.toMeasure).toReal := by
  rw [mutualInfo_chainWitnessDist_12, mutualInfo_chainWitnessDist_02]
  have hlog2 := Real.log_two_gt_d9
  have hlog_4_3_le : Real.log (4 / 3) ≤ 14 / 45 :=
    (log_le_of_le_sq (52 / 45) (x := 4 / 3) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have hlog_5_4_le : Real.log (5 / 4) ≤ 1 / 4 :=
    (log_le_of_le_sq (9 / 8) (x := 5 / 4) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have hlog_11_10_le : Real.log (11 / 10) ≤ 1 / 10 :=
    (log_le_of_le_sq (21 / 20) (x := 11 / 10) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have h38 : Real.log (3 / 8) = -Real.log (4 / 3) - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow]; ring
  have h18 : Real.log (1 / 8) = -3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
  have h532 : Real.log (5 / 32) = Real.log (5 / 4) - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (32 : ℝ) = 2 ^ 5 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow]; ring
  have h1132 : Real.log (11 / 32) = Real.log (11 / 10) + Real.log (5 / 4) - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), show (10 : ℝ) = 2 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
    ring
  rw [h38, h18, h532, h1132]
  linarith

private lemma chainWitnessDist_mi_gap_01_12 :
    (1 / 100 : ℝ) ≤
      (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0) (fun x : Fin 3 → Fin 2 ↦ x 1)
        isProbDist_chainWitnessDist.toPMF.toMeasure).toReal -
      (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 1) (fun x : Fin 3 → Fin 2 ↦ x 2)
        isProbDist_chainWitnessDist.toPMF.toMeasure).toReal := by
  rw [mutualInfo_chainWitnessDist_01, mutualInfo_chainWitnessDist_12]
  have hlog2 := Real.log_two_gt_d9
  have hlog_8_7_le : Real.log (8 / 7) ≤ 1 / 7 :=
    (log_le_of_le_sq (15 / 14) (x := 8 / 7) (by norm_num) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have hlog_4_3_ge : 6 / 23 ≤ Real.log (4 / 3) :=
    (by norm_num : (6 / 23 : ℝ) ≤ 2 * (1 - 1 / (23 / 20))).trans
      (log_ge_of_sq_le (23 / 20) (x := 4 / 3) (by norm_num) (by norm_num))
  have h716 : Real.log (7 / 16) = -Real.log (8 / 7) - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]; ring
  have h116 : Real.log (1 / 16) = -4 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
  have h38 : Real.log (3 / 8) = -Real.log (4 / 3) - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow]; ring
  have h18 : Real.log (1 / 8) = -3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
  rw [h716, h116, h38, h18]
  linarith

/-- **Joint intended-domain non-vacuity witness**: `chainWitnessDist` on `Fin 3 → Fin 2` is
simultaneously chain-structured (`isChainGraph_pathGraph 3`), star-structured centered at `1`
(`IsStarGraph (pathGraph 3) 1`), tree-structured (`isTreeStructured_chainWitnessDist`), and
satisfies the pairwise MI-difference margin `|I(X_i; X_j) - I(X_j; X_k)| ≥ 1 / 100` for all
distinct `i, j, k : Fin 3`. -/
theorem chainWitnessDist_margin (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (1 / 100 : ℝ) ≤
      |(mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x i) (fun x : Fin 3 → Fin 2 ↦ x j)
          isProbDist_chainWitnessDist.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x j) (fun x : Fin 3 → Fin 2 ↦ x k)
          isProbDist_chainWitnessDist.toPMF.toMeasure).toReal| := by
  let P := isProbDist_chainWitnessDist.toPMF.toMeasure
  set m01 := (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0) (fun x : Fin 3 → Fin 2 ↦ x 1) P).toReal
  set m12 := (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 1) (fun x : Fin 3 → Fin 2 ↦ x 2) P).toReal
  set m02 := (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0) (fun x : Fin 3 → Fin 2 ↦ x 2) P).toReal
  have h10 : (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 1) (fun x : Fin 3 → Fin 2 ↦ x 0) P).toReal =
      m01 := congrArg ENNReal.toReal
    (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
  have h21 : (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 2) (fun x : Fin 3 → Fin 2 ↦ x 1) P).toReal =
      m12 := congrArg ENNReal.toReal
    (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
  have h20 : (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 2) (fun x : Fin 3 → Fin 2 ↦ x 0) P).toReal =
      m02 := congrArg ENNReal.toReal
    (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
  have g1 : (1 / 100 : ℝ) ≤ m12 - m02 := chainWitnessDist_mi_gap_12_02
  have g2 : (1 / 100 : ℝ) ≤ m01 - m12 := chainWitnessDist_mi_gap_01_12
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hfin3 i with rfl | rfl | rfl <;>
    rcases hfin3 j with rfl | rfl | rfl <;>
    rcases hfin3 k with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij
    | exact absurd rfl hjk
    | exact absurd rfl hik
    | (try rw [h10]); (try rw [h21]); (try rw [h20]);
        first
        | (rw [abs_of_nonneg (by linarith)]; linarith)
        | (rw [abs_of_nonpos (by linarith)]; linarith)

/-- End-to-end non-vacuity instantiation of `privateChain_guarantee` on `chainWitnessDist`. -/
theorem chainWitnessDist_privateChain_nonvacuous :
    (1 / 2 : ℝ) ≤ (privateChainMeasure (1 / 2) (1 / 100) (1 / 100) (1 / 2)
      isProbDist_chainWitnessDist).real
      {z | |privateChainEst 3 2 (1 / 2) (1 / 100) (1 / 100) (1 / 2) z -
        finiteShannonEntropy chainWitnessDist| ≤ (1 / 100 : ℝ) * 3} := by
  have h := privateChain_guarantee (by norm_num) (by norm_num)
    (α := 1 / 2) (ε := 1 / 100) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isChainGraph_pathGraph 3) isTreeStructured_chainWitnessDist chainWitnessDist_margin
  norm_num at h ⊢
  exact h

/-- End-to-end non-vacuity instantiation of `privateStar_guarantee` on `chainWitnessDist`. -/
theorem chainWitnessDist_privateStar_nonvacuous :
    (1 / 2 : ℝ) ≤ (privateStarMeasure (1 / 2) (1 / 100) (1 / 100) (1 / 2)
      isProbDist_chainWitnessDist).real
      {z | |privateStarEst 3 2 (1 / 2) (1 / 100) (1 / 100) (1 / 2) z -
        finiteShannonEntropy chainWitnessDist| ≤ (1 / 100 : ℝ) * 3} := by
  have hStar : IsStarGraph (SimpleGraph.pathGraph 3) 1 := by
    intro u v; rw [pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide
  have h := privateStar_guarantee (by norm_num) (by norm_num)
    (α := 1 / 2) (ε := 1 / 100) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hStar isTreeStructured_chainWitnessDist chainWitnessDist_margin
  norm_num at h ⊢
  exact h

/-- **Counterexample to Algorithm `\ref{alg:ternary}` Line 3 (`k = ⌈ℓ_h + ℓ_l⌉`)**: on `(0, 2)`
the pivot equals `2 = ℓ_h` (so `(k, ℓ_h)` fails to shrink `ℓ_h - ℓ_l`), and on `(1, 2)` the pivot
equals `3 > ℓ_h` (out of bounds of the prefix). -/
theorem buggyTernaryMidpoint_counterexample :
    Nat.ceil ((0 : ℝ) + 2) = 2 ∧ 2 < Nat.ceil ((1 : ℝ) + 2) := by
  norm_num

/-- Base-case branching rule of Algorithm `\ref{alg:markov_chain}` (`arxiv.tex` v1, Lines 4–10):
tests `cmiEst 0 1 2 > ε` first and outputs `[0, 2, 1]`. -/
def buggyChainBaseOrder (cmiEst : Fin 3 → Fin 3 → Fin 3 → ℝ) (ε : ℝ) : List (Fin 3) :=
  if cmiEst 0 1 2 > ε then [0, 2, 1]
  else if cmiEst 0 2 1 > ε then [0, 1, 2]
  else [1, 0, 2]

/-- **Counterexample to Algorithm `\ref{alg:markov_chain}` Lines 4–10**: when evaluated on
`chainWitnessDist` (whose true chain is `SimpleGraph.pathGraph 3`, i.e., `0 - 1 - 2`, with margin
`ε = 1 / 100`) using exact conditional mutual information `cmiEst a b c = I(X_a; X_b | X_c)`,
`buggyChainBaseOrder` outputs `[0, 2, 1]`, whose path graph is NOT `SimpleGraph.pathGraph 3`
(whereas `repairedChainOrder 3 cmiEst (1 / 100)` recovers `SimpleGraph.pathGraph 3`). -/
theorem buggyChainBaseOrder_wrong_graph :
    let P := isProbDist_chainWitnessDist.toPMF.toMeasure
    let exactCMI : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c ↦
      condMutualInfoRVReal (fun x : Fin 3 → Fin 2 ↦ x a) (fun x : Fin 3 → Fin 2 ↦ x b)
        (fun x : Fin 3 → Fin 2 ↦ x c) P
    chainGraphOfOrder (buggyChainBaseOrder exactCMI (1 / 100)) ≠ SimpleGraph.pathGraph 3 ∧
    chainGraphOfOrder (repairedChainOrder 3 exactCMI (1 / 100)) = SimpleGraph.pathGraph 3 := by
  intro P exactCMI
  have h12_02 := chainWitnessDist_mi_gap_12_02
  have hcmi012 : (1 / 100 : ℝ) < exactCMI 0 1 2 := by
    have hid := condMutualInfoRVReal_sub_eq_mutualInfoRV_sub
      (U := fun x : Fin 3 → Fin 2 ↦ x 0) (V := fun x : Fin 3 → Fin 2 ↦ x 1)
      (W := fun x : Fin 3 → Fin 2 ↦ x 2) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
    have hmem : (1 : Fin 3) ∈ ((isTree_pathGraph 3).uniquePath 0 2).support :=
      IsChainGraph.mem_uniquePath_of_lt (isTree_pathGraph 3) (RelIso.refl _)
        (by decide) (by decide)
    have h0 := isTreeStructured_chainWitnessDist.condMutualInfo_eq_zero_of_mem_uniquePath hmem
    have hcomm1 : (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0)
        (fun x : Fin 3 → Fin 2 ↦ x 1) P).toReal =
        (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 1)
        (fun x : Fin 3 → Fin 2 ↦ x 0) P).toReal :=
      congrArg ENNReal.toReal
        (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
    have h01_12 := chainWitnessDist_mi_gap_01_12
    have h012 : exactCMI 0 1 2 =
        (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0) (fun x : Fin 3 → Fin 2 ↦ x 1) P).toReal -
        (mutualInfoRV (fun x : Fin 3 → Fin 2 ↦ x 0) (fun x : Fin 3 → Fin 2 ↦ x 2) P).toReal := by
      dsimp [exactCMI]; linarith
    linarith
  have hbug : buggyChainBaseOrder exactCMI (1 / 100) = [0, 2, 1] := by
    rw [buggyChainBaseOrder, ite_eq_left hcmi012]
  have hneq : chainGraphOfOrder ([0, 2, 1] : List (Fin 3)) ≠ SimpleGraph.pathGraph 3 := by
    intro heq
    have hadj : (chainGraphOfOrder ([0, 2, 1] : List (Fin 3))).Adj 0 2 := by
      rw [chainGraphOfOrder_adj]
      refine ⟨by decide, by decide⟩
    rw [heq, pathGraph_adj] at hadj
    rcases hadj with h | h <;> simp at h
  have hrep : chainGraphOfOrder (repairedChainOrder 3 exactCMI (1 / 100)) =
      SimpleGraph.pathGraph 3 := by
    refine (repairedChainOrder_correct (isChainGraph_pathGraph 3)
      isTreeStructured_chainWitnessDist (by norm_num : (0 : ℝ) < 1 / 100)
      chainWitnessDist_margin exactCMI fun a b c _ _ _ ↦ ?_).2.2
    dsimp [exactCMI]
    rw [sub_self, abs_zero]
    norm_num
  exact ⟨hbug ▸ hneq, hrep⟩

/-- **Counterexample to Algorithm `\ref{alg:star}` Lines 2–5 with `ε`-error estimates**: if pair
mutual informations are estimated with additive error `ε` (rather than `< ε / 4`), then even when
`I(X_1; X_0) - I(X_0; X_2) = ε`, the estimates `miEst 0 1 = I(X_0; X_1) - ε` and
`miEst 0 2 = I(X_0; X_2) + ε` satisfy `|miEst u v - I(X_u; X_v)| ≤ ε` while reversing the
comparison `miEst 0 1 < miEst 0 2` at leaf `0`. -/
theorem buggyStarStep_eps_tie (mi01 mi02 ε : ℝ) (hε : 0 < ε) (hgap : mi01 - mi02 = ε) :
    let miEst01 := mi01 - ε
    let miEst02 := mi02 + ε
    |miEst01 - mi01| ≤ ε ∧ |miEst02 - mi02| ≤ ε ∧ miEst01 < miEst02 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show mi01 - ε - mi01 = -ε by ring, abs_neg, abs_of_pos hε]
  · rw [show mi02 + ε - mi02 = ε by ring, abs_of_pos hε]
  · linarith

end WitnessesAndErrata

end Papers.arxiv_2305_07751
end
