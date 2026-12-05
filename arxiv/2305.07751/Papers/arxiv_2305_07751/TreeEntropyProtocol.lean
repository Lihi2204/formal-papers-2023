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

public import Papers.arxiv_2305_07751.GeneralChowLiuAndMST
public import Papers.arxiv_2305_07751.CRTComponentEstimator
public import Papers.arxiv_2305_07751.PrivateMutualInfoEstimator

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Algorithm 1 (`alg:fastmst`): 1-Bit $\alpha$-LDP Tree Entropy Protocol and Accuracy Guarantee

Formalization of Algorithm 1 (`alg:fastmst`), its user-level 1-bit $\alpha$-locally
differentially private transcript channel (`fastMSTTranscriptChannel`), and its pure $\alpha$-LDP,
$1$-bit communication, and $(\varepsilon d, 1 - \delta)$ accuracy guarantees from Section 5.2 and
Appendix B of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed (*Private and
Communication-Efficient Algorithms for Entropy Estimation*, `arXiv:2305.07751v1`).

## Main declarations

- **Algorithm 1 parameters, discretization, estimator & query counters**:
  `Papers.arxiv_2305_07751.fastMSTInnerEps`,
  `Papers.arxiv_2305_07751.fastMSTInnerDelta`,
  `Papers.arxiv_2305_07751.fastMSTLevels`,
  `Papers.arxiv_2305_07751.fastMSTBfsCap`,
  `Papers.arxiv_2305_07751.fastMSTRepeats`,
  `Papers.arxiv_2305_07751.fastMSTMargSamples`,
  `Papers.arxiv_2305_07751.fastMSTEdgeBatchSamples`,
  `Papers.arxiv_2305_07751.discretizeWeight`,
  `Papers.arxiv_2305_07751.fastMSTRawEdgeMI`,
  `Papers.arxiv_2305_07751.fastMSTEst`,
  `Papers.arxiv_2305_07751.fastMSTEdgeQueries`,
  `Papers.arxiv_2305_07751.fastMSTTotalSamples`.
- **Pairwise marginal & product transcript / CRT randomness measures**:
  `Papers.arxiv_2305_07751.measurableSet_of_countable'`,
  `Papers.arxiv_2305_07751.pairMarginalFin`,
  `Papers.arxiv_2305_07751.isProbDist_pairMarginalFin`,
  `Papers.arxiv_2305_07751.finiteMutualInfo_pairMarginalFin`,
  `Papers.arxiv_2305_07751.out_fst_ne_snd_of_mem_top_edgeFinset`,
  `Papers.arxiv_2305_07751.fastMSTMargMeasure`,
  `Papers.arxiv_2305_07751.fastMSTEdgeMeasure`,
  `Papers.arxiv_2305_07751.fastMSTCRTMeasure`,
  `Papers.arxiv_2305_07751.fastMSTMeasure`.
- **Pure $\alpha$-LDP & 1-bit communication guarantee**:
  `Papers.arxiv_2305_07751.fastMSTTranscriptChannel`,
  `Papers.arxiv_2305_07751.FastMSTUserAdj`,
  `Papers.arxiv_2305_07751.fastMST_isPureDP`.
- **Accuracy guarantee (`thm:det_joint`, accuracy part)**:
  `Papers.arxiv_2305_07751.fastMST_guarantee`.

## Source correspondence

- Section 5.2, Algorithm 1 (`alg:fastmst`):
  `fastMSTEst`, `fastMSTTranscriptChannel`, `fastMST_isPureDP`.
- Section 5.2, Theorem `\ref{thm:det_joint}` (accuracy guarantee):
  `fastMST_guarantee`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Algorithm 1 Parameters, Discretization, and Estimator -/

section ProtocolDefinitions

/-- Every subset of a countable measurable space with measurable singletons is measurable. -/
lemma measurableSet_of_countable' {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s :=
  (Set.to_countable s).measurableSet

private lemma measurableSingletonClass_pi' {ι : Type*} [Finite ι] {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (ι → α) := by
  cases nonempty_fintype ι
  refine ⟨fun g ↦ ?_⟩
  have heq : ({g} : Set (ι → α)) = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' {g i} := by
    ext f; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton (g i))

private lemma measurableSet_pi_countable' {ι : Type*} [Finite ι] {α : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (s : Set (ι → α)) : MeasurableSet s := by
  have : MeasurableSingletonClass (ι → α) := measurableSingletonClass_pi'
  exact (Set.to_countable s).measurableSet

private lemma edgeSet_fromEdgeSet_of_subset'' {V : Type*} {G : SimpleGraph V}
    {s : Set (Sym2 V)} (hsub : s ⊆ G.edgeSet) :
    (fromEdgeSet s).edgeSet = s := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  exact Set.sep_eq_self_iff_mem_true.mpr fun e he ↦ G.not_isDiag_of_mem_edgeSet (hsub he)

/-- Rescaled per-coordinate / per-level error budget
$\varepsilon' = \frac{\varepsilon}{5(1 + \log c)}$. -/
def fastMSTInnerEps (c : ℕ) (ε : ℝ) : ℝ := ε / (5 * (1 + Real.log c))

/-- Unfolding formula for `fastMSTInnerEps`. -/
lemma fastMSTInnerEps_def (c : ℕ) (ε : ℝ) :
    fastMSTInnerEps c ε = ε / (5 * (1 + Real.log c)) := rfl

/-- Rescaled stage confidence budget $\delta' = \delta / 3$. -/
def fastMSTInnerDelta (δ : ℝ) : ℝ := δ / 3

/-- Unfolding formula for `fastMSTInnerDelta`. -/
lemma fastMSTInnerDelta_def (δ : ℝ) : fastMSTInnerDelta δ = δ / 3 := rfl

/-- Number of threshold levels $M = \lceil 2 \log c / \varepsilon' \rceil$ in Algorithm 1. -/
def fastMSTLevels (c : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log c / fastMSTInnerEps c ε)

/-- Unfolding formula for `fastMSTLevels`. -/
lemma fastMSTLevels_def (c : ℕ) (ε : ℝ) :
    fastMSTLevels c ε = Nat.ceil (2 * Real.log c / fastMSTInnerEps c ε) := rfl

/-- BFS component-size truncation cap $K = \lfloor 2 / \varepsilon' \rfloor$ in Algorithm 1. -/
def fastMSTBfsCap (c : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (2 / fastMSTInnerEps c ε)

/-- Unfolding formula for `fastMSTBfsCap`. -/
lemma fastMSTBfsCap_def (c : ℕ) (ε : ℝ) :
    fastMSTBfsCap c ε = Nat.floor (2 / fastMSTInnerEps c ε) := rfl

/-- Number of CRT trials $R = \lceil \log(2(M + 1) / \delta') / \varepsilon'^2 \rceil$ per level. -/
def fastMSTRepeats (c : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 * ((fastMSTLevels c ε : ℝ) + 1) / fastMSTInnerDelta δ) /
    (fastMSTInnerEps c ε) ^ 2)

/-- Unfolding formula for `fastMSTRepeats`. -/
lemma fastMSTRepeats_def (c : ℕ) (ε δ : ℝ) :
    fastMSTRepeats c ε δ =
      Nat.ceil (Real.log (2 * ((fastMSTLevels c ε : ℝ) + 1) / fastMSTInnerDelta δ) /
        (fastMSTInnerEps c ε) ^ 2) := rfl

/-- Number of 1-bit $\alpha$-LDP user samples per marginal entropy estimate in Algorithm 1. -/
def fastMSTMargSamples (d c : ℕ) (α ε δ : ℝ) : ℕ :=
  privateEntropySampleCount c α (fastMSTInnerEps c ε) (fastMSTInnerDelta δ / d)

/-- Unfolding formula for `fastMSTMargSamples`. -/
lemma fastMSTMargSamples_def (d c : ℕ) (α ε δ : ℝ) :
    fastMSTMargSamples d c α ε δ =
      privateEntropySampleCount c α (fastMSTInnerEps c ε) (fastMSTInnerDelta δ / d) := rfl

/-- Batch size per sub-estimator for each queried edge mutual information estimate in
Algorithm 1. -/
def fastMSTEdgeBatchSamples (d c : ℕ) (α ε δ : ℝ) : ℕ :=
  privateMISampleCountPerBatch c α (fastMSTInnerEps c ε / 2)
    (fastMSTInnerDelta δ / ((d * (d - 1) / 2 : ℕ) : ℝ))

/-- Unfolding formula for `fastMSTEdgeBatchSamples`. -/
lemma fastMSTEdgeBatchSamples_def (d c : ℕ) (α ε δ : ℝ) :
    fastMSTEdgeBatchSamples d c α ε δ =
      privateMISampleCountPerBatch c α (fastMSTInnerEps c ε / 2)
        (fastMSTInnerDelta δ / ((d * (d - 1) / 2 : ℕ) : ℝ)) := rfl

/-- Discretization map rounding any real edge weight into
$\{0, \varepsilon', \ldots, M\varepsilon'\}$. -/
def discretizeWeight (ε' : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  (min M (Nat.floor (max 0 x / ε')) : ℝ) * ε'

/-- Unfolding formula for `discretizeWeight`. -/
lemma discretizeWeight_def (ε' : ℝ) (M : ℕ) (x : ℝ) :
    discretizeWeight ε' M x = (min M (Nat.floor (max 0 x / ε')) : ℝ) * ε' := rfl

private lemma thresholdGraph_discretizeWeight_eq {V : Type*} (w : Sym2 V → ℝ) {ε' : ℝ}
    (hε' : 0 < ε') (M m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    thresholdGraph (fun e ↦ discretizeWeight ε' M (w e)) ((m : ℝ) * ε') =
      thresholdGraph w ((m : ℝ) * ε') := by
  ext u v
  simp only [thresholdGraph_adj, discretizeWeight_def]
  refine and_congr_right fun _ ↦ ?_
  rw [mul_le_mul_iff_left₀ hε', le_min_iff, Nat.cast_le, Nat.cast_le, iff_true_intro hmM,
    true_and, Nat.le_floor_iff (div_nonneg (le_max_left 0 _) hε'.le), le_div_iff₀ hε', le_max_iff]
  have hm_pos : (0 : ℝ) < (m : ℝ) * ε' := mul_pos (Nat.cast_pos.mpr hm1) hε'
  exact ⟨fun h ↦ h.resolve_left (not_le_of_gt hm_pos), fun h ↦ Or.inr h⟩

private lemma abs_sub_discretizeWeight_le {x y ε' : ℝ} (hε' : 0 < ε') {M : ℕ}
    (hx0 : 0 ≤ x) (hxM : x ≤ (M : ℝ) * ε') (hxy : |y - x| ≤ ε' / 2) :
    |x - discretizeWeight ε' M y| ≤ 3 / 2 * ε' := by
  let y₀ := max 0 y
  have hy₀_nn : 0 ≤ y₀ := le_max_left 0 y
  have hyx : |y₀ - x| ≤ ε' / 2 := by
    rw [abs_sub_le_iff] at hxy ⊢
    rcases le_total 0 y with hy | hy
    · have hy₀ : y₀ = y := max_eq_right hy
      rw [hy₀]; exact hxy
    · have hy₀ : y₀ = 0 := max_eq_left hy
      rw [hy₀]; constructor <;> linarith
  let k := Nat.floor (y₀ / ε')
  rw [discretizeWeight_def]
  rcases le_total k M with hkM | hMk
  · have hmin : (min M k : ℝ) = (k : ℝ) := by exact_mod_cast min_eq_right hkM
    rw [hmin]
    have hk_lo : (k : ℝ) * ε' ≤ y₀ := (le_div_iff₀ hε').mp (Nat.floor_le (div_nonneg hy₀_nn hε'.le))
    have hk_hi : y₀ < ((k : ℝ) + 1) * ε' := by
      rw [← div_lt_iff₀ hε']; exact Nat.lt_floor_add_one (y₀ / ε')
    have hyk : |y₀ - (k : ℝ) * ε'| ≤ ε' := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have htri : |x - (k : ℝ) * ε'| ≤ |x - y₀| + |y₀ - (k : ℝ) * ε'| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (x - y₀) (y₀ - (k : ℝ) * ε')
    rw [abs_sub_comm x y₀] at htri
    linarith
  · have hmin : (min M k : ℝ) = (M : ℝ) := by exact_mod_cast min_eq_left hMk
    rw [hmin]
    have hM_le : (M : ℝ) * ε' ≤ y₀ := by
      have h1 : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMk
      exact (mul_le_mul_of_nonneg_right h1 hε'.le).trans
        ((le_div_iff₀ hε').mp (Nat.floor_le (div_nonneg hy₀_nn hε'.le)))
    have hxm : |x - (M : ℝ) * ε'| ≤ |y₀ - x| := by
      rw [abs_sub_comm x ((M : ℝ) * ε'), abs_of_nonneg (sub_nonneg.mpr hxM),
        abs_of_nonneg (sub_nonneg.mpr (hxM.trans hM_le))]
      linarith
    linarith

/-- Raw private mutual information estimate on `Sym2 (Fin d)` extracted from edge-batch
transcripts `ωEdge`. -/
def fastMSTRawEdgeMI (d c : ℕ) (α : ℝ) (nEdge : ℕ)
    (ωEdge : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
      (Fin nEdge → RademacherObs c) × (Fin nEdge → RademacherObs c) ×
        (Fin nEdge → RademacherObs (c * c)))
    (e : Sym2 (Fin d)) : ℝ :=
  @dite ℝ (e ∈ (⊤ : SimpleGraph (Fin d)).edgeFinset) (Classical.propDecidable _)
    (fun h ↦ rademacherMutualInfoEst c α nEdge (ωEdge ⟨e, h⟩))
    (fun _ ↦ 0)

/-- Unfolding formula for `fastMSTRawEdgeMI`. -/
lemma fastMSTRawEdgeMI_def (d c : ℕ) (α : ℝ) (nEdge : ℕ)
    (ωEdge : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
      (Fin nEdge → RademacherObs c) × (Fin nEdge → RademacherObs c) ×
        (Fin nEdge → RademacherObs (c * c)))
    (e : Sym2 (Fin d)) :
    fastMSTRawEdgeMI d c α nEdge ωEdge e =
      @dite ℝ (e ∈ (⊤ : SimpleGraph (Fin d)).edgeFinset) (Classical.propDecidable _)
        (fun h ↦ rademacherMutualInfoEst c α nEdge (ωEdge ⟨e, h⟩))
        (fun _ ↦ 0) := rfl

/-- Full Algorithm 1 (`alg:fastmst`) estimator $\hat{H}$ mapping marginal transcripts `ωMarg`,
pairwise mutual information transcripts `ωEdge`, and internal CRT samples `ωCRT` to $\mathbb{R}$. -/
noncomputable def fastMSTEst (d c : ℕ) (α ε δ : ℝ)
    (z : ((Fin d → (Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) ×
      (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ)) : ℝ :=
  let _ := Classical.propDecidable
  let ε' := fastMSTInnerEps c ε
  let M := fastMSTLevels c ε
  let K := fastMSTBfsCap c ε
  let R := fastMSTRepeats c ε δ
  let nMarg := fastMSTMargSamples d c α ε δ
  let nEdge := fastMSTEdgeBatchSamples d c α ε δ
  let sHat := ∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.1 v)
  let rawMI := fastMSTRawEdgeMI d c α nEdge z.1.2
  let wHat := ε' * (M : ℝ) * (d : ℝ) -
    ε' * ∑ m : Fin M,
      crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')) K R (z.2 m)
  sHat - wHat

/-- Unfolding formula for `fastMSTEst`. -/
lemma fastMSTEst_def (d c : ℕ) (α ε δ : ℝ)
    (z : ((Fin d → (Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) ×
      (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ)) :
    fastMSTEst d c α ε δ z =
      let _ := Classical.propDecidable
      let ε' := fastMSTInnerEps c ε
      let M := fastMSTLevels c ε
      let K := fastMSTBfsCap c ε
      let R := fastMSTRepeats c ε δ
      let nMarg := fastMSTMargSamples d c α ε δ
      let nEdge := fastMSTEdgeBatchSamples d c α ε δ
      let sHat := ∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.1 v)
      let rawMI := fastMSTRawEdgeMI d c α nEdge z.1.2
      let wHat := ε' * (M : ℝ) * (d : ℝ) -
        ε' * ∑ m : Fin M,
          crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')) K R (z.2 m)
      sHat - wHat := rfl

/-- Pairwise marginal distribution on `Fin c × Fin c` for coordinates `(u, v)`. -/
def pairMarginalFin {d c : ℕ} (p : (Fin d → Fin c) → ℝ) (u v : Fin d)
    (ab : Fin c × Fin c) : ℝ :=
  pairMarginal p u v ab.1 ab.2

private lemma pairMarginalFin_apply {d c : ℕ} (p : (Fin d → Fin c) → ℝ) (u v : Fin d)
    (a b : Fin c) : pairMarginalFin p u v (a, b) = pairMarginal p u v a b := rfl

/-- `pairMarginalFin p u v` is a probability distribution whenever `p` is a probability
distribution and `u ≠ v`. -/
lemma isProbDist_pairMarginalFin {d c : ℕ} {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) {u v : Fin d} (_huv : u ≠ v) :
    IsProbDist (pairMarginalFin p u v) := by
  rw [isProbDist_iff]
  refine ⟨fun ab ↦ pairMarginal_nonneg hp.nonneg u v ab.1 ab.2, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [pairMarginalFin_apply, sum_pairMarginal_right p u v]
  exact (sum_nodeMarginal p u).trans hp.sum_eq_one

/-- Mutual information of `pairMarginalFin p u v` agrees with `edgeMutualInfo p s(u, v)`. -/
lemma finiteMutualInfo_pairMarginalFin {d c : ℕ} {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) {u v : Fin d} (huv : u ≠ v) :
    finiteMutualInfo (pairMarginalFin p u v) = edgeMutualInfo p s(u, v) := by
  let _ : MeasurableSpace (Fin c) := ⊤
  have _ : MeasurableSingletonClass (Fin c) := ⟨fun _ ↦ trivial⟩
  have h1 := toReal_mutualInfoRV_eq_finiteMutualInfo (isProbDist_pairMarginalFin hp huv)
  have h2 := toReal_mutualInfoRV_eq_edgeMutualInfo_of_isProbDist hp u v
  rw [← h1, ← h2, toReal_mutualInfoRV_eq_add_sub_joint Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, toReal_mutualInfoRV_eq_add_sub_joint
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hf : shannonEntropyRVReal (Prod.fst : Fin c × Fin c → Fin c)
      (isProbDist_pairMarginalFin hp huv).toPMF.toMeasure =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ x u) hp.toPMF.toMeasure := by
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg Real.negMulLog ?_
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
      ← Measure.real, (isProbDist_pairMarginalFin hp huv).measureReal_toMeasure_toPMF_eq_sum,
      Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
      ← Measure.real, hp.measureReal_toMeasure_toPMF_eq_sum, Fintype.sum_prod_type]
    have hL : (∑ x : Fin c, ∑ y : Fin c,
        (Prod.fst ⁻¹' ({a} : Set (Fin c))).indicator (pairMarginalFin p u v) (x, y)) =
        nodeMarginal p u a := by
      calc (∑ x : Fin c, ∑ y : Fin c,
            (Prod.fst ⁻¹' ({a} : Set (Fin c))).indicator (pairMarginalFin p u v) (x, y))
          = ∑ x : Fin c, if x = a then ∑ y : Fin c, pairMarginal p u v x y else 0 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hx : x = a <;> simp [hx, pairMarginalFin_apply]
        _ = nodeMarginal p u a := by
              rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]
              exact sum_pairMarginal_right p u v a
    rw [hL, nodeMarginal_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x u = a <;> simp [hx]
  have hs : shannonEntropyRVReal (Prod.snd : Fin c × Fin c → Fin c)
      (isProbDist_pairMarginalFin hp huv).toPMF.toMeasure =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ x v) hp.toPMF.toMeasure := by
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg Real.negMulLog ?_
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
      ← Measure.real, (isProbDist_pairMarginalFin hp huv).measureReal_toMeasure_toPMF_eq_sum,
      Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
      ← Measure.real, hp.measureReal_toMeasure_toPMF_eq_sum, Fintype.sum_prod_type]
    have hL : (∑ x : Fin c, ∑ y : Fin c,
        (Prod.snd ⁻¹' ({b} : Set (Fin c))).indicator (pairMarginalFin p u v) (x, y)) =
        nodeMarginal p v b := by
      calc (∑ x : Fin c, ∑ y : Fin c,
            (Prod.snd ⁻¹' ({b} : Set (Fin c))).indicator (pairMarginalFin p u v) (x, y))
          = ∑ x : Fin c, pairMarginal p u v x b := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_eq_single b (fun y _ hy ↦ by simp [hy])
                (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
              simp [pairMarginalFin_apply]
        _ = nodeMarginal p v b := sum_pairMarginal_left p u v b
    rw [hL, nodeMarginal_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x v = b <;> simp [hx]
  have hj : shannonEntropyRVReal (fun z : Fin c × Fin c ↦ (z.1, z.2))
      (isProbDist_pairMarginalFin hp huv).toPMF.toMeasure =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ (x u, x v)) hp.toPMF.toMeasure := by
    rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
      shannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg Real.negMulLog ?_
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, b)),
      ← Measure.real, (isProbDist_pairMarginalFin hp huv).measureReal_toMeasure_toPMF_eq_sum,
      Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, b)),
      ← Measure.real, hp.measureReal_toMeasure_toPMF_eq_sum, Fintype.sum_prod_type]
    have hL : (∑ x : Fin c, ∑ y : Fin c,
        ((fun z : Fin c × Fin c ↦ (z.1, z.2)) ⁻¹' ({(a, b)} : Set (Fin c × Fin c))).indicator
          (pairMarginalFin p u v) (x, y)) =
        pairMarginal p u v a b := by
      rw [Finset.sum_eq_single a
        (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
        (fun ha ↦ (ha (Finset.mem_univ a)).elim),
        Finset.sum_eq_single b (fun y _ hy ↦ by simp [hy])
        (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
      simp [pairMarginalFin_apply]
    rw [hL, pairMarginal_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x u = a ∧ x v = b <;> simp [hx, Prod.ext_iff]
  rw [hf, hs, hj]

/-- Marginal 1-bit $\alpha$-LDP transcript product measure across all $d$ coordinates. -/
noncomputable def fastMSTMargMeasure {d c : ℕ} (α ε δ : ℝ) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) :
    Measure (Fin d → (Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c)) :=
  Measure.pi fun v : Fin d ↦
    rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v) (fastMSTMargSamples d c α ε δ)

/-- Unfolding formula for `fastMSTMargMeasure`. -/
lemma fastMSTMargMeasure_def {d c : ℕ} (α ε δ : ℝ) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) :
    fastMSTMargMeasure α ε δ hp =
      Measure.pi fun v : Fin d ↦
        rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v) (fastMSTMargSamples d c α ε δ) :=
  rfl

/-- Endpoints of `Quot.out` of any edge in the complete graph on `Fin d` are distinct. -/
lemma out_fst_ne_snd_of_mem_top_edgeFinset {d : ℕ}
    (e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset) :
    e.1.out.1 ≠ e.1.out.2 := by
  have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
  have hadj := (⊤ : SimpleGraph (Fin d)).mem_edgeFinset.mp e.2
  rwa [← hout] at hadj

/-- Pairwise 1-bit $\alpha$-LDP transcript product measure across all unordered pairs in $K_d$. -/
noncomputable def fastMSTEdgeMeasure {d c : ℕ} (α ε δ : ℝ) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) :
    Measure (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
      (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
      (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
      (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c))) :=
  Measure.pi fun e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset ↦
    rademacherMutualInfoMeasure c α
      (isProbDist_pairMarginalFin hp (out_fst_ne_snd_of_mem_top_edgeFinset e))
      (fastMSTEdgeBatchSamples d c α ε δ)

/-- Unfolding formula for `fastMSTEdgeMeasure`. -/
lemma fastMSTEdgeMeasure_def {d c : ℕ} (α ε δ : ℝ) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) :
    fastMSTEdgeMeasure α ε δ hp =
      Measure.pi fun e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset ↦
        rademacherMutualInfoMeasure c α
          (isProbDist_pairMarginalFin hp (out_fst_ne_snd_of_mem_top_edgeFinset e))
          (fastMSTEdgeBatchSamples d c α ε δ) :=
  rfl

/-- Internal server CRT randomness measure across $M$ levels and $R$ trials. -/
noncomputable def fastMSTCRTMeasure (d c : ℕ) (ε δ : ℝ) :
    Measure (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ) :=
  if hd : 0 < d then
    let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    Measure.pi fun _ : Fin (fastMSTLevels c ε) ↦
      Measure.pi fun _ : Fin (fastMSTRepeats c ε δ) ↦
        ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure
  else 0

/-- Unfolding formula for `fastMSTCRTMeasure`. -/
lemma fastMSTCRTMeasure_def (d c : ℕ) [NeZero d] (ε δ : ℝ) :
    fastMSTCRTMeasure d c ε δ =
      Measure.pi fun _ : Fin (fastMSTLevels c ε) ↦
        Measure.pi fun _ : Fin (fastMSTRepeats c ε δ) ↦
          ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure :=
  dite_eq_left (NeZero.pos d)

/-- Full joint probability measure of Algorithm 1 over marginal transcripts, edge transcripts, and
internal CRT randomness. -/
noncomputable def fastMSTMeasure {d c : ℕ} (α ε δ : ℝ) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) :
    Measure (((Fin d → (Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) ×
      (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ)) :=
  ((fastMSTMargMeasure α ε δ hp).prod (fastMSTEdgeMeasure α ε δ hp)).prod
    (fastMSTCRTMeasure d c ε δ)

/-- Unfolding formula for `fastMSTMeasure`. -/
lemma fastMSTMeasure_def {d c : ℕ} (α ε δ : ℝ) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) :
    fastMSTMeasure α ε δ hp =
      ((fastMSTMargMeasure α ε δ hp).prod (fastMSTEdgeMeasure α ε δ hp)).prod
        (fastMSTCRTMeasure d c ε δ) :=
  rfl

instance fastMSTMargMeasure_isProbabilityMeasure {d c : ℕ} (α ε δ : ℝ)
    {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (fastMSTMargMeasure α ε δ hp) := by
  rw [fastMSTMargMeasure_def]; infer_instance

instance fastMSTEdgeMeasure_isProbabilityMeasure {d c : ℕ} (α ε δ : ℝ)
    {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (fastMSTEdgeMeasure α ε δ hp) := by
  rw [fastMSTEdgeMeasure_def]; infer_instance

instance fastMSTCRTMeasure_isProbabilityMeasure (d c : ℕ) [NeZero d] (ε δ : ℝ) :
    IsProbabilityMeasure (fastMSTCRTMeasure d c ε δ) := by
  rw [fastMSTCRTMeasure_def]; infer_instance

instance fastMSTMeasure_isProbabilityMeasure {d c : ℕ} [NeZero d] (α ε δ : ℝ)
    {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (fastMSTMeasure α ε δ hp) := by
  rw [fastMSTMeasure_def]; infer_instance

/-- Helper packing a 3-batch edge sample tuple into a dependent function over `Fin 3`. -/
def mkEdgeTriple {β : Fin 3 → Type*} (x₀ : β 0) (x₁ : β 1) (x₂ : β 2) :
    ∀ b : Fin 3, β b
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

/-- Full user-level transcript channel of Algorithm 1 across all disjoint marginal batches
(`d * nMarg` users with alphabet `Fin c`) and 3-batch edge MI blocks (`|E(K_d)| * 3 * nEdge`
users with alphabets `Fin c`, `Fin c`, `Fin (c * c)`), where every user transmits a single
bit `Bool` (`HasCommBits 1`). -/
def fastMSTTranscriptChannel (d c : ℕ) (α ε δ : ℝ)
    (S : (Fin d → Fin (fastMSTMargSamples d c α ε δ) → Fin c) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin (c * c))))
    (T : (Fin d → Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) : ℝ :=
  (∏ v : Fin d, rademacherProdChannel c α (fastMSTMargSamples d c α ε δ) (S.1 v) (T.1 v)) *
    ∏ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
      rademacherMultiBatchChannel 3 ![c, c, c * c] α (fastMSTEdgeBatchSamples d c α ε δ)
        (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2)
        (mkEdgeTriple (T.2 e).1 (T.2 e).2.1 (T.2 e).2.2)

/-- Unfolding formula for `fastMSTTranscriptChannel`. -/
lemma fastMSTTranscriptChannel_def (d c : ℕ) (α ε δ : ℝ)
    (S : (Fin d → Fin (fastMSTMargSamples d c α ε δ) → Fin c) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin (c * c))))
    (T : (Fin d → Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) :
    fastMSTTranscriptChannel d c α ε δ S T =
      (∏ v : Fin d, rademacherProdChannel c α (fastMSTMargSamples d c α ε δ) (S.1 v) (T.1 v)) *
        ∏ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
          rademacherMultiBatchChannel 3 ![c, c, c * c] α (fastMSTEdgeBatchSamples d c α ε δ)
            (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2)
            (mkEdgeTriple (T.2 e).1 (T.2 e).2.1 (T.2 e).2.2) :=
  rfl

/-- Single-user dataset adjacency across all disjoint user batches of Algorithm 1. -/
def FastMSTUserAdj (d c : ℕ) (α ε δ : ℝ)
    (S S' : (Fin d → Fin (fastMSTMargSamples d c α ε δ) → Fin c) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → Fin (c * c)))) : Prop :=
  (S.2 = S'.2 ∧ ∃ v₀ : Fin d,
    (∀ v : Fin d, v ≠ v₀ → S.1 v = S'.1 v) ∧ AdjacentDatasets (S.1 v₀) (S'.1 v₀)) ∨
  (S.1 = S'.1 ∧ ∃ e₀ : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
    (∀ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset, e ≠ e₀ → S.2 e = S'.2 e) ∧
      MultiBatchAdjacent ![c, c, c * c] (fastMSTEdgeBatchSamples d c α ε δ)
        (mkEdgeTriple (S.2 e₀).1 (S.2 e₀).2.1 (S.2 e₀).2.2)
        (mkEdgeTriple (S'.2 e₀).1 (S'.2 e₀).2.1 (S'.2 e₀).2.2))

/-- Number of distinct unordered edge mutual information queries made by Algorithm 1 across all
$M$ threshold levels and $R$ CRT trials (bounded both by the sum of truncated BFS edge checks
and by $\binom{d}{2}$ via per-pair caching). -/
noncomputable def fastMSTEdgeQueries (d c : ℕ) (α ε δ : ℝ)
    (z : ((Fin d → (Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) ×
      (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ)) : ℕ :=
  let _ := Classical.propDecidable
  let ε' := fastMSTInnerEps c ε
  let K := fastMSTBfsCap c ε
  let rawMI := fastMSTRawEdgeMI d c α (fastMSTEdgeBatchSamples d c α ε δ) z.1.2
  min (d * (d - 1) / 2)
    (∑ m : Fin (fastMSTLevels c ε), ∑ r : Fin (fastMSTRepeats c ε δ),
      (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')).bfsQueueEdgeChecksLoop
        (fun _ ↦ false) (min K (z.2 m r).2) [(z.2 m r).1] {(z.2 m r).1})

/-- Unfolding formula for `fastMSTEdgeQueries`. -/
lemma fastMSTEdgeQueries_def (d c : ℕ) (α ε δ : ℝ)
    (z : ((Fin d → (Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) ×
      (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ)) :
    fastMSTEdgeQueries d c α ε δ z =
      let _ := Classical.propDecidable
      let ε' := fastMSTInnerEps c ε
      let K := fastMSTBfsCap c ε
      let rawMI := fastMSTRawEdgeMI d c α (fastMSTEdgeBatchSamples d c α ε δ) z.1.2
      min (d * (d - 1) / 2)
        (∑ m : Fin (fastMSTLevels c ε), ∑ r : Fin (fastMSTRepeats c ε δ),
          (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')).bfsQueueEdgeChecksLoop
            (fun _ ↦ false) (min K (z.2 m r).2) [(z.2 m r).1] {(z.2 m r).1}) :=
  rfl

/-- Total number of 1-bit $\alpha$-LDP user samples requested by Algorithm 1 on outcome `z`. -/
noncomputable def fastMSTTotalSamples (d c : ℕ) (α ε δ : ℝ)
    (z : ((Fin d → (Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) ×
      (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ)) : ℕ :=
  d * fastMSTMargSamples d c α ε δ +
    3 * fastMSTEdgeBatchSamples d c α ε δ * fastMSTEdgeQueries d c α ε δ z

/-- Unfolding formula for `fastMSTTotalSamples`. -/
lemma fastMSTTotalSamples_def (d c : ℕ) (α ε δ : ℝ)
    (z : ((Fin d → (Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
        (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)))) ×
      (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ)) :
    fastMSTTotalSamples d c α ε δ z =
      d * fastMSTMargSamples d c α ε δ +
        3 * fastMSTEdgeBatchSamples d c α ε δ * fastMSTEdgeQueries d c α ε δ z :=
  rfl

end ProtocolDefinitions

/-! ### 2. Pure $\alpha$-Local Differential Privacy and Accuracy Guarantee -/

section ProtocolGuarantees

/-- **Pure $\alpha$-local differential privacy of Algorithm 1**: for any $\alpha \ge 0$,
`fastMSTTranscriptChannel d c α ε δ` is a discrete Markov kernel with $1$-bit private user
communication (`HasCommBits (Y := Bool) 1`) and satisfies pure $\alpha$-differential privacy under
single-user replacement (`FastMSTUserAdj`). -/
theorem fastMST_isPureDP (d c : ℕ) {α : ℝ} (hα : 0 ≤ α) (ε δ : ℝ) :
    HasCommBits (Y := Bool) 1 ∧
      IsDiscreteMarkovKernel (fastMSTTranscriptChannel d c α ε δ) ∧
      IsPureDP (FastMSTUserAdj d c α ε δ) (fastMSTTranscriptChannel d c α ε δ) α := by
  let nM := fastMSTMargSamples d c α ε δ
  let nE := fastMSTEdgeBatchSamples d c α ε δ
  have hKM := rademacherProdChannel_isDiscreteMarkovKernel c α nM
  have hKE := rademacherMultiBatchChannel_isDiscreteMarkovKernel 3 ![c, c, c * c] α nE
  have hDPM := rademacherProdChannel_isPureDP c hα nM
  have hDPE := rademacherMultiBatchChannel_isPureDP 3 ![c, c, c * c] hα nE
  refine ⟨hasCommBits_bool, ?_, ?_⟩
  · rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun S T ↦ mul_nonneg
      (Finset.prod_nonneg fun v _ ↦ hKM.nonneg (S.1 v) (T.1 v))
      (Finset.prod_nonneg fun e _ ↦ hKE.nonneg _ _), fun S ↦ ?_⟩
    simp_rw [fastMSTTranscriptChannel_def]
    rw [Fintype.sum_prod_type]
    have hsum2 : ∀ T1 : Fin d → Fin nM → RademacherObs c,
        (∑ T2 : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
            (Fin nE → RademacherObs c) × (Fin nE → RademacherObs c) ×
              (Fin nE → RademacherObs (c * c)),
          (∏ v : Fin d, rademacherProdChannel c α nM (S.1 v) (T1 v)) *
            ∏ e, rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
              (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2)
              (mkEdgeTriple (T2 e).1 (T2 e).2.1 (T2 e).2.2)) =
        ∏ v : Fin d, rademacherProdChannel c α nM (S.1 v) (T1 v) := fun T1 ↦ by
      rw [← Finset.mul_sum]
      let e3 : (∀ b : Fin 3, Fin nE → RademacherObs (![c, c, c * c] b)) ≃
          ((Fin nE → RademacherObs c) × (Fin nE → RademacherObs c) ×
            (Fin nE → RademacherObs (c * c))) :=
        { toFun := fun f ↦ (f 0, f 1, f 2)
          invFun := fun t ↦ mkEdgeTriple t.1 t.2.1 t.2.2
          left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      have hprod2 : (∑ T2 : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
            (Fin nE → RademacherObs c) × (Fin nE → RademacherObs c) ×
              (Fin nE → RademacherObs (c * c)),
          ∏ e, rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
            (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2)
            (mkEdgeTriple (T2 e).1 (T2 e).2.1 (T2 e).2.2)) = 1 := by
        rw [← Fintype.prod_sum (fun (e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset)
            (t : (Fin nE → RademacherObs c) × (Fin nE → RademacherObs c) ×
              (Fin nE → RademacherObs (c * c))) ↦
          rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
            (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2)
            (mkEdgeTriple t.1 t.2.1 t.2.2))]
        refine Finset.prod_eq_one fun e _ ↦ ?_
        rw [← e3.sum_comp (fun t ↦ rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
          (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2)
          (mkEdgeTriple t.1 t.2.1 t.2.2))]
        have hcomp_eq : (fun f : (i : Fin 3) → Fin nE → RademacherObs (![c, c, c * c] i) ↦
            rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
              (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2)
              (mkEdgeTriple (e3 f).1 (e3 f).2.1 (e3 f).2.2)) =
            rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
              (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2) := by
          funext f
          congr 1
          funext i
          fin_cases i <;> rfl
        rw [hcomp_eq]
        exact hKE.sum_eq_one _
      rw [hprod2, mul_one]
    rw [Finset.sum_congr rfl fun T1 _ ↦ hsum2 T1]
    rw [← Fintype.prod_sum (fun v t ↦ rademacherProdChannel c α nM (S.1 v) t)]
    exact Finset.prod_eq_one fun v _ ↦ hKM.sum_eq_one (S.1 v)
  · rw [isPureDP_iff_pointwise]
    rintro S S' (⟨hS2, v₀, hrest1, hadj1⟩ | ⟨hS1, e₀, hrest2, hadj2⟩) T
    · simp_rw [fastMSTTranscriptChannel_def, hS2]
      have h2_nn : 0 ≤ ∏ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
          rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
            (mkEdgeTriple (S'.2 e).1 (S'.2 e).2.1 (S'.2 e).2.2)
            (mkEdgeTriple (T.2 e).1 (T.2 e).2.1 (T.2 e).2.2) :=
        Finset.prod_nonneg fun e _ ↦ hKE.nonneg _ _
      have h1_le : (∏ v : Fin d, rademacherProdChannel c α nM (S.1 v) (T.1 v)) ≤
          Real.exp α * ∏ v : Fin d, rademacherProdChannel c α nM (S'.1 v) (T.1 v) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
          Finset.prod_congr rfl fun v hv ↦ by rw [hrest1 v (Finset.ne_of_mem_erase hv)]]
        have hr_nn : 0 ≤ ∏ v ∈ Finset.univ.erase v₀,
            rademacherProdChannel c α nM (S'.1 v) (T.1 v) :=
          Finset.prod_nonneg fun v _ ↦ hKM.nonneg _ _
        exact (mul_le_mul_of_nonneg_right (hDPM.pointwise hadj1 (T.1 v₀)) hr_nn).trans_eq
          (mul_assoc _ _ _)
      exact (mul_le_mul_of_nonneg_right h1_le h2_nn).trans_eq (mul_assoc _ _ _)
    · simp_rw [fastMSTTranscriptChannel_def, hS1]
      have h1_nn : 0 ≤ ∏ v : Fin d, rademacherProdChannel c α nM (S'.1 v) (T.1 v) :=
        Finset.prod_nonneg fun v _ ↦ hKM.nonneg _ _
      have h2_le : (∏ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
            rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
              (mkEdgeTriple (S.2 e).1 (S.2 e).2.1 (S.2 e).2.2)
              (mkEdgeTriple (T.2 e).1 (T.2 e).2.1 (T.2 e).2.2)) ≤
          Real.exp α * ∏ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
            rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
              (mkEdgeTriple (S'.2 e).1 (S'.2 e).2.1 (S'.2 e).2.2)
              (mkEdgeTriple (T.2 e).1 (T.2 e).2.1 (T.2 e).2.2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
          Finset.prod_congr rfl fun e he ↦ by rw [hrest2 e (Finset.ne_of_mem_erase he)]]
        have hr_nn : 0 ≤ ∏ e ∈ Finset.univ.erase e₀,
            rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
              (mkEdgeTriple (S'.2 e).1 (S'.2 e).2.1 (S'.2 e).2.2)
              (mkEdgeTriple (T.2 e).1 (T.2 e).2.1 (T.2 e).2.2) :=
          Finset.prod_nonneg fun e _ ↦ hKE.nonneg _ _
        exact (mul_le_mul_of_nonneg_right (hDPE.pointwise hadj2 _) hr_nn).trans_eq
          (mul_assoc _ _ _)
      exact (mul_le_mul_of_nonneg_left h2_le h1_nn).trans_eq (mul_left_comm _ _ _)

/-- Parameter positivity, level-count, and CRT concentration properties for Algorithm 1. -/
lemma fastMSTParams_props {d c : ℕ} (_hd : 2 ≤ d) (hc : 2 ≤ c) {ε δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let ε' := fastMSTInnerEps c ε
    let δ' := fastMSTInnerDelta δ
    let M := fastMSTLevels c ε
    let R := fastMSTRepeats c ε δ
    0 < ε' ∧ ε' ≤ 1 / 2 ∧ ε' < Real.log c ∧
      0 < δ' ∧ δ' < 1 ∧ 0 < M ∧ 0 < R ∧
      2 * Real.log c ≤ (M : ℝ) * ε' ∧ (M : ℝ) * ε' ≤ 3 * Real.log c ∧
      2 * Real.exp (-2 * (R : ℝ) * ε' ^ 2) ≤ δ' / (M : ℝ) := by
  dsimp only
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogc : Real.log 2 ≤ Real.log c :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hc)
  have hlogc_gt : (1 / 2 : ℝ) < Real.log c := hlog2.trans_le hlogc
  have hden_ge : (5 : ℝ) ≤ 5 * (1 + Real.log c) := by linarith
  have hε'_pos : 0 < fastMSTInnerEps c ε := by
    rw [fastMSTInnerEps_def]; exact div_pos hε₀ (by positivity)
  have hε'_le : fastMSTInnerEps c ε ≤ 1 / 10 := by
    rw [fastMSTInnerEps_def, div_le_iff₀ (by positivity)]
    linarith
  have hε'_lt_logc : fastMSTInnerEps c ε < Real.log c := by linarith
  have hδ'_pos : 0 < fastMSTInnerDelta δ := by rw [fastMSTInnerDelta_def]; positivity
  have hδ'_lt : fastMSTInnerDelta δ < 1 := by rw [fastMSTInnerDelta_def]; linarith
  have hM_pos : 0 < fastMSTLevels c ε :=
    Nat.ceil_pos.mpr (div_pos (by positivity) hε'_pos)
  have hM_ge : 2 * Real.log c ≤ (fastMSTLevels c ε : ℝ) * fastMSTInnerEps c ε :=
    (div_le_iff₀ hε'_pos).mp (Nat.le_ceil _)
  have hM_le : (fastMSTLevels c ε : ℝ) * fastMSTInnerEps c ε ≤ 3 * Real.log c := by
    have hlt : (fastMSTLevels c ε : ℝ) < 2 * Real.log c / fastMSTInnerEps c ε + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by positivity) hε'_pos.le)
    have h1 : (fastMSTLevels c ε : ℝ) * fastMSTInnerEps c ε ≤
        (2 * Real.log c / fastMSTInnerEps c ε + 1) * fastMSTInnerEps c ε :=
      mul_le_mul_of_nonneg_right hlt.le hε'_pos.le
    have h2 : (2 * Real.log c / fastMSTInnerEps c ε + 1) * fastMSTInnerEps c ε =
        2 * Real.log c + fastMSTInnerEps c ε := by
      field_simp [hε'_pos.ne']
    linarith
  have harg_gt : 1 < 2 * ((fastMSTLevels c ε : ℝ) + 1) / fastMSTInnerDelta δ := by
    rw [one_lt_div hδ'_pos]
    have hM1 : (1 : ℝ) ≤ fastMSTLevels c ε := by exact_mod_cast hM_pos
    linarith
  have hlogR_pos : 0 < Real.log (2 * ((fastMSTLevels c ε : ℝ) + 1) / fastMSTInnerDelta δ) :=
    Real.log_pos harg_gt
  have hR_pos : 0 < fastMSTRepeats c ε δ :=
    Nat.ceil_pos.mpr (div_pos hlogR_pos (sq_pos_of_pos hε'_pos))
  have hR_ge : Real.log (2 * ((fastMSTLevels c ε : ℝ) + 1) / fastMSTInnerDelta δ) ≤
      (fastMSTRepeats c ε δ : ℝ) * (fastMSTInnerEps c ε) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε'_pos)).mp (Nat.le_ceil _)
  have hexp_le : 2 * Real.exp (-2 * (fastMSTRepeats c ε δ : ℝ) * (fastMSTInnerEps c ε) ^ 2) ≤
      fastMSTInnerDelta δ / (fastMSTLevels c ε : ℝ) := by
    have h1 : -2 * (fastMSTRepeats c ε δ : ℝ) * (fastMSTInnerEps c ε) ^ 2 ≤
        -Real.log (2 * ((fastMSTLevels c ε : ℝ) + 1) / fastMSTInnerDelta δ) := by
      have hsq : 2 * (fastMSTRepeats c ε δ : ℝ) * (fastMSTInnerEps c ε) ^ 2 =
          2 * ((fastMSTRepeats c ε δ : ℝ) * (fastMSTInnerEps c ε) ^ 2) := by ring
      linarith
    have h2 : Real.exp (-2 * (fastMSTRepeats c ε δ : ℝ) * (fastMSTInnerEps c ε) ^ 2) ≤
        fastMSTInnerDelta δ / (2 * ((fastMSTLevels c ε : ℝ) + 1)) := by
      refine (Real.exp_le_exp.mpr h1).trans ?_
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hM_posR : (0 : ℝ) < (fastMSTLevels c ε : ℝ) := Nat.cast_pos.mpr hM_pos
    have h3 : fastMSTInnerDelta δ / ((fastMSTLevels c ε : ℝ) + 1) ≤
        fastMSTInnerDelta δ / (fastMSTLevels c ε : ℝ) :=
      div_le_div_of_nonneg_left hδ'_pos.le hM_posR (by linarith)
    have h4 : 2 * (fastMSTInnerDelta δ / (2 * ((fastMSTLevels c ε : ℝ) + 1))) =
        fastMSTInnerDelta δ / ((fastMSTLevels c ε : ℝ) + 1) := by
      have hne : ((fastMSTLevels c ε : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  exact ⟨hε'_pos, by linarith, hε'_lt_logc, hδ'_pos, hδ'_lt, hM_pos, hR_pos,
    hM_ge, hM_le, hexp_le⟩

private lemma card_top_edgeFinset' (d : ℕ) :
    Fintype.card ↥(⊤ : SimpleGraph (Fin d)).edgeFinset = d * (d - 1) / 2 := by
  rw [Fintype.card_coe, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Nat.choose_two_right]

private lemma union_two_compl_le' {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E₁ : Set Ω₁} {E₂ : Set Ω₂} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {δ₁ δ₂ : ℝ} (h₁ : 1 - δ₁ ≤ μ₁.real E₁) (h₂ : 1 - δ₂ ≤ μ₂.real E₂) :
    1 - (δ₁ + δ₂) ≤ (μ₁.prod μ₂).real (E₁ ×ˢ E₂) := by
  set B₁ : Set (Ω₁ × Ω₂) := Prod.fst ⁻¹' E₁ᶜ
  set B₂ : Set (Ω₁ × Ω₂) := Prod.snd ⁻¹' E₂ᶜ
  have hB₁ : (μ₁.prod μ₂).real B₁ ≤ δ₁ := by
    have hm : (μ₁.prod μ₂) B₁ = μ₁ E₁ᶜ := by
      calc (μ₁.prod μ₂) (Prod.fst ⁻¹' E₁ᶜ) = (μ₁.prod μ₂).fst E₁ᶜ :=
            (Measure.fst_apply hE₁.compl).symm
        _ = μ₁ E₁ᶜ := by rw [Measure.fst_prod]
    rw [Measure.real, hm, ← Measure.real, measureReal_compl hE₁, probReal_univ]; linarith
  have hB₂ : (μ₁.prod μ₂).real B₂ ≤ δ₂ := by
    have hm : (μ₁.prod μ₂) B₂ = μ₂ E₂ᶜ := by
      calc (μ₁.prod μ₂) (Prod.snd ⁻¹' E₂ᶜ) = (μ₁.prod μ₂).snd E₂ᶜ :=
            (Measure.snd_apply hE₂.compl).symm
        _ = μ₂ E₂ᶜ := by rw [Measure.snd_prod]
    rw [Measure.real, hm, ← Measure.real, measureReal_compl hE₂, probReal_univ]; linarith
  have hsub : (B₁ ∪ B₂)ᶜ ⊆ E₁ ×ˢ E₂ := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or, not_not,
      Set.mem_prod, B₁, B₂] at hω ⊢
    exact hω
  have hc : 1 - (δ₁ + δ₂) ≤ (μ₁.prod μ₂).real (B₁ ∪ B₂)ᶜ := by
    rw [measureReal_compl ((measurable_fst hE₁.compl).union (measurable_snd hE₂.compl)),
      probReal_univ]
    linarith [measureReal_union_le B₁ B₂ (μ := μ₁.prod μ₂)]
  exact hc.trans (measureReal_mono hsub)

/-- **Accuracy Guarantee of Algorithm 1 (`thm:det_joint`)**: for any $d \ge 2$, $c \ge 2$,
$\alpha \in (0, 1)$, $\varepsilon \in (0, 1/2]$, $\delta \in (0, 1)$, and any tree-structured
distribution `p` on `(T, root)` over `Fin d → Fin c`, Algorithm 1 (`fastMSTEst`) satisfies
$$\Pr\left[\left|\hat{H} - H(p)\right| \le \varepsilon d\right] \ge 1 - \delta.$$ -/
theorem fastMST_guarantee {d c : ℕ} (hd : 2 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ}
    {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) :
    1 - δ ≤ (fastMSTMeasure α ε δ hTS.1).real
      {z | |fastMSTEst d c α ε δ z - finiteShannonEntropy p| ≤ ε * (d : ℝ)} := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hp : IsProbDist p := hTS.1
  have : Countable (RademacherObs c) := Finite.to_countable
  obtain ⟨hε'_pos, hε'_le, hε'_lt_logc, hδ'_pos, hδ'_lt, hM_pos, hR_pos,
    hM_ge, hM_le, hexp_le⟩ := fastMSTParams_props hd hc hε₀ hε₁ hδ₀ hδ₁
  let ε' := fastMSTInnerEps c ε
  let δ' := fastMSTInnerDelta δ
  let M := fastMSTLevels c ε
  let K := fastMSTBfsCap c ε
  let R := fastMSTRepeats c ε δ
  let nMarg := fastMSTMargSamples d c α ε δ
  let nEdge := fastMSTEdgeBatchSamples d c α ε δ
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_posR : (0 : ℝ) < (d : ℝ) := by linarith
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hE_card : Fintype.card ↥(⊤ : SimpleGraph (Fin d)).edgeFinset = d * (d - 1) / 2 :=
    card_top_edgeFinset' d
  have hE_pos : 0 < d * (d - 1) / 2 := by
    have hd1 : 1 ≤ d - 1 := by omega
    have hmul : 2 ≤ d * (d - 1) := Nat.mul_le_mul hd hd1
    exact Nat.div_pos hmul (by norm_num)
  have hE_ge : (1 : ℝ) ≤ ((d * (d - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hE_pos
  have hE_posR : (0 : ℝ) < ((d * (d - 1) / 2 : ℕ) : ℝ) := by linarith
  let μMarg := fastMSTMargMeasure α ε δ hp
  let μEdge := fastMSTEdgeMeasure α ε δ hp
  let μCRT := fastMSTCRTMeasure d c ε δ
  let GoodMarg := {ω : Fin d → (Fin nMarg → RademacherObs c) |
    ∀ v : Fin d, |rademacherEntropyEst c α nMarg (ω v) -
      finiteShannonEntropy (nodeMarginal p v)| ≤ ε'}
  let GoodEdge := {ω : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
      (Fin nEdge → RademacherObs c) × (Fin nEdge → RademacherObs c) ×
        (Fin nEdge → RademacherObs (c * c)) |
    ∀ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
      |rademacherMutualInfoEst c α nEdge (ω e) - edgeMutualInfo p e.1| ≤ ε' / 2}
  let GoodCRT := fun ωEdge =>
    {ω : Fin M → Fin R → Fin d × ℕ |
      ∀ m : Fin M,
        let Gm := thresholdGraph (fastMSTRawEdgeMI d c α nEdge ωEdge)
          (((m.1 + 1 : ℕ) : ℝ) * ε')
        |crtComponentEstimator Gm K R (ω m) - (smallComponentCount Gm K : ℝ)| ≤ ε' * (d : ℝ)}
  have hGoodMarg : 1 - δ' ≤ μMarg.real GoodMarg := by
    have hsub_compl : GoodMargᶜ = ⋃ v : Fin d,
        {ω : Fin d → (Fin nMarg → RademacherObs c) |
          ε' < |rademacherEntropyEst c α nMarg (ω v) -
            finiteShannonEntropy (nodeMarginal p v)|} := by
      ext ω; simp [GoodMarg]
    have hcoord : ∀ v : Fin d,
        μMarg.real {ω : Fin d → (Fin nMarg → RademacherObs c) |
          ε' < |rademacherEntropyEst c α nMarg (ω v) -
            finiteShannonEntropy (nodeMarginal p v)|} ≤ δ' / (d : ℝ) := fun v ↦ by
      have hg := privateShannonEntropy_guarantee hc hα₀ hα₁ hε'_pos hε'_le
        (div_pos hδ'_pos hd_posR) ((div_lt_one hd_posR).mpr (by linarith))
        (isProbDist_nodeMarginal hp v)
      have hmp := measurePreserving_eval (fun v' : Fin d ↦
        rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v')
          (fastMSTMargSamples d c α ε δ)) v
      have heq_set : {ω : Fin d → (Fin nMarg → RademacherObs c) |
          ε' < |rademacherEntropyEst c α nMarg (ω v) -
            finiteShannonEntropy (nodeMarginal p v)|} =
          (Function.eval v) ⁻¹' {x | ε' < |rademacherEntropyEst c α nMarg x -
            finiteShannonEntropy (nodeMarginal p v)|} := rfl
      rw [heq_set]
      dsimp only [μMarg, nMarg]
      have hs : MeasurableSet {x : Fin (fastMSTMargSamples d c α ε δ) → RademacherObs c |
          ε' < |rademacherEntropyEst c α (fastMSTMargSamples d c α ε δ) x -
            finiteShannonEntropy (nodeMarginal p v)|} :=
        measurableSet_pi_countable' _
      rw [fastMSTMargMeasure_def, hmp.measureReal_preimage hs.nullMeasurableSet]
      have hcompl_set : {x : Fin nMarg → RademacherObs c |
          ε' < |rademacherEntropyEst c α nMarg x -
            finiteShannonEntropy (nodeMarginal p v)|} =
          {x : Fin nMarg → RademacherObs c |
            |rademacherEntropyEst c α nMarg x -
              finiteShannonEntropy (nodeMarginal p v)| ≤ ε'}ᶜ := by
        ext x; simp
      rw [hcompl_set, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      rw [← fastMSTMargSamples_def] at hg
      dsimp only [nMarg, ε', δ'] at *
      linarith
    have hunion : μMarg.real GoodMargᶜ ≤ δ' := by
      rw [hsub_compl]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ v : Fin d, μMarg.real _
          ≤ ∑ _ : Fin d, (δ' / (d : ℝ)) := Finset.sum_le_sum fun v _ ↦ hcoord v
        _ = δ' := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hd_posR.ne']
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ] at hunion
    linarith
  have hGoodEdge : 1 - δ' ≤ μEdge.real GoodEdge := by
    have hsub_compl : GoodEdgeᶜ = ⋃ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
        {ω | ε' / 2 < |rademacherMutualInfoEst c α nEdge (ω e) - edgeMutualInfo p e.1|} := by
      ext ω; simp [GoodEdge]
    have hcoord : ∀ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
        μEdge.real {ω | ε' / 2 < |rademacherMutualInfoEst c α nEdge (ω e) -
          edgeMutualInfo p e.1|} ≤ δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) := fun e ↦ by
      have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
      have huv : e.1.out.1 ≠ e.1.out.2 := out_fst_ne_snd_of_mem_top_edgeFinset e
      have hg := privateMutualInfo_guarantee hc (α := α) (ε := ε' / 2)
        (δ := δ' / ((d * (d - 1) / 2 : ℕ) : ℝ))
        hα₀ hα₁ (by positivity) (by linarith)
        (div_pos hδ'_pos hE_posR) ((div_lt_one hE_posR).mpr (by linarith))
        (isProbDist_pairMarginalFin hp huv)
      have hmi_eq : finiteMutualInfo (pairMarginalFin p e.1.out.1 e.1.out.2) =
          edgeMutualInfo p e.1 := by
        rw [finiteMutualInfo_pairMarginalFin hp huv, hout]
      rw [hmi_eq] at hg
      have hmp := measurePreserving_eval (fun e' : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset ↦
        rademacherMutualInfoMeasure c α
          (isProbDist_pairMarginalFin hp (out_fst_ne_snd_of_mem_top_edgeFinset e'))
          (fastMSTEdgeBatchSamples d c α ε δ)) e
      have heq_set : {ω : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
            (Fin nEdge → RademacherObs c) × (Fin nEdge → RademacherObs c) ×
              (Fin nEdge → RademacherObs (c * c)) |
          ε' / 2 < |rademacherMutualInfoEst c α nEdge (ω e) - edgeMutualInfo p e.1|} =
          (Function.eval e) ⁻¹' {x | ε' / 2 < |rademacherMutualInfoEst c α nEdge x -
            edgeMutualInfo p e.1|} := rfl
      rw [heq_set]
      dsimp only [μEdge, nEdge]
      have hs : MeasurableSet
          {x : (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
            (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs c) ×
            (Fin (fastMSTEdgeBatchSamples d c α ε δ) → RademacherObs (c * c)) |
          ε' / 2 < |rademacherMutualInfoEst c α (fastMSTEdgeBatchSamples d c α ε δ) x -
            edgeMutualInfo p e.1|} :=
        (Set.toFinite _).measurableSet
      rw [fastMSTEdgeMeasure_def, hmp.measureReal_preimage hs.nullMeasurableSet]
      have hcompl_set : {x | ε' / 2 < |rademacherMutualInfoEst c α nEdge x -
            edgeMutualInfo p e.1|} =
          {x | |rademacherMutualInfoEst c α nEdge x - edgeMutualInfo p e.1| ≤ ε' / 2}ᶜ := by
        ext x; simp
      rw [hcompl_set, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      rw [← fastMSTEdgeBatchSamples_def] at hg
      dsimp only [nEdge, ε', δ'] at *
      linarith
    have hunion : μEdge.real GoodEdgeᶜ ≤ δ' := by
      rw [hsub_compl]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ e : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset, μEdge.real _
          ≤ ∑ _ : ↥(⊤ : SimpleGraph (Fin d)).edgeFinset,
              (δ' / ((d * (d - 1) / 2 : ℕ) : ℝ)) := Finset.sum_le_sum fun e _ ↦ hcoord e
        _ = δ' := by
            rw [Finset.sum_const, Finset.card_univ, hE_card, nsmul_eq_mul]
            field_simp [hE_posR.ne']
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ] at hunion
    linarith
  have hGoodCRT : ∀ ωEdge, 1 - δ' ≤ μCRT.real (GoodCRT ωEdge) := fun ωEdge ↦ by
    have hsub_compl : (GoodCRT ωEdge)ᶜ = ⋃ m : Fin M,
        {ω : Fin M → Fin R → Fin d × ℕ |
          let Gm := thresholdGraph (fastMSTRawEdgeMI d c α nEdge ωEdge)
            (((m.1 + 1 : ℕ) : ℝ) * ε')
          ε' * (d : ℝ) <
            |crtComponentEstimator Gm K R (ω m) - (smallComponentCount Gm K : ℝ)|} := by
      ext ω; simp [GoodCRT]
    have hcoord : ∀ m : Fin M,
        μCRT.real {ω : Fin M → Fin R → Fin d × ℕ |
          let Gm := thresholdGraph (fastMSTRawEdgeMI d c α nEdge ωEdge)
            (((m.1 + 1 : ℕ) : ℝ) * ε')
          ε' * (d : ℝ) <
            |crtComponentEstimator Gm K R (ω m) - (smallComponentCount Gm K : ℝ)|} ≤
          δ' / (M : ℝ) := fun m ↦ by
      let Gm := thresholdGraph (fastMSTRawEdgeMI d c α nEdge ωEdge)
        (((m.1 + 1 : ℕ) : ℝ) * ε')
      have hh := crtComponentEstimator_hoeffding Gm K R hR_pos hε'_pos.le
      have hmp := measurePreserving_eval (fun _ : Fin (fastMSTLevels c ε) ↦
        Measure.pi fun _ : Fin (fastMSTRepeats c ε δ) ↦
          ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure) m
      have heq_set : {ω : Fin M → Fin R → Fin d × ℕ |
          ε' * (d : ℝ) < |crtComponentEstimator Gm K R (ω m) - (smallComponentCount Gm K : ℝ)|} =
          (Function.eval m) ⁻¹' {x : Fin R → Fin d × ℕ |
            ε' * (d : ℝ) < |crtComponentEstimator Gm K R x - (smallComponentCount Gm K : ℝ)|} := rfl
      rw [heq_set]
      dsimp only [μCRT]
      rw [fastMSTCRTMeasure_def,
        hmp.measureReal_preimage (measurableSet_pi_countable' _).nullMeasurableSet]
      have hmono : (Measure.pi fun _ : Fin R ↦
            ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure)
          {x | ε' * (d : ℝ) < |crtComponentEstimator Gm K R x - (smallComponentCount Gm K : ℝ)|} ≤
          (Measure.pi fun _ : Fin R ↦
            ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure)
          {x | ε' * (d : ℝ) ≤ |crtComponentEstimator Gm K R x - (smallComponentCount Gm K : ℝ)|} :=
        measure_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
      have hmonoR : (Measure.pi fun _ : Fin R ↦
            ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure).real
          {x | ε' * (d : ℝ) < |crtComponentEstimator Gm K R x - (smallComponentCount Gm K : ℝ)|} ≤
          (Measure.pi fun _ : Fin R ↦
            ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure).real
          {x | ε' * (d : ℝ) ≤ |crtComponentEstimator Gm K R x - (smallComponentCount Gm K : ℝ)|} :=
        ENNReal.toReal_mono (measure_ne_top _ _) hmono
      exact hmonoR.trans (hh.trans hexp_le)
    have hunion : μCRT.real (GoodCRT ωEdge)ᶜ ≤ δ' := by
      rw [hsub_compl]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc ∑ m : Fin M, μCRT.real _
          ≤ ∑ _ : Fin M, (δ' / (M : ℝ)) := Finset.sum_le_sum fun m _ ↦ hcoord m
        _ = δ' := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hM_posR.ne']
    have : MeasurableSingletonClass (Fin M → Fin R → Fin d × ℕ) := measurableSingletonClass_pi'
    rw [measureReal_compl (measurableSet_of_countable' _), probReal_univ] at hunion
    linarith
  have hdet : ∀ ωMarg ∈ GoodMarg, ∀ ωEdge ∈ GoodEdge, ∀ ωCRT ∈ GoodCRT ωEdge,
      |fastMSTEst d c α ε δ ((ωMarg, ωEdge), ωCRT) - finiteShannonEntropy p| ≤
        ε * (d : ℝ) := by
    intro ωMarg hMarg ωEdge hEdge ωCRT hCRT
    let Gtop : SimpleGraph (Fin d) := ⊤
    have hGtop : Gtop.Connected := connected_top
    let wTrue : Sym2 (Fin d) → ℝ := fun e ↦ edgeMutualInfo p e
    let rawMI := fastMSTRawEdgeMI d c α nEdge ωEdge
    let wDisc : Sym2 (Fin d) → ℝ := fun e ↦ discretizeWeight ε' M (rawMI e)
    have hw_bound : ∀ e ∈ Gtop.edgeSet, |wTrue e - wDisc e| ≤ 3 / 2 * ε' := by
      intro e he
      have he_fin : e ∈ Gtop.edgeFinset := Gtop.mem_edgeFinset.mpr he
      have h0 : 0 ≤ wTrue e := edgeMutualInfo_nonneg hp e
      have h2log : wTrue e ≤ 2 * Real.log c := by
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := (top_adj u v).mp (Gtop.mem_edgeSet.mp he)
          exact edgeMutualInfo_le_two_mul_log_card (by omega) hp huv
      have hraw_err : |rawMI e - wTrue e| ≤ ε' / 2 := by
        dsimp [rawMI, fastMSTRawEdgeMI]
        rw [dite_eq_left he_fin]
        exact hEdge ⟨e, he_fin⟩
      exact abs_sub_discretizeWeight_le hε'_pos h0 (h2log.trans hM_ge) hraw_err
    have hMST_pert : |maxSpanningTreeWeight Gtop wTrue - maxSpanningTreeWeight Gtop wDisc| ≤
        3 / 2 * ε' * (d : ℝ) := by
      simpa [Fintype.card_fin, mul_comm, mul_assoc, mul_left_comm] using
        abs_maxSpanningTreeWeight_sub_le_card hGtop (by positivity) hw_bound
    have hwDisc_grid : ∀ e ∈ Gtop.edgeSet, ∃ k ≤ M, wDisc e = (k : ℝ) * ε' := fun e _ ↦
      ⟨min M (Nat.floor (max 0 (rawMI e) / ε')), min_le_left _ _, by simp [wDisc, discretizeWeight]⟩
    have hMST_kruskal := maxSpanningTreeWeight_eq_sub_sum_connectedComponent hε'_pos hwDisc_grid
    have hthresh_eq : ∀ m : Fin M,
        thresholdGraph wDisc (((m.1 + 1 : ℕ) : ℝ) * ε') =
          thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε') := fun m ↦
      thresholdGraph_discretizeWeight_eq rawMI hε'_pos M (m.1 + 1) (by omega) m.2
    let wHat := ε' * (M : ℝ) * (d : ℝ) -
      ε' * ∑ m : Fin M,
        crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')) K R (ωCRT m)
    have hsum_Icc : (∑ m ∈ Finset.Icc 1 M,
        (Nat.card (thresholdGraph wDisc ((m : ℝ) * ε')).ConnectedComponent : ℝ)) =
        ∑ m : Fin M,
          (Nat.card (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')).ConnectedComponent : ℝ) := by
      refine (Finset.sum_bij (fun (m : Fin M) _ ↦ m.1 + 1)
        (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, m.2⟩)
        (fun a b _ _ h ↦ Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨k - 1, by have := (Finset.mem_Icc.mp hk).2; omega⟩, Finset.mem_univ _,
          by have := (Finset.mem_Icc.mp hk).1; dsimp; omega⟩)
        (fun m _ ↦ by rw [hthresh_eq m])).symm
    have hcomp_err : ∀ m : Fin M,
        |crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')) K R (ωCRT m) -
          (Nat.card (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')).ConnectedComponent : ℝ)| ≤
          3 / 2 * ε' * (d : ℝ) := fun m ↦ by
      let Gm := thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')
      have hm_crt := hCRT m
      dsimp only at hm_crt
      have hplus := largeComponentCount_le Gm hε'_pos
      have hadd : (smallComponentCount Gm K : ℝ) + (largeComponentCount Gm K : ℝ) =
          (Nat.card Gm.ConnectedComponent : ℝ) := by
        exact_mod_cast smallComponentCount_add_largeComponentCount Gm K
      have htri : |crtComponentEstimator Gm K R (ωCRT m) - (Nat.card Gm.ConnectedComponent : ℝ)| ≤
          |crtComponentEstimator Gm K R (ωCRT m) - (smallComponentCount Gm K : ℝ)| +
            |(smallComponentCount Gm K : ℝ) - (Nat.card Gm.ConnectedComponent : ℝ)| := by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_add_le (crtComponentEstimator Gm K R (ωCRT m) - (smallComponentCount Gm K : ℝ))
            ((smallComponentCount Gm K : ℝ) - (Nat.card Gm.ConnectedComponent : ℝ))
      have h2 : |(smallComponentCount Gm K : ℝ) - (Nat.card Gm.ConnectedComponent : ℝ)| ≤
          ε' * (d : ℝ) / 2 := by
        rw [abs_sub_comm, show (Nat.card Gm.ConnectedComponent : ℝ) -
          (smallComponentCount Gm K : ℝ) = (largeComponentCount Gm K : ℝ) by linarith,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact hplus
      linarith
    have hwHat_err :
        |wHat - maxSpanningTreeWeight Gtop wDisc| ≤ 9 / 2 * Real.log c * ε' * (d : ℝ) := by
      have hsub : wHat - maxSpanningTreeWeight Gtop wDisc =
          ε' * ∑ m : Fin M,
            ((Nat.card (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')).ConnectedComponent : ℝ) -
              crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε'))
                K R (ωCRT m)) := by
        calc wHat - maxSpanningTreeWeight Gtop wDisc
            = (ε' * (M : ℝ) * (d : ℝ) - ε' * ∑ m : Fin M,
                crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε'))
                  K R (ωCRT m)) -
              (ε' * (M : ℝ) * (d : ℝ) - ε' * ∑ m : Fin M,
                (Nat.card (thresholdGraph rawMI
                  (((m.1 + 1 : ℕ) : ℝ) * ε')).ConnectedComponent : ℝ)) := by
                dsimp [wHat]; rw [hMST_kruskal, hsum_Icc]
          _ = ε' * ((∑ m : Fin M,
                (Nat.card (thresholdGraph rawMI
                  (((m.1 + 1 : ℕ) : ℝ) * ε')).ConnectedComponent : ℝ)) -
              ∑ m : Fin M,
                crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε'))
                  K R (ωCRT m)) := by ring
          _ = ε' * ∑ m : Fin M,
                ((Nat.card (thresholdGraph rawMI
                  (((m.1 + 1 : ℕ) : ℝ) * ε')).ConnectedComponent : ℝ) -
                crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε'))
                  K R (ωCRT m)) := by rw [← Finset.sum_sub_distrib]
      rw [hsub, abs_mul, abs_of_pos hε'_pos]
      have hsum_le : |∑ m : Fin M,
          ((Nat.card (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε')).ConnectedComponent : ℝ) -
            crtComponentEstimator (thresholdGraph rawMI (((m.1 + 1 : ℕ) : ℝ) * ε'))
              K R (ωCRT m))| ≤
          (M : ℝ) * (3 / 2 * ε' * (d : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ m : Fin M, |_ - _|
            ≤ ∑ _ : Fin M, (3 / 2 * ε' * (d : ℝ)) :=
              Finset.sum_le_sum fun m _ ↦ by rw [abs_sub_comm]; exact hcomp_err m
          _ = (M : ℝ) * (3 / 2 * ε' * (d : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc ε' * |∑ m : Fin M, _|
          ≤ ε' * ((M : ℝ) * (3 / 2 * ε' * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le hε'_pos.le
        _ = 3 / 2 * ((M : ℝ) * ε') * ε' * (d : ℝ) := by ring
        _ ≤ 3 / 2 * (3 * Real.log c) * ε' * (d : ℝ) := by
            have h1 : 3 / 2 * ((M : ℝ) * ε') ≤ 3 / 2 * (3 * Real.log c) :=
              mul_le_mul_of_nonneg_left hM_le (by norm_num)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 hε'_pos.le) hd_posR.le
        _ = 9 / 2 * Real.log c * ε' * (d : ℝ) := by ring
    let sHat := ∑ v : Fin d, rademacherEntropyEst c α nMarg (ωMarg v)
    have hsHat_err : |sHat - ∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)| ≤
        ε' * (d : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ v : Fin d, |rademacherEntropyEst c α nMarg (ωMarg v) -
              finiteShannonEntropy (nodeMarginal p v)|
          ≤ ∑ _ : Fin d, ε' := Finset.sum_le_sum fun v _ ↦ hMarg v
        _ = ε' * (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hMST_true_eq : maxSpanningTreeWeight Gtop wTrue =
        ∑ v ∈ Finset.univ.erase root, edgeMutualInfo p s(v, hT.treeParent root v) := by
      refine le_antisymm ?_ ?_
      · obtain ⟨T', hT', hmax⟩ := exists_isSpanningTree_sum_eq_maxSpanningTreeWeight hGtop wTrue
        rw [hmax]
        let GT' : SimpleGraph (Fin d) := fromEdgeSet (T' : Set (Sym2 (Fin d)))
        have hGT'_tree : GT'.IsTree := hT'.2
        have hGT'_edges : GT'.edgeFinset = T' := by
          ext e
          rw [mem_edgeFinset, edgeSet_fromEdgeSet_of_subset'' hT'.1, Finset.mem_coe]
        have hopt := hTS.sum_edgeMutualInfo_le' GT' hGT'_tree
        have hsum_eq : (∑ e ∈ T', wTrue e) =
            ∑ e ∈ @SimpleGraph.edgeFinset (Fin d) GT' GT'.fintypeEdgeSet,
              edgeMutualInfo p e :=
          Finset.sum_congr (by convert hGT'_edges.symm) fun _ _ ↦ rfl
        exact hsum_eq.trans_le hopt
      · have hT_span : Gtop.IsSpanningTree (T.edgeFinset : Set (Sym2 (Fin d))) := by
          refine ⟨fun e he ↦ ?_, by simpa using hT⟩
          induction e using Sym2.ind with
          | _ u v => exact (top_adj u v).mpr (T.ne_of_adj (T.mem_edgeFinset.mp he))
        have hle := sum_le_maxSpanningTreeWeight wTrue hT_span
        have hsub : (∑ e ∈ T.edgeFinset, wTrue e) =
            ∑ v ∈ Finset.univ.erase root, edgeMutualInfo p s(v, hT.treeParent root v) := by
          refine (Finset.sum_bij (fun v _ ↦ s(v, hT.treeParent root v))
            (fun v hv ↦ T.mem_edgeFinset.mpr (hT.adj_treeParent (Finset.mem_erase.mp hv).1).symm)
            (fun v₁ hv₁ v₂ hv₂ heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact h1
              · have hc1 := (hT.isChild_treeParent (Finset.mem_erase.mp hv₁).1).vertexLength_eq
                have hc2 := (hT.isChild_treeParent (Finset.mem_erase.mp hv₂).1).vertexLength_eq
                rw [h2] at hc1; rw [h1] at hc1; omega)
            (fun e he ↦ by
              induction e using Sym2.ind with
              | _ a b =>
                rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp (T.mem_edgeFinset.mp he) with
                  hab | hba
                · exact ⟨b, Finset.mem_erase.mpr ⟨hab.ne_root, Finset.mem_univ _⟩,
                    by rw [hT.isAncestor_treeParent_of_isChild hab, Sym2.eq_swap]⟩
                · exact ⟨a, Finset.mem_erase.mpr ⟨hba.ne_root, Finset.mem_univ _⟩,
                    by rw [hT.isAncestor_treeParent_of_isChild hba]⟩)
            fun _ _ ↦ rfl).symm
        rwa [hsub] at hle
    have hcl := hTS.shannonEntropy_eq_sum_sub_sum_edgeMutualInfo'
    have hest_eq : fastMSTEst d c α ε δ ((ωMarg, ωEdge), ωCRT) = sHat - wHat := rfl
    rw [hest_eq, hcl, ← hMST_true_eq]
    have hid : (sHat - wHat) -
        ((∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)) -
          maxSpanningTreeWeight Gtop wTrue) =
        (sHat - ∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)) +
          ((maxSpanningTreeWeight Gtop wTrue - maxSpanningTreeWeight Gtop wDisc) +
            (maxSpanningTreeWeight Gtop wDisc - wHat)) := by ring
    rw [hid]
    have htri1 := abs_add_le (sHat - ∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v))
      ((maxSpanningTreeWeight Gtop wTrue - maxSpanningTreeWeight Gtop wDisc) +
        (maxSpanningTreeWeight Gtop wDisc - wHat))
    have htri2 := abs_add_le (maxSpanningTreeWeight Gtop wTrue - maxSpanningTreeWeight Gtop wDisc)
      (maxSpanningTreeWeight Gtop wDisc - wHat)
    rw [abs_sub_comm (maxSpanningTreeWeight Gtop wDisc) wHat] at htri2
    have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
    have htot : ε' * (d : ℝ) + (3 / 2 * ε' * (d : ℝ) + 9 / 2 * Real.log c * ε' * (d : ℝ)) ≤
        5 * (1 + Real.log c) * ε' * (d : ℝ) := by
      have hcoef : 1 + (3 / 2 + 9 / 2 * Real.log c) ≤ 5 * (1 + Real.log c) := by linarith
      calc ε' * (d : ℝ) + (3 / 2 * ε' * (d : ℝ) + 9 / 2 * Real.log c * ε' * (d : ℝ))
          = (1 + (3 / 2 + 9 / 2 * Real.log c)) * (ε' * (d : ℝ)) := by ring
        _ ≤ (5 * (1 + Real.log c)) * (ε' * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg hε'_pos.le hd_posR.le)
        _ = 5 * (1 + Real.log c) * ε' * (d : ℝ) := by ring
    have hcancel : 5 * (1 + Real.log c) * ε' = ε := by
      dsimp [ε']
      rw [fastMSTInnerEps_def]
      have hne : 5 * (1 + Real.log c) ≠ 0 := by positivity
      field_simp [hne]
    rw [hcancel] at htot
    linarith
  let E_total := {z : ((Fin d → (Fin nMarg → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin nEdge → RademacherObs c) × (Fin nEdge → RademacherObs c) ×
          (Fin nEdge → RademacherObs (c * c)))) ×
      (Fin M → Fin R → Fin d × ℕ) |
    |fastMSTEst d c α ε δ z - finiteShannonEntropy p| ≤ ε * (d : ℝ)}
  have h12 : 1 - 2 * δ' ≤ (μMarg.prod μEdge).real (GoodMarg ×ˢ GoodEdge) := by
    have h := union_two_compl_le' μMarg μEdge (Set.toFinite _).measurableSet
      (Set.toFinite _).measurableSet hGoodMarg hGoodEdge
    linarith
  have hprod_ge : ENNReal.ofReal (1 - δ) ≤ (fastMSTMeasure α ε δ hp) E_total := by
    rw [fastMSTMeasure_def, Measure.prod_apply (measurableSet_of_countable' E_total)]
    have hpt : ∀ x,
        (if x ∈ GoodMarg ×ˢ GoodEdge then ENNReal.ofReal (1 - δ') else 0) ≤
          μCRT (Prod.mk x ⁻¹' E_total) := fun ⟨ωMarg, ωEdge⟩ ↦ by
      split_ifs with hx
      · rcases Set.mem_prod.mp hx with ⟨hM, hE⟩
        have hsub : GoodCRT ωEdge ⊆ Prod.mk (ωMarg, ωEdge) ⁻¹' E_total := fun ωCRT hC ↦
          hdet ωMarg hM ωEdge hE ωCRT hC
        have hle1 : ENNReal.ofReal (1 - δ') ≤ μCRT (GoodCRT ωEdge) :=
          ENNReal.ofReal_le_of_le_toReal (hGoodCRT ωEdge)
        exact hle1.trans (measure_mono hsub)
      · exact bot_le
    have hlint : (∫⁻ x, (if x ∈ GoodMarg ×ˢ GoodEdge then ENNReal.ofReal (1 - δ') else 0)
        ∂(μMarg.prod μEdge)) ≤ ∫⁻ x, μCRT (Prod.mk x ⁻¹' E_total) ∂(μMarg.prod μEdge) :=
      lintegral_mono hpt
    have hconst : (∫⁻ x, (if x ∈ GoodMarg ×ˢ GoodEdge then ENNReal.ofReal (1 - δ') else 0)
        ∂(μMarg.prod μEdge)) =
        ENNReal.ofReal (1 - δ') * (μMarg.prod μEdge) (GoodMarg ×ˢ GoodEdge) := by
      have hind : (fun x ↦
          if x ∈ GoodMarg ×ˢ GoodEdge then ENNReal.ofReal (1 - δ') else (0 : ℝ≥0∞)) =
          (GoodMarg ×ˢ GoodEdge).indicator (fun _ ↦ ENNReal.ofReal (1 - δ')) := by
        ext x; by_cases hx : x ∈ GoodMarg ×ˢ GoodEdge <;> simp [hx]
      rw [hind, lintegral_indicator ((Set.toFinite _).measurableSet.prod
        (Set.toFinite _).measurableSet), lintegral_const, Measure.restrict_apply_univ, mul_comm]
    have hle1 : ENNReal.ofReal (1 - δ') * ENNReal.ofReal (1 - 2 * δ') ≤
        ENNReal.ofReal (1 - δ') * (μMarg.prod μEdge) (GoodMarg ×ˢ GoodEdge) :=
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_of_le_toReal h12) bot_le
    have hmul_eq : ENNReal.ofReal (1 - δ') * ENNReal.ofReal (1 - 2 * δ') =
        ENNReal.ofReal ((1 - δ') * (1 - 2 * δ')) :=
      (ENNReal.ofReal_mul (by linarith)).symm
    have hpoly : 1 - δ ≤ (1 - δ') * (1 - 2 * δ') := by
      have h3 : δ = 3 * δ' := by dsimp [δ']; rw [fastMSTInnerDelta_def]; ring
      nlinarith [sq_nonneg δ']
    exact (ENNReal.ofReal_le_ofReal hpoly).trans
      (hmul_eq.symm.trans_le (hle1.trans (hconst ▸ hlint)))
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ E_total)).mp hprod_ge

end ProtocolGuarantees

end Papers.arxiv_2305_07751
