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

public import Papers.arxiv_2305_07751.EntropyAndPrivacy
public import Papers.arxiv_2305_07751.PrivateMarginalEstimator
public import PaperLib.Combinatorics.SimpleGraph.QueueBfs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Chazelle–Rubinfeld–Trevisan Component-Count Estimator and Concentration

Formalization of the Chazelle–Rubinfeld–Trevisan (CRT) geometric-tail depth distribution,
bounded-fuel breadth-first search termination and edge-query bounds, component-size decomposition,
and Hoeffding concentration (`eq:mst:two`, `eq:mst:three`, and harmonic expectation bound) from
Section 5.2 and Appendix B of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed
(*Private and Communication-Efficient Algorithms for Entropy Estimation*, `arXiv:2305.07751v1`).

## Main declarations

- **CRT geometric-tail distribution & harmonic depth**:
  `Papers.arxiv_2305_07751.crtTailPMF`,
  `Papers.arxiv_2305_07751.crtTailPMF_def`,
  `Papers.arxiv_2305_07751.crtTailPMF_apply`,
  `Papers.arxiv_2305_07751.crtTailPMF_measureReal_Ici`,
  `Papers.arxiv_2305_07751.integral_min_crtTailPMF`,
  `Papers.arxiv_2305_07751.harmonicSum_le_one_add_log`.
- **Bounded-fuel BFS termination & work bound**:
  `Papers.arxiv_2305_07751.bfsQueueFinished`,
  `Papers.arxiv_2305_07751.bfsQueueFinished_def`,
  `Papers.arxiv_2305_07751.componentFinset`,
  `Papers.arxiv_2305_07751.bfsQueueFinished_eq_true_iff`,
  `Papers.arxiv_2305_07751.bfsQueueEdgeChecksLoop_le_mul`.
- **Component counts, unbiasedness & Hoeffding concentration (`eq:mst:two`, `eq:mst:three`)**:
  `Papers.arxiv_2305_07751.crtIndicator`,
  `Papers.arxiv_2305_07751.componentSize`,
  `Papers.arxiv_2305_07751.smallComponentCount`,
  `Papers.arxiv_2305_07751.largeComponentCount`,
  `Papers.arxiv_2305_07751.smallComponentCount_add_largeComponentCount`,
  `Papers.arxiv_2305_07751.largeComponentCount_le`,
  `Papers.arxiv_2305_07751.integral_crtIndicator_eq`,
  `Papers.arxiv_2305_07751.crtComponentEstimator`,
  `Papers.arxiv_2305_07751.crtComponentEstimator_hoeffding`.

## Source correspondence

- Appendix B, Equations `\eqref{eq:mst:two}` and `\eqref{eq:mst:three}`:
  `largeComponentCount_le`, `crtComponentEstimator_hoeffding`.
- Appendix B, Harmonic truncated-depth bound (line 611):
  `integral_min_crtTailPMF`, `harmonicSum_le_one_add_log`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. CRT Geometric-Tail Distribution and Harmonic Truncated Depth -/

section CRTDistribution

private lemma measurableSet_of_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s :=
  (Set.to_countable s).measurableSet

private lemma measurable_of_countable_domain {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun t _ ↦ measurableSet_of_countable (f ⁻¹' t)

private lemma measurableSingletonClass_pi {ι : Type*} [Finite ι] {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (ι → α) := by
  cases nonempty_fintype ι
  refine ⟨fun g ↦ ?_⟩
  have heq : ({g} : Set (ι → α)) = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' {g i} := by
    ext f; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton (g i))

/-- Pointwise mass function of the CRT geometric-tail distribution on `ℕ`. -/
def crtTailMass (n : ℕ) : ℝ≥0∞ :=
  if n = 0 then 0 else ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) + 1)))

private lemma crtTailMass_sum_range (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) + 1))) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    field_simp
    ring

/-- Proof that `crtTailMass` sums to `1`. -/
lemma hasSum_crtTailMass : HasSum crtTailMass 1 := by
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 - 1 / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine hlim.congr fun N ↦ ?_
  have hnonneg : ∀ n ∈ Finset.range (N + 1),
      0 ≤ if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) + 1)) := fun n _ ↦ by
    split_ifs <;> positivity
  rw [← crtTailMass_sum_range N, ENNReal.ofReal_sum_of_nonneg hnonneg]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n = 0 <;> simp [crtTailMass, hn]

/-- The CRT geometric-tail distribution on `ℕ`, supported on $\{1, 2, \ldots\}$ with
$\mathbb{P}(Z = z) = \frac{1}{z(z+1)}$ and tail $\mathbb{P}(Z \ge z) = \frac{1}{z}$. -/
def crtTailPMF : PMF ℕ := ⟨crtTailMass, hasSum_crtTailMass⟩

/-- Unfolding formula for `crtTailPMF`. -/
lemma crtTailPMF_def : crtTailPMF = ⟨crtTailMass, hasSum_crtTailMass⟩ := rfl

/-- Pointwise mass formula for `crtTailPMF`. -/
@[simp, grind =]
lemma crtTailPMF_apply (n : ℕ) :
    crtTailPMF n =
      if n = 0 then 0 else ENNReal.ofReal (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
  rfl

/-- Exact tail probability $\mathbb{P}_{Z \sim \mathrm{crtTailPMF}}(Z \ge z) = 1 / z$ for
$z \ge 1$. -/
theorem crtTailPMF_measureReal_Ici {z : ℕ} (hz : 1 ≤ z) :
    crtTailPMF.toMeasure.real {n : ℕ | z ≤ n} = 1 / (z : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
  have hcompl : {n : ℕ | k + 1 ≤ n} = (Finset.range (k + 1) : Set ℕ)ᶜ := by ext n; simp
  rw [hcompl, measureReal_compl (Finset.measurableSet _), probReal_univ]
  have hrange : crtTailPMF.toMeasure.real (Finset.range (k + 1) : Set ℕ) =
      1 - 1 / ((k : ℝ) + 1) := by
    rw [Measure.real, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top crtTailPMF a), ← crtTailMass_sum_range k]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [crtTailPMF_apply, hn, ↓reduceIte]
      exact ENNReal.toReal_ofReal (by positivity)
  rw [hrange]; push_cast; ring

/-- Expected truncated depth $\mathbb{E}_{Z \sim \mathrm{crtTailPMF}}[\min\{K, Z\}] =
\sum_{z=1}^K \frac{1}{z}$. -/
theorem integral_min_crtTailPMF (K : ℕ) :
    (∫ z : ℕ, (min K z : ℝ) ∂crtTailPMF.toMeasure) = ∑ z ∈ Finset.Icc 1 K, (1 : ℝ) / z := by
  have hdecomp : ∀ (k n : ℕ),
      (min k n : ℝ) =
        ∑ z ∈ Finset.Icc 1 k, ({m : ℕ | z ≤ m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n := by
    intro k n
    have hfilter : ((Finset.Icc 1 k : Finset ℕ).filter fun z ↦ z ≤ n) =
        Finset.Icc 1 (min k n) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
    have hsum : (∑ z ∈ Finset.Icc 1 k,
        ({m : ℕ | z ≤ m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n) =
        (((Finset.Icc 1 k : Finset ℕ).filter fun z ↦ z ≤ n).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z ≤ n
      · simp [hz]
      · simp [hz]
    rw [hsum, hfilter, Nat.card_Icc, show min k n + 1 - 1 = min k n by omega]
    exact (Nat.cast_min k n).symm
  have hint_pref : ∀ k : ℕ, Integrable (fun n : ℕ ↦ ∑ z ∈ Finset.Icc 1 k,
      ({m : ℕ | z ≤ m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n) crtTailPMF.toMeasure := fun k ↦ by
    refine Integrable.of_bound (measurable_of_countable_domain _).aestronglyMeasurable k
      (ae_of_all _ fun n ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun z _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n)]
    calc ∑ z ∈ Finset.Icc 1 k, ({m : ℕ | z ≤ m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n
        ≤ ∑ _ ∈ Finset.Icc 1 k, (1 : ℝ) :=
            Finset.sum_le_sum fun z _ ↦
              Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      _ = (k : ℝ) := by simp
  have hind_sum : ∀ k : ℕ,
      (∫ n : ℕ, (∑ z ∈ Finset.Icc 1 k,
        ({m : ℕ | z ≤ m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n) ∂crtTailPMF.toMeasure) =
        ∑ z ∈ Finset.Icc 1 k, (1 : ℝ) / z := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hsplit : (fun n : ℕ ↦ ∑ z ∈ Finset.Icc 1 (m + 1),
          ({m_1 : ℕ | z ≤ m_1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n) =
          (fun n : ℕ ↦ (∑ z ∈ Finset.Icc 1 m,
            ({m_1 : ℕ | z ≤ m_1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n) +
            ({m_1 : ℕ | m + 1 ≤ m_1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n) := by
        ext n; rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hsplit, integral_add (hint_pref m)
          ((integrable_const (1 : ℝ)).indicator (measurableSet_of_countable _)), ih,
        integral_indicator (measurableSet_of_countable _), setIntegral_const, smul_eq_mul,
        mul_one, crtTailPMF_measureReal_Ici (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp_rw [hdecomp K]
  exact hind_sum K

/-- Harmonic sum bound $\sum_{z=1}^K \frac{1}{z} \le 1 + \log K$ for $K \ge 1$. -/
theorem harmonicSum_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ z ∈ Finset.Icc 1 K, (1 : ℝ) / z) ≤ 1 + Real.log K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  induction m with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2)]
    have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog_step : (1 : ℝ) / (k + 2 : ℕ) ≤ Real.log (k + 2 : ℕ) - Real.log (k + 1 : ℕ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((k : ℝ) + 2) / ((k : ℝ) + 1))
      rw [Real.log_div hpos2.ne' hpos1.ne'] at h1
      have hid : 1 - (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ = 1 / ((k : ℝ) + 2) := by
        field_simp; ring
      push_cast; linarith
    linarith

end CRTDistribution

/-! ### 2. Bounded-Fuel BFS Termination and Component Concentration -/

section BoundedBFS

/-- Bounded-fuel breadth-first search test `bfsQueueFinished G fuel queue visited`, returning
`true` iff the BFS queue empties within `fuel` vertex expansions. -/
noncomputable def bfsQueueFinished {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ → List V → Finset V → Bool
  | 0, queue, _ => queue.isEmpty
  | _ + 1, [], _ => true
  | fuel + 1, u :: rest, visited =>
      let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
      bfsQueueFinished G fuel (rest ++ fresh) (visited ∪ G.neighborFinset u)

/-- Unfolding formula for `bfsQueueFinished`. -/
lemma bfsQueueFinished_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (fuel : ℕ) (queue : List V) (visited : Finset V) :
    bfsQueueFinished G fuel queue visited =
      match fuel, queue with
      | 0, q => q.isEmpty
      | _ + 1, [] => true
      | f + 1, u :: rest =>
          let fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
          bfsQueueFinished G f (rest ++ fresh) (visited ∪ G.neighborFinset u) := by
  cases fuel <;> cases queue <;> rfl

/-- The connected component of `start` in `G` as a `Finset V`, computed by full `bfsQueueSearch`. -/
noncomputable def componentFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (start : V) : Finset V :=
  (G.bfsQueueSearch start (fun _ ↦ false)).2

/-- Unfolding formula for `componentFinset`. -/
lemma componentFinset_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (start : V) :
    componentFinset G start = (G.bfsQueueSearch start (fun _ ↦ false)).2 :=
  rfl

/-- Membership in `componentFinset G start` characterizes reachability from `start`. -/
@[simp, grind =]
lemma mem_componentFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (start v : V) :
    v ∈ componentFinset G start ↔ G.Reachable start v := by
  have hnone : (G.bfsQueueSearch start (fun _ ↦ false)).1 = none := by
    by_contra hne
    obtain ⟨t, _, ht⟩ := (SimpleGraph.bfsQueueSearch_fst_isSome_iff (G := G) (start := start)
      (isTarget := fun _ ↦ false)).mp (Option.ne_none_iff_isSome.mp hne)
    exact Bool.noConfusion ht
  exact SimpleGraph.mem_bfsQueueSearch_snd_iff_reachable_of_fst_eq_none hnone

/-- Number of vertices in a connected component `C` of a finite graph `G`. -/
noncomputable def componentSize {V : Type*} (G : SimpleGraph V) [Fintype V]
    (C : G.ConnectedComponent) : ℕ :=
  @Finset.card V (@Finset.filter V (fun v ↦ G.connectedComponentMk v = C)
    (Classical.decPred _) Finset.univ)

/-- Unfolding formula for `componentSize`. -/
lemma componentSize_def {V : Type*} (G : SimpleGraph V) [Fintype V] (C : G.ConnectedComponent) :
    componentSize G C =
      @Finset.card V (@Finset.filter V (fun v ↦ G.connectedComponentMk v = C)
        (Classical.decPred _) Finset.univ) :=
  rfl

/-- `(componentFinset G start).card` equals the size of `G.connectedComponentMk start`. -/
lemma card_componentFinset_eq {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (start : V) :
    (componentFinset G start).card = componentSize G (G.connectedComponentMk start) := by
  classical
  rw [componentSize_def]
  congr 1
  ext v
  simp only [mem_componentFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.ConnectedComponent.eq]
  exact ⟨Reachable.symm, Reachable.symm⟩

/-- Every connected component of `G` has at least $1$ vertex. -/
lemma componentSize_pos {V : Type*} (G : SimpleGraph V) [Fintype V] (C : G.ConnectedComponent) :
    1 ≤ componentSize G C := by
  classical
  obtain ⟨v, rfl⟩ := C.exists_rep
  change 1 ≤ componentSize G (G.connectedComponentMk v)
  rw [componentSize_def]
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Sum of `componentSize G C` over all connected components equals `Fintype.card V`. -/
lemma sum_componentSize {V : Type*} (G : SimpleGraph V) [Fintype V] :
    (∑ C : G.ConnectedComponent, componentSize G C) = Fintype.card V := by
  classical
  simp_rw [componentSize_def]
  convert (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset G.ConnectedComponent)) (f := G.connectedComponentMk)
    (fun _ _ ↦ Finset.mem_univ _)).symm
  simp

private structure CrtBfsInv {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (start : V) (queue : List V) (visited : Finset V) : Prop where
  start_mem : start ∈ visited
  nodup : queue.Nodup
  queue_sub : ∀ v ∈ queue, v ∈ visited
  reach : ∀ v ∈ visited, G.Reachable start v
  expanded_closed : ∀ v ∈ visited, v ∉ queue → ∀ w, G.Adj v w → w ∈ visited

private lemma crtBfsInv_init {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (start : V) : CrtBfsInv G start [start] {start} where
  start_mem := Finset.mem_singleton_self start
  nodup := List.nodup_singleton start
  queue_sub := fun v hv ↦ by simpa using hv
  reach := fun v hv ↦ by obtain rfl := Finset.mem_singleton.mp hv; exact Reachable.refl _
  expanded_closed := fun v hv hnq ↦ by
    obtain rfl := Finset.mem_singleton.mp hv
    exact absurd (List.mem_singleton.mpr rfl) hnq

private lemma crtBfsInv_step {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {start u : V} {rest : List V} {visited : Finset V}
    (h : CrtBfsInv G start (u :: rest) visited) :
    CrtBfsInv G start
      (rest ++ (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited)))
      (visited ∪ G.neighborFinset u) := by
  set fresh := (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))
  have hnodup_u := List.nodup_cons.mp h.nodup
  have hdisj : List.Disjoint rest fresh := fun w hwr hwf ↦
    (of_decide_eq_true (List.mem_filter.mp hwf).2)
      (h.queue_sub w (List.mem_cons_of_mem u hwr))
  refine ⟨Finset.mem_union_left _ h.start_mem,
    hnodup_u.2.append ((G.neighborFinset u).nodup_toList.filter _) hdisj, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hvr | hvf
    · exact Finset.mem_union_left _ (h.queue_sub v (List.mem_cons_of_mem u hvr))
    · exact Finset.mem_union_right _
        (Finset.mem_toList.mp (List.mem_filter.mp hvf).1)
  · intro v hv
    rcases Finset.mem_union.mp hv with hvv | hvn
    · exact h.reach v hvv
    · exact (h.reach u (h.queue_sub u List.mem_cons_self)).trans
        ((G.mem_neighborFinset u v).mp hvn).reachable
  · intro v hv hnq w hvw
    have hvnr : v ∉ rest := fun hr ↦ hnq (List.mem_append_left fresh hr)
    rcases Finset.mem_union.mp hv with hvv | hvn
    · rcases eq_or_ne v u with rfl | hvu
      · exact Finset.mem_union_right _ ((G.mem_neighborFinset v w).mpr hvw)
      · exact Finset.mem_union_left _ (h.expanded_closed v hvv (by simp [hvu, hvnr]) w hvw)
    · by_cases hvv : v ∈ visited
      · rcases eq_or_ne v u with rfl | hvu
        · exact False.elim (G.irrefl ((G.mem_neighborFinset v v).mp hvn))
        · exact Finset.mem_union_left _ (h.expanded_closed v hvv (by simp [hvu, hvnr]) w hvw)
      · exact False.elim (hnq (List.mem_append_right rest (List.mem_filter.mpr
          ⟨Finset.mem_toList.mpr hvn, decide_eq_true hvv⟩)))

private lemma visited_eq_componentFinset_of_nil {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {start : V} {visited : Finset V}
    (h : CrtBfsInv G start [] visited) :
    visited = componentFinset G start := by
  ext v
  rw [mem_componentFinset_iff]
  refine ⟨h.reach v, fun hreach ↦ ?_⟩
  have hclosed : ∀ {a b : V}, G.Reachable a b → a ∈ visited → b ∈ visited := fun {a b} hab ↦ by
    rcases hab with ⟨w_walk⟩
    induction w_walk with
    | nil => exact fun ha ↦ ha
    | @cons x y z hxy _ ih =>
      exact fun hx ↦ ih (h.expanded_closed x hx (by simp) y hxy)
  exact hclosed hreach h.start_mem

private lemma card_sdiff_toFinset_step {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u : V} {rest : List V} {visited : Finset V}
    (hnodup : (u :: rest).Nodup) (hu_vis : u ∈ visited) :
    ((visited ∪ G.neighborFinset u) \
      (rest ++ (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited))).toFinset).card =
      (visited \ (u :: rest).toFinset).card + 1 := by
  have hur : u ∉ rest := (List.nodup_cons.mp hnodup).1
  rw [← Finset.card_insert_of_notMem (by simp : u ∉ visited \ (u :: rest).toFinset)]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, List.toFinset_append, List.toFinset_filter,
    Finset.mem_filter, Finset.mem_toList, decide_eq_true_eq, List.mem_toFinset, not_or, not_and,
    Finset.mem_insert, List.mem_cons]
  by_cases hxu : x = u
  · subst hxu; simp [hu_vis, hur]
  · by_cases hxv : x ∈ visited <;> simp [hxu, hxv]
    tauto

private lemma bfsQueueFinished_aux {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (start : V) (fuel : ℕ) :
    ∀ (queue : List V) (visited : Finset V), CrtBfsInv G start queue visited →
      (bfsQueueFinished G fuel queue visited = true ↔
        (componentFinset G start).card ≤ (visited \ queue.toFinset).card + fuel) := by
  induction fuel with
  | zero =>
    intro queue visited hinv
    cases queue with
    | nil =>
      dsimp [bfsQueueFinished]
      rw [visited_eq_componentFinset_of_nil G hinv]
      simp
    | cons u rest =>
      dsimp [bfsQueueFinished]
      have hsub : visited \ (u :: rest).toFinset ⊆ componentFinset G start := by
        intro v hv
        rw [mem_componentFinset_iff]
        exact hinv.reach v (Finset.mem_sdiff.mp hv).1
      have hu_mem : u ∈ componentFinset G start :=
        (mem_componentFinset_iff G start u).mpr (hinv.reach u (hinv.queue_sub u List.mem_cons_self))
      have hlt : (visited \ (u :: rest).toFinset).card < (componentFinset G start).card :=
        Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset hsub).mpr ⟨u, hu_mem, by simp⟩)
      simp only [Bool.false_eq_true, false_iff, not_le]
      exact hlt
  | succ f ih =>
    intro queue visited hinv
    cases queue with
    | nil =>
      dsimp [bfsQueueFinished]
      rw [visited_eq_componentFinset_of_nil G hinv]
      simp
    | cons u rest =>
      dsimp [bfsQueueFinished]
      rw [ih _ _ (crtBfsInv_step G hinv),
        card_sdiff_toFinset_step G hinv.nodup (hinv.queue_sub u List.mem_cons_self)]
      omega

/-- Exact equivalence between bounded-fuel BFS termination `bfsQueueFinished G B [start] {start}`
and the component-size bound `(componentFinset G start).card ≤ B`. -/
theorem bfsQueueFinished_eq_true_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (start : V) (B : ℕ) :
    bfsQueueFinished G B [start] {start} = true ↔ (componentFinset G start).card ≤ B := by
  simpa using bfsQueueFinished_aux G start B [start] {start} (crtBfsInv_init G start)

/-- Bounded-fuel BFS inspects at most `fuel * (Fintype.card V - 1)` adjacency entries. -/
theorem bfsQueueEdgeChecksLoop_le_mul {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (fuel : ℕ) (queue : List V) (visited : Finset V) :
    G.bfsQueueEdgeChecksLoop (fun _ ↦ false) fuel queue visited ≤
      fuel * (Fintype.card V - 1) := by
  induction fuel generalizing queue visited with
  | zero => simp
  | succ f ih =>
    cases queue with
    | nil => simp
    | cons u rest =>
      rw [bfsQueueEdgeChecksLoop_cons]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdeg : G.degree u ≤ Fintype.card V - 1 :=
        Nat.le_pred_of_lt (G.degree_lt_card_verts u)
      have hrec := ih
        (rest ++ (G.neighborFinset u).toList.filter (fun w ↦ decide (w ∉ visited)))
        (visited ∪ G.neighborFinset u)
      calc G.degree u + G.bfsQueueEdgeChecksLoop (fun _ ↦ false) f _ _
          ≤ (Fintype.card V - 1) + f * (Fintype.card V - 1) := add_le_add hdeg hrec
        _ = (f + 1) * (Fintype.card V - 1) := by ring

/-- Indicator random variable $\gamma = \mathbf{1}[|C(\mathrm{start})| \le \min\{K, Z\}]$ returned
by the CRT truncated-BFS subroutine. -/
noncomputable def crtIndicator {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (K : ℕ) (start : V) (z : ℕ) : ℝ :=
  if bfsQueueFinished G (min K z) [start] {start} then 1 else 0

/-- Unfolding formula for `crtIndicator`. -/
lemma crtIndicator_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (K : ℕ) (start : V) (z : ℕ) :
    crtIndicator G K start z =
      if bfsQueueFinished G (min K z) [start] {start} then 1 else 0 :=
  rfl

/-- Number $\eta^-$ of connected components of `G` with size at most `K`. -/
noncomputable def smallComponentCount {V : Type*} (G : SimpleGraph V) [Fintype V] (K : ℕ) : ℕ :=
  @Finset.card G.ConnectedComponent
    (@Finset.filter G.ConnectedComponent (fun C ↦ componentSize G C ≤ K)
      (Classical.decPred _) Finset.univ)

/-- Unfolding formula for `smallComponentCount`. -/
lemma smallComponentCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] (K : ℕ) :
    smallComponentCount G K =
      @Finset.card G.ConnectedComponent
        (@Finset.filter G.ConnectedComponent (fun C ↦ componentSize G C ≤ K)
          (Classical.decPred _) Finset.univ) :=
  rfl

/-- Number $\eta^+$ of connected components of `G` with size strictly greater than `K`. -/
noncomputable def largeComponentCount {V : Type*} (G : SimpleGraph V) [Fintype V] (K : ℕ) : ℕ :=
  @Finset.card G.ConnectedComponent
    (@Finset.filter G.ConnectedComponent (fun C ↦ K < componentSize G C)
      (Classical.decPred _) Finset.univ)

/-- Unfolding formula for `largeComponentCount`. -/
lemma largeComponentCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] (K : ℕ) :
    largeComponentCount G K =
      @Finset.card G.ConnectedComponent
        (@Finset.filter G.ConnectedComponent (fun C ↦ K < componentSize G C)
          (Classical.decPred _) Finset.univ) :=
  rfl

/-- Total number of connected components decomposes as `smallComponentCount G K +
largeComponentCount G K`. -/
theorem smallComponentCount_add_largeComponentCount {V : Type*} (G : SimpleGraph V) [Fintype V]
    (K : ℕ) :
    smallComponentCount G K + largeComponentCount G K = Nat.card G.ConnectedComponent := by
  classical
  rw [smallComponentCount_def, largeComponentCount_def, Nat.card_eq_fintype_card,
    ← Finset.card_univ]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G.ConnectedComponent))
    (p := fun C ↦ componentSize G C ≤ K)
  have hnot : Finset.univ.filter (fun C : G.ConnectedComponent ↦ ¬componentSize G C ≤ K) =
      Finset.univ.filter (fun C : G.ConnectedComponent ↦ K < componentSize G C) := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hnot] at hpart
  convert hpart

/-- **CRT large-component count bound**: for any graph `G` on `Fin d` and any $\varepsilon > 0$,
the number of connected components with size $> \lfloor 2/\varepsilon \rfloor$ is at most
$\varepsilon d / 2$. -/
theorem largeComponentCount_le {d : ℕ} (G : SimpleGraph (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    (largeComponentCount G (Nat.floor (2 / ε)) : ℝ) ≤ ε * (d : ℝ) / 2 := by
  let _ := Classical.decEq G.ConnectedComponent
  set K := Nat.floor (2 / ε)
  set S := @Finset.filter G.ConnectedComponent (fun C ↦ K < componentSize G C)
    (Classical.decPred _) Finset.univ
  have hcard_eq : largeComponentCount G K = S.card := rfl
  rw [hcard_eq]
  have hterm : ∀ C ∈ S, 2 / ε ≤ (componentSize G C : ℝ) := fun C hC ↦ by
    have hlt : K < componentSize G C :=
      ((@Finset.mem_filter G.ConnectedComponent (fun C ↦ K < componentSize G C)
        (Classical.decPred _) Finset.univ C).mp hC).2
    have hnot : ¬ (componentSize G C ≤ K) := by omega
    rw [Nat.le_floor_iff (by positivity)] at hnot
    linarith
  have hsum1 : (S.card : ℝ) * (2 / ε) ≤ ∑ C ∈ S, (componentSize G C : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hterm
  have htot : (∑ C : G.ConnectedComponent, (componentSize G C : ℝ)) = (d : ℝ) := by
    exact_mod_cast (sum_componentSize G).trans (Fintype.card_fin d)
  have hsum2 : (∑ C ∈ S, (componentSize G C : ℝ)) ≤ (d : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans_eq htot
  have hprod : (S.card : ℝ) * (2 / ε) ≤ (d : ℝ) := hsum1.trans hsum2
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc (S.card : ℝ) * 2
      = ((S.card : ℝ) * (2 / ε)) * ε := by field_simp [hε.ne']
    _ ≤ (d : ℝ) * ε := mul_le_mul_of_nonneg_right hprod hε.le
    _ = ε * (d : ℝ) := mul_comm _ _

/-- **Unbiasedness of the CRT component indicator**: for $d \ge 1$ and $K \in \mathbb{N}$,
$$\mathbb{E}_{i \sim \mathrm{Unif}(\mathrm{Fin}\,d),\, Z \sim \mathrm{crtTailPMF}}[\gamma] =
\frac{\eta^-(G, K)}{d}.$$ -/
theorem integral_crtIndicator_eq {d : ℕ} [NeZero d] (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (K : ℕ) :
    (∫ x : Fin d × ℕ, crtIndicator G K x.1 x.2
      ∂((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure) =
      (smallComponentCount G K : ℝ) / (d : ℝ) := by
  classical
  let μ := ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure
  let E : Set (Fin d × ℕ) := {x | bfsQueueFinished G (min K x.2) [x.1] {x.1} = true}
  have hind : (fun x : Fin d × ℕ ↦ crtIndicator G K x.1 x.2) =
      E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : bfsQueueFinished G (min K x.2) [x.1] {x.1} = true
    · simp [crtIndicator, E, hx]
    · simp [crtIndicator, E, hx]
  rw [hind, integral_indicator (measurableSet_of_countable E), setIntegral_const, smul_eq_mul,
    mul_one]
  let S_small := Finset.univ.filter fun C : G.ConnectedComponent ↦ componentSize G C ≤ K
  have hE_eq : E = ⋃ C ∈ S_small,
      ({i : Fin d | G.connectedComponentMk i = C} ×ˢ {z : ℕ | componentSize G C ≤ z}) := by
    ext ⟨i, z⟩
    simp only [E, Set.mem_ofPred_eq, bfsQueueFinished_eq_true_iff, card_componentFinset_eq,
      le_min_iff, Set.mem_iUnion, Set.mem_prod, Finset.mem_filter, Finset.mem_univ, true_and,
      S_small]
    exact ⟨fun ⟨hK, hz⟩ ↦ ⟨G.connectedComponentMk i, hK, rfl, hz⟩,
      fun ⟨C, hK, hC, hz⟩ ↦ hC ▸ ⟨hK, hz⟩⟩
  have hdisj : Set.PairwiseDisjoint (S_small : Set G.ConnectedComponent)
      fun C ↦ ({i : Fin d | G.connectedComponentMk i = C} ×ˢ {z : ℕ | componentSize G C ≤ z}) := by
    intro C₁ _ C₂ _ hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨i, z⟩ ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  rw [hE_eq, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_of_countable _)]
  have hterm : ∀ C ∈ S_small,
      μ.real ({i : Fin d | G.connectedComponentMk i = C} ×ˢ {z : ℕ | componentSize G C ≤ z}) =
        1 / (d : ℝ) := fun C _ ↦ by
    let A : Set (Fin d) := {i : Fin d | G.connectedComponentMk i = C}
    let B : Set ℕ := {z : ℕ | componentSize G C ≤ z}
    have hprod_meas : μ (A ×ˢ B) =
        (PMF.uniformFintype (Fin d)).toMeasure A * crtTailPMF.toMeasure B := by
      rw [PMF.toMeasure_apply _ (measurableSet_of_countable (A ×ˢ B)),
        PMF.toMeasure_apply _ (measurableSet_of_countable A),
        PMF.toMeasure_apply _ (measurableSet_of_countable B)]
      have hind_prod : ∀ x : Fin d × ℕ,
          (A ×ˢ B).indicator ((PMF.uniformFintype (Fin d)).prod crtTailPMF) x =
            A.indicator (PMF.uniformFintype (Fin d)) x.1 * B.indicator crtTailPMF x.2 := by
        intro ⟨i, z⟩
        by_cases hi : i ∈ A <;> by_cases hz : z ∈ B <;> simp [hi, hz, PMF.prod_apply]
      simp_rw [hind_prod]
      rw [tsum_prod']
      dsimp only
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [Measure.real, hprod_meas, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    have h1 : (PMF.uniformFintype (Fin d)).toMeasure.real A =
        (componentSize G C : ℝ) / (d : ℝ) := by
      have hset : A = ((Finset.univ.filter fun i : Fin d ↦
          G.connectedComponentMk i = C) : Set (Fin d)) := by ext i; simp [A]
      rw [hset, Measure.real, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top _ a]
      simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul, ← componentSize_def]
      ring
    have h2 : crtTailPMF.toMeasure.real B = 1 / (componentSize G C : ℝ) :=
      crtTailPMF_measureReal_Ici (componentSize_pos G C)
    rw [h1, h2]
    have hpos : (componentSize G C : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := componentSize_pos G C; omega)
    field_simp [hpos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, smallComponentCount_def]
  convert mul_one_div (S_small.card : ℝ) (d : ℝ)

/-- CRT component-count estimator $\hat{\eta} = \frac{d}{R} \sum_{r=1}^R \gamma_r$. -/
noncomputable def crtComponentEstimator {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (K R : ℕ) (ω : Fin R → Fin d × ℕ) : ℝ :=
  ((d : ℝ) / R) * ∑ r : Fin R, crtIndicator G K (ω r).1 (ω r).2

/-- Unfolding formula for `crtComponentEstimator`. -/
lemma crtComponentEstimator_def {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (K R : ℕ) (ω : Fin R → Fin d × ℕ) :
    crtComponentEstimator G K R ω =
      ((d : ℝ) / R) * ∑ r : Fin R, crtIndicator G K (ω r).1 (ω r).2 :=
  rfl

/-- **Hoeffding concentration for the CRT component-count estimator**: for $d \ge 1$, $R \ge 1$,
and $\varepsilon \ge 0$,
$$\mathbb{P}\!\left(\left|\hat{\eta} - \eta^-(G, K)\right| \ge \varepsilon d\right) \le
2 \exp(-2 R \varepsilon^2).$$ -/
theorem crtComponentEstimator_hoeffding {d : ℕ} [NeZero d] (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (K R : ℕ) (hR : 0 < R) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin R ↦
        ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure).real
        {ω | ε * (d : ℝ) ≤ |crtComponentEstimator G K R ω - (smallComponentCount G K : ℝ)|} ≤
      2 * Real.exp (-2 * (R : ℝ) * ε ^ 2) := by
  have _ : MeasurableSingletonClass (Fin R → Fin d × ℕ) := measurableSingletonClass_pi
  set ν := ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure
  set πν := Measure.pi fun _ : Fin R ↦ ν
  set μ₀ : ℝ := (smallComponentCount G K : ℝ) / (d : ℝ)
  set c₀ : ℝ≥0 := ((2 : ℝ≥0) ^ 2)⁻¹
  have hc₀_eq : (‖(1 - μ₀) - (-μ₀)‖₊ / 2) ^ 2 = c₀ := by
    rw [show (1 - μ₀) - (-μ₀) = (1 : ℝ) by ring, nnNorm_one, one_div, inv_pow]
  have hc₀_coe : ((c₀ : ℝ≥0) : ℝ) = 1 / 4 := by
    dsimp [c₀]; norm_num
  have hmem_Icc : ∀ x : Fin d × ℕ, crtIndicator G K x.1 x.2 - μ₀ ∈ Set.Icc (-μ₀) (1 - μ₀) :=
    fun x ↦ by dsimp [crtIndicator]; split_ifs <;> constructor <;> linarith
  have hSubG_base :
      HasSubgaussianMGF (fun x : Fin d × ℕ ↦ crtIndicator G K x.1 x.2 - μ₀) c₀ ν := by
    have h1 := hasSubgaussianMGF_of_mem_Icc
      (measurable_of_countable_domain
        (fun x : Fin d × ℕ ↦ crtIndicator G K x.1 x.2 - μ₀)).aemeasurable
      (ae_of_all ν hmem_Icc)
    have hint : (∫ x : Fin d × ℕ, (crtIndicator G K x.1 x.2 - μ₀) ∂ν) = 0 := by
      rw [integral_sub
        (Integrable.of_bound (measurable_of_countable_domain _).aestronglyMeasurable 1
          (ae_of_all ν fun x ↦ by dsimp [crtIndicator]; split_ifs <;> norm_num))
        (integrable_const μ₀), integral_crtIndicator_eq G K, integral_const, smul_eq_mul,
        probReal_univ, one_mul, sub_self]
    simpa [hint, hc₀_eq] using h1
  have hSubG_r : ∀ r : Fin R,
      HasSubgaussianMGF (fun ω : Fin R → Fin d × ℕ ↦ crtIndicator G K (ω r).1 (ω r).2 - μ₀)
        c₀ πν := fun r ↦ by
    refine HasSubgaussianMGF.of_map (measurable_pi_apply r).aemeasurable
      (X := fun x : Fin d × ℕ ↦ crtIndicator G K x.1 x.2 - μ₀) ?_
    rw [(measurePreserving_eval (fun _ : Fin R ↦ ν) r).map_eq]
    exact hSubG_base
  have hIndep : iIndepFun
      (fun r (ω : Fin R → Fin d × ℕ) ↦ crtIndicator G K (ω r).1 (ω r).2 - μ₀) πν :=
    iIndepFun_pi (X := fun (_ : Fin R) (x : Fin d × ℕ) ↦ crtIndicator G K x.1 x.2 - μ₀)
      fun _ ↦ (measurable_of_countable_domain _).aemeasurable
  have hIndep_neg : iIndepFun
      (fun r (ω : Fin R → Fin d × ℕ) ↦ -(crtIndicator G K (ω r).1 (ω r).2 - μ₀)) πν :=
    iIndepFun_pi (X := fun (_ : Fin R) (x : Fin d × ℕ) ↦ -(crtIndicator G K x.1 x.2 - μ₀))
      fun _ ↦ (measurable_of_countable_domain _).aemeasurable
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.2 hR
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
  have hRu : 0 ≤ (R : ℝ) * ε := mul_nonneg hR_pos.le hε
  have htail_pos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep
    (s := Finset.univ) (fun r _ ↦ hSubG_r r) hRu
  have htail_neg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep_neg
    (s := Finset.univ) (fun r _ ↦ (hSubG_r r).neg) hRu
  push_cast at htail_pos htail_neg
  have hdiff_eq : ∀ ω : Fin R → Fin d × ℕ,
      (R : ℝ) * ((crtComponentEstimator G K R ω - (smallComponentCount G K : ℝ)) / (d : ℝ)) =
        ∑ r : Fin R, (crtIndicator G K (ω r).1 (ω r).2 - μ₀) := fun ω ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      crtComponentEstimator_def]
    dsimp [μ₀]
    field_simp [hR_pos.ne', hd_pos.ne']
  have hset_eq :
      {ω : Fin R → Fin d × ℕ |
        ε * (d : ℝ) ≤ |crtComponentEstimator G K R ω - (smallComponentCount G K : ℝ)|} =
      {ω | (R : ℝ) * ε ≤ ∑ r : Fin R, (crtIndicator G K (ω r).1 (ω r).2 - μ₀)} ∪
      {ω | (R : ℝ) * ε ≤ ∑ r : Fin R, -(crtIndicator G K (ω r).1 (ω r).2 - μ₀)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib, ← hdiff_eq ω]
    have hid_abs :
        (ε * (d : ℝ) ≤ |crtComponentEstimator G K R ω - (smallComponentCount G K : ℝ)|) ↔
        ((R : ℝ) * ε ≤
          |(R : ℝ) * ((crtComponentEstimator G K R ω - (smallComponentCount G K : ℝ)) /
            (d : ℝ))|) := by
      have hdiv : (ε ≤ |crtComponentEstimator G K R ω - (smallComponentCount G K : ℝ)| / (d : ℝ)) ↔
          (ε * (d : ℝ) ≤ |crtComponentEstimator G K R ω - (smallComponentCount G K : ℝ)|) :=
        le_div_iff₀ hd_pos
      rw [← hdiv, abs_mul, abs_div, abs_of_pos hd_pos, abs_of_pos hR_pos,
        mul_le_mul_iff_right₀ hR_pos]
    rw [hid_abs, le_abs]
  have hexp_eq : -((R : ℝ) * ε) ^ 2 / (2 * ∑ _ : Fin R, (c₀ : ℝ)) = -2 * (R : ℝ) * ε ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₀_coe]
    field_simp [hR_pos.ne']
    ring
  rw [hset_eq]
  have hunion := measureReal_union_le
    {ω : Fin R → Fin d × ℕ | (R : ℝ) * ε ≤ ∑ r : Fin R, (crtIndicator G K (ω r).1 (ω r).2 - μ₀)}
    {ω : Fin R → Fin d × ℕ |
      (R : ℝ) * ε ≤ ∑ r : Fin R, -(crtIndicator G K (ω r).1 (ω r).2 - μ₀)}
    (μ := πν)
  rw [hexp_eq] at htail_pos htail_neg
  linarith

end BoundedBFS

end Papers.arxiv_2305_07751
