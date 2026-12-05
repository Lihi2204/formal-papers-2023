module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.GreedyOptimality

import PaperLib.Probability.Concentration.BoundedDifferences
import Papers.arxiv_2302_13330.PathCleanup

/-!
# Large-Parameter Asymptotics for Minimum Degree

Asymptotic concentration of $\tau_{\mathcal{P}_\ell}(k)$ for large target degree $\ell$ and for
large number of choices $k$ under standard Lean axioms for *Power of $k$ Choices in the Semi-Random
Graph Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `semiRandomTau_minDegreeProp_le_add_sqrt`, `semiRandomTau_minDegreeProp_ne_top`: explicit
  non-asymptotic upper bound and finiteness of $\tau_{\mathcal{P}_\ell}(k)$ for all
  $\ell \in \mathbb{N}$ and $k \ge 1$.
* `semiRandomTau_minDegreeProp_large_degree_bounds`,
  `isBigO_semiRandomTau_minDegreeProp_large_degree`,
  `tendsto_semiRandomTau_minDegreeProp_div_large_degree`: quantitative and asymptotic bounds
  $\tau_{\mathcal{P}_\ell}(k) = (\ell / 2)(1 + O(\sqrt{\log \ell / \ell}))$ as $\ell \to \infty$.
* `semiRandomTau_minDegreeProp_le_add_log_div`,
  `semiRandomTau_minDegreeProp_large_choices_bounds`,
  `isBigO_semiRandomTau_minDegreeProp_large_choices`,
  `tendsto_semiRandomTau_minDegreeProp_large_choices`: quantitative and asymptotic bounds
  $\tau_{\mathcal{P}_\ell}(k) = (\ell / 2)(1 + O(\log k / k))$ and
  $\tau_{\mathcal{P}_\ell}(k) \to \ell / 2$ as $k \to \infty$.

## Source correspondence

Source file: `main.tex`:
* Section 3.3 (`\label{sec:min_degree_large}`, lines 349--372):
  `semiRandomTau_minDegreeProp_le_add_sqrt`, `semiRandomTau_minDegreeProp_large_degree_bounds`,
  `isBigO_semiRandomTau_minDegreeProp_large_degree`,
  `tendsto_semiRandomTau_minDegreeProp_div_large_degree`.
* Section 3.3 (`\label{sec:min_degree_large}`, lines 376--403):
  `semiRandomTau_minDegreeProp_le_add_log_div`,
  `semiRandomTau_minDegreeProp_large_choices_bounds`,
  `isBigO_semiRandomTau_minDegreeProp_large_choices`,
  `tendsto_semiRandomTau_minDegreeProp_large_choices`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Asymptotics Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Topology

private lemma argminSet_nonempty {m : ℕ} [NeZero m] (f : Fin m → ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ ∀ j : Fin m, f i ≤ f j).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩

private noncomputable def argminFin {m : ℕ} [NeZero m] (f : Fin m → ℕ) : Fin m :=
  (Finset.univ.filter fun i : Fin m ↦ ∀ j : Fin m, f i ≤ f j).min' (argminSet_nonempty f)

private lemma argminFin_le {m : ℕ} [NeZero m] (f : Fin m → ℕ) (j : Fin m) :
    f (argminFin f) ≤ f j :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (argminSet_nonempty f))).2 j


/-! ### Section 4: Large-$\ell$ Asymptotics via Two-Phase Strategy and McDiarmid's Inequality -/

section LargeDegree

private def phase1Rounds (ℓ n : ℕ) : ℕ := (ℓ * n + 1) / 2
private noncomputable def phase2Rounds (ℓ n : ℕ) : ℕ :=
  ⌈(2 + Real.sqrt (((ℓ : ℝ) + 1) / 2)) * (n : ℝ)⌉₊

private noncomputable def twoPhaseChoice (ℓ n : ℕ) [NeZero n] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (_sq : Fin 1 → Fin n) : Fin 1 × Fin n :=
  if t < phase1Rounds ℓ n then (0, ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩)
  else (0, argminFin (semiRandomGraphOfHist hist).degree)

private noncomputable def twoPhaseStrategy (ℓ n : ℕ) [NeZero n] : SemiRandomStrategy n 1 :=
  SemiRandomStrategy.ofDet (twoPhaseChoice ℓ n)

private def intDeficit {n : ℕ} (ℓ : ℕ) (d : Fin n → ℕ) : ℕ := ∑ v : Fin n, (ℓ - d v)

private lemma intDeficit_degree_eq_zero_iff {n t : ℕ} (ℓ : ℕ) (hist : Fin t → Fin n × Fin n) :
    intDeficit ℓ (semiRandomGraphOfHist hist).degree = 0 ↔
      minDegreeProp ℓ (semiRandomGraphOfHist hist) := by
  rw [intDeficit, Finset.sum_eq_zero_iff, minDegreeProp_def]
  simp only [Finset.mem_univ, forall_true_left, vertexSet_semiRandomGraphOfHist, Set.mem_univ,
    Nat.sub_eq_zero_iff_le]

private lemma intDeficit_snoc_argmin_le {n t : ℕ} [NeZero n] (ℓ : ℕ)
    (hist : Fin t → Fin n × Fin n) (u : Fin n) :
    intDeficit ℓ (semiRandomGraphOfHist
      (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
        (u, argminFin (semiRandomGraphOfHist hist).degree))).degree ≤
      intDeficit ℓ (semiRandomGraphOfHist hist).degree - 1 := by
  let d := (semiRandomGraphOfHist hist).degree
  let v₀ := argminFin d
  let d' := (semiRandomGraphOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v₀))).degree
  have hd_le : ∀ w : Fin n, d w ≤ d' w := fun w ↦ by
    dsimp only [d, d']; rw [degree_semiRandomGraphOfHist_snoc]; omega
  have hv₀_lt : d v₀ + 1 ≤ d' v₀ := by
    dsimp only [d, d', v₀]; rw [degree_semiRandomGraphOfHist_snoc]; simp
  by_cases hzero : intDeficit ℓ d = 0
  · have hzero' : intDeficit ℓ d' = 0 := Finset.sum_eq_zero fun w _ ↦ by
      have hw := (Finset.sum_eq_zero_iff.mp hzero) w (Finset.mem_univ w)
      have := hd_le w; omega
    change intDeficit ℓ d' ≤ intDeficit ℓ d - 1; rw [hzero, hzero']
  · obtain ⟨w₀, _, hw₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzero
    have hle_w₀ : d v₀ ≤ d w₀ := argminFin_le d w₀
    have hmin_lt : d v₀ < ℓ := by omega
    have hsum1 : intDeficit ℓ d' + 1 =
        (∑ w ∈ Finset.univ.erase v₀, (ℓ - d' w)) + (ℓ - d' v₀ + 1) := by
      rw [intDeficit, ← Finset.sum_erase_add _ _ (Finset.mem_univ v₀), add_assoc]
    have hsum2 : intDeficit ℓ d = (∑ w ∈ Finset.univ.erase v₀, (ℓ - d w)) + (ℓ - d v₀) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ v₀)).symm
    have herase : ∑ w ∈ Finset.univ.erase v₀, (ℓ - d' w) ≤
        ∑ w ∈ Finset.univ.erase v₀, (ℓ - d w) :=
      Finset.sum_le_sum fun w _ ↦ Nat.sub_le_sub_left (hd_le w) ℓ
    change intDeficit ℓ d' ≤ intDeficit ℓ d - 1; omega

private lemma twoPhaseStrategy_probGraph_ge_phase1 {ℓ n : ℕ} [NeZero n] :
    ((twoPhaseStrategy ℓ n).historyPMF (phase1Rounds ℓ n)).toMeasure.real
        {hist₁ | intDeficit ℓ (semiRandomGraphOfHist hist₁).degree ≤ phase2Rounds ℓ n} ≤
      (twoPhaseStrategy ℓ n).probGraph (minDegreeProp ℓ)
        (phase1Rounds ℓ n + phase2Rounds ℓ n) := by
  let T₁ := phase1Rounds ℓ n
  let T₂ := phase2Rounds ℓ n
  have hstep : ∀ r : ℕ, r ≤ T₂ →
      ((twoPhaseStrategy ℓ n).historyPMF T₁).toMeasure.real
          {hist₁ | intDeficit ℓ (semiRandomGraphOfHist hist₁).degree ≤ T₂} ≤
        ((twoPhaseStrategy ℓ n).historyPMF (T₁ + r)).toMeasure.real
          {hist | intDeficit ℓ (semiRandomGraphOfHist hist).degree ≤ T₂ - r} := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      refine (ih (Nat.le_of_succ_le hr)).trans ?_
      rw [← Nat.add_assoc, Measure.real_def, Measure.real_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      let E_r : Set (Fin (T₁ + r) → Fin n × Fin n) :=
        {hist | intDeficit ℓ (semiRandomGraphOfHist hist).degree ≤ T₂ - r}
      let E_succ : Set (Fin (T₁ + r + 1) → Fin n × Fin n) :=
        {hist | intDeficit ℓ (semiRandomGraphOfHist hist).degree ≤ T₂ - (r + 1)}
      conv_lhs => rw [PMF.toMeasure_apply_fintype]
      rw [(twoPhaseStrategy ℓ n).historyPMF_succ (T₁ + r),
        PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete, tsum_fintype]
      refine Finset.sum_le_sum fun hist _ ↦ ?_
      by_cases hmem : hist ∈ E_r
      · have hcond : ((uniformSquaresPMF n 1).bind fun sq ↦
            ((twoPhaseStrategy ℓ n).choose (T₁ + r) hist sq).map fun iv ↦
              Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2)).toMeasure E_succ = 1 := by
          rw [PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete, tsum_fintype]
          have hsq1 : ∀ sq : Fin 1 → Fin n,
              (((twoPhaseStrategy ℓ n).choose (T₁ + r) hist sq).map fun iv ↦
                Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2)).toMeasure E_succ = 1 :=
            fun sq ↦ by
              have hnotlt : ¬ T₁ + r < phase1Rounds ℓ n := by omega
              rw [twoPhaseStrategy, SemiRandomStrategy.ofDet_choose, twoPhaseChoice]
              simp only [hnotlt, ↓reduceIte]
              rw [PMF.pure_map, PMF.toMeasure_pure_apply _ _ MeasurableSet.of_discrete]
              have hin : Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                  (sq 0, argminFin (semiRandomGraphOfHist hist).degree) ∈ E_succ := by
                have hdec := intDeficit_snoc_argmin_le ℓ hist (sq 0)
                have hmem' : intDeficit ℓ (semiRandomGraphOfHist hist).degree ≤ T₂ - r := hmem
                change intDeficit ℓ _ ≤ T₂ - (r + 1); omega
              simp [hin]
          simp_rw [hsq1, mul_one]
          have hsum := (uniformSquaresPMF n 1).tsum_coe; rwa [tsum_fintype] at hsum
        rw [Set.indicator_of_mem hmem, hcond, mul_one]
      · rw [Set.indicator_of_notMem hmem]; exact zero_le
  have hfinal := hstep T₂ le_rfl
  rw [Nat.sub_self] at hfinal
  refine hfinal.trans_eq ?_
  rw [(twoPhaseStrategy ℓ n).probGraph_def]
  congr 2; ext hist; simp only [Nat.le_zero, intDeficit_degree_eq_zero_iff]

private def phase1Hist (n t : ℕ) [NeZero n] (ω : Fin t → Fin n) : Fin t → Fin n × Fin n :=
  fun s ↦ (ω s, ⟨s.1 % n, Nat.mod_lt s.1 (NeZero.pos n)⟩)

private lemma uniformSquaresPMF_snoc {n t : ℕ} [NeZero n] :
    ((uniformSquaresPMF n t).bind fun ω ↦
      (uniformSquaresPMF n 1).map fun sq ↦
        Fin.snoc (α := fun _ ↦ Fin n) ω (sq 0)) = uniformSquaresPMF n (t + 1) := by
  ext ω'
  rw [PMF.bind_apply, tsum_fintype, uniformSquaresPMF_apply]
  let ω₀ : Fin t → Fin n := fun s ↦ ω' s.castSucc
  let sq₀ : Fin 1 → Fin n := fun _ ↦ ω' (Fin.last t)
  have hsingle : ∀ ω : Fin t → Fin n,
      uniformSquaresPMF n t ω * ((uniformSquaresPMF n 1).map fun sq ↦
        Fin.snoc (α := fun _ ↦ Fin n) ω (sq 0)) ω' =
        if ω = ω₀ then ((n ^ (t + 1) : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun ω ↦ by
    rw [PMF.map_apply, tsum_fintype, uniformSquaresPMF_apply]
    by_cases hω : ω = ω₀
    · subst hω
      have hsq_iff : ∀ sq : Fin 1 → Fin n,
          (ω' = Fin.snoc (α := fun _ ↦ Fin n) ω₀ (sq 0)) ↔ sq = sq₀ := fun sq ↦
        ⟨fun h ↦ funext fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          simpa [sq₀] using (congrFun h (Fin.last t)).symm,
         fun h ↦ by subst h; funext s; exact Fin.lastCases (by simp [sq₀]) (fun _ ↦ by simp [ω₀]) s⟩
      simp_rw [hsq_iff, uniformSquaresPMF_apply]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pow_one]
      rw [pow_succ, Nat.cast_mul, ENNReal.mul_inv
        (Or.inl (Nat.cast_ne_zero.mpr (pow_ne_zero t (NeZero.ne n))))
        (Or.inl (ENNReal.natCast_ne_top _))]
    · have hnone : ∀ sq : Fin 1 → Fin n, ω' ≠ Fin.snoc (α := fun _ ↦ Fin n) ω (sq 0) :=
        fun sq h ↦ hω (funext fun j ↦ by simpa [ω₀] using (congrFun h j.castSucc).symm)
      simp [hω, hnone]
  simp_rw [hsingle]; simp

private lemma twoPhaseStrategy_historyPMF_phase1 {ℓ n t : ℕ} [NeZero n]
    (ht : t ≤ phase1Rounds ℓ n) :
    (twoPhaseStrategy ℓ n).historyPMF t = (uniformSquaresPMF n t).map (phase1Hist n t) := by
  induction t with
  | zero =>
    ext hist; obtain rfl : hist = Fin.elim0 := Subsingleton.elim _ _
    have hp := ((uniformSquaresPMF n 0).map (phase1Hist n 0)).tsum_coe
    rw [tsum_fintype, Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin n × Fin n)] at hp
    rw [SemiRandomStrategy.historyPMF_zero, PMF.pure_apply_self, hp]
  | succ t ih =>
    have ht' : t < phase1Rounds ℓ n := Nat.lt_of_succ_le ht
    rw [(twoPhaseStrategy ℓ n).historyPMF_succ t, ih (le_of_lt ht'), PMF.bind_map]
    have hstep : ((fun hist ↦ (uniformSquaresPMF n 1).bind fun sq ↦
          ((twoPhaseStrategy ℓ n).choose t hist sq).map fun iv ↦
            Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2)) ∘ phase1Hist n t) =
        fun ω : Fin t → Fin n ↦ ((uniformSquaresPMF n 1).map fun sq ↦
          Fin.snoc (α := fun _ ↦ Fin n) ω (sq 0)).map (phase1Hist n (t + 1)) := by
      funext ω; rw [Function.comp_apply, PMF.map_comp]
      have hch : ∀ sq : Fin 1 → Fin n,
          ((twoPhaseStrategy ℓ n).choose t (phase1Hist n t ω) sq).map
              (fun iv ↦ Fin.snoc (α := fun _ ↦ Fin n × Fin n) (phase1Hist n t ω) (sq iv.1, iv.2)) =
            PMF.pure ((phase1Hist n (t + 1) ∘ fun sq' : Fin 1 → Fin n ↦
              Fin.snoc (α := fun _ ↦ Fin n) ω (sq' 0)) sq) := fun sq ↦ by
        rw [twoPhaseStrategy, SemiRandomStrategy.ofDet_choose, twoPhaseChoice]
        simp only [ht', ↓reduceIte, PMF.pure_map]
        congr 1; funext s
        exact Fin.lastCases (by simp [phase1Hist]) (fun _ ↦ by simp [phase1Hist]) s
      simp_rw [hch]; exact PMF.bind_pure_comp _ _
    rw [hstep, ← PMF.map_bind, uniformSquaresPMF_snoc]

private noncomputable def uniformVertexMeasure (n : ℕ) [NeZero n] : Measure (Fin n) :=
  ((uniformSquaresPMF n 1).map fun sq ↦ sq 0).toMeasure

private instance instIsProbabilityMeasureUniformVertexMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformVertexMeasure n) := by
  rw [uniformVertexMeasure]; infer_instance

private lemma uniformVertexMeasure_singleton (n : ℕ) [NeZero n] (v : Fin n) :
    uniformVertexMeasure n {v} = ((n : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformVertexMeasure, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    PMF.map_apply, tsum_fintype]
  have hiff : ∀ sq : Fin 1 → Fin n, (v = sq 0) ↔ sq = fun _ ↦ v := fun sq ↦
    ⟨fun h ↦ funext fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim _ _; exact h.symm,
     fun h ↦ (congrFun h 0).symm⟩
  simp_rw [hiff, uniformSquaresPMF_apply]; simp

private lemma measure_pi_uniformVertexMeasure_eq (n t : ℕ) [NeZero n] :
    Measure.pi (fun _ : Fin t ↦ uniformVertexMeasure n) =
      (uniformSquaresPMF n t).toMeasure := by
  ext E _
  have hE : E = ⋃ ω ∈ (Set.toFinite E).toFinset, ({ω} : Set (Fin t → Fin n)) := by ext ω; simp
  rw [hE, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete),
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hpi_set : ({ω} : Set (Fin t → Fin n)) = Set.univ.pi fun i : Fin t ↦ {ω i} := by
    ext x; simp [funext_iff]
  calc
    Measure.pi (fun _ : Fin t ↦ uniformVertexMeasure n) {ω}
      = Measure.pi (fun _ : Fin t ↦ uniformVertexMeasure n)
          (Set.univ.pi fun i : Fin t ↦ {ω i}) := by rw [hpi_set]
    _ = ((n ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [Measure.pi_pi]; simp_rw [uniformVertexMeasure_singleton]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow,
            Nat.cast_pow]
    _ = (uniformSquaresPMF n t).toMeasure {ω} := by
          rw [(uniformSquaresPMF n t).toMeasure_apply_singleton ω MeasurableSet.of_discrete,
            uniformSquaresPMF_apply]

private def circleCount (n t : ℕ) [NeZero n] (v : Fin n) : ℕ :=
  (Finset.univ.filter fun s : Fin t ↦ (⟨s.1 % n, Nat.mod_lt s.1 (NeZero.pos n)⟩ : Fin n) = v).card

private def squareCount {n t : ℕ} (v : Fin n) (ω : Fin t → Fin n) : ℕ :=
  (Finset.univ.filter fun s : Fin t ↦ ω s = v).card

private lemma degree_phase1Hist (n t : ℕ) [NeZero n] (ω : Fin t → Fin n) (v : Fin n) :
    (semiRandomGraphOfHist (phase1Hist n t ω)).degree v =
      squareCount v ω + circleCount n t v := by
  rw [degree_semiRandomGraphOfHist]; rfl

private lemma div_le_circleCount (n t : ℕ) [NeZero n] (v : Fin n) :
    t / n ≤ circleCount n t v := by
  have hn : 0 < n := NeZero.pos n
  let emb : Fin (t / n) ↪ Fin t :=
    { toFun := fun q ↦ ⟨q.1 * n + v.1, by
        have h1 : (q.1 + 1) * n ≤ (t / n) * n := Nat.mul_le_mul_right n q.2
        have h2 : (t / n) * n ≤ t := Nat.div_mul_le_self t n
        have hv : v.1 < n := v.2; nlinarith⟩
      inj' := fun q₁ q₂ h ↦ by
        have hval : q₁.1 * n + v.1 = q₂.1 * n + v.1 := congrArg Fin.val h
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn (by omega)) }
  have hsub : Finset.univ.map emb ⊆
      Finset.univ.filter fun s : Fin t ↦ (⟨s.1 % n, Nat.mod_lt s.1 hn⟩ : Fin n) = v := by
    intro s hs; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    change (q.1 * n + v.1) % n = v.1
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
  rw [circleCount]; simpa using Finset.card_le_card hsub

private lemma sub_circleCount_phase1Rounds_le (ℓ n : ℕ) [NeZero n] (v : Fin n) :
    (ℓ : ℝ) - (circleCount n (phase1Rounds ℓ n) v : ℝ) ≤
      (phase1Rounds ℓ n : ℝ) / (n : ℝ) + 1 := by
  set T₁ := phase1Rounds ℓ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hT₁_lt : T₁ ≤ n * (circleCount n T₁ v + 1) := calc
    T₁ = n * (T₁ / n) + T₁ % n := (Nat.div_add_mod T₁ n).symm
    _ ≤ n * circleCount n T₁ v + n := Nat.add_le_add
        (Nat.mul_le_mul_left n (div_le_circleCount n T₁ v))
        (le_of_lt (Nat.mod_lt T₁ (NeZero.pos n)))
    _ = n * (circleCount n T₁ v + 1) := by ring
  have hT₁_real : (T₁ : ℝ) ≤ (n : ℝ) * ((circleCount n T₁ v : ℝ) + 1) := by exact_mod_cast hT₁_lt
  have hc_real : (T₁ : ℝ) / (n : ℝ) ≤ (circleCount n T₁ v : ℝ) + 1 :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  have h2T₁_nat : ℓ * n ≤ 2 * T₁ := by dsimp only [T₁, phase1Rounds]; omega
  have h2T₁_real : (ℓ : ℝ) * (n : ℝ) ≤ 2 * (T₁ : ℝ) := by exact_mod_cast h2T₁_nat
  have hℓ_le : (ℓ : ℝ) ≤ 2 * ((T₁ : ℝ) / (n : ℝ)) := by
    rw [← mul_div_assoc]; exact (le_div_iff₀ hn_pos).mpr h2T₁_real
  linarith

private noncomputable def realDeficit (ℓ n t : ℕ) [NeZero n] (ω : Fin t → Fin n) : ℝ :=
  (intDeficit ℓ (semiRandomGraphOfHist (phase1Hist n t ω)).degree : ℝ)

private lemma squareCount_update {n t : ℕ} (v : Fin n) (ω : Fin t → Fin n) (i : Fin t)
    (u : Fin n) :
    squareCount v (Function.update ω i u) + (if ω i = v then 1 else 0) =
      squareCount v ω + (if u = v then 1 else 0) := by
  simp only [squareCount, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) (f := fun s ↦ if ω s = v then 1 else 0) _ (Finset.mem_univ i)]
  have heq : ∑ x ∈ Finset.univ.erase i, (if Function.update ω i u x = v then 1 else 0) =
      ∑ x ∈ Finset.univ.erase i, (if ω x = v then 1 else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
  rw [heq, Function.update_self]; omega

private lemma hasBoundedDifferences_realDeficit (ℓ n t : ℕ) [NeZero n] :
    HasBoundedDifferences (realDeficit ℓ n t) (fun _ : Fin t ↦ (1 : ℝ)) := by
  rw [hasBoundedDifferences_iff_update]
  intro i ω u
  by_cases hu : u = ω i
  · subst hu; simp
  · let w := ω i
    have huw : u ≠ w := hu
    let ω' := Function.update ω i u
    let term : (Fin t → Fin n) → Fin n → ℝ := fun x v ↦
      ((ℓ - (squareCount v x + circleCount n t v) : ℕ) : ℝ)
    have hD : ∀ x : Fin t → Fin n, realDeficit ℓ n t x = ∑ v : Fin n, term x v := fun x ↦ by
      simp [realDeficit, intDeficit, degree_phase1Hist, term]
    rw [hD ω', hD ω, ← Finset.sum_sub_distrib]
    have hrest : ∀ v ∈ (Finset.univ.erase u).erase w, term ω' v - term ω v = 0 := fun v hv ↦ by
      have hvw : w ≠ v := (Finset.ne_of_mem_erase hv).symm
      have hvu : u ≠ v := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)).symm
      have hsq := squareCount_update v ω i u
      simp only [w, hvw, hvu, ↓reduceIte, add_zero] at hsq
      simp [term, ω', hsq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩),
      Finset.sum_eq_zero hrest, add_zero]
    have hsq_u : squareCount u ω' = squareCount u ω + 1 := by
      simpa [ω', w, huw.symm] using squareCount_update u ω i u
    have hsq_w : squareCount w ω = squareCount w ω' + 1 := by
      simpa [ω', w, huw] using (squareCount_update w ω i u).symm
    have hdu1 : ((ℓ - (squareCount u ω + circleCount n t u) : ℕ) : ℝ) ≤
        ((ℓ - (squareCount u ω' + circleCount n t u) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : ℓ - (squareCount u ω + circleCount n t u) ≤
        ℓ - (squareCount u ω' + circleCount n t u) + 1)
    have hdu2 : ((ℓ - (squareCount u ω' + circleCount n t u) : ℕ) : ℝ) ≤
        ((ℓ - (squareCount u ω + circleCount n t u) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ℓ - (squareCount u ω' + circleCount n t u) ≤
        ℓ - (squareCount u ω + circleCount n t u))
    have hdw1 : ((ℓ - (squareCount w ω' + circleCount n t w) : ℕ) : ℝ) ≤
        ((ℓ - (squareCount w ω + circleCount n t w) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : ℓ - (squareCount w ω' + circleCount n t w) ≤
        ℓ - (squareCount w ω + circleCount n t w) + 1)
    have hdw2 : ((ℓ - (squareCount w ω + circleCount n t w) : ℕ) : ℝ) ≤
        ((ℓ - (squareCount w ω' + circleCount n t w) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ℓ - (squareCount w ω + circleCount n t w) ≤
        ℓ - (squareCount w ω' + circleCount n t w))
    rw [abs_le]; dsimp only [term]; exact ⟨by linarith, by linarith⟩

private lemma integral_uniformSquaresPMF_eq_sum {n t : ℕ} [NeZero n]
    (g : (Fin t → Fin n) → ℝ) :
    ∫ ω, g ω ∂(uniformSquaresPMF n t).toMeasure =
      ((n : ℝ) ^ t)⁻¹ * ∑ ω : Fin t → Fin n, g ω := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.real_def, (uniformSquaresPMF n t).toMeasure_apply_singleton ω
    MeasurableSet.of_discrete, uniformSquaresPMF_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.cast_pow, smul_eq_mul]

private lemma sum_centered_squareCount_sq_le (n t : ℕ) [NeZero n] (ht : 1 ≤ t) (v : Fin n) :
    ((n : ℝ) ^ t)⁻¹ * ∑ ω : Fin t → Fin n, ((squareCount v ω : ℝ) - (t : ℝ) / (n : ℝ)) ^ 2 ≤
      (t : ℝ) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let Y : Fin t → (Fin t → Fin n) → ℝ := fun s ω ↦
    (if ω s = v then (1 : ℝ) else 0) - (n : ℝ)⁻¹
  have hsumY : ∀ ω : Fin t → Fin n,
      ((squareCount v ω : ℝ) - (t : ℝ) / (n : ℝ)) ^ 2 =
        ∑ s : Fin t, ∑ r : Fin t, Y s ω * Y r ω := fun ω ↦ by
    have h1 : (squareCount v ω : ℝ) - (t : ℝ) / (n : ℝ) = ∑ s : Fin t, Y s ω := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, div_eq_mul_inv, squareCount, Finset.card_filter, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [h1, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsumY]; rw [Finset.sum_comm]
  have hinner : ∀ s : Fin t,
      (∑ ω : Fin t → Fin n, ∑ r : Fin t, Y s ω * Y r ω) ≤ (n : ℝ) ^ (t - 1) := fun s ↦ by
    rw [Finset.sum_comm]
    let e := Equiv.funSplitAt s (Fin n)
    have hpair : ∀ r : Fin t,
        (∑ ω : Fin t → Fin n, Y s ω * Y r ω) =
          if r = s then
            (n : ℝ) ^ (t - 1) * ∑ u : Fin n, ((if u = v then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2
          else 0 := fun r ↦ by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      by_cases hrs : r = s
      · subst hrs
        have hval : ∀ (u : Fin n) (rest : {j : Fin t // j ≠ r} → Fin n),
            Y r (e.symm (u, rest)) * Y r (e.symm (u, rest)) =
              ((if u = v then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2 := fun u rest ↦ by simp [Y, e, sq]
        simp_rw [hval, Finset.sum_const]
        have hcard : (Finset.univ : Finset ({j : Fin t // j ≠ r} → Fin n)).card = n ^ (t - 1) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
            Fintype.card_fin, Fintype.card_unique]
        simp only [hcard, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, ↓reduceIte]
      · have hval : ∀ (u : Fin n) (rest : {j : Fin t // j ≠ s} → Fin n),
            Y s (e.symm (u, rest)) * Y r (e.symm (u, rest)) =
              ((if u = v then (1 : ℝ) else 0) - (n : ℝ)⁻¹) *
                ((if rest ⟨r, hrs⟩ = v then (1 : ℝ) else 0) - (n : ℝ)⁻¹) := fun u rest ↦ by
          simp [Y, e, hrs]
        simp_rw [hval, ← Finset.mul_sum, ← Finset.sum_mul]
        have hzero : ∑ u : Fin n, ((if u = v then (1 : ℝ) else 0) - (n : ℝ)⁻¹) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ v]
          simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_ne, sub_self]
        rw [hzero, zero_mul, ite_eq_right_iff.mpr fun h ↦ (hrs h).elim]
    simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    suffices hvar : ∑ u : Fin n, ((if u = v then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2 ≤ 1 by
      simpa using mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (t - 1))
    have hexp : ∀ u : Fin n, ((if u = v then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2 =
        (if u = v then (1 : ℝ) else 0) * (1 - 2 * (n : ℝ)⁻¹) + ((n : ℝ)⁻¹) ^ 2 := fun _ ↦ by
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_ite_eq' Finset.univ v, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [Finset.mem_univ, ↓reduceIte, one_mul, nsmul_eq_mul]
    have hident : 1 - 2 * (n : ℝ)⁻¹ + (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 = 1 - (n : ℝ)⁻¹ := by
      field_simp [hn_ne]; ring
    rw [hident]; linarith [inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc
    ((n : ℝ) ^ t)⁻¹ * ∑ s : Fin t, ∑ ω : Fin t → Fin n, ∑ r : Fin t, Y s ω * Y r ω
      ≤ ((n : ℝ) ^ t)⁻¹ * ∑ _s : Fin t, (n : ℝ) ^ (t - 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hinner s) (by positivity)
    _ = (t : ℝ) / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpow : (n : ℝ) ^ t = (n : ℝ) * (n : ℝ) ^ (t - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
        rw [hpow]; field_simp [hn_ne]

private lemma integral_realDeficit_phase1_le (ℓ n : ℕ) [NeZero n] (hℓ : 1 ≤ ℓ) :
    ∫ ω, realDeficit ℓ n (phase1Rounds ℓ n) ω
        ∂Measure.pi (fun _ : Fin (phase1Rounds ℓ n) ↦ uniformVertexMeasure n) ≤
      (1 + Real.sqrt (((ℓ : ℝ) + 1) / 2)) * (n : ℝ) := by
  set T₁ := phase1Rounds ℓ n
  let A := Real.sqrt (((ℓ : ℝ) + 1) / 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA_sq : A ^ 2 = ((ℓ : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
  have hT₁_ge : 1 ≤ T₁ := by
    have : 1 ≤ ℓ * n := Nat.mul_pos hℓ (NeZero.pos n)
    dsimp only [T₁, phase1Rounds]; omega
  have hT₁_div_le : (T₁ : ℝ) / (n : ℝ) ≤ A ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hn1 : 1 ≤ n := NeZero.pos n
    have hnat : 2 * T₁ ≤ (ℓ + 1) * n := by
      have : 2 * T₁ ≤ ℓ * n + 1 := by dsimp only [T₁, phase1Rounds]; omega
      nlinarith
    have hreal : 2 * (T₁ : ℝ) ≤ ((ℓ : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hnat
    rw [hA_sq, div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  rw [measure_pi_uniformVertexMeasure_eq, integral_uniformSquaresPMF_eq_sum]
  have hsum_def : ∀ ω : Fin T₁ → Fin n, realDeficit ℓ n T₁ ω =
      ∑ v : Fin n, ((ℓ - (squareCount v ω + circleCount n T₁ v) : ℕ) : ℝ) := fun ω ↦ by
    simp [realDeficit, intDeficit, degree_phase1Hist]
  simp_rw [hsum_def]; rw [Finset.sum_comm, Finset.mul_sum]
  have hv_le : ∀ v : Fin n,
      ((n : ℝ) ^ T₁)⁻¹ * ∑ ω : Fin T₁ → Fin n,
          ((ℓ - (squareCount v ω + circleCount n T₁ v) : ℕ) : ℝ) ≤ 1 + A := fun v ↦ by
    have hpt : ∀ ω : Fin T₁ → Fin n,
        ((ℓ - (squareCount v ω + circleCount n T₁ v) : ℕ) : ℝ) ≤
          (1 + A / 2) + ((squareCount v ω : ℝ) - (T₁ : ℝ) / (n : ℝ)) ^ 2 / (2 * A) := fun ω ↦ by
      let z := (squareCount v ω : ℝ) - (T₁ : ℝ) / (n : ℝ)
      have hz_amgm : |z| ≤ z ^ 2 / (2 * A) + A / 2 := by
        have hdiv : 0 ≤ (|z| - A) ^ 2 / (2 * A) := div_nonneg (sq_nonneg _) (by positivity)
        have hid : z ^ 2 / (2 * A) + A / 2 - |z| = (|z| - A) ^ 2 / (2 * A) := by
          have habs_sq : |z| ^ 2 = z ^ 2 := sq_abs z; field_simp [hA_pos.ne']; linarith [habs_sq]
        linarith
      by_cases hle : squareCount v ω + circleCount n T₁ v ≤ ℓ
      · rw [Nat.cast_sub hle, Nat.cast_add]
        have hc := sub_circleCount_phase1Rounds_le ℓ n v
        have hnegz : -z ≤ |z| := neg_le_abs z
        dsimp only [z, T₁] at *; linarith
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]; positivity
    have hn_ne : ((n : ℝ) ^ T₁) ≠ 0 := pow_ne_zero T₁ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    calc
      ((n : ℝ) ^ T₁)⁻¹ * ∑ ω : Fin T₁ → Fin n,
          ((ℓ - (squareCount v ω + circleCount n T₁ v) : ℕ) : ℝ)
        ≤ ((n : ℝ) ^ T₁)⁻¹ * ∑ ω : Fin T₁ → Fin n,
            ((1 + A / 2) + ((squareCount v ω : ℝ) - (T₁ : ℝ) / (n : ℝ)) ^ 2 / (2 * A)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hpt ω) (by positivity)
      _ = (1 + A / 2) + (((n : ℝ) ^ T₁)⁻¹ * ∑ ω : Fin T₁ → Fin n,
            ((squareCount v ω : ℝ) - (T₁ : ℝ) / (n : ℝ)) ^ 2) / (2 * A) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.sum_div,
            mul_add, inv_mul_cancel_left₀ hn_ne, mul_div_assoc]
      _ ≤ (1 + A / 2) + A ^ 2 / (2 * A) := add_le_add_right
          (div_le_div_of_nonneg_right
            ((sum_centered_squareCount_sq_le n T₁ hT₁_ge v).trans hT₁_div_le) (by positivity)) _
      _ = 1 + A := by field_simp [hA_pos.ne']; ring
  calc
    (∑ v : Fin n, ((n : ℝ) ^ T₁)⁻¹ * ∑ ω : Fin T₁ → Fin n,
        ((ℓ - (squareCount v ω + circleCount n T₁ v) : ℕ) : ℝ))
      ≤ ∑ _v : Fin n, (1 + A) := Finset.sum_le_sum fun v _ ↦ hv_le v
    _ = (1 + A) * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma phase1_bad_prob_le_exp (ℓ n : ℕ) [NeZero n] (hℓ : 1 ≤ ℓ) :
    1 - Real.exp (-2 * (n : ℝ) ^ 2 / (phase1Rounds ℓ n : ℝ)) ≤
      (twoPhaseStrategy ℓ n).probGraph (minDegreeProp ℓ)
        (phase1Rounds ℓ n + phase2Rounds ℓ n) := by
  set T₁ := phase1Rounds ℓ n
  set T₂ := phase2Rounds ℓ n
  let π := Measure.pi (fun _ : Fin T₁ ↦ uniformVertexMeasure n)
  have hmap : ((twoPhaseStrategy ℓ n).historyPMF T₁).toMeasure = π.map (phase1Hist n T₁) := by
    rw [twoPhaseStrategy_historyPMF_phase1 le_rfl,
      ← PMF.toMeasure_map _ _ Measurable.of_discrete, ← measure_pi_uniformVertexMeasure_eq]
  have hgood_eq : ((twoPhaseStrategy ℓ n).historyPMF T₁).toMeasure.real
        {hist₁ | intDeficit ℓ (semiRandomGraphOfHist hist₁).degree ≤ T₂} =
      π.real {ω : Fin T₁ → Fin n | realDeficit ℓ n T₁ ω ≤ (T₂ : ℝ)} := by
    rw [hmap, Measure.real_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.real_def]
    congr 2; ext ω; simp [realDeficit]
  have hcompl : 1 - π.real {ω : Fin T₁ → Fin n | (T₂ : ℝ) < realDeficit ℓ n T₁ ω} =
      π.real {ω : Fin T₁ → Fin n | realDeficit ℓ n T₁ ω ≤ (T₂ : ℝ)} := by
    have hce : ({ω : Fin T₁ → Fin n | (T₂ : ℝ) < realDeficit ℓ n T₁ ω})ᶜ =
        {ω : Fin T₁ → Fin n | realDeficit ℓ n T₁ ω ≤ (T₂ : ℝ)} := by ext ω; simp
    rw [← hce, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hsub : {ω : Fin T₁ → Fin n | (T₂ : ℝ) < realDeficit ℓ n T₁ ω} ⊆
      {ω : Fin T₁ → Fin n | (n : ℝ) ≤ realDeficit ℓ n T₁ ω - ∫ ω', realDeficit ℓ n T₁ ω' ∂π} := by
    intro ω hω
    have hT₂_ge : (2 + Real.sqrt (((ℓ : ℝ) + 1) / 2)) * (n : ℝ) ≤ (T₂ : ℝ) := Nat.le_ceil _
    have hmean := integral_realDeficit_phase1_le ℓ n hℓ
    rw [Set.mem_ofPred_eq] at hω ⊢; dsimp only [T₁, π] at *; linarith
  have hmcd := (hasBoundedDifferences_realDeficit ℓ n T₁).measureReal_sub_integral_ge_le
    (fun _ : Fin T₁ ↦ uniformVertexMeasure n) Measurable.of_discrete (Nat.cast_nonneg n)
  have hsum1 : (∑ _ : Fin T₁, (1 : ℝ) ^ 2) = (T₁ : ℝ) := by simp
  rw [hsum1] at hmcd
  have hbad_le : π.real {ω : Fin T₁ → Fin n | (T₂ : ℝ) < realDeficit ℓ n T₁ ω} ≤
      Real.exp (-2 * (n : ℝ) ^ 2 / (T₁ : ℝ)) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans hmcd
  linarith [twoPhaseStrategy_probGraph_ge_phase1 (ℓ := ℓ) (n := n), hgood_eq, hcompl, hbad_le]

/-- Explicit non-asymptotic upper bound on the asymptotic minimum-degree threshold: for all
`ℓ k : ℕ` with `1 ≤ k`,
`semiRandomTau (minDegreeProp ℓ) k ≤ ENNReal.ofReal ((ℓ : ℝ) / 2 + 2 + √((ℓ + 1) / 2))`. -/
theorem semiRandomTau_minDegreeProp_le_add_sqrt (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    semiRandomTau (minDegreeProp ℓ) k ≤
      ENNReal.ofReal ((ℓ : ℝ) / 2 + 2 + Real.sqrt (((ℓ : ℝ) + 1) / 2)) := by
  refine (semiRandomTau_anti_choices (minDegreeProp ℓ) hk).trans ?_
  let c₀ : ℝ := (ℓ : ℝ) / 2 + 2 + Real.sqrt (((ℓ : ℝ) + 1) / 2)
  have hc₀_nonneg : 0 ≤ c₀ := by positivity
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · classical
    have h0 : semiRandomTau (minDegreeProp 0) 1 ≤ ENNReal.ofReal 0 := by
      refine semiRandomTau_le_of_aas (isMonotoneGraphProp_minDegreeProp 0)
        (fun n _ ↦ twoPhaseStrategy 0 n) (fun _ ↦ 0) (Eventually.of_forall fun _ ↦ by simp) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [hn, ↓reduceDIte]
      let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      rw [(twoPhaseStrategy 0 n).probGraph_zero (minDegreeProp 0)]
      simp [minDegreeProp_zero]
    exact h0.trans (ENNReal.ofReal_le_ofReal hc₀_nonneg)
  · have haas : Tendsto (fun n : ℕ ↦ if h : 0 < n then
        let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
        (twoPhaseStrategy ℓ n).probGraph (minDegreeProp ℓ)
          (phase1Rounds ℓ n + phase2Rounds ℓ n) else 0) Filter.atTop (nhds 1) := by
      have hexp0 : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-4 * (n : ℝ) / ((ℓ : ℝ) + 1)))
          Filter.atTop (nhds 1) := by
        have hlin : Tendsto (fun n : ℕ ↦ (-4 / ((ℓ : ℝ) + 1)) * (n : ℝ))
            Filter.atTop Filter.atBot :=
          Tendsto.const_mul_atTop_of_neg
            (div_neg_of_neg_of_pos (by norm_num) (by positivity)) tendsto_natCast_atTop_atTop
        have hfn : ∀ n : ℕ, -4 * (n : ℝ) / ((ℓ : ℝ) + 1) = (-4 / ((ℓ : ℝ) + 1)) * (n : ℝ) :=
          fun _ ↦ by ring
        simp_rw [hfn]
        simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hlin)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp0 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        simp only [hn, ↓reduceDIte]
        let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
        refine le_trans ?_ (phase1_bad_prob_le_exp ℓ n hℓ)
        have hT₁_pos : 0 < phase1Rounds ℓ n := by
          have : 1 ≤ ℓ * n := Nat.mul_pos hℓ hn; dsimp only [phase1Rounds]; omega
        have hT₁_le : 2 * (phase1Rounds ℓ n : ℝ) ≤ ((ℓ : ℝ) + 1) * (n : ℝ) := by
          have hnat : 2 * phase1Rounds ℓ n ≤ (ℓ + 1) * n := by
            have : 2 * phase1Rounds ℓ n ≤ ℓ * n + 1 := by dsimp only [phase1Rounds]; omega
            nlinarith
          exact_mod_cast hnat
        have hexp_le : Real.exp (-2 * (n : ℝ) ^ 2 / (phase1Rounds ℓ n : ℝ)) ≤
            Real.exp (-4 * (n : ℝ) / ((ℓ : ℝ) + 1)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hT₁_pos) (by positivity)]
          nlinarith [hT₁_le]
        linarith
      · filter_upwards [eventually_gt_atTop 0] with n hn
        simp only [hn, ↓reduceDIte]
        let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
        exact (twoPhaseStrategy ℓ n).probGraph_le_one (minDegreeProp ℓ) _
    have hfor_delta : ∀ δ : ℝ, 0 < δ →
        semiRandomTau (minDegreeProp ℓ) 1 ≤ ENNReal.ofReal (c₀ + δ) := fun δ hδ ↦ by
      refine semiRandomTau_le_of_aas (isMonotoneGraphProp_minDegreeProp ℓ)
        (fun n _ ↦ twoPhaseStrategy ℓ n) (fun n ↦ phase1Rounds ℓ n + phase2Rounds ℓ n) ?_ haas
      filter_upwards [eventually_ge_atTop (⌈2 / δ⌉₊ + 1)] with n hn
      have h2_le : 2 ≤ (n : ℝ) * δ :=
        (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_of_lt hn))
      have hT₁ : 2 * (phase1Rounds ℓ n : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) + 1 := by
        exact_mod_cast (show 2 * phase1Rounds ℓ n ≤ ℓ * n + 1 by dsimp only [phase1Rounds]; omega)
      have hT₂ : (phase2Rounds ℓ n : ℝ) ≤
          (2 + Real.sqrt (((ℓ : ℝ) + 1) / 2)) * (n : ℝ) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      push_cast; dsimp only [c₀]; linarith
    have hne_top : semiRandomTau (minDegreeProp ℓ) 1 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfor_delta 1 zero_lt_one)
    rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hfor_delta δ hδ)

/-- Finiteness of the asymptotic minimum-degree threshold `semiRandomTau (minDegreeProp ℓ) k` for
every `ℓ : ℕ` and `1 ≤ k`. -/
theorem semiRandomTau_minDegreeProp_ne_top (ℓ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    semiRandomTau (minDegreeProp ℓ) k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (semiRandomTau_minDegreeProp_le_add_sqrt ℓ hk)

private lemma add_sqrt_le_mul_log_bound {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (ℓ : ℝ) / 2 + 2 + Real.sqrt (((ℓ : ℝ) + 1) / 2) ≤
      ((ℓ : ℝ) / 2) * (1 + 8 * Real.sqrt (Real.log ℓ / ℓ)) := by
  have hx2 : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr hℓ
  have hx_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hlogx : (1 / 2 : ℝ) ≤ Real.log (ℓ : ℝ) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    exact h2.trans (Real.log_le_log (by norm_num) hx2)
  have hsqrt_half_ge_one : 1 ≤ Real.sqrt ((ℓ : ℝ) / 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_add_le : Real.sqrt (((ℓ : ℝ) + 1) / 2) ≤ 2 * Real.sqrt ((ℓ : ℝ) / 2) := calc
    Real.sqrt (((ℓ : ℝ) + 1) / 2) ≤ Real.sqrt (4 * ((ℓ : ℝ) / 2)) :=
      Real.sqrt_le_sqrt (by linarith)
    _ = 2 * Real.sqrt ((ℓ : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_le_log : Real.sqrt ((ℓ : ℝ) / 2) ≤ Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hprod : (((ℓ : ℝ) / 2) * 8) * Real.sqrt (Real.log (ℓ : ℝ) / (ℓ : ℝ)) =
      4 * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
    have h4x : 4 * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ)) =
        Real.sqrt (16 * ((ℓ : ℝ) * Real.log (ℓ : ℝ))) := by
      conv_rhs =>
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    have hlhs : (((ℓ : ℝ) / 2) * 8) * Real.sqrt (Real.log (ℓ : ℝ) / (ℓ : ℝ)) =
        Real.sqrt ((4 * (ℓ : ℝ)) ^ 2) * Real.sqrt (Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
      rw [Real.sqrt_sq (by positivity)]; ring
    rw [hlhs, ← Real.sqrt_mul (sq_nonneg _), h4x]
    congr 1; field_simp [hx_pos.ne']; ring
  linarith [hsqrt_half_ge_one, hsqrt_add_le, hsqrt_le_log, hprod]

/-- Quantitative two-sided bounds on the asymptotic minimum-degree threshold for `1 ≤ k` and
`2 ≤ ℓ`: `(ℓ / 2) ≤ τ_{𝒫_ℓ}(k) ≤ (ℓ / 2) (1 + 8 √(log ℓ / ℓ))`. -/
theorem semiRandomTau_minDegreeProp_large_degree_bounds {k : ℕ} (hk : 1 ≤ k) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    ENNReal.ofReal ((ℓ : ℝ) / 2) ≤ semiRandomTau (minDegreeProp ℓ) k ∧
      semiRandomTau (minDegreeProp ℓ) k ≤
        ENNReal.ofReal (((ℓ : ℝ) / 2) * (1 + 8 * Real.sqrt (Real.log ℓ / ℓ))) :=
  ⟨le_semiRandomTau_minDegreeProp ℓ k,
    (semiRandomTau_minDegreeProp_le_add_sqrt ℓ hk).trans
      (ENNReal.ofReal_le_ofReal (add_sqrt_le_mul_log_bound hℓ))⟩

private lemma toReal_semiRandomTau_minDegreeProp_bounds {k : ℕ} (hk : 1 ≤ k) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    (ℓ : ℝ) / 2 ≤ (semiRandomTau (minDegreeProp ℓ) k).toReal ∧
      (semiRandomTau (minDegreeProp ℓ) k).toReal ≤
        ((ℓ : ℝ) / 2) * (1 + 8 * Real.sqrt (Real.log ℓ / ℓ)) := by
  obtain ⟨hlow, hhigh⟩ := semiRandomTau_minDegreeProp_large_degree_bounds hk hℓ
  have hlog_nn : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ))
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono (semiRandomTau_minDegreeProp_ne_top ℓ hk) hlow
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Big-$O$ error bound as `ℓ → ∞` for fixed `k ≥ 1`:
`(semiRandomTau (minDegreeProp ℓ) k).toReal - ℓ / 2 =O[atTop] (ℓ / 2) √(log ℓ / ℓ)`. -/
theorem isBigO_semiRandomTau_minDegreeProp_large_degree {k : ℕ} (hk : 1 ≤ k) :
    (fun ℓ : ℕ ↦ (semiRandomTau (minDegreeProp ℓ) k).toReal - (ℓ : ℝ) / 2) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ ((ℓ : ℝ) / 2) * Real.sqrt (Real.log ℓ / ℓ)) := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  obtain ⟨hlow_r, hhigh_r⟩ := toReal_semiRandomTau_minDegreeProp_bounds hk hℓ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (by positivity)]
  linarith

/-- Asymptotic equivalence `(semiRandomTau (minDegreeProp ℓ) k).toReal / (ℓ / 2) → 1` as
`ℓ → ∞` for every fixed `1 ≤ k`. -/
theorem tendsto_semiRandomTau_minDegreeProp_div_large_degree {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun ℓ : ℕ ↦ (semiRandomTau (minDegreeProp ℓ) k).toReal / ((ℓ : ℝ) / 2))
      Filter.atTop (nhds 1) := by
  have hlog_div : Tendsto (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ) / (ℓ : ℝ)) Filter.atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0)).comp tendsto_natCast_atTop_atTop
  have hsqrt0 : Tendsto (fun ℓ : ℕ ↦ Real.sqrt (Real.log (ℓ : ℝ) / (ℓ : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hlog_div; rwa [Real.sqrt_zero] at h
  have hupper_tendsto : Tendsto
      (fun ℓ : ℕ ↦ 1 + 8 * Real.sqrt (Real.log (ℓ : ℝ) / (ℓ : ℝ))) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hsqrt0.const_mul 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    exact (one_le_div (by positivity)).mpr (toReal_semiRandomTau_minDegreeProp_bounds hk hℓ).1
  · filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    have hhigh_r := (toReal_semiRandomTau_minDegreeProp_bounds hk hℓ).2
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end LargeDegree

/-! ### Section 5: Large-$k$ Asymptotics via Multi-Phase Greedy Strategy -/

section LargeChoices

private noncomputable def degEqFinset {n : ℕ} (q : ℕ) (G : Graph (Fin n) ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v : Fin n ↦ G.degree v = q

private lemma mem_degEqFinset {n q : ℕ} {G : Graph (Fin n) ℕ} {v : Fin n} :
    v ∈ degEqFinset q G ↔ G.degree v = q := by
  classical
  simp [degEqFinset]

private lemma card_degEqFinset_eq_zero_iff {n q : ℕ} {G : Graph (Fin n) ℕ}
    (hmin : minDegreeProp q G) (hV : V(G) = Set.univ) :
    (degEqFinset q G).card = 0 ↔ minDegreeProp (q + 1) G := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, minDegreeProp_def]
  simp_rw [mem_degEqFinset]
  refine ⟨fun h v hv ↦ ?_, fun h v hvq ↦ ?_⟩
  · have hge := (minDegreeProp_def q G).mp hmin v hv
    have hne := h v
    omega
  · have hge := h v (hV ▸ Set.mem_univ v)
    omega

private lemma degEqFinset_snoc_eq_erase {n t q : ℕ} {hist : Fin t → Fin n × Fin n}
    (hmin : minDegreeProp q (semiRandomGraphOfHist hist)) (uv : Fin n × Fin n) :
    degEqFinset q (semiRandomGraphOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)) =
      ((degEqFinset q (semiRandomGraphOfHist hist)).erase uv.1).erase uv.2 := by
  ext w
  simp only [Finset.mem_erase, mem_degEqFinset, degree_semiRandomGraphOfHist_snoc]
  have hw := (minDegreeProp_def q _).mp hmin w (by simp)
  by_cases h1 : uv.1 = w <;> by_cases h2 : uv.2 = w <;> simp [h1, h2, eq_comm] <;> omega

private lemma card_degEqFinset_mono {n t₁ t₂ q : ℕ} (hle : t₁ ≤ t₂)
    (hist : Fin t₂ → Fin n × Fin n)
    (hmin : minDegreeProp q (semiRandomGraphOfHist (hist ∘ Fin.castLE hle))) :
    (degEqFinset q (semiRandomGraphOfHist hist)).card ≤
      (degEqFinset q (semiRandomGraphOfHist (hist ∘ Fin.castLE hle))).card := by
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [mem_degEqFinset] at hw ⊢
  have hge := (minDegreeProp_def q _).mp hmin w (by simp)
  have hle_deg := degree_le_of_isSubgraph
    (semiRandomGraphOfHist_castLE_isSpanningSubgraph hle hist).le w
  omega

private lemma card_degEqFinset_greedy_snoc_le {n k t q : ℕ} [NeZero n] [NeZero k]
    {hist : Fin t → Fin n × Fin n} (hmin : minDegreeProp q (semiRandomGraphOfHist hist))
    (sq : Fin k → Fin n) :
    (degEqFinset q (semiRandomGraphOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
      (sq (greedyMinDegChoice t hist sq).1, (greedyMinDegChoice t hist sq).2)))).card ≤
      (degEqFinset q (semiRandomGraphOfHist hist)).card - 1 := by
  rw [degEqFinset_snoc_eq_erase hmin]
  rcases Nat.eq_zero_or_pos (degEqFinset q (semiRandomGraphOfHist hist)).card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]; simp
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    by_cases h1 : sq (greedyMinDegChoice t hist sq).1 ∈ degEqFinset q (semiRandomGraphOfHist hist)
    · exact Finset.card_erase_le.trans (by rw [Finset.card_erase_of_mem h1])
    · have hge : q ≤ (semiRandomGraphOfHist hist).degree (sq (greedyMinDegChoice t hist sq).1) :=
        (minDegreeProp_def q _).mp hmin _ (by simp)
      have hne : (semiRandomGraphOfHist hist).degree (sq (greedyMinDegChoice t hist sq).1) ≠ q :=
        fun heq ↦ h1 (mem_degEqFinset.mpr heq)
      have hv := greedyMinDegChoice_snd_degree_eq_of_lt (sq := sq)
        (fun u ↦ (minDegreeProp_def q _).mp hmin u (by simp))
        ⟨w, mem_degEqFinset.mp hw⟩ (by omega)
      have hmem : (greedyMinDegChoice t hist sq).2 ∈
          (degEqFinset q (semiRandomGraphOfHist hist)).erase
            (sq (greedyMinDegChoice t hist sq).1) :=
        Finset.mem_erase.mpr ⟨hv.2, mem_degEqFinset.mpr hv.1⟩
      rw [Finset.card_erase_of_mem hmem]
      exact Nat.sub_le_sub_right Finset.card_erase_le 1

private lemma card_degEqFinset_greedy_snoc_add_two_le {n k t q : ℕ} [NeZero n] [NeZero k]
    {hist : Fin t → Fin n × Fin n} (hmin : minDegreeProp q (semiRandomGraphOfHist hist))
    (sq : Fin k → Fin n)
    (hcard : 2 ≤ (degEqFinset q (semiRandomGraphOfHist hist)).card)
    (hhit : ∃ j : Fin k, sq j ∈ degEqFinset q (semiRandomGraphOfHist hist)) :
    (degEqFinset q (semiRandomGraphOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
      (sq (greedyMinDegChoice t hist sq).1, (greedyMinDegChoice t hist sq).2)))).card + 2 ≤
      (degEqFinset q (semiRandomGraphOfHist hist)).card := by
  obtain ⟨j, hj⟩ := hhit
  have h1 : sq (greedyMinDegChoice t hist sq).1 ∈ degEqFinset q (semiRandomGraphOfHist hist) := by
    have hle := greedyMinDegChoice_fst_degree_le t hist sq j
    have hge : q ≤ (semiRandomGraphOfHist hist).degree (sq (greedyMinDegChoice t hist sq).1) :=
      (minDegreeProp_def q _).mp hmin _ (by simp)
    have hj_eq : (semiRandomGraphOfHist hist).degree (sq j) = q := mem_degEqFinset.mp hj
    exact mem_degEqFinset.mpr (by omega)
  have hcard' : 2 ≤ (Finset.univ.filter
      fun w : Fin n ↦ (semiRandomGraphOfHist hist).degree w = q).card := by
    have heq : (Finset.univ.filter fun w : Fin n ↦ (semiRandomGraphOfHist hist).degree w = q) =
        degEqFinset q (semiRandomGraphOfHist hist) := by
      ext w; simp [mem_degEqFinset]
    rwa [heq]
  have hv := greedyMinDegChoice_snd_degree_eq_of_two_le_card (k := k) (sq := sq)
    (fun u ↦ (minDegreeProp_def q _).mp hmin u (by simp)) hcard'
  have h2 : (greedyMinDegChoice t hist sq).2 ∈
      (degEqFinset q (semiRandomGraphOfHist hist)).erase (sq (greedyMinDegChoice t hist sq).1) :=
    Finset.mem_erase.mpr ⟨hv.2, mem_degEqFinset.mpr hv.1⟩
  rw [degEqFinset_snoc_eq_erase hmin, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]
  omega

private lemma card_squares_exists_mem_ge {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (U : Finset (Fin n))
    (hU : (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) ≤ (U.card : ℝ)) :
    (1 - 1 / (k : ℝ)) * ((n : ℝ) ^ k) ≤
      ((Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U).card : ℝ) := by
  let Miss : Finset (Fin k → Fin n) := Fintype.piFinset fun _ : Fin k ↦ Uᶜ
  have hcompl : (Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U) = Missᶜ := by
    ext sq; simp [Miss, Fintype.mem_piFinset]
  have hMiss_card : Miss.card = (n - U.card) ^ k := by
    rw [Fintype.card_piFinset_const, Finset.card_compl, Fintype.card_fin]
  have hle_n : U.card ≤ n := U.card_le_univ.trans_eq (Fintype.card_fin n)
  have hMiss_le : Miss.card ≤ n ^ k := hMiss_card ▸ Nat.pow_le_pow_left (Nat.sub_le n U.card) k
  have hcard_eq : ((Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ j : Fin k, sq j ∈ U).card : ℝ) =
      (n : ℝ) ^ k - ((n - U.card : ℕ) : ℝ) ^ k := by
    rw [hcompl, Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_sub hMiss_le, hMiss_card, Nat.cast_pow, Nat.cast_pow]
  rw [hcard_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hratio_nn : 0 ≤ 1 - (U.card : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hle_n
  have hsub_eq : ((n - U.card : ℕ) : ℝ) = (n : ℝ) * (1 - (U.card : ℝ) / (n : ℝ)) := by
    rw [Nat.cast_sub hle_n]; field_simp [hn_pos.ne']
  have hexp_step : (1 - (U.card : ℝ) / (n : ℝ)) ^ k ≤ (k : ℝ)⁻¹ := by
    have h1 : 1 - (U.card : ℝ) / (n : ℝ) ≤ Real.exp (-((U.card : ℝ) / (n : ℝ))) := by
      have := Real.add_one_le_exp (-((U.card : ℝ) / (n : ℝ))); linarith
    calc
      (1 - (U.card : ℝ) / (n : ℝ)) ^ k
        ≤ Real.exp (-((U.card : ℝ) / (n : ℝ))) ^ k := pow_le_pow_left₀ hratio_nn h1 k
      _ = Real.exp (-((k : ℝ) * (U.card : ℝ) / (n : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (Real.log ((k : ℝ)⁻¹)) := by
          rw [Real.log_inv]; refine Real.exp_le_exp.mpr ?_
          have hmul : (n : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * (U.card : ℝ) := by
            have := (div_le_iff₀ hk_pos).mp hU; linarith
          rw [neg_le_neg_iff, le_div_iff₀ hn_pos]; linarith
      _ = (k : ℝ)⁻¹ := Real.exp_log (inv_pos.mpr hk_pos)
  have hpow_le : ((n - U.card : ℕ) : ℝ) ^ k ≤ (1 / (k : ℝ)) * (n : ℝ) ^ k := by
    rw [hsub_eq, mul_pow, mul_comm ((n : ℝ) ^ k), one_div]
    exact mul_le_mul_of_nonneg_right hexp_step (pow_nonneg hn_pos.le k)
  linarith

private noncomputable def largeChoicesSubphase1Rounds (n k : ℕ) : ℕ :=
  ⌈(1 / 2 + 1 / (k : ℝ)) * (n : ℝ)⌉₊

private noncomputable def largeChoicesSubphase2Rounds (n k : ℕ) : ℕ :=
  max 2 ⌈(n : ℝ) * Real.log (k : ℝ) / (k : ℝ)⌉₊

private noncomputable def largeChoicesPhaseRounds (n k : ℕ) : ℕ :=
  largeChoicesSubphase1Rounds n k + largeChoicesSubphase2Rounds n k

private def IsGreedyDegSeq (n q m_thr T₀ : ℕ) :
    ∀ s : ℕ, (Fin (T₀ + s) → Fin n × Fin n) → Prop
  | 0, _ => True
  | s + 1, hist =>
      IsGreedyDegSeq n q m_thr T₀ s (hist ∘ Fin.castSucc) ∧
        ((degEqFinset q (semiRandomGraphOfHist hist)).card ≤ m_thr ∨
          (degEqFinset q (semiRandomGraphOfHist hist)).card + 1 ≤
            (degEqFinset q (semiRandomGraphOfHist (hist ∘ Fin.castSucc))).card)

private noncomputable def subphase1Phi (n q m_thr M T₀ : ℕ) :
    ∀ s : ℕ, (Fin (T₀ + s) → Fin n × Fin n) → ℕ
  | 0, _ => 0
  | s + 1, hist =>
      let prev := subphase1Phi n q m_thr M T₀ s (hist ∘ Fin.castSucc)
      let c' := (degEqFinset q (semiRandomGraphOfHist hist)).card
      let c := (degEqFinset q (semiRandomGraphOfHist (hist ∘ Fin.castSucc))).card
      if c' ≤ m_thr ∨ ¬ (c' + 1 ≤ c) then prev + M
      else prev + if c' + 2 ≤ c then 1 else 0

private lemma subphase1Phi_bound_of_isGreedyDegSeq {n q m_thr M T₀ : ℕ} :
    ∀ (s : ℕ) (hist : Fin (T₀ + s) → Fin n × Fin n),
      minDegreeProp q (semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₀ s))) →
      IsGreedyDegSeq n q m_thr T₀ s hist →
      m_thr < (degEqFinset q (semiRandomGraphOfHist hist)).card →
      (degEqFinset q (semiRandomGraphOfHist hist)).card + s +
        subphase1Phi n q m_thr M T₀ s hist ≤
          (degEqFinset q (semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₀ s)))).card
  | 0, hist, _, _, _ => by
      have hid : hist ∘ Fin.castLE (Nat.le_add_right T₀ 0) = hist := funext fun _ ↦ rfl
      rw [hid]; simp [subphase1Phi]
  | s + 1, hist, hmin₀, hgr, hgt => by
      have hcast : (hist ∘ Fin.castSucc) ∘ Fin.castLE (Nat.le_add_right T₀ s) =
          hist ∘ Fin.castLE (Nat.le_add_right T₀ (s + 1)) := funext fun _ ↦ rfl
      have hmin_s : minDegreeProp q (semiRandomGraphOfHist (hist ∘ Fin.castSucc)) :=
        (isMonotoneGraphProp_def _).mp (isMonotoneGraphProp_minDegreeProp q)
          (semiRandomGraphOfHist_castLE_isSpanningSubgraph (Nat.le_add_right T₀ s)
            (hist ∘ Fin.castSucc)) (hcast.symm ▸ hmin₀)
      have hc_le : (degEqFinset q (semiRandomGraphOfHist hist)).card ≤
          (degEqFinset q (semiRandomGraphOfHist (hist ∘ Fin.castSucc))).card := by
        have hstep : hist ∘ Fin.castLE (Nat.le_succ (T₀ + s)) = hist ∘ Fin.castSucc := rfl
        exact hstep ▸ card_degEqFinset_mono (Nat.le_succ (T₀ + s)) hist (hstep ▸ hmin_s)
      have ih := subphase1Phi_bound_of_isGreedyDegSeq (M := M) s (hist ∘ Fin.castSucc)
        (hcast.symm ▸ hmin₀) hgr.1 (hgt.trans_le hc_le)
      rw [hcast] at ih
      have hc1 : (degEqFinset q (semiRandomGraphOfHist hist)).card + 1 ≤
          (degEqFinset q (semiRandomGraphOfHist (hist ∘ Fin.castSucc))).card :=
        hgr.2.resolve_left (not_le_of_gt hgt)
      simp only [subphase1Phi, not_le_of_gt hgt, hc1, not_true_eq_false, or_self, ↓reduceIte]
      split_ifs <;> omega

private lemma historyPMF_greedy_ne_zero_step {n k t : ℕ} [NeZero n] [NeZero k]
    {hist' : Fin (t + 1) → Fin n × Fin n}
    (hne : (greedyMinDegStrategy n k).historyPMF (t + 1) hist' ≠ 0) :
    ∃ (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n),
      (greedyMinDegStrategy n k).historyPMF t hist ≠ 0 ∧
      hist' = Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
        (sq (greedyMinDegChoice t hist sq).1, (greedyMinDegChoice t hist sq).2) := by
  rw [SemiRandomStrategy.historyPMF_succ, PMF.bind_apply, tsum_fintype] at hne
  obtain ⟨hist, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hhist_ne : (greedyMinDegStrategy n k).historyPMF t hist ≠ 0 := left_ne_zero_of_mul hmul
  have hbind2 := right_ne_zero_of_mul hmul
  rw [PMF.bind_apply, tsum_fintype] at hbind2
  obtain ⟨sq, _, hsq_mul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbind2
  have hmap_ne := right_ne_zero_of_mul hsq_mul
  rw [greedyMinDegStrategy_choose, PMF.pure_map, PMF.pure_apply] at hmap_ne
  split_ifs at hmap_ne with heq
  · exact ⟨hist, sq, hhist_ne, heq⟩
  · exact (hmap_ne rfl).elim

private lemma snoc_comp_castLE_add_right {n T₀ s : ℕ} (hist : Fin (T₀ + s) → Fin n × Fin n)
    (uv : Fin n × Fin n) :
    hist ∘ Fin.castLE (Nat.le_add_right T₀ s) =
      (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) ∘
        Fin.castLE (Nat.le_add_right T₀ (s + 1)) := by
  funext i
  exact (Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv hist
    (Fin.castLE (Nat.le_add_right T₀ s) i)).symm

private lemma isGreedyDegSeq_of_historyPMF_ne_zero {n k q m_thr T₀ : ℕ} [NeZero n] [NeZero k] :
    ∀ (s : ℕ) (hist : Fin (T₀ + s) → Fin n × Fin n),
      (greedyMinDegStrategy n k).historyPMF (T₀ + s) hist ≠ 0 →
      minDegreeProp q (semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₀ s))) →
      IsGreedyDegSeq n q m_thr T₀ s hist
  | 0, _, _, _ => trivial
  | s + 1, hist', hne, hmin₀ => by
      obtain ⟨hist, sq, hhist_ne, rfl⟩ := historyPMF_greedy_ne_zero_step (t := T₀ + s) hne
      let uv : Fin n × Fin n :=
        (sq (greedyMinDegChoice (T₀ + s) hist sq).1, (greedyMinDegChoice (T₀ + s) hist sq).2)
      have hcast : (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) ∘ Fin.castSucc = hist :=
        funext fun i ↦ Fin.snoc_castSucc _ _ i
      have hcast₀ := snoc_comp_castLE_add_right (T₀ := T₀) (s := s) hist uv
      have hmin_s : minDegreeProp q (semiRandomGraphOfHist hist) :=
        (isMonotoneGraphProp_def _).mp (isMonotoneGraphProp_minDegreeProp q)
          (semiRandomGraphOfHist_castLE_isSpanningSubgraph (Nat.le_add_right T₀ s) hist)
          (hcast₀.symm ▸ hmin₀)
      refine ⟨hcast.symm ▸ isGreedyDegSeq_of_historyPMF_ne_zero s hist hhist_ne
        (hcast₀.symm ▸ hmin₀), ?_⟩
      change (degEqFinset q (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv))).card ≤ m_thr ∨
        (degEqFinset q (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv))).card + 1 ≤
          (degEqFinset q (semiRandomGraphOfHist
            ((Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) ∘ Fin.castSucc))).card
      rw [hcast]
      have hdec : (degEqFinset q (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv))).card ≤
          (degEqFinset q (semiRandomGraphOfHist hist)).card - 1 :=
        card_degEqFinset_greedy_snoc_le hmin_s sq
      by_cases hle : (degEqFinset q (semiRandomGraphOfHist hist)).card ≤ m_thr
      · exact Or.inl (hdec.trans ((Nat.sub_le _ 1).trans hle))
      · exact Or.inr (by omega)

private lemma measureReal_le_of_support_imp {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) {E₁ E₂ : Set α}
    (himp : ∀ a, p a ≠ 0 → a ∈ E₁ → a ∈ E₂) :
    p.toMeasure.real E₁ ≤ p.toMeasure.real E₂ := by
  let _ := Fintype.ofFinite α
  rw [Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rcases eq_or_ne (p a) 0 with hp | hp
  · by_cases ha₁ : a ∈ E₁ <;> by_cases ha₂ : a ∈ E₂ <;> simp [ha₁, ha₂, hp]
  · by_cases ha : a ∈ E₁
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (himp a hp ha)]
    · rw [Set.indicator_of_notMem ha]; exact bot_le

private lemma greedy_subphase2_deterministic {n k q m_thr T₁ : ℕ} [NeZero n] [NeZero k] :
    ((greedyMinDegStrategy n k).historyPMF T₁).toMeasure.real
        {hist₁ | minDegreeProp q (semiRandomGraphOfHist hist₁) ∧
          (degEqFinset q (semiRandomGraphOfHist hist₁)).card ≤ m_thr} ≤
      ((greedyMinDegStrategy n k).historyPMF (T₁ + m_thr)).toMeasure.real
        {hist | minDegreeProp (q + 1) (semiRandomGraphOfHist hist)} := by
  let S := greedyMinDegStrategy n k
  have hdet : ∀ (r : ℕ) (hist : Fin (T₁ + r) → Fin n × Fin n),
      S.historyPMF (T₁ + r) hist ≠ 0 →
      minDegreeProp q (semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₁ r))) →
      (degEqFinset q (semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₁ r)))).card ≤
        m_thr →
      minDegreeProp q (semiRandomGraphOfHist hist) ∧
        (degEqFinset q (semiRandomGraphOfHist hist)).card ≤ m_thr - r := by
    intro r; induction r with
    | zero =>
      intro hist _ hmin hle
      have hid : hist ∘ Fin.castLE (Nat.le_add_right T₁ 0) = hist := funext fun _ ↦ rfl
      simpa [hid] using ⟨hmin, hle⟩
    | succ r ih =>
      intro hist' hne hmin₀ hle₀
      obtain ⟨hist, sq, hhist_ne, rfl⟩ := historyPMF_greedy_ne_zero_step (t := T₁ + r) hne
      let uv : Fin n × Fin n :=
        (sq (greedyMinDegChoice (T₁ + r) hist sq).1, (greedyMinDegChoice (T₁ + r) hist sq).2)
      have hcast₀ := snoc_comp_castLE_add_right (T₀ := T₁) (s := r) hist uv
      obtain ⟨hmin_r, hcard_r⟩ := ih hist hhist_ne (hcast₀.symm ▸ hmin₀) (hcast₀.symm ▸ hle₀)
      refine ⟨(isMonotoneGraphProp_def _).mp (isMonotoneGraphProp_minDegreeProp q)
        (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist _) hmin_r, ?_⟩
      have hdec : (degEqFinset q (semiRandomGraphOfHist
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv))).card ≤
          (degEqFinset q (semiRandomGraphOfHist hist)).card - 1 :=
        card_degEqFinset_greedy_snoc_le hmin_r sq
      change (degEqFinset q (semiRandomGraphOfHist
        (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv))).card ≤ m_thr - (r + 1)
      omega
  rw [← historyPMF_measureReal_preimage_castLE (Nat.le_add_right T₁ m_thr) S]
  refine measureReal_le_of_support_imp (S.historyPMF (T₁ + m_thr)) fun hist hne ⟨hmin₀, hle₀⟩ ↦ ?_
  obtain ⟨hmin, hcard0⟩ := hdet m_thr hist hne hmin₀ hle₀
  rw [Nat.sub_self, Nat.le_zero] at hcard0
  exact (card_degEqFinset_eq_zero_iff hmin (vertexSet_semiRandomGraphOfHist hist)).mp hcard0

private lemma greedy_phase_transition {n k q T₀ : ℕ} [NeZero n] (hk : 2 ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    let R₁ := largeChoicesSubphase1Rounds n k
    let p : ℝ := 1 - 1 / (k : ℝ)
    let ε_ch : ℝ := 1 / (2 * (k : ℝ))
    ((greedyMinDegStrategy n k).historyPMF T₀).toMeasure.real
        {hist₀ | minDegreeProp q (semiRandomGraphOfHist hist₀)} -
      Real.exp (-(R₁ : ℝ) * ε_ch ^ 2 / (2 * p)) ≤
      ((greedyMinDegStrategy n k).historyPMF (T₀ + largeChoicesPhaseRounds n k)).toMeasure.real
        {hist | minDegreeProp (q + 1) (semiRandomGraphOfHist hist)} := by
  let _ : NeZero k := ⟨by omega⟩
  dsimp only
  let S := greedyMinDegStrategy n k
  let R₁ := largeChoicesSubphase1Rounds n k
  let m_thr := largeChoicesSubphase2Rounds n k
  let M : ℕ := max 1 (n + 1 - R₁)
  let p : ℝ := 1 - 1 / (k : ℝ)
  let ε_ch : ℝ := 1 / (2 * (k : ℝ))
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hp0 : 0 < p := by
    dsimp only [p]
    have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_real
    linarith
  have hp1 : p ≤ 1 := by dsimp only [p]; linarith [one_div_nonneg.mpr hk_pos.le]
  have hε : 0 ≤ ε_ch := by positivity
  have hpe_eq : p - ε_ch = 1 - 3 / (2 * (k : ℝ)) := by
    dsimp only [p, ε_ch]; field_simp [hk_pos.ne']; ring
  have hpe_nn : 0 ≤ p - ε_ch := by
    rw [hpe_eq]
    have : 3 / (2 * (k : ℝ)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hM : 1 ≤ M → ((M - 1 : ℕ) : ℝ) ≤ (p - ε_ch) * (R₁ : ℝ) := fun _ ↦ by
    by_cases hR : n < R₁
    · have hM1 : M = 1 := by dsimp only [M]; omega
      rw [hM1, Nat.sub_self, Nat.cast_zero]
      exact mul_nonneg hpe_nn (Nat.cast_nonneg R₁)
    · push Not at hR
      have hM_sub : M - 1 = n - R₁ := by dsimp only [M]; omega
      rw [hM_sub, Nat.cast_sub hR]
      have hR₁_ge : (1 / 2 + 1 / (k : ℝ)) * (n : ℝ) ≤ (R₁ : ℝ) := Nat.le_ceil _
      have h1pe : 0 ≤ 1 + p - ε_ch := by linarith
      have hmul := mul_le_mul_of_nonneg_left hR₁_ge h1pe
      have hprod : 1 ≤ (1 + p - ε_ch) * (1 / 2 + 1 / (k : ℝ)) := by
        rw [show 1 + p - ε_ch = 1 + (p - ε_ch) by ring, hpe_eq]
        have hident : (1 + (1 - 3 / (2 * (k : ℝ)))) * (1 / 2 + 1 / (k : ℝ)) - 1 =
            (5 * (k : ℝ) - 6) / (4 * (k : ℝ) ^ 2) := by field_simp [hk_pos.ne']; ring
        have hnn : 0 ≤ (5 * (k : ℝ) - 6) / (4 * (k : ℝ) ^ 2) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      have hn_le : (n : ℝ) ≤ (1 + p - ε_ch) * (1 / 2 + 1 / (k : ℝ)) * (n : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg n)
      linarith
  let Start : (Fin T₀ → Fin n × Fin n) → Prop :=
    fun hist₀ ↦ minDegreeProp q (semiRandomGraphOfHist hist₀)
  let Finish₁ : (Fin (T₀ + R₁) → Fin n × Fin n) → Prop := fun hist ↦
    Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ R₁)) ∧
      (¬ IsGreedyDegSeq n q m_thr T₀ R₁ hist ∨
        (degEqFinset q (semiRandomGraphOfHist hist)).card ≤ m_thr)
  have hwin := prob_window_lt_le_exp S T₀ R₁
    (fun s _ hist sq ↦ greedyMinDegChoice (T₀ + s) hist sq)
    (fun s _ hist sq ↦ greedyMinDegStrategy_choose (T₀ + s) hist sq)
    Start Finish₁ (fun s _ hist ↦ subphase1Phi n q m_thr M T₀ s hist)
    M hp0 hp1 hε hM
    (fun s _ hist sq _ ↦ by
      have hcast : (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
          (sq (greedyMinDegChoice (T₀ + s) hist sq).1,
            (greedyMinDegChoice (T₀ + s) hist sq).2)) ∘ Fin.castSucc = hist :=
        funext fun i ↦ Fin.snoc_castSucc _ _ i
      simp only [subphase1Phi, hcast]; split_ifs <;> omega)
    (fun s hs hist hst _ ↦ ?_)
    (fun hist hst hPhi ↦ ?_)
  · have hsupp : (S.historyPMF (T₀ + R₁)).toMeasure.real {hist | Finish₁ hist} ≤
        (S.historyPMF (T₀ + R₁)).toMeasure.real
          {hist₁ | minDegreeProp q (semiRandomGraphOfHist hist₁) ∧
            (degEqFinset q (semiRandomGraphOfHist hist₁)).card ≤ m_thr} :=
      measureReal_le_of_support_imp (S.historyPMF (T₀ + R₁)) fun hist hne ⟨hst, hor⟩ ↦
        ⟨(isMonotoneGraphProp_def _).mp (isMonotoneGraphProp_minDegreeProp q)
            (semiRandomGraphOfHist_castLE_isSpanningSubgraph (Nat.le_add_right T₀ R₁) hist) hst,
          hor.resolve_left (not_not.mpr (isGreedyDegSeq_of_historyPMF_ne_zero R₁ hist hne hst))⟩
    have hsub2 := greedy_subphase2_deterministic (n := n) (k := k) (q := q)
      (m_thr := m_thr) (T₁ := T₀ + R₁)
    have hadd : T₀ + R₁ + m_thr = T₀ + largeChoicesPhaseRounds n k :=
      Nat.add_assoc T₀ R₁ m_thr
    rw [hadd] at hsub2
    linarith [hwin, hsupp, hsub2]
  · have hmin_s : minDegreeProp q (semiRandomGraphOfHist hist) :=
      (isMonotoneGraphProp_def _).mp (isMonotoneGraphProp_minDegreeProp q)
        (semiRandomGraphOfHist_castLE_isSpanningSubgraph (Nat.le_add_right T₀ s) hist) hst
    have hM1 : 1 ≤ M := le_max_left 1 (n + 1 - R₁)
    by_cases hle_m : (degEqFinset q (semiRandomGraphOfHist hist)).card ≤ m_thr
    · have hall : (Finset.univ.filter fun sq : Fin k → Fin n ↦
          subphase1Phi n q m_thr M T₀ s hist + 1 ≤
            subphase1Phi n q m_thr M T₀ (s + 1)
              (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                (sq (greedyMinDegChoice (T₀ + s) hist sq).1,
                  (greedyMinDegChoice (T₀ + s) hist sq).2))) = Finset.univ := by
        ext sq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hcast : (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (greedyMinDegChoice (T₀ + s) hist sq).1,
              (greedyMinDegChoice (T₀ + s) hist sq).2)) ∘ Fin.castSucc = hist :=
          funext fun i ↦ Fin.snoc_castSucc _ _ i
        have hc'_le : (degEqFinset q (semiRandomGraphOfHist
            (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
              (sq (greedyMinDegChoice (T₀ + s) hist sq).1,
                (greedyMinDegChoice (T₀ + s) hist sq).2)))).card ≤ m_thr :=
          (card_degEqFinset_greedy_snoc_le hmin_s sq).trans ((Nat.sub_le _ 1).trans hle_m)
        rw [subphase1Phi, ite_eq_left_iff.mpr fun h ↦ (h (Or.inl hc'_le)).elim, hcast]
        exact Nat.add_le_add_left hM1 _
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_pow]
      simpa using mul_le_mul_of_nonneg_right hp1 (pow_nonneg (Nat.cast_nonneg n) k)
    · push Not at hle_m
      have h2_le : 2 ≤ (degEqFinset q (semiRandomGraphOfHist hist)).card :=
        (le_max_left 2 _).trans hle_m.le
      have hlog_le : (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) ≤
          ((degEqFinset q (semiRandomGraphOfHist hist)).card : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 2 _).trans hle_m.le))
      have hsub : (Finset.univ.filter fun sq : Fin k → Fin n ↦
          ∃ j : Fin k, sq j ∈ degEqFinset q (semiRandomGraphOfHist hist)) ⊆
          Finset.univ.filter fun sq : Fin k → Fin n ↦
            subphase1Phi n q m_thr M T₀ s hist + 1 ≤
              subphase1Phi n q m_thr M T₀ (s + 1)
                (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                  (sq (greedyMinDegChoice (T₀ + s) hist sq).1,
                    (greedyMinDegChoice (T₀ + s) hist sq).2)) := fun sq hsq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsq ⊢
        have hcast : (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (greedyMinDegChoice (T₀ + s) hist sq).1,
              (greedyMinDegChoice (T₀ + s) hist sq).2)) ∘ Fin.castSucc = hist :=
          funext fun i ↦ Fin.snoc_castSucc _ _ i
        have h2 := card_degEqFinset_greedy_snoc_add_two_le hmin_s sq h2_le hsq
        rw [subphase1Phi, hcast]
        split_ifs
        · exact Nat.add_le_add_left hM1 _
        · exact le_rfl
      exact (card_squares_exists_mem_ge (by omega) _ hlog_le).trans
        (Nat.cast_le.mpr (Finset.card_le_card hsub))
  · refine ⟨hst, ?_⟩
    by_contra! hbad
    obtain ⟨hgr, hgt⟩ := hbad
    have hbd := subphase1Phi_bound_of_isGreedyDegSeq (M := M) R₁ hist hst hgr hgt
    have hc₀_le : (degEqFinset q
        (semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T₀ R₁)))).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have h2 : 2 ≤ m_thr := le_max_left 2 _
    have hM_ge : n + 1 - R₁ ≤ M := le_max_right 1 _
    omega

private lemma greedy_all_phases_probGraph_ge {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (ℓ : ℕ) :
    let _ : NeZero k := ⟨by omega⟩
    let R₁ := largeChoicesSubphase1Rounds n k
    let p : ℝ := 1 - 1 / (k : ℝ)
    let ε_ch : ℝ := 1 / (2 * (k : ℝ))
    1 - (ℓ : ℝ) * Real.exp (-(R₁ : ℝ) * ε_ch ^ 2 / (2 * p)) ≤
      (greedyMinDegStrategy n k).probGraph (minDegreeProp ℓ)
        (ℓ * largeChoicesPhaseRounds n k) := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  dsimp only
  induction ℓ with
  | zero =>
    rw [Nat.zero_mul, Nat.cast_zero, zero_mul, sub_zero,
      (greedyMinDegStrategy n k).probGraph_zero (minDegreeProp 0)]
    simp [minDegreeProp_zero]
  | succ q ih =>
    have hstep := greedy_phase_transition (n := n) (q := q) (T₀ := q * largeChoicesPhaseRounds n k)
      hk
    dsimp only at hstep
    rw [← (greedyMinDegStrategy n k).probGraph_def (minDegreeProp q)] at hstep
    have hmul : (q + 1) * largeChoicesPhaseRounds n k =
        q * largeChoicesPhaseRounds n k + largeChoicesPhaseRounds n k := Nat.succ_mul _ _
    rw [hmul, (greedyMinDegStrategy n k).probGraph_def]
    push_cast; linarith

/-- Explicit large-choice upper bound on the asymptotic minimum-degree threshold: for all `ℓ : ℕ`
and `2 ≤ k`,
`semiRandomTau (minDegreeProp ℓ) k ≤ ENNReal.ofReal ((ℓ / 2) * (1 + 2 * (1 + log k) / k))`. -/
theorem semiRandomTau_minDegreeProp_le_add_log_div (ℓ : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    semiRandomTau (minDegreeProp ℓ) k ≤
      ENNReal.ofReal (((ℓ : ℝ) / 2) * (1 + 2 * (1 + Real.log k) / k)) := by
  let _ : NeZero k := ⟨by omega⟩
  let c₀ : ℝ := ((ℓ : ℝ) / 2) * (1 + 2 * (1 + Real.log k) / k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  let p : ℝ := 1 - 1 / (k : ℝ)
  let ε_ch : ℝ := 1 / (2 * (k : ℝ))
  have haas : Tendsto (fun n : ℕ ↦ if h : 0 < n then
      let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
      (greedyMinDegStrategy n k).probGraph (minDegreeProp ℓ)
        (ℓ * largeChoicesPhaseRounds n k) else 0) Filter.atTop (nhds 1) := by
    have hexp0 : Tendsto (fun n : ℕ ↦
        1 - (ℓ : ℝ) * Real.exp (-(1 / (16 * (k : ℝ) ^ 2)) * (n : ℝ))) Filter.atTop (nhds 1) := by
      have hlin : Tendsto (fun n : ℕ ↦ (-(1 / (16 * (k : ℝ) ^ 2))) * (n : ℝ))
          Filter.atTop Filter.atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity))
          tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub ((Real.tendsto_exp_atBot.comp hlin).const_mul (ℓ : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp0 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [hn, ↓reduceDIte]
      let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      refine le_trans ?_ (greedy_all_phases_probGraph_ge (n := n) hk ℓ)
      have hR₁_ge : (n : ℝ) / 2 ≤ (largeChoicesSubphase1Rounds n k : ℝ) := by
        have h1 : (n : ℝ) / 2 ≤ (1 / 2 + 1 / (k : ℝ)) * (n : ℝ) := by
          have : 0 ≤ (1 / (k : ℝ)) * (n : ℝ) := by positivity
          linarith
        exact h1.trans (Nat.le_ceil _)
      have hp_pos : 0 < p := by
        dsimp only [p]
        have : 1 / (k : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (Nat.ofNat_le_cast.mpr hk)
        linarith
      have hp_le1 : p ≤ 1 := by dsimp only [p]; linarith [one_div_nonneg.mpr hk_pos.le]
      have hexp_le : Real.exp (-(largeChoicesSubphase1Rounds n k : ℝ) * ε_ch ^ 2 / (2 * p)) ≤
          Real.exp (-(1 / (16 * (k : ℝ) ^ 2)) * (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hnum : ((n : ℝ) / 2) * ε_ch ^ 2 ≤
            (largeChoicesSubphase1Rounds n k : ℝ) * ε_ch ^ 2 :=
          mul_le_mul_of_nonneg_right hR₁_ge (sq_nonneg _)
        have hdiv1 : ((n : ℝ) / 2) * ε_ch ^ 2 / 2 ≤
            (largeChoicesSubphase1Rounds n k : ℝ) * ε_ch ^ 2 / (2 * p) :=
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans
            (div_le_div_of_nonneg_right hnum (by positivity))
        have hid : ((n : ℝ) / 2) * ε_ch ^ 2 / 2 = (1 / (16 * (k : ℝ) ^ 2)) * (n : ℝ) := by
          dsimp only [ε_ch]; field_simp [hk_pos.ne']; ring
        have hneg : -(largeChoicesSubphase1Rounds n k : ℝ) * ε_ch ^ 2 / (2 * p) =
            -((largeChoicesSubphase1Rounds n k : ℝ) * ε_ch ^ 2 / (2 * p)) := by ring
        have hneg2 : -(1 / (16 * (k : ℝ) ^ 2)) * (n : ℝ) =
            -((1 / (16 * (k : ℝ) ^ 2)) * (n : ℝ)) := by ring
        rw [hneg, hneg2]; linarith
      have hmul_le := mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg ℓ)
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [hn, ↓reduceDIte]
      let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
      exact (greedyMinDegStrategy n k).probGraph_le_one (minDegreeProp ℓ) _
  have hfor_delta : ∀ δ : ℝ, 0 < δ →
      semiRandomTau (minDegreeProp ℓ) k ≤ ENNReal.ofReal (c₀ + δ) := fun δ hδ ↦ by
    refine semiRandomTau_le_of_aas (isMonotoneGraphProp_minDegreeProp ℓ)
      (fun n _ ↦ greedyMinDegStrategy n k) (fun n ↦ ℓ * largeChoicesPhaseRounds n k) ?_ haas
    filter_upwards [eventually_ge_atTop (⌈3 * ((ℓ : ℝ) + 1) / δ⌉₊ + 1)] with n hn
    have hceil_le : (⌈3 * ((ℓ : ℝ) + 1) / δ⌉₊ : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn)
    have h3_le : 3 * ((ℓ : ℝ) + 1) ≤ (n : ℝ) * δ :=
      (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans hceil_le)
    have hR₁ : (largeChoicesSubphase1Rounds n k : ℝ) ≤ (1 / 2 + 1 / (k : ℝ)) * (n : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hR₂ : (largeChoicesSubphase2Rounds n k : ℝ) ≤
        (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) + 2 := by
      dsimp only [largeChoicesSubphase2Rounds]
      rw [Nat.cast_max, Nat.cast_ofNat]
      refine max_le ?_ ?_
      · have : 0 ≤ (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) := by positivity
        linarith
      · have := le_of_lt (Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * Real.log (k : ℝ) / (k : ℝ)
          by positivity))
        linarith
    have hR : (largeChoicesPhaseRounds n k : ℝ) ≤
        (1 / 2 + (1 + Real.log (k : ℝ)) / (k : ℝ)) * (n : ℝ) + 3 := by
      dsimp only [largeChoicesPhaseRounds]; push_cast
      have hid : (1 / 2 + 1 / (k : ℝ)) * (n : ℝ) + (n : ℝ) * Real.log (k : ℝ) / (k : ℝ) =
          (1 / 2 + (1 + Real.log (k : ℝ)) / (k : ℝ)) * (n : ℝ) := by
        field_simp [hk_pos.ne']; ring
      linarith
    have hmulR := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg ℓ)
    have hc₀_eq : (ℓ : ℝ) * ((1 / 2 + (1 + Real.log (k : ℝ)) / (k : ℝ)) * (n : ℝ)) =
        c₀ * (n : ℝ) := by
      dsimp only [c₀]; field_simp [hk_pos.ne']
    rw [Nat.cast_mul]; linarith
  have hne_top : semiRandomTau (minDegreeProp ℓ) k ≠ ⊤ :=
    semiRandomTau_minDegreeProp_ne_top ℓ (by omega)
  rw [← ENNReal.ofReal_toReal hne_top]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hfor_delta δ hδ)

/-- Quantitative two-sided bounds on the asymptotic minimum-degree threshold for every `ℓ : ℕ`
and `2 ≤ k`: `(ℓ / 2) ≤ τ_{𝒫_ℓ}(k) ≤ (ℓ / 2) (1 + 6 log k / k)`. -/
theorem semiRandomTau_minDegreeProp_large_choices_bounds (ℓ : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ENNReal.ofReal ((ℓ : ℝ) / 2) ≤ semiRandomTau (minDegreeProp ℓ) k ∧
      semiRandomTau (minDegreeProp ℓ) k ≤
        ENNReal.ofReal (((ℓ : ℝ) / 2) * (1 + 6 * Real.log k / k)) := by
  refine ⟨le_semiRandomTau_minDegreeProp ℓ k,
    (semiRandomTau_minDegreeProp_le_add_log_div ℓ hk).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    exact h2.trans (Real.log_le_log (by norm_num) hk2)
  have hfrac : 2 * (1 + Real.log (k : ℝ)) / (k : ℝ) ≤ 6 * Real.log (k : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hk_pos.le
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma toReal_semiRandomTau_minDegreeProp_large_choices_bounds (ℓ : ℕ) {k : ℕ}
    (hk : 2 ≤ k) :
    (ℓ : ℝ) / 2 ≤ (semiRandomTau (minDegreeProp ℓ) k).toReal ∧
      (semiRandomTau (minDegreeProp ℓ) k).toReal ≤
        ((ℓ : ℝ) / 2) * (1 + 6 * Real.log k / k) := by
  obtain ⟨hlow, hhigh⟩ := semiRandomTau_minDegreeProp_large_choices_bounds ℓ hk
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono (semiRandomTau_minDegreeProp_ne_top ℓ (by omega)) hlow
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Big-$O$ error bound as `k → ∞` for fixed `ℓ : ℕ`:
`(semiRandomTau (minDegreeProp ℓ) k).toReal - ℓ / 2 =O[atTop] (ℓ / 2) (log k / k)`. -/
theorem isBigO_semiRandomTau_minDegreeProp_large_choices (ℓ : ℕ) :
    (fun k : ℕ ↦ (semiRandomTau (minDegreeProp ℓ) k).toReal - (ℓ : ℝ) / 2) =O[Filter.atTop]
      (fun k : ℕ ↦ ((ℓ : ℝ) / 2) * (Real.log k / k)) := by
  refine IsBigO.of_bound 6 ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨hlow, hhigh⟩ := toReal_semiRandomTau_minDegreeProp_large_choices_bounds ℓ hk
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (by positivity)]
  have hring : ((ℓ : ℝ) / 2) * (1 + 6 * Real.log (k : ℝ) / (k : ℝ)) - (ℓ : ℝ) / 2 =
      6 * (((ℓ : ℝ) / 2) * (Real.log (k : ℝ) / (k : ℝ))) := by ring
  linarith

/-- Limit `(semiRandomTau (minDegreeProp ℓ) k).toReal → ℓ / 2` as `k → ∞` for every fixed
`ℓ : ℕ`. -/
theorem tendsto_semiRandomTau_minDegreeProp_large_choices (ℓ : ℕ) :
    Tendsto (fun k : ℕ ↦ (semiRandomTau (minDegreeProp ℓ) k).toReal)
      Filter.atTop (nhds ((ℓ : ℝ) / 2)) := by
  have hlog_div : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0)).comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun k : ℕ ↦ ((ℓ : ℝ) / 2) * (1 + 6 * (Real.log (k : ℝ) / (k : ℝ))))
      Filter.atTop (nhds ((ℓ : ℝ) / 2)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 6 * (Real.log (k : ℝ) / (k : ℝ)))
        Filter.atTop (nhds (1 + 6 * 0)) := tendsto_const_nhds.add (hlog_div.const_mul 6)
    simpa using h1.const_mul ((ℓ : ℝ) / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (toReal_semiRandomTau_minDegreeProp_large_choices_bounds ℓ hk).1
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hhigh := (toReal_semiRandomTau_minDegreeProp_large_choices_bounds ℓ hk).2
    simpa [mul_div_assoc] using hhigh

end LargeChoices

end Papers.arxiv_2302_13330
