module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.MeanTesting

/-!
# Hypergrid Mean Testing via Hypercube Projections

Formalization of Section 5 (`main.tex:1393-1511`) and Theorem
`\ref{projectedtestmean-performancelemma}` (`main.tex:250-262`) of Xi Chen and Cassandra Marcussen,
*"Uniformity Testing over Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v2`):

- **Coarse marginal screening** (`\textsc{CoarseTest}`): `coarseTestSampleCount`, `coarseTestAlg`,
  and `coarseTest_performance`.
- **Hypercube projections**: `projCubeCoord`, `projCubeChannel`, `pairOrder`, `projCubeDist`,
  `projCubeDist_uniform`, `cubeCoordMean_projCubeDist`, and `lemma666`.
- **Projected hypergrid mean tester** (`\textsc{ProjectedTestMean}`): `projectedTestMeanReps`,
  `projectedTestMeanAlg`, `projectedTestMean_performance`,
  `projectedTestMean_performance_of_le_one`, and `projectedTestMean_rescaled_performance`.

## Main declarations

- `Papers.arxiv_2302_09013.coarseTestSampleCount`, `Papers.arxiv_2302_09013.coarseTestAlg`,
  `Papers.arxiv_2302_09013.coarseTest_performance`
- `Papers.arxiv_2302_09013.projCubeCoord`, `Papers.arxiv_2302_09013.projCubeChannel`,
  `Papers.arxiv_2302_09013.pairOrder`, `Papers.arxiv_2302_09013.projCubeDist`,
  `Papers.arxiv_2302_09013.projCubeDist_uniform`,
  `Papers.arxiv_2302_09013.cubeCoordMean_projCubeDist`, `Papers.arxiv_2302_09013.lemma666`
- `Papers.arxiv_2302_09013.projectedTestMeanReps`,
  `Papers.arxiv_2302_09013.projectedTestMeanAlg`,
  `Papers.arxiv_2302_09013.projectedTestMean_performance`,
  `Papers.arxiv_2302_09013.projectedTestMean_performance_of_le_one`,
  `Papers.arxiv_2302_09013.projectedTestMean_rescaled_performance`

## Formalization Notes

In `main.tex:260` (Theorem `\ref{projectedtestmean-performancelemma}`), the soundness threshold is
stated as `ε √n ≤ ‖μ(p)‖₂` with `O(m^4 log(mn)) max(1/(ε² √n), 1/ε)` samples, whereas the
proof (`main.tex:1506`) establishes soundness for `ε m √n ≤ ‖μ(p)‖₂` with the same sample bound
(matching `\textsc{SubCondUni}` at `main.tex:516`). We prove the `ε m √n` form in
`projectedTestMean_performance` and the `ε √n` form (with `m^6` dependence) in
`projectedTestMean_rescaled_performance`.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Elementary logarithmic and union-bound helpers -/

section Helpers

private lemma one_le_log_of_ge_24 {x : ℝ} (hx : 24 ≤ x) : 1 ≤ Real.log x := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp1 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (hexp1.trans (by linarith))

private lemma probEvent_union_le {α : Type*} [DecidableEq α] (p : PMF α) (E₁ E₂ : Finset α) :
    probEvent p (E₁ ∪ E₂) ≤ probEvent p E₁ + probEvent p E₂ := by
  rw [probEvent_def, probEvent_def, probEvent_def]
  have hui := Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := fun x ↦ p.toProbDist x)
  have hinter : 0 ≤ ∑ x ∈ E₁ ∩ E₂, p.toProbDist x :=
    Finset.sum_nonneg fun x _ ↦ p.toProbDist_nonneg x
  linarith

private lemma probEvent_subset_le {α : Type*} (p : PMF α) {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    probEvent p E₁ ≤ probEvent p E₂ := by
  rw [probEvent_def, probEvent_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ p.toProbDist_nonneg x

private lemma probEvent_biUnion_le {α β : Type*} [DecidableEq α]
    (p : PMF α) (s : Finset β) (E : β → Finset α) :
    probEvent p (s.biUnion E) ≤ ∑ b ∈ s, probEvent p (E b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probEvent_def]
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    exact (probEvent_union_le p (E b) (s.biUnion E)).trans (add_le_add le_rfl ih)

end Helpers

/-! ### 2. Coarse marginal screening (`\textsc{CoarseTest}`) -/

section CoarseTest

private def coordHitCount {ι : Type*} {m : ι → ℕ} {N : ℕ}
    (i : ι) (a : ZMod (m i)) (xs : Fin N → Hypergrid m) : ℝ :=
  ∑ r : Fin N, if decide (xs r i = a) then (1 : ℝ) else 0

private lemma expectPMF_decide_coord_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (i : ι) (a : ZMod (m i)) :
    expectPMF p (fun x : Hypergrid m ↦ if decide (x i = a) then (1 : ℝ) else 0) =
      coordMarginal p i a := by
  classical
  rw [coordMarginal_def]
  have h1 : (p.map (fun x : Hypergrid m ↦ x i)).toProbDist a =
      expectPMF (p.map (fun x : Hypergrid m ↦ x i))
        (fun b : ZMod (m i) ↦ if b = a then (1 : ℝ) else 0) := by
    rw [expectPMF_def]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  rw [h1, expectPMF_map]
  exact congrArg (expectPMF p) (funext fun x ↦ by simp)

/-- Sample count $N = \max(1, \lceil 24\,m\,\log(12\,n\,m)\rceil)$ used by `coarseTestAlg`. -/
noncomputable def coarseTestSampleCount {ι : Type*} [Fintype ι] (m : ι → ℕ) : ℕ :=
  max 1 ⌈24 * (maxSide m : ℝ) * Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ))⌉₊

/-- Coarse marginal screening algorithm (`\textsc{CoarseTest}`, Algorithm `\ref{algo:coarsetest}`),
drawing `coarseTestSampleCount m` samples and rejecting if any coordinate marginal empirical count
deviates outside `[N / (2 m_i), 2 N / m_i]`. -/
noncomputable def coarseTestAlg {ι : Type*} [Fintype ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] : SampleAlg (Hypergrid m) :=
  let N := coarseTestSampleCount m
  SampleAlg.ofBatch N fun xs ↦
    decide (∀ (i : ι) (a : ZMod (m i)),
      (N : ℝ) / (2 * (m i : ℝ)) ≤ coordHitCount i a xs ∧
        coordHitCount i a xs ≤ 2 * (N : ℝ) / (m i : ℝ))

lemma sampleCost_coarseTestAlg_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    (coarseTestAlg m).sampleCost ≤ coarseTestSampleCount m :=
  SampleAlg.sampleCost_ofBatch_le _ _

/-- Performance guarantee for `coarseTestAlg` (Lemma `\ref{coarsetest-performancelemma}`),
establishing both the `1 - 1/n` bound and a uniform `11/12` bound for all `n ≥ 1`. -/
theorem coarseTest_performance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] :
    ((coarseTestAlg m).sampleCost : ℝ) ≤
        25 * (maxSide m : ℝ) * Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) ∧
      (1 - 1 / (Fintype.card ι : ℝ) ≤ (coarseTestAlg m).acceptProb (uniformPMF (Hypergrid m)) ∧
        (11 / 12 : ℝ) ≤ (coarseTestAlg m).acceptProb (uniformPMF (Hypergrid m))) ∧
      ∀ p : PMF (Hypergrid m),
        (∃ (i : ι) (a : ZMod (m i)),
          coordMarginal p i a < 1 / (4 * (m i : ℝ)) ∨
            4 / (m i : ℝ) < coordMarginal p i a) →
        1 - 1 / (Fintype.card ι : ℝ) ≤ (coarseTestAlg m).rejectProb p ∧
          (11 / 12 : ℝ) ≤ (coarseTestAlg m).rejectProb p := by
  let N := coarseTestSampleCount m
  let n : ℝ := (Fintype.card ι : ℝ)
  let M : ℝ := (maxSide m : ℝ)
  let A : ℝ := 12 * n * M
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hM2 : 2 ≤ M := Nat.cast_le.mpr (two_le_maxSide m)
  have hA24 : 24 ≤ A := by dsimp [A]; nlinarith
  have hA_pos : 0 < A := by linarith
  have hlog_ge1 : 1 ≤ Real.log A := one_le_log_of_ge_24 hA24
  have hN_ge : 24 * M * Real.log A ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hcost : ((coarseTestAlg m).sampleCost : ℝ) ≤ 25 * M * Real.log A := by
    have h1 := Nat.cast_le (α := ℝ) |>.mpr (sampleCost_coarseTestAlg_le m)
    have hNeq : N = ⌈24 * M * Real.log A⌉₊ := max_eq_right (Nat.ceil_pos.mpr (by positivity))
    have h3 : (N : ℝ) ≤ 24 * M * Real.log A + 1 := by
      rw [hNeq]; exact (Nat.ceil_lt_add_one (by positivity)).le
    nlinarith
  have hexp_unif : Real.exp (-(N : ℝ) / (12 * M)) ≤ 1 / (A * A) := by
    have h1 : 2 * Real.log A ≤ (N : ℝ) / (12 * M) := by rw [le_div_iff₀ (by positivity)]; linarith
    refine (Real.exp_le_exp.mpr (by rw [neg_div]; linarith :
      -(N : ℝ) / (12 * M) ≤ -(Real.log A + Real.log A))).trans ?_
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hA_pos, one_div]
  have hexp_bias : Real.exp (-(N : ℝ) / (20 * M)) ≤ 1 / A := by
    have h1 : Real.log A ≤ (N : ℝ) / (20 * M) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    refine (Real.exp_le_exp.mpr (by rw [neg_div]; linarith :
      -(N : ℝ) / (20 * M) ≤ -Real.log A)).trans ?_
    rw [Real.exp_neg, Real.exp_log hA_pos, one_div]
  have hinvA_le_n : 1 / A ≤ 1 / n :=
    one_div_le_one_div_of_le (by linarith) (by dsimp [A]; nlinarith)
  have hinvA_le_12 : 1 / A ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let decideFn : (Fin N → Hypergrid m) → Bool := fun xs ↦
    decide (∀ (i : ι) (a : ZMod (m i)),
      (N : ℝ) / (2 * (m i : ℝ)) ≤ coordHitCount i a xs ∧
        coordHitCount i a xs ≤ 2 * (N : ℝ) / (m i : ℝ))
  refine ⟨hcost, ?_, ?_⟩
  · let u := uniformPMF (Hypergrid m)
    have hrej_le : (coarseTestAlg m).rejectProb u ≤ 1 / (6 * A) := by
      rw [SampleAlg.rejectProb_def, coarseTestAlg, SampleAlg.eval_ofBatch, toProbDist_map,
        ← probEvent_def]
      let ELow : (Σ i : ι, ZMod (m i)) → Finset (Fin N → Hypergrid m) := fun q ↦
        univ.filter fun xs ↦ coordHitCount q.1 q.2 xs ≤ (N : ℝ) * (1 / (m q.1 : ℝ)) / 2
      let EHigh : (Σ i : ι, ZMod (m i)) → Finset (Fin N → Hypergrid m) := fun q ↦
        univ.filter fun xs ↦ 2 * (N : ℝ) * (1 / (m q.1 : ℝ)) ≤ coordHitCount q.1 q.2 xs
      have hsub : univ.filter (fun xs ↦ decideFn xs = false) ⊆
          univ.biUnion (fun q : Σ i : ι, ZMod (m i) ↦ ELow q ∪ EHigh q) := by
        intro xs hxs
        have h := (Finset.mem_filter.mp hxs).2
        dsimp [decideFn] at h; rw [decide_eq_false_iff_not] at h; push Not at h
        rcases h with ⟨i, a, hia⟩
        refine Finset.mem_biUnion.mpr ⟨⟨i, a⟩, mem_univ _, ?_⟩
        by_cases hlow : coordHitCount i a xs < (N : ℝ) / (2 * (m i : ℝ))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, by
            dsimp [ELow]
            linarith [show (N : ℝ) * (1 / (m i : ℝ)) / 2 = (N : ℝ) / (2 * (m i : ℝ)) by ring]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, by
            dsimp [EHigh]
            linarith [hia (not_lt.mp hlow),
              show 2 * (N : ℝ) * (1 / (m i : ℝ)) = 2 * (N : ℝ) / (m i : ℝ) by ring]⟩)
      have hprob_bi : probEvent (iidPMF N u) (univ.filter fun xs ↦ decideFn xs = false) ≤
          ∑ q : Σ i : ι, ZMod (m i),
            (probEvent (iidPMF N u) (ELow q) + probEvent (iidPMF N u) (EHigh q)) :=
        (probEvent_subset_le _ hsub).trans ((probEvent_biUnion_le _ _ _).trans
          (Finset.sum_le_sum fun q _ ↦ probEvent_union_le _ (ELow q) (EHigh q)))
      have hterm (q : Σ i : ι, ZMod (m i)) :
          probEvent (iidPMF N u) (ELow q) + probEvent (iidPMF N u) (EHigh q) ≤
            2 * Real.exp (-(N : ℝ) / (12 * M)) := by
        have hmi_pos : 0 < (m q.1 : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m q.1))
        have hmi_le : (m q.1 : ℝ) ≤ M := Nat.cast_le.mpr (le_maxSide m q.1)
        have hmarg : expectPMF u (fun x : Hypergrid m ↦
            if decide (x q.1 = q.2) then (1 : ℝ) else 0) = 1 / (m q.1 : ℝ) := by
          rw [expectPMF_decide_coord_eq u q.1 q.2, coordMarginal_uniform, one_div]
        have hdiv12 : (N : ℝ) / (12 * M) ≤ (N : ℝ) / (12 * (m q.1 : ℝ)) :=
          div_le_div_of_nonneg_left hN_nn (by positivity) (by linarith)
        have hlow : probEvent (iidPMF N u) (ELow q) ≤ Real.exp (-(N : ℝ) / (12 * M)) :=
          (probEvent_iidPMF_count_le_half_mul_le N u _ (by positivity) hmarg.ge).trans
            (Real.exp_le_exp.mpr (by
              rw [neg_div, neg_mul, neg_div, neg_le_neg_iff]
              linarith [show (N : ℝ) * (1 / (m q.1 : ℝ)) / 12 =
                (N : ℝ) / (12 * (m q.1 : ℝ)) by ring]))
        have hhigh : probEvent (iidPMF N u) (EHigh q) ≤ Real.exp (-(N : ℝ) / (12 * M)) :=
          (probEvent_iidPMF_count_ge_two_mul_le N u _ (by positivity) hmarg.le).trans
            (Real.exp_le_exp.mpr (by
              rw [neg_div, neg_mul, neg_div, neg_le_neg_iff]
              have h5 : (N : ℝ) / (12 * (m q.1 : ℝ)) ≤ (N : ℝ) / (5 * (m q.1 : ℝ)) :=
                div_le_div_of_nonneg_left hN_nn (by positivity) (by linarith)
              linarith [show (N : ℝ) * (1 / (m q.1 : ℝ)) / 5 =
                (N : ℝ) / (5 * (m q.1 : ℝ)) by ring]))
        linarith
      have hsum_i : ∑ i : ι, ∑ _a : ZMod (m i), (2 * Real.exp (-(N : ℝ) / (12 * M))) ≤
          n * M * (2 * Real.exp (-(N : ℝ) / (12 * M))) := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        calc ∑ i : ι, (m i : ℝ) * (2 * Real.exp (-(N : ℝ) / (12 * M)))
            ≤ ∑ _i : ι, M * (2 * Real.exp (-(N : ℝ) / (12 * M))) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (le_maxSide m i)) (by positivity)
          _ = n * M * (2 * Real.exp (-(N : ℝ) / (12 * M))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [n]; ring
      calc probEvent (iidPMF N u) (univ.filter fun xs ↦ decideFn xs = false)
          ≤ n * M * (2 * Real.exp (-(N : ℝ) / (12 * M))) :=
            hprob_bi.trans ((Finset.sum_le_sum fun q _ ↦ hterm q).trans (by
              rw [Fintype.sum_sigma]; exact hsum_i))
        _ ≤ n * M * (2 * (1 / (A * A))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_unif (by norm_num))
              (by positivity)
        _ = 1 / (6 * A) := by dsimp [A]; field_simp [hA_pos.ne']; ring
    have hsum_ar := (coarseTestAlg m).acceptProb_add_rejectProb u
    have h6A : 1 / (6 * A) ≤ 1 / A := div_le_div_of_nonneg_left (by norm_num) hA_pos (by linarith)
    exact ⟨by linarith [hrej_le.trans (h6A.trans hinvA_le_n)],
      by linarith [hrej_le.trans (h6A.trans hinvA_le_12)]⟩
  · rintro p ⟨i, a, hviol⟩
    have hmi_pos : 0 < (m i : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m i))
    have hmi_le : (m i : ℝ) ≤ M := Nat.cast_le.mpr (le_maxSide m i)
    have hacc_le : (coarseTestAlg m).acceptProb p ≤ 1 / A := by
      rw [SampleAlg.acceptProb_def, coarseTestAlg, SampleAlg.eval_ofBatch, toProbDist_map,
        ← probEvent_def]
      rcases hviol with hlow | hhigh
      · let μ₀ := 1 / (4 * (m i : ℝ))
        have hq : expectPMF p (fun x : Hypergrid m ↦
            if decide (x i = a) then (1 : ℝ) else 0) ≤ μ₀ := by
          rw [expectPMF_decide_coord_eq]; exact hlow.le
        have hsub : univ.filter (fun xs ↦ decideFn xs = true) ⊆
            univ.filter (fun xs : Fin N → Hypergrid m ↦
              2 * (N : ℝ) * μ₀ ≤ coordHitCount i a xs) := fun xs hxs ↦ by
          have h := decide_eq_true_eq.mp (Finset.mem_filter.mp hxs).2
          refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
          linarith [(h i a).1,
            show 2 * (N : ℝ) * μ₀ = (N : ℝ) / (2 * (m i : ℝ)) by dsimp [μ₀]; ring]
        refine (probEvent_subset_le _ hsub).trans
          ((probEvent_iidPMF_count_ge_two_mul_le N p _ (by positivity) hq).trans
            ((Real.exp_le_exp.mpr ?_).trans hexp_bias))
        rw [neg_div, neg_mul, neg_div, neg_le_neg_iff,
          show (N : ℝ) * μ₀ / 5 = (N : ℝ) / (20 * (m i : ℝ)) by dsimp [μ₀]; ring]
        exact div_le_div_of_nonneg_left hN_nn (by positivity) (by linarith)
      · let μ₀ := 4 / (m i : ℝ)
        have hq : μ₀ ≤ expectPMF p (fun x : Hypergrid m ↦
            if decide (x i = a) then (1 : ℝ) else 0) := by
          rw [expectPMF_decide_coord_eq]; exact hhigh.le
        have hsub : univ.filter (fun xs ↦ decideFn xs = true) ⊆
            univ.filter (fun xs : Fin N → Hypergrid m ↦
              coordHitCount i a xs ≤ (N : ℝ) * μ₀ / 2) := fun xs hxs ↦ by
          have h := decide_eq_true_eq.mp (Finset.mem_filter.mp hxs).2
          refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
          linarith [(h i a).2,
            show (N : ℝ) * μ₀ / 2 = 2 * (N : ℝ) / (m i : ℝ) by dsimp [μ₀]; ring]
        refine (probEvent_subset_le _ hsub).trans
          ((probEvent_iidPMF_count_le_half_mul_le N p _ (by positivity) hq).trans
            ((Real.exp_le_exp.mpr ?_).trans hexp_bias))
        rw [neg_div, neg_mul, neg_div, neg_le_neg_iff,
          show (N : ℝ) * μ₀ / 12 = (N : ℝ) / (3 * (m i : ℝ)) by dsimp [μ₀]; ring]
        exact div_le_div_of_nonneg_left hN_nn (by positivity) (by linarith)
    have hsum_ar := (coarseTestAlg m).acceptProb_add_rejectProb p
    exact ⟨by linarith [hacc_le.trans hinvA_le_n], by linarith [hacc_le.trans hinvA_le_12]⟩

end CoarseTest

/-! ### 3. Projection to hypercubes (`\label{p_prime_distribution}` and `\label{lemma666}`) -/

section HypercubeProjection

/-- Single-coordinate channel mapping `x ∈ ZMod L` to `ZMod 2` for pair `(c, d)`
(Definition `\ref{p_prime_distribution}`): returns `1` if `x = c`, `0` if `x = d` (for `c ≠ d`),
and a uniform bit otherwise. -/
noncomputable def projCubeCoord {L : ℕ} (c d x : ZMod L) : PMF (ZMod 2) :=
  if c = d then uniformPMF (ZMod 2)
  else if x = c then PMF.pure 1
  else if x = d then PMF.pure 0
  else uniformPMF (ZMod 2)

private lemma toProbDist_projCubeCoord {L : ℕ} (c d x : ZMod L) (b : ZMod 2) :
    (projCubeCoord c d x).toProbDist b =
      (1 / 2 : ℝ) +
        zmodTwoSign b * ((if x = c then (1 / 2 : ℝ) else 0) -
          (if x = d then (1 / 2 : ℝ) else 0)) := by
  have hunif : ∀ y : ZMod 2, (uniformPMF (ZMod 2)).toProbDist y = (1 / 2 : ℝ) := fun y ↦ by
    rw [toProbDist_uniformPMF, ZMod.card 2]; norm_num
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  by_cases hcd : c = d
  · subst hcd; simp only [projCubeCoord, ↓reduceIte]; rw [hunif b]; ring
  · by_cases hxc : x = c
    · have hxd : x ≠ d := fun h ↦ hcd (hxc.symm.trans h)
      simp only [projCubeCoord, eq_false hcd, eq_true hxc, eq_false hxd, ↓reduceIte,
        PMF.toProbDist_apply, PMF.pure_apply]
      rcases hb with rfl | rfl
      · simp only [eq_false h01, ↓reduceIte, ENNReal.toReal_zero, zmodTwoSign_zero]; norm_num
      · simp only [↓reduceIte, ENNReal.toReal_one, zmodTwoSign_one]; norm_num
    · by_cases hxd : x = d
      · simp only [projCubeCoord, eq_false hcd, eq_false hxc, eq_true hxd, ↓reduceIte,
          PMF.toProbDist_apply, PMF.pure_apply]
        rcases hb with rfl | rfl
        · simp only [↓reduceIte, ENNReal.toReal_one, zmodTwoSign_zero]; norm_num
        · simp only [eq_false h01.symm, ↓reduceIte, ENNReal.toReal_zero, zmodTwoSign_one]; norm_num
      · simp only [projCubeCoord, eq_false hcd, eq_false hxc, eq_false hxd, ↓reduceIte]
        rw [hunif b]; ring

private lemma projCubeCoord_sub {L : ℕ} (c d x : ZMod L) :
    (projCubeCoord c d x).toProbDist 1 - (projCubeCoord c d x).toProbDist 0 =
      (if x = c then (1 : ℝ) else 0) - (if x = d then (1 : ℝ) else 0) := by
  rw [toProbDist_projCubeCoord, toProbDist_projCubeCoord, zmodTwoSign_one, zmodTwoSign_zero]
  split_ifs <;> norm_num

private noncomputable def projCubeChannelWeight {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (pairs : ∀ i : ι, ZMod (m i) × ZMod (m i)) (x : Hypergrid m)
    (z : Hypergrid (fun _ : ι ↦ 2)) : ℝ :=
  ∏ i : ι, (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist (z i)

private lemma isProbDist_projCubeChannelWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (pairs : ∀ i : ι, ZMod (m i) × ZMod (m i)) (x : Hypergrid m) :
    IsProbDist (projCubeChannelWeight pairs x) := by
  refine ⟨fun z ↦ Finset.prod_nonneg fun i _ ↦ PMF.toProbDist_nonneg _ _, ?_⟩
  have hprod : ∑ z : Hypergrid (fun _ : ι ↦ 2), projCubeChannelWeight pairs x z =
      ∏ i : ι, ∑ b : ZMod 2,
        (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist b := by
    simp only [projCubeChannelWeight]
    exact (Fintype.prod_sum fun i b ↦
      (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist b).symm
  rw [hprod]
  refine Finset.prod_eq_one fun i _ ↦
    (projCubeCoord (pairs i).1 (pairs i).2 (x i)).isProbDist_toProbDist.sum_eq_one

/-- Product projection channel from `Hypergrid m` to the Boolean hypercube
`Hypergrid (fun _ : ι ↦ 2)` specified by a coordinatewise pair family `pairs`. -/
noncomputable def projCubeChannel {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (pairs : ∀ i : ι, ZMod (m i) × ZMod (m i)) (x : Hypergrid m) :
    PMF (Hypergrid (fun _ : ι ↦ 2)) :=
  by classical exact (isProbDist_projCubeChannelWeight pairs x).toPMF

private lemma toProbDist_projCubeChannel {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (pairs : ∀ i : ι, ZMod (m i) × ZMod (m i)) (x : Hypergrid m)
    (z : Hypergrid (fun _ : ι ↦ 2)) :
    (projCubeChannel pairs x).toProbDist z =
      ∏ i : ι, (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist (z i) := by
  classical
  exact (isProbDist_projCubeChannelWeight pairs x).toReal_toPMF_apply z

private lemma expectPMF_projCubeChannel_zmodTwoSign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (pairs : ∀ i : ι, ZMod (m i) × ZMod (m i)) (x : Hypergrid m) (i : ι) :
    expectPMF (projCubeChannel pairs x) (fun z ↦ zmodTwoSign (z i)) =
      (if x i = (pairs i).1 then (1 : ℝ) else 0) -
        (if x i = (pairs i).2 then (1 : ℝ) else 0) := by
  rw [expectPMF_def]
  have hrew : ∀ z : Hypergrid (fun _ : ι ↦ 2),
      (projCubeChannel pairs x).toProbDist z * zmodTwoSign (z i) =
        ∏ j : ι, (projCubeCoord (pairs j).1 (pairs j).2 (x j)).toProbDist (z j) *
          (if j = i then zmodTwoSign (z j) else 1) := by
    intro z; rw [toProbDist_projCubeChannel, Finset.prod_mul_distrib]; congr 1
    simp [Finset.prod_ite_eq']
  simp_rw [hrew]
  rw [(Fintype.prod_sum fun j b ↦
    (projCubeCoord (pairs j).1 (pairs j).2 (x j)).toProbDist b *
      (if j = i then zmodTwoSign b else 1)).symm, Finset.prod_eq_single i]
  · simp only [↓reduceIte]
    have h2 : ∑ b : ZMod 2,
        (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist b * zmodTwoSign b =
        (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist 0 * zmodTwoSign 0 +
          (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist 1 * zmodTwoSign 1 :=
      Fin.sum_univ_two _
    rw [h2, zmodTwoSign_zero, zmodTwoSign_one]
    linarith [projCubeCoord_sub (pairs i).1 (pairs i).2 (x i)]
  · intro j _ hji
    simp only [hji, ↓reduceIte, mul_one]
    exact (projCubeCoord (pairs j).1 (pairs j).2 (x j)).isProbDist_toProbDist.sum_eq_one
  · intro hi; exact absurd (mem_univ i) hi

private lemma cubeCoordMean_bind_projCubeChannel {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m))
    (pairs : ∀ i : ι, ZMod (m i) × ZMod (m i)) (i : ι) :
    cubeCoordMean (p.bind (projCubeChannel pairs)) i =
      coordMarginal p i (pairs i).1 - coordMarginal p i (pairs i).2 := by
  classical
  rw [cubeCoordMean_eq_expectPMF, expectPMF_bind]
  simp_rw [expectPMF_projCubeChannel_zmodTwoSign]
  rw [expectPMF_sub]
  congr 1 <;>
  · rw [coordMarginal_def]
    have h1 : ∀ c : ZMod (m i), (p.map (fun x : Hypergrid m ↦ x i)).toProbDist c =
        expectPMF (p.map (fun x : Hypergrid m ↦ x i))
          (fun b : ZMod (m i) ↦ if b = c then (1 : ℝ) else 0) := fun c ↦ by
      rw [expectPMF_def]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    rw [h1, expectPMF_map]

private lemma bind_projCubeChannel_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (pairs : ∀ i : ι, ZMod (m i) × ZMod (m i)) :
    (uniformPMF (Hypergrid m)).bind (projCubeChannel pairs) =
      uniformPMF (Hypergrid (fun _ : ι ↦ 2)) := by
  apply (probDistEquivPMF _).symm.injective
  ext z
  simp only [probDistEquivPMF_symm_apply]
  rw [PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ x)
      (PMF.apply_ne_top _ z))]
  have hterm (x : Hypergrid m) :
      ((uniformPMF (Hypergrid m)) x * (projCubeChannel pairs x) z).toReal =
        ∏ i : ι, (m i : ℝ)⁻¹ *
          (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist (z i) := by
    rw [ENNReal.toReal_mul, ← PMF.toProbDist_apply, ← PMF.toProbDist_apply,
      toProbDist_uniformPMF_hypergrid, toProbDist_projCubeChannel,
      ← Finset.prod_inv_distrib, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun i a ↦ (m i : ℝ)⁻¹ *
    (projCubeCoord (pairs i).1 (pairs i).2 a).toProbDist (z i)).symm]
  have hcoord (i : ι) :
      ∑ a : ZMod (m i), (m i : ℝ)⁻¹ *
        (projCubeCoord (pairs i).1 (pairs i).2 a).toProbDist (z i) = (1 / 2 : ℝ) := by
    have hmi : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m i))
    simp_rw [toProbDist_projCubeCoord, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte, sub_self, mul_zero, add_zero]
    field_simp [hmi]
  rw [Finset.prod_congr rfl fun i _ ↦ hcoord i, Finset.prod_const, Finset.card_univ,
    toProbDist_uniformPMF_hypergrid]
  simp [Finset.prod_const, inv_pow]

/-- Canonical enumeration of pairs `(c, d) ∈ ZMod (m i) × ZMod (m i)` indexed by
`k : Fin ((maxSide m) ^ 2)`, clamping indices above `(m i) ^ 2 - 1`
(Definition `\ref{p_prime_distribution}`). -/
noncomputable def pairOrder {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) (k : Fin ((maxSide m) ^ 2)) : ZMod (m i) × ZMod (m i) :=
  let e := Fintype.equivFin (ZMod (m i) × ZMod (m i))
  e.symm ⟨min k.1 ((m i) ^ 2 - 1), by
    have hpos : 0 < (m i) ^ 2 := sq_pos_of_pos (NeZero.pos (m i))
    have hcard : Fintype.card (ZMod (m i) × ZMod (m i)) = (m i) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq]
    omega⟩

private noncomputable def pairIndex {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) (cd : ZMod (m i) × ZMod (m i)) : Fin ((maxSide m) ^ 2) :=
  let e := Fintype.equivFin (ZMod (m i) × ZMod (m i))
  ⟨(e cd).1, by
    have hcard : Fintype.card (ZMod (m i) × ZMod (m i)) = (m i) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq]
    exact lt_of_lt_of_le (hcard ▸ (e cd).2) (Nat.pow_le_pow_left (le_maxSide m i) 2)⟩

private lemma pairOrder_pairIndex {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) (cd : ZMod (m i) × ZMod (m i)) :
    pairOrder i (pairIndex i cd) = cd := by
  dsimp only [pairOrder, pairIndex]
  have hcard : Fintype.card (ZMod (m i) × ZMod (m i)) = (m i) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hlt : (Fintype.equivFin (ZMod (m i) × ZMod (m i)) cd).1 < (m i) ^ 2 :=
    hcard ▸ (Fintype.equivFin _ cd).2
  apply (Fintype.equivFin (ZMod (m i) × ZMod (m i))).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt hlt))

private lemma pairIndex_injective {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (i : ι) : Function.Injective (pairIndex (m := m) i) :=
  fun _ _ h ↦ by simpa only [pairOrder_pairIndex] using congrArg (pairOrder (m := m) i) h

/-- Projected distribution $p^{(k)}$ on the Boolean hypercube `Hypergrid (fun _ : ι ↦ 2)` for
$k \in [(maxSide m)^2]$ (Definition `\ref{p_prime_distribution}`). -/
noncomputable def projCubeDist {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (p : PMF (Hypergrid m)) (k : Fin ((maxSide m) ^ 2)) :
    PMF (Hypergrid (fun _ : ι ↦ 2)) :=
  p.bind (projCubeChannel (fun i ↦ pairOrder i k))

lemma projCubeDist_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (k : Fin ((maxSide m) ^ 2)) :
    projCubeDist (uniformPMF (Hypergrid m)) k = uniformPMF (Hypergrid (fun _ : ι ↦ 2)) :=
  bind_projCubeChannel_uniform (fun i ↦ pairOrder i k)

lemma cubeCoordMean_projCubeDist {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (k : Fin ((maxSide m) ^ 2)) (i : ι) :
    cubeCoordMean (projCubeDist p k) i =
      coordMarginal p i (pairOrder i k).1 - coordMarginal p i (pairOrder i k).2 :=
  cubeCoordMean_bind_projCubeChannel p (fun j ↦ pairOrder j k) i

/-- Hypercube projection squared-norm comparison (Lemma `\ref{lemma666}`, `main.tex:1466-1480`):
when every coordinate marginal is at least `1 / (4 m_i)`, the sum of squared hypercube mean norms
of `projCubeDist p k` is at least `biasNormSq p / (4 * (maxSide m)^2)`. -/
theorem lemma666 {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (p : PMF (Hypergrid m))
    (hmarg : ∀ (i : ι) (a : ZMod (m i)), 1 / (4 * (m i : ℝ)) ≤ coordMarginal p i a) :
    (1 / (4 * (maxSide m : ℝ) ^ 2)) * biasNormSq p ≤
      ∑ k : Fin ((maxSide m) ^ 2), cubeMeanNormSq (projCubeDist p k) := by
  classical
  have hterm (i : ι) (cd : ZMod (m i) × ZMod (m i)) :
      (1 / (4 * (maxSide m : ℝ) ^ 2)) * (coordBias p i cd.1 cd.2) ^ 2 ≤
        (coordMarginal p i cd.1 - coordMarginal p i cd.2) ^ 2 := by
    have hmi_pos : 0 < (m i : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m i))
    have hmi_le : (m i : ℝ) ≤ (maxSide m : ℝ) := Nat.cast_le.mpr (le_maxSide m i)
    have hdiv : 1 / (2 * (maxSide m : ℝ)) ≤ 1 / (2 * (m i : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hsum_ge : 1 / (2 * (maxSide m : ℝ)) ≤ coordMarginal p i cd.1 + coordMarginal p i cd.2 := by
      linarith [hmarg i cd.1, hmarg i cd.2,
        show 1 / (4 * (m i : ℝ)) + 1 / (4 * (m i : ℝ)) = 1 / (2 * (m i : ℝ)) by ring]
    have hsum_pos : 0 < coordMarginal p i cd.1 + coordMarginal p i cd.2 := by
      have hM_pos : 0 < (maxSide m : ℝ) := by linarith
      exact lt_of_lt_of_le (by positivity) hsum_ge
    have hsq_ge : 1 / (4 * (maxSide m : ℝ) ^ 2) ≤
        (coordMarginal p i cd.1 + coordMarginal p i cd.2) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hsum_ge 2
      rwa [show (1 / (2 * (maxSide m : ℝ))) ^ 2 = 1 / (4 * (maxSide m : ℝ) ^ 2) by ring] at hpow
    have hbias_sq : (coordMarginal p i cd.1 - coordMarginal p i cd.2) ^ 2 =
        (coordMarginal p i cd.1 + coordMarginal p i cd.2) ^ 2 * (coordBias p i cd.1 cd.2) ^ 2 := by
      rw [coordBias_def]; field_simp [hsum_pos.ne']
    rw [hbias_sq]
    exact mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
  have hsum_i (i : ι) :
      (1 / (4 * (maxSide m : ℝ) ^ 2)) *
          ∑ c : ZMod (m i), ∑ d : ZMod (m i), (coordBias p i c d) ^ 2 ≤
        ∑ k : Fin ((maxSide m) ^ 2), (cubeCoordMean (projCubeDist p k) i) ^ 2 := by
    rw [← Fintype.sum_prod_type', Finset.mul_sum]
    calc ∑ cd : ZMod (m i) × ZMod (m i),
          (1 / (4 * (maxSide m : ℝ) ^ 2)) * (coordBias p i cd.1 cd.2) ^ 2
        ≤ ∑ cd : ZMod (m i) × ZMod (m i),
            (coordMarginal p i cd.1 - coordMarginal p i cd.2) ^ 2 :=
          Finset.sum_le_sum fun cd _ ↦ hterm i cd
      _ = ∑ k ∈ univ.image (pairIndex i), (cubeCoordMean (projCubeDist p k) i) ^ 2 := by
          rw [Finset.sum_image fun a _ b _ h ↦ pairIndex_injective i h]
          exact Finset.sum_congr rfl fun cd _ ↦ by
            rw [cubeCoordMean_projCubeDist, pairOrder_pairIndex]
      _ ≤ ∑ k : Fin ((maxSide m) ^ 2), (cubeCoordMean (projCubeDist p k) i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [biasNormSq_def, Finset.mul_sum]
  calc ∑ i : ι, (1 / (4 * (maxSide m : ℝ) ^ 2)) *
        ∑ c : ZMod (m i), ∑ d : ZMod (m i), (coordBias p i c d) ^ 2
      ≤ ∑ i : ι, ∑ k : Fin ((maxSide m) ^ 2), (cubeCoordMean (projCubeDist p k) i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hsum_i i
    _ = ∑ k : Fin ((maxSide m) ^ 2), cubeMeanNormSq (projCubeDist p k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (cubeMeanNormSq_def _).symm

end HypercubeProjection

/-! ### 4. Projected hypergrid mean tester (`\textsc{ProjectedTestMean}`) -/

section ProjectedTestMean

/-- Majority-vote half-count parameter $r = \lceil 18 \log(12 m)\rceil$ (giving $2r + 1 = O(\log m)$
repetitions per projected hypercube in `projectedTestMeanAlg`). -/
noncomputable def projectedTestMeanReps {ι : Type*} [Fintype ι] (m : ι → ℕ) : ℕ :=
  ⌈18 * Real.log (12 * (maxSide m : ℝ))⌉₊

private noncomputable def projectedSubTest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (ε : ℝ) :
    Fin ((maxSide m) ^ 2) → SampleAlg (Hypergrid m) := fun k ↦
  let ε₀ := min (max ε 0) 1
  ((meanTesterAlg (ι := ι) (ε₀ / (2 * (maxSide m : ℝ)))).pullback
    (projCubeChannel (fun i ↦ pairOrder i k))).majorityVote (projectedTestMeanReps m)

/-- Projected hypergrid mean tester (`\textsc{ProjectedTestMean}`, Algorithm
`\ref{algo:projectedtestmean}`), running `coarseTestAlg` followed by majority-amplified calls to
`meanTesterAlg` on each projected hypercube distribution `projCubeDist p k`. -/
noncomputable def projectedTestMeanAlg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (ε : ℝ) : SampleAlg (Hypergrid m) :=
  (coarseTestAlg m).andThen (SampleAlg.allFin ((maxSide m) ^ 2) (projectedSubTest m ε))

private lemma exp_projectedTestMeanReps_le {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    Real.exp (-(2 * (projectedTestMeanReps m : ℝ) + 1) / 18) ≤
      1 / (12 * (maxSide m : ℝ) ^ 2) := by
  let M : ℝ := (maxSide m : ℝ)
  have hM2 : 2 ≤ M := Nat.cast_le.mpr (two_le_maxSide m)
  have hr_ge : 18 * Real.log (12 * M) ≤ (projectedTestMeanReps m : ℝ) := Nat.le_ceil _
  have hdiv : 2 * Real.log (12 * M) ≤ (2 * (projectedTestMeanReps m : ℝ) + 1) / 18 := by linarith
  have hexp : Real.exp (-(2 * (projectedTestMeanReps m : ℝ) + 1) / 18) ≤
      Real.exp (-(Real.log (12 * M) + Real.log (12 * M))) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  refine hexp.trans ?_
  rw [Real.exp_neg, Real.exp_add, Real.exp_log (by linarith), one_div]
  exact inv_anti₀ (by positivity) (by nlinarith)

private lemma ceil_div_max_le {m_nat : ℕ} (hm2 : 2 ≤ m_nat) {ε n : ℝ} (hε : 0 < ε) (hn : 1 ≤ n) :
    ⌈max (1 / ((min (max ε 0) 1 / (2 * (m_nat : ℝ))) ^ 2 * √n))
      (1 / (min (max ε 0) 1 / (2 * (m_nat : ℝ))))⌉₊ ≤
      4 * m_nat ^ 2 * ⌈max (1 / (ε ^ 2 * √n)) (1 / ε)⌉₊ := by
  let M : ℝ := (m_nat : ℝ)
  let K : ℕ := ⌈max (1 / (ε ^ 2 * √n)) (1 / ε)⌉₊
  have hM2 : 2 ≤ M := Nat.cast_le.mpr hm2
  have hsqrt1 : 1 ≤ √n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (lt_max_of_lt_right (one_div_pos.mpr hε)))
  have hK_ge : max (1 / (ε ^ 2 * √n)) (1 / ε) ≤ (K : ℝ) := Nat.le_ceil _
  rw [Nat.ceil_le, show ((4 * m_nat ^ 2 * K : ℕ) : ℝ) = 4 * M ^ 2 * (K : ℝ) by push_cast; rfl,
    max_eq_left hε.le]
  by_cases hε1 : ε ≤ 1
  · rw [min_eq_left hε1]
    refine max_le ?_ ?_
    · rw [div_pow, div_mul_eq_mul_div, one_div_div,
        show (2 * M) ^ 2 / (ε ^ 2 * √n) = 4 * M ^ 2 * (1 / (ε ^ 2 * √n)) by ring]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hK_ge) (by positivity)
    · rw [one_div_div]
      have h1 : 2 * M / ε ≤ 4 * M ^ 2 * (1 / ε) := by
        rw [show 2 * M / ε = 2 * M * (1 / ε) by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (one_div_nonneg.mpr hε.le)
      exact h1.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hK_ge) (by positivity))
  · rw [min_eq_right (lt_of_not_ge hε1).le]
    refine max_le ?_ ?_
    · rw [div_pow, div_mul_eq_mul_div, one_div_div, one_pow, one_mul]
      exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt1).trans (by nlinarith)
    · rw [one_div_div, div_one]; nlinarith

private lemma projectedTestMean_sampleCost_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {ε : ℝ} (hε : 0 < ε) :
    ((projectedTestMeanAlg m ε).sampleCost : ℝ) ≤
      65000 * (maxSide m : ℝ) ^ 4 *
        Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) *
        (⌈max (1 / (ε ^ 2 * √(Fintype.card ι : ℝ))) (1 / ε)⌉₊ : ℝ) := by
  let ε₀ := min (max ε 0) 1
  let r := projectedTestMeanReps m
  let n : ℝ := (Fintype.card ι : ℝ)
  let M : ℝ := (maxSide m : ℝ)
  let K : ℕ := ⌈max (1 / (ε ^ 2 * √n)) (1 / ε)⌉₊
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hM2 : 2 ≤ M := Nat.cast_le.mpr (two_le_maxSide m)
  have hδ_pos : 0 < ε₀ / (2 * M) :=
    div_pos (lt_min (lt_max_of_lt_left hε) zero_lt_one) (by linarith)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (lt_max_of_lt_right (one_div_pos.mpr hε)))
  have hmean_cost : ((meanTesterAlg (ι := ι) (ε₀ / (2 * M))).sampleCost : ℝ) ≤
      1600 * M ^ 2 * (K : ℝ) := by
    have hm2 := (meanTester_performance (ι := ι) hδ_pos).1.trans
      (Nat.mul_le_mul_left 400 (ceil_div_max_le (two_le_maxSide m) hε hn1))
    exact (Nat.cast_le.mpr hm2).trans_eq (by push_cast; ring)
  have halg_cost : (projectedTestMeanAlg m ε).sampleCost ≤
      (coarseTestAlg m).sampleCost + (maxSide m) ^ 2 *
        ((2 * r + 1) * (meanTesterAlg (ι := ι) (ε₀ / (2 * M))).sampleCost) := by
    have hsub (k : Fin ((maxSide m) ^ 2)) : (projectedSubTest m ε k).sampleCost ≤
        (2 * r + 1) * (meanTesterAlg (ι := ι) (ε₀ / (2 * M))).sampleCost :=
      (SampleAlg.sampleCost_majorityVote_le r _).trans
        (Nat.mul_le_mul_left _ (SampleAlg.sampleCost_pullback_le _ _))
    exact (SampleAlg.sampleCost_andThen_le _ _).trans (Nat.add_le_add_left
      ((SampleAlg.sampleCost_allFin_le _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hsub k).trans (by simp))) _)
  have hcost_r : ((projectedTestMeanAlg m ε).sampleCost : ℝ) ≤
      ((coarseTestAlg m).sampleCost : ℝ) +
        M ^ 2 * ((2 * r + 1 : ℝ) *
          ((meanTesterAlg (ι := ι) (ε₀ / (2 * M))).sampleCost : ℝ)) :=
    (Nat.cast_le.mpr halg_cost).trans_eq (by push_cast; rfl)
  have hlog12 : 1 ≤ Real.log (12 * M) := one_le_log_of_ge_24 (by linarith)
  have hlog_le : Real.log (12 * M) ≤ Real.log (12 * n * M) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hreps : (2 * r + 1 : ℝ) ≤ 40 * Real.log (12 * n * M) := by
    have hr_lt : (r : ℝ) < 18 * Real.log (12 * M) + 1 :=
      Nat.ceil_lt_add_one (by linarith [hlog12])
    linarith
  have hprod : M ^ 2 * ((2 * r + 1 : ℝ) *
        ((meanTesterAlg (ι := ι) (ε₀ / (2 * M))).sampleCost : ℝ)) ≤
      64000 * M ^ 4 * Real.log (12 * n * M) * (K : ℝ) := by
    have h1 := mul_le_mul hreps hmean_cost (Nat.cast_nonneg _) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
    linarith [show M ^ 2 * (40 * Real.log (12 * n * M) * (1600 * M ^ 2 * (K : ℝ))) =
      64000 * M ^ 4 * Real.log (12 * n * M) * (K : ℝ) by ring]
  have hlog_nn : 0 ≤ Real.log (12 * n * M) := by linarith
  have hM4 : M ≤ M ^ 4 := by nlinarith [show 4 ≤ M ^ 2 by nlinarith]
  have hcoarse2 : 25 * M * Real.log (12 * n * M) ≤
      1000 * M ^ 4 * Real.log (12 * n * M) * (K : ℝ) := by
    have h1 : 25 * M * Real.log (12 * n * M) ≤ 1000 * M ^ 4 * Real.log (12 * n * M) := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1000 * M ^ 4) hlog_nn]
  linarith [(coarseTest_performance (m := m)).1]

/-- Completeness and soundness guarantee for `projectedTestMeanAlg`
(Theorem `\ref{projectedtestmean-performancelemma}`, `main.tex:250-262, 1497-1510`). -/
theorem projectedTestMean_performance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {ε : ℝ} (hε : 0 < ε) :
    ((projectedTestMeanAlg m ε).sampleCost : ℝ) ≤
        65000 * (maxSide m : ℝ) ^ 4 *
          Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) *
          (⌈max (1 / (ε ^ 2 * √(Fintype.card ι : ℝ))) (1 / ε)⌉₊ : ℝ) ∧
      (2 / 3 : ℝ) ≤ (projectedTestMeanAlg m ε).acceptProb (uniformPMF (Hypergrid m)) ∧
      ∀ p : PMF (Hypergrid m),
        ε * (maxSide m : ℝ) * √(Fintype.card ι : ℝ) ≤ biasNorm p →
        (2 / 3 : ℝ) ≤ (projectedTestMeanAlg m ε).rejectProb p := by
  let ε₀ := min (max ε 0) 1
  let r := projectedTestMeanReps m
  let n : ℝ := (Fintype.card ι : ℝ)
  let M : ℝ := (maxSide m : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hM2 : 2 ≤ M := Nat.cast_le.mpr (two_le_maxSide m)
  have hM_pos : 0 < M := by linarith
  have hδ_pos : 0 < ε₀ / (2 * M) :=
    div_pos (lt_min (lt_max_of_lt_left hε) zero_lt_one) (by linarith)
  let B := meanTesterAlg (ι := ι) (ε₀ / (2 * M))
  have hexp_bound : Real.exp (-(2 * (r : ℝ) + 1) / 18) ≤ 1 / (12 * M ^ 2) :=
    exp_projectedTestMeanReps_le m
  have hexp_le_third : Real.exp (-(2 * (r : ℝ) + 1) / 18) ≤ 1 / 3 :=
    hexp_bound.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith))
  refine ⟨projectedTestMean_sampleCost_le hε, ?_, ?_⟩
  · let u := uniformPMF (Hypergrid m)
    have hcoarse_rej : (coarseTestAlg m).rejectProb u ≤ 1 / 12 := by
      linarith [(coarseTest_performance (m := m)).2.1.2,
        (coarseTestAlg m).acceptProb_add_rejectProb u]
    have hsub_rej (k : Fin ((maxSide m) ^ 2)) :
        (projectedSubTest m ε k).rejectProb u ≤ 1 / (12 * M ^ 2) := by
      have hacc : (2 / 3 : ℝ) ≤
          (B.pullback (projCubeChannel (fun i ↦ pairOrder i k))).acceptProb u := by
        rw [SampleAlg.acceptProb_def, SampleAlg.eval_pullback, ← SampleAlg.acceptProb_def,
          show u.bind (projCubeChannel (fun i ↦ pairOrder i k)) = projCubeDist u k by rfl,
          projCubeDist_uniform]
        exact (meanTester_performance (ι := ι) hδ_pos).2.1
      have hmaj := SampleAlg.acceptProb_majorityVote_ge r
        (B.pullback (projCubeChannel (fun i ↦ pairOrder i k))) u hacc
      dsimp only [projectedSubTest]
      have hsum := ((B.pullback (projCubeChannel (fun i ↦ pairOrder i k))).majorityVote
        r).acceptProb_add_rejectProb u
      linarith
    have hall_rej :
        (SampleAlg.allFin ((maxSide m) ^ 2) (projectedSubTest m ε)).rejectProb u ≤ 1 / 12 := by
      refine (SampleAlg.rejectProb_allFin_le u _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hsub_rej k).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (((maxSide m) ^ 2 : ℕ) : ℝ) = M ^ 2 by push_cast; rfl]
      field_simp [hM_pos.ne']; norm_num
    have hrej : (projectedTestMeanAlg m ε).rejectProb u ≤ 1 / 6 := by
      dsimp only [projectedTestMeanAlg]
      exact ((coarseTestAlg m).rejectProb_andThen_le _ u).trans (by linarith)
    change (2 / 3 : ℝ) ≤ (projectedTestMeanAlg m ε).acceptProb u
    linarith [(projectedTestMeanAlg m ε).acceptProb_add_rejectProb u]
  · intro p hp_bias
    have hε1 : ε ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < M * √n := mul_pos hM_pos (Real.sqrt_pos.mpr hn_pos)
      linarith [biasNorm_le_mul_sqrt p, show M * √n < ε * M * √n by nlinarith]
    have hε₀_eq : ε₀ = ε := by dsimp [ε₀]; rw [max_eq_left hε.le, min_eq_left hε1]
    by_cases hcoarse_case : ∃ (i : ι) (a : ZMod (m i)),
        coordMarginal p i a < 1 / (4 * (m i : ℝ)) ∨ 4 / (m i : ℝ) < coordMarginal p i a
    · have h1 := (coarseTest_performance (m := m)).2.2 p hcoarse_case
      have h2 := (coarseTestAlg m).le_rejectProb_andThen_left
        (SampleAlg.allFin ((maxSide m) ^ 2) (projectedSubTest m ε)) p
      dsimp only [projectedTestMeanAlg]
      exact (by linarith [h1.2] : (2 / 3 : ℝ) ≤ (coarseTestAlg m).rejectProb p).trans h2
    · push Not at hcoarse_case
      have h666 := lemma666 p fun i a ↦ (hcoarse_case i a).1
      have hp_sq : ε ^ 2 * M ^ 2 * n ≤ biasNormSq p := by
        have hsq := pow_le_pow_left₀ (by positivity) hp_bias 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, sq_biasNorm] at hsq
      have hsum_ge : M ^ 2 * ((ε / (2 * M)) ^ 2 * n) ≤
          ∑ k : Fin ((maxSide m) ^ 2), cubeMeanNormSq (projCubeDist p k) := by
        rw [show M ^ 2 * ((ε / (2 * M)) ^ 2 * n) = (1 / (4 * M ^ 2)) * (ε ^ 2 * M ^ 2 * n) by
          field_simp [hM_pos.ne']; ring]
        exact (mul_le_mul_of_nonneg_left hp_sq (by positivity)).trans h666
      have hexists_k : ∃ k : Fin ((maxSide m) ^ 2),
          (ε / (2 * M)) ^ 2 * n ≤ cubeMeanNormSq (projCubeDist p k) := by
        by_contra hnone; push Not at hnone
        have hlt := Finset.sum_lt_sum (fun k _ ↦ (hnone k).le)
          ⟨⟨0, sq_pos_of_pos (lt_of_lt_of_le (by norm_num) (two_le_maxSide m))⟩,
            mem_univ _, hnone _⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (((maxSide m) ^ 2 : ℕ) : ℝ) = M ^ 2 by push_cast; rfl] at hlt
        linarith
      rcases hexists_k with ⟨k, hk⟩
      have hk_norm : (ε / (2 * M)) * √n ≤ cubeMeanNorm (projCubeDist p k) := by
        rw [cubeMeanNorm_def]
        refine (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt ?_)
        rwa [mul_pow, Real.sq_sqrt hn_pos.le]
      have hmean_rej : (2 / 3 : ℝ) ≤
          (B.pullback (projCubeChannel (fun i ↦ pairOrder i k))).rejectProb p := by
        rw [SampleAlg.rejectProb_def, SampleAlg.eval_pullback, ← SampleAlg.rejectProb_def,
          show p.bind (projCubeChannel (fun i ↦ pairOrder i k)) = projCubeDist p k by rfl]
        dsimp only [B]; rw [hε₀_eq]
        exact (meanTester_performance (ι := ι) (div_pos hε (by linarith))).2.2 _ hk_norm
      have hmaj := SampleAlg.rejectProb_majorityVote_ge r
        (B.pullback (projCubeChannel (fun i ↦ pairOrder i k))) p hmean_rej
      dsimp only [projectedTestMeanAlg]
      exact (by dsimp only [projectedSubTest]; linarith :
        (2 / 3 : ℝ) ≤ (projectedSubTest m ε k).rejectProb p).trans
        ((SampleAlg.le_rejectProb_allFin p _ k).trans
          ((coarseTestAlg m).le_rejectProb_andThen_right _ p))

/-- Pure real-valued sample-complexity form of `projectedTestMean_performance` when `ε ≤ 1`. -/
theorem projectedTestMean_performance_of_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((projectedTestMeanAlg m ε).sampleCost : ℝ) ≤
        130000 * (maxSide m : ℝ) ^ 4 *
          Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) *
          max (1 / (ε ^ 2 * √(Fintype.card ι : ℝ))) (1 / ε) ∧
      (2 / 3 : ℝ) ≤ (projectedTestMeanAlg m ε).acceptProb (uniformPMF (Hypergrid m)) ∧
      ∀ p : PMF (Hypergrid m),
        ε * (maxSide m : ℝ) * √(Fintype.card ι : ℝ) ≤ biasNorm p →
        (2 / 3 : ℝ) ≤ (projectedTestMeanAlg m ε).rejectProb p := by
  have hperf := projectedTestMean_performance (m := m) hε
  refine ⟨?_, hperf.2.1, hperf.2.2⟩
  let Mmax := max (1 / (ε ^ 2 * √(Fintype.card ι : ℝ))) (1 / ε)
  have hceil_le : (⌈Mmax⌉₊ : ℝ) ≤ 2 * Mmax := by
    have hge1 : 1 ≤ Mmax := (one_le_one_div hε hε1).trans (le_max_right _ _)
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Mmax)]
  have hlog : 0 ≤ Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) := by
    have hM2 : (2 : ℝ) ≤ (maxSide m : ℝ) := Nat.cast_le.mpr (two_le_maxSide m)
    have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    linarith [one_le_log_of_ge_24 (by nlinarith : 24 ≤ 12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ))]
  calc ((projectedTestMeanAlg m ε).sampleCost : ℝ)
      ≤ 65000 * (maxSide m : ℝ) ^ 4 *
          Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) * (⌈Mmax⌉₊ : ℝ) := hperf.1
    _ ≤ 65000 * (maxSide m : ℝ) ^ 4 *
          Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) * (2 * Mmax) :=
        mul_le_mul_of_nonneg_left hceil_le (by positivity)
    _ = 130000 * (maxSide m : ℝ) ^ 4 *
          Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) * Mmax := by ring

/-- Rescaled projected mean tester achieving the `ε √n ≤ biasNorm p` soundness threshold of
Theorem `\ref{projectedtestmean-performancelemma}` (`main.tex:260`) at sample complexity
`O(m^6 log(m n)) * max(1/(ε² √n), 1/ε)`. -/
theorem projectedTestMean_rescaled_performance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {ε : ℝ} (hε : 0 < ε) :
    let A := projectedTestMeanAlg m (ε / (maxSide m : ℝ))
    (A.sampleCost : ℝ) ≤
        65000 * (maxSide m : ℝ) ^ 6 *
          Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ)) *
          (⌈max (1 / (ε ^ 2 * √(Fintype.card ι : ℝ))) (1 / ε)⌉₊ : ℝ) ∧
      (2 / 3 : ℝ) ≤ A.acceptProb (uniformPMF (Hypergrid m)) ∧
      ∀ p : PMF (Hypergrid m),
        ε * √(Fintype.card ι : ℝ) ≤ biasNorm p →
        (2 / 3 : ℝ) ≤ A.rejectProb p := by
  let M : ℝ := (maxSide m : ℝ)
  let n : ℝ := (Fintype.card ι : ℝ)
  have hM2 : 2 ≤ M := Nat.cast_le.mpr (two_le_maxSide m)
  have hM_pos : 0 < M := by linarith
  have hperf := projectedTestMean_performance (m := m) (div_pos hε hM_pos)
  dsimp only
  refine ⟨?_, hperf.2.1, fun p hp ↦ hperf.2.2 p ?_⟩
  · let K : ℕ := ⌈max (1 / (ε ^ 2 * √n)) (1 / ε)⌉₊
    have hK_ge : max (1 / (ε ^ 2 * √n)) (1 / ε) ≤ (K : ℝ) := Nat.le_ceil _
    have hceil : ⌈max (1 / ((ε / M) ^ 2 * √n)) (1 / (ε / M))⌉₊ ≤ (maxSide m) ^ 2 * K := by
      rw [Nat.ceil_le, show (((maxSide m) ^ 2 * K : ℕ) : ℝ) = M ^ 2 * (K : ℝ) by push_cast; rfl]
      refine max_le ?_ ?_
      · rw [div_pow, div_mul_eq_mul_div, one_div_div,
          show M ^ 2 / (ε ^ 2 * √n) = M ^ 2 * (1 / (ε ^ 2 * √n)) by ring]
        exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hK_ge) (sq_nonneg M)
      · rw [one_div_div]
        have h1 : M / ε ≤ M ^ 2 * (1 / ε) :=
          by rw [show M / ε = M * (1 / ε) by ring]
             exact mul_le_mul_of_nonneg_right (by nlinarith) (one_div_nonneg.mpr hε.le)
        exact h1.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hK_ge) (sq_nonneg M))
    have hceil_r : (⌈max (1 / ((ε / M) ^ 2 * √n)) (1 / (ε / M))⌉₊ : ℝ) ≤ M ^ 2 * (K : ℝ) :=
      (Nat.cast_le.mpr hceil).trans_eq (by push_cast; rfl)
    have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
    have hlog : 0 ≤ Real.log (12 * n * M) := by
      linarith [one_le_log_of_ge_24 (by nlinarith : 24 ≤ 12 * n * M)]
    calc ((projectedTestMeanAlg m (ε / M)).sampleCost : ℝ)
        ≤ 65000 * M ^ 4 * Real.log (12 * n * M) *
            (⌈max (1 / ((ε / M) ^ 2 * √n)) (1 / (ε / M))⌉₊ : ℝ) := hperf.1
      _ ≤ 65000 * M ^ 4 * Real.log (12 * n * M) * (M ^ 2 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hceil_r (by positivity)
      _ = 65000 * M ^ 6 * Real.log (12 * n * M) * (K : ℝ) := by ring
  · rwa [show (ε / M) * M * √n = ε * √n by field_simp [hM_pos.ne']]

end ProjectedTestMean

end Papers.arxiv_2302_09013
