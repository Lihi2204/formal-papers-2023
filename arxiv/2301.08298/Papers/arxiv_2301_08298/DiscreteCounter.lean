module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.NumericalBounds

/-!
# Exact Discrete Tip-Counter and Six-Fold Symmetry for $\mu_k$

This module provides pure-`Nat` exact counting infrastructure for the discrete approximating
measures $\mu_k$ (`sierpinskiApproxMeasure k`) from Marta Llorente, María Eugenia Mera, and
Manuel Morán, *"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **`approxTipCountSq`**: exact recursive 3-ary counter of `sierpinskiWordsFinset (fuel + 1)` tip
   hits in `Metric.closedBall (triPt (cu/cd) (cv/cd)) r` for rational squared radius
   $r^2 = r_{\mathrm{num}} / r_{\mathrm{den}}$, proven sound in `approxTipCountSq_eq_wordTipSum`.
2. **Six-fold symmetry for $\mu_{k+3}$**: `sierpinskiApproxMeasure_closedBall_barycenter_eq_six_mul`
   reduces $\mu_{k+3}(B(x_b, r))$ to $6$ times the tip sum on word prefix `[2, 0]` for
   $r < 5\sqrt{3}/24$.
3. **Cylinder-tree upper bound on tip sums and rational dimension/power helpers**:
   `wordTipSum_le_cylUpper`, `rpow_le_rat_of_nat`, `sierpinskiDim_lt_485_306`, and
   `sierpinskiDim_lt_1539_971`.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section ExactDiscreteTipCounter

/-- Pure `Nat` test whether all three vertices of subtriangle $(a, b)$ at scale `p2`
lie in the closed ball centered at $\mathrm{triPt}(cu/cd, cv/cd)$ of squared radius
$rSqN / rSqD$. -/
@[expose]
def insideTestSq (cu cv cd rSqN rSqD a b p2 : ℕ) : Bool :=
  let rhs := 2 * rSqN * ((p2 * cd) * (p2 * cd))
  let acd := a * cd
  let bcd := b * cd
  let cup := cu * p2
  let cvp := cv * p2
  triNormSqTwo acd cup bcd cvp * rSqD ≤ rhs &&
  triNormSqTwo (acd + cd) cup bcd cvp * rSqD ≤ rhs &&
  triNormSqTwo acd cup (bcd + cd) cvp * rSqD ≤ rhs

/-- Pure `Nat` count of how many of the three vertices of subtriangle $(a, b)$ at scale `p2`
lie in the closed ball centered at $\mathrm{triPt}(cu/cd, cv/cd)$ of squared radius
$rSqN / rSqD$. -/
@[expose]
def tipVertexCountSq (cu cv cd rSqN rSqD a b p2 : ℕ) : ℕ :=
  let rhs := 2 * rSqN * ((p2 * cd) * (p2 * cd))
  let acd := a * cd
  let bcd := b * cd
  let cup := cu * p2
  let cvp := cv * p2
  (if triNormSqTwo acd cup bcd cvp * rSqD ≤ rhs then 1 else 0) +
  (if triNormSqTwo (acd + cd) cup bcd cvp * rSqD ≤ rhs then 1 else 0) +
  (if triNormSqTwo acd cup (bcd + cd) cvp * rSqD ≤ rhs then 1 else 0)

/-- Exact recursive $3$-ary counter of `sierpinskiWordsFinset (fuel + 1)` tip hits in
`Metric.closedBall (triPt (cu/cd) (cv/cd)) r` when $r^2 = rSqN / rSqD$ and
$r \le rHiN / rHiD$. -/
@[expose]
def approxTipCountSq (cu cv cd rSqN rSqD rHiN rHiD : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | fuel, a, b, p2 =>
    if disjointTest cu cv cd rHiN rHiD a b p2 then 0
    else if insideTestSq cu cv cd rSqN rSqD a b p2 then 3 ^ (fuel + 1)
    else match fuel with
      | 0 => tipVertexCountSq cu cv cd rSqN rSqD a b p2
      | fuel' + 1 =>
          approxTipCountSq cu cv cd rSqN rSqD rHiN rHiD fuel' (2 * a) (2 * b) (2 * p2) +
          approxTipCountSq cu cv cd rSqN rSqD rHiN rHiD fuel' (2 * a + 1) (2 * b) (2 * p2) +
          approxTipCountSq cu cv cd rSqN rSqD rHiN rHiD fuel' (2 * a) (2 * b + 1) (2 * p2)

/-- Count of cylinder tip hits of length `w.length + fuel + 1` extending `w` that lie in `E`. -/
noncomputable def wordTipSum (w : Word (Fin 3)) (fuel : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ∑ v ∈ sierpinskiWordsFinset fuel, ∑ j : Fin 3,
    @ite _ (wordMap sierpinskiSim (w ++ v) (sierpinskiVertex j) ∈ E)
      (Classical.propDecidable _) 1 0

lemma wordTipSum_succ (w : Word (Fin 3)) (fuel : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin 2))) :
    wordTipSum w (fuel + 1) E =
      wordTipSum (w ++ [0]) fuel E +
      wordTipSum (w ++ [1]) fuel E +
      wordTipSum (w ++ [2]) fuel E := by
  classical
  dsimp [wordTipSum]
  rw [sierpinskiWordsFinset_succ]
  have hdisj : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      fun a ↦ (sierpinskiWordsFinset fuel).image (a :: ·) := by
    intro a _ b _ hab
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hva hvb
    rcases Finset.mem_image.mp hva with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hvb with ⟨v₂, _, heq⟩
    exact hab (List.cons.inj heq).1.symm
  rw [Finset.sum_biUnion hdisj]
  have hterm : ∀ a : Fin 3,
      ∑ v ∈ (sierpinskiWordsFinset fuel).image (a :: ·),
        ∑ j : Fin 3,
          (if wordMap sierpinskiSim (w ++ v) (sierpinskiVertex j) ∈ E then 1 else 0) =
      ∑ v ∈ sierpinskiWordsFinset fuel,
        ∑ j : Fin 3,
          (if wordMap sierpinskiSim ((w ++ [a]) ++ v) (sierpinskiVertex j) ∈ E
            then 1 else 0) := by
    intro a
    rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ (List.cons.inj h).2)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [List.append_assoc, List.singleton_append]
  rw [Fin.sum_univ_three]
  simp only [hterm, Fin.isValue]

private lemma wordTipSum_eq_zero_of_disjoint (w : Word (Fin 3)) (fuel : ℕ)
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint (sierpinskiCylinder w) E) :
    wordTipSum w fuel E = 0 := by
  classical
  dsimp [wordTipSum]
  refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hmem : wordMap sierpinskiSim (w ++ v) (sierpinskiVertex j) ∈ sierpinskiCylinder w := by
    rw [wordMap_append]
    refine ⟨wordMap sierpinskiSim v (sierpinskiVertex j), ?_, rfl⟩
    exact sierpinskiCylinder_subset_sierpinskiGasket v
      ⟨sierpinskiVertex j, sierpinskiVertex_mem_sierpinskiGasket j, rfl⟩
  exact ite_eq_right_iff.mpr fun h ↦ (Set.disjoint_left.mp hdisj hmem h).elim

private lemma wordTipSum_eq_pow_of_subset (w : Word (Fin 3)) (fuel : ℕ)
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hsub : sierpinskiSubtriangle w ⊆ E) :
    wordTipSum w fuel E = 3 ^ (fuel + 1) := by
  classical
  dsimp [wordTipSum]
  have hin : ∀ (v : Word (Fin 3)) (j : Fin 3),
      wordMap sierpinskiSim (w ++ v) (sierpinskiVertex j) ∈ E := by
    intro v j
    apply hsub
    rw [wordMap_append]
    refine ⟨wordMap sierpinskiSim v (sierpinskiVertex j), ?_, rfl⟩
    exact sierpinskiGasket_subset_sierpinskiTriangle
      (sierpinskiCylinder_subset_sierpinskiGasket v
        ⟨sierpinskiVertex j, sierpinskiVertex_mem_sierpinskiGasket j, rfl⟩)
  have hsum1 : ∑ v ∈ sierpinskiWordsFinset fuel, ∑ j : Fin 3,
      (if wordMap sierpinskiSim (w ++ v) (sierpinskiVertex j) ∈ E then 1 else 0) =
      ∑ _v ∈ sierpinskiWordsFinset fuel, ∑ _j : Fin 3, 1 := by
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ (h (hin v j)).elim
  rw [hsum1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    card_sierpinskiWordsFinset, pow_succ]

private lemma mem_closedBall_vertex_iff_nat {cu cv cd rSqN rSqD : ℕ}
    (hcd : 0 < cd) (hrSqD : 0 < rSqD) {r : ℝ} (hr0 : 0 ≤ r)
    (hr_sq : r ^ 2 = (rSqN : ℝ) / rSqD) (w : Word (Fin 3)) (da db : ℕ) :
    triPt ((((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length)
        ((((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length) ∈
      Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) r ↔
      triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
        (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length) * rSqD ≤
        2 * rSqN * ((2 ^ w.length * cd) * (2 ^ w.length * cd)) := by
  rw [Metric.mem_closedBall]
  have h2eq := dist_sq_vertex_eq hcd (cu := cu) (cv := cv) w da db
  dsimp only at h2eq
  have hsq_iff : dist (triPt ((((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length)
      ((((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length))
      (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ≤ r ↔
      dist (triPt ((((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length)
        ((((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length))
        (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 ≤ r ^ 2 := by
    constructor
    · intro h; exact pow_le_pow_left₀ dist_nonneg h 2
    · intro h; exact le_of_sq_le_sq h hr0
  rw [hsq_iff, hr_sq]
  have hden1 : (0 : ℝ) < ((2 : ℝ) ^ w.length * cd) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < rSqD := by positivity
  have h2_iff :
      dist (triPt ((((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length)
        ((((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length))
        (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 ≤ (rSqN : ℝ) / rSqD ↔
      2 * dist (triPt ((((wordCoord w).1 + da : ℕ) : ℝ) / (2 : ℝ) ^ w.length)
        ((((wordCoord w).2 + db : ℕ) : ℝ) / (2 : ℝ) ^ w.length))
        (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ^ 2 ≤ (2 * (rSqN : ℝ)) / rSqD := by
    rw [mul_div_assoc]
    constructor <;> intro h <;> linarith
  rw [h2_iff, h2eq, div_le_div_iff₀ hden1 hden2]
  constructor
  · intro h
    have h' : ((triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
        (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length) * rSqD : ℕ) : ℝ) ≤
        ((2 * rSqN * ((2 ^ w.length * cd) * (2 ^ w.length * cd)) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h'
  · intro h
    have h' : ((triNormSqTwo (((wordCoord w).1 + da) * cd) (cu * 2 ^ w.length)
        (((wordCoord w).2 + db) * cd) (cv * 2 ^ w.length) * rSqD : ℕ) : ℝ) ≤
        ((2 * rSqN * ((2 ^ w.length * cd) * (2 ^ w.length * cd)) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith

private lemma wordMap_vertex_eq_triPt (w : Word (Fin 3)) (j : Fin 3) :
    wordMap sierpinskiSim w (sierpinskiVertex j) =
      match j with
      | 0 => triPt (((wordCoord w).1 + 0 : ℕ) / (2 : ℝ) ^ w.length)
          (((wordCoord w).2 + 0 : ℕ) / (2 : ℝ) ^ w.length)
      | 1 => triPt (((wordCoord w).1 + 1 : ℕ) / (2 : ℝ) ^ w.length)
          (((wordCoord w).2 + 0 : ℕ) / (2 : ℝ) ^ w.length)
      | 2 => triPt (((wordCoord w).1 + 0 : ℕ) / (2 : ℝ) ^ w.length)
          (((wordCoord w).2 + 1 : ℕ) / (2 : ℝ) ^ w.length) := by
  rcases fin3_eq_local j with rfl | rfl | rfl
  · rw [← triPt_zero_zero, wordMap_triPt]; simp
  · rw [← triPt_one_zero, wordMap_triPt]; simp [Nat.cast_one]
  · rw [← triPt_zero_one, wordMap_triPt]; simp [Nat.cast_one]

private lemma subset_closedBall_of_insideTestSq {cu cv cd rSqN rSqD : ℕ}
    (hcd : 0 < cd) (hrSqD : 0 < rSqD) {r : ℝ} (hr0 : 0 ≤ r)
    (hr_sq : r ^ 2 = (rSqN : ℝ) / rSqD) (w : Word (Fin 3))
    (htest : insideTestSq cu cv cd rSqN rSqD (wordCoord w).1 (wordCoord w).2
      (2 ^ w.length) = true) :
    sierpinskiSubtriangle w ⊆
      Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) r := by
  simp only [insideTestSq, Bool.and_eq_true, decide_eq_true_eq] at htest
  rcases htest with ⟨⟨h00, h10⟩, h01⟩
  refine sierpinskiSubtriangle_subset_closedBall_of_vertices ?_ ?_ ?_
  · rw [← Metric.mem_closedBall, wordMap_vertex_eq_triPt w 0]
    exact (mem_closedBall_vertex_iff_nat hcd hrSqD hr0 hr_sq w 0 0).mpr (by simpa using h00)
  · rw [← Metric.mem_closedBall, wordMap_vertex_eq_triPt w 1]
    exact (mem_closedBall_vertex_iff_nat hcd hrSqD hr0 hr_sq w 1 0).mpr
      (by simpa [Nat.add_mul] using h10)
  · rw [← Metric.mem_closedBall, wordMap_vertex_eq_triPt w 2]
    exact (mem_closedBall_vertex_iff_nat hcd hrSqD hr0 hr_sq w 0 1).mpr
      (by simpa [Nat.add_mul] using h01)

lemma approxTipCountSq_eq_wordTipSum {cu cv cd rSqN rSqD rHiN rHiD : ℕ}
    (hcd : 0 < cd) (hrSqD : 0 < rSqD) (hrHiD : 0 < rHiD) {r : ℝ}
    (hr0 : 0 ≤ r) (hr_sq : r ^ 2 = (rSqN : ℝ) / rSqD) (hr_hi : r ≤ (rHiN : ℝ) / rHiD) :
    ∀ (fuel : ℕ) (w : Word (Fin 3)),
      approxTipCountSq cu cv cd rSqN rSqD rHiN rHiD fuel (wordCoord w).1 (wordCoord w).2
        (2 ^ w.length) =
        wordTipSum w fuel (Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) r) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro w
    dsimp [approxTipCountSq]
    split_ifs with hd hi
    · have hdisj_hi := disjoint_closedBall_of_disjointTest hcd hrHiD w hd
      have hdisj := hdisj_hi.mono_right (Metric.closedBall_subset_closedBall hr_hi)
      exact (wordTipSum_eq_zero_of_disjoint w 0 hdisj).symm
    · have hsub := subset_closedBall_of_insideTestSq hcd hrSqD hr0 hr_sq w hi
      exact (wordTipSum_eq_pow_of_subset w 0 hsub).symm
    · simp only [wordTipSum, sierpinskiWordsFinset_zero, Finset.sum_singleton,
        Fin.sum_univ_three, tipVertexCountSq]
      have h0 : wordMap sierpinskiSim (w ++ []) (sierpinskiVertex 0) ∈
          Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) r ↔
          triNormSqTwo ((wordCoord w).1 * cd) (cu * 2 ^ w.length)
            ((wordCoord w).2 * cd) (cv * 2 ^ w.length) * rSqD ≤
            2 * rSqN * ((2 ^ w.length * cd) * (2 ^ w.length * cd)) := by
        rw [List.append_nil, wordMap_vertex_eq_triPt w 0]
        simpa using mem_closedBall_vertex_iff_nat hcd hrSqD hr0 hr_sq w 0 0
      have h1 : wordMap sierpinskiSim (w ++ []) (sierpinskiVertex 1) ∈
          Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) r ↔
          triNormSqTwo ((wordCoord w).1 * cd + cd) (cu * 2 ^ w.length)
            ((wordCoord w).2 * cd) (cv * 2 ^ w.length) * rSqD ≤
            2 * rSqN * ((2 ^ w.length * cd) * (2 ^ w.length * cd)) := by
        rw [List.append_nil, wordMap_vertex_eq_triPt w 1]
        simpa [Nat.add_mul] using mem_closedBall_vertex_iff_nat hcd hrSqD hr0 hr_sq w 1 0
      have h2 : wordMap sierpinskiSim (w ++ []) (sierpinskiVertex 2) ∈
          Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) r ↔
          triNormSqTwo ((wordCoord w).1 * cd) (cu * 2 ^ w.length)
            ((wordCoord w).2 * cd + cd) (cv * 2 ^ w.length) * rSqD ≤
            2 * rSqN * ((2 ^ w.length * cd) * (2 ^ w.length * cd)) := by
        rw [List.append_nil, wordMap_vertex_eq_triPt w 2]
        simpa [Nat.add_mul] using mem_closedBall_vertex_iff_nat hcd hrSqD hr0 hr_sq w 0 1
      simp only [h0, h1, h2]
  | succ fuel ih =>
    intro w
    dsimp [approxTipCountSq]
    split_ifs with hd hi
    · have hdisj_hi := disjoint_closedBall_of_disjointTest hcd hrHiD w hd
      have hdisj := hdisj_hi.mono_right (Metric.closedBall_subset_closedBall hr_hi)
      exact (wordTipSum_eq_zero_of_disjoint w (fuel + 1) hdisj).symm
    · have hsub := subset_closedBall_of_insideTestSq hcd hrSqD hr0 hr_sq w hi
      exact (wordTipSum_eq_pow_of_subset w (fuel + 1) hsub).symm
    · rw [wordTipSum_succ]
      have h0 := ih (w ++ [0])
      have h1 := ih (w ++ [1])
      have h2 := ih (w ++ [2])
      rw [wordCoord_append_zero] at h0
      rw [wordCoord_append_one] at h1
      rw [wordCoord_append_two] at h2
      have hlen0 : (w ++ [0]).length = w.length + 1 := by simp
      have hlen1 : (w ++ [1]).length = w.length + 1 := by simp
      have hlen2 : (w ++ [2]).length = w.length + 1 := by simp
      have hp2 : (2 : ℕ) ^ (w.length + 1) = 2 * 2 ^ w.length := by rw [pow_succ']
      rw [hlen0, hp2] at h0
      rw [hlen1, hp2] at h1
      rw [hlen2, hp2] at h2
      dsimp only at h0 h1 h2
      rw [h0, h1, h2]

private lemma finset_sum_measure_apply {α : Type} (s : Finset α)
    (f : α → Measure (EuclideanSpace ℝ (Fin 2))) (E : Set (EuclideanSpace ℝ (Fin 2))) :
    (∑ x ∈ s, f x) E = ∑ x ∈ s, f x E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

lemma sierpinskiApproxMeasure_eq_wordTipSum (fuel : ℕ)
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E) :
    sierpinskiApproxMeasure (fuel + 1) E =
      ENNReal.ofReal (((wordTipSum [] fuel E : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (fuel + 1)) := by
  classical
  rw [sierpinskiApproxMeasure_succ_def]
  dsimp [wordTipSum]
  rw [smul_apply, smul_eq_mul]
  have hsum :
      (∑ w ∈ sierpinskiWordsFinset fuel,
        ∑ j : Fin 3, Measure.dirac (wordMap sierpinskiSim w (sierpinskiVertex j))) E =
      ((∑ w ∈ sierpinskiWordsFinset fuel,
        ∑ j : Fin 3, if wordMap sierpinskiSim ([] ++ w) (sierpinskiVertex j) ∈ E
          then 1 else 0 : ℕ) : ℝ≥0∞) := by
    simp_rw [finset_sum_measure_apply]
    push_cast
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.dirac_apply' _ hE, List.nil_append]
    by_cases hmem : wordMap sierpinskiSim w (sierpinskiVertex j) ∈ E <;> simp [hmem]
  rw [hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  norm_num

private def reflectPermFun : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2

private lemma reflectPermFun_involutive (i : Fin 3) :
    Function.Involutive (reflectPermFun i) := by
  intro j
  rcases fin3_eq_local i with rfl | rfl | rfl <;>
    rcases fin3_eq_local j with rfl | rfl | rfl <;> rfl

private lemma sierpinskiReflect_sierpinskiVertex (i j : Fin 3) :
    sierpinskiReflect i (sierpinskiVertex j) = sierpinskiVertex (reflectPermFun i j) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases fin3_eq_local i with rfl | rfl | rfl <;>
    rcases fin3_eq_local j with rfl | rfl | rfl <;>
    · refine PiLp.ext fun k ↦ ?_
      fin_cases k <;>
        simp [reflectPermFun, sierpinskiReflect_zero_apply, sierpinskiReflect_one_apply,
          sierpinskiReflect_two_apply, sierpinskiVertex_zero, sierpinskiVertex_one,
          sierpinskiVertex_two] <;>
        nlinarith [hsq]

private lemma sierpinskiReflect_sierpinskiSim (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflect i (sierpinskiSim j x) =
      sierpinskiSim (reflectPermFun i j) (sierpinskiReflect i x) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases fin3_eq_local i with rfl | rfl | rfl <;> rcases fin3_eq_local j with rfl | rfl | rfl <;>
  · refine PiLp.ext fun k ↦ ?_
    fin_cases k <;>
      simp [reflectPermFun, sierpinskiSim_apply_coord, sierpinskiShift_zero, sierpinskiShift_one,
        sierpinskiShift_two, sierpinskiReflect_zero_apply, sierpinskiReflect_one_apply,
        sierpinskiReflect_two_apply] <;>
      nlinarith [hsq]

private lemma sierpinskiReflect_wordMap (i : Fin 3) (w : Word (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiReflect i (wordMap sierpinskiSim w x) =
      wordMap sierpinskiSim (w.map (reflectPermFun i)) (sierpinskiReflect i x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change sierpinskiReflect i (sierpinskiSim a (wordMap sierpinskiSim w x)) = _
    rw [sierpinskiReflect_sierpinskiSim, ih]
    rfl

private lemma wordTipSum_reflectPerm_barycenter (i : Fin 3) (w : Word (Fin 3))
    (fuel : ℕ) (r : ℝ) :
    wordTipSum (w.map (reflectPermFun i)) fuel (Metric.closedBall sierpinskiBarycenter r) =
      wordTipSum w fuel (Metric.closedBall sierpinskiBarycenter r) := by
  classical
  dsimp [wordTipSum]
  have hcomp : reflectPermFun i ∘ reflectPermFun i = id := funext (reflectPermFun_involutive i)
  let eFin : Equiv.Perm (Fin 3) :=
    ⟨reflectPermFun i, reflectPermFun i, reflectPermFun_involutive i, reflectPermFun_involutive i⟩
  let e : Word (Fin 3) ≃ Word (Fin 3) :=
    { toFun := List.map (reflectPermFun i)
      invFun := List.map (reflectPermFun i)
      left_inv := fun v ↦ by simp [List.map_map, hcomp]
      right_inv := fun v ↦ by simp [List.map_map, hcomp] }
  have hmap : sierpinskiWordsFinset fuel =
      (sierpinskiWordsFinset fuel).map e.toEmbedding := by
    ext v
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_sierpinskiWordsFinset_iff]
    constructor
    · intro hv
      refine ⟨v.map (reflectPermFun i), by simp [hv], ?_⟩
      change List.map (reflectPermFun i) (List.map (reflectPermFun i) v) = v
      simp [List.map_map, hcomp]
    · rintro ⟨u, hu, rfl⟩
      change List.length (List.map (reflectPermFun i) u) = fuel
      simp [hu]
  conv_lhs => rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Equiv.sum_comp eFin fun j ↦
    if wordMap sierpinskiSim (w.map (reflectPermFun i) ++ e.toEmbedding v) (sierpinskiVertex j) ∈
        Metric.closedBall sierpinskiBarycenter r then 1 else 0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt : wordMap sierpinskiSim (w.map (reflectPermFun i) ++ e.toEmbedding v)
      (sierpinskiVertex (eFin j)) =
      sierpinskiReflect i (wordMap sierpinskiSim (w ++ v) (sierpinskiVertex j)) := by
    change wordMap sierpinskiSim (w.map (reflectPermFun i) ++ v.map (reflectPermFun i))
      (sierpinskiVertex (reflectPermFun i j)) = _
    rw [sierpinskiReflect_wordMap, sierpinskiReflect_sierpinskiVertex, List.map_append]
  rw [hpt, Metric.mem_closedBall, Metric.mem_closedBall]
  conv_lhs =>
    rw [← sierpinskiReflect_sierpinskiBarycenter i, dist_sierpinskiReflect]

/-- Six-fold symmetry of $\mu_{k+3}(B(x_b, r))$ for $r < 5\sqrt{3}/24$. -/
lemma sierpinskiApproxMeasure_closedBall_barycenter_eq_six_mul {fuel : ℕ} {r : ℝ}
    (hr : r < 5 * Real.sqrt 3 / 24) :
    sierpinskiApproxMeasure (fuel + 3) (Metric.closedBall sierpinskiBarycenter r) =
      ENNReal.ofReal
        ((6 * wordTipSum [2, 0] fuel (Metric.closedBall sierpinskiBarycenter r) : ℕ) *
          (1 / 3 : ℝ) ^ (fuel + 3)) := by
  rw [sierpinskiApproxMeasure_eq_wordTipSum (fuel + 2) Metric.isClosed_closedBall.measurableSet]
  congr 2
  let B := Metric.closedBall sierpinskiBarycenter r
  have htop : wordTipSum [] (fuel + 2) B =
      wordTipSum [0] (fuel + 1) B + wordTipSum [1] (fuel + 1) B +
      wordTipSum [2] (fuel + 1) B := by
    simpa using wordTipSum_succ [] (fuel + 1) B
  rw [htop, wordTipSum_succ [0] fuel B, wordTipSum_succ [1] fuel B, wordTipSum_succ [2] fuel B]
  have h22 : wordTipSum [2, 2] fuel B = 0 :=
    wordTipSum_eq_zero_of_disjoint [2, 2] fuel
      (sierpinskiCylinder_two_two_disjoint_barycenter_ball hr)
  have h00 : wordTipSum [0, 0] fuel B = wordTipSum [2, 2] fuel B :=
    wordTipSum_reflectPerm_barycenter 1 [2, 2] fuel r
  have h11 : wordTipSum [1, 1] fuel B = wordTipSum [2, 2] fuel B :=
    wordTipSum_reflectPerm_barycenter 0 [2, 2] fuel r
  have h21 : wordTipSum [2, 1] fuel B = wordTipSum [2, 0] fuel B :=
    wordTipSum_reflectPerm_barycenter 2 [2, 0] fuel r
  have h02 : wordTipSum [0, 2] fuel B = wordTipSum [2, 0] fuel B :=
    wordTipSum_reflectPerm_barycenter 1 [2, 0] fuel r
  have h10 : wordTipSum [1, 0] fuel B = wordTipSum [2, 0] fuel B :=
    wordTipSum_reflectPerm_barycenter 0 [2, 0] fuel r
  have h12 : wordTipSum [1, 2] fuel B = wordTipSum [0, 2] fuel B :=
    wordTipSum_reflectPerm_barycenter 2 [0, 2] fuel r
  have h01 : wordTipSum [0, 1] fuel B = wordTipSum [0, 2] fuel B :=
    wordTipSum_reflectPerm_barycenter 0 [0, 2] fuel r
  change ((wordTipSum [0, 0] fuel B + wordTipSum [0, 1] fuel B + wordTipSum [0, 2] fuel B +
    (wordTipSum [1, 0] fuel B + wordTipSum [1, 1] fuel B + wordTipSum [1, 2] fuel B) +
    (wordTipSum [2, 0] fuel B + wordTipSum [2, 1] fuel B + wordTipSum [2, 2] fuel B) : ℕ) : ℝ) =
    ((6 * wordTipSum [2, 0] fuel B : ℕ) : ℝ)
  rw [h00, h11, h22, h21, h10, h12, h01, h02]
  push_cast
  ring

lemma rpow_le_rat_of_nat {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q)
    {C : ℝ} (hC : 0 ≤ C) (hpow : x ^ p ≤ C ^ q) :
    x ^ ((p : ℝ) / q) ≤ C := by
  have h1 : (x ^ ((p : ℝ) / q)) ^ (q : ℕ) = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have h2 : (x ^ ((p : ℝ) / q)) ^ (q : ℕ) ≤ C ^ (q : ℕ) := h1.symm ▸ hpow
  exact le_of_pow_le_pow_left₀ hq.ne' hC h2

lemma sierpinskiDim_lt_485_306 : sierpinskiDim < (485 / 306 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhiN : (3 : ℕ) ^ 153 * 3 ^ 153 < 2 ^ 242 * 2 ^ 242 * 2 := by decide
  have hhiR : ((3 ^ 153 * 3 ^ 153 : ℕ) : ℝ) < ((2 ^ 242 * 2 ^ 242 * 2 : ℕ) : ℝ) := by
    exact_mod_cast hhiN
  have hhi : (3 : ℝ) ^ (306 : ℕ) < (2 : ℝ) ^ (485 : ℕ) := by
    rw [show (306 : ℕ) = 153 + 153 from rfl, pow_add,
      show (485 : ℕ) = 242 + (242 + 1) from rfl, pow_add, pow_add, pow_one]
    push_cast at hhiR
    linarith
  rw [sierpinskiDim_def, div_lt_iff₀ hlog2]
  have hlog := Real.log_lt_log (by positivity) hhi
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

lemma sierpinskiDim_lt_1539_971 : sierpinskiDim < (1539 / 971 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhiN : (3 : ℕ) ^ 200 * 3 ^ 200 * 3 ^ 200 * 3 ^ 200 * 3 ^ 171 <
      2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 39 := by decide
  have hhiR : ((3 ^ 200 * 3 ^ 200 * 3 ^ 200 * 3 ^ 200 * 3 ^ 171 : ℕ) : ℝ) <
      ((2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 39 : ℕ) : ℝ) := by
    exact_mod_cast hhiN
  have hhi : (3 : ℝ) ^ (971 : ℕ) < (2 : ℝ) ^ (1539 : ℕ) := by
    rw [show (971 : ℕ) = 200 + (200 + (200 + (200 + 171))) from rfl,
      pow_add, pow_add, pow_add, pow_add,
      show (1539 : ℕ) = 250 + (250 + (250 + (250 + (250 + (250 + 39))))) from rfl,
      pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    push_cast at hhiR
    linarith
  rw [sierpinskiDim_def, div_lt_iff₀ hlog2]
  have hlog := Real.log_lt_log (by positivity) hhi
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Structural-recursion binary exponentiation `x ^ n` on `ℕ` using `fuel` steps
(`natPowAux x fuel n = x ^ n` whenever `n < 2 ^ fuel`). -/
@[expose]
def natPowAux (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, n =>
    let h := natPowAux x fuel (n / 2)
    if n % 2 = 0 then h * h else h * h * x

lemma natPowAux_eq_pow (x : ℕ) : ∀ fuel n : ℕ, n < 2 ^ fuel → natPowAux x fuel n = x ^ n
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | _ + 1, 0, _ => rfl
  | fuel + 1, n + 1, hn => by
    have hn2 : (n + 1) / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := pow_succ' 2 fuel
      omega
    have ih := natPowAux_eq_pow x fuel ((n + 1) / 2) hn2
    change (let h := natPowAux x fuel ((n + 1) / 2);
      if (n + 1) % 2 = 0 then h * h else h * h * x) = x ^ (n + 1)
    dsimp only
    rw [ih]
    by_cases he : (n + 1) % 2 = 0
    · simp only [he, ↓reduceIte]
      have hdiv : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
      rw [← pow_add, hdiv]
    · simp only [he, ↓reduceIte]
      have hdiv : (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 := by omega
      rw [← pow_add, ← pow_succ, hdiv]

lemma rat_le_rpow_of_nat {C : ℝ} {p q : ℕ} (hq : 0 < q)
    {x : ℝ} (hx : 0 < x) (hpow : C ^ q ≤ x ^ p) :
    C ≤ x ^ ((p : ℝ) / q) := by
  have h1 : (x ^ ((p : ℝ) / q)) ^ (q : ℕ) = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have h2 : C ^ (q : ℕ) ≤ (x ^ ((p : ℝ) / q)) ^ (q : ℕ) := h1.symm ▸ hpow
  exact le_of_pow_le_pow_left₀ hq.ne' (Real.rpow_nonneg hx.le _) h2

lemma sierpinskiDim_gt_1054_665 : (1054 / 665 : ℝ) < sierpinskiDim := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloN : natPowAux 2 11 1054 < natPowAux 3 11 665 := by decide
  rw [natPowAux_eq_pow 2 11 1054 (by decide), natPowAux_eq_pow 3 11 665 (by decide)] at hloN
  have hlo : (2 : ℝ) ^ (1054 : ℕ) < (3 : ℝ) ^ (665 : ℕ) := by exact_mod_cast hloN
  rw [sierpinskiDim_def, lt_div_iff₀ hlog2]
  have hlog := Real.log_lt_log (by positivity) hlo
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

lemma sierpinskiDim_gt_50508_31867 : (50508 / 31867 : ℝ) < sierpinskiDim := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloN : natPowAux 2 17 50508 < natPowAux 3 17 31867 := by decide
  rw [natPowAux_eq_pow 2 17 50508 (by decide), natPowAux_eq_pow 3 17 31867 (by decide)] at hloN
  have hlo : (2 : ℝ) ^ (50508 : ℕ) < (3 : ℝ) ^ (31867 : ℕ) := by exact_mod_cast hloN
  rw [sierpinskiDim_def, lt_div_iff₀ hlog2]
  have hlog := Real.log_lt_log (by positivity) hlo
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

lemma sierpinskiDim_lt_24727_15601 : sierpinskiDim < (24727 / 15601 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhiN : natPowAux 3 16 15601 < natPowAux 2 16 24727 := by decide
  rw [natPowAux_eq_pow 3 16 15601 (by decide), natPowAux_eq_pow 2 16 24727 (by decide)] at hhiN
  have hhi : (3 : ℝ) ^ (15601 : ℕ) < (2 : ℝ) ^ (24727 : ℕ) := by exact_mod_cast hhiN
  rw [sierpinskiDim_def, div_lt_iff₀ hlog2]
  have hlog := Real.log_lt_log (by positivity) hhi
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma wordTipSum_le_pow (w : Word (Fin 3)) (m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin 2))) :
    wordTipSum w m E ≤ 3 ^ (m + 1) := by
  classical
  calc wordTipSum w m E
      ≤ ∑ _v ∈ sierpinskiWordsFinset m, ∑ _j : Fin 3, 1 := by
        dsimp [wordTipSum]
        refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
        split_ifs <;> omega
    _ = 3 ^ (m + 1) := by simp [card_sierpinskiWordsFinset, pow_succ]

private lemma wordTipSum_mul_inv_le_one (w : Word (Fin 3)) (m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin 2))) :
    (wordTipSum w m E : ℝ) * (1 / 3 : ℝ) ^ (m + 1) ≤ 1 := by
  have hle : (wordTipSum w m E : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
    exact_mod_cast wordTipSum_le_pow w m E
  calc (wordTipSum w m E : ℝ) * (1 / 3 : ℝ) ^ (m + 1)
      ≤ (3 : ℝ) ^ (m + 1) * (1 / 3 : ℝ) ^ (m + 1) := by gcongr
    _ = 1 := by rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]

lemma wordTipSum_le_cylUpper {cu cv cd rn rd : ℕ}
    (hcd : 0 < cd) (hrd : 0 < rd) :
    ∀ (fuel m : ℕ) (_hfm : fuel ≤ m + 1) (w : Word (Fin 3)),
      (wordTipSum w m (Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd))
          ((rn : ℝ) / rd)) : ℝ) * (1 / 3 : ℝ) ^ (m + 1) ≤
        (cylUpper cu cv cd rn rd fuel (wordCoord w).1 (wordCoord w).2 (2 ^ w.length) : ℝ) *
          (1 / 3 : ℝ) ^ fuel := by
  classical
  let B := Metric.closedBall (triPt ((cu : ℝ) / cd) ((cv : ℝ) / cd)) ((rn : ℝ) / rd)
  intro fuel
  induction fuel with
  | zero =>
    intro m _ w
    rw [cylUpper_zero]
    split_ifs with hd hi
    · have hdisj := disjoint_closedBall_of_disjointTest hcd hrd w hd
      rw [wordTipSum_eq_zero_of_disjoint w m hdisj]
      simp
    · simpa using wordTipSum_mul_inv_le_one w m B
    · simpa using wordTipSum_mul_inv_le_one w m B
  | succ fuel ih =>
    intro m hfm w
    rw [cylUpper_succ]
    split_ifs with hd hi
    · have hdisj := disjoint_closedBall_of_disjointTest hcd hrd w hd
      rw [wordTipSum_eq_zero_of_disjoint w m hdisj]
      simp
    · have heq : ((3 : ℝ) ^ (fuel + 1)) * (1 / 3 : ℝ) ^ (fuel + 1) = 1 := by
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      rw [Nat.cast_pow, Nat.cast_ofNat, heq]
      exact wordTipSum_mul_inv_le_one w m B
    · cases m with
      | zero =>
        have hf0 : fuel = 0 := by omega
        subst hf0
        have hterm : ∀ j : Fin 3,
            (if wordMap sierpinskiSim (w ++ []) (sierpinskiVertex j) ∈ B then (1 : ℕ) else 0) ≤
              cylUpper cu cv cd rn rd 0 (wordCoord (w ++ [j])).1 (wordCoord (w ++ [j])).2
                (2 ^ (w ++ [j]).length) := by
          intro j
          split_ifs with hmem
          · rw [cylUpper_zero]
            split_ifs with hd' hi'
            · exfalso
              have hdisj := disjoint_closedBall_of_disjointTest hcd hrd (w ++ [j]) hd'
              have hcyl : wordMap sierpinskiSim (w ++ []) (sierpinskiVertex j) ∈
                  sierpinskiCylinder (w ++ [j]) := by
                rw [List.append_nil, sierpinskiCylinder_append]
                refine ⟨sierpinskiVertex j, ?_, rfl⟩
                exact ⟨sierpinskiVertex j, sierpinskiVertex_mem_sierpinskiGasket j,
                  by simp [wordMap, sierpinskiSim_vertex_self]⟩
              exact Set.disjoint_left.mp hdisj hcyl hmem
            · simp
            · exact le_rfl
          · exact Nat.zero_le _
        have hsum : wordTipSum w 0 B ≤
            cylUpper cu cv cd rn rd 0 (2 * (wordCoord w).1) (2 * (wordCoord w).2)
              (2 * 2 ^ w.length) +
            cylUpper cu cv cd rn rd 0 (2 * (wordCoord w).1 + 1) (2 * (wordCoord w).2)
              (2 * 2 ^ w.length) +
            cylUpper cu cv cd rn rd 0 (2 * (wordCoord w).1) (2 * (wordCoord w).2 + 1)
              (2 * 2 ^ w.length) := by
          have h0 := hterm 0
          have h1 := hterm 1
          have h2 := hterm 2
          rw [wordCoord_append_zero, List.length_append, List.length_singleton, pow_succ'] at h0
          rw [wordCoord_append_one, List.length_append, List.length_singleton, pow_succ'] at h1
          rw [wordCoord_append_two, List.length_append, List.length_singleton, pow_succ'] at h2
          dsimp only at h0 h1 h2
          simp only [wordTipSum, sierpinskiWordsFinset_zero, Finset.sum_singleton,
            Fin.sum_univ_three]
          change (if wordMap sierpinskiSim (w ++ []) (sierpinskiVertex 0) ∈ B then 1 else 0) +
              (if wordMap sierpinskiSim (w ++ []) (sierpinskiVertex 1) ∈ B then 1 else 0) +
              (if wordMap sierpinskiSim (w ++ []) (sierpinskiVertex 2) ∈ B then 1 else 0) ≤ _
          omega
        have hsumR : (wordTipSum w 0 B : ℝ) ≤
            ((cylUpper cu cv cd rn rd 0 (2 * (wordCoord w).1) (2 * (wordCoord w).2)
                (2 * 2 ^ w.length) +
              cylUpper cu cv cd rn rd 0 (2 * (wordCoord w).1 + 1) (2 * (wordCoord w).2)
                (2 * 2 ^ w.length) +
              cylUpper cu cv cd rn rd 0 (2 * (wordCoord w).1) (2 * (wordCoord w).2 + 1)
                (2 * 2 ^ w.length) : ℕ) : ℝ) := by
          exact_mod_cast hsum
        simpa [pow_one] using mul_le_mul_of_nonneg_right hsumR (by positivity : (0 : ℝ) ≤ 1 / 3)
      | succ m' =>
        rw [wordTipSum_succ]
        have h0 := ih m' (by omega) (w ++ [0])
        have h1 := ih m' (by omega) (w ++ [1])
        have h2 := ih m' (by omega) (w ++ [2])
        rw [wordCoord_append_zero, List.length_append, List.length_singleton] at h0
        rw [wordCoord_append_one, List.length_append, List.length_singleton] at h1
        rw [wordCoord_append_two, List.length_append, List.length_singleton] at h2
        rw [show (2 : ℕ) ^ (w.length + 1) = 2 * 2 ^ w.length from pow_succ' _ _] at h0 h1 h2
        dsimp only at h0 h1 h2
        have h0' : (wordTipSum (w ++ [0]) m' B : ℝ) * (1 / 3 : ℝ) ^ (m' + 1) ≤
            (cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1) (2 * (wordCoord w).2)
              (2 * 2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ fuel := h0
        have h1' : (wordTipSum (w ++ [1]) m' B : ℝ) * (1 / 3 : ℝ) ^ (m' + 1) ≤
            (cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1 + 1) (2 * (wordCoord w).2)
              (2 * 2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ fuel := h1
        have h2' : (wordTipSum (w ++ [2]) m' B : ℝ) * (1 / 3 : ℝ) ^ (m' + 1) ≤
            (cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1) (2 * (wordCoord w).2 + 1)
              (2 * 2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ fuel := h2
        have hpow_m : (1 / 3 : ℝ) ^ (m' + 1 + 1) = (1 / 3 : ℝ) ^ (m' + 1) * (1 / 3) := by
          rw [pow_succ]
        have hpow_f : (1 / 3 : ℝ) ^ (fuel + 1) = (1 / 3 : ℝ) ^ fuel * (1 / 3) := by
          rw [pow_succ]
        push_cast
        calc ((wordTipSum (w ++ [0]) m' B : ℝ) + (wordTipSum (w ++ [1]) m' B : ℝ) +
              (wordTipSum (w ++ [2]) m' B : ℝ)) * (1 / 3 : ℝ) ^ (m' + 1 + 1)
            = ((wordTipSum (w ++ [0]) m' B : ℝ) * (1 / 3 : ℝ) ^ (m' + 1) +
                (wordTipSum (w ++ [1]) m' B : ℝ) * (1 / 3 : ℝ) ^ (m' + 1) +
                (wordTipSum (w ++ [2]) m' B : ℝ) * (1 / 3 : ℝ) ^ (m' + 1)) * (1 / 3) := by
              rw [hpow_m]; ring
          _ ≤ ((cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1) (2 * (wordCoord w).2)
                  (2 * 2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ fuel +
                (cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1 + 1) (2 * (wordCoord w).2)
                  (2 * 2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ fuel +
                (cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1) (2 * (wordCoord w).2 + 1)
                  (2 * 2 ^ w.length) : ℝ) * (1 / 3 : ℝ) ^ fuel) * (1 / 3) := by
              exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add h0' h1') h2') (by positivity)
          _ = ((cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1) (2 * (wordCoord w).2)
                  (2 * 2 ^ w.length) : ℝ) +
                (cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1 + 1) (2 * (wordCoord w).2)
                  (2 * 2 ^ w.length) : ℝ) +
                (cylUpper cu cv cd rn rd fuel (2 * (wordCoord w).1) (2 * (wordCoord w).2 + 1)
                  (2 * 2 ^ w.length) : ℝ)) * (1 / 3 : ℝ) ^ (fuel + 1) := by
              rw [hpow_f]; ring

end ExactDiscreteTipCounter

end Papers.arxiv_2301_08298
