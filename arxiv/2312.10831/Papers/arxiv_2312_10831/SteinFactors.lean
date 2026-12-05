module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_10831.WrightFisherChain

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Genealogical Coupling, Stein Equation Solution, and Stein Factor Bounds

Formalizes multinomial category aggregation, the genealogical tag-count coupling for the
parent-independent Wright--Fisher Markov chain, geometric ergodicity, the discrete-time Stein
equation solution `steinSol` (together with the sign-errata witness for the printed generator
equation), the discrete Stein factor bounds `wfDiffSeminorm_steinSol_le`, and the uniform $B_1$
sup-norm bound `abs_steinSol_le_mul_wfDiffSeminorm` from Anton Braverman and Han L. Gan,
*Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
comparison approach of Stein's method* (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`). All results are proved under standard Lean
axioms.

## Main declarations

- **Multinomial aggregation**: `map_multinomialMeasure_sum_fiber`,
  `integral_multinomialMeasure_sum_fiber`.
- **Genealogical tag-count coupling and geometric ergodicity** (Figures 1--2, Section 2.3):
  `coupledOffspringProb`, `coupledOffspringSimplex`, `coupledIterExp`, `coupledLump`,
  `coupledIterExp_lump`, `coupledIterExp_prod_tags_le`,
  `abs_multiFwdDiff_wfStepIterExp_le`, `abs_wfStepIterExp_sub_stationary_le`.
- **Discrete Stein equation solution** (`\label{eq:stnsol}`): `steinSol`, `steinSol_def`,
  `steinSol_of_mem`, `steinSol_of_notMem`, `summable_steinSol_term`,
  `integral_steinSol_wfStationaryLaw`, `steinSol_sub_const`, `steinSol_support_subset`,
  `wfGenerator_steinSol`, `wfGenerator_neg_steinSol`, `steinSol_sign_errata_counterexample`.
- **Stein factor bounds** (`\label{lem:steinfactors}`): `wfDiffSeminorm_steinSol_le`,
  `wfDiffSeminorm_steinSol_le_four`.
- **Uniform $B_1$ sup-norm bound** (`\label{eq:b1bound}`):
  `abs_steinSol_le_mul_wfDiffSeminorm`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Section 2.2
  (`\label{eq:stnsol}`, `\label{lem:steinfactors}`); Section 2.3 (Appendix proof of
  `\label{eq:b1bound}` and proof of `\label{lem:steinfactors}`, Figures 1--2).

## Formalization notes

- In `\label{eq:stnsol}` (`Prelimit_WF.tex`, lines 555--564), defining
  $f_h(\bm{u}) = \sum_{t=0}^\infty [\mathbb{E}_{\bm{u}} h(\bm{U}(t)) - \mathbb{E} h(\bm{U})]$
  with generator $\mathcal{G}_{\bm{U}} f(\bm{u}) = \mathbb{E}_{\bm{u}}[f(\bm{U}(1))] - f(\bm{u})$
  yields $\mathcal{G}_{\bm{U}} f_h(\bm{u}) = \mathbb{E} h(\bm{U}) - h(\bm{u})$ (so $-f_h$
  solves $\mathcal{G}_{\bm{U}}(-f_h)(\bm{u}) = h(\bm{u}) - \mathbb{E} h(\bm{U})$), whereas line
  562 prints $\mathcal{G}_{\bm{U}} f_h(\bm{u}) = h(\bm{u}) - \mathbb{E} h(\bm{U})$ with the
  opposite sign. `wfGenerator_steinSol`, `wfGenerator_neg_steinSol`, and the concrete witness
  `steinSol_sign_errata_counterexample` (`K = 2`, `N = 1`, `p = (1/4, 1/4)`, `h(x) = x_0`,
  `u = (1)`) formally establish both the exact sign and the refutation of the printed sign.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_10831

/-! ### Multinomial lumping / aggregation -/

/-- Pushing a multinomial count vector forward by summing counts across fibers of a category map
`φ : ι → κ` yields the multinomial distribution with aggregated probability simplex `p.map φ`. -/
theorem map_multinomialMeasure_sum_fiber {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (φ : ι → κ) (n : ℕ) (p : StdSimplex ℝ≥0 ι) :
    (multinomialMeasure n p).map (fun c j ↦ ∑ i with φ i = j, c i) =
      multinomialMeasure n (p.map φ) := by
  classical
  let _ : MeasurableSpace ι := ⊤; let _ : MeasurableSpace κ := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  let P : Measure (Fin n → ι) := Measure.pi fun _ : Fin n ↦ categoricalMeasure p
  let Q : Measure (Fin n → κ) := Measure.pi fun _ : Fin n ↦ categoricalMeasure (p.map φ)
  have hP : P.map (fun ω i ↦ (Finset.univ.filter fun t : Fin n ↦ ω t = i).card) =
      multinomialMeasure n p := by
    simpa [P, Fintype.card_fin] using map_card_filter_pi_categoricalMeasure (J := Fin n) p
  have hQ : Q.map (fun ω j ↦ (Finset.univ.filter fun t : Fin n ↦ ω t = j).card) =
      multinomialMeasure n (p.map φ) := by
    have h := map_card_filter_pi_categoricalMeasure (J := Fin n) (p.map φ)
    rwa [Fintype.card_fin] at h
  have hPQ : P.map (fun (ω : Fin n → ι) (t : Fin n) ↦ φ (ω t)) = Q := by
    simpa [P, Q, map_categoricalMeasure] using Measure.pi_map_pi
      (μ := fun _ : Fin n ↦ categoricalMeasure p) (f := fun _ : Fin n ↦ φ)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
  have hfib (ω : Fin n → ι) :
      (fun j ↦ ∑ i with φ i = j, (Finset.univ.filter fun t : Fin n ↦ ω t = i).card) =
        fun j ↦ (Finset.univ.filter fun t : Fin n ↦ φ (ω t) = j).card := by
    ext j
    have hbi : (Finset.univ.filter fun t : Fin n ↦ φ (ω t) = j) =
        (Finset.univ.filter fun i : ι ↦ φ i = j).biUnion
          (fun i ↦ Finset.univ.filter fun t : Fin n ↦ ω t = i) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨ω t, h, rfl⟩, fun ⟨i, hi, hti⟩ ↦ hti ▸ hi⟩
    rw [hbi, Finset.card_biUnion]
    exact fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦
      hne (((Finset.mem_filter.mp ht₁).2).symm.trans (Finset.mem_filter.mp ht₂).2)
  rw [← hP, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hfun : (fun c j ↦ ∑ i with φ i = j, c i) ∘
      (fun (ω : Fin n → ι) (i : ι) ↦ (Finset.univ.filter fun t : Fin n ↦ ω t = i).card) =
      (fun (ω : Fin n → κ) (j : κ) ↦ (Finset.univ.filter fun t : Fin n ↦ ω t = j).card) ∘
      (fun (ω : Fin n → ι) (t : Fin n) ↦ φ (ω t)) := funext hfib
  rw [hfun, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hPQ, hQ]

/-- Change-of-variables expectation identity for multinomial category aggregation. -/
theorem integral_multinomialMeasure_sum_fiber {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (φ : ι → κ) (n : ℕ) (p : StdSimplex ℝ≥0 ι) (f : (κ → ℕ) → ℝ) :
    ∫ c, f (fun j ↦ ∑ i with φ i = j, c i) ∂multinomialMeasure n p =
      ∫ c, f c ∂multinomialMeasure n (p.map φ) := by
  rw [← map_multinomialMeasure_sum_fiber φ n p,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

/-! ### Alternating-sum telescoping bound for `discreteSmoothClass` -/

private lemma sum_finset_split_last {k : ℕ} (g : Finset (Fin (k + 1)) → ℝ) :
    ∑ S : Finset (Fin (k + 1)), g S =
      ∑ T : Finset (Fin k),
        (g (insert (Fin.last k) (T.map Fin.castSuccEmb)) + g (T.map Fin.castSuccEmb)) := by
  let last : Fin (k + 1) := Fin.last k
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S ↦ last ∈ S) g).symm
  have hbij (b : Bool) :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (k + 1)) ↦ (last ∈ S) ↔ b = true), g S =
        ∑ T : Finset (Fin k),
          g (if b then insert last (T.map Fin.castSuccEmb) else T.map Fin.castSuccEmb) := by
    refine Finset.sum_bij (fun S _ ↦ S.preimage Fin.castSucc (Fin.castSucc_injective _).injOn)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      ext r; by_cases hr : r = last
      · subst hr; exact (Finset.mem_filter.mp hS₁).2.trans (Finset.mem_filter.mp hS₂).2.symm
      · simpa [Fin.castSucc_castPred] using Finset.ext_iff.mp heq (r.castPred hr)
    · intro T _; cases b with
      | false =>
        exact ⟨T.map Fin.castSuccEmb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [last, Fin.castSucc_ne_last]⟩, by ext r; simp⟩
      | true =>
        exact ⟨insert last (T.map Fin.castSuccEmb), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp⟩, by ext r; simp [last, Fin.castSucc_ne_last]⟩
    · intro S hS; have h1 := (Finset.mem_filter.mp hS).2
      congr 1; ext r; cases b with
      | false =>
        simp only [Bool.false_eq_true, iff_false] at h1
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_map, Finset.mem_preimage,
          Fin.castSuccEmb_apply]
        refine ⟨fun hr ↦ ?_, fun ⟨a, ha, hr⟩ ↦ hr ▸ ha⟩
        have hne : r ≠ last := fun h ↦ h1 (h ▸ hr)
        exact ⟨r.castPred hne, by simpa using hr, Fin.castSucc_castPred r hne⟩
      | true =>
        simp only [iff_true] at h1
        simp only [↓reduceIte, Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
          Fin.castSuccEmb_apply]
        by_cases hr : r = last
        · subst hr; simp [h1]
        · refine ⟨fun h ↦ Or.inr ⟨r.castPred hr, by simpa using h, Fin.castSucc_castPred r hr⟩, ?_⟩
          rintro (h | ⟨a, ha, rfl⟩)
          · exact absurd h hr
          · exact ha
  have hmem := hbij true; have hnot := hbij false
  simp only [iff_true, ↓reduceIte] at hmem
  simp only [Bool.false_eq_true, iff_false, ↓reduceIte] at hnot
  rw [hpart, hmem, hnot, ← Finset.sum_add_distrib]

private lemma alternating_sum_succ {d k : ℕ} (α : Fin (k + 1) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) * f (x + ∑ r ∈ S, α r) =
      ∑ T : Finset (Fin k), (-1 : ℝ) ^ (k - T.card) *
        (f (x + α (Fin.last k) + ∑ r ∈ T, α r.castSucc) - f (x + ∑ r ∈ T, α r.castSucc)) := by
  rw [sum_finset_split_last]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hnot : Fin.last k ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  have hle : T.card ≤ k := (Finset.card_le_univ T).trans_eq (Fintype.card_fin k)
  have hc1 : (insert (Fin.last k) (T.map Fin.castSuccEmb)).card = T.card + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  have hc0 : (T.map Fin.castSuccEmb).card = T.card := Finset.card_map _
  have hs1 : k + 1 - (T.card + 1) = k - T.card := by omega
  have hs0 : k + 1 - T.card = (k - T.card) + 1 := by omega
  have hins : ∑ r ∈ insert (Fin.last k) (T.map Fin.castSuccEmb), α r =
      α (Fin.last k) + ∑ r ∈ T, α r.castSucc := by rw [Finset.sum_insert hnot, Finset.sum_map]; rfl
  have hmap : ∑ r ∈ T.map Fin.castSuccEmb, α r = ∑ r ∈ T, α r.castSucc := by
    rw [Finset.sum_map]; rfl
  rw [hc1, hc0, hs1, hs0, pow_succ, hins, hmap, ← add_assoc]; ring

private lemma multiFwdDiff_step_eq_sum {d : ℕ} (δ : ℝ) (f : (Fin d → ℝ) → ℝ) (i : Fin d)
    (x : Fin d → ℝ) (v : ℕ) :
    f (x + (v : ℝ) • (δ • Pi.single i 1)) - f x =
      ∑ m ∈ Finset.range v, stepFwdDiff δ i f (x + (m : ℝ) • (δ • Pi.single i 1)) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, ← ih, stepFwdDiff_def]
    have hstep : x + (v : ℝ) • (δ • Pi.single i 1) + δ • Pi.single i 1 =
        x + ((v + 1 : ℕ) : ℝ) • (δ • Pi.single i 1) := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [hstep]; ring

private lemma stepFwdDiff_mem_discreteSmoothClass {d j : ℕ} {δ C : ℝ} {h : (Fin d → ℝ) → ℝ}
    (hh : h ∈ discreteSmoothClass d δ (j + 1) C) (i : Fin d) :
    stepFwdDiff δ i h ∈ discreteSmoothClass d δ j (C * δ) := by
  rw [mem_discreteSmoothClass_iff] at hh ⊢
  intro a ha1 haj k
  have ha' : multiIdxOrder (a + Pi.single i 1) = multiIdxOrder a + 1 := by
    rw [multiIdxOrder_add, multiIdxOrder_single]
  have h1 := hh (a + Pi.single i 1) (by omega) (by omega) k
  rw [← multiFwdDiff_stepFwdDiff] at h1
  have hcomm : multiFwdDiff δ a (stepFwdDiff δ i h) = stepFwdDiff δ i (multiFwdDiff δ a h) := by
    rw [multiFwdDiff_stepFwdDiff, multiFwdDiff_add]
    congr 1; ext y; rw [multiFwdDiff_single, Function.iterate_one]
  rw [hcomm, ha', pow_succ] at *
  exact h1.trans_eq (by ring)

private lemma gridPoint_add_nat_smul {d : ℕ} (δ : ℝ) (k₀ : Fin d → ℤ) (i : Fin d) (m : ℕ) :
    gridPoint δ k₀ + (m : ℝ) • (δ • Pi.single i 1) =
      gridPoint δ (k₀ + (m : ℤ) • Pi.single i 1) := by
  classical
  ext l; by_cases hl : l = i
  · subst hl; simp [gridPoint_apply, mul_add, mul_comm]
  · simp [gridPoint_apply, hl]

private lemma abs_alternating_sum_le_of_discreteSmoothClass {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (j : ℕ), k ≤ j → ∀ {C : ℝ}, 0 ≤ C →
      ∀ {h : (Fin d → ℝ) → ℝ}, h ∈ discreteSmoothClass d δ j C →
      ∀ (x : Fin d → ℝ), x ∈ scaledGrid d δ →
      ∀ (idx : Fin k → Fin d) (v : Fin k → ℕ),
        |∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
          h (x + ∑ r ∈ S, (v r : ℝ) • (δ • Pi.single (idx r) 1))| ≤
          C * δ ^ k * ∏ r : Fin k, (v r : ℝ)
  | 0, hk, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, j, hj, C, hC, h, hh, x, hx, idx, v => by
    have hsplit := alternating_sum_succ (k := 0)
      (fun r : Fin 1 ↦ (v r : ℝ) • (δ • Pi.single (idx r) 1)) h x
    have h0 : ∑ S : Finset (Fin 1), (-1 : ℝ) ^ (1 - S.card) *
          h (x + ∑ r ∈ S, (v r : ℝ) • (δ • Pi.single (idx r) 1)) =
        h (x + (v 0 : ℝ) • (δ • Pi.single (idx 0) 1)) - h x := by
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S; simp [Finset.eq_empty_of_isEmpty]
      rw [huniv, Finset.sum_singleton] at hsplit
      simpa only [Finset.card_empty, Nat.sub_zero, pow_zero, one_mul, Finset.sum_empty, add_zero,
        Fin.last_zero] using hsplit
    rw [h0, multiFwdDiff_step_eq_sum, Fin.prod_univ_one]
    obtain ⟨k₀, rfl⟩ := mem_scaledGrid_iff.mp hx
    have hh' := mem_discreteSmoothClass_iff.mp hh
    have hstep_bound (m : ℕ) :
        |stepFwdDiff δ (idx 0) h (gridPoint δ k₀ + (m : ℝ) • (δ • Pi.single (idx 0) 1))| ≤
          C * δ := by
      rw [gridPoint_add_nat_smul]
      have hdiff := hh' (Pi.single (idx 0) 1) (by simp) (by simpa using hj)
        (k₀ + (m : ℤ) • Pi.single (idx 0) 1)
      simpa [multiIdxOrder_single, multiFwdDiff_single, Function.iterate_one, pow_one] using hdiff
    calc
      |∑ m ∈ Finset.range (v 0),
          stepFwdDiff δ (idx 0) h (gridPoint δ k₀ + (m : ℝ) • (δ • Pi.single (idx 0) 1))|
        ≤ ∑ m ∈ Finset.range (v 0),
            |stepFwdDiff δ (idx 0) h (gridPoint δ k₀ + (m : ℝ) • (δ • Pi.single (idx 0) 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range (v 0), (C * δ) := Finset.sum_le_sum fun m _ ↦ hstep_bound m
      _ = C * δ ^ 1 * (v 0 : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  | k + 2, _, j, hj, C, hC, h, hh, x, hx, idx, v => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hsplit := alternating_sum_succ (k := k + 1)
      (fun r : Fin (k + 2) ↦ (v r : ℝ) • (δ • Pi.single (idx r) 1)) h x
    change |∑ S : Finset (Fin (k + 2)), (-1 : ℝ) ^ ((k + 1) + 1 - S.card) *
        h (x + ∑ r ∈ S, (v r : ℝ) • (δ • Pi.single (idx r) 1))| ≤ _
    rw [hsplit]
    have htele (T : Finset (Fin (k + 1))) :
        h (x + (v (Fin.last (k + 1)) : ℝ) • (δ • Pi.single (idx (Fin.last (k + 1))) 1) +
            ∑ r ∈ T, (v r.castSucc : ℝ) • (δ • Pi.single (idx r.castSucc) 1)) -
          h (x + ∑ r ∈ T, (v r.castSucc : ℝ) • (δ • Pi.single (idx r.castSucc) 1)) =
        ∑ m ∈ Finset.range (v (Fin.last (k + 1))), stepFwdDiff δ (idx (Fin.last (k + 1))) h
          ((x + (m : ℝ) • (δ • Pi.single (idx (Fin.last (k + 1))) 1)) +
            ∑ r ∈ T, (v r.castSucc : ℝ) • (δ • Pi.single (idx r.castSucc) 1)) := by
      have harg : x + (v (Fin.last (k + 1)) : ℝ) • (δ • Pi.single (idx (Fin.last (k + 1))) 1) +
            ∑ r ∈ T, (v r.castSucc : ℝ) • (δ • Pi.single (idx r.castSucc) 1) =
          (x + ∑ r ∈ T, (v r.castSucc : ℝ) • (δ • Pi.single (idx r.castSucc) 1)) +
            (v (Fin.last (k + 1)) : ℝ) • (δ • Pi.single (idx (Fin.last (k + 1))) 1) := by abel
      rw [harg, multiFwdDiff_step_eq_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by congr 1; abel
    simp_rw [htele, Finset.mul_sum]; rw [Finset.sum_comm]
    let last : Fin (k + 2) := Fin.last (k + 1)
    have hh' : stepFwdDiff δ (idx last) h ∈ discreteSmoothClass d δ j' (C * δ) :=
      stepFwdDiff_mem_discreteSmoothClass hh (idx last)
    obtain ⟨k₀, rfl⟩ := mem_scaledGrid_iff.mp hx
    have hgrid_shift (m : ℕ) :
        gridPoint δ k₀ + (m : ℝ) • (δ • Pi.single (idx last) 1) ∈ scaledGrid d δ := by
      rw [gridPoint_add_nat_smul]; exact gridPoint_mem_scaledGrid δ _
    calc
      |∑ m ∈ Finset.range (v last), ∑ T : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - T.card) *
          stepFwdDiff δ (idx last) h ((gridPoint δ k₀ + (m : ℝ) • (δ • Pi.single (idx last) 1)) +
            ∑ r ∈ T, (v r.castSucc : ℝ) • (δ • Pi.single (idx r.castSucc) 1))|
        ≤ ∑ m ∈ Finset.range (v last), |∑ T : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - T.card) *
            stepFwdDiff δ (idx last) h ((gridPoint δ k₀ + (m : ℝ) • (δ • Pi.single (idx last) 1)) +
              ∑ r ∈ T, (v r.castSucc : ℝ) • (δ • Pi.single (idx r.castSucc) 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range (v last),
            (C * δ) * δ ^ (k + 1) * ∏ r : Fin (k + 1), (v r.castSucc : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ abs_alternating_sum_le_of_discreteSmoothClass hδ (k + 1)
            (by omega) j' (by omega) (mul_nonneg hC hδ) hh' _ (hgrid_shift m)
            (fun r ↦ idx r.castSucc) (fun r ↦ v r.castSucc)
      _ = C * δ ^ (k + 2) * ∏ r : Fin (k + 2), (v r : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Fin.prod_univ_castSucc (fun r : Fin (k + 2) ↦ (v r : ℝ)), pow_succ (a := δ) (k + 1)]
          ring

private lemma multiFwdDiff_eq_alternating_sum {d : ℕ} (δ : ℝ) (f : (Fin d → ℝ) → ℝ) :
    ∀ (k : ℕ) (idx : Fin k → Fin d) (x : Fin d → ℝ),
      multiFwdDiff δ (∑ r : Fin k, Pi.single (idx r) 1) f x =
        ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
          f (x + ∑ r ∈ S, δ • Pi.single (idx r) 1)
  | 0, idx, x => by
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp [Finset.eq_empty_of_isEmpty]
    rw [huniv, Finset.sum_singleton]; simp
  | k + 1, idx, x => by
    have hidx_sum : ∑ r : Fin (k + 1), Pi.single (M := fun _ ↦ ℕ) (idx r) 1 =
        (∑ r : Fin k, Pi.single (M := fun _ ↦ ℕ) (idx r.castSucc) 1) +
          Pi.single (idx (Fin.last k)) 1 :=
      Fin.sum_univ_castSucc _
    have hsplit := alternating_sum_succ (fun r : Fin (k + 1) ↦ δ • Pi.single (idx r) 1) f x
    rw [hidx_sum, ← multiFwdDiff_stepFwdDiff, stepFwdDiff_def,
      multiFwdDiff_eq_alternating_sum δ f k (fun r ↦ idx r.castSucc)
        (x + δ • Pi.single (idx (Fin.last k)) 1),
      multiFwdDiff_eq_alternating_sum δ f k (fun r ↦ idx r.castSucc) x, hsplit,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun T _ ↦ by ring

private lemma exists_idx_of_multiIdxOrder {d : ℕ} :
    ∀ (k : ℕ) (a : Fin d → ℕ), multiIdxOrder a = k →
      ∃ idx : Fin k → Fin d, a = ∑ r : Fin k, Pi.single (idx r) 1
  | 0, a, ha => by
    obtain rfl : a = 0 := multiIdxOrder_eq_zero_iff.mp ha
    exact ⟨Fin.elim0, by simp⟩
  | k + 1, a, ha => by
    obtain ⟨i, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
    obtain ⟨idx', hidx'⟩ := exists_idx_of_multiIdxOrder k a' ha'_ord
    refine ⟨Fin.snoc idx' i, ?_⟩
    rw [Fin.sum_univ_castSucc, ha_eq, hidx']; simp

/-! ### Genealogical tag-count coupling for the Wright--Fisher chain -/

/-- One-step offspring probability vector on `Fin (K + k)` for the genealogical tag-count chain:
the first `K` coordinates track untagged individuals of allele `m` (with parent inheritance plus
parent-independent mutation `p m`), and the last `k` coordinates track `k` tagged lineages (with
parent inheritance only, no incoming mutation). -/
def coupledOffspringProb {K k : ℕ} (N : ℕ) (p : Fin K → ℝ) (c : Fin (K + k) → ℕ)
    (a : Fin (K + k)) : ℝ :=
  Fin.addCases
    (fun m : Fin K ↦ ((c (Fin.castAdd k m) : ℝ) / (N : ℝ)) * (1 - mutTotal p) + p m)
    (fun r : Fin k ↦ ((c (Fin.natAdd K r) : ℝ) / (N : ℝ)) * (1 - mutTotal p)) a

/-- Definitional equality for `coupledOffspringProb`. -/
theorem coupledOffspringProb_def {K k : ℕ} (N : ℕ) (p : Fin K → ℝ) (c : Fin (K + k) → ℕ)
    (a : Fin (K + k)) :
    coupledOffspringProb N p c a =
      Fin.addCases
        (fun m : Fin K ↦ ((c (Fin.castAdd k m) : ℝ) / (N : ℝ)) * (1 - mutTotal p) + p m)
        (fun r : Fin k ↦ ((c (Fin.natAdd K r) : ℝ) / (N : ℝ)) * (1 - mutTotal p)) a := by rfl
/-- Evaluation of `coupledOffspringProb` on an untagged allele category `Fin.castAdd k m`. -/
@[simp, grind =]
theorem coupledOffspringProb_castAdd {K k : ℕ} (N : ℕ) (p : Fin K → ℝ) (c : Fin (K + k) → ℕ)
    (m : Fin K) :
    coupledOffspringProb N p c (Fin.castAdd k m) =
      ((c (Fin.castAdd k m) : ℝ) / (N : ℝ)) * (1 - mutTotal p) + p m := by
  simp [coupledOffspringProb_def]
/-- Evaluation of `coupledOffspringProb` on a tagged lineage category `Fin.natAdd K r`. -/
@[simp, grind =]
theorem coupledOffspringProb_natAdd {K k : ℕ} (N : ℕ) (p : Fin K → ℝ) (c : Fin (K + k) → ℕ)
    (r : Fin k) :
    coupledOffspringProb N p c (Fin.natAdd K r) =
      ((c (Fin.natAdd K r) : ℝ) / (N : ℝ)) * (1 - mutTotal p) := by
  simp [coupledOffspringProb_def]

private lemma coupledOffspringProb_nonneg {K k : ℕ} (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (c : Fin (K + k) → ℕ) (a : Fin (K + k)) :
    0 ≤ coupledOffspringProb N p c a := by
  refine Fin.addCases (fun m ↦ ?_) (fun r ↦ ?_) a
  · rw [coupledOffspringProb_castAdd]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp_sum)) (hp_nonneg m)
  · rw [coupledOffspringProb_natAdd]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hp_sum)

private lemma sum_coupledOffspringProb {K k N : ℕ} (hN : 0 < N) (p : Fin K → ℝ)
    {c : Fin (K + k) → ℕ} (hc : ∑ a : Fin (K + k), c a = N) :
    ∑ a : Fin (K + k), coupledOffspringProb N p c a = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Fin.sum_univ_add]
  simp only [coupledOffspringProb_castAdd, coupledOffspringProb_natAdd, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_div]
  have hcast : ((∑ m : Fin K, (c (Fin.castAdd k m) : ℝ)) +
      ∑ r : Fin k, (c (Fin.natAdd K r) : ℝ)) = (N : ℝ) := by
    have hnat := hc; rw [Fin.sum_univ_add] at hnat; exact_mod_cast hnat
  calc
    (∑ m : Fin K, (c (Fin.castAdd k m) : ℝ)) / (N : ℝ) * (1 - mutTotal p) + (∑ m : Fin K, p m) +
        (∑ r : Fin k, (c (Fin.natAdd K r) : ℝ)) / (N : ℝ) * (1 - mutTotal p)
      = (((∑ m : Fin K, (c (Fin.castAdd k m) : ℝ)) +
          ∑ r : Fin k, (c (Fin.natAdd K r) : ℝ)) / (N : ℝ)) * (1 - mutTotal p) + mutTotal p := by
        rw [mutTotal_def]; ring
    _ = 1 := by rw [hcast, div_self hNne]; ring

/-- Canonical `StdSimplex ℝ≥0 (Fin (K + k))` for one-step transitions of the genealogical
tag-count chain (totalized outside the `∑ a, c a = N` simplex by falling back to `N • e_0`). -/
def coupledOffspringSimplex {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (c : Fin (K + k) → ℕ) :
    StdSimplex ℝ≥0 (Fin (K + k)) :=
  let c' : Fin (K + k) → ℕ :=
    if ∑ a : Fin (K + k), c a = N then c else Pi.single (Fin.castAdd k ⟨0, by omega⟩) N
  have hc' : ∑ a : Fin (K + k), c' a = N := by
    by_cases h : ∑ a : Fin (K + k), c a = N <;> simp [c', h]
  { weights := Finsupp.equivFunOnFinite.symm fun a ↦
      Real.toNNReal (coupledOffspringProb N p c' a)
    nonneg := fun _ ↦ bot_le
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      apply NNReal.coe_injective; rw [NNReal.coe_sum, NNReal.coe_one]
      rw [Finset.sum_congr rfl fun a _ ↦ by
        change (Real.toNNReal (coupledOffspringProb N p c' a) : ℝ) = coupledOffspringProb N p c' a
        exact Real.coe_toNNReal _ (coupledOffspringProb_nonneg N hp_nonneg hp_sum c' a)]
      exact sum_coupledOffspringProb hN p hc' }
/-- Definitional equality for the weights of `coupledOffspringSimplex`. -/
theorem coupledOffspringSimplex_weights_def {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (c : Fin (K + k) → ℕ) (a : Fin (K + k)) :
    (coupledOffspringSimplex hK hN hp_nonneg hp_sum c).weights a =
      Real.toNNReal (coupledOffspringProb N p
        (if ∑ b : Fin (K + k), c b = N then c else Pi.single (Fin.castAdd k ⟨0, by omega⟩) N) a) :=
  by rfl
/-- On count vectors summing to `N`, the real weights of `coupledOffspringSimplex` equal
`coupledOffspringProb`. -/
@[simp, grind =]
theorem coupledOffspringSimplex_weights_of_sum {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    {c : Fin (K + k) → ℕ} (hc : ∑ b : Fin (K + k), c b = N) (a : Fin (K + k)) :
    ((coupledOffspringSimplex hK hN hp_nonneg hp_sum c).weights a : ℝ) =
      coupledOffspringProb N p c a := by
  rw [coupledOffspringSimplex_weights_def, ite_eq_left hc,
    Real.coe_toNNReal _ (coupledOffspringProb_nonneg N hp_nonneg hp_sum c a)]

/-- Iterated `t`-step expectation operator of the genealogical tag-count multinomial chain on
`Fin (K + k) → ℕ`. -/
def coupledIterExp {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) :
    ℕ → ((Fin (K + k) → ℕ) → ℝ) → (Fin (K + k) → ℕ) → ℝ
  | 0, g, c => g c
  | t + 1, g, c =>
    ∫ c', coupledIterExp hK hN hp_nonneg hp_sum t g c'
      ∂multinomialMeasure N (coupledOffspringSimplex hK hN hp_nonneg hp_sum c)
/-- Base case `t = 0` for `coupledIterExp`. -/
@[simp, grind =]
theorem coupledIterExp_zero {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (g : (Fin (K + k) → ℕ) → ℝ)
    (c : Fin (K + k) → ℕ) :
    coupledIterExp hK hN hp_nonneg hp_sum 0 g c = g c := by rfl
/-- One-step recursion for `coupledIterExp`. -/
theorem coupledIterExp_succ {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (t : ℕ) (g : (Fin (K + k) → ℕ) → ℝ)
    (c : Fin (K + k) → ℕ) :
    coupledIterExp hK hN hp_nonneg hp_sum (t + 1) g c =
      ∫ c', coupledIterExp hK hN hp_nonneg hp_sum t g c'
        ∂multinomialMeasure N (coupledOffspringSimplex hK hN hp_nonneg hp_sum c) := by rfl

private lemma ae_sum_eq_multinomial {ι : Type*} [Fintype ι] (N : ℕ) (q : StdSimplex ℝ≥0 ι) :
    ∀ᵐ c' ∂multinomialMeasure N q, ∑ a : ι, c' a = N := by
  let _ := isProbabilityMeasure_multinomialMeasure N q; rw [ae_iff]
  change multinomialMeasure N q {c' | ∑ a, c' a = N}ᶜ = 0
  rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]; exact multinomialMeasure_sum_eq N q

private lemma coupledIterExp_linear_sum {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (g : ι → (Fin (K + k) → ℕ) → ℝ) :
    ∀ (t : ℕ) (c : Fin (K + k) → ℕ),
      coupledIterExp hK hN hp_nonneg hp_sum t (fun x ↦ ∑ i ∈ s, w i * g i x) c =
        ∑ i ∈ s, w i * coupledIterExp hK hN hp_nonneg hp_sum t (g i) c
  | 0, _ => rfl
  | t + 1, c => by
    rw [coupledIterExp_succ]; simp_rw [coupledIterExp_linear_sum hK hN hp_nonneg hp_sum s w g t]
    rw [integral_finsetSum s fun _ _ ↦ integrable_multinomialMeasure _ _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, coupledIterExp_succ]

private lemma coupledIterExp_mono_of_sum {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) {g₁ g₂ : (Fin (K + k) → ℕ) → ℝ}
    (hle : ∀ c, ∑ a, c a = N → g₁ c ≤ g₂ c) :
    ∀ (t : ℕ) (c : Fin (K + k) → ℕ), ∑ a, c a = N →
      coupledIterExp hK hN hp_nonneg hp_sum t g₁ c ≤
        coupledIterExp hK hN hp_nonneg hp_sum t g₂ c
  | 0, c, hc => hle c hc
  | t + 1, c, _ => by
    rw [coupledIterExp_succ, coupledIterExp_succ]
    refine integral_mono_ae (integrable_multinomialMeasure _ _ _)
      (integrable_multinomialMeasure _ _ _) ?_
    filter_upwards [ae_sum_eq_multinomial N _] with c' hc'
    exact coupledIterExp_mono_of_sum hK hN hp_nonneg hp_sum hle t c' hc'

private lemma abs_coupledIterExp_le {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (g : (Fin (K + k) → ℕ) → ℝ) :
    ∀ (t : ℕ) (c : Fin (K + k) → ℕ),
      |coupledIterExp hK hN hp_nonneg hp_sum t g c| ≤
        coupledIterExp hK hN hp_nonneg hp_sum t (fun x ↦ |g x|) c
  | 0, _ => le_rfl
  | t + 1, c => by
    rw [coupledIterExp_succ, coupledIterExp_succ]
    exact abs_integral_le_integral_abs.trans <| integral_mono (integrable_multinomialMeasure _ _ _)
      (integrable_multinomialMeasure _ _ _) fun c' ↦ abs_coupledIterExp_le hK hN hp_nonneg hp_sum g
      t c'

private lemma coupledIterExp_const_mul {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (α : ℝ) (g : (Fin (K + k) → ℕ) → ℝ) :
    ∀ (t : ℕ) (c : Fin (K + k) → ℕ),
      coupledIterExp hK hN hp_nonneg hp_sum t (fun x ↦ α * g x) c =
        α * coupledIterExp hK hN hp_nonneg hp_sum t g c
  | 0, _ => rfl
  | t + 1, c => by
    rw [coupledIterExp_succ, coupledIterExp_succ]
    simp_rw [coupledIterExp_const_mul hK hN hp_nonneg hp_sum α g t, integral_const_mul]

/-- Category lumping map `φ_S : Fin (K + k) → Fin K` assigning untagged allele `m` to `m`,
tagged lineage `r ∈ S` to `idx r`, and tagged lineage `r ∉ S` to the remainder allele `K - 1`. -/
def coupledCatMap {K k : ℕ} (hK : 1 ≤ K) (idx : Fin k → Fin (K - 1)) (S : Finset (Fin k)) :
    Fin (K + k) → Fin K :=
  Fin.addCases id fun r ↦ if r ∈ S then ⟨(idx r).1, by omega⟩ else ⟨K - 1, by omega⟩
/-- Definitional equality for `coupledCatMap`. -/
theorem coupledCatMap_def {K k : ℕ} (hK : 1 ≤ K) (idx : Fin k → Fin (K - 1)) (S : Finset (Fin k)) :
    coupledCatMap hK idx S =
      Fin.addCases id fun r ↦ if r ∈ S then ⟨(idx r).1, by omega⟩ else ⟨K - 1, by omega⟩ := by rfl

/-- Lumped $K$-allele count vector obtained by aggregating counts along `coupledCatMap`. -/
def coupledLump {K k : ℕ} (hK : 1 ≤ K) (idx : Fin k → Fin (K - 1)) (S : Finset (Fin k))
    (c : Fin (K + k) → ℕ) (m : Fin K) : ℕ :=
  ∑ a with coupledCatMap hK idx S a = m, c a
/-- Definitional equality for `coupledLump`. -/
theorem coupledLump_def {K k : ℕ} (hK : 1 ≤ K) (idx : Fin k → Fin (K - 1)) (S : Finset (Fin k))
    (c : Fin (K + k) → ℕ) (m : Fin K) :
    coupledLump hK idx S c m = ∑ a with coupledCatMap hK idx S a = m, c a := by rfl

private lemma sum_coupledLump {K k : ℕ} (hK : 1 ≤ K) (idx : Fin k → Fin (K - 1))
    (S : Finset (Fin k)) (c : Fin (K + k) → ℕ) :
    ∑ m : Fin K, coupledLump hK idx S c m = ∑ a : Fin (K + k), c a := by
  simp only [coupledLump_def]
  rw [← Finset.sum_fiberwise_of_maps_to (g := coupledCatMap hK idx S)
    (fun _ _ ↦ Finset.mem_univ _)]

private lemma coupledLump_castSucc {K k : ℕ} (hK : 1 ≤ K) (idx : Fin k → Fin (K - 1))
    (S : Finset (Fin k)) (c : Fin (K + k) → ℕ) (i : Fin (K - 1)) :
    coupledLump hK idx S c ⟨i.1, by omega⟩ =
      c (Fin.castAdd k ⟨i.1, by omega⟩) +
        ∑ r ∈ S, if idx r = i then c (Fin.natAdd K r) else 0 := by
  rw [coupledLump_def, Finset.sum_filter, Fin.sum_univ_add]
  have h1 : (∑ m : Fin K, if coupledCatMap hK idx S (Fin.castAdd k m) = ⟨i.1, by omega⟩
      then c (Fin.castAdd k m) else 0) = c (Fin.castAdd k ⟨i.1, by omega⟩) := by
    simp [coupledCatMap_def]
  have h2 : (∑ r : Fin k, if coupledCatMap hK idx S (Fin.natAdd K r) = ⟨i.1, by omega⟩
      then c (Fin.natAdd K r) else 0) =
      ∑ r ∈ S, if idx r = i then c (Fin.natAdd K r) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, coupledCatMap_def, Fin.addCases_right]
    by_cases hr : r ∈ S
    · simp [hr, Fin.ext_iff]
    · simp only [hr, ↓reduceIte, false_and, iff_false]
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  rw [h1, h2]

private lemma countsToSimplex_coupledLump {K k N : ℕ} (hK : 1 ≤ K) (idx : Fin k → Fin (K - 1))
    (S : Finset (Fin k)) (c : Fin (K + k) → ℕ) :
    countsToSimplex K N (coupledLump hK idx S c) =
      countsToSimplex K N (coupledLump hK idx ∅ c) +
        ∑ r ∈ S, (c (Fin.natAdd K r) : ℝ) • ((1 / (N : ℝ)) • Pi.single (idx r) 1) := by
  ext i; classical
  simp only [countsToSimplex_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, coupledLump_castSucc, Finset.sum_empty, add_zero, Nat.cast_add, Nat.cast_sum,
    add_div, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hri : idx r = i
  · subst hri; simp [div_eq_inv_mul, mul_comm]
  · simp [hri, Ne.symm hri]

private lemma map_coupledOffspringSimplex {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (idx : Fin k → Fin (K - 1))
    (S : Finset (Fin k)) {c : Fin (K + k) → ℕ} (hc : ∑ a : Fin (K + k), c a = N) :
    (coupledOffspringSimplex hK hN hp_nonneg hp_sum c).map (coupledCatMap hK idx S) =
      wfOffspringSimplex hK hp_nonneg hp_sum (countsToSimplex K N (coupledLump hK idx S c)) := by
  have hlump_sum : ∑ m : Fin K, coupledLump hK idx S c m = N := by rw [sum_coupledLump, hc]
  have hu_grid : countsToSimplex K N (coupledLump hK idx S c) ∈ wfSimplexGrid K N :=
    countsToSimplex_mem_wfSimplexGrid hK hN hlump_sum
  have hu_simp := (mem_wfSimplexGrid_iff.mp hu_grid).1
  apply Convexity.StdSimplex.ext; ext m
  rw [Convexity.StdSimplex.weights_map_apply, NNReal.coe_sum,
    wfOffspringSimplex_weights_of_mem hK hp_nonneg hp_sum hu_simp m, wfOffspringProb_apply]
  have hfull_eq : wfFullCoord (countsToSimplex K N (coupledLump hK idx S c)) m =
      (coupledLump hK idx S c m : ℝ) / (N : ℝ) := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsimp_eq : simplexToCounts K N (countsToSimplex K N (coupledLump hK idx S c)) =
        coupledLump hK idx S c :=
      ((countsToSimplex_eq_iff hK hN hlump_sum hu_grid).mp rfl).symm
    have hcast := cast_simplexToCounts_of_mem hN hu_grid m
    rw [hsimp_eq] at hcast; rw [hcast]; field_simp [hNne]
  rw [hfull_eq, coupledLump_def, Nat.cast_sum, Finset.sum_div, Finset.sum_mul,
    Finset.sum_congr rfl fun a _ ↦
      coupledOffspringSimplex_weights_of_sum hK hN hp_nonneg hp_sum hc a,
    Finset.sum_filter, Fin.sum_univ_add, Finset.sum_filter]
  have hcast_part : (∑ m' : Fin K, if coupledCatMap hK idx S (Fin.castAdd k m') = m then
      coupledOffspringProb N p c (Fin.castAdd k m') else 0) =
      ((c (Fin.castAdd k m) : ℝ) / (N : ℝ)) * (1 - mutTotal p) + p m := by
    simp [coupledCatMap_def, coupledOffspringProb_castAdd]
  have hnat_part : (∑ r : Fin k, if coupledCatMap hK idx S (Fin.natAdd K r) = m then
      coupledOffspringProb N p c (Fin.natAdd K r) else 0) =
      ∑ r : Fin k, if coupledCatMap hK idx S (Fin.natAdd K r) = m then
        ((c (Fin.natAdd K r) : ℝ) / (N : ℝ)) * (1 - mutTotal p) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by simp [coupledOffspringProb_natAdd]
  have hrhs_split : (∑ a : Fin (K + k), if coupledCatMap hK idx S a = m then
      (c a : ℝ) / (N : ℝ) * (1 - mutTotal p) else 0) =
      ((c (Fin.castAdd k m) : ℝ) / (N : ℝ)) * (1 - mutTotal p) +
        ∑ r : Fin k, if coupledCatMap hK idx S (Fin.natAdd K r) = m then
          ((c (Fin.natAdd K r) : ℝ) / (N : ℝ)) * (1 - mutTotal p) else 0 := by
    rw [Fin.sum_univ_add]; congr 1; simp [coupledCatMap_def]
  rw [hcast_part, hnat_part, hrhs_split]; ring

/-- **Marginal preservation of the genealogical coupling**: for any tag subset `S`, the `t`-step
coupled expectation of `h` evaluated on the `S`-lumped simplex frequency equals the `t`-step
Wright--Fisher expectation `wfStepIterExp` started from the `S`-lumped initial configuration. -/
theorem coupledIterExp_lump {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (idx : Fin k → Fin (K - 1))
    (S : Finset (Fin k)) (h : (Fin (K - 1) → ℝ) → ℝ) :
    ∀ (t : ℕ) {c : Fin (K + k) → ℕ}, ∑ a : Fin (K + k), c a = N →
      coupledIterExp hK hN hp_nonneg hp_sum t
          (fun c' ↦ h (countsToSimplex K N (coupledLump hK idx S c'))) c =
        wfStepIterExp hK hN hp_nonneg hp_sum t h (countsToSimplex K N (coupledLump hK idx S c))
  | 0, c, hc => by
    have hu : countsToSimplex K N (coupledLump hK idx S c) ∈ wfSimplexGrid K N :=
      countsToSimplex_mem_wfSimplexGrid hK hN (by rw [sum_coupledLump, hc])
    rw [coupledIterExp_zero, wfStepIterExp_zero hK hN hp_nonneg hp_sum h hu]
  | t + 1, c, hc => by
    have hu : countsToSimplex K N (coupledLump hK idx S c) ∈ wfSimplexGrid K N :=
      countsToSimplex_mem_wfSimplexGrid hK hN (by rw [sum_coupledLump, hc])
    rw [coupledIterExp_succ, wfStepIterExp_succ hK hN hp_nonneg hp_sum t h hu, integral_wfStepLaw]
    let q := coupledOffspringSimplex hK hN hp_nonneg hp_sum c
    have hae : ∫ c', coupledIterExp hK hN hp_nonneg hp_sum t
          (fun x ↦ h (countsToSimplex K N (coupledLump hK idx S x))) c' ∂multinomialMeasure N q =
        ∫ c', wfStepIterExp hK hN hp_nonneg hp_sum t h
          (countsToSimplex K N (coupledLump hK idx S c')) ∂multinomialMeasure N q := by
      refine integral_congr_ae ?_
      filter_upwards [ae_sum_eq_multinomial N q] with c' hc'
      exact coupledIterExp_lump hK hN hp_nonneg hp_sum idx S h t hc'
    rw [hae]
    have hfib := integral_multinomialMeasure_sum_fiber (coupledCatMap hK idx S) N q
      (fun y ↦ wfStepIterExp hK hN hp_nonneg hp_sum t h (countsToSimplex K N y))
    rwa [map_coupledOffspringSimplex hK hN hp_nonneg hp_sum idx S hc] at hfib

/-- **Tag-product contraction**: the `t`-step coupled expectation of the product of the `k` tagged
lineage counts contracts geometrically by `(1 - Σ) ^ (k * t)`. -/
theorem coupledIterExp_prod_tags_le {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) :
    ∀ (t : ℕ) {c : Fin (K + k) → ℕ}, ∑ a : Fin (K + k), c a = N →
      coupledIterExp hK hN hp_nonneg hp_sum t (fun c' ↦ ∏ r : Fin k, (c' (Fin.natAdd K r) : ℝ)) c ≤
        (1 - mutTotal p) ^ (k * t) * ∏ r : Fin k, (c (Fin.natAdd K r) : ℝ)
  | 0, _, _ => by simp
  | t + 1, c, hc => by
    rw [coupledIterExp_succ]
    let q := coupledOffspringSimplex hK hN hp_nonneg hp_sum c
    have hstep : ∫ c', coupledIterExp hK hN hp_nonneg hp_sum t
          (fun x ↦ ∏ r : Fin k, (x (Fin.natAdd K r) : ℝ)) c' ∂multinomialMeasure N q ≤
        (1 - mutTotal p) ^ (k * t) *
          ∫ c', (∏ r : Fin k, (c' (Fin.natAdd K r) : ℝ)) ∂multinomialMeasure N q := by
      rw [← integral_const_mul]
      refine integral_mono_ae (integrable_multinomialMeasure _ N q)
        (integrable_multinomialMeasure _ N q) ?_
      filter_upwards [ae_sum_eq_multinomial N q] with c' hc'
      exact coupledIterExp_prod_tags_le hK hN hp_nonneg hp_sum t hc'
    have hinj : Function.Injective (Fin.natAdd K : Fin k → Fin (K + k)) := fun _ _ hr ↦
      Fin.ext (by have := congrArg Fin.val hr; dsimp at this; omega)
    have hmom := integral_prod_distinct_multinomialMeasure_le N q (Fin.natAdd K) hinj
    have hprod_w : (N : ℝ) ^ k * ∏ r : Fin k, (q.weights (Fin.natAdd K r) : ℝ) =
        (1 - mutTotal p) ^ k * ∏ r : Fin k, (c (Fin.natAdd K r) : ℝ) := by
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp only [q, coupledOffspringSimplex_weights_of_sum hK hN hp_nonneg hp_sum hc,
        coupledOffspringProb_natAdd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_div_distrib]
      field_simp [hNne]
    calc
      ∫ c', coupledIterExp hK hN hp_nonneg hp_sum t
          (fun x ↦ ∏ r : Fin k, (x (Fin.natAdd K r) : ℝ)) c' ∂multinomialMeasure N q
        ≤ (1 - mutTotal p) ^ (k * t) *
            ∫ c', (∏ r : Fin k, (c' (Fin.natAdd K r) : ℝ)) ∂multinomialMeasure N q := hstep
      _ ≤ (1 - mutTotal p) ^ (k * t) *
            ((N : ℝ) ^ k * ∏ r : Fin k, (q.weights (Fin.natAdd K r) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmom (pow_nonneg (sub_nonneg.mpr hp_sum) _)
      _ = (1 - mutTotal p) ^ (k * (t + 1)) * ∏ r : Fin k, (c (Fin.natAdd K r) : ℝ) := by
          rw [hprod_w, Nat.mul_succ, pow_add]; ring

private lemma sum_fin_split_counts {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℕ) :
    ∑ m : Fin K, f m = (∑ i : Fin (K - 1), f ⟨i.1, by omega⟩) + f ⟨K - 1, by omega⟩ := by
  let e : Fin ((K - 1) + 1) ≃ Fin K := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]; rfl

private lemma exists_coupled_init_counts {K k N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {a : Fin (K - 1) → ℕ} {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N)
    (hua : (u + fun j ↦ (1 / (N : ℝ)) * (a j : ℝ)) ∈ wfSimplexGrid K N)
    (idx : Fin k → Fin (K - 1)) (hidx : a = ∑ r : Fin k, Pi.single (idx r) 1) :
    ∃ c₀ : Fin (K + k) → ℕ,
      (∑ b : Fin (K + k), c₀ b = N) ∧
      (∀ r : Fin k, c₀ (Fin.natAdd K r) = 1) ∧
      (∀ S : Finset (Fin k),
        countsToSimplex K N (coupledLump hK idx S c₀) =
          u + ∑ r ∈ S, (1 / (N : ℝ)) • Pi.single (idx r) 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hu_sum := sum_simplexToCounts_of_mem hK hN hu
  have hua_simp := mem_closedSimplex_iff.mp (mem_wfSimplexGrid_iff.mp hua).1
  have hk_le : k ≤ simplexToCounts K N u ⟨K - 1, by omega⟩ := by
    have hsum_cast : (∑ i : Fin (K - 1), (simplexToCounts K N u ⟨i.1, by omega⟩ : ℝ)) +
        (k : ℝ) ≤ (N : ℝ) := by
      have ha_ord : ∑ i : Fin (K - 1), (a i : ℝ) = (k : ℝ) := by
        have hnat : ∑ i : Fin (K - 1), a i = k := by
          rw [hidx]; simp_rw [Finset.sum_apply]; rw [Finset.sum_comm]; simp
        exact_mod_cast hnat
      have h1 : ∑ i : Fin (K - 1), (u i + (1 / (N : ℝ)) * (a i : ℝ)) ≤ 1 := hua_simp.2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha_ord] at h1
      have h2 : ∑ i : Fin (K - 1), (simplexToCounts K N u ⟨i.1, by omega⟩ : ℝ) =
          (N : ℝ) * ∑ i : Fin (K - 1), u i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [cast_simplexToCounts_of_mem hN hu, wfFullCoord_castSucc]
      rw [h2]
      have hmul := mul_le_mul_of_nonneg_left h1 hNpos.le
      have hrew : (N : ℝ) * ((∑ i : Fin (K - 1), u i) + 1 / (N : ℝ) * (k : ℝ)) =
          (N : ℝ) * (∑ i : Fin (K - 1), u i) + (k : ℝ) := by field_simp [hNne]
      linarith
    have hnat_sum := sum_fin_split_counts hK (simplexToCounts K N u)
    rw [hu_sum] at hnat_sum
    have hnat_le : (∑ i : Fin (K - 1), simplexToCounts K N u ⟨i.1, by omega⟩) + k ≤ N := by
      exact_mod_cast hsum_cast
    omega
  let c₀ : Fin (K + k) → ℕ := Fin.addCases
    (fun m : Fin K ↦ if m.1 < K - 1 then simplexToCounts K N u m
      else simplexToCounts K N u ⟨K - 1, by omega⟩ - k)
    (fun _ : Fin k ↦ 1)
  refine ⟨c₀, ?_, fun r ↦ by simp [c₀], fun S ↦ ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [c₀, Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    rw [sum_fin_split_counts hK]
    have h1 : ∑ i : Fin (K - 1), (if i.1 < K - 1 then simplexToCounts K N u ⟨i.1, by omega⟩
        else simplexToCounts K N u ⟨K - 1, by omega⟩ - k) =
        ∑ i : Fin (K - 1), simplexToCounts K N u ⟨i.1, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.2
    have h2 : (if K - 1 < K - 1 then simplexToCounts K N u ⟨K - 1, by omega⟩
        else simplexToCounts K N u ⟨K - 1, by omega⟩ - k) =
        simplexToCounts K N u ⟨K - 1, by omega⟩ - k := ite_eq_right (Nat.lt_irrefl _)
    have hsplit_u := sum_fin_split_counts hK (simplexToCounts K N u)
    rw [h1, h2]; rw [hu_sum] at hsplit_u; omega
  · rw [countsToSimplex_coupledLump hK idx S c₀]
    have hbase : countsToSimplex K N (coupledLump hK idx ∅ c₀) = u := by
      ext i
      rw [countsToSimplex_apply, coupledLump_castSucc, Finset.sum_empty, add_zero]
      have hc0_i : c₀ (Fin.castAdd k ⟨i.1, by omega⟩) = simplexToCounts K N u ⟨i.1, by omega⟩ := by
        dsimp only [c₀]; rw [Fin.addCases_left, ite_eq_left i.2]
      rw [hc0_i, cast_simplexToCounts_of_mem hN hu, wfFullCoord_castSucc]
      field_simp [hNne]
    rw [hbase]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by simp [c₀]

/-- **Multi-order `t`-step difference contraction** (`Prelimit_WF.tex`, Section 2.3): for any
`h ∈ discreteSmoothClass (K - 1) (1 / N) j C` with `0 ≤ C` and `1 ≤ k ≤ j`, every valid
order-`k` forward difference on $\nabla^K$ contracts geometrically by `(1 - Σ) ^ (k * t)`. -/
theorem abs_multiFwdDiff_wfStepIterExp_le {K N j k : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) {h : (Fin (K - 1) → ℝ) → ℝ}
    (hh : h ∈ discreteSmoothClass (K - 1) (1 / (N : ℝ)) j C)
    (hk1 : 1 ≤ k) (hkj : k ≤ j) {a : Fin (K - 1) → ℕ} (ha : multiIdxOrder a = k)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N)
    (hua : (u + fun i ↦ (1 / (N : ℝ)) * (a i : ℝ)) ∈ wfSimplexGrid K N) (t : ℕ) :
    |multiFwdDiff (1 / (N : ℝ)) a (wfStepIterExp hK hN hp_nonneg hp_sum t h) u| ≤
      C * (1 / (N : ℝ)) ^ k * (1 - mutTotal p) ^ (k * t) := by
  obtain ⟨idx, hidx⟩ := exists_idx_of_multiIdxOrder k a ha
  obtain ⟨c₀, hc₀_sum, hc₀_tags, hc₀_lump⟩ :=
    exists_coupled_init_counts hK hN hu hua idx hidx
  have hdiff_eq : multiFwdDiff (1 / (N : ℝ)) a (wfStepIterExp hK hN hp_nonneg hp_sum t h) u =
      coupledIterExp hK hN hp_nonneg hp_sum t
        (fun c' ↦ ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
          h (countsToSimplex K N (coupledLump hK idx S c'))) c₀ := by
    rw [hidx, multiFwdDiff_eq_alternating_sum,
      coupledIterExp_linear_sum hK hN hp_nonneg hp_sum Finset.univ]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [coupledIterExp_lump hK hN hp_nonneg hp_sum idx S h t hc₀_sum, hc₀_lump S]
  rw [hdiff_eq]
  have hpoint (c' : Fin (K + k) → ℕ) (hc' : ∑ b, c' b = N) :
      |∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
          h (countsToSimplex K N (coupledLump hK idx S c'))| ≤
        (C * (1 / (N : ℝ)) ^ k) * ∏ r : Fin k, (c' (Fin.natAdd K r) : ℝ) := by
    have hgrid0 : countsToSimplex K N (coupledLump hK idx ∅ c') ∈
        scaledGrid (K - 1) (1 / (N : ℝ)) :=
      (mem_wfSimplexGrid_iff.mp (countsToSimplex_mem_wfSimplexGrid hK hN
        (by rw [sum_coupledLump, hc']))).2
    have hrew : ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
          h (countsToSimplex K N (coupledLump hK idx S c')) =
        ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
          h (countsToSimplex K N (coupledLump hK idx ∅ c') +
            ∑ r ∈ S, (c' (Fin.natAdd K r) : ℝ) • ((1 / (N : ℝ)) • Pi.single (idx r) 1)) :=
      Finset.sum_congr rfl fun S _ ↦ by rw [countsToSimplex_coupledLump hK idx S c']
    rw [hrew]
    exact abs_alternating_sum_le_of_discreteSmoothClass (by positivity) k hk1 j hkj hC hh _ hgrid0
      idx (fun r ↦ c' (Fin.natAdd K r))
  calc
    |coupledIterExp hK hN hp_nonneg hp_sum t
        (fun c' ↦ ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
          h (countsToSimplex K N (coupledLump hK idx S c'))) c₀|
      ≤ coupledIterExp hK hN hp_nonneg hp_sum t
          (fun c' ↦ |∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
            h (countsToSimplex K N (coupledLump hK idx S c'))|) c₀ :=
        abs_coupledIterExp_le hK hN hp_nonneg hp_sum _ t c₀
    _ ≤ coupledIterExp hK hN hp_nonneg hp_sum t
          (fun c' ↦ (C * (1 / (N : ℝ)) ^ k) * ∏ r : Fin k, (c' (Fin.natAdd K r) : ℝ)) c₀ :=
        coupledIterExp_mono_of_sum hK hN hp_nonneg hp_sum hpoint t c₀ hc₀_sum
    _ = (C * (1 / (N : ℝ)) ^ k) * coupledIterExp hK hN hp_nonneg hp_sum t
          (fun c' ↦ ∏ r : Fin k, (c' (Fin.natAdd K r) : ℝ)) c₀ :=
        coupledIterExp_const_mul hK hN hp_nonneg hp_sum _ _ t c₀
    _ ≤ (C * (1 / (N : ℝ)) ^ k) *
          ((1 - mutTotal p) ^ (k * t) * ∏ r : Fin k, (c₀ (Fin.natAdd K r) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (coupledIterExp_prod_tags_le hK hN hp_nonneg hp_sum t hc₀_sum) (by positivity)
    _ = C * (1 / (N : ℝ)) ^ k * (1 - mutTotal p) ^ (k * t) := by simp [hc₀_tags]

/-! ### Grid path telescoping and geometric ergodicity -/

private lemma abs_add_nat_smul_sub_le_wfDiffSeminorm {K N : ℕ} (hN : 0 < N)
    (f : (Fin (K - 1) → ℝ) → ℝ) (i : Fin (K - 1)) {x : Fin (K - 1) → ℝ} (hx : x ∈ wfSimplexGrid K N)
    (v : ℕ) (hxv : x + (v : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1) ∈ wfSimplexGrid K N) :
    |f (x + (v : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1)) - f x| ≤
      (v : ℝ) * wfDiffSeminorm K N 1 f := by
  have hsum_shift (m : ℕ) :
      ∑ l : Fin (K - 1), (x + (m : ℝ) • ((1 / (N : ℝ)) • Pi.single (M := fun _ ↦ ℝ) i 1)) l =
        (∑ l : Fin (K - 1), x l) + (m : ℝ) * (1 / (N : ℝ)) := by
    classical
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply]
  have hmem_step : ∀ m : ℕ, m ≤ v →
      x + (m : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1) ∈ wfSimplexGrid K N := by
    intro m hm
    rw [mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
    have hx' := mem_closedSimplex_iff.mp (mem_wfSimplexGrid_iff.mp hx).1
    have hxv' := mem_closedSimplex_iff.mp (mem_wfSimplexGrid_iff.mp hxv).1
    refine ⟨⟨fun l ↦ ?_, ?_⟩, ?_⟩
    · classical
      by_cases hli : l = i
      · subst hli; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          mul_one]; linarith [hx'.1 l, show 0 ≤ (m : ℝ) * (1 / (N : ℝ)) by positivity]
      · simp [hli, hx'.1 l]
    · have hle_v : (m : ℝ) ≤ (v : ℝ) := by exact_mod_cast hm
      have hmv : (m : ℝ) * (1 / (N : ℝ)) ≤ (v : ℝ) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hle_v (by positivity)
      have htop_sum := hsum_shift v
      rw [hsum_shift m]; linarith [hxv'.2]
    · obtain ⟨k₀, hk₀⟩ := mem_scaledGrid_iff.mp (mem_wfSimplexGrid_iff.mp hx).2
      rw [← hk₀, gridPoint_add_nat_smul]; exact gridPoint_mem_scaledGrid _ _
  rw [multiFwdDiff_step_eq_sum]
  calc
    |∑ m ∈ Finset.range v, stepFwdDiff (1 / (N : ℝ)) i f
        (x + (m : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1))|
      ≤ ∑ m ∈ Finset.range v, |stepFwdDiff (1 / (N : ℝ)) i f
          (x + (m : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range v, wfDiffSeminorm K N 1 f := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmv : m + 1 ≤ v := Finset.mem_range.mp hm
        have hpt_eq : (x + (m : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1)) +
            (fun l ↦ (1 / (N : ℝ)) * ((Pi.single (M := fun _ ↦ ℕ) i 1 l : ℕ) : ℝ)) =
            x + ((m + 1 : ℕ) : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1) := by
          classical
          ext l; by_cases hli : l = i
          · subst hli; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              mul_one, Nat.cast_add, Nat.cast_one]; ring
          · simp [hli]
        have hdiff := abs_multiFwdDiff_le_wfDiffSeminorm hN (f := f)
          (multiIdxOrder_single i 1) (hmem_step m (by omega)) (hpt_eq ▸ hmem_step (m + 1) hmv)
        simpa [multiFwdDiff_single, Function.iterate_one] using hdiff
    _ = (v : ℝ) * wfDiffSeminorm K N 1 f := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma abs_sub_zero_le_sum_counts_mul_wfDiffSeminorm {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    (f : (Fin (K - 1) → ℝ) → ℝ) {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    |f u - f 0| ≤ (∑ i : Fin (K - 1), (simplexToCounts K N u ⟨i.1, by omega⟩ : ℝ)) *
      wfDiffSeminorm K N 1 f := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let cnt : Fin (K - 1) → ℕ := fun i ↦ simplexToCounts K N u ⟨i.1, by omega⟩
  have hcnt_sum : ∑ i : Fin (K - 1), cnt i ≤ N := by
    have htot := sum_simplexToCounts_of_mem hK hN hu
    rw [sum_fin_split_counts hK] at htot
    exact (Nat.le_add_right _ _).trans_eq htot
  have hvec_mem : ∀ c : Fin (K - 1) → ℕ, (∀ i, c i ≤ cnt i) →
      (fun i ↦ (c i : ℝ) / (N : ℝ)) ∈ wfSimplexGrid K N := by
    intro c hc; rw [mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
    refine ⟨⟨fun i ↦ by positivity, ?_⟩, mem_scaledGrid_iff.mpr ⟨fun i ↦ (c i : ℤ), by
      ext i; simp [gridPoint_apply, div_eq_inv_mul]⟩⟩
    rw [← Finset.sum_div, div_le_one hNpos]
    exact_mod_cast (Finset.sum_le_sum fun i _ ↦ hc i).trans hcnt_sum
  let hybrid : ℕ → Fin (K - 1) → ℕ := fun m l ↦ if l.1 < m then cnt l else 0
  have h0 : (fun i ↦ (hybrid 0 i : ℝ) / (N : ℝ)) = 0 := by ext i; simp [hybrid]
  have hd : (fun i ↦ (hybrid (K - 1) i : ℝ) / (N : ℝ)) = u := by
    ext i; simp only [hybrid, i.2, ↓reduceIte, cnt]
    rw [cast_simplexToCounts_of_mem hN hu, wfFullCoord_castSucc]; field_simp [hNne]
  have htel := abs_hybrid_telescope (fun c : Fin (K - 1) → ℕ ↦ f (fun i ↦ (c i : ℝ) / (N : ℝ)))
    hybrid (fun i ↦ (cnt i : ℝ) * wfDiffSeminorm K N 1 f) fun m hm ↦ by
    let i : Fin (K - 1) := ⟨m, hm⟩
    have hpt_eq : (fun l ↦ (hybrid (m + 1) l : ℝ) / (N : ℝ)) =
        (fun l ↦ (hybrid m l : ℝ) / (N : ℝ)) +
          (cnt i : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1) := by
      classical
      ext l; by_cases hli : l = i
      · subst hli; simp [hybrid, i, div_eq_inv_mul, mul_comm]
      · have hl_ne : l.1 ≠ m := fun h' ↦ hli (Fin.ext h')
        have hlt : l.1 < m + 1 ↔ l.1 < m := Nat.lt_succ_iff_lt_or_eq.trans (by simp [hl_ne])
        simp [hybrid, hli, hlt]
    rw [hpt_eq]
    refine abs_add_nat_smul_sub_le_wfDiffSeminorm hN f i
      (hvec_mem _ fun l ↦ by dsimp only [hybrid]; split_ifs <;> omega) (cnt i) ?_
    rw [← hpt_eq]
    exact hvec_mem _ fun l ↦ by dsimp only [hybrid]; split_ifs <;> omega
  rw [hd, h0, ← Finset.sum_mul] at htel; exact htel

private lemma abs_sub_le_two_mul_N_mul_wfDiffSeminorm {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    (f : (Fin (K - 1) → ℝ) → ℝ) {u v : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N)
    (hv : v ∈ wfSimplexGrid K N) :
    |f u - f v| ≤ 2 * (N : ℝ) * wfDiffSeminorm K N 1 f := by
  have hsum_le (w : Fin (K - 1) → ℝ) (hw : w ∈ wfSimplexGrid K N) :
      ∑ i : Fin (K - 1), (simplexToCounts K N w ⟨i.1, by omega⟩ : ℝ) ≤ (N : ℝ) := by
    have htot := sum_simplexToCounts_of_mem hK hN hw
    rw [sum_fin_split_counts hK] at htot
    exact_mod_cast (Nat.le_add_right _ _).trans_eq htot
  have hB : 0 ≤ wfDiffSeminorm K N 1 f := wfDiffSeminorm_nonneg K N 1 f
  calc
    |f u - f v| ≤ |f u - f 0| + |f v - f 0| := by
        simpa [abs_sub_comm (f 0) (f v)] using abs_sub_le (f u) (f 0) (f v)
    _ ≤ (∑ i : Fin (K - 1), (simplexToCounts K N u ⟨i.1, by omega⟩ : ℝ)) *
          wfDiffSeminorm K N 1 f +
        (∑ i : Fin (K - 1), (simplexToCounts K N v ⟨i.1, by omega⟩ : ℝ)) *
          wfDiffSeminorm K N 1 f :=
        add_le_add (abs_sub_zero_le_sum_counts_mul_wfDiffSeminorm hK hN f hu)
          (abs_sub_zero_le_sum_counts_mul_wfDiffSeminorm hK hN f hv)
    _ ≤ (N : ℝ) * wfDiffSeminorm K N 1 f + (N : ℝ) * wfDiffSeminorm K N 1 f :=
        add_le_add (mul_le_mul_of_nonneg_right (hsum_le u hu) hB)
          (mul_le_mul_of_nonneg_right (hsum_le v hv) hB)
    _ = 2 * (N : ℝ) * wfDiffSeminorm K N 1 f := by ring

private lemma abs_stepFwdDiff_wfStepIterExp_le_wfDiffSeminorm {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) (i : Fin (K - 1)) {u : Fin (K - 1) → ℝ}
    (hu : u ∈ wfSimplexGrid K N)
    (hui : (u + fun j ↦ (1 / (N : ℝ)) * ((Pi.single (M := fun _ ↦ ℕ) i 1 j : ℕ) : ℝ)) ∈
      wfSimplexGrid K N) (t : ℕ) :
    |multiFwdDiff (1 / (N : ℝ)) (Pi.single i 1)
        (wfStepIterExp hK hN hp_nonneg hp_sum t h) u| ≤
      wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t := by
  let idx : Fin 1 → Fin (K - 1) := fun _ ↦ i
  have hidx : Pi.single (M := fun _ ↦ ℕ) i 1 = ∑ r : Fin 1, Pi.single (idx r) 1 := by simp [idx]
  obtain ⟨c₀, hc₀_sum, hc₀_tags, hc₀_lump⟩ :=
    exists_coupled_init_counts hK hN hu hui idx hidx
  have hdiff_eq : multiFwdDiff (1 / (N : ℝ)) (Pi.single i 1)
        (wfStepIterExp hK hN hp_nonneg hp_sum t h) u =
      coupledIterExp hK hN hp_nonneg hp_sum t
        (fun c' ↦ h (countsToSimplex K N (coupledLump hK idx Finset.univ c')) -
          h (countsToSimplex K N (coupledLump hK idx ∅ c'))) c₀ := by
    rw [multiFwdDiff_single, Function.iterate_one, stepFwdDiff_def]
    have hfun : (fun c' ↦ h (countsToSimplex K N (coupledLump hK idx Finset.univ c')) -
        h (countsToSimplex K N (coupledLump hK idx ∅ c'))) =
        fun c' ↦ ∑ b : Bool, (if b then (1 : ℝ) else -1) *
          h (countsToSimplex K N (coupledLump hK idx (if b then Finset.univ else ∅) c')) := by
      ext c'; simp; ring
    rw [hfun, coupledIterExp_linear_sum hK hN hp_nonneg hp_sum Finset.univ]
    simp only [Fintype.sum_bool, ↓reduceIte, one_mul, Bool.false_eq_true, neg_one_mul]
    rw [coupledIterExp_lump hK hN hp_nonneg hp_sum idx Finset.univ h t hc₀_sum,
      coupledIterExp_lump hK hN hp_nonneg hp_sum idx ∅ h t hc₀_sum,
      hc₀_lump Finset.univ, hc₀_lump ∅]
    simp only [Finset.sum_empty, add_zero, Fin.sum_univ_one, idx]; ring
  rw [hdiff_eq]
  have hpoint (c' : Fin (K + 1) → ℕ) (hc' : ∑ b, c' b = N) :
      |h (countsToSimplex K N (coupledLump hK idx Finset.univ c')) -
        h (countsToSimplex K N (coupledLump hK idx ∅ c'))| ≤
        wfDiffSeminorm K N 1 h * (c' (Fin.natAdd K 0) : ℝ) := by
    have htop : countsToSimplex K N (coupledLump hK idx Finset.univ c') =
        countsToSimplex K N (coupledLump hK idx ∅ c') +
          (c' (Fin.natAdd K 0) : ℝ) • ((1 / (N : ℝ)) • Pi.single i 1) := by
      rw [countsToSimplex_coupledLump hK idx Finset.univ c']; simp [idx]
    rw [htop, mul_comm]
    exact abs_add_nat_smul_sub_le_wfDiffSeminorm hN h i
      (countsToSimplex_mem_wfSimplexGrid hK hN (by rw [sum_coupledLump, hc'])) (c' (Fin.natAdd K 0))
      (htop ▸ countsToSimplex_mem_wfSimplexGrid hK hN (by rw [sum_coupledLump, hc']))
  calc
    |coupledIterExp hK hN hp_nonneg hp_sum t
        (fun c' ↦ h (countsToSimplex K N (coupledLump hK idx Finset.univ c')) -
          h (countsToSimplex K N (coupledLump hK idx ∅ c'))) c₀|
      ≤ coupledIterExp hK hN hp_nonneg hp_sum t
          (fun c' ↦ |h (countsToSimplex K N (coupledLump hK idx Finset.univ c')) -
            h (countsToSimplex K N (coupledLump hK idx ∅ c'))|) c₀ :=
        abs_coupledIterExp_le hK hN hp_nonneg hp_sum _ t c₀
    _ ≤ coupledIterExp hK hN hp_nonneg hp_sum t
          (fun c' ↦ wfDiffSeminorm K N 1 h * (c' (Fin.natAdd K 0) : ℝ)) c₀ :=
        coupledIterExp_mono_of_sum hK hN hp_nonneg hp_sum hpoint t c₀ hc₀_sum
    _ = wfDiffSeminorm K N 1 h * coupledIterExp hK hN hp_nonneg hp_sum t
          (fun c' ↦ ∏ r : Fin 1, (c' (Fin.natAdd K r) : ℝ)) c₀ := by
        simpa [Fin.prod_univ_one] using coupledIterExp_const_mul hK hN hp_nonneg hp_sum
          (wfDiffSeminorm K N 1 h) (fun c' ↦ (c' (Fin.natAdd K 0) : ℝ)) t c₀
    _ ≤ wfDiffSeminorm K N 1 h *
          ((1 - mutTotal p) ^ (1 * t) * ∏ r : Fin 1, (c₀ (Fin.natAdd K r) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (coupledIterExp_prod_tags_le hK hN hp_nonneg hp_sum t hc₀_sum)
          (wfDiffSeminorm_nonneg K N 1 h)
    _ = wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t := by simp [hc₀_tags]

private lemma wfDiffSeminorm_one_wfStepIterExp_le {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) (t : ℕ) :
    wfDiffSeminorm K N 1 (wfStepIterExp hK hN hp_nonneg hp_sum t h) ≤
      wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t := by
  refine wfDiffSeminorm_le_of_forall
    (mul_nonneg (wfDiffSeminorm_nonneg K N 1 h) (pow_nonneg (sub_nonneg.mpr hp_sum) t)) ?_
  intro a u ha hu hua
  obtain ⟨i, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
  obtain rfl : a' = 0 := multiIdxOrder_eq_zero_iff.mp ha'_ord
  rw [zero_add] at ha_eq; subst ha_eq
  exact abs_stepFwdDiff_wfStepIterExp_le_wfDiffSeminorm hK hN hp_nonneg hp_sum h i hu hua t

private lemma integral_wfStepIterExp_wfStationaryLaw {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) :
    ∀ t : ℕ, ∫ u, wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u
        ∂wfStationaryLaw hK hN hp_pos hp_sum =
      ∫ u, h u ∂wfStationaryLaw hK hN hp_pos hp_sum
  | 0 => by
    rw [integral_wfStationaryLaw_eq_sum, integral_wfStationaryLaw_eq_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [wfStepIterExp_zero hK hN _ hp_sum h u.2]
  | t + 1 => by
    have hstep : ∫ u, wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum (t + 1) h u
          ∂wfStationaryLaw hK hN hp_pos hp_sum =
        ∫ u, (∫ y, wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h y
          ∂wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u)
          ∂wfStationaryLaw hK hN hp_pos hp_sum := by
      rw [integral_wfStationaryLaw_eq_sum, integral_wfStationaryLaw_eq_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [wfStepIterExp_succ hK hN _ hp_sum t h u.2]
    rw [hstep, integral_wfStepLaw_wfStationaryLaw,
      integral_wfStepIterExp_wfStationaryLaw hK hN hp_pos hp_sum h t]

/-- **Geometric ergodicity of the Wright--Fisher chain**: for any function
$h : \mathbb{R}^{K-1} \to \mathbb{R}$ and any initial state $\bm{u} \in \nabla^K$,
$|\mathbb{E}_{\bm{u}}[h(\bm{U}(t))] - \mathbb{E}[h(\bm{U})]| \le 2 N B_1(h) (1 - \Sigma)^t$. -/
theorem abs_wfStepIterExp_sub_stationary_le {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) (t : ℕ) :
    |wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u -
        ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum| ≤
      2 * (N : ℝ) * wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t := by
  let μ := wfStationaryLaw hK hN hp_pos hp_sum
  let _ := isProbabilityMeasure_wfStationaryLaw hK hN hp_pos hp_sum
  let g : (Fin (K - 1) → ℝ) → ℝ := wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h
  have hstat : ∫ y, h y ∂μ = ∫ y, g y ∂μ :=
    (integral_wfStepIterExp_wfStationaryLaw hK hN hp_pos hp_sum h t).symm
  have hdiff : g u - ∫ y, g y ∂μ = ∫ y, (g u - g y) ∂μ := by
    rw [integral_sub (integrable_wfStationaryLaw hK hN hp_pos hp_sum _)
      (integrable_wfStationaryLaw hK hN hp_pos hp_sum g), integral_const, probReal_univ, one_smul]
  rw [show wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u - ∫ y, h y ∂μ =
      g u - ∫ y, g y ∂μ by rw [hstat], hdiff]
  have hB1 : wfDiffSeminorm K N 1 g ≤ wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t :=
    wfDiffSeminorm_one_wfStepIterExp_le hK hN (fun m ↦ (hp_pos m).le) hp_sum h t
  have hbound : ∀ᵐ y ∂μ, |g u - g y| ≤
      2 * (N : ℝ) * wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t := by
    have hsupp : ∀ᵐ y ∂μ, y ∈ wfSimplexGrid K N := by
      rw [ae_iff]; exact wfStationaryLaw_compl_wfSimplexGrid hK hN hp_pos hp_sum
    filter_upwards [hsupp] with y hy
    calc
      |g u - g y| ≤ 2 * (N : ℝ) * wfDiffSeminorm K N 1 g :=
        abs_sub_le_two_mul_N_mul_wfDiffSeminorm hK hN g hu hy
      _ ≤ 2 * (N : ℝ) * (wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t) :=
        mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = 2 * (N : ℝ) * wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t := by ring
  calc
    |∫ y, (g u - g y) ∂μ| ≤ ∫ y, |g u - g y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y, (2 * (N : ℝ) * wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t) ∂μ :=
        integral_mono_ae (integrable_wfStationaryLaw hK hN hp_pos hp_sum _)
          (integrable_wfStationaryLaw hK hN hp_pos hp_sum _) hbound
    _ = 2 * (N : ℝ) * wfDiffSeminorm K N 1 h * (1 - mutTotal p) ^ t := by
        rw [integral_const, probReal_univ, one_smul]

/-! ### Stein equation solution and sign-errata witness -/

private lemma mutTotal_pos_of_pos {K : ℕ} (hK : 1 ≤ K) {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) :
    0 < mutTotal p := by
  rw [mutTotal_def]
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  exact Finset.sum_pos (fun m _ ↦ hp_pos m) Finset.univ_nonempty

/-- Discrete-time Stein equation solution
$f_h(\bm{u}) = \sum_{t=0}^\infty (\mathbb{E}_{\bm{u}}[h(\bm{U}(t))] - \mathbb{E}[h(\bm{U})])$
for $\bm{u} \in \nabla^K$, extended by $0$ outside $\nabla^K$ (`\label{eq:stnsol}`). -/
def steinSol {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m)
    (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) : ℝ :=
  @ite _ (u ∈ wfSimplexGrid K N) (Classical.propDecidable _)
    (∑' t : ℕ, (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u -
      ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum)) 0

/-- Definitional equality for `steinSol`. -/
theorem steinSol_def {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m)
    (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) :
    steinSol hK hN hp_pos hp_sum h u =
      @ite _ (u ∈ wfSimplexGrid K N) (Classical.propDecidable _)
        (∑' t : ℕ, (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u -
          ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum)) 0 := by rfl
/-- Evaluation of `steinSol` at a grid point $\bm{u} \in \nabla^K$. -/
theorem steinSol_of_mem {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    steinSol hK hN hp_pos hp_sum h u =
      ∑' t : ℕ, (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u -
        ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) := by rw [steinSol_def, ite_eq_left hu]
/-- `steinSol` vanishes outside the Wright--Fisher grid $\nabla^K$. -/
theorem steinSol_of_notMem {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∉ wfSimplexGrid K N) :
    steinSol hK hN hp_pos hp_sum h u = 0 := by rw [steinSol_def, ite_eq_right hu]
/-- The support of `steinSol` is contained in $\nabla^K$. -/
theorem steinSol_support_subset {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ) :
    Function.support (steinSol hK hN hp_pos hp_sum h) ⊆ wfSimplexGrid K N := fun _ hu ↦ by
  by_contra hnot; exact hu (steinSol_of_notMem hK hN hp_pos hp_sum h hnot)

/-- Absolute summability of the series defining `steinSol` at every $\bm{u} \in \nabla^K$. -/
theorem summable_steinSol_term {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    Summable fun t : ℕ ↦ wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u -
      ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum := by
  have hSpos : 0 < mutTotal p := mutTotal_pos_of_pos hK hp_pos
  have hgeom : Summable fun t : ℕ ↦
      (2 * (N : ℝ) * wfDiffSeminorm K N 1 h) * (1 - mutTotal p) ^ t :=
    (summable_geometric_of_lt_one (sub_nonneg.mpr hp_sum) (by linarith)).mul_left _
  exact Summable.of_norm_bounded hgeom fun t ↦ by
    simpa [Real.norm_eq_abs] using abs_wfStepIterExp_sub_stationary_le hK hN hp_pos hp_sum h hu t

/-- `steinSol` has zero expectation under the stationary law `wfStationaryLaw`. -/
theorem integral_steinSol_wfStationaryLaw {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ) :
    ∫ u, steinSol hK hN hp_pos hp_sum h u ∂wfStationaryLaw hK hN hp_pos hp_sum = 0 := by
  rw [integral_wfStationaryLaw_eq_sum]
  have hrew : ∑ u : wfGridState K N,
        ((isUnichain_wfGridKernel hK hN hp_pos hp_sum).stationary {u}).toReal *
          steinSol hK hN hp_pos hp_sum h u.1 =
      ∑ u : wfGridState K N, ∑' t : ℕ,
        ((isUnichain_wfGridKernel hK hN hp_pos hp_sum).stationary {u}).toReal *
          (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u.1 -
            ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [steinSol_of_mem hK hN hp_pos hp_sum h u.2, tsum_mul_left]
  rw [hrew, ← Summable.tsum_finsetSum fun u _ ↦
      (summable_steinSol_term hK hN hp_pos hp_sum h u.2).mul_left _]
  have hzero (t : ℕ) : ∑ u : wfGridState K N,
        ((isUnichain_wfGridKernel hK hN hp_pos hp_sum).stationary {u}).toReal *
          (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u.1 -
            ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) = 0 := by
    let _ := isProbabilityMeasure_wfStationaryLaw hK hN hp_pos hp_sum
    have hterm := (integral_wfStationaryLaw_eq_sum hK hN hp_pos hp_sum
      (fun u ↦ wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h u -
        ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum)).symm
    rw [hterm, integral_sub (integrable_wfStationaryLaw hK hN hp_pos hp_sum _)
      (integrable_wfStationaryLaw hK hN hp_pos hp_sum _),
      integral_wfStepIterExp_wfStationaryLaw, integral_const, probReal_univ, one_smul, sub_self]
  simp_rw [hzero]; simp

/-- Subtracting a constant from `h` leaves `steinSol h` unchanged. -/
theorem steinSol_sub_const {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ) (c : ℝ) :
    steinSol hK hN hp_pos hp_sum (fun x ↦ h x - c) = steinSol hK hN hp_pos hp_sum h := by
  ext u; by_cases hu : u ∈ wfSimplexGrid K N
  · rw [steinSol_of_mem hK hN hp_pos hp_sum _ hu, steinSol_of_mem hK hN hp_pos hp_sum _ hu]
    let _ := isProbabilityMeasure_wfStationaryLaw hK hN hp_pos hp_sum
    have hstat : ∫ y, (h y - c) ∂wfStationaryLaw hK hN hp_pos hp_sum =
        (∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) - c := by
      rw [integral_sub (integrable_wfStationaryLaw hK hN hp_pos hp_sum h)
        (integrable_wfStationaryLaw hK hN hp_pos hp_sum _), integral_const, probReal_univ, one_smul]
    have hiter (t : ℕ) : ∀ {v : Fin (K - 1) → ℝ}, v ∈ wfSimplexGrid K N →
        wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t (fun x ↦ h x - c) v =
          wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h v - c := by
      induction t with
      | zero => intro v hv; simp [wfStepIterExp_zero hK hN _ hp_sum _ hv]
      | succ t ih =>
        intro v hv
        rw [wfStepIterExp_succ hK hN _ hp_sum t _ hv, wfStepIterExp_succ hK hN _ hp_sum t _ hv]
        let _ := isProbabilityMeasure_wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum v
        have hsupp : ∀ᵐ y ∂wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum v,
            y ∈ wfSimplexGrid K N := by
          rw [ae_iff]; exact wfStepLaw_compl_wfSimplexGrid hK hN _ hp_sum v
        have hae : ∫ y, wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t (fun x ↦ h x - c) y
              ∂wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum v =
            ∫ y, (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h y - c)
              ∂wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum v :=
          integral_congr_ae (by filter_upwards [hsupp] with y hy; exact ih hy)
        rw [hae, integral_sub (integrable_wfStepLaw hK N _ hp_sum v _)
          (integrable_wfStepLaw hK N _ hp_sum v _), integral_const, probReal_univ, one_smul]
    refine tsum_congr fun t ↦ ?_; rw [hiter t hu, hstat]; ring
  · rw [steinSol_of_notMem hK hN hp_pos hp_sum _ hu, steinSol_of_notMem hK hN hp_pos hp_sum _ hu]

/-- **Discrete Stein equation** (`\label{eq:stnsol}`, exact sign): with
$f_h(\bm{u}) = \sum_{t=0}^\infty (\mathbb{E}_{\bm{u}}[h(\bm{U}(t))] - \mathbb{E}[h(\bm{U})])$
and $\mathcal{G}_{\bm{U}} f(\bm{u}) = \mathbb{E}_{\bm{u}}[f(\bm{U}(1))] - f(\bm{u})$,
$\mathcal{G}_{\bm{U}} f_h(\bm{u}) = \mathbb{E}[h(\bm{U})] - h(\bm{u})$ for every
$\bm{u} \in \nabla^K$. -/
theorem wfGenerator_steinSol {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    wfGenerator hK N (fun m ↦ (hp_pos m).le) hp_sum (steinSol hK hN hp_pos hp_sum h) u =
      (∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) - h u := by
  let μ := wfStationaryLaw hK hN hp_pos hp_sum
  let _ := isProbabilityMeasure_wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u
  rw [wfGenerator_apply, integral_wfStepLaw_eq_sum hK hN _ hp_sum ⟨u, hu⟩]
  have h1 : ∑ y : wfGridState K N,
        (wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u {y.1}).toReal *
          steinSol hK hN hp_pos hp_sum h y.1 =
      ∑' t : ℕ, (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum (t + 1) h u -
        ∫ z, h z ∂μ) := by
    have hrew : ∑ y : wfGridState K N,
          (wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u {y.1}).toReal *
            steinSol hK hN hp_pos hp_sum h y.1 =
        ∑ y : wfGridState K N, ∑' t : ℕ,
          (wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u {y.1}).toReal *
            (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h y.1 - ∫ z, h z ∂μ) :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [steinSol_of_mem hK hN hp_pos hp_sum h y.2, tsum_mul_left]
    rw [hrew, ← Summable.tsum_finsetSum fun y _ ↦
        (summable_steinSol_term hK hN hp_pos hp_sum h y.2).mul_left _]
    refine tsum_congr fun t ↦ ?_
    have hint := (integral_wfStepLaw_eq_sum hK hN (fun m ↦ (hp_pos m).le) hp_sum ⟨u, hu⟩
      (fun y ↦ wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h y - ∫ z, h z ∂μ)).symm
    rw [hint, integral_sub (integrable_wfStepLaw hK N _ hp_sum u _)
      (integrable_wfStepLaw hK N _ hp_sum u _),
      ← wfStepIterExp_succ hK hN _ hp_sum t h hu, integral_const, probReal_univ, one_smul]
  rw [h1, steinSol_of_mem hK hN hp_pos hp_sum h hu]
  have hsplit := (summable_steinSol_term hK hN hp_pos hp_sum h hu).tsum_eq_zero_add
  rw [wfStepIterExp_zero hK hN _ hp_sum h hu] at hsplit; linarith

/-- Negated form of the discrete Stein equation: `-steinSol h` solves
$\mathcal{G}_{\bm{U}}(-f_h)(\bm{u}) = h(\bm{u}) - \mathbb{E}[h(\bm{U})]$ on $\nabla^K$. -/
theorem wfGenerator_neg_steinSol {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    wfGenerator hK N (fun m ↦ (hp_pos m).le) hp_sum
        (fun x ↦ -steinSol hK hN hp_pos hp_sum h x) u =
      h u - ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum := by
  have hneg : (fun x ↦ -steinSol hK hN hp_pos hp_sum h x) =
      fun x ↦ (-1 : ℝ) * steinSol hK hN hp_pos hp_sum h x := by ext x; ring
  rw [hneg, wfGenerator_const_mul, wfGenerator_steinSol hK hN hp_pos hp_sum h hu]; ring

/-- **Errata witness for the printed sign in `\label{eq:stnsol}`** (`Prelimit_WF.tex`, L555--564):
at $K = 2$, $N = 1$, $p = (1/4, 1/4)$, $h(x) = x_0 \in \mathcal{M}_4$, and $u = (1) \in \nabla^2$,
the true generator value $\mathcal{G}_{\bm{U}} f_h(u) = \mathbb{E}[h(\bm{U})] - h(u) = -1/2$
differs from the printed right-hand side $h(u) - \mathbb{E}[h(\bm{U})] = 1/2$. -/
theorem steinSol_sign_errata_counterexample :
    let p : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let hp_pos : ∀ m, 0 < p m := fun m ↦ by fin_cases m <;> norm_num [p]
    let hp_sum : mutTotal p ≤ 1 := by simp [mutTotal_def, Fin.sum_univ_two, p]; norm_num
    let h : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    let u : Fin 1 → ℝ := ![1]
    h ∈ smoothTestClass 1 4 ∧ u ∈ wfSimplexGrid 2 1 ∧
      wfGenerator (by decide : 1 ≤ 2) 1 (fun m ↦ (hp_pos m).le) hp_sum
          (steinSol (by decide : 1 ≤ 2) (by decide : 0 < 1) hp_pos hp_sum h) u ≠
        h u - ∫ y, h y ∂wfStationaryLaw (by decide : 1 ≤ 2) (by decide : 0 < 1) hp_pos hp_sum := by
  intro p hp_pos hp_sum h u
  have hK : 1 ≤ 2 := by decide
  have hN : 0 < 1 := by decide
  have hu_mem : u ∈ wfSimplexGrid 2 1 := by
    rw [mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
    refine ⟨⟨fun i ↦ by fin_cases i; simp [u], by simp [u]⟩,
      mem_scaledGrid_iff.mpr ⟨fun _ ↦ 1, by ext i; fin_cases i; simp [gridPoint_apply, u]⟩⟩
  have hh_mem : h ∈ smoothTestClass 1 4 := by
    rw [mem_smoothTestClass_iff]
    refine ⟨contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1), fun a ha1 _ x ↦ ?_⟩
    have ha0 : 1 ≤ a 0 := by simpa [multiIdxOrder_def, Fin.sum_univ_one] using ha1
    have hpd1 : partDeriv (0 : Fin 1) h = fun _ ↦ 1 := by
      ext y; rw [partDeriv_def]
      have hfn : (fun t : ℝ ↦ h (Function.update y 0 t)) = id := by ext t; simp [h]
      rw [hfn, deriv_id']
    have hsingle : a = Pi.single (0 : Fin 1) (a 0) := by ext i; fin_cases i; simp
    rw [hsingle, multiPartDeriv_single]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a 0 ≠ 0)
    rw [hm, Function.iterate_succ_apply, hpd1]
    cases m with
    | zero => simp
    | succ m =>
      have h0 : ∀ r : ℕ, (partDeriv (0 : Fin 1))^[r] (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) =
          fun _ ↦ 0 := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply', ihr]; ext z; exact partDeriv_const 0 0 z
      rw [Function.iterate_succ_apply, show partDeriv (0 : Fin 1) (fun _ ↦ (1 : ℝ)) =
          fun _ ↦ 0 from funext fun z ↦ partDeriv_const 0 1 z, h0 m]; norm_num
  have hmean : ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum = 1 / 2 := by
    have hgen0 := integral_wfGenerator_wfStationaryLaw hK hN hp_pos hp_sum h
    have hdrift : ∀ᵐ y ∂wfStationaryLaw hK hN hp_pos hp_sum,
        wfGenerator hK 1 (fun m ↦ (hp_pos m).le) hp_sum h y = 1 / 4 - (1 / 2) * y 0 := by
      have hsupp : ∀ᵐ y ∂wfStationaryLaw hK hN hp_pos hp_sum, y ∈ wfSimplexGrid 2 1 := by
        rw [ae_iff]; exact wfStationaryLaw_compl_wfSimplexGrid hK hN hp_pos hp_sum
      filter_upwards [hsupp] with y hy
      have h1 := wfStepMean_eq_wfDriftPoly hK hN (fun m ↦ (hp_pos m).le) hp_sum 0
        (mem_wfSimplexGrid_iff.mp hy).1
      rw [wfStepMean_def, wfDriftPoly_apply, wfBarCoord_apply] at h1
      let _ := isProbabilityMeasure_wfStepLaw hK 1 (fun m ↦ (hp_pos m).le) hp_sum y
      rw [integral_sub (integrable_wfStepLaw hK 1 _ hp_sum y _)
        (integrable_wfStepLaw hK 1 _ hp_sum y _), integral_const, probReal_univ, one_smul] at h1
      rw [wfGenerator_apply]
      change (∫ z, z 0 ∂wfStepLaw hK 1 (fun m ↦ (hp_pos m).le) hp_sum y) - y 0 = _
      rw [h1]; simp only [mutTotal_def, Fin.sum_univ_two, p, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num; ring
    rw [integral_congr_ae hdrift] at hgen0
    let _ := isProbabilityMeasure_wfStationaryLaw hK hN hp_pos hp_sum
    rw [integral_sub (integrable_wfStationaryLaw hK hN hp_pos hp_sum _)
      (integrable_wfStationaryLaw hK hN hp_pos hp_sum _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hgen0
    change 1 / 4 - 1 / 2 * (∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) = 0 at hgen0; linarith
  refine ⟨hh_mem, hu_mem, ?_⟩
  rw [wfGenerator_steinSol hK hN hp_pos hp_sum h hu_mem, hmean]
  simp only [h, u, Matrix.cons_val_zero]; norm_num

/-! ### Stein factor bounds (`\label{lem:steinfactors}`) -/

private lemma multiFwdDiff_steinSol_eq_tsum {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) :
    ∀ (k : ℕ) (a : Fin (K - 1) → ℕ), 1 ≤ k → multiIdxOrder a = k →
      ∀ (u : Fin (K - 1) → ℝ), u ∈ wfSimplexGrid K N →
        (u + fun j ↦ (1 / (N : ℝ)) * (a j : ℝ)) ∈ wfSimplexGrid K N →
        multiFwdDiff (1 / (N : ℝ)) a (steinSol hK hN hp_pos hp_sum h) u =
          ∑' t : ℕ, multiFwdDiff (1 / (N : ℝ)) a
            (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h) u := by
  intro k a hk ha u hu hua
  obtain ⟨idx, hidx⟩ := exists_idx_of_multiIdxOrder k a ha
  obtain ⟨c₀, hc₀_sum, _, hc₀_lump⟩ := exists_coupled_init_counts hK hN hu hua idx hidx
  have hmem_S (S : Finset (Fin k)) :
      u + ∑ r ∈ S, (1 / (N : ℝ)) • Pi.single (idx r) 1 ∈ wfSimplexGrid K N :=
    hc₀_lump S ▸ countsToSimplex_mem_wfSimplexGrid hK hN (by rw [sum_coupledLump, hc₀_sum])
  have hsum_S (S : Finset (Fin k)) :
      Summable fun t : ℕ ↦ (-1 : ℝ) ^ (k - S.card) *
        (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h
            (u + ∑ r ∈ S, (1 / (N : ℝ)) • Pi.single (idx r) 1) -
          ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) :=
    (summable_steinSol_term hK hN hp_pos hp_sum h (hmem_S S)).mul_left _
  rw [hidx, multiFwdDiff_eq_alternating_sum]
  have hlhs : ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
        steinSol hK hN hp_pos hp_sum h (u + ∑ r ∈ S, (1 / (N : ℝ)) • Pi.single (idx r) 1) =
      ∑' t : ℕ, ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
        (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h
            (u + ∑ r ∈ S, (1 / (N : ℝ)) • Pi.single (idx r) 1) -
          ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) := by
    rw [Summable.tsum_finsetSum fun S _ ↦ hsum_S S]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [steinSol_of_mem hK hN hp_pos hp_sum h (hmem_S S), tsum_mul_left]
  rw [hlhs]; refine tsum_congr fun t ↦ ?_
  have ht := multiFwdDiff_eq_alternating_sum (1 / (N : ℝ))
    (fun z ↦ wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h z -
      ∫ y, h y ∂wfStationaryLaw hK hN hp_pos hp_sum) k idx u
  rw [← ht, ← hidx, multiFwdDiff_fun_sub,
    multiFwdDiff_const_of_pos (1 / (N : ℝ)) (by omega : 0 < multiIdxOrder a), sub_zero]

/-- **Stein factor bounds** (`\label{lem:steinfactors}`, L630--635): for every
$h \in \mathcal{M}_{\mathrm{disc}, j}(C)$ with $C \ge 0$ and every order $1 \le i \le j$,
$B_i(f_h) \le \frac{C \delta^i}{1 - (1 - \Sigma)^i}$ where $\delta = 1 / N$. -/
theorem wfDiffSeminorm_steinSol_le {K N j i : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) {h : (Fin (K - 1) → ℝ) → ℝ}
    (hh : h ∈ discreteSmoothClass (K - 1) (1 / (N : ℝ)) j C) (hi1 : 1 ≤ i) (hij : i ≤ j) :
    wfDiffSeminorm K N i (steinSol hK hN hp_pos hp_sum h) ≤
      C * (1 / (N : ℝ)) ^ i / (1 - (1 - mutTotal p) ^ i) := by
  have hSpos : 0 < mutTotal p := mutTotal_pos_of_pos hK hp_pos
  have hr_nonneg : 0 ≤ (1 - mutTotal p) ^ i := pow_nonneg (sub_nonneg.mpr hp_sum) i
  have hr_lt_one : (1 - mutTotal p) ^ i < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hp_sum) (by linarith) (by omega)
  refine wfDiffSeminorm_le_of_forall (div_nonneg (by positivity) (sub_pos.mpr hr_lt_one).le) ?_
  intro a u ha hu hua
  rw [multiFwdDiff_steinSol_eq_tsum hK hN hp_pos hp_sum h i a hi1 ha u hu hua]
  have hgeom : Summable fun t : ℕ ↦ (C * (1 / (N : ℝ)) ^ i) * ((1 - mutTotal p) ^ i) ^ t :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
  have hbound (t : ℕ) :
      |multiFwdDiff (1 / (N : ℝ)) a
        (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h) u| ≤
      (C * (1 / (N : ℝ)) ^ i) * ((1 - mutTotal p) ^ i) ^ t := by
    rw [← pow_mul]
    exact abs_multiFwdDiff_wfStepIterExp_le hK hN (fun m ↦ (hp_pos m).le) hp_sum hC hh hi1 hij
      ha hu hua t
  have htsum_abs : Summable fun t : ℕ ↦
      |multiFwdDiff (1 / (N : ℝ)) a
        (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h) u| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound hgeom
  calc
    |∑' t : ℕ, multiFwdDiff (1 / (N : ℝ)) a
        (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h) u|
      ≤ ∑' t : ℕ, |multiFwdDiff (1 / (N : ℝ)) a
          (wfStepIterExp hK hN (fun m ↦ (hp_pos m).le) hp_sum t h) u| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (Summable.of_abs htsum_abs).norm
    _ ≤ ∑' t : ℕ, (C * (1 / (N : ℝ)) ^ i) * ((1 - mutTotal p) ^ i) ^ t :=
        htsum_abs.tsum_le_tsum hbound hgeom
    _ = C * (1 / (N : ℝ)) ^ i / (1 - (1 - mutTotal p) ^ i) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one, ← div_eq_mul_inv]

/-- Specialized `j = 4` corollary of `wfDiffSeminorm_steinSol_le` matching
`\label{lem:steinfactors}` as stated in Section 2.2 of `Prelimit_WF.tex`. -/
theorem wfDiffSeminorm_steinSol_le_four {K N i : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) {h : (Fin (K - 1) → ℝ) → ℝ}
    (hh : h ∈ discreteSmoothClass (K - 1) (1 / (N : ℝ)) 4 C) (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    wfDiffSeminorm K N i (steinSol hK hN hp_pos hp_sum h) ≤
      C * (1 / (N : ℝ)) ^ i / (1 - (1 - mutTotal p) ^ i) :=
  wfDiffSeminorm_steinSol_le hK hN hp_pos hp_sum hC hh hi1 hi4

/-! ### Uniform $B_1$ sup-norm bound (`\label{eq:b1bound}`) -/

/-- **Uniform $B_1$ sup-norm bound** (`\label{eq:b1bound}`, L1350--1371): for every
$h : \mathbb{R}^{K-1} \to \mathbb{R}$ and every $\bm{u} \in \mathbb{R}^{K-1}$,
$|f_h(\bm{u})| \le K N B_1(f_h)$. -/
theorem abs_steinSol_le_mul_wfDiffSeminorm {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1)
    (h : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) :
    |steinSol hK hN hp_pos hp_sum h u| ≤
      (K : ℝ) * (N : ℝ) * wfDiffSeminorm K N 1 (steinSol hK hN hp_pos hp_sum h) := by
  let f := steinSol hK hN hp_pos hp_sum h
  have hB1 : 0 ≤ wfDiffSeminorm K N 1 f := wfDiffSeminorm_nonneg K N 1 f
  by_cases hu : u ∈ wfSimplexGrid K N
  · rcases Nat.eq_or_lt_of_le hK with rfl | hK2
    · have hu0 : u = 0 := by ext i; exact Fin.elim0 i
      have hzero : f 0 = 0 := by
        have hint := integral_steinSol_wfStationaryLaw hK hN hp_pos hp_sum h
        let _ := isProbabilityMeasure_wfStationaryLaw hK hN hp_pos hp_sum
        have hae : ∀ᵐ y ∂wfStationaryLaw hK hN hp_pos hp_sum, f y = f 0 :=
          Filter.Eventually.of_forall fun y ↦ congrArg f (by ext i; exact Fin.elim0 i)
        rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul] at hint
        exact hint
      change |f u| ≤ _; rw [hu0, hzero, abs_zero]; positivity
    · let μ := wfStationaryLaw hK hN hp_pos hp_sum
      let _ := isProbabilityMeasure_wfStationaryLaw hK hN hp_pos hp_sum
      have hmean : ∫ y, f y ∂μ = 0 := integral_steinSol_wfStationaryLaw hK hN hp_pos hp_sum h
      have hdiff : f u = ∫ y, (f u - f y) ∂μ := by
        rw [integral_sub (integrable_wfStationaryLaw hK hN hp_pos hp_sum _)
          (integrable_wfStationaryLaw hK hN hp_pos hp_sum f),
          integral_const, probReal_univ, one_smul, hmean, sub_zero]
      have hbound : ∀ᵐ y ∂μ, |f u - f y| ≤ 2 * (N : ℝ) * wfDiffSeminorm K N 1 f := by
        have hsupp : ∀ᵐ y ∂μ, y ∈ wfSimplexGrid K N := by
          rw [ae_iff]; exact wfStationaryLaw_compl_wfSimplexGrid hK hN hp_pos hp_sum
        filter_upwards [hsupp] with y hy
        exact abs_sub_le_two_mul_N_mul_wfDiffSeminorm hK hN f hu hy
      have h2K : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      have hNB : 0 ≤ (N : ℝ) * wfDiffSeminorm K N 1 f := by positivity
      change |f u| ≤ _
      calc
        |f u| = |∫ y, (f u - f y) ∂μ| := congrArg abs hdiff
        _ ≤ ∫ y, |f u - f y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _y, (2 * (N : ℝ) * wfDiffSeminorm K N 1 f) ∂μ :=
            integral_mono_ae (integrable_wfStationaryLaw hK hN hp_pos hp_sum _)
              (integrable_wfStationaryLaw hK hN hp_pos hp_sum _) hbound
        _ = 2 * ((N : ℝ) * wfDiffSeminorm K N 1 f) := by
            rw [integral_const, probReal_univ, one_smul]; ring
        _ ≤ (K : ℝ) * ((N : ℝ) * wfDiffSeminorm K N 1 f) := mul_le_mul_of_nonneg_right h2K hNB
        _ = (K : ℝ) * (N : ℝ) * wfDiffSeminorm K N 1 f := by ring
  · change |f u| ≤ _
    rw [show f u = 0 from steinSol_of_notMem hK hN hp_pos hp_sum h hu, abs_zero]; positivity

end Papers.arxiv_2312_10831
