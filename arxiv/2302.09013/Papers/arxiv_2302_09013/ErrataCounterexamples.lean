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

public import Papers.arxiv_2302_09013.ProjectedMeanTesting

import all Papers.arxiv_2302_09013.MeanTesting
import all Papers.arxiv_2302_09013.ProjectedMeanTesting

/-!
# Counterexamples to Unscaled Mean-Testing Soundness Claims

Formal counterexamples on genuine `PMF (Hypergrid ...)` and `SampleAlg` carriers disproving the
two unscaled soundness claims in Xi Chen and Cassandra Marcussen, *"Uniformity Testing over
Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `erratum_mainfromprevious_false` (`main.tex:1446`): shows that for
  every constant `C`, there exist `n`, `ε ∈ (0, 1]`, and a product distribution `p` on the
  `n`-dimensional Boolean hypercube with `ε ≤ cubeMeanNorm p` and `ε ≤ biasNorm p` such that no
  sample-access algorithm of sample complexity at most `C * max (1 / (ε ^ 2 * √n)) (1 / ε)`
  achieves completeness `2 / 3` on uniform and soundness `2 / 3` on `p`.
- `erratum_projectedTestMean_unscaled_false` (`main.tex:260` vs. `main.tex:1506`): constructs an
  explicit uniform-side hypergrid (`n = 65536`, `m _ = 128`), `ε = 1 / 2`, and product
  distribution `p` satisfying `ε * √n ≤ biasNorm p` on which `projectedTestMeanAlg m ε` fails to
  reject with probability `2 / 3`.

## Main declarations

- `Papers.arxiv_2302_09013.erratum_mainfromprevious_false`
- `Papers.arxiv_2302_09013.erratum_projectedTestMean_unscaled_false`

## Source correspondence

- Section 5 (`main.tex:1446`): `erratum_mainfromprevious_false`
- Overview (`main.tex:260`) and Section 5 (`main.tex:1506`):
  `erratum_projectedTestMean_unscaled_false`

## Formalization Notes

Both declarations formalize the counterexamples demonstrating that the unscaled thresholds
`ε ≤ ‖μ(p)‖₂` (`main.tex:1446`) and `ε √n ≤ ‖μ(p)‖₂` (`main.tex:260`) require the additional
`√n` and `m` scaling factors proved in `MeanTesting.lean` and `ProjectedMeanTesting.lean`.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Private definitional equations for imported tester components -/

section PrivateUnfolding

private lemma innerSign_eq {ι : Type*} [Fintype ι]
    (x y : Hypergrid (fun _ : ι ↦ 2)) :
    innerSign x y = ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i) := by rfl

private lemma meanTesterSampleCount_eq {ι : Type*} [Fintype ι] (ε : ℝ) :
    meanTesterSampleCount (ι := ι) ε =
      max 40 ⌈400 * max (1 / ((min (max ε 0) 1) ^ 2 * √(Fintype.card ι : ℝ)))
        (1 / min (max ε 0) 1)⌉₊ := by rfl

private lemma meanTesterAlg_eq {ι : Type*} [Fintype ι] (ε : ℝ) :
    meanTesterAlg (ι := ι) ε =
      SampleAlg.ofBatch (meanTesterSampleCount (ι := ι) ε) fun xs ↦
        decide (uStat (fun x y ↦ (innerSign x y) ^ 2) xs ≤ 2 * (Fintype.card ι : ℝ) ∧
          uStat innerSign xs < (1 / 2 : ℝ) * (min (max ε 0) 1) ^ 2 * (Fintype.card ι : ℝ)) := by
  rfl

private lemma coarseTestSampleCount_eq {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    coarseTestSampleCount m =
      max 1 ⌈24 * (maxSide m : ℝ) *
        Real.log (12 * (Fintype.card ι : ℝ) * (maxSide m : ℝ))⌉₊ := by rfl

private lemma coarseTestAlg_eq {ι : Type*} [Fintype ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    coarseTestAlg m =
      SampleAlg.ofBatch (coarseTestSampleCount m)
        fun xs : Fin (coarseTestSampleCount m) → Hypergrid m ↦
          decide (∀ (i : ι) (a : ZMod (m i)),
            (coarseTestSampleCount m : ℝ) / (2 * (m i : ℝ)) ≤
                (∑ r : Fin (coarseTestSampleCount m),
                  if decide (xs r i = a) then (1 : ℝ) else 0) ∧
              (∑ r : Fin (coarseTestSampleCount m),
                  if decide (xs r i = a) then (1 : ℝ) else 0) ≤
                2 * (coarseTestSampleCount m : ℝ) / (m i : ℝ)) := by rfl

private lemma projectedTestMeanReps_eq {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    projectedTestMeanReps m = ⌈18 * Real.log (12 * (maxSide m : ℝ))⌉₊ := by rfl

private lemma projCubeDist_eq {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (p : PMF (Hypergrid m)) (k : Fin ((maxSide m) ^ 2)) :
    projCubeDist p k = p.bind (projCubeChannel (fun i ↦ pairOrder i k)) := by rfl

private lemma projectedTestMeanAlg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (ε : ℝ) :
    projectedTestMeanAlg m ε =
      (coarseTestAlg m).andThen (SampleAlg.allFin ((maxSide m) ^ 2) fun k ↦
        ((meanTesterAlg (ι := ι) (min (max ε 0) 1 / (2 * (maxSide m : ℝ)))).pullback
          (projCubeChannel (fun i ↦ pairOrder i k))).majorityVote
          (projectedTestMeanReps m)) := by rfl

private lemma toProbDist_projCubeChannel_eq {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (pairs : ∀ i : ι, ZMod (m i) × ZMod (m i)) (x : Hypergrid m)
    (z : Hypergrid (fun _ : ι ↦ 2)) :
    (projCubeChannel pairs x).toProbDist z =
      ∏ i : ι, (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist (z i) := by
  classical
  have hwt : IsProbDist (fun z : Hypergrid (fun _ : ι ↦ 2) ↦
      ∏ i : ι, (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist (z i)) := by
    refine ⟨fun z ↦ Finset.prod_nonneg fun i _ ↦ PMF.toProbDist_nonneg _ _, ?_⟩
    rw [← Fintype.prod_sum fun i b ↦
      (projCubeCoord (pairs i).1 (pairs i).2 (x i)).toProbDist b]
    exact Finset.prod_eq_one fun i _ ↦
      (projCubeCoord (pairs i).1 (pairs i).2 (x i)).isProbDist_toProbDist.sum_eq_one
  change (hwt.toPMF).toProbDist z = _
  exact hwt.toReal_toPMF_apply z

end PrivateUnfolding

/-! ### 2. Product distributions on `Hypergrid m` -/

section ProductHypergrid

private noncomputable def productHypergridWeight {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (w : ∀ i : ι, ZMod (m i) → ℝ) (x : Hypergrid m) : ℝ :=
  ∏ i : ι, w i (x i)

private lemma isProbDist_productHypergridWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (w : ∀ i : ι, ZMod (m i) → ℝ)
    (hw : ∀ i : ι, IsProbDist (w i)) :
    IsProbDist (productHypergridWeight w) := by
  refine ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ (hw i).nonneg (x i), ?_⟩
  simp only [productHypergridWeight]
  rw [← Fintype.prod_sum fun i a ↦ w i a]
  exact Finset.prod_eq_one fun i _ ↦ (hw i).sum_eq_one

private noncomputable def productHypergridPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (w : ∀ i : ι, ZMod (m i) → ℝ)
    (hw : ∀ i : ι, IsProbDist (w i)) : PMF (Hypergrid m) :=
  (isProbDist_productHypergridWeight w hw).toPMF

private lemma toProbDist_productHypergridPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (w : ∀ i : ι, ZMod (m i) → ℝ)
    (hw : ∀ i : ι, IsProbDist (w i)) (x : Hypergrid m) :
    (productHypergridPMF w hw).toProbDist x = ∏ i : ι, w i (x i) :=
  (isProbDist_productHypergridWeight w hw).toReal_toPMF_apply x

private lemma expectPMF_productHypergridPMF_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (w : ∀ i : ι, ZMod (m i) → ℝ)
    (hw : ∀ i : ι, IsProbDist (w i)) (g : ∀ i : ι, ZMod (m i) → ℝ) :
    expectPMF (productHypergridPMF w hw) (fun x ↦ ∏ i : ι, g i (x i)) =
      ∏ i : ι, ∑ a : ZMod (m i), w i a * g i a := by
  rw [expectPMF_def]
  simp_rw [toProbDist_productHypergridPMF, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i a ↦ w i a * g i a).symm

private lemma expectPMF_productHypergridPMF_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (w : ∀ i : ι, ZMod (m i) → ℝ)
    (hw : ∀ i : ι, IsProbDist (w i)) (i : ι) (f : ZMod (m i) → ℝ) :
    expectPMF (productHypergridPMF w hw) (fun x ↦ f (x i)) =
      ∑ a : ZMod (m i), w i a * f a := by
  let g : ∀ j : ι, ZMod (m j) → ℝ := fun j b ↦ if h : j = i then f (h ▸ b) else 1
  have hpt : (fun x : Hypergrid m ↦ f (x i)) = fun x ↦ ∏ j : ι, g j (x j) := by
    ext x
    symm
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g, hji]
    · intro hi; exact absurd (mem_univ i) hi
  rw [hpt, expectPMF_productHypergridPMF_prod, Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hji
    simp only [g, hji, ↓reduceDIte, mul_one]
    exact (hw j).sum_eq_one
  · intro hi; exact absurd (mem_univ i) hi

private lemma coordMarginal_productHypergridPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (w : ∀ i : ι, ZMod (m i) → ℝ)
    (hw : ∀ i : ι, IsProbDist (w i)) (i : ι) (a : ZMod (m i)) :
    coordMarginal (productHypergridPMF w hw) i a = w i a := by
  classical
  rw [coordMarginal_def]
  have h1 : ((productHypergridPMF w hw).map (fun x : Hypergrid m ↦ x i)).toProbDist a =
      expectPMF ((productHypergridPMF w hw).map (fun x : Hypergrid m ↦ x i))
        (fun b : ZMod (m i) ↦ if b = a then (1 : ℝ) else 0) := by
    rw [expectPMF_def]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  rw [h1, expectPMF_map,
    expectPMF_productHypergridPMF_single w hw i (fun b ↦ if b = a then (1 : ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

private lemma expectPMF_productHypergridPMF_pair_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ZMod 2 → ℝ) (hw : ∀ i : ι, IsProbDist (w i))
    {i j : ι} (hij : i ≠ j) (f g : ZMod 2 → ℝ) :
    expectPMF (productHypergridPMF w hw) (fun x ↦ f (x i) * g (x j)) =
      (∑ a : ZMod 2, w i a * f a) * (∑ b : ZMod 2, w j b * g b) := by
  let h : ι → ZMod 2 → ℝ := fun l b ↦ if l = i then f b else if l = j then g b else 1
  have hpt : (fun x : Hypergrid (fun _ : ι ↦ 2) ↦ f (x i) * g (x j)) =
      fun x ↦ ∏ l : ι, h l (x l) := by
    ext x
    symm
    rw [← Finset.mul_prod_erase univ _ (mem_univ i),
      ← Finset.mul_prod_erase (univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
    have hrest : ∏ l ∈ (univ.erase i).erase j, h l (x l) = 1 :=
      Finset.prod_eq_one fun l hl ↦ by
        have hl1 := Finset.mem_erase.mp hl
        have hl2 := Finset.mem_erase.mp hl1.2
        simp [h, hl1.1, hl2.1]
    rw [hrest, mul_one]
    simp [h, hij.symm]
  rw [hpt, expectPMF_productHypergridPMF_prod]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have hrest : ∏ l ∈ (univ.erase i).erase j, ∑ a : ZMod 2, w l a * h l a = 1 :=
    Finset.prod_eq_one fun l hl ↦ by
      have hl1 := Finset.mem_erase.mp hl
      have hl2 := Finset.mem_erase.mp hl1.2
      simp only [h, hl2.1, hl1.1, ↓reduceIte, mul_one]
      exact (hw l).sum_eq_one
  rw [hrest, mul_one]
  simp [h, hij.symm]

private lemma projCubeDist_productHypergridPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (w : ∀ i : ι, ZMod (m i) → ℝ)
    (hw : ∀ i : ι, IsProbDist (w i)) (k : Fin ((maxSide m) ^ 2)) :
    ∃ (v : ι → ZMod 2 → ℝ) (hv : ∀ i : ι, IsProbDist (v i)),
      projCubeDist (productHypergridPMF w hw) k = productHypergridPMF v hv := by
  let v : ι → ZMod 2 → ℝ := fun i b ↦
    ∑ a : ZMod (m i), w i a *
      (projCubeCoord (pairOrder i k).1 (pairOrder i k).2 a).toProbDist b
  have hv : ∀ i : ι, IsProbDist (v i) := fun i ↦ by
    refine ⟨fun b ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg ((hw i).nonneg a) (PMF.toProbDist_nonneg _ _), ?_⟩
    dsimp [v]
    rw [Finset.sum_comm]
    calc ∑ a : ZMod (m i), ∑ b : ZMod 2, w i a *
          (projCubeCoord (pairOrder i k).1 (pairOrder i k).2 a).toProbDist b
        = ∑ a : ZMod (m i), w i a * ∑ b : ZMod 2,
            (projCubeCoord (pairOrder i k).1 (pairOrder i k).2 a).toProbDist b :=
          Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a : ZMod (m i), w i a := Finset.sum_congr rfl fun a _ ↦ by
          rw [(projCubeCoord _ _ _).isProbDist_toProbDist.sum_eq_one, mul_one]
      _ = 1 := (hw i).sum_eq_one
  refine ⟨v, hv, ?_⟩
  apply (probDistEquivPMF _).symm.injective
  ext z
  simp only [probDistEquivPMF_symm_apply]
  rw [projCubeDist_eq, PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ z)]
  have hterm (x : Hypergrid m) :
      ((productHypergridPMF w hw) x *
        (projCubeChannel (fun i ↦ pairOrder i k) x) z).toReal =
        ∏ i : ι, w i (x i) *
          (projCubeCoord (pairOrder i k).1 (pairOrder i k).2 (x i)).toProbDist (z i) := by
    rw [ENNReal.toReal_mul, ← PMF.toProbDist_apply, ← PMF.toProbDist_apply,
      toProbDist_productHypergridPMF, toProbDist_projCubeChannel_eq,
      ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun i a ↦ w i a *
    (projCubeCoord (pairOrder i k).1 (pairOrder i k).2 a).toProbDist (z i)).symm,
    toProbDist_productHypergridPMF]

end ProductHypergrid

/-! ### 3. Counterexample 1: unscaled `meanTesterAlg` (`erratum_mainfromprevious_false`) -/

section MainFromPreviousErratum

private lemma four_mul_sq_tvDistPMF_le_chiSq {α : Type*} [Fintype α]
    (P Q : PMF α) (hQ : ∀ x, 0 < Q.toProbDist x) :
    4 * (tvDistPMF P Q) ^ 2 ≤ (∑ x : α, (P.toProbDist x) ^ 2 / Q.toProbDist x) - 1 := by
  have htv : 2 * tvDistPMF P Q = ∑ x : α, |P.toProbDist x - Q.toProbDist x| := by
    rw [tvDistPMF_def]; ring
  have hrew : ∑ x : α, |P.toProbDist x - Q.toProbDist x| =
      ∑ x : α, √(Q.toProbDist x) * (|P.toProbDist x - Q.toProbDist x| / √(Q.toProbDist x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsq_pos : 0 < √(Q.toProbDist x) := Real.sqrt_pos.mpr (hQ x)
    field_simp [hsq_pos.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset α)
    (fun x ↦ √(Q.toProbDist x))
    (fun x ↦ |P.toProbDist x - Q.toProbDist x| / √(Q.toProbDist x))
  rw [← hrew, ← htv, mul_pow] at hcs
  have hqsum : ∑ x : α, (√(Q.toProbDist x)) ^ 2 = 1 := by
    calc ∑ x : α, (√(Q.toProbDist x)) ^ 2 = ∑ x : α, Q.toProbDist x :=
          Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (hQ x).le
      _ = 1 := Q.isProbDist_toProbDist.sum_eq_one
  have hchisum :
      ∑ x : α, (|P.toProbDist x - Q.toProbDist x| / √(Q.toProbDist x)) ^ 2 =
        (∑ x : α, (P.toProbDist x) ^ 2 / Q.toProbDist x) - 1 := by
    have hterm (x : α) :
        (|P.toProbDist x - Q.toProbDist x| / √(Q.toProbDist x)) ^ 2 =
          (P.toProbDist x) ^ 2 / Q.toProbDist x - 2 * P.toProbDist x + Q.toProbDist x := by
      have hqx := hQ x
      rw [div_pow, sq_abs, Real.sq_sqrt hqx.le]
      field_simp [hqx.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      P.isProbDist_toProbDist.sum_eq_one, Q.isProbDist_toProbDist.sum_eq_one]
    ring
  rw [hqsum, one_mul, hchisum] at hcs
  linarith

private lemma iid_chiSq_cube_product {N n : ℕ} {δ : ℝ}
    (w : Fin n → ZMod 2 → ℝ) (hw : ∀ i, IsProbDist (w i))
    (hw_eq : ∀ i b, w i b = (1 + zmodTwoSign b * δ) / 2) :
    let p := productHypergridPMF w hw
    let u := uniformPMF (Hypergrid (fun _ : Fin n ↦ 2))
    (∀ xs : Fin N → Hypergrid (fun _ : Fin n ↦ 2), 0 < (iidPMF N u).toProbDist xs) ∧
      ∑ xs : Fin N → Hypergrid (fun _ : Fin n ↦ 2),
        ((iidPMF N p).toProbDist xs) ^ 2 / (iidPMF N u).toProbDist xs =
          (1 + δ ^ 2) ^ (N * n) := by
  intro p u
  have hu_pt (x : Hypergrid (fun _ : Fin n ↦ 2)) :
      u.toProbDist x = ∏ _i : Fin n, (1 / 2 : ℝ) := by
    rw [toProbDist_uniformPMF_hypergrid]
    simp [Finset.prod_const, one_div]
  have hu_pos : ∀ xs : Fin N → Hypergrid (fun _ : Fin n ↦ 2),
      0 < (iidPMF N u).toProbDist xs := fun xs ↦ by
    rw [toProbDist_iidPMF]
    exact Finset.prod_pos fun r _ ↦ by rw [hu_pt]; positivity
  refine ⟨hu_pos, ?_⟩
  have hterm (xs : Fin N → Hypergrid (fun _ : Fin n ↦ 2)) :
      ((iidPMF N p).toProbDist xs) ^ 2 / (iidPMF N u).toProbDist xs =
        ∏ r : Fin N, ∏ i : Fin n, ((w i (xs r i)) ^ 2 / (1 / 2 : ℝ)) := by
    rw [toProbDist_iidPMF, toProbDist_iidPMF]
    dsimp only [p]
    simp_rw [toProbDist_productHypergridPMF, hu_pt]
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp_rw [hterm]
  have hprod_sum :
      (∏ _r : Fin N, ∑ x : Hypergrid (fun _ : Fin n ↦ 2),
        ∏ i : Fin n, ((w i (x i)) ^ 2 / (1 / 2 : ℝ))) =
      ∑ xs : Fin N → Hypergrid (fun _ : Fin n ↦ 2),
        ∏ r : Fin N, ∏ i : Fin n, ((w i (xs r i)) ^ 2 / (1 / 2 : ℝ)) :=
    Fintype.prod_sum fun (_ : Fin N) (x : Hypergrid (fun _ : Fin n ↦ 2)) ↦
      ∏ i : Fin n, ((w i (x i)) ^ 2 / (1 / 2 : ℝ))
  rw [← hprod_sum]
  have hsingle (i : Fin n) :
      ∑ b : ZMod 2, (w i b) ^ 2 / (1 / 2 : ℝ) = 1 + δ ^ 2 := by
    rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide),
      hw_eq i 0, hw_eq i 1, zmodTwoSign_zero, zmodTwoSign_one]
    ring
  have hinner : ∑ x : Hypergrid (fun _ : Fin n ↦ 2),
      ∏ i : Fin n, ((w i (x i)) ^ 2 / (1 / 2 : ℝ)) = (1 + δ ^ 2) ^ n := by
    rw [← Fintype.prod_sum fun i b ↦ (w i b) ^ 2 / (1 / 2 : ℝ)]
    simp_rw [hsingle]
    simp [Finset.prod_const]
  simp_rw [hinner]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm n N]

/-- Counterexample disproving the unscaled Boolean hypercube mean-testing claim: for every
constant `C`, there exist dimension `n ≥ 1`, parameter `ε ∈ (0, 1]`, and a distribution `p` on
`Hypergrid (fun _ : Fin n ↦ 2)` satisfying both `ε ≤ cubeMeanNorm p` and `ε ≤ biasNorm p` such
that no sample algorithm using at most `C * max (1 / (ε ^ 2 * √n)) (1 / ε)` samples simultaneously
achieves acceptance probability at least `2 / 3` on uniform and rejection probability at least
`2 / 3` on `p`. -/
theorem erratum_mainfromprevious_false :
    ∀ C : ℝ, ∃ (n : ℕ) (_ : NeZero n) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧
      ∃ p : PMF (Hypergrid (fun _ : Fin n ↦ 2)),
        ε ≤ cubeMeanNorm p ∧ ε ≤ biasNorm p ∧
        ∀ A : SampleAlg (Hypergrid (fun _ : Fin n ↦ 2)),
          (A.sampleCost : ℝ) ≤ C * max (1 / (ε ^ 2 * √(n : ℝ))) (1 / ε) →
          ¬ ((2 / 3 : ℝ) ≤ A.acceptProb (uniformPMF (Hypergrid (fun _ : Fin n ↦ 2))) ∧
             (2 / 3 : ℝ) ≤ A.rejectProb p) := by
  intro C
  let C₁ : ℝ := max C 1
  have hC_le : C ≤ C₁ := le_max_left C 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  let ε : ℝ := 1 / (20 * C₁)
  have hε_pos : 0 < ε := by positivity
  have hε_le_20 : ε ≤ 1 / 20 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hε_le1 : ε ≤ 1 := hε_le_20.trans (by norm_num)
  let n : ℕ := ⌈1 / ε ^ 2⌉₊ + 1
  have hn_ne : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have hn_ge : 1 / ε ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let δ : ℝ := ε / √(n : ℝ)
  have hsqrt_ge1 : 1 ≤ √(n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge1
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := (div_le_self hε_pos.le hsqrt_ge1).trans hε_le1
  let w : Fin n → ZMod 2 → ℝ := fun _ b ↦ (1 + zmodTwoSign b * δ) / 2
  have hw : ∀ i, IsProbDist (w i) := fun i ↦ by
    refine ⟨fun b ↦ ?_, ?_⟩
    · dsimp [w]
      have hle : |zmodTwoSign b * δ| ≤ 1 := by
        rw [abs_mul, abs_zmodTwoSign, one_mul, abs_of_pos hδ_pos]; exact hδ_le1
      linarith [(abs_le.mp hle).1]
    · rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      dsimp [w]
      rw [zmodTwoSign_zero, zmodTwoSign_one]
      ring
  let p : PMF (Hypergrid (fun _ : Fin n ↦ 2)) := productHypergridPMF w hw
  have hmean_i (i : Fin n) : cubeCoordMean p i = δ := by
    rw [cubeCoordMean_def]
    dsimp [p]
    rw [coordMarginal_productHypergridPMF, coordMarginal_productHypergridPMF]
    dsimp [w]
    rw [zmodTwoSign_one, zmodTwoSign_zero]
    ring
  have hsq_p : cubeMeanNormSq p = ε ^ 2 := by
    rw [cubeMeanNormSq_def]
    simp_rw [hmean_i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [δ]
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hcube_norm : ε ≤ cubeMeanNorm p := by
    rw [cubeMeanNorm_def, hsq_p, Real.sqrt_sq hε_pos.le]
  have hbias_norm : ε ≤ biasNorm p := by
    rw [biasNorm_def]
    refine (Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt ?_)
    rw [biasNormSq_eq_two_mul_cubeMeanNormSq, hsq_p]
    nlinarith [sq_nonneg ε]
  refine ⟨n, hn_ne, ε, hε_pos, hε_le1, p, hcube_norm, hbias_norm, ?_⟩
  intro A hcost ⟨hacc_u, hrej_p⟩
  let u := uniformPMF (Hypergrid (fun _ : Fin n ↦ 2))
  have hinv_le : 1 / (ε ^ 2 * √(n : ℝ)) ≤ 1 / ε := by
    have hinv_sq : (1 / ε) ^ 2 ≤ (n : ℝ) := by
      simpa [one_div, inv_pow] using hn_ge
    have hinv_le_sqrt : 1 / ε ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / ε)]
      exact Real.sqrt_le_sqrt hinv_sq
    have h1_le : 1 ≤ ε * √(n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hinv_le_sqrt hε_pos.le
      have heq : ε * (1 / ε) = 1 := by field_simp [hε_pos.ne']
      linarith
    have hε_le : ε ≤ ε ^ 2 * √(n : ℝ) := by nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hε_le
  have hmax_eq : max (1 / (ε ^ 2 * √(n : ℝ))) (1 / ε) = 1 / ε := max_eq_right hinv_le
  let N : ℕ := A.sampleCost
  have hN_le : (N : ℝ) ≤ C₁ * (1 / ε) := by
    rw [hmax_eq] at hcost
    exact hcost.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  have hNε_le : (N : ℝ) * ε ^ 2 ≤ 1 / 20 := by
    have hprod : (N : ℝ) ≤ 20 * C₁ ^ 2 := by
      refine hN_le.trans_eq ?_
      dsimp [ε]
      field_simp [hC₁_pos.ne']
    calc (N : ℝ) * ε ^ 2 ≤ (20 * C₁ ^ 2) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (sq_nonneg ε)
      _ = 1 / 20 := by
          dsimp [ε]
          field_simp [hC₁_pos.ne']
  have hN_n_δ : ((N * n : ℕ) : ℝ) * δ ^ 2 ≤ 1 / 20 := by
    rw [Nat.cast_mul]
    have h1 : (n : ℝ) * δ ^ 2 = ε ^ 2 := by
      dsimp [δ]
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    rw [mul_assoc, h1]
    exact hNε_le
  obtain ⟨hu_pos, hchi⟩ := iid_chiSq_cube_product (N := N) w hw (fun _ _ ↦ rfl)
  have htv_sq : 4 * (tvDistPMF (iidPMF N p) (iidPMF N u)) ^ 2 ≤
      Real.exp (1 / 20 : ℝ) - 1 := by
    have hcs := (four_mul_sq_tvDistPMF_le_chiSq (iidPMF N p) (iidPMF N u) hu_pos).trans_eq
      (congrArg (· - 1) hchi)
    have hexp : (1 + δ ^ 2) ^ (N * n) ≤ Real.exp (1 / 20 : ℝ) := by
      calc (1 + δ ^ 2) ^ (N * n)
          ≤ (Real.exp (δ ^ 2)) ^ (N * n) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (δ ^ 2)]) _
        _ = Real.exp (((N * n : ℕ) : ℝ) * δ ^ 2) := (Real.exp_nat_mul (δ ^ 2) (N * n)).symm
        _ ≤ Real.exp (1 / 20 : ℝ) := Real.exp_le_exp.mpr hN_n_δ
    linarith
  have hexp_20 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
    have h1 : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 20 : ℝ)]
    have hprod : Real.exp (1 / 20 : ℝ) * Real.exp (-1 / 20 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 20 : ℝ)]
  have htv_lt : tvDistPMF (iidPMF N p) (iidPMF N u) < 1 / 3 := by
    have hsq_lt : (tvDistPMF (iidPMF N p) (iidPMF N u)) ^ 2 < (1 / 3 : ℝ) ^ 2 := by linarith
    nlinarith [tvDistPMF_nonneg (iidPMF N p) (iidPMF N u)]
  have hacc_p : A.acceptProb p ≤ 1 / 3 := by
    linarith [A.acceptProb_add_rejectProb p]
  have hdiff : 1 / 3 ≤ |A.acceptProb p - A.acceptProb u| := by
    have h1 : 1 / 3 ≤ A.acceptProb u - A.acceptProb p := by linarith
    exact h1.trans (by rw [← neg_sub]; exact neg_le_abs _)
  have htv_ge := A.abs_acceptProb_sub_le_tvDist_iidPMF (le_refl N) p u
  linarith

end MainFromPreviousErratum

/-! ### 4. Counterexample 2: unscaled `projectedTestMeanAlg`
(`erratum_projectedTestMean_unscaled_false`) -/

section ProjectedTestMeanUnscaledErratum

private def zmod128Sign (b : ZMod 128) : ℝ :=
  if b.val % 2 = 0 then 1 else -1

private lemma zmod128Sign_sq (b : ZMod 128) : (zmod128Sign b) ^ 2 = 1 := by
  dsimp [zmod128Sign]
  split_ifs <;> norm_num

private lemma abs_zmod128Sign (b : ZMod 128) : |zmod128Sign b| = 1 := by
  dsimp [zmod128Sign]
  split_ifs <;> norm_num

private lemma zmod128Sign_add_one (b : ZMod 128) : zmod128Sign (b + 1) = -zmod128Sign b := by
  have hmod : (b + 1).val % 2 = (b.val + 1) % 2 := by
    rw [ZMod.val_add, show (1 : ZMod 128).val = 1 by rfl]
    exact Nat.mod_mod_of_dvd (b.val + 1) (by norm_num : 2 ∣ 128)
  dsimp [zmod128Sign]
  rw [hmod]
  have hpar : b.val % 2 = 0 ∨ b.val % 2 = 1 := Nat.mod_two_eq_zero_or_one b.val
  rcases hpar with h | h
  · have h1 : (b.val + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h0 : (b.val + 1) % 2 = 0 := by omega
    have hne : b.val % 2 ≠ 0 := by omega
    simp only [hne, h0, ↓reduceIte]
    norm_num

private lemma sum_zmod128Sign : ∑ b : ZMod 128, zmod128Sign b = 0 := by
  have hshift : ∑ b : ZMod 128, zmod128Sign b = ∑ b : ZMod 128, zmod128Sign (b + 1) :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod 128)) zmod128Sign).symm
  have hneg : ∑ b : ZMod 128, zmod128Sign (b + 1) = -∑ b : ZMod 128, zmod128Sign b := by
    simp_rw [zmod128Sign_add_one, Finset.sum_neg_distrib]
  linarith

private lemma card_zmod128_even_odd :
    (univ.filter fun b : ZMod 128 ↦ b.val % 2 = 0).card = 64 ∧
      (univ.filter fun b : ZMod 128 ↦ b.val % 2 = 1).card = 64 := by
  have hsum_even : ∑ b : ZMod 128, (1 + zmod128Sign b) = 128 := by
    rw [Finset.sum_add_distrib, sum_zmod128Sign, add_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
    norm_num
  have hind_even (b : ZMod 128) :
      1 + zmod128Sign b = if b.val % 2 = 0 then (2 : ℝ) else 0 := by
    dsimp [zmod128Sign]
    split_ifs <;> norm_num
  simp_rw [hind_even] at hsum_even
  have heven_r : ((univ.filter fun b : ZMod 128 ↦ b.val % 2 = 0).card : ℝ) = 64 := by
    have h1 : ∑ b ∈ univ.filter (fun b : ZMod 128 ↦ b.val % 2 = 0), (2 : ℝ) = 128 := by
      simpa only [Finset.sum_ite, Finset.sum_const_zero, add_zero] using hsum_even
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have heven : (univ.filter fun b : ZMod 128 ↦ b.val % 2 = 0).card = 64 := by
    exact_mod_cast heven_r
  have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod 128)))
    (fun b ↦ b.val % 2 = 0)
  rw [Finset.card_univ, ZMod.card, heven] at hpart
  have hodd_eq : univ.filter (fun b : ZMod 128 ↦ ¬ b.val % 2 = 0) =
      univ.filter (fun b : ZMod 128 ↦ b.val % 2 = 1) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hodd_eq] at hpart
  exact ⟨heven, by omega⟩

private lemma expectPMF_iidPMF_exp_sum_indicator' {α : Type*} [Fintype α]
    (N : ℕ) (p : PMF α) (ind : α → Bool) (t : ℝ) :
    expectPMF (iidPMF N p)
        (fun xs ↦ Real.exp (t * ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0)) =
      (1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) * (Real.exp t - 1)) ^ N := by
  have hrew :
      (fun xs : Fin N → α ↦ Real.exp (t * ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0)) =
        fun xs ↦ ∏ r : Fin N, Real.exp (t * if ind (xs r) then (1 : ℝ) else 0) := by
    ext xs; rw [Finset.mul_sum, Real.exp_sum]
  rw [hrew, expectPMF_iidPMF_prod (N := N) p
    (fun _ x ↦ Real.exp (t * if ind x then (1 : ℝ) else 0))]
  have h1 : ∀ _r : Fin N,
      expectPMF p (fun x ↦ Real.exp (t * if ind x then (1 : ℝ) else 0)) =
        1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) * (Real.exp t - 1) := fun _ ↦ by
    have hpt : (fun x : α ↦ Real.exp (t * if ind x then (1 : ℝ) else 0)) =
        fun x ↦ 1 + (Real.exp t - 1) * (if ind x then (1 : ℝ) else 0) := by
      ext x; cases ind x <;> simp
    rw [hpt, expectPMF_add, expectPMF_const, expectPMF_const_mul]; ring
  rw [Finset.prod_congr rfl fun r _ ↦ h1 r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma probEvent_iidPMF_count_ge_of_le {α : Type*} [Fintype α]
    (N : ℕ) (p : PMF α) (ind : α → Bool) {μ₁ b : ℝ} (hμ₁ : 0 ≤ μ₁)
    (hq : expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) ≤ μ₁) :
    probEvent (iidPMF N p)
      (univ.filter fun xs : Fin N → α ↦
        b ≤ ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0) ≤
      Real.exp ((N : ℝ) * μ₁ * (61 / 64) - (3 / 5) * b) := by
  let S : (Fin N → α) → ℝ := fun xs ↦ ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0
  let E := univ.filter fun xs : Fin N → α ↦ b ≤ S xs
  have hexp_bound : Real.exp (3 / 5 : ℝ) ≤ 125 / 64 := by
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have hprod : Real.exp (1 / 5 : ℝ) * Real.exp (-1 / 5 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by nlinarith [Real.exp_pos (1 / 5 : ℝ)]
    have h3 : Real.exp (3 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [Real.exp_pos (1 / 5 : ℝ), sq_nonneg (Real.exp (1 / 5 : ℝ))]
  have hmarkov := probEvent_le_expectPMF_div_of_nonneg (iidPMF N p)
    (f := fun xs ↦ Real.exp ((3 / 5 : ℝ) * S xs)) (fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos ((3 / 5 : ℝ) * b)) E
    (fun xs hxs ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hxs).2 (by norm_num)))
  refine hmarkov.trans ?_
  rw [expectPMF_iidPMF_exp_sum_indicator']
  have hexp_ge : 0 ≤ Real.exp (3 / 5 : ℝ) - 1 := by
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ 3 / 5 by norm_num)]
  have hq0 : 0 ≤ expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) :=
    expectPMF_nonneg p fun x ↦ by cases ind x <;> norm_num
  have hpow :
      (1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) * (Real.exp (3 / 5 : ℝ) - 1)) ^ N ≤
        Real.exp ((N : ℝ) * (μ₁ * (61 / 64))) := by
    have hle1 : 1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) *
        (Real.exp (3 / 5 : ℝ) - 1) ≤ 1 + μ₁ * (61 / 64) := by
      have h1 : Real.exp (3 / 5 : ℝ) - 1 ≤ 61 / 64 := by linarith
      nlinarith
    calc _ ≤ (Real.exp (μ₁ * (61 / 64))) ^ N :=
          pow_le_pow_left₀ (by nlinarith)
            (le_trans hle1 (by linarith [Real.add_one_le_exp (μ₁ * (61 / 64))])) N
      _ = _ := (Real.exp_nat_mul _ N).symm
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  linarith

private lemma probEvent_iidPMF_count_le_of_ge {α : Type*} [Fintype α]
    (N : ℕ) (p : PMF α) (ind : α → Bool) {μ₀ b : ℝ}
    (hq : μ₀ ≤ expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0)) :
    probEvent (iidPMF N p)
      (univ.filter fun xs : Fin N → α ↦
        (∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0) ≤ b) ≤
      Real.exp ((1 / 2 : ℝ) * b - (N : ℝ) * μ₀ / 3) := by
  let S : (Fin N → α) → ℝ := fun xs ↦ ∑ r : Fin N, if ind (xs r) then (1 : ℝ) else 0
  let E := univ.filter fun xs : Fin N → α ↦ S xs ≤ b
  have hexp_bound : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
  have hmarkov := probEvent_le_expectPMF_div_of_nonneg (iidPMF N p)
    (f := fun xs ↦ Real.exp ((-1 / 2 : ℝ) * S xs)) (fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos ((-1 / 2 : ℝ) * b)) E
    (fun xs hxs ↦ Real.exp_le_exp.mpr (by linarith [(Finset.mem_filter.mp hxs).2]))
  refine hmarkov.trans ?_
  rw [expectPMF_iidPMF_exp_sum_indicator']
  have hq0 : 0 ≤ expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) :=
    expectPMF_nonneg p fun x ↦ by cases ind x <;> norm_num
  have hq1 : expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) ≤ 1 :=
    expectPMF_le_of_le p fun x ↦ by cases ind x <;> norm_num
  have hneg : Real.exp (-1 / 2 : ℝ) - 1 ≤ -1 / 3 := by linarith
  have hpow :
      (1 + expectPMF p (fun x ↦ if ind x then (1 : ℝ) else 0) * (Real.exp (-1 / 2 : ℝ) - 1)) ^ N ≤
        Real.exp ((N : ℝ) * (-μ₀ / 3)) := by
    calc _ ≤ (Real.exp (-μ₀ / 3)) ^ N :=
          pow_le_pow_left₀ (by nlinarith [Real.exp_pos (-1 / 2 : ℝ)])
            (le_trans (by nlinarith) (Real.add_one_le_exp (-μ₀ / 3))) N
      _ = _ := (Real.exp_nat_mul _ N).symm
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  linarith

private lemma probEvent_union_le' {α : Type*} [DecidableEq α] (p : PMF α) (E₁ E₂ : Finset α) :
    probEvent p (E₁ ∪ E₂) ≤ probEvent p E₁ + probEvent p E₂ := by
  rw [probEvent_def, probEvent_def, probEvent_def]
  have hui := Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := fun x ↦ p.toProbDist x)
  have hinter : 0 ≤ ∑ x ∈ E₁ ∩ E₂, p.toProbDist x :=
    Finset.sum_nonneg fun x _ ↦ p.toProbDist_nonneg x
  linarith

private lemma probEvent_subset_le' {α : Type*} (p : PMF α) {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    probEvent p E₁ ≤ probEvent p E₂ := by
  rw [probEvent_def, probEvent_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ p.toProbDist_nonneg x

private lemma probEvent_biUnion_le' {α β : Type*} [DecidableEq α]
    (p : PMF α) (s : Finset β) (E : β → Finset α) :
    probEvent p (s.biUnion E) ≤ ∑ b ∈ s, probEvent p (E b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probEvent_def]
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    exact (probEvent_union_le' p (E b) (s.biUnion E)).trans (add_le_add le_rfl ih)

private lemma meanTester_acceptProb_product_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 65536) (v : ι → ZMod 2 → ℝ) (hv : ∀ i, IsProbDist (v i))
    (hmu : cubeMeanNormSq (productHypergridPMF v hv) ≤ 1 / 900) :
    (2 / 3 : ℝ) ≤ (meanTesterAlg (ι := ι) (1 / 512)).acceptProb (productHypergridPMF v hv) := by
  let q := productHypergridPMF v hv
  let N : ℕ := meanTesterSampleCount (ι := ι) (1 / 512)
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_eq : n = 65536 := by dsimp [n]; rw [hcard]; norm_num
  have hN_ge : 409600 ≤ N := by
    have hε0 : min (max (1 / 512 : ℝ) 0) 1 = 1 / 512 := by norm_num
    have hsqrt : √n = 256 := by
      rw [hn_eq, show (65536 : ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h400 : 409600 = ⌈400 * max (1 / ((min (max (1 / 512 : ℝ) 0) 1) ^ 2 * √n))
        (1 / min (max (1 / 512 : ℝ) 0) 1)⌉₊ := by
      rw [hε0, hsqrt]
      norm_num
    rw [show N = meanTesterSampleCount (ι := ι) (1 / 512) from rfl, meanTesterSampleCount_eq]
    exact h400.le.trans (le_max_right 40 _)
  have hN_r : (409600 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNm1_r : (409599 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hNN_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  let μ_vec : ι → ℝ := cubeCoordMean q
  let μ : ℝ := cubeMeanNormSq q
  have hμ_eq : μ = ∑ i : ι, (μ_vec i) ^ 2 := cubeMeanNormSq_def q
  let covMat : ι → ι → ℝ := fun i j ↦ expectPMF q (fun x ↦ zmodTwoSign (x i) * zmodTwoSign (x j))
  let V_mat : ι → ι → ℝ := fun i j ↦ covMat i j - μ_vec i * μ_vec j
  have hcov_diag (i : ι) : covMat i i = 1 := by
    dsimp [covMat]
    have h1 : (fun x : Hypergrid (fun _ : ι ↦ 2) ↦ zmodTwoSign (x i) * zmodTwoSign (x i)) =
        fun _ ↦ (1 : ℝ) := by
      ext x; rw [← sq, sq_zmodTwoSign]
    rw [h1, expectPMF_const]
  have hcov_off {i j : ι} (hij : i ≠ j) : covMat i j = μ_vec i * μ_vec j := by
    dsimp [covMat, μ_vec, q]
    rw [expectPMF_productHypergridPMF_pair_ne v hv hij]
    rw [cubeCoordMean_eq_expectPMF, cubeCoordMean_eq_expectPMF,
      expectPMF_productHypergridPMF_single, expectPMF_productHypergridPMF_single]
  have hV_off {i j : ι} (hij : i ≠ j) : V_mat i j = 0 := by
    dsimp [V_mat]; rw [hcov_off hij, sub_self]
  have hV_diag (i : ι) : V_mat i i = 1 - (μ_vec i) ^ 2 := by
    dsimp [V_mat]; rw [hcov_diag i, sq]
  have hK1Z (x : Hypergrid (fun _ : ι ↦ 2)) :
      expectPMF q (innerSign x) = ∑ i : ι, zmodTwoSign (x i) * μ_vec i := by
    have hfn : innerSign x = fun y ↦ ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i) := by
      ext y; exact innerSign_eq x y
    rw [hfn, expectPMF_def]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [μ_vec]
    rw [cubeCoordMean_eq_expectPMF, expectPMF_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hEZ : expectPMF q (fun x ↦ expectPMF q (innerSign x)) = μ := by
    simp_rw [hK1Z]
    rw [expectPMF_def, hμ_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∑ x : Hypergrid (fun _ : ι ↦ 2), q.toProbDist x * (zmodTwoSign (x i) * μ_vec i) =
        (∑ x : Hypergrid (fun _ : ι ↦ 2), q.toProbDist x * zmodTwoSign (x i)) * μ_vec i := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have h2 : ∑ x : Hypergrid (fun _ : ι ↦ 2), q.toProbDist x * zmodTwoSign (x i) = μ_vec i := by
      rw [← expectPMF_def, ← cubeCoordMean_eq_expectPMF]
    rw [h1, h2, sq]
  have hV_expect (i j : ι) :
      expectPMF q (fun x ↦ (zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) =
        V_mat i j := by
    have hpt : (fun x : Hypergrid (fun _ : ι ↦ 2) ↦
          (zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) =
        fun x ↦ zmodTwoSign (x i) * zmodTwoSign (x j) - μ_vec i * zmodTwoSign (x j) -
          μ_vec j * zmodTwoSign (x i) + μ_vec i * μ_vec j := by ext x; ring
    rw [hpt, expectPMF_add, expectPMF_sub, expectPMF_sub, expectPMF_const_mul,
      expectPMF_const_mul, expectPMF_const, ← cubeCoordMean_eq_expectPMF,
      ← cubeCoordMean_eq_expectPMF]
    change covMat i j - μ_vec i * μ_vec j - μ_vec j * μ_vec i + μ_vec i * μ_vec j = V_mat i j
    dsimp [V_mat]; ring
  have hZ_term1 : expectPMF q (fun x ↦ (expectPMF q (innerSign x) - μ) ^ 2) ≤ μ := by
    have hpt (x : Hypergrid (fun _ : ι ↦ 2)) :
        expectPMF q (innerSign x) - μ = ∑ i : ι, (zmodTwoSign (x i) - μ_vec i) * μ_vec i := by
      rw [hK1Z x, hμ_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq (x : Hypergrid (fun _ : ι ↦ 2)) :
        (expectPMF q (innerSign x) - μ) ^ 2 = ∑ i : ι, ∑ j : ι,
          ((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) *
            (μ_vec i * μ_vec j) := by
      rw [hpt x, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have heq : expectPMF q (fun x ↦ (expectPMF q (innerSign x) - μ) ^ 2) =
        ∑ i : ι, ∑ j : ι, V_mat i j * (μ_vec i * μ_vec j) := by
      simp_rw [hsq]; rw [expectPMF_def]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hV_expect i j, expectPMF_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [heq]
    have hdiag : ∑ i : ι, ∑ j : ι, V_mat i j * (μ_vec i * μ_vec j) =
        ∑ i : ι, (1 - (μ_vec i) ^ 2) * (μ_vec i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [hV_diag i, sq]
      · intro j _ hji; rw [hV_off hji.symm, zero_mul]
      · intro hi; exact absurd (mem_univ i) hi
    rw [hdiag, hμ_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg (μ_vec i)]
  have hZ_term2 : expectPMF q (fun x ↦ expectPMF q (fun y ↦
      (innerSign x y - expectPMF q (innerSign x) - expectPMF q (fun z ↦ innerSign y z) +
        μ) ^ 2)) ≤ n := by
    have hpt (x y : Hypergrid (fun _ : ι ↦ 2)) :
        innerSign x y - expectPMF q (innerSign x) - expectPMF q (fun z ↦ innerSign y z) + μ =
          ∑ i : ι, (zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (y i) - μ_vec i) := by
      rw [hK1Z x, hK1Z y, hμ_eq, innerSign_eq]
      calc ∑ i : ι, zmodTwoSign (x i) * zmodTwoSign (y i) -
            ∑ i : ι, zmodTwoSign (x i) * μ_vec i -
            ∑ i : ι, zmodTwoSign (y i) * μ_vec i + ∑ i : ι, μ_vec i ^ 2
          = ∑ i : ι, (zmodTwoSign (x i) * zmodTwoSign (y i) - zmodTwoSign (x i) * μ_vec i -
              zmodTwoSign (y i) * μ_vec i + μ_vec i ^ 2) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq (x y : Hypergrid (fun _ : ι ↦ 2)) :
        (innerSign x y - expectPMF q (innerSign x) -
            expectPMF q (fun z ↦ innerSign y z) + μ) ^ 2 =
          ∑ i : ι, ∑ j : ι,
            ((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) *
            ((zmodTwoSign (y i) - μ_vec i) * (zmodTwoSign (y j) - μ_vec j)) := by
      rw [hpt x y, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hin (x : Hypergrid (fun _ : ι ↦ 2)) :
        expectPMF q (fun y ↦ (innerSign x y - expectPMF q (innerSign x) -
            expectPMF q (fun z ↦ innerSign y z) + μ) ^ 2) =
          ∑ i : ι, ∑ j : ι, ((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) *
            V_mat i j := by
      simp_rw [hsq x]; rw [expectPMF_def]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hV_expect i j, expectPMF_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have heq : expectPMF q (fun x ↦ expectPMF q (fun y ↦
        (innerSign x y - expectPMF q (innerSign x) - expectPMF q (fun z ↦ innerSign y z) +
          μ) ^ 2)) = ∑ i : ι, ∑ j : ι, (V_mat i j) ^ 2 := by
      simp_rw [hin]; rw [expectPMF_def]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc ∑ x : Hypergrid (fun _ : ι ↦ 2), q.toProbDist x *
            (((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j)) * V_mat i j)
          = (∑ x : Hypergrid (fun _ : ι ↦ 2), q.toProbDist x *
              ((zmodTwoSign (x i) - μ_vec i) * (zmodTwoSign (x j) - μ_vec j))) * V_mat i j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (V_mat i j) ^ 2 := by rw [← expectPMF_def, hV_expect i j, sq]
    rw [heq]
    have hdiag : ∑ i : ι, ∑ j : ι, (V_mat i j) ^ 2 = ∑ i : ι, (1 - (μ_vec i) ^ 2) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [hV_diag i]
      · intro j _ hji; rw [hV_off hji.symm, sq, zero_mul]
      · intro hi; exact absurd (mem_univ i) hi
    rw [hdiag]
    calc ∑ i : ι, (1 - (μ_vec i) ^ 2) ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have habs : |μ_vec i| ≤ 1 := abs_cubeCoordMean_le_one q i
          have hsq1 : (μ_vec i) ^ 2 ≤ 1 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg (μ_vec i)) habs 2
            simpa [sq_abs] using h1
          have hnn : 0 ≤ 1 - (μ_vec i) ^ 2 := by linarith
          nlinarith [sq_nonneg (μ_vec i)]
      _ = n := by simp [n]
  have hZ_var : expectPMF (iidPMF N q) (fun xs ↦ (uStat innerSign xs - μ) ^ 2) ≤
      (4 / (N : ℝ)) * μ + (2 / ((N : ℝ) * ((N : ℝ) - 1))) * n := by
    have hv := variance_uStat_le hN2 q innerSign innerSign_comm
    rw [hEZ] at hv
    exact hv.trans (add_le_add (mul_le_mul_of_nonneg_left hZ_term1 (by positivity))
      (mul_le_mul_of_nonneg_left hZ_term2 (div_nonneg (by norm_num) hNN_pos.le)))
  let EZ := univ.filter fun xs : Fin N → Hypergrid (fun _ : ι ↦ 2) ↦
    (1 / 2 : ℝ) * (1 / 512 : ℝ) ^ 2 * n ≤ uStat innerSign xs
  have hEZ_prob : probEvent (iidPMF N q) EZ ≤ 1 / 6 := by
    have hμ_le : μ ≤ 1 / 900 := hmu
    have hcheb := probEvent_chebyshev_le (iidPMF N q) (uStat innerSign) μ
      (by norm_num : (0 : ℝ) < 1 / 16) EZ fun xs hxs ↦ by
      have hge := (Finset.mem_filter.mp hxs).2
      have hthr : (1 / 2 : ℝ) * (1 / 512 : ℝ) ^ 2 * n = 1 / 8 := by rw [hn_eq]; norm_num
      rw [hthr] at hge
      have hgap : (1 / 16 : ℝ) ≤ uStat innerSign xs - μ := by linarith
      exact hgap.trans (le_abs_self _)
    refine hcheb.trans ?_
    have hvar_num :
        (4 / (N : ℝ)) * μ + (2 / ((N : ℝ) * ((N : ℝ) - 1))) * n ≤
          (4 / 409600 : ℝ) * (1 / 900) + (2 / (409600 * 409599)) * 65536 := by
      have h1 : (4 / (N : ℝ)) * μ ≤ (4 / 409600 : ℝ) * (1 / 900) := by
        refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_r) hμ_le
          (cubeMeanNormSq_nonneg q) (by norm_num)
      have h2 : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * n ≤ (2 / (409600 * 409599 : ℝ)) * 65536 := by
        rw [hn_eq]
        refine mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (mul_le_mul hN_r hNm1_r (by norm_num) (by linarith))) (by norm_num)
      linarith
    have hnum : ((4 / 409600 : ℝ) * (1 / 900) + (2 / (409600 * 409599)) * 65536) /
        (1 / 16 : ℝ) ^ 2 ≤ 1 / 6 := by norm_num
    exact (div_le_div_of_nonneg_right (hZ_var.trans hvar_num) (by norm_num)).trans hnum
  let S : ℝ := ∑ i : ι, ∑ j : ι, (covMat i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW_K1 (x : Hypergrid (fun _ : ι ↦ 2)) :
      expectPMF q (fun y ↦ (innerSign x y) ^ 2) =
        ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) * covMat i j := by
    have hsq (y : Hypergrid (fun _ : ι ↦ 2)) : (innerSign x y) ^ 2 =
        ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) *
          (zmodTwoSign (y i) * zmodTwoSign (y j)) := by
      rw [innerSign_eq, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [expectPMF_def]; simp_rw [hsq, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [covMat]
    rw [expectPMF_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hEW : expectPMF q (fun x ↦ expectPMF q (fun y ↦ (innerSign x y) ^ 2)) = S := by
    simp_rw [hW_K1]; rw [expectPMF_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ x : Hypergrid (fun _ : ι ↦ 2),
          q.toProbDist x * (zmodTwoSign (x i) * zmodTwoSign (x j) * covMat i j) =
        covMat i j * covMat i j := by
      change _ = expectPMF q (fun x ↦ zmodTwoSign (x i) * zmodTwoSign (x j)) * covMat i j
      rw [expectPMF_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, sq]
  have hS_le : S ≤ n + 1 := by
    have hpt (i j : ι) :
        (covMat i j) ^ 2 ≤ (if i = j then (1 : ℝ) else 0) + (μ_vec i) ^ 2 * (μ_vec j) ^ 2 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, hcov_diag i, one_pow]
        linarith [mul_nonneg (sq_nonneg (μ_vec i)) (sq_nonneg (μ_vec i))]
      · simp only [hij, ↓reduceIte, hcov_off hij, zero_add, mul_pow]
        exact le_rfl
    have hsum : S ≤ (∑ i : ι, ∑ j : ι, if i = j then (1 : ℝ) else 0) +
        ∑ i : ι, ∑ j : ι, (μ_vec i) ^ 2 * (μ_vec j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hpt i j
    have hdiag_sum : ∑ i : ι, ∑ j : ι, (if i = j then (1 : ℝ) else 0) = n := by
      simp [n]
    have hμ_prod : ∑ i : ι, ∑ j : ι, (μ_vec i) ^ 2 * (μ_vec j) ^ 2 = μ ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hμ_eq, sq]
    have hμ2 : μ ^ 2 ≤ 1 := by
      have h1 : μ ≤ 1 := hmu.trans (by norm_num)
      nlinarith [cubeMeanNormSq_nonneg q]
    linarith
  have hS_le_n2 : S ≤ n ^ 2 := by
    have : n + 1 ≤ n ^ 2 := by rw [hn_eq]; norm_num
    linarith
  have hW_K1_cs (x : Hypergrid (fun _ : ι ↦ 2)) :
      0 ≤ expectPMF q (fun y ↦ (innerSign x y) ^ 2) ∧
        expectPMF q (fun y ↦ (innerSign x y) ^ 2) ≤ n * √S := by
    refine ⟨expectPMF_nonneg q fun _ ↦ sq_nonneg _, ?_⟩
    rw [hW_K1 x]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
      (fun r ↦ zmodTwoSign (x r.1) * zmodTwoSign (x r.2)) (fun r ↦ covMat r.1 r.2)
    have hsum1 : ∑ r : ι × ι, (zmodTwoSign (x r.1) * zmodTwoSign (x r.2)) * covMat r.1 r.2 =
        ∑ i : ι, ∑ j : ι, zmodTwoSign (x i) * zmodTwoSign (x j) * covMat i j :=
      Fintype.sum_prod_type _
    have hsum2 : ∑ r : ι × ι, (zmodTwoSign (x r.1) * zmodTwoSign (x r.2)) ^ 2 = n ^ 2 := by
      rw [Fintype.sum_prod_type]
      have h1 (i j : ι) : (zmodTwoSign (x i) * zmodTwoSign (x j)) ^ 2 = 1 := by
        rw [mul_pow, sq_zmodTwoSign, sq_zmodTwoSign, mul_one]
      simp [h1, n, sq]
    have hsum3 : ∑ r : ι × ι, (covMat r.1 r.2) ^ 2 = S := Fintype.sum_prod_type _
    rw [hsum1, hsum2, hsum3] at hcs
    have hle := Real.sqrt_le_sqrt hcs
    have hn_nn : 0 ≤ n := by positivity
    rw [Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn_nn] at hle
    exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hle)
  have hW_K1_n2 (x : Hypergrid (fun _ : ι ↦ 2)) :
      expectPMF q (fun y ↦ (innerSign x y) ^ 2) ≤ n ^ 2 := by
    refine expectPMF_le_of_le q fun y ↦ ?_
    have h := abs_innerSign_le x y
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using hsq
  have hW_term1 :
      expectPMF q (fun x ↦ (expectPMF q (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2) ≤ n * S * √S := by
    have hexp :
        expectPMF q (fun x ↦ (expectPMF q (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2) =
          expectPMF q (fun x ↦ (expectPMF q (fun y ↦ (innerSign x y) ^ 2)) ^ 2) - S ^ 2 := by
      have hpt (x : Hypergrid (fun _ : ι ↦ 2)) :
          (expectPMF q (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2 =
            (expectPMF q (fun y ↦ (innerSign x y) ^ 2)) ^ 2 -
              2 * S * expectPMF q (fun y ↦ (innerSign x y) ^ 2) + S ^ 2 := by ring
      rw [show (fun x ↦ (expectPMF q (fun y ↦ (innerSign x y) ^ 2) - S) ^ 2) = _ from
        funext hpt, expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const, hEW]
      ring
    have hle : expectPMF q (fun x ↦ (expectPMF q (fun y ↦ (innerSign x y) ^ 2)) ^ 2) ≤
        expectPMF q (fun x ↦ (n * √S) * expectPMF q (fun y ↦ (innerSign x y) ^ 2)) :=
      expectPMF_mono q fun x ↦ by
        have hb := hW_K1_cs x
        rw [sq]; exact mul_le_mul_of_nonneg_right hb.2 hb.1
    rw [expectPMF_const_mul, hEW] at hle
    rw [hexp]
    exact (sub_le_self _ (sq_nonneg S)).trans (hle.trans_eq (by ring))
  have hW_term2 : expectPMF q (fun x ↦ expectPMF q (fun y ↦
      ((innerSign x y) ^ 2 - expectPMF q (fun z ↦ (innerSign x z) ^ 2) -
        expectPMF q (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2)) ≤ 16 * n ^ 2 * S := by
    have hpt (x y : Hypergrid (fun _ : ι ↦ 2)) :
        ((innerSign x y) ^ 2 - expectPMF q (fun z ↦ (innerSign x z) ^ 2) -
          expectPMF q (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2 ≤
          4 * (((innerSign x y) ^ 2) ^ 2 +
            (expectPMF q (fun z ↦ (innerSign x z) ^ 2)) ^ 2 +
            (expectPMF q (fun z ↦ (innerSign y z) ^ 2)) ^ 2 + S ^ 2) := by
      let a := (innerSign x y) ^ 2
      let b := expectPMF q (fun z ↦ (innerSign x z) ^ 2)
      let c := expectPMF q (fun z ↦ (innerSign y z) ^ 2)
      nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a - S),
        sq_nonneg (b - c), sq_nonneg (b + S), sq_nonneg (c + S)]
    have hK4 :
        expectPMF q (fun x ↦ expectPMF q (fun y ↦ ((innerSign x y) ^ 2) ^ 2)) ≤ n ^ 2 * S := by
      have h1 : expectPMF q (fun x ↦ expectPMF q (fun y ↦ ((innerSign x y) ^ 2) ^ 2)) ≤
          expectPMF q (fun x ↦ n ^ 2 * expectPMF q (fun y ↦ (innerSign x y) ^ 2)) :=
        expectPMF_mono q fun x ↦ (expectPMF_mono q fun y ↦ by
          have h := abs_innerSign_le x y
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs] at hsq
          rw [sq ((innerSign x y) ^ 2)]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (expectPMF_const_mul q _ _)
      rwa [expectPMF_const_mul, hEW] at h1
    have hK1_sq : expectPMF q (fun x ↦ (expectPMF q (fun z ↦ (innerSign x z) ^ 2)) ^ 2) ≤
        n ^ 2 * S := by
      have h1 : expectPMF q (fun x ↦ (expectPMF q (fun z ↦ (innerSign x z) ^ 2)) ^ 2) ≤
          expectPMF q (fun x ↦ n ^ 2 * expectPMF q (fun z ↦ (innerSign x z) ^ 2)) :=
        expectPMF_mono q fun x ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hW_K1_n2 x) (hW_K1_cs x).1
      rwa [expectPMF_const_mul, hEW] at h1
    have hS_sq : S ^ 2 ≤ n ^ 2 * S := by rw [sq]; exact mul_le_mul_of_nonneg_right hS_le_n2 hS_nn
    have hmono : expectPMF q (fun x ↦ expectPMF q (fun y ↦
        ((innerSign x y) ^ 2 - expectPMF q (fun z ↦ (innerSign x z) ^ 2) -
          expectPMF q (fun z ↦ (innerSign y z) ^ 2) + S) ^ 2)) ≤
        4 * (expectPMF q (fun x ↦ expectPMF q (fun y ↦ ((innerSign x y) ^ 2) ^ 2)) +
          expectPMF q (fun x ↦ (expectPMF q (fun z ↦ (innerSign x z) ^ 2)) ^ 2) +
          expectPMF q (fun y ↦ (expectPMF q (fun z ↦ (innerSign y z) ^ 2)) ^ 2) + S ^ 2) := by
      calc expectPMF q (fun x ↦ expectPMF q (fun y ↦ _))
          ≤ expectPMF q (fun x ↦ expectPMF q (fun y ↦ 4 * (((innerSign x y) ^ 2) ^ 2 +
              (expectPMF q (fun z ↦ (innerSign x z) ^ 2)) ^ 2 +
              (expectPMF q (fun z ↦ (innerSign y z) ^ 2)) ^ 2 + S ^ 2))) :=
            expectPMF_mono q fun x ↦ expectPMF_mono q fun y ↦ hpt x y
        _ = _ := by
            simp_rw [expectPMF_const_mul, expectPMF_add, expectPMF_const]
    linarith
  have hW_var :
      expectPMF (iidPMF N q) (fun xs ↦ (uStat (fun x y ↦ (innerSign x y) ^ 2) xs - S) ^ 2) ≤
      (4 / (N : ℝ)) * (n * S * √S) + (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (16 * n ^ 2 * S) := by
    have hv := variance_uStat_le hN2 q (fun x y ↦ (innerSign x y) ^ 2)
      (fun x y ↦ by rw [innerSign_comm])
    rw [hEW] at hv
    exact hv.trans (add_le_add (mul_le_mul_of_nonneg_left hW_term1 (by positivity))
      (mul_le_mul_of_nonneg_left hW_term2 (div_nonneg (by norm_num) hNN_pos.le)))
  let EW := univ.filter fun xs : Fin N → Hypergrid (fun _ : ι ↦ 2) ↦
    2 * n < uStat (fun x y ↦ (innerSign x y) ^ 2) xs
  have hEW_prob : probEvent (iidPMF N q) EW ≤ 1 / 6 := by
    have hS65537 : S ≤ 65537 := by linarith [hn_eq]
    have hsqrtS : √S ≤ 257 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hcheb := probEvent_chebyshev_le (iidPMF N q) (uStat (fun x y ↦ (innerSign x y) ^ 2)) S
      (by norm_num : (0 : ℝ) < 65535) EW fun xs hxs ↦ by
      have hgt := (Finset.mem_filter.mp hxs).2
      have hgap : (65535 : ℝ) ≤ uStat (fun x y ↦ (innerSign x y) ^ 2) xs - S := by linarith [hn_eq]
      exact hgap.trans (le_abs_self _)
    refine hcheb.trans ?_
    have hvar_num :
        (4 / (N : ℝ)) * (n * S * √S) + (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (16 * n ^ 2 * S) ≤
          (4 / 409600 : ℝ) * (65536 * 65537 * 257) +
            (2 / (409600 * 409599 : ℝ)) * (16 * 65536 ^ 2 * 65537) := by
      have h1 : (4 / (N : ℝ)) * (n * S * √S) ≤ (4 / 409600 : ℝ) * (65536 * 65537 * 257) := by
        have hprod : n * S * √S ≤ 65536 * 65537 * 257 := by
          rw [hn_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hS65537 (by norm_num)) hsqrtS
            (Real.sqrt_nonneg S) (by norm_num)
        exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_r) hprod
          (mul_nonneg (mul_nonneg (by positivity) hS_nn) (Real.sqrt_nonneg S)) (by norm_num)
      have h2 : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (16 * n ^ 2 * S) ≤
          (2 / (409600 * 409599 : ℝ)) * (16 * 65536 ^ 2 * 65537) := by
        rw [hn_eq]
        refine mul_le_mul
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (mul_le_mul hN_r hNm1_r (by norm_num) (by linarith)))
          (mul_le_mul_of_nonneg_left hS65537 (by norm_num)) (by positivity) (by norm_num)
      linarith
    have hnum : ((4 / 409600 : ℝ) * (65536 * 65537 * 257) +
        (2 / (409600 * 409599 : ℝ)) * (16 * 65536 ^ 2 * 65537)) / 65535 ^ 2 ≤ 1 / 6 := by
      norm_num
    exact (div_le_div_of_nonneg_right (hW_var.trans hvar_num) (by norm_num)).trans hnum
  have hrej_le : (meanTesterAlg (ι := ι) (1 / 512)).rejectProb q ≤ 1 / 3 := by
    rw [SampleAlg.rejectProb_def, meanTesterAlg_eq, SampleAlg.eval_ofBatch, toProbDist_map,
      ← probEvent_def]
    have hsub : (univ.filter fun xs : Fin N → Hypergrid (fun _ : ι ↦ 2) ↦
        decide (uStat (fun x y ↦ (innerSign x y) ^ 2) xs ≤ 2 * n ∧
          uStat innerSign xs < (1 / 2 : ℝ) * (min (max (1 / 512 : ℝ) 0) 1) ^ 2 * n) = false) ⊆
        EW ∪ EZ := by
      intro xs hxs
      have h := (Finset.mem_filter.mp hxs).2
      rw [decide_eq_false_iff_not, not_and_or, not_le, not_lt] at h
      have hε0 : min (max (1 / 512 : ℝ) 0) 1 = 1 / 512 := by norm_num
      rw [hε0] at h
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
    refine (probEvent_subset_le' _ hsub).trans ((probEvent_union_le' _ EW EZ).trans ?_)
    linarith
  linarith [(meanTesterAlg (ι := ι) (1 / 512)).acceptProb_add_rejectProb q]

private lemma erratum_projectedTestMean_unscaled_of_eq (n : ℕ) [hn_ne : NeZero n]
    (hn : n = 65536) :
    ∃ (m : Fin n → ℕ) (_ : ∀ i, NeZero (m i)) (_ : ValidSideLengths m)
      (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ∃ p : PMF (Hypergrid m),
        ε * √(n : ℝ) ≤ biasNorm p ∧ ¬ ((2 / 3 : ℝ) ≤ (projectedTestMeanAlg m ε).rejectProb p) := by
  have hn_real : (n : ℝ) = 65536 := by exact_mod_cast hn
  let m : Fin n → ℕ := fun _ ↦ 128
  have hm_ne : ∀ i, NeZero (m i) := fun _ ↦ ⟨by norm_num⟩
  have hm_valid : ValidSideLengths m := validSideLengths_iff.mpr fun _ ↦ by dsimp [m]; norm_num
  let ε : ℝ := 1 / 2
  let w : ∀ i : Fin n, ZMod (m i) → ℝ := fun _ b ↦ (1 + zmod128Sign b * (1 / 120)) / 128
  have hw : ∀ i : Fin n, IsProbDist (w i) := fun i ↦ by
    refine ⟨fun b ↦ ?_, ?_⟩
    · dsimp [w]
      have hle : |zmod128Sign b * (1 / 120 : ℝ)| ≤ 1 := by
        rw [abs_mul, abs_zmod128Sign, one_mul, abs_of_pos (by norm_num)]; norm_num
      linarith [(abs_le.mp hle).1]
    · dsimp [w, m]
      have hsum : ∑ b : ZMod 128, (1 + zmod128Sign b * (1 / 120 : ℝ)) / 128 =
          ((∑ _b : ZMod 128, (1 : ℝ)) + (∑ b : ZMod 128, zmod128Sign b) * (1 / 120)) / 128 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hsum, sum_zmod128Sign, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
      norm_num
  let p : PMF (Hypergrid m) := productHypergridPMF w hw
  have hmarg_eq (i : Fin n) (b : ZMod 128) :
      coordMarginal p i b = (1 + zmod128Sign b * (1 / 120)) / 128 := by
    dsimp [p]
    rw [coordMarginal_productHypergridPMF]
  have hmarg_bounds (i : Fin n) (b : ZMod 128) :
      (119 / 120 : ℝ) / 128 ≤ coordMarginal p i b ∧
        coordMarginal p i b ≤ (121 / 120 : ℝ) / 128 := by
    rw [hmarg_eq i b]
    dsimp [zmod128Sign]
    split_ifs <;> constructor <;> norm_num
  have hbias_ge : ε * √(n : ℝ) ≤ biasNorm p := by
    obtain ⟨heven, hodd⟩ := card_zmod128_even_odd
    let E₀ : Finset (ZMod 128) := univ.filter fun b ↦ b.val % 2 = 0
    let E₁ : Finset (ZMod 128) := univ.filter fun b ↦ b.val % 2 = 1
    have hcoord (i : Fin n) :
        (1 / 4 : ℝ) ≤ ∑ c : ZMod 128, ∑ d : ZMod 128, (coordBias p i c d) ^ 2 := by
      have hterm : ∀ c ∈ E₀, ∀ d ∈ E₁, (coordBias p i c d) ^ 2 = (1 / 120 : ℝ) ^ 2 := by
        intro c hc d hd
        have hc0 : c.val % 2 = 0 := (Finset.mem_filter.mp hc).2
        have hd1 : d.val % 2 = 1 := (Finset.mem_filter.mp hd).2
        have hd0 : d.val % 2 ≠ 0 := by omega
        rw [coordBias_def, hmarg_eq i c, hmarg_eq i d]
        dsimp [zmod128Sign]
        simp only [hc0, hd0, ↓reduceIte]
        norm_num
      calc (1 / 4 : ℝ) ≤ ∑ _c ∈ E₀, ∑ _d ∈ E₁, (1 / 120 : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, heven, hodd]
            norm_num
        _ = ∑ c ∈ E₀, ∑ d ∈ E₁, (coordBias p i c d) ^ 2 :=
            Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun d hd ↦ (hterm c hc d hd).symm
        _ ≤ ∑ c ∈ E₀, ∑ d : ZMod 128, (coordBias p i c d) ^ 2 :=
            Finset.sum_le_sum fun c _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
        _ ≤ ∑ c : ZMod 128, ∑ d : ZMod 128, (coordBias p i c d) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq_ge : (ε * √(n : ℝ)) ^ 2 ≤ biasNormSq p := by
      have hlhs : (ε * √(n : ℝ)) ^ 2 = 16384 := by
        dsimp [ε]
        rw [hn_real, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hrhs : (16384 : ℝ) ≤ biasNormSq p := by
        rw [biasNormSq_def]
        calc (16384 : ℝ) = ∑ _i : Fin n, (1 / 4 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_real]
              norm_num
          _ ≤ ∑ i : Fin n, ∑ c : ZMod (m i), ∑ d : ZMod (m i), (coordBias p i c d) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hcoord i
      linarith
    rw [biasNorm_def]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_ge)
  have hmaxSide : maxSide m = 128 := by
    rw [maxSide_def]
    have h0 : Fin n := ⟨0, NeZero.pos n⟩
    exact le_antisymm (sup_le (Finset.sup_le fun _ _ ↦ le_rfl) (by norm_num))
      (le_trans (Finset.le_sup (f := m) (mem_univ h0)) le_sup_left)
  have hcoarse_rej : (coarseTestAlg m).rejectProb p ≤ 1 / 12 := by
    let Nc := coarseTestSampleCount m
    let A : ℝ := 12 * (n : ℝ) * (128 : ℝ)
    have hA_eq : A = 12 * 65536 * 128 := by dsimp [A]; rw [hn_real]
    have hA_pos : 0 < A := by rw [hA_eq]; norm_num
    have hNc_ge : 3072 * Real.log A ≤ (Nc : ℝ) := by
      dsimp [Nc]
      rw [coarseTestSampleCount_eq, hmaxSide, Fintype.card_fin]
      refine le_trans ?_ (Nat.cast_le.mpr (le_max_right 1 _))
      have hceil : 24 * (128 : ℝ) * Real.log (12 * (n : ℝ) * (128 : ℝ)) ≤
          (⌈24 * (128 : ℝ) * Real.log (12 * (n : ℝ) * (128 : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
      refine le_trans ?_ hceil
      dsimp only [A]
      linarith
    have hNc_nn : 0 ≤ (Nc : ℝ) := Nat.cast_nonneg Nc
    have hexp_bound : Real.exp (-(3 / 2 : ℝ) * Real.log A) ≤ (1 / A) * (1 / 10000) := by
      have hlog_ge : 2 * Real.log 10000 ≤ Real.log A := by
        rw [show (2 : ℝ) * Real.log 10000 = ((2 : ℕ) : ℝ) * Real.log 10000 by norm_num,
          ← Real.log_pow]
        exact Real.log_le_log (by norm_num) (by rw [hA_eq]; norm_num)
      have hhalf : Real.exp (-(1 / 2 : ℝ) * Real.log A) ≤ 1 / 10000 := by
        have hle : -(1 / 2 : ℝ) * Real.log A ≤ -Real.log 10000 := by
          have := mul_le_mul_of_nonneg_left hlog_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith
        refine (Real.exp_le_exp.mpr hle).trans ?_
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have h1 : Real.exp (-Real.log A) = 1 / A := by
        rw [Real.exp_neg, Real.exp_log hA_pos, one_div]
      calc Real.exp (-(3 / 2 : ℝ) * Real.log A)
          = Real.exp (-Real.log A + -(1 / 2 : ℝ) * Real.log A) := by ring_nf
        _ = Real.exp (-Real.log A) * Real.exp (-(1 / 2 : ℝ) * Real.log A) := Real.exp_add _ _
        _ ≤ (1 / A) * (1 / 10000) := by
            rw [h1]; exact mul_le_mul_of_nonneg_left hhalf (by positivity)
    rw [SampleAlg.rejectProb_def, coarseTestAlg_eq, SampleAlg.eval_ofBatch, toProbDist_map,
      ← probEvent_def]
    let ELow : (Σ i : Fin n, ZMod (m i)) → Finset (Fin Nc → Hypergrid m) := fun q ↦
      univ.filter fun xs ↦
        (∑ r : Fin Nc, if decide (xs r q.1 = q.2) then (1 : ℝ) else 0) ≤ (Nc : ℝ) / (2 * 128)
    let EHigh : (Σ i : Fin n, ZMod (m i)) → Finset (Fin Nc → Hypergrid m) := fun q ↦
      univ.filter fun xs ↦
        2 * (Nc : ℝ) / 128 ≤ ∑ r : Fin Nc, if decide (xs r q.1 = q.2) then (1 : ℝ) else 0
    have hterm (q : Σ i : Fin n, ZMod (m i)) :
        probEvent (iidPMF Nc p) (ELow q) + probEvent (iidPMF Nc p) (EHigh q) ≤
          2 * ((1 / A) * (1 / 10000)) := by
      have hexp_ind : expectPMF p (fun x : Hypergrid m ↦
          if decide (x q.1 = q.2) then (1 : ℝ) else 0) = coordMarginal p q.1 q.2 := by
        rw [coordMarginal_def]
        have h1 : (p.map (fun x : Hypergrid m ↦ x q.1)).toProbDist q.2 =
            expectPMF (p.map (fun x : Hypergrid m ↦ x q.1))
              (fun b : ZMod (m q.1) ↦ if b = q.2 then (1 : ℝ) else 0) := by
          rw [expectPMF_def]
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        rw [h1, expectPMF_map]
        exact congrArg (expectPMF p) (funext fun x ↦ by simp)
      have hbounds := hmarg_bounds q.1 q.2
      rw [← hexp_ind] at hbounds
      have hlog_step : 24 * Real.log A ≤ (Nc : ℝ) / 128 := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      have hlow : probEvent (iidPMF Nc p) (ELow q) ≤ Real.exp (-(3 / 2 : ℝ) * Real.log A) := by
        refine (probEvent_iidPMF_count_le_of_ge Nc p (fun x ↦ decide (x q.1 = q.2))
          hbounds.1).trans (Real.exp_le_exp.mpr ?_)
        have hstep : (1 / 2 : ℝ) * ((Nc : ℝ) / (2 * 128)) -
            (Nc : ℝ) * ((119 / 120 : ℝ) / 128) / 3 ≤ -(1 / 16 : ℝ) * ((Nc : ℝ) / 128) := by
          linarith
        linarith
      have hhigh : probEvent (iidPMF Nc p) (EHigh q) ≤ Real.exp (-(3 / 2 : ℝ) * Real.log A) := by
        refine (probEvent_iidPMF_count_ge_of_le Nc p (fun x ↦ decide (x q.1 = q.2))
          (by positivity) hbounds.2).trans (Real.exp_le_exp.mpr ?_)
        have hstep : (Nc : ℝ) * ((121 / 120 : ℝ) / 128) * (61 / 64) -
            (3 / 5 : ℝ) * (2 * (Nc : ℝ) / 128) ≤ -(1 / 16 : ℝ) * ((Nc : ℝ) / 128) := by
          linarith
        linarith
      linarith [hexp_bound]
    refine (probEvent_subset_le' _
      (E₂ := univ.biUnion fun q : Σ i : Fin n, ZMod (m i) ↦ ELow q ∪ EHigh q) ?_).trans ?_
    · intro xs hxs
      have h := (Finset.mem_filter.mp hxs).2
      rw [decide_eq_false_iff_not] at h; push Not at h
      rcases h with ⟨i, a, hia⟩
      refine Finset.mem_biUnion.mpr ⟨⟨i, a⟩, mem_univ _, ?_⟩
      by_cases hlow :
          (∑ r : Fin Nc, if decide (xs r i = a) then (1 : ℝ) else 0) < (Nc : ℝ) / (2 * 128)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, hlow.le⟩)
      · have hge : (Nc : ℝ) / (2 * (m i : ℝ)) ≤
            ∑ r : Fin Nc, if decide (xs r i = a) then (1 : ℝ) else 0 := by
          simpa [m] using not_lt.mp hlow
        have hlt : 2 * (Nc : ℝ) / 128 <
            ∑ r : Fin Nc, if decide (xs r i = a) then (1 : ℝ) else 0 := by
          simpa [m] using hia hge
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, hlt.le⟩)
    · calc probEvent (iidPMF Nc p)
            (univ.biUnion fun q : Σ i : Fin n, ZMod (m i) ↦ ELow q ∪ EHigh q)
          ≤ ∑ q : Σ i : Fin n, ZMod (m i),
              (probEvent (iidPMF Nc p) (ELow q) + probEvent (iidPMF Nc p) (EHigh q)) :=
            (probEvent_biUnion_le' _ _ _).trans
              (Finset.sum_le_sum fun q _ ↦ probEvent_union_le' _ (ELow q) (EHigh q))
        _ ≤ ∑ _q : Σ i : Fin n, ZMod (m i), 2 * ((1 / A) * (1 / 10000)) :=
            Finset.sum_le_sum fun q _ ↦ hterm q
        _ = (n : ℝ) * 128 * (2 * ((1 / A) * (1 / 10000))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, nsmul_eq_mul]
            simp [m, ZMod.card, Finset.sum_const, Fintype.card_fin]
        _ ≤ 1 / 12 := by rw [hA_eq, hn_real]; norm_num
  have hsub_rej (k : Fin ((maxSide m) ^ 2)) :
      let B := meanTesterAlg (ι := Fin n) (min (max ε 0) 1 / (2 * (maxSide m : ℝ)))
      ((B.pullback (projCubeChannel (fun i ↦ pairOrder i k))).majorityVote
        (projectedTestMeanReps m)).rejectProb p ≤ 1 / (12 * (128 : ℝ) ^ 2) := by
    intro B
    have hε₀_eq : min (max ε 0) 1 / (2 * (maxSide m : ℝ)) = (1 / 512 : ℝ) := by
      rw [hmaxSide]; dsimp [ε]; norm_num
    obtain ⟨v, hv, hq_eq⟩ := projCubeDist_productHypergridPMF w hw k
    have hmu_le : cubeMeanNormSq (productHypergridPMF v hv) ≤ 1 / 900 := by
      rw [← hq_eq, cubeMeanNormSq_def]
      have hpt (i : Fin n) : (cubeCoordMean (projCubeDist p k) i) ^ 2 ≤ (1 / 7680 : ℝ) ^ 2 := by
        rw [cubeCoordMean_projCubeDist]
        have h1 := hmarg_bounds i (pairOrder i k).1
        have h2 := hmarg_bounds i (pairOrder i k).2
        have habs : |coordMarginal p i (pairOrder i k).1 -
            coordMarginal p i (pairOrder i k).2| ≤ 1 / 7680 := by
          rw [abs_le]; constructor <;> linarith
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [sq_abs] using hsq
      calc ∑ i : Fin n, (cubeCoordMean (projCubeDist p k) i) ^ 2
          ≤ ∑ _i : Fin n, (1 / 7680 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hpt i
        _ = 1 / 900 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_real]
            norm_num
    have hB_acc : (2 / 3 : ℝ) ≤
        (B.pullback (projCubeChannel (fun i ↦ pairOrder i k))).acceptProb p := by
      rw [SampleAlg.acceptProb_def, SampleAlg.eval_pullback, ← SampleAlg.acceptProb_def,
        ← projCubeDist_eq, hq_eq]
      dsimp only [B]
      rw [hε₀_eq]
      exact meanTester_acceptProb_product_ge (by rw [Fintype.card_fin, hn]) v hv hmu_le
    have hmaj := SampleAlg.acceptProb_majorityVote_ge (projectedTestMeanReps m)
      (B.pullback (projCubeChannel (fun i ↦ pairOrder i k))) p hB_acc
    have hexp_r : Real.exp (-(2 * (projectedTestMeanReps m : ℝ) + 1) / 18) ≤
        1 / (12 * (128 : ℝ) ^ 2) := by
      have hr_ge : 18 * Real.log (12 * (128 : ℝ)) ≤ (projectedTestMeanReps m : ℝ) := by
        rw [projectedTestMeanReps_eq, hmaxSide]
        exact Nat.le_ceil _
      have hle : -(2 * (projectedTestMeanReps m : ℝ) + 1) / 18 ≤
          -(Real.log (12 * (128 : ℝ)) + Real.log (12 * (128 : ℝ))) := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
      refine (Real.exp_le_exp.mpr hle).trans ?_
      rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), one_div]
      norm_num
    have hsum := ((B.pullback (projCubeChannel (fun i ↦ pairOrder i k))).majorityVote
      (projectedTestMeanReps m)).acceptProb_add_rejectProb p
    linarith
  have hall_rej :
      (SampleAlg.allFin ((maxSide m) ^ 2) fun k ↦
        ((meanTesterAlg (ι := Fin n) (min (max ε 0) 1 / (2 * (maxSide m : ℝ)))).pullback
          (projCubeChannel (fun i ↦ pairOrder i k))).majorityVote
          (projectedTestMeanReps m)).rejectProb p ≤ 1 / 12 := by
    refine (SampleAlg.rejectProb_allFin_le p _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hsub_rej k).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmaxSide]
    norm_num
  have htotal_rej : (projectedTestMeanAlg m ε).rejectProb p ≤ 1 / 6 := by
    rw [projectedTestMeanAlg_eq]
    exact ((coarseTestAlg m).rejectProb_andThen_le _ p).trans (by linarith)
  exact ⟨m, hm_ne, hm_valid, ε, by norm_num, by norm_num, p, hbias_ge, by linarith⟩

/-- Counterexample showing that the unscaled soundness threshold `ε * √n ≤ biasNorm p` is
insufficient for `projectedTestMeanAlg m ε`: on an explicit hypergrid of side length `128` in
dimension `65536` with `ε = 1 / 2`, there exists a product distribution `p` with
`ε * √n ≤ biasNorm p` whose rejection probability under `projectedTestMeanAlg m ε` is strictly
below `2 / 3`. -/
theorem erratum_projectedTestMean_unscaled_false :
    ∃ (n : ℕ) (_ : NeZero n) (m : Fin n → ℕ) (_ : ∀ i, NeZero (m i)) (_ : ValidSideLengths m)
      (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ∃ p : PMF (Hypergrid m),
        ε * √(n : ℝ) ≤ biasNorm p ∧ ¬ ((2 / 3 : ℝ) ≤ (projectedTestMeanAlg m ε).rejectProb p) :=
  ⟨65536, ⟨by norm_num⟩, erratum_projectedTestMean_unscaled_of_eq 65536 rfl⟩

end ProjectedTestMeanUnscaledErratum

end Papers.arxiv_2302_09013
