module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10758.Auxiliary
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Heavy-Tailed Minimax Lower Bound in Mahalanobis Distance

Formalizes the heavy-tailed lower bound `thm:lb_ht_afeq` (`content/intro.tex:40-46`,
`content/lower_bound.tex:6-105`) for Chen–Cherapanamjeri (`arXiv:2310.10758v1`), including the
exact counterexample to the literal `4 ε² n / d` threshold inclusion and the sharp repaired proof
for all `2 ≤ d` under `8 ε² n / d` (`d ≥ 3`) and a two-point Bernoulli×Rademacher family (`d = 2`).

## Main declarations

- `lbHt_threshold_four_counterexample`: exhibits `d = 4`, `ε = 1/4`, `n = 16`, `i = 0`, and a
  sample satisfying `m₀(X) ≥ (1 - 2 ε²) n` while `|{j ≠ i | m_j(X) < 4 ε² n / d}| = 1 < d / 2`.
- `htLowerDist`, `isProbabilityMeasure_htLowerDist`, `memLp_id_two_htLowerDist`,
  `integral_id_htLowerDist`, `covMatrix_htLowerDist_le`, `posDef_covMatrix_htLowerDist`:
  the `d`-distribution heavy-tailed family on `{0, e₀, …, e_{d-1}}` (`d ≥ 3`) and its moments.
- `htLowerDist2`, `isProbabilityMeasure_htLowerDist2`, `memLp_id_two_htLowerDist2`,
  `integral_id_htLowerDist2`, `posDef_covMatrix_htLowerDist2`:
  the two-point Bernoulli×Rademacher family for `d = 2`.
- `lb_ht_afeq`: repaired `thm:lb_ht_afeq` for all `2 ≤ d` and arbitrary estimators `μ_hat`
  without any measurability hypothesis.

## Formalization Notes

At `content/lower_bound.tex:86`, `C ⊆ B` fails under threshold `4 ε² n / d` at `d = 4`
(`lbHt_threshold_four_counterexample`), and `log d > 0` requires `2 ≤ d`. Raising the threshold
to `8 ε² n / d` for `d ≥ 3` and supplying `htLowerDist2` for `d = 2` yields `lb_ht_afeq`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped RealInnerProductSpace MatrixOrder ENNReal

namespace Papers.arxiv_2310_10758

section Counterexample

private lemma single_ne_zero_euclid {d : ℕ} (j : Fin d) :
    EuclideanSpace.single j (1 : ℝ) ≠ 0 := by
  intro h
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) h
  simp at hj

private lemma single_injective_euclid {d : ℕ} :
    Function.Injective (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)) := by
  intro j₁ j₂ h
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j₁) h
  by_contra hne
  simp [EuclideanSpace.single, hne] at hj

/-- **Counterexample to `C ⊆ B` at threshold `4 ε² n / d`** (`content/lower_bound.tex:86`):
at `d = 4`, `ε = 1/4`, `n = 16`, `i = 0`, the sample with `X 0 = e₁`, `X 1 = e₂`, and `X k = 0`
for `k ≥ 2` satisfies `m₀(X) ≥ (1 - 2 ε²) n`, yet only `j = 3` has `m_j(X) < 1`, so
`|{j ≠ i | m_j(X) < 4 ε² n / d}| = 1 < d / 2`. -/
theorem lbHt_threshold_four_counterexample :
    ∃ X : Fin 16 → EuclideanSpace ℝ (Fin 4),
      (1 - 2 * ((1 / 4 : ℝ) ^ 2)) * (16 : ℝ) ≤
        ((Finset.univ.filter fun k : Fin 16 ↦ X k = 0).card : ℝ) ∧
      (((Finset.univ.erase (0 : Fin 4)).filter fun j ↦
        ((Finset.univ.filter fun k : Fin 16 ↦
          X k = EuclideanSpace.single j (1 : ℝ)).card : ℝ) <
          4 * ((1 / 4 : ℝ) ^ 2) * (16 : ℝ) / (4 : ℝ)).card : ℝ) = 1 ∧
      (((Finset.univ.erase (0 : Fin 4)).filter fun j ↦
        ((Finset.univ.filter fun k : Fin 16 ↦
          X k = EuclideanSpace.single j (1 : ℝ)).card : ℝ) <
          4 * ((1 / 4 : ℝ) ^ 2) * (16 : ℝ) / (4 : ℝ)).card : ℝ) < (4 : ℝ) / 2 := by
  let X : Fin 16 → EuclideanSpace ℝ (Fin 4) := fun k ↦
    if k = (0 : Fin 16) then EuclideanSpace.single 1 1
    else if k = (1 : Fin 16) then EuclideanSpace.single 2 1
    else 0
  have hfilt : (Finset.univ.erase (0 : Fin 4)).filter (fun j ↦
      ((Finset.univ.filter fun k : Fin 16 ↦
        X k = EuclideanSpace.single j (1 : ℝ)).card : ℝ) <
        4 * ((1 / 4 : ℝ) ^ 2) * (16 : ℝ) / (4 : ℝ)) = ({3} : Finset (Fin 4)) := by
    have hinj := single_injective_euclid (d := 4)
    have hcard_fn : ∀ j : Fin 4,
        (Finset.univ.filter fun k : Fin 16 ↦ X k = EuclideanSpace.single j 1) =
          if j = 1 then {0} else if j = 2 then {1} else ∅ := fun j ↦ by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X]
      by_cases h0 : k = 0 <;> by_cases h1 : k = 1
      · simp [h0] at *
      · subst h0; fin_cases j <;> simp [hinj.eq_iff]
      · subst h1; fin_cases j <;> simp [hinj.eq_iff, h0]
      · simp only [h0, h1, ite_false]
        refine iff_of_false (single_ne_zero_euclid (d := 4) j).symm ?_
        split_ifs <;> [simpa using h0; simpa using h1; simp]
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_singleton, hcard_fn j]
    fin_cases j <;> norm_num
  refine ⟨X, ?_, ?_, ?_⟩
  · have h0 : Finset.univ.filter (fun k : Fin 16 ↦ X k = 0) =
        Finset.univ.filter (fun k : Fin 16 ↦ k ≠ 0 ∧ k ≠ 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X]
      by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> simp [h0, h1]
    have hcard : (Finset.univ.filter (fun k : Fin 16 ↦ k ≠ 0 ∧ k ≠ 1)).card = 14 := by decide
    rw [h0, hcard]; norm_num
  · rw [hfilt]; norm_num
  · rw [hfilt]; norm_num

end Counterexample

section FiniteDiracMixture

private noncomputable def finCodeDist {k : ℕ} (w : Fin k → ℝ) : Measure (Fin k) :=
  ∑ a : Fin k, ENNReal.ofReal (w a) • Measure.dirac a

private lemma finCodeDist_singleton {k : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a) (a : Fin k) :
    (finCodeDist w).real {a} = w a := by
  simp only [finCodeDist, measureReal_def, sum_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ b : Fin k, ENNReal.ofReal (w b) * Measure.dirac b ({a} : Set (Fin k)) =
      if b = a then ENNReal.ofReal (w a) else 0 := fun b ↦ by
    by_cases h : b = a
    · subst h; simp
    · simp [Measure.dirac_apply' _ (MeasurableSet.singleton a), h]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ENNReal.toReal_ofReal (hw a)]

private lemma isProbabilityMeasure_finCodeDist {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a : Fin k, w a = 1) :
    IsProbabilityMeasure (finCodeDist w) := by
  refine ⟨?_⟩
  simp only [finCodeDist, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hw1, ENNReal.ofReal_one]

private lemma memLp_map_finCodeDist {k d : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a : Fin k, w a = 1)
    (pt : Fin k → EuclideanSpace ℝ (Fin d)) :
    MemLp id 2 ((finCodeDist w).map pt) := by
  have _ : IsProbabilityMeasure (finCodeDist w) := isProbabilityMeasure_finCodeDist hw hw1
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    Measurable.of_discrete.aemeasurable).mpr ?_
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a : Fin k ↦ ‖pt a‖)
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (ae_of_all _ fun a ↦ Finset.le_sup' (fun x : Fin k ↦ ‖pt x‖) (Finset.mem_univ a))

private lemma integral_finCodeDist {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a) (f : Fin k → E) :
    ∫ a, f a ∂finCodeDist w = ∑ a : Fin k, w a • f a := by
  rw [finCodeDist, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw a), integral_dirac]
  · exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_map_finCodeDist {k d : ℕ} {w : Fin k → ℝ} (hw : ∀ a, 0 ≤ w a)
    (pt : Fin k → EuclideanSpace ℝ (Fin d)) :
    (∫ z, z ∂((finCodeDist w).map pt)) = ∑ a : Fin k, w a • pt a := by
  change ∫ z, id z ∂((finCodeDist w).map pt) = _
  rw [integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id]
  exact integral_finCodeDist hw pt

private lemma covMatrix_map_finCodeDist {k d : ℕ} [NeZero k] {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a : Fin k, w a = 1)
    (pt : Fin k → EuclideanSpace ℝ (Fin d)) (r s : Fin d) :
    TauCeti.covMatrix ((finCodeDist w).map pt) r s =
      (∑ a : Fin k, w a * ((pt a) r * (pt a) s)) -
        (∑ a : Fin k, w a * (pt a) r) * (∑ a : Fin k, w a * (pt a) s) := by
  let D := (finCodeDist w).map pt
  have _ : IsProbabilityMeasure (finCodeDist w) := isProbabilityMeasure_finCodeDist hw hw1
  have _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr ‹_›
  have hmem : MemLp id 2 D := memLp_map_finCodeDist hw hw1 pt
  have hcoord : ∀ j : Fin d, MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) 2 D := fun j ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord r) (hcoord s)]
  have hm : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Continuous g →
      ∫ z, g z ∂D = ∑ a : Fin k, w a * g (pt a) := fun g hg ↦ by
    dsimp [D]; rw [integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable]
    simpa [smul_eq_mul] using integral_finCodeDist hw (fun a ↦ g (pt a))
  have hr := hm (fun z ↦ z r) (PiLp.continuous_apply 2 _ r)
  have hs := hm (fun z ↦ z s) (PiLp.continuous_apply 2 _ s)
  have hrs := hm (fun z ↦ z r * z s)
    ((PiLp.continuous_apply 2 _ r).mul (PiLp.continuous_apply 2 _ s))
  change (∫ z, z r * z s ∂D) - (∫ z, z r ∂D) * (∫ z, z s ∂D) = _
  rw [hrs, hr, hs]

private lemma pi_finCodeDist_real_singleton {n k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a : Fin k, w a = 1) (c : Fin n → Fin k) :
    (Measure.pi fun _ : Fin n ↦ finCodeDist w).real {c} = ∏ l : Fin n, w (c l) := by
  have _ : IsProbabilityMeasure (finCodeDist w) := isProbabilityMeasure_finCodeDist hw hw1
  have hpi : ({c} : Set (Fin n → Fin k)) = Set.univ.pi fun l ↦ ({c l} : Set (Fin k)) := by
    ext y; simp [funext_iff]
  rw [measureReal_def, hpi, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun l _ ↦ by rw [← measureReal_def, finCodeDist_singleton hw]

private lemma pi_finCodeDist_real_eq_sum {n k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a : Fin k, w a = 1) (S : Finset (Fin n → Fin k)) :
    (Measure.pi fun _ : Fin n ↦ finCodeDist w).real (S : Set (Fin n → Fin k)) =
      ∑ c ∈ S, (Measure.pi fun _ : Fin n ↦ finCodeDist w).real {c} := by
  have _ : IsProbabilityMeasure (finCodeDist w) := isProbabilityMeasure_finCodeDist hw hw1
  have hdisj : (S : Set (Fin n → Fin k)).PairwiseDisjoint
      (fun c : Fin n → Fin k ↦ ({c} : Set (Fin n → Fin k))) := fun _ _ _ _ h ↦ by simp [h]
  rw [← show (⋃ c ∈ S, ({c} : Set (Fin n → Fin k))) = (S : Set (Fin n → Fin k)) by ext x; simp,
    measureReal_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.singleton _]

private lemma pi_finCodeDist_real_preimage_le {n k d : ℕ} {w : Fin k → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a : Fin k, w a = 1)
    {pt : Fin k → EuclideanSpace ℝ (Fin d)} (hpt : Function.Injective pt)
    (E : Set (Fin n → EuclideanSpace ℝ (Fin d))) :
    let Φ : (Fin n → Fin k) → (Fin n → EuclideanSpace ℝ (Fin d)) := fun c l ↦ pt (c l)
    (Measure.pi fun _ : Fin n ↦ finCodeDist w).real (Φ ⁻¹' E) ≤
      (Measure.pi fun _ : Fin n ↦ (finCodeDist w).map pt).real E := by
  intro Φ
  have _ : IsProbabilityMeasure (finCodeDist w) := isProbabilityMeasure_finCodeDist hw hw1
  let Dc := finCodeDist w
  let Dv := Dc.map pt
  have _ : IsProbabilityMeasure Dv :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr ‹_›
  have hΦ_inj : Function.Injective Φ := fun _ _ h ↦ funext fun l ↦ hpt (congrFun h l)
  have hΦ_mp : MeasurePreserving Φ (Measure.pi fun _ : Fin n ↦ Dc)
      (Measure.pi fun _ : Fin n ↦ Dv) :=
    measurePreserving_pi (fun _ : Fin n ↦ Dc) (fun _ : Fin n ↦ Dv)
      fun _ ↦ ⟨Measurable.of_discrete, rfl⟩
  let A : Set (Fin n → Fin k) := Φ ⁻¹' E
  calc (Measure.pi fun _ : Fin n ↦ Dc).real A
      = (Measure.pi fun _ : Fin n ↦ Dc).real (Φ ⁻¹' (Φ '' A)) := by
          rw [Set.preimage_image_eq A hΦ_inj]
    _ = ((Measure.pi fun _ : Fin n ↦ Dc).map Φ).real (Φ '' A) :=
          (map_measureReal_apply hΦ_mp.measurable ((Set.toFinite A).image Φ).measurableSet).symm
    _ = (Measure.pi fun _ : Fin n ↦ Dv).real (Φ '' A) := by rw [hΦ_mp.map_eq]
    _ ≤ (Measure.pi fun _ : Fin n ↦ Dv).real E := measureReal_mono (Set.image_preimage_subset Φ E)

private lemma mahalanobisForm_diagonal {d : ℕ} {diag : Fin d → ℝ}
    (hdiag : ∀ j, diag j ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.mahalanobisForm (Matrix.diagonal diag) x =
      ∑ j : Fin d, x j ^ 2 / diag j := by
  have hinv : (Matrix.diagonal diag)⁻¹ = Matrix.diagonal (fun j ↦ (diag j)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]; ext j k
    by_cases hjk : j = k
    · subst hjk; simp [inv_mul_cancel₀ (hdiag j)]
    · simp [Matrix.diagonal, hjk]
  rw [mahalanobisForm_def, hinv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end FiniteDiracMixture

section HardFamily

private noncomputable def htWeight {d : ℕ} (ε : ℝ) (i j : Fin d) : ℝ :=
  if j = i then ε ^ 2 / (d : ℝ) ^ 2 else ε ^ 2 / (d : ℝ)

private lemma htWeight_nonneg {d : ℕ} (ε : ℝ) (i j : Fin d) : 0 ≤ htWeight ε i j := by
  unfold htWeight; split_ifs <;> positivity

private lemma sum_htWeight_eq {d : ℕ} (ε : ℝ) (i : Fin d) :
    ∑ j : Fin d, htWeight ε i j = (((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) ^ 2) * ε ^ 2 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i, htWeight ε i j = ((d : ℝ) - 1) * (ε ^ 2 / (d : ℝ)) := by
    have hterm : ∀ j ∈ Finset.univ.erase i, htWeight ε i j = ε ^ 2 / (d : ℝ) := fun j hj ↦ by
      simp [htWeight, (Finset.mem_erase.mp hj).1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub i.pos, Nat.cast_one]
  rw [hs]; simp only [htWeight, ite_true]; ring

private lemma htMass_le_one {d : ℕ} (i : Fin d) :
    (((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) ^ 2) ≤ 1 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have hd : (0 : ℝ) < d := by positivity
  rw [← sub_nonneg, show 1 - (((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) ^ 2) =
    ((d : ℝ) - 1) / (d : ℝ) ^ 2 by field_simp [hd.ne']; ring]
  exact div_nonneg (sub_nonneg.mpr hd1) (sq_nonneg _)

private noncomputable def htCodeWeight (d : ℕ) (ε : ℝ) (i : Fin d) : Fin (d + 1) → ℝ :=
  Fin.snoc (htWeight ε i) (1 - (((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) ^ 2) * ε ^ 2)

private noncomputable def htAtom (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.snoc (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)) 0

private lemma htAtom_injective (d : ℕ) : Function.Injective (htAtom d) := by
  intro a b hab
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [htAtom, Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab.symm (single_ne_zero_euclid j)
  | cast j =>
    cases b using Fin.lastCases with
    | last =>
      simp only [htAtom, Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab (single_ne_zero_euclid j)
    | cast k =>
      simp only [htAtom, Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (single_injective_euclid hab)

private lemma htCodeWeight_nonneg {d : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i : Fin d) (a : Fin (d + 1)) : 0 ≤ htCodeWeight d ε i a := by
  cases a using Fin.lastCases with
  | last =>
    simp only [htCodeWeight, Fin.snoc_last, sub_nonneg]
    have hm1 := htMass_le_one i
    have hm0 : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
      positivity
    nlinarith [mul_self_le_mul_self hε0 hε1]
  | cast j => simpa [htCodeWeight] using htWeight_nonneg ε i j

private lemma sum_htCodeWeight_eq_one {d : ℕ} (ε : ℝ) (i : Fin d) :
    ∑ a : Fin (d + 1), htCodeWeight d ε i a = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [htCodeWeight, Fin.snoc_castSucc, Fin.snoc_last, sum_htWeight_eq]
  ring

/-- Heavy-tailed hard family `D_i` (`content/lower_bound.tex:12-23`) on `EuclideanSpace ℝ (Fin d)`:
assigns `ε² / d` to `e_j` (`j ≠ i`), `ε² / d²` to `e_i`, and remaining mass to `0`. -/
noncomputable def htLowerDist (d : ℕ) (ε : ℝ) (i : Fin d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 - (((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) ^ 2) * ε ^ 2) •
      Measure.dirac 0 +
    ∑ j : Fin d,
      ENNReal.ofReal (if j = i then ε ^ 2 / (d : ℝ) ^ 2 else ε ^ 2 / (d : ℝ)) •
        Measure.dirac (EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding lemma for `htLowerDist`. -/
theorem htLowerDist_def (d : ℕ) (ε : ℝ) (i : Fin d) :
    htLowerDist d ε i =
      ENNReal.ofReal (1 - (((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) ^ 2) * ε ^ 2) •
          Measure.dirac 0 +
        ∑ j : Fin d,
          ENNReal.ofReal (if j = i then ε ^ 2 / (d : ℝ) ^ 2 else ε ^ 2 / (d : ℝ)) •
            Measure.dirac (EuclideanSpace.single j (1 : ℝ)) := by rfl

private lemma htLowerDist_eq_map (d : ℕ) (ε : ℝ) (i : Fin d) :
    htLowerDist d ε i = (finCodeDist (htCodeWeight d ε i)).map (htAtom d) := by
  rw [htLowerDist_def, finCodeDist, Measure.map_finset_sum Measurable.of_discrete.aemeasurable,
    Fin.sum_univ_castSucc]
  simp_rw [Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' Measurable.of_discrete]
  simp only [htCodeWeight, htAtom, Fin.snoc_castSucc, Fin.snoc_last, htWeight]
  rw [add_comm]

/-- Each `htLowerDist d ε i` is a probability measure for `0 ≤ ε ≤ 1`. -/
theorem isProbabilityMeasure_htLowerDist {d : ℕ} {ε : ℝ} {i : Fin d}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : IsProbabilityMeasure (htLowerDist d ε i) := by
  have _ : IsProbabilityMeasure (finCodeDist (htCodeWeight d ε i)) :=
    isProbabilityMeasure_finCodeDist (htCodeWeight_nonneg hε0 hε1 i) (sum_htCodeWeight_eq_one ε i)
  rw [htLowerDist_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr ‹_›

/-- Each `htLowerDist d ε i` has finite second moment (`MemLp id 2`) for `0 ≤ ε ≤ 1`. -/
theorem memLp_id_two_htLowerDist {d : ℕ} {ε : ℝ} {i : Fin d}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : MemLp id 2 (htLowerDist d ε i) := by
  rw [htLowerDist_eq_map]
  exact memLp_map_finCodeDist (htCodeWeight_nonneg hε0 hε1 i)
    (sum_htCodeWeight_eq_one ε i) (htAtom d)

/-- Mean vector of `htLowerDist d ε i`: `μ(D_i)_j = ε² / d` for `j ≠ i` and `ε² / d²` for
`j = i` (`content/lower_bound.tex:14-23`). -/
theorem integral_id_htLowerDist {d : ℕ} {ε : ℝ} {i : Fin d}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (j : Fin d) :
    (∫ z, z ∂htLowerDist d ε i) j =
      if j = i then ε ^ 2 / (d : ℝ) ^ 2 else ε ^ 2 / (d : ℝ) := by
  rw [htLowerDist_eq_map, integral_map_finCodeDist (htCodeWeight_nonneg hε0 hε1 i),
    Fin.sum_univ_castSucc]
  simp only [htCodeWeight, htAtom, Fin.snoc_castSucc, Fin.snoc_last, PiLp.add_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero,
    add_zero, EuclideanSpace.single, PiLp.single_apply]
  have hite : ∀ x : Fin d, htWeight ε i x * (if j = x then (1 : ℝ) else 0) =
      if x = j then htWeight ε i j else 0 := fun x ↦ by
    by_cases h : x = j
    · subst h; simp
    · simp [h, mt Eq.symm h]
  simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]
  simp [htWeight]

private lemma covMatrix_htLowerDist_apply {d : ℕ} {ε : ℝ} {i : Fin d}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (r s : Fin d) :
    TauCeti.covMatrix (htLowerDist d ε i) r s =
      (if r = s then htWeight ε i r else 0) - htWeight ε i r * htWeight ε i s := by
  rw [htLowerDist_eq_map, covMatrix_map_finCodeDist (htCodeWeight_nonneg hε0 hε1 i)
    (sum_htCodeWeight_eq_one ε i)]
  have h1 : ∀ t : Fin d, ∑ a : Fin (d + 1), htCodeWeight d ε i a * (htAtom d a) t =
      htWeight ε i t := fun t ↦ by
    rw [Fin.sum_univ_castSucc]
    simp only [htCodeWeight, htAtom, Fin.snoc_castSucc, Fin.snoc_last, PiLp.zero_apply, mul_zero,
      add_zero, EuclideanSpace.single, PiLp.single_apply]
    have hite : ∀ x : Fin d, htWeight ε i x * (if t = x then (1 : ℝ) else 0) =
        if x = t then htWeight ε i t else 0 := fun x ↦ by
      by_cases h : x = t
      · subst h; simp
      · simp [h, mt Eq.symm h]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]; simp
  have h2 : ∑ a : Fin (d + 1), htCodeWeight d ε i a * ((htAtom d a) r * (htAtom d a) s) =
      if r = s then htWeight ε i r else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [htCodeWeight, htAtom, Fin.snoc_castSucc, Fin.snoc_last, PiLp.zero_apply, mul_zero,
      add_zero, EuclideanSpace.single, PiLp.single_apply]
    by_cases hrs : r = s
    · subst hrs
      have hite : ∀ x : Fin d,
          htWeight ε i x * ((if r = x then (1 : ℝ) else 0) * if r = x then 1 else 0) =
            if x = r then htWeight ε i r else 0 := fun x ↦ by
        by_cases h : x = r
        · subst h; simp
        · simp [h, mt Eq.symm h]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hrs, ite_false]
      exact Finset.sum_eq_zero fun l _ ↦ by
        by_cases hrl : r = l
        · by_cases hsl : s = l
          · exact absurd (hrl.trans hsl.symm) hrs
          · simp [hsl]
        · simp [hrl]
  rw [h2, h1 r, h1 s]

/-- Diagonal Loewner upper bound `Σ(D_i) ≤ M^i` (`content/lower_bound.tex:25-32`). -/
theorem covMatrix_htLowerDist_le {d : ℕ} {ε : ℝ} {i : Fin d}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    TauCeti.covMatrix (htLowerDist d ε i) ≤
      Matrix.diagonal fun j : Fin d ↦
        if j = i then ε ^ 2 / (d : ℝ) ^ 2 else ε ^ 2 / (d : ℝ) := by
  rw [Matrix.le_iff]
  have hdiff : Matrix.diagonal (htWeight ε i) - TauCeti.covMatrix (htLowerDist d ε i) =
      Matrix.vecMulVec (htWeight ε i) (star (htWeight ε i)) := by
    ext r s
    rw [Matrix.sub_apply, covMatrix_htLowerDist_apply hε0 hε1, Matrix.diagonal_apply]
    simp [Matrix.vecMulVec]
  simpa [htWeight] using (hdiff ▸ Matrix.posSemidef_vecMulVec_self_star (htWeight ε i))

/-- Strict positive definiteness of `covMatrix (htLowerDist d ε i)` when `0 < ε < 1/2`
(in fact for all `0 < ε < 1`). -/
theorem posDef_covMatrix_htLowerDist {d : ℕ} {ε : ℝ} {i : Fin d}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (TauCeti.covMatrix (htLowerDist d ε i)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (TauCeti.isHermitian_covMatrix _) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (TauCeti.covMatrix (htLowerDist d ε i)).mulVec x =
      (∑ j : Fin d, htWeight ε i j * x j ^ 2) - (∑ j : Fin d, htWeight ε i j * x j) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, covMatrix_htLowerDist_apply hε0.le hε1.le,
      sub_mul, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hite : ∀ s : Fin d, (if r = s then htWeight ε i r else 0) * x s =
          if s = r then htWeight ε i r * x s else 0 := fun s ↦ by
        by_cases h : s = r <;> simp [h, Ne.symm]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    · rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hcs : (∑ j : Fin d, htWeight ε i j * x j) ^ 2 ≤
      (∑ j : Fin d, htWeight ε i j) * (∑ j : Fin d, htWeight ε i j * x j ^ 2) := by
    calc (∑ j : Fin d, htWeight ε i j * x j) ^ 2
        = (∑ j : Fin d,
            Real.sqrt (htWeight ε i j) * (Real.sqrt (htWeight ε i j) * x j)) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_assoc, Real.mul_self_sqrt (htWeight_nonneg ε i j)]
      _ ≤ (∑ j : Fin d, Real.sqrt (htWeight ε i j) ^ 2) *
            (∑ j : Fin d, (Real.sqrt (htWeight ε i j) * x j) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j : Fin d, htWeight ε i j) * (∑ j : Fin d, htWeight ε i j * x j ^ 2) := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (htWeight_nonneg ε i j)
          · exact Finset.sum_congr rfl fun j _ ↦ by
              rw [mul_pow, Real.sq_sqrt (htWeight_nonneg ε i j)]
  have hsum_lt : ∑ j : Fin d, htWeight ε i j < 1 := by
    rw [sum_htWeight_eq]
    have hm1 := htMass_le_one i
    have hm0 : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
      positivity
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hw_pos : 0 < htWeight ε i j₀ := by
    have hd : (0 : ℝ) < d := Nat.cast_pos.mpr i.pos
    unfold htWeight; split_ifs <;> positivity
  have hsum_pos : 0 < ∑ j : Fin d, htWeight ε i j * x j ^ 2 :=
    lt_of_lt_of_le (mul_pos hw_pos (sq_pos_of_ne_zero hj₀))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (htWeight_nonneg ε i j) (sq_nonneg _))
        (Finset.mem_univ j₀))
  rw [hquad]
  nlinarith

private def countCode {n k : ℕ} (c : Fin n → Fin k) (a : Fin k) : ℕ :=
  (Finset.univ.filter fun l ↦ c l = a).card

private lemma pi_htCode_mono_of_count_le {n d : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {i j : Fin d} (c : Fin n → Fin (d + 1))
    (hm : countCode c j.castSucc ≤ countCode c i.castSucc) :
    (Measure.pi fun _ : Fin n ↦ finCodeDist (htCodeWeight d ε i)).real {c} ≤
      (Measure.pi fun _ : Fin n ↦ finCodeDist (htCodeWeight d ε j)).real {c} := by
  rw [pi_finCodeDist_real_singleton (htCodeWeight_nonneg hε0 hε1 i) (sum_htCodeWeight_eq_one ε i),
    pi_finCodeDist_real_singleton (htCodeWeight_nonneg hε0 hε1 j) (sum_htCodeWeight_eq_one ε j)]
  by_cases hij : j = i
  · subst hij; exact le_rfl
  let Si := Finset.univ.filter fun l : Fin n ↦ c l = i.castSucc
  let Sj := Finset.univ.filter fun l : Fin n ↦ c l = j.castSucc
  let Sr := Finset.univ.filter fun l : Fin n ↦ c l ≠ i.castSucc ∧ c l ≠ j.castSucc
  have hsplit : ∀ k : Fin d, ∏ l : Fin n, htCodeWeight d ε k (c l) =
      (∏ l ∈ Si, htCodeWeight d ε k (c l)) * (∏ l ∈ Sj, htCodeWeight d ε k (c l)) *
        (∏ l ∈ Sr, htCodeWeight d ε k (c l)) := fun k ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l ↦ c l = i.castSucc)]
    have hnot : (Finset.univ.filter fun l : Fin n ↦ ¬ c l = i.castSucc) = Sj ∪ Sr := by
      ext l; simp only [Sj, Sr, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases h : c l = j.castSucc
      · simp [h, (Fin.castSucc_injective d).ne hij]
      · simp [h]
    have hdisj : Disjoint Sj Sr := Finset.disjoint_left.mpr fun l h1 h2 ↦
      (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    rw [hnot, Finset.prod_union hdisj, mul_assoc]
  rw [hsplit i, hsplit j]
  have hr_eq : ∏ l ∈ Sr, htCodeWeight d ε i (c l) = ∏ l ∈ Sr, htCodeWeight d ε j (c l) :=
    Finset.prod_congr rfl fun l hl ↦ by
      have hl' := (Finset.mem_filter.mp hl).2
      cases hcl : c l using Fin.lastCases with
      | last => simp [htCodeWeight]
      | cast r =>
        have hri : r ≠ i := fun h ↦ hl'.1 (hcl ▸ congrArg Fin.castSucc h)
        have hrj : r ≠ j := fun h ↦ hl'.2 (hcl ▸ congrArg Fin.castSucc h)
        simp [htCodeWeight, htWeight, hri, hrj]
  rw [hr_eq]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun _ _ ↦ htCodeWeight_nonneg hε0 hε1 j _)
  let a : ℝ := ε ^ 2 / (d : ℝ) ^ 2
  let b : ℝ := ε ^ 2 / (d : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg ε)
  have hconst : ∀ (S : Finset (Fin n)) (u : ℝ) (hu : ∀ l ∈ S, htCodeWeight d ε i (c l) = u),
      ∏ l ∈ S, htCodeWeight d ε i (c l) = u ^ S.card := fun S u hu ↦ by
    rw [← Finset.prod_const]; exact Finset.prod_congr rfl hu
  have hconst_j : ∀ (S : Finset (Fin n)) (u : ℝ) (hu : ∀ l ∈ S, htCodeWeight d ε j (c l) = u),
      ∏ l ∈ S, htCodeWeight d ε j (c l) = u ^ S.card := fun S u hu ↦ by
    rw [← Finset.prod_const]; exact Finset.prod_congr rfl hu
  rw [hconst Si a (fun l hl ↦ by
        rw [(Finset.mem_filter.mp hl).2]; simp [htCodeWeight, htWeight, a]),
    hconst Sj b (fun l hl ↦ by
        rw [(Finset.mem_filter.mp hl).2]; simp [htCodeWeight, htWeight, hij, b]),
    hconst_j Si b (fun l hl ↦ by
        rw [(Finset.mem_filter.mp hl).2]; simp [htCodeWeight, htWeight, Ne.symm hij, b]),
    hconst_j Sj a (fun l hl ↦ by
        rw [(Finset.mem_filter.mp hl).2]; simp [htCodeWeight, htWeight, a])]
  change a ^ countCode c i.castSucc * b ^ countCode c j.castSucc ≤
    b ^ countCode c i.castSucc * a ^ countCode c j.castSucc
  have hpow := pow_le_pow_left₀ ha0 hab (countCode c i.castSucc - countCode c j.castSucc)
  calc a ^ countCode c i.castSucc * b ^ countCode c j.castSucc
      = (a * b) ^ countCode c j.castSucc *
          a ^ (countCode c i.castSucc - countCode c j.castSucc) := by
        rw [mul_pow, mul_right_comm (a ^ _), ← pow_add, Nat.add_sub_cancel' hm]
    _ ≤ (a * b) ^ countCode c j.castSucc * b ^ (countCode c i.castSucc - countCode c j.castSucc) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg (mul_nonneg ha0 (ha0.trans hab)) _)
    _ = b ^ countCode c i.castSucc * a ^ countCode c j.castSucc := by
        rw [mul_pow, mul_comm (a ^ _), mul_right_comm (b ^ _), ← pow_add,
          Nat.add_sub_cancel' hm, mul_comm]

private lemma pi_countCode_ge_eq_binomial {n k : ℕ} {D : Measure (Fin k)}
    [IsProbabilityMeasure D] (a : Fin k) (m : ℕ) :
    (Measure.pi fun _ : Fin n ↦ D).real {c | m ≤ countCode c a} =
      (ProbabilityTheory.binomial n ⟨D.real {a}, measureReal_nonneg,
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩).real (Set.Ici m) := by
  let ν := Measure.pi fun _ : Fin n ↦ D
  let p : Set.Icc (0 : ℝ) 1 := ⟨D.real {a}, measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hslice : ∀ t ≤ n, ν.real {c | countCode c a = t} = Bin(n, p).real {t} := fun t _ ↦ by
    have hpart : {c : Fin n → Fin k | countCode c a = t} =
        ⋃ S ∈ Finset.univ.powersetCard t,
          {c : Fin n → Fin k | (Finset.univ.filter fun l ↦ c l = a) = S} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, countCode]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1⟩
    have hdisj : ((Finset.univ.powersetCard t : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).PairwiseDisjoint
        (fun S ↦ {c : Fin n → Fin k | (Finset.univ.filter fun l ↦ c l = a) = S}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hterm : ∀ S ∈ Finset.univ.powersetCard t,
        ν.real {c : Fin n → Fin k | (Finset.univ.filter fun l ↦ c l = a) = S} =
          (p : ℝ) ^ t * (1 - (p : ℝ)) ^ (n - t) := fun S hS ↦ by
      have hSc : S.card = t := (Finset.mem_powersetCard.mp hS).2
      have hScc : Sᶜ.card = n - t := by
        simpa [Finset.card_compl, Fintype.card_fin] using congrArg (n - ·) hSc
      have hpi_eq : {c : Fin n → Fin k | (Finset.univ.filter fun l ↦ c l = a) = S} =
          Set.univ.pi (fun l : Fin n ↦ if l ∈ S then ({a} : Set (Fin k)) else {a}ᶜ) := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Finset.ext_iff, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h l ↦ by by_cases hl : l ∈ S <;> simp [hl, (h l).mpr, mt (h l).mp],
          fun h l ↦ by
            have hl := h l; by_cases hls : l ∈ S
            · exact ⟨fun _ ↦ hls, fun _ ↦ by simpa [hls] using hl⟩
            · exact ⟨fun hc ↦ absurd hc (by simpa [hls] using hl), fun hm ↦ absurd hm hls⟩⟩
      rw [hpi_eq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
        show Finset.univ.filter (· ∈ S) = S from by ext l; simp,
        show Finset.univ.filter (· ∉ S) = Sᶜ from by ext l; simp]
      have hcompl : D.real {a}ᶜ = 1 - D.real {a} :=
        probReal_compl_eq_one_sub (MeasurableSet.singleton a)
      rw [Finset.prod_congr rfl (g := fun _ ↦ (p : ℝ))
          (fun l hl ↦ by simp [hl, p, measureReal_def]),
        Finset.prod_const, hSc,
        Finset.prod_congr rfl (g := fun _ ↦ 1 - (p : ℝ)) (fun l hl ↦ by
          simp only [Finset.mem_compl] at hl
          simp [hl, p, ← measureReal_def, hcompl]),
        Finset.prod_const, hScc]
    rw [hpart, measureReal_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet,
      Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, binomial_real_singleton]
    ring
  have hsum_ν : ν.real {c | m ≤ countCode c a} =
      ∑ t ∈ Finset.Ico m (n + 1), Bin(n, p).real {t} := by
    have hpart : {c : Fin n → Fin k | m ≤ countCode c a} =
        ⋃ t ∈ Finset.Ico m (n + 1), {c : Fin n → Fin k | countCode c a = t} := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico]
      exact ⟨fun hm ↦ ⟨countCode c a, ⟨hm, Nat.lt_succ_of_le
        ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))⟩, rfl⟩,
        fun ⟨_, ⟨hm, _⟩, h⟩ ↦ h ▸ hm⟩
    have hdisj : ((Finset.Ico m (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun t ↦ {c : Fin n → Fin k | countCode c a = t}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hpart, measureReal_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet]
    exact Finset.sum_congr rfl fun t ht ↦ hslice t (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ht).2)
  have hsum_bin : Bin(n, p).real (Set.Ici m) = ∑ t ∈ Finset.Ico m (n + 1), Bin(n, p).real {t} := by
    conv_lhs => rw [measureReal_def, binomial_eq_sum_dirac, sum_apply]
    have hterm : ∀ t ∈ Finset.Iic n,
        (ENNReal.ofReal ((n.choose t : ℝ) * (p : ℝ) ^ t * (1 - (p : ℝ)) ^ (n - t)) •
          Measure.dirac t) (Set.Ici m) =
        if m ≤ t then ENNReal.ofReal ((n.choose t : ℝ) * (p : ℝ) ^ t * (1 - (p : ℝ)) ^ (n - t))
          else 0 := fun t _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici]
      by_cases hm : m ≤ t <;> simp [Set.indicator, hm]
    conv_lhs =>
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        show (Finset.Iic n).filter (fun t ↦ m ≤ t) = Finset.Ico m (n + 1) by
          ext t; simp [and_comm],
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [ENNReal.toReal_ofReal binomial_nonneg, binomial_real_singleton]
  rw [hsum_ν, hsum_bin]

private lemma htCode_markov_C {n d : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (i : Fin d) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ finCodeDist (htCodeWeight d ε i)).real
      {c | (1 - 2 * ε ^ 2) * (n : ℝ) ≤ (countCode c (Fin.last d) : ℝ)} := by
  let w := htCodeWeight d ε i
  let P := Measure.pi fun _ : Fin n ↦ finCodeDist w
  have hw := htCodeWeight_nonneg hε0.le hε1 i
  have hw1 := sum_htCodeWeight_eq_one ε i
  have _ : IsProbabilityMeasure (finCodeDist w) := isProbabilityMeasure_finCodeDist hw hw1
  have _ : IsProbabilityMeasure P := inferInstance
  let C : Set (Fin n → Fin (d + 1)) :=
    {c | (1 - 2 * ε ^ 2) * (n : ℝ) ≤ (countCode c (Fin.last d) : ℝ)}
  let K : (Fin n → Fin (d + 1)) → ℝ := fun c ↦
    ∑ l : Fin n, if c l ≠ Fin.last d then (1 : ℝ) else 0
  have hK_eq : ∀ c, K c = (n : ℝ) - (countCode c (Fin.last d) : ℝ) := fun c ↦ by
    have hsum : (countCode c (Fin.last d) : ℝ) + K c = n := by
      simp only [countCode, K, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ← Finset.sum_add_distrib]
      rw [show (∑ x : Fin n, ((if c x = Fin.last d then (1 : ℝ) else 0) +
          if c x ≠ Fin.last d then 1 else 0)) = ∑ _x : Fin n, (1 : ℝ) from
        Finset.sum_congr rfl fun x _ ↦ by by_cases h : c x = Fin.last d <;> simp [h]]
      simp
    linarith
  let Cf : Finset (Fin n → Fin (d + 1)) := Finset.univ.filter (· ∈ Cᶜ)
  have hP_Cf : P.real Cᶜ = ∑ c ∈ Cf, P.real {c} := by
    rw [← pi_finCodeDist_real_eq_sum hw hw1 Cf]; congr 1; ext c; simp [Cf]
  have hsum_K : ∑ c : Fin n → Fin (d + 1), K c * P.real {c} ≤ (n : ℝ) * ε ^ 2 := by
    have hexp : ∑ c : Fin n → Fin (d + 1), K c * P.real {c} =
        ∑ l : Fin n, P.real {c | c l ≠ Fin.last d} := by
      simp_rw [K, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      let Fl : Finset (Fin n → Fin (d + 1)) := Finset.univ.filter fun c ↦ c l ≠ Fin.last d
      rw [← show (Fl : Set (Fin n → Fin (d + 1))) = {c | c l ≠ Fin.last d} by ext c; simp [Fl],
        pi_finCodeDist_real_eq_sum hw hw1 Fl, Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp [P, w]
    have hmarg : ∀ l : Fin n, P.real {c | c l ≠ Fin.last d} ≤ ε ^ 2 := fun l ↦ by
      have hpi : {c : Fin n → Fin (d + 1) | c l ≠ Fin.last d} =
          Set.univ.pi fun m ↦ if m = l then ({Fin.last d}ᶜ : Set (Fin (d + 1))) else Set.univ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        exact ⟨fun h m ↦ by split_ifs with hm <;> [exact hm ▸ h; exact Set.mem_univ _],
          fun h ↦ by simpa using h l⟩
      rw [hpi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_eq_single l
        (fun m _ hm ↦ by simp [hm, measure_univ]) (fun hl ↦ absurd (Finset.mem_univ l) hl)]
      simp only [ite_true, ← measureReal_def]
      rw [probReal_compl_eq_one_sub (MeasurableSet.singleton _), finCodeDist_singleton hw]
      simp only [htCodeWeight, Fin.snoc_last]
      have hm1 := htMass_le_one i; have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε; nlinarith
    calc ∑ c : Fin n → Fin (d + 1), K c * P.real {c}
        = ∑ l : Fin n, P.real {c | c l ≠ Fin.last d} := hexp
      _ ≤ ∑ _l : Fin n, ε ^ 2 := Finset.sum_le_sum fun l _ ↦ hmarg l
      _ = (n : ℝ) * ε ^ 2 := by simp
  have hmarkov : 2 * ε ^ 2 * (n : ℝ) * P.real Cᶜ ≤ (n : ℝ) * ε ^ 2 :=
    calc 2 * ε ^ 2 * (n : ℝ) * P.real Cᶜ
        = ∑ c ∈ Cf, 2 * ε ^ 2 * (n : ℝ) * P.real {c} := by rw [hP_Cf, Finset.mul_sum]
      _ ≤ ∑ c ∈ Cf, K c * P.real {c} := Finset.sum_le_sum fun c hc ↦ by
          have hmem : c ∈ Cᶜ := (Finset.mem_filter.mp hc).2
          simp only [C, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hmem
          exact mul_le_mul_of_nonneg_right (by linarith [hK_eq c]) measureReal_nonneg
      _ ≤ ∑ c : Fin n → Fin (d + 1), K c * P.real {c} :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦
            mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) measureReal_nonneg
      _ ≤ (n : ℝ) * ε ^ 2 := hsum_K
  have hden : 0 < 2 * ε ^ 2 * (n : ℝ) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  have hCc_le : P.real Cᶜ ≤ 1 / 2 := by rw [← mul_le_mul_iff_right₀ hden]; linarith
  linarith [probReal_compl_eq_one_sub (μ := P) (Set.toFinite C).measurableSet]

private lemma htCode_C_subset_B {n d : ℕ} (hd : 3 ≤ d) (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε)
    (i : Fin d) (c : Fin n → Fin (d + 1))
    (hc : (1 - 2 * ε ^ 2) * (n : ℝ) ≤ (countCode c (Fin.last d) : ℝ)) :
    (d : ℝ) / 2 ≤ ((Finset.univ.erase i).filter fun j ↦
      (countCode c j.castSucc : ℝ) < 8 * ε ^ 2 * (n : ℝ) / (d : ℝ)).card := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsum_cast : (countCode c (Fin.last d) : ℝ) +
      ∑ j : Fin d, (countCode c j.castSucc : ℝ) = (n : ℝ) := by
    have hnat : countCode c (Fin.last d) + ∑ j : Fin d, countCode c j.castSucc = n := by
      have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (a : Fin (d + 1)) (l : Fin n) ↦ if c l = a then 1 else 0)
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
      simp only [countCode, Finset.card_filter, ← h, Fin.sum_univ_castSucc, add_comm]
    exact_mod_cast hnat
  let τ : ℝ := 8 * ε ^ 2 * (n : ℝ) / (d : ℝ)
  let G := (Finset.univ.erase i).filter fun j ↦ τ ≤ (countCode c j.castSucc : ℝ)
  let F := (Finset.univ.erase i).filter fun j ↦ (countCode c j.castSucc : ℝ) < τ
  have hG_sum : (G.card : ℝ) * τ ≤ ∑ j ∈ Finset.univ.erase i, (countCode c j.castSucc : ℝ) :=
    calc (G.card : ℝ) * τ = ∑ _j ∈ G, τ := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, (countCode c j.castSucc : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ Finset.univ.erase i, (countCode c j.castSucc : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  have herase_le : ∑ j ∈ Finset.univ.erase i, (countCode c j.castSucc : ℝ) ≤ 2 * ε ^ 2 * (n : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ by positivity).trans (by linarith)
  have hG_le : (G.card : ℝ) ≤ (d : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    have h4 : (G.card : ℝ) * τ ≤ 2 * ε ^ 2 * (n : ℝ) := hG_sum.trans herase_le
    have hτ_eq : τ * (d : ℝ) = 8 * ε ^ 2 * (n : ℝ) := by dsimp [τ]; field_simp [hd_pos.ne']
    have hεn : 0 < ε ^ 2 * (n : ℝ) := by positivity
    have hmul : (G.card : ℝ) * 4 * (ε ^ 2 * (n : ℝ)) ≤ (d : ℝ) * (ε ^ 2 * (n : ℝ)) := by
      have h5 : (G.card : ℝ) * (8 * ε ^ 2 * (n : ℝ)) ≤ 2 * ε ^ 2 * (n : ℝ) * (d : ℝ) := by
        calc (G.card : ℝ) * (8 * ε ^ 2 * (n : ℝ)) = ((G.card : ℝ) * τ) * (d : ℝ) := by
              rw [← hτ_eq]; ring
          _ ≤ 2 * ε ^ 2 * (n : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right h4 hd_pos.le
      linarith
    exact le_of_mul_le_mul_right hmul hεn
  have hFG_card : F.card + G.card = d - 1 := by
    simpa [F, G, not_lt, Finset.card_erase_of_mem (Finset.mem_univ i), Fintype.card_fin] using
      (Finset.univ.erase i).card_filter_add_card_filter_not
        (fun j : Fin d ↦ (countCode c j.castSucc : ℝ) < τ)
  rcases eq_or_lt_of_le hd with rfl | hd4
  · have hG0 : G.card = 0 :=
      Nat.lt_one_iff.mp (by exact_mod_cast (hG_le.trans_lt (by norm_num) : (G.card : ℝ) < 1))
    have hF2 : F.card = 2 := by omega
    rw [hF2]; norm_num
  · have hd4_r : (4 : ℝ) ≤ d := by exact_mod_cast hd4
    have hFG_r : (F.card : ℝ) + (G.card : ℝ) = (d : ℝ) - 1 := by
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [← hsub]; exact_mod_cast hFG_card
    linarith

end HardFamily

section DimensionTwo

private noncomputable def htCodeWeight2 (q : ℝ) : Fin 5 → ℝ :=
  ![(1 - q) / 4, (1 - q) / 4, (1 - q) / 4, (1 - q) / 4, q]

private noncomputable def htAtom2 (σ₁ σ₂ : ℝ) (i : Fin 2) : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let s : ℝ := if i = 0 then 1 else -1
  ![σ₁ • e₀ + σ₂ • e₁, σ₁ • e₀ - σ₂ • e₁, -σ₁ • e₀ + σ₂ • e₁, -σ₁ • e₀ - σ₂ • e₁, s • e₀]

private lemma htCodeWeight2_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : Fin 5) :
    0 ≤ htCodeWeight2 q a := by
  fin_cases a <;> dsimp [htCodeWeight2] <;> linarith

private lemma sum_htCodeWeight2_eq_one (q : ℝ) : ∑ a : Fin 5, htCodeWeight2 q a = 1 := by
  rw [Fin.sum_univ_five]; dsimp [htCodeWeight2]; ring

private lemma htAtom2_injective {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (i : Fin 2) :
    Function.Injective (htAtom2 σ₁ σ₂ i) := by
  intro a b hab
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hab
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hab
  by_cases hi : i = 0 <;> fin_cases a <;> fin_cases b <;>
    simp [htAtom2, hi] at h0 h1 <;>
    try rfl
  all_goals linarith

/-- Two-distribution Bernoulli×Rademacher hard family for `d = 2`: with probability `1 - q`
draws uniformly from `{±σ₁ e₀ ± σ₂ e₁}` and with probability `q` outputs `e₀` (`i = 0`) vs `-e₀`
(`i = 1`). -/
noncomputable def htLowerDist2 (q σ₁ σ₂ : ℝ) (i : Fin 2) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let s : ℝ := if i = 0 then 1 else -1
  ENNReal.ofReal ((1 - q) / 4) • Measure.dirac (σ₁ • e₀ + σ₂ • e₁) +
    ENNReal.ofReal ((1 - q) / 4) • Measure.dirac (σ₁ • e₀ - σ₂ • e₁) +
    ENNReal.ofReal ((1 - q) / 4) • Measure.dirac (-σ₁ • e₀ + σ₂ • e₁) +
    ENNReal.ofReal ((1 - q) / 4) • Measure.dirac (-σ₁ • e₀ - σ₂ • e₁) +
    ENNReal.ofReal q • Measure.dirac (s • e₀)

/-- Definitional unfolding lemma for `htLowerDist2`. -/
theorem htLowerDist2_def (q σ₁ σ₂ : ℝ) (i : Fin 2) :
    htLowerDist2 q σ₁ σ₂ i =
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      let s : ℝ := if i = 0 then 1 else -1
      ENNReal.ofReal ((1 - q) / 4) • Measure.dirac (σ₁ • e₀ + σ₂ • e₁) +
        ENNReal.ofReal ((1 - q) / 4) • Measure.dirac (σ₁ • e₀ - σ₂ • e₁) +
        ENNReal.ofReal ((1 - q) / 4) • Measure.dirac (-σ₁ • e₀ + σ₂ • e₁) +
        ENNReal.ofReal ((1 - q) / 4) • Measure.dirac (-σ₁ • e₀ - σ₂ • e₁) +
        ENNReal.ofReal q • Measure.dirac (s • e₀) := by rfl

private lemma htLowerDist2_eq_map (q σ₁ σ₂ : ℝ) (i : Fin 2) :
    htLowerDist2 q σ₁ σ₂ i = (finCodeDist (htCodeWeight2 q)).map (htAtom2 σ₁ σ₂ i) := by
  rw [htLowerDist2_def, finCodeDist, Measure.map_finset_sum Measurable.of_discrete.aemeasurable,
    Fin.sum_univ_five]
  simp_rw [Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' Measurable.of_discrete]
  simp only [htCodeWeight2, htAtom2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, add_assoc]

/-- Each `htLowerDist2 q σ₁ σ₂ i` is a probability measure for `0 ≤ q ≤ 1`. -/
theorem isProbabilityMeasure_htLowerDist2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ₁ σ₂ : ℝ) (i : Fin 2) : IsProbabilityMeasure (htLowerDist2 q σ₁ σ₂ i) := by
  have _ : IsProbabilityMeasure (finCodeDist (htCodeWeight2 q)) :=
    isProbabilityMeasure_finCodeDist (htCodeWeight2_nonneg hq0 hq1) (sum_htCodeWeight2_eq_one q)
  rw [htLowerDist2_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr ‹_›

/-- Each `htLowerDist2 q σ₁ σ₂ i` has finite second moment (`MemLp id 2`) for `0 ≤ q ≤ 1`. -/
theorem memLp_id_two_htLowerDist2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ₁ σ₂ : ℝ) (i : Fin 2) : MemLp id 2 (htLowerDist2 q σ₁ σ₂ i) := by
  rw [htLowerDist2_eq_map]
  exact memLp_map_finCodeDist (htCodeWeight2_nonneg hq0 hq1)
    (sum_htCodeWeight2_eq_one q) (htAtom2 σ₁ σ₂ i)

/-- Mean vector of `htLowerDist2 q σ₁ σ₂ i`: `(if i = 0 then q else -q) • e₀`. -/
theorem integral_id_htLowerDist2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ₁ σ₂ : ℝ) (i : Fin 2) :
    (∫ z, z ∂htLowerDist2 q σ₁ σ₂ i) =
      (if i = 0 then q else -q) • EuclideanSpace.single 0 (1 : ℝ) := by
  rw [htLowerDist2_eq_map, integral_map_finCodeDist (htCodeWeight2_nonneg hq0 hq1),
    Fin.sum_univ_five]
  dsimp [htCodeWeight2, htAtom2]; ext j
  fin_cases j <;> fin_cases i <;> simp [EuclideanSpace.single]

private lemma covMatrix_htLowerDist2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ₁ σ₂ : ℝ) (i : Fin 2) :
    TauCeti.covMatrix (htLowerDist2 q σ₁ σ₂ i) =
      Matrix.diagonal ![(1 - q) * σ₁ ^ 2 + q * (1 - q), (1 - q) * σ₂ ^ 2] := by
  rw [htLowerDist2_eq_map]; ext r s
  rw [covMatrix_map_finCodeDist (htCodeWeight2_nonneg hq0 hq1) (sum_htCodeWeight2_eq_one q)
    (htAtom2 σ₁ σ₂ i) r s, Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
  dsimp [htCodeWeight2, htAtom2]
  fin_cases r <;> fin_cases s <;> fin_cases i <;> simp <;> ring

/-- Strict positive definiteness of `covMatrix (htLowerDist2 q σ₁ σ₂ i)` when `0 < q < 1`
and `0 < σ₁, σ₂`. -/
theorem posDef_covMatrix_htLowerDist2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (i : Fin 2) :
    (TauCeti.covMatrix (htLowerDist2 q σ₁ σ₂ i)).PosDef := by
  rw [covMatrix_htLowerDist2 hq0.le hq1.le σ₁ σ₂ i]
  refine Matrix.PosDef.diagonal fun j ↦ ?_
  have : 0 < 1 - q := sub_pos.mpr hq1
  fin_cases j <;> [change 0 < (1 - q) * σ₁ ^ 2 + q * (1 - q); change 0 < (1 - q) * σ₂ ^ 2] <;>
    positivity

private lemma lb_ht_afeq_dim2 {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hn_bound : 64 * (2 : ℝ) * Real.log (1 / δ) ≤ (n : ℝ))
    (hδ_bound : 100 * Real.log (2 * (2 : ℝ)) ≤ Real.log (1 / δ)) :
    ∃ (𝒟 : Set (Measure (EuclideanSpace ℝ (Fin 2)))),
      𝒟.Nonempty ∧
      (∀ D ∈ 𝒟, IsProbabilityMeasure D ∧ MemLp id 2 D ∧ (TauCeti.covMatrix D).PosDef) ∧
      ∀ (μ_hat : (Fin n → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)),
        ∃ D ∈ 𝒟,
          δ ≤ (Measure.pi fun _ : Fin n ↦ D).real
            {X | (1 / 60 : ℝ) * Real.sqrt ((2 : ℝ) * Real.log (1 / δ) /
              ((n : ℝ) * Real.log (2 : ℝ))) ≤
              ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D) (∫ z, z ∂D) (μ_hat X)} := by
  have hlogd_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hn_pos : (0 : ℝ) < n := by nlinarith [Real.log_two_gt_d9]
  let q : ℝ := Real.log (1 / δ) / (4 * (n : ℝ))
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq_half : q ≤ 1 / 2 := by dsimp [q]; rw [div_le_iff₀ (by positivity)]; linarith
  have hq1 : q < 1 := lt_of_le_of_lt hq_half (by norm_num)
  let D₀ := htLowerDist2 q q q 0; let D₁ := htLowerDist2 q q q 1
  refine ⟨{D₀, D₁}, ⟨D₀, by simp⟩, fun D hD ↦ ?_, fun μ_hat ↦ ?_⟩
  · rcases hD with rfl | rfl <;>
      exact ⟨isProbabilityMeasure_htLowerDist2 hq0.le hq1.le q q _,
        memLp_id_two_htLowerDist2 hq0.le hq1.le q q _,
        posDef_covMatrix_htLowerDist2 hq0 hq1 hq0 hq0 _⟩
  · let r : ℝ := (1 / 60 : ℝ) * Real.sqrt ((2 : ℝ) * Real.log (1 / δ) /
      ((n : ℝ) * Real.log (2 : ℝ)))
    have hr_le : r ≤ Real.sqrt (q / 2) := by
      dsimp [r]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 60), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hc : (1 / 60 : ℝ) ^ 2 * ((2 : ℝ) / Real.log (2 : ℝ)) ≤ 1 / 8 := by
        rw [mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith [Real.log_two_gt_d9]
      calc (1 / 60 : ℝ) ^ 2 * ((2 : ℝ) * Real.log (1 / δ) / ((n : ℝ) * Real.log (2 : ℝ)))
          = ((1 / 60 : ℝ) ^ 2 * ((2 : ℝ) / Real.log (2 : ℝ))) *
              (Real.log (1 / δ) / (n : ℝ)) := by ring
        _ ≤ (1 / 8 : ℝ) * (Real.log (1 / δ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = q / 2 := by dsimp [q]; ring
    have h1mq_pow : 2 * δ ≤ (1 - q) ^ n := by
      have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
      have h_add : (1 - q)⁻¹ ≤ Real.exp (q / (1 - q)) := by
        have := Real.add_one_le_exp (q / (1 - q))
        rwa [show q / (1 - q) + 1 = (1 - q)⁻¹ by field_simp [h1mq_pos.ne']; ring] at this
      have h_exp_le : Real.exp (-2 * q) ≤ 1 - q := by
        have h_le2 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1mq_pos]; nlinarith
        have h1 : Real.exp (-(2 * q)) ≤ Real.exp (-(q / (1 - q))) :=
          Real.exp_le_exp.mpr (neg_le_neg h_le2)
        have h2 : Real.exp (-(q / (1 - q))) ≤ 1 - q := by
          rw [Real.exp_neg]; exact inv_le_of_inv_le₀ h1mq_pos h_add
        simpa [neg_mul] using h1.trans h2
      have hpow : Real.exp (-(1 / 2 : ℝ) * Real.log (1 / δ)) ≤ (1 - q) ^ n := by
        have hn_eq : (n : ℝ) * (-2 * q) = -(1 / 2 : ℝ) * Real.log (1 / δ) := by
          dsimp [q]; field_simp [hn_pos.ne']; ring
        rw [← hn_eq, Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le h_exp_le n
      have hsqrt_δ : Real.sqrt δ = Real.exp (-(1 / 2 : ℝ) * Real.log (1 / δ)) := by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul,
          show (2 : ℕ) * (-(1 / 2 : ℝ) * Real.log (1 / δ)) = -Real.log (1 / δ) by ring,
          Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ0), inv_div, div_one]
      have h2δ_le : 2 * δ ≤ Real.sqrt δ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * δ)]
        refine Real.sqrt_le_sqrt ?_
        have h4_log : Real.log (4 : ℝ) ≤ Real.log (1 / δ) := by
          have := Real.log_two_gt_d9
          rw [show (4 : ℝ) = 2 * 2 by norm_num]; linarith
        have h4_le : (4 : ℝ) ≤ 1 / δ :=
          (Real.log_le_log_iff (by norm_num) (div_pos zero_lt_one hδ0)).mp h4_log
        rw [le_div_iff₀ hδ0] at h4_le; nlinarith
      exact h2δ_le.trans (hsqrt_δ ▸ hpow)
    let w := htCodeWeight2 q
    let P_c := Measure.pi fun _ : Fin n ↦ finCodeDist w
    have hw := htCodeWeight2_nonneg hq0.le hq1.le
    have hw1 := sum_htCodeWeight2_eq_one q
    have _ : IsProbabilityMeasure (finCodeDist w) := isProbabilityMeasure_finCodeDist hw hw1
    let E : Set (Fin n → Fin 5) := {c | ∀ l : Fin n, c l ≠ 4}
    have hE_prob : P_c.real E = (1 - q) ^ n := by
      have hpi : E = Set.univ.pi fun _ : Fin n ↦ ({4}ᶜ : Set (Fin 5)) := by ext c; simp [E]
      have h1 : (finCodeDist w).real ({4}ᶜ : Set (Fin 5)) = 1 - q := by
        rw [probReal_compl_eq_one_sub (MeasurableSet.singleton _), finCodeDist_singleton hw]
        simp [htCodeWeight2]
      rw [hpi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
        Finset.prod_congr rfl (fun _ _ ↦ by simpa [measureReal_def] using h1)]
      simp
    let Φ₀ : (Fin n → Fin 5) → (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      fun c l ↦ htAtom2 q q 0 (c l)
    let Φ₁ : (Fin n → Fin 5) → (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      fun c l ↦ htAtom2 q q 1 (c l)
    have hΦ_eq : ∀ c ∈ E, Φ₀ c = Φ₁ c := fun c hc ↦ funext fun l ↦ by
      have hl : c l ≠ 4 := hc l
      obtain ⟨v, hv⟩ : ∃ v : Fin 5, c l = v := ⟨c l, rfl⟩
      fin_cases v <;> simp [hv, Φ₀, Φ₁, htAtom2] at hl ⊢
    let Fail₀ : Set (Fin n → Fin 5) :=
      {c | r ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D₀) (∫ z, z ∂D₀)
        (μ_hat (Φ₀ c))}
    let Fail₁ : Set (Fin n → Fin 5) :=
      {c | r ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D₁) (∫ z, z ∂D₁)
        (μ_hat (Φ₁ c))}
    have hpoint : ∀ x : EuclideanSpace ℝ (Fin 2),
        (x 0 ≤ 0 → Real.sqrt (q / 2) ≤
          ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D₀) (∫ z, z ∂D₀) x) ∧
        (0 ≤ x 0 → Real.sqrt (q / 2) ≤
          ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D₁) (∫ z, z ∂D₁) x) := fun x ↦ by
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : e₀ ≠ 0 := single_ne_zero_euclid 0
      have hbound : ∀ i : Fin 2, q ≤ |⟪x - ∫ z, z ∂htLowerDist2 q q q i, e₀⟫| →
          Real.sqrt (q / 2) ≤
            ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (htLowerDist2 q q q i))
              (∫ z, z ∂htLowerDist2 q q q i) x := fun i hgap ↦ by
        have hpos := posDef_covMatrix_htLowerDist2 hq0 hq1 hq0 hq0 i
        have hproj := div_sqrt_inner_le_mahalanobisDist hpos (x - ∫ z, z ∂htLowerDist2 q q q i) he₀
        have hm_eq : ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (htLowerDist2 q q q i))
            0 (x - ∫ z, z ∂htLowerDist2 q q q i) =
            ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (htLowerDist2 q q q i))
              (∫ z, z ∂htLowerDist2 q q q i) x := by simp [mahalanobisDist_def]
        rw [hm_eq] at hproj
        have hvar_pos : 0 < ⟪e₀, (TauCeti.covMatrix (htLowerDist2 q q q i)).toEuclideanLin e₀⟫ := by
          have hdot : ⟪e₀, (TauCeti.covMatrix (htLowerDist2 q q q i)).toEuclideanLin e₀⟫ =
              e₀.ofLp ⬝ᵥ (TauCeti.covMatrix (htLowerDist2 q q q i)).mulVec e₀.ofLp := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
              Matrix.mulVec, dotProduct, mul_comm]
          rw [hdot]; exact hpos.dotProduct_mulVec_pos (fun h ↦ he₀ (by ext k; exact congrFun h k))
        have hvar_le :
            ⟪e₀, (TauCeti.covMatrix (htLowerDist2 q q q i)).toEuclideanLin e₀⟫ ≤ 2 * q := by
          rw [covMatrix_htLowerDist2 hq0.le hq1.le q q i]
          have hdot : ⟪e₀, (Matrix.diagonal ![(1 - q) * q ^ 2 + q * (1 - q),
              (1 - q) * q ^ 2]).toEuclideanLin e₀⟫ = (1 - q) * q ^ 2 + q * (1 - q) := by
            simp [e₀, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]
          rw [hdot]; nlinarith [sq_nonneg q]
        have hq_div : Real.sqrt (q / 2) = q / Real.sqrt (2 * q) := by
          rw [eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.sqrt_mul (by positivity),
            show q / 2 * (2 * q) = q ^ 2 by ring, Real.sqrt_sq hq0.le]
        exact hq_div ▸ (div_le_div₀ (abs_nonneg _) hgap (Real.sqrt_pos.mpr hvar_pos)
          (Real.sqrt_le_sqrt hvar_le)).trans hproj
      refine ⟨fun hx0 ↦ hbound 0 ?_, fun hx0 ↦ hbound 1 ?_⟩
      · have hint := integral_id_htLowerDist2 hq0.le hq1.le q q 0
        have hin : ⟪x - ∫ z, z ∂D₀, e₀⟫ = x 0 - q := by
          rw [hint, real_inner_comm]
          simp [e₀, EuclideanSpace.inner_single_left, EuclideanSpace.single]
        rw [hin, abs_of_nonpos (by linarith)]; linarith
      · have hint := integral_id_htLowerDist2 hq0.le hq1.le q q 1
        have hin : ⟪x - ∫ z, z ∂D₁, e₀⟫ = x 0 + q := by
          rw [hint, real_inner_comm]
          simp [e₀, EuclideanSpace.inner_single_left, EuclideanSpace.single]
        rw [hin, abs_of_nonneg (by linarith)]; linarith
    have hE_cov : E ⊆ Fail₀ ∪ Fail₁ := fun c hc ↦ by
      rcases le_total ((μ_hat (Φ₀ c)) 0) 0 with hneg | hpos
      · left; exact hr_le.trans ((hpoint (μ_hat (Φ₀ c))).1 hneg)
      · right; dsimp [Fail₁]; rw [← hΦ_eq c hc]; exact hr_le.trans ((hpoint (μ_hat (Φ₀ c))).2 hpos)
    have hdisj : δ ≤ P_c.real Fail₀ ∨ δ ≤ P_c.real Fail₁ := by
      by_contra hnot; push Not at hnot
      have _ : IsProbabilityMeasure P_c := inferInstance
      have hsub := (measureReal_mono (μ := P_c) hE_cov).trans
        (measureReal_union_le (μ := P_c) Fail₀ Fail₁)
      linarith [h1mq_pow, hE_prob]
    rcases hdisj with h0 | h1
    · refine ⟨D₀, by simp, h0.trans ?_⟩
      have hpre := pi_finCodeDist_real_preimage_le hw hw1 (htAtom2_injective hq0 hq0 0)
        {X | r ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D₀) (∫ z, z ∂D₀)
          (μ_hat X)}
      rwa [← htLowerDist2_eq_map] at hpre
    · refine ⟨D₁, by simp, h1.trans ?_⟩
      have hpre := pi_finCodeDist_real_preimage_le hw hw1 (htAtom2_injective hq0 hq0 1)
        {X | r ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D₁) (∫ z, z ∂D₁)
          (μ_hat X)}
      rwa [← htLowerDist2_eq_map] at hpre

end DimensionTwo

section MainTheorem

private lemma htCode_A_prob {n d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (hn_bound : 64 * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ))
    (hδ_bound : 100 * Real.log (2 * (d : ℝ)) ≤ Real.log (1 / δ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt_half : ε < 1 / 2)
    (hε_sq : ε ^ 2 = (1 / 64 : ℝ) * ((d : ℝ) * Real.log (1 / ((d : ℝ) * δ)) /
      ((n : ℝ) * Real.log (d : ℝ)))) (i : Fin d) :
    2 * (d : ℝ) * δ ≤ (Measure.pi fun _ : Fin n ↦ finCodeDist (htCodeWeight d ε i)).real
      {c | 8 * ε ^ 2 * (n : ℝ) / (d : ℝ) ≤ (countCode c i.castSucc : ℝ)} := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlogd_gt1 : 1 < Real.log (d : ℝ) := by
    have hexp_lt : Real.exp 1 < (d : ℝ) := Real.exp_one_lt_three.trans_le (by exact_mod_cast hd)
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlogd_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlogd_gt1
  let y : ℝ := Real.log (1 / ((d : ℝ) * δ))
  have hy_eq : y = Real.log (1 / δ) - Real.log (d : ℝ) := by
    dsimp [y]
    rw [show 1 / ((d : ℝ) * δ) = (1 / δ) / (d : ℝ) by ring,
      Real.log_div (div_pos zero_lt_one hδ0).ne' hd_pos.ne']
  have hy_ge_99 : 99 * Real.log (d : ℝ) ≤ y := by
    have := Real.log_le_log hd_pos (by linarith : (d : ℝ) ≤ 2 * (d : ℝ)); linarith
  have hy_pos : 99 ≤ y := by nlinarith
  have hlog_inv_pos : 0 < Real.log (1 / δ) := by linarith
  have hn_pos_r : (0 : ℝ) < n := by nlinarith
  let x : ℝ := 8 * ε ^ 2 * (n : ℝ) / (d : ℝ)
  have hx_eq : x = y / (8 * Real.log (d : ℝ)) := by
    dsimp [x]; rw [hε_sq]; field_simp [hd_pos.ne', hn_pos_r.ne', hlogd_pos.ne']; ring
  have hx_ge_12 : 12 ≤ x := by rw [hx_eq, le_div_iff₀ (by positivity)]; linarith
  let k : ℕ := Nat.ceil x
  have hk_ge_x : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk_le_98x : (k : ℝ) ≤ (9 / 8 : ℝ) * x := by
    have hk_lt : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith); linarith
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by linarith)
  have hk_lt_n : k < n := by
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hk_r : (k : ℝ) < (n : ℝ) := by
      calc (k : ℝ) ≤ (9 / 8 : ℝ) * x := hk_le_98x
        _ = (9 / 64 : ℝ) * (y / Real.log (d : ℝ)) := by rw [hx_eq]; ring
        _ ≤ (9 / 64 : ℝ) * Real.log (1 / δ) := mul_le_mul_of_nonneg_left
            ((div_le_iff₀ hlogd_pos).mpr (by nlinarith)) (by norm_num)
        _ < 64 * (d : ℝ) * Real.log (1 / δ) := by nlinarith
        _ ≤ (n : ℝ) := hn_bound
    exact_mod_cast hk_r
  let p : ℝ := ε ^ 2 / (d : ℝ) ^ 2
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]
    nlinarith [show (3 : ℝ) ≤ d from by exact_mod_cast hd]
  have hset : {c : Fin n → Fin (d + 1) | x ≤ (countCode c i.castSucc : ℝ)} =
      {c | k ≤ countCode c i.castSucc} := by ext c; simp [k, Nat.ceil_le]
  have hw := htCodeWeight_nonneg hε_pos.le (hε_lt_half.trans (by norm_num)).le i
  have hw1 := sum_htCodeWeight_eq_one ε i
  have _ : IsProbabilityMeasure (finCodeDist (htCodeWeight d ε i)) :=
    isProbabilityMeasure_finCodeDist hw hw1
  have hp_eq : (finCodeDist (htCodeWeight d ε i)).real {i.castSucc} = p := by
    rw [finCodeDist_singleton hw]; simp [htCodeWeight, htWeight, p]
  rw [hset, pi_countCode_ge_eq_binomial]
  refine le_trans ?_ ((binomial_ge_ash_lower_bound (n := n) (k := k) (p := p)
    hk_pos hk_lt_n hp0 hp1).trans_eq (congrArg (fun q : unitInterval ↦
      (ProbabilityTheory.binomial n q).real (Set.Ici k)) (Subtype.ext hp_eq.symm)))
  let a : ℝ := (k : ℝ) / (n : ℝ)
  have ha_pos : 0 < a := by positivity
  have ha1 : a < 1 := (div_lt_one hn_pos_r).mpr (by exact_mod_cast hk_lt_n)
  have hx_p : x = 8 * (d : ℝ) * (n : ℝ) * p := by dsimp [x, p]; field_simp [hd_pos.ne']
  have hp_lt_a : p < a := (lt_div_iff₀ hn_pos_r).mpr <| by
    rw [mul_comm]
    refine lt_of_lt_of_le ?_ (hx_p ▸ hk_ge_x)
    nlinarith [show (3 : ℝ) ≤ d from by exact_mod_cast hd, mul_pos hn_pos_r hp0]
  have hna_eq : (n : ℝ) * a = (k : ℝ) := by dsimp [a]; field_simp [hn_pos_r.ne']
  have hkl_le : (n : ℝ) * InformationTheory.binaryKLDiv a p ≤ (1 / 2 : ℝ) * y := by
    have h2neg : (1 - a) * Real.log ((1 - a) / (1 - p)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1.le)
        ((Real.log_nonpos_iff (div_pos (sub_pos.mpr ha1) (sub_pos.mpr hp1)).le).mpr
          ((div_le_one (sub_pos.mpr hp1)).mpr (by linarith)))
    have hratio : a / p ≤ 9 * (d : ℝ) := by
      rw [show a / p = (k : ℝ) / ((n : ℝ) * p) by dsimp [a]; ring,
        div_le_iff₀ (mul_pos hn_pos_r hp0)]
      linarith [hk_le_98x, hx_p]
    have hlog9d : Real.log (9 * (d : ℝ)) ≤ 3 * Real.log (d : ℝ) := by
      rw [Real.log_mul (by norm_num) hd_pos.ne',
        show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hd : (3 : ℝ) ≤ d)]
    have hk_bound : (k : ℝ) ≤ (9 / 64 : ℝ) * y / Real.log (d : ℝ) := by
      calc (k : ℝ) ≤ (9 / 8 : ℝ) * x := hk_le_98x
        _ = (9 / 64 : ℝ) * y / Real.log (d : ℝ) := by rw [hx_eq]; ring
    calc (n : ℝ) * InformationTheory.binaryKLDiv a p
        ≤ (n : ℝ) * (a * Real.log (a / p)) := mul_le_mul_of_nonneg_left
            (by rw [InformationTheory.binaryKLDiv_def]; linarith) hn_pos_r.le
      _ = (k : ℝ) * Real.log (a / p) := by rw [← mul_assoc, hna_eq]
      _ ≤ (k : ℝ) * (3 * Real.log (d : ℝ)) := mul_le_mul_of_nonneg_left
          ((Real.log_le_log (div_pos ha_pos hp0) hratio).trans hlog9d) (Nat.cast_nonneg k)
      _ ≤ ((9 / 64 : ℝ) * y / Real.log (d : ℝ)) * (3 * Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_bound (by positivity)
      _ = (27 / 64 : ℝ) * y := by field_simp [hlogd_pos.ne']; ring
      _ ≤ (1 / 2 : ℝ) * y := by linarith
  have hpref_sq : 4 * (8 * (n : ℝ) * a * (1 - a)) ≤ Real.exp y := by
    have h8na : 8 * (n : ℝ) * a * (1 - a) ≤ (9 / 8 : ℝ) * y := by
      have h1 : 8 * (n : ℝ) * a * (1 - a) ≤ 8 * (k : ℝ) := by
        rw [show 8 * (n : ℝ) * a = 8 * (k : ℝ) by rw [mul_assoc, hna_eq]]
        nlinarith [show 0 ≤ (k : ℝ) from Nat.cast_nonneg k]
      have h2 : 8 * (k : ℝ) ≤ (9 / 8 : ℝ) * y / Real.log (d : ℝ) := by
        calc 8 * (k : ℝ) ≤ 8 * ((9 / 8 : ℝ) * x) := by linarith [hk_le_98x]
          _ = (9 / 8 : ℝ) * y / Real.log (d : ℝ) := by rw [hx_eq]; ring
      exact h1.trans (h2.trans (div_le_self (by positivity) hlogd_gt1.le))
    have hsum_exp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ y) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum_exp
    nlinarith
  have hpref_pos : 0 < 8 * (n : ℝ) * a * (1 - a) := by have := sub_pos.mpr ha1; positivity
  have hpref_le : 2 * Real.sqrt (8 * (n : ℝ) * a * (1 - a)) ≤ Real.exp (y / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (8 * (n : ℝ) * a * (1 - a))),
      ← Real.sqrt_sq (Real.exp_pos (y / 2)).le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (y / 2) = y by ring]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hpref_pos.le]; linarith)
  have h2_eq : 2 * ((d : ℝ) * δ) = 2 * Real.exp (-y) := by
    dsimp [y]
    rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one (mul_pos hd_pos hδ0)), inv_div, div_one]
  have hfin : 2 * Real.exp (-y) ≤
      (1 / Real.sqrt (8 * (n : ℝ) * a * (1 - a))) * Real.exp (-(1 / 2 : ℝ) * y) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hpref_pos)]
    calc 2 * Real.exp (-y) * Real.sqrt (8 * (n : ℝ) * a * (1 - a))
        = Real.exp (-y) * (2 * Real.sqrt (8 * (n : ℝ) * a * (1 - a))) := by ring
      _ ≤ Real.exp (-y) * Real.exp (y / 2) := mul_le_mul_of_nonneg_left hpref_le (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * y) := by rw [← Real.exp_add]; congr 1; ring
  calc 2 * (d : ℝ) * δ = 2 * Real.exp (-y) := by rw [mul_assoc, h2_eq]
    _ ≤ (1 / Real.sqrt (8 * (n : ℝ) * a * (1 - a))) * Real.exp (-(1 / 2 : ℝ) * y) := hfin
    _ ≤ (1 / Real.sqrt (8 * (n : ℝ) * a * (1 - a))) *
          Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv a p) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private lemma ht_maha_on_S {n d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (i₀ : Fin d) (c : Fin n → Fin (d + 1)) (z : EuclideanSpace ℝ (Fin d))
    (hcA : 8 * ε ^ 2 * (n : ℝ) / (d : ℝ) ≤ (countCode c i₀.castSucc : ℝ))
    (hcB : (d : ℝ) / 2 ≤ ((Finset.univ.erase i₀).filter fun j ↦
      (countCode c j.castSucc : ℝ) < 8 * ε ^ 2 * (n : ℝ) / (d : ℝ)).card) :
    ∃ k : Fin d,
      ε / 6 ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (htLowerDist d ε k))
        (∫ w, w ∂htLowerDist d ε k) z ∧
      countCode c k.castSucc ≤ countCode c i₀.castSucc := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let x : ℝ := 8 * ε ^ 2 * (n : ℝ) / (d : ℝ)
  let J := (Finset.univ.erase i₀).filter fun j ↦ (countCode c j.castSucc : ℝ) < x
  by_cases hA_case : ∀ j ∈ J, z j ≤ ε ^ 2 / (2 * (d : ℝ))
  · refine ⟨i₀, (by linarith : ε / 6 ≤ ε / 4).trans ?_, le_rfl⟩
    let M := Matrix.diagonal fun j : Fin d ↦
      if j = i₀ then ε ^ 2 / (d : ℝ) ^ 2 else ε ^ 2 / (d : ℝ)
    have hposD := posDef_covMatrix_htLowerDist hε0 hε1 (i := i₀)
    have hm_anti := mahalanobisDist_antitone_of_posDef_le hposD
      (covMatrix_htLowerDist_le hε0.le hε1.le (i := i₀)) (z - ∫ w, w ∂htLowerDist d ε i₀)
    simp only [mahalanobisDist_def, sub_zero] at hm_anti ⊢
    have hM_pos : M.PosDef := Matrix.PosDef.diagonal fun j ↦ by split_ifs <;> positivity
    have hM_sq : (ε / 4) ^ 2 ≤
        ProbabilityTheory.mahalanobisForm M (z - ∫ w, w ∂htLowerDist d ε i₀) := by
      rw [mahalanobisForm_diagonal (fun j ↦ by dsimp [M]; split_ifs <;> positivity)]
      have hsum_J : ∑ _j ∈ J, (ε ^ 2 / (2 * (d : ℝ))) ^ 2 / (ε ^ 2 / (d : ℝ)) ≤
          ∑ j : Fin d, (z j - (∫ w, w ∂htLowerDist d ε i₀) j) ^ 2 /
            (if j = i₀ then ε ^ 2 / (d : ℝ) ^ 2 else ε ^ 2 / (d : ℝ)) := by
        refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ by positivity)
        have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
        have hmean := integral_id_htLowerDist hε0.le hε1.le (i := i₀) j
        simp only [hj_ne, ite_false] at hmean ⊢; rw [hmean]
        have hzj : z j ≤ ε ^ 2 / (2 * (d : ℝ)) := hA_case j hj
        have hgap : ε ^ 2 / (2 * (d : ℝ)) ≤ |z j - ε ^ 2 / (d : ℝ)| := by
          have h2d : ε ^ 2 / (2 * (d : ℝ)) = (1 / 2 : ℝ) * (ε ^ 2 / (d : ℝ)) := by ring
          have hd_sq : 0 < ε ^ 2 / (d : ℝ) := by positivity
          rw [abs_of_nonpos (by linarith)]; linarith
        have hsq : (ε ^ 2 / (2 * (d : ℝ))) ^ 2 ≤ (z j - ε ^ 2 / (d : ℝ)) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hgap 2
        exact div_le_div_of_nonneg_right hsq (by positivity)
      have hterm_eq : (ε ^ 2 / (2 * (d : ℝ))) ^ 2 / (ε ^ 2 / (d : ℝ)) = ε ^ 2 / (4 * (d : ℝ)) := by
        field_simp [hε0.ne', hd_pos.ne']; ring
      calc (ε / 4) ^ 2 = ((d : ℝ) / 4) * (ε ^ 2 / (4 * (d : ℝ))) := by field_simp [hd_pos.ne']
        _ ≤ (J.card : ℝ) * (ε ^ 2 / (4 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) / 4 ≤ (J.card : ℝ)) (by positivity)
        _ = ∑ _j ∈ J, (ε ^ 2 / (2 * (d : ℝ))) ^ 2 / (ε ^ 2 / (d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hterm_eq]
        _ ≤ _ := hsum_J
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / 4)]
    exact (Real.sqrt_le_sqrt hM_sq).trans (by
      simpa [mahalanobisDist_def] using hm_anti)
  · push Not at hA_case
    obtain ⟨j, hj_mem, hzj⟩ := hA_case
    refine ⟨j, ?_, Nat.le_of_lt (by exact_mod_cast ((Finset.mem_filter.mp hj_mem).2.trans_le hcA))⟩
    have hposD := posDef_covMatrix_htLowerDist hε0 hε1 (i := j)
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hej : ej ≠ 0 := single_ne_zero_euclid j
    have hproj := div_sqrt_inner_le_mahalanobisDist hposD (z - ∫ w, w ∂htLowerDist d ε j) hej
    rw [show ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (htLowerDist d ε j))
        0 (z - ∫ w, w ∂htLowerDist d ε j) =
        ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (htLowerDist d ε j))
          (∫ w, w ∂htLowerDist d ε j) z by simp [mahalanobisDist_def]] at hproj
    have hvar_pos : 0 < ⟪ej, (TauCeti.covMatrix (htLowerDist d ε j)).toEuclideanLin ej⟫ := by
      have hdot : ⟪ej, (TauCeti.covMatrix (htLowerDist d ε j)).toEuclideanLin ej⟫ =
          ej.ofLp ⬝ᵥ (TauCeti.covMatrix (htLowerDist d ε j)).mulVec ej.ofLp := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, mul_comm]
      rw [hdot]; exact hposD.dotProduct_mulVec_pos (fun h ↦ hej (by ext l; exact congrFun h l))
    have hvar_le :
        ⟪ej, (TauCeti.covMatrix (htLowerDist d ε j)).toEuclideanLin ej⟫ ≤ ε ^ 2 / (d : ℝ) ^ 2 := by
      have hdot : ⟪ej, (TauCeti.covMatrix (htLowerDist d ε j)).toEuclideanLin ej⟫ =
          TauCeti.covMatrix (htLowerDist d ε j) j j := by
        simp [ej, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]
      rw [hdot, covMatrix_htLowerDist_apply hε0.le hε1.le]
      simp only [ite_true, htWeight]; linarith [sq_nonneg (ε ^ 2 / (d : ℝ) ^ 2)]
    have hsqrt_le : Real.sqrt ⟪ej, (TauCeti.covMatrix (htLowerDist d ε j)).toEuclideanLin ej⟫ ≤
        ε / (d : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (d : ℝ)),
        show (ε / (d : ℝ)) ^ 2 = ε ^ 2 / (d : ℝ) ^ 2 by ring]
      exact Real.sqrt_le_sqrt hvar_le
    have hin_eq : ⟪z - ∫ w, w ∂htLowerDist d ε j, ej⟫ = z j - ε ^ 2 / (d : ℝ) ^ 2 := by
      have hmean := integral_id_htLowerDist hε0.le hε1.le (i := j) j
      simp only [ite_true] at hmean; rw [real_inner_comm]
      simp [ej, EuclideanSpace.inner_single_left, EuclideanSpace.single, hmean]
    have hhd : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hdiff : ε ^ 2 / (6 * (d : ℝ)) ≤ z j - ε ^ 2 / (d : ℝ) ^ 2 := by
      have h1 : ε ^ 2 / (2 * (d : ℝ)) - ε ^ 2 / (d : ℝ) ^ 2 =
          ε ^ 2 * ((d : ℝ) - 2) / (2 * (d : ℝ) ^ 2) := by field_simp [hd_pos.ne']
      have h2 : ε ^ 2 / (6 * (d : ℝ)) ≤ ε ^ 2 * ((d : ℝ) - 2) / (2 * (d : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc ε ^ 2 * (2 * (d : ℝ) ^ 2) ≤ ε ^ 2 * (6 * (d : ℝ) * ((d : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg ε)
          _ = ε ^ 2 * ((d : ℝ) - 2) * (6 * (d : ℝ)) := by ring
      linarith
    have hgap : ε / 6 * (ε / (d : ℝ)) ≤ |⟪z - ∫ w, w ∂htLowerDist d ε j, ej⟫| := by
      rw [hin_eq, show ε / 6 * (ε / (d : ℝ)) = ε ^ 2 / (6 * (d : ℝ)) by ring]
      exact hdiff.trans (le_abs_self _)
    have hdiv_ge : ε / 6 ≤ |⟪z - ∫ w, w ∂htLowerDist d ε j, ej⟫| /
        Real.sqrt ⟪ej, (TauCeti.covMatrix (htLowerDist d ε j)).toEuclideanLin ej⟫ :=
      (by field_simp [hε0.ne', hd_pos.ne']; rfl :
        ε / 6 ≤ (ε / 6 * (ε / (d : ℝ))) / (ε / (d : ℝ))).trans
        (div_le_div₀ (abs_nonneg _) hgap (Real.sqrt_pos.mpr hvar_pos) hsqrt_le)
    exact hdiv_ge.trans hproj

private lemma lb_ht_afeq_dim_ge_three {n d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hn_bound : 64 * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ))
    (hδ_bound : 100 * Real.log (2 * (d : ℝ)) ≤ Real.log (1 / δ)) :
    ∃ (𝒟 : Set (Measure (EuclideanSpace ℝ (Fin d)))),
      𝒟.Nonempty ∧
      (∀ D ∈ 𝒟, IsProbabilityMeasure D ∧ MemLp id 2 D ∧ (TauCeti.covMatrix D).PosDef) ∧
      ∀ (μ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)),
        ∃ D ∈ 𝒟,
          δ ≤ (Measure.pi fun _ : Fin n ↦ D).real
            {X | (1 / 60 : ℝ) * Real.sqrt ((d : ℝ) * Real.log (1 / δ) /
              ((n : ℝ) * Real.log (d : ℝ))) ≤
              ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D) (∫ z, z ∂D) (μ_hat X)} := by
  have hd_pos_nat : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos_nat
  have hlogd_gt1 : 1 < Real.log (d : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans_le (by exact_mod_cast hd))
  let y : ℝ := Real.log (1 / ((d : ℝ) * δ))
  have hy_eq : y = Real.log (1 / δ) - Real.log (d : ℝ) := by
    dsimp [y]; rw [show 1 / ((d : ℝ) * δ) = (1 / δ) / (d : ℝ) by ring,
      Real.log_div (div_pos zero_lt_one hδ0).ne' hd_pos.ne']
  have hlog_le : Real.log (d : ℝ) ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log hd_pos (by linarith)
  have hy_pos : 99 ≤ y := by nlinarith
  have hlog_inv_pos : 0 < Real.log (1 / δ) := by linarith
  have hn_pos_r : (0 : ℝ) < n := by nlinarith
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_r
  let ε : ℝ := (1 / 8 : ℝ) * Real.sqrt ((d : ℝ) * y / ((n : ℝ) * Real.log (d : ℝ)))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_sq : ε ^ 2 = (1 / 64 : ℝ) * ((d : ℝ) * y / ((n : ℝ) * Real.log (d : ℝ))) := by
    dsimp [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hε_lt_half : ε < 1 / 2 := by
    have hnum : (d : ℝ) * y ≤ (d : ℝ) * Real.log (1 / δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
    have hden : 64 * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ) * Real.log (d : ℝ) :=
      hn_bound.trans (by simpa using mul_le_mul_of_nonneg_left hlogd_gt1.le hn_pos_r.le)
    have hdiv : (d : ℝ) * y / ((n : ℝ) * Real.log (d : ℝ)) ≤ 1 / 64 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hε2 : ε ^ 2 ≤ 1 / 4096 := by rw [hε_sq]; linarith
    nlinarith
  have hε_lt_one : ε < 1 := hε_lt_half.trans (by norm_num)
  let r : ℝ := (1 / 60 : ℝ) * Real.sqrt ((d : ℝ) * Real.log (1 / δ) /
    ((n : ℝ) * Real.log (d : ℝ)))
  have hr_le_eps6 : r ≤ ε / 6 := by
    dsimp [r, ε]
    have hsqrt_le : (4 / 5 : ℝ) * Real.sqrt ((d : ℝ) * Real.log (1 / δ) /
        ((n : ℝ) * Real.log (d : ℝ))) ≤
        Real.sqrt ((d : ℝ) * y / ((n : ℝ) * Real.log (d : ℝ))) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [show (4 / 5 : ℝ) ^ 2 * ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * Real.log (d : ℝ))) =
          (d : ℝ) * ((64 / 100 : ℝ) * Real.log (1 / δ)) / ((n : ℝ) * Real.log (d : ℝ)) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hd_pos.le)
        (by positivity)
    linarith
  let i₀ : Fin d := ⟨0, hd_pos_nat⟩
  refine ⟨Set.range (htLowerDist d ε), ⟨htLowerDist d ε i₀, i₀, rfl⟩, ?_, fun μ_hat ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨isProbabilityMeasure_htLowerDist hε_pos.le hε_lt_one.le,
      memLp_id_two_htLowerDist hε_pos.le hε_lt_one.le,
      posDef_covMatrix_htLowerDist hε_pos hε_lt_one⟩
  · let x : ℝ := 8 * ε ^ 2 * (n : ℝ) / (d : ℝ)
    let P_code : Fin d → Measure (Fin n → Fin (d + 1)) :=
      fun i ↦ Measure.pi fun _ : Fin n ↦ finCodeDist (htCodeWeight d ε i)
    let S₀ : Set (Fin n → Fin (d + 1)) :=
      {c | x ≤ (countCode c i₀.castSucc : ℝ)} ∩
        {c | (d : ℝ) / 2 ≤ ((Finset.univ.erase i₀).filter fun j ↦
          (countCode c j.castSucc : ℝ) < x).card}
    have hS₀_prob : (d : ℝ) * δ ≤ (P_code i₀).real S₀ := by
      have hw := htCodeWeight_nonneg hε_pos.le hε_lt_one.le i₀
      have hw1 := sum_htCodeWeight_eq_one ε i₀
      let Dc := finCodeDist (htCodeWeight d ε i₀)
      have _ : IsProbabilityMeasure Dc := isProbabilityMeasure_finCodeDist hw hw1
      let Xcoord : Fin n → (Fin n → Fin (d + 1)) → Fin (d + 1) := fun l c ↦ c l
      let τ : Fin (d + 1) → ℝ := Fin.snoc (fun _ : Fin d ↦ x) 0
      have hindep : iIndepFun Xcoord (Measure.pi fun _ : Fin n ↦ Dc) :=
        iIndepFun_pi (X := fun _ : Fin n ↦ (id : Fin (d + 1) → Fin (d + 1)))
          fun _ ↦ aemeasurable_id
      have hinter := multinomial_cond_count_inter_lt (X := Xcoord) (fun _ ↦ Measurable.of_discrete)
        hindep (fun l ↦ (measurePreserving_eval (fun _ : Fin n ↦ Dc) l).map_eq)
        i₀.castSucc τ ((d : ℝ) / 2)
      have hA_eq : {c | τ i₀.castSucc ≤
            ((Finset.univ.filter fun l ↦ Xcoord l c = i₀.castSucc).card : ℝ)} =
          {c | x ≤ (countCode c i₀.castSucc : ℝ)} := by ext c; simp [τ, Xcoord, countCode]
      have hB_eq : {c | (d : ℝ) / 2 ≤ ∑ b ∈ Finset.univ.erase i₀.castSucc,
          if ((Finset.univ.filter fun l ↦ Xcoord l c = b).card : ℝ) < τ b then (1 : ℝ) else 0} =
          {c | (d : ℝ) / 2 ≤ ((Finset.univ.erase i₀).filter fun j ↦
            (countCode c j.castSucc : ℝ) < x).card} := by
        ext c; simp only [Set.mem_ofPred_eq]; refine iff_of_eq (congrArg ((d : ℝ) / 2 ≤ ·) ?_)
        have hzero : (if ((Finset.univ.filter fun l ↦ Xcoord l c = Fin.last d).card : ℝ) <
            τ (Fin.last d) then (1 : ℝ) else 0) = 0 := by simp [τ, Fin.snoc_last]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i₀).symm,
          Finset.mem_univ _⟩), hzero, zero_add, Finset.card_filter, Nat.cast_sum]
        symm
        refine Finset.sum_bij (fun j _ ↦ j.castSucc)
          (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_erase.mpr
            ⟨(Fin.castSucc_injective d).ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective d h)
          (fun b hb ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
            cases b using Fin.lastCases with
            | last => exact absurd rfl hb.1
            | cast j => exact ⟨j, Finset.mem_erase.mpr
                ⟨fun h ↦ hb.2 (congrArg Fin.castSucc h), Finset.mem_univ _⟩, rfl⟩)
          (fun j _ ↦ by
            simp only [τ, Xcoord, countCode, Fin.snoc_castSucc]
            split_ifs with hlt <;> simp [hlt])
      rw [hA_eq, hB_eq] at hinter
      have hB_ge : (1 / 2 : ℝ) ≤ (P_code i₀).real {c | (d : ℝ) / 2 ≤
          ((Finset.univ.erase i₀).filter fun j ↦ (countCode c j.castSucc : ℝ) < x).card} :=
        (htCode_markov_C hn_pos hε_pos hε_lt_one.le i₀).trans
          (measureReal_mono fun c hc ↦ htCode_C_subset_B hd hn_pos hε_pos i₀ c hc)
      have hA := htCode_A_prob hd hδ0 hn_bound hδ_bound hε_pos hε_lt_half hε_sq i₀
      calc (d : ℝ) * δ = (2 * (d : ℝ) * δ) * (1 / 2) := by ring
        _ ≤ _ := (mul_le_mul hA hB_ge (by norm_num) measureReal_nonneg).trans hinter
    let Φ : (Fin n → Fin (d + 1)) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
      fun c l ↦ htAtom d (c l)
    let Fail : Fin d → Set (Fin n → Fin (d + 1)) := fun i ↦
      {c | r ≤ ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix (htLowerDist d ε i))
        (∫ z, z ∂htLowerDist d ε i) (μ_hat (Φ c))}
    have hsum_fail : (d : ℝ) * δ ≤ ∑ k : Fin d, (P_code k).real (Fail k) := by
      have hterm : ∀ k : Fin d, (P_code k).real (Fail k) =
          ∑ c : Fin n → Fin (d + 1), if c ∈ Fail k then (P_code k).real {c} else 0 := fun k ↦ by
        have hFk : ((Finset.univ.filter (· ∈ Fail k) : Finset _) : Set _) = Fail k := by
          ext c; simp
        rw [← congrArg (P_code k).real hFk,
          pi_finCodeDist_real_eq_sum (htCodeWeight_nonneg hε_pos.le hε_lt_one.le k)
            (sum_htCodeWeight_eq_one ε k), Finset.sum_filter]
      have hS₀_sum : (P_code i₀).real S₀ =
          ∑ c ∈ Finset.univ.filter (· ∈ S₀), (P_code i₀).real {c} := by
        dsimp only [P_code]
        rw [← pi_finCodeDist_real_eq_sum (htCodeWeight_nonneg hε_pos.le hε_lt_one.le i₀)
          (sum_htCodeWeight_eq_one ε i₀)]; congr 1; ext c; simp
      calc (d : ℝ) * δ ≤ (P_code i₀).real S₀ := hS₀_prob
        _ = ∑ c ∈ Finset.univ.filter (· ∈ S₀), (P_code i₀).real {c} := hS₀_sum
        _ ≤ ∑ c ∈ Finset.univ.filter (· ∈ S₀),
              ∑ k : Fin d, (if c ∈ Fail k then (P_code k).real {c} else 0) := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            have hcS := (Finset.mem_filter.mp hc).2
            obtain ⟨k, hk_m, hk_c⟩ := ht_maha_on_S hd hε_pos hε_lt_one i₀ c (μ_hat (Φ c))
              hcS.1 hcS.2
            have hk_f : c ∈ Fail k := hr_le_eps6.trans hk_m
            calc (P_code i₀).real {c} ≤ (P_code k).real {c} :=
                  pi_htCode_mono_of_count_le hε_pos.le hε_lt_one.le c hk_c
              _ = if c ∈ Fail k then (P_code k).real {c} else 0 := by simp [hk_f]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun j ↦ if c ∈ Fail j then (P_code j).real {c} else 0)
                  (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ k)
        _ ≤ ∑ c : Fin n → Fin (d + 1),
              ∑ k : Fin d, (if c ∈ Fail k then (P_code k).real {c} else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        _ = ∑ k : Fin d, (P_code k).real (Fail k) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
    obtain ⟨k, _, hk⟩ : ∃ k ∈ (Finset.univ : Finset (Fin d)), δ ≤ (P_code k).real (Fail k) := by
      by_contra hnot; push Not at hnot
      have hlt : ∑ k : Fin d, (P_code k).real (Fail k) < ∑ _k : Fin d, δ :=
        Finset.sum_lt_sum (fun k hk ↦ (hnot k hk).le) ⟨i₀, Finset.mem_univ _, hnot i₀ (by simp)⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      linarith
    refine ⟨htLowerDist d ε k, ⟨k, rfl⟩, hk.trans ?_⟩
    have hpre := pi_finCodeDist_real_preimage_le
      (htCodeWeight_nonneg hε_pos.le hε_lt_one.le k) (sum_htCodeWeight_eq_one ε k)
      (htAtom_injective d) {X | r ≤ ProbabilityTheory.mahalanobisDist
        (TauCeti.covMatrix (htLowerDist d ε k)) (∫ z, z ∂htLowerDist d ε k) (μ_hat X)}
    rwa [← htLowerDist_eq_map] at hpre

/-- **Repaired heavy-tailed minimax lower bound `thm:lb_ht_afeq`** (`content/intro.tex:40-46`,
`content/lower_bound.tex:6-105`, Erratum 3): for all `2 ≤ d`, `0 < δ < 1`, `n ≥ C₁ d log (1 / δ)`,
and `log (1 / δ) ≥ C₂ log (2 d)`, there exists a nonempty family `𝒟` of probability distributions
with finite second moment and positive-definite covariance such that every (possibly
non-measurable) estimator `μ_hat` suffers Mahalanobis error at least
`c √(d log (1 / δ) / (n log d))` with probability at least `δ` under some `D ∈ 𝒟`. -/
theorem lb_ht_afeq :
    ∃ C₁ C₂ c : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧
      ∀ {n d : ℕ}, 2 ≤ d → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        C₁ * (d : ℝ) * Real.log (1 / δ) ≤ (n : ℝ) →
        C₂ * Real.log (2 * (d : ℝ)) ≤ Real.log (1 / δ) →
        ∃ (𝒟 : Set (Measure (EuclideanSpace ℝ (Fin d)))), 𝒟.Nonempty ∧
          (∀ D ∈ 𝒟, IsProbabilityMeasure D ∧ MemLp id 2 D ∧ (TauCeti.covMatrix D).PosDef) ∧
          ∀ (μ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)), ∃ D ∈ 𝒟,
            δ ≤ (Measure.pi fun _ : Fin n ↦ D).real
              {X | c * Real.sqrt ((d : ℝ) * Real.log (1 / δ) / ((n : ℝ) * Real.log d)) ≤
                ProbabilityTheory.mahalanobisDist (TauCeti.covMatrix D) (∫ z, z ∂D)
                  (μ_hat X)} := by
  refine ⟨64, 100, 1 / 60, by norm_num, by norm_num, by norm_num,
    fun {n d} hd {δ} hδ0 hδ1 hn_bound hδ_bound ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hd3
  · exact lb_ht_afeq_dim2 hδ0 hδ1 hn_bound hδ_bound
  · exact lb_ht_afeq_dim_ge_three hd3 hδ0 hδ1 hn_bound hδ_bound

end MainTheorem
end Papers.arxiv_2310_10758
