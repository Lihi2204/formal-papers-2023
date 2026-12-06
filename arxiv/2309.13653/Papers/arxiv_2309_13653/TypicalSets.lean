module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Probabilistic Bounds
   for Data Storage with Feature Selection and Undersampling", arXiv:2309.13653 (v1),
   https://arxiv.org/abs/2309.13653. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13653.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source Distributions, Entropies, and Typical Sets for Dependent Encoding

Formalization of the probability properties, encoder error identities, base-$2$ Shannon entropy
properties via canonical `InformationTheory.pmfEntropyBase 2`, variance factorization, weak-LLN
probability bounds, and cardinality estimates of Section 2 (`msast_prob_bds_str.tex:181-271`) of
Ghurumuruhan Ganesan, *"Probabilistic Bounds for Data Storage with Feature Selection and
Undersampling"* (`arXiv:2309.13653v1`), building on `Papers.«arxiv-2309.13653».Defs`.

## Main declarations

- `Papers.«arxiv-2309.13653».sum_jointTupleProb_snd_eq_firstTupleProb`,
  `Papers.«arxiv-2309.13653».sum_jointTupleProb_fst_eq_secondTupleProb`,
  `Papers.«arxiv-2309.13653».sum_firstTupleProb_eq_one`,
  `Papers.«arxiv-2309.13653».sum_secondTupleProb_eq_one`,
  `Papers.«arxiv-2309.13653».sum_jointTupleProb_eq_one`:
  marginalization and normalization laws for `PMF.pi`-induced $n$-tuple distributions.
- `Papers.«arxiv-2309.13653».encodingErrorProb_nonneg`,
  `Papers.«arxiv-2309.13653».encodingErrorProb_le_one`,
  `Papers.«arxiv-2309.13653».encodingErrorProb_eq_one_sub_indicator`,
  `Papers.«arxiv-2309.13653».encodingErrorProb_eq_one_sub`,
  `Papers.«arxiv-2309.13653».encodingErrorProb_eq_toOuterMeasure`:
  encoding error probability bounds, complement identities (`msast_prob_bds_str.tex:186`), and
  outer-measure bridge to `jointTuplePMF`.
- `Papers.«arxiv-2309.13653».pmfEntropyBase_two_eq`,
  `Papers.«arxiv-2309.13653».jointEntropyBase2_nonneg`,
  `Papers.«arxiv-2309.13653».firstMarginalEntropyBase2_nonneg`,
  `Papers.«arxiv-2309.13653».secondMarginalEntropyBase2_nonneg`,
  `Papers.«arxiv-2309.13653».jointEntropyBase2_le_logb_card`,
  `Papers.«arxiv-2309.13653».firstMarginalEntropyBase2_le_logb_card`,
  `Papers.«arxiv-2309.13653».secondMarginalEntropyBase2_le_logb_card`,
  `Papers.«arxiv-2309.13653».jointEntropyBase2_le_add`:
  base-$2$ Shannon entropy evaluations, cardinality bounds, and subadditivity
  (`msast_prob_bds_str.tex:201`).
- `Papers.«arxiv-2309.13653».tupleCenteredLogSq_expectation_eq`,
  `Papers.«arxiv-2309.13653».secondTupleCenteredLogSq_expectation_eq`,
  `Papers.«arxiv-2309.13653».secondTupleLogMeanSq_le`,
  `Papers.«arxiv-2309.13653».eventually_typicalSetY_prob_ge`,
  `Papers.«arxiv-2309.13653».eventually_typicalSetXY_prob_ge`,
  `Papers.«arxiv-2309.13653».typicalSetXY_inter_typicalSetY_prob_ge`,
  `Papers.«arxiv-2309.13653».eventually_typicalSetXY_inter_typicalSetY_prob_ge`,
  `Papers.«arxiv-2309.13653».card_typicalSetY_le`,
  `Papers.«arxiv-2309.13653».le_card_typicalSetY`,
  `Papers.«arxiv-2309.13653».card_typicalSetXY_le`,
  `Papers.«arxiv-2309.13653».le_card_typicalSetXY`:
  variance factorization (`msast_prob_bds_str.tex:238`), mean-square bound
  (`msast_prob_bds_str.tex:242`), weak-LLN typical-set bounds (`msast_prob_bds_str.tex:247,257`),
  and typical-set cardinality bounds (`msast_prob_bds_str.tex:265,269`).
-/

public section

namespace Papers.arxiv_2309_13653

open scoped BigOperators ENNReal

/-! ### Tuple Distribution Normalization, Marginalization, and Encoder Error Identities -/

section DistributionsAndEncoder

variable {α X Y : Type*}

private lemma pmf_toReal_nonneg (q : PMF α) (a : α) : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg

private lemma pmf_toReal_le_one (q : PMF α) (a : α) : (q a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one a)

private lemma sum_pmf_toReal [Fintype α] (q : PMF α) : ∑ a : α, (q a).toReal = 1 := by
  have h1 : ∑ a : α, q a = 1 := by simpa [tsum_fintype] using q.tsum_coe
  have h2 : (∑ a : α, q a).toReal = 1 := by simp [h1]
  rw [← h2, ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a)]

/-- Nonnegativity of product tuple probabilities `tupleProb q n w`. -/
theorem tupleProb_nonneg (q : ℕ → PMF α) (n : ℕ) (w : Fin n → α) : 0 ≤ tupleProb q n w := by
  rw [tupleProb_def]
  exact Finset.prod_nonneg (fun i _ ↦ pmf_toReal_nonneg (q i.1) (w i))

/-- Normalization identity `∑ w, tupleProb q n w = 1`. -/
theorem sum_tupleProb_eq_one [Fintype α] (q : ℕ → PMF α) (n : ℕ) :
    ∑ w : Fin n → α, tupleProb q n w = 1 := by
  simp only [tupleProb_def]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : α) ↦ (q i.1 a).toReal)]
  exact Finset.prod_eq_one (fun i _ ↦ sum_pmf_toReal (q i.1))

/-- Nonnegativity of joint tuple probabilities `jointTupleProb p n u v`. -/
theorem jointTupleProb_nonneg (p : ℕ → PMF (X × Y)) (n : ℕ) (u : Fin n → X) (v : Fin n → Y) :
    0 ≤ jointTupleProb p n u v := by
  rw [jointTupleProb_eq_tupleProb]
  exact tupleProb_nonneg p n (fun i ↦ (u i, v i))

/-- Nonnegativity of first-coordinate marginal tuple probabilities `firstTupleProb p n u`. -/
theorem firstTupleProb_nonneg (p : ℕ → PMF (X × Y)) (n : ℕ) (u : Fin n → X) :
    0 ≤ firstTupleProb p n u := by
  rw [firstTupleProb_eq_tupleProb]
  exact tupleProb_nonneg (fun i ↦ firstMarginalPMF (p i)) n u

/-- Nonnegativity of second-coordinate marginal tuple probabilities `secondTupleProb p n v`. -/
theorem secondTupleProb_nonneg (p : ℕ → PMF (X × Y)) (n : ℕ) (v : Fin n → Y) :
    0 ≤ secondTupleProb p n v := by
  rw [secondTupleProb_eq_tupleProb]
  exact tupleProb_nonneg (fun i ↦ secondMarginalPMF (p i)) n v

/-- Marginalizing `jointTupleProb p n u v` over `v : Fin n → Y` yields `firstTupleProb p n u`. -/
theorem sum_jointTupleProb_snd_eq_firstTupleProb [Finite X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) (n : ℕ) (u : Fin n → X) :
    ∑ v : Fin n → Y, jointTupleProb p n u v = firstTupleProb p n u := by
  simp only [firstTupleProb_def, firstMarginalPMF_toReal, jointTupleProb_def]
  exact (Fintype.prod_sum (fun (i : Fin n) (b : Y) ↦ (p i.1 (u i, b)).toReal)).symm

/-- Marginalizing `jointTupleProb p n u v` over `u : Fin n → X` yields `secondTupleProb p n v`. -/
theorem sum_jointTupleProb_fst_eq_secondTupleProb [Fintype X] [Finite Y]
    (p : ℕ → PMF (X × Y)) (n : ℕ) (v : Fin n → Y) :
    ∑ u : Fin n → X, jointTupleProb p n u v = secondTupleProb p n v := by
  simp only [secondTupleProb_def, secondMarginalPMF_toReal, jointTupleProb_def]
  exact (Fintype.prod_sum (fun (i : Fin n) (a : X) ↦ (p i.1 (a, v i)).toReal)).symm

/-- Normalization identity `∑ u, firstTupleProb p n u = 1`. -/
theorem sum_firstTupleProb_eq_one [Fintype X] (p : ℕ → PMF (X × Y)) (n : ℕ) :
    ∑ u : Fin n → X, firstTupleProb p n u = 1 := by
  simp_rw [firstTupleProb_eq_tupleProb]
  exact sum_tupleProb_eq_one (fun i ↦ firstMarginalPMF (p i)) n

/-- Normalization identity `∑ v, secondTupleProb p n v = 1`. -/
theorem sum_secondTupleProb_eq_one [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ) :
    ∑ v : Fin n → Y, secondTupleProb p n v = 1 := by
  simp_rw [secondTupleProb_eq_tupleProb]
  exact sum_tupleProb_eq_one (fun i ↦ secondMarginalPMF (p i)) n

/-- Normalization identity `∑ uv, jointTupleProb p n uv.1 uv.2 = 1`. -/
theorem sum_jointTupleProb_eq_one [Fintype X] [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ) :
    ∑ uv : (Fin n → X) × (Fin n → Y), jointTupleProb p n uv.1 uv.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_jointTupleProb_snd_eq_firstTupleProb, sum_firstTupleProb_eq_one]

/-- Nonnegativity of `encodingErrorProb p f`. -/
theorem encodingErrorProb_nonneg [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : DependentEncoder X Y n C) : 0 ≤ encodingErrorProb p f := by
  rw [encodingErrorProb_def p f]
  exact Finset.sum_nonneg (fun v _ ↦ Finset.sum_nonneg (fun u _ ↦
    Set.indicator_nonneg (fun x _ ↦ jointTupleProb_nonneg p n x v) u))

/-- Upper bound `encodingErrorProb p f ≤ 1`. -/
theorem encodingErrorProb_le_one [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : DependentEncoder X Y n C) : encodingErrorProb p f ≤ 1 := by
  rw [encodingErrorProb_def]
  calc
    ∑ v : Fin n → Y, ∑ u : Fin n → X,
      Set.indicator {u | u ∉ f.encode v '' (C : Set (Fin n → Bool))}
        (fun u ↦ jointTupleProb p n u v) u
      ≤ ∑ v : Fin n → Y, ∑ u : Fin n → X, jointTupleProb p n u v :=
        Finset.sum_le_sum (fun v _ ↦ Finset.sum_le_sum (fun u _ ↦
          Set.indicator_le_self' (fun x _ ↦ jointTupleProb_nonneg p n x v) u))
    _ = 1 := by simp_rw [sum_jointTupleProb_fst_eq_secondTupleProb, sum_secondTupleProb_eq_one]

/-- Complement identity `q(f, \mathcal{C}) = 1 - \mathbb{P}(U \in f_V(\mathcal{C}))` in
indicator form (`msast_prob_bds_str.tex:186`). -/
theorem encodingErrorProb_eq_one_sub_indicator [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : DependentEncoder X Y n C) :
    encodingErrorProb p f =
      1 - ∑ v : Fin n → Y, ∑ u : Fin n → X,
        Set.indicator (f.encode v '' (C : Set (Fin n → Bool)))
          (fun u ↦ jointTupleProb p n u v) u := by
  have hsum :
      encodingErrorProb p f +
        ∑ v : Fin n → Y, ∑ u : Fin n → X,
          Set.indicator (f.encode v '' (C : Set (Fin n → Bool)))
            (fun u ↦ jointTupleProb p n u v) u = 1 := by
    rw [encodingErrorProb_def, ← Finset.sum_add_distrib]
    have hinner : ∀ v : Fin n → Y,
        (∑ u : Fin n → X,
          Set.indicator (f.encode v '' (C : Set (Fin n → Bool)))ᶜ
            (fun u ↦ jointTupleProb p n u v) u) +
        (∑ u : Fin n → X,
          Set.indicator (f.encode v '' (C : Set (Fin n → Bool)))
            (fun u ↦ jointTupleProb p n u v) u) =
        ∑ u : Fin n → X, jointTupleProb p n u v := by
      intro v
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ ↦ Set.indicator_compl_add_self_apply _ _ u)
    simp_rw [Set.compl_def] at hinner
    simp_rw [hinner, sum_jointTupleProb_fst_eq_secondTupleProb, sum_secondTupleProb_eq_one]
  linarith

/-- Complement identity `q(f, \mathcal{C}) = 1 - \sum_{v} \sum_{u \in f_v(\mathcal{C})} p(u, v)`.
-/
theorem encodingErrorProb_eq_one_sub [Fintype X] [Fintype Y] [DecidableEq X]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : DependentEncoder X Y n C) :
    encodingErrorProb p f =
      1 - ∑ v : Fin n → Y,
        ∑ u ∈ Finset.univ.filter (fun u ↦ ∃ c ∈ C, f.encode v c = u),
          jointTupleProb p n u v := by
  classical
  rw [encodingErrorProb_eq_one_sub_indicator]
  congr 1
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun u _ ↦ ?_)
  by_cases h : ∃ c ∈ C, f.encode v c = u <;> simp [Set.mem_image, h]

/-- Bridge identifying `encodingErrorProb p f` with the outer measure under `jointTuplePMF p n`.
-/
theorem encodingErrorProb_eq_toOuterMeasure [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {n : ℕ} {C : Finset (Fin n → Bool)}
    (f : DependentEncoder X Y n C) :
    ((jointTuplePMF p n).toOuterMeasure
      {uv : (Fin n → X) × (Fin n → Y) |
        uv.1 ∉ f.encode uv.2 '' (C : Set (Fin n → Bool))}).toReal =
      encodingErrorProb p f := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun uv _ ↦ by
      by_cases huv : uv.1 ∉ f.encode uv.2 '' (C : Set (Fin n → Bool))
      · rw [Set.indicator_of_mem (by exact huv)]; exact (jointTuplePMF p n).apply_ne_top uv
      · rw [Set.indicator_of_notMem (by exact huv)]; exact ENNReal.zero_ne_top),
    Fintype.sum_prod_type_right, encodingErrorProb_def]
  refine Finset.sum_congr rfl (fun v _ ↦ Finset.sum_congr rfl (fun u _ ↦ ?_))
  by_cases huv : u ∉ f.encode v '' (C : Set (Fin n → Bool))
  · rw [Set.indicator_of_mem (by exact huv), Set.indicator_of_mem (by exact huv),
      jointTuplePMF_toReal]
  · rw [Set.indicator_of_notMem (by exact huv), Set.indicator_of_notMem (by exact huv),
      ENNReal.toReal_zero]

end DistributionsAndEncoder

/-! ### Base-2 Shannon Entropies via `InformationTheory.pmfEntropyBase 2` -/

section Entropy

variable {α X Y : Type*}

/-- Explicit base-$2$ sum formula for canonical `InformationTheory.pmfEntropyBase 2`:
`InformationTheory.pmfEntropyBase 2 q = -∑ a, (q a).toReal * Real.logb 2 (q a).toReal`. -/
theorem pmfEntropyBase_two_eq [Fintype α] (q : PMF α) :
    InformationTheory.pmfEntropyBase 2 q =
      -∑ a : α, (q a).toReal * Real.logb 2 (q a).toReal := by
  rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat, Real.negMulLog_def,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  dsimp only
  rw [Real.logb, mul_div_assoc, neg_mul]

/-- Explicit base-$2$ sum formula for `jointEntropyBase2 q`. -/
theorem jointEntropyBase2_eq_sum [Fintype X] [Fintype Y] (q : PMF (X × Y)) :
    jointEntropyBase2 q = -∑ xy : X × Y, (q xy).toReal * Real.logb 2 (q xy).toReal := by
  rw [jointEntropyBase2_def, pmfEntropyBase_two_eq]

/-- Explicit base-$2$ sum formula for `firstMarginalEntropyBase2 q`. -/
theorem firstMarginalEntropyBase2_eq_sum [Fintype X] (q : PMF (X × Y)) :
    firstMarginalEntropyBase2 q =
      -∑ x : X, (firstMarginalPMF q x).toReal * Real.logb 2 (firstMarginalPMF q x).toReal := by
  rw [firstMarginalEntropyBase2_def, pmfEntropyBase_two_eq]

/-- Explicit base-$2$ sum formula for `secondMarginalEntropyBase2 q`. -/
theorem secondMarginalEntropyBase2_eq_sum [Fintype Y] (q : PMF (X × Y)) :
    secondMarginalEntropyBase2 q =
      -∑ y : Y, (secondMarginalPMF q y).toReal * Real.logb 2 (secondMarginalPMF q y).toReal := by
  rw [secondMarginalEntropyBase2_def, pmfEntropyBase_two_eq]

/-- Nonnegativity of `jointEntropyBase2 q`. -/
theorem jointEntropyBase2_nonneg [Fintype X] [Fintype Y] (q : PMF (X × Y)) :
    0 ≤ jointEntropyBase2 q := by
  rw [jointEntropyBase2_def]; exact InformationTheory.pmfEntropyBase_nonneg 2 q

/-- Nonnegativity of `firstMarginalEntropyBase2 q`. -/
theorem firstMarginalEntropyBase2_nonneg [Fintype X] (q : PMF (X × Y)) :
    0 ≤ firstMarginalEntropyBase2 q := by
  rw [firstMarginalEntropyBase2_def]; exact InformationTheory.pmfEntropyBase_nonneg 2 _

/-- Nonnegativity of `secondMarginalEntropyBase2 q`. -/
theorem secondMarginalEntropyBase2_nonneg [Fintype Y] (q : PMF (X × Y)) :
    0 ≤ secondMarginalEntropyBase2 q := by
  rw [secondMarginalEntropyBase2_def]; exact InformationTheory.pmfEntropyBase_nonneg 2 _

private lemma neg_mul_log_le {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p ≠ 0 → r ≠ 0) :
    -(p * Real.log p) ≤ -(p * Real.log r) + (r - p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simpa using hr
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm (hpr (ne_of_gt hp_pos)))
    have hlog : Real.log (r / p) ≤ r / p - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hr_pos hp_pos)
    rw [Real.log_div (ne_of_gt hr_pos) (ne_of_gt hp_pos)] at hlog
    have hmul : p * (Real.log r - Real.log p) ≤ p * (r / p - 1) :=
      mul_le_mul_of_nonneg_left hlog hp
    have hdiv : p * (r / p - 1) = r - p := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hp_pos)]
    linarith

private lemma gibbs_sum_neg_mul_logb_le [Fintype α] (p r : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hr : ∀ a, 0 ≤ r a)
    (hsum_p : ∑ a : α, p a = 1) (hsum_r : ∑ a : α, r a = 1)
    (hpr : ∀ a, p a ≠ 0 → r a ≠ 0) :
    -∑ a : α, p a * Real.logb 2 (p a) ≤ -∑ a : α, p a * Real.logb 2 (r a) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum : ∑ a : α, -(p a * Real.log (p a)) ≤ ∑ a : α, -(p a * Real.log (r a)) := by
    calc
      ∑ a : α, -(p a * Real.log (p a))
        ≤ ∑ a : α, (-(p a * Real.log (r a)) + (r a - p a)) :=
          Finset.sum_le_sum (fun a _ ↦ neg_mul_log_le (hp a) (hr a) (hpr a))
      _ = (∑ a : α, -(p a * Real.log (r a))) + (∑ a : α, r a - ∑ a : α, p a) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ a : α, -(p a * Real.log (r a)) := by rw [hsum_p, hsum_r, sub_self, add_zero]
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hlog2)
  have hrewrite : ∀ f : α → ℝ,
      (∑ a : α, -(p a * Real.log (f a))) / Real.log 2 = -∑ a : α, p a * Real.logb 2 (f a) := by
    intro f
    rw [Finset.sum_neg_distrib, neg_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl (fun a _ ↦ by rw [Real.logb, mul_div_assoc])
  rwa [hrewrite p, hrewrite r] at hdiv

/-- Uniform cardinality upper bound `InformationTheory.pmfEntropyBase 2 q ≤ log_2 |α|`. -/
theorem pmfEntropyBase_two_le_logb_card [Fintype α] [Nonempty α] (q : PMF α) :
    InformationTheory.pmfEntropyBase 2 q ≤ Real.logb 2 (Fintype.card α) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have h := gibbs_sum_neg_mul_logb_le (fun a ↦ (q a).toReal)
    (fun _ ↦ 1 / (Fintype.card α : ℝ)) (fun a ↦ pmf_toReal_nonneg q a) (fun _ ↦ by positivity)
    (sum_pmf_toReal q)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one_div_cancel (ne_of_gt hcard_pos)])
    (fun _ _ ↦ ne_of_gt (by positivity))
  have hrhs : -∑ a : α, (q a).toReal * Real.logb 2 (1 / (Fintype.card α : ℝ)) =
      Real.logb 2 (Fintype.card α) := by
    rw [← Finset.sum_mul, sum_pmf_toReal, one_mul, one_div, Real.logb_inv, neg_neg]
  rw [pmfEntropyBase_two_eq, ← hrhs]
  exact h

/-- Upper bound `jointEntropyBase2 q ≤ log_2 |X × Y|`. -/
theorem jointEntropyBase2_le_logb_card [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (q : PMF (X × Y)) :
    jointEntropyBase2 q ≤ Real.logb 2 (Fintype.card (X × Y)) := by
  rw [jointEntropyBase2_def]; exact pmfEntropyBase_two_le_logb_card q

/-- Upper bound `firstMarginalEntropyBase2 q ≤ log_2 |X|`. -/
theorem firstMarginalEntropyBase2_le_logb_card [Fintype X] [Nonempty X] (q : PMF (X × Y)) :
    firstMarginalEntropyBase2 q ≤ Real.logb 2 (Fintype.card X) := by
  rw [firstMarginalEntropyBase2_def]; exact pmfEntropyBase_two_le_logb_card (firstMarginalPMF q)

/-- Upper bound `secondMarginalEntropyBase2 q ≤ log_2 |Y|`. -/
theorem secondMarginalEntropyBase2_le_logb_card [Fintype Y] [Nonempty Y] (q : PMF (X × Y)) :
    secondMarginalEntropyBase2 q ≤ Real.logb 2 (Fintype.card Y) := by
  rw [secondMarginalEntropyBase2_def]; exact pmfEntropyBase_two_le_logb_card (secondMarginalPMF q)

/-- Subadditivity of base-$2$ Shannon entropy: `H(X_i, Y_i) ≤ H(X_i) + H(Y_i)`. -/
theorem jointEntropyBase2_le_add [Fintype X] [Fintype Y] (q : PMF (X × Y)) :
    jointEntropyBase2 q ≤ firstMarginalEntropyBase2 q + secondMarginalEntropyBase2 q := by
  classical
  have hfst_ge : ∀ x y, (q (x, y)).toReal ≤ (firstMarginalPMF q x).toReal := fun x y ↦ by
    rw [firstMarginalPMF_toReal]
    exact Finset.single_le_sum (fun b _ ↦ pmf_toReal_nonneg q (x, b)) (Finset.mem_univ y)
  have hsnd_ge : ∀ x y, (q (x, y)).toReal ≤ (secondMarginalPMF q y).toReal := fun x y ↦ by
    rw [secondMarginalPMF_toReal]
    exact Finset.single_le_sum (fun a _ ↦ pmf_toReal_nonneg q (a, y)) (Finset.mem_univ x)
  have h := gibbs_sum_neg_mul_logb_le
    (fun xy : X × Y ↦ (q xy).toReal)
    (fun xy : X × Y ↦ (firstMarginalPMF q xy.1).toReal * (secondMarginalPMF q xy.2).toReal)
    (fun xy ↦ pmf_toReal_nonneg q xy)
    (fun xy ↦ mul_nonneg (pmf_toReal_nonneg _ xy.1) (pmf_toReal_nonneg _ xy.2))
    (sum_pmf_toReal q)
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_pmf_toReal (secondMarginalPMF q), mul_one]
      exact sum_pmf_toReal (firstMarginalPMF q))
    (fun ⟨x, y⟩ hne ↦ by
      have hpos : 0 < (q (x, y)).toReal :=
        lt_of_le_of_ne (pmf_toReal_nonneg q (x, y)) (Ne.symm hne)
      exact mul_ne_zero (ne_of_gt (lt_of_lt_of_le hpos (hfst_ge x y)))
        (ne_of_gt (lt_of_lt_of_le hpos (hsnd_ge x y))))
  have hrhs :
      -∑ xy : X × Y,
        (q xy).toReal *
          Real.logb 2 ((firstMarginalPMF q xy.1).toReal * (secondMarginalPMF q xy.2).toReal) =
        firstMarginalEntropyBase2 q + secondMarginalEntropyBase2 q := by
    have hterm : ∀ xy : X × Y,
        (q xy).toReal *
          Real.logb 2 ((firstMarginalPMF q xy.1).toReal * (secondMarginalPMF q xy.2).toReal) =
        (q xy).toReal * Real.logb 2 (firstMarginalPMF q xy.1).toReal +
          (q xy).toReal * Real.logb 2 (secondMarginalPMF q xy.2).toReal := by
      intro ⟨x, y⟩
      by_cases hq : (q (x, y)).toReal = 0
      · simp [hq]
      · have hpos : 0 < (q (x, y)).toReal :=
          lt_of_le_of_ne (pmf_toReal_nonneg q (x, y)) (Ne.symm hq)
        have hx : (firstMarginalPMF q x).toReal ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le hpos (hfst_ge x y))
        have hy : (secondMarginalPMF q y).toReal ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le hpos (hsnd_ge x y))
        rw [Real.logb_mul hx hy, mul_add]
    simp_rw [hterm, Finset.sum_add_distrib, neg_add_rev, add_comm]
    congr 1
    · rw [firstMarginalEntropyBase2_eq_sum, Fintype.sum_prod_type]
      congr 1
      exact Finset.sum_congr rfl (fun x _ ↦ by
        dsimp only
        rw [← Finset.sum_mul, firstMarginalPMF_toReal])
    · rw [secondMarginalEntropyBase2_eq_sum, Fintype.sum_prod_type_right]
      congr 1
      exact Finset.sum_congr rfl (fun y _ ↦ by
        dsimp only
        rw [← Finset.sum_mul, secondMarginalPMF_toReal])
  rw [jointEntropyBase2_eq_sum, ← hrhs]
  exact h

end Entropy

/-! ### Typical Sets, Variance Factorization, Weak LLN, and Cardinality Bounds -/

section TypicalSets

variable {α X Y : Type*}

private lemma sum_indicator_const_one [Fintype α] (S : Set α) :
    ∑ x : α, S.indicator (fun _ ↦ (1 : ℝ)) x = (Nat.card S : ℝ) := by
  classical
  have h1 : ∑ x : α, S.indicator (fun _ ↦ (1 : ℝ)) x = ∑ x ∈ S.toFinset, (1 : ℝ) := by
    rw [← Finset.sum_indicator_subset _ (Finset.subset_univ S.toFinset)]
    exact Finset.sum_congr rfl (fun x _ ↦ by simp [Set.indicator_apply])
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Set.toFinset_card, Nat.card_eq_fintype_card]

private lemma card_mul_le_sum_indicator [Fintype α] (S : Set α) (f : α → ℝ) (c : ℝ)
    (hc : ∀ x ∈ S, c ≤ f x) :
    (Nat.card S : ℝ) * c ≤ ∑ x : α, S.indicator f x := by
  rw [← sum_indicator_const_one S, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  by_cases hx : x ∈ S
  · simpa [hx] using hc x hx
  · simp [hx]

private lemma sum_indicator_le_card_mul [Fintype α] (S : Set α) (f : α → ℝ) (c : ℝ)
    (hc : ∀ x ∈ S, f x ≤ c) :
    ∑ x : α, S.indicator f x ≤ (Nat.card S : ℝ) * c := by
  rw [← sum_indicator_const_one S, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ ↦ ?_)
  by_cases hx : x ∈ S
  · simpa [hx] using hc x hx
  · simp [hx]

/-- Every tuple event probability `tupleSetProb q n S` is at most `1`. -/
theorem tupleSetProb_le_one [Fintype α] (q : ℕ → PMF α) (n : ℕ) (S : Set (Fin n → α)) :
    tupleSetProb q n S ≤ 1 := by
  rw [tupleSetProb_def]
  calc
    ∑ w : Fin n → α, S.indicator (tupleProb q n) w ≤ ∑ w : Fin n → α, tupleProb q n w :=
      Finset.sum_le_sum (fun w _ ↦ Set.indicator_le_self' (fun x _ ↦ tupleProb_nonneg q n x) w)
    _ = 1 := sum_tupleProb_eq_one q n

/-- Complement probability identity `tupleSetProb q n Sᶜ + tupleSetProb q n S = 1`. -/
theorem tupleSetProb_compl_add_self [Fintype α] (q : ℕ → PMF α) (n : ℕ)
    (S : Set (Fin n → α)) :
    tupleSetProb q n Sᶜ + tupleSetProb q n S = 1 := by
  rw [tupleSetProb_def, tupleSetProb_def, ← Finset.sum_add_distrib]
  have h : ∀ w : Fin n → α,
      Sᶜ.indicator (tupleProb q n) w + S.indicator (tupleProb q n) w = tupleProb q n w :=
    fun w ↦ Set.indicator_compl_add_self_apply S (tupleProb q n) w
  simp_rw [h, sum_tupleProb_eq_one]

private lemma sum_tupleProb_mul_coord [Fintype α] (q : ℕ → PMF α) (n : ℕ)
    (i : Fin n) (g : α → ℝ) :
    ∑ w : Fin n → α, tupleProb q n w * g (w i) = ∑ a : α, (q i.1 a).toReal * g a := by
  classical
  have hterm : ∀ w : Fin n → α,
      tupleProb q n w * g (w i) =
        ∏ k : Fin n, ((q k.1 (w k)).toReal * if k = i then g (w k) else 1) := fun w ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [tupleProb_def]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : Fin n) (a : α) ↦
    (q k.1 a).toReal * if k = i then g a else 1)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hki; simp [hki, sum_pmf_toReal]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_tupleProb_mul_pair_of_ne [Fintype α] (q : ℕ → PMF α) (n : ℕ)
    {i j : Fin n} (hij : i ≠ j) (g₁ g₂ : α → ℝ)
    (hg₁ : ∑ a : α, (q i.1 a).toReal * g₁ a = 0) :
    ∑ w : Fin n → α, tupleProb q n w * (g₁ (w i) * g₂ (w j)) = 0 := by
  classical
  have hterm : ∀ w : Fin n → α,
      tupleProb q n w * (g₁ (w i) * g₂ (w j)) =
        ∏ k : Fin n,
          ((q k.1 (w k)).toReal *
            (if k = i then g₁ (w k) else 1) *
            (if k = j then g₂ (w k) else 1)) := fun w ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp [tupleProb_def, mul_assoc]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : Fin n) (a : α) ↦
    (q k.1 a).toReal * (if k = i then g₁ a else 1) * (if k = j then g₂ a else 1))]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simpa [hij] using hg₁

private lemma sum_tupleProb_sum_sq_of_mean_zero [Fintype α] (q : ℕ → PMF α) (n : ℕ)
    (Z : Fin n → α → ℝ) (hZ : ∀ i : Fin n, ∑ a : α, (q i.1 a).toReal * Z i a = 0) :
    ∑ w : Fin n → α, tupleProb q n w * (∑ i : Fin n, Z i (w i)) ^ 2 =
      ∑ i : Fin n, ∑ a : α, (q i.1 a).toReal * (Z i a) ^ 2 := by
  classical
  have hsq : ∀ w : Fin n → α,
      tupleProb q n w * (∑ i : Fin n, Z i (w i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, tupleProb q n w * (Z i (w i) * Z j (w j)) := fun w ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [Finset.mul_sum])
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp_rw [← sq]; exact sum_tupleProb_mul_coord q n i (fun a ↦ (Z i a) ^ 2)
  · intro j _ hji; exact sum_tupleProb_mul_pair_of_ne q n (Ne.symm hji) (Z i) (Z j) (hZ i)
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_centered_logb_eq_zero [Fintype α] (q : PMF α) :
    ∑ a : α,
      (q a).toReal * (-Real.logb 2 (q a).toReal - InformationTheory.pmfEntropyBase 2 q) = 0 := by
  simp_rw [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, sum_pmf_toReal, one_mul, pmfEntropyBase_two_eq, sub_self]

/-- Variance factorization for independent coordinate log-likelihood deviations:
$\mathbb{E}[(\frac{1}{n} \sum_{i=0}^{n-1} (-\log_2 q_i(W_i) - H(W_i)))^2] =
\frac{1}{n^2} \sum_{i=0}^{n-1} \mathbb{E}[(-\log_2 q_i(W_i) - H(W_i))^2]$. -/
theorem tupleCenteredLogSq_expectation_eq [Fintype α] (q : ℕ → PMF α) (n : ℕ) :
    ∑ w : Fin n → α,
      tupleProb q n w *
        ((∑ i : Fin n,
          (-Real.logb 2 (q i.1 (w i)).toReal -
            InformationTheory.pmfEntropyBase 2 (q i.1))) / (n : ℝ)) ^ 2 =
      (∑ i : Fin n, ∑ a : α,
        (q i.1 a).toReal *
          (-Real.logb 2 (q i.1 a).toReal - InformationTheory.pmfEntropyBase 2 (q i.1)) ^ 2) /
        (n : ℝ) ^ 2 := by
  simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  rw [sum_tupleProb_sum_sq_of_mean_zero q n
    (fun i a ↦ -Real.logb 2 (q i.1 a).toReal - InformationTheory.pmfEntropyBase 2 (q i.1))
    (fun i ↦ sum_centered_logb_eq_zero (q i.1))]

/-- Variance factorization for the side-information sample log-likelihood
(`msast_prob_bds_str.tex:238`). -/
theorem secondTupleCenteredLogSq_expectation_eq [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ) :
    ∑ v : Fin n → Y,
      secondTupleProb p n v *
        ((∑ i : Fin n,
          (-Real.logb 2 (secondMarginalPMF (p i.1) (v i)).toReal -
            secondMarginalEntropyBase2 (p i.1))) / (n : ℝ)) ^ 2 =
      (∑ i : Fin n, ∑ y : Y,
        (secondMarginalPMF (p i.1) y).toReal *
          (-Real.logb 2 (secondMarginalPMF (p i.1) y).toReal -
            secondMarginalEntropyBase2 (p i.1)) ^ 2) /
        (n : ℝ) ^ 2 := by
  simp_rw [secondMarginalEntropyBase2_def, secondTupleProb_eq_tupleProb]
  exact tupleCenteredLogSq_expectation_eq (fun i ↦ secondMarginalPMF (p i)) n

private lemma sum_centered_logb_sq_le [Fintype α] (q : PMF α) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hq : ∀ a : α, ε₁ ≤ (q a).toReal) :
    ∑ a : α, (q a).toReal *
        (-Real.logb 2 (q a).toReal - InformationTheory.pmfEntropyBase 2 q) ^ 2 ≤
      (Real.logb 2 ε₁) ^ 2 := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    have hε₁_le_one : ε₁ ≤ 1 := le_trans (hq a₀) (pmf_toReal_le_one q a₀)
    have hB_nonneg : 0 ≤ -Real.logb 2 ε₁ :=
      neg_nonneg.mpr (Real.logb_nonpos one_lt_two (le_of_lt hε₁) hε₁_le_one)
    have hlog_bd : ∀ a : α,
        0 ≤ -Real.logb 2 (q a).toReal ∧ -Real.logb 2 (q a).toReal ≤ -Real.logb 2 ε₁ := by
      intro a
      have ha_pos : 0 < (q a).toReal := lt_of_lt_of_le hε₁ (hq a)
      refine ⟨neg_nonneg.mpr (Real.logb_nonpos one_lt_two (le_of_lt ha_pos)
        (pmf_toReal_le_one q a)), ?_⟩
      exact neg_le_neg (Real.logb_le_logb_of_le one_lt_two hε₁ (hq a))
    have hent_le : InformationTheory.pmfEntropyBase 2 q ≤ -Real.logb 2 ε₁ := by
      have h1 : InformationTheory.pmfEntropyBase 2 q =
          ∑ a : α, (q a).toReal * (-Real.logb 2 (q a).toReal) := by
        simp [pmfEntropyBase_two_eq, Finset.sum_neg_distrib]
      rw [h1]
      calc
        ∑ a : α, (q a).toReal * (-Real.logb 2 (q a).toReal)
          ≤ ∑ a : α, (q a).toReal * (-Real.logb 2 ε₁) :=
            Finset.sum_le_sum (fun a _ ↦
              mul_le_mul_of_nonneg_left (hlog_bd a).2 (pmf_toReal_nonneg q a))
        _ = -Real.logb 2 ε₁ := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
    have hent_nonneg : 0 ≤ InformationTheory.pmfEntropyBase 2 q :=
      InformationTheory.pmfEntropyBase_nonneg 2 q
    calc
      ∑ a : α, (q a).toReal *
          (-Real.logb 2 (q a).toReal - InformationTheory.pmfEntropyBase 2 q) ^ 2
        ≤ ∑ a : α, (q a).toReal * (Real.logb 2 ε₁) ^ 2 := by
          refine Finset.sum_le_sum (fun a _ ↦
            mul_le_mul_of_nonneg_left ?_ (pmf_toReal_nonneg q a))
          have h1 := (hlog_bd a).1
          have h2 := (hlog_bd a).2
          have hsq : (-Real.logb 2 (q a).toReal - InformationTheory.pmfEntropyBase 2 q) ^ 2 ≤
              (-Real.logb 2 ε₁) ^ 2 := by
            rw [sq_le_sq, abs_of_nonneg hB_nonneg, abs_le]
            constructor <;> linarith
          simpa using hsq
      _ = (Real.logb 2 ε₁) ^ 2 := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  · have : IsEmpty α := not_nonempty_iff.mp hne
    simpa using sq_nonneg (Real.logb 2 ε₁)

private lemma tupleCenteredLogSq_expectation_le [Fintype α] (q : ℕ → PMF α) (n : ℕ)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hq : ∀ i (a : α), ε₁ ≤ (q i a).toReal) :
    ∑ w : Fin n → α,
      tupleProb q n w *
        ((∑ i : Fin n,
          (-Real.logb 2 (q i.1 (w i)).toReal -
            InformationTheory.pmfEntropyBase 2 (q i.1))) / (n : ℝ)) ^ 2 ≤
      (Real.logb 2 ε₁) ^ 2 / (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [tupleCenteredLogSq_expectation_eq]
    calc
      (∑ i : Fin n, ∑ a : α,
        (q i.1 a).toReal *
          (-Real.logb 2 (q i.1 a).toReal -
            InformationTheory.pmfEntropyBase 2 (q i.1)) ^ 2) / (n : ℝ) ^ 2
        ≤ (∑ _i : Fin n, (Real.logb 2 ε₁) ^ 2) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum (fun i _ ↦ sum_centered_logb_sq_le (q i.1) hε₁ (hq i.1)))
            (sq_nonneg (n : ℝ))
      _ = ((n : ℝ) * (Real.logb 2 ε₁) ^ 2) / (n : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Real.logb 2 ε₁) ^ 2 / (n : ℝ) := by
          rw [sq (n : ℝ), mul_div_mul_left _ _ (ne_of_gt hn_pos)]

/-- Under `HasUniformProbBounds` with `ε₁ > 0`, the mean-square deviation of the second-marginal
sample log-likelihood is at most `(log_2 ε₁)^2 / n` (`msast_prob_bds_str.tex:242`). -/
theorem secondTupleLogMeanSq_le [Fintype Y] (p : ℕ → PMF (X × Y)) (n : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hprob : HasUniformProbBounds p ε₁ ε₂) :
    ∑ v : Fin n → Y,
      secondTupleProb p n v *
        ((∑ i : Fin n,
          (-Real.logb 2 (secondMarginalPMF (p i.1) (v i)).toReal -
            secondMarginalEntropyBase2 (p i.1))) / (n : ℝ)) ^ 2 ≤
      (Real.logb 2 ε₁) ^ 2 / (n : ℝ) := by
  simp_rw [secondMarginalEntropyBase2_def, secondTupleProb_eq_tupleProb]
  exact tupleCenteredLogSq_expectation_le (fun i ↦ secondMarginalPMF (p i)) n hε₁
    (fun i y ↦ ((hasUniformProbBounds_def p ε₁ ε₂).mp hprob).2 i y |>.1)

private lemma eventually_generalTypicalSet_prob_ge [Fintype α]
    (q : ℕ → PMF α) (H ε₁ ε : ℝ)
    (hε₁ : 0 < ε₁) (hq : ∀ i (a : α), ε₁ ≤ (q i a).toReal)
    (hent : Filter.Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range n, InformationTheory.pmfEntropyBase 2 (q i)) / (n : ℝ))
      Filter.atTop (nhds H))
    (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, 1 - ε ≤ tupleSetProb q n (generalTypicalSet q H ε n) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε_sq : 0 < (ε / 2) ^ 2 := sq_pos_of_pos hε2
  have hε_cube : 0 < (ε / 2) ^ 2 * ε := mul_pos hε_sq hε
  have hent_ev : ∀ᶠ n : ℕ in Filter.atTop,
      |(∑ i ∈ Finset.range n, InformationTheory.pmfEntropyBase 2 (q i)) / (n : ℝ) - H| <
        ε / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hent (ε / 2) hε2
  let N₀ : ℕ := ⌈(Real.logb 2 ε₁) ^ 2 / ((ε / 2) ^ 2 * ε)⌉₊ + 1
  refine (hent_ev.and (Filter.eventually_ge_atTop N₀)).mono (fun n ⟨hμ, hnN⟩ ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hnN)
  have hn_bound : (Real.logb 2 ε₁) ^ 2 / (n : ℝ) ≤ (ε / 2) ^ 2 * ε := by
    have hceil_nat : ⌈(Real.logb 2 ε₁) ^ 2 / ((ε / 2) ^ 2 * ε)⌉₊ ≤ n :=
      (Nat.le_succ _).trans hnN
    have hceil : (Real.logb 2 ε₁) ^ 2 / ((ε / 2) ^ 2 * ε) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_nat)
    rw [div_le_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_left hceil (le_of_lt hε_cube)
    rwa [mul_div_cancel₀ _ (ne_of_gt hε_cube)] at hmul
  let S : (Fin n → α) → ℝ := fun w ↦
    (∑ i : Fin n, (-Real.logb 2 (q i.1 (w i)).toReal -
      InformationTheory.pmfEntropyBase 2 (q i.1))) / (n : ℝ)
  have hcheb : ∀ w : Fin n → α,
      (ε / 2) ^ 2 * (generalTypicalSet q H ε n)ᶜ.indicator (tupleProb q n) w ≤
        tupleProb q n w * (S w) ^ 2 := by
    intro w
    by_cases hw : w ∈ generalTypicalSet q H ε n
    · rw [Set.indicator_of_notMem (not_not.mpr hw), mul_zero]
      exact mul_nonneg (tupleProb_nonneg q n w) (sq_nonneg (S w))
    · have hw_compl : w ∈ (generalTypicalSet q H ε n)ᶜ := hw
      rw [Set.indicator_of_mem hw_compl, mul_comm ((ε / 2) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (tupleProb_nonneg q n w)
      have hSw : ε / 2 < |S w| := by
        by_contra hle
        push Not at hle
        apply hw
        rw [generalTypicalSet_def]
        have hprod_pos : 0 < tupleProb q n w := by
          rw [tupleProb_def]
          exact Finset.prod_pos (fun i _ ↦ lt_of_lt_of_le hε₁ (hq i.1 (w i)))
        have hlog_prod : Real.logb 2 (tupleProb q n w) =
            ∑ i : Fin n, Real.logb 2 (q i.1 (w i)).toReal := by
          rw [tupleProb_def, Real.logb_prod _ _ (fun i _ ↦
            ne_of_gt (lt_of_lt_of_le hε₁ (hq i.1 (w i))))]
        have hsum_ent : ∑ i : Fin n, InformationTheory.pmfEntropyBase 2 (q i.1) =
            ∑ i ∈ Finset.range n, InformationTheory.pmfEntropyBase 2 (q i) :=
          Fin.sum_univ_eq_sum_range (fun i ↦ InformationTheory.pmfEntropyBase 2 (q i)) n
        have hlog_eq : Real.logb 2 (tupleProb q n w) =
            -(n : ℝ) * (S w +
              (∑ i ∈ Finset.range n, InformationTheory.pmfEntropyBase 2 (q i)) / (n : ℝ)) := by
          dsimp [S]
          rw [← add_div, neg_mul, mul_div_cancel₀ _ (ne_of_gt hn_pos),
            ← hsum_ent, ← Finset.sum_add_distrib]
          simp [hlog_prod, Finset.sum_neg_distrib]
        have habs_μ := abs_lt.mp hμ
        have habs_S := abs_le.mp hle
        have hlow_exp : -(n : ℝ) * (H + ε) ≤ Real.logb 2 (tupleProb q n w) := by
          rw [hlog_eq]; nlinarith
        have hhigh_exp : Real.logb 2 (tupleProb q n w) ≤ -(n : ℝ) * (H - ε) := by
          rw [hlog_eq]; nlinarith
        have hrpow_eq : (2 : ℝ) ^ (Real.logb 2 (tupleProb q n w)) = tupleProb q n w :=
          Real.rpow_logb zero_lt_two (ne_of_gt one_lt_two) hprod_pos
        refine ⟨?_, ?_⟩
        · rw [← hrpow_eq]; exact (Real.rpow_le_rpow_left_iff one_lt_two).mpr hlow_exp
        · rw [← hrpow_eq]; exact (Real.rpow_le_rpow_left_iff one_lt_two).mpr hhigh_exp
      simpa using pow_le_pow_left₀ (le_of_lt hε2) (le_of_lt hSw) 2
  have hsum_cheb :
      (ε / 2) ^ 2 * tupleSetProb q n (generalTypicalSet q H ε n)ᶜ ≤ (ε / 2) ^ 2 * ε := by
    calc
      (ε / 2) ^ 2 * tupleSetProb q n (generalTypicalSet q H ε n)ᶜ
        = ∑ w : Fin n → α,
            (ε / 2) ^ 2 * (generalTypicalSet q H ε n)ᶜ.indicator (tupleProb q n) w := by
          rw [tupleSetProb_def, Finset.mul_sum]
      _ ≤ ∑ w : Fin n → α, tupleProb q n w * (S w) ^ 2 := Finset.sum_le_sum (fun w _ ↦ hcheb w)
      _ ≤ (Real.logb 2 ε₁) ^ 2 / (n : ℝ) := tupleCenteredLogSq_expectation_le q n hε₁ hq
      _ ≤ (ε / 2) ^ 2 * ε := hn_bound
  have hcompl_le : tupleSetProb q n (generalTypicalSet q H ε n)ᶜ ≤ ε :=
    le_of_mul_le_mul_left hsum_cheb hε_sq
  have htot := tupleSetProb_compl_add_self q n (generalTypicalSet q H ε n)
  linarith

/-- For any `ε > 0`, `E_Y` eventually has probability at least `1 - ε`
(`msast_prob_bds_str.tex:247`). -/
theorem eventually_typicalSetY_prob_ge [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {ε₁ ε₂ H_XY H_Y ε : ℝ}
    (hε₁ : 0 < ε₁) (hprob : HasUniformProbBounds p ε₁ ε₂)
    (hent : HasEntropyLimits p H_XY H_Y) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, 1 - ε ≤ secondTupleSetProb p n (typicalSetY p H_Y ε n) := by
  simp_rw [secondTupleSetProb_eq_tupleSetProb, typicalSetY_eq_generalTypicalSet]
  have hp2 := ((hasUniformProbBounds_def p ε₁ ε₂).mp hprob).2
  have hent2 := ((hasEntropyLimits_def p H_XY H_Y).mp hent).2
  simp_rw [secondMarginalEntropyBase2_def] at hent2
  exact eventually_generalTypicalSet_prob_ge (fun i ↦ secondMarginalPMF (p i)) H_Y ε₁ ε
    hε₁ (fun i y ↦ (hp2 i y).1) hent2 hε

private lemma jointTupleSetProb_typicalSetXY_eq [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) (H_XY ε : ℝ) (n : ℕ) :
    jointTupleSetProb p n (typicalSetXY p H_XY ε n) =
      tupleSetProb p n (generalTypicalSet p H_XY ε n) := by
  classical
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      invFun := fun uv i ↦ (uv.1 i, uv.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [tupleSetProb_def, jointTupleSetProb_def, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  have hmem : e w ∈ typicalSetXY p H_XY ε n ↔ w ∈ generalTypicalSet p H_XY ε n := by
    rw [typicalSetXY_def, generalTypicalSet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      jointTupleProb_eq_tupleProb]
    rfl
  have hval : jointTupleProb p n (e w).1 (e w).2 = tupleProb p n w := by
    rw [jointTupleProb_eq_tupleProb]; rfl
  by_cases hw : w ∈ generalTypicalSet p H_XY ε n
  · have hew : e w ∈ typicalSetXY p H_XY ε n := hmem.mpr hw
    rw [Set.indicator_of_mem hew, Set.indicator_of_mem hw, hval]
  · have hew : e w ∉ typicalSetXY p H_XY ε n := fun h ↦ hw (hmem.mp h)
    simp [hw, hew]

/-- For any `ε > 0`, `E_{XY}` eventually has probability at least `1 - ε`. -/
theorem eventually_typicalSetXY_prob_ge [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {ε₁ ε₂ H_XY H_Y ε : ℝ}
    (hε₁ : 0 < ε₁) (hprob : HasUniformProbBounds p ε₁ ε₂)
    (hent : HasEntropyLimits p H_XY H_Y) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, 1 - ε ≤ jointTupleSetProb p n (typicalSetXY p H_XY ε n) := by
  simp_rw [jointTupleSetProb_typicalSetXY_eq]
  have hp1 := ((hasUniformProbBounds_def p ε₁ ε₂).mp hprob).1
  have hent1 := ((hasEntropyLimits_def p H_XY H_Y).mp hent).1
  simp_rw [jointEntropyBase2_def] at hent1
  exact eventually_generalTypicalSet_prob_ge p H_XY ε₁ ε
    hε₁ (fun i ⟨x, y⟩ ↦ (hp1 i x y).1) hent1 hε

private lemma jointTupleSetProb_snd_eq_secondTupleSetProb [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) (n : ℕ) (S : Set (Fin n → Y)) :
    jointTupleSetProb p n {uv | uv.2 ∈ S} = secondTupleSetProb p n S := by
  rw [jointTupleSetProb_def, secondTupleSetProb_def, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  by_cases hv : v ∈ S <;> simp [hv, sum_jointTupleProb_fst_eq_secondTupleProb]

/-- Bonferroni intersection bound for joint typicality and side-information typicality. -/
theorem typicalSetXY_inter_typicalSetY_prob_ge [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {H_XY H_Y ε : ℝ} {n : ℕ}
    (hXY : 1 - ε ≤ jointTupleSetProb p n (typicalSetXY p H_XY ε n))
    (hY : 1 - ε ≤ secondTupleSetProb p n (typicalSetY p H_Y ε n)) :
    1 - 2 * ε ≤
      jointTupleSetProb p n
        {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n} := by
  have hY' : 1 - ε ≤ jointTupleSetProb p n {uv | uv.2 ∈ typicalSetY p H_Y ε n} := by
    rwa [jointTupleSetProb_snd_eq_secondTupleSetProb]
  have hpt : ∀ uv : (Fin n → X) × (Fin n → Y),
      (typicalSetXY p H_XY ε n).indicator (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv +
        {uv : (Fin n → X) × (Fin n → Y) | uv.2 ∈ typicalSetY p H_Y ε n}.indicator
          (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv -
        jointTupleProb p n uv.1 uv.2 ≤
      {uv : (Fin n → X) × (Fin n → Y) |
        uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n}.indicator
        (fun uv ↦ jointTupleProb p n uv.1 uv.2) uv := by
    intro uv
    have hnn := jointTupleProb_nonneg p n uv.1 uv.2
    by_cases h1 : uv ∈ typicalSetXY p H_XY ε n <;>
      by_cases h2 : uv.2 ∈ typicalSetY p H_Y ε n <;>
      simp [h1, h2, hnn]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun uv _ ↦ hpt uv)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_jointTupleProb_eq_one] at hsum
  rw [jointTupleSetProb_def] at hXY hY' ⊢
  linarith

/-- For any `ε > 0`, `{(U, V) ∈ E_{XY} ∧ V ∈ E_Y}` eventually has probability `≥ 1 - 2ε`
(`msast_prob_bds_str.tex:257`). -/
theorem eventually_typicalSetXY_inter_typicalSetY_prob_ge [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {ε₁ ε₂ H_XY H_Y ε : ℝ}
    (hε₁ : 0 < ε₁) (hprob : HasUniformProbBounds p ε₁ ε₂)
    (hent : HasEntropyLimits p H_XY H_Y) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      1 - 2 * ε ≤
        jointTupleSetProb p n
          {uv | uv ∈ typicalSetXY p H_XY ε n ∧ uv.2 ∈ typicalSetY p H_Y ε n} :=
  ((eventually_typicalSetXY_prob_ge p hε₁ hprob hent hε).and
    (eventually_typicalSetY_prob_ge p hε₁ hprob hent hε)).mono
    (fun _ ⟨hXY, hY⟩ ↦ typicalSetXY_inter_typicalSetY_prob_ge p hXY hY)

private lemma mul_rpow_neg_cancel (a : ℝ) : (2 : ℝ) ^ (-a) * (2 : ℝ) ^ a = 1 := by
  rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]

/-- Upper bound `#E_Y ≤ 2^{n(H_Y + ε)}` (`msast_prob_bds_str.tex:265`). -/
theorem card_typicalSetY_le [Finite Y] (p : ℕ → PMF (X × Y)) (H_Y ε : ℝ) (n : ℕ) :
    (Nat.card (typicalSetY p H_Y ε n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (H_Y + ε)) := by
  cases nonempty_fintype Y
  have h1 : (Nat.card (typicalSetY p H_Y ε n) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H_Y + ε)) ≤ 1 := by
    calc
      (Nat.card (typicalSetY p H_Y ε n) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H_Y + ε))
        ≤ secondTupleSetProb p n (typicalSetY p H_Y ε n) := by
          rw [secondTupleSetProb_def]
          exact card_mul_le_sum_indicator (typicalSetY p H_Y ε n) (secondTupleProb p n)
            ((2 : ℝ) ^ (-(n : ℝ) * (H_Y + ε)))
            (fun y hy ↦ ((typicalSetY_def p H_Y ε n ▸ hy)).1)
      _ ≤ 1 := by
          rw [secondTupleSetProb_eq_tupleSetProb]
          exact tupleSetProb_le_one (fun i ↦ secondMarginalPMF (p i)) n _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (H_Y + ε)) := Real.rpow_pos_of_pos zero_lt_two _
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have hcancel : (2 : ℝ) ^ (-(n : ℝ) * (H_Y + ε)) * (2 : ℝ) ^ ((n : ℝ) * (H_Y + ε)) = 1 := by
    simpa [neg_mul] using mul_rpow_neg_cancel ((n : ℝ) * (H_Y + ε))
  rwa [mul_assoc, hcancel, mul_one, one_mul] at hmul

/-- Lower bound `(1 - ε) * 2^{n(H_Y - ε)} ≤ #E_Y` (`msast_prob_bds_str.tex:265`). -/
theorem le_card_typicalSetY [Fintype Y]
    (p : ℕ → PMF (X × Y)) {H_Y ε : ℝ} {n : ℕ}
    (hprob : 1 - ε ≤ secondTupleSetProb p n (typicalSetY p H_Y ε n)) :
    (1 - ε) * (2 : ℝ) ^ ((n : ℝ) * (H_Y - ε)) ≤ (Nat.card (typicalSetY p H_Y ε n) : ℝ) := by
  have h1 : 1 - ε ≤
      (Nat.card (typicalSetY p H_Y ε n) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H_Y - ε)) := by
    rw [secondTupleSetProb_def] at hprob
    exact le_trans hprob
      (sum_indicator_le_card_mul (typicalSetY p H_Y ε n) (secondTupleProb p n)
        ((2 : ℝ) ^ (-(n : ℝ) * (H_Y - ε)))
        (fun y hy ↦ ((typicalSetY_def p H_Y ε n ▸ hy)).2))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (H_Y - ε)) := Real.rpow_pos_of_pos zero_lt_two _
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have hcancel : (2 : ℝ) ^ (-(n : ℝ) * (H_Y - ε)) * (2 : ℝ) ^ ((n : ℝ) * (H_Y - ε)) = 1 := by
    simpa [neg_mul] using mul_rpow_neg_cancel ((n : ℝ) * (H_Y - ε))
  rwa [mul_assoc, hcancel, mul_one] at hmul

/-- Upper bound `#E_{XY} ≤ 2^{n(H_{XY} + ε)}` (`msast_prob_bds_str.tex:269`). -/
theorem card_typicalSetXY_le [Finite X] [Finite Y]
    (p : ℕ → PMF (X × Y)) (H_XY ε : ℝ) (n : ℕ) :
    (Nat.card (typicalSetXY p H_XY ε n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (H_XY + ε)) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  have h1 : (Nat.card (typicalSetXY p H_XY ε n) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H_XY + ε)) ≤ 1 := by
    calc
      (Nat.card (typicalSetXY p H_XY ε n) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H_XY + ε))
        ≤ jointTupleSetProb p n (typicalSetXY p H_XY ε n) := by
          rw [jointTupleSetProb_def]
          exact card_mul_le_sum_indicator (typicalSetXY p H_XY ε n)
            (fun uv ↦ jointTupleProb p n uv.1 uv.2)
            ((2 : ℝ) ^ (-(n : ℝ) * (H_XY + ε)))
            (fun xy hxy ↦ ((typicalSetXY_def p H_XY ε n ▸ hxy)).1)
      _ ≤ 1 := by rw [jointTupleSetProb_typicalSetXY_eq]; exact tupleSetProb_le_one p n _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (H_XY + ε)) := Real.rpow_pos_of_pos zero_lt_two _
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have hcancel : (2 : ℝ) ^ (-(n : ℝ) * (H_XY + ε)) * (2 : ℝ) ^ ((n : ℝ) * (H_XY + ε)) = 1 := by
    simpa [neg_mul] using mul_rpow_neg_cancel ((n : ℝ) * (H_XY + ε))
  rwa [mul_assoc, hcancel, mul_one, one_mul] at hmul

/-- Lower bound `(1 - ε) * 2^{n(H_{XY} - ε)} ≤ #E_{XY}` (`msast_prob_bds_str.tex:269`). -/
theorem le_card_typicalSetXY [Fintype X] [Fintype Y]
    (p : ℕ → PMF (X × Y)) {H_XY ε : ℝ} {n : ℕ}
    (hprob : 1 - ε ≤ jointTupleSetProb p n (typicalSetXY p H_XY ε n)) :
    (1 - ε) * (2 : ℝ) ^ ((n : ℝ) * (H_XY - ε)) ≤ (Nat.card (typicalSetXY p H_XY ε n) : ℝ) := by
  have h1 : 1 - ε ≤
      (Nat.card (typicalSetXY p H_XY ε n) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H_XY - ε)) := by
    rw [jointTupleSetProb_def] at hprob
    exact le_trans hprob
      (sum_indicator_le_card_mul (typicalSetXY p H_XY ε n)
        (fun uv ↦ jointTupleProb p n uv.1 uv.2)
        ((2 : ℝ) ^ (-(n : ℝ) * (H_XY - ε)))
        (fun xy hxy ↦ ((typicalSetXY_def p H_XY ε n ▸ hxy)).2))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (H_XY - ε)) := Real.rpow_pos_of_pos zero_lt_two _
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  have hcancel : (2 : ℝ) ^ (-(n : ℝ) * (H_XY - ε)) * (2 : ℝ) ^ ((n : ℝ) * (H_XY - ε)) = 1 := by
    simpa [neg_mul] using mul_rpow_neg_cancel ((n : ℝ) * (H_XY - ε))
  rwa [mul_assoc, hcancel, mul_one] at hmul

end TypicalSets

end Papers.arxiv_2309_13653
