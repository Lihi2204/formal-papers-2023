module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.Model
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Identity-Based Observation Likelihood and Distinct-Count Markov Chain

This module establishes the finite-prefix observation likelihood formula under identity-based
sampling, identifies the finite-dimensional cylinder probabilities of `identityBasedMeasure d`,
and proves that the distinct-count process `(S_j(t))` has the homogeneous Markov chain path law
determined by `idMarkovKernel d`.

## Main declarations

- `prefixDistinctTotal`, `prefixDistinctBefore`, `natLikelihoodNum`: combinatorial counts and
  numerator of the identity-based likelihood.
- `idLikelihoodNew`, `idLikelihoodRep`, `idLikelihood`: exact new-sample and repeat-sample
  likelihood factors `L_new`, `L_rep`, and `L_d(x^t, σ^t)`.
- `idLikelihood_eq_natLikelihoodNum_div`, `idLikelihood_nonneg`, `idLikelihood_eq_zero_of_lt`,
  `idLikelihood_mono_sizes`, `idLikelihood_ratio_le`: algebraic properties and monotonicity bounds.
- `obsPrefix`, `card_filter_obsPrefix_eq_natLikelihoodNum`: exact fiber cardinality of finite
  observation prefixes via induction on the prefix length.
- `identityBasedMeasure_prefix_singleton`, `identityBasedMeasure_real_prefix_singleton`,
  `sum_idLikelihood_eq_one`: exact cylinder probabilities and total probability normalization.
- `idMarkovKernel`, `idMarkovKernel_apply_self`, `idMarkovKernel_apply_single`,
  `identityBasedMeasure_map_distinctState_eq_markovChainLaw`, `hasLaw_distinctState_markovChainLaw`:
  Markov transition kernel `q_D` and path-law identification with `markovChainLaw`.

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`):

- Section 4.2 (`\label{likelihood_with_icase}`): likelihood decomposition `L_{new} * L_{rep}` and
  exact cylinder law of `(x_1, \sigma_1), \dots, (x_t, \sigma_t)`.
- Appendix (`\label{lemma:lb_identitybased}`): homogeneous Markov chain transitions
  `q_D(s, s) = (\sum_j s_j) / N` and `q_D(s, s + e_j) = (d_j - s_j) / N` for `S(t)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2309_12687

/-! ### Finite-prefix observation likelihood -/

section LikelihoodDefs

/-- Number of first-time observations `S_j(t)` in community `j` along prefix `w`. -/
def prefixDistinctTotal {K t : ℕ} (w : Fin t → Fin K × Bool) (j : Fin K) : ℕ :=
  (Finset.univ.filter (fun s : Fin t ↦ w s = (j, true))).card

theorem prefixDistinctTotal_def {K t : ℕ} (w : Fin t → Fin K × Bool) (j : Fin K) :
    prefixDistinctTotal w j = (Finset.univ.filter (fun s : Fin t ↦ w s = (j, true))).card := rfl

@[simp]
theorem prefixDistinctTotal_zero {K : ℕ} (w : Fin 0 → Fin K × Bool) (j : Fin K) :
    prefixDistinctTotal w j = 0 := by
  simp [prefixDistinctTotal]

theorem prefixDistinctTotal_init {K t : ℕ} (w : Fin (t + 1) → Fin K × Bool) (j : Fin K) :
    prefixDistinctTotal w j =
      prefixDistinctTotal (Fin.init w) j + if w (Fin.last t) = (j, true) then 1 else 0 := by
  simp only [prefixDistinctTotal, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

theorem prefixDistinctTotal_snoc {K t : ℕ} (w : Fin t → Fin K × Bool) (a : Fin K × Bool)
    (j : Fin K) :
    prefixDistinctTotal (Fin.snoc w a) j =
      prefixDistinctTotal w j + if a = (j, true) then 1 else 0 := by
  rw [prefixDistinctTotal_init, Fin.init_snoc, Fin.snoc_last]

theorem sum_prefixDistinctTotal {K t : ℕ} (w : Fin t → Fin K × Bool) :
    ∑ j : Fin K, prefixDistinctTotal w j =
      (Finset.univ.filter (fun s : Fin t ↦ (w s).2 = true)).card := by
  simp only [prefixDistinctTotal, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  cases hs : (w s).2 <;> simp [Prod.ext_iff, hs]

theorem sum_prefixDistinctTotal_le {K t : ℕ} (w : Fin t → Fin K × Bool) :
    ∑ j : Fin K, prefixDistinctTotal w j ≤ t := by
  rw [sum_prefixDistinctTotal]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin t)

theorem prefixDistinctTotal_eq_distinctCountAt {K t : ℕ} (y : ℕ → Fin K × Bool) (j : Fin K) :
    prefixDistinctTotal (fun s : Fin t ↦ y s.1) j = distinctCountAt j t y := by
  rw [prefixDistinctTotal_def, distinctCountAt_def]
  refine Finset.card_bij (fun s _ ↦ s.1) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.2, hs⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩

/-- Number of first-time observations from community `(w s).1` strictly before epoch `s`. -/
def prefixDistinctBefore {K t : ℕ} (w : Fin t → Fin K × Bool) (s : Fin t) : ℕ :=
  (Finset.univ.filter (fun r : Fin t ↦ r < s ∧ w r = ((w s).1, true))).card

theorem prefixDistinctBefore_def {K t : ℕ} (w : Fin t → Fin K × Bool) (s : Fin t) :
    prefixDistinctBefore w s =
      (Finset.univ.filter (fun r : Fin t ↦ r < s ∧ w r = ((w s).1, true))).card := rfl

theorem prefixDistinctBefore_castSucc {K t : ℕ} (w : Fin (t + 1) → Fin K × Bool) (s : Fin t) :
    prefixDistinctBefore w s.castSucc = prefixDistinctBefore (Fin.init w) s := by
  simp only [prefixDistinctBefore]
  refine Finset.card_bij (fun r hr ↦ ⟨r.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
      exact lt_trans hr.1 s.2⟩) (fun r hr ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)) (fun r hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, hr.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1, hr.2⟩, rfl⟩

theorem prefixDistinctBefore_last {K t : ℕ} (w : Fin (t + 1) → Fin K × Bool) :
    prefixDistinctBefore w (Fin.last t) =
      prefixDistinctTotal (Fin.init w) (w (Fin.last t)).1 := by
  simp only [prefixDistinctBefore, prefixDistinctTotal]
  refine Finset.card_bij (fun r hr ↦ ⟨r.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_last] at hr
      exact hr.1⟩) (fun r hr ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)) (fun r hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨r.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.castSucc_lt_last, hr⟩, rfl⟩

/-- Integer numerator of the identity-based likelihood along observation prefix `w`. -/
def natLikelihoodNum {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) : ℕ :=
  (∏ j : Fin K, (d j).descFactorial (prefixDistinctTotal w j)) *
    (∏ s : Fin t, if (w s).2 then 1 else prefixDistinctBefore w s)

theorem natLikelihoodNum_def {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) :
    natLikelihoodNum d w =
      (∏ j : Fin K, (d j).descFactorial (prefixDistinctTotal w j)) *
        (∏ s : Fin t, if (w s).2 then 1 else prefixDistinctBefore w s) := rfl

@[simp]
theorem natLikelihoodNum_zero {K : ℕ} (d : Fin K → ℕ) (w : Fin 0 → Fin K × Bool) :
    natLikelihoodNum d w = 1 := by
  simp [natLikelihoodNum]

theorem natLikelihoodNum_init {K t : ℕ} (d : Fin K → ℕ) (w : Fin (t + 1) → Fin K × Bool) :
    natLikelihoodNum d w =
      natLikelihoodNum d (Fin.init w) *
        (if (w (Fin.last t)).2 then
          d (w (Fin.last t)).1 - prefixDistinctTotal (Fin.init w) (w (Fin.last t)).1
        else prefixDistinctTotal (Fin.init w) (w (Fin.last t)).1) := by
  simp only [natLikelihoodNum_def]
  have hrep :
      (∏ s : Fin (t + 1), if (w s).2 then 1 else prefixDistinctBefore w s) =
        (∏ s : Fin t, if (Fin.init w s).2 then 1 else prefixDistinctBefore (Fin.init w) s) *
          (if (w (Fin.last t)).2 then 1
          else prefixDistinctTotal (Fin.init w) (w (Fin.last t)).1) := by
    rw [Fin.prod_univ_castSucc, prefixDistinctBefore_last]
    congr 1
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [← prefixDistinctBefore_castSucc w s]
    rfl
  rw [hrep]
  cases ha : (w (Fin.last t)).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have htot : ∀ j : Fin K, prefixDistinctTotal w j = prefixDistinctTotal (Fin.init w) j := by
      intro j
      rw [prefixDistinctTotal_init]
      have hne : w (Fin.last t) ≠ (j, true) := by
        intro heq
        have : (w (Fin.last t)).2 = true := congrArg Prod.snd heq
        rw [ha] at this
        contradiction
      simp [hne]
    simp_rw [htot]
    ring
  · simp only [↓reduceIte, mul_one]
    set j₀ := (w (Fin.last t)).1
    have hw_last : w (Fin.last t) = (j₀, true) := Prod.ext rfl ha
    have hprod_new :
        (∏ j : Fin K, (d j).descFactorial (prefixDistinctTotal w j)) =
          (d j₀ - prefixDistinctTotal (Fin.init w) j₀) *
            ∏ j : Fin K, (d j).descFactorial (prefixDistinctTotal (Fin.init w) j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ (d j).descFactorial (prefixDistinctTotal (Fin.init w) j)) (Finset.mem_univ j₀)]
      have hlast : prefixDistinctTotal w j₀ = prefixDistinctTotal (Fin.init w) j₀ + 1 := by
        simp [prefixDistinctTotal_init, hw_last]
      rw [hlast, Nat.descFactorial_succ, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [prefixDistinctTotal_init, hw_last, hne.symm]
    rw [hprod_new]
    ring

theorem natLikelihoodNum_eq_zero_of_lt {K t : ℕ} {d : Fin K → ℕ} {w : Fin t → Fin K × Bool}
    (h : ∃ j : Fin K, d j < prefixDistinctTotal w j) : natLikelihoodNum d w = 0 := by
  obtain ⟨j, hj⟩ := h
  rw [natLikelihoodNum_def, Finset.prod_eq_zero (Finset.mem_univ j)
    (Nat.descFactorial_eq_zero_iff_lt.mpr hj), zero_mul]

theorem natLikelihoodNum_mono {K t : ℕ} {d d' : Fin K → ℕ} (hd : ∀ j : Fin K, d j ≤ d' j)
    (w : Fin t → Fin K × Bool) : natLikelihoodNum d w ≤ natLikelihoodNum d' w := by
  simp only [natLikelihoodNum_def]
  refine Nat.mul_le_mul_right _ ?_
  gcongr with j
  exact hd j

/-- New-sample factor `L_{new}` of the identity-based likelihood. -/
noncomputable def idLikelihoodNew {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) : ℝ :=
  ∏ j : Fin K, ∏ l ∈ Finset.range (prefixDistinctTotal w j),
    ((d j : ℝ) - (l : ℝ)) / ((∑ i : Fin K, d i : ℕ) : ℝ)

theorem idLikelihoodNew_def {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) :
    idLikelihoodNew d w =
      ∏ j : Fin K, ∏ l ∈ Finset.range (prefixDistinctTotal w j),
        ((d j : ℝ) - (l : ℝ)) / ((∑ i : Fin K, d i : ℕ) : ℝ) := rfl

/-- Repeat-sample factor `L_{rep}` of the identity-based likelihood. -/
noncomputable def idLikelihoodRep {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) : ℝ :=
  ∏ s : Fin t,
    if (w s).2 then 1 else (prefixDistinctBefore w s : ℝ) / ((∑ i : Fin K, d i : ℕ) : ℝ)

theorem idLikelihoodRep_def {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) :
    idLikelihoodRep d w =
      ∏ s : Fin t,
        if (w s).2 then 1
        else (prefixDistinctBefore w s : ℝ) / ((∑ i : Fin K, d i : ℕ) : ℝ) := rfl

/-- Finite-prefix observation likelihood `L_d(x^t, σ^t) = L_{new} * L_{rep}`. -/
noncomputable def idLikelihood {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) : ℝ :=
  idLikelihoodNew d w * idLikelihoodRep d w

theorem idLikelihood_def {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) :
    idLikelihood d w = idLikelihoodNew d w * idLikelihoodRep d w := rfl

private lemma prod_range_sub_eq_descFactorial (n m : ℕ) :
    ∏ l ∈ Finset.range m, ((n : ℝ) - (l : ℝ)) = (n.descFactorial m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases lt_or_ge m n with hmn | hnm
    · rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub (le_of_lt hmn), mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hnm), Nat.cast_zero,
        Finset.prod_range_succ, ih]
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]

theorem idLikelihood_eq_natLikelihoodNum_div {K t : ℕ} (d : Fin K → ℕ)
    (w : Fin t → Fin K × Bool) :
    idLikelihood d w = (natLikelihoodNum d w : ℝ) / ((∑ i : Fin K, d i : ℕ) : ℝ) ^ t := by
  set N : ℝ := ((∑ i : Fin K, d i : ℕ) : ℝ)
  have hnew :
      idLikelihoodNew d w =
        ((∏ j : Fin K, (d j).descFactorial (prefixDistinctTotal w j) : ℕ) : ℝ) /
          N ^ (∑ j : Fin K, prefixDistinctTotal w j) := by
    rw [idLikelihoodNew_def]
    simp_rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      prod_range_sub_eq_descFactorial, Finset.prod_pow_eq_pow_sum, Nat.cast_prod]
    rfl
  have hrep :
      idLikelihoodRep d w =
        ((∏ s : Fin t, if (w s).2 then 1 else prefixDistinctBefore w s : ℕ) : ℝ) /
          N ^ (Finset.univ.filter (fun s : Fin t ↦ (w s).2 = false)).card := by
    rw [idLikelihoodRep_def]
    have hsplit : ∀ s : Fin t,
        (if (w s).2 then (1 : ℝ)
          else (prefixDistinctBefore w s : ℝ) / ((∑ i : Fin K, d i : ℕ) : ℝ)) =
          ((if (w s).2 then 1 else prefixDistinctBefore w s : ℕ) : ℝ) /
            (if (w s).2 then 1 else N) := fun s ↦ by
      cases (w s).2 <;> simp [N]
    rw [Finset.prod_congr rfl fun s _ ↦ hsplit s, Finset.prod_div_distrib]
    congr 1
    · rw [Nat.cast_prod]
    · simp only [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
        Bool.not_eq_true]
  have hcard :
      ∑ j : Fin K, prefixDistinctTotal w j +
        (Finset.univ.filter (fun s : Fin t ↦ (w s).2 = false)).card = t := by
    rw [sum_prefixDistinctTotal]
    have hpart := (Finset.univ : Finset (Fin t)).card_filter_add_card_filter_not
      (fun s ↦ (w s).2 = true)
    simpa [Finset.card_fin, Bool.not_eq_true] using hpart
  rw [idLikelihood_def, hnew, hrep, div_mul_div_comm, ← pow_add, hcard, natLikelihoodNum_def,
    Nat.cast_mul]

theorem idLikelihood_nonneg {K t : ℕ} (d : Fin K → ℕ) (w : Fin t → Fin K × Bool) :
    0 ≤ idLikelihood d w := by
  rw [idLikelihood_eq_natLikelihoodNum_div]
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem idLikelihood_eq_zero_of_lt {K t : ℕ} {d : Fin K → ℕ} {w : Fin t → Fin K × Bool}
    (h : ∃ j : Fin K, d j < prefixDistinctTotal w j) : idLikelihood d w = 0 := by
  rw [idLikelihood_eq_natLikelihoodNum_div, natLikelihoodNum_eq_zero_of_lt h, Nat.cast_zero,
    zero_div]

theorem idLikelihood_mono_sizes {K t : ℕ} {d d' : Fin K → ℕ} (hd : ∀ j : Fin K, d j ≤ d' j)
    (w : Fin t → Fin K × Bool) :
    ((∑ i : Fin K, d i : ℕ) : ℝ) ^ t * idLikelihood d w ≤
      ((∑ i : Fin K, d' i : ℕ) : ℝ) ^ t * idLikelihood d' w := by
  simp only [idLikelihood_eq_natLikelihoodNum_div]
  rcases eq_or_ne (∑ i : Fin K, d i) 0 with hN | hN
  · have hd0 : ∀ i : Fin K, d i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq hN)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [hN]
    · have hnum0 : natLikelihoodNum d w = 0 := by
        cases h0 : (w ⟨0, ht⟩).2
        · have hbefore : prefixDistinctBefore w ⟨0, ht⟩ = 0 := by
            simp [prefixDistinctBefore, Fin.lt_def]
          rw [natLikelihoodNum_def,
            Finset.prod_eq_zero (Finset.mem_univ (⟨0, ht⟩ : Fin t)) (by simp [h0, hbefore]),
            mul_zero]
        · apply natLikelihoodNum_eq_zero_of_lt
          refine ⟨(w ⟨0, ht⟩).1, ?_⟩
          rw [hd0]
          exact Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Prod.ext rfl h0⟩⟩
      rw [hnum0, Nat.cast_zero, zero_div, mul_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
  · have hN' : ∑ i : Fin K, d' i ≠ 0 := by
      have hle : ∑ i : Fin K, d i ≤ ∑ i : Fin K, d' i := Finset.sum_le_sum fun i _ ↦ hd i
      omega
    have hp : ((∑ i : Fin K, d i : ℕ) : ℝ) ^ t ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hN)
    have hp' : ((∑ i : Fin K, d' i : ℕ) : ℝ) ^ t ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hN')
    rw [mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hp']
    exact Nat.cast_le.mpr (natLikelihoodNum_mono hd w)

theorem idLikelihood_ratio_le {K t : ℕ} {d d' : Fin K → ℕ} (hd : ∀ j : Fin K, d j ≤ d' j)
    (w : Fin t → Fin K × Bool) :
    idLikelihood d w ≤
      (((∑ i : Fin K, d' i : ℕ) : ℝ) / ((∑ i : Fin K, d i : ℕ) : ℝ)) ^ t *
        idLikelihood d' w := by
  rcases eq_or_ne (∑ i : Fin K, d i) 0 with hN | hN
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [idLikelihood_eq_natLikelihoodNum_div]
    · have hzero : idLikelihood d w = 0 := by
        have hN_pow : ((∑ i : Fin K, d i : ℕ) : ℝ) ^ t = 0 := by
          simp [hN, ht.ne']
        rw [idLikelihood_eq_natLikelihoodNum_div, hN_pow, div_zero]
      rw [hzero]
      exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
        (idLikelihood_nonneg d' w)
  · have hpos : 0 < ((∑ i : Fin K, d i : ℕ) : ℝ) ^ t :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) _
    have hdiv := div_le_div_of_nonneg_right (idLikelihood_mono_sizes hd w) hpos.le
    rw [mul_div_cancel_left₀ _ hpos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    rw [div_pow, div_mul_eq_mul_div]

end LikelihoodDefs

/-! ### Finite-prefix counting and cylinder probabilities -/

section CylinderLaw

/-- Finite-prefix observation map extracting community labels and first-visit indicators from
`ω : Fin t → PopMember d`. -/
def obsPrefix {K : ℕ} (d : Fin K → ℕ) (t : ℕ) (ω : Fin t → PopMember d) (s : Fin t) :
    Fin K × Bool :=
  ((ω s).comm, decide (∀ r : Fin t, r < s → ω r ≠ ω s))

theorem obsPrefix_def {K : ℕ} (d : Fin K → ℕ) (t : ℕ) (ω : Fin t → PopMember d) (s : Fin t) :
    obsPrefix d t ω s = ((ω s).comm, decide (∀ r : Fin t, r < s → ω r ≠ ω s)) := rfl

theorem obsPrefix_castSucc {K t : ℕ} (d : Fin K → ℕ) (ω : Fin (t + 1) → PopMember d)
    (s : Fin t) : obsPrefix d (t + 1) ω s.castSucc = obsPrefix d t (Fin.init ω) s := by
  rw [obsPrefix_def, obsPrefix_def, Prod.ext_iff]
  refine ⟨rfl, decide_eq_decide.mpr
    ⟨fun h r hrs ↦ h r.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hrs), fun h r hr ↦ ?_⟩⟩
  have hr_lt : r.1 < t := lt_trans hr s.2
  exact h ⟨r.1, hr_lt⟩ hr

theorem obsPrefix_last {K t : ℕ} (d : Fin K → ℕ) (ω : Fin (t + 1) → PopMember d) :
    obsPrefix d (t + 1) ω (Fin.last t) =
      ((ω (Fin.last t)).comm, decide (ω (Fin.last t) ∉ Finset.univ.image (Fin.init ω))) := by
  rw [obsPrefix_def, Prod.ext_iff]
  refine ⟨rfl, decide_eq_decide.mpr ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact ⟨fun h r ↦ h r.castSucc r.castSucc_lt_last, fun h r _ ↦ h ⟨r.1, by simpa using ‹_›⟩⟩

theorem obsFromMember_prefix {K : ℕ} (d : Fin K → ℕ) (t : ℕ) (ω : ℕ → PopMember d) :
    (fun s : Fin t ↦ obsFromMember d ω s.1) = obsPrefix d t (fun r : Fin t ↦ ω r.1) := by
  ext s
  · simp [obsFromMember_def, obsPrefix_def]
  · simp only [obsFromMember_def, obsPrefix_def, decide_eq_decide]
    exact ⟨fun h r hr ↦ h r.1 hr, fun h r hr ↦ h ⟨r, lt_trans hr s.2⟩ hr⟩

private lemma card_filter_comm {K : ℕ} (d : Fin K → ℕ) (j : Fin K) :
    (Finset.univ.filter (fun m : PopMember d ↦ m.comm = j)).card = d j := by
  refine (Finset.card_bij
    (fun (m : PopMember d) (hm : m ∈ Finset.univ.filter (fun m : PopMember d ↦ m.comm = j)) ↦
      Fin.cast (congrArg d (Finset.mem_filter.mp hm).2) m.idx)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro m₁ hm₁ m₂ hm₂ heq
    have h₁ : m₁.comm = j := (Finset.mem_filter.mp hm₁).2
    have h₂ : m₂.comm = j := (Finset.mem_filter.mp hm₂).2
    have hidx : m₁.idx.1 = m₂.idx.1 := congrArg Fin.val heq
    cases m₁ with | mk c₁ i₁ =>
      cases m₂ with | mk c₂ i₂ =>
        dsimp at h₁ h₂ hidx
        subst h₁
        subst h₂
        exact PopMember.ext rfl (heq_of_eq (Fin.ext hidx))
  · intro k _
    exact ⟨⟨j, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

private lemma card_seen_comm {K t : ℕ} (d : Fin K → ℕ) (ω : Fin t → PopMember d) (j : Fin K) :
    ((Finset.univ.image ω).filter (fun m : PopMember d ↦ m.comm = j)).card =
      prefixDistinctTotal (obsPrefix d t ω) j := by
  classical
  symm
  rw [prefixDistinctTotal_def]
  refine Finset.card_bij (fun s _ ↦ ω s) (fun s hs ↦ ?_) ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, obsPrefix_def, Prod.ext_iff] at hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ω (Finset.mem_univ s), hs.1⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, obsPrefix_def, Prod.ext_iff,
      decide_eq_true_eq] at hs₁ hs₂
    rcases lt_trichotomy s₁ s₂ with h | rfl | h
    · exact absurd heq (hs₂.2 s₁ h)
    · rfl
    · exact absurd heq.symm (hs₁.2 s₂ h)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hm
    let S := Finset.univ.filter (fun s : Fin t ↦ ω s = m)
    have hS : S.Nonempty := by
      obtain ⟨s, hs⟩ := hm.1
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    let s₀ := S.min' hS
    have hs₀_mem : ω s₀ = m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hs₀_mem⟩
    rw [obsPrefix_def, Prod.ext_iff]
    refine ⟨by rw [hs₀_mem, hm.2], decide_eq_true_iff.mpr fun r hrs hreq ↦ ?_⟩
    have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreq.trans hs₀_mem⟩
    exact absurd (Finset.min'_le S r hr_mem) (not_le_of_gt hrs)

private lemma card_unseen_comm {K t : ℕ} (d : Fin K → ℕ) (ω : Fin t → PopMember d) (j : Fin K) :
    (Finset.univ.filter (fun m : PopMember d ↦ m.comm = j ∧ m ∉ Finset.univ.image ω)).card =
      d j - prefixDistinctTotal (obsPrefix d t ω) j := by
  have hpart := (Finset.univ.filter
    (fun m : PopMember d ↦ m.comm = j)).card_filter_add_card_filter_not
    (fun m ↦ m ∈ Finset.univ.image ω)
  have hseen :
      (Finset.univ.filter (fun m : PopMember d ↦ m.comm = j)).filter
          (fun m ↦ m ∈ Finset.univ.image ω) =
        (Finset.univ.image ω).filter (fun m : PopMember d ↦ m.comm = j) := by
    ext m
    simp [and_comm]
  have hunseen :
      (Finset.univ.filter (fun m : PopMember d ↦ m.comm = j)).filter
          (fun m ↦ m ∉ Finset.univ.image ω) =
        Finset.univ.filter (fun m : PopMember d ↦ m.comm = j ∧ m ∉ Finset.univ.image ω) := by
    rw [Finset.filter_filter]
  rw [hseen, hunseen, card_seen_comm, card_filter_comm] at hpart
  omega

/-- Exact count of individual trajectories of length `t` yielding observation prefix `w`. -/
theorem card_filter_obsPrefix_eq_natLikelihoodNum {K t : ℕ} (d : Fin K → ℕ)
    (w : Fin t → Fin K × Bool) :
    Finset.card (Finset.univ.filter (fun ω : Fin t → PopMember d ↦ obsPrefix d t ω = w)) =
      natLikelihoodNum d w := by
  induction t with
  | zero =>
    have huniq : Finset.univ.filter (fun ω : Fin 0 → PopMember d ↦ obsPrefix d 0 ω = w) =
        Finset.univ := by
      ext ω
      simp [Subsingleton.elim (obsPrefix d 0 ω) w]
    rw [huniq, Finset.card_univ, Fintype.card_unique, natLikelihoodNum_zero]
  | succ t ih =>
    let w₀ := Fin.init w
    let a := w (Fin.last t)
    let fib : (Fin t → PopMember d) → Finset (PopMember d) := fun ω₀ ↦
      Finset.univ.filter fun m : PopMember d ↦
        m.comm = a.1 ∧ decide (m ∉ Finset.univ.image ω₀) = a.2
    let pre := Finset.univ.filter (fun ω₀ : Fin t → PopMember d ↦ obsPrefix d t ω₀ = w₀)
    have hbij :
        (Finset.univ.filter (fun ω : Fin (t + 1) → PopMember d ↦ obsPrefix d (t + 1) ω = w)).card =
          (pre.sigma fib).card := by
      refine Finset.card_bij (fun ω _ ↦ ⟨Fin.init ω, ω (Fin.last t)⟩) (fun ω hω ↦ ?_)
        (fun ω₁ _ ω₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext s
          rw [← obsPrefix_castSucc, hω]
          rfl
        · have hlast : obsPrefix d (t + 1) ω (Fin.last t) = a := congrFun hω (Fin.last t)
          rw [obsPrefix_last] at hlast
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext_iff.mp hlast⟩
      · have hinit : Fin.init ω₁ = Fin.init ω₂ := congrArg Sigma.fst heq
        have hlast : ω₁ (Fin.last t) = ω₂ (Fin.last t) := by
          simpa using congrArg Sigma.snd heq
        rw [← Fin.snoc_init_self ω₁, ← Fin.snoc_init_self ω₂, hinit, hlast]
      · simp only [Finset.mem_sigma, pre, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Fin.snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext i
          refine Fin.lastCases ?_ (fun s ↦ ?_) i
          · rw [obsPrefix_last, Fin.snoc_last, Fin.init_snoc]
            exact Prod.ext hp.2.1 hp.2.2
          · rw [obsPrefix_castSucc, Fin.init_snoc]
            exact congrFun hp.1 s
        · refine Sigma.ext ?_ ?_ <;> simp
    have hfib_card : ∀ ω₀ ∈ pre, (fib ω₀).card =
        if a.2 then d a.1 - prefixDistinctTotal w₀ a.1 else prefixDistinctTotal w₀ a.1 := by
      intro ω₀ hω₀
      have hobs : obsPrefix d t ω₀ = w₀ := (Finset.mem_filter.mp hω₀).2
      cases ha : a.2
      · have hfilt : fib ω₀ = (Finset.univ.image ω₀).filter (fun m ↦ m.comm = a.1) := by
          ext m
          simp [fib, ha, and_comm]
        simp [hfilt, card_seen_comm, hobs]
      · have hfilt : fib ω₀ =
            Finset.univ.filter (fun m ↦ m.comm = a.1 ∧ m ∉ Finset.univ.image ω₀) := by
          ext m
          simp only [fib, ha, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff]
        rw [hfilt, card_unseen_comm, hobs]
        simp only [↓reduceIte]
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
      ih w₀, natLikelihoodNum_init]

private def finEquivRange (t : ℕ) : Fin t ≃ ↥(Finset.range t) where
  toFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩
  invFun i := ⟨i.1, Finset.mem_range.mp i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma idFullMeasure_map_prefix {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j)
    (t : ℕ) :
    (idFullMeasure d).map (fun ω (s : Fin t) ↦ ω s.1) =
      Measure.pi (fun _ : Fin t ↦ uniformOn (Set.univ : Set (PopMember d))) := by
  obtain ⟨j, hj⟩ := hd
  have : Nonempty (PopMember d) := ⟨⟨j, ⟨0, hj⟩⟩⟩
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (PopMember d))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let e : ↥(Finset.range t) ≃ Fin t := (finEquivRange t).symm
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin t ↦ PopMember d) e
  have hcomp : (fun (ω : ℕ → PopMember d) (s : Fin t) ↦ ω s.1) =
      g ∘ (Finset.range t).restrict := by
    funext ω s
    change ω s.1 = g ((Finset.range t).restrict ω) s
    rw [← (finEquivRange t).symm_apply_apply s]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin t ↦ PopMember d) e
      ((Finset.range t).restrict ω) (finEquivRange t s)).symm
  have hm := Measure.map_map (μ := idFullMeasure d)
    (MeasurableEquiv.measurable g) (Finset.measurable_restrict (Finset.range t))
  rw [hcomp, ← hm, idFullMeasure_def, Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e (fun _ : Fin t ↦ uniformOn (Set.univ : Set (PopMember d)))

private lemma identityBasedMeasure_prefix_singleton_nat {K : ℕ} (d : Fin K → ℕ)
    (hd : ∃ j : Fin K, 0 < d j) (t : ℕ) (w : Fin t → Fin K × Bool) :
    (identityBasedMeasure d) {y | (fun s : Fin t ↦ y s.1) = w} =
      (natLikelihoodNum d w : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞) ^ t := by
  classical
  have hmeas_pref : Measurable (fun (y : ℕ → Fin K × Bool) (s : Fin t) ↦ y s.1) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply s.1
  have hmeas_obs : Measurable (obsPrefix d t) := measurable_of_countable _
  have hpre :
      {y : ℕ → Fin K × Bool | (fun s : Fin t ↦ y s.1) = w} =
        (fun y (s : Fin t) ↦ y s.1) ⁻¹' {w} := rfl
  have hcomp :
      (fun (y : ℕ → Fin K × Bool) (s : Fin t) ↦ y s.1) ∘ obsFromMember d =
        obsPrefix d t ∘ (fun ω (r : Fin t) ↦ ω r.1) := by
    funext ω s
    exact congrFun (obsFromMember_prefix d t ω) s
  have hset :
      obsPrefix d t ⁻¹' {w} =
        ((Finset.univ.filter (fun ω : Fin t → PopMember d ↦ obsPrefix d t ω = w) :
          Finset (Fin t → PopMember d)) : Set (Fin t → PopMember d)) := by
    ext ω
    simp
  rcases hd with ⟨j, hj⟩
  have : Nonempty (PopMember d) := ⟨⟨j, ⟨0, hj⟩⟩⟩
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (PopMember d))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hsingle : ∀ ω : Fin t → PopMember d,
      Measure.pi (fun _ : Fin t ↦ uniformOn (Set.univ : Set (PopMember d))) {ω} =
        (((∑ i : Fin K, d i : ℕ) : ℝ≥0∞) ^ t)⁻¹ := by
    intro ω
    rw [Measure.pi_singleton]
    simp [← Finset.coe_univ, card_popMember, ENNReal.inv_pow]
  rw [hpre, ← Measure.map_apply hmeas_pref (measurableSet_singleton w), identityBasedMeasure_def,
    Measure.map_map hmeas_pref (measurable_obsFromMember d), hcomp,
    ← Measure.map_map hmeas_obs (Measurable.of_eval fun r : Fin t ↦ measurable_pi_apply r.1),
    idFullMeasure_map_prefix d ⟨j, hj⟩ t,
    Measure.map_apply hmeas_obs (measurableSet_singleton w), hset,
    ← sum_measure_singleton, Finset.sum_congr rfl fun ω _ ↦ hsingle ω, Finset.sum_const,
    nsmul_eq_mul, card_filter_obsPrefix_eq_natLikelihoodNum, ENNReal.div_eq_inv_mul, mul_comm]

/-- Exact finite-prefix cylinder probability of `identityBasedMeasure d` in `ℝ≥0∞`. -/
theorem identityBasedMeasure_prefix_singleton {K : ℕ} (d : Fin K → ℕ)
    (hd : ∃ j : Fin K, 0 < d j) (t : ℕ) (w : Fin t → Fin K × Bool) :
    (identityBasedMeasure d) {y | (fun s : Fin t ↦ y s.1) = w} =
      ENNReal.ofReal (idLikelihood d w) := by
  obtain ⟨j, hj⟩ := hd
  have hNpos : 0 < ∑ i : Fin K, d i :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, Finset.mem_univ j, hj⟩
  have hpow_pos : 0 < ((∑ i : Fin K, d i : ℕ) : ℝ) ^ t :=
    pow_pos (Nat.cast_pos.mpr hNpos) _
  rw [identityBasedMeasure_prefix_singleton_nat d ⟨j, hj⟩ t w, idLikelihood_eq_natLikelihoodNum_div,
    ENNReal.ofReal_div_of_pos hpow_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Exact finite-prefix cylinder probability of `identityBasedMeasure d` as a real number. -/
theorem identityBasedMeasure_real_prefix_singleton {K : ℕ} (d : Fin K → ℕ)
    (hd : ∃ j : Fin K, 0 < d j) (t : ℕ) (w : Fin t → Fin K × Bool) :
    (identityBasedMeasure d).real {y | (fun s : Fin t ↦ y s.1) = w} = idLikelihood d w := by
  rw [measureReal_def, identityBasedMeasure_prefix_singleton d hd t w,
    ENNReal.toReal_ofReal (idLikelihood_nonneg d w)]

/-- Normalization: the observation likelihoods of length `t` sum to `1`. -/
theorem sum_idLikelihood_eq_one {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j)
    (t : ℕ) : ∑ w : Fin t → Fin K × Bool, idLikelihood d w = 1 := by
  classical
  have hprob := isProbabilityMeasure_identityBasedMeasure d hd
  have hmeas : Measurable (fun (y : ℕ → Fin K × Bool) (s : Fin t) ↦ y s.1) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply s.1
  let ν : Measure (Fin t → Fin K × Bool) :=
    (identityBasedMeasure d).map (fun y (s : Fin t) ↦ y s.1)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob
  have hsum : ∑ w : Fin t → Fin K × Bool, ν.real {w} = 1 := by
    have hs := sum_measureReal_singleton (μ := ν)
      (s := (Finset.univ : Finset (Fin t → Fin K × Bool)))
    rw [Finset.coe_univ, measureReal_def, measure_univ, ENNReal.toReal_one] at hs
    rw [← hs]
  rw [← hsum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [measureReal_def, Measure.map_apply hmeas (measurableSet_singleton w)]
  exact (identityBasedMeasure_real_prefix_singleton d hd t w).symm

end CylinderLaw

/-! ### Distinct-count Markov kernel and path law -/

section MarkovChain

/-- One-step transition kernel on distinct-count state vectors `S(t) : Fin K → ℕ`. For feasible
states (`∀ j, s j ≤ d j`) and nonempty populations (`0 < ∑ i, d i`), `q_D(s, s) = (∑ j, s j) / N`
and `q_D(s, s + e_j) = (d_j - s_j) / N`; elsewhere it stays at `s`. -/
noncomputable def idMarkovKernel {K : ℕ} (d : Fin K → ℕ) : Kernel (Fin K → ℕ) (Fin K → ℕ) :=
  Kernel.ofFunOfCountable fun s ↦
    if (∀ j : Fin K, s j ≤ d j) ∧ 0 < ∑ i : Fin K, d i then
      (((∑ j : Fin K, s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)) • Measure.dirac s +
        ∑ j : Fin K,
          (((d j - s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)) •
            Measure.dirac (s + Pi.single j 1)
    else
      Measure.dirac s

theorem idMarkovKernel_apply {K : ℕ} (d s : Fin K → ℕ) :
    idMarkovKernel d s =
      if (∀ j : Fin K, s j ≤ d j) ∧ 0 < ∑ i : Fin K, d i then
        (((∑ j : Fin K, s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)) • Measure.dirac s +
          ∑ j : Fin K,
            (((d j - s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)) •
              Measure.dirac (s + Pi.single j 1)
      else
        Measure.dirac s := rfl

noncomputable instance instIsMarkovKernel_idMarkovKernel {K : ℕ} (d : Fin K → ℕ) :
    IsMarkovKernel (idMarkovKernel d) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  rw [idMarkovKernel_apply]
  split_ifs with h
  · obtain ⟨hs, hN⟩ := h
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, _root_.sum_apply, ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, ← mul_add, ← Nat.cast_sum, ← Nat.cast_add, ← Finset.sum_add_distrib]
    have hsum : (∑ j : Fin K, (s j + (d j - s j))) = ∑ i : Fin K, d i :=
      Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_of_le (hs j)
    rw [hsum, ← ENNReal.div_eq_inv_mul]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top _)
  · simp

private lemma ne_add_single {K : ℕ} (s : Fin K → ℕ) (j : Fin K) :
    s ≠ s + Pi.single j 1 := by
  intro heq
  have hval := congrFun heq j
  simp only [Pi.add_apply, Pi.single_eq_same] at hval
  omega

private lemma add_single_inj {K : ℕ} (s : Fin K → ℕ) {j₁ j₂ : Fin K}
    (heq : s + Pi.single j₁ 1 = s + Pi.single j₂ 1) : j₁ = j₂ := by
  have hval := congrFun heq j₁
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_apply] at hval
  by_contra hne
  simp [hne] at hval

private lemma idMarkovKernel_apply_of_feasible {K : ℕ} (d : Fin K → ℕ)
    (hd : ∃ j : Fin K, 0 < d j) {s : Fin K → ℕ} (hs : ∀ j : Fin K, s j ≤ d j) :
    idMarkovKernel d s =
      (((∑ j : Fin K, s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)) • Measure.dirac s +
        ∑ j : Fin K,
          (((d j - s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)) •
            Measure.dirac (s + Pi.single j 1) := by
  obtain ⟨j₀, hj₀⟩ := hd
  have hN : 0 < ∑ i : Fin K, d i :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
  rw [idMarkovKernel_apply]
  split_ifs with hcond
  · rfl
  · exact absurd ⟨hs, hN⟩ hcond

/-- Self-transition weight `q_D(s, s) = (∑ j, s_j) / N` of `idMarkovKernel`. -/
theorem idMarkovKernel_apply_self {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j)
    {s : Fin K → ℕ} (hs : ∀ j : Fin K, s j ≤ d j) :
    idMarkovKernel d s {s} =
      ((∑ j : Fin K, s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞) := by
  rw [idMarkovKernel_apply_of_feasible d hd hs]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton s), mul_one, _root_.sum_apply]
  have hzero : ∀ j ∈ Finset.univ,
      (((d j - s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)) *
        Measure.dirac (s + Pi.single j 1) {s} = 0 := fun j _ ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton s),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (ne_add_single s j).symm), mul_zero]
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- Increment transition weight `q_D(s, s + e_j) = (d_j - s_j) / N` of `idMarkovKernel`. -/
theorem idMarkovKernel_apply_single {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j)
    {s : Fin K → ℕ} (hs : ∀ j : Fin K, s j ≤ d j) (j : Fin K) :
    idMarkovKernel d s {s + Pi.single j 1} =
      ((d j - s j : ℕ) : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞) := by
  rw [idMarkovKernel_apply_of_feasible d hd hs]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    _root_.sum_apply]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (ne_add_single s j)),
    mul_zero, zero_add, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hneq : s + Pi.single j 1 ≠ s + Pi.single i 1 := fun h ↦ hij (add_single_inj s h).symm
    simp [hneq]
  · simp

/-- Vanishing of `idMarkovKernel` off `s` and `{s + e_j}`. -/
theorem idMarkovKernel_apply_of_ne {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j)
    {s s' : Fin K → ℕ} (hs : ∀ j : Fin K, s j ≤ d j) (hs' : s' ≠ s)
    (hsingle : ∀ j : Fin K, s' ≠ s + Pi.single j 1) :
    idMarkovKernel d s {s'} = 0 := by
  rw [idMarkovKernel_apply_of_feasible d hd hs]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    _root_.sum_apply]
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hs'.symm), mul_zero, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (hsingle j).symm), mul_zero]

/-- Real-valued self-transition probability `q_D(s, s) = (∑ j, s_j) / N`. -/
theorem idMarkovKernel_real_apply_self {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j)
    {s : Fin K → ℕ} (hs : ∀ j : Fin K, s j ≤ d j) :
    (idMarkovKernel d s).real {s} = (∑ j : Fin K, s j : ℝ) / (∑ i : Fin K, d i : ℝ) := by
  rw [measureReal_def, idMarkovKernel_apply_self d hd hs, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sum, Nat.cast_sum]

/-- Real-valued increment transition probability `q_D(s, s + e_j) = (d_j - s_j) / N`. -/
theorem idMarkovKernel_real_apply_single {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j)
    {s : Fin K → ℕ} (hs : ∀ j : Fin K, s j ≤ d j) (j : Fin K) :
    (idMarkovKernel d s).real {s + Pi.single j 1} =
      ((d j - s j : ℕ) : ℝ) / (∑ i : Fin K, d i : ℝ) := by
  rw [measureReal_def, idMarkovKernel_apply_single d hd hs j, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_sum]

private def prefixDistinctPath {K t : ℕ} (w : Fin t → Fin K × Bool) (i : Fin (t + 1))
    (j : Fin K) : ℕ :=
  (Finset.univ.filter (fun r : Fin t ↦ r.1 < i.1 ∧ w r = (j, true))).card

private lemma prefixDistinctPath_last {K t : ℕ} (w : Fin t → Fin K × Bool) (j : Fin K) :
    prefixDistinctPath w (Fin.last t) j = prefixDistinctTotal w j := by
  simp [prefixDistinctPath, prefixDistinctTotal]

private lemma distinctCountAt_eq_prefixDistinctPath {K n : ℕ} (y : ℕ → Fin K × Bool)
    (i : Fin (n + 1)) (j : Fin K) :
    distinctCountAt j i.1 y = prefixDistinctPath (fun r : Fin n ↦ y r.1) i j := by
  rw [distinctCountAt_def, prefixDistinctPath]
  refine Finset.card_bij (fun s hs ↦ ⟨s, by
      have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
      exact lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hs).1) hi⟩)
    (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun r hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hs ⊢
    exact hs
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr.1, hr.2⟩, rfl⟩

private def stepState {K : ℕ} (s : Fin K → ℕ) (a : Fin K × Bool) : Fin K → ℕ :=
  if a.2 then s + Pi.single a.1 1 else s

private lemma distinctCountAt_succ_eq_stepState {K n : ℕ} (y : ℕ → Fin K × Bool) :
    (fun j : Fin K ↦ distinctCountAt j (n + 1) y) =
      stepState (fun j : Fin K ↦ distinctCountAt j n y) (y n) := by
  ext j
  rw [distinctCountAt_succ, stepState]
  cases ha : (y n).2
  · have hne : y n ≠ (j, true) := by
      intro heq
      have : (y n).2 = true := congrArg Prod.snd heq
      rw [ha] at this
      contradiction
    simp [hne]
  · simp only [↓reduceIte, Pi.add_apply, Pi.single_apply]
    have hyn : y n = ((y n).1, true) := Prod.ext rfl ha
    rw [hyn]
    by_cases hj : j = (y n).1 <;> simp [hj, eq_comm]

private lemma sum_stepState_eq_idMarkovKernel {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j)
    {s : Fin K → ℕ} (hs : ∀ j : Fin K, s j ≤ d j) (z : Fin K → ℕ) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin K × Bool ↦ stepState s a = z),
        (((if a.2 then d a.1 - s a.1 else s a.1 : ℕ) : ℝ≥0∞) /
          ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞))) =
      idMarkovKernel d s {z} := by
  classical
  rcases eq_or_ne z s with rfl | hzs
  · have hfilt :
        Finset.univ.filter (fun a : Fin K × Bool ↦ stepState z a = z) =
          Finset.univ.filter (fun a : Fin K × Bool ↦ a.2 = false) := by
      ext ⟨j, b⟩
      cases b <;> simp [stepState]
    rw [hfilt, idMarkovKernel_apply_self d hd hs]
    have hsum :
        (∑ a ∈ Finset.univ.filter (fun a : Fin K × Bool ↦ a.2 = false),
          (((if a.2 then d a.1 - z a.1 else z a.1 : ℕ) : ℝ≥0∞) /
            ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞))) =
          ∑ j : Fin K, ((z j : ℝ≥0∞) / ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)) := by
      refine Finset.sum_bij (fun a _ ↦ a.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ ha₁ a₂ ha₂ heq
        have hb₁ : a₁.2 = false := (Finset.mem_filter.mp ha₁).2
        have hb₂ : a₂.2 = false := (Finset.mem_filter.mp ha₂).2
        exact Prod.ext heq (hb₁.trans hb₂.symm)
      · intro j _
        exact ⟨(j, false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro a ha
        have hb : a.2 = false := (Finset.mem_filter.mp ha).2
        simp [hb]
    rw [hsum]
    simp only [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, ← Nat.cast_sum]
  · by_cases hz_single : ∃ j : Fin K, z = s + Pi.single j 1
    · obtain ⟨j₀, rfl⟩ := hz_single
      have hfilt :
          Finset.univ.filter (fun a : Fin K × Bool ↦ stepState s a = s + Pi.single j₀ 1) =
            {(j₀, true)} := by
        ext ⟨j, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        dsimp only [stepState]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, and_false, iff_false]
          exact ne_add_single s j₀
        · simp only [↓reduceIte, and_true]
          exact ⟨fun h ↦ add_single_inj s h, fun h ↦ by rw [h]⟩
      rw [hfilt, Finset.sum_singleton, idMarkovKernel_apply_single d hd hs j₀]
      simp
    · push Not at hz_single
      have hfilt :
          Finset.univ.filter (fun a : Fin K × Bool ↦ stepState s a = z) = ∅ := by
        ext ⟨j, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        dsimp only [stepState]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hzs.symm
        · simp only [↓reduceIte]
          exact (hz_single j).symm
      rw [hfilt, Finset.sum_empty, idMarkovKernel_apply_of_ne d hd hs hzs hz_single]

private lemma measurable_distinctState (K : ℕ) :
    Measurable (fun (y : ℕ → Fin K × Bool) (t : ℕ) (j : Fin K) ↦ distinctCountAt j t y) := by
  refine Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦ ?_
  exact (measurable_distinctCountAt j t).mono ((idFiltration K).le t) le_rfl

private lemma compProd_comap_last_singleton {K n : ℕ} (d : Fin K → ℕ)
    (ν : Measure (Fin (n + 1) → Fin K → ℕ))
    (v : Fin (n + 1) → Fin K → ℕ) (z : Fin K → ℕ) :
    (ν ⊗ₘ (idMarkovKernel d).comap (fun w : Fin (n + 1) → Fin K → ℕ ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))) {(v, z)} =
      ν {v} * idMarkovKernel d (v (Fin.last n)) {z} := by
  rw [Measure.compProd_apply (measurableSet_singleton (v, z))]
  have hsec : ∀ u : Fin (n + 1) → Fin K → ℕ,
      ((idMarkovKernel d).comap (fun w ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) u (Prod.mk u ⁻¹' {(v, z)}) =
        Set.indicator {v} (fun _ ↦ idMarkovKernel d (v (Fin.last n)) {z}) u := by
    intro u
    by_cases huv : u = v
    · subst huv
      have hfib : Prod.mk u ⁻¹' {(u, z)} = {z} := by ext c; simp
      rw [hfib, Kernel.comap_apply, Set.indicator_of_mem (Set.mem_singleton u)]
    · have hfib : Prod.mk u ⁻¹' {(v, z)} = ∅ := by ext c; simp [huv]
      rw [hfib, measure_empty, Set.indicator_of_notMem (by simp [huv])]
  rw [lintegral_congr hsec, lintegral_indicator (measurableSet_singleton v), setLIntegral_const,
    mul_comm]

private lemma distinctState_prefix_singleton {K n : ℕ} (d : Fin K → ℕ)
    (v : Fin (n + 1) → Fin K → ℕ) :
    ((identityBasedMeasure d).map (fun y t j ↦ distinctCountAt j t y)).map
        (fun x (i : Fin (n + 1)) ↦ x i.1) {v} =
      ∑ w₀ ∈ Finset.univ.filter (fun w₀ : Fin n → Fin K × Bool ↦ prefixDistinctPath w₀ = v),
        (identityBasedMeasure d) {y | (fun r : Fin n ↦ y r.1) = w₀} := by
  classical
  have hmeas_state := measurable_distinctState K
  have hmeas_pref : Measurable (fun (x : ℕ → Fin K → ℕ) (i : Fin (n + 1)) ↦ x i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmeas_y_pref : Measurable (fun (y : ℕ → Fin K × Bool) (r : Fin n) ↦ y r.1) :=
    Measurable.of_eval fun r ↦ measurable_pi_apply r.1
  rw [Measure.map_apply hmeas_pref (measurableSet_singleton v),
    Measure.map_apply hmeas_state (hmeas_pref (measurableSet_singleton v))]
  have hset :
      (fun y t j ↦ distinctCountAt j t y) ⁻¹'
          ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' {v}) =
        ⋃ w₀ ∈ Finset.univ.filter (fun w₀ : Fin n → Fin K × Bool ↦ prefixDistinctPath w₀ = v),
          {y : ℕ → Fin K × Bool | (fun r : Fin n ↦ y r.1) = w₀} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hpath :
        (fun (i : Fin (n + 1)) (j : Fin K) ↦ distinctCountAt j i.1 y) =
          prefixDistinctPath (fun r : Fin n ↦ y r.1) := by
      ext i j
      exact distinctCountAt_eq_prefixDistinctPath y i j
    exact ⟨fun hv ↦ ⟨fun r : Fin n ↦ y r.1, hpath.symm.trans hv, rfl⟩,
      fun ⟨_, hw₀, hy⟩ ↦ by rw [hpath, hy, hw₀]⟩
  rw [hset, measure_biUnion_finset]
  · intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hne (hy₁.symm.trans hy₂)
  · exact fun w₀ _ ↦ hmeas_y_pref (measurableSet_singleton w₀)

private lemma distinctState_pair_singleton {K n : ℕ} (d : Fin K → ℕ)
    (v : Fin (n + 1) → Fin K → ℕ) (z : Fin K → ℕ) :
    ((identityBasedMeasure d).map (fun y t j ↦ distinctCountAt j t y)).map
        (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) {(v, z)} =
      ∑ w₀ ∈ Finset.univ.filter (fun w₀ : Fin n → Fin K × Bool ↦ prefixDistinctPath w₀ = v),
        ∑ a ∈ Finset.univ.filter (fun a : Fin K × Bool ↦ stepState (v (Fin.last n)) a = z),
          (identityBasedMeasure d) {y | (fun r : Fin (n + 1) ↦ y r.1) = Fin.snoc w₀ a} := by
  classical
  have hmeas_state := measurable_distinctState K
  have hmeas_pref : Measurable (fun (x : ℕ → Fin K → ℕ) (i : Fin (n + 1)) ↦ x i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmeas_pair :
      Measurable (fun x : ℕ → Fin K → ℕ ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) :=
    hmeas_pref.prodMk (measurable_pi_apply (n + 1))
  have hmeas_y_succ : Measurable (fun (y : ℕ → Fin K × Bool) (r : Fin (n + 1)) ↦ y r.1) :=
    Measurable.of_eval fun r ↦ measurable_pi_apply r.1
  let P := Finset.univ.filter (fun w₀ : Fin n → Fin K × Bool ↦ prefixDistinctPath w₀ = v)
  let A := Finset.univ.filter (fun a : Fin K × Bool ↦ stepState (v (Fin.last n)) a = z)
  rw [Measure.map_apply hmeas_pair (measurableSet_singleton (v, z)),
    Measure.map_apply hmeas_state (hmeas_pair (measurableSet_singleton (v, z)))]
  have hset :
      (fun y t j ↦ distinctCountAt j t y) ⁻¹'
          ((fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) ⁻¹' {(v, z)}) =
        ⋃ p ∈ P ×ˢ A,
          {y : ℕ → Fin K × Bool | (fun r : Fin (n + 1) ↦ y r.1) = Fin.snoc p.1 p.2} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_iUnion,
      Set.mem_ofPred_eq, P, A]
    have hpath :
        (fun (i : Fin (n + 1)) (j : Fin K) ↦ distinctCountAt j i.1 y) =
          prefixDistinctPath (fun r : Fin n ↦ y r.1) := by
      ext i j
      exact distinctCountAt_eq_prefixDistinctPath y i j
    constructor
    · rintro ⟨hv, hz⟩
      refine ⟨(fun r : Fin n ↦ y r.1, y n), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hpath.symm.trans hv⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · have hv_last : (fun j : Fin K ↦ distinctCountAt j n y) = v (Fin.last n) := by
          simpa using congrFun hv (Fin.last n)
        rw [← hv_last, ← distinctCountAt_succ_eq_stepState]
        exact hz
      · funext r
        refine Fin.lastCases ?_ (fun s ↦ ?_) r <;> simp
    · rintro ⟨⟨w₀, a⟩, hpa, hy⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hpa
      have hy_init : (fun r : Fin n ↦ y r.1) = w₀ := by
        funext r
        simpa using congrFun hy r.castSucc
      have hy_last : y n = a := by
        simpa using congrFun hy (Fin.last n)
      have hv : (fun (i : Fin (n + 1)) (j : Fin K) ↦ distinctCountAt j i.1 y) = v := by
        rw [hpath, hy_init, hpa.1.2]
      refine ⟨hv, ?_⟩
      have hv_last : (fun j : Fin K ↦ distinctCountAt j n y) = v (Fin.last n) := by
        simpa using congrFun hv (Fin.last n)
      rw [distinctCountAt_succ_eq_stepState, hv_last, hy_last, hpa.2.2]
  rw [hset, measure_biUnion_finset, Finset.sum_product]
  · intro ⟨w₁, a₁⟩ _ ⟨w₂, a₂⟩ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have heq := Fin.snoc_inj.mp (hy₁.symm.trans hy₂)
    exact hne (Prod.ext heq.1 heq.2)
  · intro p _
    exact hmeas_y_succ (measurableSet_singleton (Fin.snoc p.1 p.2))

/-- Under `identityBasedMeasure d`, the distinct-count process `(S_j(t))_{t ≥ 0}` has the
homogeneous Markov chain path law `markovChainLaw (Measure.dirac 0) (idMarkovKernel d)`. -/
theorem identityBasedMeasure_map_distinctState_eq_markovChainLaw {K : ℕ} (d : Fin K → ℕ)
    (hd : ∃ j : Fin K, 0 < d j) :
    (identityBasedMeasure d).map (fun y t j ↦ distinctCountAt j t y) =
      TauCeti.Probability.markovChainLaw (Measure.dirac 0) (idMarkovKernel d) := by
  classical
  have hprob : IsProbabilityMeasure (identityBasedMeasure d) :=
    isProbabilityMeasure_identityBasedMeasure d hd
  have hmeas_state := measurable_distinctState K
  let μ : Measure (ℕ → (Fin K → ℕ)) :=
    (identityBasedMeasure d).map (fun y t j ↦ distinctCountAt j t y)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_state.aemeasurable).mpr hprob
  have h₀ : μ.map (fun x ↦ x 0) = Measure.dirac 0 := by
    rw [Measure.map_map (measurable_pi_apply 0) hmeas_state, Function.comp_def]
    have hfun : (fun y : ℕ → Fin K × Bool ↦ (fun j : Fin K ↦ distinctCountAt j 0 y)) =
        fun _ ↦ 0 := by
      ext y j
      simp [distinctCountAt_zero]
    rw [hfun, Measure.map_const, measure_univ, one_smul]
  refine Measure.eq_markovChainLaw (Measure.dirac 0) (idMarkovKernel d) h₀ fun n ↦ ?_
  refine Measure.ext_of_singleton fun ⟨v, z⟩ ↦ ?_
  rw [compProd_comap_last_singleton d (μ.map fun x (i : Fin (n + 1)) ↦ x i.1) v z,
    distinctState_prefix_singleton d v, distinctState_pair_singleton d v z]
  set N : ℝ≥0∞ := ((∑ i : Fin K, d i : ℕ) : ℝ≥0∞)
  have hNtop : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hNpow_top : N ^ n ≠ ⊤ := ENNReal.pow_ne_top hNtop
  have hstep_term :
      ∀ w₀ ∈ Finset.univ.filter (fun w₀ : Fin n → Fin K × Bool ↦ prefixDistinctPath w₀ = v),
        (∑ a ∈ Finset.univ.filter (fun a : Fin K × Bool ↦ stepState (v (Fin.last n)) a = z),
            (identityBasedMeasure d) {y | (fun r : Fin (n + 1) ↦ y r.1) = Fin.snoc w₀ a}) =
          (identityBasedMeasure d) {y | (fun r : Fin n ↦ y r.1) = w₀} *
            idMarkovKernel d (v (Fin.last n)) {z} := by
    intro w₀ hw₀
    have hw₀_path : prefixDistinctPath w₀ = v := (Finset.mem_filter.mp hw₀).2
    have hw₀_last : (fun j : Fin K ↦ prefixDistinctTotal w₀ j) = v (Fin.last n) := by
      ext j
      rw [← prefixDistinctPath_last, hw₀_path]
    by_cases hs : ∀ j : Fin K, v (Fin.last n) j ≤ d j
    · have hterm : ∀ a ∈ Finset.univ.filter
            (fun a : Fin K × Bool ↦ stepState (v (Fin.last n)) a = z),
          (identityBasedMeasure d) {y | (fun r : Fin (n + 1) ↦ y r.1) = Fin.snoc w₀ a} =
            (identityBasedMeasure d) {y | (fun r : Fin n ↦ y r.1) = w₀} *
              (((if a.2 then d a.1 - v (Fin.last n) a.1
                else v (Fin.last n) a.1 : ℕ) : ℝ≥0∞) / N) := by
        intro a _
        rw [identityBasedMeasure_prefix_singleton_nat d hd (n + 1) (Fin.snoc w₀ a),
          identityBasedMeasure_prefix_singleton_nat d hd n w₀, natLikelihoodNum_init,
          Fin.init_snoc, Fin.snoc_last]
        have htot : prefixDistinctTotal w₀ a.1 = v (Fin.last n) a.1 := congrFun hw₀_last a.1
        rw [htot, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, pow_succ, ENNReal.mul_inv (Or.inr hNtop) (Or.inl hNpow_top)]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_stepState_eq_idMarkovKernel d hd hs z]
    · push Not at hs
      obtain ⟨j₀, hj₀⟩ := hs
      have htot_lt : d j₀ < prefixDistinctTotal w₀ j₀ := by
        simpa [congrFun hw₀_last j₀] using hj₀
      have hw₀_zero : (identityBasedMeasure d) {y | (fun r : Fin n ↦ y r.1) = w₀} = 0 := by
        rw [identityBasedMeasure_prefix_singleton_nat d hd n w₀,
          natLikelihoodNum_eq_zero_of_lt ⟨j₀, htot_lt⟩, Nat.cast_zero, ENNReal.zero_div]
      rw [hw₀_zero, zero_mul]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [identityBasedMeasure_prefix_singleton_nat d hd (n + 1) (Fin.snoc w₀ a),
        natLikelihoodNum_init, Fin.init_snoc, natLikelihoodNum_eq_zero_of_lt ⟨j₀, htot_lt⟩,
        zero_mul, Nat.cast_zero, ENNReal.zero_div]
  rw [Finset.sum_congr rfl hstep_term, ← Finset.sum_mul]

/-- The distinct-count process `(S_j(t))_{t ≥ 0}` under `identityBasedMeasure d` has law
`markovChainLaw (Measure.dirac 0) (idMarkovKernel d)`. -/
theorem hasLaw_distinctState_markovChainLaw {K : ℕ} (d : Fin K → ℕ)
    (hd : ∃ j : Fin K, 0 < d j) :
    HasLaw (fun (y : ℕ → Fin K × Bool) (t : ℕ) (j : Fin K) ↦ distinctCountAt j t y)
      (TauCeti.Probability.markovChainLaw (Measure.dirac 0) (idMarkovKernel d))
      (identityBasedMeasure d) :=
  ⟨(measurable_distinctState K).aemeasurable,
    identityBasedMeasure_map_distinctState_eq_markovChainLaw d hd⟩

end MarkovChain

end Papers.arxiv_2309_12687
