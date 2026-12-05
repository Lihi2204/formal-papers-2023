module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Multinomial Word Counting and Hoeffding–Cramér Tail Inequalities

This module formalizes two probabilistic and combinatorial ingredients from Michel Dekking,
Károly Simon, Balázs Székely, and Nóra Szekeres, *The interior of randomly perturbed self-similar
sets on the line* (`arXiv:2305.00246`):

1. **Multinomial word counting and the Farkas–Peres–Shmerkin lower bound**: the finite set
   `Papers.arxiv_2305_00246.multinomialWordSet k counts` of length-`k` words over `Fin m` with
   prescribed letter multiplicities `counts : Fin m → ℕ`, its exact cardinality
   `Nat.multinomial Finset.univ counts` (`Papers.arxiv_2305_00246.card_multinomialWordSet`),
   and the existence of a constant `C > 0` (depending only on `m` and positive weights `p` summing
   to `1`) such that for every `k ≥ 1` there exist counts summing to `k` whose word-set
   cardinality is at least `C * k ^ (-m / 2) * ∏ i, (p i) ^ (-(counts i : ℤ))`
   (`Papers.arxiv_2305_00246.exists_multinomial_ge_farkas_peres_shmerkin`).
2. **Hoeffding's inequality and the Cramér-type lower tail bound**: one-sided Hoeffding tail bounds
   for sums of independent almost-surely bounded real random variables
   (`Papers.arxiv_2305_00246.hoeffding_inequality`,
   `Papers.arxiv_2305_00246.hoeffding_inequality_gt`),
   the exponential decay rate `Papers.arxiv_2305_00246.cramerTau L r = exp (-32 / (L ^ r) ^ 2)`,
   the lower-tail bound for sums of independent `[0, L ^ r]`-valued random variables with
   expectation strictly greater than `6` (`Papers.arxiv_2305_00246.cramer_tail_bound_le`,
   `Papers.arxiv_2305_00246.cramer_tail_bound`), and a Fubini/product-measure conditioned version
   (`Papers.arxiv_2305_00246.cramer_tail_bound_prod`).

## Main declarations

- `Papers.arxiv_2305_00246.multinomialWordSet`,
  `Papers.arxiv_2305_00246.card_multinomialWordSet`,
  `Papers.arxiv_2305_00246.exists_multinomial_ge_farkas_peres_shmerkin`:
  multinomial word sets, exact multinomial cardinality, and the Farkas–Peres–Shmerkin lower bound.
- `Papers.arxiv_2305_00246.hoeffding_inequality`,
  `Papers.arxiv_2305_00246.hoeffding_inequality_gt`:
  one-sided Hoeffding inequalities for sums of independent bounded random variables.
- `Papers.arxiv_2305_00246.cramerTau`, `Papers.arxiv_2305_00246.cramerTau_pos`,
  `Papers.arxiv_2305_00246.cramerTau_lt_one`,
  `Papers.arxiv_2305_00246.cramer_tail_bound_le`,
  `Papers.arxiv_2305_00246.cramer_tail_bound`,
  `Papers.arxiv_2305_00246.cramer_tail_bound_prod`:
  Cramér-type exponential lower-tail bounds and their product-measure conditioned form.

## Source correspondence

- `RIFS-april28-ArXiv.tex` (`arXiv:2305.00246`):
  - Appendix:
    `multinomialWordSet`, `card_multinomialWordSet`,
    `exists_multinomial_ge_farkas_peres_shmerkin`.
  - Section 7 (Hoeffding's lemma and `\label{lem:Cramer}`):
    `hoeffding_inequality`, `hoeffding_inequality_gt`, `cramerTau`, `cramer_tail_bound_le`,
    `cramer_tail_bound`, `cramer_tail_bound_prod`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Nat NNReal ProbabilityTheory

namespace Papers.arxiv_2305_00246

/-! ### 1. Multinomial Word Sets and the Farkas–Peres–Shmerkin Lower Bound -/

section Multinomial

/-- The finite set of length-`k` words over `Fin m` in which each letter `l : Fin m` occurs
exactly `counts l` times. -/
def multinomialWordSet {m : ℕ} (k : ℕ) (counts : Fin m → ℕ) : Finset (Fin k → Fin m) :=
  Finset.univ.filter fun w ↦ ∀ l : Fin m, (Finset.univ.filter fun j ↦ w j = l).card = counts l

@[simp]
lemma mem_multinomialWordSet {m k : ℕ} {counts : Fin m → ℕ} {w : Fin k → Fin m} :
    w ∈ multinomialWordSet k counts ↔
      ∀ l : Fin m, (Finset.univ.filter fun j ↦ w j = l).card = counts l := by
  simp [multinomialWordSet]

private lemma card_multinomialWordSet_eq_aux :
    ∀ (m k : ℕ) (counts : Fin m → ℕ), ∑ l, counts l = k →
      (multinomialWordSet k counts).card = Nat.multinomial Finset.univ counts
  | 0, k, counts, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    subst hsum
    have h : multinomialWordSet 0 counts = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun _ ↦ mem_multinomialWordSet.mpr fun l ↦ l.elim0
    rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      Finset.univ_eq_empty, Nat.multinomial_empty]
  | m + 1, k, counts, hsum => by
    let last : Fin (m + 1) := Fin.last m
    let cLast : ℕ := counts last
    let counts' : Fin m → ℕ := fun l ↦ counts l.castSucc
    let k' : ℕ := ∑ l : Fin m, counts' l
    have hk' : k' + cLast = k := by
      simpa [Fin.sum_univ_castSucc, counts', cLast, last, k'] using hsum
    let P : Finset (Finset (Fin k)) := Finset.powersetCard cLast Finset.univ
    have hcard_compl : ∀ A ∈ P, Aᶜ.card = k' := fun A hA ↦ by
      have hAc : A.card = cLast := (Finset.mem_powersetCard.mp hA).2
      rw [Finset.card_compl, Fintype.card_fin, hAc]
      omega
    let emb (A : {A // A ∈ P}) : (Fin k' → Fin m) ↪ (Fin k → Fin (m + 1)) :=
      let e := A.1ᶜ.orderIsoOfFin (hcard_compl A.1 A.2)
      ⟨fun w' j ↦
        if hj : j ∈ A.1 then last
        else (w' (e.symm ⟨j, Finset.mem_compl.mpr hj⟩)).castSucc,
      by
        intro w₁ w₂ h
        funext i
        have hi := congr_fun h (e i).1
        have hmem : (e i).1 ∉ A.1 := Finset.mem_compl.mp (e i).2
        simp only [hmem, ↓reduceDIte, Fin.castSucc_inj] at hi
        simpa using hi⟩
    have hpart : multinomialWordSet k counts =
        P.attach.biUnion fun A ↦ (multinomialWordSet k' counts').map (emb A) := by
      ext w
      simp only [mem_multinomialWordSet, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_map, Subtype.exists]
      constructor
      · intro hw
        let A : Finset (Fin k) := Finset.univ.filter fun j ↦ w j = last
        have hA_mem : A ∈ P :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hw last⟩
        let e := Aᶜ.orderIsoOfFin (hcard_compl A hA_mem)
        let w' : Fin k' → Fin m := fun i ↦
          (w (e i).1).castPred fun hlast ↦ by
            have hnot : (e i).1 ∉ A := Finset.mem_compl.mp (e i).2
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩)
        refine ⟨A, hA_mem, w', ?_, ?_⟩
        · intro l
          have hbij :
              (Finset.univ.filter fun i : Fin k' ↦ w' i = l).card =
                (Finset.univ.filter fun j : Fin k ↦ w j = l.castSucc).card := by
            refine Finset.card_bij (fun i _ ↦ (e i).1) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hnot : w (e i).1 ≠ last := fun hlast ↦
                (Finset.mem_compl.mp (e i).2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩)
              simpa [w', Fin.castSucc_castPred _ hnot] using congrArg Fin.castSucc hi
            · intro i₁ _ i₂ _ h
              exact e.injective (Subtype.ext h)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hjA : j ∉ A := by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hj]
                exact Fin.castSucc_ne_last l
              refine ⟨e.symm ⟨j, Finset.mem_compl.mpr hjA⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w',
                  OrderIso.apply_symm_apply]
                exact Fin.castSucc_injective m (by rw [Fin.castSucc_castPred, hj])
              · simp
          rw [hbij, hw l.castSucc]
        · funext j
          change (if hj : j ∈ A then last
            else (w' (e.symm ⟨j, Finset.mem_compl.mpr hj⟩)).castSucc) = w j
          by_cases hj : j ∈ A
          · simp only [hj, ↓reduceDIte]
            exact (Finset.mem_filter.mp hj).2.symm
          · simp only [hj, ↓reduceDIte]
            have hnot : w j ≠ last := fun hlast ↦
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩)
            simp [w', Fin.castSucc_castPred _ hnot]
      · rintro ⟨A, hA_mem, w', hw', rfl⟩ l
        let e := Aᶜ.orderIsoOfFin (hcard_compl A hA_mem)
        refine Fin.lastCases ?_ ?_ l
        · have hfilt : (Finset.univ.filter fun j ↦ emb ⟨A, hA_mem⟩ w' j = last) = A := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change (if hj : j ∈ A then last
              else (w' (e.symm ⟨j, Finset.mem_compl.mpr hj⟩)).castSucc) = last ↔ j ∈ A
            by_cases hj : j ∈ A
            · simp [hj]
            · simp only [hj, ↓reduceDIte, iff_false]
              exact Fin.castSucc_ne_last _
          rw [hfilt]
          exact (Finset.mem_powersetCard.mp hA_mem).2
        · intro l'
          have hbij :
              (Finset.univ.filter fun j ↦ emb ⟨A, hA_mem⟩ w' j = l'.castSucc).card =
                (Finset.univ.filter fun i : Fin k' ↦ w' i = l').card := by
            refine Finset.card_bij
              (fun j hj ↦ e.symm ⟨j, Finset.mem_compl.mpr fun hjA ↦ by
                have h := (Finset.mem_filter.mp hj).2
                change (if hj' : j ∈ A then last
                  else (w' (e.symm ⟨j, Finset.mem_compl.mpr hj'⟩)).castSucc) = l'.castSucc at h
                simp only [hjA, ↓reduceDIte] at h
                exact Fin.castSucc_ne_last l' h.symm⟩) ?_ ?_ ?_
            · intro j hj
              have h := (Finset.mem_filter.mp hj).2
              change (if hj' : j ∈ A then last
                else (w' (e.symm ⟨j, Finset.mem_compl.mpr hj'⟩)).castSucc) = l'.castSucc at h
              have hjA : j ∉ A := fun hjA ↦ by
                simp only [hjA, ↓reduceDIte] at h
                exact Fin.castSucc_ne_last l' h.symm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simp only [hjA, ↓reduceDIte, Fin.castSucc_inj] at h
              exact h
            · intro j₁ hj₁ j₂ hj₂ h
              exact congrArg Subtype.val (e.symm.injective h)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hnot : (e i).1 ∉ A := Finset.mem_compl.mp (e i).2
              refine ⟨(e i).1, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                change (if hj' : (e i).1 ∈ A then last
                  else (w' (e.symm ⟨(e i).1, Finset.mem_compl.mpr hj'⟩)).castSucc) = l'.castSucc
                simp only [hnot, ↓reduceDIte, Fin.castSucc_inj]
                simpa using hi
              · simp
          rw [hbij, hw' l']
    have hdisj : Set.PairwiseDisjoint (P.attach : Set {A // A ∈ P})
        fun A ↦ (multinomialWordSet k' counts').map (emb A) := by
      intro A₁ _ A₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_map.mp hw₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_map.mp hw₂ with ⟨w₂, _, hw2⟩
      apply hne
      apply Subtype.ext
      ext j
      have hj := congr_fun hw2 j
      change (if h2 : j ∈ A₂.1 then last
        else (w₂ ((A₂.1ᶜ.orderIsoOfFin (hcard_compl A₂.1 A₂.2)).symm
          ⟨j, Finset.mem_compl.mpr h2⟩)).castSucc) =
        (if h1 : j ∈ A₁.1 then last
        else (w₁ ((A₁.1ᶜ.orderIsoOfFin (hcard_compl A₁.1 A₁.2)).symm
          ⟨j, Finset.mem_compl.mpr h1⟩)).castSucc) at hj
      constructor
      · intro hj1
        by_contra hj2
        simp only [hj1, hj2, ↓reduceDIte] at hj
        exact Fin.castSucc_ne_last _ hj
      · intro hj2
        by_contra hj1
        simp only [hj1, hj2, ↓reduceDIte] at hj
        exact Fin.castSucc_ne_last _ hj.symm
    rw [hpart, Finset.card_biUnion hdisj]
    simp_rw [Finset.card_map]
    rw [Finset.sum_const, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, card_multinomialWordSet_eq_aux m k' counts' rfl]
    have hmult_split : Nat.multinomial Finset.univ counts =
        (cLast + k').choose cLast * Nat.multinomial Finset.univ counts' := by
      have huniv : (Finset.univ : Finset (Fin (m + 1))) =
          insert last ((Finset.univ : Finset (Fin m)).map
            ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [last]
        · intro i
          simp [last, Fin.castSucc_ne_last]
      have hnot : last ∉ (Finset.univ : Finset (Fin m)).map
          ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
        simp [last, Fin.castSucc_ne_last]
      rw [huniv, Nat.multinomial_insert hnot]
      congr 1
      · simp [cLast, k', counts', Finset.sum_map]
      · simp only [Nat.multinomial, Finset.sum_map, Finset.prod_map]
        rfl
    rw [hmult_split, add_comm cLast k', hk']

/-- The number of length-`k` words over `Fin m` with prescribed letter multiplicities `counts`
summing to `k` equals the multinomial coefficient `Nat.multinomial Finset.univ counts`. -/
theorem card_multinomialWordSet {m k : ℕ} {counts : Fin m → ℕ} (hsum : ∑ l, counts l = k) :
    (multinomialWordSet k counts).card = Nat.multinomial Finset.univ counts :=
  card_multinomialWordSet_eq_aux m k counts hsum

private lemma factorial_le_stirling_const (n : ℕ) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt (max 1 (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hanti : Stirling.stirlingSeq (r + 1) ≤ Stirling.stirlingSeq 1 :=
      Stirling.stirlingSeq'_antitone (Nat.zero_le r)
    rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
    have hden_pos : 0 < Real.sqrt (2 * (r + 1 : ℕ)) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) :=
      by positivity
    have hmul : (((r + 1)! : ℕ) : ℝ) ≤
        (Real.exp 1 / Real.sqrt 2) *
          (Real.sqrt (2 * (r + 1 : ℕ)) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) :=
      (div_le_iff₀ hden_pos).mp hanti
    have hmax : max 1 ((r + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) :=
      max_eq_right (by exact_mod_cast Nat.succ_pos r)
    have hsqrt : Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) :=
      Real.sqrt_mul (by positivity) _
    rw [hmax]
    calc (((r + 1)! : ℕ) : ℝ)
        ≤ (Real.exp 1 / Real.sqrt 2) *
            (Real.sqrt 2 * Real.sqrt ((r + 1 : ℕ) : ℝ) *
              (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) := by
            rwa [hsqrt] at hmul
      _ = Real.exp 1 * Real.sqrt ((r + 1 : ℕ) : ℝ) *
            (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by
            have h2 : Real.sqrt 2 ≠ 0 := by positivity
            field_simp [h2]

private lemma exists_rounded_counts {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) (k : ℕ) :
    ∃ counts : Fin m → ℕ, ∑ i, counts i = k ∧
      ∀ i, (counts i : ℝ) ≤ (k : ℝ) * p i + 1 ∧ (k : ℝ) * p i - 1 ≤ (counts i : ℝ) := by
  let f : Fin m → ℕ := fun i ↦ Nat.floor ((k : ℝ) * p i)
  have hf_le : ∀ i, (f i : ℝ) ≤ (k : ℝ) * p i := fun i ↦
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (hp_nonneg i))
  have hf_gt : ∀ i, (k : ℝ) * p i < (f i : ℝ) + 1 := fun i ↦
    Nat.lt_floor_add_one ((k : ℝ) * p i)
  have hsum_le : ∑ i, f i ≤ k := by
    have hcast : ((∑ i, f i : ℕ) : ℝ) ≤ (k : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ i, (f i : ℝ) ≤ ∑ i, (k : ℝ) * p i := Finset.sum_le_sum fun i _ ↦ hf_le i
        _ = (k : ℝ) * ∑ i, p i := (Finset.mul_sum ..).symm
        _ = (k : ℝ) := by rw [hp_sum, mul_one]
    exact_mod_cast hcast
  let r : ℕ := k - ∑ i, f i
  have hr_le : r ≤ m := by
    have hcast : (k : ℝ) < ((∑ i, f i : ℕ) : ℝ) + (m : ℝ) := by
      calc (k : ℝ) = (k : ℝ) * ∑ i, p i := by rw [hp_sum, mul_one]
        _ = ∑ i, (k : ℝ) * p i := Finset.mul_sum ..
        _ < ∑ i, ((f i : ℝ) + 1) := by
            have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
            exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hf_gt i
        _ = ((∑ i, f i : ℕ) : ℝ) + (m : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_sum]
    have hlt : k < ∑ i, f i + m := by exact_mod_cast hcast
    omega
  refine ⟨fun i ↦ f i + if i.1 < r then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    have hind : ∑ i : Fin m, (if i.1 < r then 1 else 0) = r := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hcard : (Finset.univ.filter fun i : Fin m ↦ i.1 < r).card = (Finset.range r).card := by
        refine Finset.card_bij (fun (i : Fin m) _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro n hn
          have hnr : n < r := Finset.mem_range.mp hn
          exact ⟨⟨n, lt_of_lt_of_le hnr hr_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnr⟩, rfl⟩
      simpa using hcard
    rw [hind]
    omega
  · intro i
    have h1 := hf_le i
    have h2 := hf_gt i
    dsimp only
    split_ifs
    · push_cast
      constructor <;> linarith
    · push_cast
      constructor <;> linarith

private lemma pow_div_le_const_of_le_add_one {n : ℕ} {x c : ℝ} (hc : 0 < c) (hcx : c ≤ x)
    (hle : (n : ℝ) ≤ x + 1) :
    ((n : ℝ) / Real.exp 1) ^ n ≤
      (x / Real.exp 1) ^ n * Real.exp (1 + c⁻¹) := by
  have hx : 0 < x := lt_of_lt_of_le hc hcx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  · have hstep : ((n : ℝ) / Real.exp 1) ^ n = (x / Real.exp 1) ^ n * ((n : ℝ) / x) ^ n := by
      rw [← mul_pow]
      congr 1
      have hxne : x ≠ 0 := hx.ne'
      field_simp [hxne]
    rw [hstep]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpos : 0 < (n : ℝ) / x := by positivity
    have hpow_pos : 0 < ((n : ℝ) / x) ^ n := pow_pos hpos n
    rw [← Real.exp_log hpow_pos, Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log ((n : ℝ) / x) ≤ (n : ℝ) / x - 1 := Real.log_le_sub_one_of_pos hpos
    have hsub : (n : ℝ) / x - 1 ≤ 1 / x := by
      rw [div_sub_one hx.ne']
      exact div_le_div_of_nonneg_right (by linarith) hx.le
    calc (n : ℝ) * Real.log ((n : ℝ) / x)
        ≤ (n : ℝ) * (1 / x) := mul_le_mul_of_nonneg_left (hlog.trans hsub) (Nat.cast_nonneg n)
      _ ≤ (x + 1) * (1 / x) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 + x⁻¹ := by
          have hxne : x ≠ 0 := hx.ne'
          field_simp [hxne]
      _ ≤ 1 + c⁻¹ := by linarith [inv_anti₀ hc hcx]

/-- **Farkas and Peres–Shmerkin multinomial lower bound**: for any `m > 0` and positive probability
vector `p : Fin m → ℝ` summing to `1`, there exists `C > 0` such that for every `k > 0` there exist
multiplicities `counts : Fin m → ℕ` summing to `k` with
`C * k ^ (-m / 2) * ∏ i, (p i) ^ (-(counts i : ℤ)) ≤ (multinomialWordSet k counts).card`. -/
theorem exists_multinomial_ge_farkas_peres_shmerkin {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∃ counts : Fin m → ℕ, ∑ i, counts i = k ∧
        C * (k : ℝ) ^ (-(m : ℝ) / 2) * (∏ i, (p i) ^ (-(counts i : ℤ))) ≤
          ((multinomialWordSet k counts).card : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp_pos i
  have hpMin_le : ∀ i : Fin m, pMin ≤ p i := fun i ↦ Finset.inf'_le p (Finset.mem_univ i)
  let B : ℝ := Real.exp 1 * Real.exp (1 + pMin⁻¹)
  have hB_pos : 0 < B := by positivity
  let C : ℝ := Real.sqrt (2 * Real.pi) / B ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun k hk ↦ ?_⟩
  obtain ⟨counts, hsum, happrox⟩ :=
    exists_rounded_counts hm p (fun i ↦ (hp_pos i).le) hp_sum k
  refine ⟨counts, hsum, ?_⟩
  rw [card_multinomialWordSet hsum]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hprod_fact_pos : 0 < ∏ i : Fin m, ((counts i)! : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod_p_pos : 0 < ∏ i : Fin m, (p i) ^ (counts i) :=
    Finset.prod_pos fun i _ ↦ pow_pos (hp_pos i) _
  have hmult_cast : ((Nat.multinomial Finset.univ counts : ℕ) : ℝ) =
      (k ! : ℝ) / ∏ i : Fin m, ((counts i)! : ℝ) := by
    have hspec : (∏ i : Fin m, ((counts i)! : ℝ)) *
        ((Nat.multinomial Finset.univ counts : ℕ) : ℝ) = (k ! : ℝ) := by
      have h := Nat.multinomial_spec Finset.univ counts
      rw [hsum] at h
      exact_mod_cast h
    exact (eq_div_iff hprod_fact_pos.ne').mpr (by linarith)
  have hprod_zpow : ∏ i : Fin m, (p i) ^ (-(counts i : ℤ)) =
      (∏ i : Fin m, (p i) ^ (counts i))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [zpow_neg, zpow_natCast]
  rw [hmult_cast, hprod_zpow]
  have hupper_i : ∀ i : Fin m,
      ((counts i)! : ℝ) ≤
        B * Real.sqrt (k : ℝ) * (((k : ℝ) / Real.exp 1) ^ (counts i) * (p i) ^ (counts i)) := by
    intro i
    have hci_le_k : (counts i : ℝ) ≤ (k : ℝ) := by
      have : counts i ≤ ∑ j : Fin m, counts j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact_mod_cast this.trans_eq hsum
    have hmax_le : max (1 : ℝ) (counts i : ℝ) ≤ (k : ℝ) := max_le hk_one hci_le_k
    have hsqrt_le : Real.sqrt (max (1 : ℝ) (counts i : ℝ)) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt hmax_le
    have hx_ge : pMin ≤ (k : ℝ) * p i := by
      calc pMin ≤ 1 * p i := by rw [one_mul]; exact hpMin_le i
        _ ≤ (k : ℝ) * p i := mul_le_mul_of_nonneg_right hk_one (hp_pos i).le
    have hst := factorial_le_stirling_const (counts i)
    have hpow := pow_div_le_const_of_le_add_one hpMin_pos hx_ge (happrox i).1
    have hprod_pow : (((k : ℝ) * p i) / Real.exp 1) ^ (counts i) =
        ((k : ℝ) / Real.exp 1) ^ (counts i) * (p i) ^ (counts i) := by
      rw [← mul_pow]
      congr 1
      ring
    calc ((counts i)! : ℝ)
        ≤ Real.exp 1 * Real.sqrt (max 1 (counts i : ℝ)) *
            ((counts i : ℝ) / Real.exp 1) ^ (counts i) := hst
      _ ≤ Real.exp 1 * Real.sqrt (k : ℝ) *
            ((((k : ℝ) * p i) / Real.exp 1) ^ (counts i) * Real.exp (1 + pMin⁻¹)) := by
            gcongr
      _ = B * Real.sqrt (k : ℝ) *
            (((k : ℝ) / Real.exp 1) ^ (counts i) * (p i) ^ (counts i)) := by
            rw [hprod_pow]
            dsimp only [B]
            ring
  have hprod_upper :
      ∏ i : Fin m, ((counts i)! : ℝ) ≤
        B ^ m * (Real.sqrt (k : ℝ)) ^ m *
          (((k : ℝ) / Real.exp 1) ^ k * ∏ i : Fin m, (p i) ^ (counts i)) := by
    calc ∏ i : Fin m, ((counts i)! : ℝ)
        ≤ ∏ i : Fin m,
            (B * Real.sqrt (k : ℝ) *
              (((k : ℝ) / Real.exp 1) ^ (counts i) * (p i) ^ (counts i))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hupper_i i
      _ = (∏ _i : Fin m, (B * Real.sqrt (k : ℝ))) *
            ((∏ i : Fin m, ((k : ℝ) / Real.exp 1) ^ (counts i)) *
              ∏ i : Fin m, (p i) ^ (counts i)) := by
          simp_rw [Finset.prod_mul_distrib]
      _ = B ^ m * (Real.sqrt (k : ℝ)) ^ m *
            (((k : ℝ) / Real.exp 1) ^ k * ∏ i : Fin m, (p i) ^ (counts i)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
            Finset.prod_pow_eq_pow_sum, hsum]
  have hlower_k :
      Real.sqrt (2 * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
    have hst := Stirling.le_factorial_stirling k
    have hsqrt_ge : Real.sqrt (2 * Real.pi) ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := by
      apply Real.sqrt_le_sqrt
      calc 2 * Real.pi = 2 * Real.pi * 1 := (mul_one _).symm
        _ ≤ 2 * Real.pi * (k : ℝ) := mul_le_mul_of_nonneg_left hk_one (by positivity)
    exact (mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)).trans hst
  have hrpow_eq : (k : ℝ) ^ (-(m : ℝ) / 2) = ((Real.sqrt (k : ℝ)) ^ m)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_neg hk_pos.le]
    congr 1
    ring
  rw [hrpow_eq, le_div_iff₀ hprod_fact_pos]
  calc C * ((Real.sqrt (k : ℝ)) ^ m)⁻¹ * (∏ i : Fin m, (p i) ^ (counts i))⁻¹ *
          ∏ i : Fin m, ((counts i)! : ℝ)
      ≤ C * ((Real.sqrt (k : ℝ)) ^ m)⁻¹ * (∏ i : Fin m, (p i) ^ (counts i))⁻¹ *
          (B ^ m * (Real.sqrt (k : ℝ)) ^ m *
            (((k : ℝ) / Real.exp 1) ^ k * ∏ i : Fin m, (p i) ^ (counts i))) := by
        gcongr
    _ = Real.sqrt (2 * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k := by
        dsimp only [C]
        have hBm : B ^ m ≠ 0 := (pow_pos hB_pos m).ne'
        have hsk : (Real.sqrt (k : ℝ)) ^ m ≠ 0 := by positivity
        have hp : ∏ i : Fin m, (p i) ^ (counts i) ≠ 0 := hprod_p_pos.ne'
        field_simp [hBm, hsk, hp]
    _ ≤ (k ! : ℝ) := hlower_k

end Multinomial

/-! ### 2. Hoeffding's Inequality and Lemma `lem:Cramer` -/

section HoeffdingCramer

/-- **One-sided Hoeffding inequality** (non-strict tail): for independent real random variables
`Y : Fin C → Ω → ℝ` taking values almost surely in `[a i, b i]` with
`0 < ∑ i, (b i - a i) ^ 2` and `0 < t`,
`μ.real {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ ≥ t} ≤ exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)`. -/
theorem hoeffding_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C : ℕ} {Y : Fin C → Ω → ℝ} {a b : Fin C → ℝ}
    (hindep : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hsum_pos : 0 < ∑ i, (b i - a i) ^ 2) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ ≥ t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  let v : Fin C → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin C)),
      HasSubgaussianMGF (fun ω ↦ Y i ω - ∫ ω', Y i ω' ∂μ) (v i) μ := fun i _ ↦
    hasSubgaussianMGF_of_mem_Icc (hmeas i).aemeasurable (hbdd i)
  have hindep_c : iIndepFun (fun i ω ↦ Y i ω - ∫ ω', Y i ω' ∂μ) μ :=
    hindep.comp (fun _ (x : ℝ) ↦ x - _) fun _ ↦ measurable_id.sub measurable_const
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_c hsubG ht.le
  have hset : {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ ≥ t} =
      {ω | t ≤ ∑ i : Fin C, (Y i ω - ∫ ω', Y i ω' ∂μ)} := by
    ext ω
    simp [Finset.sum_sub_distrib]
  rw [hset]
  refine htail.trans_eq ?_
  have hv_sum : ((∑ i : Fin C, v i : ℝ≥0) : ℝ) = (∑ i, (b i - a i) ^ 2) / 4 := by
    rw [NNReal.coe_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [v]
    rw [div_pow, sq_abs]
    norm_num
  have hsum_ne : ∑ i, (b i - a i) ^ 2 ≠ 0 := hsum_pos.ne'
  congr 1
  rw [hv_sum]
  field_simp [hsum_ne]
  ring

/-- **One-sided Hoeffding inequality** (strict tail): for independent real random variables
`Y : Fin C → Ω → ℝ` taking values almost surely in `[a i, b i]` with
`0 < ∑ i, (b i - a i) ^ 2` and `0 < t`,
`μ.real {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ > t} ≤ exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)`. -/
theorem hoeffding_inequality_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C : ℕ} {Y : Fin C → Ω → ℝ} {a b : Fin C → ℝ}
    (hindep : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i))
    (hsum_pos : 0 < ∑ i, (b i - a i) ^ 2) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ > t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have hsub : {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ > t} ⊆
      {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ ≥ t} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  exact (measureReal_mono hsub).trans (hoeffding_inequality hindep hmeas hbdd hsum_pos ht)

/-- The exponential decay constant `τ(L, r) = exp (-32 / (L ^ r) ^ 2)` in the Cramér lower-tail
bound for sums of `[0, L ^ r]`-valued random variables with mean strictly greater than `6`. -/
noncomputable def cramerTau (L r : ℕ) : ℝ :=
  Real.exp (-32 / ((L : ℝ) ^ r) ^ 2)

lemma cramerTau_def (L r : ℕ) : cramerTau L r = Real.exp (-32 / ((L : ℝ) ^ r) ^ 2) := rfl

lemma cramerTau_pos (L r : ℕ) : 0 < cramerTau L r :=
  Real.exp_pos _

lemma cramerTau_lt_one {L : ℕ} (hL : 0 < L) (r : ℕ) : cramerTau L r < 1 := by
  rw [cramerTau, Real.exp_lt_one_iff]
  have hden : 0 < ((L : ℝ) ^ r) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) hden

/-- **Cramér lower-tail bound** (non-strict inequality): if `Z : Fin C → Ω → ℝ` are independent
random variables taking values almost surely in `[0, L ^ r]` with `6 < ∫ ω, Z i ω ∂μ` for all `i`,
then `μ.real {ω | ∑ i, Z i ω ≤ 2 * C} ≤ (cramerTau L r) ^ C`. -/
theorem cramer_tail_bound_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L r C : ℕ} (hL : 0 < L) (hC : 0 < C) {Z : Fin C → Ω → ℝ}
    (hindep : iIndepFun Z μ) (hmeas : ∀ i, Measurable (Z i))
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc 0 ((L : ℝ) ^ r))
    (hmean : ∀ i, 6 < ∫ ω, Z i ω ∂μ) :
    μ.real {ω | ∑ i, Z i ω ≤ 2 * (C : ℝ)} ≤ (cramerTau L r) ^ C := by
  let m : Fin C → ℝ := fun i ↦ ∫ ω, Z i ω ∂μ
  let Y : Fin C → Ω → ℝ := fun i ω ↦ m i - Z i ω
  let a : Fin C → ℝ := fun i ↦ m i - (L : ℝ) ^ r
  let b : Fin C → ℝ := fun i ↦ m i
  let t : ℝ := ∑ i : Fin C, (m i - 2)
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have ht_ge : 4 * (C : ℝ) ≤ t := by
    calc 4 * (C : ℝ) = ∑ _i : Fin C, (4 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin C, (m i - 2) := Finset.sum_le_sum fun i _ ↦ by linarith [hmean i]
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have hindepY : iIndepFun Y μ :=
    hindep.comp (fun i (x : ℝ) ↦ m i - x) fun _ ↦ measurable_const.sub measurable_id
  have hmeasY : ∀ i, Measurable (Y i) := fun i ↦ measurable_const.sub (hmeas i)
  have hbddY : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (a i) (b i) := fun i ↦ by
    filter_upwards [hbdd i] with ω ⟨h0, hU⟩
    exact ⟨by dsimp [Y, a]; linarith, by dsimp [Y, b]; linarith⟩
  have hintY : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
    have hZ_int : Integrable (Z i) μ := Integrable.of_mem_Icc 0 ((L : ℝ) ^ r)
      (hmeas i).aemeasurable (hbdd i)
    simp [Y, m, integral_sub (integrable_const _) hZ_int]
  have hsum_ba : ∑ i : Fin C, (b i - a i) ^ 2 = (C : ℝ) * ((L : ℝ) ^ r) ^ 2 := by
    have hterm : ∀ i : Fin C, (b i - a i) ^ 2 = ((L : ℝ) ^ r) ^ 2 := fun i ↦ by
      dsimp [a, b]; ring
    simp [hterm]
  have hLr_pos : 0 < ((L : ℝ) ^ r) ^ 2 := by positivity
  have hsum_pos : 0 < ∑ i : Fin C, (b i - a i) ^ 2 := by
    rw [hsum_ba]; positivity
  have hset : {ω | ∑ i, Z i ω ≤ 2 * (C : ℝ)} =
      {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ ≥ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hintY, Finset.sum_const_zero, sub_zero, ge_iff_le]
    have hsumY : ∑ i : Fin C, Y i ω = (∑ i : Fin C, m i) - ∑ i : Fin C, Z i ω := by
      simp [Y, Finset.sum_sub_distrib]
    have ht_eq : t = (∑ i : Fin C, m i) - 2 * (C : ℝ) := by
      simp [t, Finset.sum_sub_distrib, mul_comm]
    rw [hsumY, ht_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  calc μ.real {ω | ∑ i, Y i ω - ∑ i, ∫ ω', Y i ω' ∂μ ≥ t}
      ≤ Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) :=
          hoeffding_inequality hindepY hmeasY hbddY hsum_pos ht_pos
    _ ≤ Real.exp (-2 * (4 * (C : ℝ)) ^ 2 / ((C : ℝ) * ((L : ℝ) ^ r) ^ 2)) := by
          rw [hsum_ba]
          apply Real.exp_le_exp.mpr
          have hden : 0 < (C : ℝ) * ((L : ℝ) ^ r) ^ 2 := by positivity
          apply div_le_div_of_nonneg_right _ hden.le
          have hsq : (4 * (C : ℝ)) ^ 2 ≤ t ^ 2 :=
            sq_le_sq' (by linarith) ht_ge
          linarith
    _ = (cramerTau L r) ^ C := by
          rw [cramerTau, ← Real.exp_nat_mul]
          congr 1
          have hC_ne : (C : ℝ) ≠ 0 := hC_pos.ne'
          have hL_ne : ((L : ℝ) ^ r) ^ 2 ≠ 0 := hLr_pos.ne'
          field_simp [hC_ne, hL_ne]
          ring

/-- **Cramér lower-tail bound** (strict inequality, Lemma `lem:Cramer`): if `Z : Fin C → Ω → ℝ`
are independent random variables taking values almost surely in `[0, L ^ r]` with
`6 < ∫ ω, Z i ω ∂μ` for all `i`, then `μ.real {ω | ∑ i, Z i ω < 2 * C} ≤ (cramerTau L r) ^ C`. -/
theorem cramer_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L r C : ℕ} (hL : 0 < L) (hC : 0 < C) {Z : Fin C → Ω → ℝ}
    (hindep : iIndepFun Z μ) (hmeas : ∀ i, Measurable (Z i))
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc 0 ((L : ℝ) ^ r))
    (hmean : ∀ i, 6 < ∫ ω, Z i ω ∂μ) :
    μ.real {ω | ∑ i, Z i ω < 2 * (C : ℝ)} ≤ (cramerTau L r) ^ C := by
  have hsub : {ω | ∑ i, Z i ω < 2 * (C : ℝ)} ⊆ {ω | ∑ i, Z i ω ≤ 2 * (C : ℝ)} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  exact (measureReal_mono hsub).trans (cramer_tail_bound_le hL hC hindep hmeas hbdd hmean)

/-- **Product-measure conditioned Cramér lower-tail bound**: on a product probability space
`(Ω₁ × Ω₂, μ₁.prod μ₂)`, let `A : Set Ω₁` be measurable and `I : Ω₁ → Finset ι` be a random finite
index set with `N ≤ (I ω₁).card` on `A` (`0 < N`, `0 < L`). If for each `ω₁ ∈ A` the random
variables `Z ω₁ : I ω₁ → Ω₂ → ℝ` are `μ₂`-independent, measurable, almost surely in `[0, L ^ r]`,
and have expectation strictly greater than `6`, and `(ω₁, ω₂) ↦ ∑ i ∈ I ω₁, Z ω₁ i ω₂` is jointly
measurable, then
`(μ₁.prod μ₂).real {p | p.1 ∈ A ∧ ∑ i ∈ I p.1, Z p.1 i p.2 ≤ 2 * N} ≤
  (cramerTau L r) ^ N * μ₁.real A`. -/
theorem cramer_tail_bound_prod {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {L r N : ℕ} (hL : 0 < L) (hN : 0 < N) {A : Set Ω₁} (hA : MeasurableSet A)
    {I : Ω₁ → Finset ι} {Z : (ω₁ : Ω₁) → ι → Ω₂ → ℝ}
    (hcard : ∀ ω₁ ∈ A, N ≤ (I ω₁).card)
    (hindep : ∀ ω₁ ∈ A, iIndepFun (fun (i : I ω₁) ↦ Z ω₁ i.1) μ₂)
    (hmeas : ∀ ω₁ ∈ A, ∀ i ∈ I ω₁, Measurable (Z ω₁ i))
    (hbdd : ∀ ω₁ ∈ A, ∀ i ∈ I ω₁, ∀ᵐ ω₂ ∂μ₂, Z ω₁ i ω₂ ∈ Set.Icc 0 ((L : ℝ) ^ r))
    (hmean : ∀ ω₁ ∈ A, ∀ i ∈ I ω₁, 6 < ∫ ω₂, Z ω₁ i ω₂ ∂μ₂)
    (hjoint : Measurable fun p : Ω₁ × Ω₂ ↦ ∑ i ∈ I p.1, Z p.1 i p.2) :
    (μ₁.prod μ₂).real {p : Ω₁ × Ω₂ | p.1 ∈ A ∧ ∑ i ∈ I p.1, Z p.1 i p.2 ≤ 2 * (N : ℝ)} ≤
      (cramerTau L r) ^ N * μ₁.real A := by
  let E : Set (Ω₁ × Ω₂) := {p : Ω₁ × Ω₂ | p.1 ∈ A ∧ ∑ i ∈ I p.1, Z p.1 i p.2 ≤ 2 * (N : ℝ)}
  have hE_meas : MeasurableSet E :=
    (hA.preimage measurable_fst).inter (measurableSet_le hjoint measurable_const)
  have hslice : ∀ ω₁ ∈ A,
      μ₂ (Prod.mk ω₁ ⁻¹' E) ≤ ENNReal.ofReal ((cramerTau L r) ^ N) := by
    intro ω₁ hω₁
    have hcard_le : N ≤ (I ω₁).card := hcard ω₁ hω₁
    let C : ℕ := (I ω₁).card
    have hC_pos : 0 < C := lt_of_lt_of_le hN hcard_le
    let e : Fin C ≃ I ω₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe (I ω₁))).symm
    let Z' : Fin C → Ω₂ → ℝ := fun j ω₂ ↦ Z ω₁ (e j).1 ω₂
    have hindep' : iIndepFun Z' μ₂ := (hindep ω₁ hω₁).precomp e.injective
    have hmeas' : ∀ j, Measurable (Z' j) := fun j ↦ hmeas ω₁ hω₁ (e j).1 (e j).2
    have hbdd' : ∀ j, ∀ᵐ ω₂ ∂μ₂, Z' j ω₂ ∈ Set.Icc 0 ((L : ℝ) ^ r) := fun j ↦
      hbdd ω₁ hω₁ (e j).1 (e j).2
    have hmean' : ∀ j, 6 < ∫ ω₂, Z' j ω₂ ∂μ₂ := fun j ↦ hmean ω₁ hω₁ (e j).1 (e j).2
    have hsum_eq : ∀ ω₂, ∑ i ∈ I ω₁, Z ω₁ i ω₂ = ∑ j : Fin C, Z' j ω₂ := fun ω₂ ↦ by
      rw [← Finset.sum_coe_sort (I ω₁)]
      exact (Fintype.sum_equiv e (fun j ↦ Z' j ω₂) (fun i ↦ Z ω₁ i.1 ω₂) fun _ ↦ rfl).symm
    have hsub : Prod.mk ω₁ ⁻¹' E ⊆ {ω₂ | ∑ j : Fin C, Z' j ω₂ ≤ 2 * (C : ℝ)} := by
      intro ω₂ hω₂
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq] at hω₂
      simp only [Set.mem_ofPred_eq, ← hsum_eq ω₂]
      have hNC : (N : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hcard_le
      linarith [hω₂.2]
    have hreal : μ₂.real (Prod.mk ω₁ ⁻¹' E) ≤ (cramerTau L r) ^ N := by
      calc μ₂.real (Prod.mk ω₁ ⁻¹' E)
          ≤ μ₂.real {ω₂ | ∑ j : Fin C, Z' j ω₂ ≤ 2 * (C : ℝ)} := measureReal_mono hsub
        _ ≤ (cramerTau L r) ^ C := cramer_tail_bound_le hL hC_pos hindep' hmeas' hbdd' hmean'
        _ ≤ (cramerTau L r) ^ N :=
            pow_le_pow_of_le_one (cramerTau_pos L r).le (cramerTau_lt_one hL r).le hcard_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hprod_le : (μ₁.prod μ₂) E ≤ ENNReal.ofReal ((cramerTau L r) ^ N) * μ₁ A := by
    rw [Measure.prod_apply hE_meas]
    calc ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' E) ∂μ₁
        ≤ ∫⁻ ω₁, A.indicator (fun _ ↦ ENNReal.ofReal ((cramerTau L r) ^ N)) ω₁ ∂μ₁ := by
          refine lintegral_mono fun ω₁ ↦ ?_
          by_cases hω₁ : ω₁ ∈ A
          · rw [Set.indicator_of_mem hω₁]
            exact hslice ω₁ hω₁
          · rw [Set.indicator_of_notMem hω₁]
            have hempty : Prod.mk ω₁ ⁻¹' E = ∅ := by
              ext ω₂
              simp [E, hω₁]
            rw [hempty, measure_empty]
      _ = ENNReal.ofReal ((cramerTau L r) ^ N) * μ₁ A := by
          rw [lintegral_indicator_const hA]
  have hne : ENNReal.ofReal ((cramerTau L r) ^ N) * μ₁ A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₁ A)
  rw [Measure.real, Measure.real]
  calc ((μ₁.prod μ₂) E).toReal
      ≤ (ENNReal.ofReal ((cramerTau L r) ^ N) * μ₁ A).toReal :=
          ENNReal.toReal_mono hne hprod_le
    _ = (cramerTau L r) ^ N * (μ₁ A).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (cramerTau_pos L r).le N)]

end HoeffdingCramer

end Papers.arxiv_2305_00246
