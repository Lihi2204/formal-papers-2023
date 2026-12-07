module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_03096.SingleHoeffding
public import Papers.arxiv_2301_03096.SamplingSuprema

import Papers.arxiv_2301_03096.SamplingBennett
import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# Non-Symmetric Example (`Appendix D`) and Concrete Witnesses (`Remark 3.2`)

This module formalizes Appendix D (both exact finite-`n` bounds and the `n → ∞` asymptotic
specialization), concrete intended-domain non-vacuity witnesses, and the `Fin 4` double-centering
witness for Remark 3.2 (`lines 745–798`) of Bartłomiej Polaczyk, *Concentration bounds for sampling
without replacement and Hoeffding statistics* (`arXiv:2301.03096v1`,
https://arxiv.org/abs/2301.03096), in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_03096.nonSymmExampleSet`, `Papers.arxiv_2301_03096.permSetCount`,
  `Papers.arxiv_2301_03096.wrSetCount`, `Papers.arxiv_2301_03096.wrDistinctCount`:
  non-symmetric set construction and sample-occupancy statistics (`Appendix D`).
* `Papers.arxiv_2301_03096.worSup_nonSymmExampleSet`,
  `Papers.arxiv_2301_03096.worSupSq_nonSymmExampleSet`,
  `Papers.arxiv_2301_03096.wrSup_nonSymmExampleSet_of_distinct_le`,
  `Papers.arxiv_2301_03096.wrSupSq_nonSymmExampleSet_le`,
  `Papers.arxiv_2301_03096.integral_wrSupSq_nonSymmExampleSet_le`:
  exact and upper-bound formulas for `Z`, `\Sigma^2`, `Z'`, `\widetilde{\Sigma}^2`, and
  `E[\widetilde{\Sigma}^2]`.
* `Papers.arxiv_2301_03096.wrDistinctCount_tail_le_exp`,
  `Papers.arxiv_2301_03096.integral_wrSup_sub_integral_worSup_nonSymmExampleSet_ge`,
  `Papers.arxiv_2301_03096.worSup_nonSymmExampleSet_bennett`:
  Azuma bounded-differences tail for `W`, expectation separation `E[Z'] - E[Z]`, and exponential
  Bennett deviation bound for the non-symmetric example (`Appendix D`).
* `Papers.arxiv_2301_03096.tendsto_integral_wrDistinctCount_div`,
  `Papers.arxiv_2301_03096.tendsto_two_mul_m_mul_prob_wrDistinctCount_gt`,
  `Papers.arxiv_2301_03096.tendsto_integral_wrSup_nonSymmExampleSet_div`,
  `Papers.arxiv_2301_03096.eventually_integral_wrSup_sub_worSup_nonSymmExampleSet_ge`,
  `Papers.arxiv_2301_03096.exists_worSup_nonSymmExampleSet_bennett_asymptotic`,
  `Papers.arxiv_2301_03096.exists_nonSymmExample_asymptotic_witness`:
  asymptotic (`n → ∞`) specialization of `Appendix D` (`lines 1880–2008`) and unconditional
  instantiation.
* `Papers.arxiv_2301_03096.witnessMat4` and `Papers.arxiv_2301_03096.remark32CounterexampleMat`:
  concrete intended-domain non-vacuity and double-centering bound witnesses (`Remark 3.2`).

## Source correspondence

* `sampling.tex`, Remark 3.2 (lines 745–798) and Appendix D
  (`Example`, lines 1822–2009).
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2301_03096

/-! ### 1. Non-symmetric set example (`Appendix D`) -/

section AppendixDExample

/-- Non-symmetric vector family `X = {1_S - 1_B : S ⊆ A, #S ≤ l}` (`Appendix D`, line 1828). -/
@[expose] noncomputable def nonSymmExampleSet {n : ℕ} (A B : Finset (Fin n)) (l : ℕ) :
    Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ S ⊆ A, #S ≤ l ∧
    x = fun j : Fin n ↦ Set.indicator (S : Set (Fin n)) 1 j - Set.indicator (B : Set (Fin n)) 1 j}

/-- Number of sampled indices in `S` under sampling without replacement:
`R_S = #{k : Fin m | σ (Fin.castLE hm k) ∈ S}` (`Appendix D`, line 1837). -/
@[expose] def permSetCount {n m : ℕ} (hm : m ≤ n) (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  #(Finset.univ.filter (fun k : Fin m ↦ σ (Fin.castLE hm k) ∈ S))

/-- Number of sampled indices in `S` under sampling with replacement:
`\widetilde{R}_S = #{k : Fin m | J k ∈ S}` (`Appendix D`, line 1843). -/
@[expose] def wrSetCount {n m : ℕ} (S : Finset (Fin n)) (J : Fin m → Fin n) : ℕ :=
  #(Finset.univ.filter (fun k : Fin m ↦ J k ∈ S))

/-- Number of distinct elements of `A` sampled under sampling with replacement:
`W = #{i ∈ A | ∃ k : Fin m, J k = i}` (`Appendix D`, line 1874). -/
@[expose] def wrDistinctCount {n m : ℕ} (A : Finset (Fin n)) (J : Fin m → Fin n) : ℕ :=
  #(A.filter (fun i : Fin n ↦ ∃ k : Fin m, J k = i))

theorem nonSymmExampleSet_nonempty {n : ℕ} (A B : Finset (Fin n)) (l : ℕ) :
    (nonSymmExampleSet A B l).Nonempty :=
  ⟨fun j : Fin n ↦ Set.indicator ((∅ : Finset (Fin n)) : Set (Fin n)) 1 j -
    Set.indicator (B : Set (Fin n)) 1 j,
    ⟨∅, Finset.empty_subset A, Nat.zero_le l, rfl⟩⟩

theorem nonSymmExampleSet_mem_Icc {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (l : ℕ) :
    ∀ x ∈ nonSymmExampleSet A B l, ∀ j : Fin n, x j ∈ Set.Icc (-1 : ℝ) 1 := by
  rintro _ ⟨S, hSA, _, rfl⟩ j
  simp only [Set.indicator_apply, Finset.mem_coe, Pi.one_apply, Set.mem_Icc]
  by_cases hjS : j ∈ S
  · have hjB : j ∉ B := Finset.disjoint_left.mp hdisj (hSA hjS)
    simp [hjS, hjB]
  · by_cases hjB : j ∈ B <;> simp [hjS, hjB]

private lemma sum_indicator_sub_indicator {n m : ℕ} (S B : Finset (Fin n)) (f : Fin m → Fin n) :
    (∑ k : Fin m,
        (Set.indicator (S : Set (Fin n)) 1 (f k) - Set.indicator (B : Set (Fin n)) 1 (f k))) =
      (wrSetCount S f : ℝ) - (wrSetCount B f : ℝ) := by
  simp only [Finset.sum_sub_distrib, Set.indicator_apply, Finset.mem_coe,
    Pi.one_apply, Finset.sum_boole, wrSetCount]

/-- Exact formula `Z = min(R_A, l) - R_B` for `nonSymmExampleSet` (`Appendix D`, line 1849). -/
theorem worSup_nonSymmExampleSet {n m : ℕ} (hm : m ≤ n) {A B : Finset (Fin n)}
    (_hdisj : Disjoint A B) (l : ℕ) (σ : Equiv.Perm (Fin n)) :
    worSup hm (nonSymmExampleSet A B l) σ =
      min (permSetCount hm A σ : ℝ) (l : ℝ) - (permSetCount hm B σ : ℝ) := by
  let f : Fin m → Fin n := fun k ↦ σ (Fin.castLE hm k)
  have hf_inj : Function.Injective f := σ.injective.comp (Fin.castLE_injective hm)
  have hRA : wrSetCount A f = permSetCount hm A σ := rfl
  have hRB : wrSetCount B f = permSetCount hm B σ := rfl
  refine le_antisymm ?_ ?_
  · refine csSup_le (by
      obtain ⟨x₀, hx₀⟩ := nonSymmExampleSet_nonempty A B l
      exact ⟨_, ⟨x₀, hx₀, rfl⟩⟩) ?_
    rintro _ ⟨_, ⟨S, hSA, hSl, rfl⟩, rfl⟩
    dsimp only
    rw [sum_indicator_sub_indicator S B f, hRB]
    have hle_RA : permSetCount hm S σ ≤ permSetCount hm A σ :=
      Finset.card_le_card fun _ hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSA (Finset.mem_filter.mp hk).2⟩
    have hle_l : permSetCount hm S σ ≤ l := by
      have hmap : (Finset.univ.filter (fun k : Fin m ↦ f k ∈ S)).image f ⊆ S := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hk).2
      have hcard := (Finset.card_image_of_injective _ hf_inj).symm.trans_le
        (Finset.card_le_card hmap)
      exact hcard.trans hSl
    have hmin : (permSetCount hm S σ : ℝ) ≤ min (permSetCount hm A σ : ℝ) (l : ℝ) :=
      le_min (Nat.cast_le.mpr hle_RA) (Nat.cast_le.mpr hle_l)
    change (permSetCount hm S σ : ℝ) - (permSetCount hm B σ : ℝ) ≤ _
    linarith
  · let hitA : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ f k ∈ A)
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (Nat.min_le_left (#hitA) l)
    let S : Finset (Fin n) := T.image f
    have hSA : S ⊆ A := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp (hTsub hk)).2
    have hSl : #S ≤ l := (Finset.card_image_le).trans (hTcard.trans_le (Nat.min_le_right _ _))
    have hS_cnt : permSetCount hm S σ = min (permSetCount hm A σ) l := by
      have heq : Finset.univ.filter (fun k : Fin m ↦ f k ∈ S) = T := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
        exact ⟨fun ⟨k', hk', hkk'⟩ ↦ hf_inj hkk' ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩
      simp only [permSetCount, f] at heq ⊢
      rw [heq, hTcard]
    have hbnd : BddAbove
        ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k))) ''
          nonSymmExampleSet A B l) := by
      refine ⟨(m : ℝ), ?_⟩
      rintro _ ⟨_, ⟨S', hSA', _, rfl⟩, rfl⟩
      dsimp only
      rw [sum_indicator_sub_indicator S' B f]
      have h1 : (wrSetCount S' f : ℝ) ≤ m := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (0 : ℝ) ≤ wrSetCount B f := Nat.cast_nonneg _
      linarith
    have hmem :
        (fun j : Fin n ↦ Set.indicator (S : Set (Fin n)) 1 j -
          Set.indicator (B : Set (Fin n)) 1 j) ∈ nonSymmExampleSet A B l :=
      ⟨S, hSA, hSl, rfl⟩
    have hle := le_csSup hbnd ⟨_, hmem, rfl⟩
    dsimp only at hle
    rw [sum_indicator_sub_indicator S B f, hRB] at hle
    change (permSetCount hm S σ : ℝ) - (permSetCount hm B σ : ℝ) ≤ _ at hle
    rw [hS_cnt, Nat.cast_min] at hle
    exact hle

/-- Exact formula `\Sigma^2 = min(R_A, l) + R_B` for `nonSymmExampleSet`
(`Appendix D`, line 1849). -/
theorem worSupSq_nonSymmExampleSet {n m : ℕ} (hm : m ≤ n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (l : ℕ) (σ : Equiv.Perm (Fin n)) :
    worSupSq hm (nonSymmExampleSet A B l) σ =
      min (permSetCount hm A σ : ℝ) (l : ℝ) + (permSetCount hm B σ : ℝ) := by
  have hsq_set :
      ((fun x j ↦ x j ^ 2) '' nonSymmExampleSet A B l) =
        {x : Fin n → ℝ | ∃ S ⊆ A, #S ≤ l ∧
          x = fun j : Fin n ↦
            Set.indicator (S : Set (Fin n)) 1 j + Set.indicator (B : Set (Fin n)) 1 j} := by
    ext y
    simp only [nonSymmExampleSet, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨S, hSA, hSl, rfl⟩, rfl⟩
      refine ⟨S, hSA, hSl, funext fun j ↦ ?_⟩
      simp only [Set.indicator_apply, Finset.mem_coe, Pi.one_apply]
      by_cases hjS : j ∈ S
      · have hjB : j ∉ B := Finset.disjoint_left.mp hdisj (hSA hjS)
        simp [hjS, hjB]
      · by_cases hjB : j ∈ B <;> simp [hjS, hjB]
    · rintro ⟨S, hSA, hSl, rfl⟩
      refine ⟨fun j : Fin n ↦
          Set.indicator (S : Set (Fin n)) 1 j - Set.indicator (B : Set (Fin n)) 1 j,
        ⟨S, hSA, hSl, rfl⟩, funext fun j ↦ ?_⟩
      simp only [Set.indicator_apply, Finset.mem_coe, Pi.one_apply]
      by_cases hjS : j ∈ S
      · have hjB : j ∉ B := Finset.disjoint_left.mp hdisj (hSA hjS)
        simp [hjS, hjB]
      · by_cases hjB : j ∈ B <;> simp [hjS, hjB]
  let f : Fin m → Fin n := fun k ↦ σ (Fin.castLE hm k)
  have hf_inj : Function.Injective f := σ.injective.comp (Fin.castLE_injective hm)
  have hRB : wrSetCount B f = permSetCount hm B σ := rfl
  rw [worSupSq_eq_worSup_sq, worSup_def, hsq_set]
  refine le_antisymm ?_ ?_
  · refine csSup_le (by
      exact ⟨_, ⟨_, ⟨∅, Finset.empty_subset A, Nat.zero_le l, rfl⟩, rfl⟩⟩) ?_
    rintro _ ⟨_, ⟨S, hSA, hSl, rfl⟩, rfl⟩
    have hsum_add :
        (∑ k : Fin m, (Set.indicator (S : Set (Fin n)) 1 (f k) +
          Set.indicator (B : Set (Fin n)) 1 (f k))) =
          (permSetCount hm S σ : ℝ) + (permSetCount hm B σ : ℝ) := by
      simp only [Finset.sum_add_distrib, Set.indicator_apply, Finset.mem_coe,
        Pi.one_apply, Finset.sum_boole, permSetCount, f]
    dsimp only
    rw [hsum_add]
    have hle_RA : permSetCount hm S σ ≤ permSetCount hm A σ :=
      Finset.card_le_card fun _ hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSA (Finset.mem_filter.mp hk).2⟩
    have hle_l : permSetCount hm S σ ≤ l := by
      have hmap : (Finset.univ.filter (fun k : Fin m ↦ f k ∈ S)).image f ⊆ S := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hk).2
      have hcard := (Finset.card_image_of_injective _ hf_inj).symm.trans_le
        (Finset.card_le_card hmap)
      exact hcard.trans hSl
    have hmin : (permSetCount hm S σ : ℝ) ≤ min (permSetCount hm A σ : ℝ) (l : ℝ) :=
      le_min (Nat.cast_le.mpr hle_RA) (Nat.cast_le.mpr hle_l)
    linarith
  · let hitA : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ f k ∈ A)
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (Nat.min_le_left (#hitA) l)
    let S : Finset (Fin n) := T.image f
    have hSA : S ⊆ A := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp (hTsub hk)).2
    have hSl : #S ≤ l := (Finset.card_image_le).trans (hTcard.trans_le (Nat.min_le_right _ _))
    have hS_cnt : permSetCount hm S σ = min (permSetCount hm A σ) l := by
      have heq : Finset.univ.filter (fun k : Fin m ↦ f k ∈ S) = T := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
        exact ⟨fun ⟨k', hk', hkk'⟩ ↦ hf_inj hkk' ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩
      simp only [permSetCount, f] at heq ⊢
      rw [heq, hTcard]
    have hbnd : BddAbove
        ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (σ (Fin.castLE hm k))) ''
          {x : Fin n → ℝ | ∃ S ⊆ A, #S ≤ l ∧
            x = fun j : Fin n ↦
              Set.indicator (S : Set (Fin n)) 1 j + Set.indicator (B : Set (Fin n)) 1 j}) := by
      refine ⟨(2 * m : ℝ), ?_⟩
      rintro _ ⟨_, ⟨S', _, _, rfl⟩, rfl⟩
      simp only [Finset.sum_add_distrib, Set.indicator_apply, Finset.mem_coe,
        Pi.one_apply, Finset.sum_boole]
      have h1 : (#(Finset.univ.filter (fun k : Fin m ↦ f k ∈ S')) : ℝ) ≤ m := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (#(Finset.univ.filter (fun k : Fin m ↦ f k ∈ B)) : ℝ) ≤ m := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      linarith
    have hle := le_csSup hbnd ⟨_, ⟨S, hSA, hSl, rfl⟩, rfl⟩
    have hsum_add :
        (∑ k : Fin m, (Set.indicator (S : Set (Fin n)) 1 (f k) +
          Set.indicator (B : Set (Fin n)) 1 (f k))) =
          (permSetCount hm S σ : ℝ) + (permSetCount hm B σ : ℝ) := by
      simp only [Finset.sum_add_distrib, Set.indicator_apply, Finset.mem_coe,
        Pi.one_apply, Finset.sum_boole, permSetCount, f]
    dsimp only at hle
    rw [hsum_add, hS_cnt, Nat.cast_min] at hle
    exact hle

/-- On the event `{W ≤ l}`, `Z' = \widetilde{R}_A - \widetilde{R}_B` (`Appendix D`, line 1879). -/
theorem wrSup_nonSymmExampleSet_of_distinct_le {n m : ℕ} {A B : Finset (Fin n)} {l : ℕ}
    {J : Fin m → Fin n} (hW : wrDistinctCount A J ≤ l) :
    wrSup (nonSymmExampleSet A B l) J =
      (wrSetCount A J : ℝ) - (wrSetCount B J : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (by
      obtain ⟨x₀, hx₀⟩ := nonSymmExampleSet_nonempty A B l
      exact ⟨_, ⟨x₀, hx₀, rfl⟩⟩) ?_
    rintro _ ⟨_, ⟨S, hSA, _, rfl⟩, rfl⟩
    dsimp only
    rw [sum_indicator_sub_indicator S B J]
    have hle : wrSetCount S J ≤ wrSetCount A J :=
      Finset.card_le_card fun _ hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSA (Finset.mem_filter.mp hk).2⟩
    linarith [show (wrSetCount S J : ℝ) ≤ wrSetCount A J from Nat.cast_le.mpr hle]
  · let S : Finset (Fin n) := A.filter (fun i : Fin n ↦ ∃ k : Fin m, J k = i)
    have hSA : S ⊆ A := Finset.filter_subset _ A
    have hSl : #S ≤ l := hW
    have hcnt : wrSetCount S J = wrSetCount A J := by
      dsimp only [wrSetCount]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun h ↦ h.1, fun hkA ↦ ⟨hkA, ⟨k, rfl⟩⟩⟩
    have hbnd : BddAbove
        ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k)) '' nonSymmExampleSet A B l) := by
      refine ⟨(m : ℝ), ?_⟩
      rintro _ ⟨_, ⟨S', _, _, rfl⟩, rfl⟩
      dsimp only
      rw [sum_indicator_sub_indicator S' B J]
      have h1 : (wrSetCount S' J : ℝ) ≤ m := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (0 : ℝ) ≤ wrSetCount B J := Nat.cast_nonneg _
      linarith
    have hle := le_csSup hbnd ⟨_, ⟨S, hSA, hSl, rfl⟩, rfl⟩
    dsimp only at hle
    rw [sum_indicator_sub_indicator S B J, hcnt] at hle
    exact hle

/-- Pointwise upper bound `\widetilde{\Sigma}^2 ≤ \widetilde{R}_A + \widetilde{R}_B`
(`Appendix D`, line 1867). -/
theorem wrSupSq_nonSymmExampleSet_le {n m : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (l : ℕ) (J : Fin m → Fin n) :
    wrSupSq (nonSymmExampleSet A B l) J ≤
      (wrSetCount A J : ℝ) + (wrSetCount B J : ℝ) := by
  refine csSup_le (by
    obtain ⟨x₀, hx₀⟩ := nonSymmExampleSet_nonempty A B l
    exact ⟨_, ⟨x₀, hx₀, rfl⟩⟩) ?_
  rintro _ ⟨_, ⟨S, hSA, _, rfl⟩, rfl⟩
  have hsq :
      (∑ k : Fin m, (Set.indicator (S : Set (Fin n)) (1 : Fin n → ℝ) (J k) -
        Set.indicator (B : Set (Fin n)) (1 : Fin n → ℝ) (J k)) ^ 2) =
        (wrSetCount S J : ℝ) + (wrSetCount B J : ℝ) := by
    have hpt : ∀ k : Fin m,
        (Set.indicator (S : Set (Fin n)) (1 : Fin n → ℝ) (J k) -
          Set.indicator (B : Set (Fin n)) (1 : Fin n → ℝ) (J k)) ^ 2 =
          Set.indicator (S : Set (Fin n)) (1 : Fin n → ℝ) (J k) +
            Set.indicator (B : Set (Fin n)) (1 : Fin n → ℝ) (J k) := by
      intro k
      simp only [Set.indicator_apply, Finset.mem_coe, Pi.one_apply]
      by_cases hjS : J k ∈ S
      · have hjB : J k ∉ B := Finset.disjoint_left.mp hdisj (hSA hjS)
        simp [hjS, hjB]
      · by_cases hjB : J k ∈ B <;> simp [hjS, hjB]
    simp_rw [hpt, Finset.sum_add_distrib, Set.indicator_apply, Finset.mem_coe, Pi.one_apply,
      Finset.sum_boole, wrSetCount]
  dsimp only
  rw [hsq]
  have hle : (wrSetCount S J : ℝ) ≤ wrSetCount A J :=
    Nat.cast_le.mpr (Finset.card_le_card fun _ hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSA (Finset.mem_filter.mp hk).2⟩)
  linarith

/-- Exact expectation `E[R_S] = m * #S / n` (`Appendix D`, line 1852). -/
theorem integral_permSetCount {n m : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) (S : Finset (Fin n)) :
    (∫ σ : Equiv.Perm (Fin n), (permSetCount hm S σ : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n)) =
      (m : ℝ) * (#S : ℝ) / (n : ℝ) := by
  have hdecomp : ∀ σ : Equiv.Perm (Fin n),
      (permSetCount hm S σ : ℝ) = ∑ k : Fin m, if σ (Fin.castLE hm k) ∈ S then (1 : ℝ) else 0 := by
    intro σ
    simp [permSetCount, Finset.sum_boole]
  simp_rw [hdecomp, Equiv.Perm.integral_uniformMeasure, smul_eq_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [← smul_eq_mul, ← Equiv.Perm.integral_uniformMeasure]
  have hk : ∀ k : Fin m,
      (∫ σ : Equiv.Perm (Fin n), (if σ (Fin.castLE hm k) ∈ S then (1 : ℝ) else 0)
        ∂Equiv.Perm.uniformMeasure (Fin n)) = (#S : ℝ) / (n : ℝ) := by
    intro k
    have hind : (fun σ : Equiv.Perm (Fin n) ↦ if σ (Fin.castLE hm k) ∈ S then (1 : ℝ) else 0) =
        ({σ : Equiv.Perm (Fin n) | σ (Fin.castLE hm k) ∈ S}).indicator 1 := by
      ext σ; simp [Set.indicator_apply]
    rw [hind, integral_indicator_one (MeasurableSet.of_discrete)]
    have hfib :
        ({σ : Equiv.Perm (Fin n) | σ (Fin.castLE hm k) ∈ S} : Set (Equiv.Perm (Fin n))) =
          ⋃ y ∈ S, ({σ : Equiv.Perm (Fin n) | σ (Fin.castLE hm k) = y} :
            Set (Equiv.Perm (Fin n))) := by
      ext σ; simp
    rw [hfib, measureReal_biUnion_finset (s := S)
      (f := fun y : Fin n ↦ ({σ : Equiv.Perm (Fin n) | σ (Fin.castLE hm k) = y} :
        Set (Equiv.Perm (Fin n))))
      (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun σ h1 h2 ↦ hab (h1.symm.trans h2))
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hy : ∀ y ∈ S,
        (Equiv.Perm.uniformMeasure (Fin n)).real
          {σ : Equiv.Perm (Fin n) | σ (Fin.castLE hm k) = y} = (n : ℝ)⁻¹ := by
      intro y _
      have heq_set :
          ({σ : Equiv.Perm (Fin n) | σ (Fin.castLE hm k) = y} : Set (Equiv.Perm (Fin n))) =
            {σ : Equiv.Perm (Fin n) | ∀ i ∈ ({Fin.castLE hm k} : Finset (Fin n)),
              σ i = (fun _ : Fin n ↦ y) i} := by
        ext σ; simp
      rw [heq_set, Equiv.Perm.uniformMeasure_real_eqOn_finset_eq_inv_descFactorial
        ({Fin.castLE hm k} : Finset (Fin n)) (fun _ ↦ y)
        (fun _ h1 _ h2 _ ↦ by simp at h1 h2; exact h1.trans h2.symm)]
      rw [Finset.card_singleton, Fintype.card_fin, Nat.descFactorial_one]
    rw [Finset.sum_congr rfl hy, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [Finset.sum_congr rfl (fun k _ ↦ hk k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact expectation `E[\widetilde{R}_S] = m * #S / n` (`Appendix D`, line 1852). -/
theorem integral_wrSetCount {n m : ℕ} [NeZero n] (S : Finset (Fin n)) :
    (∫ J : Fin m → Fin n, (wrSetCount S J : ℝ) ∂wrMeasure n m) =
      (m : ℝ) * (#S : ℝ) / (n : ℝ) := by
  have hdecomp : ∀ J : Fin m → Fin n,
      (wrSetCount S J : ℝ) = ∑ k : Fin m, if J k ∈ S then (1 : ℝ) else 0 := by
    intro J; simp [wrSetCount, Finset.sum_boole]
  simp_rw [hdecomp, integral_wrMeasure]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [← integral_wrMeasure]
  have hk : ∀ k : Fin m,
      (∫ J : Fin m → Fin n, (if J k ∈ S then (1 : ℝ) else 0) ∂wrMeasure n m) =
        (#S : ℝ) / (n : ℝ) := by
    intro k
    rw [integral_wrMeasure]
    have hfib :
        ∑ J : Fin m → Fin n, (if J k ∈ S then (1 : ℝ) else 0) =
          ∑ y : Fin n, ∑ _J ∈ Finset.univ.filter (fun J : Fin m → Fin n ↦ J k = y),
            if y ∈ S then (1 : ℝ) else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun J : Fin m → Fin n ↦ J k) (fun _ _ ↦ Finset.mem_univ _)
        (fun J ↦ if J k ∈ S then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [(Finset.mem_filter.mp hJ).2]
    let e := Equiv.piSplitAt k (fun _ : Fin m ↦ Fin n)
    have hcard_fib : ∀ y : Fin n,
        #(Finset.univ.filter (fun J : Fin m → Fin n ↦ J k = y)) = n ^ (m - 1) := by
      intro y
      have heq_card :
          Fintype.card {J : Fin m → Fin n // J k = y} =
            Fintype.card ({j : Fin m // j ≠ k} → Fin n) :=
        Fintype.card_congr
          { toFun := fun J ↦ (e J.1).2
            invFun := fun J₀ ↦ ⟨e.symm (y, J₀), by simp [e]⟩
            left_inv := fun J ↦ Subtype.ext (by
              have h1 : (e J.1).1 = y := J.2
              exact (congrArg (fun a ↦ e.symm (a, (e J.1).2)) h1.symm).trans
                (e.symm_apply_apply J.1))
            right_inv := fun J₀ ↦ by simp [e] }
      rw [← Fintype.card_subtype, heq_card, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_unique (α := {x : Fin m // x = k}), Fintype.card_fin m, Fintype.card_fin n]
    rw [hfib]
    simp only [Finset.sum_const, hcard_fib, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Nat.cast_pow]
    have hm1 : 1 ≤ m := Nat.one_le_of_lt k.2
    have hpow : (n : ℝ) ^ m = (n : ℝ) * (n : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [hpow]
    field_simp [hn_ne]
  rw [Finset.sum_congr rfl (fun k _ ↦ hk k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact expectation `E[W] = #A * (1 - (1 - 1/n)^m)` (`Appendix D`, line 1884). -/
theorem integral_wrDistinctCount {n m : ℕ} [NeZero n] (A : Finset (Fin n)) :
    (∫ J : Fin m → Fin n, (wrDistinctCount A J : ℝ) ∂wrMeasure n m) =
      (#A : ℝ) * (1 - (1 - (n : ℝ)⁻¹) ^ m) := by
  have hdecomp : ∀ J : Fin m → Fin n,
      (wrDistinctCount A J : ℝ) =
        ∑ i ∈ A, (1 - ∏ k : Fin m, if J k = i then (0 : ℝ) else 1) := by
    intro J
    dsimp only [wrDistinctCount]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hex : ∃ k : Fin m, J k = i
    · rcases hex with ⟨k₀, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨k₀, rfl⟩)), Nat.cast_one,
        Finset.prod_eq_zero (M₀ := ℝ) (Finset.mem_univ k₀) (by simp), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hex h)), Nat.cast_zero,
        Finset.prod_eq_one (fun k _ ↦
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hex ⟨k, h⟩))), sub_self]
  simp_rw [hdecomp, integral_wrMeasure]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [← integral_wrMeasure]
  have hi : ∀ i ∈ A,
      (∫ J : Fin m → Fin n, (1 - ∏ k : Fin m, if J k = i then (0 : ℝ) else 1) ∂wrMeasure n m) =
        1 - (1 - (n : ℝ)⁻¹) ^ m := by
    intro i _
    rw [integral_sub (integrable_const 1) (integrable_wrMeasure _), integral_const,
      probReal_univ, one_smul, integral_wrMeasure]
    congr 1
    let avoid : Finset (Fin m → Fin n) := Finset.univ.filter (fun J : Fin m → Fin n ↦ ∀ k, J k ≠ i)
    have hsum_avoid :
        ∑ J : Fin m → Fin n, (∏ k : Fin m, if J k = i then (0 : ℝ) else 1) = (#avoid : ℝ) := by
      have hterm : ∀ J : Fin m → Fin n,
          (∏ k : Fin m, if J k = i then (0 : ℝ) else 1) = if J ∈ avoid then (1 : ℝ) else 0 := by
        intro J
        by_cases hJ : ∀ k : Fin m, J k ≠ i
        · have hmem : J ∈ avoid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)),
            Finset.prod_eq_one (fun k _ ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (hJ k h)))]
        · have hnot : J ∉ avoid := fun hm ↦ hJ (Finset.mem_filter.mp hm).2
          push Not at hJ
          rcases hJ with ⟨k₀, hk₀⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
            Finset.prod_eq_zero (M₀ := ℝ) (Finset.mem_univ k₀)
              (ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk₀)))]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcard_avoid : #avoid = (n - 1) ^ m := by
      let e : ↥avoid ≃ (Fin m → ↥(Finset.univ.erase i)) :=
        { toFun := fun J k ↦ ⟨J.1 k, Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp J.2).2 k, Finset.mem_univ _⟩⟩
          invFun := fun g ↦ ⟨fun k ↦ (g k).1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun k ↦ (Finset.mem_erase.mp (g k).2).1⟩⟩
          left_inv := fun J ↦ by ext k; rfl
          right_inv := fun g ↦ by ext k; rfl }
      rw [← Fintype.card_coe avoid, Fintype.card_congr e, Fintype.card_fun,
        Fintype.card_coe (Finset.univ.erase i), Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin n, Fintype.card_fin m]
    rw [hsum_avoid, hcard_avoid, Nat.cast_pow]
    have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [Nat.cast_sub hn_pos, Nat.cast_one, ← inv_pow, ← mul_pow, mul_sub,
      inv_mul_cancel₀ hn_ne, mul_one]
  rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul]

/-- **Azuma / McDiarmid bounded-differences tail for `W`** (`Appendix D`, line 1903):
`wrMeasure.real {J | E[W] + t ≤ W(J)} ≤ exp(-2 t^2 / m)` for all `t ≥ 0` and `1 ≤ m`. -/
theorem wrDistinctCount_tail_le_exp {n m : ℕ} [NeZero n] (hm1 : 1 ≤ m)
    (A : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    (wrMeasure n m).real
        {J : Fin m → Fin n |
          (∫ J' : Fin m → Fin n, (wrDistinctCount A J' : ℝ) ∂wrMeasure n m) + t ≤
            (wrDistinctCount A J : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hbd : HasBoundedDifferences (fun J : Fin m → Fin n ↦ (wrDistinctCount A J : ℝ))
      (fun _ : Fin m ↦ (1 : ℝ)) := by
    rw [hasBoundedDifferences_iff_update]
    intro k J y
    let S₁ := A.filter (fun i : Fin n ↦ ∃ r : Fin m, J r = i)
    let S₂ := A.filter (fun i : Fin n ↦ ∃ r : Fin m, Function.update J k y r = i)
    have hsub1 : S₁ ⊆ insert (J k) S₂ := by
      intro i hi
      obtain ⟨hiA, r, hr⟩ := Finset.mem_filter.mp hi
      by_cases hrk : r = k
      · subst hrk; rw [← hr]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hiA, ⟨r, by rw [Function.update_of_ne hrk, hr]⟩⟩)
    have hsub2 : S₂ ⊆ insert y S₁ := by
      intro i hi
      obtain ⟨hiA, r, hr⟩ := Finset.mem_filter.mp hi
      by_cases hrk : r = k
      · subst hrk; rw [Function.update_self] at hr; rw [← hr]; exact Finset.mem_insert_self _ _
      · rw [Function.update_of_ne hrk] at hr
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hiA, ⟨r, hr⟩⟩)
    have hc1 : #S₁ ≤ #S₂ + 1 := (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _)
    have hc2 : #S₂ ≤ #S₁ + 1 := (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
    change |(wrDistinctCount A (Function.update J k y) : ℝ) - (wrDistinctCount A J : ℝ)| ≤ 1
    dsimp only [wrDistinctCount]
    rw [abs_le]
    constructor <;> { have : (#S₁ : ℝ) ≤ (#S₂ : ℝ) + 1 := by exact_mod_cast hc1
                      have : (#S₂ : ℝ) ≤ (#S₁ : ℝ) + 1 := by exact_mod_cast hc2
                      linarith }
  have htail := hbd.measureReal_sub_integral_ge_le
    (fun _ : Fin m ↦ unifFinMeasure n) Measurable.of_discrete ht
  have hset :
      {J : Fin m → Fin n |
        (∫ J' : Fin m → Fin n, (wrDistinctCount A J' : ℝ) ∂wrMeasure n m) + t ≤
          (wrDistinctCount A J : ℝ)} =
        {J : Fin m → Fin n |
          t ≤ (wrDistinctCount A J : ℝ) -
            ∫ J' : Fin m → Fin n, (wrDistinctCount A J' : ℝ) ∂wrMeasure n m} := by
    ext J
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hsum_sq : (∑ _k : Fin m, (1 : ℝ) ^ 2) = (m : ℝ) := by simp
  rw [hset]
  change (Measure.pi fun _ : Fin m ↦ unifFinMeasure n).real _ ≤ _
  rw [hsum_sq] at htail
  exact htail

/-- Lower bound `m * #B / n ≤ E[\Sigma^2]` (`Appendix D`, lines 1859–1863). Note that when
`#B = k / 2`, `E[R_B] = m * (k / 2) / n`. -/
theorem integral_permSetCount_le_integral_worSupSq_nonSymmExampleSet {n m : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {A B : Finset (Fin n)} (hdisj : Disjoint A B) (l : ℕ) :
    (m : ℝ) * (#B : ℝ) / (n : ℝ) ≤
      ∫ σ : Equiv.Perm (Fin n), worSupSq hm (nonSymmExampleSet A B l) σ
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      (permSetCount hm B σ : ℝ) ≤ worSupSq hm (nonSymmExampleSet A B l) σ := fun σ ↦ by
    rw [worSupSq_nonSymmExampleSet hm hdisj l σ]
    linarith [le_min (Nat.cast_nonneg (permSetCount hm A σ) : (0 : ℝ) ≤ _)
      (Nat.cast_nonneg l : (0 : ℝ) ≤ _)]
  have h1 := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) hpt
  rw [integral_permSetCount hm B] at h1
  exact h1

/-- Upper bound `E[\widetilde{\Sigma}^2] ≤ m * (#A + #B) / n` (`Appendix D`, lines 1865–1869). -/
theorem integral_wrSupSq_nonSymmExampleSet_le {n m : ℕ} [NeZero n]
    {A B : Finset (Fin n)} (hdisj : Disjoint A B) (l : ℕ) :
    (∫ J : Fin m → Fin n, wrSupSq (nonSymmExampleSet A B l) J ∂wrMeasure n m) ≤
      (m : ℝ) * ((#A : ℝ) + (#B : ℝ)) / (n : ℝ) := by
  have h1 := integral_mono (integrable_wrMeasure (n := n) (m := m) _)
    (integrable_wrMeasure (n := n) (m := m) _) (wrSupSq_nonSymmExampleSet_le (m := m) hdisj l)
  rw [integral_add (integrable_wrMeasure _) (integrable_wrMeasure _),
    integral_wrSetCount A, integral_wrSetCount B] at h1
  rw [mul_add, add_div]; exact h1

/-- Two-sided expectation bound for `Z'` (`Appendix D`, lines 1925–1944):
`|E[Z'] - (m * #A / n - m * #B / n)| ≤ 2 * m * P(W > l)`. -/
theorem abs_integral_wrSup_sub_nonSymmExampleSet_le {n m : ℕ} [NeZero n]
    {A B : Finset (Fin n)} (hdisj : Disjoint A B) (l : ℕ) :
    |(∫ J : Fin m → Fin n, wrSup (nonSymmExampleSet A B l) J ∂wrMeasure n m) -
        ((m : ℝ) * (#A : ℝ) / (n : ℝ) - (m : ℝ) * (#B : ℝ) / (n : ℝ))| ≤
      (2 * (m : ℝ)) * (wrMeasure n m).real {J : Fin m → Fin n | l < wrDistinctCount A J} := by
  have hM : ∀ x ∈ nonSymmExampleSet A B l, ∀ j : Fin n, |x j| ≤ 1 := fun x hx j ↦
    abs_le.mpr (nonSymmExampleSet_mem_Icc hdisj l x hx j)
  have hZ'_bd : ∀ J : Fin m → Fin n,
      -(m : ℝ) ≤ wrSup (nonSymmExampleSet A B l) J ∧
        wrSup (nonSymmExampleSet A B l) J ≤ (m : ℝ) := fun J ↦ by
    refine ⟨?_, wrSup_le_of_mem_Icc (nonSymmExampleSet_mem_Icc hdisj l) J⟩
    have hle := sum_le_wrSup hM ⟨∅, Finset.empty_subset A, Nat.zero_le l, rfl⟩ J
    rw [sum_indicator_sub_indicator ∅ B J] at hle
    have h0 : wrSetCount (∅ : Finset (Fin n)) J = 0 := by simp [wrSetCount]
    have hRB_le : (wrSetCount B J : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    rw [h0, Nat.cast_zero, zero_sub] at hle
    linarith
  have hind :
      (∫ J : Fin m → Fin n, (if l < wrDistinctCount A J then (1 : ℝ) else 0) ∂wrMeasure n m) =
        (wrMeasure n m).real {J : Fin m → Fin n | l < wrDistinctCount A J} := by
    have heq : (fun J : Fin m → Fin n ↦ if l < wrDistinctCount A J then (1 : ℝ) else 0) =
        ({J : Fin m → Fin n | l < wrDistinctCount A J}).indicator 1 := by
      ext J; simp [Set.indicator_apply]
    rw [heq, integral_indicator_one (Set.toFinite _).measurableSet]
  have hlo :
      (m : ℝ) * (#A : ℝ) / (n : ℝ) - (m : ℝ) * (#B : ℝ) / (n : ℝ) -
          (2 * (m : ℝ)) * (wrMeasure n m).real {J : Fin m → Fin n | l < wrDistinctCount A J} ≤
        ∫ J : Fin m → Fin n, wrSup (nonSymmExampleSet A B l) J ∂wrMeasure n m := by
    have hpt : ∀ J : Fin m → Fin n,
        (wrSetCount A J : ℝ) - (wrSetCount B J : ℝ) -
            (2 * (m : ℝ)) * (if l < wrDistinctCount A J then (1 : ℝ) else 0) ≤
          wrSup (nonSymmExampleSet A B l) J := fun J ↦ by
      by_cases hW : wrDistinctCount A J ≤ l
      · rw [wrSup_nonSymmExampleSet_of_distinct_le hW,
          ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hW) h)), mul_zero, sub_zero]
      · push Not at hW
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hW)), mul_one]
        have hRA : (wrSetCount A J : ℝ) ≤ m := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        have hRB : (0 : ℝ) ≤ wrSetCount B J := Nat.cast_nonneg _
        linarith [(hZ'_bd J).1]
    have h1 := integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) hpt
    rw [integral_sub (integrable_wrMeasure _) (integrable_wrMeasure _),
      integral_sub (integrable_wrMeasure _) (integrable_wrMeasure _),
      integral_wrSetCount A, integral_wrSetCount B, integral_const_mul, hind] at h1
    exact h1
  have hhi :
      (∫ J : Fin m → Fin n, wrSup (nonSymmExampleSet A B l) J ∂wrMeasure n m) ≤
        (m : ℝ) * (#A : ℝ) / (n : ℝ) - (m : ℝ) * (#B : ℝ) / (n : ℝ) +
          (2 * (m : ℝ)) * (wrMeasure n m).real {J : Fin m → Fin n | l < wrDistinctCount A J} := by
    have hpt : ∀ J : Fin m → Fin n,
        wrSup (nonSymmExampleSet A B l) J ≤
          (wrSetCount A J : ℝ) - (wrSetCount B J : ℝ) +
            (2 * (m : ℝ)) * (if l < wrDistinctCount A J then (1 : ℝ) else 0) := fun J ↦ by
      by_cases hW : wrDistinctCount A J ≤ l
      · rw [wrSup_nonSymmExampleSet_of_distinct_le hW,
          ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hW) h)), mul_zero, add_zero]
      · push Not at hW
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hW)), mul_one]
        have hRA : (0 : ℝ) ≤ wrSetCount A J := Nat.cast_nonneg _
        have hRB : (wrSetCount B J : ℝ) ≤ m := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        linarith [(hZ'_bd J).2]
    have h1 := integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) hpt
    rw [integral_add (integrable_wrMeasure _) (integrable_wrMeasure _),
      integral_sub (integrable_wrMeasure _) (integrable_wrMeasure _),
      integral_wrSetCount A, integral_wrSetCount B, integral_const_mul, hind] at h1
    exact h1
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Upper bound `E[Z] ≤ l - m * #B / n` (`Appendix D`, line 1947). -/
theorem integral_worSup_nonSymmExampleSet_le {n m : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {A B : Finset (Fin n)} (hdisj : Disjoint A B) (l : ℕ) :
    (∫ σ : Equiv.Perm (Fin n), worSup hm (nonSymmExampleSet A B l) σ
        ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      (l : ℝ) - (m : ℝ) * (#B : ℝ) / (n : ℝ) := by
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      worSup hm (nonSymmExampleSet A B l) σ ≤ (l : ℝ) - (permSetCount hm B σ : ℝ) := fun σ ↦ by
    rw [worSup_nonSymmExampleSet hm hdisj l σ]
    linarith [min_le_right (permSetCount hm A σ : ℝ) (l : ℝ)]
  have h1 := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) hpt
  rw [integral_sub (integrable_const _) (Equiv.Perm.integrable_uniformMeasure _),
    integral_const, probReal_univ, one_smul, integral_permSetCount hm B] at h1
  exact h1

/-- Expectation separation `E[Z'] - E[Z]` in the non-symmetric example (`Appendix D`, line 1958). -/
theorem integral_wrSup_sub_integral_worSup_nonSymmExampleSet_ge {n m : ℕ} [NeZero n]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {A B : Finset (Fin n)} (hdisj : Disjoint A B) (l : ℕ) :
    (m : ℝ) * (#A : ℝ) / (n : ℝ) - (l : ℝ) -
        (2 * (m : ℝ)) * (wrMeasure n m).real {J : Fin m → Fin n | l < wrDistinctCount A J} ≤
      (∫ J : Fin m → Fin n, wrSup (nonSymmExampleSet A B l) J ∂wrMeasure n m) -
        ∫ σ : Equiv.Perm (Fin n), worSup hm (nonSymmExampleSet A B l) σ
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hZ'_ge := (abs_le.mp (abs_integral_wrSup_sub_nonSymmExampleSet_le (m := m) hdisj l)).1
  have hZ_le := integral_worSup_nonSymmExampleSet_le hm hdisj l
  linarith

/-- **Bennett deviation bound applied to the non-symmetric example (`Appendix D`, line 1987)**:
for disjoint `A, B ⊆ Fin n`, `l : ℕ`, `m ≤ n`, and `t ≥ 0`, `Theorem 2.2` (`worSup_bennett`)
directly bounds deviations of `Z` above its true expectation `E[Z]`. -/
theorem worSup_nonSymmExampleSet_bennett {n m : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {A B : Finset (Fin n)} (hdisj : Disjoint A B) (l : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n), worSup hm (nonSymmExampleSet A B l) τ
              ∂Equiv.Perm.uniformMeasure (Fin n)) + t ≤
            worSup hm (nonSymmExampleSet A B l) σ} ≤
      2 * Real.exp (-(t / 36) *
        Real.log (1 + t / (46 *
          ∫ J : Fin m → Fin n, wrSupSq (nonSymmExampleSet A B l) J ∂wrMeasure n m))) :=
  worSup_bennett hm (nonSymmExampleSet_mem_Icc hdisj l) ht

private lemma tendsto_natCast_mul_log_one_sub_inv :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - (n : ℝ)⁻¹)) atTop (𝓝 (-1)) := by
  have hderiv : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  have hinv : Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.neg, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hn0]
  have hslope : Tendsto (fun n : ℕ ↦ -(n : ℝ) * Real.log (1 - (n : ℝ)⁻¹)) atTop (𝓝 (1 : ℝ)) := by
    refine (hderiv.tendsto_slope_zero.comp hinv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, Real.log_one, sub_zero, smul_eq_mul, ← sub_eq_add_neg]
    field_simp [hn0]
  have hneg := hslope.const_mul (-1 : ℝ)
  rw [neg_one_mul] at hneg
  refine hneg.congr' ?_
  filter_upwards with n
  ring

/-- Asymptotic expectation of `W` (`Appendix D`, line 1884): when `m n / n → 1 / 2` and
`#A_n = k n → ∞`, `E[W_n] / k_n → 1 - exp(-1 / 2)`. -/
theorem tendsto_integral_wrDistinctCount_div {m k : ℕ → ℕ} {A : ∀ n : ℕ, Finset (Fin n)}
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)))
    (hcardA : ∀ᶠ n in atTop, #(A n) = k n)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n) :
    Tendsto (fun n : ℕ ↦
      (∫ J : Fin (m n) → Fin n, (wrDistinctCount (A n) J : ℝ) ∂wrMeasure n (m n)) /
        (k n : ℝ)) atTop (𝓝 (1 - Real.exp (-1 / 2))) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ (m n)) atTop (𝓝 (Real.exp (-1 / 2))) := by
    have hexp_arg :
        Tendsto (fun n : ℕ ↦ (m n : ℝ) * Real.log (1 - (n : ℝ)⁻¹)) atTop (𝓝 (-1 / 2)) := by
      have hmul :
          Tendsto (fun n : ℕ ↦ ((m n : ℝ) / (n : ℝ)) * ((n : ℝ) * Real.log (1 - (n : ℝ)⁻¹)))
            atTop (𝓝 (-1 / 2)) := by
        convert hm_tendsto.mul tendsto_natCast_mul_log_one_sub_inv using 2; ring
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    refine ((Real.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : 0 < 1 - (n : ℝ)⁻¹ := by
      have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn)
      linarith
    simp only [Function.comp_apply]
    rw [← Real.rpow_natCast (1 - (n : ℝ)⁻¹) (m n), Real.rpow_def_of_pos hpos, mul_comm]
  refine (tendsto_const_nhds.sub hpow).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hcardA, hk_pos] with n hn hA hk
  have : NeZero n := ⟨by omega⟩
  rw [integral_wrDistinctCount (A n), hA]
  have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne]

private lemma exp_neg_half_gt_three_fifths : (3 / 5 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
  have h1 : (31 / 32 : ℝ) ≤ Real.exp (-1 / 32 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 32 : ℝ)]
  have h16 : (31 / 32 : ℝ) ^ 16 ≤ Real.exp (-1 / 32 : ℝ) ^ 16 :=
    pow_le_pow_left₀ (by norm_num) h1 16
  rw [← Real.exp_nat_mul] at h16
  have heq : (↑(16 : ℕ) : ℝ) * (-1 / 32 : ℝ) = -1 / 2 := by norm_num
  rw [heq] at h16
  have hnum : (3 / 5 : ℝ) < (31 / 32 : ℝ) ^ 16 := by norm_num
  linarith

/-- Asymptotic Azuma vanishing of `2 * m_n * P(W_n > l_n)` (`Appendix D`, lines 1921–1934):
for `m_n / n → 1/2`, `#A_n = k_n` with `k_n ≥ c₀ n^(1/2 + ε)` (`c₀, ε > 0`), and
`l_n / k_n → (1 - exp(-1/2) + 1/2) / 2`, we have `2 * m_n * P(W_n > l_n) → 0`. -/
theorem tendsto_two_mul_m_mul_prob_wrDistinctCount_gt {m k l : ℕ → ℕ}
    {A : ∀ n : ℕ, Finset (Fin n)}
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)))
    (hcardA : ∀ᶠ n in atTop, #(A n) = k n)
    (hk_growth : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤ (k n : ℝ))
    (hl_tendsto : Tendsto (fun n : ℕ ↦ (l n : ℝ) / (k n : ℝ)) atTop
      (𝓝 ((1 - Real.exp (-1 / 2) + 1 / 2) / 2))) :
    Tendsto (fun n : ℕ ↦
      (2 * (m n : ℝ)) *
        (wrMeasure n (m n)).real {J : Fin (m n) → Fin n | l n < wrDistinctCount (A n) J})
      atTop (𝓝 0) := by
  obtain ⟨c₀, hc₀, ε, hε, hk_lb⟩ := hk_growth
  have hk_pos : ∀ᶠ n : ℕ in atTop, 0 < k n := by
    filter_upwards [eventually_ge_atTop 1, hk_lb] with n hn hkn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast show (0 : ℝ) < (k n : ℝ) from lt_of_lt_of_le (by positivity) hkn
  have hEW := tendsto_integral_wrDistinctCount_div hm_tendsto hcardA hk_pos
  have hgap_lim :
      Tendsto (fun n : ℕ ↦
          ((l n : ℝ) -
            ∫ J : Fin (m n) → Fin n, (wrDistinctCount (A n) J : ℝ) ∂wrMeasure n (m n)) /
            (k n : ℝ))
        atTop (𝓝 ((Real.exp (-1 / 2) - 1 / 2) / 2)) := by
    have hsub := hl_tendsto.sub hEW
    have heq_lim :
        (1 - Real.exp (-1 / 2) + 1 / 2) / 2 - (1 - Real.exp (-1 / 2)) =
          (Real.exp (-1 / 2) - 1 / 2) / 2 := by ring
    rw [heq_lim] at hsub
    refine hsub.congr' ?_
    filter_upwards [hk_pos] with n hk
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk_ne]
  have hgap_pos : (0 : ℝ) < (Real.exp (-1 / 2) - 1 / 2) / 2 := by
    linarith [exp_neg_half_gt_three_fifths]
  set δ : ℝ := (Real.exp (-1 / 2) - 1 / 2) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hev_gap : ∀ᶠ n : ℕ in atTop,
      δ * (k n : ℝ) ≤ (l n : ℝ) -
        ∫ J : Fin (m n) → Fin n, (wrDistinctCount (A n) J : ℝ) ∂wrMeasure n (m n) := by
    have h1 := hgap_lim
      (Ioi_mem_nhds (by dsimp only [δ]; linarith : δ < (Real.exp (-1 / 2) - 1 / 2) / 2))
    filter_upwards [h1, hk_pos] with n hn hk
    exact (le_div_iff₀ (by exact_mod_cast hk)).mp (le_of_lt hn)
  have hev_m : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) * (n : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ (n : ℝ) := by
    have h1 := hm_tendsto (Ioo_mem_nhds
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [h1, eventually_ge_atTop 1] with n hn hge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hge
    exact ⟨(le_div_iff₀ hn_pos).mp (le_of_lt hn.1), (div_le_one hn_pos).mp (le_of_lt hn.2)⟩
  set a_const : ℝ := 2 * δ ^ 2 * c₀ ^ 2
  have ha_pos : 0 < a_const := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      (2 * (m n : ℝ)) *
          (wrMeasure n (m n)).real {J : Fin (m n) → Fin n | l n < wrDistinctCount (A n) J} ≤
        2 * (n : ℝ) * Real.exp (-a_const * (n : ℝ) ^ (2 * ε)) := by
    filter_upwards [eventually_ge_atTop 4, hev_m, hev_gap, hk_lb] with n hn ⟨hm_lo, hm_hi⟩ hgap hkn
    have : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm1 : 1 ≤ m n := by
      have : (1 : ℝ) ≤ (m n : ℝ) := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact_mod_cast this
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm1
    have hsub :
        {J : Fin (m n) → Fin n | l n < wrDistinctCount (A n) J} ⊆
          {J : Fin (m n) → Fin n |
            (∫ J' : Fin (m n) → Fin n, (wrDistinctCount (A n) J' : ℝ) ∂wrMeasure n (m n)) +
                δ * (k n : ℝ) ≤
              (wrDistinctCount (A n) J : ℝ)} := fun J hJ ↦ by
      simp only [Set.mem_ofPred_eq] at hJ ⊢
      have hJ' : (l n : ℝ) + 1 ≤ (wrDistinctCount (A n) J : ℝ) := by exact_mod_cast hJ
      linarith
    have hprob := (measureReal_mono hsub).trans
      (wrDistinctCount_tail_le_exp hm1 (A n) (t := δ * (k n : ℝ)) (by positivity))
    have hpow_ge : c₀ ^ 2 * (n : ℝ) ^ (1 + 2 * ε) ≤ (k n : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hkn 2
      have hrew : (c₀ * (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) ^ 2 = c₀ ^ 2 * (n : ℝ) ^ (1 + 2 * ε) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 / 2 : ℝ) + ε)) 2,
          ← Real.rpow_mul hn_pos.le]
        congr 2; ring
      linarith
    have hexp_le :
        -2 * (δ * (k n : ℝ)) ^ 2 / (m n : ℝ) ≤ -a_const * (n : ℝ) ^ (2 * ε) := by
      have hnum : a_const * (n : ℝ) ^ (2 * ε) * (n : ℝ) ≤ 2 * δ ^ 2 * (k n : ℝ) ^ 2 := by
        have hrpow : (n : ℝ) ^ (2 * ε) * (n : ℝ) = (n : ℝ) ^ (1 + 2 * ε) := by
          conv_rhs => rw [Real.rpow_add hn_pos, Real.rpow_one]
          ring
        dsimp only [a_const]
        nlinarith [hpow_ge, hrpow]
      have hdiv2 := ((le_div_iff₀ hn_pos).mpr hnum).trans
        (div_le_div_of_nonneg_left (by positivity) hm_pos hm_hi)
      have hrew : -2 * (δ * (k n : ℝ)) ^ 2 / (m n : ℝ) =
          -(2 * δ ^ 2 * (k n : ℝ) ^ 2 / (m n : ℝ)) := by ring
      linarith
    calc
      (2 * (m n : ℝ)) *
          (wrMeasure n (m n)).real {J : Fin (m n) → Fin n | l n < wrDistinctCount (A n) J}
          ≤ (2 * (n : ℝ)) * Real.exp (-2 * (δ * (k n : ℝ)) ^ 2 / (m n : ℝ)) :=
            mul_le_mul (by linarith) hprob measureReal_nonneg (by positivity)
      _ ≤ 2 * (n : ℝ) * Real.exp (-a_const * (n : ℝ) ^ (2 * ε)) := by
            have := Real.exp_le_exp.mpr hexp_le; nlinarith
  have hvanish :
      Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.exp (-a_const * (n : ℝ) ^ (2 * ε))) atTop (𝓝 0) := by
    let N : ℕ := Nat.ceil (1 / (2 * ε))
    have hN : (1 : ℝ) ≤ (N : ℝ) * (2 * ε) := (div_le_iff₀ (by positivity : 0 < 2 * ε)).mp
      (Nat.le_ceil _)
    have hpoly : Tendsto (fun x : ℝ ↦ x ^ N * Real.exp (-a_const * x)) atTop (𝓝 0) := by
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
        (tendsto_id.const_mul_atTop ha_pos)).const_mul (a_const ^ N)⁻¹
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_apply, id_eq, mul_pow]
      field_simp [ha_pos.ne']
    have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * ε)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < 2 * ε)).comp tendsto_natCast_atTop_atTop
    have hmain : Tendsto (fun n : ℕ ↦
        2 * ((n : ℝ) ^ (2 * ε)) ^ N * Real.exp (-a_const * (n : ℝ) ^ (2 * ε))) atTop (𝓝 0) := by
      simpa [mul_assoc] using (hpoly.comp hrpow_top).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_le : (n : ℝ) ≤ ((n : ℝ) ^ (2 * ε)) ^ N := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (2 * ε)) N, ← Real.rpow_mul (by linarith)]
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hexp_nn : 0 ≤ Real.exp (-a_const * (n : ℝ) ^ (2 * ε)) := (Real.exp_pos _).le
    nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvanish
    (Eventually.of_forall fun n ↦ by positivity) hbound

/-- Asymptotic expectation `E[Z'_n] / k_n → 1 / 4` (`Appendix D`, line 1943). -/
theorem tendsto_integral_wrSup_nonSymmExampleSet_div {m k l : ℕ → ℕ}
    {A B : ∀ n : ℕ, Finset (Fin n)}
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)))
    (hdisj : ∀ᶠ n in atTop, Disjoint (A n) (B n))
    (hcardA : ∀ᶠ n in atTop, #(A n) = k n)
    (hcardB_tendsto : Tendsto (fun n : ℕ ↦ (#(B n) : ℝ) / (k n : ℝ)) atTop (𝓝 (1 / 2)))
    (hk_growth : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤ (k n : ℝ))
    (hl_tendsto : Tendsto (fun n : ℕ ↦ (l n : ℝ) / (k n : ℝ)) atTop
      (𝓝 ((1 - Real.exp (-1 / 2) + 1 / 2) / 2))) :
    Tendsto (fun n : ℕ ↦
      (∫ J : Fin (m n) → Fin n,
        wrSup (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n)) / (k n : ℝ))
      atTop (𝓝 (1 / 4)) := by
  obtain ⟨c₀, hc₀, ε, hε, hk_lb⟩ := hk_growth
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hk_lb
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 / 2 : ℝ) + ε)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc₀)
  have hk_pos : ∀ᶠ n : ℕ in atTop, 0 < k n := by
    filter_upwards [hk_top (Ioi_mem_atTop (0 : ℝ))] with n hn
    exact_mod_cast show (0 : ℝ) < (k n : ℝ) from hn
  have hvan := tendsto_two_mul_m_mul_prob_wrDistinctCount_gt hm_tendsto hcardA
    ⟨c₀, hc₀, ε, hε, hk_lb⟩ hl_tendsto
  have herr :
      Tendsto (fun n : ℕ ↦
        ((∫ J : Fin (m n) → Fin n,
            wrSup (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n)) -
          ((m n : ℝ) * (#(A n) : ℝ) / (n : ℝ) - (m n : ℝ) * (#(B n) : ℝ) / (n : ℝ))) /
          (k n : ℝ))
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦
        (2 * (m n : ℝ) *
          (wrMeasure n (m n)).real {J | l n < wrDistinctCount (A n) J}) / (k n : ℝ))
        atTop (𝓝 0) := by simpa using hvan.div_atTop hk_top
    have hneg0 : Tendsto (fun n : ℕ ↦
        -((2 * (m n : ℝ) *
          (wrMeasure n (m n)).real {J | l n < wrDistinctCount (A n) J}) / (k n : ℝ)))
        atTop (𝓝 0) := by simpa using h0.const_mul (-1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg0 h0 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hdisj, hk_pos] with n hn hd hk
      have : NeZero n := ⟨by omega⟩
      have hb := (abs_le.mp (abs_integral_wrSup_sub_nonSymmExampleSet_le (m := m n) hd (l n))).1
      simpa [neg_div] using div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ (k n : ℝ))
    · filter_upwards [eventually_ge_atTop 1, hdisj, hk_pos] with n hn hd hk
      have : NeZero n := ⟨by omega⟩
      have hb := (abs_le.mp (abs_integral_wrSup_sub_nonSymmExampleSet_le (m := m n) hd (l n))).2
      exact div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ (k n : ℝ))
  have hbase :
      Tendsto (fun n : ℕ ↦
        ((m n : ℝ) * (#(A n) : ℝ) / (n : ℝ) - (m n : ℝ) * (#(B n) : ℝ) / (n : ℝ)) / (k n : ℝ))
        atTop (𝓝 (1 / 4)) := by
    have hA_lim : Tendsto (fun n : ℕ ↦ (#(A n) : ℝ) / (k n : ℝ)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hcardA, hk_pos] with n hA hk
      rw [hA, div_self (Nat.cast_ne_zero.mpr hk.ne')]
    have hdiff := (hm_tendsto.mul hA_lim).sub (hm_tendsto.mul hcardB_tendsto)
    have hlim_val : (1 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [hlim_val] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hk_pos] with n hn hk
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hn_ne, hk_ne]
  have hsum := herr.add hbase
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hk_pos] with n hk
  have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne]; ring

/-- Asymptotic expectation separation `E[Z'_n] - E[Z_n] ≥ 0.05 * k_n` (`Appendix D`,
lines 1957–1965). -/
theorem eventually_integral_wrSup_sub_worSup_nonSymmExampleSet_ge {m k l : ℕ → ℕ}
    {A B : ∀ n : ℕ, Finset (Fin n)}
    (hm : ∀ᶠ n in atTop, m n ≤ n)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)))
    (hdisj : ∀ᶠ n in atTop, Disjoint (A n) (B n))
    (hcardA : ∀ᶠ n in atTop, #(A n) = k n)
    (hcardB_tendsto : Tendsto (fun n : ℕ ↦ (#(B n) : ℝ) / (k n : ℝ)) atTop (𝓝 (1 / 2)))
    (hk_growth : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤ (k n : ℝ))
    (hl_tendsto : Tendsto (fun n : ℕ ↦ (l n : ℝ) / (k n : ℝ)) atTop
      (𝓝 ((1 - Real.exp (-1 / 2) + 1 / 2) / 2))) :
    ∀ᶠ n in atTop,
      ∀ [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))],
      ∃ (hm_n : m n ≤ n),
        (0.05 : ℝ) * (k n : ℝ) ≤
          (∫ J : Fin (m n) → Fin n,
              wrSup (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n)) -
            (∫ σ : Equiv.Perm (Fin n),
              worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) σ
                ∂Equiv.Perm.uniformMeasure (Fin n)) := by
  obtain ⟨c₀, hc₀, ε, hε, hk_lb⟩ := hk_growth
  have hk_pos : ∀ᶠ n : ℕ in atTop, 0 < k n := by
    filter_upwards [eventually_ge_atTop 1, hk_lb] with n hn hkn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast show (0 : ℝ) < (k n : ℝ) from lt_of_lt_of_le (by positivity) hkn
  have hZ' := tendsto_integral_wrSup_nonSymmExampleSet_div hm_tendsto hdisj hcardA
    hcardB_tendsto ⟨c₀, hc₀, ε, hε, hk_lb⟩ hl_tendsto
  have hRB : Tendsto (fun n : ℕ ↦ ((m n : ℝ) * (#(B n) : ℝ) / (n : ℝ)) / (k n : ℝ))
      atTop (𝓝 (1 / 4)) := by
    have hmul := hm_tendsto.mul hcardB_tendsto
    have hval : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [hval] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hk_pos] with n hn hk
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hn_ne, hk_ne]
  have hlb_lim :
      Tendsto (fun n : ℕ ↦
        ((∫ J : Fin (m n) → Fin n,
            wrSup (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n)) -
          ((l n : ℝ) - (m n : ℝ) * (#(B n) : ℝ) / (n : ℝ))) / (k n : ℝ))
        atTop (𝓝 ((1 / 2 : ℝ) * (Real.exp (-1 / 2) - 1 / 2))) := by
    have h1 := (hZ'.sub hl_tendsto).add hRB
    have hval : (1 / 4 : ℝ) - (1 - Real.exp (-1 / 2) + 1 / 2) / 2 + 1 / 4 =
        (1 / 2 : ℝ) * (Real.exp (-1 / 2) - 1 / 2) := by ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [hk_pos] with n hk
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk_ne]; ring
  have h05_lt : (0.05 : ℝ) < (1 / 2 : ℝ) * (Real.exp (-1 / 2) - 1 / 2) := by
    linarith [exp_neg_half_gt_three_fifths]
  filter_upwards [hm, hdisj, hk_pos, hlb_lim (Ioi_mem_nhds h05_lt)] with n hm_n hd hk hlb
  intro _ _
  refine ⟨hm_n, ?_⟩
  have h1 := (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < (k n : ℝ))).mp (le_of_lt hlb)
  linarith [integral_worSup_nonSymmExampleSet_le hm_n hd (l n)]

/-- Exponential Bennett tail bound at `t = α * k_n` (`Appendix D`, lines 2000–2007):
for any `α > 0`, there exists `c'' > 0` such that eventually
`P(Z_n ≥ E[Z_n] + α * k_n) ≤ 2 * exp(-c'' * α * k_n)`. -/
theorem exists_worSup_nonSymmExampleSet_bennett_asymptotic {m k l : ℕ → ℕ}
    {A B : ∀ n : ℕ, Finset (Fin n)}
    (hm : ∀ᶠ n in atTop, m n ≤ n)
    (hdisj : ∀ᶠ n in atTop, Disjoint (A n) (B n))
    (hcardA : ∀ᶠ n in atTop, #(A n) = k n)
    (hcardB_le : ∀ᶠ n in atTop, #(B n) ≤ k n / 2)
    (hk_pos : ∀ᶠ n in atTop, 0 < k n)
    {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop,
        ∀ [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))],
        ∃ (hm_n : m n ≤ n),
          (Equiv.Perm.uniformMeasure (Fin n)).real
              {σ : Equiv.Perm (Fin n) |
                (∫ τ : Equiv.Perm (Fin n),
                    worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) τ
                      ∂Equiv.Perm.uniformMeasure (Fin n)) + α * (k n : ℝ) ≤
                  worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) σ} ≤
            2 * Real.exp (-c * α * (k n : ℝ)) := by
  let c : ℝ := (1 / 36 : ℝ) * Real.log (1 + α / 69)
  refine ⟨c, mul_pos (by norm_num) (Real.log_pos (by linarith)), ?_⟩
  filter_upwards [eventually_ge_atTop 1, hm, hdisj, hcardA, hcardB_le, hk_pos] with
    n hn hm_n hd hA hB hk
  intro _ _
  refine ⟨hm_n, ?_⟩
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos' : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk
  have hb := worSup_nonSymmExampleSet_bennett hm_n hd (l n) (t := α * (k n : ℝ)) (by positivity)
  have hV_nn : 0 ≤ ∫ J : Fin (m n) → Fin n,
      wrSupSq (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n) :=
    integral_nonneg fun J ↦ wrSupSq_nonneg
      (fun x hx j ↦ abs_le.mpr (nonSymmExampleSet_mem_Icc hd (l n) x hx j)) J
  have hV_le : (∫ J : Fin (m n) → Fin n,
      wrSupSq (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n)) ≤
      (3 / 2 : ℝ) * (k n : ℝ) := by
    have h1 := integral_wrSupSq_nonSymmExampleSet_le (m := m n) hd (l n)
    have hA' : (#(A n) : ℝ) = (k n : ℝ) := by exact_mod_cast hA
    have hB' : (#(B n) : ℝ) ≤ (k n : ℝ) / 2 := by
      have hB1 : (#(B n) : ℝ) ≤ ((k n / 2 : ℕ) : ℝ) := by exact_mod_cast hB
      have hB2 : (2 : ℝ) * ((k n / 2 : ℕ) : ℝ) ≤ (k n : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.div_mul_le_self (k n) 2 : 2 * (k n / 2) ≤ k n)
      linarith
    have hm_le' : (m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_n
    have hnum : (m n : ℝ) * ((#(A n) : ℝ) + (#(B n) : ℝ)) ≤ (n : ℝ) * ((3 / 2 : ℝ) * (k n : ℝ)) :=
      mul_le_mul hm_le' (by linarith) (by positivity) hn_pos.le
    have hdiv_le := div_le_div_of_nonneg_right hnum hn_pos.le
    have hsimp : (n : ℝ) * ((3 / 2 : ℝ) * (k n : ℝ)) / (n : ℝ) = (3 / 2 : ℝ) * (k n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  rcases eq_or_lt_of_le hV_nn with h0 | hpos
  · have hsum0 : ∑ J : Fin (m n) → Fin n,
        wrSupSq (nonSymmExampleSet (A n) (B n) (l n)) J = 0 := by
      have hi := h0.symm
      have hn_m_ne : ((n : ℝ) ^ (m n))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hn_pos.ne')
      rw [integral_wrMeasure, mul_eq_zero, or_iff_right hn_m_ne] at hi
      exact hi
    have hJ0 : ∀ J : Fin (m n) → Fin n,
        wrSupSq (nonSymmExampleSet (A n) (B n) (l n)) J = 0 := fun J ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun J' _ ↦
        wrSupSq_nonneg (fun x hx j ↦ abs_le.mpr (nonSymmExampleSet_mem_Icc hd (l n) x hx j))
          J').mp hsum0 J (Finset.mem_univ J)
    have hwor0 : ∀ σ : Equiv.Perm (Fin n),
        worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) σ = 0 := fun σ ↦ by
      have hM : ∀ x ∈ nonSymmExampleSet (A n) (B n) (l n), ∀ j : Fin n, |x j| ≤ 1 :=
        fun x hx j ↦ abs_le.mpr (nonSymmExampleSet_mem_Icc hd (l n) x hx j)
      have hImg :
          (fun x : Fin n → ℝ ↦ ∑ k : Fin (m n), x (σ (Fin.castLE hm_n k))) ''
            nonSymmExampleSet (A n) (B n) (l n) = {0} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          have hle0 : (∑ k : Fin (m n), x (σ (Fin.castLE hm_n k)) ^ 2) ≤ 0 := by
            have hle := sum_sq_le_wrSupSq hM hx (fun k ↦ σ (Fin.castLE hm_n k))
            linarith [hJ0 (fun k ↦ σ (Fin.castLE hm_n k))]
          have hpt0 : ∀ k : Fin (m n), x (σ (Fin.castLE hm_n k)) = 0 := fun k ↦ by
            have hsq0 : x (σ (Fin.castLE hm_n k)) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
                (le_antisymm hle0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) k (Finset.mem_univ k)
            exact sq_eq_zero_iff.mp hsq0
          exact Finset.sum_eq_zero fun k _ ↦ hpt0 k
        · intro hy
          obtain ⟨x₀, hx₀⟩ := nonSymmExampleSet_nonempty (A n) (B n) (l n)
          refine ⟨x₀, hx₀, ?_⟩
          have hle0 : (∑ k : Fin (m n), x₀ (σ (Fin.castLE hm_n k)) ^ 2) ≤ 0 := by
            have hle := sum_sq_le_wrSupSq hM hx₀ (fun k ↦ σ (Fin.castLE hm_n k))
            linarith [hJ0 (fun k ↦ σ (Fin.castLE hm_n k))]
          have hpt0 : ∀ k : Fin (m n), x₀ (σ (Fin.castLE hm_n k)) = 0 := fun k ↦ by
            have hsq0 : x₀ (σ (Fin.castLE hm_n k)) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
                (le_antisymm hle0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) k (Finset.mem_univ k)
            exact sq_eq_zero_iff.mp hsq0
          rw [hy]; exact Finset.sum_eq_zero fun k _ ↦ hpt0 k
      rw [worSup_def, hImg, csSup_singleton]
    have hemp :
        {σ : Equiv.Perm (Fin n) |
          (∫ τ : Equiv.Perm (Fin n),
              worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) τ
                ∂Equiv.Perm.uniformMeasure (Fin n)) + α * (k n : ℝ) ≤
            worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) σ} = ∅ := by
      ext σ; simp only [hwor0, integral_zero, zero_add, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      positivity
    rw [hemp, measureReal_empty]; positivity
  · have hlog_le :
        Real.log (1 + α / 69) ≤
          Real.log (1 + α * (k n : ℝ) /
            (46 * ∫ J : Fin (m n) → Fin n,
              wrSupSq (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n))) := by
      refine Real.log_le_log (by positivity) (add_le_add_right ?_ 1)
      have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ α * (k n : ℝ))
        (by positivity) (by linarith : 46 * ∫ J : Fin (m n) → Fin n,
          wrSupSq (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n) ≤ 69 * (k n : ℝ))
      have h2 : α * (k n : ℝ) / (69 * (k n : ℝ)) = α / 69 := by field_simp [hk_pos'.ne']
      linarith
    have hexp_le :
        -(α * (k n : ℝ) / 36) *
            Real.log (1 + α * (k n : ℝ) / (46 * ∫ J : Fin (m n) → Fin n,
              wrSupSq (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n))) ≤
          -c * α * (k n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ α * (k n : ℝ) / 36)
      dsimp only [c]; linarith
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

private lemma nonSymmWitness_hm_lim :
    Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hlo : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) - (n : ℝ)⁻¹ ≤ ((n / 2 : ℕ) : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have hle : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + 1 := by linarith
    have hd := div_le_div_of_nonneg_right hle hn_pos.le
    rw [mul_div_cancel_right₀ _ hn_pos.ne', add_div, one_div (n : ℝ)] at hd
    exact sub_le_iff_le_add.mpr hd
  have hhi : ∀ᶠ n : ℕ in atTop, ((n / 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    rw [div_le_iff₀ hn_pos]; linarith
  have hinv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds hlo hhi

private lemma nonSymmWitness_hk_le :
    ∀ᶠ n : ℕ in atTop,
      2 * Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ)) +
        (2 * Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ))) / 2 ≤ n := by
  filter_upwards [eventually_ge_atTop 256] with n hn
  have h4 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hex : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hex, Real.rpow_natCast]
  have hle_rpow : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) / 4 := by
    have hpow4 : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ ((n : ℝ) / 4) ^ 4 := by
      have hcmp : (n : ℝ) ^ 3 * 256 ≤ (n : ℝ) ^ 4 := by
        calc
          (n : ℝ) ^ 3 * 256 ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (n : ℝ) ^ 4 := by ring
      rw [hn4]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
  have hfl := (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (3 / 4 : ℝ))).trans hle_rpow
  have h2 : 2 * (2 * Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ))) ≤ n := by
    exact_mod_cast (by push_cast; linarith :
      (2 * (2 * Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ)) : ℕ) : ℝ) ≤ n)
  omega

private lemma nonSymmWitness_hk_lb :
    ∀ᶠ n : ℕ in atTop,
      1 * (n : ℝ) ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ)) ≤
        ((2 * Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ)) : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hn' : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow4 : (2 : ℝ) ^ 4 ≤ ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hex : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hex, Real.rpow_natCast]
      have hn3 : (16 : ℝ) ≤ (n : ℝ) ^ 3 := by
        calc
          (16 : ℝ) ≤ (n : ℝ) := hn'
          _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
          _ = (n : ℝ) ^ 3 := by ring
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num)
      (Real.rpow_nonneg (Nat.cast_nonneg n) (3 / 4 : ℝ)) hpow4
  have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (3 / 4 : ℝ))
  have h3 : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
  rw [h3, one_mul]; push_cast; linarith

private lemma nonSymmWitness_cardA (n k : ℕ) (hk : k ≤ n) :
    #(Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) = k := by
  have hbij : #(Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) = #(Finset.range k) :=
    Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hk⟩,
        by simp [Finset.mem_range.mp hj], rfl⟩)
  rw [hbij, Finset.card_range]

private lemma nonSymmWitness_cardB (n k : ℕ) (hk : k + k / 2 ≤ n) :
    #(Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < k + k / 2)) = k / 2 := by
  have hbij :
      #(Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < k + k / 2)) =
        #(Finset.range (k / 2)) :=
    Finset.card_bij (fun i _ ↦ i.1 - k)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        refine ⟨⟨k + j, by omega⟩, ?_, by change (k + j) - k = j; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
  rw [hbij, Finset.card_range]

private lemma nonSymmWitness_hl_lim {k : ℕ → ℕ}
    (hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (Nat.floor ((k n : ℝ) * ((1 - Real.exp (-1 / 2) + 1 / 2) / 2)) : ℝ) / (k n : ℝ))
      atTop (𝓝 ((1 - Real.exp (-1 / 2) + 1 / 2) / 2)) := by
  set θ : ℝ := (1 - Real.exp (-1 / 2) + 1 / 2) / 2
  have hθ_nn : 0 ≤ θ := by
    have h1 : Real.exp (-1 / 2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp only [θ]; linarith
  have hlo : ∀ᶠ n : ℕ in atTop,
      θ - (k n : ℝ)⁻¹ ≤ (Nat.floor ((k n : ℝ) * θ) : ℝ) / (k n : ℝ) := by
    filter_upwards [hk_top (Ioi_mem_atTop (0 : ℝ))] with n hk
    have hk_pos : (0 : ℝ) < (k n : ℝ) := hk
    have hlt := Nat.lt_floor_add_one ((k n : ℝ) * θ)
    have hdiv := div_le_div_of_nonneg_right hlt.le hk_pos.le
    rw [mul_div_cancel_left₀ _ hk_pos.ne', add_div, one_div (k n : ℝ)] at hdiv
    exact sub_le_iff_le_add.mpr hdiv
  have hhi : ∀ᶠ n : ℕ in atTop, (Nat.floor ((k n : ℝ) * θ) : ℝ) / (k n : ℝ) ≤ θ := by
    filter_upwards [hk_top (Ioi_mem_atTop (0 : ℝ))] with n hk
    rw [div_le_iff₀ hk]
    simpa [mul_comm] using Nat.floor_le (mul_nonneg hk.le hθ_nn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hk_top.inv_tendsto_atTop) tendsto_const_nhds hlo hhi

/-- Explicit parameter sequences `m_n = n / 2`, `k_n = 2 * ⌊n^(3/4)⌋`,
`l_n = ⌊k_n * (1 - exp(-1/2) + 1/2) / 2⌋`, and disjoint intervals `A_n, B_n ⊆ Fin n` witnessing
unconditional joint satisfiability of the asymptotic `Appendix D` specialization. -/
theorem exists_nonSymmExample_asymptotic_witness :
    ∃ (m k l : ℕ → ℕ) (A B : ∀ n : ℕ, Finset (Fin n)),
      (∀ᶠ n in atTop, m n ≤ n) ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) ∧
      (∀ᶠ n in atTop, Disjoint (A n) (B n)) ∧
      (∀ᶠ n in atTop, #(A n) = k n) ∧
      (∀ᶠ n in atTop, #(B n) = k n / 2) ∧
      Tendsto (fun n : ℕ ↦ (l n : ℝ) / (k n : ℝ)) atTop
        (𝓝 ((1 - Real.exp (-1 / 2) + 1 / 2) / 2)) ∧
      (∀ᶠ n in atTop,
        ∀ [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))],
        ∃ (hm_n : m n ≤ n),
          (0.05 : ℝ) * (k n : ℝ) ≤
            (∫ J : Fin (m n) → Fin n,
                wrSup (nonSymmExampleSet (A n) (B n) (l n)) J ∂wrMeasure n (m n)) -
              (∫ σ : Equiv.Perm (Fin n),
                worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) σ
                  ∂Equiv.Perm.uniformMeasure (Fin n))) ∧
      (∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n in atTop,
          ∀ [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))],
          ∃ (hm_n : m n ≤ n),
            (Equiv.Perm.uniformMeasure (Fin n)).real
                {σ : Equiv.Perm (Fin n) |
                  (∫ τ : Equiv.Perm (Fin n),
                      worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) τ
                        ∂Equiv.Perm.uniformMeasure (Fin n)) + α * (k n : ℝ) ≤
                    worSup hm_n (nonSymmExampleSet (A n) (B n) (l n)) σ} ≤
              2 * Real.exp (-c * α * (k n : ℝ))) := by
  let m : ℕ → ℕ := fun n ↦ n / 2
  let k : ℕ → ℕ := fun n ↦ 2 * Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ))
  let θ : ℝ := (1 - Real.exp (-1 / 2) + 1 / 2) / 2
  let l : ℕ → ℕ := fun n ↦ Nat.floor ((k n : ℝ) * θ)
  let A : ∀ n : ℕ, Finset (Fin n) := fun n ↦ Finset.univ.filter (fun i : Fin n ↦ i.1 < k n)
  let B : ∀ n : ℕ, Finset (Fin n) :=
    fun n ↦ Finset.univ.filter (fun i : Fin n ↦ k n ≤ i.1 ∧ i.1 < k n + k n / 2)
  have hm_le : ∀ᶠ n in atTop, m n ≤ n := Eventually.of_forall fun n ↦ Nat.div_le_self n 2
  have hdisj : ∀ᶠ n in atTop, Disjoint (A n) (B n) := Eventually.of_forall fun n ↦ by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    omega
  have hcardA : ∀ᶠ n in atTop, #(A n) = k n := by
    filter_upwards [nonSymmWitness_hk_le] with n hn
    dsimp only [A, k] at hn ⊢
    exact nonSymmWitness_cardA n _ (by omega)
  have hcardB : ∀ᶠ n in atTop, #(B n) = k n / 2 := by
    filter_upwards [nonSymmWitness_hk_le] with n hn
    dsimp only [B, k] at hn ⊢
    exact nonSymmWitness_cardB n _ hn
  have hk_growth : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) ≤ (k n : ℝ) :=
    ⟨1, one_pos, 1 / 4, by norm_num, nonSymmWitness_hk_lb⟩
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop nonSymmWitness_hk_lb
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) + 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop one_pos)
  have hl_lim : Tendsto (fun n : ℕ ↦ (l n : ℝ) / (k n : ℝ)) atTop (𝓝 θ) :=
    nonSymmWitness_hl_lim hk_top
  have hcardB_tendsto : Tendsto (fun n : ℕ ↦ (#(B n) : ℝ) / (k n : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcardB, hk_top (Ioi_mem_atTop (0 : ℝ))] with n hB hk
    rw [hB]
    have hdiv2 : ((k n / 2 : ℕ) : ℝ) = (k n : ℝ) / 2 := by
      dsimp only [k]; rw [Nat.mul_div_right _ (by norm_num)]; push_cast; ring
    rw [hdiv2]; field_simp [hk.ne']
  have hcardB_le : ∀ᶠ n in atTop, #(B n) ≤ k n / 2 := by
    filter_upwards [hcardB] with n hB; omega
  have hk_pos : ∀ᶠ n : ℕ in atTop, 0 < k n := by
    filter_upwards [hk_top (Ioi_mem_atTop (0 : ℝ))] with n hn
    exact_mod_cast show (0 : ℝ) < (k n : ℝ) from hn
  exact ⟨m, k, l, A, B, hm_le, nonSymmWitness_hm_lim, hdisj, hcardA, hcardB, hl_lim,
    eventually_integral_wrSup_sub_worSup_nonSymmExampleSet_ge
      hm_le nonSymmWitness_hm_lim hdisj hcardA hcardB_tendsto hk_growth hl_lim,
    fun _ hα ↦ exists_worSup_nonSymmExampleSet_bennett_asymptotic
      hm_le hdisj hcardA hcardB_le hk_pos hα⟩

end AppendixDExample

/-! ### 2. Concrete intended-domain non-vacuity and `Remark 3.2` witnesses -/

section ConcreteWitnesses

/-- Concrete `4 × 4` non-centered matrix `a i j = if i = j then 1 else 0` (`a i j ∈ [0, 1]`). -/
@[expose] def witnessMat4 (i j : Fin 4) : ℝ :=
  if i = j then 1 else 0

theorem witnessMat4_mem_Icc_zero_one (i j : Fin 4) :
    witnessMat4 i j ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [witnessMat4]
  split_ifs <;> norm_num

theorem witnessMat4_mem_Icc (i j : Fin 4) :
    witnessMat4 i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := witnessMat4_mem_Icc_zero_one i j
  exact ⟨by linarith [h.1], h.2⟩

/-- Explicit `Fin 4` matrix witnessing that `doubleCenterMatrix` of a `[0, 1]`-valued matrix
can achieve `|-9/8| > 1` (and `|-9/4| > 2` on `[-1, 1]`), matching `Remark 3.2` (`line 754`). -/
@[expose] def remark32CounterexampleMat (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j ≠ 0 then 1
  else if i ≠ 0 ∧ j = 0 then 1
  else 0

theorem remark32CounterexampleMat_mem_Icc_zero_one (i j : Fin 4) :
    remark32CounterexampleMat i j ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [remark32CounterexampleMat]
  split_ifs <;> norm_num

theorem remark32CounterexampleMat_doubleCenter_zero_zero :
    doubleCenterMatrix remark32CounterexampleMat 0 0 = -9 / 8 := by
  simp only [doubleCenterMatrix_def, remark32CounterexampleMat, Fin.sum_univ_four]
  norm_num

theorem remark32CounterexampleMat_abs_gt_one :
    1 < |doubleCenterMatrix remark32CounterexampleMat 0 0| := by
  rw [remark32CounterexampleMat_doubleCenter_zero_zero]
  norm_num

theorem remark32CounterexampleMat_scaled_abs_gt_two :
    2 < |doubleCenterMatrix (fun i j ↦ 2 * remark32CounterexampleMat i j - 1) 0 0| := by
  simp only [doubleCenterMatrix_def, remark32CounterexampleMat, Fin.sum_univ_four]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_2301_03096
