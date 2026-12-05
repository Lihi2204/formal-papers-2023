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

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2301_03096.SingleHoeffding
public import Papers.arxiv_2301_03096.SamplingBennett

/-!
# Non-Symmetric Example (`Appendix D`) and Concrete Witnesses (`Remark 3.2`)

This module formalizes Appendix D, concrete intended-domain non-vacuity
witnesses, and the `Fin 4` double-centering witness for Remark 3.2 (`lines 745–798`) of
Bartłomiej Polaczyk, *Concentration bounds for sampling without replacement and Hoeffding
statistics* (`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), in Lean under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2301_03096.nonSymmExampleSet`, `Papers.arxiv_2301_03096.permSetCount`,
  `Papers.arxiv_2301_03096.wrSetCount`, `Papers.arxiv_2301_03096.wrDistinctCount`:
  non-symmetric set construction and sample-occupancy statistics (`Appendix D`).
* `Papers.arxiv_2301_03096.worSup_nonSymmExampleSet`,
  `Papers.arxiv_2301_03096.worSupSq_nonSymmExampleSet`,
  `Papers.arxiv_2301_03096.wrSup_nonSymmExampleSet_of_distinct_le`,
  `Papers.arxiv_2301_03096.wrSupSq_nonSymmExampleSet_le`:
  exact and upper-bound formulas for `Z`, `\Sigma^2`, `Z'`, and `\widetilde{\Sigma}^2`.
* `Papers.arxiv_2301_03096.wrDistinctCount_tail_le_exp`,
  `Papers.arxiv_2301_03096.integral_wrSup_sub_integral_worSup_nonSymmExampleSet_ge`,
  `Papers.arxiv_2301_03096.worSup_nonSymmExampleSet_bennett`:
  Azuma bounded-differences tail for `W`, expectation separation `E[Z'] - E[Z]`, and exponential
  Bennett deviation bound for the non-symmetric example (`Appendix D`).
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

/-- Expectation separation `E[Z'] - E[Z]` in the non-symmetric example (`Appendix D`, line 1958). -/
theorem integral_wrSup_sub_integral_worSup_nonSymmExampleSet_ge {n m : ℕ} [NeZero n]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hm : m ≤ n) {A B : Finset (Fin n)} (hdisj : Disjoint A B) (l : ℕ) :
    (m : ℝ) * (#A : ℝ) / (n : ℝ) - (l : ℝ) -
        (2 * (m : ℝ)) * (wrMeasure n m).real {J : Fin m → Fin n | l < wrDistinctCount A J} ≤
      (∫ J : Fin m → Fin n, wrSup (nonSymmExampleSet A B l) J ∂wrMeasure n m) -
        ∫ σ : Equiv.Perm (Fin n), worSup hm (nonSymmExampleSet A B l) σ
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hEZ_le :
      (∫ σ : Equiv.Perm (Fin n), worSup hm (nonSymmExampleSet A B l) σ
          ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
        (l : ℝ) - (m : ℝ) * (#B : ℝ) / (n : ℝ) := by
    have hpt : ∀ σ : Equiv.Perm (Fin n),
        worSup hm (nonSymmExampleSet A B l) σ ≤ (l : ℝ) - (permSetCount hm B σ : ℝ) := by
      intro σ
      rw [worSup_nonSymmExampleSet hm hdisj l σ]
      linarith [min_le_right (permSetCount hm A σ : ℝ) (l : ℝ)]
    have h1 := integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) hpt
    rw [integral_sub (integrable_const _) (Equiv.Perm.integrable_uniformMeasure _),
      integral_const, probReal_univ, one_smul, integral_permSetCount hm B] at h1
    exact h1
  have hEZ'_ge :
      (m : ℝ) * (#A : ℝ) / (n : ℝ) - (m : ℝ) * (#B : ℝ) / (n : ℝ) -
          (2 * (m : ℝ)) * (wrMeasure n m).real {J : Fin m → Fin n | l < wrDistinctCount A J} ≤
        ∫ J : Fin m → Fin n, wrSup (nonSymmExampleSet A B l) J ∂wrMeasure n m := by
    have hpt : ∀ J : Fin m → Fin n,
        (wrSetCount A J : ℝ) - (wrSetCount B J : ℝ) -
            (2 * (m : ℝ)) * (if l < wrDistinctCount A J then (1 : ℝ) else 0) ≤
          wrSup (nonSymmExampleSet A B l) J := by
      intro J
      by_cases hW : wrDistinctCount A J ≤ l
      · rw [wrSup_nonSymmExampleSet_of_distinct_le hW,
          ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hW) h)), mul_zero, sub_zero]
      · push Not at hW
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hW)), mul_one]
        have hRA : (wrSetCount A J : ℝ) ≤ m := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        have hRB : (0 : ℝ) ≤ wrSetCount B J := Nat.cast_nonneg _
        have hZ' : -(m : ℝ) ≤ wrSup (nonSymmExampleSet A B l) J := by
          have hbnd : BddAbove
              ((fun x : Fin n → ℝ ↦ ∑ k : Fin m, x (J k)) '' nonSymmExampleSet A B l) := by
            refine ⟨(m : ℝ), ?_⟩
            rintro _ ⟨_, ⟨S', _, _, rfl⟩, rfl⟩
            dsimp only
            rw [sum_indicator_sub_indicator S' B J]
            have h1 : (wrSetCount S' J : ℝ) ≤ m := by
              exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
            linarith
          have hle := le_csSup hbnd
            ⟨_, ⟨∅, Finset.empty_subset A, Nat.zero_le l, rfl⟩, rfl⟩
          dsimp only at hle
          rw [sum_indicator_sub_indicator ∅ B J] at hle
          have h0 : wrSetCount (∅ : Finset (Fin n)) J = 0 := by simp [wrSetCount]
          have hRB_le : (wrSetCount B J : ℝ) ≤ m := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          rw [h0, Nat.cast_zero, zero_sub] at hle
          rw [wrSup_def]
          linarith
        linarith
    have h1 := integral_mono (integrable_wrMeasure _) (integrable_wrMeasure _) hpt
    rw [integral_sub (integrable_wrMeasure _) (integrable_wrMeasure _),
      integral_sub (integrable_wrMeasure _) (integrable_wrMeasure _),
      integral_wrSetCount A, integral_wrSetCount B, integral_const_mul] at h1
    have hind :
        (∫ J : Fin m → Fin n, (if l < wrDistinctCount A J then (1 : ℝ) else 0) ∂wrMeasure n m) =
          (wrMeasure n m).real {J : Fin m → Fin n | l < wrDistinctCount A J} := by
      have heq : (fun J : Fin m → Fin n ↦ if l < wrDistinctCount A J then (1 : ℝ) else 0) =
          ({J : Fin m → Fin n | l < wrDistinctCount A J}).indicator 1 := by
        ext J; simp [Set.indicator_apply]
      rw [heq, integral_indicator_one (Set.toFinite _).measurableSet]
    rw [hind] at h1
    exact h1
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
