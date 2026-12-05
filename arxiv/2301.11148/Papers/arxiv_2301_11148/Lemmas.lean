module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Csaba Sándor, Quan-Hui
   Yang, "On a problem of Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2301.11148, https://arxiv.org/abs/2301.11148, DOI: https://doi.org/10.5802/crmath.530.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumberTheory.AsymptoticBasis.BinaryPowerBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Dyadic Modular Carry Decomposition and Ceiling Base-2 Logarithm Lemmas

This module formalizes the auxiliary lemmas and ceiling base-2 logarithm characterizations for
Shi-Qiang Chen, Csaba Sándor, and Quan-Hui Yang, *On a problem of Nathanson related to minimal
asymptotic bases of order $h$* (`arXiv:2301.11148`, `main.tex`):

1. **Covering criterion for binary power asymptotic bases
   (`Papers.arxiv_2301_11148.isAsymptoticAddBasisOfOrder_iUnion_binaryPowerBasis`)**:
   if `⋃ i : Fin h, W i = Set.univ`, then `⋃ i, (W i).binaryPowerBasis` is an asymptotic basis of
   order `h` (generalizing Lemma 2.1 by dropping both `2 ≤ h` and `W i ≠ ∅`).
2. **Nathanson's dyadic modular carry decomposition
   (`Papers.arxiv_2301_11148.exists_nonempty_subset_sum_two_pow_eq`,
   `Papers.arxiv_2301_11148.exists_disjoint_nonempty_subset_sum_two_pow_eq_of_modEq`,
   `Papers.arxiv_2301_11148.exists_disjoint_nonempty_fin_sum_two_pow_eq_of_modEq`,
   `Papers.arxiv_2301_11148.not_forall_exists_disjoint_nonempty_fin_sum_two_pow_eq_of_modEq`)**:
   order-independent finite-set and `Fin`-indexed modular carry decompositions modulo `2 ^ M` and
   `2 ^ (w (Fin.last s) + 1)` under the sharp maximum-exponent condition
   `∀ i, w i ≤ w (Fin.last s)`, together with a self-contained disproof of the unguarded literal
   statement when `w (Fin.last s)` is not maximal.
3. **Ceiling base-2 logarithm characterizations
   (`Papers.arxiv_2301_11148.int_isLeast_logb_two_lt_ceil_add_one`,
   `Papers.arxiv_2301_11148.nat_isLeast_logb_two_lt_ceil_add_one`)**: `IsLeast`
   characterizations of `⌈Real.logb 2 ((h : ℝ) + 1)⌉` in `ℤ` and `⌈Real.logb 2 ((h : ℝ) + 1)⌉₊`
   in `ℕ` as the least integer strictly exceeding `Real.logb 2 (h : ℝ)` for every `1 ≤ h`.

## Main declarations

- `Papers.arxiv_2301_11148.isAsymptoticAddBasisOfOrder_iUnion_binaryPowerBasis`: any finite
  covering `⋃ i : Fin h, W i = Set.univ` yields an asymptotic basis `⋃ i, (W i).binaryPowerBasis`
  of order `h`.
- `Papers.arxiv_2301_11148.exists_nonempty_subset_sum_two_pow_eq`: inductive dyadic subset-sum
  extraction for bounded exponent families.
- `Papers.arxiv_2301_11148.exists_disjoint_nonempty_subset_sum_two_pow_eq_of_modEq`:
  order-independent finite-set dyadic modular carry decomposition modulo `2 ^ M`.
- `Papers.arxiv_2301_11148.exists_disjoint_nonempty_fin_sum_two_pow_eq_of_modEq`: sharp
  `Fin`-indexed dyadic modular carry decomposition into pairwise disjoint nonempty index subsets.
- `Papers.arxiv_2301_11148.not_forall_exists_disjoint_nonempty_fin_sum_two_pow_eq_of_modEq`:
  counterexample refuting the literal `Fin`-indexed dyadic modular carry claim when `w (Fin.last s)`
  is not maximal.
- `Papers.arxiv_2301_11148.int_isLeast_logb_two_lt_ceil_add_one`: `⌈Real.logb 2 ((h : ℝ) + 1)⌉`
  is the least integer strictly greater than `Real.logb 2 (h : ℝ)` for `1 ≤ h`.
- `Papers.arxiv_2301_11148.nat_isLeast_logb_two_lt_ceil_add_one`:
  `⌈Real.logb 2 ((h : ℝ) + 1)⌉₊` is the least natural number strictly greater than
  `Real.logb 2 (h : ℝ)` for `1 ≤ h`.

## Source correspondence

Corresponds to Remark 1.4 in Section 1 and Section 2 of `main.tex`:

- `\label{lem1}` (Section 2, lines 131–133):
  `Papers.arxiv_2301_11148.isAsymptoticAddBasisOfOrder_iUnion_binaryPowerBasis`.
- `\label{lem2}` (Section 2, lines 135–156):
  `Papers.arxiv_2301_11148.exists_disjoint_nonempty_subset_sum_two_pow_eq_of_modEq`,
  `Papers.arxiv_2301_11148.exists_disjoint_nonempty_fin_sum_two_pow_eq_of_modEq` (sharp repaired
  theorem), and
  `Papers.arxiv_2301_11148.not_forall_exists_disjoint_nonempty_fin_sum_two_pow_eq_of_modEq`
  (see `README.md#formalization-notes`).
- Remark 1.4 after `\label{thm2}` (Section 1, lines 127–128):
  `Papers.arxiv_2301_11148.int_isLeast_logb_two_lt_ceil_add_one`,
  `Papers.arxiv_2301_11148.nat_isLeast_logb_two_lt_ceil_add_one`.
-/

public section

namespace Papers.arxiv_2301_11148

/-! ### 1. Covering criterion for binary power asymptotic bases -/

/-- **Nathanson's binary covering criterion.**
If `W : Fin h → Set ℕ` covers `ℕ` (`⋃ i, W i = Set.univ`), then `⋃ i, (W i).binaryPowerBasis` is an
asymptotic additive basis of order `h` (requiring neither `2 ≤ h` nor nonemptiness of individual
sets `W i`). -/
theorem isAsymptoticAddBasisOfOrder_iUnion_binaryPowerBasis {h : ℕ} {W : Fin h → Set ℕ}
    (hcov : ⋃ i, W i = Set.univ) :
    (⋃ i, (W i).binaryPowerBasis).IsAsymptoticAddBasisOfOrder h := by
  rcases h with _ | _ | h'
  · exfalso
    have h0 : (0 : ℕ) ∈ ⋃ i : Fin 0, W i := hcov ▸ Set.mem_univ 0
    simp at h0
  · have hW0 : W 0 = Set.univ := by
      ext n
      simpa using Set.ext_iff.mp hcov n
    have hiU : (⋃ i : Fin 1, (W i).binaryPowerBasis) = Set.Ici 1 := by
      ext n
      simp [hW0, Set.mem_binaryPowerBasis_iff, Nat.one_le_iff_ne_zero]
    rw [hiU]
    exact Set.isAsymptoticAddBasisOfOrder_Ici 1 (le_refl 1)
  · exact Set.isAsymptoticAddBasisOfOrder_iUnion_binaryPowerBasis (by omega) hcov

/-! ### 2. Dyadic modular carry decomposition and Erratum 1 disproof -/

/-- **Inductive dyadic subset-sum extraction.**
If every `j ∈ T` satisfies `x j ≤ w` and `2 ^ w ≤ ∑ j ∈ T, 2 ^ x j`, then there exists a nonempty
subset `J ⊆ T` such that `∑ j ∈ J, 2 ^ x j = 2 ^ w`. -/
theorem exists_nonempty_subset_sum_two_pow_eq {ι : Type*} (T : Finset ι) (x : ι → ℕ)
    (w : ℕ) (hx : ∀ j ∈ T, x j ≤ w) (hsum : 2 ^ w ≤ ∑ j ∈ T, 2 ^ x j) :
    ∃ J ⊆ T, J.Nonempty ∧ ∑ j ∈ J, 2 ^ x j = 2 ^ w := by
  classical
  induction w generalizing T with
  | zero =>
    have hne : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      simp at hsum
    obtain ⟨j₀, hj₀⟩ := hne
    have hx₀ : x j₀ = 0 := Nat.eq_zero_of_le_zero (hx j₀ hj₀)
    exact ⟨{j₀}, Finset.singleton_subset_iff.mpr hj₀, Finset.singleton_nonempty j₀, by simp [hx₀]⟩
  | succ w ih =>
    by_cases hex : ∃ j₀ ∈ T, x j₀ = w + 1
    · obtain ⟨j₀, hj₀, hxj₀⟩ := hex
      exact ⟨{j₀}, Finset.singleton_subset_iff.mpr hj₀, Finset.singleton_nonempty j₀,
        by simp [hxj₀]⟩
    · push Not at hex
      have hx_le : ∀ j ∈ T, x j ≤ w := fun j hj ↦
        Nat.lt_succ_iff.mp (lt_of_le_of_ne (hx j hj) (hex j hj))
      have hsum₁ : 2 ^ w ≤ ∑ j ∈ T, 2 ^ x j := by
        have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
        omega
      obtain ⟨J₁, hJ₁T, hJ₁ne, hJ₁sum⟩ := ih T hx_le hsum₁
      let T' : Finset ι := T \ J₁
      have hsplit : ∑ j ∈ T', 2 ^ x j + ∑ j ∈ J₁, 2 ^ x j = ∑ j ∈ T, 2 ^ x j :=
        Finset.sum_sdiff hJ₁T
      have hsum₂ : 2 ^ w ≤ ∑ j ∈ T', 2 ^ x j := by
        rw [pow_succ] at hsum
        omega
      have hx_le' : ∀ j ∈ T', x j ≤ w := fun j hj ↦ hx_le j (Finset.sdiff_subset hj)
      obtain ⟨J₂, hJ₂T', hJ₂ne, hJ₂sum⟩ := ih T' hx_le' hsum₂
      have hdisj : Disjoint J₁ J₂ :=
        Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ (Finset.mem_sdiff.mp (hJ₂T' hj₂)).2 hj₁
      refine ⟨J₁ ∪ J₂, Finset.union_subset hJ₁T (hJ₂T'.trans Finset.sdiff_subset),
        hJ₁ne.mono Finset.subset_union_left, ?_⟩
      rw [Finset.sum_union hdisj, hJ₁sum, hJ₂sum, pow_succ]
      ring

/-- **Order-independent dyadic modular carry decomposition.**
If `S ⊆ {0, …, M - 1}` is finite and `∑ u ∈ S, 2 ^ u ≡ ∑ j ∈ T, 2 ^ x j [MOD 2 ^ M]`, then there
exist pairwise disjoint nonempty subsets `(J u)_{u ∈ S}` of `T` such that
`∑ j ∈ J u, 2 ^ x j = 2 ^ u` for every `u ∈ S`. -/
theorem exists_disjoint_nonempty_subset_sum_two_pow_eq_of_modEq {ι : Type*} (S : Finset ℕ)
    (T : Finset ι) (x : ι → ℕ) (M : ℕ) (hS : ∀ u ∈ S, u < M)
    (hcong : (∑ u ∈ S, 2 ^ u) ≡ (∑ j ∈ T, 2 ^ x j) [MOD 2 ^ M]) :
    ∃ J : ℕ → Finset ι,
      (∀ u ∈ S, J u ⊆ T ∧ (J u).Nonempty ∧ ∑ j ∈ J u, 2 ^ x j = 2 ^ u) ∧
      (S : Set ℕ).PairwiseDisjoint J := by
  classical
  suffices hcard : ∀ c : ℕ, ∀ S : Finset ℕ, S.card = c → ∀ T : Finset ι,
      (∀ u ∈ S, u < M) → (∑ u ∈ S, 2 ^ u) ≡ (∑ j ∈ T, 2 ^ x j) [MOD 2 ^ M] →
      ∃ J : ℕ → Finset ι,
        (∀ u ∈ S, J u ⊆ T ∧ (J u).Nonempty ∧ ∑ j ∈ J u, 2 ^ x j = 2 ^ u) ∧
        (S : Set ℕ).PairwiseDisjoint J from hcard S.card S rfl T hS hcong
  intro c
  induction c with
  | zero =>
    intro S hScard _ _ _
    rw [Finset.card_eq_zero] at hScard
    subst hScard
    exact ⟨fun _ ↦ ∅, by simp, by simp⟩
  | succ c ih =>
    intro S hScard T hSM hcongS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let u₀ : ℕ := S.min' hSne
    have hu₀S : u₀ ∈ S := Finset.min'_mem S hSne
    have hdvdM : 2 ^ (u₀ + 1) ∣ 2 ^ M := Nat.pow_dvd_pow 2 (hSM u₀ hu₀S)
    have hS_split : ∑ u ∈ S, 2 ^ u = 2 ^ u₀ + ∑ u ∈ S.erase u₀, 2 ^ u :=
      (Finset.add_sum_erase S (fun u ↦ 2 ^ u) hu₀S).symm
    have herase_dvd : 2 ^ (u₀ + 1) ∣ ∑ u ∈ S.erase u₀, 2 ^ u := by
      refine Finset.dvd_sum fun u hu ↦ ?_
      rw [Finset.mem_erase] at hu
      exact Nat.pow_dvd_pow 2 (lt_of_le_of_ne (Finset.min'_le S u hu.2) hu.1.symm)
    have hS_mod : (∑ u ∈ S, 2 ^ u) ≡ 2 ^ u₀ [MOD 2 ^ (u₀ + 1)] := by
      have hadd := (Nat.ModEq.refl (2 ^ u₀)).add (Nat.modEq_zero_iff_dvd.mpr herase_dvd)
      rw [add_zero, ← hS_split] at hadd
      exact hadd
    have hT_mod : (∑ j ∈ T, 2 ^ x j) ≡ 2 ^ u₀ [MOD 2 ^ (u₀ + 1)] :=
      (hcongS.of_dvd hdvdM).symm.trans hS_mod
    let Tle : Finset ι := T.filter (fun j ↦ x j ≤ u₀)
    have hT_split := (Finset.sum_filter_add_sum_filter_not T (fun j ↦ x j ≤ u₀)
      (fun j ↦ 2 ^ x j)).symm
    have hTgt_dvd : 2 ^ (u₀ + 1) ∣ ∑ j ∈ T.filter (fun j ↦ ¬ x j ≤ u₀), 2 ^ x j := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      exact Nat.pow_dvd_pow 2 (Nat.lt_of_not_ge hj.2)
    have hTle_mod : (∑ j ∈ Tle, 2 ^ x j) ≡ 2 ^ u₀ [MOD 2 ^ (u₀ + 1)] := by
      have h1 := (Nat.ModEq.refl (∑ j ∈ Tle, 2 ^ x j)).add (Nat.modEq_zero_iff_dvd.mpr hTgt_dvd)
      rw [add_zero] at h1
      dsimp only [Tle] at h1
      rw [← hT_split] at h1
      exact h1.symm.trans hT_mod
    have hTle_ge : 2 ^ u₀ ≤ ∑ j ∈ Tle, 2 ^ x j := by
      by_contra hlt
      push Not at hlt
      have hmod1 : (∑ j ∈ Tle, 2 ^ x j) % 2 ^ (u₀ + 1) = ∑ j ∈ Tle, 2 ^ x j :=
        Nat.mod_eq_of_lt (lt_trans hlt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self u₀)))
      have hmod2 : (2 ^ u₀) % 2 ^ (u₀ + 1) = 2 ^ u₀ :=
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self u₀))
      have heq : ∑ j ∈ Tle, 2 ^ x j = 2 ^ u₀ := by rw [← hmod1, ← hmod2]; exact hTle_mod
      omega
    obtain ⟨J₀, hJ₀Tle, hJ₀ne, hJ₀sum⟩ :=
      exists_nonempty_subset_sum_two_pow_eq Tle x u₀
        (fun j hj ↦ (Finset.mem_filter.mp hj).2) hTle_ge
    have hJ₀T : J₀ ⊆ T := hJ₀Tle.trans (Finset.filter_subset _ _)
    let S' : Finset ℕ := S.erase u₀
    let T' : Finset ι := T \ J₀
    have hT'_split : ∑ j ∈ T, 2 ^ x j = 2 ^ u₀ + ∑ j ∈ T', 2 ^ x j := by
      rw [← Finset.sum_sdiff hJ₀T (f := fun j ↦ 2 ^ x j), hJ₀sum, add_comm]
    have hcong' : (∑ u ∈ S', 2 ^ u) ≡ (∑ j ∈ T', 2 ^ x j) [MOD 2 ^ M] := by
      rw [hS_split, hT'_split] at hcongS
      exact Nat.ModEq.add_left_cancel' (2 ^ u₀) hcongS
    have hS'card : S'.card = c := by
      dsimp only [S']; rw [Finset.card_erase_of_mem hu₀S, hScard]; rfl
    obtain ⟨J', hJ'spec, hJ'disj⟩ :=
      ih S' hS'card T' (fun u hu ↦ hSM u (Finset.mem_of_mem_erase hu)) hcong'
    refine ⟨fun u ↦ if u = u₀ then J₀ else J' u, ?_, ?_⟩
    · intro u hu
      by_cases hu0 : u = u₀
      · subst hu0; simp [hJ₀T, hJ₀ne, hJ₀sum]
      · obtain ⟨hsub, hne, hsum⟩ := hJ'spec u (Finset.mem_erase.mpr ⟨hu0, hu⟩)
        simp [hu0, hsub.trans Finset.sdiff_subset, hne, hsum]
    · intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint (if u₁ = u₀ then J₀ else J' u₁) (if u₂ = u₀ then J₀ else J' u₂)
      by_cases h1 : u₁ = u₀
      · subst h1
        have hsub₂ := (hJ'spec u₂ (Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩)).1
        simp only [↓reduceIte, hne.symm]
        exact Finset.disjoint_left.mpr fun j hj₀ hj₂ ↦ (Finset.mem_sdiff.mp (hsub₂ hj₂)).2 hj₀
      · by_cases h2 : u₂ = u₀
        · subst h2
          have hsub₁ := (hJ'spec u₁ (Finset.mem_erase.mpr ⟨h1, hu₁⟩)).1
          simp only [h1, ↓reduceIte]
          exact Finset.disjoint_left.mpr fun j hj₁ hj₀ ↦ (Finset.mem_sdiff.mp (hsub₁ hj₁)).2 hj₀
        · simp only [h1, h2, ↓reduceIte]
          exact hJ'disj (Finset.mem_erase.mpr ⟨h1, hu₁⟩) (Finset.mem_erase.mpr ⟨h2, hu₂⟩) hne

/-- **Indexed dyadic modular carry decomposition.**
If `w : Fin (s + 1) → ℕ` is injective with `w i ≤ w (Fin.last s)` for every `i`, and
`∑ i, 2 ^ w i ≡ ∑ j, 2 ^ x j [MOD 2 ^ (w (Fin.last s) + 1)]` for `x : Fin t → ℕ`, then there exist
pairwise disjoint nonempty subsets `J i ⊆ Finset.univ` (`i : Fin (s + 1)`) such that
`∑ j ∈ J i, 2 ^ x j = 2 ^ w i` for every `i`. -/
theorem exists_disjoint_nonempty_fin_sum_two_pow_eq_of_modEq {s t : ℕ}
    {w : Fin (s + 1) → ℕ} (hw_inj : Function.Injective w)
    (hw_max : ∀ i : Fin (s + 1), w i ≤ w (Fin.last s)) (x : Fin t → ℕ)
    (hcong : (∑ i : Fin (s + 1), 2 ^ w i) ≡ (∑ j : Fin t, 2 ^ x j)
      [MOD 2 ^ (w (Fin.last s) + 1)]) :
    ∃ J : Fin (s + 1) → Finset (Fin t),
      (∀ i : Fin (s + 1), (J i).Nonempty ∧ ∑ j ∈ J i, 2 ^ x j = 2 ^ w i) ∧
      Pairwise fun i₁ i₂ ↦ Disjoint (J i₁) (J i₂) := by
  let S : Finset ℕ := Finset.univ.image w
  have hS : ∀ u ∈ S, u < w (Fin.last s) + 1 := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.lt_succ_of_le (hw_max i)
  have hsum_S : ∑ u ∈ S, 2 ^ u = ∑ i : Fin (s + 1), 2 ^ w i :=
    Finset.sum_image fun i₁ _ i₂ _ h ↦ hw_inj h
  have hcong_S : (∑ u ∈ S, 2 ^ u) ≡ (∑ j ∈ Finset.univ, 2 ^ x j)
      [MOD 2 ^ (w (Fin.last s) + 1)] := by
    rwa [hsum_S]
  obtain ⟨J', hJ'spec, hJ'disj⟩ :=
    exists_disjoint_nonempty_subset_sum_two_pow_eq_of_modEq S Finset.univ x
      (w (Fin.last s) + 1) hS hcong_S
  refine ⟨fun i ↦ J' (w i), fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
  · obtain ⟨-, hne, hsum⟩ := hJ'spec (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
    exact ⟨hne, hsum⟩
  · exact hJ'disj (Finset.mem_image_of_mem w (Finset.mem_univ i₁))
      (Finset.mem_image_of_mem w (Finset.mem_univ i₂)) (hw_inj.ne hne)

/-- **Disproof of the unguarded indexed dyadic modular carry decomposition.**
Without the upper bound `∀ i, w i ≤ w (Fin.last s)`, an injective family `w : Fin (s + 1) → ℕ`
and exponents `x : Fin t → ℕ` satisfying `x j < w (Fin.last s) + 1` and
`∑ i, 2 ^ w i ≡ ∑ j, 2 ^ x j [MOD 2 ^ (w (Fin.last s) + 1)]` need not admit pairwise disjoint
nonempty subsets `J i` of `Fin t` with `∑ j ∈ J i, 2 ^ x j = 2 ^ w i` (witnessed at `s = 1`,
`t = 1`, `w = ![1, 0]`, `x = ![0]`). -/
theorem not_forall_exists_disjoint_nonempty_fin_sum_two_pow_eq_of_modEq :
    ¬ ∀ (s t : ℕ) (w : Fin (s + 1) → ℕ), Function.Injective w →
      ∀ (x : Fin t → ℕ), (∀ j : Fin t, x j < w (Fin.last s) + 1) →
      (∑ i : Fin (s + 1), 2 ^ w i) ≡ (∑ j : Fin t, 2 ^ x j)
        [MOD 2 ^ (w (Fin.last s) + 1)] →
      ∃ J : Fin (s + 1) → Finset (Fin t),
        (∀ i : Fin (s + 1), (J i).Nonempty ∧ ∑ j ∈ J i, 2 ^ x j = 2 ^ w i) ∧
        Pairwise fun i₁ i₂ ↦ Disjoint (J i₁) (J i₂) := by
  intro hall
  let w : Fin 2 → ℕ := ![1, 0]
  let x : Fin 1 → ℕ := ![0]
  have hw_inj : Function.Injective w := by
    intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [w]
  have hx : ∀ j : Fin 1, x j < w (Fin.last 1) + 1 := by
    intro j
    fin_cases j
    simp [w, x, Fin.last]
  have hcong : (∑ i : Fin 2, 2 ^ w i) ≡ (∑ j : Fin 1, 2 ^ x j)
      [MOD 2 ^ (w (Fin.last 1) + 1)] := by
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num [w, x, Fin.last, Nat.ModEq]
  obtain ⟨J, hJ, hdisj⟩ := hall 1 1 w hw_inj x hx hcong
  obtain ⟨j₀, hj₀⟩ := (hJ 0).1
  obtain ⟨j₁, hj₁⟩ := (hJ 1).1
  have hj : j₀ = j₁ := Subsingleton.elim j₀ j₁
  exact Finset.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) hj₀ (hj ▸ hj₁)

/-! ### 3. Ceiling base-2 logarithm characterizations -/

/-- For every natural number `h ≥ 1`, `⌈Real.logb 2 ((h : ℝ) + 1)⌉` is the least integer `r`
satisfying `Real.logb 2 (h : ℝ) < (r : ℝ)`. -/
theorem int_isLeast_logb_two_lt_ceil_add_one {h : ℕ} (hh : 1 ≤ h) :
    IsLeast {r : ℤ | Real.logb 2 (h : ℝ) < (r : ℝ)} ⌈Real.logb 2 ((h : ℝ) + 1)⌉ := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := zero_lt_one.trans_le hh1
  refine ⟨?_, fun r hr ↦ ?_⟩
  · exact lt_of_lt_of_le (Real.logb_lt_logb hb hh_pos (lt_add_one (h : ℝ)))
      (Int.le_ceil (Real.logb 2 ((h : ℝ) + 1)))
  · have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt (Real.logb_nonneg hb hh1) hr
    have hr_nonneg : 0 ≤ r := le_of_lt (Int.cast_pos.mp hr_pos)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr_nonneg
    rw [Set.mem_ofPred_eq, Int.cast_natCast] at hr
    have hlt_rpow : (h : ℝ) < (2 : ℝ) ^ (n : ℝ) :=
      (Real.logb_lt_iff_lt_rpow hb hh_pos).mp hr
    rw [Real.rpow_natCast] at hlt_rpow
    have hlt_pow : h < 2 ^ n := by exact_mod_cast hlt_rpow
    have hle_pow : h + 1 ≤ 2 ^ n := Nat.add_one_le_iff.mpr hlt_pow
    have hle_rpow : (h : ℝ) + 1 ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hle_pow
    have hlog_le : Real.logb 2 ((h : ℝ) + 1) ≤ ((n : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
      exact (Real.logb_le_iff_le_rpow hb (by positivity)).mpr hle_rpow
    exact Int.ceil_le.mpr hlog_le

/-- For every natural number `h ≥ 1`, `⌈Real.logb 2 ((h : ℝ) + 1)⌉₊` is the least natural number
`r` satisfying `Real.logb 2 (h : ℝ) < (r : ℝ)`. -/
theorem nat_isLeast_logb_two_lt_ceil_add_one {h : ℕ} (hh : 1 ≤ h) :
    IsLeast {r : ℕ | Real.logb 2 (h : ℝ) < (r : ℝ)} ⌈Real.logb 2 ((h : ℝ) + 1)⌉₊ := by
  have hInt := int_isLeast_logb_two_lt_ceil_add_one hh
  have hnonneg : 0 ≤ Real.logb 2 ((h : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hceil : (⌈Real.logb 2 ((h : ℝ) + 1)⌉₊ : ℤ) = ⌈Real.logb 2 ((h : ℝ) + 1)⌉ :=
    Int.natCast_ceil_eq_ceil hnonneg
  refine ⟨?_, fun r hr ↦ ?_⟩
  · have hmem : Real.logb 2 (h : ℝ) < (⌈Real.logb 2 ((h : ℝ) + 1)⌉ : ℝ) := hInt.1
    rwa [← hceil, Int.cast_natCast] at hmem
  · have hle : ⌈Real.logb 2 ((h : ℝ) + 1)⌉ ≤ (r : ℤ) :=
      hInt.2 (by simpa [Int.cast_natCast] using hr)
    rwa [← hceil, Int.ofNat_le] at hle

end Papers.arxiv_2301_11148
