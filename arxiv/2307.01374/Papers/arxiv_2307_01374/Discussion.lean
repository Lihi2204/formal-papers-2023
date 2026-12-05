module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chizewer, "On Restricted
   Intersections and the Sunflower Problem", arXiv:2307.01374, https://arxiv.org/abs/2307.01374,
   DOI: https://doi.org/10.1007/s00373-024-02760-1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2307_01374.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of the Linear Intersection Question and Erdős–Rado Comparison

Formalization of the equivalence between the linear pairwise-intersection question and the
Erdős–Rado sunflower conjecture, the direct Erdős–Rado bound for `d`-intersecting set families,
and the asymptotic comparison in Section 4 of Jeremy Chizewer, *On Restricted Intersections and
the Sunflower Problem* (`arXiv:2307.01374`, DOI `10.1007/s00373-024-02760-1`).

All proofs in this module use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_01374.linearIntersectionQuestion_iff_erdosRadoSunflowerConjectureAt`:
  equivalence of `LinearIntersectionQuestion r` and `ErdosRadoSunflowerConjectureAt r`.
- `Papers.arxiv_2307_01374.hasRSunflower_of_dIntersecting_erdosRado`:
  direct Erdős–Rado bound `(r - 1) ^ (d + 1) * n! / (n - d)!` for `d`-intersecting families.
- `Papers.arxiv_2307_01374.erdosRado_bound_ge_dIntersecting_bound`:
  asymptotic comparison showing the `d`-intersecting sunflower bound improves the direct
  Erdős–Rado bound for `d ≥ c * n / log (log n)` and `r ≤ log n`.

## Source correspondence

From `main.tex` (`arXiv:2307.01374`):
- Equivalence remark (`main.tex:150-151`):
  `linearIntersectionQuestion_iff_erdosRadoSunflowerConjectureAt`.
- Section 4 direct Erdős–Rado bound (`main.tex:380-381`):
  `hasRSunflower_of_dIntersecting_erdosRado`.
- Section 4 asymptotic comparison (`main.tex:383-387`):
  `erdosRado_bound_ge_dIntersecting_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01374

open Finset

/-! ### 1. Equivalence of `LinearIntersectionQuestion` and `ErdosRadoSunflowerConjectureAt` -/

section LinearIntersectionEquivalence

/-- Strong-induction bound for the forward direction of the equivalence when `0 < c ≤ 1`. -/
private theorem card_le_pow_of_linearIntersection {r : ℕ} {C c : ℝ} (hC : 0 < C) (hc0 : 0 < c)
    (hc1 : c ≤ 1)
    (hLIQ : ∀ (n : ℕ) (ℱ : Finset (Finset ℕ)), 1 ≤ n → (ℱ : Set (Finset ℕ)).Sized n →
      IsRSunflowerFree r ℱ → C ^ n ≤ (#ℱ : ℝ) →
        ∃ F₁ ∈ ℱ, ∃ F₂ ∈ ℱ, F₁ ≠ F₂ ∧ c * (n : ℝ) ≤ (#(F₁ ∩ F₂) : ℝ)) :
    let C₁ : ℝ := max C 1
    let K : ℝ := max 2 ((2 * C₁) ^ (1 / c))
    ∀ (n : ℕ) (ℱ : Finset (Finset ℕ)),
      (ℱ : Set (Finset ℕ)).Sized n → IsRSunflowerFree r ℱ → (#ℱ : ℝ) ≤ K ^ n := by
  intro C₁ K n
  have hC₁_ge1 : (1 : ℝ) ≤ C₁ := le_max_right C 1
  have hC_le_C₁ : C ≤ C₁ := le_max_left C 1
  have h2C₁_nonneg : (0 : ℝ) ≤ 2 * C₁ := by linarith
  have hK_ge2 : (2 : ℝ) ≤ K := le_max_left 2 _
  have hK_ge1 : (1 : ℝ) ≤ K := by linarith
  have hK_nonneg : (0 : ℝ) ≤ K := by linarith
  have h2C₁_le_Kc : 2 * C₁ ≤ K ^ c := by
    have h1 : (2 * C₁) ^ (1 / c) ≤ K := le_max_right 2 _
    have h2 : ((2 * C₁) ^ (1 / c)) ^ c ≤ K ^ c :=
      Real.rpow_le_rpow (Real.rpow_nonneg h2C₁_nonneg _) h1 hc0.le
    rw [← Real.rpow_mul h2C₁_nonneg, one_div_mul_cancel hc0.ne', Real.rpow_one] at h2
    exact h2
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ℱ hℱ hfree
    by_cases hn0 : n = 0
    · subst hn0
      have hle : #ℱ ≤ 1 := card_le_one_of_sized_zero hℱ
      simpa using (Nat.cast_le (α := ℝ)).mpr hle
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      by_contra hgt
      push Not at hgt
      have hℱ_pos : (0 : ℝ) < (#ℱ : ℝ) := lt_trans (pow_pos (by linarith) n) hgt
      have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by exact_mod_cast hℱ_pos)
      -- Pick a maximal subfamily `𝒢 ⊆ ℱ` with all pairwise intersections `< c * n`.
      let cand : Finset (Finset (Finset ℕ)) :=
        ℱ.powerset.filter fun 𝒢 ↦
          ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A ≠ B → (#(A ∩ B) : ℝ) < c * (n : ℝ)
      have hcand_ne : cand.Nonempty := by
        refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset ℱ, ?_⟩⟩
        intro A hA
        exact absurd hA (Finset.notMem_empty A)
      obtain ⟨𝒢, h𝒢cand, h𝒢max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
      have h𝒢sub : 𝒢 ⊆ ℱ := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒢cand).1
      have h𝒢pair : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, A ≠ B → (#(A ∩ B) : ℝ) < c * (n : ℝ) :=
        (Finset.mem_filter.mp h𝒢cand).2
      have h𝒢_lt_C : (#𝒢 : ℝ) < C ^ n := by
        by_contra hge
        push Not at hge
        have h𝒢_sized : (𝒢 : Set (Finset ℕ)).Sized n := fun A hA ↦ hℱ (h𝒢sub hA)
        have h𝒢_free : IsRSunflowerFree r 𝒢 := hfree.mono h𝒢sub
        obtain ⟨F₁, hF₁, F₂, hF₂, hne, hge'⟩ := hLIQ n 𝒢 hn1 h𝒢_sized h𝒢_free hge
        exact (h𝒢pair F₁ hF₁ F₂ hF₂ hne).not_ge hge'
      have h𝒢_le_C₁ : (#𝒢 : ℝ) ≤ C₁ ^ n :=
        le_trans h𝒢_lt_C.le (pow_le_pow_left₀ hC.le hC_le_C₁ n)
      -- By maximality of `𝒢`, every `F ∈ ℱ` meets some `G ∈ 𝒢` in at least `c * n` elements.
      have hcover : ∀ F ∈ ℱ, ∃ G ∈ 𝒢, c * (n : ℝ) ≤ (#(F ∩ G) : ℝ) := by
        intro F hF
        by_cases hFG : F ∈ 𝒢
        · refine ⟨F, hFG, ?_⟩
          rw [Finset.inter_self, hℱ hF]
          nlinarith
        · have hnotcand : insert F 𝒢 ∉ cand := by
            intro hmem
            have hle := h𝒢max (insert F 𝒢) hmem
            rw [Finset.card_insert_of_notMem hFG] at hle
            omega
          have hsub' : insert F 𝒢 ∈ ℱ.powerset :=
            Finset.mem_powerset.mpr (Finset.insert_subset hF h𝒢sub)
          have hnotpair :
              ¬ ∀ A ∈ insert F 𝒢, ∀ B ∈ insert F 𝒢, A ≠ B → (#(A ∩ B) : ℝ) < c * (n : ℝ) :=
            fun hp ↦ hnotcand (Finset.mem_filter.mpr ⟨hsub', hp⟩)
          push Not at hnotpair
          obtain ⟨A, hA, B, hB, hAB, hge⟩ := hnotpair
          rcases Finset.mem_insert.mp hA with rfl | hAG <;>
            rcases Finset.mem_insert.mp hB with rfl | hBG
          · exact absurd rfl hAB
          · exact ⟨B, hBG, hge⟩
          · rw [Finset.inter_comm] at hge
            exact ⟨A, hAG, hge⟩
          · exact absurd hge (not_le_of_gt (h𝒢pair A hAG B hBG hAB))
      -- Set `t = ⌈c * n⌉` and double-count via `t`-subsets of members of `𝒢`.
      let t : ℕ := Nat.ceil (c * (n : ℝ))
      have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr (mul_pos hc0 hn_pos)
      have ht_le_n : t ≤ n := Nat.ceil_le.mpr (by nlinarith)
      have hcn_le_t : c * (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
      let 𝒯 : Finset (Finset ℕ) := 𝒢.biUnion fun G ↦ G.powersetCard t
      have hℱ_sub : ℱ ⊆ 𝒯.biUnion fun T ↦ ℱ.starAt T := by
        intro F hF
        obtain ⟨G, hG, hge⟩ := hcover F hF
        have ht_le_inter : t ≤ #(F ∩ G) := Nat.ceil_le.mpr hge
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ht_le_inter
        refine Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩
        · refine Finset.mem_biUnion.mpr ⟨G, hG, Finset.mem_powersetCard.mpr ?_⟩
          exact ⟨hTsub.trans Finset.inter_subset_right, hTcard⟩
        · exact Finset.mem_starAt.mpr ⟨hF, hTsub.trans Finset.inter_subset_left⟩
      have h𝒯_ne : 𝒯.Nonempty := by
        obtain ⟨F, hF⟩ := hℱ_ne
        obtain ⟨T, hT, _⟩ := Finset.mem_biUnion.mp (hℱ_sub hF)
        exact ⟨T, hT⟩
      obtain ⟨T, hT𝒯, hTmax⟩ := Finset.exists_max_image 𝒯 (fun T ↦ #(ℱ.starAt T)) h𝒯_ne
      have hTcard : #T = t := by
        obtain ⟨G, _, hTG⟩ := Finset.mem_biUnion.mp hT𝒯
        exact (Finset.mem_powersetCard.mp hTG).2
      have hcard_ℱ_le : #ℱ ≤ #𝒯 * #(ℱ.starAt T) := by
        calc #ℱ ≤ #(𝒯.biUnion fun T' ↦ ℱ.starAt T') := Finset.card_le_card hℱ_sub
          _ ≤ ∑ T' ∈ 𝒯, #(ℱ.starAt T') := Finset.card_biUnion_le
          _ ≤ ∑ _T' ∈ 𝒯, #(ℱ.starAt T) := Finset.sum_le_sum fun T' hT' ↦ hTmax T' hT'
          _ = #𝒯 * #(ℱ.starAt T) := by simp
      have hcard_𝒯_le : #𝒯 ≤ #𝒢 * 2 ^ n := by
        calc #𝒯 ≤ ∑ G ∈ 𝒢, #(G.powersetCard t) := Finset.card_biUnion_le
          _ ≤ ∑ _G ∈ 𝒢, 2 ^ n := by
            refine Finset.sum_le_sum fun G hG ↦ ?_
            have hsub : G.powersetCard t ⊆ G.powerset :=
              fun S hS ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
            calc #(G.powersetCard t) ≤ #(G.powerset) := Finset.card_le_card hsub
              _ = 2 ^ #G := Finset.card_powerset G
              _ = 2 ^ n := by rw [hℱ (h𝒢sub hG)]
          _ = #𝒢 * 2 ^ n := by simp
      have hcard_comb : #ℱ ≤ #𝒢 * 2 ^ n * #(ℱ.linkAt T) := by
        rw [Finset.card_linkAt]
        exact hcard_ℱ_le.trans (Nat.mul_le_mul_right _ hcard_𝒯_le)
      -- Apply the induction hypothesis to the `(n - t)`-uniform link `ℱ.linkAt T`.
      have hlink_sized :
          ((ℱ.linkAt T : Finset (Finset ℕ)) : Set (Finset ℕ)).Sized (n - t) := by
        simpa [hTcard] using sized_linkAt (T := T) hℱ
      have hlink_free : IsRSunflowerFree r (ℱ.linkAt T) :=
        (isRSunflowerFree_iff _ _).mpr fun hsun ↦
          (isRSunflowerFree_iff _ _).mp hfree hsun.of_linkAt
      have hlink_bound : (#(ℱ.linkAt T) : ℝ) ≤ K ^ (n - t) :=
        ih (n - t) (by omega) (ℱ.linkAt T) hlink_sized hlink_free
      -- Combine inequalities to obtain `K ^ n < K ^ n`.
      have hℱ_le_real : (#ℱ : ℝ) ≤ (#𝒢 : ℝ) * 2 ^ n * (#(ℱ.linkAt T) : ℝ) := by
        exact_mod_cast hcard_comb
      have h2C₁_pow_le_Kt : (2 * C₁) ^ n ≤ K ^ t := by
        calc (2 * C₁) ^ n ≤ (K ^ c) ^ n := pow_le_pow_left₀ h2C₁_nonneg h2C₁_le_Kc n
          _ = (K ^ c) ^ (n : ℝ) := (Real.rpow_natCast (K ^ c) n).symm
          _ = K ^ (c * (n : ℝ)) := (Real.rpow_mul hK_nonneg c (n : ℝ)).symm
          _ ≤ K ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le hK_ge1 hcn_le_t
          _ = K ^ t := Real.rpow_natCast K t
      have hfinal : (#ℱ : ℝ) ≤ K ^ n := by
        calc (#ℱ : ℝ) ≤ (#𝒢 : ℝ) * 2 ^ n * (#(ℱ.linkAt T) : ℝ) := hℱ_le_real
          _ ≤ C₁ ^ n * 2 ^ n * K ^ (n - t) := by
            have h1 : (#𝒢 : ℝ) * 2 ^ n ≤ C₁ ^ n * 2 ^ n :=
              mul_le_mul_of_nonneg_right h𝒢_le_C₁ (by positivity)
            exact mul_le_mul h1 hlink_bound (Nat.cast_nonneg _) (by positivity)
          _ = (2 * C₁) ^ n * K ^ (n - t) := by rw [mul_pow]; ring
          _ ≤ K ^ t * K ^ (n - t) :=
            mul_le_mul_of_nonneg_right h2C₁_pow_le_Kt (pow_nonneg hK_nonneg _)
          _ = K ^ (t + (n - t)) := (pow_add K t (n - t)).symm
          _ = K ^ n := by rw [Nat.add_sub_of_le ht_le_n]
      exact hgt.not_ge hfinal

/-- The linear pairwise-intersection question at fixed petal count `r` is equivalent to the
Erdős–Rado sunflower conjecture at `r`. -/
theorem linearIntersectionQuestion_iff_erdosRadoSunflowerConjectureAt (r : ℕ) :
    LinearIntersectionQuestion r ↔ ErdosRadoSunflowerConjectureAt r := by
  rw [linearIntersectionQuestion_def, erdosRadoSunflowerConjectureAt_def]
  constructor
  · rintro ⟨C, c, hC, hc, hLIQ⟩
    by_cases hc1 : 1 < c
    · refine ⟨C, hC, fun n ℱ hℱ hcard ↦ ?_⟩
      by_contra hnot
      have hfree : IsRSunflowerFree r ℱ := (isRSunflowerFree_iff _ _).mpr hnot
      by_cases hn0 : n = 0
      · subst hn0
        have hle : (#ℱ : ℝ) ≤ 1 := by exact_mod_cast card_le_one_of_sized_zero hℱ
        rw [pow_zero] at hcard
        linarith
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        obtain ⟨F₁, hF₁, F₂, _, _, hge⟩ := hLIQ n ℱ hn1 hℱ hfree hcard.le
        have hinter_le : #(F₁ ∩ F₂) ≤ n := by
          calc #(F₁ ∩ F₂) ≤ #F₁ := Finset.card_le_card Finset.inter_subset_left
            _ = n := hℱ hF₁
        have hinter_real : (#(F₁ ∩ F₂) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hinter_le
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        nlinarith
    · push Not at hc1
      let C₁ : ℝ := max C 1
      let K : ℝ := max 2 ((2 * C₁) ^ (1 / c))
      have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
      refine ⟨K, hK_pos, fun n ℱ hℱ hcard ↦ ?_⟩
      by_contra hnot
      have hfree : IsRSunflowerFree r ℱ := (isRSunflowerFree_iff _ _).mpr hnot
      have hle := card_le_pow_of_linearIntersection hC hc hc1 hLIQ n ℱ hℱ hfree
      exact hcard.not_ge hle
  · rintro ⟨C, hC, hER⟩
    refine ⟨C + 1, 1, by linarith, by norm_num, fun n ℱ hn1 hℱ hfree hcard ↦ ?_⟩
    have hlt : C ^ n < (C + 1) ^ n := by
      exact pow_lt_pow_left₀ (by linarith) hC.le (Nat.one_le_iff_ne_zero.mp hn1)
    exact absurd (hER n ℱ hℱ (lt_of_lt_of_le hlt hcard)) ((isRSunflowerFree_iff _ _).mp hfree)

end LinearIntersectionEquivalence

/-! ### 2. Direct Erdős–Rado Bound for `d`-Intersecting Families -/

section DirectErdosRadoBound

/-- Natural-number form of the direct Erdős–Rado bound for `d`-intersecting `n`-uniform families,
proved by induction on `d`. -/
private theorem hasRSunflower_of_dIntersecting_erdosRado_nat {α : Type*} [DecidableEq α]
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ (d n : ℕ) (ℱ : Finset (Finset α)),
      d ≤ n → (ℱ : Set (Finset α)).Sized n →
      IsDIntersecting d (ℱ : Set (Finset α)) →
      (r - 1) ^ (d + 1) * n.factorial < #ℱ * (n - d).factorial →
      HasRSunflower r ℱ := by
  intro d
  induction d with
  | zero =>
    intro n ℱ _ _ hInt hnat
    simp only [Nat.zero_add, pow_one, Nat.sub_zero] at hnat
    have hlt : r - 1 < #ℱ := Nat.lt_of_mul_lt_mul_right hnat
    have hr_le : r ≤ #ℱ := by omega
    obtain ⟨𝒮, h𝒮sub, h𝒮card⟩ := Finset.exists_subset_card_eq hr_le
    rw [hasRSunflower_iff]
    refine ⟨𝒮, h𝒮sub, h𝒮card, ?_⟩
    dsimp only [Set.IsSunflower]
    rw [PaperLib.Sunflower.isSunflower_iff]
    refine ⟨∅, fun A hA B hB hne ↦ ?_⟩
    have hle : #(A ∩ B) ≤ 0 :=
      (isDIntersecting_iff 0 _).mp hInt (h𝒮sub (Finset.mem_coe.mp hA))
        (h𝒮sub (Finset.mem_coe.mp hB)) hne
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
  | succ d ih =>
    intro n ℱ hdn hℱ hInt hnat
    have hn1 : 1 ≤ n := by omega
    have hℱ_pos : 0 < #ℱ := by
      by_contra h0
      have hEq0 : #ℱ = 0 := by omega
      simp [hEq0] at hnat
    have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp hℱ_pos
    -- Choose a maximal pairwise disjoint subfamily `𝒮 ⊆ ℱ`.
    classical
    let cand : Finset (Finset (Finset α)) :=
      ℱ.powerset.filter fun 𝒮 ↦ (𝒮 : Set (Finset α)).PairwiseDisjoint id
    have hcand_ne : cand.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset ℱ, ?_⟩⟩
      simp
    obtain ⟨𝒮, h𝒮cand, h𝒮max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
    have h𝒮sub : 𝒮 ⊆ ℱ := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒮cand).1
    have h𝒮disj : (𝒮 : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp h𝒮cand).2
    by_cases hr𝒮 : r ≤ #𝒮
    · obtain ⟨𝒮', h𝒮'sub, h𝒮'card⟩ := Finset.exists_subset_card_eq hr𝒮
      rw [hasRSunflower_iff]
      refine ⟨𝒮', h𝒮'sub.trans h𝒮sub, h𝒮'card, ?_⟩
      dsimp only [Set.IsSunflower]
      rw [PaperLib.Sunflower.isSunflower_iff]
      refine ⟨∅, fun A hA B hB hne ↦ ?_⟩
      have hd : Disjoint A B :=
        h𝒮disj (Finset.mem_coe.mpr (h𝒮'sub (Finset.mem_coe.mp hA)))
          (Finset.mem_coe.mpr (h𝒮'sub (Finset.mem_coe.mp hB))) hne
      exact Finset.disjoint_iff_inter_eq_empty.mp hd
    · have h𝒮_le : #𝒮 ≤ r - 1 := by omega
      let U : Finset α := 𝒮.biUnion id
      have hcover : ℱ ⊆ U.biUnion fun x ↦ ℱ.starAt {x} := by
        intro F hF
        by_cases hFS : F ∈ 𝒮
        · have hFne : F.Nonempty := Finset.card_pos.mp (by rw [hℱ hF]; omega)
          obtain ⟨x, hxF⟩ := hFne
          refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨F, hFS, hxF⟩, ?_⟩
          exact Finset.mem_starAt.mpr ⟨hF, Finset.singleton_subset_iff.mpr hxF⟩
        · have hnotcand : insert F 𝒮 ∉ cand := by
            intro hmem
            have hle := h𝒮max (insert F 𝒮) hmem
            rw [Finset.card_insert_of_notMem hFS] at hle
            omega
          have hsub' : insert F 𝒮 ∈ ℱ.powerset :=
            Finset.mem_powerset.mpr (Finset.insert_subset hF h𝒮sub)
          have hnotdisj : ¬ ((insert F 𝒮 : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint
              id :=
            fun hd ↦ hnotcand (Finset.mem_filter.mpr ⟨hsub', hd⟩)
          have hex : ∃ S ∈ 𝒮, ¬ Disjoint F S := by
            by_contra hall
            push Not at hall
            apply hnotdisj
            intro A hA B hB hAB
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hA) with rfl | hAS <;>
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hBS
            · exact absurd rfl hAB
            · exact hall B hBS
            · exact (hall A hAS).symm
            · exact h𝒮disj (Finset.mem_coe.mpr hAS) (Finset.mem_coe.mpr hBS) hAB
          obtain ⟨S, hS, hnd⟩ := hex
          obtain ⟨x, hxF, hxS⟩ := Finset.not_disjoint_iff.mp hnd
          refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨S, hS, hxS⟩, ?_⟩
          exact Finset.mem_starAt.mpr ⟨hF, Finset.singleton_subset_iff.mpr hxF⟩
      have hU_ne : U.Nonempty := by
        obtain ⟨F, hF⟩ := hℱ_ne
        obtain ⟨x, hxU, _⟩ := Finset.mem_biUnion.mp (hcover hF)
        exact ⟨x, hxU⟩
      obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image U (fun x ↦ #(ℱ.starAt {x})) hU_ne
      have hU_card : #U ≤ (r - 1) * n := by
        calc #U ≤ ∑ S ∈ 𝒮, #S := Finset.card_biUnion_le
          _ = ∑ _S ∈ 𝒮, n := Finset.sum_congr rfl fun S hS ↦ hℱ (h𝒮sub hS)
          _ = #𝒮 * n := by simp
          _ ≤ (r - 1) * n := Nat.mul_le_mul_right n h𝒮_le
      have hℱ_le : #ℱ ≤ (r - 1) * n * #(ℱ.linkAt {x}) := by
        rw [Finset.card_linkAt]
        calc #ℱ ≤ #(U.biUnion fun y ↦ ℱ.starAt {y}) := Finset.card_le_card hcover
          _ ≤ ∑ y ∈ U, #(ℱ.starAt {y}) := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ U, #(ℱ.starAt {x}) := Finset.sum_le_sum fun y hy ↦ hxmax y hy
          _ = #U * #(ℱ.starAt {x}) := by simp
          _ ≤ (r - 1) * n * #(ℱ.starAt {x}) := Nat.mul_le_mul_right _ hU_card
      have hfact : n.factorial = n * (n - 1).factorial :=
        (Nat.mul_factorial_pred (by omega)).symm
      have hsub_eq : n - (d + 1) = (n - 1) - d := by omega
      have hmul_lt :
          ((r - 1) * n) * ((r - 1) ^ (d + 1) * (n - 1).factorial) <
            ((r - 1) * n) * (#(ℱ.linkAt {x}) * ((n - 1) - d).factorial) := by
        have h1 : ((r - 1) * n) * ((r - 1) ^ (d + 1) * (n - 1).factorial) =
            (r - 1) ^ (d + 2) * n.factorial := by
          rw [hfact, pow_succ]
          ring
        have h2 : #ℱ * (n - (d + 1)).factorial ≤
            ((r - 1) * n) * (#(ℱ.linkAt {x}) * ((n - 1) - d).factorial) := by
          rw [hsub_eq, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hℱ_le
        exact lt_of_lt_of_le (h1.symm ▸ hnat) h2
      have hlink_nat :
          (r - 1) ^ (d + 1) * (n - 1).factorial <
            #(ℱ.linkAt {x}) * ((n - 1) - d).factorial :=
        Nat.lt_of_mul_lt_mul_left hmul_lt
      have hlink_sized :
          ((ℱ.linkAt {x} : Finset (Finset α)) : Set (Finset α)).Sized (n - 1) := by
        simpa using sized_linkAt (T := {x}) hℱ
      have hlink_int :
          IsDIntersecting d ((ℱ.linkAt {x} : Finset (Finset α)) : Set (Finset α)) := by
        have h1 : #({x} : Finset α) ≤ d + 1 := by simp
        simpa using hInt.linkAt h1
      exact (ih (n - 1) (ℱ.linkAt {x}) (by omega) hlink_sized hlink_int hlink_nat).of_linkAt

/-- Direct Erdős–Rado bound for `d`-intersecting `n`-uniform families: if
`#ℱ > (r - 1) ^ (d + 1) * n! / (n - d)!`, then `ℱ` contains an `r`-sunflower. -/
theorem hasRSunflower_of_dIntersecting_erdosRado {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {n d r : ℕ} (hdn : d ≤ n)
    (hℱ : (ℱ : Set (Finset α)).Sized n)
    (hInt : IsDIntersecting d (ℱ : Set (Finset α)))
    (hcard : ((r - 1 : ℕ) : ℝ) ^ (d + 1) * (n.factorial : ℝ) / ((n - d).factorial : ℝ) <
      (#ℱ : ℝ)) :
    HasRSunflower r ℱ := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [hasRSunflower_iff]
    refine ⟨∅, Finset.empty_subset _, Finset.card_empty, ?_⟩
    dsimp only [Set.IsSunflower]
    rw [PaperLib.Sunflower.isSunflower_iff]
    exact ⟨∅, fun A hA ↦ by simp at hA⟩
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hpos : (0 : ℝ) < ((n - d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul : ((r - 1 : ℕ) : ℝ) ^ (d + 1) * (n.factorial : ℝ) <
        (#ℱ : ℝ) * ((n - d).factorial : ℝ) :=
      (div_lt_iff₀ hpos).mp hcard
    have hnat : (r - 1) ^ (d + 1) * n.factorial < #ℱ * (n - d).factorial := by
      exact_mod_cast hmul
    exact hasRSunflower_of_dIntersecting_erdosRado_nat hr1 d n ℱ hdn hℱ hInt hnat

end DirectErdosRadoBound

/-! ### 3. Asymptotic Comparison of the Two Bounds -/

section AsymptoticComparison

/-- Falling-factorial lower bound: whenever `2 * m ≤ n`, `((n : ℝ) / 2) ^ m ≤ n! / (n - m)!`. -/
private theorem half_pow_le_factorial_div (n m : ℕ) (hm : 2 * m ≤ n) :
    ((n : ℝ) / 2) ^ m ≤ (n.factorial : ℝ) / ((n - m).factorial : ℝ) := by
  induction m with
  | zero =>
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hne]
  | succ m ih =>
    have hm' : 2 * m ≤ n := by omega
    have hih := ih hm'
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have hfact_nat : (n - m).factorial = (n - m) * (n - (m + 1)).factorial := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    have hfact : ((n - m).factorial : ℝ) =
        ((n - m : ℕ) : ℝ) * ((n - (m + 1)).factorial : ℝ) := by
      exact_mod_cast hfact_nat
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : (0 : ℝ) < ((n - (m + 1)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hhalf_le : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n - m) := by omega
      have hreal : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hstep : (n.factorial : ℝ) / ((n - (m + 1)).factorial : ℝ) =
        ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) * ((n - m : ℕ) : ℝ) := by
      rw [hfact]
      have h1 : ((n - m : ℕ) : ℝ) ≠ 0 := hnm_pos.ne'
      have h2 : ((n - (m + 1)).factorial : ℝ) ≠ 0 := hden_pos.ne'
      field_simp
    rw [pow_succ, hstep]
    exact mul_le_mul hih hhalf_le (by positivity) (by positivity)

/-- Elementary upper bound `5 * log L + (log L) ^ 2 ≤ L / 2` for `L ≥ 10000`. -/
private theorem five_log_add_log_sq_le_half {L : ℝ} (hL : 10000 ≤ L) :
    5 * Real.log L + (Real.log L) ^ 2 ≤ L / 2 := by
  have hL_pos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  let s : ℝ := Real.sqrt (Real.sqrt L)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsqrt_pos
  have hs_sq : s ^ 2 = Real.sqrt L := Real.sq_sqrt hsqrt_pos.le
  have hs_fourth : s ^ 4 = L := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt L) ^ 2 := by rw [hs_sq]
      _ = L := Real.sq_sqrt hL_pos.le
  have hlog_le : Real.log L ≤ 4 * s := by
    have h1 : Real.log L = 4 * Real.log s := by
      rw [← hs_fourth, Real.log_pow]
      norm_num
    have h2 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlog_nonneg : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hsqrt_ge_72 : 72 ≤ Real.sqrt L := by
    nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg L]
  have hs_le_sqrt : s ≤ Real.sqrt L := by
    nlinarith [hs_sq, hs_pos]
  have hlog_sq_le : (Real.log L) ^ 2 ≤ 16 * Real.sqrt L := by
    have h1 : (Real.log L) ^ 2 ≤ (4 * s) ^ 2 :=
      pow_le_pow_left₀ hlog_nonneg hlog_le 2
    nlinarith [hs_sq]
  have h36 : 36 * Real.sqrt L ≤ L / 2 := by
    nlinarith [Real.sq_sqrt hL_pos.le, hsqrt_ge_72]
  linarith

/-- In the regime `d ≥ c * n / log (log n)` and `3 ≤ r ≤ log n`, for sufficiently large `n`,
the direct Erdős–Rado bound `(r - 1) ^ (d + 1) * n! / (n - d)!` exceeds
`((r - 1) * n / 2) ^ (c * n / log (log n))`, which in turn exceeds the `d`-intersecting sunflower
bound `(4 * r) ^ n * (C * r * log (r * c * n / log (log n))) ^ (c * n / log (log n))`. -/
theorem erdosRado_bound_ge_dIntersecting_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ (n r d : ℕ),
      N ≤ n → 3 ≤ r → (r : ℝ) ≤ Real.log (n : ℝ) →
      c * (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (d : ℝ) → d ≤ n →
      (4 * (r : ℝ)) ^ n *
          (C * (r : ℝ) *
            Real.log ((r : ℝ) * c * (n : ℝ) / Real.log (Real.log (n : ℝ)))) ^
            (c * (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        (((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2) ^
          (c * (n : ℝ) / Real.log (Real.log (n : ℝ))) ∧
      (((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2) ^
          (c * (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        ((r - 1 : ℕ) : ℝ) ^ (d + 1) * (n.factorial : ℝ) / ((n - d).factorial : ℝ) := by
  refine ⟨1, by norm_num, fun C hC ↦ ?_⟩
  let A : ℝ := max (Real.log (2 * C)) 0
  let M : ℝ := max 10000 (2 * A + 10000)
  refine ⟨Nat.ceil (Real.exp M), fun n r d hn hr hrL hd hdn ↦ ?_⟩
  -- Basic positivity and size estimates for `n`, `L = log n`, `LL = log (log n)`, `k = n / LL`.
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  set k : ℝ := (n : ℝ) / LL
  have hM_ge : 10000 ≤ M := le_max_left _ _
  have h2A_le_M : 2 * A ≤ M := by
    have hA0 : 0 ≤ A := le_max_right _ _
    have h1 : 2 * A + 10000 ≤ M := le_max_right _ _
    linarith
  have hexpM_le_n : Real.exp M ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn_ge : 10000 ≤ (n : ℝ) := by
    have h1 : M + 1 ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hM_le_L : M ≤ L := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos M) hexpM_le_n
  have hL_ge : 10000 ≤ L := le_trans hM_ge hM_le_L
  have hL_pos : 0 < L := by linarith
  have hL_le_n : L ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hLL_ge4 : 4 ≤ LL := by
    have hexp4_lt : Real.exp 4 ≤ L := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hpow : (Real.exp 1) ^ 4 < 3 ^ 4 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      linarith
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 4) hexp4_lt
  have hLL_pos : 0 < LL := by linarith
  have hLL_lt_L : LL < L := by
    linarith [Real.log_le_sub_one_of_pos hL_pos]
  have hk_pos : 0 < k := div_pos hn_pos hLL_pos
  have hk_eq : 1 * (n : ℝ) / LL = k := by simp [k]
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hrm1_ge2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    have : 2 ≤ r - 1 := by omega
    exact_mod_cast this
  have hbase_ge_n : (n : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2 := by nlinarith
  have hbase_pos : 0 < ((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2 := by linarith
  rw [hk_eq]
  constructor
  · -- First inequality: take logarithms of both positive sides.
    have h4r_pos : 0 < 4 * (r : ℝ) := by linarith
    have harg_gt1 : 1 < (r : ℝ) * 1 * (n : ℝ) / LL := by
      rw [mul_one, one_lt_div hLL_pos]
      nlinarith
    have hlog_arg_pos : 0 < Real.log ((r : ℝ) * 1 * (n : ℝ) / LL) :=
      Real.log_pos harg_gt1
    let B : ℝ := C * (r : ℝ) * Real.log ((r : ℝ) * 1 * (n : ℝ) / LL)
    have hB_pos : 0 < B := mul_pos (mul_pos hC hr_pos) hlog_arg_pos
    have hLHS_pos : 0 < (4 * (r : ℝ)) ^ n * B ^ k :=
      mul_pos (pow_pos h4r_pos n) (Real.rpow_pos_of_pos hB_pos k)
    have hRHS_pos : 0 < (((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2) ^ k :=
      Real.rpow_pos_of_pos hbase_pos k
    rw [← Real.log_le_log_iff hLHS_pos hRHS_pos]
    rw [Real.log_mul (pow_pos h4r_pos n).ne' (Real.rpow_pos_of_pos hB_pos k).ne',
      Real.log_pow, Real.log_rpow hB_pos, Real.log_rpow hbase_pos]
    -- Upper bound `log (4 * r) ≤ 3 + LL`.
    have hlog_4r : Real.log (4 * (r : ℝ)) ≤ 3 + LL := by
      have h1 : Real.log (4 * (r : ℝ)) ≤ Real.log (4 * L) :=
        Real.log_le_log h4r_pos (by linarith)
      rw [Real.log_mul (by norm_num) hL_pos.ne'] at h1
      have hlog4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    -- Upper bound `log B ≤ A + 2 * LL`.
    have hlog_B : Real.log B ≤ A + 2 * LL := by
      have harg_le : (r : ℝ) * 1 * (n : ℝ) / LL ≤ (n : ℝ) ^ 2 := by
        rw [mul_one, div_le_iff₀ hLL_pos]
        nlinarith
      have hlog_arg_le : Real.log ((r : ℝ) * 1 * (n : ℝ) / LL) ≤ 2 * L := by
        calc Real.log ((r : ℝ) * 1 * (n : ℝ) / LL)
            ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) harg_le
          _ = 2 * L := by rw [Real.log_pow]; simp [L]
      have hB_le : B ≤ (2 * C) * L ^ 2 := by
        have h1 : C * (r : ℝ) * Real.log ((r : ℝ) * 1 * (n : ℝ) / LL) ≤ C * L * (2 * L) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrL hC.le) hlog_arg_le hlog_arg_pos.le
            (by positivity)
        linarith
      have hlog_le : Real.log B ≤ Real.log ((2 * C) * L ^ 2) :=
        Real.log_le_log hB_pos hB_le
      rw [Real.log_mul (by positivity) (pow_pos hL_pos 2).ne', Real.log_pow] at hlog_le
      have hlog2C_le_A : Real.log (2 * C) ≤ A := le_max_left _ _
      norm_num at hlog_le
      linarith
    -- Lower bound `k * log ((r - 1) * n / 2) ≥ k * L`.
    have hRHS_ge : k * L ≤ k * Real.log (((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hn_pos hbase_ge_n) hk_pos.le
    -- Reduce to `5 * LL + LL ^ 2 + A ≤ L`.
    have hLHS_le : (n : ℝ) * Real.log (4 * (r : ℝ)) + k * Real.log B ≤
        (n : ℝ) * (3 + LL) + k * (A + 2 * LL) :=
      add_le_add (mul_le_mul_of_nonneg_left hlog_4r hn_pos.le)
        (mul_le_mul_of_nonneg_left hlog_B hk_pos.le)
    have hkey : 5 * LL + LL ^ 2 + A ≤ L := by
      have h1 : 5 * LL + LL ^ 2 ≤ L / 2 := five_log_add_log_sq_le_half hL_ge
      have h2 : A ≤ L / 2 := by linarith
      linarith
    have hmid : (n : ℝ) * (3 + LL) + k * (A + 2 * LL) ≤ k * L := by
      have hmul : ((n : ℝ) * (3 + LL) + k * (A + 2 * LL)) * LL ≤ (k * L) * LL := by
        have hLL_ne : LL ≠ 0 := hLL_pos.ne'
        have hlhs : ((n : ℝ) * (3 + LL) + k * (A + 2 * LL)) * LL =
            (n : ℝ) * (5 * LL + LL ^ 2 + A) := by
          simp only [k]
          field_simp
          ring
        have hrhs : (k * L) * LL = (n : ℝ) * L := by
          simp only [k]
          field_simp
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_left hkey hn_pos.le
      exact le_of_mul_le_mul_right hmul hLL_pos
    exact le_trans hLHS_le (le_trans hmid hRHS_ge)
  · -- Second inequality: bound by `m = ⌈k⌉` and use the falling-factorial lower bound.
    let m : ℕ := Nat.ceil k
    have hk_le_m : k ≤ (m : ℝ) := Nat.le_ceil k
    have hm_le_d : m ≤ d := Nat.ceil_le.mpr (by simpa [hk_eq] using hd)
    have h2m_le_n : 2 * m ≤ n := by
      have hk_le_quarter : k ≤ (n : ℝ) / 4 := by
        simp only [k]
        rw [div_le_div_iff₀ hLL_pos (by norm_num)]
        nlinarith
      have hm_lt : (m : ℝ) < k + 1 := Nat.ceil_lt_add_one hk_pos.le
      have hreal : (2 * m : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast hreal
    have hbase_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2 := by linarith
    have hrpow_le : (((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2) ^ k ≤
        (((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hk_le_m
    have hpow_rm1 : ((r - 1 : ℕ) : ℝ) ^ m ≤ ((r - 1 : ℕ) : ℝ) ^ (d + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hfact_le : ((n : ℝ) / 2) ^ m ≤ (n.factorial : ℝ) / ((n - d).factorial : ℝ) := by
      have h1 := half_pow_le_factorial_div n m h2m_le_n
      have h2 : ((n - d).factorial : ℝ) ≤ ((n - m).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : n - d ≤ n - m)
      have h3 : (n.factorial : ℝ) / ((n - m).factorial : ℝ) ≤
          (n.factorial : ℝ) / ((n - d).factorial : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.factorial_pos _)) h2
      exact le_trans h1 h3
    calc (((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2) ^ k
        ≤ (((r - 1 : ℕ) : ℝ) * (n : ℝ) / 2) ^ m := hrpow_le
      _ = ((r - 1 : ℕ) : ℝ) ^ m * ((n : ℝ) / 2) ^ m := by
          rw [mul_div_assoc, mul_pow]
      _ ≤ ((r - 1 : ℕ) : ℝ) ^ (d + 1) * ((n.factorial : ℝ) / ((n - d).factorial : ℝ)) :=
          mul_le_mul hpow_rm1 hfact_le (by positivity) (by positivity)
      _ = ((r - 1 : ℕ) : ℝ) ^ (d + 1) * (n.factorial : ℝ) / ((n - d).factorial : ℝ) := by
          rw [mul_div_assoc]

end AsymptoticComparison

end Papers.arxiv_2307_01374
