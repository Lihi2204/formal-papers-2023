module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Partition.Equipartition
public import TauCeti.Combinatorics.Hypergraph.PairColor.Basic
public import TauCeti.Combinatorics.Hypergraph.PairColor.Density
public import TauCeti.Combinatorics.Hypergraph.PairColor.Energy
public import TauCeti.Combinatorics.Hypergraph.PairColor.Regular
public import TauCeti.Combinatorics.Hypergraph.PairColor.Regularization

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Combinatorics.Hypergraph.PairColor.SeededRegularization
import TauCeti.Combinatorics.Regularity.Partition.Equitabilise

/-!
# Regular-Pair Matchings, Pair-Color Strong Regularity, and Discrepancy Tilings

Reusable finite-combinatorial and probabilistic infrastructure supporting the finite-to-graphon
direction of `Remark 6`:

- `exists_color_matching_of_isRegularPair`: near-perfect color-`c` matching inside an
  `ε`-regular pair `(A, B)` of density at least `δ` via Hall's marriage theorem.
- `exists_pairColor_strong_regular`: multi-color strong regularity producing an equipartition pair
  `Q ≤ P` with controlled energy increment and arbitrarily fine relative cell multiplicity.
- `bilinear_abs_sum_le_of_finset`, `exists_rectTile_discrepancy_le`, and
  `exists_symm_rectTile_discrepancy_le`: extreme-point bilinear bound and sub-Gaussian
  rectangular/symmetric colorings with uniform cut-norm discrepancy.
- `exists_shift_family_bad_count_le` and `exists_perm_family_bad_count_le`: probabilistic
  cyclic-shift and intra-block permutation selection bounding bad slot-pair hits.
-/

public section

namespace Papers.arxiv_2310_06826

open Finset MeasureTheory ProbabilityTheory TauCeti
open scoped NNReal

/-! ### Near-Perfect Color Matching in an `ε`-Regular Pair -/

/-- Inside a balanced `ε`-regular pair `(A, B)` of disjoint vertex sets with `pairColorDensity`
of color `c` at least `δ` (and `16 * ε ≤ δ ^ 3`, `δ ≤ 1`), Hall's marriage theorem produces an
injective color-`c` matching covering all but at most `(4 * ε / δ) * #A` vertices of `A`. -/
theorem exists_color_matching_of_isRegularPair {κ V : Type*} [DecidableEq V]
    (S : PairColorSystem κ V) {A B : Finset V}
    (hdisj : Disjoint A B) (hcard : #A = #B) (hpos : 0 < #A)
    {c : κ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hεδ : 16 * ε ≤ δ ^ 3) (hδ1 : δ ≤ 1)
    (hreg : S.IsRegularPair ε A B) (hdens : δ ≤ (pairColorDensity S c A B : ℝ)) :
    ∃ (A' : Finset V) (f : V → V), A' ⊆ A ∧
      ((A \ A').card : ℝ) ≤ (4 * ε / δ) * #A ∧
      Set.InjOn f A' ∧ (∀ x ∈ A', f x ∈ B) ∧
      (∀ x ∈ A', S.colorOfPair x (f x) = some c) := by
  classical
  have hε2 : 8 * ε ≤ δ ^ 2 := by
    have : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
    linarith
  have hArpos : (0 : ℝ) < #A := Nat.cast_pos.mpr hpos
  have hBr : (#B : ℝ) = #A := by exact_mod_cast hcard.symm
  let badA : Finset V :=
    A.filter fun a ↦ (#(B.filter fun b ↦ S.colorOfPair a b = some c) : ℝ) < (δ / 2) * #B
  let badB : Finset V :=
    B.filter fun b ↦ (#(A.filter fun a ↦ S.colorOfPair a b = some c) : ℝ) < (δ / 2) * #A
  have hbadA_le : (#badA : ℝ) ≤ (2 * ε / δ) * #A := by
    by_cases hne : badA.Nonempty
    · have hsum_lt : (#{p ∈ badA ×ˢ B | S.colorOfPair p.1 p.2 = some c} : ℝ) <
          (δ / 2) * #badA * #B := by
        have hbi : #{p ∈ badA ×ˢ B | S.colorOfPair p.1 p.2 = some c} =
            ∑ a ∈ badA, #(B.filter fun b ↦ S.colorOfPair a b = some c) := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.card_filter]
        rw [hbi, Nat.cast_sum]
        calc ∑ a ∈ badA, (#(B.filter fun b ↦ S.colorOfPair a b = some c) : ℝ)
            < ∑ _a ∈ badA, (δ / 2) * #B :=
              Finset.sum_lt_sum_of_nonempty hne fun a ha ↦ (Finset.mem_filter.mp ha).2
          _ = (δ / 2) * #badA * #B := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hdisc := hreg.abs_card_filter_colorOfPair_sub_le (c := c) hdisj
        (Finset.filter_subset _ A : badA ⊆ A) Subset.rfl
      have hlo : (pairColorDensity S c A B : ℝ) * #badA * #B - ε * #A * #B ≤
          (#{p ∈ badA ×ˢ B | S.colorOfPair p.1 p.2 = some c} : ℝ) := by
        have h1 := (abs_le.mp hdisc).1; linarith
      have hdens_mul : δ * #badA * #B ≤ (pairColorDensity S c A B : ℝ) * #badA * #B := by
        gcongr
      have hmul : (δ / 2) * #badA * #B ≤ ε * #A * #B := by linarith
      have hBr_pos : (0 : ℝ) < #B := hBr ▸ hArpos
      have hmul2 : (δ / 2) * #badA ≤ ε * #A := le_of_mul_le_mul_right hmul hBr_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hbadB_le : (#badB : ℝ) ≤ (2 * ε / δ) * #A := by
    by_cases hne : badB.Nonempty
    · have hsum_lt : (#{p ∈ badB ×ˢ A | S.colorOfPair p.1 p.2 = some (S.rev c)} : ℝ) <
          (δ / 2) * #badB * #A := by
        have hbi : #{p ∈ badB ×ˢ A | S.colorOfPair p.1 p.2 = some (S.rev c)} =
            ∑ b ∈ badB, #(A.filter fun a ↦ S.colorOfPair a b = some c) := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp_rw [S.colorOfPair_swap_eq_some_iff, Finset.card_filter]
        rw [hbi, Nat.cast_sum]
        calc ∑ b ∈ badB, (#(A.filter fun a ↦ S.colorOfPair a b = some c) : ℝ)
            < ∑ _b ∈ badB, (δ / 2) * #A :=
              Finset.sum_lt_sum_of_nonempty hne fun b hb ↦ (Finset.mem_filter.mp hb).2
          _ = (δ / 2) * #badB * #A := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hdisc := hreg.symm.abs_card_filter_colorOfPair_sub_le (c := S.rev c) hdisj.symm
        (Finset.filter_subset _ B : badB ⊆ B) Subset.rfl
      rw [pairColorDensity_swap] at hdisc
      have hlo : (pairColorDensity S c A B : ℝ) * #badB * #A - ε * #B * #A ≤
          (#{p ∈ badB ×ˢ A | S.colorOfPair p.1 p.2 = some (S.rev c)} : ℝ) := by
        have h1 := (abs_le.mp hdisc).1; linarith
      have hdens_mul : δ * #badB * #A ≤ (pairColorDensity S c A B : ℝ) * #badB * #A := by
        gcongr
      have hmul : (δ / 2) * #badB * #A ≤ ε * #A * #A := by rw [hBr] at hlo; linarith
      have hmul2 : (δ / 2) * #badB ≤ ε * #A := le_of_mul_le_mul_right hmul hArpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  let n' : ℕ := min #(A \ badA) #(B \ badB)
  obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left _ _ : n' ≤ _)
  obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right _ _ : n' ≤ _)
  have hA'_in : A' ⊆ A := hA'_sub.trans Finset.sdiff_subset
  have hB'_in : B' ⊆ B := hB'_sub.trans Finset.sdiff_subset
  have hdropA : (#(A \ A') : ℝ) ≤ (2 * ε / δ) * #A := by
    have h1 : #(A \ badA) = #A - #badA := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h2 : #(B \ badB) = #B - #badB := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h3 : #(A \ A') = #A - n' := Finset.card_sdiff_of_subset hA'_in |>.trans (by rw [hA'_card])
    have hle_max : #(A \ A') ≤ max #badA #badB := by omega
    have hmax_le : ((max #badA #badB : ℕ) : ℝ) ≤ (2 * ε / δ) * #A := by
      push_cast; exact max_le hbadA_le hbadB_le
    exact (Nat.cast_le.mpr hle_max).trans hmax_le
  have hdropB : (#(B \ B') : ℝ) ≤ (2 * ε / δ) * #A := by
    have h1 : #(B \ B') = #B - #B' := Finset.card_sdiff_of_subset hB'_in
    have h2 : #(A \ A') = #A - #A' := Finset.card_sdiff_of_subset hA'_in
    have heq : #(B \ B') = #(A \ A') := by rw [h1, h2, hcard, hA'_card, hB'_card]
    rwa [heq]
  have h2ε_le : 2 * ε / δ ≤ δ / 4 := by
    rw [div_le_div_iff₀ hδ (by norm_num)]; linarith
  have hn'_pos : 0 < n' := by
    have hdrop_lt : (#(A \ A') : ℝ) < #A := by
      have h2ε_lt : 2 * ε / δ ≤ 1 / 4 := h2ε_le.trans (by linarith)
      have : (2 * ε / δ) * #A < #A := by nlinarith
      exact hdropA.trans_lt this
    have h3 : #(A \ A') = #A - n' := Finset.card_sdiff_of_subset hA'_in |>.trans (by rw [hA'_card])
    have h4 : #A - n' < #A := Nat.cast_lt.mp (h3 ▸ hdrop_lt)
    omega
  have hB'_pos : 0 < #B' := by rw [hB'_card]; exact hn'_pos
  obtain ⟨b_def, hb_def⟩ := Finset.card_pos.mp hB'_pos
  have hdegA : ∀ a ∈ A', (δ / 4) * #A ≤ (#(B'.filter fun b ↦ S.colorOfPair a b = some c) : ℝ) :=
    fun a ha ↦ by
      have haA : a ∈ A := hA'_in ha
      have ha_good : a ∉ badA := (Finset.mem_sdiff.mp (hA'_sub ha)).2
      have hge : (δ / 2) * #B ≤ (#(B.filter fun b ↦ S.colorOfPair a b = some c) : ℝ) :=
        not_lt.mp fun hlt ↦ ha_good (Finset.mem_filter.mpr ⟨haA, hlt⟩)
      rw [hBr] at hge
      have hsub : B.filter (fun b ↦ S.colorOfPair a b = some c) ⊆
          (B'.filter fun b ↦ S.colorOfPair a b = some c) ∪ (B \ B') := fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hb ⊢
        by_cases hb' : b ∈ B'
        · exact .inl ⟨hb', hb.2⟩
        · exact .inr ⟨hb.1, hb'⟩
      have hc := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _)
      have hcr : (#(B.filter fun b ↦ S.colorOfPair a b = some c) : ℝ) ≤
          #(B'.filter fun b ↦ S.colorOfPair a b = some c) + #(B \ B') := by exact_mod_cast hc
      have hdrop_mul : (2 * ε / δ) * #A ≤ (δ / 4) * #A := by gcongr
      linarith
  have hdegB : ∀ b ∈ B', (δ / 4) * #A ≤ (#(A'.filter fun a ↦ S.colorOfPair a b = some c) : ℝ) :=
    fun b hb ↦ by
      have hbB : b ∈ B := hB'_in hb
      have hb_good : b ∉ badB := (Finset.mem_sdiff.mp (hB'_sub hb)).2
      have hge : (δ / 2) * #A ≤ (#(A.filter fun a ↦ S.colorOfPair a b = some c) : ℝ) :=
        not_lt.mp fun hlt ↦ hb_good (Finset.mem_filter.mpr ⟨hbB, hlt⟩)
      have hsub : A.filter (fun a ↦ S.colorOfPair a b = some c) ⊆
          (A'.filter fun a ↦ S.colorOfPair a b = some c) ∪ (A \ A') := fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at ha ⊢
        by_cases ha' : a ∈ A'
        · exact .inl ⟨ha', ha.2⟩
        · exact .inr ⟨ha.1, ha'⟩
      have hc := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _)
      have hcr : (#(A.filter fun a ↦ S.colorOfPair a b = some c) : ℝ) ≤
          #(A'.filter fun a ↦ S.colorOfPair a b = some c) + #(A \ A') := by exact_mod_cast hc
      have hdrop_mul : (2 * ε / δ) * #A ≤ (δ / 4) * #A := by gcongr
      linarith
  let r : ↥A' → ↥B' → Prop := fun a b ↦ S.colorOfPair a.1 b.1 = some c
  have hhall : ∀ U : Finset ↥A', #U ≤ #{b : ↥B' | ∃ a ∈ U, r a b} := fun U ↦ by
    let U₀ : Finset V := U.image Subtype.val
    let N₀ : Finset V := B'.filter fun b ↦ ∃ a ∈ U₀, S.colorOfPair a b = some c
    have hU₀_sub : U₀ ⊆ A' := fun _ hx ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact a.2
    have hU₀_card : #U₀ = #U := Finset.card_image_of_injective U Subtype.val_injective
    have hN₀_card : #{b : ↥B' | ∃ a ∈ U, r a b} = #N₀ := by
      refine Finset.card_nbij' (fun b ↦ b.1) (fun b ↦ if hb : b ∈ B' then ⟨b, hb⟩ else
          ⟨b_def, hb_def⟩) (fun b hb ↦ ?_) (fun b hb ↦ ?_) ?_ ?_
      · obtain ⟨_, a, haU, har⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨b.2, a.1, Finset.mem_image.mpr ⟨a, haU, rfl⟩, har⟩
      · obtain ⟨hbB, a, haU₀, har⟩ := Finset.mem_filter.mp hb
        obtain ⟨a', ha'U, rfl⟩ := Finset.mem_image.mp haU₀
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, a', ha'U, ?_⟩
        dsimp only [r]; simp only [hbB, ↓reduceDIte]; exact har
      · intro b _; simp
      · intro b hb; dsimp only; split_ifs with h
        · rfl
        · exact absurd (Finset.mem_filter.mp hb).1 h
    rw [← hU₀_card, hN₀_card]
    rcases U₀.eq_empty_or_nonempty with hU_emp | ⟨a₀, ha₀⟩
    · rw [hU_emp, Finset.card_empty]; exact Nat.zero_le _
    by_cases hsmall : (#U₀ : ℝ) ≤ (δ / 4) * #A
    · have hsub : B'.filter (fun b ↦ S.colorOfPair a₀ b = some c) ⊆ N₀ := fun b hb ↦ by
        obtain ⟨hbB, hcol⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hbB, a₀, ha₀, hcol⟩
      have h1 : (δ / 4) * #A ≤ (#N₀ : ℝ) :=
        (hdegA a₀ (hU₀_sub ha₀)).trans (mod_cast Finset.card_le_card hsub)
      exact_mod_cast hsmall.trans h1
    push Not at hsmall
    by_cases hlarge : (n' : ℝ) - (δ / 4) * #A < (#U₀ : ℝ)
    · by_cases hfull : N₀ = B'
      · rw [hfull, hB'_card]; exact Finset.card_le_card hU₀_sub |>.trans_eq hA'_card
      · have hne : (B' \ N₀).Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦
          hfull (Finset.Subset.antisymm (Finset.filter_subset _ _)
            (Finset.sdiff_eq_empty_iff_subset.mp hemp))
        obtain ⟨b₀, hb₀⟩ := hne
        obtain ⟨hb₀B', hb₀N⟩ := Finset.mem_sdiff.mp hb₀
        have hsub : A'.filter (fun a ↦ S.colorOfPair a b₀ = some c) ⊆ A' \ U₀ := fun a ha ↦ by
          obtain ⟨haA', hcol⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_sdiff.mpr ⟨haA', fun haU ↦
            hb₀N (Finset.mem_filter.mpr ⟨hb₀B', a, haU, hcol⟩)⟩
        have h1 : (δ / 4) * #A ≤ (#(A' \ U₀) : ℝ) :=
          (hdegB b₀ hb₀B').trans (mod_cast Finset.card_le_card hsub)
        have h2 : (#(A' \ U₀) : ℝ) = n' - #U₀ := by
          rw [Finset.card_sdiff_of_subset hU₀_sub, hA'_card,
            Nat.cast_sub (Finset.card_le_card hU₀_sub |>.trans_eq hA'_card)]
        linarith
    push Not at hlarge
    let T : Finset V := B' \ N₀
    have hT_sub : T ⊆ B := Finset.sdiff_subset.trans hB'_in
    have hU₀_inA : U₀ ⊆ A := hU₀_sub.trans hA'_in
    have hemp : #{p ∈ U₀ ×ˢ T | S.colorOfPair p.1 p.2 = some c} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hab hcol
      obtain ⟨haU, hbT⟩ := Finset.mem_product.mp hab
      obtain ⟨hbB', hbN⟩ := Finset.mem_sdiff.mp hbT
      exact hbN (Finset.mem_filter.mpr ⟨hbB', a, haU, hcol⟩)
    have hdisc := hreg.abs_card_filter_colorOfPair_sub_le (c := c) hdisj hU₀_inA hT_sub
    have hdens_nonneg : (0 : ℝ) ≤ (pairColorDensity S c A B : ℝ) := hδ.le.trans hdens
    rw [hemp, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (pairColorDensity S c A B : ℝ) * #U₀ * #T)] at hdisc
    have hT_mul : δ * ((δ / 4) * #A) * #T ≤ ε * #A * #A := by
      have h1 : δ * ((δ / 4) * #A) * #T ≤ (pairColorDensity S c A B : ℝ) * #U₀ * #T := by
        gcongr
      exact h1.trans (hdisc.trans_eq (by rw [hBr]))
    have hT_le : (#T : ℝ) ≤ (δ / 4) * #A := by
      have hpos_coeff : (0 : ℝ) < δ * ((δ / 4) * #A) := by positivity
      refine le_of_mul_le_mul_left (hT_mul.trans ?_) hpos_coeff
      have hsq : (δ * ((δ / 4) * #A)) * ((δ / 4) * #A) = (δ ^ 3 / 16) * (#A * #A) := by ring
      rw [hsq]
      have hle_coeff : ε ≤ δ ^ 3 / 16 := by linarith
      calc ε * #A * #A = ε * (#A * #A) := by ring
        _ ≤ (δ ^ 3 / 16) * (#A * #A) := by gcongr
    have hN₀_eq : (#N₀ : ℝ) = n' - #T := by
      have hNsub : N₀ ⊆ B' := Finset.filter_subset _ _
      rw [show #T = #B' - #N₀ from Finset.card_sdiff_of_subset hNsub, hB'_card,
        Nat.cast_sub (Finset.card_le_card hNsub |>.trans_eq hB'_card)]
      ring
    exact_mod_cast (hlarge.trans (by linarith : (n' : ℝ) - (δ / 4) * #A ≤ (#N₀ : ℝ)))
  obtain ⟨g, hg_inj, hg_rel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hhall
  refine ⟨A', fun x ↦ if hx : x ∈ A' then (g ⟨x, hx⟩).1 else x, hA'_in, ?_, ?_, ?_, ?_⟩
  · exact hdropA.trans (by gcongr; linarith)
  · intro x hx y hy hxy
    have hx' : x ∈ A' := hx
    have hy' : y ∈ A' := hy
    dsimp only at hxy; simp only [hx', hy', ↓reduceDIte] at hxy
    exact congrArg Subtype.val (hg_inj (Subtype.ext hxy))
  · intro x hx; have hx' : x ∈ A' := hx; dsimp only; simp only [hx', ↓reduceDIte]
    exact hB'_in (g ⟨x, hx'⟩).2
  · intro x hx; have hx' : x ∈ A' := hx; dsimp only; simp only [hx', ↓reduceDIte]
    exact hg_rel ⟨x, hx'⟩

/-! ### Multi-Color Strong Regularity -/

private theorem le_equitablePairColorRegularityBound {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    l ≤ equitablePairColorRegularityBound ε l := by
  rw [equitablePairColorRegularityBound_def]
  refine (le_max_left l 1).trans ?_
  induction ⌊2 / ε ^ 5⌋₊ + 1 with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_ceil_mul_mul_four_pow_sq hε _)

private noncomputable def strongRegBound (ε_fine : ℕ → ℝ) (a_fn : ℕ → ℕ) (K₀ : ℕ) : ℕ → ℕ
  | 0 => K₀
  | t + 1 =>
    let b := strongRegBound ε_fine a_fn K₀ t
    max b ((Finset.range (b + 1)).sup fun k ↦ equitablePairColorRegularityBound (ε_fine k)
      (a_fn k * k))

/-- **Pair-color strong regularity.** For any `K₀ ≥ 1`, `η_energy > 0`, positive fine schedule
`ε_fine`, and relative multiplicity schedule `a_fn ≥ 1`, there exists a graph-independent bound
`B_bound` such that every `PairColorSystem` on `V` with `B_bound ≤ |V|` admits equipartitions
`Q ≤ P` with `K₀ ≤ #P.parts`, `a_fn #P.parts * #P.parts ≤ #Q.parts ≤ B_bound`, at most
`ε_fine #P.parts |V|²` irregular pair entries in `Q`, and `S.energy Q - S.energy P ≤ η_energy`. -/
theorem exists_pairColor_strong_regular {κ : Type*} [Fintype κ]
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {η_energy : ℝ} (hη : 0 < η_energy)
    (ε_fine : ℕ → ℝ) (hε : ∀ k, 0 < ε_fine k) (a_fn : ℕ → ℕ) (ha : ∀ k, 1 ≤ a_fn k) :
    ∃ B_bound : ℕ, 1 ≤ B_bound ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (S : PairColorSystem κ V),
        B_bound ≤ Fintype.card V →
        ∃ (P Q : Finpartition (univ : Finset V)),
          Q ≤ P ∧ P.IsEquipartition ∧ Q.IsEquipartition ∧
          K₀ ≤ #P.parts ∧ a_fn #P.parts * #P.parts ≤ #Q.parts ∧ #Q.parts ≤ B_bound ∧
          (∑ AB ∈ S.irregularPairs (ε_fine #P.parts) Q, (#AB.1 * #AB.2 : ℝ)) ≤
            ε_fine #P.parts * (Fintype.card V : ℝ) ^ 2 ∧
          S.energy Q - S.energy P ≤ η_energy := by
  let stepBound : ℕ → ℕ := fun k ↦ equitablePairColorRegularityBound (ε_fine k) (a_fn k * k)
  let boundAt := strongRegBound ε_fine a_fn K₀
  have hbound_mono : ∀ t, boundAt t ≤ boundAt (t + 1) := fun t ↦ le_max_left _ _
  have hbound_le : ∀ {t₁ t₂}, t₁ ≤ t₂ → boundAt t₁ ≤ boundAt t₂ := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hbound_mono _)
  let T : ℕ := ⌊1 / η_energy⌋₊
  refine ⟨boundAt (T + 1), hK₀.trans (hbound_le (Nat.zero_le _)),
    fun {V} _ _ S hN ↦ ?_⟩
  have hstep : ∀ (t : ℕ) (_ : t ≤ T) (P : Finpartition (univ : Finset V)), P.IsEquipartition →
      K₀ ≤ #P.parts → #P.parts ≤ boundAt t →
      ∃ Q : Finpartition (univ : Finset V), Q ≤ P ∧ Q.IsEquipartition ∧
        K₀ ≤ #Q.parts ∧ a_fn #P.parts * #P.parts ≤ #Q.parts ∧ #Q.parts ≤ boundAt (t + 1) ∧
        (∑ AB ∈ S.irregularPairs (ε_fine #P.parts) Q, (#AB.1 * #AB.2 : ℝ)) ≤
          ε_fine #P.parts * (Fintype.card V : ℝ) ^ 2 := by
    intro t ht P hP hPK hPb
    let k := #P.parts
    have hstep_le : stepBound k ≤ boundAt (t + 1) :=
      (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hPb))).trans (le_max_right _ _)
    have hak_le_step : a_fn k * k ≤ stepBound k :=
      le_equitablePairColorRegularityBound (hε k) (a_fn k * k)
    have hak_le_V : a_fn k * #P.parts ≤ #(univ : Finset V) := by
      rw [Finset.card_univ]
      exact hak_le_step.trans (hstep_le.trans ((hbound_le (Nat.succ_le_succ ht)).trans hN))
    obtain ⟨P', hP'eq, hP'card, hP'P, -⟩ := hP.exists_refining_equipartition_card_eq_mul P le_rfl
      (Nat.one_le_iff_ne_zero.mp (ha k)) hak_le_V
    obtain ⟨Q, hQP', hQeq, hQcard, hQirreg⟩ :=
      S.exists_refining_equipartition_sum_irregularPairs_le P' hP'eq (hε k)
    have hQP : Q ≤ P := hQP'.trans hP'P
    have hP'Q_card : #P'.parts ≤ #Q.parts := Finpartition.card_mono hQP'
    have hQ_le_step : #Q.parts ≤ stepBound k := by
      simpa [stepBound, hP'card] using hQcard
    exact ⟨Q, hQP, hQeq, hPK.trans (Finpartition.card_mono hQP), hP'card ▸ hP'Q_card,
      hQ_le_step.trans hstep_le, hQirreg⟩
  have hiter : ∀ i : ℕ, i ≤ T → ∃ (P Q : Finpartition (univ : Finset V)),
      Q ≤ P ∧ P.IsEquipartition ∧ Q.IsEquipartition ∧
      K₀ ≤ #P.parts ∧ a_fn #P.parts * #P.parts ≤ #Q.parts ∧ #Q.parts ≤ boundAt (i + 1) ∧
      (∑ AB ∈ S.irregularPairs (ε_fine #P.parts) Q, (#AB.1 * #AB.2 : ℝ)) ≤
        ε_fine #P.parts * (Fintype.card V : ℝ) ^ 2 ∧
      (S.energy Q - S.energy P ≤ η_energy ∨ η_energy * (i + 1) < S.energy Q) := by
    intro i hi
    induction i with
    | zero =>
      have hK₀V : K₀ ≤ #(univ : Finset V) := by
        rw [Finset.card_univ]
        exact (hbound_le (Nat.zero_le _)).trans hN
      obtain ⟨P₀, hP₀eq, hP₀card⟩ := Finpartition.exists_equipartition_card_eq
        (univ : Finset V) (Nat.one_le_iff_ne_zero.mp hK₀) hK₀V
      obtain ⟨Q₀, hQP, hQeq, _, hQmul, hQbd, hQirreg⟩ :=
        hstep 0 (Nat.zero_le T) P₀ hP₀eq hP₀card.ge hP₀card.le
      refine ⟨P₀, Q₀, hQP, hP₀eq, hQeq, hP₀card.ge, hQmul, hQbd, hQirreg, ?_⟩
      rcases le_or_gt (S.energy Q₀ - S.energy P₀) η_energy with hle | hgt
      · exact .inl hle
      · right; have := S.energy_nonneg P₀; push_cast; linarith
    | succ i ih =>
      obtain ⟨P, Q, hQP, hPeq, hQeq, hPK, hQmul, hQbd, hQirreg, hgap⟩ := ih (Nat.le_of_succ_le hi)
      have hbd_succ : boundAt (i + 1) ≤ boundAt (i + 1 + 1) := hbound_mono (i + 1)
      rcases hgap with hclose | hgt
      · exact ⟨P, Q, hQP, hPeq, hQeq, hPK, hQmul, hQbd.trans hbd_succ, hQirreg, .inl hclose⟩
      · have hQK : K₀ ≤ #Q.parts := hPK.trans (Finpartition.card_mono hQP)
        obtain ⟨R, hRQ, hReq, _, hRmul, hRbd, hRirreg⟩ := hstep (i + 1) hi Q hQeq hQK hQbd
        refine ⟨Q, R, hRQ, hQeq, hReq, hQK, hRmul, hRbd, hRirreg, ?_⟩
        rcases le_or_gt (S.energy R - S.energy Q) η_energy with hle | hgt'
        · exact .inl hle
        · right; push_cast; linarith
  obtain ⟨P, Q, hQP, hPeq, hQeq, hPK, hQmul, hQbd, hQirreg, hgap⟩ := hiter T le_rfl
  have hclose : S.energy Q - S.energy P ≤ η_energy := hgap.resolve_right fun h ↦ by
    have hT : 1 / η_energy < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : 1 < η_energy * ((T : ℝ) + 1) := by rwa [div_lt_iff₀ hη, mul_comm] at hT
    linarith [S.energy_le_one Q]
  exact ⟨P, Q, hQP, hPeq, hQeq, hPK, hQmul, hQbd, hQirreg, hclose⟩

/-! ### Bilinear Extreme-Point Bound and Rectangular Discrepancy Tiling -/

private theorem linear_abs_sum_le_of_finset {R : ℕ} {v : Fin R → ℝ} {C : ℝ}
    (hC : ∀ A : Finset (Fin R), |∑ a ∈ A, v a| ≤ C) :
    ∀ x : Fin R → ℝ, (∀ a, x a ∈ Set.Icc 0 1) → |∑ a, x a * v a| ≤ C := by
  have hind : ∀ n : ℕ, ∀ x : Fin R → ℝ, (∀ a, x a ∈ Set.Icc 0 1) →
      #{a : Fin R | x a ≠ 0 ∧ x a ≠ 1} = n → |∑ a, x a * v a| ≤ C := by
    intro n
    induction n with
    | zero =>
      intro x hx hn
      have h01 : ∀ a : Fin R, x a = 0 ∨ x a = 1 := fun a ↦ by
        by_contra hnot; push Not at hnot
        have ha : a ∈ Finset.univ.filter fun a : Fin R ↦ x a ≠ 0 ∧ x a ≠ 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hpos := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      let A : Finset (Fin R) := Finset.univ.filter fun a ↦ x a = 1
      have hsum : ∑ a : Fin R, x a * v a = ∑ a ∈ A, v a := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ x a = 1)]
        have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin R ↦ x a ≠ 1), x a * v a = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            have hne : x a ≠ 1 := (Finset.mem_filter.mp ha).2
            rw [(h01 a).resolve_right hne, zero_mul]
        have hone : ∑ a ∈ A, x a * v a = ∑ a ∈ A, v a :=
          Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2, one_mul]
        change (∑ a ∈ A, x a * v a) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin R ↦ x a ≠ 1), x a * v a = ∑ a ∈ A, v a
        rw [hone, hzero, add_zero]
      rw [hsum]; exact hC A
    | succ n ih =>
      intro x hx hn
      have hne : (Finset.univ.filter fun a : Fin R ↦ x a ≠ 0 ∧ x a ≠ 1).Nonempty :=
        Finset.card_pos.mp (hn ▸ Nat.succ_pos n)
      obtain ⟨a₀, ha₀⟩ := hne
      have ha₀' := (Finset.mem_filter.mp ha₀).2
      let t := x a₀
      have ht0 : 0 ≤ t := (hx a₀).1
      have ht1 : t ≤ 1 := (hx a₀).2
      let x₀ := Function.update x a₀ 0
      let x₁ := Function.update x a₀ 1
      have hx₀ : ∀ a, x₀ a ∈ Set.Icc 0 1 := fun a ↦ by
        by_cases ha : a = a₀
        · subst ha; simp [x₀]
        · simp [x₀, ha, hx a]
      have hx₁ : ∀ a, x₁ a ∈ Set.Icc 0 1 := fun a ↦ by
        by_cases ha : a = a₀
        · subst ha; simp [x₁]
        · simp [x₁, ha, hx a]
      have hsub₀ : (Finset.univ.filter fun a : Fin R ↦ x₀ a ≠ 0 ∧ x₀ a ≠ 1) =
          (Finset.univ.filter fun a : Fin R ↦ x a ≠ 0 ∧ x a ≠ 1).erase a₀ := by
        ext a; by_cases ha : a = a₀
        · subst ha; simp [x₀]
        · simp [x₀, ha]
      have hsub₁ : (Finset.univ.filter fun a : Fin R ↦ x₁ a ≠ 0 ∧ x₁ a ≠ 1) =
          (Finset.univ.filter fun a : Fin R ↦ x a ≠ 0 ∧ x a ≠ 1).erase a₀ := by
        ext a; by_cases ha : a = a₀
        · subst ha; simp [x₁]
        · simp [x₁, ha]
      have hn₀ : #{a : Fin R | x₀ a ≠ 0 ∧ x₀ a ≠ 1} = n := by
        rw [hsub₀, Finset.card_erase_of_mem ha₀, hn, Nat.add_sub_cancel]
      have hn₁ : #{a : Fin R | x₁ a ≠ 0 ∧ x₁ a ≠ 1} = n := by
        rw [hsub₁, Finset.card_erase_of_mem ha₀, hn, Nat.add_sub_cancel]
      have hid : ∑ a : Fin R, x a * v a =
          (1 - t) * (∑ a : Fin R, x₀ a * v a) + t * (∑ a : Fin R, x₁ a * v a) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a = a₀
        · subst ha; simp [x₀, x₁, t]
        · simp [x₀, x₁, ha]; ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      nlinarith [ih x₀ hx₀ hn₀, ih x₁ hx₁ hn₁]
  intro x hx; exact hind _ x hx rfl

/-- If every sub-rectangle `A ×ˢ B` of a matrix `M : Fin R → Fin R → ℝ` has `|∑_{A × B} M| ≤ C`,
then the bilinear form `|∑ a b, x a * y b * M a b|` is also at most `C` for all
`x, y : Fin R → [0, 1]`. -/
theorem bilinear_abs_sum_le_of_finset {R : ℕ} {M : Fin R → Fin R → ℝ} {C : ℝ}
    (hC : ∀ A B : Finset (Fin R), |∑ a ∈ A, ∑ b ∈ B, M a b| ≤ C)
    {x y : Fin R → ℝ} (hx : ∀ a, x a ∈ Set.Icc 0 1) (hy : ∀ b, y b ∈ Set.Icc 0 1) :
    |∑ a : Fin R, ∑ b : Fin R, x a * y b * M a b| ≤ C := by
  have h1 : ∀ B : Finset (Fin R), |∑ b ∈ B, ∑ a : Fin R, x a * M a b| ≤ C := fun B ↦ by
    have hswap : ∑ b ∈ B, ∑ a : Fin R, x a * M a b = ∑ a : Fin R, x a * ∑ b ∈ B, M a b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    rw [hswap]
    exact linear_abs_sum_le_of_finset (fun A ↦ hC A B) x hx
  have h2 := linear_abs_sum_le_of_finset h1 y hy
  have hfinal : ∑ b : Fin R, y b * ∑ a : Fin R, x a * M a b =
      ∑ a : Fin R, ∑ b : Fin R, x a * y b * M a b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [← hfinal]; exact h2

/-- Existence of a tile resolution `R ≥ 1` making the sub-Gaussian union bound strictly `< 1`. -/
theorem exists_nat_tile_size (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 2) < 1 := by
  let B : ℝ := (2 * Real.log 4 + 2) / ε ^ 2 + Real.log (2 * m + 1) + 1
  obtain ⟨R, hR⟩ := exists_nat_gt (max 1 B)
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) < R := (le_max_left 1 B).trans_lt hR
    exact_mod_cast this.le
  have hRB : B < (R : ℝ) := (le_max_right 1 B).trans_lt hR
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogm : 0 ≤ Real.log (2 * (m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm])
  have hterm1 : 0 ≤ (2 * Real.log 4 + 2) / ε ^ 2 := by positivity
  have hR_step1 : (2 * Real.log 4 + 2) / ε ^ 2 ≤ R := by linarith
  have hR_step2 : Real.log (2 * (m : ℝ) + 1) + 1 ≤ R := by linarith
  have hquad : R * Real.log 4 - ε ^ 2 * (R : ℝ) ^ 2 / 2 ≤ -R := by
    rw [div_le_iff₀ (by positivity)] at hR_step1
    nlinarith [show (0 : ℝ) ≤ R by positivity]
  have hlog_lt :
      Real.log ((2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 2)) < 0 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    have hm_lt : Real.log (2 * (m : ℝ)) < Real.log (2 * (m : ℝ) + 1) :=
      Real.log_lt_log hm_pos (by linarith)
    linarith
  have hexp_lt : Real.exp (Real.log ((2 : ℝ) * m * (4 : ℝ) ^ R *
      Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 2))) < 1 := Real.exp_lt_one_iff.mpr hlog_lt
  rw [Real.exp_log (by positivity)] at hexp_lt
  exact ⟨R, hR1, hexp_lt⟩

/-- Existence of a rectangular `Fin m`-coloring on `Fin R × Fin R` matching distribution `p` with
uniform cut-norm discrepancy at most `ε * R ^ 2` across all `A, B ⊆ Fin R` and `c : Fin m`. -/
theorem exists_rectTile_discrepancy_le {m R : ℕ} (hR1 : 1 ≤ R)
    (p : Fin m → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) {ε : ℝ} (hε : 0 < ε)
    (hbound : (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 2) < 1) :
    ∃ tile : Fin R × Fin R → Fin m, ∀ (A B : Finset (Fin R)) (c : Fin m),
      |(#((A ×ˢ B).filter fun ab ↦ tile ab = c) : ℝ) - p c * #A * #B| ≤ ε * (R : ℝ) ^ 2 := by
  classical
  have hpmf_sum : ∑ c : Fin m, ENNReal.ofReal (p c) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hp0 c), hp1, ENNReal.ofReal_one]
  let μ₀ : Measure (Fin m) :=
    (PMF.ofFintype (fun c : Fin m ↦ ENNReal.ofReal (p c)) hpmf_sum).toMeasure
  let μ : Measure (Fin R × Fin R → Fin m) := Measure.pi fun _ ↦ μ₀
  have hp_le1 : ∀ c : Fin m, p c ≤ 1 := fun c ↦
    (Finset.single_le_sum (fun x _ ↦ hp0 x) (Finset.mem_univ c)).trans_eq hp1
  let X : Fin m → Bool → Fin R × Fin R → (Fin R × Fin R → Fin m) → ℝ :=
    fun c s e ω ↦ (if s then 1 else -1) * ((if ω e = c then (1 : ℝ) else 0) - p c)
  have hX_meas : ∀ c s e, Measurable (X c s e) := fun c s e ↦
    measurable_const.mul ((Measurable.ite (measurableSet_eq_fun (measurable_pi_apply e)
      measurable_const) measurable_const measurable_const).sub measurable_const)
  have hX_mem : ∀ c s e ω, X c s e ω ∈ Set.Icc (-1 : ℝ) 1 := fun c s e ω ↦ by
    dsimp [X]; split_ifs <;> constructor <;> linarith [hp0 c, hp_le1 c]
  have hX_int0 : ∀ c s e, ∫ ω, X c s e ω ∂μ = 0 := fun c s e ↦ by
    let f : Fin m → ℝ := fun x ↦ (if s then 1 else -1) * ((if x = c then (1 : ℝ) else 0) - p c)
    have hmp : MeasurePreserving (Function.eval e) μ μ₀ := measurePreserving_eval _ e
    change ∫ ω, f (Function.eval e ω) ∂μ = 0
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply e)
      (measurable_of_countable f).stronglyMeasurable, hmp.map_eq, PMF.integral_eq_sum]
    have hsum : ∑ x : Fin m, ((PMF.ofFintype (fun c : Fin m ↦ ENNReal.ofReal (p c)) hpmf_sum)
        x).toReal • f x =
        (if s then 1 else -1) * ((∑ x : Fin m, if x = c then p x else 0) -
          (∑ x : Fin m, p x) * p c) := by
      simp only [smul_eq_mul, f, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp0 _)]
      have hterm : ∀ x : Fin m, p x * ((if s then (1 : ℝ) else -1) *
          ((if x = c then (1 : ℝ) else 0) - p c)) =
          (if s then (1 : ℝ) else -1) * ((if x = c then p x else 0) - p x * p c) := fun x ↦ by
        by_cases hx : x = c <;> by_cases hs : s <;> simp [hx, hs] <;> ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum, hp1, one_mul, Finset.sum_ite_eq']
    simp
  have hX_subG : ∀ c s e, HasSubgaussianMGF (X c s e) 1 μ := fun c s e ↦ by
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      ext; simp [Real.nnNorm_of_nonneg]
    rw [← hc]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hX_meas c s e).aemeasurable
      (Filter.Eventually.of_forall (hX_mem c s e)) (hX_int0 c s e)
  have hX_indep : ∀ c s, iIndepFun (X c s) μ := fun c s ↦ by
    let f : Fin R × Fin R → Fin m → ℝ :=
      fun _ x ↦ (if s then 1 else -1) * ((if x = c then (1 : ℝ) else 0) - p c)
    exact iIndepFun_pi fun _ ↦ (Measurable.const_mul (Measurable.sub
      (Measurable.ite (measurableSet_singleton c) measurable_const measurable_const)
      measurable_const) _).aemeasurable
  let Ev : Finset (Fin R) → Finset (Fin R) → Fin m → Bool → Set (Fin R × Fin R → Fin m) :=
    fun A B c s ↦ {ω | ε * (R : ℝ) ^ 2 ≤ ∑ e ∈ A ×ˢ B, X c s e ω}
  have hEv_le : ∀ A B c s, μ.real (Ev A B c s) ≤ Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 2) :=
    fun A B c s ↦ by
      by_cases hAB : (A ×ˢ B).Nonempty
      · have hAB_pos : (0 : ℝ) < #(A ×ˢ B) := Nat.cast_pos.mpr hAB.card_pos
        have hAB_le : (#(A ×ˢ B) : ℝ) ≤ (R : ℝ) ^ 2 := by
          have : #(A ×ˢ B) ≤ R * R := by
            rw [Finset.card_product]; exact Nat.mul_le_mul (Finset.card_le_univ A |>.trans_eq
              (Fintype.card_fin R)) (Finset.card_le_univ B |>.trans_eq (Fintype.card_fin R))
          exact_mod_cast this.trans_eq (sq R).symm
        have hsg := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (hX_indep c s)
          (s := A ×ˢ B) (fun e _ ↦ hX_subG c s e) (by positivity : 0 ≤ ε * (R : ℝ) ^ 2))
        refine hsg.trans (Real.exp_le_exp.mpr ?_)
        have hsum_c : ((∑ _e ∈ A ×ˢ B, (1 : ℝ≥0) : ℝ≥0) : ℝ) = #(A ×ˢ B) := by simp
        rw [hsum_c]
        have h1 : ε ^ 2 * (R : ℝ) ^ 2 / 2 ≤ (ε * (R : ℝ) ^ 2) ^ 2 / (2 * #(A ×ˢ B)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [sq_nonneg ε, sq_nonneg (R : ℝ)]
        rw [show -ε ^ 2 * (R : ℝ) ^ 2 / 2 = -(ε ^ 2 * (R : ℝ) ^ 2 / 2) by ring,
          show -(ε * (R : ℝ) ^ 2) ^ 2 / (2 * (#(A ×ˢ B) : ℝ)) =
            -((ε * (R : ℝ) ^ 2) ^ 2 / (2 * (#(A ×ˢ B) : ℝ))) by ring]
        exact neg_le_neg h1
      · have hemp : A ×ˢ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAB
        have hEv0 : Ev A B c s = ∅ := by
          ext ω; simp only [Ev, Set.mem_ofPred_eq, hemp, Finset.sum_empty, Set.mem_empty_iff_false,
            iff_false, not_le]
          have : (0 : ℝ) < R := by exact_mod_cast hR1
          positivity
        rw [hEv0, measureReal_empty]; exact (Real.exp_pos _).le
  let Bad : Set (Fin R × Fin R → Fin m) :=
    ⋃ A : Finset (Fin R), ⋃ B : Finset (Fin R), ⋃ c : Fin m, ⋃ s : Bool, Ev A B c s
  have hBad_lt : μ.real Bad < 1 := by
    have h1 := measureReal_iUnion_fintype_le (μ := μ)
      (fun A : Finset (Fin R) ↦ ⋃ B : Finset (Fin R), ⋃ c : Fin m, ⋃ s : Bool, Ev A B c s)
    have h2 : ∀ A, μ.real (⋃ B : Finset (Fin R), ⋃ c : Fin m, ⋃ s : Bool, Ev A B c s) ≤
        ∑ B : Finset (Fin R), ∑ c : Fin m, ∑ s : Bool, μ.real (Ev A B c s) := fun A ↦
      (measureReal_iUnion_fintype_le _).trans <| Finset.sum_le_sum fun B _ ↦
        (measureReal_iUnion_fintype_le _).trans <| Finset.sum_le_sum fun c _ ↦
          measureReal_iUnion_fintype_le _
    have h3 : μ.real Bad ≤ ∑ _A : Finset (Fin R), ∑ _B : Finset (Fin R), ∑ _c : Fin m,
        ∑ _s : Bool, Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 2) :=
      h1.trans <| (Finset.sum_le_sum fun A _ ↦ h2 A).trans <|
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ hEv_le _ _ _ _
    have hcard_fin : Fintype.card (Finset (Fin R)) = 2 ^ R := by
      rw [Fintype.card_finset, Fintype.card_fin]
    have hsum_val : (∑ _A : Finset (Fin R), ∑ _B : Finset (Fin R), ∑ _c : Fin m,
        ∑ _s : Bool, Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 2)) =
        (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
        hcard_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (4 : ℝ) ^ R = (2 : ℝ) ^ R * (2 : ℝ) ^ R by rw [← mul_pow]; norm_num]
      ring
    exact (h3.trans_eq hsum_val).trans_lt hbound
  have hex : ∃ tile : Fin R × Fin R → Fin m, tile ∉ Bad := by
    by_contra hnot; push Not at hnot
    have hsub : Set.univ ⊆ Bad := fun ω _ ↦ hnot ω
    have huniv : μ.real Set.univ ≤ μ.real Bad := measureReal_mono hsub (measure_ne_top _ _)
    rw [measureReal_def, measure_univ, ENNReal.toReal_one] at huniv
    linarith
  obtain ⟨tile, htile⟩ := hex
  refine ⟨tile, fun A B c ↦ ?_⟩
  have hpos_b : ¬ ε * (R : ℝ) ^ 2 ≤ ∑ e ∈ A ×ˢ B, X c true e tile := fun h ↦
    htile (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨c,
      Set.mem_iUnion.mpr ⟨true, h⟩⟩⟩⟩)
  have hneg_b : ¬ ε * (R : ℝ) ^ 2 ≤ ∑ e ∈ A ×ˢ B, X c false e tile := fun h ↦
    htile (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨c,
      Set.mem_iUnion.mpr ⟨false, h⟩⟩⟩⟩)
  have hsum_eq : ∑ e ∈ A ×ˢ B, ((if tile e = c then (1 : ℝ) else 0) - p c) =
      (#((A ×ˢ B).filter fun ab ↦ tile ab = c) : ℝ) - p c * #A * #B := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
      Finset.card_product, Nat.cast_mul]
    ring
  have hXtrue : ∑ e ∈ A ×ˢ B, X c true e tile =
      (#((A ×ˢ B).filter fun ab ↦ tile ab = c) : ℝ) - p c * #A * #B := by
    simpa [X] using hsum_eq
  have hXfalse : ∑ e ∈ A ×ˢ B, X c false e tile =
      -((#((A ×ˢ B).filter fun ab ↦ tile ab = c) : ℝ) - p c * #A * #B) := by
    simp only [X, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib,
      hsum_eq]
  rw [hXtrue] at hpos_b; rw [hXfalse] at hneg_b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Existence of a symmetric tile resolution `R ≥ 1` making the symmetric union bound `< 1`. -/
theorem exists_nat_symm_tile_size (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 8) < 1 := by
  obtain ⟨R, hR1, hlt⟩ := exists_nat_tile_size m hm (by positivity : 0 < ε / 2)
  refine ⟨R, hR1, ?_⟩
  rwa [show -(ε / 2) ^ 2 * (R : ℝ) ^ 2 / 2 = -ε ^ 2 * (R : ℝ) ^ 2 / 8 by ring] at hlt

/-- Symmetric variant of `exists_rectTile_discrepancy_le`: builds a symmetric `tile`
(`tile (a, b) = tile (b, a)`) with uniform rectangular cut-norm discrepancy at most `ε * R ^ 2`. -/
theorem exists_symm_rectTile_discrepancy_le {m R : ℕ} (hR1 : 1 ≤ R)
    (p : Fin m → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∑ c, p c = 1) {ε : ℝ} (hε : 0 < ε)
    (hbound : (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 8) < 1) :
    ∃ tile : Fin R × Fin R → Fin m, (∀ a b, tile (a, b) = tile (b, a)) ∧
      ∀ (A B : Finset (Fin R)) (c : Fin m),
        |(#((A ×ˢ B).filter fun ab ↦ tile ab = c) : ℝ) - p c * #A * #B| ≤ ε * (R : ℝ) ^ 2 := by
  classical
  let Upper := {e : Fin R × Fin R // e.1 ≤ e.2}
  have hpmf_sum : ∑ c : Fin m, ENNReal.ofReal (p c) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hp0 c), hp1, ENNReal.ofReal_one]
  let μ₀ : Measure (Fin m) :=
    (PMF.ofFintype (fun c : Fin m ↦ ENNReal.ofReal (p c)) hpmf_sum).toMeasure
  let μ : Measure (Upper → Fin m) := Measure.pi fun _ ↦ μ₀
  have hp_le1 : ∀ c : Fin m, p c ≤ 1 := fun c ↦
    (Finset.single_le_sum (fun x _ ↦ hp0 x) (Finset.mem_univ c)).trans_eq hp1
  let symmOf : (Upper → Fin m) → Fin R × Fin R → Fin m := fun ω ab ↦
    if h : ab.1 ≤ ab.2 then ω ⟨ab, h⟩ else ω ⟨ab.swap, le_of_not_ge h⟩
  have hsymmOf : ∀ ω a b, symmOf ω (a, b) = symmOf ω (b, a) := fun ω a b ↦ by
    dsimp only [symmOf]
    rcases lt_trichotomy a b with h | rfl | h
    · have h1 : (a, b).1 ≤ (a, b).2 := h.le
      have h2 : ¬ (b, a).1 ≤ (b, a).2 := not_le.mpr h
      simp [h1, h2]
    · simp
    · have h1 : ¬ (a, b).1 ≤ (a, b).2 := not_le.mpr h
      have h2 : (b, a).1 ≤ (b, a).2 := h.le
      simp [h1, h2]
  let w : Finset (Fin R) → Finset (Fin R) → Upper → ℝ := fun A B e ↦
    (if e.1 ∈ A ×ˢ B then 1 else 0) + (if e.1.1 ≠ e.1.2 ∧ e.1.swap ∈ A ×ˢ B then 1 else 0)
  have hw_mem : ∀ A B e, w A B e ∈ Set.Icc (0 : ℝ) 2 := fun A B e ↦ by
    dsimp [w]; split_ifs <;> constructor <;> norm_num
  let Y : Finset (Fin R) → Finset (Fin R) → Fin m → Bool → Upper → (Upper → Fin m) → ℝ :=
    fun A B c s e ω ↦ (if s then 1 else -1) * w A B e * ((if ω e = c then (1 : ℝ) else 0) - p c)
  have hY_meas : ∀ A B c s e, Measurable (Y A B c s e) := fun A B c s e ↦
    measurable_const.mul ((Measurable.ite (measurableSet_eq_fun (measurable_pi_apply e)
      measurable_const) measurable_const measurable_const).sub measurable_const)
  have hY_mem : ∀ A B c s e ω, Y A B c s e ω ∈ Set.Icc (-2 : ℝ) 2 := fun A B c s e ω ↦ by
    obtain ⟨hw0, hw2⟩ := hw_mem A B e
    have hdiff : |(if ω e = c then (1 : ℝ) else 0) - p c| ≤ 1 := by
      rw [abs_le]; split_ifs <;> constructor <;> linarith [hp0 c, hp_le1 c]
    have h1 : |Y A B c s e ω| ≤ 2 := by
      dsimp [Y]; rw [abs_mul, abs_mul]
      have hs1 : |(if s then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [hs1, one_mul, abs_of_nonneg hw0]
      nlinarith
    exact abs_le.mp h1
  have hY_int0 : ∀ A B c s e, ∫ ω, Y A B c s e ω ∂μ = 0 := fun A B c s e ↦ by
    let f : Fin m → ℝ := fun x ↦
      (if s then 1 else -1) * w A B e * ((if x = c then (1 : ℝ) else 0) - p c)
    have hmp : MeasurePreserving (Function.eval e) μ μ₀ := measurePreserving_eval _ e
    change ∫ ω, f (Function.eval e ω) ∂μ = 0
    rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply e)
      (measurable_of_countable f).stronglyMeasurable, hmp.map_eq, PMF.integral_eq_sum]
    have hsum : ∑ x : Fin m, ((PMF.ofFintype (fun c : Fin m ↦ ENNReal.ofReal (p c)) hpmf_sum)
        x).toReal • f x =
        ((if s then 1 else -1) * w A B e) * ((∑ x : Fin m, if x = c then p x else 0) -
          (∑ x : Fin m, p x) * p c) := by
      simp only [smul_eq_mul, f, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp0 _)]
      have hterm : ∀ x : Fin m, p x * (((if s then (1 : ℝ) else -1) * w A B e) *
          ((if x = c then (1 : ℝ) else 0) - p c)) =
          ((if s then (1 : ℝ) else -1) * w A B e) *
            ((if x = c then p x else 0) - p x * p c) := fun x ↦ by
        by_cases hx : x = c <;> by_cases hs : s <;> simp [hx, hs] <;> ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum, hp1, one_mul, Finset.sum_ite_eq']
    simp
  have hY_subG : ∀ A B c s e, HasSubgaussianMGF (Y A B c s e) 4 μ := fun A B c s e ↦ by
    have hc : (‖(2 : ℝ) - (-2 : ℝ)‖₊ / 2) ^ 2 = (4 : ℝ≥0) := by
      ext; simp [Real.nnNorm_of_nonneg]; norm_num
    rw [← hc]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas A B c s e).aemeasurable
      (Filter.Eventually.of_forall (hY_mem A B c s e)) (hY_int0 A B c s e)
  have hY_indep : ∀ A B c s, iIndepFun (Y A B c s) μ := fun A B c s ↦
    iIndepFun_pi fun e ↦ (Measurable.const_mul (Measurable.sub
      (Measurable.ite (measurableSet_singleton c) measurable_const measurable_const)
      measurable_const) _).aemeasurable
  let Ev : Finset (Fin R) → Finset (Fin R) → Fin m → Bool → Set (Upper → Fin m) :=
    fun A B c s ↦ {ω | ε * (R : ℝ) ^ 2 ≤ ∑ e : Upper, Y A B c s e ω}
  have hEv_le : ∀ A B c s, μ.real (Ev A B c s) ≤ Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 8) :=
    fun A B c s ↦ by
      have hcardU_pos : (0 : ℝ) < Fintype.card Upper := by
        have : Nonempty Upper := ⟨⟨(⟨0, hR1⟩, ⟨0, hR1⟩), le_rfl⟩⟩
        exact Nat.cast_pos.mpr Fintype.card_pos
      have hcardU_le : (Fintype.card Upper : ℝ) ≤ (R : ℝ) ^ 2 := by
        have : Fintype.card Upper ≤ Fintype.card (Fin R × Fin R) := Fintype.card_subtype_le _
        have : Fintype.card Upper ≤ R * R := by simpa [Fintype.card_fin] using this
        exact_mod_cast this.trans_eq (sq R).symm
      have hsg := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (hY_indep A B c s)
        (s := Finset.univ) (fun e _ ↦ hY_subG A B c s e) (by positivity : 0 ≤ ε * (R : ℝ) ^ 2))
      refine hsg.trans (Real.exp_le_exp.mpr ?_)
      have hsum_c : ((∑ _e : Upper, (4 : ℝ≥0) : ℝ≥0) : ℝ) = 4 * Fintype.card Upper := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_c]
      have h1 : ε ^ 2 * (R : ℝ) ^ 2 / 8 ≤
          (ε * (R : ℝ) ^ 2) ^ 2 / (2 * (4 * Fintype.card Upper)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [sq_nonneg ε, sq_nonneg (R : ℝ)]
      rw [show -ε ^ 2 * (R : ℝ) ^ 2 / 8 = -(ε ^ 2 * (R : ℝ) ^ 2 / 8) by ring,
        show -(ε * (R : ℝ) ^ 2) ^ 2 / (2 * (4 * (Fintype.card Upper : ℝ))) =
          -((ε * (R : ℝ) ^ 2) ^ 2 / (2 * (4 * (Fintype.card Upper : ℝ)))) by ring]
      exact neg_le_neg h1
  let Bad : Set (Upper → Fin m) :=
    ⋃ A : Finset (Fin R), ⋃ B : Finset (Fin R), ⋃ c : Fin m, ⋃ s : Bool, Ev A B c s
  have hBad_lt : μ.real Bad < 1 := by
    have h1 := measureReal_iUnion_fintype_le (μ := μ)
      (fun A : Finset (Fin R) ↦ ⋃ B : Finset (Fin R), ⋃ c : Fin m, ⋃ s : Bool, Ev A B c s)
    have h2 : ∀ A, μ.real (⋃ B : Finset (Fin R), ⋃ c : Fin m, ⋃ s : Bool, Ev A B c s) ≤
        ∑ B : Finset (Fin R), ∑ c : Fin m, ∑ s : Bool, μ.real (Ev A B c s) := fun A ↦
      (measureReal_iUnion_fintype_le _).trans <| Finset.sum_le_sum fun B _ ↦
        (measureReal_iUnion_fintype_le _).trans <| Finset.sum_le_sum fun c _ ↦
          measureReal_iUnion_fintype_le _
    have h3 : μ.real Bad ≤ ∑ _A : Finset (Fin R), ∑ _B : Finset (Fin R), ∑ _c : Fin m,
        ∑ _s : Bool, Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 8) :=
      h1.trans <| (Finset.sum_le_sum fun A _ ↦ h2 A).trans <|
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ hEv_le _ _ _ _
    have hcard_fin : Fintype.card (Finset (Fin R)) = 2 ^ R := by
      rw [Fintype.card_finset, Fintype.card_fin]
    have hsum_val : (∑ _A : Finset (Fin R), ∑ _B : Finset (Fin R), ∑ _c : Fin m,
        ∑ _s : Bool, Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 8)) =
        (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε ^ 2 * (R : ℝ) ^ 2 / 8) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
        hcard_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [show (4 : ℝ) ^ R = (2 : ℝ) ^ R * (2 : ℝ) ^ R by rw [← mul_pow]; norm_num]
      ring
    exact (h3.trans_eq hsum_val).trans_lt hbound
  have hex : ∃ ω : Upper → Fin m, ω ∉ Bad := by
    by_contra hnot; push Not at hnot
    have hsub : Set.univ ⊆ Bad := fun ω _ ↦ hnot ω
    have huniv : μ.real Set.univ ≤ μ.real Bad := measureReal_mono hsub (measure_ne_top _ _)
    rw [measureReal_def, measure_univ, ENNReal.toReal_one] at huniv
    linarith
  obtain ⟨ω, hω⟩ := hex
  refine ⟨symmOf ω, hsymmOf ω, fun A B c ↦ ?_⟩
  have hsum_id : ∀ s : Bool, ∑ e : Upper, Y A B c s e ω =
      (if s then 1 else -1) * ((#((A ×ˢ B).filter fun ab ↦ symmOf ω ab = c) : ℝ) - p c * #A * #B) :=
    fun s ↦ by
      let g : Fin m → ℝ := fun k ↦ (if k = c then (1 : ℝ) else 0) - p c
      have h1 : ∑ e : Upper, Y A B c s e ω =
          (if s then 1 else -1) * ∑ e : Upper, w A B e * g (ω e) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by dsimp [Y, g]; ring
      have h2 : ∑ e : Upper, w A B e * g (ω e) =
          (∑ e ∈ Finset.univ.filter (fun e : Upper ↦ e.1 ∈ A ×ˢ B), g (ω e)) +
          (∑ e ∈ Finset.univ.filter (fun e : Upper ↦ e.1.1 ≠ e.1.2 ∧ e.1.swap ∈ A ×ˢ B),
            g (ω e)) := by
        simp_rw [w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          ← Finset.sum_filter]
      have hU₁ : ∑ e ∈ Finset.univ.filter (fun e : Upper ↦ e.1 ∈ A ×ˢ B), g (ω e) =
          ∑ ab ∈ (A ×ˢ B).filter (fun ab ↦ ab.1 ≤ ab.2), g (symmOf ω ab) := by
        refine Finset.sum_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun ab hab ↦ ?_)
          (fun e _ ↦ by dsimp [symmOf]; simp only [e.2, ↓reduceDIte]; rfl)
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2, e.2⟩
        · obtain ⟨habAB, hle⟩ := Finset.mem_filter.mp hab
          exact ⟨⟨ab, hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, habAB⟩, rfl⟩
      have hU₂ : ∑ e ∈ Finset.univ.filter
            (fun e : Upper ↦ e.1.1 ≠ e.1.2 ∧ e.1.swap ∈ A ×ˢ B), g (ω e) =
          ∑ ab ∈ (A ×ˢ B).filter (fun ab ↦ ¬ ab.1 ≤ ab.2), g (symmOf ω ab) := by
        refine Finset.sum_bij (fun e _ ↦ e.1.swap) (fun e he ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext (Prod.swap_injective h)) (fun ab hab ↦ ?_) (fun e he ↦ ?_)
        · obtain ⟨hne, hmem⟩ := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨hmem, not_le.mpr (lt_of_le_of_ne e.2 hne)⟩
        · obtain ⟨habAB, hnle⟩ := Finset.mem_filter.mp hab
          have hlt : ab.2 < ab.1 := lt_of_not_ge hnle
          refine ⟨⟨ab.swap, hlt.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
            Prod.swap_swap ab⟩
          · exact hlt.ne
          · simpa using habAB
        · obtain ⟨hne, _⟩ := (Finset.mem_filter.mp he).2
          have hnle : ¬ e.1.2 ≤ e.1.1 := not_le.mpr (lt_of_le_of_ne e.2 hne)
          dsimp [symmOf]; simp only [hnle, ↓reduceDIte]
          exact congrArg (fun p ↦ g (ω p)) (Subtype.ext (Prod.swap_swap _))
      have hU_tot : ∑ ab ∈ A ×ˢ B, g (symmOf ω ab) =
          (#((A ×ˢ B).filter fun ab ↦ symmOf ω ab = c) : ℝ) - p c * #A * #B := by
        rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
          Finset.card_product, Nat.cast_mul]
        ring
      rw [h1, h2, hU₁, hU₂, Finset.sum_filter_add_sum_filter_not, hU_tot]
  have hpos_b : ¬ ε * (R : ℝ) ^ 2 ≤ ∑ e : Upper, Y A B c true e ω := fun h ↦
    hω (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨c,
      Set.mem_iUnion.mpr ⟨true, h⟩⟩⟩⟩)
  have hneg_b : ¬ ε * (R : ℝ) ^ 2 ≤ ∑ e : Upper, Y A B c false e ω := fun h ↦
    hω (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨c,
      Set.mem_iUnion.mpr ⟨false, h⟩⟩⟩⟩)
  simp only [hsum_id true, ↓reduceIte, one_mul] at hpos_b
  simp only [hsum_id false, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hneg_b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Probabilistic Cyclic-Shift and Permutation-Family Selection -/

private theorem sum_pi_fin_two {k q : ℕ} {i j : Fin k} (hij : i ≠ j)
    (g : Fin q → Fin q → ℝ) :
    ∑ a : Fin k → Fin q, g (a i) (a j) =
      (q : ℝ) ^ (k - 2) * ∑ u : Fin q, ∑ v : Fin q, g u v := by
  let rest := {t : Fin k // t ≠ i ∧ t ≠ j}
  let e : (Fin k → Fin q) ≃ (Fin q × Fin q) × (rest → Fin q) :=
    { toFun := fun a ↦ ((a i, a j), fun t ↦ a t.1)
      invFun := fun p t ↦
        if h1 : t = i then p.1.1 else if h2 : t = j then p.1.2 else p.2 ⟨t, h1, h2⟩
      left_inv := fun a ↦ by
        ext t; by_cases h1 : t = i
        · subst h1; simp
        · by_cases h2 : t = j
          · subst h2; simp [hij.symm]
          · simp [h1, h2]
      right_inv := fun ⟨⟨u, v⟩, r⟩ ↦ by
        ext1
        · ext1
          · simp
          · simp [hij.symm]
        · ext ⟨t, ht1, ht2⟩; simp [ht1, ht2] }
  have hsum : ∑ a : Fin k → Fin q, g (a i) (a j) =
      ∑ p : (Fin q × Fin q) × (rest → Fin q), g p.1.1 p.1.2 :=
    Fintype.sum_equiv e _ (fun p ↦ g p.1.1 p.1.2) fun a ↦ rfl
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_rest : Fintype.card rest = k - 2 := by
    have hsub : (Finset.univ.filter fun t : Fin k ↦ t ≠ i ∧ t ≠ j) =
        (Finset.univ \ {i, j} : Finset (Fin k)) := by
      ext t; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
  rw [Fintype.card_fun, hcard_rest, Fintype.card_fin, Fintype.sum_prod_type]
  push_cast; rfl

/-- Given a finite collection of slot pairs `((i, x), (j, y))` with `i ≠ j` across `k` groups of
`q` cells and a bad-pair predicate `isBad`, there exists a cyclic shift `a : Fin k → Fin q`
such that the shifted pairing hits at most the uniform average over `a : Fin k → Fin q`. -/
theorem exists_shift_family_bad_count_le {k q : ℕ} (_hk : 1 ≤ k) (hq : 1 ≤ q)
    (Pairs : Finset ((Fin k × Fin q) × (Fin k × Fin q)))
    (hPairs : ∀ p ∈ Pairs, p.1.1 ≠ p.2.1)
    (isBad : Fin k → Fin k → Fin q → Fin q → Prop)
    [∀ i j, DecidableRel (isBad i j)] :
    ∃ a : Fin k → Fin q,
      (#(Pairs.filter fun p ↦ isBad p.1.1 p.2.1 (p.1.2 + a p.1.1) (p.2.2 + a p.2.1)) : ℝ) ≤
        ∑ p ∈ Pairs,
          (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
            isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) / (q : ℝ) ^ 2 := by
  classical
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let f : (Fin k → Fin q) → ℝ := fun a ↦
    (#(Pairs.filter fun p ↦ isBad p.1.1 p.2.1 (p.1.2 + a p.1.1) (p.2.2 + a p.2.1)) : ℝ)
  let bound : ℝ := ∑ p ∈ Pairs,
    (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
      isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) / (q : ℝ) ^ 2
  have hsum_eq : ∑ a : Fin k → Fin q, f a = (q : ℝ) ^ k * bound := by
    have hf : ∀ a, f a = ∑ p ∈ Pairs,
        (if isBad p.1.1 p.2.1 (p.1.2 + a p.1.1) (p.2.2 + a p.2.1) then (1 : ℝ) else 0) :=
      fun a ↦ by simp [f, Finset.sum_boole]
    simp_rw [hf]
    rw [Finset.sum_comm]
    have hterm : ∀ p ∈ Pairs,
        ∑ a : Fin k → Fin q,
          (if isBad p.1.1 p.2.1 (p.1.2 + a p.1.1) (p.2.2 + a p.2.1) then (1 : ℝ) else 0) =
          (q : ℝ) ^ k *
            ((#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
              isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) / (q : ℝ) ^ 2) := fun p hp ↦ by
      have hpne : p.1.1 ≠ p.2.1 := hPairs p hp
      have hk2 : 2 ≤ k := by
        have hfin : (Finset.univ : Finset (Fin k)).card ≥ 2 := by
          rw [← Finset.card_pair hpne]; exact Finset.card_le_univ _
        simpa using hfin
      rw [sum_pi_fin_two hpne
        (fun u v ↦ if isBad p.1.1 p.2.1 (p.1.2 + u) (p.2.2 + v) then 1 else 0)]
      have hshift_uv :
          (∑ u : Fin q, ∑ v : Fin q,
            if isBad p.1.1 p.2.1 (p.1.2 + u) (p.2.2 + v) then (1 : ℝ) else 0) =
          ∑ u : Fin q, ∑ v : Fin q, if isBad p.1.1 p.2.1 u v then (1 : ℝ) else 0 := by
        refine (Fintype.sum_equiv (Equiv.addLeft p.1.2) _ (fun u ↦ ∑ v : Fin q,
          if isBad p.1.1 p.2.1 u (p.2.2 + v) then (1 : ℝ) else 0) fun _ ↦ rfl).trans ?_
        exact Finset.sum_congr rfl fun u _ ↦ Fintype.sum_equiv (Equiv.addLeft p.2.2) _
          (fun v ↦ if isBad p.1.1 p.2.1 u v then (1 : ℝ) else 0) fun _ ↦ rfl
      rw [hshift_uv, ← Finset.sum_product', Finset.univ_product_univ]
      have hcard_f : ∑ uv : Fin q × Fin q, (if isBad p.1.1 p.2.1 uv.1 uv.2 then (1 : ℝ) else 0) =
          (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
            isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_f]
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
      have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - 2) * (q : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk2]
      rw [hpow]; field_simp
    calc ∑ p ∈ Pairs, ∑ a : Fin k → Fin q,
            (if isBad p.1.1 p.2.1 (p.1.2 + a p.1.1) (p.2.2 + a p.2.1) then (1 : ℝ) else 0)
        = ∑ p ∈ Pairs, (q : ℝ) ^ k *
            ((#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
              isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) / (q : ℝ) ^ 2) := Finset.sum_congr rfl hterm
      _ = (q : ℝ) ^ k * bound := by rw [← Finset.mul_sum]
  have hcard_pi : ((Finset.univ : Finset (Fin k → Fin q)).card : ℝ) = (q : ℝ) ^ k := by
    simp [Fintype.card_fin]
  have hpi_ne : (Finset.univ : Finset (Fin k → Fin q)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hq⟩, Finset.mem_univ _⟩
  by_contra hnot; push Not at hnot
  have hgt : ∑ a : Fin k → Fin q, bound < ∑ a : Fin k → Fin q, f a :=
    Finset.sum_lt_sum_of_nonempty hpi_ne fun a _ ↦ hnot a
  rw [Finset.sum_const, nsmul_eq_mul, hcard_pi] at hgt
  linarith

private theorem perm_fiber_card_one {q : ℕ} (_hq : 1 ≤ q) (x u : Fin q) :
    q * #{ρ : Equiv.Perm (Fin q) | ρ x = u} = Fintype.card (Equiv.Perm (Fin q)) := by
  classical
  have hconst : ∀ v : Fin q, #{ρ : Equiv.Perm (Fin q) | ρ x = v} =
      #{ρ : Equiv.Perm (Fin q) | ρ x = u} := fun v ↦
    Finset.card_bij (fun ρ _ ↦ Equiv.swap u v * ρ)
      (fun ρ hρ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [(Finset.mem_filter.mp hρ).2]⟩)
      (fun ρ₁ _ ρ₂ _ h ↦ mul_left_cancel h)
      (fun ρ hρ ↦ ⟨Equiv.swap u v * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [(Finset.mem_filter.mp hρ).2]⟩, by simp [← mul_assoc]⟩)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun ρ : Equiv.Perm (Fin q) ↦ ρ x)
    (s := Finset.univ) (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private theorem perm_fiber_card_two {q : ℕ} {x y u v : Fin q} (hxy : x ≠ y) (huv : u ≠ v) :
    q * (q - 1) * #{ρ : Equiv.Perm (Fin q) | ρ x = u ∧ ρ y = v} =
      Fintype.card (Equiv.Perm (Fin q)) := by
  classical
  have hex_tau : ∀ u' v' : Fin q, u' ≠ v' →
      ∃ τ : Equiv.Perm (Fin q), τ u = u' ∧ τ v = v' := fun u' v' hu'v' ↦ by
    let e₁ := Equiv.swap u u'
    let v₁ := e₁ v
    have hv₁u' : v₁ ≠ u' := fun h ↦ huv (e₁.injective (by simpa [e₁, v₁] using h.symm))
    let τ := Equiv.swap v₁ v' * e₁
    refine ⟨τ, ?_, ?_⟩
    · dsimp [τ, e₁]; rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hv₁u'.symm hu'v'
    · dsimp [τ]; exact Equiv.swap_apply_left v₁ v'
  have hconst : ∀ u' v' : Fin q, u' ≠ v' →
      #{ρ : Equiv.Perm (Fin q) | ρ x = u' ∧ ρ y = v'} =
      #{ρ : Equiv.Perm (Fin q) | ρ x = u ∧ ρ y = v} := fun u' v' hu'v' ↦ by
    obtain ⟨τ, hτu, hτv⟩ := hex_tau u' v' hu'v'
    refine Finset.card_bij (fun ρ _ ↦ τ⁻¹ * ρ) (fun ρ hρ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ?_, ?_⟩) (fun _ _ _ _ h ↦ mul_left_cancel h) (fun ρ hρ ↦ ⟨τ * ρ, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_, ?_⟩, by simp [← mul_assoc]⟩)
    · rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hρ).2.1, ← hτu,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hρ).2.2, ← hτv,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hρ).2.1, hτu]
    · rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hρ).2.2, hτv]
  let off : Finset (Fin q × Fin q) := Finset.univ.filter fun ab : Fin q × Fin q ↦ ab.1 ≠ ab.2
  have hoff_card : #off = q * (q - 1) := by
    have h1 : off = Finset.univ.offDiag := by ext ⟨a, b⟩; simp [off]
    rw [h1, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun ρ : Equiv.Perm (Fin q) ↦ (ρ x, ρ y)) (s := Finset.univ) (t := off)
    (fun ρ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ρ.injective.ne hxy⟩)
  rw [Finset.card_univ] at hsum
  have hcongr : ∑ ab ∈ off, #{ρ : Equiv.Perm (Fin q) | (ρ x, ρ y) = ab} =
      #off * #{ρ : Equiv.Perm (Fin q) | ρ x = u ∧ ρ y = v} := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have heq : Finset.univ.filter (fun ρ : Equiv.Perm (Fin q) ↦ (ρ x, ρ y) = ab) =
        Finset.univ.filter (fun ρ : Equiv.Perm (Fin q) ↦ ρ x = ab.1 ∧ ρ y = ab.2) := by
      ext ρ; simp [Prod.ext_iff]
    rw [heq]; exact hconst ab.1 ab.2 (Finset.mem_filter.mp hab).2
  rw [hsum, hcongr, hoff_card, mul_comm]

/-- Given a finite collection of distinct slot pairs `((i, x), (j, y))` (`p.1 ≠ p.2`, allowing
`i = j` with `x ≠ y`), there exists an intra-block permutation family `σ : Fin k → Perm (Fin q)`
hitting at most the uniform off-diagonal expectation of bad pairs. -/
theorem exists_perm_family_bad_count_le {k q : ℕ} (_hk : 1 ≤ k) (hq : 2 ≤ q)
    (Pairs : Finset ((Fin k × Fin q) × (Fin k × Fin q)))
    (hPairs : ∀ p ∈ Pairs, p.1 ≠ p.2)
    (isBad : Fin k → Fin k → Fin q → Fin q → Prop)
    [∀ i j, DecidableRel (isBad i j)] :
    ∃ σ : Fin k → Equiv.Perm (Fin q),
      (#(Pairs.filter fun p ↦ isBad p.1.1 p.2.1 (σ p.1.1 p.1.2) (σ p.2.1 p.2.2)) : ℝ) ≤
        ∑ p ∈ Pairs,
          (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
            isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
  classical
  let G := Equiv.Perm (Fin q)
  let N : ℝ := Fintype.card G
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  let f : (Fin k → G) → ℝ := fun σ ↦
    (#(Pairs.filter fun p ↦ isBad p.1.1 p.2.1 (σ p.1.1 p.1.2) (σ p.2.1 p.2.2)) : ℝ)
  let bound : ℝ := ∑ p ∈ Pairs,
    (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
      isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
  have hsum_le : ∑ σ : Fin k → G, f σ ≤ N ^ k * bound := by
    have hf : ∀ σ, f σ = ∑ p ∈ Pairs,
        (if isBad p.1.1 p.2.1 (σ p.1.1 p.1.2) (σ p.2.1 p.2.2) then (1 : ℝ) else 0) :=
      fun σ ↦ by simp [f, Finset.sum_boole]
    simp_rw [hf]
    rw [Finset.sum_comm]
    have hterm : ∀ p ∈ Pairs,
        ∑ σ : Fin k → G,
          (if isBad p.1.1 p.2.1 (σ p.1.1 p.1.2) (σ p.2.1 p.2.2) then (1 : ℝ) else 0) ≤
          N ^ k *
            ((#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
              isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := fun p hp ↦ by
      have hpne := hPairs p hp
      let i := p.1.1; let x := p.1.2; let j := p.2.1; let y := p.2.2
      by_cases hij : i = j
      · have hxy : x ≠ y := fun h ↦ hpne (Prod.ext hij h)
        let rest := {t : Fin k // t ≠ i}
        let e : (Fin k → G) ≃ G × (rest → G) :=
          { toFun := fun σ ↦ (σ i, fun t ↦ σ t.1)
            invFun := fun a t ↦ if h1 : t = i then a.1 else a.2 ⟨t, h1⟩
            left_inv := fun σ ↦ by ext t; by_cases h1 : t = i <;> simp [h1]
            right_inv := fun ⟨g, r⟩ ↦ by
              ext1
              · simp
              · ext ⟨t, ht⟩; simp [ht] }
        have hsum_e : ∑ σ : Fin k → G,
            (if isBad i j (σ i x) (σ j y) then (1 : ℝ) else 0) =
            N ^ (k - 1) * ∑ ρ : G, if isBad i j (ρ x) (ρ y) then (1 : ℝ) else 0 := by
          let phi : G → ℝ := fun ρ ↦ if isBad i j (ρ x) (ρ y) then (1 : ℝ) else 0
          have h1 : ∑ σ : Fin k → G, (if isBad i j (σ i x) (σ j y) then (1 : ℝ) else 0) =
              ∑ a : G × (rest → G), phi a.1 :=
            Fintype.sum_equiv e _ (fun a ↦ phi a.1) fun σ ↦ by simp [phi, e, hij]
          rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard_r : Fintype.card rest = k - 1 := by
            have hsub : (Finset.univ.filter fun t : Fin k ↦ t ≠ i) =
                (Finset.univ \ {i} : Finset (Fin k)) := by
              ext t; simp [Finset.mem_sdiff, Finset.mem_singleton]
            rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
          rw [Fintype.card_fun, hcard_r]; push_cast; rfl
        have hoff_eq : ∑ ρ : G, (if isBad i j (ρ x) (ρ y) then (1 : ℝ) else 0) =
            (N / ((q : ℝ) * ((q : ℝ) - 1))) *
              ∑ uv ∈ Finset.univ.filter (fun uv : Fin q × Fin q ↦ uv.1 ≠ uv.2),
                if isBad i j uv.1 uv.2 then (1 : ℝ) else 0 := by
          have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset G))
            (g := fun ρ : G ↦ (ρ x, ρ y))
            (f := fun ρ : G ↦ if isBad i j (ρ x) (ρ y) then (1 : ℝ) else 0)
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
            fun uv : Fin q × Fin q ↦ uv.1 ≠ uv.2)) (fun uv _ hnuv ↦ by
              have huveq : uv.1 = uv.2 := not_not.mp fun h ↦
                hnuv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact Finset.sum_eq_zero fun ρ hρ ↦ by
                have hxyuv := (Finset.mem_filter.mp hρ).2
                exact (ρ.injective.ne hxy ((congrArg Prod.fst hxyuv).trans
                  (huveq.trans (congrArg Prod.snd hxyuv).symm))).elim)] at hfib
          rw [← hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun uv huv ↦ ?_
          have huvne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
          have hcard_f : (#(Finset.univ.filter fun ρ : G ↦ (ρ x, ρ y) = uv) : ℝ) =
              N / ((q : ℝ) * ((q : ℝ) - 1)) := by
            have h2 := perm_fiber_card_two hxy huvne
            have h2r : (q : ℝ) * ((q : ℝ) - 1) *
                (#(Finset.univ.filter fun ρ : G ↦ ρ x = uv.1 ∧ ρ y = uv.2) : ℝ) = N := by
              have : ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
                rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
              rw [← this]; dsimp [N]; exact_mod_cast h2
            have heqf : Finset.univ.filter (fun ρ : G ↦ (ρ x, ρ y) = uv) =
                Finset.univ.filter (fun ρ : G ↦ ρ x = uv.1 ∧ ρ y = uv.2) := by
              ext ρ; simp [Prod.ext_iff]
            rw [heqf, eq_div_iff (mul_ne_zero hqpos.ne' hq1pos.ne'), mul_comm]; exact h2r
          have hconst_sum : ∑ ρ ∈ Finset.univ.filter (fun ρ : G ↦ (ρ x, ρ y) = uv),
              (if isBad i j (ρ x) (ρ y) then (1 : ℝ) else 0) =
              (#(Finset.univ.filter fun ρ : G ↦ (ρ x, ρ y) = uv) : ℝ) *
                if isBad i j uv.1 uv.2 then (1 : ℝ) else 0 := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
            have hxyuv := (Finset.mem_filter.mp hρ).2
            rw [show ρ x = uv.1 from congrArg Prod.fst hxyuv,
              show ρ y = uv.2 from congrArg Prod.snd hxyuv]
          rw [hconst_sum, hcard_f]
        have hle_all : (∑ uv ∈ Finset.univ.filter (fun uv : Fin q × Fin q ↦ uv.1 ≠ uv.2),
            if isBad i j uv.1 uv.2 then (1 : ℝ) else 0) ≤
            (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
              isBad i j uv.1 uv.2) : ℝ) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by split_ifs <;> norm_num)).trans_eq ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hk1 : 1 ≤ k := by omega
        have hpow : N ^ (k - 1) * N = N ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        rw [hsum_e, hoff_eq]
        calc N ^ (k - 1) * ((N / ((q : ℝ) * ((q : ℝ) - 1))) *
              ∑ uv ∈ Finset.univ.filter (fun uv : Fin q × Fin q ↦ uv.1 ≠ uv.2),
                if isBad i j uv.1 uv.2 then (1 : ℝ) else 0)
            ≤ N ^ (k - 1) * ((N / ((q : ℝ) * ((q : ℝ) - 1))) *
                (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
                  isBad i j uv.1 uv.2) : ℝ)) := by gcongr
          _ = N ^ k * ((#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
                isBad i j uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
              rw [← hpow]; ring
      · let rest := {t : Fin k // t ≠ i ∧ t ≠ j}
        let e : (Fin k → G) ≃ (G × G) × (rest → G) :=
          { toFun := fun σ ↦ ((σ i, σ j), fun t ↦ σ t.1)
            invFun := fun a t ↦
              if h1 : t = i then a.1.1 else if h2 : t = j then a.1.2 else a.2 ⟨t, h1, h2⟩
            left_inv := fun σ ↦ by
              ext t; by_cases h1 : t = i
              · subst h1; simp
              · by_cases h2 : t = j
                · subst h2; simp [Ne.symm hij]
                · simp [h1, h2]
            right_inv := fun ⟨⟨u, v⟩, r⟩ ↦ by
              ext1
              · ext1 <;> simp [Ne.symm hij]
              · ext ⟨t, ht1, ht2⟩; simp [ht1, ht2] }
        have hsum_e : ∑ σ : Fin k → G,
            (if isBad i j (σ i x) (σ j y) then (1 : ℝ) else 0) =
            N ^ (k - 2) * ∑ ρ₁ : G, ∑ ρ₂ : G,
              if isBad i j (ρ₁ x) (ρ₂ y) then (1 : ℝ) else 0 := by
          let phi : G × G → ℝ := fun ρ ↦ if isBad i j (ρ.1 x) (ρ.2 y) then (1 : ℝ) else 0
          have h1 : ∑ σ : Fin k → G, (if isBad i j (σ i x) (σ j y) then (1 : ℝ) else 0) =
              ∑ a : (G × G) × (rest → G), phi a.1 :=
            Fintype.sum_equiv e _ (fun a ↦ phi a.1) fun _ ↦ rfl
          rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard_r : Fintype.card rest = k - 2 := by
            have hsub : (Finset.univ.filter fun t : Fin k ↦ t ≠ i ∧ t ≠ j) =
                (Finset.univ \ {i, j} : Finset (Fin k)) := by
              ext t; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
          rw [Fintype.card_fun, hcard_r, Fintype.sum_prod_type]; push_cast; rfl
        have hsingle : ∀ (z : Fin q) (h : Fin q → ℝ),
            ∑ ρ : G, h (ρ z) = (N / q) * ∑ w : Fin q, h w := fun z h ↦ by
          have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset G))
            (g := fun ρ : G ↦ ρ z) (f := fun ρ : G ↦ h (ρ z))
          rw [← hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hc : (#(Finset.univ.filter fun ρ : G ↦ ρ z = w) : ℝ) = N / q := by
            have h1 := perm_fiber_card_one (by omega : 1 ≤ q) z w
            have h1r : (q : ℝ) * (#(Finset.univ.filter fun ρ : G ↦ ρ z = w) : ℝ) = N := by
              dsimp [N]; exact_mod_cast h1
            rw [eq_div_iff hqpos.ne', mul_comm]; exact h1r
          rw [← hc, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2]
        have hdouble : ∑ ρ₁ : G, ∑ ρ₂ : G, (if isBad i j (ρ₁ x) (ρ₂ y) then (1 : ℝ) else 0) =
            (N ^ 2 / (q : ℝ) ^ 2) * (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
              isBad i j uv.1 uv.2) : ℝ) := by
          have h1 : ∀ ρ₁ : G, ∑ ρ₂ : G, (if isBad i j (ρ₁ x) (ρ₂ y) then (1 : ℝ) else 0) =
              (N / q) * ∑ v : Fin q, if isBad i j (ρ₁ x) v then (1 : ℝ) else 0 := fun ρ₁ ↦
            hsingle y (fun v ↦ if isBad i j (ρ₁ x) v then (1 : ℝ) else 0)
          simp_rw [h1, ← Finset.mul_sum]
          rw [hsingle x (fun u ↦ ∑ v : Fin q, if isBad i j u v then (1 : ℝ) else 0),
            ← Finset.sum_product', Finset.univ_product_univ]
          have hcf : ∑ uv : Fin q × Fin q, (if isBad i j uv.1 uv.2 then (1 : ℝ) else 0) =
              (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
                isBad i j uv.1 uv.2) : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hcf]; ring
        have hk2 : 2 ≤ k := by
          have hfin : (Finset.univ : Finset (Fin k)).card ≥ 2 := by
            rw [← Finset.card_pair hij]; exact Finset.card_le_univ _
          simpa using hfin
        have hpow : N ^ (k - 2) * N ^ 2 = N ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk2]
        have hq2 : (q : ℝ) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ 2 := by nlinarith
        rw [hsum_e, hdouble]
        calc N ^ (k - 2) * ((N ^ 2 / (q : ℝ) ^ 2) *
              (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
                isBad i j uv.1 uv.2) : ℝ))
            = N ^ k * ((#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
                isBad i j uv.1 uv.2) : ℝ) / (q : ℝ) ^ 2) := by rw [← hpow]; ring
          _ ≤ N ^ k * ((#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
                isBad i j uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by gcongr
    calc ∑ p ∈ Pairs, ∑ σ : Fin k → G,
            (if isBad p.1.1 p.2.1 (σ p.1.1 p.1.2) (σ p.2.1 p.2.2) then (1 : ℝ) else 0)
        ≤ ∑ p ∈ Pairs, N ^ k *
            ((#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
              isBad p.1.1 p.2.1 uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) :=
          Finset.sum_le_sum hterm
      _ = N ^ k * bound := by rw [← Finset.mul_sum]
  have hcard_pi : ((Finset.univ : Finset (Fin k → G)).card : ℝ) = N ^ k := by
    simp [N]
  have hpi_ne : (Finset.univ : Finset (Fin k → G)).Nonempty :=
    ⟨fun _ ↦ 1, Finset.mem_univ _⟩
  by_contra hnot; push Not at hnot
  have hgt : ∑ σ : Fin k → G, bound < ∑ σ : Fin k → G, f σ :=
    Finset.sum_lt_sum_of_nonempty hpi_ne fun σ _ ↦ hnot σ
  rw [Finset.sum_const, nsmul_eq_mul, hcard_pi] at hgt
  linarith

end Papers.arxiv_2310_06826
