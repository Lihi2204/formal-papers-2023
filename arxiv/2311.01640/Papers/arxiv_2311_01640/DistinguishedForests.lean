module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01640.BlockStartClaim

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Combinatorial Interpretation of Elementary Symmetric Summands via Distinguished Chain Forests

Formalization of the signed-sum combinatorial interpretations of elementary symmetric product
summands via $DCF(q, s, k, \ell, m)$ and $DCF^1(q + 1, s + 1, k + 1, \ell, m + 1)$, together with
the concrete product-to-forest example on $[9]$, from Sections 2 and 5 of Danai Deligeorgaki,
Daniel McGinnis, and Andrés R. Vindas-Meléndez, *"Ehrhart Bounds for Panhandle and Paving Matroids
through Enumeration of Chain Forests"* (`arXiv:2311.01640v2`), proved under standard Lean axioms.

## Main declarations

- `aDistinguished_refined_signed_sum_eq`, `dcfRefinedSet_signed_sum_eq`.
- `example_product_to_aDistinguished`.
- `dcfOneSet_signed_sum_eq`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v2`):

- Lines 759–766 and 838–856 (`\label{prop:i-interpretation}` and `\label{sum interpretation}`):
  `aDistinguished_refined_signed_sum_eq`, `dcfRefinedSet_signed_sum_eq`.
- Lines 860–879 (Example following `\label{prop:i-interpretation}`):
  `example_product_to_aDistinguished`.
- Lines 1497–1530:
  `dcfOneSet_signed_sum_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-! ### Two-interval factor machinery, Propositions 2.8 and 5.13, and Example 2.10 -/

private lemma card_filter_le_add_gt (U : Finset ℕ) (l : ℕ) :
    (U.filter (· ≤ l)).card + (U.filter (l < ·)).card = U.card := by
  have hdisj : Disjoint (U.filter (· ≤ l)) (U.filter (l < ·)) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by rw [Finset.mem_filter] at h1 h2; omega
  have hunion : U.filter (· ≤ l) ∪ U.filter (l < ·) = U := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hu ↦ (le_or_gt u l).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma elemSymRange_mul_eq_sum_union {n₁ n₂ a₁ b₁ a₂ b₂ : ℤ}
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hdisj : b₁ < a₂) :
    elemSymRange n₁ a₁ b₁ * elemSymRange n₂ a₂ b₂ =
      ∑ S ∈ ((Finset.Icc a₁ b₁).powersetCard n₁.toNat ×ˢ
          (Finset.Icc a₂ b₂).powersetCard n₂.toNat).image (fun p ↦ p.1 ∪ p.2),
        ∏ x ∈ S, x := by
  have hI : Disjoint (Finset.Icc a₁ b₁) (Finset.Icc a₂ b₂) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hinj : Set.InjOn (fun p : Finset ℤ × Finset ℤ ↦ p.1 ∪ p.2)
      (((Finset.Icc a₁ b₁).powersetCard n₁.toNat ×ˢ
        (Finset.Icc a₂ b₂).powersetCard n₂.toNat : Finset _) : Set _) := by
    rintro ⟨S₁, S₂⟩ hp ⟨S₁', S₂'⟩ hp' heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hS₁, hS₂⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp') with ⟨hS₁', hS₂'⟩
    have h1 := (Finset.mem_powersetCard.mp hS₁).1; have h2 := (Finset.mem_powersetCard.mp hS₂).1
    have h1' := (Finset.mem_powersetCard.mp hS₁').1; have h2' := (Finset.mem_powersetCard.mp hS₂').1
    dsimp only at heq
    refine Prod.ext (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · have hm := congrArg (x ∈ ·) heq; simp only [Finset.mem_union] at hm
      exact ⟨fun hx ↦ (hm.mp (Or.inl hx)).elim id
          fun h ↦ absurd (h2' h) (Finset.disjoint_left.mp hI (h1 hx)),
        fun hx ↦ (hm.mpr (Or.inl hx)).elim id
          fun h ↦ absurd (h2 h) (Finset.disjoint_left.mp hI (h1' hx))⟩
    · have hm := congrArg (x ∈ ·) heq; simp only [Finset.mem_union] at hm
      exact ⟨fun hx ↦ (hm.mp (Or.inr hx)).elim
          (fun h ↦ absurd (h2 hx) (Finset.disjoint_left.mp hI (h1' h))) id,
        fun hx ↦ (hm.mpr (Or.inr hx)).elim
          (fun h ↦ absurd (h2' hx) (Finset.disjoint_left.mp hI (h1 h))) id⟩
  rw [elemSymRange_def, elemSymRange_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn₁ h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hn₂ h), Finset.sum_mul_sum, ← Finset.sum_product',
    Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_product.mp hp with ⟨h1p, h2p⟩
  rw [Finset.prod_union (hI.mono (Finset.mem_powersetCard.mp h1p).1
    (Finset.mem_powersetCard.mp h2p).1)]

private lemma card_sdiff_factors_eq_filter_Icc {s i a b : ℕ} {U : Finset ℕ} {S : Finset ℤ}
    (ha : 1 ≤ a) (hU : ∀ u ∈ Finset.Icc a b, u ∈ U ↔ ((s : ℤ) - i - (u : ℤ)) ∉ S) :
    (U.filter fun u ↦ a ≤ u ∧ u ≤ b).card =
      (Finset.Icc ((s : ℤ) - i - b) ((s : ℤ) - i - a) \ S).card := by
  refine Finset.card_bij (fun u _ ↦ (s : ℤ) - i - (u : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huU, hua, hub⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (hU u (Finset.mem_Icc.mpr ⟨hua, hub⟩)).mp huU⟩
  · intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxnot⟩
    have := Finset.mem_Icc.mp hxI; let u := ((s : ℤ) - i - x).toNat
    have huI : u ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcast : (s : ℤ) - i - (u : ℤ) = x := by omega
    exact ⟨u, Finset.mem_filter.mpr ⟨(hU u huI).mpr (hcast.symm ▸ hxnot),
      (Finset.mem_Icc.mp huI).1, (Finset.mem_Icc.mp huI).2⟩, hcast⟩

private lemma gamma_bounds_of_isOrderedChainForest {s l : ℕ} {F : List (List ℕ)}
    (hF : IsOrderedChainForest s F) (hs : 1 ≤ s) (hl : l ≤ s - 1) :
    F.length ≤ l + gamma F l ∧ gamma F l + l ≤ s := by
  have hFne : ∀ B ∈ F, B ≠ [] := ((isOrderedChainForest_iff s F).mp hF).1
  have hFlen : F.flatten.length = s := hF.length_flatten
  have hFpos : 1 ≤ F.length := by cases F with | nil => simp at hFlen; omega | cons _ _ => simp
  have hUsub : internalBlockStarts F ⊆ Finset.Icc 1 (s - 1) := by
    simpa [hFlen] using internalBlockStarts_subset_Icc hFne
  have hUcard : (internalBlockStarts F).card = F.length - 1 := card_internalBlockStarts hFne
  have hgamma := gamma_eq_card_filter_internalBlockStarts hFne (l := l) (by omega)
  have hle_b : ((internalBlockStarts F).filter (· ≤ l)).card ≤ l := by
    have := Finset.card_le_card (s := (internalBlockStarts F).filter (· ≤ l)) (t := Finset.Icc 1 l)
      fun u hu ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hUsub (Finset.mem_filter.mp hu).1)).1,
        (Finset.mem_filter.mp hu).2⟩
    rw [Nat.card_Icc] at this; omega
  have hgt_b : ((internalBlockStarts F).filter (l < ·)).card ≤ s - 1 - l := by
    have := Finset.card_le_card (s := (internalBlockStarts F).filter (l < ·))
      (t := Finset.Icc (l + 1) (s - 1)) fun u hu ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_filter.mp hu).2; omega,
         (Finset.mem_Icc.mp (hUsub (Finset.mem_filter.mp hu).1)).2⟩
    rw [Nat.card_Icc] at this; omega
  have htot := card_filter_le_add_gt (internalBlockStarts F) l; omega

private lemma exists_factors_two_interval_iff {s i a₁ b₁ a₂ b₂ c₁ c₂ : ℕ}
    (ha₁ : 1 ≤ a₁) (hb₁ : b₁ ≤ s - 1) (ha₂ : 1 ≤ a₂) (hb₂ : b₂ ≤ s - 1)
    (hdisj : b₂ < a₁) (hc₁ : c₁ ≤ b₁ + 1 - a₁) (hc₂ : c₂ ≤ b₂ + 1 - a₂)
    {U : Finset ℕ} (hUsub : U ⊆ Finset.Icc 1 (s - 1)) :
    (∃ S ∈ ((Finset.Icc ((s : ℤ) - i - b₁) ((s : ℤ) - i - a₁)).powersetCard c₁ ×ˢ
        (Finset.Icc ((s : ℤ) - i - b₂) ((s : ℤ) - i - a₂)).powersetCard c₂).image
          (fun p ↦ p.1 ∪ p.2), U = blockStartsOfFactors s i S) ↔
      (U.filter fun u ↦ a₁ ≤ u ∧ u ≤ b₁).card = (b₁ + 1 - a₁) - c₁ ∧
      (U.filter fun u ↦ a₂ ≤ u ∧ u ≤ b₂).card = (b₂ + 1 - a₂) - c₂ ∧
      ∀ u ∈ Finset.Icc 1 (s - 1), ¬ (a₁ ≤ u ∧ u ≤ b₁) → ¬ (a₂ ≤ u ∧ u ≤ b₂) → u ∈ U := by
  let I₁ := Finset.Icc ((s : ℤ) - i - b₁) ((s : ℤ) - i - a₁)
  let I₂ := Finset.Icc ((s : ℤ) - i - b₂) ((s : ℤ) - i - a₂)
  have hI₁card : I₁.card = b₁ + 1 - a₁ := by rw [Int.card_Icc]; omega
  have hI₂card : I₂.card = b₂ + 1 - a₂ := by rw [Int.card_Icc]; omega
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hSP, rfl⟩
    rcases Finset.mem_image.mp hSP with ⟨⟨S₁, S₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hS₁, hS₂⟩
    rcases Finset.mem_powersetCard.mp hS₁ with ⟨h1sub, h1c⟩
    rcases Finset.mem_powersetCard.mp hS₂ with ⟨h2sub, h2c⟩
    have hU₁ : ∀ u ∈ Finset.Icc a₁ b₁, u ∈ blockStartsOfFactors s i (S₁ ∪ S₂) ↔
        ((s : ℤ) - i - (u : ℤ)) ∉ S₁ := fun u hu ↦ by
      have := Finset.mem_Icc.mp hu; rw [mem_blockStartsOfFactors_iff, Finset.mem_union]
      exact ⟨fun ⟨_, h⟩ h1 ↦ h (Or.inl h1), fun h1 ↦ ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        fun h ↦ h.elim h1 fun h2 ↦ by have := Finset.mem_Icc.mp (h2sub h2); omega⟩⟩
    have hU₂ : ∀ u ∈ Finset.Icc a₂ b₂, u ∈ blockStartsOfFactors s i (S₁ ∪ S₂) ↔
        ((s : ℤ) - i - (u : ℤ)) ∉ S₂ := fun u hu ↦ by
      have := Finset.mem_Icc.mp hu; rw [mem_blockStartsOfFactors_iff, Finset.mem_union]
      exact ⟨fun ⟨_, h⟩ h2 ↦ h (Or.inr h2), fun h2 ↦ ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        fun h ↦ h.elim (fun h1 ↦ by have := Finset.mem_Icc.mp (h1sub h1); omega) h2⟩⟩
    refine ⟨by rw [card_sdiff_factors_eq_filter_Icc ha₁ hU₁, Finset.card_sdiff,
        Finset.inter_eq_left.mpr h1sub, hI₁card, h1c],
      by rw [card_sdiff_factors_eq_filter_Icc ha₂ hU₂, Finset.card_sdiff,
        Finset.inter_eq_left.mpr h2sub, hI₂card, h2c], fun u hu h1 h2 ↦ ?_⟩
    rw [mem_blockStartsOfFactors_iff, Finset.mem_union]
    exact ⟨hu, fun h ↦ h.elim (fun hm ↦ by have := Finset.mem_Icc.mp (h1sub hm); omega)
      (fun hm ↦ by have := Finset.mem_Icc.mp (h2sub hm); omega)⟩
  · rintro ⟨hc1, hc2, hrest⟩
    let S₁ := I₁.filter fun x : ℤ ↦ ((s : ℤ) - i - x).toNat ∉ U
    let S₂ := I₂.filter fun x : ℤ ↦ ((s : ℤ) - i - x).toNat ∉ U
    have h1sub : S₁ ⊆ I₁ := Finset.filter_subset _ _
    have h2sub : S₂ ⊆ I₂ := Finset.filter_subset _ _
    have hU₁ : ∀ u ∈ Finset.Icc a₁ b₁, u ∈ U ↔ ((s : ℤ) - i - (u : ℤ)) ∉ S₁ := fun u hu ↦ by
      have := Finset.mem_Icc.mp hu
      have hto : ((s : ℤ) - i - ((s : ℤ) - i - (u : ℤ))).toNat = u := by omega
      simp only [S₁, Finset.mem_filter, I₁, Finset.mem_Icc, hto, not_and, not_not]
      exact ⟨fun huU _ ↦ huU, fun h ↦ h ⟨by omega, by omega⟩⟩
    have hU₂ : ∀ u ∈ Finset.Icc a₂ b₂, u ∈ U ↔ ((s : ℤ) - i - (u : ℤ)) ∉ S₂ := fun u hu ↦ by
      have := Finset.mem_Icc.mp hu
      have hto : ((s : ℤ) - i - ((s : ℤ) - i - (u : ℤ))).toNat = u := by omega
      simp only [S₂, Finset.mem_filter, I₂, Finset.mem_Icc, hto, not_and, not_not]
      exact ⟨fun huU _ ↦ huU, fun h ↦ h ⟨by omega, by omega⟩⟩
    have h1c : S₁.card = c₁ := by
      have hsdiff := card_sdiff_factors_eq_filter_Icc ha₁ hU₁
      rw [hc1, Finset.card_sdiff, Finset.inter_eq_left.mpr h1sub, hI₁card] at hsdiff
      have := Finset.card_le_card h1sub; omega
    have h2c : S₂.card = c₂ := by
      have hsdiff := card_sdiff_factors_eq_filter_Icc ha₂ hU₂
      rw [hc2, Finset.card_sdiff, Finset.inter_eq_left.mpr h2sub, hI₂card] at hsdiff
      have := Finset.card_le_card h2sub; omega
    refine ⟨S₁ ∪ S₂, Finset.mem_image.mpr ⟨(S₁, S₂), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨h1sub, h1c⟩, Finset.mem_powersetCard.mpr ⟨h2sub, h2c⟩⟩, rfl⟩,
      ?_⟩
    ext u; rw [mem_blockStartsOfFactors_iff, Finset.mem_union]
    refine ⟨fun huU ↦ ⟨hUsub huU, fun h ↦ h.elim
        (fun h1 ↦ by
          have := Finset.mem_Icc.mp (h1sub h1)
          exact (hU₁ u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp huU h1)
        (fun h2 ↦ by
          have := Finset.mem_Icc.mp (h2sub h2)
          exact (hU₂ u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp huU h2)⟩,
      fun ⟨huI, hnot⟩ ↦ if h1 : a₁ ≤ u ∧ u ≤ b₁ then
        (hU₁ u (Finset.mem_Icc.mpr h1)).mpr fun hm ↦ hnot (Or.inl hm)
      else if h2 : a₂ ≤ u ∧ u ≤ b₂ then
        (hU₂ u (Finset.mem_Icc.mpr h2)).mpr fun hm ↦ hnot (Or.inr hm)
      else hrest u huI h1 h2⟩

private lemma two_interval_signed_sum_eq {s i a₁ b₁ a₂ b₂ c₁ c₂ d : ℕ} {A : Finset ℕ}
    (hs : 1 ≤ s) (hA : A ∈ (Finset.Icc 1 s).powersetCard i)
    (ha₁ : 1 ≤ a₁) (hb₁ : b₁ ≤ s - 1) (ha₂ : 1 ≤ a₂) (hb₂ : b₂ ≤ s - 1) (hdisj : b₂ < a₁)
    (hc₁ : c₁ ≤ b₁ + 1 - a₁) (hc₂ : c₂ ≤ b₂ + 1 - a₂)
    (hd : d ≤ i) (hd_dbc : ∀ F, IsADistinguished s F A → d ≤ distinguishedBlockCount F A) :
    (-1 : ℤ) ^ (i - d) *
        elemSymRange (c₁ : ℤ) ((s : ℤ) - i - b₁) ((s : ℤ) - i - a₁) *
        elemSymRange (c₂ : ℤ) ((s : ℤ) - i - b₂) ((s : ℤ) - i - a₂) =
      ∑ F ∈ (allForests s).filter (fun F ↦ IsADistinguished s F A ∧
          ((internalBlockStarts F).filter fun u ↦ a₁ ≤ u ∧ u ≤ b₁).card = (b₁ + 1 - a₁) - c₁ ∧
          ((internalBlockStarts F).filter fun u ↦ a₂ ≤ u ∧ u ≤ b₂).card = (b₂ + 1 - a₂) - c₂ ∧
          ((Finset.Icc 1 (s - 1)).filter fun u ↦ ¬ (a₁ ≤ u ∧ u ≤ b₁) ∧ ¬ (a₂ ≤ u ∧ u ≤ b₂)) ⊆
            internalBlockStarts F),
        (-1 : ℤ) ^ (distinguishedBlockCount F A - d) := by
  let P := ((Finset.Icc ((s : ℤ) - i - b₁) ((s : ℤ) - i - a₁)).powersetCard c₁ ×ˢ
    (Finset.Icc ((s : ℤ) - i - b₂) ((s : ℤ) - i - a₂)).powersetCard c₂).image fun p ↦ p.1 ∪ p.2
  have hPsub : ∀ S ∈ P, S ⊆ Finset.Icc (-(i : ℤ) + 1) ((s : ℤ) - 1 - i) := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨⟨S₁, S₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hS₁, hS₂⟩; intro x hx
    exact (Finset.mem_union.mp hx).elim
      (fun hx1 ↦ by have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS₁).1 hx1)
                    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun hx2 ↦ by have := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS₂).1 hx2)
                    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [mul_assoc, elemSymRange_mul_eq_sum_union (Int.natCast_nonneg c₁) (Int.natCast_nonneg c₂)
    (by omega), Int.toNat_natCast, Int.toNat_natCast, Finset.mul_sum]
  have hterm : ∀ S ∈ P, (-1 : ℤ) ^ (i - d) * ∏ x ∈ S, x =
      ∑ F ∈ aDistForestsWithStarts s A (blockStartsOfFactors s i S),
        (-1 : ℤ) ^ (distinguishedBlockCount F A - d) := fun S hS ↦ by
    rw [← sum_sign_aDistinguished_with_blockStarts hs hA (hPsub S hS), Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hle := (card_neg_factors_eq_sub_distinguishedBlockCount hs hA (hPsub S hS) hF).2
    have hge := hd_dbc F (mem_aDistForestsWithStarts_iff.mp hF).1
    rw [← pow_add, show i - d + (i - distinguishedBlockCount F A) =
      2 * (i - distinguishedBlockCount F A) + (distinguishedBlockCount F A - d) by omega,
      pow_add, pow_mul]; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext F; simp only [Finset.mem_biUnion, mem_aDistForestsWithStarts_iff, Finset.mem_filter,
      mem_allForests_iff]
    refine ⟨fun ⟨S, hS, had, hst⟩ ↦ ?_, fun ⟨hF, had, hc1, hc2, hsub⟩ ↦ ?_⟩
    · have hF := ((isADistinguished_iff s F A).mp had).1
      have hUsub : internalBlockStarts F ⊆ Finset.Icc 1 (s - 1) := by
        simpa [hF.length_flatten] using
          internalBlockStarts_subset_Icc ((isOrderedChainForest_iff s F).mp hF).1
      rcases (exists_factors_two_interval_iff ha₁ hb₁ ha₂ hb₂ hdisj hc₁ hc₂ hUsub).mp
        ⟨S, hS, hst⟩ with ⟨hc1, hc2, hrest⟩
      exact ⟨hF, had, hc1, hc2, fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨huI, h1, h2⟩
        exact hrest u huI h1 h2⟩
    · have hUsub : internalBlockStarts F ⊆ Finset.Icc 1 (s - 1) := by
        simpa [hF.length_flatten] using
          internalBlockStarts_subset_Icc ((isOrderedChainForest_iff s F).mp hF).1
      rcases (exists_factors_two_interval_iff ha₁ hb₁ ha₂ hb₂ hdisj hc₁ hc₂ hUsub).mpr
        ⟨hc1, hc2, fun u huI h1 h2 ↦ hsub (Finset.mem_filter.mpr ⟨huI, h1, h2⟩)⟩ with
        ⟨S, hS, hst⟩
      exact ⟨S, hS, had, hst⟩
  · intro S₁ hS₁ S₂ hS₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro F hF₁ hF₂
    rw [mem_aDistForestsWithStarts_iff] at hF₁ hF₂; apply hne; ext x
    by_cases hxI : x ∈ Finset.Icc (-(i : ℤ) + 1) ((s : ℤ) - 1 - i)
    · have := Finset.mem_Icc.mp hxI; let u := ((s : ℤ) - i - x).toNat
      have huI : u ∈ Finset.Icc 1 (s - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcast : (s : ℤ) - i - (u : ℤ) = x := by omega
      have hiff := congrArg (u ∈ ·) (hF₁.2.symm.trans hF₂.2)
      simp only [mem_blockStartsOfFactors_iff, huI, true_and, hcast] at hiff; tauto
    · exact ⟨fun h ↦ absurd (hPsub S₁ hS₁ h) hxI, fun h ↦ absurd (hPsub S₂ hS₂ h) hxI⟩

/-- Fixed-`A` unvalued combinatorial interpretation: for `A ∈ (Finset.Icc 1 s).powersetCard i`,
`1 ≤ m ≤ k ≤ s`, and `l ≤ s - 1`,
`(-1)^i * Π^{s-l-m}_{-i+1, s-l-1-i} * Π^{l-(k-m)}_{s-l-i, s-1-i}` equals the sum of
`(-1)^|B_A(F)|` over all `A`-distinguished ordered chain forests `F` of `[s]` with `k` blocks
and `gamma F l = m`. -/
theorem aDistinguished_refined_signed_sum_eq {s k l m i : ℕ} {A : Finset ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hks : k ≤ s) (hl : l ≤ s - 1)
    (hA : A ∈ (Finset.Icc 1 s).powersetCard i) :
    (-1 : ℤ) ^ i *
        elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - l - 1 - i) *
        elemSymRange ((l : ℤ) - (k - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) =
      ∑ F ∈ (allForests s).filter (fun F ↦
          IsADistinguished s F A ∧ F.length = k ∧ gamma F l = m),
        (-1 : ℤ) ^ distinguishedBlockCount F A := by
  by_cases hvalid : m + l ≤ s ∧ k ≤ l + m
  · rcases hvalid with ⟨h1, h2⟩
    have hcore := two_interval_signed_sum_eq (s := s) (i := i) (a₁ := l + 1) (b₁ := s - 1)
      (a₂ := 1) (b₂ := l) (c₁ := s - l - m) (c₂ := l - (k - m)) (d := 0) (by omega) hA
      (by omega) le_rfl le_rfl hl (by omega) (by omega) (by omega) (Nat.zero_le i)
      (fun _ _ ↦ Nat.zero_le _)
    have hcasts : (-(i : ℤ) + 1) = (s : ℤ) - i - ((s - 1 : ℕ) : ℤ) ∧
        ((s : ℤ) - l - 1 - i) = (s : ℤ) - i - ((l + 1 : ℕ) : ℤ) ∧
        ((s : ℤ) - l - i) = (s : ℤ) - i - (l : ℤ) ∧
        ((s : ℤ) - 1 - i) = (s : ℤ) - i - ((1 : ℕ) : ℤ) ∧
        ((s : ℤ) - l - m) = ((s - l - m : ℕ) : ℤ) ∧
        ((l : ℤ) - (k - m)) = ((l - (k - m) : ℕ) : ℤ) := by omega
    rw [hcasts.1, hcasts.2.1, hcasts.2.2.1, hcasts.2.2.2.1, hcasts.2.2.2.2.1, hcasts.2.2.2.2.2]
    simpa only [Nat.sub_zero] using hcore.trans (Finset.sum_congr (by
      ext F; simp only [Finset.mem_filter, mem_allForests_iff]
      refine ⟨fun ⟨hF, had, hcond⟩ ↦ ⟨hF, had, ?_⟩, fun ⟨hF, had, hlen, hgam⟩ ↦ ⟨hF, had, ?_⟩⟩
      · have hFne := ((isOrderedChainForest_iff s F).mp hF).1
        have hFlen := hF.length_flatten
        have hFpos : 1 ≤ F.length := by
          cases F with | nil => simp at hFlen; omega | cons _ _ => simp
        have hUsub : internalBlockStarts F ⊆ Finset.Icc 1 (s - 1) := by
          simpa [hFlen] using internalBlockStarts_subset_Icc hFne
        have hUcard := card_internalBlockStarts hFne
        have hgamma := gamma_eq_card_filter_internalBlockStarts hFne (l := l) (by omega)
        have htot := card_filter_le_add_gt (internalBlockStarts F) l
        have hf1 : ((internalBlockStarts F).filter fun u ↦ l + 1 ≤ u ∧ u ≤ s - 1) =
            (internalBlockStarts F).filter (l < ·) := by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hu, h, _⟩ ↦ ⟨hu, by omega⟩, fun ⟨hu, h⟩ ↦
            ⟨hu, by omega, (Finset.mem_Icc.mp (hUsub hu)).2⟩⟩
        have hf2 : ((internalBlockStarts F).filter fun u ↦ 1 ≤ u ∧ u ≤ l) =
            (internalBlockStarts F).filter (· ≤ l) := by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hu, _, h⟩ ↦ ⟨hu, h⟩, fun ⟨hu, h⟩ ↦
            ⟨hu, (Finset.mem_Icc.mp (hUsub hu)).1, h⟩⟩
        rw [hf1, hf2] at hcond
        rcases hcond with ⟨hc1, hc2, -⟩
        exact ⟨by omega, by omega⟩
      · have hFne := ((isOrderedChainForest_iff s F).mp hF).1
        have hFlen := hF.length_flatten
        have hFpos : 1 ≤ F.length := by
          cases F with | nil => simp at hFlen; omega | cons _ _ => simp
        have hUsub : internalBlockStarts F ⊆ Finset.Icc 1 (s - 1) := by
          simpa [hFlen] using internalBlockStarts_subset_Icc hFne
        have hUcard := card_internalBlockStarts hFne
        have hgamma := gamma_eq_card_filter_internalBlockStarts hFne (l := l) (by omega)
        have htot := card_filter_le_add_gt (internalBlockStarts F) l
        have hf1 : ((internalBlockStarts F).filter fun u ↦ l + 1 ≤ u ∧ u ≤ s - 1) =
            (internalBlockStarts F).filter (l < ·) := by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hu, h, _⟩ ↦ ⟨hu, by omega⟩, fun ⟨hu, h⟩ ↦
            ⟨hu, by omega, (Finset.mem_Icc.mp (hUsub hu)).2⟩⟩
        have hf2 : ((internalBlockStarts F).filter fun u ↦ 1 ≤ u ∧ u ≤ l) =
            (internalBlockStarts F).filter (· ≤ l) := by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hu, _, h⟩ ↦ ⟨hu, h⟩, fun ⟨hu, h⟩ ↦
            ⟨hu, (Finset.mem_Icc.mp (hUsub hu)).1, h⟩⟩
        rw [hf1, hf2]
        refine ⟨by omega, by omega, fun u hu ↦ ?_⟩
        rcases Finset.mem_filter.mp hu with ⟨huI, h1', h2'⟩
        rw [Finset.mem_Icc] at huI; omega)
      fun _ _ ↦ rfl)
  · have hempty : ((allForests s).filter fun F ↦
        IsADistinguished s F A ∧ F.length = k ∧ gamma F l = m) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
      rw [Finset.mem_filter, mem_allForests_iff] at hF
      have hb := gamma_bounds_of_isOrderedChainForest hF.1 (by omega) hl
      rw [hF.2.2.1, hF.2.2.2] at hb; exact hvalid ⟨by omega, by omega⟩
    rw [hempty, Finset.sum_empty]
    rcases not_and_or.mp hvalid with h1 | h2
    · rw [elemSymRange_neg (by omega), mul_zero, zero_mul]
    · rw [elemSymRange_neg (n := (l : ℤ) - (k - m)) (by omega), mul_zero]

/-- Combinatorial interpretation of the `i`-th summand via valued `A`-distinguished ordered
chain forests. -/
theorem dcfRefinedSet_signed_sum_eq {q s k l m i : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hks : k ≤ s) (hl : l ≤ s - 1) (hi : i ≤ q) :
    (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
        elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - l - 1 - i) *
        elemSymRange ((l : ℤ) - (k - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
        (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) =
      ∑ A ∈ (Finset.Icc 1 s).powersetCard i,
        ∑ x ∈ (dcfRefinedSet q s k l m).filter (fun x ↦ x.2.2 = A),
          (-1 : ℤ) ^ distinguishedBlockCount x.1 A := by
  have hchoose_card : ((Finset.Icc 1 s).powersetCard i).card = Nat.choose s i := by
    rw [Finset.card_powersetCard, Nat.card_Icc, show s + 1 - 1 = s by omega]
  have hlhs_sum : (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
      elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - l - 1 - i) *
      elemSymRange ((l : ℤ) - (k - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
      (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) =
      ∑ _A ∈ (Finset.Icc 1 s).powersetCard i,
        ((-1 : ℤ) ^ i *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - l - 1 - i) *
          elemSymRange ((l : ℤ) - (k - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i)) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hchoose_card]; ring
  rw [hlhs_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAcard : A.card = i := (Finset.mem_powersetCard.mp hA).2
  rw [aDistinguished_refined_signed_sum_eq hm hmk hks hl hA, Finset.sum_mul]
  let G := (allForests s).filter fun F ↦ IsADistinguished s F A ∧ F.length = k ∧ gamma F l = m
  have hset : (dcfRefinedSet q s k l m).filter (fun x ↦ x.2.2 = A) =
      (G ×ˢ Combinatorics.weakCompositions k (q - i)).image fun p ↦ (p.1, p.2, A) := by
    ext ⟨F, v, A'⟩
    simp only [Finset.mem_filter, mem_dcfRefinedSet_iff, Finset.mem_image, Finset.mem_product,
      G, mem_allForests_iff, Combinatorics.mem_weakCompositions_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨had, hvlen, hq, hFlen, hgam⟩, hAeq⟩; subst hAeq
      refine ⟨(F, v), ⟨⟨((isADistinguished_iff s F A').mp had).1, had, hFlen, hgam⟩, ?_⟩, rfl⟩
      dsimp only at hvlen hq hFlen ⊢
      exact ⟨by omega, by omega⟩
    · rintro ⟨⟨F', v'⟩, ⟨⟨-, had, hFlen, hgam⟩, hvlen, hvsum⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      dsimp only at hFlen hvlen hvsum ⊢
      exact ⟨⟨had, by omega, by omega, hFlen, hgam⟩, rfl⟩
  rw [hset, Finset.sum_image (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  dsimp only; rw [Finset.sum_const, nsmul_eq_mul, card_weakCompositions (by omega),
    show k - 1 + (q - i) = k - 1 + q - i by omega, mul_comm]

/-- Verification of the concrete product-to-forest construction on `[9]` with `k = 4`, `m = 2`,
`i = 4`, `l = 5`, `A = {1, 2, 3, 4}`, and factor set `S = {-3, -1, 1, 3, 4}`: the bracket
sequence is `([, 4, 3, [, 1, [, -1, [, -3)`, the internal block-start offsets are `{3, 5, 7}`
(block lengths `[3, 2, 2, 2]`), there are `36` matching `A`-distinguished forests, each has
`2` distinguished blocks, and the signed sum equals `36`. -/
theorem example_product_to_aDistinguished :
    let A : Finset ℕ := {1, 2, 3, 4}
    let S : Finset ℤ := {-3, -1, 1, 3, 4}
    bracketSeq 9 4 S =
      [BracketEntry.leftBracket, BracketEntry.factor 4, BracketEntry.factor 3,
       BracketEntry.leftBracket, BracketEntry.factor 1, BracketEntry.leftBracket,
       BracketEntry.factor (-1), BracketEntry.leftBracket, BracketEntry.factor (-3)] ∧
      blockStartsOfFactors 9 4 S = {3, 5, 7} ∧
      (aDistForestsWithStarts 9 A {3, 5, 7}).card = 36 ∧
      (∀ F ∈ aDistForestsWithStarts 9 A {3, 5, 7},
        F.map List.length = [3, 2, 2, 2] ∧ distinguishedBlockCount F A = 2) ∧
      (∑ F ∈ aDistForestsWithStarts 9 A {3, 5, 7},
        (-1 : ℤ) ^ distinguishedBlockCount F A) = 36 := by
  let A : Finset ℕ := {1, 2, 3, 4}; let S : Finset ℤ := {-3, -1, 1, 3, 4}
  have hA : A ∈ (Finset.Icc 1 9).powersetCard 4 := by decide
  have hS : S ⊆ Finset.Icc (-(4 : ℤ) + 1) ((9 : ℤ) - 1 - 4) := by decide
  have hseq : bracketSeq 9 4 S =
      [BracketEntry.leftBracket, BracketEntry.factor 4, BracketEntry.factor 3,
       BracketEntry.leftBracket, BracketEntry.factor 1, BracketEntry.leftBracket,
       BracketEntry.factor (-1), BracketEntry.leftBracket, BracketEntry.factor (-3)] := by
    rw [bracketSeq_def]; simp [S, List.range_succ]
  have hU : blockStartsOfFactors 9 4 S = {3, 5, 7} := by rw [blockStartsOfFactors_def]; decide
  have hcard : (aDistForestsWithStarts 9 A {3, 5, 7}).card = 36 := by
    rw [← hU, card_aDistinguished_with_blockStarts (by omega) hA hS]; decide
  have hdbc_all : ∀ F ∈ aDistForestsWithStarts 9 A {3, 5, 7}, distinguishedBlockCount F A = 2 := by
    intro F hF
    have := card_neg_factors_eq_sub_distinguishedBlockCount (by omega) hA hS (hU.symm ▸ hF)
    have : (S.filter (· < 0)).card = 2 := by decide
    omega
  have hsign : (∑ F ∈ aDistForestsWithStarts 9 A {3, 5, 7},
      (-1 : ℤ) ^ distinguishedBlockCount F A) = 36 := by
    rw [Finset.sum_congr rfl (fun F hF ↦ by rw [hdbc_all F hF]), Finset.sum_const, nsmul_eq_mul,
      hcard]; norm_num
  refine ⟨hseq, hU, hcard, fun F hF ↦ ⟨?_, hdbc_all F hF⟩, hsign⟩
  rcases mem_aDistForestsWithStarts_iff.mp hF with ⟨had, hst⟩
  have hOCF := ((isADistinguished_iff 9 F A).mp had).1
  have hFne := ((isOrderedChainForest_iff 9 F).mp hOCF).1
  have hFtot : F.flatten.length = 9 := hOCF.length_flatten
  have hFlen : F.length = 4 := by
    have hcid := card_internalBlockStarts hFne
    rw [hst] at hcid
    have hc3 : ({3, 5, 7} : Finset ℕ).card = 3 := by decide
    have hpos : 1 ≤ F.length := by cases F with | nil => simp at hFtot | cons _ _ => simp
    omega
  rcases F with _ | ⟨B₁, _ | ⟨B₂, _ | ⟨B₃, _ | ⟨B₄, _ | _⟩⟩⟩⟩ <;> simp at hFlen
  have h1 := List.length_pos_of_ne_nil (hFne B₁ (by simp))
  have h2 := List.length_pos_of_ne_nil (hFne B₂ (by simp))
  have h3 := List.length_pos_of_ne_nil (hFne B₃ (by simp))
  have h4 := List.length_pos_of_ne_nil (hFne B₄ (by simp))
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hFtot
  have hst_eval : internalBlockStarts [B₁, B₂, B₃, B₄] =
      {B₁.length, B₁.length + B₂.length, B₁.length + B₂.length + B₃.length} := by
    rw [internalBlockStarts_cons_of_ne_nil B₁ (by simp),
      internalBlockStarts_cons_of_ne_nil B₂ (by simp),
      internalBlockStarts_cons_of_ne_nil B₃ (by simp), internalBlockStarts_singleton]
    ext u; simp [add_assoc]
  rw [hst_eval] at hst
  have hm := fun x : ℕ ↦ congrArg (x ∈ ·) hst
  have h3m := (hm 3).mpr (by simp); have h5m := (hm 5).mpr (by simp)
  have h7m := (hm 7).mpr (by simp)
  have hm1 := (hm B₁.length).mp (by simp); have hm2 := (hm (B₁.length + B₂.length)).mp (by simp)
  have hm3 := (hm (B₁.length + B₂.length + B₃.length)).mp (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3m h5m h7m hm1 hm2 hm3
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma card_weakCompositions_zero_at {k r : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j < k + 1) :
    ((Combinatorics.weakCompositions (k + 1) r).filter fun v ↦ v[j]?.getD 0 = 0).card =
      Nat.choose (k - 1 + r) (k - 1) := by
  rw [← card_weakCompositions hk r]
  have hdecomp : ∀ (v : List ℕ) (hv : j < v.length),
      v = v.take j ++ v[j] :: v.drop (j + 1) := fun v hv ↦ by
    rw [← List.drop_eq_getElem_cons hv, List.take_append_drop]
  refine Finset.card_bij (fun v _ ↦ v.eraseIdx j) ?_ ?_ ?_
  · intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvW, hvj⟩
    rcases Combinatorics.mem_weakCompositions_iff.mp hvW with ⟨hvlen, hvsum⟩
    have hjv : j < v.length := by omega
    have hvj0 : v[j] = 0 := by simpa [List.getElem?_eq_getElem hjv] using hvj
    refine Combinatorics.mem_weakCompositions_iff.mpr
      ⟨by rw [List.length_eraseIdx_of_lt hjv]; omega, ?_⟩
    have hsum_eq : v.sum = (v.take j).sum + (v[j] + (v.drop (j + 1)).sum) := by
      conv_lhs => rw [hdecomp v hjv]
      rw [List.sum_append, List.sum_cons]
    rw [List.eraseIdx_eq_take_drop_succ, List.sum_append]; omega
  · intro v₁ hv₁ v₂ hv₂ heq
    rcases Finset.mem_filter.mp hv₁ with ⟨hv₁W, hv₁j⟩
    rcases Finset.mem_filter.mp hv₂ with ⟨hv₂W, hv₂j⟩
    have hj1 : j < v₁.length := by
      rw [(Combinatorics.mem_weakCompositions_iff.mp hv₁W).1]; omega
    have hj2 : j < v₂.length := by
      rw [(Combinatorics.mem_weakCompositions_iff.mp hv₂W).1]; omega
    have h1j0 : v₁[j] = 0 := by simpa [List.getElem?_eq_getElem hj1] using hv₁j
    have h2j0 : v₂[j] = 0 := by simpa [List.getElem?_eq_getElem hj2] using hv₂j
    rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ] at heq
    have ⟨htake, hdrop⟩ := List.append_inj heq (by simp; omega)
    calc v₁ = v₁.take j ++ v₁[j] :: v₁.drop (j + 1) := hdecomp v₁ hj1
      _ = v₂.take j ++ v₂[j] :: v₂.drop (j + 1) := by rw [htake, h1j0, h2j0, hdrop]
      _ = v₂ := (hdecomp v₂ hj2).symm
  · intro w hw; rcases Combinatorics.mem_weakCompositions_iff.mp hw with ⟨hwlen, hwsum⟩
    have hlt : (w.take j).length = j := by simp; omega
    refine ⟨w.take j ++ 0 :: w.drop j, Finset.mem_filter.mpr
      ⟨Combinatorics.mem_weakCompositions_iff.mpr ⟨by simp; omega, ?_⟩, ?_⟩, ?_⟩
    · have : (w.take j).sum + (w.drop j).sum = w.sum := by
        rw [← List.sum_append, List.take_append_drop]
      simp; omega
    · have hj' : j < (w.take j ++ 0 :: w.drop j).length := by simp; omega
      rw [List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_append_right (by omega)]
      simp [hlt]
    · rw [List.eraseIdx_eq_take_drop_succ, List.take_append_of_le_length (by omega),
        List.take_take, min_self, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append, hlt, Nat.add_sub_cancel_left]
      simp [List.take_append_drop]

private lemma exists_unique_block_mem_one {s : ℕ} {F : List (List ℕ)}
    (hF : IsOrderedChainForest (s + 1) F) :
    ∃ j, ∃ hj : j < F.length, 1 ∈ F[j]'hj ∧
      ∀ j' (hj' : j' < F.length), 1 ∈ F[j']'hj' → j' = j := by
  have hperm := ((isOrderedChainForest_iff (s + 1) F).mp hF).2
  have h1mem : 1 ∈ F.flatten := hperm.mem_iff.mpr (List.mem_range'_1.mpr ⟨le_rfl, by omega⟩)
  rcases List.mem_flatten.mp h1mem with ⟨B, hBF, h1B⟩
  rcases List.mem_iff_getElem.mp hBF with ⟨j, hj, rfl⟩
  refine ⟨j, hj, h1B, fun j' hj' h1B' ↦ by_contra fun hne ↦ ?_⟩
  have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hF.nodup_flatten).2
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hdisj j' j hj' hj h h1B' h1B)
    (fun h ↦ hdisj j j' hj hj' h h1B h1B')

/-- Combinatorial interpretation of the `i`-th upper-bound summand via `DCF^1`. -/
theorem dcfOneSet_signed_sum_eq {q s k l m i : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hks : k ≤ s) (hl : l ≤ s - 1) (hi : i ≤ q) :
    (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
        elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - l - 2 - i) *
        elemSymRange ((l : ℤ) - (k - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
        (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) =
      ∑ A ∈ ((Finset.Icc 1 (s + 1)).powersetCard (i + 1)).filter (fun A ↦ 1 ∈ A),
        ∑ x ∈ (dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)).filter (fun x ↦ x.2.2 = A),
          (-1 : ℤ) ^ (distinguishedBlockCount x.1 A - 1) := by
  let T := ((Finset.Icc 1 (s + 1)).powersetCard (i + 1)).filter (fun A ↦ 1 ∈ A)
  have hTcard : T.card = Nat.choose s i := by
    have hbij : T.card = ((Finset.Icc 2 (s + 1)).powersetCard i).card := by
      refine Finset.card_bij (fun A _ ↦ A.erase 1) ?_ ?_ ?_
      · intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAp, h1A⟩
        rcases Finset.mem_powersetCard.mp hAp with ⟨hAsub, hAcard⟩
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
          by rw [Finset.card_erase_of_mem h1A]; omega⟩
        rcases Finset.mem_erase.mp hx with ⟨hx1, hxA⟩
        have := Finset.mem_Icc.mp (hAsub hxA); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2, heq]
      · intro B hB; rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
        have h1notB : 1 ∉ B := fun h ↦ by have := Finset.mem_Icc.mp (hBsub h); omega
        refine ⟨insert 1 B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
          by rw [Finset.card_insert_of_notMem h1notB, hBcard]⟩, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert h1notB⟩
        exact (Finset.mem_insert.mp hx).elim (· ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          fun hxB ↦ by have := Finset.mem_Icc.mp (hBsub hxB); exact Finset.mem_Icc.mpr ⟨by omega,
            by omega⟩
    rw [hbij, Finset.card_powersetCard, Nat.card_Icc, show s + 1 + 1 - 2 = s by omega]
  have hlhs_sum : (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
      elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - l - 2 - i) *
      elemSymRange ((l : ℤ) - (k - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
      (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) =
      ∑ _A ∈ T,
        ((-1 : ℤ) ^ i *
          elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - l - 2 - i) *
          elemSymRange ((l : ℤ) - (k - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i)) *
          (Nat.choose (k - 1 + q - i) (k - 1) : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hTcard]; ring
  rw [hlhs_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
  rcases Finset.mem_filter.mp hA with ⟨hAp, h1A⟩
  have hAcard : A.card = i + 1 := (Finset.mem_powersetCard.mp hAp).2
  let G := (allForests (s + 1)).filter fun F ↦
    IsADistinguished (s + 1) F A ∧ F.length = k + 1 ∧ gamma F l = m + 1 ∧
      HasLeaderAtPos F (k + 1) (m + 1) l
  have hstep1 : (-1 : ℤ) ^ i *
      elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - l - 2 - i) *
      elemSymRange ((l : ℤ) - (k - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) =
      ∑ F ∈ G, (-1 : ℤ) ^ (distinguishedBlockCount F A - 1) := by
    by_cases hvalid : m + l ≤ s ∧ k ≤ l + m
    · rcases hvalid with ⟨h1, h2⟩
      have hcore := two_interval_signed_sum_eq (s := s + 1) (i := i + 1) (a₁ := l + 2) (b₁ := s)
        (a₂ := 1) (b₂ := l) (c₁ := s - l - m) (c₂ := l - (k - m)) (d := 1) (Nat.succ_pos s) hAp
        (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun F had ↦ by
          rcases (isADistinguished_iff (s + 1) F A).mp had with ⟨hOCF, -, hsplit, -⟩
          have h1mem : 1 ∈ F.flatten :=
            ((isOrderedChainForest_iff (s + 1) F).mp hOCF).2.mem_iff.mpr
              (List.mem_range'.mpr ⟨0, Nat.succ_pos s, rfl⟩)
          rw [hsplit, List.flatten_append, List.mem_append] at h1mem
          have hnot1 : 1 ∉ (nonDistPart F A).flatten := fun hm ↦ by
            rcases List.mem_flatten.mp hm with ⟨B, hB, h1B⟩
            rw [nonDistPart_def, List.mem_filter, decide_eq_true_eq] at hB
            exact hB.2 1 h1B h1A
          have hmem2 : 1 ∈ (distPart F A).flatten := h1mem.resolve_left hnot1
          rw [distinguishedBlockCount_def]
          exact List.length_pos_of_ne_nil fun hnil ↦ by simp [hnil] at hmem2)
      have hcasts : (-(i : ℤ)) = ((s + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) - (s : ℤ) ∧
          ((s : ℤ) - l - 2 - i) = ((s + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) - ((l + 2 : ℕ) : ℤ) ∧
          ((s : ℤ) - l - i) = ((s + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) - (l : ℤ) ∧
          ((s : ℤ) - 1 - i) = ((s + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) ∧
          ((s : ℤ) - l - m) = ((s - l - m : ℕ) : ℤ) ∧
          ((l : ℤ) - (k - m)) = ((l - (k - m) : ℕ) : ℤ) := by omega
      rw [hcasts.1, hcasts.2.1, hcasts.2.2.1, hcasts.2.2.2.1, hcasts.2.2.2.2.1, hcasts.2.2.2.2.2]
      simpa only [Nat.add_sub_cancel] using hcore.trans (Finset.sum_congr (by
        ext F; simp only [G, Finset.mem_filter, mem_allForests_iff]
        refine ⟨fun ⟨hF, had, hcond⟩ ↦ ⟨hF, had, ?_⟩,
          fun ⟨hF, had, hlen, hgam, hlead⟩ ↦ ⟨hF, had, ?_⟩⟩
        · have hFne := ((isOrderedChainForest_iff (s + 1) F).mp hF).1
          have hFlen := hF.length_flatten
          have hFpos : 1 ≤ F.length := by cases F with | nil => simp at hFlen | cons _ _ => simp
          have hUsub : internalBlockStarts F ⊆ Finset.Icc 1 s := by
            simpa [hFlen] using internalBlockStarts_subset_Icc hFne
          have hUcard := card_internalBlockStarts hFne
          have hgamma := gamma_eq_card_filter_internalBlockStarts hFne (l := l) (by omega)
          have htot := card_filter_le_add_gt (internalBlockStarts F) l
          have hf1 : ((internalBlockStarts F).filter fun u ↦ l + 2 ≤ u ∧ u ≤ s) =
              (internalBlockStarts F).filter (l + 1 < ·) := by
            ext u; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hu, h, _⟩ ↦ ⟨hu, by omega⟩, fun ⟨hu, h⟩ ↦
              ⟨hu, by omega, (Finset.mem_Icc.mp (hUsub hu)).2⟩⟩
          have hf2 : ((internalBlockStarts F).filter fun u ↦ 1 ≤ u ∧ u ≤ l) =
              (internalBlockStarts F).filter (· ≤ l) := by
            ext u; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hu, _, h⟩ ↦ ⟨hu, h⟩, fun ⟨hu, h⟩ ↦
              ⟨hu, (Finset.mem_Icc.mp (hUsub hu)).1, h⟩⟩
          rw [hf1, hf2] at hcond
          rcases hcond with ⟨hc1, hc2, hsub⟩
          have hl1 : l + 1 ∈ internalBlockStarts F := hsub (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩)
          have hgt_eq : (internalBlockStarts F).filter (l < ·) =
              insert (l + 1) ((internalBlockStarts F).filter (l + 1 < ·)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨hu, hlt⟩ ↦ if h : u = l + 1 then Or.inl h else Or.inr ⟨hu, by omega⟩,
              fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hl1, by omega⟩) fun ⟨hu, hlt⟩ ↦ ⟨hu, by omega⟩⟩
          have hgt_c : ((internalBlockStarts F).filter (l < ·)).card = m := by
            rw [hgt_eq, Finset.card_insert_of_notMem (by simp), hc1]; omega
          have hlen : F.length = k + 1 := by omega
          have hgam : gamma F l = m + 1 := by omega
          exact ⟨hlen, hgam, (hasLeaderAtPos_iff_mem_internalBlockStarts hFne hlen hgam
            (by omega) (by omega) (by omega)).mpr hl1⟩
        · have hFne := ((isOrderedChainForest_iff (s + 1) F).mp hF).1
          have hFlen := hF.length_flatten
          have hFpos : 1 ≤ F.length := by cases F with | nil => simp at hFlen | cons _ _ => simp
          have hUsub : internalBlockStarts F ⊆ Finset.Icc 1 s := by
            simpa [hFlen] using internalBlockStarts_subset_Icc hFne
          have hUcard := card_internalBlockStarts hFne
          have hgamma := gamma_eq_card_filter_internalBlockStarts hFne (l := l) (by omega)
          have htot := card_filter_le_add_gt (internalBlockStarts F) l
          have hf1 : ((internalBlockStarts F).filter fun u ↦ l + 2 ≤ u ∧ u ≤ s) =
              (internalBlockStarts F).filter (l + 1 < ·) := by
            ext u; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hu, h, _⟩ ↦ ⟨hu, by omega⟩, fun ⟨hu, h⟩ ↦
              ⟨hu, by omega, (Finset.mem_Icc.mp (hUsub hu)).2⟩⟩
          have hf2 : ((internalBlockStarts F).filter fun u ↦ 1 ≤ u ∧ u ≤ l) =
              (internalBlockStarts F).filter (· ≤ l) := by
            ext u; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hu, _, h⟩ ↦ ⟨hu, h⟩, fun ⟨hu, h⟩ ↦
              ⟨hu, (Finset.mem_Icc.mp (hUsub hu)).1, h⟩⟩
          rw [hf1, hf2]
          have hl1 : l + 1 ∈ internalBlockStarts F :=
            (hasLeaderAtPos_iff_mem_internalBlockStarts hFne hlen hgam
              (by omega) (by omega) (by omega)).mp hlead
          have hgt_eq : (internalBlockStarts F).filter (l < ·) =
              insert (l + 1) ((internalBlockStarts F).filter (l + 1 < ·)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨hu, hlt⟩ ↦ if h : u = l + 1 then Or.inl h else Or.inr ⟨hu, by omega⟩,
              fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hl1, by omega⟩) fun ⟨hu, hlt⟩ ↦ ⟨hu, by omega⟩⟩
          have hgt1_c : ((internalBlockStarts F).filter (l + 1 < ·)).card = m - 1 := by
            have := hgt_eq ▸ (show ((internalBlockStarts F).filter (l < ·)).card = m by omega)
            rw [Finset.card_insert_of_notMem (by simp)] at this; omega
          refine ⟨by omega, by omega, fun u hu ↦ ?_⟩
          rcases Finset.mem_filter.mp hu with ⟨huI, h1', h2'⟩
          rw [Finset.mem_Icc] at huI
          exact (show u = l + 1 by omega) ▸ hl1)
        fun _ _ ↦ rfl)
    · have hempty : G = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
        rw [Finset.mem_filter, mem_allForests_iff] at hF
        have hb := gamma_bounds_of_isOrderedChainForest hF.1 (Nat.succ_pos s) (l := l) (by omega)
        rw [hF.2.2.1, hF.2.2.2.1] at hb; exact hvalid ⟨by omega, by omega⟩
      rw [hempty, Finset.sum_empty]
      rcases not_and_or.mp hvalid with h1 | h2
      · rw [elemSymRange_neg (by omega), mul_zero, zero_mul]
      · rw [elemSymRange_neg (n := (l : ℤ) - (k - m)) (by omega), mul_zero]
  rw [hstep1, Finset.sum_mul]
  let valSet (F : List (List ℕ)) : Finset (List ℕ) :=
    (Combinatorics.weakCompositions (k + 1) (q - i)).filter fun v ↦
      ∀ p ∈ F.zip v, 1 ∈ p.1 → p.2 = 0
  have hset : (dcfOneSet (q + 1) (s + 1) (k + 1) l (m + 1)).filter (fun x ↦ x.2.2 = A) =
      G.biUnion fun F ↦ (valSet F).image fun v ↦ (F, v, A) := by
    ext ⟨F, v, A'⟩
    simp only [Finset.mem_filter, mem_dcfOneSet_iff, mem_dcfRefinedSet_iff, Finset.mem_biUnion,
      Finset.mem_image, G, valSet, mem_allForests_iff, Combinatorics.mem_weakCompositions_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨had, hvlen, hq, hFlen, hgam⟩, -, hlead, hval1⟩, hAeq⟩; subst hAeq
      exact ⟨F, ⟨((isADistinguished_iff (s + 1) F A').mp had).1, had, hFlen, hgam, hlead⟩,
        v, ⟨⟨by omega, by omega⟩, hval1⟩, rfl⟩
    · rintro ⟨F', ⟨-, had, hFlen, hgam, hlead⟩, v', ⟨⟨hvlen, hvsum⟩, hval1⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨⟨⟨had, by omega, by omega, hFlen, hgam⟩, h1A, hlead, hval1⟩, rfl⟩
  rw [hset, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by
      rcases Prod.mk.inj h with ⟨_, h2⟩; exact (Prod.mk.inj h2).1)]
    dsimp only; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 2
    rw [Finset.mem_filter, mem_allForests_iff] at hF
    rcases exists_unique_block_mem_one hF.1 with ⟨j, hj, h1j, huniq⟩
    have hFlen : F.length = k + 1 := hF.2.2.1
    have hval_eq : valSet F =
        (Combinatorics.weakCompositions (k + 1) (q - i)).filter fun v ↦ v[j]?.getD 0 = 0 := by
      ext v; simp only [valSet, Finset.mem_filter, Combinatorics.mem_weakCompositions_iff]
      refine ⟨fun ⟨⟨hvlen, hvsum⟩, hzip⟩ ↦ ⟨⟨hvlen, hvsum⟩, ?_⟩,
        fun ⟨⟨hvlen, hvsum⟩, hvj⟩ ↦ ⟨⟨hvlen, hvsum⟩, fun p hp h1p ↦ ?_⟩⟩
      · have hjv : j < v.length := by omega
        rw [List.getElem?_eq_getElem hjv, Option.getD_some]
        exact hzip (F[j], v[j]) (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩) h1j
      · rcases List.mem_iff_getElem.mp hp with ⟨r, hr, rfl⟩
        simp only [List.length_zip, List.getElem_zip] at hr h1p ⊢
        have hrF : r < F.length := by omega
        have hrv : r < v.length := by omega
        have hrj : r = j := huniq r hrF h1p
        subst hrj
        rw [List.getElem?_eq_getElem hrv, Option.getD_some] at hvj
        exact hvj
    rw [hval_eq, card_weakCompositions_zero_at (by omega) (by omega),
      show k - 1 + (q - i) = k - 1 + q - i by omega]
  · intro F₁ _ F₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨_, _, _⟩ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
    exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)

end Papers.arxiv_2311_01640
