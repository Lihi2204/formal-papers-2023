module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Cúth, Tomáš Raunig, "Canonical
   embedding of Lipschitz-free $p$-spaces", arXiv:2311.02920, https://arxiv.org/abs/2311.02920,
   DOI: https://doi.org/10.1007/s43037-024-00339-9. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02920.Counterexamples
public import Papers.arxiv_2311_02920.TreeApplications

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card

/-!
# Estimates of `absamen_p^q(n, k)` and Open Questions (Subsection 3.3 and Section 4)

Formalization of Subsection 3.3 (`fact:upperEstimateOneMorPoint`, `prop:estimateOneMorePoint`,
`thm:basso`, `prop:estimateTwoPoints`) and Section 4 (`sec:open`, Questions 1–3) of
Marek Cúth and Tomáš Raunig, "Canonical embedding of Lipschitz-free $p$-spaces",
`arXiv:2311.02920v1` (`pNorm_arxiv.tex`), working over standard
Lean axioms.

## Main declarations

* `absAmenBoundedExact`: exact-cardinality variant `|N \ {o}| = n`, `|M \ {o}| ≤ k` of
  `absAmenBounded`, yielding the sharp repairs of `fact:upperEstimateOneMorPoint`,
  `prop:estimateOneMorePoint`, and `thm:basso` bullet 1 (complementing the literal `≤ n`
  refutations `not_absAmenBounded_succ_le_rpow`, `not_iSup_absAmenBounded_succ_eq_rpow`, and
  `not_absAmenBounded_le_basso` from `Counterexamples.lean`).
* `exists_retraction_two_rpow_of_ncard_compl_eq_one`,
  `amenConst_le_two_rpow_of_ncard_compl_le_one`, `absAmenBoundedExact_succ_le_rpow`,
  `absAmenBounded_two_three_le_rpow`, `absAmenBounded_three_four_le_rpow`: single-point
  retraction and `2 ^ (1 / q)` bounds (`fact:upperEstimateOneMorPoint`).
* `oneMorePointTree`, `div_le_absAmenBoundedExact_succ`, `div_le_absAmenBounded_succ`,
  `iSup_absAmenBoundedExact_succ_eq_rpow`: lower estimate and asymptotic supremum `2 ^ (1 / q)`
  for `absAmenBoundedExact p q (n + 2) (n + 3)` (`prop:estimateOneMorePoint`).
* `exists_basso_retraction_and_amenConst_le`, `absAmenBoundedExact_le_basso`,
  `absAmen_le_rpow`: Basso `q`-metric retraction, sharp bounded repair, and unconditional
  `absAmen p q n ≤ n ^ (1 / q)` bound (`thm:basso`).
* `twoPointsEstimateTree`, `estimateTwoPoints_general`, `estimateTwoPoints_diag_rpow`,
  `estimateTwoPoints_diag`, `lt_absAmen_diag_of_pos_lt_one`,
  `estimateTwoPoints_one_gt_one_of`, `one_lt_absAmen_two_thirds_one_two`: three-point tree
  lower estimates for `absAmen p q 2`, `absAmen p p 2`, and `1 < absAmen (2 / 3) 1 2`
  (`prop:estimateTwoPoints`).
* `OpenQuestion2`, `not_openQuestion2`, `OpenQuestion2Sharp`, `OpenQuestion3`: Section 4 open
  problems (together with `OpenQuestion1` from `Counterexamples.lean`), including the refutation
  of the literal Question 2 formula missing the `^(1 / p)` exponent.

## Source correspondence

* `fact:upperEstimateOneMorPoint` (L660–670):
  `exists_retraction_two_rpow_of_ncard_compl_eq_one`,
  `amenConst_le_two_rpow_of_ncard_compl_le_one`, `absAmenBoundedExact_succ_le_rpow`,
  `absAmenBounded_two_three_le_rpow`, `absAmenBounded_three_four_le_rpow` (literal `≤ n` claim
  refuted by `not_absAmenBounded_succ_le_rpow`).
* `prop:estimateOneMorePoint` (L674–696): `oneMorePointTree`,
  `div_le_absAmenBoundedExact_succ`, `div_le_absAmenBounded_succ`,
  `iSup_absAmenBoundedExact_succ_eq_rpow` (literal `≤ n` supremum refuted by
  `not_iSup_absAmenBounded_succ_eq_rpow`).
* `thm:basso` (L700–714): `exists_basso_retraction_and_amenConst_le`,
  `absAmenBoundedExact_le_basso`, `absAmen_le_rpow` (literal bullet 1 refuted by
  `not_absAmenBounded_le_basso`).
* `prop:estimateTwoPoints` (L755–788): `twoPointsEstimateTree`, `estimateTwoPoints_general`,
  `estimateTwoPoints_diag_rpow`, `estimateTwoPoints_diag`, `lt_absAmen_diag_of_pos_lt_one`,
  `estimateTwoPoints_one_gt_one_of`, `one_lt_absAmen_two_thirds_one_two`.
* Section 4 (`sec:open`, L792–808): `OpenQuestion1` (in `Counterexamples.lean`),
  `OpenQuestion2`, `not_openQuestion2`, `OpenQuestion2Sharp`, `OpenQuestion3`.
-/

public section

universe u

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set
open scoped Topology

/-! ### 1. Exact-Cardinality `absAmenBoundedExact` (`|N \ {o}| = n`, `|M \ {o}| ≤ k`) -/

section ExactCardinality

/-- Exact-cardinality variant of `absAmenBounded p q n k` requiring `|N \ {o}| = n` and
`|M \ {o}| ≤ k`. -/
noncomputable def absAmenBoundedExact (p q : ℝ) (n k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
    Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) = n ∧
      Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N}

theorem absAmenBoundedExact_def (p q : ℝ) (n k : ℕ) :
    absAmenBoundedExact p q n k =
      sSup {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
        Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) = n ∧
          Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by rfl

theorem absAmenBoundedExact_nonneg (p q : ℝ) (n k : ℕ) :
    0 ≤ absAmenBoundedExact p q n k :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ amenConst_nonneg _ _ _

private lemma bddAbove_absAmenBounded_est {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n k : ℕ) :
    BddAbove {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
      Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) ≤ n ∧
        Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by
  refine ⟨(k + 1 : ℝ) ^ (1 / q), ?_⟩
  rintro r ⟨M, _, d, N, o, hdq, ho, _, hM, rfl⟩
  refine (amenConst_le_rpow_of_finite hp0 hpq hdq ho).2.trans
    (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdq.pos).le)
  have hle_k : (Nᶜ : Set M).ncard ≤ k :=
    (Set.ncard_le_ncard (show (Nᶜ : Set M) ⊆ ({o}ᶜ : Set M) from fun _ hx h ↦ hx (h ▸ ho))
      (Set.toFinite _)).trans (by rwa [← Nat.card_coe_set_eq])
  exact_mod_cast (by omega : (Nᶜ : Set M).ncard + 1 ≤ k + 1)

theorem bddAbove_absAmenBoundedExact {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n k : ℕ) :
    BddAbove {r : ℝ | ∃ (M : Type) (_ : Finite M) (d : M → M → ℝ) (N : Set M) (o : M),
      Metric.IsPMetric q d ∧ o ∈ N ∧ Nat.card ↥(N \ {o}) = n ∧
        Nat.card ↥({o}ᶜ : Set M) ≤ k ∧ r = amenConst p d N} := by
  obtain ⟨B, hB⟩ := bddAbove_absAmenBounded_est hp0 hpq n k
  exact ⟨B, fun r ⟨M, hfin, d, N, o, hdq, ho, hNn, hM, hr⟩ ↦
    hB ⟨M, hfin, d, N, o, hdq, ho, hNn.le, hM, hr⟩⟩

theorem absAmenBoundedExact_le_absAmenBounded {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n k : ℕ) :
    absAmenBoundedExact p q n k ≤ absAmenBounded p q n k := by
  rw [absAmenBoundedExact_def]
  refine Real.sSup_le ?_ (absAmenBounded_nonneg p q n k)
  rintro r ⟨M, hfin, d, N, o, hdq, ho, hNn, hM, rfl⟩
  rw [absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded_est hp0 hpq n k)
    ⟨M, hfin, d, N, o, hdq, ho, hNn.le, hM, rfl⟩

theorem absAmenBoundedExact_mono_right {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n : ℕ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    absAmenBoundedExact p q n k₁ ≤ absAmenBoundedExact p q n k₂ := by
  rw [absAmenBoundedExact_def]
  refine Real.sSup_le ?_ (absAmenBoundedExact_nonneg p q n k₂)
  rintro r ⟨M, hfin, d, N, o, hdq, ho, hNn, hM, rfl⟩
  rw [absAmenBoundedExact_def]
  exact le_csSup (bddAbove_absAmenBoundedExact hp0 hpq n k₂)
    ⟨M, hfin, d, N, o, hdq, ho, hNn, hM.trans hk, rfl⟩

theorem one_le_absAmenBoundedExact {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n k : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) : 1 ≤ absAmenBoundedExact p q n k := by
  have hdq : Metric.IsPMetric q (discreteDist : Fin (n + 1) → Fin (n + 1) → ℝ) :=
    isPMetric_discreteDist (hp0.trans_le hpq) hq1
  have hdp := hdq.mono hp0 hpq
  have hne : (Set.univ : Set (Fin (n + 1))).Nontrivial :=
    ⟨0, Set.mem_univ 0, ⟨1, by omega⟩, Set.mem_univ _, by simp [Fin.ext_iff]⟩
  have h1 : 1 ≤ amenConst p (discreteDist : Fin (n + 1) → Fin (n + 1) → ℝ) Set.univ :=
    one_le_amenConst hne (exists_isPAmenableWith_of_finite hdp Set.univ)
  have hcompl : ({(0 : Fin (n + 1))}ᶜ : Set (Fin (n + 1))).ncard = n := by
    have h := Set.ncard_add_ncard_compl ({(0 : Fin (n + 1))} : Set (Fin (n + 1)))
    rw [Set.ncard_singleton, Nat.card_fin] at h; omega
  have hN : Nat.card ↥((Set.univ : Set (Fin (n + 1))) \ {0}) = n := by
    rw [show (Set.univ : Set (Fin (n + 1))) \ {0} = {(0 : Fin (n + 1))}ᶜ by ext; simp,
      Nat.card_coe_set_eq, hcompl]
  have hM : Nat.card ↥({(0 : Fin (n + 1))}ᶜ : Set (Fin (n + 1))) ≤ k := by
    rw [Nat.card_coe_set_eq, hcompl]; exact hnk
  rw [absAmenBoundedExact_def]
  exact h1.trans (le_csSup (bddAbove_absAmenBoundedExact hp0 hpq n k)
    ⟨Fin (n + 1), inferInstance, discreteDist, Set.univ, 0, hdq, Set.mem_univ 0, hN, hM, rfl⟩)

end ExactCardinality

/-! ### 2. One-More-Point Retraction and Upper Bounds (`fact:upperEstimateOneMorPoint`) -/

section UpperEstimateOneMorePoint

private lemma ncard_sdiff_add_ncard_compl {M : Type*} [Finite M] {N : Set M} {o : M}
    (ho : o ∈ N) : (N \ {o}).ncard + (Nᶜ : Set M).ncard = ({o}ᶜ : Set M).ncard := by
  have hdisj : Disjoint (N \ {o}) (Nᶜ : Set M) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
  have hunion : (N \ {o}) ∪ (Nᶜ : Set M) = ({o}ᶜ : Set M) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨fun h ↦ h.elim And.right fun hx hxo ↦ hx (hxo ▸ ho),
      fun hx ↦ by by_cases hxN : x ∈ N <;> [exact Or.inl ⟨hxN, hx⟩; exact Or.inr hxN]⟩
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- Every nonempty subset `N` with `|M \ N| = 1` in a finite `q`-metric space is a
`2 ^ (1 / q)`-Lipschitz retract of `M` (`fact:upperEstimateOneMorPoint`). -/
theorem exists_retraction_two_rpow_of_ncard_compl_eq_one {q : ℝ} {M : Type u} [Finite M]
    {d : M → M → ℝ} (hd : Metric.IsPMetric q d) {N : Set M} (hN : N.Nonempty)
    (hNc : (Nᶜ : Set M).ncard = 1) :
    ∃ r : M → M, Metric.IsSetRetraction N r ∧ ∀ x y : M, d (r x) (r y) ≤ 2 ^ (1 / q) * d x y := by
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ :=
    _root_.Metric.IsPMetric.exists_retraction_of_ncard_compl_eq_one hd hN hNc
  exact ⟨r, Metric.isSetRetraction_iff.mpr ⟨hr_mem, hr_id⟩, hr_lip⟩

/-- If `o ∈ N ⊆ M` in a finite `q`-metric space satisfies `|M \ N| ≤ 1`, then
`amenConst p d N ≤ 2 ^ (1 / q)` (`fact:upperEstimateOneMorPoint`). -/
theorem amenConst_le_two_rpow_of_ncard_compl_le_one {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    {M : Type u} [Finite M] {d : M → M → ℝ} (hd : Metric.IsPMetric q d) {N : Set M} {o : M}
    (ho : o ∈ N) (hNc : (Nᶜ : Set M).ncard ≤ 1) :
    amenConst p d N ≤ 2 ^ (1 / q) := by
  refine (amenConst_le_rpow_of_finite hp0 hpq hd ho).2.trans ?_
  refine Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hd.pos).le
  have h1 : ((Nᶜ : Set M).ncard : ℝ) ≤ 1 := by exact_mod_cast hNc
  linarith

/-- Sharp exact-cardinality repair of the "In particular" bound in
`fact:upperEstimateOneMorPoint`: `absAmenBoundedExact p q n (n + 1) ≤ 2 ^ (1 / q)`. -/
theorem absAmenBoundedExact_succ_le_rpow {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (n : ℕ) :
    absAmenBoundedExact p q n (n + 1) ≤ 2 ^ (1 / q) := by
  rw [absAmenBoundedExact_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨M, _, d, N, o, hdq, ho, hNn, hMk, rfl⟩
  have hadd := ncard_sdiff_add_ncard_compl ho
  rw [Nat.card_coe_set_eq] at hNn hMk
  exact amenConst_le_two_rpow_of_ncard_compl_le_one hp0 hpq hdq ho (by omega)

/-- For `n = 2`, the `absAmenBounded` upper bound `absAmenBounded p q 2 3 ≤ 2 ^ (1 / q)` holds
unconditionally even with `|N \ {o}| ≤ 2`. -/
theorem absAmenBounded_two_three_le_rpow {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) :
    absAmenBounded p q 2 3 ≤ 2 ^ (1 / q) := by
  rw [absAmenBounded_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨M, _, d, N, o, hdq, ho, hNn, hMk, rfl⟩
  have hdp := hdq.mono hp0 hpq
  rw [Nat.card_coe_set_eq] at hNn hMk
  have hadd := ncard_sdiff_add_ncard_compl ho
  rcases Nat.lt_or_ge (N \ {o}).ncard 2 with hlt | hge
  · have hN2 : N.ncard ≤ 2 := by
      have h1 := Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)
      omega
    have h1 : amenConst p d N ≤ 1 :=
      amenConst_le_of_isPAmenableWith (isPAmenableWith_of_ncard_le_two hdp (Set.toFinite N) hN2)
    exact h1.trans (Real.one_le_rpow (by norm_num) (one_div_pos.mpr hdq.pos).le)
  · exact amenConst_le_two_rpow_of_ncard_compl_le_one hp0 hpq hdq ho (by omega)

/-- For `n = 3`, the `absAmenBounded` upper bound `absAmenBounded p q 3 4 ≤ 2 ^ (1 / q)` holds
unconditionally via `prop:addTooManyPoints(a)`. -/
theorem absAmenBounded_three_four_le_rpow {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) :
    absAmenBounded p q 3 4 ≤ 2 ^ (1 / q) := by
  rw [absAmenBounded_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨M, _, d, N, o, hdq, ho, hNn, hMk, rfl⟩
  have hdp := hdq.mono hp0 hpq
  rw [Nat.card_coe_set_eq] at hNn hMk
  have hadd := ncard_sdiff_add_ncard_compl ho
  have hNcard : N.ncard = (N \ {o}).ncard + 1 :=
    (Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)).symm
  rcases Nat.lt_or_ge (N \ {o}).ncard 2 with hlt | hge
  · have h1 : amenConst p d N ≤ 1 := amenConst_le_of_isPAmenableWith
      (isPAmenableWith_of_ncard_le_two hdp (Set.toFinite N) (by omega))
    exact h1.trans (Real.one_le_rpow (by norm_num) (one_div_pos.mpr hdq.pos).le)
  · by_cases hNc1 : (Nᶜ : Set M).ncard ≤ 1
    · exact amenConst_le_two_rpow_of_ncard_compl_le_one hp0 hpq hdq ho hNc1
    · have hNc2 : (Nᶜ : Set M).ncard = 2 := by omega
      have hN3 : N.ncard = 3 := by omega
      have hgt : N.ncard - 2 < (Nᶜ : Set M).ncard := by omega
      refine amenConst_le_of_isPAmenableWith
        ((isPAmenableWith_iff_forall_deltaSum_of_finite hdp ho).mpr ⟨by positivity, fun a ha ↦ ?_⟩)
      obtain ⟨F, hNF, hFcard, hFeq⟩ := (addTooManyPoints_isLeast hdp ho hgt ha).1
      rw [hFeq]
      let _ : Finite ↥F := Set.toFinite F
      let NF : Set ↥F := Subtype.val ⁻¹' N
      let oF : ↥F := ⟨o, hNF ho⟩
      have hoF : oF ∈ NF := ho
      have himg_compl : (Subtype.val : ↥F → M) '' (NFᶜ : Set ↥F) = F \ N := by
        ext x; simp only [NF, Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hxF, hxN⟩ ↦ ⟨hxF, hxN⟩, fun ⟨hxF, hxN⟩ ↦ ⟨hxF, hxN⟩⟩
      have hNF_compl : (NFᶜ : Set ↥F).ncard ≤ 1 := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg_compl, hFcard, hN3]
      have hF_bd := amenConst_le_two_rpow_of_ncard_compl_le_one hp0 hpq (hdq.restrict F) hoF
        hNF_compl
      let eNF : ↥NF ≃ ↥N :=
        ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun v ↦ ⟨⟨v.1, hNF v.2⟩, v.2⟩,
          fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
      let _ : Finite ↥NF := Set.toFinite NF
      have hNF_iso : ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ =
          ‖deltaSum p (subDist (subDist d F) NF) ⟨oF, hoF⟩ (fun u ↦ a u.1.1)‖ := by
        have h := norm_deltaSum_eq_of_isometry ((hdp.restrict F).restrict NF) (hdp.restrict N)
          eNF (fun _ _ ↦ rfl) ⟨oF, hoF⟩ (a := fun u ↦ a u.1.1) (Set.toFinite _)
        rw [show eNF ⟨oF, hoF⟩ = ⟨o, ho⟩ from Subtype.ext rfl] at h
        rw [← h]; exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
      rw [hNF_iso]
      exact (norm_deltaSum_le_amenConst_mul (hdp.restrict F) hoF
        (exists_isPAmenableWith_of_finite (hdp.restrict F) NF)
        (fun u hu ↦ ha u.1 hu) (Set.toFinite _)).trans
        (mul_le_mul_of_nonneg_right hF_bd
          ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := oF)
            (hdp.restrict F)).norm_nonneg _))

end UpperEstimateOneMorePoint

/-! ### 3. Depth-2 Star Tree Lower Estimate (`prop:estimateOneMorePoint`) -/

section EstimateOneMorePoint

private lemma treePred_graphOfParentMap_est {V : Type u} {o : V} {p : V → V}
    (hp0 : p o = o) (hp : ∀ v : V, ∃ k, p^[k] v = o) (v : V) :
    treePred (SimpleGraph.isTree_graphOfParentMap hp0 hp) o v = p v := by
  let hT := SimpleGraph.isTree_graphOfParentMap hp0 hp
  rcases eq_or_ne v o with rfl | hv
  · rw [treePred_root, hp0]
  · have hr : hT.rootParent o v = p v := congrFun
      (congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap o).right_inv ⟨p, hp0, hp⟩)) v
    refine (treePred_eq_iff hT hv).mpr ((hT.isChild_iff_adj_and_dist_eq).mpr
      ⟨by simpa [hr] using (hT.adj_rootParent_of_ne hv).symm, by
        have hd := hT.dist_rootParent_add_one hv
        rw [hr, SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v) (v := o)] at hd
        exact hd.symm⟩)

private lemma norm_deltaSum_pos_of_ne_zero {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x : M} (hx : x ≠ o) {a : M → ℝ} (hax : a x ≠ 0) :
    0 < ‖deltaSum p d o a‖ := by
  classical
  let _ : Fintype {y : M // y ≠ o} := Fintype.ofFinite _
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  refine lt_of_le_of_ne (hpb.norm_nonneg _) (Ne.symm fun h0 ↦ hax ?_)
  have hzero := (hpb.norm_eq_zero _).mp h0
  rw [deltaSum_eq_sum_subtype] at hzero
  have hsum : ∑ u : {y : M // y ≠ o},
      a u.1 • NormedSpace.LipschitzFreeP.basisOfNe hd u = 0 := by
    convert hzero using 1
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [NormedSpace.LipschitzFreeP.basisOfNe_apply hd u]
  exact Fintype.linearIndependent_iff.mp
    (NormedSpace.LipschitzFreeP.basisOfNe hd).linearIndependent _ hsum ⟨x, hx⟩

private lemma rpow_rpow_inv {p x : ℝ} (hp : p ≠ 0) (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp, Real.rpow_one]

private lemma rpow_inv_rpow {p x : ℝ} (hp : p ≠ 0) (hx : 0 ≤ x) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp, Real.rpow_one]

private def oneMorePointParent (n : ℕ) (v : Fin (n + 2)) : Fin (n + 2) :=
  if v.1 ≤ 1 then 0 else 1

private lemma fin_one_val (n : ℕ) : (1 : Fin (n + 2)).1 = 1 := by simp

private lemma fin_zero_ne_one (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; simp at this

private lemma fin_one_ne_zero (n : ℕ) : (1 : Fin (n + 2)) ≠ 0 :=
  (fin_zero_ne_one n).symm

private lemma oneMorePointParent_eq_zero_iff {n : ℕ} {v : Fin (n + 2)} :
    oneMorePointParent n v = 0 ↔ v.1 ≤ 1 := by
  dsimp only [oneMorePointParent]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h10 ↦ absurd h10 (fin_one_ne_zero n), fun hle ↦ by omega⟩

private lemma oneMorePointParent_eq_one_iff {n : ℕ} {v : Fin (n + 2)} :
    oneMorePointParent n v = 1 ↔ 2 ≤ v.1 := by
  dsimp only [oneMorePointParent]
  split_ifs with h
  · exact ⟨fun h01 ↦ absurd h01 (fin_zero_ne_one n), fun h2 ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

private lemma oneMorePointParent_root (n : ℕ) : oneMorePointParent n 0 = 0 :=
  oneMorePointParent_eq_zero_iff.mpr (by simp)

private lemma oneMorePointParent_iter (n : ℕ) (v : Fin (n + 2)) :
    ∃ k, (oneMorePointParent n)^[k] v = 0 := by
  refine ⟨2, ?_⟩
  change oneMorePointParent n (oneMorePointParent n v) = 0
  by_cases hv : v.1 ≤ 1
  · rw [oneMorePointParent_eq_zero_iff.mpr hv, oneMorePointParent_root]
  · have h1 : oneMorePointParent n v = 1 :=
      (oneMorePointParent_eq_one_iff (n := n) (v := v)).mpr (by omega)
    have h0 : oneMorePointParent n 1 = 0 :=
      (oneMorePointParent_eq_zero_iff (n := n) (v := 1)).mpr (by rw [fin_one_val])
    rw [h1, h0]

/-- Depth-2 star tree `T ∈ TT(n + 1)` on `Fin (n + 2)` with root `0`, internal hub `1`, leaves
`{2, ..., n + 1}`, and unit edge weights (`prop:estimateOneMorePoint`). -/
noncomputable def oneMorePointTree (n : ℕ) : WeightedRootedTrees (n + 1) where
  graph := SimpleGraph.graphOfParentMap (oneMorePointParent n)
  isTree := SimpleGraph.isTree_graphOfParentMap (oneMorePointParent_root n)
    (oneMorePointParent_iter n)
  weight _ := 1
  weight_pos _ _ := zero_lt_one

private lemma oneMorePointTree_graph (n : ℕ) :
    (oneMorePointTree n).graph = SimpleGraph.graphOfParentMap (oneMorePointParent n) := rfl

/-- Adjacency characterization of `oneMorePointTree n`. -/
theorem oneMorePointTree_adj (n : ℕ) (u v : Fin (n + 2)) :
    (oneMorePointTree n).graph.Adj u v ↔
      u ≠ v ∧ ((if u.1 ≤ 1 then (0 : Fin (n + 2)) else 1) = v ∨
        (if v.1 ≤ 1 then (0 : Fin (n + 2)) else 1) = u) := by
  rw [oneMorePointTree_graph, SimpleGraph.graphOfParentMap_adj]; rfl

@[simp]
theorem oneMorePointTree_weight (n : ℕ) (e : Sym2 (Fin (n + 2))) :
    (oneMorePointTree n).weight e = 1 := by rfl

private lemma treePred_oneMorePointTree (n : ℕ) (v : Fin (n + 2)) :
    treePred (oneMorePointTree n).isTree 0 v = oneMorePointParent n v :=
  treePred_graphOfParentMap_est (oneMorePointParent_root n) (oneMorePointParent_iter n) v

private lemma mem_treeDesc_oneMorePointTree {n : ℕ} (u v : Fin (n + 2)) :
    v ∈ treeDesc (oneMorePointTree n).isTree 0 u ↔ v ≠ 0 ∧ oneMorePointParent n v = u := by
  rw [mem_treeDesc_iff]
  refine ⟨fun h ↦ ⟨h.ne_root, ?_⟩, fun ⟨hv, hp⟩ ↦ ?_⟩
  · rw [← treePred_oneMorePointTree n v]; exact (treePred_eq_iff _ h.ne_root).mpr h
  · exact (treePred_eq_iff _ hv).mp ((treePred_oneMorePointTree n v).trans hp)

/-- Leaves of `oneMorePointTree n` for `1 ≤ n` are `{v : Fin (n + 2) | 2 ≤ v.1}`. -/
theorem treeLeaves_oneMorePointTree {n : ℕ} (hn1 : 1 ≤ n) :
    treeLeaves (oneMorePointTree n).isTree 0 = {v : Fin (n + 2) | 2 ≤ v.1} := by
  ext v
  simp only [mem_treeLeaves_iff, Set.eq_empty_iff_forall_notMem, mem_treeDesc_oneMorePointTree,
    Set.mem_ofPred_eq, not_and]
  constructor
  · intro hv
    by_contra hlt; push Not at hlt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hv0 | hv1
    · have hvz : v = 0 := Fin.ext ((Nat.lt_one_iff.mp hv0).trans (Fin.val_zero _).symm)
      have hp1 : oneMorePointParent n 1 = v := by
        rw [hvz]; exact oneMorePointParent_eq_zero_iff.mpr (by simp)
      exact hv 1 (fin_one_ne_zero n) hp1
    · have hvo : v = 1 := Fin.ext (by rw [fin_one_val, hv1])
      have hv2_ne : (⟨2, by omega⟩ : Fin (n + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hp2 : oneMorePointParent n ⟨2, by omega⟩ = v := by
        rw [hvo]; exact oneMorePointParent_eq_one_iff.mpr (by simp)
      exact hv ⟨2, by omega⟩ hv2_ne hp2
  · intro hv w _ hpw
    dsimp only [oneMorePointParent] at hpw
    split_ifs at hpw
    · have hvw : v.1 = 0 := by rw [← hpw]; rfl
      omega
    · have hvw : v.1 = 1 := by rw [← hpw, fin_one_val]
      omega

private lemma oneMorePointTree_adj_zero_one (n : ℕ) :
    (oneMorePointTree n).graph.Adj 0 1 := by
  rw [oneMorePointTree_graph, SimpleGraph.graphOfParentMap_adj]
  exact ⟨fin_zero_ne_one n, Or.inr (oneMorePointParent_eq_zero_iff.mpr (by simp))⟩

private lemma oneMorePointTree_adj_one_leaf {n : ℕ} {v : Fin (n + 2)} (hv : 2 ≤ v.1) :
    (oneMorePointTree n).graph.Adj 1 v := by
  rw [oneMorePointTree_graph, SimpleGraph.graphOfParentMap_adj]
  exact ⟨fun h ↦ by rw [← h, fin_one_val] at hv; omega,
    Or.inr (oneMorePointParent_eq_one_iff.mpr hv)⟩

private lemma weightedTreeDist_oneMorePointTree_zero_leaf {q : ℝ} {n : ℕ}
    {v : Fin (n + 2)} (hv : 2 ≤ v.1) :
    weightedTreeDist q (oneMorePointTree n).isTree (oneMorePointTree n).weight 0 v =
      2 ^ (1 / q) := by
  let T := oneMorePointTree n
  have hne0 : (0 : Fin (n + 2)) ≠ v := fun h ↦ by rw [← h] at hv; simp at hv
  have hne1 : (1 : Fin (n + 2)) ≠ v := fun h ↦ by rw [← h, fin_one_val] at hv; omega
  let p : T.graph.Walk 0 v := .cons (oneMorePointTree_adj_zero_one n)
    (.cons (oneMorePointTree_adj_one_leaf hv) .nil)
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [p, hne0, hne1, fin_zero_ne_one n])
  rw [weightedTreeDist_def, ← T.isTree.uniquePath_eq_of_isPath hp]
  simp [p, T, Real.one_rpow]; ring_nf

private lemma weightedTreeDist_oneMorePointTree_leaf_leaf {q : ℝ} {n : ℕ}
    {u v : Fin (n + 2)} (hu : 2 ≤ u.1) (hv : 2 ≤ v.1) (huv : u ≠ v) :
    weightedTreeDist q (oneMorePointTree n).isTree (oneMorePointTree n).weight u v =
      2 ^ (1 / q) := by
  let T := oneMorePointTree n
  have hu1 : u ≠ 1 := fun h ↦ by rw [h, fin_one_val] at hu; omega
  have hv1 : v ≠ 1 := fun h ↦ by rw [h, fin_one_val] at hv; omega
  let p : T.graph.Walk u v := .cons (oneMorePointTree_adj_one_leaf hu).symm
    (.cons (oneMorePointTree_adj_one_leaf hv) .nil)
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [p, hu1, huv, hv1.symm])
  rw [weightedTreeDist_def, ← T.isTree.uniquePath_eq_of_isPath hp]
  simp [p, T, Real.one_rpow]; ring_nf

/-- Lower estimate in `prop:estimateOneMorePoint` for `absAmenBoundedExact p q n (n + 1)`. -/
theorem div_le_absAmenBoundedExact_succ {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n : ℕ} (hn2 : 2 ≤ n) :
    2 ^ (1 / q) / (1 + (n : ℝ) ^ (p - 1)) ^ (1 / p) ≤ absAmenBoundedExact p q n (n + 1) := by
  let T := oneMorePointTree n
  let d := weightedTreeDist q T.isTree T.weight
  have hdq : Metric.IsPMetric q d := T.isPMetric (hp0.trans_le hpq) hq1
  have hdp : Metric.IsPMetric p d := hdq.mono hp0 hpq
  let N : Set (Fin (n + 2)) := insert 0 (treeLeaves T.isTree 0)
  have ho : (0 : Fin (n + 2)) ∈ N := Set.mem_insert _ _
  have hleaves : treeLeaves T.isTree 0 = {v : Fin (n + 2) | 2 ≤ v.1} :=
    treeLeaves_oneMorePointTree (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c : ℝ := (n : ℝ) ^ (-1 / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hn_pos _
  let a : Fin (n + 2) → ℝ := fun v ↦ if 2 ≤ v.1 then c else 0
  have ha_supp : ∀ x ∉ N, a x = 0 := fun x hx ↦ by
    dsimp only [a]; rw [ite_eq_right_iff]; intro h2
    exact False.elim (hx (Set.mem_insert_of_mem _ (by rw [hleaves]; exact h2)))
  have hv2_ne : (⟨2, by omega⟩ : Fin (n + 2)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have ha2_ne : a ⟨2, by omega⟩ ≠ 0 := by simp [a, hc_pos.ne']
  have hM_pos : 0 < ‖deltaSum p d 0 a‖ := norm_deltaSum_pos_of_ne_zero hdp hv2_ne ha2_ne
  have hle_T : ‖deltaSum p d 0 a‖ ≤ treeFunctional p d 0 T.isTree a :=
    norm_le_treeFunctional hdp T.isTree a
  have hsub_1 : subtreeVertices T.isTree 0 1 = ({(0 : Fin (n + 2))}ᶜ : Set (Fin (n + 2))) := by
    ext v; simp only [mem_subtreeVertices_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hv h0 ↦ absurd (T.isTree.isAncestor_root_iff.mp (h0 ▸ hv)) (fin_one_ne_zero n),
      fun hv0 ↦ ?_⟩
    by_cases hv1 : v = 1
    · exact hv1 ▸ T.isTree.isAncestor_refl 0 1
    · have hv0' : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
      have hv1' : v.1 ≠ 1 := fun h ↦ hv1 (Fin.ext (by rw [h, fin_one_val]))
      have hv2 : 2 ≤ v.1 := by omega
      have hpred : T.isTree.treeParent 0 v = 1 := by
        rw [← treePred_def, treePred_oneMorePointTree n v, oneMorePointParent_eq_one_iff]
        exact hv2
      rw [← hpred]; exact T.isTree.treeParent_isAncestor hv0
  have hsum_leaf : ∑ v ∈ (Finset.univ.erase (0 : Fin (n + 2))).erase 1, a v = (n : ℝ) * c := by
    let f : Fin n → Fin (n + 2) := fun i ↦ ⟨i.1 + 2, by omega⟩
    have hf_inj : Function.Injective f := fun i j h ↦ by
      have hv := congrArg Fin.val h; dsimp [f] at hv; exact Fin.ext (by omega)
    have himg : Finset.univ.image f = (Finset.univ.erase (0 : Fin (n + 2))).erase 1 := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨?_, ?_, trivial⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
          simp [f] at hv
      · rintro ⟨hv1, hv0, _⟩
        have hv0' : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
        have hv1' : v.1 ≠ 1 := fun h ↦ hv1 (Fin.ext (by rw [h, fin_one_val]))
        exact ⟨⟨v.1 - 2, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    calc ∑ i : Fin n, a (f i) = ∑ _i : Fin n, c :=
          Finset.sum_congr rfl fun i _ ↦ by simp [a, f]
      _ = (n : ℝ) * c := by simp [nsmul_eq_mul]
  have hcoeff_1 : subtreeCoeff T.isTree 0 1 a = (n : ℝ) * c := by
    rw [subtreeCoeff_def, hsub_1,
      show ({(0 : Fin (n + 2))}ᶜ : Set (Fin (n + 2))) =
        ((Finset.univ.erase (0 : Fin (n + 2)) : Finset (Fin (n + 2))) : Set (Fin (n + 2))) by
          ext x; simp,
      finsum_mem_coe_finset,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨fin_one_ne_zero n, Finset.mem_univ 1⟩),
      show a 1 = 0 by dsimp only [a]; exact ite_eq_right_iff.mpr (by simp),
      zero_add, hsum_leaf]
  have hcard_erase : ((Finset.univ.erase (0 : Fin (n + 2))).erase 1).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fin_one_ne_zero n, Finset.mem_univ 1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]; omega
  have hT_rpow : treeFunctionalRpow p d 0 T.isTree a = 1 + (n : ℝ) ^ (p - 1) := by
    rw [treeFunctionalRpow_eq_sum_erase,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨fin_one_ne_zero n, Finset.mem_univ 1⟩)]
    have hpred1 : treePred T.isTree 0 1 = 0 := by
      rw [treePred_oneMorePointTree n 1, oneMorePointParent_eq_zero_iff]; simp
    have hd01 : d 0 1 = 1 :=
      weightedTreeDist_adj (hp0.trans_le hpq).ne' T.isTree (oneMorePointTree_adj_zero_one n)
        zero_le_one
    have hterm1 : |subtreeCoeff T.isTree 0 1 a * d (treePred T.isTree 0 1) 1| ^ p =
        (n : ℝ) ^ (p - 1) := by
      rw [hcoeff_1, hpred1, hd01, mul_one, abs_of_pos (mul_pos hn_pos hc_pos),
        Real.mul_rpow hn_pos.le hc_pos.le,
        show c ^ p = (n : ℝ) ^ (-1 : ℝ) by
          dsimp only [c]
          rw [← Real.rpow_mul hn_pos.le, neg_div, neg_mul, one_div_mul_cancel hp0.ne'],
        ← Real.rpow_add hn_pos, ← sub_eq_add_neg]
    have hsum_rest : ∑ x ∈ (Finset.univ.erase (0 : Fin (n + 2))).erase 1,
        |subtreeCoeff T.isTree 0 x a * d (treePred T.isTree 0 x) x| ^ p = 1 := by
      have hterm_x : ∀ x ∈ (Finset.univ.erase (0 : Fin (n + 2))).erase 1,
          |subtreeCoeff T.isTree 0 x a * d (treePred T.isTree 0 x) x| ^ p = (n : ℝ)⁻¹ := by
        intro x hx
        have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hx0' : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have hx1' : x.1 ≠ 1 := fun h ↦ hx1 (Fin.ext (by rw [h, fin_one_val]))
        have hx2 : 2 ≤ x.1 := by omega
        have hxleaf : x ∈ treeLeaves T.isTree 0 := by rw [hleaves]; exact hx2
        have hpredx : treePred T.isTree 0 x = 1 := by
          rw [treePred_oneMorePointTree n x, oneMorePointParent_eq_one_iff]; exact hx2
        have hd1x : d 1 x = 1 :=
          weightedTreeDist_adj (hp0.trans_le hpq).ne' T.isTree
            (oneMorePointTree_adj_one_leaf hx2) zero_le_one
        rw [subtreeCoeff_of_mem_treeLeaves T.isTree hxleaf a, hpredx, hd1x, mul_one,
          show a x = c by dsimp only [a]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx2 h,
          abs_of_pos hc_pos]
        dsimp only [c]
        rw [← Real.rpow_mul hn_pos.le, neg_div, neg_mul, one_div_mul_cancel hp0.ne',
          Real.rpow_neg_one]
      rw [Finset.sum_congr rfl hterm_x, Finset.sum_const, hcard_erase, nsmul_eq_mul,
        mul_inv_cancel₀ hn_pos.ne']
    rw [hterm1, hsum_rest, add_comm]
  have hT_eq : treeFunctional p d 0 T.isTree a = (1 + (n : ℝ) ^ (p - 1)) ^ (1 / p) := by
    rw [treeFunctional_def, hT_rpow]
  have hmin : DistRootMinimalProp (subDist d N) ⟨0, ho⟩ := by
    rw [distRootMinimalProp_iff]
    intro u hu v hv
    have hu_leaf : u.1 ∈ treeLeaves T.isTree 0 :=
      (Set.mem_insert_iff.mp u.2).resolve_left fun h ↦ hu (Subtype.ext h)
    have hu2 : 2 ≤ u.1.1 := by rw [hleaves] at hu_leaf; exact hu_leaf
    have hdu0 : subDist d N u ⟨0, ho⟩ = 2 ^ (1 / q) := by
      rw [subDist_apply, hdq.symm]
      exact weightedTreeDist_oneMorePointTree_zero_leaf hu2
    rw [hdu0, subDist_apply]
    by_cases hv0 : v.1 = 0
    · rw [hv0, hdq.symm]; dsimp only [d, T]
      rw [weightedTreeDist_oneMorePointTree_zero_leaf hu2]
    · have hv_leaf : v.1 ∈ treeLeaves T.isTree 0 := (Set.mem_insert_iff.mp v.2).resolve_left hv0
      have hv2 : 2 ≤ v.1.1 := by rw [hleaves] at hv_leaf; exact hv_leaf
      dsimp only [d, T]
      rw [weightedTreeDist_oneMorePointTree_leaf_leaf hu2 hv2 (fun h ↦ hv (Subtype.ext h.symm))]
  have hleaves_sub : treeLeaves T.isTree 0 = (Finset.univ.erase (0 : Fin (n + 2))).erase 1 := by
    ext x; rw [hleaves]
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, ne_eq, Finset.mem_univ,
      and_true]
    refine ⟨fun hx ↦ ⟨fun h ↦ by rw [h, fin_one_val] at hx; omega,
        fun h ↦ by rw [h] at hx; simp at hx⟩,
      fun ⟨hx1, hx0⟩ ↦ ?_⟩
    have hx0' : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
    have hx1' : x.1 ≠ 1 := fun h ↦ hx1 (Fin.ext (by rw [h, fin_one_val]))
    omega
  have hN_rpow : ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun u ↦ a u.1)‖ ^ p = 2 ^ (p / q) := by
    let _ : DecidableEq N := Classical.decEq N
    let _ : Fintype N := Fintype.ofFinite N
    rw [deltaSum_eq_sum_univ, positiveCoef_finset (hdp.restrict N) hmin Finset.univ (fun u ↦ a u.1)
      fun u _ ↦ by dsimp only [a]; split_ifs <;> linarith]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, ho⟩ : N)),
      show a 0 = 0 by dsimp only [a]; exact ite_eq_right_iff.mpr (by simp),
      zero_mul, Real.zero_rpow hp0.ne', zero_add]
    have hterm_u : ∀ u ∈ Finset.univ.erase (⟨0, ho⟩ : N),
        (a u.1 * subDist d N u ⟨0, ho⟩) ^ p = (n : ℝ)⁻¹ * 2 ^ (p / q) := by
      intro u hu
      have hu0 : u.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)
      have hu_leaf : u.1 ∈ treeLeaves T.isTree 0 := (Set.mem_insert_iff.mp u.2).resolve_left hu0
      have hu2 : 2 ≤ u.1.1 := by rw [hleaves] at hu_leaf; exact hu_leaf
      have hdu0 : subDist d N u ⟨0, ho⟩ = 2 ^ (1 / q) := by
        rw [subDist_apply, hdq.symm]
        exact weightedTreeDist_oneMorePointTree_zero_leaf hu2
      rw [hdu0, show a u.1 = c by dsimp only [a]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu2 h,
        Real.mul_rpow hc_pos.le (by positivity)]
      congr 1
      · dsimp only [c]
        rw [← Real.rpow_mul hn_pos.le, neg_div, neg_mul, one_div_mul_cancel hp0.ne',
          Real.rpow_neg_one]
      · rw [← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
    have hN_ncard : N.ncard = n + 1 := by
      have h0_not : (0 : Fin (n + 2)) ∉ treeLeaves T.isTree 0 := fun h ↦ by
        rw [hleaves] at h; simp at h
      rw [show N = insert 0 (treeLeaves T.isTree 0) from rfl,
        Set.ncard_insert_of_notMem h0_not (Set.toFinite _), hleaves_sub, Set.ncard_coe_finset,
        hcard_erase]
    have hcard_N : (Finset.univ.erase (⟨0, ho⟩ : N)).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hN_ncard]; omega
    rw [Finset.sum_congr rfl hterm_u, Finset.sum_const, hcard_N, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hN_norm : ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun u ↦ a u.1)‖ = 2 ^ (1 / q) := by
    have hpbN := NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨0, ho⟩) (hdp.restrict N)
    have hq0 : 0 < q := hp0.trans_le hpq
    rw [← rpow_rpow_inv hp0.ne' (hpbN.norm_nonneg _), hN_rpow,
      ← Real.rpow_mul zero_le_two,
      show p / q * (1 / p) = 1 / q by field_simp [hp0.ne', hq0.ne']]
  have hratio : 2 ^ (1 / q) / (1 + (n : ℝ) ^ (p - 1)) ^ (1 / p) ≤ amenConst p d N := by
    calc 2 ^ (1 / q) / (1 + (n : ℝ) ^ (p - 1)) ^ (1 / p)
        = ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun u ↦ a u.1)‖ / treeFunctional p d 0 T.isTree a := by
          rw [hN_norm, hT_eq]
      _ ≤ ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun u ↦ a u.1)‖ / ‖deltaSum p d 0 a‖ :=
          div_le_div_of_nonneg_left (by rw [hN_norm]; positivity) hM_pos hle_T
      _ ≤ amenConst p d N := le_amenConst_of_deltaSum hdp ho
          (exists_isPAmenableWith_of_finite hdp N) ha_supp (Set.toFinite _) hM_pos
  have hN_sdiff : Nat.card ↥(N \ {0}) = n := by
    have hs : N \ {0} = treeLeaves T.isTree 0 := by
      ext x; simp only [N, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hx ↦ ⟨Or.inr hx, fun h ↦ by
        rw [h, hleaves] at hx; simp at hx⟩⟩
    rw [Nat.card_coe_set_eq, hs, hleaves_sub, Set.ncard_coe_finset, hcard_erase]
  have hM_compl : Nat.card ↥({(0 : Fin (n + 2))}ᶜ : Set (Fin (n + 2))) ≤ n + 1 := by
    have h := Set.ncard_add_ncard_compl ({(0 : Fin (n + 2))} : Set (Fin (n + 2)))
    rw [Set.ncard_singleton, Nat.card_fin] at h
    rw [Nat.card_coe_set_eq]; omega
  refine hratio.trans ?_
  rw [absAmenBoundedExact_def]
  exact le_csSup (bddAbove_absAmenBoundedExact hp0 hpq n (n + 1))
    ⟨Fin (n + 2), inferInstance, d, N, 0, hdq, ho, hN_sdiff, hM_compl, rfl⟩

/-- Lower estimate in `prop:estimateOneMorePoint` for `absAmenBounded p q n (n + 1)`. -/
theorem div_le_absAmenBounded_succ {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) {n : ℕ} (hn2 : 2 ≤ n) :
    2 ^ (1 / q) / (1 + (n : ℝ) ^ (p - 1)) ^ (1 / p) ≤ absAmenBounded p q n (n + 1) :=
  (div_le_absAmenBoundedExact_succ hp0 hpq hq1 hn2).trans
    (absAmenBoundedExact_le_absAmenBounded hp0 hpq n (n + 1))

/-- Exact supremum `⨆ n, absAmenBoundedExact p q (n + 2) (n + 3) = 2 ^ (1 / q)`
(`prop:estimateOneMorePoint`). -/
theorem iSup_absAmenBoundedExact_succ_eq_rpow {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≤ q) (hq1 : q ≤ 1) :
    (⨆ n : ℕ, absAmenBoundedExact p q (n + 2) (n + 3)) = 2 ^ (1 / q) := by
  have hub : ∀ n : ℕ, absAmenBoundedExact p q (n + 2) (n + 3) ≤ 2 ^ (1 / q) := fun n ↦
    absAmenBoundedExact_succ_le_rpow hp0 hpq (n + 2)
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ absAmenBoundedExact p q (n + 2) (n + 3)) :=
    ⟨2 ^ (1 / q), Set.forall_mem_range.mpr hub⟩
  refine le_antisymm (ciSup_le hub) ?_
  have ht_nat : Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun n hn ↦ by
      have h1 : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have h2 : (Nat.ceil b : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil b ≤ n + 2)
      exact h1.trans h2⟩
  have hrpow0 : Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (p - 1)) Filter.atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hp1)).comp ht_nat
    simpa only [Function.comp_def, neg_sub] using h
  have hden : Filter.Tendsto (fun n : ℕ ↦ (1 + ((n + 2 : ℕ) : ℝ) ^ (p - 1)) ^ (1 / p))
      Filter.atTop (𝓝 1) := by
    have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add hrpow0
    rw [add_zero] at hsum
    have hpow := (Real.continuousAt_rpow_const 1 (1 / p) (Or.inl one_ne_zero)).tendsto.comp hsum
    simpa only [Function.comp_def, Real.one_rpow] using hpow
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ 2 ^ (1 / q) / (1 + ((n + 2 : ℕ) : ℝ) ^ (p - 1)) ^ (1 / p))
      Filter.atTop (𝓝 (2 ^ (1 / q))) := by
    have hdiv : Filter.Tendsto
        ((fun _ : ℕ ↦ (2 : ℝ) ^ (1 / q)) / fun n : ℕ ↦
          (1 + ((n + 2 : ℕ) : ℝ) ^ (p - 1)) ^ (1 / p))
        Filter.atTop (𝓝 ((2 : ℝ) ^ (1 / q) / 1)) :=
      (tendsto_const_nhds (x := (2 : ℝ) ^ (1 / q))).div hden one_ne_zero
    simpa only [Pi.div_def, div_one] using hdiv
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
    (div_le_absAmenBoundedExact_succ hp0 hpq hq1 (by omega)).trans (le_ciSup hbdd n))

end EstimateOneMorePoint

/-! ### 4. Basso Retraction Theorem and Bounds (`thm:basso`) -/

section BassoBounds

/-- Basso retraction and amenability bound in finite `q`-metric spaces (`thm:basso`). -/
theorem exists_basso_retraction_and_amenConst_le {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    {M : Type u} [Finite M] {d : M → M → ℝ} (hd : Metric.IsPMetric q d) {N : Set M}
    (hN2 : 2 ≤ N.ncard) :
    (∃ r : M → M, Metric.IsSetRetraction N r ∧
      ∀ x y : M, d (r x) (r y) ≤ (((Nᶜ : Set M).ncard : ℝ) + 1) ^ (1 / q) * d x y) ∧
    amenConst p d N ≤ (((Nᶜ : Set M).ncard : ℝ) + 1) ^ (1 / q) := by
  have hN_ne : N.Nonempty := (Set.ncard_pos (Set.toFinite N)).mp (by omega)
  obtain ⟨o, ho⟩ := hN_ne
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ :=
    _root_.Metric.IsPMetric.exists_retraction_ncard hd ⟨o, ho⟩
  exact ⟨⟨r, Metric.isSetRetraction_iff.mpr ⟨hr_mem, hr_id⟩, hr_lip⟩,
    (amenConst_le_rpow_of_finite hp0 hpq hd ho).2⟩

/-- Sharp exact-cardinality repair of `thm:basso` bullet 1:
`absAmenBoundedExact p q n k ≤ ((k - n + 1 : ℕ) : ℝ) ^ (1 / q)` for `n < k`. -/
theorem absAmenBoundedExact_le_basso {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q)
    {n k : ℕ} (hnk : n < k) :
    absAmenBoundedExact p q n k ≤ ((k - n + 1 : ℕ) : ℝ) ^ (1 / q) := by
  rw [absAmenBoundedExact_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨M, _, d, N, o, hdq, ho, hNn, hMk, rfl⟩
  have hadd := ncard_sdiff_add_ncard_compl ho
  rw [Nat.card_coe_set_eq] at hNn hMk
  refine (amenConst_le_rpow_of_finite hp0 hpq hdq ho).2.trans
    (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hdq.pos).le)
  exact_mod_cast (by omega : (Nᶜ : Set M).ncard + 1 ≤ k - n + 1)

/-- Second bullet of `thm:basso` (unconditionally true via `prop:addTooManyPoints(a)`):
`absAmen p q n ≤ n ^ (1 / q)` for `0 < p ≤ q ≤ 1` and `2 ≤ n`. -/
theorem absAmen_le_rpow {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (hn2 : 2 ≤ n) : absAmen p q n ≤ (n : ℝ) ^ (1 / q) := by
  rw [absAmen_eq_absAmenBounded_two_mul_sub_one hp0 hpq hq1 hn2, absAmenBounded_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨M, _, d, N, o, hdq, ho, hNn, _, rfl⟩
  have hdp := hdq.mono hp0 hpq
  have hq0 : 0 < q := hp0.trans_le hpq
  rw [Nat.card_coe_set_eq] at hNn
  have hNcard : N.ncard = (N \ {o}).ncard + 1 :=
    (Set.ncard_sdiff_singleton_add_one ho (Set.toFinite N)).symm
  have h1_nq : (1 : ℝ) ≤ (n : ℝ) ^ (1 / q) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (one_div_pos.mpr hq0).le
  rcases le_or_gt N.ncard 2 with hN2 | hN3
  · exact (amenConst_le_of_isPAmenableWith
      (isPAmenableWith_of_ncard_le_two hdp (Set.toFinite N) hN2)).trans h1_nq
  · by_cases hsmall : (Nᶜ : Set M).ncard ≤ N.ncard - 2
    · refine (amenConst_le_rpow_of_finite hp0 hpq hdq ho).2.trans
        (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hq0).le)
      exact_mod_cast (by omega : (Nᶜ : Set M).ncard + 1 ≤ n)
    · push Not at hsmall
      refine amenConst_le_of_isPAmenableWith
        ((isPAmenableWith_iff_forall_deltaSum_of_finite hdp ho).mpr ⟨by positivity, fun a ha ↦ ?_⟩)
      obtain ⟨F, hNF, hFcard, hFeq⟩ := (addTooManyPoints_isLeast hdp ho hsmall ha).1
      rw [hFeq]
      let _ : Finite ↥F := Set.toFinite F
      let NF : Set ↥F := Subtype.val ⁻¹' N
      let oF : ↥F := ⟨o, hNF ho⟩
      have hoF : oF ∈ NF := ho
      have himg_compl : (Subtype.val : ↥F → M) '' (NFᶜ : Set ↥F) = F \ N := by
        ext x; simp only [NF, Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hxF, hxN⟩ ↦ ⟨hxF, hxN⟩, fun ⟨hxF, hxN⟩ ↦ ⟨hxF, hxN⟩⟩
      have hNF_compl : (NFᶜ : Set ↥F).ncard ≤ n - 1 := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg_compl, hFcard]; omega
      have hF_bd : amenConst p (subDist d F) NF ≤ (n : ℝ) ^ (1 / q) := by
        refine (amenConst_le_rpow_of_finite hp0 hpq (hdq.restrict F) hoF).2.trans
          (Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hq0).le)
        exact_mod_cast (by omega : (NFᶜ : Set ↥F).ncard + 1 ≤ n)
      let eNF : ↥NF ≃ ↥N :=
        ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun v ↦ ⟨⟨v.1, hNF v.2⟩, v.2⟩,
          fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
      let _ : Finite ↥NF := Set.toFinite NF
      have hNF_iso : ‖deltaSum p (subDist d N) ⟨o, ho⟩ (fun u ↦ a u.1)‖ =
          ‖deltaSum p (subDist (subDist d F) NF) ⟨oF, hoF⟩ (fun u ↦ a u.1.1)‖ := by
        have h := norm_deltaSum_eq_of_isometry ((hdp.restrict F).restrict NF) (hdp.restrict N)
          eNF (fun _ _ ↦ rfl) ⟨oF, hoF⟩ (a := fun u ↦ a u.1.1) (Set.toFinite _)
        rw [show eNF ⟨oF, hoF⟩ = ⟨o, ho⟩ from Subtype.ext rfl] at h
        rw [← h]; exact congrArg norm (deltaSum_congr_of_ne fun _ _ ↦ rfl)
      rw [hNF_iso]
      exact (norm_deltaSum_le_amenConst_mul (hdp.restrict F) hoF
        (exists_isPAmenableWith_of_finite (hdp.restrict F) NF)
        (fun u hu ↦ ha u.1 hu) (Set.toFinite _)).trans
        (mul_le_mul_of_nonneg_right hF_bd
          ((NormedSpace.LipschitzFreeP.isPBanachSpace (o := oF)
            (hdp.restrict F)).norm_nonneg _))

end BassoBounds

/-! ### 5. Three-Point Lower Estimates (`prop:estimateTwoPoints`) -/

section EstimateTwoPoints

private lemma one_lt_two_rpow_and_lt_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 < (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < 2 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp0
  have h2 : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp1
  exact ⟨h1, h2⟩

private lemma twoPoints_weight_base_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpq : p ≤ q) :
    0 < 2 / (2 - (2 : ℝ) ^ p) ^ (q / p) - 1 := by
  obtain ⟨_h1, h2⟩ := one_lt_two_rpow_and_lt_two hp0 hp1
  have hu0 : 0 < 2 - (2 : ℝ) ^ p := sub_pos.mpr h2
  have hu1 : 2 - (2 : ℝ) ^ p < 1 := by linarith
  have hq0 : 0 < q := hp0.trans_le hpq
  have hupow0 : 0 < (2 - (2 : ℝ) ^ p) ^ (q / p) := Real.rpow_pos_of_pos hu0 _
  have hupow1 : (2 - (2 : ℝ) ^ p) ^ (q / p) < 1 :=
    Real.rpow_lt_one hu0.le hu1 (div_pos hq0 hp0)
  have h2lt : 2 < 2 / (2 - (2 : ℝ) ^ p) ^ (q / p) :=
    (lt_div_iff₀ hupow0).mpr (by linarith)
  linarith

private def twoPointsParent : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

private lemma twoPointsParent_root : twoPointsParent 0 = 0 := rfl

private lemma twoPointsParent_iter (v : Fin 4) : ∃ k, twoPointsParent^[k] v = 0 :=
  ⟨2, by fin_cases v <;> rfl⟩

/-- The four-vertex depth-2 weighted tree `T ∈ TT(3)` with root `0`, hub `1`, leaves `2, 3`,
weights `w(1, 2) = w(1, 3) = 1`, and `w(0, 1) = (2 / (2 - 2 ^ p) ^ (q / p) - 1) ^ (1 / q)`
(`prop:estimateTwoPoints`). -/
noncomputable def twoPointsEstimateTree (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hpq : p ≤ q) :
    WeightedRootedTrees 3 where
  graph := SimpleGraph.graphOfParentMap twoPointsParent
  isTree := SimpleGraph.isTree_graphOfParentMap twoPointsParent_root twoPointsParent_iter
  weight e := if e = s((0 : Fin 4), (1 : Fin 4)) then
    (2 / (2 - (2 : ℝ) ^ p) ^ (q / p) - 1) ^ (1 / q) else 1
  weight_pos _ _ := by
    split_ifs
    · exact Real.rpow_pos_of_pos (twoPoints_weight_base_pos hp0 hp1 hpq) _
    · exact zero_lt_one

private lemma twoPointsEstimateTree_graph (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hpq : p ≤ q) :
    (twoPointsEstimateTree p q hp0 hp1 hpq).graph =
      SimpleGraph.graphOfParentMap twoPointsParent := rfl

/-- Adjacency characterization of `twoPointsEstimateTree`. -/
theorem twoPointsEstimateTree_adj (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hpq : p ≤ q)
    (u v : Fin 4) :
    (twoPointsEstimateTree p q hp0 hp1 hpq).graph.Adj u v ↔
      u ≠ v ∧ (u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 ∨ u = 1 ∧ (v = 2 ∨ v = 3) ∨
        (u = 2 ∨ u = 3) ∧ v = 1) := by
  rw [twoPointsEstimateTree_graph, SimpleGraph.graphOfParentMap_adj]
  fin_cases u <;> fin_cases v <;> decide

theorem twoPointsEstimateTree_weight (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hpq : p ≤ q) :
    (twoPointsEstimateTree p q hp0 hp1 hpq).weight = fun e : Sym2 (Fin 4) ↦
      if e = s((0 : Fin 4), (1 : Fin 4)) then
        (2 / (2 - (2 : ℝ) ^ p) ^ (q / p) - 1) ^ (1 / q) else 1 := by rfl

@[simp]
theorem twoPointsEstimateTree_weight_apply (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hpq : p ≤ q)
    (e : Sym2 (Fin 4)) :
    (twoPointsEstimateTree p q hp0 hp1 hpq).weight e =
      if e = s((0 : Fin 4), (1 : Fin 4)) then
        (2 / (2 - (2 : ℝ) ^ p) ^ (q / p) - 1) ^ (1 / q) else 1 := by rfl

private lemma treePred_twoPointsEstimateTree (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hpq : p ≤ q)
    (v : Fin 4) :
    treePred (twoPointsEstimateTree p q hp0 hp1 hpq).isTree 0 v = twoPointsParent v :=
  treePred_graphOfParentMap_est twoPointsParent_root twoPointsParent_iter v

private lemma treeLeaves_twoPointsEstimateTree (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≤ q) :
    treeLeaves (twoPointsEstimateTree p q hp0 hp1 hpq).isTree 0 = {2, 3} := by
  let T := twoPointsEstimateTree p q hp0 hp1 hpq
  have hdesc : ∀ u v : Fin 4, v ∈ treeDesc T.isTree 0 u ↔ v ≠ 0 ∧ twoPointsParent v = u := by
    intro u v; rw [mem_treeDesc_iff]
    refine ⟨fun h ↦ ⟨h.ne_root, ?_⟩, fun ⟨hv, hp⟩ ↦ ?_⟩
    · rw [← treePred_twoPointsEstimateTree p q hp0 hp1 hpq v]
      exact (treePred_eq_iff _ h.ne_root).mpr h
    · exact (treePred_eq_iff _ hv).mp ((treePred_twoPointsEstimateTree p q hp0 hp1 hpq v).trans hp)
  ext v; simp only [mem_treeLeaves_iff, Set.eq_empty_iff_forall_notMem, hdesc, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_and]
  fin_cases v
  · exact ⟨fun h ↦ False.elim (h 1 (by decide) rfl), by decide⟩
  · exact ⟨fun h ↦ False.elim (h 2 (by decide) rfl), by decide⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ w _ h ↦ by fin_cases w <;> simp_all [twoPointsParent]⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ w _ h ↦ by fin_cases w <;> simp_all [twoPointsParent]⟩

private lemma twoPointsEstimateTree_adj_zero_one (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≤ q) : (twoPointsEstimateTree p q hp0 hp1 hpq).graph.Adj 0 1 := by
  rw [twoPointsEstimateTree_graph, SimpleGraph.graphOfParentMap_adj]
  exact ⟨by decide, Or.inr rfl⟩

private lemma twoPointsEstimateTree_adj_one_two (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≤ q) : (twoPointsEstimateTree p q hp0 hp1 hpq).graph.Adj 1 2 := by
  rw [twoPointsEstimateTree_graph, SimpleGraph.graphOfParentMap_adj]
  exact ⟨by decide, Or.inr rfl⟩

private lemma twoPointsEstimateTree_adj_one_three (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≤ q) : (twoPointsEstimateTree p q hp0 hp1 hpq).graph.Adj 1 3 := by
  rw [twoPointsEstimateTree_graph, SimpleGraph.graphOfParentMap_adj]
  exact ⟨by decide, Or.inr rfl⟩

/-- General lower bound on `absAmen p q 2` for `0 < p < 1` and `p ≤ q ≤ 1`
(`prop:estimateTwoPoints`). -/
theorem estimateTwoPoints_general {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpq : p ≤ q)
    (hq1 : q ≤ 1) :
    ((2 * 2 ^ (p / q)) /
      (2 ^ p * (2 - (2 - 2 ^ p) ^ (q / p)) ^ (p / q) + 2 * (2 - 2 ^ p))) ^ (1 / p) ≤
      absAmen p q 2 := by
  let T := twoPointsEstimateTree p q hp0 hp1 hpq
  let d := weightedTreeDist q T.isTree T.weight
  have hq0 : 0 < q := hp0.trans_le hpq
  have hdq : Metric.IsPMetric q d := T.isPMetric hq0 hq1
  have hdp : Metric.IsPMetric p d := hdq.mono hp0 hpq
  obtain ⟨_h1_2p, h2_2p⟩ := one_lt_two_rpow_and_lt_two hp0 hp1
  let u : ℝ := 2 - 2 ^ p
  have hu0 : 0 < u := sub_pos.mpr h2_2p
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hw_base_pos : 0 < 2 / u ^ (q / p) - 1 := twoPoints_weight_base_pos hp0 hp1 hpq
  let w0 : ℝ := (2 / u ^ (q / p) - 1) ^ (1 / q)
  have hw0_pos : 0 < w0 := Real.rpow_pos_of_pos hw_base_pos _
  have hw0_q : w0 ^ q = 2 / u ^ (q / p) - 1 := rpow_inv_rpow hq0.ne' hw_base_pos.le
  have h1_w0q : 1 + w0 ^ q = 2 / u ^ (q / p) := by rw [hw0_q]; ring
  have hup_q_pos : 0 < u ^ (q / p) := Real.rpow_pos_of_pos hu0 _
  have h2_uq : (2 - u ^ (q / p)) > 0 := by
    have hlt := Real.rpow_lt_one hu0.le hu1 (div_pos hq0 hp0)
    linarith
  have hd01 : d 0 1 = w0 := by
    have hadj := twoPointsEstimateTree_adj_zero_one p q hp0 hp1 hpq
    rw [show d 0 1 = T.weight s(0, 1) from
      weightedTreeDist_adj hq0.ne' T.isTree hadj (T.weight_pos _ hadj).le]
    simp [T, w0, u]
  have hd12 : d 1 2 = 1 := by
    have hadj := twoPointsEstimateTree_adj_one_two p q hp0 hp1 hpq
    rw [show d 1 2 = T.weight s(1, 2) from
      weightedTreeDist_adj hq0.ne' T.isTree hadj (T.weight_pos _ hadj).le]
    simp [T]
  have hd13 : d 1 3 = 1 := by
    have hadj := twoPointsEstimateTree_adj_one_three p q hp0 hp1 hpq
    rw [show d 1 3 = T.weight s(1, 3) from
      weightedTreeDist_adj hq0.ne' T.isTree hadj (T.weight_pos _ hadj).le]
    simp [T]
  have hd20_q : d 2 0 ^ q = 2 / u ^ (q / p) := by
    let wk : T.graph.Walk 0 2 := .cons (twoPointsEstimateTree_adj_zero_one p q hp0 hp1 hpq)
      (.cons (twoPointsEstimateTree_adj_one_two p q hp0 hp1 hpq) .nil)
    have hwk : wk.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [wk])
    rw [hdq.symm 2 0]; dsimp only [d, T]
    rw [weightedTreeDist_def, ← T.isTree.uniquePath_eq_of_isPath hwk]
    simp only [wk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hw1 : (twoPointsEstimateTree p q hp0 hp1 hpq).weight s(0, 1) = w0 := by simp [w0, u]
    have hw2 : (twoPointsEstimateTree p q hp0 hp1 hpq).weight s(1, 2) = 1 := by simp
    rw [hw1, hw2, Real.one_rpow, rpow_inv_rpow hq0.ne' (by positivity), add_comm, h1_w0q]
  have hd30_q : d 3 0 ^ q = 2 / u ^ (q / p) := by
    let wk : T.graph.Walk 0 3 := .cons (twoPointsEstimateTree_adj_zero_one p q hp0 hp1 hpq)
      (.cons (twoPointsEstimateTree_adj_one_three p q hp0 hp1 hpq) .nil)
    have hwk : wk.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [wk])
    rw [hdq.symm 3 0]; dsimp only [d, T]
    rw [weightedTreeDist_def, ← T.isTree.uniquePath_eq_of_isPath hwk]
    simp only [wk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hw1 : (twoPointsEstimateTree p q hp0 hp1 hpq).weight s(0, 1) = w0 := by simp [w0, u]
    have hw3 : (twoPointsEstimateTree p q hp0 hp1 hpq).weight s(1, 3) = 1 := by simp
    rw [hw1, hw3, Real.one_rpow, rpow_inv_rpow hq0.ne' (by positivity), add_comm, h1_w0q]
  have hd23_q : d 2 3 ^ q = 2 := by
    let wk : T.graph.Walk 2 3 := .cons (twoPointsEstimateTree_adj_one_two p q hp0 hp1 hpq).symm
      (.cons (twoPointsEstimateTree_adj_one_three p q hp0 hp1 hpq) .nil)
    have hwk : wk.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [wk])
    dsimp only [d, T]
    rw [weightedTreeDist_def, ← T.isTree.uniquePath_eq_of_isPath hwk]
    simp only [wk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hw2 : (twoPointsEstimateTree p q hp0 hp1 hpq).weight s(2, 1) = 1 := by simp
    have hw3 : (twoPointsEstimateTree p q hp0 hp1 hpq).weight s(1, 3) = 1 := by simp
    rw [hw2, hw3, Real.one_rpow, rpow_inv_rpow hq0.ne' (by norm_num)]; norm_num
  have hpq_rpow : ∀ x : ℝ, 0 ≤ x → (x ^ q) ^ (p / q) = x ^ p := fun x hx ↦ by
    rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hq0.ne']
  have hd20_p : d 2 0 ^ p = 2 ^ (p / q) / u := by
    rw [← hpq_rpow (d 2 0) (hdq.nonneg 2 0), hd20_q,
      Real.div_rpow zero_le_two hup_q_pos.le,
      ← Real.rpow_mul hu0.le, show q / p * (p / q) = 1 by field_simp [hp0.ne', hq0.ne'],
      Real.rpow_one]
  have hd30_p : d 3 0 ^ p = 2 ^ (p / q) / u := by
    rw [← hpq_rpow (d 3 0) (hdq.nonneg 3 0), hd30_q,
      Real.div_rpow zero_le_two hup_q_pos.le,
      ← Real.rpow_mul hu0.le, show q / p * (p / q) = 1 by field_simp [hp0.ne', hq0.ne'],
      Real.rpow_one]
  have hd23_p : d 2 3 ^ p = 2 ^ (p / q) := by
    rw [← hpq_rpow (d 2 3) (hdq.nonneg 2 3), hd23_q]
  let N : Set (Fin 4) := insert 0 (treeLeaves T.isTree 0)
  have ho : (0 : Fin 4) ∈ N := Set.mem_insert _ _
  have hleaves : treeLeaves T.isTree 0 = {2, 3} :=
    treeLeaves_twoPointsEstimateTree p q hp0 hp1 hpq
  have hN_eq : N = ({0, 2, 3} : Set (Fin 4)) := by simp [N, hleaves]
  let a : Fin 4 → ℝ := fun v ↦ if v = 2 ∨ v = 3 then 1 else 0
  have ha_supp : ∀ x ∉ N, a x = 0 := fun x hx ↦ by
    rw [hN_eq] at hx
    dsimp only [a]; split_ifs with h
    · exact absurd (by rcases h with rfl | rfl <;> simp) hx
    · rfl
  have hM_pos : 0 < ‖deltaSum p d 0 a‖ :=
    norm_deltaSum_pos_of_ne_zero hdp (by decide : (2 : Fin 4) ≠ 0) (by simp [a])
  have hle_T : ‖deltaSum p d 0 a‖ ≤ treeFunctional p d 0 T.isTree a :=
    norm_le_treeFunctional hdp T.isTree a
  have hN_rpow : ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun v ↦ a v.1)‖ ^ p =
      2 * 2 ^ (p / q) / u := by
    let N' : Set (Fin 4) := {0, 2, 3}
    let o' : N' := ⟨0, Set.mem_insert 0 {2, 3}⟩
    let x' : N' := ⟨2, Set.mem_insert_of_mem 0 (Set.mem_insert 2 {3})⟩
    let y' : N' := ⟨3, Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem 2 (Set.mem_singleton 3))⟩
    let e : ↥N ≃ ↥N' :=
      ⟨fun v ↦ ⟨v.1, Eq.mp (congrArg (v.1 ∈ ·) hN_eq) v.2⟩,
       fun w ↦ ⟨w.1, Eq.mpr (congrArg (w.1 ∈ ·) hN_eq) w.2⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    let _ : Finite N := Set.toFinite N
    have hiso := norm_deltaSum_eq_of_isometry (hdp.restrict N) (hdp.restrict N') e
      (fun _ _ ↦ rfl) ⟨0, ho⟩ (a := fun v ↦ a v.1) (Set.toFinite _)
    rw [show e ⟨0, ho⟩ = o' from Subtype.ext rfl] at hiso
    have hdelta' : deltaSum p (subDist d N') o' (fun w ↦ a (e.symm w).1) =
        (1 : ℝ) • (NormedSpace.LipschitzFreeP.delta x' :
            NormedSpace.LipschitzFreeP p (fun u v : N' ↦ d u.1 v.1) o') +
          (1 : ℝ) • (NormedSpace.LipschitzFreeP.delta y' :
            NormedSpace.LipschitzFreeP p (fun u v : N' ↦ d u.1 v.1) o') := by
      let _ : Fintype N' := Set.Finite.fintype (Set.toFinite N')
      let _ : DecidableEq N' := Classical.decEq N'
      rw [deltaSum_eq_sum_erase]
      have herase : Finset.univ.erase o' = ({x', y'} : Finset N') := by
        ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff, o', x', y']
        rcases w with ⟨w, hw⟩; dsimp only [N'] at hw; fin_cases w <;> simp at hw ⊢
      rw [herase, Finset.sum_pair
        (by intro h; have := congrArg Subtype.val h; simp [x', y'] at this)]
      simp [e, a, x', y']
    have hnorm_eq : ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun v ↦ a v.1)‖ ^ p =
        ‖(1 : ℝ) • (NormedSpace.LipschitzFreeP.delta x' :
            NormedSpace.LipschitzFreeP p (fun u v : N' ↦ d u.1 v.1) o') +
          (1 : ℝ) • (NormedSpace.LipschitzFreeP.delta y' :
            NormedSpace.LipschitzFreeP p (fun u v : N' ↦ d u.1 v.1) o')‖ ^ p := by
      rw [← hdelta', ← hiso]
    rw [hnorm_eq, twoPointsFormula_finset_mul hdp 0 2 3 1 1]
    simp only [abs_one, Real.one_rpow, one_mul,
      show |(1 : ℝ) + 1| ^ p = 2 ^ p by norm_num, hd20_p, hd30_p, hd23_p]
    have h2eq : 2 ^ p * (2 ^ (p / q) / u) + 2 ^ (p / q) = 2 * (2 ^ (p / q) / u) := by
      have hu_ne : u ≠ 0 := hu0.ne'
      have hu_eq : 2 ^ p + u = 2 := by dsimp only [u]; ring
      calc 2 ^ p * (2 ^ (p / q) / u) + 2 ^ (p / q)
          = (2 ^ p + u) * (2 ^ (p / q) / u) := by field_simp
        _ = 2 * (2 ^ (p / q) / u) := by rw [hu_eq]
    rw [h2eq]
    simp only [← two_mul, min_self]
    rw [mul_div_assoc']
  have hsub1 : subtreeVertices T.isTree 0 1 = ({1, 2, 3} : Finset (Fin 4)) := by
    ext v; simp only [mem_subtreeVertices_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v
    · simp [T.isTree.isAncestor_root_iff]
    · simp
    · refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ?_⟩
      rw [← show T.isTree.treeParent 0 2 = 1 by
        rw [← treePred_def, treePred_twoPointsEstimateTree]; rfl]
      exact T.isTree.treeParent_isAncestor (by decide)
    · refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ?_⟩
      rw [← show T.isTree.treeParent 0 3 = 1 by
        rw [← treePred_def, treePred_twoPointsEstimateTree]; rfl]
      exact T.isTree.treeParent_isAncestor (by decide)
  have hcoeff1 : subtreeCoeff T.isTree 0 1 a = 2 := by
    rw [subtreeCoeff_def, hsub1, finsum_mem_coe_finset,
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    simp [a]; norm_num
  have hT_rpow : treeFunctionalRpow p d 0 T.isTree a =
      (2 ^ p * (2 - u ^ (q / p)) ^ (p / q) + 2 * u) / u := by
    rw [treeFunctionalRpow_eq_sum_erase,
      show (Finset.univ.erase (0 : Fin 4) : Finset (Fin 4)) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    have hp1_eq : treePred T.isTree 0 1 = 0 := treePred_twoPointsEstimateTree p q hp0 hp1 hpq 1
    have hp2_eq : treePred T.isTree 0 2 = 1 := treePred_twoPointsEstimateTree p q hp0 hp1 hpq 2
    have hp3_eq : treePred T.isTree 0 3 = 1 := treePred_twoPointsEstimateTree p q hp0 hp1 hpq 3
    have h2_leaf : (2 : Fin 4) ∈ treeLeaves T.isTree 0 := by rw [hleaves]; simp
    have h3_leaf : (3 : Fin 4) ∈ treeLeaves T.isTree 0 := by rw [hleaves]; simp
    rw [hcoeff1, hp1_eq, hd01, subtreeCoeff_of_mem_treeLeaves T.isTree h2_leaf a, hp2_eq, hd12,
      subtreeCoeff_of_mem_treeLeaves T.isTree h3_leaf a, hp3_eq, hd13]
    simp only [a, true_or, or_true, ↓reduceIte, mul_one, abs_one, Real.one_rpow]
    have hterm1 : |2 * w0| ^ p = 2 ^ p * (2 - u ^ (q / p)) ^ (p / q) / u := by
      rw [abs_of_pos (mul_pos zero_lt_two hw0_pos), Real.mul_rpow zero_le_two hw0_pos.le,
        ← hpq_rpow w0 hw0_pos.le, hw0_q,
        show 2 / u ^ (q / p) - 1 = (2 - u ^ (q / p)) / u ^ (q / p) by
          have hne : u ^ (q / p) ≠ 0 := hup_q_pos.ne'
          field_simp,
        Real.div_rpow h2_uq.le hup_q_pos.le,
        ← Real.rpow_mul hu0.le, show q / p * (p / q) = 1 by field_simp [hp0.ne', hq0.ne'],
        Real.rpow_one]
      ring
    rw [hterm1]
    have hu_ne : u ≠ 0 := hu0.ne'
    field_simp; ring
  have hdiv_rpow :
      (2 * 2 ^ (p / q)) / (2 ^ p * (2 - u ^ (q / p)) ^ (p / q) + 2 * u) ≤
        amenConst p d N ^ p := by
    have h1 : (2 * 2 ^ (p / q)) / (2 ^ p * (2 - u ^ (q / p)) ^ (p / q) + 2 * u) =
        ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun v ↦ a v.1)‖ ^ p /
          treeFunctionalRpow p d 0 T.isTree a := by
      rw [hN_rpow, hT_rpow]
      have hu_ne : u ≠ 0 := hu0.ne'
      field_simp
    have hN_nn : 0 ≤ ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun v ↦ a v.1)‖ :=
      (NormedSpace.LipschitzFreeP.isPBanachSpace (o := ⟨0, ho⟩) (hdp.restrict N)).norm_nonneg _
    have hTf_nn : 0 ≤ treeFunctional p d 0 T.isTree a := treeFunctional_nonneg p d 0 T.isTree a
    have h2 : ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun v ↦ a v.1)‖ /
        treeFunctional p d 0 T.isTree a ≤ amenConst p d N := by
      calc ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun v ↦ a v.1)‖ / treeFunctional p d 0 T.isTree a
          ≤ ‖deltaSum p (subDist d N) ⟨0, ho⟩ (fun v ↦ a v.1)‖ / ‖deltaSum p d 0 a‖ :=
            div_le_div_of_nonneg_left hN_nn hM_pos hle_T
        _ ≤ amenConst p d N := le_amenConst_of_deltaSum hdp ho
            (exists_isPAmenableWith_of_finite hdp N) ha_supp (Set.toFinite _) hM_pos
    have h2p := Real.rpow_le_rpow (div_nonneg hN_nn hTf_nn) h2 hp0.le
    rw [Real.div_rpow hN_nn hTf_nn, treeFunctional_rpow hp0, ← h1] at h2p
    exact h2p
  have hpow :
      ((2 * 2 ^ (p / q)) / (2 ^ p * (2 - u ^ (q / p)) ^ (p / q) + 2 * u)) ^ (1 / p) ≤
        amenConst p d N := by
    have hle := Real.rpow_le_rpow (by positivity) hdiv_rpow (one_div_pos.mpr hp0).le
    rwa [rpow_rpow_inv hp0.ne' (amenConst_nonneg p d N)] at hle
  have hN_sdiff : Nat.card ↥(N \ {0}) ≤ 2 := by
    have hs : N \ {0} = {2, 3} := by ext x; rw [hN_eq]; fin_cases x <;> simp
    rw [Nat.card_coe_set_eq, hs]; exact (Set.ncard_pair (by decide)).le
  have hM_compl : Nat.card ↥({(0 : Fin 4)}ᶜ : Set (Fin 4)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    have h := Set.ncard_add_ncard_compl ({(0 : Fin 4)} : Set (Fin 4))
    rw [Set.ncard_singleton, Nat.card_fin] at h; omega
  refine hpow.trans ?_
  rw [absAmen_eq_absAmenBounded_two_mul_sub_one hp0 hpq hq1 (by norm_num : 2 ≤ 2),
    absAmenBounded_def]
  exact le_csSup (bddAbove_absAmenBounded_est hp0 hpq 2 (2 * 2 - 1))
    ⟨Fin 4, inferInstance, d, N, 0, hdq, ho, hN_sdiff, by omega, rfl⟩

private lemma diag_denom_pos_and_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 4 + (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) ∧ 4 + (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) < 4 := by
  obtain ⟨_h1, h2⟩ := one_lt_two_rpow_and_lt_two hp0 hp1
  have hpos : 0 < 4 + (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) := by
    have hsq : ((2 : ℝ) ^ p - 1) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  have hlt : 4 + (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2) < 4 := by nlinarith
  exact ⟨hpos, hlt⟩

/-- Sharp `^(1 / p)` form of the diagonal (`q = p`) lower estimate in `prop:estimateTwoPoints`. -/
theorem estimateTwoPoints_diag_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (4 / (4 + 2 ^ p * (2 ^ p - 2))) ^ (1 / p) ≤ absAmen p p 2 := by
  have hgen := estimateTwoPoints_general hp0 hp1 le_rfl hp1.le
  have hpp : p / p = 1 := div_self hp0.ne'
  simp only [hpp, Real.rpow_one] at hgen
  have hid : (2 * (2 : ℝ)) / (2 ^ p * (2 - (2 - 2 ^ p)) + 2 * (2 - 2 ^ p)) =
      4 / (4 + 2 ^ p * (2 ^ p - 2)) := by ring_nf
  rwa [hid] at hgen

/-- Strict diagonal lower bound `4 / (4 + 2 ^ p * (2 ^ p - 2)) < absAmen p p 2` for `0 < p < 1`.
-/
theorem lt_absAmen_diag_of_pos_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    4 / (4 + 2 ^ p * (2 ^ p - 2)) < absAmen p p 2 := by
  obtain ⟨hden0, hden4⟩ := diag_denom_pos_and_lt hp0 hp1
  have hr1 : 1 < 4 / (4 + (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2)) := (one_lt_div hden0).mpr hden4
  have h1p : 1 < 1 / p := (one_lt_div hp0).mpr hp1
  have hlt : (4 / (4 + (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2))) <
      (4 / (4 + (2 : ℝ) ^ p * ((2 : ℝ) ^ p - 2))) ^ (1 / p) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hr1 h1p
  exact hlt.trans_le (estimateTwoPoints_diag_rpow hp0 hp1)

/-- Literal diagonal (`q = p`) lower estimate from `prop:estimateTwoPoints`:
`4 / (4 + 2 ^ p * (2 ^ p - 2)) ≤ absAmen p p 2`. -/
theorem estimateTwoPoints_diag {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    4 / (4 + 2 ^ p * (2 ^ p - 2)) ≤ absAmen p p 2 :=
  (lt_absAmen_diag_of_pos_lt_one hp0 hp1).le

/-- Metric-space (`q = 1`) criterion in `prop:estimateTwoPoints`: if
`1 < 2 ^ (p + 1) / (4 + 2 ^ p * ((2 - (2 - 2 ^ p) ^ (1 / p)) ^ p - 2))`, then
`1 < absAmen p 1 2`. -/
theorem estimateTwoPoints_one_gt_one_of {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h : (1 : ℝ) < (2 : ℝ) ^ (p + 1) /
      (4 + (2 : ℝ) ^ p * ((2 - (2 - (2 : ℝ) ^ p) ^ (1 / p)) ^ p - 2))) :
    1 < absAmen p 1 2 := by
  have hgen := estimateTwoPoints_general hp0 hp1 hp1.le le_rfl
  have hid_num : 2 * (2 : ℝ) ^ (p / 1) = (2 : ℝ) ^ (p + 1) := by
    rw [div_one, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have hid_den : (2 : ℝ) ^ p * (2 - (2 - (2 : ℝ) ^ p) ^ (1 / p)) ^ (p / 1) +
      2 * (2 - (2 : ℝ) ^ p) = 4 + (2 : ℝ) ^ p * ((2 - (2 - (2 : ℝ) ^ p) ^ (1 / p)) ^ p - 2) := by
    rw [div_one]; ring
  rw [hid_num, hid_den] at hgen
  have h1_lt : (1 : ℝ) < ((2 : ℝ) ^ (p + 1) /
      (4 + (2 : ℝ) ^ p * ((2 - (2 - (2 : ℝ) ^ p) ^ (1 / p)) ^ p - 2))) ^ (1 / p) :=
    Real.one_lt_rpow h (one_div_pos.mpr hp0)
  exact h1_lt.trans_le hgen

/-- Witness `p = 2 / 3` proving `1 < absAmen (2 / 3) 1 2` (`prop:estimateTwoPoints`). -/
theorem one_lt_absAmen_two_thirds_one_two : 1 < absAmen (2 / 3) 1 2 := by
  refine estimateTwoPoints_one_gt_one_of (by norm_num) (by norm_num) ?_
  let x : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hx0 : 0 ≤ x := Real.rpow_nonneg zero_le_two _
  have hx3 : x ^ 3 = 2 := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hx_low : (251 / 200 : ℝ) < x := by
    have h3 : (251 / 200 : ℝ) ^ 3 < x ^ 3 := by rw [hx3]; norm_num
    by_contra hle; push Not at hle
    exact (pow_le_pow_left₀ hx0 hle 3).not_gt h3
  have hx_high : x < (63 / 50 : ℝ) := by
    have h3 : x ^ 3 < (63 / 50 : ℝ) ^ 3 := by rw [hx3]; norm_num
    by_contra hle; push Not at hle
    exact (pow_le_pow_left₀ (by norm_num) hle 3).not_gt h3
  have h2p_eq : (2 : ℝ) ^ (2 / 3 : ℝ) = x ^ 2 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 3 by norm_num]
  have h2p_low : (63001 / 40000 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [h2p_eq]; nlinarith
  have h2p_high : (2 : ℝ) ^ (2 / 3 : ℝ) < (3969 / 2500 : ℝ) := by
    rw [h2p_eq]; nlinarith
  have hu_low : (41 / 100 : ℝ) < 2 - (2 : ℝ) ^ (2 / 3 : ℝ) := by linarith
  have hw_low : (26 / 100 : ℝ) < (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / (2 / 3 : ℝ)) := by
    have hexp : (1 / (2 / 3 : ℝ)) = 3 / 2 := by norm_num
    rw [hexp]
    have h41 : (26 / 100 : ℝ) < (41 / 100 : ℝ) ^ (3 / 2 : ℝ) := by
      have hpow : ((26 / 100 : ℝ) ^ 2) ^ (1 / 2 : ℝ) < ((41 / 100 : ℝ) ^ 3) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have hl : ((26 / 100 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = 26 / 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hr : ((41 / 100 : ℝ) ^ 3) ^ (1 / 2 : ℝ) = (41 / 100 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [hl, hr] at hpow
    exact h41.trans_le (Real.rpow_le_rpow (by norm_num) hu_low.le (by norm_num))
  have hv_high : 2 - (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / (2 / 3 : ℝ)) < 87 / 50 := by linarith
  have hv_pos : 0 < 2 - (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / (2 / 3 : ℝ)) := by
    have hlt := Real.rpow_lt_one (by linarith : 0 ≤ 2 - (2 : ℝ) ^ (2 / 3 : ℝ))
      (by linarith : 2 - (2 : ℝ) ^ (2 / 3 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / (2 / 3 : ℝ))
    linarith
  have hy_high : (2 - (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / (2 / 3 : ℝ))) ^ (2 / 3 : ℝ) < 29 / 20 := by
    have hpow := Real.rpow_lt_rpow hv_pos.le hv_high (by norm_num : (0 : ℝ) < 2 / 3)
    have h87 : (87 / 50 : ℝ) ^ (2 / 3 : ℝ) < 29 / 20 := by
      have hlt : ((87 / 50 : ℝ) ^ 2) ^ (1 / 3 : ℝ) < ((29 / 20 : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have hl : ((87 / 50 : ℝ) ^ 2) ^ (1 / 3 : ℝ) = (87 / 50 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hr : ((29 / 20 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 29 / 20 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [hl, hr] at hlt
    exact hpow.trans h87
  have h2p1 : (2 : ℝ) ^ (2 / 3 + 1 : ℝ) = 2 * (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have hden_pos : 0 < 4 + (2 : ℝ) ^ (2 / 3 : ℝ) *
      ((2 - (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / (2 / 3 : ℝ))) ^ (2 / 3 : ℝ) - 2) := by
    have hy0 : 0 ≤ (2 - (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / (2 / 3 : ℝ))) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hv_pos.le _
    nlinarith
  have hnum_gt : 4 + (2 : ℝ) ^ (2 / 3 : ℝ) *
      ((2 - (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / (2 / 3 : ℝ))) ^ (2 / 3 : ℝ) - 2) <
      (2 : ℝ) ^ (2 / 3 + 1 : ℝ) := by
    rw [h2p1]
    have h4lt : (4 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) *
        (4 - (2 - (2 - (2 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / (2 / 3 : ℝ))) ^ (2 / 3 : ℝ)) := by nlinarith
    linarith
  exact (one_lt_div hden_pos).mpr hnum_gt

end EstimateTwoPoints

/-! ### 6. Section 4 Open Questions (`sec:open`, Questions 2–3) -/

section OpenQuestions

/-- Literal Section 4 Question 2 (`pNorm_arxiv.tex` L803): whether
`absAmen p p 2 = 4 / (4 + 2 ^ p * (2 ^ p - 2))` for every `p ∈ (0, 1)` (missing the `^(1 / p)`
exponent from `prop:estimateTwoPoints`, and hence false for all `p ∈ (0, 1)`). -/
def OpenQuestion2 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → absAmen p p 2 = 4 / (4 + 2 ^ p * (2 ^ p - 2))

theorem openQuestion2_def :
    OpenQuestion2 = (∀ p : ℝ, 0 < p → p < 1 → absAmen p p 2 = 4 / (4 + 2 ^ p * (2 ^ p - 2))) := by
  rfl

@[simp]
theorem openQuestion2_iff :
    OpenQuestion2 ↔ ∀ p : ℝ, 0 < p → p < 1 → absAmen p p 2 = 4 / (4 + 2 ^ p * (2 ^ p - 2)) := by
  exact Iff.rfl

/-- Refutation of literal Section 4 Question 2 (`OpenQuestion2`) at `p = 1 / 2`. -/
theorem not_openQuestion2 : ¬ OpenQuestion2 := by
  intro h
  have hhalf := h (1 / 2) (by norm_num) (by norm_num)
  exact (lt_absAmen_diag_of_pos_lt_one (p := 1 / 2) (by norm_num) (by norm_num)).ne' hhalf

/-- Intended sharp form of Section 4 Question 2 (restoring the `^(1 / p)` exponent from
`prop:estimateTwoPoints`): whether `absAmen p p 2 = (4 / (4 + 2 ^ p * (2 ^ p - 2))) ^ (1 / p)`
for every `p ∈ (0, 1)`. -/
def OpenQuestion2Sharp : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → absAmen p p 2 = (4 / (4 + 2 ^ p * (2 ^ p - 2))) ^ (1 / p)

theorem openQuestion2Sharp_def :
    OpenQuestion2Sharp =
      (∀ p : ℝ, 0 < p → p < 1 → absAmen p p 2 = (4 / (4 + 2 ^ p * (2 ^ p - 2))) ^ (1 / p)) := by
  rfl

@[simp]
theorem openQuestion2Sharp_iff :
    OpenQuestion2Sharp ↔
      ∀ p : ℝ, 0 < p → p < 1 → absAmen p p 2 = (4 / (4 + 2 ^ p * (2 ^ p - 2))) ^ (1 / p) := by
  exact Iff.rfl

/-- Section 4 Question 3 (`pNorm_arxiv.tex` L807): whether `1 < absAmen p 1 2` for every
`p ∈ (0, 1)`. -/
def OpenQuestion3 : Prop := ∀ p : ℝ, 0 < p → p < 1 → 1 < absAmen p 1 2

theorem openQuestion3_def :
    OpenQuestion3 = (∀ p : ℝ, 0 < p → p < 1 → 1 < absAmen p 1 2) := by rfl

@[simp]
theorem openQuestion3_iff :
    OpenQuestion3 ↔ ∀ p : ℝ, 0 < p → p < 1 → 1 < absAmen p 1 2 := by exact Iff.rfl

end OpenQuestions

end Papers.arxiv_2311_02920
