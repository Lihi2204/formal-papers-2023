module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior: A Universal
   Solution", arXiv:2304.11623 (v1), https://arxiv.org/abs/2304.11623. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11623.StrategyAElevation

/-!
# Strategy A Service Multiplicity and Subpacket Counting

Formalization of the Strategy A coded caching (CC) service-multiplicity and uncached
mini-file delivery counting proofs from `arXiv:2304.11623v1`, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_11623.strategyAActiveTriples`: finset of active Strategy A transmission
  triples `(r, c, M)` with `δ_r ≠ 0`, `c < φ_r`, and `M ∈ strategyATailProfiles Q r`.
- `Papers.arxiv_2304_11623.strategyA_user_service_count`: every CC user is served in exact
  `β * (P - 1).choose (Q - 1)` active Strategy A triples.
- `Papers.arxiv_2304_11623.strategyA_uncached_minifile_count`: every CC user and uncached
  mini-file pair is served together in exact `β * (P - t - 1).choose (Q - t - 1)` active triples.
- `Papers.arxiv_2304_11623.strategyA_subpackets_received_eq`: binomial counting identity
  equating per-user delivered subpackets to
  `(P - 1).choose t * (β * (P - t - 1).choose (Q - t - 1))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- Theorem `\label{thm: DoF}` (Strategy A) and Appendix `\label{subsection: proof A}`:
  `strategyAActiveTriples`, `strategyA_user_service_count`, `strategyA_uncached_minifile_count`,
  `strategyA_subpackets_received_eq`.
-/

namespace Papers.arxiv_2304_11623

public section

section StrategyAServiceCounting

/-- Finset of all active Strategy A transmission triples `(r, c, M)` where `r : Fin (P - Q + 1)`
has `δ_r ≠ 0`, `c < φ_r`, and `M ∈ strategyATailProfiles Q r`. -/
def strategyAActiveTriples {P : ℕ} (beta etaHat Q : ℕ) (eta : Fin P → ℕ)
    (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    Finset (Fin (P - Q + 1) × ℕ × Finset (Fin P)) :=
  (Finset.univ.filter (fun r : Fin (P - Q + 1) ↦
      delta etaHat eta ⟨r.1, by omega⟩ ≠ 0)).biUnion
    (fun r ↦
      (Finset.range (phiA beta etaHat eta ⟨r.1, by omega⟩) ×ˢ
        strategyATailProfiles Q ⟨r.1, by omega⟩).image (fun p ↦ (r, p.1, p.2)))

theorem strategyAActiveTriples_def {P : ℕ} (beta etaHat Q : ℕ) (eta : Fin P → ℕ)
    (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    strategyAActiveTriples beta etaHat Q eta hQ hQP =
      (Finset.univ.filter (fun r : Fin (P - Q + 1) ↦
          delta etaHat eta ⟨r.1, by omega⟩ ≠ 0)).biUnion
        (fun r ↦
          (Finset.range (phiA beta etaHat eta ⟨r.1, by omega⟩) ×ˢ
            strategyATailProfiles Q ⟨r.1, by omega⟩).image (fun p ↦ (r, p.1, p.2))) := by
  rfl

@[simp]
theorem mem_strategyAActiveTriples_iff {P : ℕ} (beta etaHat Q : ℕ) (eta : Fin P → ℕ)
    (hQ : 1 ≤ Q) (hQP : Q ≤ P) (x : Fin (P - Q + 1) × ℕ × Finset (Fin P)) :
    x ∈ strategyAActiveTriples beta etaHat Q eta hQ hQP ↔
      delta etaHat eta ⟨x.1.1, by omega⟩ ≠ 0 ∧
        x.2.1 < phiA beta etaHat eta ⟨x.1.1, by omega⟩ ∧
        x.2.2 ∈ strategyATailProfiles Q ⟨x.1.1, by omega⟩ := by
  simp only [strategyAActiveTriples_def, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, ⟨c, M⟩, ⟨hc, hM⟩, hEq⟩
    cases x with
    | mk rx xm =>
      cases xm with
      | mk cx Mx =>
        have hrEq : r = rx := congrArg Prod.fst hEq
        have hcEq : c = cx := congrArg (fun t ↦ t.2.1) hEq
        have hMEq : M = Mx := congrArg (fun t ↦ t.2.2) hEq
        subst hrEq hcEq hMEq
        exact ⟨hr, hc, hM⟩
  · rintro ⟨hr, hc, hM⟩
    exact ⟨x.1, hr, (x.2.1, x.2.2), ⟨hc, hM⟩, by cases x; rfl⟩

/-- Every CC user `u ∈ ccUserSet etaHat eta` is served in exact `β * (P - 1).choose (Q - 1)`
active Strategy A transmission triples `(r, c, M)`. -/
theorem strategyA_user_service_count {P : ℕ} (beta etaHat Q : ℕ) {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (hQ : 1 ≤ Q) (hQP : Q ≤ P)
    {u : User eta} (hu : u ∈ ccUserSet etaHat eta) :
    ((strategyAActiveTriples beta etaHat Q eta hQ hQP).filter (fun x ↦
        u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2)).card =
      beta * (P - 1).choose (Q - 1) := by
  have hu_prof : u ∈ ccProfileUsers etaHat eta u.1 :=
    (mem_ccProfileUsers_iff etaHat eta u.1 u).mpr
      ⟨rfl, (mem_ccUserSet_iff etaHat eta u).mp hu⟩
  have hdu_pos : 0 < delta etaHat eta u.1 := by
    have := (mem_ccUserSet_iff etaHat eta u).mp hu
    omega
  let fiber : Fin (P - Q + 1) → Finset (Fin (P - Q + 1) × ℕ × Finset (Fin P)) := fun r ↦
    ((Finset.univ.filter (fun c : Fin (phiA beta etaHat eta ⟨r.1, by omega⟩) ↦
        u ∈ strategyASlot' beta etaHat eta u.1 c.1)) ×ˢ
      ((strategyATailProfiles Q ⟨r.1, by omega⟩).filter
        (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨r.1, by omega⟩ M))).image
      (fun p ↦ (r, p.1.1, p.2))
  have hfilt_eq :
      (strategyAActiveTriples beta etaHat Q eta hQ hQP).filter (fun x ↦
          u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2) =
        (Finset.univ : Finset (Fin (P - Q + 1))).biUnion fiber := by
    ext x
    simp only [Finset.mem_filter, mem_strategyAActiveTriples_iff, mem_strategyAServedUsers_iff,
      Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_image,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨_, hc, hM⟩, hu_grp, hu_slot⟩
      exact ⟨x.1, (⟨x.2.1, hc⟩, x.2.2),
        ⟨⟨hu_slot, hM, hu_grp⟩, by cases x; rfl⟩⟩
    · rintro ⟨r, ⟨c, M⟩, ⟨⟨hc_slot, hM, hu_grp⟩, hEq⟩⟩
      cases x with
      | mk rx xm =>
        cases xm with
        | mk cx Mx =>
          have hrEq : r = rx := congrArg Prod.fst hEq
          have hcEq : c.1 = cx := congrArg (fun t ↦ t.2.1) hEq
          have hMEq : M = Mx := congrArg (fun t ↦ t.2.2) hEq
          subst hrEq hcEq hMEq
          have hru : (⟨r.1, by omega⟩ : Fin P) ≤ u.1 :=
            le_of_mem_strategyAProfileGroup hM hu_grp
          have hdelta_le : delta etaHat eta u.1 ≤ delta etaHat eta ⟨r.1, by omega⟩ :=
            antitone_delta etaHat hAnt hru
          have hdr_ne : delta etaHat eta ⟨r.1, by omega⟩ ≠ 0 :=
            Nat.ne_of_gt (lt_of_lt_of_le hdu_pos hdelta_le)
          exact ⟨⟨hdr_ne, c.2, hM⟩, hu_grp, hc_slot⟩
  have hdisj :
      ((Finset.univ : Finset (Fin (P - Q + 1))) : Set (Fin (P - Q + 1))).PairwiseDisjoint
        fiber := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [fiber, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, hEq⟩
    exact hne (congrArg Prod.fst hEq).symm
  have hcard_fiber :
      ∀ r : Fin (P - Q + 1),
        (fiber r).card =
          if r.1 ≤ u.1.1 then
            beta * ((strategyATailProfiles Q ⟨r.1, by omega⟩).filter
              (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨r.1, by omega⟩ M)).card
          else 0 := by
    intro r
    by_cases hru : r.1 ≤ u.1.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hru h)]
      have hinj :
          Function.Injective (fun p : Fin (phiA beta etaHat eta ⟨r.1, by omega⟩) ×
              Finset (Fin P) ↦ (r, p.1.1, p.2)) := by
        intro p₁ p₂ hEq
        exact Prod.ext (Fin.ext (congrArg (fun t ↦ t.2.1) hEq))
          (congrArg (fun t ↦ t.2.2) hEq)
      dsimp only [fiber]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product]
      have hphi_le : phiA beta etaHat eta u.1 ≤ phiA beta etaHat eta ⟨r.1, by omega⟩ :=
        antitone_phiA beta etaHat hAnt hru
      rw [strategyASlot'_user_count beta etaHat eta u.1 hphi_le hu_prof]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hru)]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [fiber, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hx
      rcases hx with ⟨⟨c, M⟩, ⟨_, hM, hu_grp⟩, rfl⟩
      have hle := le_of_mem_strategyAProfileGroup hM hu_grp
      exact hru hle
  have hcard_M_eq :
      ∀ r : Fin (P - Q + 1), r.1 = u.1.1 →
        ((strategyATailProfiles Q ⟨r.1, by omega⟩).filter
          (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨r.1, by omega⟩ M)).card =
          (P - u.1.1 - 1).choose (Q - 1) := by
    intro r hr_eq
    have hrP : (⟨r.1, by omega⟩ : Fin P) = u.1 := Fin.ext hr_eq
    have hfiltM :
        (strategyATailProfiles Q ⟨r.1, by omega⟩).filter
            (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨r.1, by omega⟩ M) =
          strategyATailProfiles Q u.1 := by
      ext M
      rw [hrP]
      simp
    rw [hfiltM, card_strategyATailProfiles]
  have hcard_M_lt :
      ∀ r : Fin (P - Q + 1), r.1 < u.1.1 →
        ((strategyATailProfiles Q ⟨r.1, by omega⟩).filter
          (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨r.1, by omega⟩ M)).card =
          if 2 ≤ Q then (P - r.1 - 2).choose (Q - 2) else 0 := by
    intro r hr_lt
    let rP : Fin P := ⟨r.1, by omega⟩
    have hru_ne : u.1 ≠ rP := Fin.ne_of_gt hr_lt
    have hfiltM :
        (strategyATailProfiles Q rP).filter (fun M ↦ u.1 ∈ strategyAProfileGroup rP M) =
          ((tailProfiles rP).powersetCard (Q - 1)).filter (fun M ↦ u.1 ∈ M) := by
      ext M
      simp [strategyATailProfiles_def, mem_strategyAProfileGroup_iff, hru_ne]
    rw [hfiltM]
    by_cases hQ2 : 2 ≤ Q
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hQ2 h)]
      let f : Finset (Fin P) → Finset (Fin P) := fun M ↦ M.erase u.1
      have himg :
          (((tailProfiles rP).powersetCard (Q - 1)).filter (fun M ↦ u.1 ∈ M)).image f =
            ((tailProfiles rP).erase u.1).powersetCard (Q - 2) := by
        ext S
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard, f]
        constructor
        · rintro ⟨M, ⟨⟨hsub, hcard⟩, huM⟩, rfl⟩
          refine ⟨Finset.erase_subset_erase u.1 hsub, ?_⟩
          rw [Finset.card_erase_of_mem huM, hcard]
          omega
        · rintro ⟨hsub, hcard⟩
          have huS : u.1 ∉ S := fun huS ↦ (Finset.notMem_erase u.1 _) (hsub huS)
          refine ⟨insert u.1 S,
            ⟨⟨?_, ?_⟩, Finset.mem_insert_self u.1 S⟩, Finset.erase_insert huS⟩
          · rw [Finset.insert_subset_iff]
            refine ⟨(mem_tailProfiles_iff rP u.1).mpr hr_lt,
              Finset.Subset.trans hsub (Finset.erase_subset _ _)⟩
          · rw [Finset.card_insert_of_notMem huS, hcard]
            omega
      have hinj :
          Set.InjOn f (((tailProfiles rP).powersetCard (Q - 1)).filter (fun M ↦ u.1 ∈ M)) := by
        intro M₁ hM₁ M₂ hM₂ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hM₁ hM₂
        dsimp only [f] at hEq
        calc M₁ = insert u.1 (M₁.erase u.1) := (Finset.insert_erase hM₁.2).symm
          _ = insert u.1 (M₂.erase u.1) := by rw [hEq]
          _ = M₂ := Finset.insert_erase hM₂.2
      rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard,
        Finset.card_erase_of_mem ((mem_tailProfiles_iff rP u.1).mpr hr_lt), card_tailProfiles]
      have hsub2 : P - rP.1 - 1 - 1 = P - r.1 - 2 := by
        dsimp only [rP]
        omega
      rw [hsub2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hQ2)]
      have hQ1 : Q = 1 := by omega
      subst hQ1
      simp [Finset.filter_eq_empty_iff]
  rw [hfilt_eq, Finset.card_biUnion
    (fun r₁ _ r₂ _ ↦ hdisj (Finset.mem_coe.mpr (Finset.mem_univ r₁))
      (Finset.mem_coe.mpr (Finset.mem_univ r₂)))]
  simp_rw [hcard_fiber]
  rcases Nat.eq_or_lt_of_le hQ with rfl | hQ2
  · have hfilt1 :
        ∑ r : Fin (P - 1 + 1),
          (if r.1 ≤ u.1.1 then
            beta * ((strategyATailProfiles 1 ⟨r.1, by omega⟩).filter
              (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨r.1, by omega⟩ M)).card
          else 0) =
          beta * ((strategyATailProfiles 1 ⟨u.1.1, by omega⟩).filter
            (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨u.1.1, by omega⟩ M)).card := by
      let r₀ : Fin (P - 1 + 1) := ⟨u.1.1, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · simp [r₀]
      · intro r _ hne
        by_cases hle : r.1 ≤ u.1.1
        · have hlt : r.1 < u.1.1 := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hcard_M_lt r hlt,
            ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hfilt1, hcard_M_eq ⟨u.1.1, by omega⟩ rfl]
    simp
  · have hsum_range :
        (∑ r : Fin (P - Q + 1),
          (if r.1 ≤ u.1.1 then
            beta * ((strategyATailProfiles Q ⟨r.1, by omega⟩).filter
              (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨r.1, by omega⟩ M)).card
          else 0)) =
          beta * ((P - u.1.1 - 1).choose (Q - 1) +
            ∑ r ∈ Finset.range u.1.1, (P - r - 2).choose (Q - 2)) := by
      have hsplit :
          ∀ r : Fin (P - Q + 1),
            (if r.1 ≤ u.1.1 then
              beta * ((strategyATailProfiles Q ⟨r.1, by omega⟩).filter
                (fun M ↦ u.1 ∈ strategyAProfileGroup ⟨r.1, by omega⟩ M)).card
            else 0) =
            (if r.1 = u.1.1 then beta * (P - u.1.1 - 1).choose (Q - 1) else 0) +
              (if r.1 < u.1.1 then beta * (P - r.1 - 2).choose (Q - 2) else 0) := by
        intro r
        rcases lt_trichotomy r.1 u.1.1 with hlt | heq | hgt
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hlt) h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hlt)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), zero_add,
            hcard_M_lt r hlt, ite_eq_left_iff.mpr (fun h ↦ by omega)]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_eq heq) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
            ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero, hcard_M_eq r heq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hterm1 :
          (∑ r : Fin (P - Q + 1),
            if r.1 = u.1.1 then beta * (P - u.1.1 - 1).choose (Q - 1) else 0) =
            beta * (P - u.1.1 - 1).choose (Q - 1) := by
        by_cases huPQ : u.1.1 < P - Q + 1
        · let r₀ : Fin (P - Q + 1) := ⟨u.1.1, huPQ⟩
          rw [Finset.sum_eq_single r₀]
          · simp [r₀]
          · intro r _ hne
            have : r.1 ≠ u.1.1 := fun h ↦ hne (Fin.ext h)
            simp [this]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        · have hzero : (P - u.1.1 - 1).choose (Q - 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          rw [hzero, mul_zero]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have : r.1 ≠ u.1.1 := by omega
          simp [this]
      have hterm2 :
          (∑ r : Fin (P - Q + 1),
            if r.1 < u.1.1 then beta * (P - r.1 - 2).choose (Q - 2) else 0) =
            ∑ r ∈ Finset.range u.1.1, beta * (P - r - 2).choose (Q - 2) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun r ↦ if r < u.1.1 then beta * (P - r - 2).choose (Q - 2) else 0)]
        by_cases huPQ : u.1.1 ≤ P - Q + 1
        · have hsub : Finset.range (P - Q + 1) =
              Finset.range u.1.1 ∪ Finset.Ico u.1.1 (P - Q + 1) := by
            ext k
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [hsub, Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro k hk₁ hk₂
            rw [Finset.mem_range] at hk₁
            rw [Finset.mem_Ico] at hk₂
            omega)]
          have hleft :
              (∑ r ∈ Finset.range u.1.1,
                if r < u.1.1 then beta * (P - r - 2).choose (Q - 2) else 0) =
                ∑ r ∈ Finset.range u.1.1, beta * (P - r - 2).choose (Q - 2) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hr) h)]
          have hright :
              (∑ r ∈ Finset.Ico u.1.1 (P - Q + 1),
                if r < u.1.1 then beta * (P - r - 2).choose (Q - 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            rw [ite_eq_right_iff.mpr
              (fun h ↦ absurd h (not_lt_of_ge (Finset.mem_Ico.mp hr).1))]
          rw [hleft, hright, add_zero]
        · have hPQlt : P - Q + 1 < u.1.1 := lt_of_not_ge huPQ
          have hsub : Finset.range u.1.1 =
              Finset.range (P - Q + 1) ∪ Finset.Ico (P - Q + 1) u.1.1 := by
            ext k
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [hsub, Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro k hk₁ hk₂
            rw [Finset.mem_range] at hk₁
            rw [Finset.mem_Ico] at hk₂
            omega)]
          have hleft :
              (∑ r ∈ Finset.range (P - Q + 1),
                if r < u.1.1 then beta * (P - r - 2).choose (Q - 2) else 0) =
                ∑ r ∈ Finset.range (P - Q + 1), beta * (P - r - 2).choose (Q - 2) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [ite_eq_left_iff.mpr
              (fun h ↦ absurd (lt_trans (Finset.mem_range.mp hr) hPQlt) h)]
          have hright :
              (∑ r ∈ Finset.Ico (P - Q + 1) u.1.1,
                beta * (P - r - 2).choose (Q - 2)) = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hge := (Finset.mem_Ico.mp hr).1
            rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
          rw [hleft, hright, add_zero]
      rw [hterm1, hterm2, ← Finset.mul_sum, mul_add]
    rw [hsum_range, choose_sub_add_sum_choose hQ2 u.1]

/-- Every CC user `u ∈ ccUserSet etaHat eta` and every uncached mini-file
`Λ ∈ miniFiles P t \ cacheSet t u.1` are served together in exact
`β * (P - t - 1).choose (Q - t - 1)` active Strategy A triples `(r, c, M)`. -/
theorem strategyA_uncached_minifile_count {P : ℕ} (beta etaHat t Q : ℕ) {eta : Fin P → ℕ}
    (hAnt : Antitone eta) (htQ : t + 1 ≤ Q) (hQP : Q ≤ P)
    {u : User eta} (hu : u ∈ ccUserSet etaHat eta)
    {Λ : Finset (Fin P)} (hΛ : Λ ∈ miniFiles P t \ cacheSet t u.1) :
    ((strategyAActiveTriples beta etaHat Q eta (by omega) hQP).filter (fun x ↦
        u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2 ∧
        Λ ∈ ((strategyAProfileGroup ⟨x.1.1, by omega⟩ x.2.2).erase u.1).powersetCard t)).card =
      beta * (P - t - 1).choose (Q - t - 1) := by
  have hQ : 1 ≤ Q := by omega
  have hu_prof : u ∈ ccProfileUsers etaHat eta u.1 :=
    (mem_ccProfileUsers_iff etaHat eta u.1 u).mpr
      ⟨rfl, (mem_ccUserSet_iff etaHat eta u).mp hu⟩
  have hdu_pos : 0 < delta etaHat eta u.1 := by
    have := (mem_ccUserSet_iff etaHat eta u).mp hu
    omega
  rw [Finset.mem_sdiff, mem_miniFiles_iff, mem_cacheSet_iff] at hΛ
  rcases hΛ with ⟨hΛ_card, hΛ_not⟩
  have hu_notin : u.1 ∉ Λ := fun hm ↦ hΛ_not ⟨hΛ_card, hm⟩
  let A : Finset (Fin P) := insert u.1 Λ
  have hA_card : A.card = t + 1 := by
    rw [Finset.card_insert_of_notMem hu_notin, hΛ_card]
  let pairSet : Finset (Fin (P - Q + 1) × Finset (Fin P)) :=
    ((Finset.univ : Finset (Fin (P - Q + 1))).biUnion (fun r ↦
        (strategyATailProfiles Q ⟨r.1, by omega⟩).image (fun M ↦ (r, M)))).filter
      (fun p ↦ A ⊆ strategyAProfileGroup ⟨p.1.1, by omega⟩ p.2)
  let Nset : Finset (Finset (Fin P)) :=
    ((Finset.univ : Finset (Fin P)).powersetCard Q).filter (fun N ↦ A ⊆ N)
  have hpair_bij : pairSet.card = Nset.card := by
    let g : Fin (P - Q + 1) × Finset (Fin P) → Finset (Fin P) :=
      fun p ↦ strategyAProfileGroup ⟨p.1.1, by omega⟩ p.2
    have hg_img : pairSet.image g = Nset := by
      ext N
      simp only [Finset.mem_image, pairSet, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Nset, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨p, ⟨⟨r, M, hM, rfl⟩, hAN⟩, rfl⟩
        exact ⟨card_strategyAProfileGroup Q hQ ⟨r.1, by omega⟩ hM, hAN⟩
      · rintro ⟨hNcard, hAN⟩
        have hmem_pow : N ∈ (Finset.univ : Finset (Fin P)).powersetCard Q :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hNcard⟩
        rw [powersetCard_eq_biUnion_min hQ hQP, Finset.mem_biUnion] at hmem_pow
        rcases hmem_pow with ⟨r, hr, hNimg⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [Finset.mem_image] at hNimg
        rcases hNimg with ⟨M, hM, hinsert⟩
        refine ⟨(⟨r.1, by omega⟩, M), ⟨⟨⟨r.1, by omega⟩, M, ?_, rfl⟩, ?_⟩, ?_⟩
        · rwa [strategyATailProfiles_def]
        · simpa [g, strategyAProfileGroup_def, hinsert] using hAN
        · simpa [g, strategyAProfileGroup_def] using hinsert
    have hg_inj : Set.InjOn g pairSet := by
      intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, pairSet, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨⟨r₁, M₁, hM₁, rfl⟩, _⟩
      rcases hp₂ with ⟨⟨r₂, M₂, hM₂, rfl⟩, _⟩
      rw [strategyATailProfiles_def] at hM₁ hM₂
      have hEq' : insert (⟨r₁.1, by omega⟩ : Fin P) M₁ = insert ⟨r₂.1, by omega⟩ M₂ := by
        simpa [g, strategyAProfileGroup_def] using hEq
      have hdisj := pairwiseDisjoint_insert_tailPowerset (P := P) (Q := Q)
      have hrP : (⟨r₁.1, by omega⟩ : Fin P) = ⟨r₂.1, by omega⟩ := by
        by_contra hne
        have hd := hdisj (Finset.mem_coe.mpr (Finset.mem_univ _))
          (Finset.mem_coe.mpr (Finset.mem_univ _)) hne
        rw [Function.onFun, Finset.disjoint_left] at hd
        have hm₁ : insert (⟨r₁.1, by omega⟩ : Fin P) M₁ ∈
            ((tailProfiles ⟨r₁.1, by omega⟩).powersetCard (Q - 1)).image
              (insert ⟨r₁.1, by omega⟩) :=
          Finset.mem_image.mpr ⟨M₁, hM₁, rfl⟩
        have hm₂ : insert (⟨r₁.1, by omega⟩ : Fin P) M₁ ∈
            ((tailProfiles ⟨r₂.1, by omega⟩).powersetCard (Q - 1)).image
              (insert ⟨r₂.1, by omega⟩) := by
          rw [hEq']
          exact Finset.mem_image.mpr ⟨M₂, hM₂, rfl⟩
        exact hd hm₁ hm₂
      have hr : r₁ = r₂ := Fin.ext (congrArg (Fin.val : Fin P → ℕ) hrP)
      subst hr
      rw [← strategyATailProfiles_def] at hM₁ hM₂
      have hnot₁ := r_notMem_of_mem_strategyATailProfiles hM₁
      have hnot₂ := r_notMem_of_mem_strategyATailProfiles hM₂
      have hM_eq : M₁ = M₂ := by
        have := congrArg (fun S ↦ Finset.erase S ⟨r₁.1, by omega⟩) hEq'
        simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using this
      rw [hM_eq]
    rw [← Finset.card_image_of_injOn hg_inj, hg_img]
  have hNset_card : Nset.card = (P - t - 1).choose (Q - t - 1) := by
    let f : Finset (Fin P) → Finset (Fin P) := fun N ↦ N \ A
    have himg : Nset.image f = (Finset.univ \ A).powersetCard (Q - t - 1) := by
      ext B
      simp only [Finset.mem_image, Nset, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, f]
      constructor
      · rintro ⟨N, ⟨hNcard, hAN⟩, rfl⟩
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ N) Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hAN, hNcard, hA_card]
        omega
      · rintro ⟨hBsub, hBcard⟩
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_right]
          intro x hx
          exact (Finset.mem_sdiff.mp (hBsub hx)).2
        refine ⟨A ∪ B, ⟨?_, Finset.subset_union_left⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hA_card, hBcard]
          omega
        · exact Finset.union_sdiff_cancel_left hdisj
    have hinj : Set.InjOn f Nset := by
      intro N₁ hN₁ N₂ hN₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
      dsimp only [f] at hEq
      calc N₁ = A ∪ (N₁ \ A) := (Finset.union_sdiff_of_subset hN₁.2).symm
        _ = A ∪ (N₂ \ A) := by rw [hEq]
        _ = N₂ := Finset.union_sdiff_of_subset hN₂.2
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin, hA_card]
    have h1 : P - (t + 1) = P - t - 1 := by omega
    rw [h1]
  let fiber : Fin (P - Q + 1) × Finset (Fin P) →
      Finset (Fin (P - Q + 1) × ℕ × Finset (Fin P)) := fun p ↦
    (Finset.univ.filter (fun c : Fin (phiA beta etaHat eta ⟨p.1.1, by omega⟩) ↦
      u ∈ strategyASlot' beta etaHat eta u.1 c.1)).image (fun c ↦ (p.1, c.1, p.2))
  have hfilt_eq :
      (strategyAActiveTriples beta etaHat Q eta (by omega) hQP).filter (fun x ↦
          u ∈ strategyAServedUsers beta etaHat eta ⟨x.1.1, by omega⟩ x.2.1 x.2.2 ∧
          Λ ∈ ((strategyAProfileGroup ⟨x.1.1, by omega⟩ x.2.2).erase u.1).powersetCard t) =
        pairSet.biUnion fiber := by
    ext x
    simp only [Finset.mem_filter, mem_strategyAActiveTriples_iff, mem_strategyAServedUsers_iff,
      Finset.mem_powersetCard, Finset.subset_erase, Finset.mem_biUnion, pairSet,
      Finset.mem_image, Finset.mem_univ, true_and, fiber]
    constructor
    · rintro ⟨⟨_, hc, hM⟩, ⟨hu_grp, hu_slot⟩, ⟨hΛ_sub, _⟩, _⟩
      have hAN : A ⊆ strategyAProfileGroup ⟨x.1.1, by omega⟩ x.2.2 := by
        rw [Finset.insert_subset_iff]
        exact ⟨hu_grp, hΛ_sub⟩
      refine ⟨(x.1, x.2.2), ⟨⟨x.1, x.2.2, hM, rfl⟩, hAN⟩, ⟨x.2.1, hc⟩,
        hu_slot, by cases x; rfl⟩
    · rintro ⟨p, ⟨⟨r, M, hM, rfl⟩, hAN⟩, c, hc_slot, rfl⟩
      rw [Finset.insert_subset_iff] at hAN
      have hru : (⟨r.1, by omega⟩ : Fin P) ≤ u.1 :=
        le_of_mem_strategyAProfileGroup hM hAN.1
      have hdelta_le : delta etaHat eta u.1 ≤ delta etaHat eta ⟨r.1, by omega⟩ :=
        antitone_delta etaHat hAnt hru
      have hdr_ne : delta etaHat eta ⟨r.1, by omega⟩ ≠ 0 :=
        Nat.ne_of_gt (lt_of_lt_of_le hdu_pos hdelta_le)
      exact ⟨⟨hdr_ne, c.2, hM⟩, ⟨hAN.1, hc_slot⟩, ⟨hAN.2, hu_notin⟩, hΛ_card⟩
  have hdisj : (pairSet : Set (Fin (P - Q + 1) × Finset (Fin P))).PairwiseDisjoint fiber := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [fiber, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨c₁, _, rfl⟩
    rcases hx₂ with ⟨c₂, _, hEq⟩
    exact hne (Prod.ext (congrArg Prod.fst hEq).symm
      (congrArg (fun t ↦ t.2.2) hEq).symm)
  have hcard_fiber :
      ∀ p ∈ pairSet, (fiber p).card = beta := by
    intro p hp
    simp only [pairSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hp
    rcases hp with ⟨⟨r, M, hM, hEq⟩, hAN⟩
    have hrEq : r = p.1 := congrArg Prod.fst hEq
    have hMEq : M = p.2 := congrArg Prod.snd hEq
    subst hrEq hMEq
    rw [Finset.insert_subset_iff] at hAN
    have hru : (⟨p.1.1, by omega⟩ : Fin P) ≤ u.1 :=
      le_of_mem_strategyAProfileGroup hM hAN.1
    have hphi_le : phiA beta etaHat eta u.1 ≤ phiA beta etaHat eta ⟨p.1.1, by omega⟩ :=
      antitone_phiA beta etaHat hAnt hru
    have hinj :
        Function.Injective (fun c : Fin (phiA beta etaHat eta ⟨p.1.1, by omega⟩) ↦
          (p.1, c.1, p.2)) := by
      intro c₁ c₂ hEq'
      ext
      exact congrArg (fun t ↦ t.2.1) hEq'
    dsimp only [fiber]
    rw [Finset.card_image_of_injective _ hinj,
      strategyASlot'_user_count beta etaHat eta u.1 hphi_le hu_prof]
  rw [hfilt_eq, Finset.card_biUnion hdisj]
  calc ∑ p ∈ pairSet, (fiber p).card
      = ∑ _p ∈ pairSet, beta := Finset.sum_congr rfl hcard_fiber
    _ = pairSet.card * beta := by simp
    _ = beta * (P - t - 1).choose (Q - t - 1) := by rw [hpair_bij, hNset_card, mul_comm]

/-- Subpacket counting identity for Strategy A:
`(P - 1).choose (Q - 1) * β * (Q - 1).choose (Q - t - 1) =`
`(P - 1).choose t * (β * (P - t - 1).choose (Q - t - 1))`. -/
theorem strategyA_subpackets_received_eq {P Q t : ℕ} (beta : ℕ) (htQ : t + 1 ≤ Q) :
    (P - 1).choose (Q - 1) * beta * (Q - 1).choose (Q - t - 1) =
      (P - 1).choose t * (beta * (P - t - 1).choose (Q - t - 1)) := by
  have hsymm : (Q - 1).choose (Q - t - 1) = (Q - 1).choose t := by
    have heq : Q - 1 - t = Q - t - 1 := by omega
    rw [← heq, Nat.choose_symm (by omega)]
  rw [hsymm]
  calc (P - 1).choose (Q - 1) * beta * (Q - 1).choose t
      = ((P - 1).choose (Q - 1) * (Q - 1).choose t) * beta := by ring
    _ = ((P - 1).choose t * (P - t - 1).choose (Q - t - 1)) * beta := by
        rw [choose_mul_choose_complement htQ]
    _ = (P - 1).choose t * (beta * (P - t - 1).choose (Q - t - 1)) := by ring

end StrategyAServiceCounting

end

end Papers.arxiv_2304_11623
