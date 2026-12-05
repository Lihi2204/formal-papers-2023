module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Reset
   thresholds of transformation monoids", arXiv:2309.08321, https://arxiv.org/abs/2309.08321,
   DOI: https://doi.org/10.1007/s10559-024-00660-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08321.Defs

import Mathlib.Tactic.Linarith

/-!
# Synchronizing and Directable Transformation Monoids

Formalization of Proposition 1, Lemma 2, and Lemma 3 of Rystsov and Szykuła,
*Reset thresholds of transformation monoids* (`arXiv:2309.08321`).

## Main results

- `isSynchronizing_iff_forall_pair_merge` (Proposition 1): a finite transformation monoid `M` on a
  nonempty state set `S` is synchronizing iff every pair of states can be merged by some `f ∈ M`.
- `isDirectable_iff_isSynchronizing_and_isTransitive` (Lemma 2): a finite transformation monoid `M`
  is directable iff it is synchronizing and transitive.
- `resetThreshold_le_augmentThreshold_mul` (Lemma 3): for a directable monoidal semiautomaton
  `A = (S, X)` on `n` states, `rt(A) ≤ at(A) * (n - 2) + 1`.
-/

public section

namespace Papers.arxiv_2309_08321

universe u

private theorem exists_two_mem_of_one_lt_ncard {α : Type u} [Finite α] {s : Set α}
    (hs : 1 < s.ncard) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  have hne : s.Nonempty := (Set.ncard_pos (Set.toFinite s)).mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have hdiff : 0 < (s \ {a}).ncard := by
    have h := Set.ncard_sdiff_singleton_add_one ha (Set.toFinite s)
    omega
  obtain ⟨b, hb, hba⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff
  exact ⟨a, ha, b, hb, Ne.symm hba⟩

/-- Proposition 1: a transformation monoid `M` on a finite nonempty state set `S` is synchronizing
if and only if for every pair of states `s, t ∈ S` there exists `f ∈ M` such that
`(s)f = (t)f`. -/
theorem isSynchronizing_iff_forall_pair_merge {S : Type u} [Finite S] [Nonempty S]
    (M : Submonoid (Transform S)) :
    IsSynchronizing M ↔ ∀ s t : S, ∃ f ∈ M, eval f s = eval f t := by
  constructor
  · intro hsync s t
    obtain ⟨c, hcM, hc⟩ := isSynchronizing_iff.mp hsync
    obtain ⟨c₀, hc₀⟩ := isConstant_iff.mp hc
    exact ⟨c, hcM, by rw [hc₀ s, hc₀ t]⟩
  · intro hmerge
    have hstep : ∀ k : ℕ, ∀ f ∈ M, rank f = k → 1 ≤ k → IsSynchronizing M := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro f hfM hrank hpos
        by_cases hk1 : k = 1
        · exact isSynchronizing_iff.mpr
            ⟨f, hfM, isConstant_iff_rank_eq_one.mpr (hrank.trans hk1)⟩
        · have hk2 : 1 < (imageSet f).ncard := by
            rw [← rank_eq_ncard_imageSet, hrank]
            omega
          obtain ⟨a, ha, b, hb, hab⟩ := exists_two_mem_of_one_lt_ncard hk2
          obtain ⟨g, hgM, hgab⟩ := hmerge a b
          have hsub : eval g '' imageSet f ⊆ eval g '' (imageSet f \ {b}) := by
            rintro y ⟨x, hx, rfl⟩
            by_cases hxb : x = b
            · subst hxb
              exact ⟨a, ⟨ha, hab⟩, hgab⟩
            · exact ⟨x, ⟨hx, hxb⟩, rfl⟩
          have hlt : rank (f * g) < k := by
            have h1 : (eval g '' imageSet f).ncard ≤ (eval g '' (imageSet f \ {b})).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
            have h2 : (eval g '' (imageSet f \ {b})).ncard ≤ (imageSet f \ {b}).ncard :=
              Set.ncard_image_le (Set.toFinite _)
            have h3 : (imageSet f \ {b}).ncard < (imageSet f).ncard :=
              Set.ncard_sdiff_singleton_lt_of_mem hb (Set.toFinite _)
            rw [rank_eq_ncard_imageSet, imageSet_mul]
            rw [rank_eq_ncard_imageSet] at hrank
            omega
          have hpos' : 1 ≤ rank (f * g) := Nat.succ_le_of_lt (rank_pos (f * g))
          exact ih (rank (f * g)) hlt (f * g) (M.mul_mem hfM hgM) rfl hpos'
    exact hstep (rank (1 : Transform S)) 1 M.one_mem rfl (Nat.succ_le_of_lt (rank_pos 1))

private theorem exists_preimage_eq_univ_of_isDirectable {S : Type u} [Finite S]
    {M : Submonoid (Transform S)} (hdir : IsDirectable M) :
    ∀ k : ℕ, ∀ T : Set S, T.Nonempty → Nat.card S - T.ncard = k →
      ∃ f ∈ M, eval f ⁻¹' T = Set.univ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hTne hk
    by_cases hTuniv : T = Set.univ
    · refine ⟨1, M.one_mem, ?_⟩
      simp only [hTuniv, Set.preimage_univ]
    · obtain ⟨g, hgM, haug⟩ := (isDirectable_iff.mp hdir) T hTne hTuniv
      rw [augments_iff] at haug
      have hcard_le : (eval g ⁻¹' T).ncard ≤ Nat.card S := Set.ncard_le_card _
      have hT_lt : T.ncard < Nat.card S := by
        have h := Set.ncard_le_card T
        have hne_card : T.ncard ≠ Nat.card S := by
          intro heq
          apply hTuniv
          exact Set.eq_of_subset_of_ncard_le (Set.subset_univ T)
            (by rw [Set.ncard_univ, heq]) (Set.toFinite _)
        omega
      have hlt : Nat.card S - (eval g ⁻¹' T).ncard < k := by omega
      have hpre_ne : (eval g ⁻¹' T).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hpos : 0 < T.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hTne
        omega
      obtain ⟨h, hhM, hh_univ⟩ := ih _ hlt (eval g ⁻¹' T) hpre_ne rfl
      refine ⟨h * g, M.mul_mem hhM hgM, ?_⟩
      rwa [preimage_mul]

/-- Lemma 2: a transformation monoid `M` on a finite nonempty state set `S` is directable
if and only if `M` is synchronizing and transitive. -/
theorem isDirectable_iff_isSynchronizing_and_isTransitive {S : Type u} [Finite S] [Nonempty S]
    (M : Submonoid (Transform S)) :
    IsDirectable M ↔ IsSynchronizing M ∧ IsTransitive M := by
  constructor
  · intro hdir
    have hconst_at : ∀ s₁ : S, ∃ c ∈ M, ∀ s : S, eval c s = s₁ := by
      intro s₁
      obtain ⟨c, hcM, hc_univ⟩ := exists_preimage_eq_univ_of_isDirectable hdir
        (Nat.card S - ({s₁} : Set S).ncard) {s₁} (Set.singleton_nonempty s₁) rfl
      refine ⟨c, hcM, fun s ↦ ?_⟩
      have hs : s ∈ eval c ⁻¹' ({s₁} : Set S) := by
        rw [hc_univ]
        trivial
      exact hs
    obtain ⟨s₀⟩ := ‹Nonempty S›
    obtain ⟨c, hcM, hc⟩ := hconst_at s₀
    refine ⟨isSynchronizing_iff.mpr ⟨c, hcM, isConstant_iff.mpr ⟨s₀, hc⟩⟩,
      isTransitive_iff.mpr fun s t ↦ ?_⟩
    obtain ⟨ct, hctM, hct⟩ := hconst_at t
    exact ⟨ct, hctM, hct s⟩
  · rintro ⟨hsync, htrans⟩
    rw [isDirectable_iff]
    intro T ⟨t, htT⟩ hTuniv
    obtain ⟨c₁, hc₁M, hc₁⟩ := isSynchronizing_iff.mp hsync
    obtain ⟨s₁, hs₁⟩ := isConstant_iff.mp hc₁
    obtain ⟨f, hfM, hf⟩ := (isTransitive_iff.mp htrans) s₁ t
    refine ⟨c₁ * f, M.mul_mem hc₁M hfM, ?_⟩
    have hpre : eval (c₁ * f) ⁻¹' T = Set.univ := by
      ext s
      simp only [Set.mem_preimage, eval_mul, hs₁, hf, Set.mem_univ, iff_true]
      exact htT
    rw [augments_iff, hpre, Set.ncard_univ]
    have hle := Set.ncard_le_card T
    have hne : T.ncard ≠ Nat.card S := by
      intro heq
      apply hTuniv
      exact Set.eq_of_subset_of_ncard_le (Set.subset_univ T)
        (by rw [Set.ncard_univ, heq]) (Set.toFinite _)
    omega

private theorem exists_preimage_eq_univ_wordLength_le {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} (hdir : A.IsDirectable) :
    ∀ k : ℕ, ∀ T : Set S, T.Nonempty → Nat.card S - T.ncard = k →
      ∃ g ∈ A.transitionMonoid, eval g ⁻¹' T = Set.univ ∧
        wordLength A.generators g ≤ augmentThreshold A * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hTne hk
    by_cases hTuniv : T = Set.univ
    · refine ⟨1, A.transitionMonoid.one_mem, ?_, ?_⟩
      · simp only [hTuniv, Set.preimage_univ]
      · simp only [wordLength_one, Nat.zero_le]
    · obtain ⟨h, hhM, haug, hhlen⟩ := exists_augments_wordLength_eq hdir hTne hTuniv
      rw [augments_iff] at haug
      have hcard_le : (eval h ⁻¹' T).ncard ≤ Nat.card S := Set.ncard_le_card _
      have hT_lt : T.ncard < Nat.card S := by
        have hle := Set.ncard_le_card T
        have hne : T.ncard ≠ Nat.card S := by
          intro heq
          apply hTuniv
          exact Set.eq_of_subset_of_ncard_le (Set.subset_univ T)
            (by rw [Set.ncard_univ, heq]) (Set.toFinite _)
        omega
      have hlt : Nat.card S - (eval h ⁻¹' T).ncard < k := by omega
      have hpre_ne : (eval h ⁻¹' T).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hpos : 0 < T.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hTne
        omega
      obtain ⟨g', hg'M, hg'univ, hg'len⟩ := ih _ hlt (eval h ⁻¹' T) hpre_ne rfl
      refine ⟨g' * h, A.transitionMonoid.mul_mem hg'M hhM, ?_, ?_⟩
      · rwa [preimage_mul]
      · have hle_at : wordLength A.generators h ≤ augmentThreshold A := by
          rw [hhlen]
          exact augmentThresholdSet_le_augmentThreshold hTne hTuniv
        have hle_mul : wordLength A.generators (g' * h) ≤
            wordLength A.generators g' + wordLength A.generators h :=
          wordLength_mul_le hg'M hhM
        have hstep : Nat.card S - (eval h ⁻¹' T).ncard + 1 ≤ k := by omega
        calc
          wordLength A.generators (g' * h)
              ≤ wordLength A.generators g' + wordLength A.generators h := hle_mul
          _ ≤ augmentThreshold A * (Nat.card S - (eval h ⁻¹' T).ncard) + augmentThreshold A :=
              Nat.add_le_add hg'len hle_at
          _ = augmentThreshold A * (Nat.card S - (eval h ⁻¹' T).ncard + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
          _ ≤ augmentThreshold A * k := Nat.mul_le_mul_left _ hstep

/-- Lemma 3: for a directable monoidal semiautomaton `A = (S, X)` on a finite nonempty state set
`S` with `n = |S|` states, `rt(A) ≤ at(A) * (n - 2) + 1`. -/
theorem resetThreshold_le_augmentThreshold_mul {S : Type u} [Finite S] [Nonempty S]
    {A : MonoidalAutomaton S} (hdir : A.IsDirectable) :
    resetThreshold A ≤ augmentThreshold A * (Nat.card S - 2) + 1 := by
  by_cases hcard : Nat.card S ≤ 1
  · obtain ⟨s₀⟩ := ‹Nonempty S›
    have hconst : IsConstant (1 : Transform S) := by
      rw [isConstant_iff]
      refine ⟨s₀, fun s ↦ ?_⟩
      rw [eval_one]
      by_contra hne
      have h2 := Set.ncard_le_ncard (s := ({s, s₀} : Set S)) (t := Set.univ)
        (Set.subset_univ _) (Set.toFinite _)
      rw [Set.ncard_pair hne, Set.ncard_univ] at h2
      omega
    have hle := resetThreshold_le A.transitionMonoid.one_mem hconst
    rw [wordLength_one] at hle
    omega
  · have hsync : IsSynchronizing A.transitionMonoid :=
      ((isDirectable_iff_isSynchronizing_and_isTransitive A.transitionMonoid).mp
        (MonoidalAutomaton.isDirectable_iff.mp hdir)).1
    obtain ⟨c₀, hc₀M, hc₀_const⟩ := isSynchronizing_iff.mp hsync
    have hc₀_sing : IsSingular c₀ := by
      rw [isSingular_iff_rank_lt_card, isConstant_iff_rank_eq_one.mp hc₀_const]
      omega
    have hex_sing : ∃ f₁ ∈ A.generators, IsSingular f₁ := by
      by_contra hno
      push Not at hno
      have hall_perm : ∀ f ∈ A.transitionMonoid, IsPermutation f := by
        intro f hf
        refine Submonoid.closure_induction ?_ isPermutation_one
          (fun _ _ _ _ hx hy ↦ isPermutation_mul hx hy) hf
        intro x hx
        by_contra hns
        exact hno x hx (isSingular_iff.mpr hns)
      exact (isSingular_iff.mp hc₀_sing) (hall_perm c₀ hc₀M)
    obtain ⟨f₁, hf₁X, hf₁_sing⟩ := hex_sing
    obtain ⟨u, v, huv, hfu⟩ := isSingular_iff_exists_merge.mp hf₁_sing
    set s₁ : S := eval f₁ u
    set T₁ : Set S := eval f₁ ⁻¹' ({s₁} : Set S)
    have hT₁_ne : T₁.Nonempty := ⟨u, rfl⟩
    have hT₁_ge2 : 2 ≤ T₁.ncard := by
      have hpair : ({u, v} : Set S) ⊆ T₁ := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact rfl
        · exact hfu.symm
      have hle := Set.ncard_le_ncard hpair (Set.toFinite _)
      rwa [Set.ncard_pair huv] at hle
    obtain ⟨g, hgM, hguniv, hglen⟩ := exists_preimage_eq_univ_wordLength_le hdir
      (Nat.card S - T₁.ncard) T₁ hT₁_ne rfl
    have hf₁M : f₁ ∈ A.transitionMonoid := Submonoid.subset_closure hf₁X
    have hgf₁_const : IsConstant (g * f₁) := by
      rw [isConstant_iff]
      refine ⟨s₁, fun s ↦ ?_⟩
      have hs : s ∈ eval g ⁻¹' T₁ := by
        rw [hguniv]
        trivial
      simpa only [T₁, Set.mem_preimage, Set.mem_singleton_iff, eval_mul] using hs
    have hle_rt : resetThreshold A ≤ wordLength A.generators (g * f₁) :=
      resetThreshold_le (A.transitionMonoid.mul_mem hgM hf₁M) hgf₁_const
    have hle_mul : wordLength A.generators (g * f₁) ≤
        wordLength A.generators g + wordLength A.generators f₁ :=
      wordLength_mul_le hgM hf₁M
    have hle_f₁ : wordLength A.generators f₁ ≤ 1 := wordLength_le_one_of_mem hf₁X
    have hsub_le : Nat.card S - T₁.ncard ≤ Nat.card S - 2 := by omega
    calc
      resetThreshold A ≤ wordLength A.generators (g * f₁) := hle_rt
      _ ≤ wordLength A.generators g + wordLength A.generators f₁ := hle_mul
      _ ≤ augmentThreshold A * (Nat.card S - T₁.ncard) + 1 := Nat.add_le_add hglen hle_f₁
      _ ≤ augmentThreshold A * (Nat.card S - 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hsub_le) 1

end Papers.arxiv_2309_08321
