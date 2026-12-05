module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younjin Kim, Jihye Kwon, Hyang-Sook Lee,
   "On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures", arXiv:2309.07479,
   https://arxiv.org/abs/2309.07479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_07479/README.md.
-/

public import Mathlib.Data.Fintype.Quotient
public import Papers.arxiv_2309_07479.AccessStructures

/-!
# Participant Equivalence and Reduced Access Structures

Formalizes Section 3.3 and Definition 3.1 of Kim–Kwon–Lee (`arXiv:2309.07479v1`):

- Participant equivalence `EquivParticipant` (`a ~ b`), `participantSetoid`, and the quotient
  access structure `reducedAccessStructure` ($\Gamma_\sim$).
- Minimal authorized subsets, $k$-homogeneity, essentiality, and reducedness of
  `reducedAccessStructure Γ` (`isReducedAccessStructure_reducedAccessStructure`).
- Equivalence of vector space representability (`isVectorSpaceAccessStructure_reduced_iff`) and
  transfer of subset-weight invariants (`omegaSet_reducedAccessStructure_subset`,
  `mem_omegaSet_reducedAccessStructure_of_mem`, and `IsReducedAccessStructure.*`).
-/

public section

namespace Papers.arxiv_2309_07479

open Finset SecretSharing

section Reduced

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Definition 3.1: Two participants $a, b \in \mathcal{P}$ are *equivalent* with respect to `Γ`
($a \sim b$) if either $a = b$, or $a \neq b$ and:
(i) $\{a, b\} \not\subseteq M$ for all $M \in \Gamma_0$, and
(ii) for all $A \subseteq \mathcal{P} \setminus \{a, b\}$,
$A \cup \{a\} \in \Gamma_0 \iff A \cup \{b\} \in \Gamma_0$. -/
@[expose] def EquivParticipant (Γ : AccessStructure P) (a b : P) : Prop :=
  a = b ∨
    (a ≠ b ∧
      (∀ M ∈ Γ.minimalAuthorized, ¬ (a ∈ M ∧ b ∈ M)) ∧
      (∀ A : Finset P, a ∉ A → b ∉ A →
        (insert a A ∈ Γ.minimalAuthorized ↔ insert b A ∈ Γ.minimalAuthorized)))

/-- Definitional unfolding of `EquivParticipant`. -/
lemma equivParticipant_def (Γ : AccessStructure P) (a b : P) :
    EquivParticipant Γ a b =
      (a = b ∨
        (a ≠ b ∧
          (∀ M ∈ Γ.minimalAuthorized, ¬ (a ∈ M ∧ b ∈ M)) ∧
          (∀ A : Finset P, a ∉ A → b ∉ A →
            (insert a A ∈ Γ.minimalAuthorized ↔ insert b A ∈ Γ.minimalAuthorized)))) := rfl

/-- Reflexivity of `EquivParticipant`. -/
@[simp]
lemma equivParticipant_refl (Γ : AccessStructure P) (a : P) : EquivParticipant Γ a a :=
  Or.inl rfl

/-- Symmetry of `EquivParticipant`. -/
lemma equivParticipant_symm {Γ : AccessStructure P} {a b : P} (h : EquivParticipant Γ a b) :
    EquivParticipant Γ b a := by
  rcases h with rfl | ⟨hne, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hne.symm, fun M hM ⟨hb, ha⟩ ↦ h1 M hM ⟨ha, hb⟩,
      fun A hb ha ↦ (h2 A ha hb).symm⟩

/-- Transitivity of `EquivParticipant`. -/
lemma equivParticipant_trans {Γ : AccessStructure P} {a b c : P}
    (hab : EquivParticipant Γ a b) (hbc : EquivParticipant Γ b c) :
    EquivParticipant Γ a c := by
  rcases hab with rfl | ⟨hne_ab, h1_ab, h2_ab⟩
  · exact hbc
  rcases hbc with rfl | ⟨hne_bc, h1_bc, h2_bc⟩
  · exact Or.inr ⟨hne_ab, h1_ab, h2_ab⟩
  by_cases hac : a = c
  · exact Or.inl hac
  refine Or.inr ⟨hac, ?_, ?_⟩
  · intro M hM ⟨haM, hcM⟩
    have hbM : b ∉ M := fun hb ↦ h1_bc M hM ⟨hb, hcM⟩
    have hMb_in : insert b (M.erase c) ∈ Γ.minimalAuthorized :=
      (h2_bc (M.erase c) (fun hb ↦ hbM (mem_of_mem_erase hb)) (notMem_erase c M)).mpr
        (by rwa [insert_erase hcM])
    exact h1_ab (insert b (M.erase c)) hMb_in
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨hac, haM⟩), mem_insert_self b _⟩
  · intro A haA hcA
    by_cases hbA : b ∈ A
    · exact ⟨fun hins ↦ absurd (h1_ab (insert a A) hins
          ⟨mem_insert_self a A, mem_insert_of_mem hbA⟩) id,
        fun hins ↦ absurd (h1_bc (insert c A) hins
          ⟨mem_insert_of_mem hbA, mem_insert_self c A⟩) id⟩
    · exact (h2_ab A haA hbA).trans (h2_bc A hbA hcA)

/-- The `Setoid` on participants `P` induced by `EquivParticipant Γ`. -/
@[expose] def participantSetoid (Γ : AccessStructure P) : Setoid P where
  r := EquivParticipant Γ
  iseqv := ⟨equivParticipant_refl Γ, equivParticipant_symm, equivParticipant_trans⟩

private lemma insert_mem_of_swap_min {Γ : AccessStructure P} {a b : P}
    (h2 : ∀ A : Finset P, a ∉ A → b ∉ A →
      (insert a A ∈ Γ.minimalAuthorized ↔ insert b A ∈ Γ.minimalAuthorized))
    {A : Finset P} (hb : b ∉ A) (hins : insert a A ∈ Γ) :
    insert b A ∈ Γ := by
  obtain ⟨M, hMA, hM⟩ := Γ.exists_isMinimalAuthorized_subset hins
  have hM' := (Γ.mem_minimalAuthorized M).mpr hM
  by_cases haM : a ∈ M
  · have hbM : b ∉ M.erase a := fun hbM ↦ hb <|
      (mem_insert.mp (hMA (mem_of_mem_erase hbM))).resolve_left (ne_of_mem_erase hbM)
    have hMb : insert b (M.erase a) ∈ Γ.minimalAuthorized :=
      (h2 (M.erase a) (notMem_erase a M) hbM).mp (by rwa [insert_erase haM])
    have hsub : insert b (M.erase a) ⊆ insert b A := by
      intro x hx
      rcases mem_insert.mp hx with hx_eq | hx'
      · rw [hx_eq]; exact mem_insert_self b A
      · exact mem_insert_of_mem <| (mem_insert.mp (hMA (mem_of_mem_erase hx'))).resolve_left
          (mem_erase.mp hx').1
    exact Γ.mono hsub ((Γ.mem_minimalAuthorized _).mp hMb).1
  · have hMA' : M ⊆ A := fun x hx ↦
      (mem_insert.mp (hMA hx)).resolve_left (fun hEq ↦ haM (hEq ▸ hx))
    exact Γ.mono (hMA'.trans (subset_insert b A)) hM.1

/-- Equivalence characterization for `EquivParticipant` in terms of `∈ Γ`: if `a ~ b`, then for
any `A` not containing `a` or `b`, `insert a A ∈ Γ ↔ insert b A ∈ Γ`. -/
lemma EquivParticipant.insert_mem_iff {Γ : AccessStructure P} {a b : P}
    (hab : EquivParticipant Γ a b) {A : Finset P} (ha : a ∉ A) (hb : b ∉ A) :
    insert a A ∈ Γ ↔ insert b A ∈ Γ := by
  rcases hab with rfl | ⟨_, _, h2⟩
  · rfl
  · exact ⟨insert_mem_of_swap_min h2 hb,
      insert_mem_of_swap_min (fun B hb' ha' ↦ (h2 B ha' hb').symm) ha⟩

/-- Invariance of membership in `Γ` under substituting elements of `A ∈ Γ.minimalAuthorized` with
equivalent participants. -/
lemma EquivParticipant.mem_image_mk_iff {Γ : AccessStructure P}
    {A B : Finset P}
    (himg : (Quotient.mk (participantSetoid Γ) '' (A : Set P)) =
      (Quotient.mk (participantSetoid Γ) '' (B : Set P)))
    (hA_min : A ∈ Γ.minimalAuthorized) :
    B ∈ Γ := by
  have hAux : ∀ (n : ℕ) (S T : Finset P),
      (S \ T).card = n →
      S ∈ Γ.minimalAuthorized →
      (Quotient.mk (participantSetoid Γ) '' (S : Set P)) =
        (Quotient.mk (participantSetoid Γ) '' (T : Set P)) →
      T ∈ Γ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S T hn hS hEq
      by_cases hST : S ⊆ T
      · exact Γ.mono hST ((Γ.mem_minimalAuthorized S).mp hS).1
      · obtain ⟨a, haS, haT⟩ := not_subset.mp hST
        have hq : Quotient.mk (participantSetoid Γ) a ∈
            (Quotient.mk (participantSetoid Γ) '' (T : Set P)) := by
          rw [← hEq]; exact ⟨a, Finset.mem_coe.mpr haS, rfl⟩
        obtain ⟨b, hbT, hab_q⟩ := hq
        have hbT' : b ∈ T := Finset.mem_coe.mp hbT
        have hab : EquivParticipant Γ a b := equivParticipant_symm (Quotient.exact hab_q)
        have hbS : b ∉ S := fun hbS ↦ by
          rcases hab with rfl | ⟨_, h1, _⟩
          · exact haT hbT'
          · exact h1 S hS ⟨haS, hbS⟩
        let S' : Finset P := insert b (S.erase a)
        have hMa : insert a (S.erase a) = S := insert_erase haS
        have hS'_min : S' ∈ Γ.minimalAuthorized := by
          rcases hab with rfl | ⟨_, _, h2⟩
          · rw [show S' = insert a (S.erase a) from rfl, hMa]; exact hS
          · exact (h2 (S.erase a) (notMem_erase a S) (fun hb ↦ hbS (mem_of_mem_erase hb))).mp
              (by rwa [hMa])
        have hS'_img : (Quotient.mk (participantSetoid Γ) '' (S' : Set P)) =
            (Quotient.mk (participantSetoid Γ) '' (T : Set P)) := by
          rw [← hEq]
          ext q
          simp only [S', Set.mem_image, Finset.mem_coe, mem_insert, mem_erase]
          constructor
          · rintro ⟨x, rfl | ⟨_, hxS⟩, rfl⟩
            · exact ⟨a, haS, hab_q.symm⟩
            · exact ⟨x, hxS, rfl⟩
          · rintro ⟨x, hxS, rfl⟩
            by_cases hxa : x = a
            · subst hxa; exact ⟨b, Or.inl rfl, hab_q⟩
            · exact ⟨x, Or.inr ⟨hxa, hxS⟩, rfl⟩
        have hdiff_lt : (S' \ T).card < n := by
          rw [← hn]
          have hsub : S' \ T ⊂ S \ T := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx ↦ ?_, fun hEq' ↦ ?_⟩
            · rcases mem_sdiff.mp hx with ⟨hxS', hxT⟩
              rcases mem_insert.mp hxS' with rfl | hxEa
              · exact absurd hbT' hxT
              · exact mem_sdiff.mpr ⟨mem_of_mem_erase hxEa, hxT⟩
            · have ha_in : a ∈ S \ T := mem_sdiff.mpr ⟨haS, haT⟩
              rw [← hEq'] at ha_in
              rcases mem_insert.mp (mem_sdiff.mp ha_in).1 with rfl | haEa
              · exact haT hbT'
              · exact (mem_erase.mp haEa).1 rfl
          exact card_lt_card hsub
        exact ih (S' \ T).card hdiff_lt S' T rfl hS'_min hS'_img
  exact hAux (A \ B).card A B rfl hA_min himg

/-- The reduced access structure $\Gamma_\sim$ on the quotient participant set
$\mathcal{P}/{\sim} = \mathrm{Quotient}\ (\mathrm{participantSetoid}\ \Gamma)$. -/
@[expose] def reducedAccessStructure (Γ : AccessStructure P) :
    AccessStructure (Quotient (participantSetoid Γ)) where
  authorized :=
    { Q : Finset (Quotient (participantSetoid Γ)) |
      ∃ A ∈ Γ, (Quotient.mk (participantSetoid Γ) '' (A : Set P)) ⊆ (Q : Set _) }
  mono' := by
    rintro Q R hQR ⟨A, hA, hAQ⟩
    exact ⟨A, hA, hAQ.trans (Finset.coe_subset.mpr hQR)⟩

/-- Membership characterization of `reducedAccessStructure Γ`. -/
@[simp, grind =]
lemma mem_reducedAccessStructure {Γ : AccessStructure P}
    {Q : Finset (Quotient (participantSetoid Γ))} :
    Q ∈ reducedAccessStructure Γ ↔
      ∃ A ∈ Γ, (Quotient.mk (participantSetoid Γ) '' (A : Set P)) ⊆ (Q : Set _) :=
  Iff.rfl

/-- Finset-image characterization of `reducedAccessStructure Γ` when `DecidableEq` on the quotient
is available. -/
lemma mem_reducedAccessStructure_finset {Γ : AccessStructure P}
    [DecidableEq (Quotient (participantSetoid Γ))]
    {Q : Finset (Quotient (participantSetoid Γ))} :
    Q ∈ reducedAccessStructure Γ ↔
      ∃ A ∈ Γ, A.image (Quotient.mk (participantSetoid Γ)) ⊆ Q := by
  simp only [mem_reducedAccessStructure, ← Finset.coe_image, Finset.coe_subset]

/-- If `∅ ∉ Γ`, then `∅ ∉ reducedAccessStructure Γ`. -/
lemma reducedAccessStructure_empty_notMem {Γ : AccessStructure P} (h0 : (∅ : Finset P) ∉ Γ) :
    (∅ : Finset (Quotient (participantSetoid Γ))) ∉ reducedAccessStructure Γ := by
  rintro ⟨A, hA, hA0⟩
  have hAe : A = ∅ := by
    rw [Finset.coe_empty, Set.subset_empty_iff, Set.image_eq_empty, Finset.coe_eq_empty] at hA0
    exact hA0
  exact h0 (hAe ▸ hA)

/-- An access structure `Γ` is *reduced* if no two distinct participants are equivalent. -/
@[expose] def IsReducedAccessStructure (Γ : AccessStructure P) : Prop :=
  ∀ a b : P, EquivParticipant Γ a b → a = b

/-- Definitional unfolding of `IsReducedAccessStructure`. -/
lemma isReducedAccessStructure_def (Γ : AccessStructure P) :
    IsReducedAccessStructure Γ = (∀ a b : P, EquivParticipant Γ a b → a = b) := rfl

/-- Characterization of `IsReducedAccessStructure`. -/
@[simp, grind =]
lemma isReducedAccessStructure_iff {Γ : AccessStructure P} :
    IsReducedAccessStructure Γ ↔ ∀ a b : P, EquivParticipant Γ a b → a = b := Iff.rfl

/-- Pulling back a set of representatives relates `Γ` and `reducedAccessStructure Γ`: for any
`S : Finset P`, `S.image (Quotient.mk _) ∈ reducedAccessStructure Γ ↔ S ∈ Γ`. -/
theorem image_mk_mem_reducedAccessStructure_iff (Γ : AccessStructure P)
    [DecidableEq (Quotient (participantSetoid Γ))] (S : Finset P) :
    S.image (Quotient.mk (participantSetoid Γ)) ∈ reducedAccessStructure Γ ↔ S ∈ Γ := by
  rw [mem_reducedAccessStructure_finset]
  refine ⟨?_, fun hS ↦ ⟨S, hS, Subset.rfl⟩⟩
  rintro ⟨A, hA, hAS⟩
  obtain ⟨M, hMA, hM⟩ := Γ.exists_isMinimalAuthorized_subset hA
  have hM' := (Γ.mem_minimalAuthorized M).mpr hM
  have hMS : M.image (Quotient.mk (participantSetoid Γ)) ⊆
      S.image (Quotient.mk (participantSetoid Γ)) :=
    (image_subset_image hMA).trans hAS
  classical
  let f : P → P := fun m ↦
    if hm : Quotient.mk (participantSetoid Γ) m ∈ S.image (Quotient.mk (participantSetoid Γ)) then
      Classical.choose (mem_image.mp hm)
    else m
  let M' : Finset P := M.image f
  have hM'S : M' ⊆ S := by
    intro s hs
    obtain ⟨m, hmM, rfl⟩ := mem_image.mp hs
    have hmq := hMS (mem_image_of_mem _ hmM)
    dsimp only [f]
    rw [dite_eq_left hmq]
    exact (Classical.choose_spec (mem_image.mp hmq)).1
  have hM'_img : (Quotient.mk (participantSetoid Γ) '' (M : Set P)) =
      (Quotient.mk (participantSetoid Γ) '' (M' : Set P)) := by
    ext q
    simp only [M', Set.mem_image, Finset.mem_coe, mem_image]
    constructor
    · rintro ⟨m, hmM, rfl⟩
      have hmq := hMS (mem_image_of_mem _ hmM)
      refine ⟨f m, ⟨m, hmM, rfl⟩, ?_⟩
      dsimp only [f]; rw [dite_eq_left hmq]
      exact (Classical.choose_spec (mem_image.mp hmq)).2
    · rintro ⟨_, ⟨m, hmM, rfl⟩, rfl⟩
      have hmq := hMS (mem_image_of_mem _ hmM)
      refine ⟨m, hmM, ?_⟩
      dsimp only [f]; rw [dite_eq_left hmq]
      exact (Classical.choose_spec (mem_image.mp hmq)).2.symm
  exact Γ.mono hM'S (EquivParticipant.mem_image_mk_iff hM'_img hM')

/-- If `M` is minimal authorized in `Γ`, then its quotient image is minimal authorized in
`reducedAccessStructure Γ`. -/
theorem image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized
    {Γ : AccessStructure P}
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    {M : Finset P} (hM : M ∈ Γ.minimalAuthorized) :
    M.image (Quotient.mk (participantSetoid Γ)) ∈
      (reducedAccessStructure Γ).minimalAuthorized := by
  rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff,
    image_mk_mem_reducedAccessStructure_iff]
  refine ⟨((Γ.mem_minimalAuthorized M).mp hM).1, fun R hRM hR ↦ ?_⟩
  rw [mem_reducedAccessStructure_finset] at hR
  obtain ⟨A, hA, hAR⟩ := hR
  obtain ⟨N, hNA, hN⟩ := Γ.exists_isMinimalAuthorized_subset hA
  have hN' := (Γ.mem_minimalAuthorized N).mpr hN
  have hNM : N.image (Quotient.mk (participantSetoid Γ)) ⊂
      M.image (Quotient.mk (participantSetoid Γ)) :=
    ((image_subset_image hNA).trans hAR).trans_ssubset hRM
  classical
  let g : P → P := fun n ↦
    if hn : Quotient.mk (participantSetoid Γ) n ∈ M.image (Quotient.mk (participantSetoid Γ)) then
      Classical.choose (mem_image.mp hn)
    else n
  let N' : Finset P := N.image g
  have hN'_img : (Quotient.mk (participantSetoid Γ) '' (N : Set P)) =
      (Quotient.mk (participantSetoid Γ) '' (N' : Set P)) := by
    ext q
    simp only [N', Set.mem_image, Finset.mem_coe, mem_image]
    constructor
    · rintro ⟨n, hnN, rfl⟩
      have hnq := hNM.1 (mem_image_of_mem _ hnN)
      refine ⟨g n, ⟨n, hnN, rfl⟩, ?_⟩
      dsimp only [g]; rw [dite_eq_left hnq]
      exact (Classical.choose_spec (mem_image.mp hnq)).2
    · rintro ⟨_, ⟨n, hnN, rfl⟩, rfl⟩
      have hnq := hNM.1 (mem_image_of_mem _ hnN)
      refine ⟨n, hnN, ?_⟩
      dsimp only [g]; rw [dite_eq_left hnq]
      exact (Classical.choose_spec (mem_image.mp hnq)).2.symm
  have hN'M : N' ⊂ M := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun y hy ↦ ?_, fun hEq ↦ hNM.2 ?_⟩
    · obtain ⟨n, hnN, rfl⟩ := mem_image.mp hy
      have hnq := hNM.1 (mem_image_of_mem _ hnN)
      dsimp only [g]; rw [dite_eq_left hnq]
      exact (Classical.choose_spec (mem_image.mp hnq)).1
    · have hcoe : (Quotient.mk (participantSetoid Γ) '' (N : Set P)) =
          (Quotient.mk (participantSetoid Γ) '' (M : Set P)) := by
        simpa [hEq] using hN'_img
      exact (Finset.coe_inj.mp (by simpa [Finset.coe_image] using hcoe)).ge
  exact ((Γ.mem_minimalAuthorized M).mp hM).2 N' hN'M
    (EquivParticipant.mem_image_mk_iff hN'_img hN')

/-- Inverse characterization of minimal authorized subsets of `reducedAccessStructure Γ`: every
minimal authorized subset of `reducedAccessStructure Γ` is the quotient image of some minimal
authorized subset of `Γ`. -/
theorem mem_reducedAccessStructure_minimalAuthorized_iff {Γ : AccessStructure P}
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    {Q : Finset (Quotient (participantSetoid Γ))} :
    Q ∈ (reducedAccessStructure Γ).minimalAuthorized ↔
      ∃ M ∈ Γ.minimalAuthorized, M.image (Quotient.mk (participantSetoid Γ)) = Q := by
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · have hQq : Q ∈ reducedAccessStructure Γ :=
      (((reducedAccessStructure Γ).mem_minimalAuthorized Q).mp hQ).1
    rw [mem_reducedAccessStructure_finset] at hQq
    obtain ⟨A, hA, hAQ⟩ := hQq
    obtain ⟨M, hMA, hM⟩ := Γ.exists_isMinimalAuthorized_subset hA
    have hM' := (Γ.mem_minimalAuthorized M).mpr hM
    have hMQ : M.image (Quotient.mk (participantSetoid Γ)) ⊆ Q :=
      (image_subset_image hMA).trans hAQ
    have hMq : M.image (Quotient.mk (participantSetoid Γ)) ∈ reducedAccessStructure Γ :=
      (image_mk_mem_reducedAccessStructure_iff Γ M).mpr hM.1
    by_cases hEq : M.image (Quotient.mk (participantSetoid Γ)) = Q
    · exact ⟨M, hM', hEq⟩
    · exact absurd hMq ((((reducedAccessStructure Γ).mem_minimalAuthorized Q).mp hQ).2 _
        (Finset.ssubset_iff_subset_ne.mpr ⟨hMQ, hEq⟩))
  · rintro ⟨M, hM, rfl⟩
    exact image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hM

/-- Minimal authorized subsets of `reducedAccessStructure Γ` preserve cardinality, so
`reducedAccessStructure Γ` is $k$-homogeneous whenever `Γ` is. -/
theorem IsKHomogeneous.reducedAccessStructure {k : ℕ} {Γ : AccessStructure P}
    (h : IsKHomogeneous k Γ) [Fintype (Quotient (participantSetoid Γ))] :
    IsKHomogeneous k (reducedAccessStructure Γ) := by
  classical
  intro Q hQ
  obtain ⟨M, hM, rfl⟩ := mem_reducedAccessStructure_minimalAuthorized_iff.mp hQ
  have hinj : Set.InjOn (Quotient.mk (participantSetoid Γ)) (M : Set P) := by
    intro a ha b hb hab
    by_contra hne
    rcases Quotient.exact hab with rfl | ⟨_, h1, _⟩
    · exact hne rfl
    · exact h1 M hM ⟨ha, hb⟩
  rw [card_image_of_injOn hinj]
  exact h M hM

/-- Essentiality of every participant transfers from `Γ` to `reducedAccessStructure Γ`. -/
theorem forall_isEssential_reducedAccessStructure {Γ : AccessStructure P}
    (hConn : ∀ p : P, Γ.IsEssential p)
    [DecidableEq (Quotient (participantSetoid Γ))] :
    ∀ q : Quotient (participantSetoid Γ), (reducedAccessStructure Γ).IsEssential q := by
  classical
  have : Fintype (Quotient (participantSetoid Γ)) := Fintype.ofFinite _
  intro q
  rw [isEssential_iff_exists_minimalAuthorized]
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  obtain ⟨M, hM, hpM⟩ := (isEssential_iff_exists_minimalAuthorized Γ p).mp (hConn p)
  exact ⟨M.image (Quotient.mk (participantSetoid Γ)),
    image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hM,
    mem_image_of_mem _ hpM⟩

private lemma insert_minimal_transfer_of_reduced {Γ : AccessStructure P}
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    {a b : P} {A : Finset P}
    (hqb : Quotient.mk (participantSetoid Γ) b ∉ A.image (Quotient.mk (participantSetoid Γ)))
    (hma : insert a A ∈ Γ.minimalAuthorized)
    (hmb_q : insert (Quotient.mk (participantSetoid Γ) b)
      (A.image (Quotient.mk (participantSetoid Γ))) ∈
      (reducedAccessStructure Γ).minimalAuthorized) :
    insert b A ∈ Γ.minimalAuthorized := by
  rw [← image_insert] at hmb_q
  have hmem_q : (insert b A).image (Quotient.mk (participantSetoid Γ)) ∈
      reducedAccessStructure Γ :=
    (((reducedAccessStructure Γ).mem_minimalAuthorized _).mp hmb_q).1
  rw [image_mk_mem_reducedAccessStructure_iff] at hmem_q
  rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff]
  refine ⟨hmem_q, fun B hBA hB ↦ ?_⟩
  have hq : B.image (Quotient.mk (participantSetoid Γ)) ∈ reducedAccessStructure Γ :=
    (image_mk_mem_reducedAccessStructure_iff Γ B).mpr hB
  have hq_sub : B.image (Quotient.mk (participantSetoid Γ)) ⊆
      (insert b A).image (Quotient.mk (participantSetoid Γ)) := image_subset_image hBA.1
  have hinj_a : Set.InjOn (Quotient.mk (participantSetoid Γ))
      ((insert a A : Finset P) : Set P) := by
    intro x hx z hz hxz
    by_contra hne_xz
    rcases Quotient.exact hxz with rfl | ⟨_, h1xz, _⟩
    · exact hne_xz rfl
    · exact h1xz (insert a A) hma ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hz⟩
  have hinj_b : Set.InjOn (Quotient.mk (participantSetoid Γ))
      ((insert b A : Finset P) : Set P) := by
    intro x hx z hz hxz
    rcases mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxA
    · rcases mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzA
      · rfl
      · exact absurd (hxz.symm ▸ mem_image_of_mem _ hzA) hqb
    · rcases mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzA
      · exact absurd (hxz ▸ mem_image_of_mem _ hxA) hqb
      · exact hinj_a (Finset.mem_coe.mpr (mem_insert_of_mem hxA))
          (Finset.mem_coe.mpr (mem_insert_of_mem hzA)) hxz
  have hq_ssub : B.image (Quotient.mk (participantSetoid Γ)) ⊂
      (insert b A).image (Quotient.mk (participantSetoid Γ)) := by
    obtain ⟨y, hy_ins, hyB⟩ := exists_of_ssubset hBA
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hq_sub, fun hEq ↦ ?_⟩
    have hy_img : Quotient.mk (participantSetoid Γ) y ∈
        B.image (Quotient.mk (participantSetoid Γ)) := by
      rw [hEq]; exact mem_image_of_mem _ hy_ins
    obtain ⟨z, hzB, hzy⟩ := mem_image.mp hy_img
    exact hyB ((hinj_b (Finset.mem_coe.mpr (hBA.1 hzB))
      (Finset.mem_coe.mpr hy_ins) hzy) ▸ hzB)
  exact (((reducedAccessStructure Γ).mem_minimalAuthorized _).mp hmb_q).2 _ hq_ssub hq

/-- The reduced access structure $\Gamma_\sim$ is indeed reduced. -/
theorem isReducedAccessStructure_reducedAccessStructure (Γ : AccessStructure P)
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))] :
    IsReducedAccessStructure (reducedAccessStructure Γ) := by
  intro q₁ q₂ hq
  rcases hq with rfl | ⟨hne, h1, h2⟩
  · rfl
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    apply Quotient.sound
    have hab_ne : a ≠ b := fun hEq ↦ hne (congrArg _ hEq)
    refine Or.inr ⟨hab_ne, ?_, ?_⟩
    · intro M hM ⟨haM, hbM⟩
      exact h1 _ (image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hM)
        ⟨mem_image_of_mem _ haM, mem_image_of_mem _ hbM⟩
    · intro A haA hbA
      by_cases hqa : Quotient.mk (participantSetoid Γ) a ∈
          A.image (Quotient.mk (participantSetoid Γ))
      · obtain ⟨x, hxA, hxq⟩ := mem_image.mp hqa
        have hax := (equivParticipant_symm (Quotient.exact hxq)).resolve_left
          (fun hEq ↦ haA (hEq ▸ hxA))
        refine iff_of_false
          (fun hm ↦ hax.2.1 (insert a A) hm ⟨mem_insert_self a A, mem_insert_of_mem hxA⟩)
          (fun hm ↦ ?_)
        have hmb := image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hm
        rw [image_insert] at hmb
        exact h1 _ hmb ⟨mem_insert_of_mem hqa, mem_insert_self _ _⟩
      · by_cases hqb : Quotient.mk (participantSetoid Γ) b ∈
            A.image (Quotient.mk (participantSetoid Γ))
        · obtain ⟨y, hyA, hyq⟩ := mem_image.mp hqb
          have hby := (equivParticipant_symm (Quotient.exact hyq)).resolve_left
            (fun hEq ↦ hbA (hEq ▸ hyA))
          refine iff_of_false (fun hm ↦ ?_)
            (fun hm ↦ hby.2.1 (insert b A) hm ⟨mem_insert_self b A, mem_insert_of_mem hyA⟩)
          have hma := image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hm
          rw [image_insert] at hma
          exact h1 _ hma ⟨mem_insert_self _ _, mem_insert_of_mem hqb⟩
        · have hiff_q := h2 (A.image (Quotient.mk (participantSetoid Γ))) hqa hqb
          constructor
          · intro hma
            have hma_q :=
              image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hma
            rw [image_insert] at hma_q
            exact insert_minimal_transfer_of_reduced hqb hma (hiff_q.mp hma_q)
          · intro hmb
            have hmb_q :=
              image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hmb
            rw [image_insert] at hmb_q
            exact insert_minimal_transfer_of_reduced hqa hmb (hiff_q.mpr hmb_q)

/-- Equivalence between `Γ` being a vector space access structure and `reducedAccessStructure Γ`
being a vector space access structure (Section 3.3). -/
theorem isVectorSpaceAccessStructure_reduced_iff (Γ : AccessStructure P) :
    IsVectorSpaceAccessStructure (reducedAccessStructure Γ) ↔
      IsVectorSpaceAccessStructure Γ := by
  classical
  constructor
  · rintro ⟨K, hK, hFK, E, hE, hMod, f, hf0, hspan⟩
    refine ⟨K, hK, hFK, E, hE, hMod, fun x ↦
      match x with
      | none => f none
      | some p => f (some (Quotient.mk (participantSetoid Γ) p)), ?_, ?_⟩
    · rintro (_ | p) <;> exact hf0 _
    · intro A
      rw [← image_mk_mem_reducedAccessStructure_iff Γ A, hspan]
      have himg_eq :
          ((fun x ↦ match x with
              | none => f none
              | some p => f (some (Quotient.mk (participantSetoid Γ) p))) ''
            (some '' (A : Set P))) =
          (f '' (some '' (A.image (Quotient.mk (participantSetoid Γ)) : Set _))) := by
        ext v
        simp only [Set.mem_image, Finset.mem_coe, Finset.coe_image]
        constructor
        · rintro ⟨_, ⟨p, hpA, rfl⟩, rfl⟩
          exact ⟨some (Quotient.mk (participantSetoid Γ) p),
            ⟨Quotient.mk (participantSetoid Γ) p, ⟨p, hpA, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨q, ⟨p, hpA, rfl⟩, rfl⟩, rfl⟩
          exact ⟨some p, ⟨p, hpA, rfl⟩, rfl⟩
      rw [himg_eq]
  · rintro ⟨K, hK, hFK, E, hE, hMod, f, hf0, hspan⟩
    refine ⟨K, hK, hFK, E, hE, hMod, fun x ↦
      match x with
      | none => f none
      | some q => f (some q.out), ?_, ?_⟩
    · rintro (_ | q)
      · exact hf0 none
      · exact hf0 (some q.out)
    · intro Q
      let S : Finset P := Q.image Quotient.out
      have hS_img : S.image (Quotient.mk (participantSetoid Γ)) = Q := by
        ext q
        simp only [S, mem_image]
        exact ⟨fun ⟨_, ⟨r, hrQ, rfl⟩, hr⟩ ↦ by simpa [← hr, Quotient.out_eq] using hrQ,
          fun hqQ ↦ ⟨q.out, ⟨q, hqQ, rfl⟩, Quotient.out_eq q⟩⟩
      have hQ_iff : Q ∈ reducedAccessStructure Γ ↔ S ∈ Γ := by
        rw [← hS_img, image_mk_mem_reducedAccessStructure_iff]
      rw [hQ_iff, hspan]
      have himg_eq :
          (f '' (some '' (S : Set P))) =
          ((fun x : Option (Quotient (participantSetoid Γ)) ↦ match x with
              | none => f none
              | some q => f (some q.out)) ''
            (some '' (Q : Set (Quotient (participantSetoid Γ))))) := by
        ext v
        simp only [S, Set.mem_image, Finset.mem_coe, Finset.coe_image]
        constructor
        · rintro ⟨_, ⟨p, ⟨q, hqQ, rfl⟩, rfl⟩, rfl⟩
          exact ⟨some q, ⟨q, hqQ, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨q, hqQ, rfl⟩, rfl⟩
          exact ⟨some q.out, ⟨q.out, ⟨q, hqQ, rfl⟩, rfl⟩, rfl⟩
      rw [himg_eq]

/-- When `Γ` is reduced, `Quotient.mk (participantSetoid Γ)` is bijective. -/
lemma IsReducedAccessStructure.quotientMk_bijective {Γ : AccessStructure P}
    (hRed : IsReducedAccessStructure Γ) :
    Function.Bijective (Quotient.mk (participantSetoid Γ)) :=
  ⟨fun _ _ h ↦ hRed _ _ (Quotient.exact h), Quotient.exists_rep⟩

/-- When `Γ` is reduced, `wCount` is preserved under taking the quotient image along
`Quotient.mk (participantSetoid Γ)`. -/
lemma IsReducedAccessStructure.wCount_image_mk {Γ : AccessStructure P}
    (hRed : IsReducedAccessStructure Γ)
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    (S : Finset P) :
    wCount (S.image (Quotient.mk (participantSetoid Γ))) (reducedAccessStructure Γ) =
      wCount S Γ := by
  have hinj := hRed.quotientMk_bijective.injective
  rw [wCount_def, wCount_def]
  refine (Finset.card_bij (fun M _ ↦ M.image (Quotient.mk (participantSetoid Γ))) ?_ ?_ ?_).symm
  · intro M hM
    rcases mem_filter.mp hM with ⟨hMm, hMS⟩
    exact mem_filter.mpr
      ⟨image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hMm,
        image_subset_image hMS⟩
  · intro M₁ _ M₂ _ hEq
    exact image_injective hinj hEq
  · intro Q hQ
    rcases mem_filter.mp hQ with ⟨hQm, hQS⟩
    obtain ⟨M, hMm, rfl⟩ := mem_reducedAccessStructure_minimalAuthorized_iff.mp hQm
    refine ⟨M, mem_filter.mpr ⟨hMm, fun x hx ↦ ?_⟩, rfl⟩
    obtain ⟨y, hyS, hyx⟩ := mem_image.mp (hQS (mem_image_of_mem _ hx))
    exact hinj hyx ▸ hyS

/-- When `Γ` is reduced, `omegaSet m (reducedAccessStructure Γ) = omegaSet m Γ`. -/
theorem IsReducedAccessStructure.omegaSet_reducedAccessStructure
    {Γ : AccessStructure P} (hRed : IsReducedAccessStructure Γ)
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    (m : ℕ) :
    omegaSet m (reducedAccessStructure Γ) = omegaSet m Γ := by
  classical
  have hinj := hRed.quotientMk_bijective.injective
  ext r
  simp only [mem_omegaSet_iff]
  constructor
  · rintro ⟨Q, hQm, rfl⟩
    let S : Finset P := Q.image Quotient.out
    have hS_img : S.image (Quotient.mk (participantSetoid Γ)) = Q := by
      ext q
      simp only [S, mem_image]
      exact ⟨fun ⟨_, ⟨t, htQ, rfl⟩, ht⟩ ↦ by simpa [← ht, Quotient.out_eq] using htQ,
        fun hqQ ↦ ⟨q.out, ⟨q, hqQ, rfl⟩, Quotient.out_eq q⟩⟩
    refine ⟨S, ?_, ?_⟩
    · rw [← card_image_of_injective S hinj, hS_img, hQm]
    · rw [← hRed.wCount_image_mk S, hS_img]
  · rintro ⟨S, hSm, rfl⟩
    exact ⟨S.image (Quotient.mk (participantSetoid Γ)),
      by rw [card_image_of_injective S hinj, hSm], hRed.wCount_image_mk S⟩

/-- When `Γ` is reduced, `reducedAccessStructure Γ` is `(k, n)`-threshold iff `Γ` is. -/
theorem IsReducedAccessStructure.eq_threshold_reducedAccessStructure_iff
    {Γ : AccessStructure P} (hRed : IsReducedAccessStructure Γ) (k : ℕ) :
    reducedAccessStructure Γ =
        AccessStructure.threshold (Quotient (participantSetoid Γ)) k ↔
      Γ = AccessStructure.threshold P k := by
  classical
  have hinj := hRed.quotientMk_bijective.injective
  simp only [eq_threshold_iff]
  constructor
  · intro hT S
    rw [← image_mk_mem_reducedAccessStructure_iff Γ S, hT, card_image_of_injective S hinj]
  · intro hT Q
    let S : Finset P := Q.image Quotient.out
    have hS_img : S.image (Quotient.mk (participantSetoid Γ)) = Q := by
      ext q
      simp only [S, mem_image]
      exact ⟨fun ⟨_, ⟨t, htQ, rfl⟩, ht⟩ ↦ by simpa [← ht, Quotient.out_eq] using htQ,
        fun hqQ ↦ ⟨q.out, ⟨q, hqQ, rfl⟩, Quotient.out_eq q⟩⟩
    rw [← hS_img, image_mk_mem_reducedAccessStructure_iff, hT, card_image_of_injective S hinj]

/-- Every count value in `Ω(m, Γ_~)` also occurs in `Ω(m, Γ)`. -/
theorem omegaSet_reducedAccessStructure_subset {Γ : AccessStructure P}
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    (m : ℕ) :
    omegaSet m (reducedAccessStructure Γ) ⊆ omegaSet m Γ := by
  classical
  intro r hr
  obtain ⟨Q, hQm, rfl⟩ := mem_omegaSet_iff.mp hr
  let S : Finset P := Q.image Quotient.out
  have hS_inj : Set.InjOn (Quotient.mk (participantSetoid Γ)) (S : Set P) := by
    intro x hx y hy hxy
    obtain ⟨q₁, _, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨q₂, _, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hy)
    have hq : q₁ = q₂ := by
      calc
        q₁ = Quotient.mk (participantSetoid Γ) q₁.out := (Quotient.out_eq q₁).symm
        _ = Quotient.mk (participantSetoid Γ) q₂.out := hxy
        _ = q₂ := Quotient.out_eq q₂
    rw [hq]
  have hS_img : S.image (Quotient.mk (participantSetoid Γ)) = Q := by
    ext q
    simp only [S, mem_image]
    exact ⟨fun ⟨_, ⟨t, htQ, rfl⟩, ht⟩ ↦ by simpa [← ht, Quotient.out_eq] using htQ,
      fun hqQ ↦ ⟨q.out, ⟨q, hqQ, rfl⟩, Quotient.out_eq q⟩⟩
  have hS_card : S.card = m := by rw [← hQm, ← hS_img, card_image_of_injOn hS_inj]
  refine mem_omegaSet_iff.mpr ⟨S, hS_card, ?_⟩
  rw [wCount_def, wCount_def]
  refine Finset.card_bij (fun M _ ↦ M.image (Quotient.mk (participantSetoid Γ))) ?_ ?_ ?_
  · intro M hM
    rcases mem_filter.mp hM with ⟨hMm, hMS⟩
    exact mem_filter.mpr
      ⟨image_mem_reducedAccessStructure_minimalAuthorized_of_mem_minimalAuthorized hMm,
        hS_img ▸ image_subset_image hMS⟩
  · intro M₁ hM₁ M₂ hM₂ hEq
    have hM₁S : M₁ ⊆ S := (mem_filter.mp hM₁).2
    have hM₂S : M₂ ⊆ S := (mem_filter.mp hM₂).2
    ext x
    constructor
    · intro hx
      have hxq : Quotient.mk (participantSetoid Γ) x ∈
          M₂.image (Quotient.mk (participantSetoid Γ)) := by
        rw [← hEq]; exact mem_image_of_mem _ hx
      obtain ⟨y, hyM₂, hyx⟩ := mem_image.mp hxq
      exact (hS_inj (Finset.mem_coe.mpr (hM₂S hyM₂)) (Finset.mem_coe.mpr (hM₁S hx)) hyx) ▸ hyM₂
    · intro hx
      have hxq : Quotient.mk (participantSetoid Γ) x ∈
          M₁.image (Quotient.mk (participantSetoid Γ)) := by
        rw [hEq]; exact mem_image_of_mem _ hx
      obtain ⟨y, hyM₁, hyx⟩ := mem_image.mp hxq
      exact (hS_inj (Finset.mem_coe.mpr (hM₁S hyM₁)) (Finset.mem_coe.mpr (hM₂S hx)) hyx) ▸ hyM₁
  · intro R hR
    rcases mem_filter.mp hR with ⟨hRm, hRQ⟩
    obtain ⟨M₀, hM₀, hM₀R⟩ := mem_reducedAccessStructure_minimalAuthorized_iff.mp hRm
    let M : Finset P := S.filter fun p ↦ Quotient.mk (participantSetoid Γ) p ∈ R
    have hMS : M ⊆ S := filter_subset _ _
    have hMR : M.image (Quotient.mk (participantSetoid Γ)) = R := by
      ext q
      simp only [M, mem_image, mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hpR⟩, rfl⟩; exact hpR
      · intro hqR
        refine ⟨q.out, ⟨mem_image_of_mem _ (hRQ hqR), ?_⟩, Quotient.out_eq q⟩
        rwa [Quotient.out_eq]
    have hM_mem : M ∈ Γ := EquivParticipant.mem_image_mk_iff
      (by
        simpa [← Finset.coe_image] using congrArg
          (fun s : Finset _ ↦ (s : Set (Quotient (participantSetoid Γ)))) (hM₀R.trans hMR.symm))
      hM₀
    have hM_min : M ∈ Γ.minimalAuthorized := by
      rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff]
      refine ⟨hM_mem, fun N hNM hNq ↦ ?_⟩
      have hNR : N.image (Quotient.mk (participantSetoid Γ)) ⊂ R := by
        rw [← hMR, Finset.ssubset_iff_subset_ne]
        refine ⟨image_subset_image hNM.1, fun hEq ↦ ?_⟩
        obtain ⟨x, hxM, hxN⟩ := exists_of_ssubset hNM
        have hxq : Quotient.mk (participantSetoid Γ) x ∈
            N.image (Quotient.mk (participantSetoid Γ)) := hEq ▸ mem_image_of_mem _ hxM
        obtain ⟨y, hyN, hyx⟩ := mem_image.mp hxq
        exact hxN ((hS_inj (Finset.mem_coe.mpr (hMS (hNM.1 hyN)))
          (Finset.mem_coe.mpr (hMS hxM)) hyx) ▸ hyN)
      exact (((reducedAccessStructure Γ).mem_minimalAuthorized R).mp hRm).2 _ hNR
        ((image_mk_mem_reducedAccessStructure_iff Γ N).mpr hNq)
    exact ⟨M, mem_filter.mpr ⟨hM_min, hMS⟩, hMR⟩

/-- For `2 ≤ k` and a `k`-homogeneous access structure `Γ`, `k + 1 ∈ Ω(k + 1, Γ)` implies
`k + 1 ∈ Ω(k + 1, Γ_~)` (since no two elements of a `(k + 1)`-clique can be equivalent). -/
theorem mem_omegaSet_reducedAccessStructure_of_mem {k : ℕ} (hk : 2 ≤ k)
    {Γ : AccessStructure P} (hHom : IsKHomogeneous k Γ)
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    (hk1 : k + 1 ∈ omegaSet (k + 1) Γ) :
    k + 1 ∈ omegaSet (k + 1) (reducedAccessStructure Γ) := by
  classical
  obtain ⟨S, hSk, hw⟩ := mem_omegaSet_iff.mp hk1
  have hall : ∀ E ⊆ S, E.card = k → E ∈ Γ := (hHom.wCount_eq_succ_iff hSk).mp hw
  have hS_inj : Set.InjOn (Quotient.mk (participantSetoid Γ)) (S : Set P) := by
    intro a ha b hb hab_q
    by_contra hab
    have hab_eq := (Quotient.exact hab_q).resolve_left hab
    have hsub_pair : ({a, b} : Finset P) ⊆ S :=
      insert_subset (Finset.mem_coe.mp ha) (singleton_subset_iff.mpr (Finset.mem_coe.mp hb))
    have hdiff_card : (S \ {a, b}).card = k - 1 := by
      rw [card_sdiff_of_subset hsub_pair, hSk, card_pair hab]; omega
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (by omega : k - 2 ≤ (S \ {a, b}).card)
    let E : Finset P := {a, b} ∪ T
    have hdisj : Disjoint ({a, b} : Finset P) T := disjoint_sdiff_self_right.mono_right hTsub
    have hEk : E.card = k := by rw [card_union_of_disjoint hdisj, card_pair hab, hTcard]; omega
    have hES : E ⊆ S := union_subset hsub_pair (hTsub.trans sdiff_subset)
    have hEm : E ∈ Γ.minimalAuthorized := (hHom.mem_minimalAuthorized_iff_of_card_eq hEk).mpr
      (hall E hES hEk)
    exact hab_eq.2.1 E hEm
      ⟨mem_union_left T (mem_insert_self a _),
        mem_union_left T (mem_insert_of_mem (mem_singleton_self b))⟩
  let Q : Finset (Quotient (participantSetoid Γ)) := S.image (Quotient.mk (participantSetoid Γ))
  have hQk : Q.card = k + 1 := by rw [card_image_of_injOn hS_inj, hSk]
  have hwQ : wCount Q (reducedAccessStructure Γ) = k + 1 := by
    rw [(hHom.reducedAccessStructure).wCount_eq_succ_iff hQk]
    intro E hEQ hEk
    let E' : Finset P := S.filter fun p ↦ Quotient.mk (participantSetoid Γ) p ∈ E
    have hE'S : E' ⊆ S := filter_subset _ _
    have hE'_img : E'.image (Quotient.mk (participantSetoid Γ)) = E := by
      ext q
      simp only [E', mem_image, mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hpE⟩, rfl⟩; exact hpE
      · intro hqE
        obtain ⟨p, hpS, rfl⟩ := mem_image.mp (hEQ hqE)
        exact ⟨p, ⟨hpS, hqE⟩, rfl⟩
    have hE'k : E'.card = k := by
      rw [← card_image_of_injOn (hS_inj.mono (Finset.coe_subset.mpr hE'S)), hE'_img, hEk]
    exact hE'_img ▸ (image_mk_mem_reducedAccessStructure_iff Γ E').mpr (hall E' hE'S hE'k)
  exact mem_omegaSet_iff.mpr ⟨Q, hQk, hwQ⟩

end Reduced

end Papers.arxiv_2309_07479
